import OMAReductions.R_oeis_a287299_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Lemmas

-- Credit: @Andolini001

section
-- SegmentCore
namespace A287299BudgetPilot

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
noncomputable def bases (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun p => p.Prime ∧ p%4=3 ∧ p^3+2< n

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
noncomputable def clean (n : ℕ) : Finset ℕ := by
  classical
  exact (bases n).filter fun p =>
    ∀ q ∈ Finset.range n, q.Prime → (q≤ 1009 ∨ q^6≤ n) → ¬q^2∣(n-p^3)/2
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def smallGate (n p : ℕ) : Bool :=
  (List.range' 2 1008).all fun q => ((n-p^3)/2) % (q^2) != 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def seed (n p : ℕ) : Prop :=
  p< n ∧ p.Prime ∧ p%4=3 ∧ p^3+2< n ∧ smallGate n p = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
instance (n p : ℕ) : Decidable (seed n p) := by unfold seed; infer_instance
end A287299BudgetPilot

namespace A287299SmallBudgetGap
end A287299SmallBudgetGap


namespace A287299Segment
open A287299SmallBudgetGap
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def first (base target d : ℕ) : ℕ := ((target%d)+d-(base%d))%d

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem first_residue {base i target d : ℕ} (hd : 0< d)
    (h : base+i ≡ target [MOD d]) : i ≡ first base target d [MOD d] := by
  let s := target%d+d-base%d
  have hsub : base%d+s = target%d+d := by
    have := Nat.mod_lt base hd
    dsimp [s]; omega
  have hb : base%d ≡ base [MOD d] := by simp [Nat.ModEq]
  have ht : target%d ≡ target [MOD d] := by simp [Nat.ModEq]
  have hts : target%d+d ≡ target [MOD d] := Nat.add_modulus_modEq_iff.2 ht
  have hs : s%d ≡ s [MOD d] := by simp [Nat.ModEq]
  have hbs : base + s%d ≡ target [MOD d] :=
    (hb.symm.add hs).trans (hsub ▸ hts)
  exact Nat.ModEq.add_left_cancel' base (h.trans hbs.symm)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def union (w : ℕ) : List (BitVec w) → BitVec w
  | [] => 0
  | m::ms => m ||| union w ms

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem union_bit {w i : ℕ} (ms : List (BitVec w)) :
    (union w ms).getLsbD i = true ↔ ∃ m ∈ ms, m.getLsbD i = true := by
  induction ms with
  | nil => simp [union]
  | cons m ms ih =>
    simp only [union, BitVec.getLsbD_or, Bool.or_eq_true, ih, List.mem_cons,
      exists_eq_or_imp]
end A287299Segment
end

section
-- FastSquareMask
namespace A287299FastSquare
open A287299Segment A287299SmallBudgetGap A287299BudgetPilot

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def repeated (w d : ℕ) : ℕ → BitVec w
  | 0 => 1
  | k+1 =>
      let a := repeated w d k
      a ||| (a <<< (d*2^k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem repeated_hit {w d k j : ℕ} (hj : j< 2^k) (hw : d*j< w) :
    (repeated w d k).getLsbD (d*j)=true := by
  induction k generalizing j with
  | zero =>
    have e : j=0 := by omega
    subst j
    rw [Nat.mul_zero] at hw ⊢
    simpa [repeated] using hw
  | succ k ih =>
    rw [repeated,BitVec.getLsbD_or,Bool.or_eq_true]
    by_cases h : j< 2^k
    · exact Or.inl (ih h hw)
    · right
      have hh : j=2^k+(j-2^k) := by omega
      have hk : j-2^k< 2^k := by rw [pow_succ] at hj; omega
      have hm : d*j=d*2^k+d*(j-2^k) := by conv_lhs => rw [hh,mul_add]
      rw [BitVec.getLsbD_shiftLeft,hm,Bool.and_eq_true]
      constructor
      · simp [←hm,hw]; omega
      · rw [Nat.add_sub_cancel_left]
        exact ih hk (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def prog (w r d : ℕ) : BitVec w :=
  if r< w then repeated w d ((w/d).log2+1) <<< r else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem prog_hit {w r d i : ℕ} (hw : i< w) (hd : 0< d) (hr : r< d)
    (hi : i≡r [MOD d]) : (prog w r d).getLsbD i=true := by
  change i%d=r%d at hi
  rw [Nat.mod_eq_of_lt hr] at hi
  have he : i=r+d*(i/d) := by nth_rw 1 [←Nat.mod_add_div i d]; rw [hi]
  have hj : i/d< 2^((w/d).log2+1) :=
    (Nat.div_le_div_right (by omega)).trans_lt Nat.lt_log2_self
  rw [prog,if_pos (by omega),BitVec.getLsbD_shiftLeft,Bool.and_eq_true]
  constructor
  · simp; omega
  · rw [show i-r=d*(i/d) by omega]
    exact repeated_hit hj (by omega)
end A287299FastSquare
end

section
-- FastSquareCount
namespace A287299Segment
open A287299SmallBudgetGap
end A287299Segment

namespace A287299FastSquare
open A287299Segment A287299BudgetPilot

set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def P (bound : ℕ) : List ℕ := (List.range bound).filter (fun p => decide (p.Prime ∧ p%4=3))
end A287299FastSquare
end

section
-- FastSquareOffsetR
namespace A287299FastSquareR
open A287299FastSquare A287299Segment A287299SmallBudgetGap A287299BudgetPilot

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def qs : List ℕ := (List.range' 3 504 2).filter (fun q => decide q.Prime)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def cutReject (w a q : ℕ) : BitVec w :=
  prog w (first a ((q^2+1)/2) (q^2)) (q^2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def offsetMask (w a : ℕ) : BitVec w := ~~~union w (qs.map (cutReject w a))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def lowEqual {w : ℕ} (a : BitVec w) (count : ℕ) : Prop :=
  a.setWidth count = BitVec.allOnes count

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
instance {w : ℕ} (a : BitVec w) (count : ℕ) : Decidable (lowEqual a count) := by unfold lowEqual; infer_instance
end A287299FastSquareR
end

section
-- FastSquareNat
namespace A287299FastSquareNat
open A287299FastSquare A287299Segment A287299SmallBudgetGap A287299BudgetPilot

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def repeated (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
      let a := repeated d k
      a ||| (a <<< (d*2^k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ofNat_repeat (w d k : ℕ) :
    BitVec.ofNat w (repeated d k)=A287299FastSquare.repeated w d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeated,A287299FastSquare.repeated,BitVec.ofNat_or]
    have H (a i : ℕ) : BitVec.ofNat w (a <<< i) = (BitVec.ofNat w a) <<< i := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft]
      rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
      exact (Nat.mod_mul_mod _ _ _).symm
    rw [H,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def progNat (w r d : ℕ) : ℕ := if r< w then repeated d ((w/d).log2+1) <<< r else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ofNat_prog (w r d : ℕ) : BitVec.ofNat w (progNat w r d)=prog w r d := by
  unfold progNat prog
  split
  · rw [←ofNat_repeat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft]
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    exact (Nat.mod_mul_mod _ _ _).symm
  · rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def merge : List ℕ → ℕ
  | [] => 0
  | x::xs => x ||| merge xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ofNat_merge (w : ℕ) (xs : List ℕ) :
    BitVec.ofNat w (merge xs)=union w (xs.map (BitVec.ofNat w)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [merge,BitVec.ofNat_or,ih,List.map_cons,union]
end A287299FastSquareNat
end

section
-- FastSquareOffsetAll
namespace A287299FastSquareAll
open A287299FastSquare A287299Segment A287299SmallBudgetGap A287299BudgetPilot

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def qs : List ℕ := List.range' 3 504 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def cutReject (w a q : ℕ) : BitVec w :=
  prog w (first a ((q^2+1)/2) (q^2)) (q^2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def offsetMask (w a : ℕ) : BitVec w := ~~~union w (qs.map (cutReject w a))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def lowEqual {w : ℕ} (a : BitVec w) (count : ℕ) : Prop :=
  a.setWidth count = BitVec.allOnes count

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
instance {w : ℕ} (a : BitVec w) (count : ℕ) : Decidable (lowEqual a count) := by unfold lowEqual; infer_instance
end A287299FastSquareAll
end

section
-- FastSquareDirect
namespace A287299FastSquareDirect
open A287299FastSquare A287299Segment A287299SmallBudgetGap A287299BudgetPilot

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def mask (w a p : ℕ) : BitVec w :=
  A287299FastSquareAll.offsetMask w (a-p^3/4)
end A287299FastSquareDirect
end

section
-- FastSquareCSA
namespace A287299CSA
open A287299Segment A287299FastSquare A287299BudgetPilot A287299SmallBudgetGap

set_option maxHeartbeats 0 in
def pop {w : ℕ} (i : ℕ) (xs : List (BitVec w)) : ℕ :=
  xs.countP (fun p => p.getLsbD i)
end A287299CSA
end

section
-- FastSquareCSAQuick
namespace A287299CSAQuick
open A287299Segment A287299FastSquare A287299BudgetPilot

set_option maxHeartbeats 0 in
def testPrime (q : ℕ) : Bool := decide (2≤ q ∧ Nat.minFac q=q)
set_option maxHeartbeats 0 in
theorem testPrime_eq (q : ℕ) : testPrime q = decide q.Prime := by
  simp only [testPrime,decide_eq_decide]
  exact Nat.prime_def_minFac.symm

set_option maxHeartbeats 0 in
def qs : List ℕ := (List.range' 3 504 2).filter testPrime
end A287299CSAQuick
end

section
-- FastSquareCSAUnbounded
namespace A287299CSAUnbounded
open A287299Segment A287299FastSquare

set_option maxHeartbeats 0 in
def ones (w : ℕ) : ℕ := (1 <<< w)-1
set_option maxHeartbeats 0 in
theorem ones_pow (w : ℕ) : ones w=2^w-1 := by simp [ones,Nat.shiftLeft_eq]

set_option maxHeartbeats 0 in
theorem ofNat_ones (w : ℕ) : BitVec.ofNat w (ones w)=BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  rw [ones_pow]
  have h : 2^w-1< 2^w := by have := Nat.two_pow_pos w; omega
  simp [Nat.mod_eq_of_lt h]
end A287299CSAUnbounded
end

section
-- FastSquareCSAStream
namespace A287299CSAStream
open A287299FastSquare A287299Segment

set_option maxHeartbeats 0 in
def merge (xs : List ℕ) (u : ℕ := 0) : ℕ := xs.foldl (· ||| ·) u

set_option maxHeartbeats 0 in
theorem merge_eq (xs : List ℕ) (u : ℕ) :
    merge xs u=u ||| A287299FastSquareNat.merge xs := by
  induction xs generalizing u with
  | nil => simp [merge,A287299FastSquareNat.merge]
  | cons a xs ih =>
    change merge xs (u ||| a)=u ||| (a ||| A287299FastSquareNat.merge xs)
    rw [ih,Nat.or_assoc]
end A287299CSAStream
end

section
-- EnvelopeCRT
namespace A287299EnvelopeCRT
end A287299EnvelopeCRT
end

section
-- SieveAPCount
namespace A287299SieveAP
open scoped BigOperators

set_option maxHeartbeats 0 in
def raw (X m a : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun n => n % m = a

set_option maxHeartbeats 0 in
theorem mem_raw {X m a n : ℕ} : n ∈ raw X m a ↔ n< X ∧ n%m=a := by
  simp [raw]

set_option maxHeartbeats 0 in
theorem card_raw {X m a : ℕ} (hm : 0< m) (ha : a< m) :
    (raw X m a).card = X/m + if a< X%m then 1 else 0 := by
  rw [←Finset.card_range (n:=X/m + if a< X%m then 1 else 0)]
  refine Finset.card_bij (fun n _ => n/m) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_raw.mp hn
    have hu := Nat.div_le_div_right (c:=m) hl.le
    apply Finset.mem_range.mpr
    split
    · omega
    · have hne : n/m≠X/m := by
        intro he
        have h1 := Nat.mod_add_div n m
        have h2 := Nat.mod_add_div X m
        rw [hr,he] at h1
        omega
      omega
  · intro n hN t hT ht
    have hn := Nat.mod_add_div n m
    have hh := Nat.mod_add_div t m
    rw [(mem_raw.mp hN).2, ht] at hn
    rw [(mem_raw.mp hT).2] at hh
    omega
  · intro j hj
    have hJ := Finset.mem_range.mp hj
    refine ⟨m*j+a, mem_raw.mpr ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩, ?_⟩
    · have hX := Nat.mod_add_div X m
      by_cases h : j< X/m
      · have hh := Nat.mul_le_mul_left m (show j+1≤ X/m by omega)
        rw [Nat.mul_add, Nat.mul_one] at hh
        omega
      · split at hJ
        · next hA =>
          have he : j=X/m := by omega
          rw [he]
          omega
        · omega
    · simp [Nat.mul_add_div hm, Nat.div_eq_of_lt ha]

set_option maxHeartbeats 0 in
theorem fiber_eq_raw {X m a d : ℕ} (hm : 0< m) (hd : 0< d) (ha : a< m)
    (hmd : m.Coprime d) :
    ∃ r : ℕ, r< m*d ∧ ((raw X m a).filter fun n => d∣n) = raw X (m*d) r := by
  let r := Nat.chineseRemainder hmd a 0
  have hr := Nat.chineseRemainder_lt_mul hmd a 0 hm.ne' hd.ne'
  refine ⟨r, hr, ?_⟩
  ext n
  simp only [Finset.mem_filter,mem_raw,Nat.dvd_iff_mod_eq_zero,and_assoc]
  have h1 : n%m=a ↔ n ≡ a [MOD m] := by
    change n%m=a ↔ n%m=a%m
    rw [Nat.mod_eq_of_lt ha]
  have h2 : n%d=0 ↔ n ≡ 0 [MOD d] := by
    change n%d=0 ↔ n%d=0%d
    simp
  have h3 : n%(m*d)=r ↔ n ≡ r [MOD m*d] := by
    change n%(m*d)=r ↔ n%(m*d)=r%(m*d)
    rw [Nat.mod_eq_of_lt hr]
  rw [h1,h2,h3]
  refine and_congr_right (fun _ => ⟨fun h => Nat.chineseRemainder_modEq_unique hmd h.1 h.2, ?_⟩)
  intro h
  have h0 := (Nat.modEq_and_modEq_iff_modEq_mul hmd).mpr h
  exact ⟨h0.1.trans r.prop.1, h0.2.trans r.prop.2⟩

set_option maxHeartbeats 0 in
theorem raw_error {X m a : ℕ} (hm : 0< m) (ha : a< m) :
    |((raw X m a).card:ℝ) - (X:ℝ)/m| ≤ 1 := by
  have hmR : 0< (m:ℝ) := by exact_mod_cast hm
  have hmod := Nat.mod_lt X hm
  have hmodR : ((X%m:ℕ):ℝ)< (m:ℝ) := by exact_mod_cast hmod
  have hX := Nat.mod_add_div X m
  have hXR : ((X%m:ℕ):ℝ)+(m:ℝ)*((X/m:ℕ):ℝ)=(X:ℝ) := by exact_mod_cast hX
  have hh : (X:ℝ)/m = ((X/m:ℕ):ℝ) + ((X%m:ℕ):ℝ)/m := by
    apply (div_eq_iff hmR.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hmR.ne']
    linarith
  have hLo : 0 ≤ ((X%m:ℕ):ℝ)/m := by positivity
  have hHi : ((X%m:ℕ):ℝ)/m ≤ 1 := by
    apply (div_le_iff₀ hmR).mpr
    simpa using hmodR.le
  rw [card_raw hm ha,hh]
  split <;> (push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)

set_option maxHeartbeats 0 in
theorem progression_sieve_error {X m a d : ℕ} (hm : 0< m) (hd : 0< d) (ha : a< m)
    (hmd : m.Coprime d) :
    |(((raw X m a).filter fun n => d∣n).card:ℝ) - (X:ℝ)/(m*d)| ≤ 1 := by
  obtain ⟨r, hr, he⟩ := fiber_eq_raw (X:=X) hm hd ha hmd
  rw [he,←Nat.cast_mul]
  exact raw_error (Nat.mul_pos hm hd) hr

end A287299SieveAP
end

section
-- CubicScreens
namespace A287299CubicScreens

theorem cube_injective_of_mod3 {q : ℕ} [Fact q.Prime] (h : q%3=2) :
    Function.Injective (fun a : ZMod q => a^3) := by
  let m := (2*q-1)/3
  have hm : 3*m=2*(q-1)+1 := by dsimp [m]; omega
  have hh (a : ZMod q) : (a^3)^m=a := by
    by_cases ha : a=0
    · have hpos : m≠0 := by omega
      simp [ha,hpos]
    · have hf := ZMod.pow_card_sub_one_eq_one ha
      rw [←pow_mul,hm,show 2*(q-1)=(q-1)*2 by omega,pow_succ,pow_mul,hf,one_pow,one_mul]
  intro a b hab
  exact (hh a).symm.trans ((congrArg (fun c : ZMod q => c^m) hab).trans (hh b))

theorem lift_unique {q a b : ℤ} (hq : Prime q) (h3 : ¬q∣3) (ha : ¬q∣a)
    (h₁ : q∣b-a) (h₂ : q^2∣b^3-a^3) : q^2∣b-a := by
  obtain ⟨d,hd⟩ := h₁
  obtain ⟨e,he⟩ := h₂
  have hb : b = a+q*d := by omega
  have heq : q*(3*a^2*d+q*(3*a*d^2+q*d^3))=q*(q*e) := by
    calc
      _ = b^3-a^3 := by rw [hb]; ring
      _ = _ := by rw [he]; ring
  have hu := mul_left_cancel₀ hq.ne_zero heq
  have hsv : q∣3*a^2*d := by
    refine ⟨e-(3*a*d^2+q*d^3),?_⟩
    rw [mul_sub]
    omega
  have hs : ¬q∣3*a^2 := by
    intro h
    rcases (hq.dvd_mul.mp h) with h|h
    · exact h3 h
    · exact ha (hq.dvd_of_dvd_pow h)
  obtain ⟨k,hk⟩ := (hq.dvd_mul.mp hsv).resolve_left hs
  refine ⟨k,?_⟩
  rw [hd,hk]
  ring

theorem root_count {q : ℕ} [Fact q.Prime] (b : ZMod q) :
    (Polynomial.nthRootsFinset 3 b).card ≤ if q%3=2 then 1 else 3 := by
  classical
  by_cases h : q%3=2
  · rw [if_pos h, Finset.card_le_one]
    intro x hx y hy
    apply cube_injective_of_mod3 h
    have hx' := (Polynomial.mem_nthRootsFinset (by decide : 0< 3) b).mp hx
    have hy' := (Polynomial.mem_nthRootsFinset (by decide : 0< 3) b).mp hy
    exact hx'.trans hy'.symm
  · rw [if_neg h, Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 b)

theorem lift_unique_nat {q a b n : ℕ} (hq : q.Prime) (h3 : ¬q∣3) (ha : ¬q∣a)
    (h₁ : a ≡ b [MOD q]) (h₂ : a^3 ≡ n [MOD q^2]) (h₃ : b^3 ≡ n [MOD q^2]) :
    a ≡ b [MOD q^2] := by
  have Hq : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have H1 := (Nat.modEq_iff_dvd.mp h₁)
  have H2 := (Nat.modEq_iff_dvd.mp (h₂.trans h₃.symm))
  have HH := lift_unique Hq (by exact_mod_cast h3) (by exact_mod_cast ha) H1 (by exact_mod_cast H2)
  exact Nat.modEq_iff_dvd.mpr (by exact_mod_cast HH)
end A287299CubicScreens
end

section
-- AnalyticBudgetBridge
namespace A287299AnalyticBudget
theorem log_lower {n : ℕ} (h : 1000000000000000000≤ n) : 59≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide)
    (Nat.le_trans (show 2^59≤ 1000000000000000000 by decide) h)
end A287299AnalyticBudget
end

section
-- AnalyticBudgetPartition
namespace A287299AnalyticPartition

set_option maxHeartbeats 0 in
noncomputable def bases (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun p => p.Prime ∧ p%4=3 ∧ p^3+2< n

set_option maxHeartbeats 0 in
noncomputable def clean (n : ℕ) : Finset ℕ := by
  classical
  exact (bases n).filter fun p =>
    ∀ q ∈ Finset.range n, q.Prime → (q≤ 1009 ∨ q^6≤ n) → ¬ q^2∣(n-p^3)/2

set_option maxHeartbeats 0 in
noncomputable def killed (n : ℕ) (tag : ℕ→Prop) : Finset ℕ := by
  classical
  exact (bases n).filter fun p =>
    ∃ q ∈ Finset.range n, q.Prime ∧ q≠2 ∧ (q≤ 1009 ∨ q^6≤ n) ∧ q^2∣(n-p^3)/2 ∧ tag q

set_option maxHeartbeats 0 in
def head (n q : ℕ) : Prop := ¬q∣n ∧ q≤ 43
set_option maxHeartbeats 0 in
def middle (n x q : ℕ) : Prop := ¬q∣n ∧ 43< q ∧ q^3≤ x
set_option maxHeartbeats 0 in
def far (n x q : ℕ) : Prop := ¬q∣n ∧ 43< q ∧ x< q^3

set_option maxHeartbeats 0 in
theorem q2_never {n p : ℕ} (hm : n%4=1) (hp : p∈bases n) :
    ¬(2:ℕ)^2∣(n-p^3)/2 := by
  intro hd
  have hh := (Finset.mem_filter.mp hp).2
  have hp4 : p^3%4=3 := Nat.ModEq.pow 3 (show p ≡ 3 [MOD 4] from hh.2.1)
  have he : n-p^3 = 2*((n-p^3)/2) := by omega
  have hD : 2^2 ∣ n-p^3 := by rw [he]; exact dvd_mul_of_dvd_right hd 2
  have hc := (Nat.modEq_iff_dvd' (show p^3≤ n by omega)).2 hD
  change p^3%4=n%4 at hc
  omega

set_option maxHeartbeats 0 in
theorem cover {n : ℕ} (x : ℕ) (hm : n%4=1) :
    (bases n).card ≤ (clean n).card + (killed n (head n)).card +
      (killed n (middle n x)).card + (killed n (far n x)).card +
      (killed n (·∣n)).card := by
  classical
  let A := clean n
  let B := killed n (head n)
  let C := killed n (middle n x)
  let D := killed n (far n x)
  let E := killed n (·∣n)
  have hs : bases n ⊆ ((((A∪B)∪C)∪D)∪E) := by
    intro p hp
    by_cases h : p∈A
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))))))
    · have h' : ¬ ∀ q ∈ Finset.range n, q.Prime → (q≤ 1009 ∨ q^6≤ n) → ¬ q^2∣(n-p^3)/2 :=
        fun hp' => h (Finset.mem_filter.mpr ⟨hp,hp'⟩)
      push Not at h'
      obtain ⟨q,hq,hprime,hsmall,hdiv⟩ := h'
      have hq2 : q≠2 := fun he => q2_never hm hp (he ▸ hdiv)
      have good (tag : ℕ→Prop) (ht : tag q) : p∈killed n tag :=
        Finset.mem_filter.mpr ⟨hp,q,hq,hprime,hq2,hsmall,hdiv,ht⟩
      simp only [Finset.mem_union]
      by_cases hD : q∣n
      · exact Or.inr (good _ hD)
      · by_cases h43 : q≤ 43
        · exact Or.inl (Or.inl (Or.inl (Or.inr (good _ ⟨hD,h43⟩))))
        · by_cases hX : q^3≤ x
          · exact Or.inl (Or.inl (Or.inr (good _ ⟨hD,by omega,hX⟩)))
          · exact Or.inl (Or.inr (good _ ⟨hD,by omega,by omega⟩))
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _))
end A287299AnalyticPartition
end

section
-- AnalyticDivScreen
namespace A287299AnalyticDivScreen
open A287299AnalyticPartition

set_option maxHeartbeats 0 in
theorem divisor_loss {n : ℕ} (hn : 0< n) (hm : n%4=1) :
    (killed n (·∣n)).card ≤ n.primeFactors.card := by
  classical
  apply Finset.card_le_card
  intro p hp
  simp only [killed,Finset.mem_filter] at hp
  obtain ⟨hb,q,hq,hprime,hq2,hsmall,hdiv,hqn⟩ := hp
  have hb' := (Finset.mem_filter.mp hb).2
  have hD : q ∣ (n-p^3)/2 := (dvd_pow_self q (by decide : 2≠0)).trans hdiv
  have hsub : q ∣ n-p^3 := by
    have hp4 : p^3%4=3 := Nat.ModEq.pow 3 (show p ≡ 3 [MOD 4] from hb'.2.1)
    by_cases hpar : (n-p^3)%2=0
    · have h : n-p^3=2*((n-p^3)/2) := by omega
      rw [h]; exact dvd_mul_of_dvd_right hD _
    · omega
  have hpq := hprime.dvd_of_dvd_pow ((Nat.dvd_sub_iff_right (by omega : p^3≤ n) hqn).mp hsub)
  have he := (Nat.prime_dvd_prime_iff_eq hprime hb'.1).mp hpq
  exact Nat.mem_primeFactors.mpr ⟨hb'.1,he ▸ hqn,by omega⟩

set_option maxHeartbeats 0 in
theorem divisor_power {n : ℕ} (hn : 0< n) (hm : n%4=1) :
    2^(killed n (·∣n)).card ≤ n := by
  have h2 : (2:ℕ)^n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  exact (Nat.pow_le_pow_right (by decide) (divisor_loss hn hm)).trans
    (h2.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))

set_option maxHeartbeats 0 in
theorem log_square {x : ℝ} (hx : 10^6≤ x) :
    Real.log x ^2 ≤ (196/10^6)*x := by
  have h0 : 0< x := by linarith
  let s := Real.sqrt (x/10^6)
  have harg : 0≤ x/10^6 := by positivity
  have hs : s^2=x/10^6 := Real.sq_sqrt harg
  have hs0 : 0≤ s := Real.sqrt_nonneg _
  have hs1 : 1≤ s := by
    by_contra! h
    have hy : s^2< 1 := by nlinarith
    linarith
  have hxrepr : x=10^6*s^2 := by linarith
  have hlog0 : Real.log x=Real.log (10^6)+2*Real.log s := by
    conv_lhs => rw [hxrepr]
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
  have hmill : Real.log (10^6:ℝ)≤ 14 := by
    calc
      _ ≤ Real.log ((2:ℝ)^20) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 20*Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 14 := by linarith [Real.log_two_lt_d9]
  have hlogs := Real.log_le_sub_one_of_pos (show 0< s by linarith)
  have hz : Real.log x ≤ 14*s := by linarith
  have hlogpos : 0≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : Real.log x*Real.log x ≤ (14*s)*(14*s) :=
    mul_le_mul hz hz hlogpos (by positivity)
  nlinarith

set_option maxHeartbeats 0 in
theorem loss_coefficient {n x : ℕ} (hn : 0< n) (hm : n%4=1)
    (hx : 10^6≤ x) (hupper : n≤ (2*x)^3) :
    ((killed n (·∣n)).card:ℝ) ≤ ((19:ℝ)/10000)*((x:ℝ)/(2*Real.log x)) := by
  let a : ℝ := (killed n (·∣n)).card
  let L : ℝ := Real.log x
  have hxR : (10:ℝ)^6≤ (x:ℝ) := by exact_mod_cast hx
  have hL : 0< L := Real.log_pos (by linarith)
  have h2lo : (69:ℝ)/100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : (2:ℝ)^(killed n (·∣n)).card ≤ (n:ℝ) := by exact_mod_cast divisor_power hn hm
  have hlower : a*Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (show 0< (2:ℝ)^(killed n (·∣n)).card by positivity) hp
    rwa [Real.log_pow] at h
  have hup : Real.log n ≤ 3*(Real.log 2+L) := by
    have hR : (n:ℝ) ≤ (2*(x:ℝ))^3 := by exact_mod_cast hupper
    have h := Real.log_le_log (show 0< (n:ℝ) by exact_mod_cast hn) hR
    rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at h
    exact h
  have h19 : 19*Real.log 2≤ L := by
    have h := Real.log_le_log (show 0< (2:ℝ)^19 by positivity)
      (show (2:ℝ)^19≤ (x:ℝ) by norm_num at hxR ⊢; linarith)
    rwa [Real.log_pow] at h
  have ha : 0≤ a := by positivity
  have haf : ((69:ℝ)/100)*a ≤ a*Real.log 2 := by nlinarith
  have hratio : a≤ ((14:ℝ)/3)*L := by linarith
  have hsq : L^2≤ (196/10^6)*(x:ℝ) := log_square hxR
  change a ≤ ((19:ℝ)/10000)*((x:ℝ)/(2*L))
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  have hprod := mul_le_mul_of_nonneg_right hratio (show 0≤ 2*L by positivity)
  nlinarith
end A287299AnalyticDivScreen
end

section
-- AnalyticFarSums
namespace A287299AnalyticFarSums
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem reciprocal_step {a : ℝ} (ha : 0< a) :
    1/(a+6)^2 ≤ 1/(6*a)-1/(6*(a+6)) := by
  have hb : 0< a+6 := by linarith
  have he : 1/(6*a)-1/(6*(a+6))=1/(a*(a+6)) := by
    field_simp
    ring
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

set_option maxHeartbeats 0 in
theorem shifted_sum {a : ℝ} (ha : 0< a) (k : ℕ) :
    (∑ j ∈ Finset.range k, 1/(a+6*((j:ℝ)+1))^2) ≤
      1/(6*a)-1/(6*(a+6*(k:ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := reciprocal_step (show 0< a+6*(k:ℝ) by positivity)
    rw [show a+6*(k:ℝ)+6=a+6*((k:ℝ)+1) by ring] at h
    linarith

set_option maxHeartbeats 0 in
theorem reciprocal_sum {a : ℝ} (ha : 0< a) (k : ℕ) :
    (∑ j ∈ Finset.range k, 1/(a+6*(j:ℝ))^2) ≤ 1/a^2+1/(6*a) := by
  cases k with
  | zero => simp; positivity
  | succ k =>
    rw [Finset.sum_range_succ']
    push_cast
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have h := shifted_sum ha k
    have hz : 0≤ 1/(6*(a+6*(k:ℝ))) := by positivity
    linarith
end A287299AnalyticFarSums
end

section
-- AnalyticFarProgressions
namespace A287299AnalyticFarProgressions
open A287299AnalyticFarSums
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem progression_stats {s : Finset ℕ} {a z : ℕ} (ha : 0< a)
    (hs : ∀ q∈s, a≤ q ∧ q≤ z ∧ q%6=a%6) :
    (s.card:ℝ)≤ (z:ℝ)/6+1 ∧
    (∑ q∈s, (1:ℝ)/(q:ℝ)^2)≤ 1/(a:ℝ)^2+1/(6*(a:ℝ)) := by
  let f (q : ℕ) := (q-a)/6
  have shape (q : ℕ) (hq : q∈s) : q=a+6*f q := by
    have hh := hs q hq
    unfold f
    omega
  have hf : Set.InjOn f s := by
    intro q hq r hr he
    have hq' := shape q hq
    have hr' := shape r hr
    omega
  have hsub : s.image f ⊆ Finset.range (z/6+1) := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    have hh := (hs q hq).2.1
    apply Finset.mem_range.mpr
    unfold f
    omega
  have hc : s.card ≤ z/6+1 := by
    calc
      _ = (s.image f).card := (Finset.card_image_of_injOn hf).symm
      _ ≤ (Finset.range (z/6+1)).card := Finset.card_le_card hsub
      _ = _ := Finset.card_range _
  constructor
  · have h : ((z/6:ℕ):ℝ)*6≤ (z:ℝ) := by exact_mod_cast Nat.div_mul_le_self z 6
    have hc' : (s.card:ℝ)≤ ((z/6:ℕ):ℝ)+1 := by exact_mod_cast hc
    linarith
  · calc
      _ = ∑ i∈s.image f, (1:ℝ)/((a:ℝ)+6*(i:ℝ))^2 := by
        rw [Finset.sum_image hf]
        apply Finset.sum_congr rfl
        intro q hq
        have hcast : (q:ℝ)=(a:ℝ)+6*(f q:ℝ) := by exact_mod_cast shape q hq
        rw [hcast]
      _ ≤ ∑ i∈Finset.range (z/6+1), (1:ℝ)/((a:ℝ)+6*(i:ℝ))^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := reciprocal_sum (by exact_mod_cast ha) _

set_option maxHeartbeats 0 in
theorem lower_progression_stats {s : Finset ℕ} {r z : ℕ} {y : ℝ} (hy : 0< y)
    (hs : ∀ q∈s, y≤ (q:ℝ) ∧ q≤ z ∧ q%6=r) :
    (s.card:ℝ)≤ (z:ℝ)/6+1 ∧ (∑ q∈s, (1:ℝ)/(q:ℝ)^2)≤ 1/y^2+1/(6*y) := by
  classical
  by_cases hn : s.Nonempty
  · let a := s.min' hn
    have ha := s.min'_mem hn
    have hyA := (hs a ha).1
    have hs' (q : ℕ) (hq : q∈s) : a≤ q ∧ q≤ z ∧ q%6=a%6 :=
      ⟨s.min'_le q hq,(hs q hq).2.1,(hs q hq).2.2.trans (hs a ha).2.2.symm⟩
    have haR : 0< (a:ℝ) := hy.trans_le hyA
    have h := progression_stats (show 0< a by exact_mod_cast haR) hs'
    refine ⟨h.1,h.2.trans ?_⟩
    have hh : y^2≤ (a:ℝ)^2 := by gcongr
    have hha : 6*y≤ 6*(a:ℝ) := by linarith
    exact add_le_add (one_div_le_one_div_of_le (by positivity) hh)
      (one_div_le_one_div_of_le (by positivity) hha)
  · have h : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    constructor <;> simp [h] <;> positivity

end A287299AnalyticFarProgressions
end

section
-- AnalyticFarWeighted
namespace A287299AnalyticFarWeighted
open A287299AnalyticFarProgressions
open scoped BigOperators
theorem residue {q : ℕ} (h : q.Prime) (hq : 5≤ q) : q%6=1 ∨ q%6=5 := by
  have ho := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two h (by omega))
  have h3 : q%3≠0 := by
    intro he
    have hh := (h.dvd_iff_eq (by decide : 3≠1)).mp (Nat.dvd_iff_mod_eq_zero.mpr he)
    omega
  omega
end A287299AnalyticFarWeighted
end

section
-- AnalyticFarScreen
namespace A287299AnalyticFarScreen
open A287299AnalyticPartition
open A287299AnalyticFarWeighted
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def qFar (n x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun q =>
    q.Prime ∧ q≠2 ∧ (q≤ 1009 ∨ q^6≤ n) ∧ far n x q
set_option maxHeartbeats 0 in
theorem upper_q {n x q : ℕ} (hx : 10^6≤ x) (hn : n≤ (x+1)^3+2)
    (hq : q≤ 1009 ∨ q^6≤ n) :
    (q:ℝ)≤ ((101:ℝ)/100)*Real.sqrt x := by
  have hxR : (10:ℝ)^6≤ (x:ℝ) := by exact_mod_cast hx
  rcases hq with hq|hq
  · have hl : (1000:ℝ)≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num at hxR ⊢; linarith)
    have hq' : (q:ℝ)≤ 1009 := by exact_mod_cast hq
    linarith
  · have hs : q^2≤ x+1 := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show x+2≤ q^2 by omega) 3
      rw [←pow_mul] at hh
      norm_num at hh
      nlinarith
    have ht : (q:ℝ)^2≤ (x:ℝ)+1 := by exact_mod_cast hs
    have hh : ((101:ℝ)/100)*Real.sqrt x ≥ 0 := by positivity
    have hw : (Real.sqrt x)^2=(x:ℝ) := Real.sq_sqrt (by positivity)
    have heq : (((101:ℝ)/100)*Real.sqrt x)^2=((10201:ℝ)/10000)*(x:ℝ) := by
      rw [mul_pow,hw]
      norm_num
    have hqz : (q:ℝ)^2 ≤ (((101:ℝ)/100)*Real.sqrt x)^2 := by rw [heq]; linarith
    nlinarith
end A287299AnalyticFarScreen
end

section
-- AnalyticTailBridge
namespace A287299AnalyticTailBridge
open A287299AnalyticPartition

set_option maxHeartbeats 0 in
noncomputable def scale (x : ℕ) : ℝ := x/(2*Real.log x)
set_option maxHeartbeats 0 in
theorem cube_bracket {n : ℕ} (hn : 10^18+3≤ n) :
    ∃ x : ℕ, 10^6≤ x ∧ x^3+3≤ n ∧ n≤ (x+1)^3+2 := by
  let R (x : ℕ) := n≤ (x+1)^3+2
  have hhN : n+1≤ (n+1)^3 := by
    have hh : 1≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
    calc
      n+1 = (n+1)*1 := by simp
      _ ≤ (n+1)*(n+1)^2 := Nat.mul_le_mul_left _ hh
      _ = (n+1)^3 := by ring
  have he : ∃ x, R x := ⟨n,by unfold R; omega⟩
  let x := Nat.find he
  have hh : n≤ (x+1)^3+2 := Nat.find_spec he
  have hx : 10^6≤ x := by
    by_contra! h
    have hu := Nat.pow_le_pow_left (show x+1≤ 1000000 by omega) 3
    norm_num at hu hn
    omega
  have hh' : ¬R (x-1) := Nat.find_min he (by omega)
  change ¬n≤ (x-1+1)^3+2 at hh'
  rw [show x-1+1=x by omega] at hh'
  exact ⟨x,hx,by omega,hh⟩
end A287299AnalyticTailBridge
end

section
-- AnalyticAPClasses
open scoped BigOperators
namespace A287299AnalyticAP
open A287299AnalyticPartition A287299AnalyticTailBridge

set_option maxHeartbeats 0 in
def ap (x m a : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter fun p => p.Prime ∧ p%m=a

set_option maxHeartbeats 0 in
def classes (q n : ℕ) : Finset ℕ :=
  (Finset.range (4*q^2)).filter fun a => a%4=3 ∧ a^3%q^2=n%q^2

set_option maxHeartbeats 0 in
def roots (q : ℕ) : ℕ := if q%3=2 then 1 else 3
set_option maxHeartbeats 0 in
theorem coprime4 {q : ℕ} (hq : q.Prime) (h2 : q≠2) : (4:ℕ).Coprime (q^2) := by
  have h : ¬q∣2 := fun hd => h2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  have h' := (hq.coprime_iff_not_dvd.mpr h).symm.pow 2 2
  exact h'

set_option maxHeartbeats 0 in
theorem root_not_dvd {p q n : ℕ} (h : ¬q∣n) (hp : p^3 ≡ n [MOD q^2]) : ¬q∣p := by
  intro hd
  have H := (hp.of_dvd (dvd_pow_self q (by decide))).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_pow_self p (by decide))))
  exact h (Nat.modEq_zero_iff_dvd.mp H)

set_option maxHeartbeats 0 in
theorem classes_large {q n : ℕ} (hq : q.Prime) (h5 : 5≤ q) (hn : ¬q∣n) :
    (classes q n).card≤ roots q := by
  letI : Fact q.Prime := ⟨hq⟩
  let R := Polynomial.nthRootsFinset 3 (n : ZMod q)
  have hc : (classes q n).card ≤ R.card := by
    refine Finset.card_le_card_of_injOn (fun a : ℕ => (a:ZMod q)) ?_ ?_
    · intro a ha
      have hw : a^3 ≡ n [MOD q^2] := (Finset.mem_filter.mp (show a∈classes q n from ha)).2.2
      apply (Polynomial.mem_nthRootsFinset (by decide : 0< 3) _).mpr
      rw [←Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hw.of_dvd (dvd_pow_self q (by decide)))
    · intro a ha b hb he
      obtain ⟨ha',h4a,hw⟩ := Finset.mem_filter.mp (show a∈classes q n from ha)
      obtain ⟨hb',h4b,hv⟩ := Finset.mem_filter.mp (show b∈classes q n from hb)
      have hd : ¬q∣3 := fun hd => by have := Nat.le_of_dvd (by decide : 0< 3) hd; omega
      have hq2 := A287299CubicScreens.lift_unique_nat hq hd (root_not_dvd hn hw)
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) hw hv
      have E := (Nat.modEq_and_modEq_iff_modEq_mul (coprime4 hq (by omega))).mp
        ⟨h4a.trans h4b.symm,hq2⟩
      change a%(4*q^2)=b%(4*q^2) at E
      exact (Nat.mod_eq_of_lt (Finset.mem_range.mp ha')).symm.trans
        (E.trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hb')))
  exact hc.trans (A287299CubicScreens.root_count (n:ZMod q))
set_option maxHeartbeats 0 in
theorem totient_four_sq {q : ℕ} (hq : q.Prime) (h2 : q≠2) :
    (4*q^2).totient=2*(q*(q-1)) := by
  rw [Nat.totient_mul (coprime4 hq h2),Nat.totient_prime_pow hq (by decide : 0< 2)]
  norm_num
  left; decide

end A287299AnalyticAP
end

section
-- SieveAPSetup
namespace A287299SieveAP
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def density : ArithmeticFunction ℝ :=
  ⟨fun d => ((d:ℝ)⁻¹), by simp⟩

set_option maxHeartbeats 0 in
theorem density_mul : density.IsMultiplicative := by
  constructor
  · norm_num [density]
  · intro l r _
    change (↑(l*r):ℝ)⁻¹ = (l:ℝ)⁻¹*(r:ℝ)⁻¹
    rw [Nat.cast_mul,mul_inv]

set_option maxHeartbeats 0 in
noncomputable def sieve (X m a P : ℕ) (hP : Squarefree P) : BoundingSieve where
  support := raw X m a
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := by simp
  totalMass := (X:ℝ)/m
  nu := density
  nu_mult := density_mul
  nu_pos_of_prime := by
    intro p hp _
    change 0< (p:ℝ)⁻¹
    have H : 0< (p:ℝ) := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp _
    change (p:ℝ)⁻¹< 1
    have H : 1< (p:ℝ) := by exact_mod_cast hp.one_lt
    rw [←one_div]
    exact (div_lt_iff₀ (by linarith)).mpr (by simpa using H)

set_option maxHeartbeats 0 in
theorem sieve_rem {X m a P d : ℕ} (hP : Squarefree P) (hm : 0< m) (ha : a< m)
    (hc : m.Coprime P) (hD : d∣P) :
    |(sieve X m a P hP).rem d| ≤ 1 := by
  have hd : 0< d := by
    by_contra! h
    have hz : d=0 := by omega
    subst d
    exact hP.ne_zero (by simpa using hD)
  have hc' : m.Coprime d := hc.coprime_dvd_right hD
  have H := progression_sieve_error (X:=X) hm hd ha hc'
  have Hs : (sieve X m a P hP).multSum d =
      (((raw X m a).filter fun n => d∣n).card:ℝ) := by
    simp [BoundingSieve.multSum, sieve]
  rw [BoundingSieve.rem,Hs]
  convert H using 2
  change _ - (d:ℝ)⁻¹*((X:ℝ)/m) = _
  simp only [div_eq_mul_inv,mul_inv]
  ring

set_option maxHeartbeats 0 in
theorem card_primeAP_le_raw {x m a : ℕ} (hm : 0< m) (ha : a< m) :
    ((A287299AnalyticAP.ap x m a).card:ℝ) ≤ (x:ℝ)/m+1 := by
  have hCard : (A287299AnalyticAP.ap x m a).card ≤ (raw (x+1) m a).card := by
    refine Finset.card_le_card ?_
    intro p hp
    simp only [A287299AnalyticAP.ap,Finset.mem_filter,Finset.mem_range] at hp
    exact mem_raw.mpr ⟨hp.1,hp.2.2⟩
  have hU : (raw (x+1) m a).card ≤ x/m+1 := by
    rw [card_raw hm ha]
    have hR := Nat.mod_add_div x m
    by_cases hr : x%m+1< m
    · have hDiv : (x+1)/m=x/m := by
        have h1 : x+1=m*(x/m)+(x%m+1) := by omega
        calc
          _ = (m*(x/m)+(x%m+1))/m := congrArg (· / m) h1
          _ = x/m := by rw [Nat.mul_add_div hm,Nat.div_eq_of_lt hr,add_zero]
      rw [hDiv]
      split <;> omega
    · have hmod := Nat.mod_lt x hm
      have hEq : x+1=m*(x/m+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      have hDiv : (x+1)/m=x/m+1 := calc
        _ = (m*(x/m+1))/m := by rw [hEq]
        _ = x/m+1 := Nat.mul_div_cancel_left _ hm
      have hMod : (x+1)%m=0 := by rw [hEq,Nat.mul_mod_right]
      rw [hDiv,hMod]
      simp
  have hQ : ((x/m:ℕ):ℝ) ≤ (x:ℝ)/m := by
    apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
    exact_mod_cast Nat.div_mul_le_self x m
  have hc : ((A287299AnalyticAP.ap x m a).card:ℝ) ≤ ((x/m:ℕ):ℝ)+1 := by
    exact_mod_cast hCard.trans hU
  linarith

end A287299SieveAP
end

section
-- SieveWeightDual
namespace A287299SieveAP
open scoped BigOperators ArithmeticFunction.Moebius
open Finset Nat

set_option maxHeartbeats 0 in
theorem sum_complement {P l : ℕ} (hP : P≠0) (hl : l∣P) (f : ℕ→ℝ) :
    (∑ d∈P.divisors, if l∣d then f (P/d) else 0) = ∑ d∈(P/l).divisors, f d := by
  classical
  rw [←Finset.sum_filter]
  refine Finset.sum_bij (fun d _ => P/d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    have dd := (Finset.mem_filter.mp hd).2
    have dp := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hld := Nat.mul_div_cancel' dd
    have hp := Nat.mul_div_cancel' dp
    have hl0 := (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl))
    have hE : P/l=(d/l)*(P/d) := by
      calc
        _ = (l*((d/l)*(P/d)))/l := by
          congr 1
          rw [←mul_assoc,hld,hp]
        _ = _ := Nat.mul_div_cancel_left _ hl0
    exact Nat.mem_divisors.mpr ⟨by rw [hE]; exact dvd_mul_left _ _, ne_zero_of_dvd_ne_zero hP (Nat.div_dvd_of_dvd hl)⟩
  · intro d hd e he hh
    have dp := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have ep := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    have HE := congrArg (fun j => P/j) hh
    rwa [Nat.div_div_self dp hP,Nat.div_div_self ep hP] at HE
  · intro d hd
    have dd := (Nat.mem_divisors.mp hd).1
    have dp := dd.trans (Nat.div_dvd_of_dvd hl)
    have hmul := (Nat.dvd_div_iff_mul_dvd hl).mp dd
    refine ⟨P/d,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dp,hP⟩,?_⟩,Nat.div_div_self dp hP⟩
    exact (Nat.dvd_div_iff_mul_dvd dp).mpr (by simpa [mul_comm] using hmul)

set_option maxHeartbeats 0 in
noncomputable def reverseM (P : ℕ) (Y : ℕ→ℝ) (k : ℕ) : ℝ :=
  ∑ r∈k.divisorsAntidiagonal, (μ r.1:ℝ)*Y (P/r.2)

set_option maxHeartbeats 0 in
theorem reverseM_sum {P} (Y : ℕ→ℝ) (k : ℕ) (hk : 0< k) :
    ∑ d∈k.divisors, reverseM P Y d = Y (P/k) := by
  exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=reverseM P Y) (g:=fun t => Y (P/t))).mpr (fun _ _ => rfl) k hk

set_option maxHeartbeats 0 in
theorem reverseM_multiples {P l : ℕ} (hP : P≠0) (hl : l∣P) (Y : ℕ→ℝ) :
    (∑ d∈P.divisors, if l∣d then reverseM P Y (P/d) else 0) = Y l := by
  rw [sum_complement hP hl]
  rw [reverseM_sum Y _ (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP (Nat.div_dvd_of_dvd hl)))]
  rw [Nat.div_div_self hl hP]

set_option maxHeartbeats 0 in
noncomputable def normalization (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d∈s.prodPrimes.divisors, if d≤ z then s.selbergTerms d else 0

set_option maxHeartbeats 0 in
theorem norm_pos (s : BoundingSieve) {z : ℕ} (hz : 1≤ z) : 0< normalization s z := by
  have h1 : 1∈s.prodPrimes.divisors := by simp [s.prodPrimes_ne_zero]
  have hPos : 0< s.selbergTerms 1 := s.selbergTerms_pos (one_dvd _)
  have hlo : s.selbergTerms 1≤ normalization s z := by
    unfold normalization
    have H := Finset.single_le_sum (s:=s.prodPrimes.divisors)
      (f:=fun d => if d≤ z then s.selbergTerms d else 0)
      (fun d hd => by split; exact (s.selbergTerms_pos (Nat.mem_divisors.mp hd).1).le; exact le_rfl) h1
    simpa [hz] using H
  exact lt_of_lt_of_le hPos hlo

set_option maxHeartbeats 0 in
noncomputable def dualY (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d≤ z then (μ d:ℝ)*s.selbergTerms d/normalization s z else 0

set_option maxHeartbeats 0 in
noncomputable def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  reverseM s.prodPrimes (dualY s z) (s.prodPrimes/d) / s.nu d

set_option maxHeartbeats 0 in
theorem optimalWeight_dual (s : BoundingSieve) (z l : ℕ) (hl : l∣s.prodPrimes) :
    (∑ d∈s.prodPrimes.divisors, if l∣d then s.nu d*optimalWeight s z d else 0) = dualY s z l := by
  calc
    _ = ∑ d∈s.prodPrimes.divisors, if l∣d then reverseM s.prodPrimes (dualY s z) (s.prodPrimes/d) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      split
      · unfold optimalWeight
        rw [mul_div_cancel₀ _ (s.nu_ne_zero (Nat.mem_divisors.mp hd).1)]
      · rfl
    _ = _ := reverseM_multiples s.prodPrimes_ne_zero hl _

set_option maxHeartbeats 0 in
theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1≤ z) :
    optimalWeight s z 1=1 := by
  unfold optimalWeight
  rw [Nat.div_one,s.nu_mult.map_one,div_one,reverseM]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a:ℝ)*dualY s z (s.prodPrimes/b))]
  have H := norm_pos s hz
  calc
    _ = ∑ d∈s.prodPrimes.divisors, (if d≤ z then s.selbergTerms d else 0)/normalization s z := by
      apply Finset.sum_congr rfl
      intro d hd
      have hD := (Nat.mem_divisors.mp hd).1
      rw [Nat.div_div_self hD s.prodPrimes_ne_zero]
      have hsq : (μ d:ℝ)^2=1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hD)
      unfold dualY
      split <;> (first | rw [zero_div,mul_zero] | rw [←mul_div_assoc,←mul_assoc,←pow_two,hsq,one_mul])
    _ = _ := by
      simp only [div_eq_mul_inv, ←Finset.sum_mul]
      exact mul_inv_cancel₀ H.ne'

set_option maxHeartbeats 0 in
theorem optimal_main (s : BoundingSieve) {z : ℕ} (hz : 1≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) = (normalization s z)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have H := norm_pos s hz
  calc
    _ = ∑ l∈s.prodPrimes.divisors, (if l≤ z then s.selbergTerms l else 0)/(normalization s z)^2 := by
      apply Finset.sum_congr rfl
      intro l hl
      have hd := (Nat.mem_divisors.mp hl).1
      rw [optimalWeight_dual s z l hd]
      have hsq : (μ l:ℝ)^2=1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)
      unfold dualY
      split
      · have hp := (s.selbergTerms_pos hd).ne'
        rw [div_pow,mul_pow,hsq,one_mul]
        field_simp
      · simp
    _ = _ := by
      simp only [div_eq_mul_inv, ←Finset.sum_mul]
      change normalization s z*(normalization s z ^ 2)⁻¹=_
      field_simp

set_option maxHeartbeats 0 in
theorem optimalWeight_support (s : BoundingSieve) {z d : ℕ} (hd : d∣s.prodPrimes) (h : z< d) :
    optimalWeight s z d=0 := by
  unfold optimalWeight
  have hZ : reverseM s.prodPrimes (dualY s z) (s.prodPrimes/d)=0 := by
    unfold reverseM
    apply Finset.sum_eq_zero
    intro i hi
    have hI : i.2 ∣ s.prodPrimes/d := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hi)).1
    have hA := (Nat.dvd_div_iff_mul_dvd hd).mp hI
    have hB := hI.trans (Nat.div_dvd_of_dvd hd)
    have hc : d∣s.prodPrimes/i.2 :=
      (Nat.dvd_div_iff_mul_dvd hB).mpr (by simpa [mul_comm] using hA)
    have hm := Nat.le_of_dvd (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero
      (Nat.div_dvd_of_dvd hB))) hc
    simp [dualY,show ¬s.prodPrimes/i.2≤ z by omega]
  rw [hZ,zero_div]

end A287299SieveAP
end

section
-- SieveWeightBound
namespace A287299SieveAP
open scoped BigOperators ArithmeticFunction.Moebius
open Finset Nat

set_option maxHeartbeats 0 in
def truncMultiples (P d z : ℕ) : Finset ℕ :=
  (P/d).divisors.filter fun a => d*a≤ z

set_option maxHeartbeats 0 in
theorem packed_selberg {s : BoundingSieve} {d z : ℕ} (hd : d∣s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
      (∑ a∈truncMultiples s.prodPrimes d z,s.selbergTerms a) ≤ normalization s z := by
  let P := s.prodPrimes
  let T := truncMultiples P d z
  let F : ℕ×ℕ → ℕ := fun w => w.1*w.2
  have hP : P≠0 := s.prodPrimes_ne_zero
  have he : d*(P/d)=P := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (P/d) := by
    apply Nat.coprime_of_squarefree_mul
    rw [he]
    exact s.prodPrimes_squarefree
  have hT (a : ℕ) (h : a∈T) : a∣P/d ∧ d*a≤ z := by
    exact ⟨(Nat.mem_divisors.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
  have hsub : ((d.divisors ×ˢ T).image F) ⊆ P.divisors.filter (·≤ z) := by
    intro w hw
    obtain ⟨⟨b,a⟩,hab,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hb,ha⟩ := Finset.mem_product.mp hab
    have H := Nat.mul_dvd_mul (Nat.mem_divisors.mp hb).1 (hT a ha).1
    rw [he] at H
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨H,hP⟩,
      (Nat.mul_le_mul_right a (Nat.le_of_dvd (by exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
        (Nat.mem_divisors.mp hb).1)).trans (hT a ha).2⟩
  have hInj : Set.InjOn F ↑(d.divisors ×ˢ T) := by
    intro U hU V hV hEq
    obtain ⟨hU1,hU2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hU)
    obtain ⟨hV1,hV2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hV)
    have h1 := (Nat.mem_divisors.mp hU1).1
    have h2 := (Nat.mem_divisors.mp hV1).1
    have hU' := (hT _ hU2).1
    have hV' := (hT _ hV2).1
    change U.1*U.2=V.1*V.2 at hEq
    have hUV : U.1∣V.1 := ((hcop.coprime_dvd_left h1).coprime_dvd_right hV').dvd_of_dvd_mul_right
      (hEq ▸ dvd_mul_right _ _)
    have hVU : V.1∣U.1 := ((hcop.coprime_dvd_left h2).coprime_dvd_right hU').dvd_of_dvd_mul_right
      (hEq.symm ▸ dvd_mul_right _ _)
    have hx := Nat.dvd_antisymm hUV hVU
    have hy := Nat.mul_left_cancel (Nat.pos_of_mem_divisors hV1) (hx ▸ hEq)
    exact Prod.ext hx hy
  have hf : (∑ i∈d.divisors,s.selbergTerms i) = s.selbergTerms d/s.nu d := by
    rw [div_eq_mul_inv,←s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd,
      ←Finset.sum_filter,Nat.divisors_filter_dvd_of_dvd hP hd]
  rw [←hf]
  calc
    _ = ∑ b∈d.divisors,∑ a∈T,s.selbergTerms b*s.selbergTerms a := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl
    _ = ∑ w∈d.divisors ×ˢ T, s.selbergTerms (F w) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro a ha
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        ((hcop.coprime_dvd_left (Nat.mem_divisors.mp hb).1).coprime_dvd_right (hT a ha).1)).symm
    _ = ∑ c∈(d.divisors ×ˢ T).image F,s.selbergTerms c := (Finset.sum_image hInj).symm
    _ ≤ _ := by
      unfold normalization
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun r hr _ => (s.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1).le)

set_option maxHeartbeats 0 in
theorem opt_abs_le_one {s : BoundingSieve} {z d : ℕ} (hz : 1≤ z) (hd : d∣s.prodPrimes) :
    |optimalWeight s z d|≤1 := by
  let P := s.prodPrimes
  have hP : P≠0 := s.prodPrimes_ne_zero
  have hν : 0< s.nu d := s.nu_pos_of_dvd_prodPrimes hd
  have hG := norm_pos s hz
  have he : d*(P/d)=P := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (P/d) := by
    apply Nat.coprime_of_squarefree_mul
    rw [he]
    exact s.prodPrimes_squarefree
  unfold optimalWeight reverseM
  rw [abs_div,abs_of_pos hν]
  apply (div_le_iff₀ hν).mpr
  rw [one_mul,Nat.sum_divisorsAntidiagonal (fun a b => (μ a:ℝ)*dualY s z (P/b))]
  have H := Finset.abs_sum_le_sum_abs (fun a : ℕ => (μ a:ℝ)*dualY s z (P/(P/d/a))) (P/d).divisors
  refine H.trans ?_
  have HB : (∑ a∈(P/d).divisors, |(μ a:ℝ)*dualY s z (P/(P/d/a))|) ≤
      (s.selbergTerms d*(∑ a∈truncMultiples P d z,s.selbergTerms a))/normalization s z := by
    simp only [truncMultiples,Finset.sum_filter,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    have haD := (Nat.mem_divisors.mp ha).1
    have hab := (Nat.dvd_div_iff_mul_dvd hd).mp haD
    rw [Nat.div_div_eq_div_mul,Nat.div_div_self hab hP]
    have hA := (s.selbergTerms_pos hab).le
    have hc := hcop.coprime_dvd_right haD
    have hm : |(μ a:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=a)
    have hm2 : |(μ (d*a):ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d*a)
    unfold dualY
    by_cases h : d*a≤ z
    · simp only [h,ite_true,abs_mul,abs_inv,abs_of_pos hG,abs_of_nonneg hA,div_eq_mul_inv,
        ←s.selbergTerms_isMultiplicative.map_mul_of_coprime hc]
      have hB := mul_le_mul_of_nonneg_right hm2 hA
      have hC := mul_le_mul_of_nonneg_right hm (mul_nonneg (abs_nonneg (μ (d*a):ℝ)) hA)
      have hD := mul_le_mul_of_nonneg_right (show |(μ a:ℝ)| *(|(μ (d*a):ℝ)| *s.selbergTerms (d*a)) ≤
          s.selbergTerms (d*a) by linarith) (show 0≤ (normalization s z)⁻¹ by positivity)
      nlinarith
    · simp [h]
  refine HB.trans ?_
  apply (div_le_iff₀ hG).mpr
  have H' := packed_selberg (z:=z) (s:=s) hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hν] at H'
  simpa [mul_comm] using H'

end A287299SieveAP
end

section
-- SieveWeightError
namespace A287299SieveAP
open scoped BigOperators ArithmeticFunction.Moebius
open Finset Nat

set_option maxHeartbeats 0 in
theorem sum_lcm_over {P : ℕ} (f : ℕ→ℕ→ℝ) :
    (∑ d∈P.divisors,∑ a∈d.divisors,∑ b∈d.divisors,
      if d=a.lcm b then f a b else 0) = ∑ a∈P.divisors,∑ b∈P.divisors,f a b := by
  calc
    _ = ∑ d∈P.divisors,∑ a∈P.divisors,∑ b∈P.divisors,
        if d=a.lcm b then f a b else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [mem_divisors] at hd
      suffices ∀ a b, (a∣d ∧ b∣d ∧ d=a.lcm b) = (d=a.lcm b) by
        simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, Finset.sum_filter, ite_sum_zero, ← ite_and, this]
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      exact Finset.sum_ite_eq_of_mem' _ _ (fun _ => f a b)
        (Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr ⟨(Nat.mem_divisors.mp ha).1,
          (Nat.mem_divisors.mp hb).1⟩,(Nat.mem_divisors.mp ha).2⟩)

set_option maxHeartbeats 0 in
theorem lambda_abs_sum {P : ℕ} (w : ℕ→ℝ) :
    ∑ d∈P.divisors, |BoundingSieve.lambdaSquared w d| ≤ (∑ d∈P.divisors, |w d|)^2 := by
  calc
    _ ≤ ∑ d∈P.divisors,∑ a∈d.divisors,∑ b∈d.divisors,
        if d=a.lcm b then |w a| * |w b| else 0 := by
      apply Finset.sum_le_sum
      intro d _
      unfold BoundingSieve.lambdaSquared
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro a _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro b _
      split <;> simp [abs_mul]
    _ = _ := by
      rw [sum_lcm_over,sq,Finset.sum_mul]
      simp_rw [Finset.mul_sum]

set_option maxHeartbeats 0 in
theorem sum_weight_abs_le (s : BoundingSieve) {z : ℕ} (hz : 1≤ z) :
    ∑ d∈s.prodPrimes.divisors, |optimalWeight s z d| ≤ z := by
  let T := s.prodPrimes.divisors.filter (·≤ z)
  have he : (∑ d∈s.prodPrimes.divisors, |optimalWeight s z d|) =
      ∑ d∈T, |optimalWeight s z d| := by
    unfold T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d≤ z
    · simp [h]
    · simp [h,optimalWeight_support s (Nat.mem_divisors.mp hd).1 (by omega : z< d)]
  have hs : T⊆Finset.Icc 1 z := by
    intro d hd
    obtain ⟨hh,hle⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hh,hle⟩
  have hc : T.card≤ z := by
    have hh := Finset.card_le_card hs
    rwa [Nat.card_Icc,add_tsub_cancel_right] at hh
  rw [he]
  calc
    _ ≤ ∑ _∈T,(1:ℝ) :=
      Finset.sum_le_sum (fun d hd => opt_abs_le_one hz (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1)
    _ = (T.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hc

set_option maxHeartbeats 0 in
theorem optimal_error {s : BoundingSieve} {z : ℕ} (hz : 1≤ z)
    (hR : ∀ d, d∣s.prodPrimes → |s.rem d|≤1) :
    s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) ≤ (z:ℝ)^2 := by
  unfold BoundingSieve.errSum
  calc
    _ ≤ ∑ d∈s.prodPrimes.divisors, |BoundingSieve.lambdaSquared (optimalWeight s z) d| := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_of_le_one_right (abs_nonneg _) (hR _ (Nat.mem_divisors.mp hd).1)
    _ ≤ _ := (lambda_abs_sum _).trans (by
      have h := sum_weight_abs_le s hz
      have hs : 0≤∑ d∈s.prodPrimes.divisors, |optimalWeight s z d| := by positivity
      gcongr)

set_option maxHeartbeats 0 in
theorem optimal_sieve {s : BoundingSieve} {z : ℕ} (hz : 1≤ z)
    (hR : ∀ d, d∣s.prodPrimes → |s.rem d|≤1) :
    s.siftedSum ≤ s.totalMass/normalization s z + (z:ℝ)^2 := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [optimal_main s hz,←div_eq_mul_inv] at h
  exact h.trans (add_le_add_right (optimal_error hz hR) _)

end A287299SieveAP
end

section
-- SieveEulerBound
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat

set_option maxHeartbeats 0 in
noncomputable def recipHom : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' := by intros; simp [Nat.cast_mul,mul_comm]

set_option maxHeartbeats 0 in
noncomputable def eulerMass (S : Finset ℕ) : ℝ :=
  ∏ p∈S, (1-(p:ℝ)⁻¹)⁻¹

set_option maxHeartbeats 0 in
theorem finite_euler_bound {S T : Finset ℕ} (hS : ∀ p∈S,p.Prime)
    (hT : ∀ n∈T,n≠0 ∧ n.primeFactors ⊆ S) :
    ∑ n∈T, (n:ℝ)⁻¹ ≤ eulerMass S := by
  classical
  have H := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f:=recipHom)
    (fun {p} hp => by
      change ‖(p:ℝ)⁻¹‖< 1
      have hR : (1:ℝ)< p := by exact_mod_cast hp.one_lt
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←one_div]
      exact (div_lt_iff₀ (by linarith)).mpr (by simpa using hR)) S
  let f : T → Nat.factoredNumbers S := fun u =>
    ⟨u.1,Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr (hT _ u.2)⟩
  have hI : Function.Injective f := by
    intro a b h
    exact Subtype.val_injective (congrArg (fun u : Nat.factoredNumbers S => u.val) h)
  let U := T.attach.image f
  have hSum := H.2.summable.sum_le_tsum U (fun b _ => by change 0≤ (b.1:ℝ)⁻¹; positivity)
  have he : (∑' u : Nat.factoredNumbers S, recipHom (u:ℕ))=eulerMass S := by
    rw [H.2.tsum_eq]
    unfold eulerMass
    rw [Finset.filter_true_of_mem hS]
    rfl
  rw [he] at hSum
  unfold U at hSum
  rw [Finset.sum_image hI.injOn] at hSum
  change (∑ n∈T.attach, (n.1:ℝ)⁻¹)≤ _ at hSum
  rwa [Finset.sum_attach T (fun n : ℕ => (n:ℝ)⁻¹)] at hSum

set_option maxHeartbeats 0 in
def radical (n : ℕ) : ℕ := ∏ p∈n.primeFactors,p

set_option maxHeartbeats 0 in
theorem radical_dvd (n : ℕ) : radical n∣n := Nat.prod_primeFactors_dvd n
set_option maxHeartbeats 0 in
theorem rad_primeFactors (n : ℕ) : (radical n).primeFactors=n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

set_option maxHeartbeats 0 in
theorem selberg_terms_euler {X m a P d : ℕ} (hP : Squarefree P) :
    (sieve X m a P hP).selbergTerms d = (d:ℝ)⁻¹ * eulerMass d.primeFactors := by
  rw [BoundingSieve.selbergTerms_apply]
  rfl

set_option maxHeartbeats 0 in
theorem radical_fiber_euler {X m a P d : ℕ} (hP : Squarefree P) (hd : d≠0)
    {T : Finset ℕ} (hT : ∀ n∈T, n≠0 ∧ radical n=d) :
    ∑ n∈T,(n:ℝ)⁻¹ ≤ (sieve X m a P hP).selbergTerms d := by
  have hdR : (0:ℝ)< d := by exact_mod_cast Nat.pos_of_ne_zero hd
  let U := T.image (· / d)
  have hFun (n : ℕ) (hn : n∈T) : d∣n := (hT n hn).2 ▸ radical_dvd n
  have hI : Set.InjOn (· / d) ↑T := by
    intro n hn k hk he
    exact (Nat.div_left_inj (hFun n hn) (hFun k hk)).mp he
  have hU (v : ℕ) (hv : v∈U) : v≠0 ∧ v.primeFactors ⊆ d.primeFactors := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    have hN := (hT n hn).1
    have hV := Nat.div_dvd_of_dvd (hFun n hn)
    refine ⟨ne_zero_of_dvd_ne_zero hN hV,?_⟩
    have hE : n.primeFactors=d.primeFactors := (rad_primeFactors n).symm.trans (congrArg Nat.primeFactors (hT n hn).2)
    exact (Nat.primeFactors_mono hV hN).trans (hE.subset)
  have HE := finite_euler_bound (fun p hp => Nat.prime_of_mem_primeFactors hp) hU
  have hMul := mul_le_mul_of_nonneg_left HE (show 0≤ (d:ℝ)⁻¹ by positivity)
  rw [Finset.mul_sum] at hMul
  change (∑ v∈U, (d:ℝ)⁻¹*(v:ℝ)⁻¹) ≤ _ at hMul
  unfold U at hMul
  rw [Finset.sum_image hI] at hMul
  rw [selberg_terms_euler]
  refine le_trans (le_of_eq ?_) hMul
  apply Finset.sum_congr rfl
  intro n hn
  rw [←mul_inv,←Nat.cast_mul,Nat.mul_div_cancel' (hFun n hn)]

end A287299SieveAP
end

section
-- AnalyticAPHead
open scoped BigOperators
namespace A287299AnalyticAP
open A287299AnalyticPartition A287299AnalyticTailBridge

set_option maxHeartbeats 0 in
theorem bases_ap {n x : ℕ} (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    bases n = ap x 4 3 := by
  ext p
  simp only [bases,ap,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨_,hP,h4,hc⟩
    refine ⟨?_,hP,h4⟩
    by_contra! h
    have H := Nat.pow_le_pow_left h 3
    omega
  · rintro ⟨hp,hP,h4⟩
    have H := Nat.pow_le_pow_left (show p≤ x by omega) 3
    have hx : x≤ x^3 := by nlinarith [Nat.zero_le (x*(x+1)*(x-1)),Nat.sub_add_cancel (show 1≤ x by omega)]
    exact ⟨by omega,hP,h4,by omega⟩
end A287299AnalyticAP
end

section
-- SieveCoprimeHarmonic
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat

set_option maxHeartbeats 0 in
def coprimeRange (Z m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter fun n => n.Coprime m

set_option maxHeartbeats 0 in
theorem mem_coprimeRange {Z m n : ℕ} : n∈coprimeRange Z m ↔ 1≤ n ∧ n≤ Z ∧ n.Coprime m := by
  simp [coprimeRange,and_assoc]

set_option maxHeartbeats 0 in
noncomputable def coprimeHarmonic (Z m : ℕ) : ℝ :=
  ∑ n∈coprimeRange Z m, (n:ℝ)⁻¹

set_option maxHeartbeats 0 in
theorem coprime_harmonic_mono {Z W m : ℕ} (h : Z≤ W) :
    coprimeHarmonic Z m≤ coprimeHarmonic W m := by
  unfold coprimeHarmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro n hn
  obtain ⟨hl,hu,hc⟩ := mem_coprimeRange.mp hn
  exact mem_coprimeRange.mpr ⟨hl,hu.trans h,hc⟩

set_option maxHeartbeats 0 in
theorem coprime_multiple_sum {Z m q : ℕ} (hq : 0< q) (hcq : q.Coprime m) :
    (∑ n∈(coprimeRange Z m).filter (q∣·), (n:ℝ)⁻¹) =
      (q:ℝ)⁻¹*coprimeHarmonic (Z/q) m := by
  unfold coprimeHarmonic
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n/q) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hm,hD⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu,hc⟩ := mem_coprimeRange.mp hm
    have hh := Nat.div_dvd_of_dvd hD
    refine mem_coprimeRange.mpr ⟨?_,Nat.div_le_div_right hu,hc.coprime_dvd_left hh⟩
    exact Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero (by omega) hh)
  · intro n hn r hr he
    exact (Nat.div_left_inj (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hr).2).mp he
  · intro n hn
    obtain ⟨hl,hu,hc⟩ := mem_coprimeRange.mp hn
    have H := Nat.mul_le_mul_left q hu
    have hu' := H.trans (Nat.mul_div_le Z q)
    refine ⟨q*n,Finset.mem_filter.mpr ⟨mem_coprimeRange.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne' (by omega)),hu',?_⟩,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hq⟩
    exact (Nat.coprime_mul_iff_left).mpr ⟨hcq,hc⟩
  · intro n hn
    rw [←mul_inv,←Nat.cast_mul,Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

set_option maxHeartbeats 0 in
theorem remove_prime_harmonic {Z m q : ℕ} (hq : q.Prime) (hc : q.Coprime m) :
    (1-(q:ℝ)⁻¹)*coprimeHarmonic Z m ≤ coprimeHarmonic Z (m*q) := by
  have he : (coprimeRange Z m).filter (fun n => ¬q∣n)=coprimeRange Z (m*q) := by
    ext n
    simp only [Finset.mem_filter,mem_coprimeRange,Nat.coprime_mul_iff_right,
      (hq.coprime_iff_not_dvd).symm,Nat.coprime_comm (n:=q),and_assoc]
  have H := Finset.sum_filter_add_sum_filter_not (s:=coprimeRange Z m) (p:=(q∣·)) (f:=fun n => (n:ℝ)⁻¹)
  rw [coprime_multiple_sum hq.pos hc,he] at H
  change (q:ℝ)⁻¹*coprimeHarmonic (Z/q) m + coprimeHarmonic Z (m*q) = coprimeHarmonic Z m at H
  have H' := mul_le_mul_of_nonneg_left (coprime_harmonic_mono (m:=m) (Nat.div_le_self Z q))
    (show 0≤ (q:ℝ)⁻¹ by positivity)
  linarith

set_option maxHeartbeats 0 in
theorem coprime_harmonic_one (Z : ℕ) : coprimeHarmonic Z 1 = harmonic Z := by
  simp [coprimeHarmonic,coprimeRange,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

set_option maxHeartbeats 0 in
theorem normalization_coprime_log {z : ℝ} (hz : 1≤ z) {q : ℕ} (hq : q.Prime) (h2 : q≠2) :
    (((4*q^2:ℕ).totient:ℝ)/(4*q^2:ℕ))*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ (4*q^2) := by
  have hL : Real.log z≤ (harmonic ⌊z⌋₊:ℝ) := log_le_harmonic_floor z (by linarith)
  have hc : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr h2
  have h1 := remove_prime_harmonic (Z:=⌊z⌋₊) Nat.prime_two (show (2:ℕ).Coprime 1 by simp)
  have h2' := remove_prime_harmonic (Z:=⌊z⌋₊) hq hc
  rw [one_mul,coprime_harmonic_one] at h1
  norm_num at h1
  have hqR : (1:ℝ)< q := by exact_mod_cast hq.one_lt
  have hq0 : (0:ℝ)< q := by linarith
  have hp : 0≤ 1-(q:ℝ)⁻¹ := by
    rw [sub_nonneg,←one_div,div_le_iff₀ hq0]
    linarith
  have hMul := mul_le_mul_of_nonneg_left h1 hp
  have hL' := mul_le_mul_of_nonneg_left hL (show 0≤ (1-(q:ℝ)⁻¹)*(1/2) by positivity)
  have hh : coprimeHarmonic ⌊z⌋₊ (2*q)=coprimeHarmonic ⌊z⌋₊ (4*q^2) := by
    have H : 4*q^2=(2*q)^2 := by ring
    rw [H]
    unfold coprimeHarmonic coprimeRange
    simp [Nat.coprime_pow_right_iff (by decide : 0< 2)]
  rw [A287299AnalyticAP.totient_four_sq hq h2]
  have hcoef : (((2*(q*(q-1)):ℕ):ℝ)/(4*q^2:ℕ))=(1-(q:ℝ)⁻¹)*(1/2) := by
    have hOne := hq.one_lt.le
    push_cast [Nat.cast_sub hOne]
    field_simp
    ring
  rw [hcoef,←hh]
  linarith

end A287299SieveAP
end

section
-- SieveNormalization
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat

set_option maxHeartbeats 0 in
def sievingSet (Z m : ℕ) : Finset ℕ :=
  (Finset.range (Z+1)).filter fun p => p.Prime ∧ p.Coprime m

set_option maxHeartbeats 0 in
def Pnum (Z m : ℕ) : ℕ := ∏ p∈sievingSet Z m, p

set_option maxHeartbeats 0 in
theorem mem_sievingSet {Z m p : ℕ} : p∈sievingSet Z m ↔ p≤ Z ∧ p.Prime ∧ p.Coprime m := by
  simp [sievingSet,Nat.lt_succ_iff]

set_option maxHeartbeats 0 in
theorem Pnum_squarefree (Z m : ℕ) : Squarefree (Pnum Z m) := by
  unfold Pnum
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hNe
    exact (Nat.coprime_iff_isRelPrime).mp ((Nat.coprime_primes
      (mem_sievingSet.mp hp).2.1 (mem_sievingSet.mp hq).2.1).mpr hNe)
  · intro p hp
    exact (mem_sievingSet.mp hp).2.1.squarefree

set_option maxHeartbeats 0 in
theorem Pnum_coprime (Z m : ℕ) : m.Coprime (Pnum Z m) := by
  unfold Pnum
  exact Nat.Coprime.prod_right (fun p hp => (mem_sievingSet.mp hp).2.2.symm)

set_option maxHeartbeats 0 in
theorem Pnum_pf (Z m : ℕ) : (Pnum Z m).primeFactors=sievingSet Z m := by
  unfold Pnum
  exact Nat.primeFactors_prod (fun p hp => (mem_sievingSet.mp hp).2.1)

set_option maxHeartbeats 0 in
theorem radical_dvd_Pnum {Z m n : ℕ} (hn : n∈coprimeRange Z m) :
    radical n∣Pnum Z m := by
  obtain ⟨hl,hu,hc⟩ := mem_coprimeRange.mp hn
  unfold radical Pnum
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  have H := Nat.mem_primeFactors.mp hp
  exact mem_sievingSet.mpr ⟨(Nat.le_of_dvd (by omega) H.2.1).trans hu,H.1,hc.coprime_dvd_left H.2.1⟩

set_option maxHeartbeats 0 in
theorem coprime_harmonic_le_normalization {Z X m a : ℕ} :
    coprimeHarmonic Z m ≤ normalization (sieve X m a (Pnum Z m) (Pnum_squarefree Z m)) Z := by
  let s := sieve X m a (Pnum Z m) (Pnum_squarefree Z m)
  let A := coprimeRange Z m
  let D := (Pnum Z m).divisors.filter (·≤ Z)
  have hmap : ∀ n∈A,radical n∈D := by
    intro n hn
    have H := mem_coprimeRange.mp hn
    have hD := radical_dvd_Pnum hn
    have hU := (Nat.le_of_dvd (by omega) (radical_dvd n)).trans H.2.1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hD,(Pnum_squarefree Z m).ne_zero⟩,hU⟩
  have he : (∑ d∈D, ∑ n∈A.filter (fun n => radical n=d), (n:ℝ)⁻¹) = coprimeHarmonic Z m := by
    exact Finset.sum_fiberwise_of_maps_to hmap (fun n => (n:ℝ)⁻¹)
  have hB (d : ℕ) (hd : d∈D) :
      ∑ n∈A.filter (fun n => radical n=d),(n:ℝ)⁻¹ ≤ s.selbergTerms d := by
    apply radical_fiber_euler (Pnum_squarefree Z m) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
    intro n hn
    obtain ⟨hN,hE⟩ := Finset.mem_filter.mp hn
    have H := (mem_coprimeRange.mp hN).1
    exact ⟨by omega,hE⟩
  rw [←he]
  refine (Finset.sum_le_sum hB).trans ?_
  change ∑ d∈D,s.selbergTerms d ≤ normalization s Z
  unfold D normalization
  rw [Finset.sum_filter]
  exact le_rfl
end A287299SieveAP
end

section
-- AnalyticAPWeights
open scoped BigOperators
namespace A287299AnalyticAP
end A287299AnalyticAP
end

section
-- AnalyticAPMiddle
open scoped BigOperators
namespace A287299AnalyticAP
open A287299AnalyticPartition A287299AnalyticTailBridge
end A287299AnalyticAP
end

section
-- MiddleRawSmall
namespace A287299AnalyticAP
open scoped BigOperators
open A287299AnalyticPartition A287299AnalyticTailBridge
end A287299AnalyticAP
end

section
-- MiddleSieveConstants
namespace A287299AnalyticAP
open scoped BigOperators
open A287299AnalyticPartition A287299AnalyticTailBridge
end A287299AnalyticAP
end

section
-- MiddleSieveError
namespace A287299AnalyticAP
open scoped BigOperators
open A287299AnalyticPartition A287299AnalyticTailBridge
end A287299AnalyticAP
end

section
-- MiddleWeakSieve
namespace A287299AnalyticAP
open scoped BigOperators
open A287299AnalyticPartition A287299AnalyticTailBridge
end A287299AnalyticAP
end

section
-- AnalyticLogIntegral
namespace A287299AnalyticAP
open MeasureTheory A287299AnalyticTailBridge
end A287299AnalyticAP
end

section
-- MiddleWeakJoin
namespace A287299AnalyticAP
open scoped BigOperators
open A287299AnalyticPartition A287299AnalyticTailBridge
end A287299AnalyticAP
end

section
-- SieveAPUpper
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat
open A287299AnalyticAP

set_option maxHeartbeats 0 in
theorem prime_not_in_sieve {Z m p : ℕ} (hp : p.Prime) (hz : Z< p) :
    (Pnum Z m).Coprime p := by
  apply (hp.coprime_iff_not_dvd).mpr ?_ |>.symm
  intro hd
  have H := Nat.mem_primeFactors.mpr ⟨hp,hd,(Pnum_squarefree Z m).ne_zero⟩
  rw [Pnum_pf] at H
  have H' := (mem_sievingSet.mp H).1
  omega

set_option maxHeartbeats 0 in
theorem primeAP_sieve_transfer {x m a Z : ℕ} :
    ((ap x m a).card:ℝ) ≤
      (sieve x m a (Pnum Z m) (Pnum_squarefree Z m)).siftedSum+(Z:ℝ)+1 := by
  let G := (raw x m a).filter fun n => (Pnum Z m).Coprime n
  let D := Finset.Icc 1 Z
  have hsub : ap x m a ⊆ insert x (G∪D) := by
    intro p hp
    obtain ⟨hP,hprime,hmod⟩ := Finset.mem_filter.mp (show p∈ap x m a from hp)
    have hU := Finset.mem_range.mp hP
    by_cases h : p=x
    · simp [h]
    · apply Finset.mem_insert_of_mem
      by_cases hZ : p≤ Z
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hprime.one_lt.le.trans' (by decide),hZ⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨mem_raw.mpr ⟨by omega,hmod⟩,prime_not_in_sieve hprime (by omega)⟩)
  have hc : (ap x m a).card≤ G.card+Z+1 := by
    have H := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have H' : (G∪D).card≤ G.card+D.card := Finset.card_union_le _ _
    have HZ : D.card=Z := by simp [D,Nat.card_Icc]
    omega
  have H : ((ap x m a).card:ℝ)≤ (G.card:ℝ)+(Z:ℝ)+1 := by exact_mod_cast hc
  have hS : ((G.card:ℕ):ℝ)=(sieve x m a (Pnum Z m) (Pnum_squarefree Z m)).siftedSum := by
    change (G.card:ℝ) = ∑ d∈raw x m a, if (Pnum Z m).Coprime d then (1:ℝ) else 0
    rw [←Finset.sum_filter (s:=raw x m a) (fun d => (Pnum Z m).Coprime d) (fun _ => (1:ℝ))]
    change (G.card:ℝ) = ∑ _∈G, (1:ℝ)
    simp
  rw [hS] at H
  exact H
end A287299SieveAP
end

section
-- SieveMod12
namespace A287299SieveAP
open scoped BigOperators
open Finset Nat
open A287299AnalyticAP

set_option maxHeartbeats 0 in
theorem normalization_coprime_log12 {z : ℝ} (hz : 1≤ z) {q : ℕ} (hq : q.Prime)
    (h5 : 5≤ q) :
    (((12*q^2:ℕ).totient:ℝ)/(12*q^2:ℕ))*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ (12*q^2) := by
  let m := 4*q^2
  have hc : (3:ℕ).Coprime m := by
    have H := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega : 3≠q)
    exact (by decide : (3:ℕ).Coprime 4).mul_right (H.pow_right 2)
  have he : 12*q^2=m*3 := by unfold m; ring
  have hL := normalization_coprime_log hz hq (by omega)
  change (((m.totient:ℕ):ℝ)/(m:ℝ))*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ m at hL
  have hM := remove_prime_harmonic (Z:=⌊z⌋₊) Nat.prime_three hc
  norm_num at hM
  have hLB := mul_le_mul_of_nonneg_left hL (show 0≤ (2:ℝ)/3 by norm_num)
  rw [he,Nat.totient_mul hc.symm,show Nat.totient 3=2 by decide]
  push_cast
  have hcoef : ((m.totient:ℝ)*2)/((m:ℝ)*3) = ((2:ℝ)/3)*((m.totient:ℝ)/m) := by ring
  rw [hcoef]
  linarith

set_option maxHeartbeats 0 in
theorem normalization_coprime_log4 {z : ℝ} (hz : 1≤ z) :
    (((4:ℕ).totient:ℝ)/4)*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ 4 := by
  have hL : Real.log z≤ (harmonic ⌊z⌋₊:ℝ) := log_le_harmonic_floor z (by linarith)
  have H := remove_prime_harmonic (Z:=⌊z⌋₊) Nat.prime_two (show (2:ℕ).Coprime 1 by simp)
  rw [one_mul,coprime_harmonic_one] at H
  have he : coprimeHarmonic ⌊z⌋₊ 2=coprimeHarmonic ⌊z⌋₊ 4 := by
    unfold coprimeHarmonic coprimeRange
    have H' : (Finset.Icc 1 ⌊z⌋₊).filter (fun i => i.Coprime 2) =
        (Finset.Icc 1 ⌊z⌋₊).filter (fun i => i.Coprime 4) := by
      apply Finset.filter_congr
      intro i _
      change i.Coprime 2 ↔ i.Coprime (2^2)
      exact (Nat.coprime_pow_right_iff (by decide : 0< 2) i 2).symm
    rw [H']
  rw [show Nat.totient 4=2 by decide]
  norm_num at H ⊢
  linarith

set_option maxHeartbeats 0 in
theorem primeAP_of_harmonic_log {x m a : ℕ} {z : ℝ} (hz : 1< z) (hm : 0< m)
    (hlower : (((m.totient:ℕ):ℝ)/(m:ℝ))*Real.log z ≤ coprimeHarmonic ⌊z⌋₊ m) :
    ((ap x m a).card:ℝ) ≤
      (x:ℝ)/(((m.totient:ℕ):ℝ)*Real.log z)+z^2+z+1 := by
  have hφ : 0< m.totient := Nat.totient_pos.mpr hm
  have hφR : (0:ℝ)< m.totient := by exact_mod_cast hφ
  have hmr : (0:ℝ)< m := by exact_mod_cast hm
  have hL : 0< Real.log z := Real.log_pos hz
  have hz0 : 0≤ z := by linarith
  by_cases ha : a< m
  · let Z := ⌊z⌋₊
    let s := sieve x m a (Pnum Z m) (Pnum_squarefree Z m)
    have hZ : 1≤ Z := (Nat.le_floor_iff hz0).mpr (by norm_num; linarith)
    have hR : ∀ d, d∣s.prodPrimes → |s.rem d|≤1 :=
      fun d hd => sieve_rem (Pnum_squarefree Z m) hm ha (Pnum_coprime Z m) hd
    have hS := optimal_sieve hZ hR
    have hN : ((m.totient:ℝ)/(m:ℝ))*Real.log z≤ normalization s Z :=
      hlower.trans coprime_harmonic_le_normalization
    have hMain : s.totalMass/normalization s Z ≤ (x:ℝ)/((m.totient:ℝ)*Real.log z) := by
      change ((x:ℝ)/m)/normalization s Z ≤ _
      have H := div_le_div_of_nonneg_left (show 0≤ (x:ℝ)/m by positivity)
        (show 0< ((m.totient:ℝ)/(m:ℝ))*Real.log z by positivity) hN
      refine H.trans_eq ?_
      field_simp
    have hT := primeAP_sieve_transfer (x:=x) (m:=m) (a:=a) (Z:=Z)
    change ((ap x m a).card:ℝ)≤ s.siftedSum+(Z:ℝ)+1 at hT
    have hP : (Z:ℝ)≤ z := Nat.floor_le hz0
    have hP2 : (Z:ℝ)^2≤ z^2 := by gcongr
    linarith
  · have H : ap x m a=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2.2
      have hk := Nat.mod_lt p hm
      omega
    rw [H,Finset.card_empty,Nat.cast_zero]
    positivity
end A287299SieveAP
end

section
-- TaggedTwelve
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
def tag (n : ℕ) : ℕ := if n%9=1 then 11 else 7
set_option maxHeartbeats 0 in
theorem tag_choices (n : ℕ) : tag n=7 ∨ tag n=11 := by unfold tag; split <;> simp
set_option maxHeartbeats 0 in
theorem tag_mod_four (n : ℕ) : tag n%4=3 := by unfold tag; split <;> decide

set_option maxHeartbeats 0 in
def lane (n x : ℕ) : Finset ℕ := ap x 12 (tag n)

set_option maxHeartbeats 0 in
theorem lane_sub_bases {n x : ℕ} (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    lane n x ⊆ bases n := by
  rw [bases_ap hl hu]
  intro p hp
  obtain ⟨hl',hP,h12⟩ := Finset.mem_filter.mp (show p∈ap x 12 (tag n) from hp)
  have he := Nat.mod_mod_of_dvd p (show (4:ℕ)∣12 by decide)
  change p%12%4=p%4 at he
  rw [h12,tag_mod_four] at he
  exact Finset.mem_filter.mpr ⟨hl',hP,he.symm⟩

set_option maxHeartbeats 0 in
theorem cube_mod_nine_lane {n p : ℕ} (hp : p%12=tag n) :
    p^3%9≠n%9 := by
  have H := Nat.mod_mod_of_dvd p (show (3:ℕ)∣12 by decide)
  have J := Nat.mod_mod_of_dvd p (show (3:ℕ)∣9 by decide)
  change p%12%3=p%3 at H
  change p%9%3=p%3 at J
  have E : p^3%9=(p%9)^3%9 := by simp [Nat.pow_mod]
  have hr : p%9< 9 := Nat.mod_lt p (by decide)
  generalize p%9=r at J E hr
  have H' : (n%9=1 ∧ p%3=2) ∨ (n%9≠1 ∧ p%3=1) := by
    rw [hp] at H
    unfold tag at H
    split at H <;> omega
  interval_cases r <;> norm_num at J E H' ⊢ <;> omega

set_option maxHeartbeats 0 in
theorem lane_q3_never {n x p : ℕ} (hm : n%4=1) (hl : x^3+3≤ n)
    (hu : n≤ (x+1)^3+2) (hp : p∈lane n x) :
    ¬(3:ℕ)^2∣(n-p^3)/2 := by
  intro hv
  have hh := (Finset.mem_filter.mp ((lane_sub_bases hl hu) hp)).2
  have hm4 : p^3%4=3 := Nat.ModEq.pow 3 (show p≡3 [MOD 4] from hh.2.1)
  have hE : n-p^3=2*((n-p^3)/2) := by omega
  have hD : 3^2∣n-p^3 := by rw [hE]; exact dvd_mul_of_dvd_right hv 2
  have hf := (Nat.modEq_iff_dvd' (show p^3≤ n by omega)).mpr hD
  have ht := (Finset.mem_filter.mp (show p∈ap x 12 (tag n) from hp)).2.2
  exact cube_mod_nine_lane ht hf

set_option maxHeartbeats 0 in
def taggedClasses (n q : ℕ) : Finset ℕ :=
  (Finset.range (12*q^2)).filter fun a => a%12=tag n ∧ a^3%q^2=n%q^2

set_option maxHeartbeats 0 in
theorem q_coprime_twelve {q : ℕ} (hq : q.Prime) (hq5 : 5≤ q) : (12:ℕ).Coprime (q^2) := by
  have h3 := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega : 3≠q)
  have h4 := A287299AnalyticAP.coprime4 hq (by omega)
  simpa only [show (12:ℕ)=4*3 by decide] using h4.mul_left (h3.pow_right 2)

set_option maxHeartbeats 0 in
theorem tagged_classes_cap {n q : ℕ} (hq : q.Prime) (hq5 : 5≤ q) (hn : ¬q∣n) :
    (taggedClasses n q).card≤ roots q := by
  let f := fun a : ℕ => a%(4*q^2)
  have hc : (taggedClasses n q).card≤ (classes q n).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      obtain ⟨_,h12,hqR⟩ := Finset.mem_filter.mp (show a∈taggedClasses n q from ha)
      have hd : 0< 4*q^2 := by have H := hq.pos; positivity
      have hmod : a%12%4 = a%4 := Nat.mod_mod_of_dvd a (by decide : 4∣12)
      rw [h12,tag_mod_four] at hmod
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),?_,?_⟩
      · have he := Nat.mod_mod_of_dvd a (dvd_mul_right 4 (q^2))
        exact he.trans hmod.symm
      · have he : a%(4*q^2) ≡ a [MOD q^2] := Nat.mod_mod_of_dvd a (dvd_mul_left (q^2) 4)
        exact (he.pow 3).trans hqR
    · intro a ha b hb he
      obtain ⟨ha',ha12,_⟩ := Finset.mem_filter.mp (show a∈taggedClasses n q from ha)
      obtain ⟨hb',hb12,_⟩ := Finset.mem_filter.mp (show b∈taggedClasses n q from hb)
      have h₁ : a≡b [MOD 12] := ha12.trans hb12.symm
      have h₂ : a≡b [MOD q^2] := (show a≡b [MOD 4*q^2] from he).of_dvd (dvd_mul_left (q^2) 4)
      have H := (Nat.modEq_and_modEq_iff_modEq_mul (q_coprime_twelve hq hq5)).mp ⟨h₁,h₂⟩
      change a%(12*q^2)=b%(12*q^2) at H
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha'),Nat.mod_eq_of_lt (Finset.mem_range.mp hb')] at H
  exact hc.trans (A287299AnalyticAP.classes_large hq hq5 hn)

set_option maxHeartbeats 0 in
def laneFiber (n x q : ℕ) : Finset ℕ := (lane n x).filter fun p => q^2∣(n-p^3)/2

set_option maxHeartbeats 0 in
theorem lane_fiber_cover {n x q : ℕ} (hq : 0< q) (hm : n%4=1) (hl : x^3+3≤ n)
    (hu : n≤ (x+1)^3+2) :
    laneFiber n x q ⊆ (taggedClasses n q).biUnion (ap x (12*q^2)) := by
  intro p hp
  obtain ⟨hL,hD⟩ := Finset.mem_filter.mp hp
  have hb := (lane_sub_bases hl hu) hL
  have ⟨hpr,h4,hw⟩ := (Finset.mem_filter.mp hb).2
  have hp4 : p^3%4=3 := Nat.ModEq.pow 3 (show p≡3 [MOD 4] from h4)
  have hE : n-p^3=2*((n-p^3)/2) := by omega
  have hD' : q^2∣n-p^3 := by rw [hE]; exact dvd_mul_of_dvd_right hD 2
  have hroot := (Nat.modEq_iff_dvd' (show p^3≤ n by omega)).mpr hD'
  have ⟨hX,_,hTag⟩ := Finset.mem_filter.mp (show p∈ap x 12 (tag n) from hL)
  have hM : 0< 12*q^2 := by positivity
  refine Finset.mem_biUnion.mpr ⟨p%(12*q^2),Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),?_,?_⟩,Finset.mem_filter.mpr ⟨hX,hpr,rfl⟩⟩
  · exact (Nat.mod_mod_of_dvd p (dvd_mul_right 12 (q^2))).trans hTag
  · have H : p%(12*q^2) ≡ p [MOD q^2] := Nat.mod_mod_of_dvd p (dvd_mul_left (q^2) 12)
    exact (H.pow 3).trans hroot

set_option maxHeartbeats 0 in
theorem lane_fiber_bound {n x q : ℕ} {R : ℝ} (hq : q.Prime) (hq5 : 5≤ q)
    (hn : ¬q∣n) (hm : n%4=1) (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2)
    (hR : 0≤ R) (hc : ∀ a, ((ap x (12*q^2) a).card:ℝ)≤ R) :
    ((laneFiber n x q).card:ℝ)≤ (roots q:ℝ)*R := by
  have hC := (Finset.card_le_card (lane_fiber_cover hq.pos hm hl hu)).trans Finset.card_biUnion_le
  have hC' : ((laneFiber n x q).card:ℝ) ≤
      ∑ a∈taggedClasses n q, ((ap x (12*q^2) a).card:ℝ) := by exact_mod_cast hC
  calc
    _ ≤ _ := hC'
    _ ≤ ∑ _∈taggedClasses n q, R := Finset.sum_le_sum (fun a _ => hc a)
    _ = ((taggedClasses n q).card:ℝ)*R := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast tagged_classes_cap hq hq5 hn) hR

end A287299TaggedTwelve
end

section
-- TaggedTwelveWeights
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def scale12 (x : ℕ) : ℝ := scale x/2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def taggedQ (n x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter fun q => q.Prime ∧ 5≤ q ∧ ¬q∣n ∧ q^3≤ x

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mem_taggedQ {n x q : ℕ} (h : q∈taggedQ n x) :
    q.Prime ∧ 5≤ q ∧ ¬q∣n ∧ q^3≤ x := by
  classical
  exact (Finset.mem_filter.mp h).2
end A287299TaggedTwelve
end

section
-- TaggedFifth
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def fifth (x : ℝ) : ℝ := x^((1:ℝ)/5)

set_option maxHeartbeats 0 in
theorem fifth_nonneg {x : ℝ} (hx : 0≤ x) : 0≤ fifth x := Real.rpow_nonneg hx _
set_option maxHeartbeats 0 in
theorem fifth_pow {x : ℝ} (hx : 0≤ x) : (fifth x)^5=x := by
  unfold fifth
  rw [←Real.rpow_mul_natCast hx]
  norm_num

set_option maxHeartbeats 0 in
theorem fifth_mul {x y : ℝ} (hx : 0≤ x) (hy : 0≤ y) : fifth (x*y)=fifth x*fifth y :=
  Real.mul_rpow hx hy
set_option maxHeartbeats 0 in
theorem fifth_lower {x c : ℝ} (hx : 0≤ x) (h : c^5≤ x) : c≤ fifth x := by
  by_contra! H
  exact (not_lt_of_ge h) ((fifth_pow hx) ▸ pow_lt_pow_left₀ H (fifth_nonneg hx) (by decide : 5≠0))
set_option maxHeartbeats 0 in
theorem totient_twelve_sq {q : ℕ} (hq : q.Prime) (hq5 : 5≤ q) :
    (12*q^2:ℕ).totient=4*(q*(q-1)) := by
  have h3 := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega : 3≠q)
  have hh := (by decide : (3:ℕ).Coprime 4).mul_right (h3.pow_right 2)
  rw [show 12*q^2=3*(4*q^2) by ring,Nat.totient_mul hh,
    A287299AnalyticAP.totient_four_sq hq (by omega),show Nat.totient 3=2 by decide]
  ring
end A287299TaggedTwelve
end

section
-- TaggedErrTable
namespace A287299TaggedTwelve
open A287299AnalyticAP
open scoped BigOperators
end A287299TaggedTwelve
end

section
-- TaggedErrTail
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators
end A287299TaggedTwelve
end

section
-- TaggedTwelveLoss
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators
set_option maxHeartbeats 0 in
theorem scale12_formula (x : ℕ) : scale12 x=(x:ℝ)/(4*Real.log x) := by
  unfold scale12 scale
  ring
end A287299TaggedTwelve
end

section
-- FiniteAPCount
namespace A287299FiniteAP
open A287299FastSquare A287299Segment A287299FastSquareNat
open A287299AnalyticAP
open scoped BigOperators

set_option maxHeartbeats 0 in
def pop : ℕ → ℕ → ℕ
  | 0,n => (n.testBit 0).toNat
  | k+1,n =>
    let d := 2^k
    pop k (n &&& A287299CSAUnbounded.ones d)+pop k (n >>> d)

set_option maxHeartbeats 0 in
theorem ones_bit {d i : ℕ} (h : i< d) :
    (A287299CSAUnbounded.ones d).testBit i=true := by
  have H := congrArg (fun z : BitVec d => z.getLsbD i) (A287299CSAUnbounded.ofNat_ones d)
  rwa [BitVec.getLsbD_ofNat,decide_eq_true h,Bool.true_and,BitVec.getLsbD_allOnes,decide_eq_true h] at H

set_option maxHeartbeats 0 in
theorem pop_eq (k n : ℕ) :
    pop k n = ∑ i∈Finset.range (2^k), (n.testBit i).toNat := by
  induction k generalizing n with
  | zero => simp [pop]
  | succ k ih =>
    rw [pop,ih,ih,pow_succ,mul_two,Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.testBit_and,ones_bit (Finset.mem_range.mp hi),Bool.and_true]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.testBit_shiftRight,Nat.add_comm]

set_option maxHeartbeats 0 in
def row (w base : ℕ) (u : ℕ×ℕ) : ℕ :=
  progNat w ((first base 0 u.1*u.2)%u.1) u.1

set_option maxHeartbeats 0 in
def mask (w base : ℕ) (rows : List (ℕ×ℕ)) : ℕ :=
  let ones := A287299CSAUnbounded.ones w
  ones ^^^ (ones &&& A287299CSAStream.merge (rows.map (row w base)))

set_option maxHeartbeats 0 in
theorem row_hit {w base i : ℕ} {u : ℕ×ℕ} (hi : i< w) (hQ : 1< u.1)
    (hInv : 12*u.2%u.1=1) (hd : u.1∣base+12*i) :
    (BitVec.ofNat w (row w base u)).getLsbD i=true := by
  let m := u.1
  have hm : 0< m := by omega
  have hf := first_residue hm (Nat.modEq_zero_iff_dvd.mpr hd)
  have hinv : 12*u.2 ≡ 1 [MOD m] := by
    change 12*u.2%m=1%m
    rw [Nat.mod_eq_of_lt hQ]
    exact hInv
  have hx := hf.mul_right u.2
  have hy := hinv.mul_right i
  rw [show (12*u.2)*i=(12*i)*u.2 by ac_rfl,one_mul] at hy
  have hz : i ≡ ((first base 0 m*u.2)%m) [MOD m] :=
    (hy.symm.trans hx).trans (by simp [Nat.ModEq])
  rw [row,ofNat_prog]
  exact prog_hit hi hm (Nat.mod_lt _ hm) hz

set_option maxHeartbeats 0 in
theorem lift_merge {w : ℕ} (xs : List ℕ) :
    BitVec.ofNat w (A287299CSAStream.merge xs)=union w (xs.map (BitVec.ofNat w)) := by
  simp [A287299CSAStream.merge_eq,ofNat_merge]

set_option maxHeartbeats 0 in
theorem bit_is_prime {w base m i : ℕ} {rows : List (ℕ×ℕ)}
    (hi : i< w) (hbase : 2≤ base) (hm : base+12*i< m^2)
    (hClass : base%12=7 ∨ base%12=11)
    (hQ : ∀ q : ℕ, q.Prime → 5≤ q → q< m → q∈rows.map Prod.fst)
    (hI : rows.all (fun r => decide (12*r.2%r.1=1))=true)
    (h : (mask w base rows).testBit i=true) : (base+12*i).Prime := by
  have H : (BitVec.ofNat w (mask w base rows)).getLsbD i=true := by
    rw [BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and,h]
  simp only [mask,BitVec.ofNat_xor,BitVec.ofNat_and,A287299CSAUnbounded.ofNat_ones,lift_merge,
    List.map_map,Function.comp_def,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_allOnes,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true'] at H
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by omega,?_⟩
  intro q hq hqSq hd
  -- It suffices to find a prime factor of a small divisor.
  obtain ⟨r,hr,hrq⟩ := Nat.exists_prime_and_dvd (show q≠1 by omega)
  have hrbase := hrq.trans hd
  have hS : q^2≤ base+12*i := Nat.le_sqrt'.1 hqSq
  have hqM : q< m := by
    by_contra! h
    have H := Nat.pow_le_pow_left h 2
    omega
  have hrq' : r≤ q := Nat.le_of_dvd (by omega) hrq
  have h5 : 5≤ r := by
    have hr2 := hr.two_le
    rcases hClass with h7|h11
    all_goals
      by_contra! hf
      interval_cases r <;> first | contradiction |
        exact (by decide : ¬Nat.Prime _) hr | have HH := Nat.mod_eq_zero_of_dvd hrbase; omega
  obtain ⟨⟨r',t⟩,hR,hr'⟩ := List.mem_map.mp (hQ r hr h5 (by omega))
  change r'=r at hr'
  subst r'
  have hI0 := of_decide_eq_true (List.all_eq_true.mp hI (r,t) hR)
  have hrB := row_hit (u:=(r,t)) hi (by omega) hI0 hrbase
  have H' := (union_bit (rows.map (fun x => BitVec.ofNat w (row w base x)))).2
    ⟨_,List.mem_map.mpr ⟨(r,t),hR,rfl⟩,hrB⟩
  rw [H] at H'
  contradiction
set_option maxHeartbeats 0 in
theorem count_lower_cut {k base m a X N : ℕ} {rows : List (ℕ×ℕ)}
    (hbase : 2≤ base) (ha : base%12=a) (hClass : a=7 ∨ a=11)
    (hMax : base+12*(N-1)≤ X) (hm : X< m^2)
    (hQ : ∀ q : ℕ, q.Prime → 5≤ q → q< m → q∈rows.map Prod.fst)
    (hI : rows.all (fun r => decide (12*r.2%r.1=1))=true) :
    pop k (mask (2^k) base rows &&& A287299CSAUnbounded.ones N) ≤ (ap X 12 a).card := by
  classical
  let B := mask (2^k) base rows &&& A287299CSAUnbounded.ones N
  let W := (Finset.range (2^k)).filter (fun i => B.testBit i)
  have hCard : W.card = pop k B := by
    rw [pop_eq]
    unfold W
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    cases B.testBit i <;> rfl
  have hC : W.card ≤ (ap X 12 a).card := by
    apply Finset.card_le_card_of_injOn (fun i => base+12*i)
    · intro i hi'
      have hi := Finset.mem_range.mp (Finset.mem_filter.mp hi').1
      have hcut : (mask (2^k) base rows &&& A287299CSAUnbounded.ones N).testBit i = true :=
        (Finset.mem_filter.mp hi').2
      rw [Nat.testBit_and, Bool.and_eq_true] at hcut
      have hB := hcut.1
      have hiN : i< N := by
        by_contra! h
        have hz := Nat.testBit_lt_two_pow (x := A287299CSAUnbounded.ones N) (i := i)
        have hb : A287299CSAUnbounded.ones N < 2^i := by
          unfold A287299CSAUnbounded.ones
          have hp : 2^N≤ 2^i := Nat.pow_le_pow_right (by decide : 0< 2) h
          have : 0 < (2:ℕ)^N := by positivity
          omega
        have hfalse : (A287299CSAUnbounded.ones N).testBit i = false := hz hb
        rw [hcut.2] at hfalse
        contradiction
      have hx : base+12*i≤ X := by omega
      have hp := bit_is_prime hi hbase (hx.trans_lt hm) (by rwa [ha]) hQ hI hB
      change base+12*i ∈ ap X 12 a
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,by omega⟩
    · intro i hi j hj he
      change base+12*i=base+12*j at he
      omega
  rwa [hCard] at hC

end A287299FiniteAP
end

section
-- FiniteAPMillionData
namespace A287299FiniteAP
open A287299CSAQuick A287299AnalyticAP

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def millionRows : List (ℕ×ℕ) := [(5,3),(7,3),(11,1),(13,12),(17,10),(19,8),(23,2),(29,17),(31,13),(37,34),(41,24),(43,18),(47,4),(53,31),(59,5),(61,56),(67,28),(71,6),(73,67),(79,33),(83,7),(89,52),(97,89),(101,59),(103,43),(107,9),(109,100),(113,66),(127,53),(131,11),(137,80),(139,58),(149,87),(151,63),(157,144),(163,68),(167,14),(173,101),(179,15),(181,166),(191,16),(193,177),(197,115),(199,83),(211,88),(223,93),(227,19),(229,210),(233,136),(239,20),(241,221),(251,21),(257,150),(263,22),(269,157),(271,113),(277,254),(281,164),(283,118),(293,171),(307,128),(311,26),(313,287),(317,185),(331,138),(337,309),(347,29),(349,320),(353,206),(359,30),(367,153),(373,342),(379,158),(383,32),(389,227),(397,364),(401,234),(409,375),(419,35),(421,386),(431,36),(433,397),(439,183),(443,37),(449,262),(457,419),(461,269),(463,193),(467,39),(479,40),(487,203),(491,41),(499,208),(503,42),(509,297),(521,304),(523,218),(541,496),(547,228),(557,325),(563,47),(569,332),(571,238),(577,529),(587,49),(593,346),(599,50),(601,551),(607,253),(613,562),(617,360),(619,258),(631,263),(641,374),(643,268),(647,54),(653,381),(659,55),(661,606),(673,617),(677,395),(683,57),(691,288),(701,409),(709,650),(719,60),(727,303),(733,672),(739,308),(743,62),(751,313),(757,694),(761,444),(769,705),(773,451),(787,328),(797,465),(809,472),(811,338),(821,479),(823,343),(827,69),(829,760),(839,70),(853,782),(857,500),(859,358),(863,72),(877,804),(881,514),(883,368),(887,74),(907,378),(911,76),(919,383),(929,542),(937,859),(941,549),(947,79),(953,556),(967,403),(971,81),(977,570),(983,82),(991,413),(997,914)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem millionRows_cover (q : ℕ) (h : q.Prime) (h5 : 5≤ q) (hQ : q< 1001) :
    q∈millionRows.map Prod.fst := by
  have H : millionRows.map Prod.fst =
      (List.range 1001).filter (fun n => decide (5≤ n) && testPrime n) := by decide +kernel
  rw [H]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hQ,by simp [h5,testPrime_eq,h]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem millionRows_inverse :
    millionRows.all (fun r => decide (12*r.2%r.1=1))=true := by decide +kernel

end A287299FiniteAP
end

section
-- FiniteAPMillion7
namespace A287299FiniteAP
open A287299AnalyticAP

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem million_7 : 19080≤ (ap 1000000 12 7).card := by
  have H : 19080≤ pop 17 (mask (2^17) 1003 millionRows &&&
      A287299CSAUnbounded.ones 81920) := by decide +kernel
  exact H.trans (count_lower_cut (k:=17) (base:=1003) (m:=1001)
    (X:=1000000) (a:=7) (N:=81920) (by decide) (by decide) (by decide)
    (by decide) (by decide) millionRows_cover millionRows_inverse)

end A287299FiniteAP
end

section
-- FiniteAPBlock
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAUnbounded

set_option maxHeartbeats 0 in
theorem count_lower_block {k base m a X Y : ℕ} {rows : List (ℕ×ℕ)}
    (hbase : 2≤ base) (ha : base%12=a) (hClass : a=7 ∨ a=11)
    (hMin : Y< base) (hMax : base+12*(2^k-1)≤ X) (hm : X< m^2)
    (hQ : ∀ q : ℕ, q.Prime → 5≤ q → q< m → q∈rows.map Prod.fst)
    (hI : rows.all (fun r => decide (12*r.2%r.1=1))=true) :
    pop k (mask (2^k) base rows) ≤ ((ap X 12 a).filter (Y < ·)).card := by
  classical
  let B := mask (2^k) base rows
  let W := (Finset.range (2^k)).filter (fun i => B.testBit i)
  have hCard : W.card = pop k B := by
    rw [pop_eq]
    unfold W
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    cases B.testBit i <;> rfl
  have hC : W.card ≤ ((ap X 12 a).filter (Y < ·)).card := by
    apply Finset.card_le_card_of_injOn (fun i => base+12*i)
    · intro i hi'
      have hi := Finset.mem_range.mp (Finset.mem_filter.mp hi').1
      have hB := (Finset.mem_filter.mp hi').2
      have hx : base+12*i≤ X := by omega
      have hp := bit_is_prime hi hbase (hx.trans_lt hm) (by rwa [ha]) hQ hI hB
      change base+12*i ∈ (ap X 12 a).filter (Y < ·)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),hp,by omega⟩,by omega⟩
    · intro i hi j hj he
      change base+12*i=base+12*j at he
      omega
  rwa [hCard] at hC

set_option maxHeartbeats 0 in
theorem ap_mono {X Y a : ℕ} (h : X≤ Y) :
    ap X 12 a ⊆ ap Y 12 a := by
  intro p hp
  obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega),hp⟩

set_option maxHeartbeats 0 in
theorem ap_block_add {X Y a c d : ℕ} (hYX : Y≤ X)
    (hc : c≤ (ap Y 12 a).card) (hd : d≤ ((ap X 12 a).filter (Y < ·)).card) :
    c+d≤ (ap X 12 a).card := by
  have he : ap Y 12 a = (ap X 12 a).filter (· ≤ Y) := by
    ext x
    constructor
    · intro hx
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_filter.mpr ⟨ap_mono hYX hx,by omega⟩
    · intro hx
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(Finset.mem_filter.mp ha).2⟩
  have H := Finset.card_filter_add_card_filter_not (s:=ap X 12 a) (p:=(· ≤ Y))
  rw [←he] at H
  simp only [not_le] at H
  omega

end A287299FiniteAP
end

section
-- FiniteAPGridData
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def gridRows : List (ℕ×ℕ) := [(5,3),(7,3),(11,1),(13,12),(17,10),(19,8),(23,2),(29,17),(31,13),(37,34),(41,24),(43,18),(47,4),(53,31),(59,5),(61,56),(67,28),(71,6),(73,67),(79,33),(83,7),(89,52),(97,89),(101,59),(103,43),(107,9),(109,100),(113,66),(127,53),(131,11),(137,80),(139,58),(149,87),(151,63),(157,144),(163,68),(167,14),(173,101),(179,15),(181,166),(191,16),(193,177),(197,115),(199,83),(211,88),(223,93),(227,19),(229,210),(233,136),(239,20),(241,221),(251,21),(257,150),(263,22),(269,157),(271,113),(277,254),(281,164),(283,118),(293,171),(307,128),(311,26),(313,287),(317,185),(331,138),(337,309),(347,29),(349,320),(353,206),(359,30),(367,153),(373,342),(379,158),(383,32),(389,227),(397,364),(401,234),(409,375),(419,35),(421,386),(431,36),(433,397),(439,183),(443,37),(449,262),(457,419),(461,269),(463,193),(467,39),(479,40),(487,203),(491,41),(499,208),(503,42),(509,297),(521,304),(523,218),(541,496),(547,228),(557,325),(563,47),(569,332),(571,238),(577,529),(587,49),(593,346),(599,50),(601,551),(607,253),(613,562),(617,360),(619,258),(631,263),(641,374),(643,268),(647,54),(653,381),(659,55),(661,606),(673,617),(677,395),(683,57),(691,288),(701,409),(709,650),(719,60),(727,303),(733,672),(739,308),(743,62),(751,313),(757,694),(761,444),(769,705),(773,451),(787,328),(797,465),(809,472),(811,338),(821,479),(823,343),(827,69),(829,760),(839,70),(853,782),(857,500),(859,358),(863,72),(877,804),(881,514),(883,368),(887,74),(907,378),(911,76),(919,383),(929,542),(937,859),(941,549),(947,79),(953,556),(967,403),(971,81),(977,570),(983,82),(991,413),(997,914),(1009,925),(1013,591),(1019,85),(1021,936),(1031,86),(1033,947),(1039,433),(1049,612),(1051,438),(1061,619),(1063,443),(1069,980),(1087,453),(1091,91),(1093,1002),(1097,640),(1103,92),(1109,647),(1117,1024),(1123,468),(1129,1035),(1151,96),(1153,1057),(1163,97),(1171,488),(1181,689),(1187,99),(1193,696),(1201,1101),(1213,1112),(1217,710),(1223,102),(1229,717),(1231,513),(1237,1134),(1249,1145),(1259,105),(1277,745),(1279,533),(1283,107),(1289,752),(1291,538),(1297,1189),(1301,759),(1303,543),(1307,109),(1319,110),(1321,1211),(1327,553),(1361,794),(1367,114),(1373,801),(1381,1266),(1399,583),(1409,822),(1423,593)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem gridRows_cover (q : ℕ) (h : q.Prime) (h5 : 5≤ q) (hQ : q< 1426) :
    q∈gridRows.map Prod.fst := by
  have H : gridRows.map Prod.fst =
      (List.range 1426).filter (fun n => decide (5≤ n) && testPrime n) := by decide +kernel
  rw [H]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hQ,by simp [h5,testPrime_eq,h]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem gridRows_inverse :
    gridRows.all (fun r => decide (12*r.2%r.1=1))=true := by decide +kernel

end A287299FiniteAP
end

section
-- FiniteAPGrid7Part0
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_1 : 874≤ ((ap 1049152 12 7).filter (1000000 < ·)).card := by
  have H : 874≤ pop 12 (mask (2^12) 1000003 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1000003) (m:=1426)
    (X:=1049152) (Y:=1000000) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_1 : 19954≤ (ap 1049152 12 7).card := by
  exact ap_block_add (by decide) million_7 delta_7_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_2 : 874≤ ((ap 1098304 12 7).filter (1049152 < ·)).card := by
  have H : 874≤ pop 12 (mask (2^12) 1049155 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1049155) (m:=1426)
    (X:=1098304) (Y:=1049152) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_2 : 20828≤ (ap 1098304 12 7).card := by
  exact ap_block_add (by decide) sum_7_1 delta_7_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_3 : 886≤ ((ap 1147456 12 7).filter (1098304 < ·)).card := by
  have H : 886≤ pop 12 (mask (2^12) 1098307 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1098307) (m:=1426)
    (X:=1147456) (Y:=1098304) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_3 : 21714≤ (ap 1147456 12 7).card := by
  exact ap_block_add (by decide) sum_7_2 delta_7_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_4 : 901≤ ((ap 1196608 12 7).filter (1147456 < ·)).card := by
  have H : 901≤ pop 12 (mask (2^12) 1147459 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1147459) (m:=1426)
    (X:=1196608) (Y:=1147456) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_4 : 22615≤ (ap 1196608 12 7).card := by
  exact ap_block_add (by decide) sum_7_3 delta_7_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_5 : 846≤ ((ap 1245760 12 7).filter (1196608 < ·)).card := by
  have H : 846≤ pop 12 (mask (2^12) 1196611 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1196611) (m:=1426)
    (X:=1245760) (Y:=1196608) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_5 : 23461≤ (ap 1245760 12 7).card := by
  exact ap_block_add (by decide) sum_7_4 delta_7_5

end A287299FiniteAP
end

section
-- FiniteAPGrid7Part1
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_6 : 890≤ ((ap 1294912 12 7).filter (1245760 < ·)).card := by
  have H : 890≤ pop 12 (mask (2^12) 1245763 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1245763) (m:=1426)
    (X:=1294912) (Y:=1245760) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_6 : 24351≤ (ap 1294912 12 7).card := by
  exact ap_block_add (by decide) sum_7_5 delta_7_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_7 : 875≤ ((ap 1344064 12 7).filter (1294912 < ·)).card := by
  have H : 875≤ pop 12 (mask (2^12) 1294915 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1294915) (m:=1426)
    (X:=1344064) (Y:=1294912) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_7 : 25226≤ (ap 1344064 12 7).card := by
  exact ap_block_add (by decide) sum_7_6 delta_7_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_8 : 862≤ ((ap 1393216 12 7).filter (1344064 < ·)).card := by
  have H : 862≤ pop 12 (mask (2^12) 1344067 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1344067) (m:=1426)
    (X:=1393216) (Y:=1344064) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_8 : 26088≤ (ap 1393216 12 7).card := by
  exact ap_block_add (by decide) sum_7_7 delta_7_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_9 : 873≤ ((ap 1442368 12 7).filter (1393216 < ·)).card := by
  have H : 873≤ pop 12 (mask (2^12) 1393219 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1393219) (m:=1426)
    (X:=1442368) (Y:=1393216) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_9 : 26961≤ (ap 1442368 12 7).card := by
  exact ap_block_add (by decide) sum_7_8 delta_7_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_10 : 871≤ ((ap 1491520 12 7).filter (1442368 < ·)).card := by
  have H : 871≤ pop 12 (mask (2^12) 1442371 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1442371) (m:=1426)
    (X:=1491520) (Y:=1442368) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_10 : 27832≤ (ap 1491520 12 7).card := by
  exact ap_block_add (by decide) sum_7_9 delta_7_10

end A287299FiniteAP
end

section
-- FiniteAPGrid7Part2
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_11 : 848≤ ((ap 1540672 12 7).filter (1491520 < ·)).card := by
  have H : 848≤ pop 12 (mask (2^12) 1491523 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1491523) (m:=1426)
    (X:=1540672) (Y:=1491520) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_11 : 28680≤ (ap 1540672 12 7).card := by
  exact ap_block_add (by decide) sum_7_10 delta_7_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_12 : 862≤ ((ap 1589824 12 7).filter (1540672 < ·)).card := by
  have H : 862≤ pop 12 (mask (2^12) 1540675 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1540675) (m:=1426)
    (X:=1589824) (Y:=1540672) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_12 : 29542≤ (ap 1589824 12 7).card := by
  exact ap_block_add (by decide) sum_7_11 delta_7_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_13 : 851≤ ((ap 1638976 12 7).filter (1589824 < ·)).card := by
  have H : 851≤ pop 12 (mask (2^12) 1589827 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1589827) (m:=1426)
    (X:=1638976) (Y:=1589824) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_13 : 30393≤ (ap 1638976 12 7).card := by
  exact ap_block_add (by decide) sum_7_12 delta_7_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_14 : 862≤ ((ap 1688128 12 7).filter (1638976 < ·)).card := by
  have H : 862≤ pop 12 (mask (2^12) 1638979 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1638979) (m:=1426)
    (X:=1688128) (Y:=1638976) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_14 : 31255≤ (ap 1688128 12 7).card := by
  exact ap_block_add (by decide) sum_7_13 delta_7_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_15 : 839≤ ((ap 1737280 12 7).filter (1688128 < ·)).card := by
  have H : 839≤ pop 12 (mask (2^12) 1688131 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1688131) (m:=1426)
    (X:=1737280) (Y:=1688128) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_15 : 32094≤ (ap 1737280 12 7).card := by
  exact ap_block_add (by decide) sum_7_14 delta_7_15

end A287299FiniteAP
end

section
-- FiniteAPGrid7Part3
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_16 : 860≤ ((ap 1786432 12 7).filter (1737280 < ·)).card := by
  have H : 860≤ pop 12 (mask (2^12) 1737283 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1737283) (m:=1426)
    (X:=1786432) (Y:=1737280) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_16 : 32954≤ (ap 1786432 12 7).card := by
  exact ap_block_add (by decide) sum_7_15 delta_7_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_17 : 882≤ ((ap 1835584 12 7).filter (1786432 < ·)).card := by
  have H : 882≤ pop 12 (mask (2^12) 1786435 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1786435) (m:=1426)
    (X:=1835584) (Y:=1786432) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_17 : 33836≤ (ap 1835584 12 7).card := by
  exact ap_block_add (by decide) sum_7_16 delta_7_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_18 : 847≤ ((ap 1884736 12 7).filter (1835584 < ·)).card := by
  have H : 847≤ pop 12 (mask (2^12) 1835587 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1835587) (m:=1426)
    (X:=1884736) (Y:=1835584) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_18 : 34683≤ (ap 1884736 12 7).card := by
  exact ap_block_add (by decide) sum_7_17 delta_7_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_19 : 820≤ ((ap 1933888 12 7).filter (1884736 < ·)).card := by
  have H : 820≤ pop 12 (mask (2^12) 1884739 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1884739) (m:=1426)
    (X:=1933888) (Y:=1884736) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_19 : 35503≤ (ap 1933888 12 7).card := by
  exact ap_block_add (by decide) sum_7_18 delta_7_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_7_20 : 848≤ ((ap 1983040 12 7).filter (1933888 < ·)).card := by
  have H : 848≤ pop 12 (mask (2^12) 1933891 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1933891) (m:=1426)
    (X:=1983040) (Y:=1933888) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_7_20 : 36351≤ (ap 1983040 12 7).card := by
  exact ap_block_add (by decide) sum_7_19 delta_7_20

end A287299FiniteAP
end

section
-- FiniteAPNextData
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def nextRows : List (ℕ×ℕ) := [(5,3),(7,3),(11,1),(13,12),(17,10),(19,8),(23,2),(29,17),(31,13),(37,34),(41,24),(43,18),(47,4),(53,31),(59,5),(61,56),(67,28),(71,6),(73,67),(79,33),(83,7),(89,52),(97,89),(101,59),(103,43),(107,9),(109,100),(113,66),(127,53),(131,11),(137,80),(139,58),(149,87),(151,63),(157,144),(163,68),(167,14),(173,101),(179,15),(181,166),(191,16),(193,177),(197,115),(199,83),(211,88),(223,93),(227,19),(229,210),(233,136),(239,20),(241,221),(251,21),(257,150),(263,22),(269,157),(271,113),(277,254),(281,164),(283,118),(293,171),(307,128),(311,26),(313,287),(317,185),(331,138),(337,309),(347,29),(349,320),(353,206),(359,30),(367,153),(373,342),(379,158),(383,32),(389,227),(397,364),(401,234),(409,375),(419,35),(421,386),(431,36),(433,397),(439,183),(443,37),(449,262),(457,419),(461,269),(463,193),(467,39),(479,40),(487,203),(491,41),(499,208),(503,42),(509,297),(521,304),(523,218),(541,496),(547,228),(557,325),(563,47),(569,332),(571,238),(577,529),(587,49),(593,346),(599,50),(601,551),(607,253),(613,562),(617,360),(619,258),(631,263),(641,374),(643,268),(647,54),(653,381),(659,55),(661,606),(673,617),(677,395),(683,57),(691,288),(701,409),(709,650),(719,60),(727,303),(733,672),(739,308),(743,62),(751,313),(757,694),(761,444),(769,705),(773,451),(787,328),(797,465),(809,472),(811,338),(821,479),(823,343),(827,69),(829,760),(839,70),(853,782),(857,500),(859,358),(863,72),(877,804),(881,514),(883,368),(887,74),(907,378),(911,76),(919,383),(929,542),(937,859),(941,549),(947,79),(953,556),(967,403),(971,81),(977,570),(983,82),(991,413),(997,914),(1009,925),(1013,591),(1019,85),(1021,936),(1031,86),(1033,947),(1039,433),(1049,612),(1051,438),(1061,619),(1063,443),(1069,980),(1087,453),(1091,91),(1093,1002),(1097,640),(1103,92),(1109,647),(1117,1024),(1123,468),(1129,1035),(1151,96),(1153,1057),(1163,97),(1171,488),(1181,689),(1187,99),(1193,696),(1201,1101),(1213,1112),(1217,710),(1223,102),(1229,717),(1231,513),(1237,1134),(1249,1145),(1259,105),(1277,745),(1279,533),(1283,107),(1289,752),(1291,538),(1297,1189),(1301,759),(1303,543),(1307,109),(1319,110),(1321,1211),(1327,553),(1361,794),(1367,114),(1373,801),(1381,1266),(1399,583),(1409,822),(1423,593),(1427,119),(1429,1310),(1433,836),(1439,120),(1447,603),(1451,121),(1453,1332),(1459,608),(1471,613),(1481,864),(1483,618),(1487,124),(1489,1365),(1493,871),(1499,125),(1511,126),(1523,127),(1531,638),(1543,643),(1549,1420),(1553,906),(1559,130),(1567,653),(1571,131),(1579,658),(1583,132),(1597,1464),(1601,934),(1607,134),(1609,1475),(1613,941),(1619,135),(1621,1486),(1627,678),(1637,955),(1657,1519),(1663,693),(1667,139),(1669,1530),(1693,1552),(1697,990),(1699,708),(1709,997),(1721,1004),(1723,718),(1733,1011),(1741,1596),(1747,728),(1753,1607),(1759,733),(1777,1629),(1783,743),(1787,149),(1789,1640),(1801,1651),(1811,151),(1823,152),(1831,763),(1847,154),(1861,1706),(1867,778),(1871,156),(1873,1717),(1877,1095),(1879,783),(1889,1102),(1901,1109),(1907,159),(1913,1116),(1931,161),(1933,1772),(1949,1137),(1951,813),(1973,1151),(1979,165),(1987,828)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nextRows_cover (q : ℕ) (h : q.Prime) (h5 : 5≤ q) (hQ : q< 1989) :
    q∈nextRows.map Prod.fst := by
  have H : nextRows.map Prod.fst =
      (List.range 1989).filter (fun n => decide (5≤ n) && testPrime n) := by decide +kernel
  rw [H]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hQ,by simp [h5,testPrime_eq,h]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem nextRows_inverse :
    nextRows.all (fun r => decide (12*r.2%r.1=1))=true := by decide +kernel

end A287299FiniteAP
end

section
-- FiniteAPNext7Part0
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_1 : 1686≤ ((ap 2081344 12 7).filter (1983040 < ·)).card := by
  have H : 1686≤ pop 13 (mask (2^13) 1983043 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=1983043) (m:=1989)
    (X:=2081344) (Y:=1983040) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_1 : 38037≤ (ap 2081344 12 7).card := by
  exact ap_block_add (by decide) sum_7_20 next_delta_7_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_2 : 1715≤ ((ap 2179648 12 7).filter (2081344 < ·)).card := by
  have H : 1715≤ pop 13 (mask (2^13) 2081347 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2081347) (m:=1989)
    (X:=2179648) (Y:=2081344) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_2 : 39752≤ (ap 2179648 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_1 next_delta_7_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_3 : 1701≤ ((ap 2277952 12 7).filter (2179648 < ·)).card := by
  have H : 1701≤ pop 13 (mask (2^13) 2179651 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2179651) (m:=1989)
    (X:=2277952) (Y:=2179648) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_3 : 41453≤ (ap 2277952 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_2 next_delta_7_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_4 : 1676≤ ((ap 2376256 12 7).filter (2277952 < ·)).card := by
  have H : 1676≤ pop 13 (mask (2^13) 2277955 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2277955) (m:=1989)
    (X:=2376256) (Y:=2277952) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_4 : 43129≤ (ap 2376256 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_3 next_delta_7_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_5 : 1656≤ ((ap 2474560 12 7).filter (2376256 < ·)).card := by
  have H : 1656≤ pop 13 (mask (2^13) 2376259 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2376259) (m:=1989)
    (X:=2474560) (Y:=2376256) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_5 : 44785≤ (ap 2474560 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_4 next_delta_7_5

end A287299FiniteAP
end

section
-- FiniteAPNext7Part1
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_6 : 1670≤ ((ap 2572864 12 7).filter (2474560 < ·)).card := by
  have H : 1670≤ pop 13 (mask (2^13) 2474563 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2474563) (m:=1989)
    (X:=2572864) (Y:=2474560) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_6 : 46455≤ (ap 2572864 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_5 next_delta_7_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_7 : 1661≤ ((ap 2671168 12 7).filter (2572864 < ·)).card := by
  have H : 1661≤ pop 13 (mask (2^13) 2572867 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2572867) (m:=1989)
    (X:=2671168) (Y:=2572864) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_7 : 48116≤ (ap 2671168 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_6 next_delta_7_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_8 : 1650≤ ((ap 2769472 12 7).filter (2671168 < ·)).card := by
  have H : 1650≤ pop 13 (mask (2^13) 2671171 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2671171) (m:=1989)
    (X:=2769472) (Y:=2671168) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_8 : 49766≤ (ap 2769472 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_7 next_delta_7_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_9 : 1647≤ ((ap 2867776 12 7).filter (2769472 < ·)).card := by
  have H : 1647≤ pop 13 (mask (2^13) 2769475 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2769475) (m:=1989)
    (X:=2867776) (Y:=2769472) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_9 : 51413≤ (ap 2867776 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_8 next_delta_7_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_10 : 1676≤ ((ap 2966080 12 7).filter (2867776 < ·)).card := by
  have H : 1676≤ pop 13 (mask (2^13) 2867779 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2867779) (m:=1989)
    (X:=2966080) (Y:=2867776) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_10 : 53089≤ (ap 2966080 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_9 next_delta_7_10

end A287299FiniteAP
end

section
-- FiniteAPNext7Part2
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_11 : 1635≤ ((ap 3064384 12 7).filter (2966080 < ·)).card := by
  have H : 1635≤ pop 13 (mask (2^13) 2966083 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2966083) (m:=1989)
    (X:=3064384) (Y:=2966080) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_11 : 54724≤ (ap 3064384 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_10 next_delta_7_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_12 : 1629≤ ((ap 3162688 12 7).filter (3064384 < ·)).card := by
  have H : 1629≤ pop 13 (mask (2^13) 3064387 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3064387) (m:=1989)
    (X:=3162688) (Y:=3064384) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_12 : 56353≤ (ap 3162688 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_11 next_delta_7_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_13 : 1701≤ ((ap 3260992 12 7).filter (3162688 < ·)).card := by
  have H : 1701≤ pop 13 (mask (2^13) 3162691 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3162691) (m:=1989)
    (X:=3260992) (Y:=3162688) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_13 : 58054≤ (ap 3260992 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_12 next_delta_7_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_14 : 1617≤ ((ap 3359296 12 7).filter (3260992 < ·)).card := by
  have H : 1617≤ pop 13 (mask (2^13) 3260995 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3260995) (m:=1989)
    (X:=3359296) (Y:=3260992) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_14 : 59671≤ (ap 3359296 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_13 next_delta_7_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_15 : 1671≤ ((ap 3457600 12 7).filter (3359296 < ·)).card := by
  have H : 1671≤ pop 13 (mask (2^13) 3359299 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3359299) (m:=1989)
    (X:=3457600) (Y:=3359296) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_15 : 61342≤ (ap 3457600 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_14 next_delta_7_15

end A287299FiniteAP
end

section
-- FiniteAPNext7Part3
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_16 : 1605≤ ((ap 3555904 12 7).filter (3457600 < ·)).card := by
  have H : 1605≤ pop 13 (mask (2^13) 3457603 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3457603) (m:=1989)
    (X:=3555904) (Y:=3457600) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_16 : 62947≤ (ap 3555904 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_15 next_delta_7_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_17 : 1607≤ ((ap 3654208 12 7).filter (3555904 < ·)).card := by
  have H : 1607≤ pop 13 (mask (2^13) 3555907 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3555907) (m:=1989)
    (X:=3654208) (Y:=3555904) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_17 : 64554≤ (ap 3654208 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_16 next_delta_7_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_18 : 1636≤ ((ap 3752512 12 7).filter (3654208 < ·)).card := by
  have H : 1636≤ pop 13 (mask (2^13) 3654211 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3654211) (m:=1989)
    (X:=3752512) (Y:=3654208) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_18 : 66190≤ (ap 3752512 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_17 next_delta_7_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_19 : 1625≤ ((ap 3850816 12 7).filter (3752512 < ·)).card := by
  have H : 1625≤ pop 13 (mask (2^13) 3752515 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3752515) (m:=1989)
    (X:=3850816) (Y:=3752512) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_19 : 67815≤ (ap 3850816 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_18 next_delta_7_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_7_20 : 1612≤ ((ap 3949120 12 7).filter (3850816 < ·)).card := by
  have H : 1612≤ pop 13 (mask (2^13) 3850819 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3850819) (m:=1989)
    (X:=3949120) (Y:=3850816) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_7_20 : 69427≤ (ap 3949120 12 7).card := by
  exact ap_block_add (by decide) next_sum_7_19 next_delta_7_20

end A287299FiniteAP
end

section
-- FiniteAPMillion11
namespace A287299FiniteAP
open A287299AnalyticAP

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem million_11 : 19080≤ (ap 1000000 12 11).card := by
  have H : 19080≤ pop 17 (mask (2^17) 1007 millionRows &&&
      A287299CSAUnbounded.ones 81920) := by decide +kernel
  exact H.trans (count_lower_cut (k:=17) (base:=1007) (m:=1001)
    (X:=1000000) (a:=11) (N:=81920) (by decide) (by decide) (by decide)
    (by decide) (by decide) millionRows_cover millionRows_inverse)

end A287299FiniteAP
end

section
-- FiniteAPGrid11Part0
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_1 : 896≤ ((ap 1049152 12 11).filter (1000000 < ·)).card := by
  have H : 896≤ pop 12 (mask (2^12) 1000007 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1000007) (m:=1426)
    (X:=1049152) (Y:=1000000) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_1 : 19976≤ (ap 1049152 12 11).card := by
  exact ap_block_add (by decide) million_11 delta_11_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_2 : 874≤ ((ap 1098304 12 11).filter (1049152 < ·)).card := by
  have H : 874≤ pop 12 (mask (2^12) 1049159 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1049159) (m:=1426)
    (X:=1098304) (Y:=1049152) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_2 : 20850≤ (ap 1098304 12 11).card := by
  exact ap_block_add (by decide) sum_11_1 delta_11_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_3 : 892≤ ((ap 1147456 12 11).filter (1098304 < ·)).card := by
  have H : 892≤ pop 12 (mask (2^12) 1098311 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1098311) (m:=1426)
    (X:=1147456) (Y:=1098304) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_3 : 21742≤ (ap 1147456 12 11).card := by
  exact ap_block_add (by decide) sum_11_2 delta_11_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_4 : 873≤ ((ap 1196608 12 11).filter (1147456 < ·)).card := by
  have H : 873≤ pop 12 (mask (2^12) 1147463 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1147463) (m:=1426)
    (X:=1196608) (Y:=1147456) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_4 : 22615≤ (ap 1196608 12 11).card := by
  exact ap_block_add (by decide) sum_11_3 delta_11_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_5 : 882≤ ((ap 1245760 12 11).filter (1196608 < ·)).card := by
  have H : 882≤ pop 12 (mask (2^12) 1196615 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1196615) (m:=1426)
    (X:=1245760) (Y:=1196608) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_5 : 23497≤ (ap 1245760 12 11).card := by
  exact ap_block_add (by decide) sum_11_4 delta_11_5

end A287299FiniteAP
end

section
-- FiniteAPGrid11Part1
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_6 : 873≤ ((ap 1294912 12 11).filter (1245760 < ·)).card := by
  have H : 873≤ pop 12 (mask (2^12) 1245767 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1245767) (m:=1426)
    (X:=1294912) (Y:=1245760) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_6 : 24370≤ (ap 1294912 12 11).card := by
  exact ap_block_add (by decide) sum_11_5 delta_11_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_7 : 876≤ ((ap 1344064 12 11).filter (1294912 < ·)).card := by
  have H : 876≤ pop 12 (mask (2^12) 1294919 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1294919) (m:=1426)
    (X:=1344064) (Y:=1294912) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_7 : 25246≤ (ap 1344064 12 11).card := by
  exact ap_block_add (by decide) sum_11_6 delta_11_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_8 : 857≤ ((ap 1393216 12 11).filter (1344064 < ·)).card := by
  have H : 857≤ pop 12 (mask (2^12) 1344071 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1344071) (m:=1426)
    (X:=1393216) (Y:=1344064) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_8 : 26103≤ (ap 1393216 12 11).card := by
  exact ap_block_add (by decide) sum_11_7 delta_11_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_9 : 868≤ ((ap 1442368 12 11).filter (1393216 < ·)).card := by
  have H : 868≤ pop 12 (mask (2^12) 1393223 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1393223) (m:=1426)
    (X:=1442368) (Y:=1393216) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_9 : 26971≤ (ap 1442368 12 11).card := by
  exact ap_block_add (by decide) sum_11_8 delta_11_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_10 : 874≤ ((ap 1491520 12 11).filter (1442368 < ·)).card := by
  have H : 874≤ pop 12 (mask (2^12) 1442375 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1442375) (m:=1426)
    (X:=1491520) (Y:=1442368) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_10 : 27845≤ (ap 1491520 12 11).card := by
  exact ap_block_add (by decide) sum_11_9 delta_11_10

end A287299FiniteAP
end

section
-- FiniteAPGrid11Part2
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_11 : 867≤ ((ap 1540672 12 11).filter (1491520 < ·)).card := by
  have H : 867≤ pop 12 (mask (2^12) 1491527 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1491527) (m:=1426)
    (X:=1540672) (Y:=1491520) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_11 : 28712≤ (ap 1540672 12 11).card := by
  exact ap_block_add (by decide) sum_11_10 delta_11_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_12 : 848≤ ((ap 1589824 12 11).filter (1540672 < ·)).card := by
  have H : 848≤ pop 12 (mask (2^12) 1540679 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1540679) (m:=1426)
    (X:=1589824) (Y:=1540672) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_12 : 29560≤ (ap 1589824 12 11).card := by
  exact ap_block_add (by decide) sum_11_11 delta_11_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_13 : 855≤ ((ap 1638976 12 11).filter (1589824 < ·)).card := by
  have H : 855≤ pop 12 (mask (2^12) 1589831 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1589831) (m:=1426)
    (X:=1638976) (Y:=1589824) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_13 : 30415≤ (ap 1638976 12 11).card := by
  exact ap_block_add (by decide) sum_11_12 delta_11_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_14 : 869≤ ((ap 1688128 12 11).filter (1638976 < ·)).card := by
  have H : 869≤ pop 12 (mask (2^12) 1638983 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1638983) (m:=1426)
    (X:=1688128) (Y:=1638976) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_14 : 31284≤ (ap 1688128 12 11).card := by
  exact ap_block_add (by decide) sum_11_13 delta_11_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_15 : 840≤ ((ap 1737280 12 11).filter (1688128 < ·)).card := by
  have H : 840≤ pop 12 (mask (2^12) 1688135 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1688135) (m:=1426)
    (X:=1737280) (Y:=1688128) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_15 : 32124≤ (ap 1737280 12 11).card := by
  exact ap_block_add (by decide) sum_11_14 delta_11_15

end A287299FiniteAP
end

section
-- FiniteAPGrid11Part3
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_16 : 855≤ ((ap 1786432 12 11).filter (1737280 < ·)).card := by
  have H : 855≤ pop 12 (mask (2^12) 1737287 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1737287) (m:=1426)
    (X:=1786432) (Y:=1737280) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_16 : 32979≤ (ap 1786432 12 11).card := by
  exact ap_block_add (by decide) sum_11_15 delta_11_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_17 : 850≤ ((ap 1835584 12 11).filter (1786432 < ·)).card := by
  have H : 850≤ pop 12 (mask (2^12) 1786439 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1786439) (m:=1426)
    (X:=1835584) (Y:=1786432) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_17 : 33829≤ (ap 1835584 12 11).card := by
  exact ap_block_add (by decide) sum_11_16 delta_11_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_18 : 854≤ ((ap 1884736 12 11).filter (1835584 < ·)).card := by
  have H : 854≤ pop 12 (mask (2^12) 1835591 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1835591) (m:=1426)
    (X:=1884736) (Y:=1835584) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_18 : 34683≤ (ap 1884736 12 11).card := by
  exact ap_block_add (by decide) sum_11_17 delta_11_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_19 : 882≤ ((ap 1933888 12 11).filter (1884736 < ·)).card := by
  have H : 882≤ pop 12 (mask (2^12) 1884743 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1884743) (m:=1426)
    (X:=1933888) (Y:=1884736) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_19 : 35565≤ (ap 1933888 12 11).card := by
  exact ap_block_add (by decide) sum_11_18 delta_11_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem delta_11_20 : 838≤ ((ap 1983040 12 11).filter (1933888 < ·)).card := by
  have H : 838≤ pop 12 (mask (2^12) 1933895 gridRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=12) (base:=1933895) (m:=1426)
    (X:=1983040) (Y:=1933888) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) gridRows_cover gridRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sum_11_20 : 36403≤ (ap 1983040 12 11).card := by
  exact ap_block_add (by decide) sum_11_19 delta_11_20

end A287299FiniteAP
end

section
-- FiniteAPNext11Part0
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_1 : 1690≤ ((ap 2081344 12 11).filter (1983040 < ·)).card := by
  have H : 1690≤ pop 13 (mask (2^13) 1983047 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=1983047) (m:=1989)
    (X:=2081344) (Y:=1983040) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_1 : 38093≤ (ap 2081344 12 11).card := by
  exact ap_block_add (by decide) sum_11_20 next_delta_11_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_2 : 1696≤ ((ap 2179648 12 11).filter (2081344 < ·)).card := by
  have H : 1696≤ pop 13 (mask (2^13) 2081351 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2081351) (m:=1989)
    (X:=2179648) (Y:=2081344) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_2 : 39789≤ (ap 2179648 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_1 next_delta_11_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_3 : 1680≤ ((ap 2277952 12 11).filter (2179648 < ·)).card := by
  have H : 1680≤ pop 13 (mask (2^13) 2179655 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2179655) (m:=1989)
    (X:=2277952) (Y:=2179648) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_3 : 41469≤ (ap 2277952 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_2 next_delta_11_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_4 : 1671≤ ((ap 2376256 12 11).filter (2277952 < ·)).card := by
  have H : 1671≤ pop 13 (mask (2^13) 2277959 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2277959) (m:=1989)
    (X:=2376256) (Y:=2277952) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_4 : 43140≤ (ap 2376256 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_3 next_delta_11_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_5 : 1670≤ ((ap 2474560 12 11).filter (2376256 < ·)).card := by
  have H : 1670≤ pop 13 (mask (2^13) 2376263 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2376263) (m:=1989)
    (X:=2474560) (Y:=2376256) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_5 : 44810≤ (ap 2474560 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_4 next_delta_11_5

end A287299FiniteAP
end

section
-- FiniteAPNext11Part1
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_6 : 1647≤ ((ap 2572864 12 11).filter (2474560 < ·)).card := by
  have H : 1647≤ pop 13 (mask (2^13) 2474567 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2474567) (m:=1989)
    (X:=2572864) (Y:=2474560) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_6 : 46457≤ (ap 2572864 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_5 next_delta_11_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_7 : 1684≤ ((ap 2671168 12 11).filter (2572864 < ·)).card := by
  have H : 1684≤ pop 13 (mask (2^13) 2572871 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2572871) (m:=1989)
    (X:=2671168) (Y:=2572864) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_7 : 48141≤ (ap 2671168 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_6 next_delta_11_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_8 : 1675≤ ((ap 2769472 12 11).filter (2671168 < ·)).card := by
  have H : 1675≤ pop 13 (mask (2^13) 2671175 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2671175) (m:=1989)
    (X:=2769472) (Y:=2671168) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_8 : 49816≤ (ap 2769472 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_7 next_delta_11_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_9 : 1661≤ ((ap 2867776 12 11).filter (2769472 < ·)).card := by
  have H : 1661≤ pop 13 (mask (2^13) 2769479 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2769479) (m:=1989)
    (X:=2867776) (Y:=2769472) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_9 : 51477≤ (ap 2867776 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_8 next_delta_11_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_10 : 1643≤ ((ap 2966080 12 11).filter (2867776 < ·)).card := by
  have H : 1643≤ pop 13 (mask (2^13) 2867783 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2867783) (m:=1989)
    (X:=2966080) (Y:=2867776) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_10 : 53120≤ (ap 2966080 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_9 next_delta_11_10

end A287299FiniteAP
end

section
-- FiniteAPNext11Part2
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_11 : 1630≤ ((ap 3064384 12 11).filter (2966080 < ·)).card := by
  have H : 1630≤ pop 13 (mask (2^13) 2966087 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=2966087) (m:=1989)
    (X:=3064384) (Y:=2966080) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_11 : 54750≤ (ap 3064384 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_10 next_delta_11_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_12 : 1643≤ ((ap 3162688 12 11).filter (3064384 < ·)).card := by
  have H : 1643≤ pop 13 (mask (2^13) 3064391 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3064391) (m:=1989)
    (X:=3162688) (Y:=3064384) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_12 : 56393≤ (ap 3162688 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_11 next_delta_11_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_13 : 1637≤ ((ap 3260992 12 11).filter (3162688 < ·)).card := by
  have H : 1637≤ pop 13 (mask (2^13) 3162695 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3162695) (m:=1989)
    (X:=3260992) (Y:=3162688) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_13 : 58030≤ (ap 3260992 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_12 next_delta_11_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_14 : 1619≤ ((ap 3359296 12 11).filter (3260992 < ·)).card := by
  have H : 1619≤ pop 13 (mask (2^13) 3260999 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3260999) (m:=1989)
    (X:=3359296) (Y:=3260992) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_14 : 59649≤ (ap 3359296 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_13 next_delta_11_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_15 : 1629≤ ((ap 3457600 12 11).filter (3359296 < ·)).card := by
  have H : 1629≤ pop 13 (mask (2^13) 3359303 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3359303) (m:=1989)
    (X:=3457600) (Y:=3359296) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_15 : 61278≤ (ap 3457600 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_14 next_delta_11_15

end A287299FiniteAP
end

section
-- FiniteAPNext11Part3
namespace A287299FiniteAP
open A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_16 : 1609≤ ((ap 3555904 12 11).filter (3457600 < ·)).card := by
  have H : 1609≤ pop 13 (mask (2^13) 3457607 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3457607) (m:=1989)
    (X:=3555904) (Y:=3457600) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_16 : 62887≤ (ap 3555904 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_15 next_delta_11_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_17 : 1637≤ ((ap 3654208 12 11).filter (3555904 < ·)).card := by
  have H : 1637≤ pop 13 (mask (2^13) 3555911 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3555911) (m:=1989)
    (X:=3654208) (Y:=3555904) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_17 : 64524≤ (ap 3654208 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_16 next_delta_11_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_18 : 1654≤ ((ap 3752512 12 11).filter (3654208 < ·)).card := by
  have H : 1654≤ pop 13 (mask (2^13) 3654215 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3654215) (m:=1989)
    (X:=3752512) (Y:=3654208) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_18 : 66178≤ (ap 3752512 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_17 next_delta_11_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_19 : 1598≤ ((ap 3850816 12 11).filter (3752512 < ·)).card := by
  have H : 1598≤ pop 13 (mask (2^13) 3752519 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3752519) (m:=1989)
    (X:=3850816) (Y:=3752512) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_19 : 67776≤ (ap 3850816 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_18 next_delta_11_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_delta_11_20 : 1643≤ ((ap 3949120 12 11).filter (3850816 < ·)).card := by
  have H : 1643≤ pop 13 (mask (2^13) 3850823 nextRows) := by decide +kernel
  exact H.trans (count_lower_block (k:=13) (base:=3850823) (m:=1989)
    (X:=3949120) (Y:=3850816) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) nextRows_cover nextRows_inverse)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem next_sum_11_20 : 69419≤ (ap 3949120 12 11).card := by
  exact ap_block_add (by decide) next_sum_11_19 next_delta_11_20

end A287299FiniteAP
end

section
-- TaggedWindowLogCert
namespace A287299TaggedTwelve
open Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
def logRatio (n : ℕ) : ℚ :=
  let p := 2^(Nat.log 2 n)
  ((n:ℚ)-(p:ℚ))/((n:ℚ)+(p:ℚ))

set_option maxHeartbeats 0 in
def logSeries (t : ℚ) : ℚ :=
  2*∑ j∈Finset.range 13, t^(2*j+1)/(2*(j:ℚ)+1)

set_option maxHeartbeats 0 in
def logLower (n : ℕ) : ℚ :=
  logSeries (logRatio n)+(Nat.log 2 n:ℚ)*(6931471803/10^10)

set_option maxHeartbeats 0 in
def logUpper (n : ℕ) : ℚ :=
  logSeries (logRatio n)+2*(logRatio n)^27/(1-(logRatio n)^2)+
    (Nat.log 2 n:ℚ)*(6931471808/10^10)

set_option maxHeartbeats 0 in
theorem log_enclosure {n : ℕ} (hn : 0< n) :
    (logLower n:ℝ) ≤ Real.log n ∧ Real.log n ≤ (logUpper n:ℝ) := by
  let k := Nat.log 2 n
  let p : ℕ := 2^k
  let N := (n:ℝ)
  let P := (p:ℝ)
  let t := (N-P)/(N+P)
  have hnR : 0< N := by unfold N; exact_mod_cast hn
  have hp0 : 0< p := by unfold p; positivity
  have hpR : 0< P := by unfold P; exact_mod_cast hp0
  have hpN := Nat.pow_log_le_self 2 hn.ne'
  have hPN : P≤ N := by
    change (p:ℝ)≤ (n:ℝ)
    exact_mod_cast hpN
  have ht0 : 0≤ t := by unfold t; exact div_nonneg (sub_nonneg.mpr hPN) (by positivity)
  have ht1 : t< 1 := by unfold t; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hEq : (1+t)/(1-t)=N/P := by
    unfold t
    have H : 0< N+P := by positivity
    field_simp [H.ne',hpR.ne']
    <;> ring
  have hPLog : Real.log P=(k:ℝ)*Real.log 2 := by unfold P p; push_cast; rw [Real.log_pow]
  have hNLog : Real.log N=Real.log (N/P)+(k:ℝ)*Real.log 2 := by
    rw [Real.log_div hnR.ne' hpR.ne',hPLog]
    ring
  have hlow := Real.sum_range_le_log_div ht0 ht1 13
  have hhigh := (abs_le.mp (Real.sum_range_sub_log_div_le
    (show |t|<1 by simpa only [abs_of_nonneg ht0]) 13)).2
  rw [hEq] at hlow hhigh
  rw [abs_of_nonneg ht0] at hhigh
  norm_num only [show 2*13+1=27 by decide] at hhigh
  have htRat : (logRatio n:ℝ)=t := by unfold logRatio t N P p k; push_cast; rfl
  have hS : (logSeries (logRatio n):ℝ)=
      2*∑ j∈Finset.range 13,t^(2*j+1)/(2*(j:ℝ)+1) := by
    unfold logSeries
    push_cast
    rw [htRat]
  have hk : 0≤ (k:ℝ) := by positivity
  have H2L : ((6931471803:ℝ)/10^10)≤ Real.log 2 := by
    norm_num
    linarith [Real.log_two_gt_d9]
  have H2U : Real.log 2≤ ((6931471808:ℝ)/10^10) := by
    norm_num
    linarith [Real.log_two_lt_d9]
  have HL := mul_le_mul_of_nonneg_left H2L hk
  have HU := mul_le_mul_of_nonneg_left H2U hk
  constructor
  · unfold logLower
    push_cast
    rw [hS]
    change 2*(∑ j∈Finset.range 13,t^(2*j+1)/(2*(j:ℝ)+1))+
      (k:ℝ)*(6931471803/10^10)≤ Real.log N
    linarith
  · unfold logUpper
    push_cast
    rw [hS,htRat]
    change Real.log N≤ 2*(∑ j∈Finset.range 13,t^(2*j+1)/(2*(j:ℝ)+1))+
      2*t^27/(1-t^2)+(k:ℝ)*(6931471808/10^10)
    rw [hNLog]
    apply add_le_add _ HU
    rw [show 2*t^27/(1-t^2)=2*(t^27/(1-t^2)) by ring]
    linarith only [hhigh]

end A287299TaggedTwelve
end

section
-- SieveNarrowHead
namespace A287299AnalyticAP
open scoped BigOperators
open A287299AnalyticPartition A287299AnalyticTailBridge
end A287299AnalyticAP
end

section
-- TaggedTwelveBridge
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators
end A287299TaggedTwelve
end

section
-- TaggedBoundedFar
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem raw_primeAP_any {x m a : ℕ} (hm : 0< m) :
    ((ap x m a).card:ℝ)≤ (x:ℝ)/m+1 := by
  by_cases h : a< m
  · exact A287299SieveAP.card_primeAP_le_raw hm h
  · have H : ap x m a=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2.2
      have hk := Nat.mod_lt p hm
      omega
    rw [H,Finset.card_empty,Nat.cast_zero]
    positivity

set_option maxHeartbeats 0 in
noncomputable def farQ (n x : ℕ) : Finset ℕ := A287299AnalyticFarScreen.qFar n x

set_option maxHeartbeats 0 in
theorem mem_farQ {n x q : ℕ} (hq : q∈farQ n x) :
    q.Prime ∧ q≠2 ∧ (q≤ 1009 ∨ q^6≤ n) ∧ far n x q := by
  classical
  exact (Finset.mem_filter.mp hq).2

set_option maxHeartbeats 0 in
theorem lane_cover_sums {n x : ℕ} (hx : 10^6≤ x) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    (lane n x).card ≤ (clean n).card + (∑ q∈taggedQ n x,(laneFiber n x q).card)
      + (∑ q∈farQ n x,(laneFiber n x q).card) + (killed n (·∣n)).card := by
  classical
  let V := (taggedQ n x).biUnion (laneFiber n x)
  let A := clean n
  let B := (farQ n x).biUnion (laneFiber n x)
  let C := killed n (·∣n)
  have hc : lane n x ⊆ (((A∪V)∪B)∪C) := by
    intro p hp
    have hB := lane_sub_bases hl hu hp
    by_cases h : p∈A
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))))
    · have h' : ¬ ∀ q ∈ Finset.range n, q.Prime → (q≤ 1009 ∨ q^6≤ n) → ¬ q^2∣(n-p^3)/2 :=
        fun hp' => h (Finset.mem_filter.mpr ⟨hB,hp'⟩)
      push Not at h'
      obtain ⟨q,hq,hprime,hsmall,hdiv⟩ := h'
      have hq2 : q≠2 := fun he => q2_never hm hB (he ▸ hdiv)
      have hq3 : q≠3 := fun he => lane_q3_never hm hl hu hp (he ▸ hdiv)
      have hq5 : 5≤ q := by
        have h := hprime.two_le
        by_contra! h'
        interval_cases q <;> contradiction
      have good (t : ℕ→Prop) (ht : t q) : p∈killed n t :=
        Finset.mem_filter.mpr ⟨hB,q,hq,hprime,hq2,hsmall,hdiv,ht⟩
      simp only [Finset.mem_union]
      by_cases hD : q∣n
      · exact Or.inr (good _ hD)
      · by_cases hX : q^3≤ x
        · have hqX := (Nat.le_self_pow (a:=q) (n:=3) (by decide)).trans hX
          have hQ : q∈taggedQ n x := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega),hprime,hq5,hD,hX⟩
          exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨q,hQ,Finset.mem_filter.mpr ⟨hp,hdiv⟩⟩)))
        · have h43 : 43< q := by
            by_contra! H
            have H' := Nat.pow_le_pow_left H 3
            norm_num at H'
            omega
          have hQ : q∈farQ n x :=
            Finset.mem_filter.mpr ⟨hq,hprime,hq2,hsmall,hD,h43,by omega⟩
          exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨q,hQ,Finset.mem_filter.mpr ⟨hp,hdiv⟩⟩))
  have hC := Finset.card_le_card hc
  have H := Finset.card_union_le ((A∪V)∪B) C
  have J := Finset.card_union_le (A∪V) B
  have K := Finset.card_union_le A V
  have hV : V.card≤∑ q∈taggedQ n x,(laneFiber n x q).card := Finset.card_biUnion_le
  have hW : B.card≤∑ q∈farQ n x,(laneFiber n x q).card := Finset.card_biUnion_le
  change _≤ A.card+_+_+C.card
  omega

set_option maxHeartbeats 0 in
theorem lane_far_bound {n x : ℕ} {y : ℝ} (hx : 10^6≤ x) (hy : 0< y) (hxy : (x:ℝ)=y^3)
    (hm : n%4=1) (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ∑ q∈farQ n x, ((laneFiber n x q).card:ℝ)≤
      ((x:ℝ)/12)*4*(1/y^2+1/(6*y))+
        (4+((2:ℝ)/3)*((101:ℝ)/100)*Real.sqrt x) := by
  let Q := farQ n x
  let z := ⌊((101:ℝ)/100)*Real.sqrt x⌋₊
  let A := Q.filter (fun q => q%3≠2)
  let B := Q.filter (fun q => ¬q%3≠2)
  have hZ : (z:ℝ)≤ ((101:ℝ)/100)*Real.sqrt x := Nat.floor_le (by positivity)
  have hA (q : ℕ) (hq : q∈Q) : q.Prime ∧ 5≤ q ∧ y≤ (q:ℝ) ∧ q≤ z := by
    obtain ⟨hp,_,hcut,hfar⟩ := mem_farQ hq
    have hyq : y≤ (q:ℝ) := by
      have hw : (x:ℝ) < (q:ℝ)^3 := by exact_mod_cast hfar.2.2
      by_contra! hh
      have hc : (q:ℝ)^3 ≤ y^3 := by gcongr
      linarith
    have hz := A287299AnalyticFarScreen.upper_q hx hu hcut
    exact ⟨hp,by have := hfar.2.1; omega,hyq,(Nat.le_floor_iff (by positivity : 0≤ ((101:ℝ)/100)*Real.sqrt x)).mpr hz⟩
  have ha := A287299AnalyticFarProgressions.lower_progression_stats
    (s:=A) (r:=1) (z:=z) hy (by
      intro q hq
      have H := Finset.mem_filter.mp hq
      obtain ⟨hp,h5,hyq,hqz⟩ := hA q H.1
      have hr := A287299AnalyticFarWeighted.residue hp h5
      exact ⟨hyq,hqz,by have := H.2; omega⟩)
  have hb := A287299AnalyticFarProgressions.lower_progression_stats
    (s:=B) (r:=5) (z:=z) hy (by
      intro q hq
      have H := Finset.mem_filter.mp hq
      obtain ⟨hp,h5,hyq,hqz⟩ := hA q H.1
      have hr := A287299AnalyticFarWeighted.residue hp h5
      exact ⟨hyq,hqz,by have := H.2; omega⟩)
  have hRoots : ∑ q∈Q, (roots q:ℝ) ≤ 4*((z:ℝ)/6+1) := by
    rw [←Finset.sum_filter_add_sum_filter_not (p:=(fun q => q%3≠2))]
    change (∑ q∈A,(roots q:ℝ))+(∑ q∈B,(roots q:ℝ))≤ _
    have h1 : (∑ q∈A,(roots q:ℝ)) = 3*(A.card:ℝ) := by
      calc
        _ = ∑ _∈A,(3:ℝ) := Finset.sum_congr rfl fun q hq => by
          simp [roots,(Finset.mem_filter.mp hq).2]
        _ = _ := by simp [mul_comm]
    have h2 : (∑ q∈B,(roots q:ℝ)) = (B.card:ℝ) := by
      calc
        _ = ∑ _∈B,(1:ℝ) := Finset.sum_congr rfl fun q hq => by
          have H := not_not.mp (Finset.mem_filter.mp hq).2
          simp [roots,H]
        _ = _ := by simp
    rw [h1,h2]
    linarith [ha.1,hb.1]
  have hInv : ∑ q∈Q, (roots q:ℝ)*(1/(q:ℝ)^2) ≤ 4*(1/y^2+1/(6*y)) := by
    rw [←Finset.sum_filter_add_sum_filter_not (p:=(fun q => q%3≠2))]
    change (∑ q∈A,(roots q:ℝ)*(1/(q:ℝ)^2))+(∑ q∈B,(roots q:ℝ)*(1/(q:ℝ)^2))≤ _
    have h1 : (∑ q∈A,(roots q:ℝ)*(1/(q:ℝ)^2)) = (3:ℝ)*(∑ q∈A,1/(q:ℝ)^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q hq => by simp [roots,(Finset.mem_filter.mp hq).2]
    have h2 : (∑ q∈B,(roots q:ℝ)*(1/(q:ℝ)^2)) = ∑ q∈B,1/(q:ℝ)^2 := by
      exact Finset.sum_congr rfl fun q hq => by simp [roots,not_not.mp (Finset.mem_filter.mp hq).2]
    rw [h1,h2]
    linarith [ha.2,hb.2]
  have hF {q : ℕ} (hq : q∈Q) : ((laneFiber n x q).card:ℝ) ≤
      ((x:ℝ)/12)*((roots q:ℝ)*(1/(q:ℝ)^2))+(roots q:ℝ) := by
    obtain ⟨hp,_,_,hfar⟩ := mem_farQ hq
    have hh := lane_fiber_bound hp (hA q hq).2.1 hfar.1 hm hl hu
      (show 0≤ (x:ℝ)/(12*q^2:ℕ)+1 by positivity)
      (fun a => raw_primeAP_any (x:=x) (m:=12*q^2) (a:=a) (by have := hp.pos; positivity))
    refine hh.trans_eq ?_
    push_cast
    ring
  calc
    _ ≤ ∑ q∈Q, (((x:ℝ)/12)*((roots q:ℝ)*(1/(q:ℝ)^2))+(roots q:ℝ)) :=
      Finset.sum_le_sum (fun q hq => hF hq)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      have hM := mul_le_mul_of_nonneg_left hInv (show 0≤ (x:ℝ)/12 by positivity)
      linarith

end A287299TaggedTwelve
end

section
-- TaggedWindowMonotone
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem log_rpow_ratio_decreases {A X d : ℝ} (hA : 0< A) (hAX : A≤ X)
    (hd : 0< d) (hLd : 1≤ d*Real.log A) :
    Real.log X / X^d ≤ Real.log A / A^d := by
  let R := (X/A)^d
  have hX : 0< X := hA.trans_le hAX
  have hY : 0< X/A := by positivity
  have hRY : 1≤ X/A := (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hAX)
  have hR : 1≤ R := Real.one_le_rpow hRY hd.le
  have hR0 : 0< R := by linarith
  have hD : 0< A^d := Real.rpow_pos_of_pos hA d
  have hE : A*(X/A)=X := by field_simp
  have hXP : X^d=A^d*R := by
    conv_lhs => rw [←hE]
    exact Real.mul_rpow hA.le hY.le
  have hLL : Real.log X = Real.log A+Real.log (X/A) := by
    conv_lhs => rw [←hE]
    rw [Real.log_mul hA.ne' hY.ne']
  have hL : Real.log R=d*Real.log (X/A) := Real.log_rpow hY d
  have hLB := Real.log_le_sub_one_of_pos hR0
  have hF := mul_le_mul_of_nonneg_right hLd (show 0≤ R-1 by linarith)
  have H : d*Real.log X ≤ d*(Real.log A*R) := by nlinarith
  have hS : Real.log X ≤ Real.log A*R := le_of_mul_le_mul_left H hd
  rw [hXP]
  refine (div_le_div_of_nonneg_right hS (by positivity)).trans_eq ?_
  field_simp

set_option maxHeartbeats 0 in
theorem log_AP_ratio_decreases {A X m : ℝ} (hm : 1≤ m) (hA : m< A) (hAX : A≤ X) :
    Real.log X/Real.log (X/m) ≤ Real.log A/Real.log (A/m) := by
  have hm0 : 0< m := by linarith
  have hA0 : 0< A := by linarith
  have hX0 : 0< X := by linarith
  have hmA : 1< A/m := (lt_div_iff₀ hm0).mpr (by simpa only [one_mul] using hA)
  have hmX : 1< X/m := (lt_div_iff₀ hm0).mpr (by simpa only [one_mul] using hA.trans_le hAX)
  have hLA := Real.log_pos hmA
  have hLX := Real.log_pos hmX
  have hM := Real.log_nonneg hm
  have H := Real.log_le_log hA0 hAX
  have HH := mul_le_mul_of_nonneg_left H hM
  apply (div_le_div_iff₀ hLX hLA).mpr
  rw [Real.log_div hA0.ne' hm0.ne',Real.log_div hX0.ne' hm0.ne']
  nlinarith

set_option maxHeartbeats 0 in
theorem fifth_error_ratio_decreases {A X m : ℝ} (hm : 0< m) (hA : 0< A) (hAX : A≤ X)
    (hL : 5≤ Real.log A) {k : ℕ} (hk : k≤ 4) :
    Real.log X/X*(fifth (X/m))^k ≤ Real.log A/A*(fifth (A/m))^k := by
  let R := fifth (X/A)
  have hX0 : 0< X := hA.trans_le hAX
  have hY : 0< X/A := by positivity
  have hRY : 1≤ X/A := (le_div_iff₀ hA).mpr (by simpa only [one_mul] using hAX)
  have hR : 1≤ R := fifth_lower hY.le (by simpa using hRY)
  have hR0 : 0< R := by linarith
  have hRp : R^5=X/A := fifth_pow hY.le
  have hE : X=A*R^5 := by rw [hRp]; field_simp
  have hLog : Real.log X=Real.log A+5*Real.log R := by
    conv_lhs => rw [hE]
    rw [Real.log_mul hA.ne' (by positivity),Real.log_pow R 5]
    norm_num
  have hll : Real.log X≤ Real.log A*R := by
    have H := Real.log_le_sub_one_of_pos hR0
    have HH := mul_le_mul_of_nonneg_right hL (show 0≤ R-1 by linarith)
    nlinarith
  have hp : fifth (X/m)=fifth (A/m)*R := by
    rw [show X/m=(A/m)*(X/A) by field_simp]
    exact fifth_mul (by positivity) hY.le
  have hRP : R^k≤ R^4 := pow_le_pow_right₀ hR hk
  have hRLogA : 0≤ Real.log A := by linarith
  have hLC : Real.log X*R^k ≤ Real.log A*R^5 := by
    have h1 := mul_le_mul_of_nonneg_right hll (show 0≤ R^k by positivity)
    have h2 := mul_le_mul_of_nonneg_left hRP (show 0≤ Real.log A*R by positivity)
    nlinarith [show (Real.log A*R)*R^4=Real.log A*R^5 by ring]
  rw [hp,mul_pow]
  calc
    _ = (Real.log X*R^k)/X*(fifth (A/m))^k := by ring
    _ ≤ (Real.log A*R^5)/X*(fifth (A/m))^k :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLC hX0.le) (pow_nonneg (fifth_nonneg (by positivity)) _)
    _ = _ := by nth_rw 1 [hE]; field_simp

set_option maxHeartbeats 0 in
theorem primeAP_fifth_raw {x m a : ℕ} (hm : 0< m) (hY : (1:ℝ)< (x:ℝ)/(m:ℝ))
    (hNorm : ∀ z : ℝ, 1≤ z → ((m.totient:ℝ)/(m:ℝ))*Real.log z ≤
      A287299SieveAP.coprimeHarmonic ⌊z⌋₊ m) :
    ((ap x m a).card:ℝ)≤
      ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log ((x:ℝ)/m))+
      (fifth ((x:ℝ)/m))^4+(fifth ((x:ℝ)/m))^2+1 := by
  let y : ℝ := (x:ℝ)/(m:ℝ)
  let r : ℝ := fifth y
  let z : ℝ := r^2
  have hy : 0< y := by linarith
  have hr : 1< r := by
    by_contra! h
    have H := pow_le_pow_left₀ (fifth_nonneg hy.le) h 5
    rw [fifth_pow hy.le (x:=y)] at H
    norm_num at H
    linarith
  have hZ : 1< z := by unfold z; nlinarith
  have H := A287299SieveAP.primeAP_of_harmonic_log (x:=x) (m:=m) (a:=a) (z:=z)
    hZ hm (hNorm z hZ.le)
  have hLog : Real.log z=((2:ℝ)/5)*Real.log y := by
    unfold z r fifth
    rw [Real.log_pow,Real.log_rpow hy]
    ring
  have hMain : (x:ℝ)/((m.totient:ℝ)*Real.log z) =
      ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log y) := by rw [hLog]; ring
  have hPow : z^2=r^4 := by unfold z; ring
  rw [hMain,hPow] at H
  exact H

end A287299TaggedTwelve
end

section
-- TaggedWindowCoeff
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def rawCoeff (A U m : ℕ) : ℝ :=
  4*Real.log U/(m:ℝ)+4*Real.log A/(A:ℝ)

set_option maxHeartbeats 0 in
noncomputable def sieveCoeff (A m : ℕ) : ℝ :=
  10*Real.log A/((m.totient:ℝ)*Real.log ((A:ℝ)/m))+
    (4*Real.log A/(A:ℝ))*((fifth ((A:ℝ)/m))^4+(fifth ((A:ℝ)/m))^2+1)

set_option maxHeartbeats 0 in
theorem log_at_least_five {A : ℕ} (hA : 10^6≤ A) : (5:ℝ)≤ Real.log A := by
  have H := Real.log_le_log (x:=(10:ℝ)^6) (by positivity) (show (10:ℝ)^6≤ A by exact_mod_cast hA)
  rw [Real.log_pow,Real.log_ten_eq] at H
  norm_num at H
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

set_option maxHeartbeats 0 in
theorem log_over_monotone {A X : ℕ} (hA : 10^6≤ A) (hAX : A≤ X) :
    Real.log X/(X:ℝ) ≤ Real.log A/(A:ℝ) := by
  have ha : (0:ℝ)< A := by exact_mod_cast (show 0< A by omega)
  simpa only [Real.rpow_one] using log_rpow_ratio_decreases (d:=1) ha
    (by exact_mod_cast hAX) (by norm_num) (by linarith [log_at_least_five hA])

set_option maxHeartbeats 0 in
theorem raw_AP_window {A x U m b : ℕ} (hA : 10^6≤ A) (hx : A≤ x) (hU : x≤ U) (hm : 0< m) :
    ((ap x m b).card:ℝ) ≤ scale12 x * rawCoeff A U m := by
  have hX : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hLog : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hs : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have hmon := Real.log_le_log hX (show (x:ℝ)≤ U by exact_mod_cast hU)
  have hM := div_le_div_of_nonneg_right (show 4*Real.log x≤ 4*Real.log U by linarith)
    (show 0≤ (m:ℝ) by positivity)
  have hE := mul_le_mul_of_nonneg_left (log_over_monotone hA hx) (by norm_num : (0:ℝ)≤ 4)
  have hQ : 4*Real.log x/(x:ℝ)≤ 4*Real.log A/(A:ℝ) := by
    simpa only [mul_div_assoc] using hE
  calc
    _ ≤ (x:ℝ)/m+1 := raw_primeAP_any hm
    _ = scale12 x*(4*Real.log x/(m:ℝ)+4*Real.log x/(x:ℝ)) := by
      rw [scale12_formula]
      field_simp [hX.ne',hLog.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hM hQ) hs

set_option maxHeartbeats 0 in
theorem sieve_AP_window {A x m b : ℕ} (hA : 10^6≤ A) (hAx : A≤ x) (hm : 1≤ m)
    (hmA : m< A)
    (hNorm : ∀ z : ℝ, 1≤ z → ((m.totient:ℝ)/(m:ℝ))*Real.log z ≤
      A287299SieveAP.coprimeHarmonic ⌊z⌋₊ m) :
    ((ap x m b).card:ℝ) ≤ scale12 x * sieveCoeff A m := by
  let L := Real.log x
  let K := Real.log A
  let y := (x:ℝ)/(m:ℝ)
  let Y := (A:ℝ)/(m:ℝ)
  have hm0 : 0< m := by omega
  have hmR : (0:ℝ)< m := by exact_mod_cast hm0
  have ha : (0:ℝ)< A := by exact_mod_cast (show 0< A by omega)
  have hx : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hLy : 1< y := (lt_div_iff₀ hmR).mpr (by simpa only [one_mul] using
    (show (m:ℝ)< x by exact_mod_cast (hmA.trans_le hAx)))
  have ht := primeAP_fifth_raw (x:=x) (m:=m) (a:=b) hm0 hLy hNorm
  have hL : 0< L := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hLy0 : 0< Real.log y := Real.log_pos hLy
  have hp0 : 0< (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm0
  have hS : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have hM := log_AP_ratio_decreases (show (1:ℝ)≤ m by exact_mod_cast hm)
    (show (m:ℝ)< A by exact_mod_cast hmA) (show (A:ℝ)≤ x by exact_mod_cast hAx)
  have hML := mul_le_mul_of_nonneg_left hM (show 0≤ (10:ℝ)/(m.totient:ℝ) by positivity)
  have he {k : ℕ} (hk : k≤ 4) := fifth_error_ratio_decreases (m:=(m:ℝ)) hmR ha
    (show (A:ℝ)≤ x by exact_mod_cast hAx) (log_at_least_five hA) hk
  have h1 := he (k:=4) (by decide)
  have h2 := he (k:=2) (by decide)
  have h3 := log_over_monotone hA hAx
  have hTot : 10*L/((m.totient:ℝ)*Real.log y)+4*L/(x:ℝ)*((fifth y)^4+(fifth y)^2+1) ≤ sieveCoeff A m := by
    unfold sieveCoeff
    change 10*L/((m.totient:ℝ)*Real.log y)+4*L/(x:ℝ)*((fifth y)^4+(fifth y)^2+1) ≤
      10*K/((m.totient:ℝ)*Real.log Y)+4*K/(A:ℝ)*((fifth Y)^4+(fifth Y)^2+1)
    have hEq1 : (10:ℝ)/(m.totient:ℝ)*(L/Real.log y)=10*L/((m.totient:ℝ)*Real.log y) := by ring
    have hEq2 : (10:ℝ)/(m.totient:ℝ)*(K/Real.log Y)=10*K/((m.totient:ℝ)*Real.log Y) := by ring
    change (10:ℝ)/(m.totient:ℝ)*(L/Real.log y)≤ (10:ℝ)/(m.totient:ℝ)*(K/Real.log Y) at hML
    rw [hEq1,hEq2] at hML
    change L/(x:ℝ)*(fifth y)^4≤ K/(A:ℝ)*(fifth Y)^4 at h1
    change L/(x:ℝ)*(fifth y)^2≤ K/(A:ℝ)*(fifth Y)^2 at h2
    change L/(x:ℝ)≤ K/(A:ℝ) at h3
    rw [show 4*L/(x:ℝ)*((fifth y)^4+(fifth y)^2+1) =
            4*(L/(x:ℝ)*(fifth y)^4+L/(x:ℝ)*(fifth y)^2+L/(x:ℝ)) by ring,
        show 4*K/(A:ℝ)*((fifth Y)^4+(fifth Y)^2+1) =
            4*(K/(A:ℝ)*(fifth Y)^4+K/(A:ℝ)*(fifth Y)^2+K/(A:ℝ)) by ring]
    linarith
  calc
    _ ≤ ((5:ℝ)/2)*(x:ℝ)/((m.totient:ℝ)*Real.log y)+(fifth y)^4+(fifth y)^2+1 := ht
    _ = scale12 x*(10*L/((m.totient:ℝ)*Real.log y)+4*L/(x:ℝ)*((fifth y)^4+(fifth y)^2+1)) := by
      rw [scale12_formula]
      change _=(x:ℝ)/(4*L)*_
      field_simp [hL.ne',hx.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTot hS

end A287299TaggedTwelve
end

section
-- TaggedTheta
namespace A287299TaggedTwelve
open A287299AnalyticAP
open scoped BigOperators
set_option maxHeartbeats 0 in
def primeUnitResidue (p : ℕ) : Prop := p%12=1 ∨ p%12=5 ∨ p%12=7 ∨ p%12=11
set_option maxHeartbeats 0 in
instance (p : ℕ) : Decidable (primeUnitResidue p) := inferInstanceAs
  (Decidable (p%12=1 ∨ p%12=5 ∨ p%12=7 ∨ p%12=11))
end A287299TaggedTwelve
end

section
-- TaggedWindowEnvelope
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
noncomputable def farCoeffPow (A : ℕ) : ℝ :=
  ((4:ℝ)/3)*(Real.log A/(A:ℝ)^((2:ℝ)/3))+
  ((2:ℝ)/9)*(Real.log A/(A:ℝ)^((1:ℝ)/3))+
  16*(Real.log A/(A:ℝ))+
  ((202:ℝ)/75)*(Real.log A/(A:ℝ)^((1:ℝ)/2))

set_option maxHeartbeats 0 in
theorem farCoeff_monotone {A x : ℕ} (hA : 10^6≤ A) (hx : A≤ x) :
    farCoeffPow x≤ farCoeffPow A := by
  have hA0 : (0:ℝ)< A := by exact_mod_cast (show 0< A by omega)
  have hAX : (A:ℝ)≤ x := by exact_mod_cast hx
  have LL := log_at_least_five hA
  have H1 := log_rpow_ratio_decreases (d:=(2:ℝ)/3) hA0 hAX (by norm_num) (by linarith)
  have H2 := log_rpow_ratio_decreases (d:=(1:ℝ)/3) hA0 hAX (by norm_num) (by linarith)
  have H3 := log_rpow_ratio_decreases (d:=(1:ℝ)/2) hA0 hAX (by norm_num) (by linarith)
  have H4 := log_over_monotone hA hx
  unfold farCoeffPow
  linarith

set_option maxHeartbeats 0 in
theorem farCoeff_scaled {x : ℕ} (hx : 10^6≤ x) :
    scale12 x * farCoeffPow x =
      ((x:ℝ)/12)*4*(1/((x:ℝ)^((1:ℝ)/3))^2+1/(6*((x:ℝ)^((1:ℝ)/3))))+
        (4+((2:ℝ)/3)*((101:ℝ)/100)*Real.sqrt x) := by
  let y := (x:ℝ)^((1:ℝ)/3)
  let r := Real.sqrt x
  have hx0 : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hy : 0< y := Real.rpow_pos_of_pos hx0 _
  have hr : 0< r := Real.sqrt_pos_of_pos hx0
  have hy2 : (x:ℝ)^((2:ℝ)/3)=y^2 := by
    unfold y
    rw [←Real.rpow_mul_natCast hx0.le]
    norm_num
  have hr2 : (x:ℝ)/r=r := by
    apply (div_eq_iff hr.ne').mpr
    exact (Real.mul_self_sqrt hx0.le).symm
  rw [scale12_formula]
  unfold farCoeffPow
  rw [hy2,←Real.sqrt_eq_rpow]
  change ((x:ℝ)/(4*Real.log x))*((4/3)*(Real.log x/y^2)+(2/9)*(Real.log x/y)+
      16*(Real.log x/(x:ℝ))+(202/75)*(Real.log x/r)) =
      ((x:ℝ)/12)*4*(1/y^2+1/(6*y))+(4+((2:ℝ)/3)*((101:ℝ)/100)*r)
  calc
    _ = ((x:ℝ)/y^2)/3+((x:ℝ)/y)/18+4+((101:ℝ)/150)*((x:ℝ)/r) := by
      field_simp [hx0.ne',hL.ne',hy.ne',hr.ne']
      <;> ring
    _ = _ := by rw [hr2]; ring

set_option maxHeartbeats 0 in
noncomputable def possQ (U : ℕ) : Finset ℕ :=
  (Finset.range (U+1)).filter fun q => q.Prime ∧ 5≤ q ∧ q^3≤ U

set_option maxHeartbeats 0 in
theorem tagQ_subset_poss {n x U : ℕ} (h : x≤ U) : taggedQ n x⊆possQ U := by
  intro q hq
  have hQ := mem_taggedQ hq
  have H := (Nat.le_self_pow (a:=q) (n:=3) (by decide)).trans hQ.2.2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hQ.1,hQ.2.1,hQ.2.2.2.trans h⟩

set_option maxHeartbeats 0 in
noncomputable def windowMiddle (A U : ℕ) : ℝ :=
  ∑ q∈possQ U, (roots q:ℝ)*min (rawCoeff A U (12*q^2)) (sieveCoeff A (12*q^2))

set_option maxHeartbeats 0 in
noncomputable def windowQuota (A : ℕ) : ℝ :=
  4*Real.log A/(A:ℝ)+sieveCoeff A 4/(Nat.log 2 (A^3):ℝ)

set_option maxHeartbeats 0 in
noncomputable def windowTotal (A U : ℕ) : ℝ :=
  windowMiddle A U+farCoeffPow A+(38:ℝ)/10000+windowQuota A

set_option maxHeartbeats 0 in
theorem window_mid_bound {n x A U : ℕ} (hA : 10^6≤ A) (hx : A≤ x) (hU : x≤ U)
    (hMod : ∀ q∈possQ U, 12*q^2< A) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ∑ q∈taggedQ n x, ((laneFiber n x q).card:ℝ)≤ scale12 x*windowMiddle A U := by
  have hX : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hQA := tagQ_subset_poss (n:=n) hU
  have hU' : 10^6≤ U := hA.trans (hx.trans hU)
  have hS : 0≤ scale12 x := by rw [scale12_formula]; positivity
  let T q := min (rawCoeff A U (12*q^2)) (sieveCoeff A (12*q^2))
  have hT (q : ℕ) (hq : q∈possQ U) : 0≤ T q := by
    have H := (Finset.mem_filter.mp hq).2
    have hqR : (0:ℝ)< q := by exact_mod_cast H.1.pos
    have hmR : (0:ℝ)< ((12*q^2:ℕ):ℝ) := by push_cast; positivity
    have HA : ((12*q^2:ℕ):ℝ)< (A:ℝ) := by exact_mod_cast hMod q hq
    have hY : (1:ℝ)< (A:ℝ)/(12*q^2:ℕ) := (lt_div_iff₀ hmR).mpr (by simpa only [one_mul])
    have hYL : 0< Real.log ((A:ℝ)/(12*q^2:ℕ)) := Real.log_pos hY
    have hUA : 0≤ Real.log U := by linarith [log_at_least_five hU']
    have hLA : 0≤ Real.log A := by linarith [log_at_least_five hA]
    unfold T
    rw [le_min_iff]
    constructor
    · unfold rawCoeff; positivity
    · unfold sieveCoeff; positivity
  have hPoint {q : ℕ} (hq : q∈taggedQ n x) :
      ((laneFiber n x q).card:ℝ) ≤ scale12 x*((roots q:ℝ)*T q) := by
    obtain ⟨hP,h5,hD,_⟩ := mem_taggedQ hq
    have hm0 : 0< (12*q^2:ℕ) := by have H := hP.pos; positivity
    refine (lane_fiber_bound hP h5 hD hm hl hu (mul_nonneg hS (hT q (hQA hq))) ?_).trans_eq (by ring)
    intro a
    have hF := raw_AP_window (b:=a) hA hx hU hm0
    have hV := sieve_AP_window (b:=a) hA hx (by omega : 1≤ 12*q^2) (hMod q (hQA hq))
      (fun z hz => A287299SieveAP.normalization_coprime_log12 hz hP h5)
    change ((ap x (12*q^2) a).card:ℝ) ≤ scale12 x *
      min (rawCoeff A U (12*q^2)) (sieveCoeff A (12*q^2))
    by_cases H : rawCoeff A U (12*q^2)≤ sieveCoeff A (12*q^2)
    · rw [min_eq_left H]; exact hF
    · rw [min_eq_right (le_of_not_ge H)]; exact hV
  calc
    _ ≤ ∑ q∈taggedQ n x, scale12 x*((roots q:ℝ)*T q) := Finset.sum_le_sum (fun q hq => hPoint hq)
    _ = scale12 x*(∑ q∈taggedQ n x,(roots q:ℝ)*T q) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hS
      exact Finset.sum_le_sum_of_subset_of_nonneg hQA (fun q hq _ => mul_nonneg (by positivity) (hT q hq))

end A287299TaggedTwelve
end

section
-- TaggedWindowProof
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators
set_option maxHeartbeats 0 in
theorem one_le_window_unit {A x : ℕ} (hA : 10^6≤ A) (hx : A≤ x) :
    (1:ℝ)≤ scale12 x*(4*Real.log A/(A:ℝ)) := by
  have hX0 : (0:ℝ)< x := by exact_mod_cast (show 0< x by omega)
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hs : 0≤ scale12 x := by rw [scale12_formula]; positivity
  have H := mul_le_mul_of_nonneg_left (log_over_monotone hA hx) (by norm_num : (0:ℝ)≤ 4)
  have H' : 4*Real.log x/(x:ℝ)≤ 4*Real.log A/(A:ℝ) := by simpa only [mul_div_assoc] using H
  have he : (1:ℝ)=scale12 x*(4*Real.log x/(x:ℝ)) := by
    rw [scale12_formula]
    field_simp [hX0.ne',hL.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_left H' hs

set_option maxHeartbeats 0 in
theorem quota_window {n x A : ℕ} (hA : 10^6≤ A) (hx : A≤ x)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    ((if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n : ℕ):ℝ)≤ scale12 x*windowQuota A := by
  let l := Nat.log 2 (A^3)
  have hn : A^3≤ n := (Nat.pow_le_pow_left hx 3).trans (by omega)
  have hA3 : 10^18≤ A^3 := by
    have H := Nat.pow_le_pow_left hA 3
    norm_num at H ⊢
    exact H
  have hL : 59≤ l := A287299AnalyticBudget.log_lower hA3
  have hl0 : (0:ℝ)< l := by exact_mod_cast (show 0< l by omega)
  have hlN : l≤ Nat.log 2 n := Nat.log_mono_right hn
  have hn2 : ¬n≤ 2000000 := by omega
  rw [if_neg hn2]
  let k := (bases n).card/Nat.log 2 n
  have hD : k*l≤ (bases n).card :=
    (Nat.mul_le_mul_left _ hlN).trans (Nat.div_mul_le_self _ _)
  have hDR : (k:ℝ)*(l:ℝ)≤ ((bases n).card:ℝ) := by exact_mod_cast hD
  have hbase := sieve_AP_window (b:=3) hA hx (by decide : 1≤ 4) (by omega : 4< A)
    (fun z hz => A287299SieveAP.normalization_coprime_log4 hz)
  rw [←bases_ap hl hu] at hbase
  have hUpper : (k:ℝ)≤ scale12 x*(sieveCoeff A 4/(l:ℝ)) := by
    have H := (le_div_iff₀ hl0).mpr (hDR.trans hbase)
    simpa only [mul_div_assoc] using H
  have h1 := one_le_window_unit hA hx
  push_cast
  change 1+(k:ℝ)≤ _
  unfold windowQuota
  rw [mul_add]
  exact add_le_add h1 hUpper
end A287299TaggedTwelve
end

section
-- TaggedWindowProofLocal
namespace A287299TaggedTwelve
open A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge
open scoped BigOperators

set_option maxHeartbeats 0 in
theorem exact_at_window_local {n x A U : ℕ}
    (hLC : ((99:ℝ)/100)*scale12 x≤ ((lane n x).card:ℝ))
    (hA : 10^6≤ A) (hx : A≤ x) (hU : x≤ U) (hMod : ∀ q∈possQ U,12*q^2< A)
    (hW : windowTotal A U < (99:ℝ)/100) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    (if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n)< (clean n).card := by
  have hx0 : 10^6≤ x := hA.trans hx
  have hL : 0< Real.log x := Real.log_pos (by exact_mod_cast (show 1< x by omega))
  have hS : 0< scale12 x := by rw [scale12_formula]; positivity
  have hMid := window_mid_bound hA hx hU hMod hm hl hu
  let y := (x:ℝ)^((1:ℝ)/3)
  have hy : 0< y := Real.rpow_pos_of_pos (by exact_mod_cast (show 0< x by omega)) _
  have hxy : (x:ℝ)=y^3 := by
    unfold y
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hFar := lane_far_bound hx0 hy hxy hm hl hu
  have HFar : ∑ q∈farQ n x, ((laneFiber n x q).card:ℝ)≤ scale12 x*farCoeffPow A := by
    refine hFar.trans ?_
    have hsc := farCoeff_scaled (x:=x) hx0
    change scale12 x*farCoeffPow x =
      ((x:ℝ)/12)*4*(1/y^2+1/(6*y))+(4+((2:ℝ)/3)*((101:ℝ)/100)*Real.sqrt x) at hsc
    rw [←hsc]
    exact mul_le_mul_of_nonneg_left (farCoeff_monotone hA hx) hS.le
  have hN : n≤ (2*x)^3 := by
    have H := Nat.pow_le_pow_left (show x+2≤ 2*x by omega) 3
    nlinarith
  have hD := A287299AnalyticDivScreen.loss_coefficient (by omega : 0< n) hm hx0 hN
  change ((killed n (·∣n)).card:ℝ)≤ ((19:ℝ)/10000)*scale x at hD
  have hDiv : ((killed n (·∣n)).card:ℝ)≤ scale12 x*((38:ℝ)/10000) := by
    unfold scale12
    linarith
  have hQ := quota_window hA hx hl hu
  have hB := lane_cover_sums hx0 hm hl hu
  have hBC : ((lane n x).card:ℝ)≤ ((clean n).card:ℝ)+
      (∑ q∈taggedQ n x,((laneFiber n x q).card:ℝ))+
      (∑ q∈farQ n x,((laneFiber n x q).card:ℝ))+
      ((killed n (·∣n)).card:ℝ) := by exact_mod_cast hB
  by_contra! h
  have hf : ((clean n).card:ℝ)≤ ((if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n : ℕ):ℝ) :=
    by exact_mod_cast h
  have H := mul_lt_mul_of_pos_left hW hS
  unfold windowTotal at H
  rw [mul_add,mul_add,mul_add] at H
  linarith
end A287299TaggedTwelve
end

section
-- TaggedWindowRat
namespace A287299TaggedTwelve
open A287299AnalyticAP
open scoped BigOperators

set_option maxHeartbeats 0 in
def powDen : ℕ := 10^6
set_option maxHeartbeats 0 in
def scoreDen : ℕ := 10^9

set_option maxHeartbeats 0 in
def roundUp (v : ℚ) : ℚ :=
  (⌈v*(scoreDen:ℚ)⌉:ℤ)/(scoreDen:ℚ)

set_option maxHeartbeats 0 in
theorem roundUp_le {v : ℚ} : v≤ roundUp v := by
  unfold roundUp
  apply (le_div_iff₀ (by norm_num [scoreDen])).mpr
  exact Int.le_ceil _

set_option maxHeartbeats 0 in
def rawRat (A U m : ℕ) : ℚ :=
  4*logUpper U/(m:ℚ)+4*logUpper A/(A:ℚ)

set_option maxHeartbeats 0 in
def sieveRat (A m b c : ℕ) : ℚ :=
  10*logUpper A/((m.totient:ℚ)*(logLower A-logUpper m))+
    (4*logUpper A/(A:ℚ))*((b:ℚ)/powDen+(c:ℚ)/powDen+1)

set_option maxHeartbeats 0 in
theorem fifth_pow_upper {A m k b : ℕ} (hm : 0< m)
    (H : A^k*powDen^5≤ m^k*b^5) :
    (fifth ((A:ℝ)/m))^k ≤ (b:ℝ)/powDen := by
  have hmR : (0:ℝ)< m := by exact_mod_cast hm
  have H' : (A:ℝ)^k*(powDen:ℝ)^5≤ (m:ℝ)^k*(b:ℝ)^5 := by exact_mod_cast H
  have hD : 0< (powDen:ℝ)^5 := by norm_num [powDen]
  have hmP : 0< (m:ℝ)^k := by positivity
  have h5 : ((fifth ((A:ℝ)/m))^k)^5≤ ((b:ℝ)/powDen)^5 := by
    rw [←pow_mul,show k*5=5*k by omega,pow_mul,fifth_pow (by positivity),div_pow,div_pow]
    exact (div_le_div_iff₀ hmP hD).mpr (by nlinarith [H'])
  by_contra! h
  exact (not_lt_of_ge h5) (pow_lt_pow_left₀ h (by positivity) (by decide : 5≠0))

set_option maxHeartbeats 0 in
theorem rawCoeff_le_rat {A U m : ℕ} (hA : 0< A) (hU : 0< U) :
    rawCoeff A U m≤ (rawRat A U m:ℝ) := by
  have hA := (log_enclosure hA).2
  have hU := (log_enclosure hU).2
  unfold rawCoeff rawRat
  push_cast
  gcongr

set_option maxHeartbeats 0 in
theorem sieveCoeff_le_rat {A m b c : ℕ} (hA : 10^6≤ A) (hm : 0< m)
    (hLog : logUpper m< logLower A) (hB : A^4*powDen^5≤ m^4*b^5)
    (hC : A^2*powDen^5≤ m^2*c^5) :
    sieveCoeff A m≤ (sieveRat A m b c:ℝ) := by
  have hA0 : 0< A := by omega
  have hAR : (0:ℝ)< A := by exact_mod_cast hA0
  have hmR : (0:ℝ)< m := by exact_mod_cast hm
  have hp : (0:ℝ)< m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hl := log_enclosure hA0
  have hr := log_enclosure hm
  have hD : 0< (logLower A:ℝ)-(logUpper m:ℝ) :=
    sub_pos.mpr (by exact_mod_cast hLog)
  have he : (logLower A:ℝ)-(logUpper m:ℝ)≤ Real.log ((A:ℝ)/m) := by
    rw [Real.log_div hAR.ne' hmR.ne']
    linarith [hl.1,hr.2]
  have hY : (0:ℝ)< Real.log ((A:ℝ)/m) := hD.trans_le he
  have hL : 0< Real.log A := by linarith [log_at_least_five hA]
  have hb := fifth_pow_upper (k:=4) hm hB
  have hc := fifth_pow_upper (k:=2) hm hC
  unfold sieveCoeff sieveRat
  push_cast
  have h1 : 10*Real.log A/((m.totient:ℝ)*Real.log ((A:ℝ)/m))≤
      10*(logUpper A:ℝ)/((m.totient:ℝ)*((logLower A:ℝ)-(logUpper m:ℝ))) := by
    calc
      _ ≤ 10*Real.log A/((m.totient:ℝ)*((logLower A:ℝ)-(logUpper m:ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left he hp.le)
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [hl.2]) (by positivity)
  have h2 : (4*Real.log A/(A:ℝ))*((fifth ((A:ℝ)/m))^4+(fifth ((A:ℝ)/m))^2+1)≤
      (4*(logUpper A:ℝ)/(A:ℝ))*((b:ℝ)/powDen+(c:ℝ)/powDen+1) := by
    have H1 : 4*Real.log A/(A:ℝ)≤ 4*(logUpper A:ℝ)/(A:ℝ) :=
      div_le_div_of_nonneg_right (by linarith [hl.2]) hAR.le
    have H2 : (fifth ((A:ℝ)/m))^4+(fifth ((A:ℝ)/m))^2+1≤
        (b:ℝ)/powDen+(c:ℝ)/powDen+1 := by linarith
    have hL0 : 0≤ (logUpper A:ℝ) := hL.le.trans hl.2
    exact mul_le_mul H1 H2 (by positivity) (by positivity)
  exact add_le_add h1 h2

end A287299TaggedTwelve
end

section
-- TaggedWindowData
namespace A287299TaggedTwelve
open A287299AnalyticAP
open scoped BigOperators

set_option maxHeartbeats 0 in
structure PowerRow where
  q : ℕ
  p4 : ℕ
  p2 : ℕ

set_option maxHeartbeats 0 in
structure WindowData where
  a : ℕ
  u : ℕ
  edge : ℕ
  ylo : ℕ
  slo : ℕ
  b4 : ℕ
  b2 : ℕ
  rows : List PowerRow

set_option maxHeartbeats 0 in
def primeSeq (z : ℕ) : List ℕ :=
  (List.range (z+1)).filter fun q => decide (q.Prime ∧ 5≤ q)

set_option maxHeartbeats 0 in
def rowPass (w : WindowData) (r : PowerRow) : Prop :=
  logUpper (12*r.q^2)< logLower w.a ∧
  12*r.q^2< w.a ∧
  w.a^4*powDen^5≤ (12*r.q^2)^4*r.p4^5 ∧
  w.a^2*powDen^5≤ (12*r.q^2)^2*r.p2^5

set_option maxHeartbeats 0 in
instance (w : WindowData) (r : PowerRow) : Decidable (rowPass w r) := inferInstanceAs
  (Decidable (logUpper (12*r.q^2)< logLower w.a ∧ 12*r.q^2< w.a ∧
    w.a^4*powDen^5≤ (12*r.q^2)^4*r.p4^5 ∧ w.a^2*powDen^5≤ (12*r.q^2)^2*r.p2^5))

set_option maxHeartbeats 0 in
def sieveRatFast (A m t b c : ℕ) : ℚ :=
  10*logUpper A/((t:ℚ)*(logLower A-logUpper m))+
    (4*logUpper A/(A:ℚ))*((b:ℚ)/powDen+(c:ℚ)/powDen+1)

set_option maxHeartbeats 0 in
def rowRat (w : WindowData) (r : PowerRow) : ℚ :=
  (roots r.q:ℚ)*roundUp (min (rawRat w.a w.u (12*r.q^2))
    (sieveRatFast w.a (12*r.q^2) (4*(r.q*(r.q-1))) r.p4 r.p2))

set_option maxHeartbeats 0 in
def farRat (w : WindowData) : ℚ :=
  ((4:ℚ)/3)*(logUpper w.a/((w.ylo:ℚ)/powDen)^2)+
  ((2:ℚ)/9)*(logUpper w.a/((w.ylo:ℚ)/powDen))+
  16*(logUpper w.a/(w.a:ℚ))+
  ((202:ℚ)/75)*(logUpper w.a/((w.slo:ℚ)/powDen))

set_option maxHeartbeats 0 in
def quotaRat (w : WindowData) : ℚ :=
  4*logUpper w.a/(w.a:ℚ)+sieveRat w.a 4 w.b4 w.b2/(Nat.log 2 (w.a^3):ℚ)

set_option maxHeartbeats 0 in
def totalRat (w : WindowData) : ℚ :=
  (w.rows.map (rowRat w)).sum + farRat w + (38:ℚ)/10000 + quotaRat w

set_option maxHeartbeats 0 in
structure ValidWindow (w : WindowData) : Prop where
  ha : 10^6≤ w.a
  hu : w.a≤ w.u
  edgeL : w.edge^3≤ w.u
  edgeU : w.u< (w.edge+1)^3
  seq : w.rows.map PowerRow.q=primeSeq w.edge
  row : w.rows.all (fun r => decide (rowPass w r))=true
  roots : 0< w.ylo ∧ 0< w.slo ∧
    w.ylo^3≤ w.a*powDen^3 ∧ w.slo^2≤ w.a*powDen^2
  quota : logUpper 4< logLower w.a ∧
    w.a^4*powDen^5≤ 4^4*w.b4^5 ∧ w.a^2*powDen^5≤ 4^2*w.b2^5
  pass : totalRat w< (99:ℚ)/100

set_option maxHeartbeats 0 in
theorem possQ_eq_seq {U K : ℕ} (hL : K^3≤ U) (hU : U< (K+1)^3) :
    possQ U=(primeSeq K).toFinset := by
  ext q
  simp only [possQ,primeSeq,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
    List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,hP,h5,hC⟩
    refine ⟨?_,hP,h5⟩
    by_contra! h
    have H := Nat.pow_le_pow_left (show K+1≤ q by omega) 3
    omega
  · rintro ⟨hQ,hP,h5⟩
    have H := (Nat.pow_le_pow_left (show q≤ K by omega) 3).trans hL
    have hq := (Nat.le_self_pow (a:=q) (n:=3) (by decide)).trans H
    exact ⟨hq,hP,h5,H⟩

set_option maxHeartbeats 0 in
theorem primeSeq_nodup (z : ℕ) : (primeSeq z).Nodup :=
  (List.nodup_range).filter _

set_option maxHeartbeats 0 in
theorem sum_row_lifts (F : ℕ→ℝ) (G : PowerRow→ℚ) {L : List PowerRow}
    (hN : (L.map PowerRow.q).Nodup) (hP : ∀ r∈L,F r.q≤ (G r:ℝ)) :
    ∑ q∈(L.map PowerRow.q).toFinset,F q ≤ ((L.map G).sum:ℝ) := by
  classical
  induction L with
  | nil => simp
  | cons a t ih =>
    have H := List.nodup_cons.mp hN
    rw [List.map_cons,List.toFinset_cons,Finset.sum_insert]
    · rw [List.map_cons,List.sum_cons,Rat.cast_add]
      exact add_le_add (hP a (by simp)) (ih H.2 (fun r hr => hP r (by simp [hr])))
    · exact fun h => H.1 (List.mem_toFinset.mp h)

set_option maxHeartbeats 0 in
theorem row_rat_bound {w : WindowData} (hA : 10^6≤ w.a) (hU : w.a≤ w.u) {r : PowerRow}
    (hprime : r.q.Prime) (hq : 5≤ r.q) (h : rowPass w r) :
    (roots r.q:ℝ)*min (rawCoeff w.a w.u (12*r.q^2)) (sieveCoeff w.a (12*r.q^2)) ≤ (rowRat w r:ℝ) := by
  have hA0 : 0< w.a := by omega
  have hU0 : 0< w.u := by omega
  have hr0 := hprime.pos
  have hm : 0< 12*r.q^2 := by positivity
  have hR := rawCoeff_le_rat (m:=12*r.q^2) hA0 hU0
  have hS := sieveCoeff_le_rat hA hm h.1 h.2.2.1 h.2.2.2
  have hh := min_le_min hR hS
  have hRR : ((min (rawRat w.a w.u (12*r.q^2)) (sieveRat w.a (12*r.q^2) r.p4 r.p2):ℚ):ℝ) ≤
      (roundUp (min (rawRat w.a w.u (12*r.q^2)) (sieveRat w.a (12*r.q^2) r.p4 r.p2)):ℝ) :=
    by exact_mod_cast (_root_.le_trans le_rfl roundUp_le)
  change min _ _≤ _ at hh
  have hC : min ((rawRat w.a w.u (12*r.q^2)):ℝ) ((sieveRat w.a (12*r.q^2) r.p4 r.p2):ℝ) =
      ((min (rawRat w.a w.u (12*r.q^2)) (sieveRat w.a (12*r.q^2) r.p4 r.p2):ℚ):ℝ) := by
    exact_mod_cast rfl
  rw [hC] at hh
  have hf : sieveRatFast w.a (12*r.q^2) (4*(r.q*(r.q-1))) r.p4 r.p2 =
      sieveRat w.a (12*r.q^2) r.p4 r.p2 := by
    unfold sieveRatFast sieveRat
    rw [totient_twelve_sq hprime hq]
  unfold rowRat
  rw [hf]
  push_cast
  exact mul_le_mul_of_nonneg_left (hh.trans hRR) (by positivity)

set_option maxHeartbeats 0 in
theorem midRat_bound {w : WindowData} (h : ValidWindow w) :
    windowMiddle w.a w.u≤ ((w.rows.map (rowRat w)).sum:ℝ) := by
  have he := possQ_eq_seq h.edgeL h.edgeU
  have hN : (w.rows.map PowerRow.q).Nodup := h.seq ▸ primeSeq_nodup w.edge
  unfold windowMiddle
  rw [he,←h.seq]
  apply sum_row_lifts _ (rowRat w) hN
  intro r hr
  have hqL : r.q∈primeSeq w.edge := by rw [←h.seq]; exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hq := of_decide_eq_true (List.mem_filter.mp hqL).2
  exact row_rat_bound h.ha h.hu hq.1 hq.2 (of_decide_eq_true ((List.all_eq_true.mp h.row) r hr))

end A287299TaggedTwelve
end

section
-- TaggedWindowValid
namespace A287299TaggedTwelve
open A287299AnalyticAP

set_option maxHeartbeats 0 in
theorem lowerRoot {A B k : ℕ} (hA : 0< A) (hk : k≠0)
    (H : B^k≤ A*powDen^k) :
    (B:ℝ)/powDen ≤ (A:ℝ)^((1:ℝ)/k) := by
  have H' : (B:ℝ)^k≤ (A:ℝ)*(powDen:ℝ)^k := by exact_mod_cast H
  have hD : 0< (powDen:ℝ)^k := by
    have : (0:ℝ)< powDen := by norm_num [powDen]
    positivity
  have haR : (0:ℝ)≤ A := by positivity
  have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
  have hpow : ((A:ℝ)^((1:ℝ)/k))^k=(A:ℝ) := by
    rw [←Real.rpow_mul_natCast haR,div_mul_cancel₀ _ hkR,Real.rpow_one]
  have hcmp : ((B:ℝ)/powDen)^k≤ ((A:ℝ)^((1:ℝ)/k))^k := by
    rw [div_pow,hpow]
    exact (div_le_iff₀ hD).mpr H'
  by_contra! h
  exact not_lt_of_ge hcmp (pow_lt_pow_left₀ h (by positivity) hk)

set_option maxHeartbeats 0 in
theorem farRat_bound {w : WindowData} (h : ValidWindow w) :
    farCoeffPow w.a≤ (farRat w:ℝ) := by
  have hA0 : 0< w.a := by have H := h.ha; omega
  have hY := lowerRoot hA0 (by decide : 3≠0) h.roots.2.2.1
  have hS := lowerRoot hA0 (by decide : 2≠0) h.roots.2.2.2
  have hY0 : (0:ℝ)< w.ylo := by exact_mod_cast h.roots.1
  have hS0 : (0:ℝ)< w.slo := by exact_mod_cast h.roots.2.1
  norm_num only [Nat.cast_ofNat] at hY hS
  have hD0 : (0:ℝ)< powDen := by norm_num [powDen]
  have hL := (log_enclosure hA0).2
  have hL0 : 0≤ Real.log w.a := by
    apply Real.log_nonneg
    exact_mod_cast (show 1≤ w.a by omega)
  have he : (w.a:ℝ)^((2:ℝ)/3)=((w.a:ℝ)^((1:ℝ)/3))^2 := by
    rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ)≤ w.a)]
    norm_num
  unfold farCoeffPow farRat
  push_cast
  rw [he]
  gcongr <;> first | positivity | linarith

set_option maxHeartbeats 0 in
theorem quotaRat_bound {w : WindowData} (h : ValidWindow w) :
    windowQuota w.a≤ (quotaRat w:ℝ) := by
  have hA0 : 0< w.a := by have H := h.ha; omega
  have hL := (log_enclosure hA0).2
  have hS := sieveCoeff_le_rat h.ha (by decide : 0< 4) h.quota.1 h.quota.2.1 h.quota.2.2
  unfold windowQuota quotaRat
  push_cast
  exact add_le_add (div_le_div_of_nonneg_right (by gcongr) (by positivity))
    (div_le_div_of_nonneg_right hS (by positivity))

set_option maxHeartbeats 0 in
theorem total_valid {w : WindowData} (h : ValidWindow w) :
    windowTotal w.a w.u < (99:ℝ)/100 := by
  have hh : (totalRat w:ℝ)< (99:ℝ)/100 := by
    have H := Rat.cast_lt (K:=ℝ).mpr h.pass
    norm_num at H ⊢
    exact H
  apply lt_of_le_of_lt _ hh
  unfold windowTotal totalRat
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add]
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  exact add_le_add (add_le_add (add_le_add (midRat_bound h) (farRat_bound h)) le_rfl) (quotaRat_bound h)

set_option maxHeartbeats 0 in
theorem mod_valid {w : WindowData} (h : ValidWindow w) : ∀ q∈possQ w.u,12*q^2< w.a := by
  rw [possQ_eq_seq h.edgeL h.edgeU,←h.seq]
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact (of_decide_eq_true ((List.all_eq_true.mp h.row) r hr) : rowPass w r).2.1

end A287299TaggedTwelve
end

section
-- LeafH2Support
namespace A287299ExactFiniteH2
open A287299TaggedTwelve A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge A287299FiniteAP

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem quantitative_log {l x d : ℕ} (hl0 : 0< l) (hlx : l≤ x)
    (hRat : ((d:ℚ)/5)≤ logLower l) : (d:ℝ)/5≤ Real.log x := by
  have H := (log_enclosure hl0).1
  have HR := (Rat.cast_le (K:=ℝ)).mpr hRat
  rw [Rat.cast_div] at HR
  norm_num only [Rat.cast_ofNat, Rat.cast_natCast] at HR
  exact HR.trans (H.trans
    (Real.log_le_log (by exact_mod_cast hl0) (by exact_mod_cast hlx)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem local_grid_step {n x L U c7 c11 d : ℕ} (hL : L≤ x) (hU : x≤ U)
    (hLog : (d:ℝ)/5≤ Real.log x) (hD : 0< d)
    (h7 : c7≤ (ap L 12 7).card) (h11 : c11≤ (ap L 12 11).card)
    (g7 : 99*U≤ 80*d*c7) (g11 : 99*U≤ 80*d*c11) :
    ((99:ℝ)/100)*scale12 x≤ ((lane n x).card:ℝ) := by
  have hd : (0:ℝ)< d := by exact_mod_cast hD
  have hxU : (x:ℝ)≤ U := by exact_mod_cast hU
  have step (c : ℕ) (g : 99*U≤ 80*d*c) : ((99:ℝ)/100)*scale12 x≤ c := by
    have gg : 99*(U:ℝ)≤ 80*(d:ℝ)*(c:ℝ) := by exact_mod_cast g
    have hd' : 0< Real.log x := by linarith
    have H := mul_le_mul_of_nonneg_left hLog (show 0≤ (c:ℝ) by positivity)
    rw [scale12_formula,←mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [gg,hxU,H])
  rcases tag_choices n with he|he
  · have H := h7.trans (Finset.card_le_card (ap_mono (a:=7) hL))
    have R : (c7:ℝ)≤ ((lane n x).card:ℝ) := by unfold lane; rw [he]; exact_mod_cast H
    exact (step c7 g7).trans R
  · have H := h11.trans (Finset.card_le_card (ap_mono (a:=11) hL))
    have R : (c11:ℝ)≤ ((lane n x).card:ℝ) := by unfold lane; rw [he]; exact_mod_cast H
    exact (step c11 g11).trans R

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem exact_at_valid_local {d : WindowData} (hd : ValidWindow d)
    {n x : ℕ} (hLC : ((99:ℝ)/100)*scale12 x≤ ((lane n x).card:ℝ))
    (hL : d.a≤ x) (hU : x≤ d.u) (hm : n%4=1)
    (hl : x^3+3≤ n) (hu : n≤ (x+1)^3+2) :
    (if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n)< (clean n).card :=
  exact_at_window_local hLC hd.ha hL hU (mod_valid hd) (total_valid hd) hm hl hu

end A287299ExactFiniteH2
end

section
-- LeafH2Rows
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def rows : List (ℕ×ℕ) := [(5,3),(7,3),(11,1),(13,12),(17,10),(19,8),(23,2),(29,17),(31,13),(37,34),(41,24),(43,18),(47,4),(53,31),(59,5),(61,56),(67,28),(71,6),(73,67),(79,33),(83,7),(89,52),(97,89),(101,59),(103,43),(107,9),(109,100),(113,66),(127,53),(131,11),(137,80),(139,58),(149,87),(151,63),(157,144),(163,68),(167,14),(173,101),(179,15),(181,166),(191,16),(193,177),(197,115),(199,83),(211,88),(223,93),(227,19),(229,210),(233,136),(239,20),(241,221),(251,21),(257,150),(263,22),(269,157),(271,113),(277,254),(281,164),(283,118),(293,171),(307,128),(311,26),(313,287),(317,185),(331,138),(337,309),(347,29),(349,320),(353,206),(359,30),(367,153),(373,342),(379,158),(383,32),(389,227),(397,364),(401,234),(409,375),(419,35),(421,386),(431,36),(433,397),(439,183),(443,37),(449,262),(457,419),(461,269),(463,193),(467,39),(479,40),(487,203),(491,41),(499,208),(503,42),(509,297),(521,304),(523,218),(541,496),(547,228),(557,325),(563,47),(569,332),(571,238),(577,529),(587,49),(593,346),(599,50),(601,551),(607,253),(613,562),(617,360),(619,258),(631,263),(641,374),(643,268),(647,54),(653,381),(659,55),(661,606),(673,617),(677,395),(683,57),(691,288),(701,409),(709,650),(719,60),(727,303),(733,672),(739,308),(743,62),(751,313),(757,694),(761,444),(769,705),(773,451),(787,328),(797,465),(809,472),(811,338),(821,479),(823,343),(827,69),(829,760),(839,70),(853,782),(857,500),(859,358),(863,72),(877,804),(881,514),(883,368),(887,74),(907,378),(911,76),(919,383),(929,542),(937,859),(941,549),(947,79),(953,556),(967,403),(971,81),(977,570),(983,82),(991,413),(997,914),(1009,925),(1013,591),(1019,85),(1021,936),(1031,86),(1033,947),(1039,433),(1049,612),(1051,438),(1061,619),(1063,443),(1069,980),(1087,453),(1091,91),(1093,1002),(1097,640),(1103,92),(1109,647),(1117,1024),(1123,468),(1129,1035),(1151,96),(1153,1057),(1163,97),(1171,488),(1181,689),(1187,99),(1193,696),(1201,1101),(1213,1112),(1217,710),(1223,102),(1229,717),(1231,513),(1237,1134),(1249,1145),(1259,105),(1277,745),(1279,533),(1283,107),(1289,752),(1291,538),(1297,1189),(1301,759),(1303,543),(1307,109),(1319,110),(1321,1211),(1327,553),(1361,794),(1367,114),(1373,801),(1381,1266),(1399,583),(1409,822),(1423,593),(1427,119),(1429,1310),(1433,836),(1439,120),(1447,603),(1451,121),(1453,1332),(1459,608),(1471,613),(1481,864),(1483,618),(1487,124),(1489,1365),(1493,871),(1499,125),(1511,126),(1523,127),(1531,638),(1543,643),(1549,1420),(1553,906),(1559,130),(1567,653),(1571,131),(1579,658),(1583,132),(1597,1464),(1601,934),(1607,134),(1609,1475),(1613,941),(1619,135),(1621,1486),(1627,678),(1637,955),(1657,1519),(1663,693),(1667,139),(1669,1530),(1693,1552),(1697,990),(1699,708),(1709,997),(1721,1004),(1723,718),(1733,1011),(1741,1596),(1747,728),(1753,1607),(1759,733),(1777,1629),(1783,743),(1787,149),(1789,1640),(1801,1651),(1811,151),(1823,152),(1831,763),(1847,154),(1861,1706),(1867,778),(1871,156),(1873,1717),(1877,1095),(1879,783),(1889,1102),(1901,1109),(1907,159),(1913,1116),(1931,161),(1933,1772),(1949,1137),(1951,813),(1973,1151),(1979,165),(1987,828),(1993,1827),(1997,1165),(1999,833),(2003,167),(2011,838),(2017,1849),(2027,169),(2029,1860),(2039,170),(2053,1882),(2063,172),(2069,1207),(2081,1214),(2083,868),(2087,174),(2089,1915),(2099,175),(2111,176),(2113,1937),(2129,1242),(2131,888),(2137,1959),(2141,1249),(2143,893),(2153,1256),(2161,1981),(2179,908),(2203,918),(2207,184),(2213,1291),(2221,2036),(2237,1305),(2239,933),(2243,187),(2251,938),(2267,189),(2269,2080),(2273,1326),(2281,2091),(2287,953),(2293,2102),(2297,1340),(2309,1347),(2311,963),(2333,1361),(2339,195),(2341,2146),(2347,978),(2351,196),(2357,1375),(2371,988),(2377,2179),(2381,1389),(2383,993),(2389,2190),(2393,1396),(2399,200),(2411,201),(2417,1410),(2423,202),(2437,2234),(2441,1424),(2447,204),(2459,205),(2467,1028),(2473,2267),(2477,1445),(2503,1043),(2521,2311),(2531,211),(2539,1058),(2543,212),(2549,1487),(2551,1063),(2557,2344),(2579,215),(2591,216),(2593,2377),(2609,1522),(2617,2399),(2621,1529),(2633,1536),(2647,1103),(2657,1550),(2659,1108),(2663,222),(2671,1113),(2677,2454),(2683,1118),(2687,224),(2689,2465),(2693,1571),(2699,225),(2707,1128),(2711,226),(2713,2487),(2719,1133),(2729,1592),(2731,1138),(2741,1599),(2749,2520),(2753,1606),(2767,1153),(2777,1620),(2789,1627),(2791,1163),(2797,2564),(2801,1634),(2803,1168),(2819,235),(2833,2597),(2837,1655),(2843,237),(2851,1188),(2857,2619),(2861,1669),(2879,240),(2887,1203),(2897,1690),(2903,242),(2909,1697),(2917,2674),(2927,244),(2939,245),(2953,2707),(2957,1725),(2963,247),(2969,1732),(2971,1238),(2999,250),(3001,2751),(3011,251),(3019,1258),(3023,252),(3037,2784),(3041,1774),(3049,2795),(3061,2806),(3067,1278),(3079,1283),(3083,257),(3089,1802),(3109,2850),(3119,260),(3121,2861),(3137,1830),(3163,1318),(3167,264),(3169,2905),(3181,2916),(3187,1328),(3191,266),(3203,267),(3209,1872),(3217,2949),(3221,1879),(3229,2960),(3251,271),(3253,2982),(3257,1900),(3259,1358),(3271,1363),(3299,275),(3301,3026),(3307,1378),(3313,3037),(3319,1383),(3323,277),(3329,1942),(3331,1388),(3343,1393),(3347,279),(3359,280),(3361,3081),(3371,281),(3373,3092),(3389,1977),(3391,1413),(3407,284),(3413,1991),(3433,3147),(3449,2012),(3457,3169),(3461,2019),(3463,1443),(3467,289),(3469,3180),(3491,291),(3499,1458),(3511,1463),(3517,3224),(3527,294),(3529,3235),(3533,2061),(3539,295),(3541,3246),(3547,1478),(3557,2075),(3559,1483),(3571,1488),(3581,2089),(3583,1493),(3593,2096),(3607,1503),(3613,3312),(3617,2110),(3623,302),(3631,1513),(3637,3334),(3643,1518),(3659,305),(3671,306),(3673,3367),(3677,2145),(3691,1538),(3697,3389),(3701,2159),(3709,3400),(3719,310),(3727,1553),(3733,3422),(3739,1558),(3761,2194),(3767,314),(3769,3455),(3779,315),(3793,3477),(3797,2215),(3803,317),(3821,2229),(3823,1593),(3833,2236),(3847,1603),(3851,321),(3853,3532),(3863,322),(3877,3554),(3881,2264),(3889,3565),(3907,1628),(3911,326),(3917,2285),(3919,1633),(3923,327),(3929,2292),(3931,1638),(3943,1643),(3947,329),(3967,1653),(3989,2327),(4001,2334),(4003,1668),(4007,334),(4013,2341),(4019,335),(4021,3686),(4027,1678),(4049,2362),(4051,1688),(4057,3719),(4073,2376),(4079,340),(4091,341),(4093,3752),(4099,1708),(4111,1713),(4127,344),(4129,3785),(4133,2411),(4139,345),(4153,3807),(4157,2425),(4159,1733),(4177,3829),(4201,3851),(4211,351),(4217,2460),(4219,1758),(4229,2467),(4231,1763),(4241,2474),(4243,1768),(4253,2481),(4259,355),(4261,3906),(4271,356),(4273,3917),(4283,357),(4289,2502),(4297,3939),(4327,1803),(4337,2530),(4339,1808),(4349,2537),(4357,3994),(4363,1818),(4373,2551),(4391,366),(4397,2565),(4409,2572),(4421,2579),(4423,1843),(4441,4071),(4447,1853),(4451,371),(4457,2600),(4463,372),(4481,2614),(4483,1868),(4493,2621),(4507,1878),(4513,4137),(4517,2635),(4519,1883),(4523,377),(4547,379),(4549,4170),(4561,4181),(4567,1903),(4583,382),(4591,1913),(4597,4214),(4603,1918),(4621,4236),(4637,2705),(4639,1933),(4643,387),(4649,2712),(4651,1938),(4657,4269),(4663,1943),(4673,2726),(4679,390),(4691,391),(4703,392),(4721,2754),(4723,1968),(4729,4335),(4733,2761),(4751,396),(4759,1983),(4783,1993),(4787,399),(4789,4390),(4793,2796),(4799,400),(4801,4401),(4813,4412),(4817,2810),(4831,2013),(4861,4456),(4871,406),(4877,2845),(4889,2852),(4903,2043),(4909,4500),(4919,410),(4931,411),(4933,4522),(4937,2880),(4943,412),(4951,2063),(4957,4544),(4967,414),(4969,4555),(4973,2901),(4987,2078),(4993,4577),(4999,2083),(5003,417),(5009,2922),(5011,2088),(5021,2929),(5023,2093),(5039,420),(5051,421),(5059,2108),(5077,4654),(5081,2964),(5087,424),(5099,425),(5101,4676),(5107,2128),(5113,4687),(5119,2133),(5147,429),(5153,3006),(5167,2153),(5171,431),(5179,2158),(5189,3027),(5197,4764),(5209,4775),(5227,2178),(5231,436),(5233,4797),(5237,3055),(5261,3069),(5273,3076),(5279,440),(5281,4841),(5297,3090),(5303,442),(5309,3097),(5323,2218),(5333,3111),(5347,2228),(5351,446),(5381,3139),(5387,449),(5393,3146),(5399,450),(5407,2253),(5413,4962),(5417,3160),(5419,2258),(5431,2263),(5437,4984),(5441,3174),(5443,2268),(5449,4995),(5471,456),(5477,3195),(5479,2283),(5483,457),(5501,3209),(5503,2293),(5507,459),(5519,460),(5521,5061),(5527,2303),(5531,461),(5557,5094),(5563,2318),(5569,5105),(5573,3251),(5581,5116),(5591,466),(5623,2343),(5639,470),(5641,5171),(5647,2353),(5651,471),(5653,5182),(5657,3300),(5659,2358),(5669,3307),(5683,2368),(5689,5215),(5693,3321),(5701,5226),(5711,476),(5717,3335),(5737,5259),(5741,3349),(5743,2393),(5749,5270),(5779,2408),(5783,482),(5791,2413),(5801,3384),(5807,484),(5813,3391),(5821,5336),(5827,2428),(5839,2433),(5843,487),(5849,3412),(5851,2438),(5857,5369),(5861,3419),(5867,489),(5869,5380),(5879,490),(5881,5391),(5897,3440),(5903,492),(5923,2468),(5927,494),(5939,495),(5953,5457),(5981,3489),(5987,499),(6007,2503),(6011,501),(6029,3517),(6037,5534),(6043,2518),(6047,504),(6053,3531),(6067,2528),(6073,5567),(6079,2533),(6089,3552),(6091,2538),(6101,3559),(6113,3566),(6121,5611),(6131,511),(6133,5622),(6143,512),(6151,2563),(6163,2568),(6173,3601),(6197,3615),(6199,2583),(6203,517),(6211,2588),(6217,5699),(6221,3629),(6229,5710),(6247,2603),(6257,3650),(6263,522),(6269,3657),(6271,2613),(6277,5754),(6287,524),(6299,525),(6301,5776),(6311,526),(6317,3685),(6323,527),(6329,3692),(6337,5809),(6343,2643),(6353,3706),(6359,530),(6361,5831),(6367,2653),(6373,5842),(6379,2658),(6389,3727),(6397,5864),(6421,5886),(6427,2678),(6449,3762),(6451,2688),(6469,5930),(6473,3776),(6481,5941),(6491,541),(6521,3804),(6529,5985),(6547,2728),(6551,546),(6553,6007),(6563,547),(6569,3832),(6571,2738),(6577,6029),(6581,3839),(6599,550),(6607,2753),(6619,2758),(6637,6084),(6653,3881),(6659,555),(6661,6106),(6673,6117),(6679,2783),(6689,3902),(6691,2788),(6701,3909),(6703,2793),(6709,6150),(6719,560),(6733,6172),(6737,3930),(6761,3944),(6763,2818),(6779,565),(6781,6216),(6791,566),(6793,6227),(6803,567),(6823,2843),(6827,569),(6829,6260),(6833,3986),(6841,6271),(6857,4000),(6863,572),(6869,4007),(6871,2863),(6883,2868),(6899,575),(6907,2878),(6911,576),(6917,4035),(6947,579),(6949,6370),(6959,580),(6961,6381),(6967,2903),(6971,581),(6977,4070),(6983,582),(6991,2913),(6997,6414),(7001,4084),(7013,4091),(7019,585),(7027,2928),(7039,2933),(7043,587),(7057,6469),(7069,6480),(7079,590),(7103,592),(7109,4147),(7121,4154),(7127,594),(7129,6535),(7151,596),(7159,2983),(7177,6579),(7187,599),(7193,4196),(7207,3003),(7211,601),(7213,6612),(7219,3008),(7229,4217),(7237,6634),(7243,3018),(7247,604),(7253,4231),(7283,607),(7297,6689),(7307,609),(7309,6700),(7321,6711),(7331,611),(7333,6722),(7349,4287),(7351,3063),(7369,6755),(7393,6777),(7411,3088),(7417,6799),(7433,4336),(7451,621),(7457,4350),(7459,3108),(7477,6854),(7481,4364),(7487,624),(7489,6865),(7499,625),(7507,3128),(7517,4385),(7523,627),(7529,4392),(7537,6909),(7541,4399),(7547,629),(7549,6920),(7559,630),(7561,6931),(7573,6942),(7577,4420),(7583,632),(7589,4427),(7591,3163),(7603,3168),(7607,634),(7621,6986),(7639,3183),(7643,637),(7649,4462),(7669,7030),(7673,4476),(7681,7041),(7687,3203),(7691,641),(7699,3208),(7703,642),(7717,7074),(7723,3218),(7727,644),(7741,7096),(7753,7107),(7757,4525),(7759,3233),(7789,7140),(7793,4546),(7817,4560),(7823,652),(7829,4567),(7841,4574),(7853,4581),(7867,3278),(7873,7217),(7877,4595),(7879,3283),(7883,657),(7901,4609),(7907,659),(7919,660),(7927,3303),(7933,7272),(7937,4630),(7949,4637),(7951,3313),(7963,3318),(7993,7327),(8009,4672),(8011,3338),(8017,7349),(8039,670),(8053,7382),(8059,3358),(8069,4707),(8081,4714),(8087,674),(8089,7415),(8093,4721),(8101,7426),(8111,676),(8117,4735),(8123,677),(8147,679),(8161,7481),(8167,3403),(8171,681),(8179,3408),(8191,3413),(8209,7525),(8219,685),(8221,7536),(8231,686),(8233,7547),(8237,4805),(8243,687),(8263,3443),(8269,7580),(8273,4826),(8287,3453),(8291,691),(8293,7602),(8297,4840),(8311,3463),(8317,7624),(8329,7635),(8353,7657),(8363,697),(8369,4882),(8377,7679),(8387,699),(8389,7690),(8419,3508),(8423,702),(8429,4917),(8431,3513),(8443,3518),(8447,704),(8461,7756)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover (q : ℕ) (h : q.Prime) (h5 : 5≤ q) (hQ : q< 8467) :
    q∈rows.map Prod.fst := by
  have H : rows.map Prod.fst =
      (List.range 8467).filter (fun n => decide (5≤ n) && testPrime n) := by decide +kernel
  rw [H]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hQ,by simp [h5,testPrime_eq,h]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem inverse : rows.all (fun r => decide (12*r.2%r.1=1))=true := by decide +kernel

end A287299ExactFiniteH2
end

section
-- PopByte
namespace A287299ExactFiniteH2
open A287299FiniteAP
set_option maxHeartbeats 0 in
def popByte (n : ℕ) : ℕ :=
  let v := n % 256
  let a := (v &&& 85) + ((v >>> 1) &&& 85)
  let b := (a &&& 51) + ((a >>> 2) &&& 51)
  (b &&& 15) + (b >>> 4)

theorem pop_mod_byte (n : ℕ) : pop 3 (n % 256) = pop 3 n := by
  rw [pop_eq,pop_eq]
  apply Finset.sum_congr rfl
  intro i hi
  have H : i < 8 := Finset.mem_range.mp hi
  rw [show (256:ℕ) = 2^8 by decide,Nat.testBit_mod_two_pow]
  simp [H]

set_option maxHeartbeats 0 in
theorem popByte_eq (n : ℕ) : popByte n = pop 3 n := by
  have h : ∀ i : Fin 256, popByte i.val = pop 3 i.val := by decide +kernel
  have hh := h ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  have hv : popByte (n % 256) = popByte n := by simp [popByte]
  simpa only [hv,pop_mod_byte] using hh

def popFast : ℕ → ℕ → ℕ
  | 0,n => popByte n
  | k+1,n =>
    let d := 2^(k+3)
    popFast k (n &&& A287299CSAUnbounded.ones d)+popFast k (n >>> d)

theorem popFast_eq (k n : ℕ) : popFast k n = pop (k+3) n := by
  induction k generalizing n with
  | zero => exact popByte_eq n
  | succ k ih => simp only [popFast,ih,pop]

end A287299ExactFiniteH2
end

section
-- GeomMask
namespace A287299ExactFiniteH2
open A287299FastSquareNat

set_option maxHeartbeats 0 in
theorem repeated_mul_geom {d : ℕ} (hd : 0 < d) (k : ℕ) :
    repeated d k * (2^d-1) = 2^(d*2^k)-1 := by
  induction k with
  | zero => simp [repeated]
  | succ k ih =>
    let a := repeated d k
    let A : ℕ := 2^(d*2^k)
    let B : ℕ := 2^d-1
    have ih' : a*B = A-1 := ih
    have hB : 0 < B := by
      unfold B
      exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1< (2:ℕ)) hd.ne')
    have hA : 0 < A := Nat.two_pow_pos _
    have ha : a < A := by have H := Nat.le_mul_of_pos_right a hB; omega
    have hjoin : a ||| (a <<< (d*2^k)) = a*(A+1) := by
      rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt ha,Nat.shiftLeft_eq,Nat.mul_add,Nat.mul_one]
    rw [repeated,show d*2^(k+1)=d*2^k+d*2^k by rw [pow_succ]; ring,pow_add]
    change (a ||| (a <<< (d*2^k))) * B = A*A-1
    rw [hjoin, show a*(A+1)*B=(a*B)*(A+1) by ring,ih',Nat.sub_mul,one_mul]
    rw [Nat.mul_add,Nat.mul_one]
    omega

set_option maxHeartbeats 0 in
def geometric (d k : ℕ) : ℕ := (2^(d*2^k)-1)/(2^d-1)

set_option maxHeartbeats 0 in
theorem geometric_eq {d : ℕ} (hd : 0 < d) (k : ℕ) :
    geometric d k = repeated d k := by
  have hb : 0 < 2^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1< (2:ℕ)) hd.ne')
  unfold geometric
  rw [←repeated_mul_geom hd k]
  exact Nat.mul_div_cancel _ hb

end A287299ExactFiniteH2
end

section
-- GeomAP
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299Segment A287299FastSquareNat

set_option maxHeartbeats 0 in
def rowGeom (w base : ℕ) (u : ℕ×ℕ) : ℕ :=
  let r := (first base 0 u.1*u.2)%u.1
  if r < w then geometric u.1 ((w/u.1).log2+1) <<< r else 0

set_option maxHeartbeats 0 in
theorem rowGeom_eq (w base : ℕ) (u : ℕ×ℕ) (hd : 0 < u.1) :
    rowGeom w base u = row w base u := by
  simp only [rowGeom,row,progNat,geometric_eq hd]

set_option maxHeartbeats 0 in
def maskGeom (w base : ℕ) (rs : List (ℕ×ℕ)) : ℕ :=
  let ones := A287299CSAUnbounded.ones w
  ones ^^^ (ones &&& A287299CSAStream.merge (rs.map (rowGeom w base)))

set_option maxHeartbeats 0 in
theorem maskGeom_eq (w base : ℕ) (rs : List (ℕ×ℕ))
    (h : ∀ u ∈ rs, 0 < u.1) : maskGeom w base rs = mask w base rs := by
  unfold maskGeom mask
  have H : rs.map (rowGeom w base) = rs.map (row w base) :=
    List.map_congr_left (fun u hu => rowGeom_eq w base u (h u hu))
  rw [H]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rows_pos : ∀ u ∈ rows, 0 < u.1 := by
  have H : rows.all (fun r => decide (0 < r.1))=true := by decide +kernel
  exact fun u hu => of_decide_eq_true (List.all_eq_true.mp H u hu)

set_option maxHeartbeats 0 in
theorem maskGeom_rows_eq (w base : ℕ) : maskGeom w base rows = mask w base rows :=
  maskGeom_eq w base rows rows_pos

end A287299ExactFiniteH2
end

section
-- BoundedRows
namespace A287299ExactFiniteH2
open A287299FiniteAP

set_option maxHeartbeats 0 in
def rowsBelow (m : ℕ) : List (ℕ×ℕ) := rows.filter fun r => r.1 < m

set_option maxHeartbeats 0 in
theorem rowsBelow_cover {m : ℕ} (hm : m ≤ 8467) (q : ℕ) (hq : q.Prime)
    (h5 : 5 ≤ q) (hqm : q < m) : q ∈ (rowsBelow m).map Prod.fst := by
  obtain ⟨r, hr, he⟩ := List.mem_map.mp (cover q hq h5 (hqm.trans_le hm))
  exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [he,hqm]⟩, he⟩

set_option maxHeartbeats 0 in
theorem rowsBelow_inv (m : ℕ) :
    (rowsBelow m).all (fun r => decide (12*r.2%r.1=1))=true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact List.all_eq_true.mp inverse r (List.mem_filter.mp hr).1

set_option maxHeartbeats 0 in
theorem maskGeom_rowsBelow_eq (m w base : ℕ) :
    maskGeom w base (rowsBelow m) = mask w base (rowsBelow m) :=
  maskGeom_eq w base _ (fun r hr => rows_pos r (List.mem_filter.mp hr).1)

end A287299ExactFiniteH2
end

section
-- LeafH2B000
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_0 : 3182≤ ((ap 4145728 12 7).filter (3949120 < ·)).card := by
  have HH : 3182≤ popFast 11 (mask (2^14) 3949123 (rowsBelow 2037)) := by decide +kernel
  have H : 3182≤ pop 14 (mask (2^14) 3949123 (rowsBelow 2037)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=3949123) (m:=2037)
    (X:=4145728) (Y:=3949120) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2037))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_0 : 3207≤ ((ap 4145728 12 11).filter (3949120 < ·)).card := by
  have HH : 3207≤ popFast 11 (mask (2^14) 3949127 (rowsBelow 2037)) := by decide +kernel
  have H : 3207≤ pop 14 (mask (2^14) 3949127 (rowsBelow 2037)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=3949127) (m:=2037)
    (X:=4145728) (Y:=3949120) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2037))

end A287299ExactFiniteH2
end

section
-- LeafH2B001
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_1 : 3270≤ ((ap 4342336 12 7).filter (4145728 < ·)).card := by
  have HH : 3270≤ popFast 11 (mask (2^14) 4145731 (rowsBelow 2084)) := by decide +kernel
  have H : 3270≤ pop 14 (mask (2^14) 4145731 (rowsBelow 2084)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4145731) (m:=2084)
    (X:=4342336) (Y:=4145728) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2084))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_1 : 3175≤ ((ap 4342336 12 11).filter (4145728 < ·)).card := by
  have HH : 3175≤ popFast 11 (mask (2^14) 4145735 (rowsBelow 2084)) := by decide +kernel
  have H : 3175≤ pop 14 (mask (2^14) 4145735 (rowsBelow 2084)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4145735) (m:=2084)
    (X:=4342336) (Y:=4145728) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2084))

end A287299ExactFiniteH2
end

section
-- LeafH2B002
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_2 : 3205≤ ((ap 4538944 12 7).filter (4342336 < ·)).card := by
  have HH : 3205≤ popFast 11 (mask (2^14) 4342339 (rowsBelow 2131)) := by decide +kernel
  have H : 3205≤ pop 14 (mask (2^14) 4342339 (rowsBelow 2131)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4342339) (m:=2131)
    (X:=4538944) (Y:=4342336) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2131))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_2 : 3221≤ ((ap 4538944 12 11).filter (4342336 < ·)).card := by
  have HH : 3221≤ popFast 11 (mask (2^14) 4342343 (rowsBelow 2131)) := by decide +kernel
  have H : 3221≤ pop 14 (mask (2^14) 4342343 (rowsBelow 2131)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4342343) (m:=2131)
    (X:=4538944) (Y:=4342336) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2131))

end A287299ExactFiniteH2
end

section
-- LeafH2B003
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_3 : 3203≤ ((ap 4735552 12 7).filter (4538944 < ·)).card := by
  have HH : 3203≤ popFast 11 (mask (2^14) 4538947 (rowsBelow 2177)) := by decide +kernel
  have H : 3203≤ pop 14 (mask (2^14) 4538947 (rowsBelow 2177)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4538947) (m:=2177)
    (X:=4735552) (Y:=4538944) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2177))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_3 : 3214≤ ((ap 4735552 12 11).filter (4538944 < ·)).card := by
  have HH : 3214≤ popFast 11 (mask (2^14) 4538951 (rowsBelow 2177)) := by decide +kernel
  have H : 3214≤ pop 14 (mask (2^14) 4538951 (rowsBelow 2177)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4538951) (m:=2177)
    (X:=4735552) (Y:=4538944) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2177))

end A287299ExactFiniteH2
end

section
-- LeafH2B004
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_4 : 3171≤ ((ap 4932160 12 7).filter (4735552 < ·)).card := by
  have HH : 3171≤ popFast 11 (mask (2^14) 4735555 (rowsBelow 2221)) := by decide +kernel
  have H : 3171≤ pop 14 (mask (2^14) 4735555 (rowsBelow 2221)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4735555) (m:=2221)
    (X:=4932160) (Y:=4735552) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2221))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_4 : 3221≤ ((ap 4932160 12 11).filter (4735552 < ·)).card := by
  have HH : 3221≤ popFast 11 (mask (2^14) 4735559 (rowsBelow 2221)) := by decide +kernel
  have H : 3221≤ pop 14 (mask (2^14) 4735559 (rowsBelow 2221)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4735559) (m:=2221)
    (X:=4932160) (Y:=4735552) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2221))

end A287299ExactFiniteH2
end

section
-- LeafH2B005
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_5 : 3216≤ ((ap 5128768 12 7).filter (4932160 < ·)).card := by
  have HH : 3216≤ popFast 11 (mask (2^14) 4932163 (rowsBelow 2265)) := by decide +kernel
  have H : 3216≤ pop 14 (mask (2^14) 4932163 (rowsBelow 2265)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4932163) (m:=2265)
    (X:=5128768) (Y:=4932160) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2265))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_5 : 3192≤ ((ap 5128768 12 11).filter (4932160 < ·)).card := by
  have HH : 3192≤ popFast 11 (mask (2^14) 4932167 (rowsBelow 2265)) := by decide +kernel
  have H : 3192≤ pop 14 (mask (2^14) 4932167 (rowsBelow 2265)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=4932167) (m:=2265)
    (X:=5128768) (Y:=4932160) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2265))

end A287299ExactFiniteH2
end

section
-- LeafH2B006
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_6 : 3221≤ ((ap 5325376 12 7).filter (5128768 < ·)).card := by
  have HH : 3221≤ popFast 11 (mask (2^14) 5128771 (rowsBelow 2308)) := by decide +kernel
  have H : 3221≤ pop 14 (mask (2^14) 5128771 (rowsBelow 2308)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5128771) (m:=2308)
    (X:=5325376) (Y:=5128768) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2308))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_6 : 3198≤ ((ap 5325376 12 11).filter (5128768 < ·)).card := by
  have HH : 3198≤ popFast 11 (mask (2^14) 5128775 (rowsBelow 2308)) := by decide +kernel
  have H : 3198≤ pop 14 (mask (2^14) 5128775 (rowsBelow 2308)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5128775) (m:=2308)
    (X:=5325376) (Y:=5128768) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2308))

end A287299ExactFiniteH2
end

section
-- LeafH2B007
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_7 : 3126≤ ((ap 5521984 12 7).filter (5325376 < ·)).card := by
  have HH : 3126≤ popFast 11 (mask (2^14) 5325379 (rowsBelow 2350)) := by decide +kernel
  have H : 3126≤ pop 14 (mask (2^14) 5325379 (rowsBelow 2350)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5325379) (m:=2350)
    (X:=5521984) (Y:=5325376) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2350))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_7 : 3169≤ ((ap 5521984 12 11).filter (5325376 < ·)).card := by
  have HH : 3169≤ popFast 11 (mask (2^14) 5325383 (rowsBelow 2350)) := by decide +kernel
  have H : 3169≤ pop 14 (mask (2^14) 5325383 (rowsBelow 2350)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5325383) (m:=2350)
    (X:=5521984) (Y:=5325376) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2350))

end A287299ExactFiniteH2
end

section
-- LeafH2B008
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_8 : 3168≤ ((ap 5718592 12 7).filter (5521984 < ·)).card := by
  have HH : 3168≤ popFast 11 (mask (2^14) 5521987 (rowsBelow 2392)) := by decide +kernel
  have H : 3168≤ pop 14 (mask (2^14) 5521987 (rowsBelow 2392)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5521987) (m:=2392)
    (X:=5718592) (Y:=5521984) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2392))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_8 : 3133≤ ((ap 5718592 12 11).filter (5521984 < ·)).card := by
  have HH : 3133≤ popFast 11 (mask (2^14) 5521991 (rowsBelow 2392)) := by decide +kernel
  have H : 3133≤ pop 14 (mask (2^14) 5521991 (rowsBelow 2392)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5521991) (m:=2392)
    (X:=5718592) (Y:=5521984) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2392))

end A287299ExactFiniteH2
end

section
-- LeafH2B009
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_9 : 3127≤ ((ap 5915200 12 7).filter (5718592 < ·)).card := by
  have HH : 3127≤ popFast 11 (mask (2^14) 5718595 (rowsBelow 2433)) := by decide +kernel
  have H : 3127≤ pop 14 (mask (2^14) 5718595 (rowsBelow 2433)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5718595) (m:=2433)
    (X:=5915200) (Y:=5718592) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2433))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_9 : 3185≤ ((ap 5915200 12 11).filter (5718592 < ·)).card := by
  have HH : 3185≤ popFast 11 (mask (2^14) 5718599 (rowsBelow 2433)) := by decide +kernel
  have H : 3185≤ pop 14 (mask (2^14) 5718599 (rowsBelow 2433)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5718599) (m:=2433)
    (X:=5915200) (Y:=5718592) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2433))

end A287299ExactFiniteH2
end

section
-- LeafH2B010
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_10 : 3144≤ ((ap 6111808 12 7).filter (5915200 < ·)).card := by
  have HH : 3144≤ popFast 11 (mask (2^14) 5915203 (rowsBelow 2473)) := by decide +kernel
  have H : 3144≤ pop 14 (mask (2^14) 5915203 (rowsBelow 2473)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5915203) (m:=2473)
    (X:=6111808) (Y:=5915200) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2473))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_10 : 3151≤ ((ap 6111808 12 11).filter (5915200 < ·)).card := by
  have HH : 3151≤ popFast 11 (mask (2^14) 5915207 (rowsBelow 2473)) := by decide +kernel
  have H : 3151≤ pop 14 (mask (2^14) 5915207 (rowsBelow 2473)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=14) (base:=5915207) (m:=2473)
    (X:=6111808) (Y:=5915200) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2473))

end A287299ExactFiniteH2
end

section
-- LeafH2B011
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_11 : 6275≤ ((ap 6505024 12 7).filter (6111808 < ·)).card := by
  have HH : 6275≤ popFast 12 (mask (2^15) 6111811 (rowsBelow 2551)) := by decide +kernel
  have H : 6275≤ pop 15 (mask (2^15) 6111811 (rowsBelow 2551)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=6111811) (m:=2551)
    (X:=6505024) (Y:=6111808) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2551))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_11 : 6272≤ ((ap 6505024 12 11).filter (6111808 < ·)).card := by
  have HH : 6272≤ popFast 12 (mask (2^15) 6111815 (rowsBelow 2551)) := by decide +kernel
  have H : 6272≤ pop 15 (mask (2^15) 6111815 (rowsBelow 2551)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=6111815) (m:=2551)
    (X:=6505024) (Y:=6111808) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2551))

end A287299ExactFiniteH2
end

section
-- LeafH2B012
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_12 : 6224≤ ((ap 6898240 12 7).filter (6505024 < ·)).card := by
  have HH : 6224≤ popFast 12 (mask (2^15) 6505027 (rowsBelow 2627)) := by decide +kernel
  have H : 6224≤ pop 15 (mask (2^15) 6505027 (rowsBelow 2627)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=6505027) (m:=2627)
    (X:=6898240) (Y:=6505024) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2627))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_12 : 6273≤ ((ap 6898240 12 11).filter (6505024 < ·)).card := by
  have HH : 6273≤ popFast 12 (mask (2^15) 6505031 (rowsBelow 2627)) := by decide +kernel
  have H : 6273≤ pop 15 (mask (2^15) 6505031 (rowsBelow 2627)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=6505031) (m:=2627)
    (X:=6898240) (Y:=6505024) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2627))

end A287299ExactFiniteH2
end

section
-- LeafH2B013
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_13 : 6222≤ ((ap 7291456 12 7).filter (6898240 < ·)).card := by
  have HH : 6222≤ popFast 12 (mask (2^15) 6898243 (rowsBelow 2701)) := by decide +kernel
  have H : 6222≤ pop 15 (mask (2^15) 6898243 (rowsBelow 2701)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=6898243) (m:=2701)
    (X:=7291456) (Y:=6898240) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2701))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_13 : 6281≤ ((ap 7291456 12 11).filter (6898240 < ·)).card := by
  have HH : 6281≤ popFast 12 (mask (2^15) 6898247 (rowsBelow 2701)) := by decide +kernel
  have H : 6281≤ pop 15 (mask (2^15) 6898247 (rowsBelow 2701)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=6898247) (m:=2701)
    (X:=7291456) (Y:=6898240) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2701))

end A287299ExactFiniteH2
end

section
-- LeafH2B014
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_14 : 6260≤ ((ap 7684672 12 7).filter (7291456 < ·)).card := by
  have HH : 6260≤ popFast 12 (mask (2^15) 7291459 (rowsBelow 2773)) := by decide +kernel
  have H : 6260≤ pop 15 (mask (2^15) 7291459 (rowsBelow 2773)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=7291459) (m:=2773)
    (X:=7684672) (Y:=7291456) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2773))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_14 : 6157≤ ((ap 7684672 12 11).filter (7291456 < ·)).card := by
  have HH : 6157≤ popFast 12 (mask (2^15) 7291463 (rowsBelow 2773)) := by decide +kernel
  have H : 6157≤ pop 15 (mask (2^15) 7291463 (rowsBelow 2773)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=7291463) (m:=2773)
    (X:=7684672) (Y:=7291456) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2773))

end A287299ExactFiniteH2
end

section
-- LeafH2B015
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_15 : 6160≤ ((ap 8077888 12 7).filter (7684672 < ·)).card := by
  have HH : 6160≤ popFast 12 (mask (2^15) 7684675 (rowsBelow 2843)) := by decide +kernel
  have H : 6160≤ pop 15 (mask (2^15) 7684675 (rowsBelow 2843)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=7684675) (m:=2843)
    (X:=8077888) (Y:=7684672) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2843))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_15 : 6223≤ ((ap 8077888 12 11).filter (7684672 < ·)).card := by
  have HH : 6223≤ popFast 12 (mask (2^15) 7684679 (rowsBelow 2843)) := by decide +kernel
  have H : 6223≤ pop 15 (mask (2^15) 7684679 (rowsBelow 2843)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=7684679) (m:=2843)
    (X:=8077888) (Y:=7684672) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2843))

end A287299ExactFiniteH2
end

section
-- LeafH2B016
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_16 : 6161≤ ((ap 8471104 12 7).filter (8077888 < ·)).card := by
  have HH : 6161≤ popFast 12 (mask (2^15) 8077891 (rowsBelow 2911)) := by decide +kernel
  have H : 6161≤ pop 15 (mask (2^15) 8077891 (rowsBelow 2911)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=8077891) (m:=2911)
    (X:=8471104) (Y:=8077888) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2911))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_16 : 6187≤ ((ap 8471104 12 11).filter (8077888 < ·)).card := by
  have HH : 6187≤ popFast 12 (mask (2^15) 8077895 (rowsBelow 2911)) := by decide +kernel
  have H : 6187≤ pop 15 (mask (2^15) 8077895 (rowsBelow 2911)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=8077895) (m:=2911)
    (X:=8471104) (Y:=8077888) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2911))

end A287299ExactFiniteH2
end

section
-- LeafH2B017
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_17 : 6191≤ ((ap 8864320 12 7).filter (8471104 < ·)).card := by
  have HH : 6191≤ popFast 12 (mask (2^15) 8471107 (rowsBelow 2978)) := by decide +kernel
  have H : 6191≤ pop 15 (mask (2^15) 8471107 (rowsBelow 2978)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=8471107) (m:=2978)
    (X:=8864320) (Y:=8471104) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2978))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_17 : 6126≤ ((ap 8864320 12 11).filter (8471104 < ·)).card := by
  have HH : 6126≤ popFast 12 (mask (2^15) 8471111 (rowsBelow 2978)) := by decide +kernel
  have H : 6126≤ pop 15 (mask (2^15) 8471111 (rowsBelow 2978)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=8471111) (m:=2978)
    (X:=8864320) (Y:=8471104) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 2978))

end A287299ExactFiniteH2
end

section
-- LeafH2B018
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_18 : 6156≤ ((ap 9257536 12 7).filter (8864320 < ·)).card := by
  have HH : 6156≤ popFast 12 (mask (2^15) 8864323 (rowsBelow 3043)) := by decide +kernel
  have H : 6156≤ pop 15 (mask (2^15) 8864323 (rowsBelow 3043)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=8864323) (m:=3043)
    (X:=9257536) (Y:=8864320) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3043))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_18 : 6135≤ ((ap 9257536 12 11).filter (8864320 < ·)).card := by
  have HH : 6135≤ popFast 12 (mask (2^15) 8864327 (rowsBelow 3043)) := by decide +kernel
  have H : 6135≤ pop 15 (mask (2^15) 8864327 (rowsBelow 3043)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=8864327) (m:=3043)
    (X:=9257536) (Y:=8864320) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3043))

end A287299ExactFiniteH2
end

section
-- LeafH2B019
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_19 : 6106≤ ((ap 9650752 12 7).filter (9257536 < ·)).card := by
  have HH : 6106≤ popFast 12 (mask (2^15) 9257539 (rowsBelow 3107)) := by decide +kernel
  have H : 6106≤ pop 15 (mask (2^15) 9257539 (rowsBelow 3107)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=9257539) (m:=3107)
    (X:=9650752) (Y:=9257536) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3107))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_19 : 6101≤ ((ap 9650752 12 11).filter (9257536 < ·)).card := by
  have HH : 6101≤ popFast 12 (mask (2^15) 9257543 (rowsBelow 3107)) := by decide +kernel
  have H : 6101≤ pop 15 (mask (2^15) 9257543 (rowsBelow 3107)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=9257543) (m:=3107)
    (X:=9650752) (Y:=9257536) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3107))

end A287299ExactFiniteH2
end

section
-- LeafH2B020
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_20 : 6091≤ ((ap 10043968 12 7).filter (9650752 < ·)).card := by
  have HH : 6091≤ popFast 12 (mask (2^15) 9650755 (rowsBelow 3170)) := by decide +kernel
  have H : 6091≤ pop 15 (mask (2^15) 9650755 (rowsBelow 3170)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=9650755) (m:=3170)
    (X:=10043968) (Y:=9650752) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3170))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_20 : 6103≤ ((ap 10043968 12 11).filter (9650752 < ·)).card := by
  have HH : 6103≤ popFast 12 (mask (2^15) 9650759 (rowsBelow 3170)) := by decide +kernel
  have H : 6103≤ pop 15 (mask (2^15) 9650759 (rowsBelow 3170)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=9650759) (m:=3170)
    (X:=10043968) (Y:=9650752) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3170))

end A287299ExactFiniteH2
end

section
-- LeafH2B021
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_21 : 6078≤ ((ap 10437184 12 7).filter (10043968 < ·)).card := by
  have HH : 6078≤ popFast 12 (mask (2^15) 10043971 (rowsBelow 3231)) := by decide +kernel
  have H : 6078≤ pop 15 (mask (2^15) 10043971 (rowsBelow 3231)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=10043971) (m:=3231)
    (X:=10437184) (Y:=10043968) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3231))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_21 : 6093≤ ((ap 10437184 12 11).filter (10043968 < ·)).card := by
  have HH : 6093≤ popFast 12 (mask (2^15) 10043975 (rowsBelow 3231)) := by decide +kernel
  have H : 6093≤ pop 15 (mask (2^15) 10043975 (rowsBelow 3231)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=10043975) (m:=3231)
    (X:=10437184) (Y:=10043968) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3231))

end A287299ExactFiniteH2
end

section
-- LeafH2B022
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_22 : 6106≤ ((ap 10830400 12 7).filter (10437184 < ·)).card := by
  have HH : 6106≤ popFast 12 (mask (2^15) 10437187 (rowsBelow 3291)) := by decide +kernel
  have H : 6106≤ pop 15 (mask (2^15) 10437187 (rowsBelow 3291)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=10437187) (m:=3291)
    (X:=10830400) (Y:=10437184) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3291))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_22 : 6094≤ ((ap 10830400 12 11).filter (10437184 < ·)).card := by
  have HH : 6094≤ popFast 12 (mask (2^15) 10437191 (rowsBelow 3291)) := by decide +kernel
  have H : 6094≤ pop 15 (mask (2^15) 10437191 (rowsBelow 3291)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=10437191) (m:=3291)
    (X:=10830400) (Y:=10437184) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3291))

end A287299ExactFiniteH2
end

section
-- LeafH2B023
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_23 : 6069≤ ((ap 11223616 12 7).filter (10830400 < ·)).card := by
  have HH : 6069≤ popFast 12 (mask (2^15) 10830403 (rowsBelow 3351)) := by decide +kernel
  have H : 6069≤ pop 15 (mask (2^15) 10830403 (rowsBelow 3351)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=10830403) (m:=3351)
    (X:=11223616) (Y:=10830400) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3351))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_23 : 6065≤ ((ap 11223616 12 11).filter (10830400 < ·)).card := by
  have HH : 6065≤ popFast 12 (mask (2^15) 10830407 (rowsBelow 3351)) := by decide +kernel
  have H : 6065≤ pop 15 (mask (2^15) 10830407 (rowsBelow 3351)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=15) (base:=10830407) (m:=3351)
    (X:=11223616) (Y:=10830400) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3351))

end A287299ExactFiniteH2
end

section
-- LeafH2B024
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_24 : 12025≤ ((ap 12010048 12 7).filter (11223616 < ·)).card := by
  have HH : 12025≤ popFast 13 (mask (2^16) 11223619 (rowsBelow 3466)) := by decide +kernel
  have H : 12025≤ pop 16 (mask (2^16) 11223619 (rowsBelow 3466)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=11223619) (m:=3466)
    (X:=12010048) (Y:=11223616) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3466))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_24 : 12030≤ ((ap 12010048 12 11).filter (11223616 < ·)).card := by
  have HH : 12030≤ popFast 13 (mask (2^16) 11223623 (rowsBelow 3466)) := by decide +kernel
  have H : 12030≤ pop 16 (mask (2^16) 11223623 (rowsBelow 3466)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=11223623) (m:=3466)
    (X:=12010048) (Y:=11223616) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3466))

end A287299ExactFiniteH2
end

section
-- LeafH2B025
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_25 : 12114≤ ((ap 12796480 12 7).filter (12010048 < ·)).card := by
  have HH : 12114≤ popFast 13 (mask (2^16) 12010051 (rowsBelow 3578)) := by decide +kernel
  have H : 12114≤ pop 16 (mask (2^16) 12010051 (rowsBelow 3578)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=12010051) (m:=3578)
    (X:=12796480) (Y:=12010048) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3578))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_25 : 12001≤ ((ap 12796480 12 11).filter (12010048 < ·)).card := by
  have HH : 12001≤ popFast 13 (mask (2^16) 12010055 (rowsBelow 3578)) := by decide +kernel
  have H : 12001≤ pop 16 (mask (2^16) 12010055 (rowsBelow 3578)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=12010055) (m:=3578)
    (X:=12796480) (Y:=12010048) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3578))

end A287299ExactFiniteH2
end

section
-- LeafH2B026
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_26 : 11886≤ ((ap 13582912 12 7).filter (12796480 < ·)).card := by
  have HH : 11886≤ popFast 13 (mask (2^16) 12796483 (rowsBelow 3686)) := by decide +kernel
  have H : 11886≤ pop 16 (mask (2^16) 12796483 (rowsBelow 3686)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=12796483) (m:=3686)
    (X:=13582912) (Y:=12796480) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3686))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_26 : 11996≤ ((ap 13582912 12 11).filter (12796480 < ·)).card := by
  have HH : 11996≤ popFast 13 (mask (2^16) 12796487 (rowsBelow 3686)) := by decide +kernel
  have H : 11996≤ pop 16 (mask (2^16) 12796487 (rowsBelow 3686)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=12796487) (m:=3686)
    (X:=13582912) (Y:=12796480) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3686))

end A287299ExactFiniteH2
end

section
-- LeafH2B027
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_27 : 12002≤ ((ap 14369344 12 7).filter (13582912 < ·)).card := by
  have HH : 12002≤ popFast 13 (mask (2^16) 13582915 (rowsBelow 3791)) := by decide +kernel
  have H : 12002≤ pop 16 (mask (2^16) 13582915 (rowsBelow 3791)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=13582915) (m:=3791)
    (X:=14369344) (Y:=13582912) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3791))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_27 : 11992≤ ((ap 14369344 12 11).filter (13582912 < ·)).card := by
  have HH : 11992≤ popFast 13 (mask (2^16) 13582919 (rowsBelow 3791)) := by decide +kernel
  have H : 11992≤ pop 16 (mask (2^16) 13582919 (rowsBelow 3791)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=13582919) (m:=3791)
    (X:=14369344) (Y:=13582912) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3791))

end A287299ExactFiniteH2
end

section
-- LeafH2B028
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_28 : 11888≤ ((ap 15155776 12 7).filter (14369344 < ·)).card := by
  have HH : 11888≤ popFast 13 (mask (2^16) 14369347 (rowsBelow 3894)) := by decide +kernel
  have H : 11888≤ pop 16 (mask (2^16) 14369347 (rowsBelow 3894)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=14369347) (m:=3894)
    (X:=15155776) (Y:=14369344) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3894))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_28 : 11900≤ ((ap 15155776 12 11).filter (14369344 < ·)).card := by
  have HH : 11900≤ popFast 13 (mask (2^16) 14369351 (rowsBelow 3894)) := by decide +kernel
  have H : 11900≤ pop 16 (mask (2^16) 14369351 (rowsBelow 3894)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=14369351) (m:=3894)
    (X:=15155776) (Y:=14369344) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3894))

end A287299ExactFiniteH2
end

section
-- LeafH2B029
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_29 : 11910≤ ((ap 15942208 12 7).filter (15155776 < ·)).card := by
  have HH : 11910≤ popFast 13 (mask (2^16) 15155779 (rowsBelow 3993)) := by decide +kernel
  have H : 11910≤ pop 16 (mask (2^16) 15155779 (rowsBelow 3993)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=15155779) (m:=3993)
    (X:=15942208) (Y:=15155776) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3993))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_29 : 11930≤ ((ap 15942208 12 11).filter (15155776 < ·)).card := by
  have HH : 11930≤ popFast 13 (mask (2^16) 15155783 (rowsBelow 3993)) := by decide +kernel
  have H : 11930≤ pop 16 (mask (2^16) 15155783 (rowsBelow 3993)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=15155783) (m:=3993)
    (X:=15942208) (Y:=15155776) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 3993))

end A287299ExactFiniteH2
end

section
-- LeafH2B030
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_30 : 11865≤ ((ap 16728640 12 7).filter (15942208 < ·)).card := by
  have HH : 11865≤ popFast 13 (mask (2^16) 15942211 (rowsBelow 4091)) := by decide +kernel
  have H : 11865≤ pop 16 (mask (2^16) 15942211 (rowsBelow 4091)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=15942211) (m:=4091)
    (X:=16728640) (Y:=15942208) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4091))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_30 : 11792≤ ((ap 16728640 12 11).filter (15942208 < ·)).card := by
  have HH : 11792≤ popFast 13 (mask (2^16) 15942215 (rowsBelow 4091)) := by decide +kernel
  have H : 11792≤ pop 16 (mask (2^16) 15942215 (rowsBelow 4091)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=15942215) (m:=4091)
    (X:=16728640) (Y:=15942208) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4091))

end A287299ExactFiniteH2
end

section
-- LeafH2B031
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_31 : 11842≤ ((ap 17515072 12 7).filter (16728640 < ·)).card := by
  have HH : 11842≤ popFast 13 (mask (2^16) 16728643 (rowsBelow 4186)) := by decide +kernel
  have H : 11842≤ pop 16 (mask (2^16) 16728643 (rowsBelow 4186)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=16728643) (m:=4186)
    (X:=17515072) (Y:=16728640) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4186))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_31 : 11848≤ ((ap 17515072 12 11).filter (16728640 < ·)).card := by
  have HH : 11848≤ popFast 13 (mask (2^16) 16728647 (rowsBelow 4186)) := by decide +kernel
  have H : 11848≤ pop 16 (mask (2^16) 16728647 (rowsBelow 4186)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=16728647) (m:=4186)
    (X:=17515072) (Y:=16728640) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4186))

end A287299ExactFiniteH2
end

section
-- LeafH2B032
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_32 : 11715≤ ((ap 18301504 12 7).filter (17515072 < ·)).card := by
  have HH : 11715≤ popFast 13 (mask (2^16) 17515075 (rowsBelow 4279)) := by decide +kernel
  have H : 11715≤ pop 16 (mask (2^16) 17515075 (rowsBelow 4279)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=17515075) (m:=4279)
    (X:=18301504) (Y:=17515072) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4279))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_32 : 11765≤ ((ap 18301504 12 11).filter (17515072 < ·)).card := by
  have HH : 11765≤ popFast 13 (mask (2^16) 17515079 (rowsBelow 4279)) := by decide +kernel
  have H : 11765≤ pop 16 (mask (2^16) 17515079 (rowsBelow 4279)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=17515079) (m:=4279)
    (X:=18301504) (Y:=17515072) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4279))

end A287299ExactFiniteH2
end

section
-- LeafH2B033
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_33 : 11752≤ ((ap 19087936 12 7).filter (18301504 < ·)).card := by
  have HH : 11752≤ popFast 13 (mask (2^16) 18301507 (rowsBelow 4369)) := by decide +kernel
  have H : 11752≤ pop 16 (mask (2^16) 18301507 (rowsBelow 4369)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=18301507) (m:=4369)
    (X:=19087936) (Y:=18301504) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4369))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_33 : 11734≤ ((ap 19087936 12 11).filter (18301504 < ·)).card := by
  have HH : 11734≤ popFast 13 (mask (2^16) 18301511 (rowsBelow 4369)) := by decide +kernel
  have H : 11734≤ pop 16 (mask (2^16) 18301511 (rowsBelow 4369)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=18301511) (m:=4369)
    (X:=19087936) (Y:=18301504) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4369))

end A287299ExactFiniteH2
end

section
-- LeafH2B034
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_34 : 11676≤ ((ap 19874368 12 7).filter (19087936 < ·)).card := by
  have HH : 11676≤ popFast 13 (mask (2^16) 19087939 (rowsBelow 4459)) := by decide +kernel
  have H : 11676≤ pop 16 (mask (2^16) 19087939 (rowsBelow 4459)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=19087939) (m:=4459)
    (X:=19874368) (Y:=19087936) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4459))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_34 : 11747≤ ((ap 19874368 12 11).filter (19087936 < ·)).card := by
  have HH : 11747≤ popFast 13 (mask (2^16) 19087943 (rowsBelow 4459)) := by decide +kernel
  have H : 11747≤ pop 16 (mask (2^16) 19087943 (rowsBelow 4459)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=19087943) (m:=4459)
    (X:=19874368) (Y:=19087936) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4459))

end A287299ExactFiniteH2
end

section
-- LeafH2B035
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_35 : 11685≤ ((ap 20660800 12 7).filter (19874368 < ·)).card := by
  have HH : 11685≤ popFast 13 (mask (2^16) 19874371 (rowsBelow 4546)) := by decide +kernel
  have H : 11685≤ pop 16 (mask (2^16) 19874371 (rowsBelow 4546)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=19874371) (m:=4546)
    (X:=20660800) (Y:=19874368) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4546))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_35 : 11686≤ ((ap 20660800 12 11).filter (19874368 < ·)).card := by
  have HH : 11686≤ popFast 13 (mask (2^16) 19874375 (rowsBelow 4546)) := by decide +kernel
  have H : 11686≤ pop 16 (mask (2^16) 19874375 (rowsBelow 4546)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=19874375) (m:=4546)
    (X:=20660800) (Y:=19874368) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4546))

end A287299ExactFiniteH2
end

section
-- LeafH2B036
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_36 : 11668≤ ((ap 21447232 12 7).filter (20660800 < ·)).card := by
  have HH : 11668≤ popFast 13 (mask (2^16) 20660803 (rowsBelow 4632)) := by decide +kernel
  have H : 11668≤ pop 16 (mask (2^16) 20660803 (rowsBelow 4632)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=20660803) (m:=4632)
    (X:=21447232) (Y:=20660800) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4632))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_36 : 11590≤ ((ap 21447232 12 11).filter (20660800 < ·)).card := by
  have HH : 11590≤ popFast 13 (mask (2^16) 20660807 (rowsBelow 4632)) := by decide +kernel
  have H : 11590≤ pop 16 (mask (2^16) 20660807 (rowsBelow 4632)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=20660807) (m:=4632)
    (X:=21447232) (Y:=20660800) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4632))

end A287299ExactFiniteH2
end

section
-- LeafH2B037
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_37 : 11709≤ ((ap 22233664 12 7).filter (21447232 < ·)).card := by
  have HH : 11709≤ popFast 13 (mask (2^16) 21447235 (rowsBelow 4716)) := by decide +kernel
  have H : 11709≤ pop 16 (mask (2^16) 21447235 (rowsBelow 4716)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=21447235) (m:=4716)
    (X:=22233664) (Y:=21447232) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4716))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_37 : 11588≤ ((ap 22233664 12 11).filter (21447232 < ·)).card := by
  have HH : 11588≤ popFast 13 (mask (2^16) 21447239 (rowsBelow 4716)) := by decide +kernel
  have H : 11588≤ pop 16 (mask (2^16) 21447239 (rowsBelow 4716)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=21447239) (m:=4716)
    (X:=22233664) (Y:=21447232) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4716))

end A287299ExactFiniteH2
end

section
-- LeafH2B038
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_38 : 11610≤ ((ap 23020096 12 7).filter (22233664 < ·)).card := by
  have HH : 11610≤ popFast 13 (mask (2^16) 22233667 (rowsBelow 4798)) := by decide +kernel
  have H : 11610≤ pop 16 (mask (2^16) 22233667 (rowsBelow 4798)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=22233667) (m:=4798)
    (X:=23020096) (Y:=22233664) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4798))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_38 : 11666≤ ((ap 23020096 12 11).filter (22233664 < ·)).card := by
  have HH : 11666≤ popFast 13 (mask (2^16) 22233671 (rowsBelow 4798)) := by decide +kernel
  have H : 11666≤ pop 16 (mask (2^16) 22233671 (rowsBelow 4798)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=22233671) (m:=4798)
    (X:=23020096) (Y:=22233664) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4798))

end A287299ExactFiniteH2
end

section
-- LeafH2B039
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_39 : 11584≤ ((ap 23806528 12 7).filter (23020096 < ·)).card := by
  have HH : 11584≤ popFast 13 (mask (2^16) 23020099 (rowsBelow 4880)) := by decide +kernel
  have H : 11584≤ pop 16 (mask (2^16) 23020099 (rowsBelow 4880)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=23020099) (m:=4880)
    (X:=23806528) (Y:=23020096) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4880))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_39 : 11577≤ ((ap 23806528 12 11).filter (23020096 < ·)).card := by
  have HH : 11577≤ popFast 13 (mask (2^16) 23020103 (rowsBelow 4880)) := by decide +kernel
  have H : 11577≤ pop 16 (mask (2^16) 23020103 (rowsBelow 4880)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=23020103) (m:=4880)
    (X:=23806528) (Y:=23020096) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4880))

end A287299ExactFiniteH2
end

section
-- LeafH2B040
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_40 : 11683≤ ((ap 24592960 12 7).filter (23806528 < ·)).card := by
  have HH : 11683≤ popFast 13 (mask (2^16) 23806531 (rowsBelow 4960)) := by decide +kernel
  have H : 11683≤ pop 16 (mask (2^16) 23806531 (rowsBelow 4960)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=23806531) (m:=4960)
    (X:=24592960) (Y:=23806528) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4960))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_40 : 11474≤ ((ap 24592960 12 11).filter (23806528 < ·)).card := by
  have HH : 11474≤ popFast 13 (mask (2^16) 23806535 (rowsBelow 4960)) := by decide +kernel
  have H : 11474≤ pop 16 (mask (2^16) 23806535 (rowsBelow 4960)) := by
    simpa only [popFast_eq] using HH
  exact H.trans (count_lower_block (k:=16) (base:=23806535) (m:=4960)
    (X:=24592960) (Y:=23806528) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 4960))

end A287299ExactFiniteH2
end

section
-- LeafH2B041
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_41 : 23090≤ ((ap 26165824 12 7).filter (24592960 < ·)).card := by
  have HH : 23090≤ popFast 14 (maskGeom (2^17) 24592963 (rowsBelow 5116)) := by decide +kernel
  have H : 23090≤ pop 17 (mask (2^17) 24592963 (rowsBelow 5116)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=24592963) (m:=5116)
    (X:=26165824) (Y:=24592960) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5116))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_41 : 23025≤ ((ap 26165824 12 11).filter (24592960 < ·)).card := by
  have HH : 23025≤ popFast 14 (maskGeom (2^17) 24592967 (rowsBelow 5116)) := by decide +kernel
  have H : 23025≤ pop 17 (mask (2^17) 24592967 (rowsBelow 5116)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=24592967) (m:=5116)
    (X:=26165824) (Y:=24592960) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5116))

end A287299ExactFiniteH2
end

section
-- LeafH2B042
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_42 : 22931≤ ((ap 27738688 12 7).filter (26165824 < ·)).card := by
  have HH : 22931≤ popFast 14 (maskGeom (2^17) 26165827 (rowsBelow 5267)) := by decide +kernel
  have H : 22931≤ pop 17 (mask (2^17) 26165827 (rowsBelow 5267)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=26165827) (m:=5267)
    (X:=27738688) (Y:=26165824) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5267))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_42 : 23026≤ ((ap 27738688 12 11).filter (26165824 < ·)).card := by
  have HH : 23026≤ popFast 14 (maskGeom (2^17) 26165831 (rowsBelow 5267)) := by decide +kernel
  have H : 23026≤ pop 17 (mask (2^17) 26165831 (rowsBelow 5267)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=26165831) (m:=5267)
    (X:=27738688) (Y:=26165824) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5267))

end A287299ExactFiniteH2
end

section
-- LeafH2B043
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_43 : 22765≤ ((ap 29311552 12 7).filter (27738688 < ·)).card := by
  have HH : 22765≤ popFast 14 (maskGeom (2^17) 27738691 (rowsBelow 5415)) := by decide +kernel
  have H : 22765≤ pop 17 (mask (2^17) 27738691 (rowsBelow 5415)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=27738691) (m:=5415)
    (X:=29311552) (Y:=27738688) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5415))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_43 : 22929≤ ((ap 29311552 12 11).filter (27738688 < ·)).card := by
  have HH : 22929≤ popFast 14 (maskGeom (2^17) 27738695 (rowsBelow 5415)) := by decide +kernel
  have H : 22929≤ pop 17 (mask (2^17) 27738695 (rowsBelow 5415)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=27738695) (m:=5415)
    (X:=29311552) (Y:=27738688) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5415))

end A287299ExactFiniteH2
end

section
-- LeafH2B044
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_44 : 22825≤ ((ap 30884416 12 7).filter (29311552 < ·)).card := by
  have HH : 22825≤ popFast 14 (maskGeom (2^17) 29311555 (rowsBelow 5558)) := by decide +kernel
  have H : 22825≤ pop 17 (mask (2^17) 29311555 (rowsBelow 5558)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=29311555) (m:=5558)
    (X:=30884416) (Y:=29311552) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5558))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_44 : 22937≤ ((ap 30884416 12 11).filter (29311552 < ·)).card := by
  have HH : 22937≤ popFast 14 (maskGeom (2^17) 29311559 (rowsBelow 5558)) := by decide +kernel
  have H : 22937≤ pop 17 (mask (2^17) 29311559 (rowsBelow 5558)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=29311559) (m:=5558)
    (X:=30884416) (Y:=29311552) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5558))

end A287299ExactFiniteH2
end

section
-- LeafH2B045
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_45 : 22744≤ ((ap 32457280 12 7).filter (30884416 < ·)).card := by
  have HH : 22744≤ popFast 14 (maskGeom (2^17) 30884419 (rowsBelow 5698)) := by decide +kernel
  have H : 22744≤ pop 17 (mask (2^17) 30884419 (rowsBelow 5698)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=30884419) (m:=5698)
    (X:=32457280) (Y:=30884416) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5698))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_45 : 22857≤ ((ap 32457280 12 11).filter (30884416 < ·)).card := by
  have HH : 22857≤ popFast 14 (maskGeom (2^17) 30884423 (rowsBelow 5698)) := by decide +kernel
  have H : 22857≤ pop 17 (mask (2^17) 30884423 (rowsBelow 5698)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=30884423) (m:=5698)
    (X:=32457280) (Y:=30884416) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5698))

end A287299ExactFiniteH2
end

section
-- LeafH2B046
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_46 : 22703≤ ((ap 34030144 12 7).filter (32457280 < ·)).card := by
  have HH : 22703≤ popFast 14 (maskGeom (2^17) 32457283 (rowsBelow 5834)) := by decide +kernel
  have H : 22703≤ pop 17 (mask (2^17) 32457283 (rowsBelow 5834)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=32457283) (m:=5834)
    (X:=34030144) (Y:=32457280) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5834))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_46 : 22659≤ ((ap 34030144 12 11).filter (32457280 < ·)).card := by
  have HH : 22659≤ popFast 14 (maskGeom (2^17) 32457287 (rowsBelow 5834)) := by decide +kernel
  have H : 22659≤ pop 17 (mask (2^17) 32457287 (rowsBelow 5834)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=32457287) (m:=5834)
    (X:=34030144) (Y:=32457280) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5834))

end A287299ExactFiniteH2
end

section
-- LeafH2B047
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_47 : 22555≤ ((ap 35603008 12 7).filter (34030144 < ·)).card := by
  have HH : 22555≤ popFast 14 (maskGeom (2^17) 34030147 (rowsBelow 5967)) := by decide +kernel
  have H : 22555≤ pop 17 (mask (2^17) 34030147 (rowsBelow 5967)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=34030147) (m:=5967)
    (X:=35603008) (Y:=34030144) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5967))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_47 : 22645≤ ((ap 35603008 12 11).filter (34030144 < ·)).card := by
  have HH : 22645≤ popFast 14 (maskGeom (2^17) 34030151 (rowsBelow 5967)) := by decide +kernel
  have H : 22645≤ pop 17 (mask (2^17) 34030151 (rowsBelow 5967)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=34030151) (m:=5967)
    (X:=35603008) (Y:=34030144) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 5967))

end A287299ExactFiniteH2
end

section
-- LeafH2B048
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_48 : 22616≤ ((ap 37175872 12 7).filter (35603008 < ·)).card := by
  have HH : 22616≤ popFast 14 (maskGeom (2^17) 35603011 (rowsBelow 6098)) := by decide +kernel
  have H : 22616≤ pop 17 (mask (2^17) 35603011 (rowsBelow 6098)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=35603011) (m:=6098)
    (X:=37175872) (Y:=35603008) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6098))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_48 : 22473≤ ((ap 37175872 12 11).filter (35603008 < ·)).card := by
  have HH : 22473≤ popFast 14 (maskGeom (2^17) 35603015 (rowsBelow 6098)) := by decide +kernel
  have H : 22473≤ pop 17 (mask (2^17) 35603015 (rowsBelow 6098)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=35603015) (m:=6098)
    (X:=37175872) (Y:=35603008) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6098))

end A287299ExactFiniteH2
end

section
-- LeafH2B049
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_49 : 22554≤ ((ap 38748736 12 7).filter (37175872 < ·)).card := by
  have HH : 22554≤ popFast 14 (maskGeom (2^17) 37175875 (rowsBelow 6225)) := by decide +kernel
  have H : 22554≤ pop 17 (mask (2^17) 37175875 (rowsBelow 6225)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=37175875) (m:=6225)
    (X:=38748736) (Y:=37175872) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6225))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_49 : 22544≤ ((ap 38748736 12 11).filter (37175872 < ·)).card := by
  have HH : 22544≤ popFast 14 (maskGeom (2^17) 37175879 (rowsBelow 6225)) := by decide +kernel
  have H : 22544≤ pop 17 (mask (2^17) 37175879 (rowsBelow 6225)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=37175879) (m:=6225)
    (X:=38748736) (Y:=37175872) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6225))

end A287299ExactFiniteH2
end

section
-- LeafH2B050
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_50 : 22493≤ ((ap 40321600 12 7).filter (38748736 < ·)).card := by
  have HH : 22493≤ popFast 14 (maskGeom (2^17) 38748739 (rowsBelow 6350)) := by decide +kernel
  have H : 22493≤ pop 17 (mask (2^17) 38748739 (rowsBelow 6350)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=38748739) (m:=6350)
    (X:=40321600) (Y:=38748736) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6350))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_50 : 22575≤ ((ap 40321600 12 11).filter (38748736 < ·)).card := by
  have HH : 22575≤ popFast 14 (maskGeom (2^17) 38748743 (rowsBelow 6350)) := by decide +kernel
  have H : 22575≤ pop 17 (mask (2^17) 38748743 (rowsBelow 6350)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=38748743) (m:=6350)
    (X:=40321600) (Y:=38748736) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6350))

end A287299ExactFiniteH2
end

section
-- LeafH2B051
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_51 : 22400≤ ((ap 41894464 12 7).filter (40321600 < ·)).card := by
  have HH : 22400≤ popFast 14 (maskGeom (2^17) 40321603 (rowsBelow 6473)) := by decide +kernel
  have H : 22400≤ pop 17 (mask (2^17) 40321603 (rowsBelow 6473)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=40321603) (m:=6473)
    (X:=41894464) (Y:=40321600) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6473))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_51 : 22378≤ ((ap 41894464 12 11).filter (40321600 < ·)).card := by
  have HH : 22378≤ popFast 14 (maskGeom (2^17) 40321607 (rowsBelow 6473)) := by decide +kernel
  have H : 22378≤ pop 17 (mask (2^17) 40321607 (rowsBelow 6473)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=40321607) (m:=6473)
    (X:=41894464) (Y:=40321600) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6473))

end A287299ExactFiniteH2
end

section
-- LeafH2B052
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_52 : 22396≤ ((ap 43467328 12 7).filter (41894464 < ·)).card := by
  have HH : 22396≤ popFast 14 (maskGeom (2^17) 41894467 (rowsBelow 6593)) := by decide +kernel
  have H : 22396≤ pop 17 (mask (2^17) 41894467 (rowsBelow 6593)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=41894467) (m:=6593)
    (X:=43467328) (Y:=41894464) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6593))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_52 : 22382≤ ((ap 43467328 12 11).filter (41894464 < ·)).card := by
  have HH : 22382≤ popFast 14 (maskGeom (2^17) 41894471 (rowsBelow 6593)) := by decide +kernel
  have H : 22382≤ pop 17 (mask (2^17) 41894471 (rowsBelow 6593)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=41894471) (m:=6593)
    (X:=43467328) (Y:=41894464) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6593))

end A287299ExactFiniteH2
end

section
-- LeafH2B053
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_53 : 22273≤ ((ap 45040192 12 7).filter (43467328 < ·)).card := by
  have HH : 22273≤ popFast 14 (maskGeom (2^17) 43467331 (rowsBelow 6712)) := by decide +kernel
  have H : 22273≤ pop 17 (mask (2^17) 43467331 (rowsBelow 6712)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=43467331) (m:=6712)
    (X:=45040192) (Y:=43467328) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6712))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_53 : 22372≤ ((ap 45040192 12 11).filter (43467328 < ·)).card := by
  have HH : 22372≤ popFast 14 (maskGeom (2^17) 43467335 (rowsBelow 6712)) := by decide +kernel
  have H : 22372≤ pop 17 (mask (2^17) 43467335 (rowsBelow 6712)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=43467335) (m:=6712)
    (X:=45040192) (Y:=43467328) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6712))

end A287299ExactFiniteH2
end

section
-- LeafH2B054
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_54 : 22393≤ ((ap 46613056 12 7).filter (45040192 < ·)).card := by
  have HH : 22393≤ popFast 14 (maskGeom (2^17) 45040195 (rowsBelow 6828)) := by decide +kernel
  have H : 22393≤ pop 17 (mask (2^17) 45040195 (rowsBelow 6828)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=45040195) (m:=6828)
    (X:=46613056) (Y:=45040192) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6828))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_54 : 22384≤ ((ap 46613056 12 11).filter (45040192 < ·)).card := by
  have HH : 22384≤ popFast 14 (maskGeom (2^17) 45040199 (rowsBelow 6828)) := by decide +kernel
  have H : 22384≤ pop 17 (mask (2^17) 45040199 (rowsBelow 6828)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=45040199) (m:=6828)
    (X:=46613056) (Y:=45040192) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6828))

end A287299ExactFiniteH2
end

section
-- LeafH2B055
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_55 : 22077≤ ((ap 48185920 12 7).filter (46613056 < ·)).card := by
  have HH : 22077≤ popFast 14 (maskGeom (2^17) 46613059 (rowsBelow 6942)) := by decide +kernel
  have H : 22077≤ pop 17 (mask (2^17) 46613059 (rowsBelow 6942)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=46613059) (m:=6942)
    (X:=48185920) (Y:=46613056) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6942))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_55 : 22145≤ ((ap 48185920 12 11).filter (46613056 < ·)).card := by
  have HH : 22145≤ popFast 14 (maskGeom (2^17) 46613063 (rowsBelow 6942)) := by decide +kernel
  have H : 22145≤ pop 17 (mask (2^17) 46613063 (rowsBelow 6942)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=46613063) (m:=6942)
    (X:=48185920) (Y:=46613056) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 6942))

end A287299ExactFiniteH2
end

section
-- LeafH2B056
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_56 : 22355≤ ((ap 49758784 12 7).filter (48185920 < ·)).card := by
  have HH : 22355≤ popFast 14 (maskGeom (2^17) 48185923 (rowsBelow 7054)) := by decide +kernel
  have H : 22355≤ pop 17 (mask (2^17) 48185923 (rowsBelow 7054)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=48185923) (m:=7054)
    (X:=49758784) (Y:=48185920) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7054))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_56 : 22129≤ ((ap 49758784 12 11).filter (48185920 < ·)).card := by
  have HH : 22129≤ popFast 14 (maskGeom (2^17) 48185927 (rowsBelow 7054)) := by decide +kernel
  have H : 22129≤ pop 17 (mask (2^17) 48185927 (rowsBelow 7054)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=48185927) (m:=7054)
    (X:=49758784) (Y:=48185920) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7054))

end A287299ExactFiniteH2
end

section
-- LeafH2B057
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_57 : 22188≤ ((ap 51331648 12 7).filter (49758784 < ·)).card := by
  have HH : 22188≤ popFast 14 (maskGeom (2^17) 49758787 (rowsBelow 7165)) := by decide +kernel
  have H : 22188≤ pop 17 (mask (2^17) 49758787 (rowsBelow 7165)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=49758787) (m:=7165)
    (X:=51331648) (Y:=49758784) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7165))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_57 : 22177≤ ((ap 51331648 12 11).filter (49758784 < ·)).card := by
  have HH : 22177≤ popFast 14 (maskGeom (2^17) 49758791 (rowsBelow 7165)) := by decide +kernel
  have H : 22177≤ pop 17 (mask (2^17) 49758791 (rowsBelow 7165)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=49758791) (m:=7165)
    (X:=51331648) (Y:=49758784) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7165))

end A287299ExactFiniteH2
end

section
-- LeafH2B058
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_58 : 22196≤ ((ap 52904512 12 7).filter (51331648 < ·)).card := by
  have HH : 22196≤ popFast 14 (maskGeom (2^17) 51331651 (rowsBelow 7274)) := by decide +kernel
  have H : 22196≤ pop 17 (mask (2^17) 51331651 (rowsBelow 7274)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=51331651) (m:=7274)
    (X:=52904512) (Y:=51331648) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7274))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_58 : 22167≤ ((ap 52904512 12 11).filter (51331648 < ·)).card := by
  have HH : 22167≤ popFast 14 (maskGeom (2^17) 51331655 (rowsBelow 7274)) := by decide +kernel
  have H : 22167≤ pop 17 (mask (2^17) 51331655 (rowsBelow 7274)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=51331655) (m:=7274)
    (X:=52904512) (Y:=51331648) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7274))

end A287299ExactFiniteH2
end

section
-- LeafH2B059
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_59 : 21959≤ ((ap 54477376 12 7).filter (52904512 < ·)).card := by
  have HH : 21959≤ popFast 14 (maskGeom (2^17) 52904515 (rowsBelow 7381)) := by decide +kernel
  have H : 21959≤ pop 17 (mask (2^17) 52904515 (rowsBelow 7381)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=52904515) (m:=7381)
    (X:=54477376) (Y:=52904512) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7381))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_59 : 22163≤ ((ap 54477376 12 11).filter (52904512 < ·)).card := by
  have HH : 22163≤ popFast 14 (maskGeom (2^17) 52904519 (rowsBelow 7381)) := by decide +kernel
  have H : 22163≤ pop 17 (mask (2^17) 52904519 (rowsBelow 7381)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=52904519) (m:=7381)
    (X:=54477376) (Y:=52904512) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7381))

end A287299ExactFiniteH2
end

section
-- LeafH2B060
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_60 : 22087≤ ((ap 56050240 12 7).filter (54477376 < ·)).card := by
  have HH : 22087≤ popFast 14 (maskGeom (2^17) 54477379 (rowsBelow 7487)) := by decide +kernel
  have H : 22087≤ pop 17 (mask (2^17) 54477379 (rowsBelow 7487)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=54477379) (m:=7487)
    (X:=56050240) (Y:=54477376) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7487))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_60 : 22035≤ ((ap 56050240 12 11).filter (54477376 < ·)).card := by
  have HH : 22035≤ popFast 14 (maskGeom (2^17) 54477383 (rowsBelow 7487)) := by decide +kernel
  have H : 22035≤ pop 17 (mask (2^17) 54477383 (rowsBelow 7487)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=54477383) (m:=7487)
    (X:=56050240) (Y:=54477376) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7487))

end A287299ExactFiniteH2
end

section
-- LeafH2B061
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_61 : 22085≤ ((ap 57623104 12 7).filter (56050240 < ·)).card := by
  have HH : 22085≤ popFast 14 (maskGeom (2^17) 56050243 (rowsBelow 7591)) := by decide +kernel
  have H : 22085≤ pop 17 (mask (2^17) 56050243 (rowsBelow 7591)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=56050243) (m:=7591)
    (X:=57623104) (Y:=56050240) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7591))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_61 : 22052≤ ((ap 57623104 12 11).filter (56050240 < ·)).card := by
  have HH : 22052≤ popFast 14 (maskGeom (2^17) 56050247 (rowsBelow 7591)) := by decide +kernel
  have H : 22052≤ pop 17 (mask (2^17) 56050247 (rowsBelow 7591)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=56050247) (m:=7591)
    (X:=57623104) (Y:=56050240) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7591))

end A287299ExactFiniteH2
end

section
-- LeafH2B062
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_62 : 22098≤ ((ap 59195968 12 7).filter (57623104 < ·)).card := by
  have HH : 22098≤ popFast 14 (maskGeom (2^17) 57623107 (rowsBelow 7694)) := by decide +kernel
  have H : 22098≤ pop 17 (mask (2^17) 57623107 (rowsBelow 7694)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=57623107) (m:=7694)
    (X:=59195968) (Y:=57623104) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7694))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_62 : 21951≤ ((ap 59195968 12 11).filter (57623104 < ·)).card := by
  have HH : 21951≤ popFast 14 (maskGeom (2^17) 57623111 (rowsBelow 7694)) := by decide +kernel
  have H : 21951≤ pop 17 (mask (2^17) 57623111 (rowsBelow 7694)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=57623111) (m:=7694)
    (X:=59195968) (Y:=57623104) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7694))

end A287299ExactFiniteH2
end

section
-- LeafH2B063
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_63 : 21955≤ ((ap 60768832 12 7).filter (59195968 < ·)).card := by
  have HH : 21955≤ popFast 14 (maskGeom (2^17) 59195971 (rowsBelow 7796)) := by decide +kernel
  have H : 21955≤ pop 17 (mask (2^17) 59195971 (rowsBelow 7796)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=59195971) (m:=7796)
    (X:=60768832) (Y:=59195968) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7796))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_63 : 21882≤ ((ap 60768832 12 11).filter (59195968 < ·)).card := by
  have HH : 21882≤ popFast 14 (maskGeom (2^17) 59195975 (rowsBelow 7796)) := by decide +kernel
  have H : 21882≤ pop 17 (mask (2^17) 59195975 (rowsBelow 7796)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=59195975) (m:=7796)
    (X:=60768832) (Y:=59195968) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7796))

end A287299ExactFiniteH2
end

section
-- LeafH2B064
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_64 : 21929≤ ((ap 62341696 12 7).filter (60768832 < ·)).card := by
  have HH : 21929≤ popFast 14 (maskGeom (2^17) 60768835 (rowsBelow 7896)) := by decide +kernel
  have H : 21929≤ pop 17 (mask (2^17) 60768835 (rowsBelow 7896)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=60768835) (m:=7896)
    (X:=62341696) (Y:=60768832) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7896))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_64 : 21907≤ ((ap 62341696 12 11).filter (60768832 < ·)).card := by
  have HH : 21907≤ popFast 14 (maskGeom (2^17) 60768839 (rowsBelow 7896)) := by decide +kernel
  have H : 21907≤ pop 17 (mask (2^17) 60768839 (rowsBelow 7896)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=60768839) (m:=7896)
    (X:=62341696) (Y:=60768832) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7896))

end A287299ExactFiniteH2
end

section
-- LeafH2B065
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_65 : 21970≤ ((ap 63914560 12 7).filter (62341696 < ·)).card := by
  have HH : 21970≤ popFast 14 (maskGeom (2^17) 62341699 (rowsBelow 7995)) := by decide +kernel
  have H : 21970≤ pop 17 (mask (2^17) 62341699 (rowsBelow 7995)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=62341699) (m:=7995)
    (X:=63914560) (Y:=62341696) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7995))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_65 : 21954≤ ((ap 63914560 12 11).filter (62341696 < ·)).card := by
  have HH : 21954≤ popFast 14 (maskGeom (2^17) 62341703 (rowsBelow 7995)) := by decide +kernel
  have H : 21954≤ pop 17 (mask (2^17) 62341703 (rowsBelow 7995)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=62341703) (m:=7995)
    (X:=63914560) (Y:=62341696) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 7995))

end A287299ExactFiniteH2
end

section
-- LeafH2B066
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_66 : 21619≤ ((ap 65487424 12 7).filter (63914560 < ·)).card := by
  have HH : 21619≤ popFast 14 (maskGeom (2^17) 63914563 (rowsBelow 8093)) := by decide +kernel
  have H : 21619≤ pop 17 (mask (2^17) 63914563 (rowsBelow 8093)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=63914563) (m:=8093)
    (X:=65487424) (Y:=63914560) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 8093))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_66 : 21912≤ ((ap 65487424 12 11).filter (63914560 < ·)).card := by
  have HH : 21912≤ popFast 14 (maskGeom (2^17) 63914567 (rowsBelow 8093)) := by decide +kernel
  have H : 21912≤ pop 17 (mask (2^17) 63914567 (rowsBelow 8093)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=63914567) (m:=8093)
    (X:=65487424) (Y:=63914560) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 8093))

end A287299ExactFiniteH2
end

section
-- LeafH2B067
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_7_67 : 21830≤ ((ap 67060288 12 7).filter (65487424 < ·)).card := by
  have HH : 21830≤ popFast 14 (maskGeom (2^17) 65487427 (rowsBelow 8190)) := by decide +kernel
  have H : 21830≤ pop 17 (mask (2^17) 65487427 (rowsBelow 8190)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=65487427) (m:=8190)
    (X:=67060288) (Y:=65487424) (a:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 8190))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b_11_67 : 21938≤ ((ap 67060288 12 11).filter (65487424 < ·)).card := by
  have HH : 21938≤ popFast 14 (maskGeom (2^17) 65487431 (rowsBelow 8190)) := by decide +kernel
  have H : 21938≤ pop 17 (mask (2^17) 65487431 (rowsBelow 8190)) := by
    simpa only [popFast_eq,maskGeom_rowsBelow_eq] using HH
  exact H.trans (count_lower_block (k:=17) (base:=65487431) (m:=8190)
    (X:=67060288) (Y:=65487424) (a:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (rowsBelow_cover (by decide)) (rowsBelow_inv 8190))

end A287299ExactFiniteH2
end

section
-- LeafH2Grid
namespace A287299ExactFiniteH2
open A287299FiniteAP A287299AnalyticAP A287299CSAQuick
open A287299TaggedTwelve A287299AnalyticTailBridge
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_0 : 72609≤ (ap 4145728 12 7).card := ap_block_add (by decide) next_sum_7_20 b_7_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_0 : 72626≤ (ap 4145728 12 11).card := ap_block_add (by decide) next_sum_11_20 b_11_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_1 : 75879≤ (ap 4342336 12 7).card := ap_block_add (by decide) c_7_0 b_7_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_1 : 75801≤ (ap 4342336 12 11).card := ap_block_add (by decide) c_11_0 b_11_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_2 : 79084≤ (ap 4538944 12 7).card := ap_block_add (by decide) c_7_1 b_7_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_2 : 79022≤ (ap 4538944 12 11).card := ap_block_add (by decide) c_11_1 b_11_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_3 : 82287≤ (ap 4735552 12 7).card := ap_block_add (by decide) c_7_2 b_7_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_3 : 82236≤ (ap 4735552 12 11).card := ap_block_add (by decide) c_11_2 b_11_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_4 : 85458≤ (ap 4932160 12 7).card := ap_block_add (by decide) c_7_3 b_7_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_4 : 85457≤ (ap 4932160 12 11).card := ap_block_add (by decide) c_11_3 b_11_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_5 : 88674≤ (ap 5128768 12 7).card := ap_block_add (by decide) c_7_4 b_7_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_5 : 88649≤ (ap 5128768 12 11).card := ap_block_add (by decide) c_11_4 b_11_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_6 : 91895≤ (ap 5325376 12 7).card := ap_block_add (by decide) c_7_5 b_7_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_6 : 91847≤ (ap 5325376 12 11).card := ap_block_add (by decide) c_11_5 b_11_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_7 : 95021≤ (ap 5521984 12 7).card := ap_block_add (by decide) c_7_6 b_7_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_7 : 95016≤ (ap 5521984 12 11).card := ap_block_add (by decide) c_11_6 b_11_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_8 : 98189≤ (ap 5718592 12 7).card := ap_block_add (by decide) c_7_7 b_7_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_8 : 98149≤ (ap 5718592 12 11).card := ap_block_add (by decide) c_11_7 b_11_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_9 : 101316≤ (ap 5915200 12 7).card := ap_block_add (by decide) c_7_8 b_7_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_9 : 101334≤ (ap 5915200 12 11).card := ap_block_add (by decide) c_11_8 b_11_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_10 : 104460≤ (ap 6111808 12 7).card := ap_block_add (by decide) c_7_9 b_7_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_10 : 104485≤ (ap 6111808 12 11).card := ap_block_add (by decide) c_11_9 b_11_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_11 : 110735≤ (ap 6505024 12 7).card := ap_block_add (by decide) c_7_10 b_7_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_11 : 110757≤ (ap 6505024 12 11).card := ap_block_add (by decide) c_11_10 b_11_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_12 : 116959≤ (ap 6898240 12 7).card := ap_block_add (by decide) c_7_11 b_7_12
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_12 : 117030≤ (ap 6898240 12 11).card := ap_block_add (by decide) c_11_11 b_11_12
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_13 : 123181≤ (ap 7291456 12 7).card := ap_block_add (by decide) c_7_12 b_7_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_13 : 123311≤ (ap 7291456 12 11).card := ap_block_add (by decide) c_11_12 b_11_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_14 : 129441≤ (ap 7684672 12 7).card := ap_block_add (by decide) c_7_13 b_7_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_14 : 129468≤ (ap 7684672 12 11).card := ap_block_add (by decide) c_11_13 b_11_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_15 : 135601≤ (ap 8077888 12 7).card := ap_block_add (by decide) c_7_14 b_7_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_15 : 135691≤ (ap 8077888 12 11).card := ap_block_add (by decide) c_11_14 b_11_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_16 : 141762≤ (ap 8471104 12 7).card := ap_block_add (by decide) c_7_15 b_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_16 : 141878≤ (ap 8471104 12 11).card := ap_block_add (by decide) c_11_15 b_11_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_17 : 147953≤ (ap 8864320 12 7).card := ap_block_add (by decide) c_7_16 b_7_17
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_17 : 148004≤ (ap 8864320 12 11).card := ap_block_add (by decide) c_11_16 b_11_17
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_18 : 154109≤ (ap 9257536 12 7).card := ap_block_add (by decide) c_7_17 b_7_18
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_18 : 154139≤ (ap 9257536 12 11).card := ap_block_add (by decide) c_11_17 b_11_18
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_19 : 160215≤ (ap 9650752 12 7).card := ap_block_add (by decide) c_7_18 b_7_19
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_19 : 160240≤ (ap 9650752 12 11).card := ap_block_add (by decide) c_11_18 b_11_19
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_20 : 166306≤ (ap 10043968 12 7).card := ap_block_add (by decide) c_7_19 b_7_20
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_20 : 166343≤ (ap 10043968 12 11).card := ap_block_add (by decide) c_11_19 b_11_20
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_21 : 172384≤ (ap 10437184 12 7).card := ap_block_add (by decide) c_7_20 b_7_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_21 : 172436≤ (ap 10437184 12 11).card := ap_block_add (by decide) c_11_20 b_11_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_22 : 178490≤ (ap 10830400 12 7).card := ap_block_add (by decide) c_7_21 b_7_22
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_22 : 178530≤ (ap 10830400 12 11).card := ap_block_add (by decide) c_11_21 b_11_22
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_23 : 184559≤ (ap 11223616 12 7).card := ap_block_add (by decide) c_7_22 b_7_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_23 : 184595≤ (ap 11223616 12 11).card := ap_block_add (by decide) c_11_22 b_11_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_24 : 196584≤ (ap 12010048 12 7).card := ap_block_add (by decide) c_7_23 b_7_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_24 : 196625≤ (ap 12010048 12 11).card := ap_block_add (by decide) c_11_23 b_11_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_25 : 208698≤ (ap 12796480 12 7).card := ap_block_add (by decide) c_7_24 b_7_25
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_25 : 208626≤ (ap 12796480 12 11).card := ap_block_add (by decide) c_11_24 b_11_25
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_26 : 220584≤ (ap 13582912 12 7).card := ap_block_add (by decide) c_7_25 b_7_26
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_26 : 220622≤ (ap 13582912 12 11).card := ap_block_add (by decide) c_11_25 b_11_26
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_27 : 232586≤ (ap 14369344 12 7).card := ap_block_add (by decide) c_7_26 b_7_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_27 : 232614≤ (ap 14369344 12 11).card := ap_block_add (by decide) c_11_26 b_11_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_28 : 244474≤ (ap 15155776 12 7).card := ap_block_add (by decide) c_7_27 b_7_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_28 : 244514≤ (ap 15155776 12 11).card := ap_block_add (by decide) c_11_27 b_11_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_29 : 256384≤ (ap 15942208 12 7).card := ap_block_add (by decide) c_7_28 b_7_29
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_29 : 256444≤ (ap 15942208 12 11).card := ap_block_add (by decide) c_11_28 b_11_29
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_30 : 268249≤ (ap 16728640 12 7).card := ap_block_add (by decide) c_7_29 b_7_30
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_30 : 268236≤ (ap 16728640 12 11).card := ap_block_add (by decide) c_11_29 b_11_30
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_31 : 280091≤ (ap 17515072 12 7).card := ap_block_add (by decide) c_7_30 b_7_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_31 : 280084≤ (ap 17515072 12 11).card := ap_block_add (by decide) c_11_30 b_11_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_32 : 291806≤ (ap 18301504 12 7).card := ap_block_add (by decide) c_7_31 b_7_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_32 : 291849≤ (ap 18301504 12 11).card := ap_block_add (by decide) c_11_31 b_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_33 : 303558≤ (ap 19087936 12 7).card := ap_block_add (by decide) c_7_32 b_7_33
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_33 : 303583≤ (ap 19087936 12 11).card := ap_block_add (by decide) c_11_32 b_11_33
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_34 : 315234≤ (ap 19874368 12 7).card := ap_block_add (by decide) c_7_33 b_7_34
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_34 : 315330≤ (ap 19874368 12 11).card := ap_block_add (by decide) c_11_33 b_11_34
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_35 : 326919≤ (ap 20660800 12 7).card := ap_block_add (by decide) c_7_34 b_7_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_35 : 327016≤ (ap 20660800 12 11).card := ap_block_add (by decide) c_11_34 b_11_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_36 : 338587≤ (ap 21447232 12 7).card := ap_block_add (by decide) c_7_35 b_7_36
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_36 : 338606≤ (ap 21447232 12 11).card := ap_block_add (by decide) c_11_35 b_11_36
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_37 : 350296≤ (ap 22233664 12 7).card := ap_block_add (by decide) c_7_36 b_7_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_37 : 350194≤ (ap 22233664 12 11).card := ap_block_add (by decide) c_11_36 b_11_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_38 : 361906≤ (ap 23020096 12 7).card := ap_block_add (by decide) c_7_37 b_7_38
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_38 : 361860≤ (ap 23020096 12 11).card := ap_block_add (by decide) c_11_37 b_11_38
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_39 : 373490≤ (ap 23806528 12 7).card := ap_block_add (by decide) c_7_38 b_7_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_39 : 373437≤ (ap 23806528 12 11).card := ap_block_add (by decide) c_11_38 b_11_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_40 : 385173≤ (ap 24592960 12 7).card := ap_block_add (by decide) c_7_39 b_7_40
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_40 : 384911≤ (ap 24592960 12 11).card := ap_block_add (by decide) c_11_39 b_11_40
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_41 : 408263≤ (ap 26165824 12 7).card := ap_block_add (by decide) c_7_40 b_7_41
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_41 : 407936≤ (ap 26165824 12 11).card := ap_block_add (by decide) c_11_40 b_11_41
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_42 : 431194≤ (ap 27738688 12 7).card := ap_block_add (by decide) c_7_41 b_7_42
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_42 : 430962≤ (ap 27738688 12 11).card := ap_block_add (by decide) c_11_41 b_11_42
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_43 : 453959≤ (ap 29311552 12 7).card := ap_block_add (by decide) c_7_42 b_7_43
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_43 : 453891≤ (ap 29311552 12 11).card := ap_block_add (by decide) c_11_42 b_11_43
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_44 : 476784≤ (ap 30884416 12 7).card := ap_block_add (by decide) c_7_43 b_7_44
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_44 : 476828≤ (ap 30884416 12 11).card := ap_block_add (by decide) c_11_43 b_11_44
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_45 : 499528≤ (ap 32457280 12 7).card := ap_block_add (by decide) c_7_44 b_7_45
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_45 : 499685≤ (ap 32457280 12 11).card := ap_block_add (by decide) c_11_44 b_11_45
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_46 : 522231≤ (ap 34030144 12 7).card := ap_block_add (by decide) c_7_45 b_7_46
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_46 : 522344≤ (ap 34030144 12 11).card := ap_block_add (by decide) c_11_45 b_11_46
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_47 : 544786≤ (ap 35603008 12 7).card := ap_block_add (by decide) c_7_46 b_7_47
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_47 : 544989≤ (ap 35603008 12 11).card := ap_block_add (by decide) c_11_46 b_11_47
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_48 : 567402≤ (ap 37175872 12 7).card := ap_block_add (by decide) c_7_47 b_7_48
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_48 : 567462≤ (ap 37175872 12 11).card := ap_block_add (by decide) c_11_47 b_11_48
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_49 : 589956≤ (ap 38748736 12 7).card := ap_block_add (by decide) c_7_48 b_7_49
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_49 : 590006≤ (ap 38748736 12 11).card := ap_block_add (by decide) c_11_48 b_11_49
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_50 : 612449≤ (ap 40321600 12 7).card := ap_block_add (by decide) c_7_49 b_7_50
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_50 : 612581≤ (ap 40321600 12 11).card := ap_block_add (by decide) c_11_49 b_11_50
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_51 : 634849≤ (ap 41894464 12 7).card := ap_block_add (by decide) c_7_50 b_7_51
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_51 : 634959≤ (ap 41894464 12 11).card := ap_block_add (by decide) c_11_50 b_11_51
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_52 : 657245≤ (ap 43467328 12 7).card := ap_block_add (by decide) c_7_51 b_7_52
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_52 : 657341≤ (ap 43467328 12 11).card := ap_block_add (by decide) c_11_51 b_11_52
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_53 : 679518≤ (ap 45040192 12 7).card := ap_block_add (by decide) c_7_52 b_7_53
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_53 : 679713≤ (ap 45040192 12 11).card := ap_block_add (by decide) c_11_52 b_11_53
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_54 : 701911≤ (ap 46613056 12 7).card := ap_block_add (by decide) c_7_53 b_7_54
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_54 : 702097≤ (ap 46613056 12 11).card := ap_block_add (by decide) c_11_53 b_11_54
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_55 : 723988≤ (ap 48185920 12 7).card := ap_block_add (by decide) c_7_54 b_7_55
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_55 : 724242≤ (ap 48185920 12 11).card := ap_block_add (by decide) c_11_54 b_11_55
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_56 : 746343≤ (ap 49758784 12 7).card := ap_block_add (by decide) c_7_55 b_7_56
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_56 : 746371≤ (ap 49758784 12 11).card := ap_block_add (by decide) c_11_55 b_11_56
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_57 : 768531≤ (ap 51331648 12 7).card := ap_block_add (by decide) c_7_56 b_7_57
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_57 : 768548≤ (ap 51331648 12 11).card := ap_block_add (by decide) c_11_56 b_11_57
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_58 : 790727≤ (ap 52904512 12 7).card := ap_block_add (by decide) c_7_57 b_7_58
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_58 : 790715≤ (ap 52904512 12 11).card := ap_block_add (by decide) c_11_57 b_11_58
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_59 : 812686≤ (ap 54477376 12 7).card := ap_block_add (by decide) c_7_58 b_7_59
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_59 : 812878≤ (ap 54477376 12 11).card := ap_block_add (by decide) c_11_58 b_11_59
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_60 : 834773≤ (ap 56050240 12 7).card := ap_block_add (by decide) c_7_59 b_7_60
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_60 : 834913≤ (ap 56050240 12 11).card := ap_block_add (by decide) c_11_59 b_11_60
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_61 : 856858≤ (ap 57623104 12 7).card := ap_block_add (by decide) c_7_60 b_7_61
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_61 : 856965≤ (ap 57623104 12 11).card := ap_block_add (by decide) c_11_60 b_11_61
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_62 : 878956≤ (ap 59195968 12 7).card := ap_block_add (by decide) c_7_61 b_7_62
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_62 : 878916≤ (ap 59195968 12 11).card := ap_block_add (by decide) c_11_61 b_11_62
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_63 : 900911≤ (ap 60768832 12 7).card := ap_block_add (by decide) c_7_62 b_7_63
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_63 : 900798≤ (ap 60768832 12 11).card := ap_block_add (by decide) c_11_62 b_11_63
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_64 : 922840≤ (ap 62341696 12 7).card := ap_block_add (by decide) c_7_63 b_7_64
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_64 : 922705≤ (ap 62341696 12 11).card := ap_block_add (by decide) c_11_63 b_11_64
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_65 : 944810≤ (ap 63914560 12 7).card := ap_block_add (by decide) c_7_64 b_7_65
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_65 : 944659≤ (ap 63914560 12 11).card := ap_block_add (by decide) c_11_64 b_11_65
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_66 : 966429≤ (ap 65487424 12 7).card := ap_block_add (by decide) c_7_65 b_7_66
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_66 : 966571≤ (ap 65487424 12 11).card := ap_block_add (by decide) c_11_65 b_11_66
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_7_67 : 988259≤ (ap 67060288 12 7).card := ap_block_add (by decide) c_7_66 b_7_67
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem c_11_67 : 988509≤ (ap 67060288 12 11).card := ap_block_add (by decide) c_11_66 b_11_67
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem lane_grid {n x : ℕ} (hL : 3949120≤ x) (hU : x≤ 71680000) :
    ((99:ℝ)/100)*scale12 x≤ ((lane n x).card:ℝ) := by
  by_cases h0 : x≤ 4145728
  · exact local_grid_step (L:=3949120) (U:=4145728) (d:=75) (by omega) (by omega)
      (quantitative_log (l:=3949120) (by decide) (by omega) (by decide +kernel))
      (by decide) next_sum_7_20 next_sum_11_20 (by decide) (by decide)
  by_cases h1 : x≤ 4342336
  · exact local_grid_step (L:=4145728) (U:=4342336) (d:=76) (by omega) (by omega)
      (quantitative_log (l:=4145728) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_0 c_11_0 (by decide) (by decide)
  by_cases h2 : x≤ 4538944
  · exact local_grid_step (L:=4342336) (U:=4538944) (d:=76) (by omega) (by omega)
      (quantitative_log (l:=4342336) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_1 c_11_1 (by decide) (by decide)
  by_cases h3 : x≤ 4735552
  · exact local_grid_step (L:=4538944) (U:=4735552) (d:=76) (by omega) (by omega)
      (quantitative_log (l:=4538944) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_2 c_11_2 (by decide) (by decide)
  by_cases h4 : x≤ 4932160
  · exact local_grid_step (L:=4735552) (U:=4932160) (d:=76) (by omega) (by omega)
      (quantitative_log (l:=4735552) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_3 c_11_3 (by decide) (by decide)
  by_cases h5 : x≤ 5128768
  · exact local_grid_step (L:=4932160) (U:=5128768) (d:=77) (by omega) (by omega)
      (quantitative_log (l:=4932160) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_4 c_11_4 (by decide) (by decide)
  by_cases h6 : x≤ 5325376
  · exact local_grid_step (L:=5128768) (U:=5325376) (d:=77) (by omega) (by omega)
      (quantitative_log (l:=5128768) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_5 c_11_5 (by decide) (by decide)
  by_cases h7 : x≤ 5521984
  · exact local_grid_step (L:=5325376) (U:=5521984) (d:=77) (by omega) (by omega)
      (quantitative_log (l:=5325376) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_6 c_11_6 (by decide) (by decide)
  by_cases h8 : x≤ 5718592
  · exact local_grid_step (L:=5521984) (U:=5718592) (d:=77) (by omega) (by omega)
      (quantitative_log (l:=5521984) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_7 c_11_7 (by decide) (by decide)
  by_cases h9 : x≤ 5915200
  · exact local_grid_step (L:=5718592) (U:=5915200) (d:=77) (by omega) (by omega)
      (quantitative_log (l:=5718592) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_8 c_11_8 (by decide) (by decide)
  by_cases h10 : x≤ 6111808
  · exact local_grid_step (L:=5915200) (U:=6111808) (d:=77) (by omega) (by omega)
      (quantitative_log (l:=5915200) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_9 c_11_9 (by decide) (by decide)
  by_cases h11 : x≤ 6505024
  · exact local_grid_step (L:=6111808) (U:=6505024) (d:=78) (by omega) (by omega)
      (quantitative_log (l:=6111808) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_10 c_11_10 (by decide) (by decide)
  by_cases h12 : x≤ 6898240
  · exact local_grid_step (L:=6505024) (U:=6898240) (d:=78) (by omega) (by omega)
      (quantitative_log (l:=6505024) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_11 c_11_11 (by decide) (by decide)
  by_cases h13 : x≤ 7291456
  · exact local_grid_step (L:=6898240) (U:=7291456) (d:=78) (by omega) (by omega)
      (quantitative_log (l:=6898240) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_12 c_11_12 (by decide) (by decide)
  by_cases h14 : x≤ 7684672
  · exact local_grid_step (L:=7291456) (U:=7684672) (d:=79) (by omega) (by omega)
      (quantitative_log (l:=7291456) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_13 c_11_13 (by decide) (by decide)
  by_cases h15 : x≤ 8077888
  · exact local_grid_step (L:=7684672) (U:=8077888) (d:=79) (by omega) (by omega)
      (quantitative_log (l:=7684672) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_14 c_11_14 (by decide) (by decide)
  by_cases h16 : x≤ 8471104
  · exact local_grid_step (L:=8077888) (U:=8471104) (d:=79) (by omega) (by omega)
      (quantitative_log (l:=8077888) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_15 c_11_15 (by decide) (by decide)
  by_cases h17 : x≤ 8864320
  · exact local_grid_step (L:=8471104) (U:=8864320) (d:=79) (by omega) (by omega)
      (quantitative_log (l:=8471104) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_16 c_11_16 (by decide) (by decide)
  by_cases h18 : x≤ 9257536
  · exact local_grid_step (L:=8864320) (U:=9257536) (d:=79) (by omega) (by omega)
      (quantitative_log (l:=8864320) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_17 c_11_17 (by decide) (by decide)
  by_cases h19 : x≤ 9650752
  · exact local_grid_step (L:=9257536) (U:=9650752) (d:=80) (by omega) (by omega)
      (quantitative_log (l:=9257536) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_18 c_11_18 (by decide) (by decide)
  by_cases h20 : x≤ 10043968
  · exact local_grid_step (L:=9650752) (U:=10043968) (d:=80) (by omega) (by omega)
      (quantitative_log (l:=9650752) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_19 c_11_19 (by decide) (by decide)
  by_cases h21 : x≤ 10437184
  · exact local_grid_step (L:=10043968) (U:=10437184) (d:=80) (by omega) (by omega)
      (quantitative_log (l:=10043968) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_20 c_11_20 (by decide) (by decide)
  by_cases h22 : x≤ 10830400
  · exact local_grid_step (L:=10437184) (U:=10830400) (d:=80) (by omega) (by omega)
      (quantitative_log (l:=10437184) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_21 c_11_21 (by decide) (by decide)
  by_cases h23 : x≤ 11223616
  · exact local_grid_step (L:=10830400) (U:=11223616) (d:=80) (by omega) (by omega)
      (quantitative_log (l:=10830400) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_22 c_11_22 (by decide) (by decide)
  by_cases h24 : x≤ 12010048
  · exact local_grid_step (L:=11223616) (U:=12010048) (d:=81) (by omega) (by omega)
      (quantitative_log (l:=11223616) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_23 c_11_23 (by decide) (by decide)
  by_cases h25 : x≤ 12796480
  · exact local_grid_step (L:=12010048) (U:=12796480) (d:=81) (by omega) (by omega)
      (quantitative_log (l:=12010048) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_24 c_11_24 (by decide) (by decide)
  by_cases h26 : x≤ 13582912
  · exact local_grid_step (L:=12796480) (U:=13582912) (d:=81) (by omega) (by omega)
      (quantitative_log (l:=12796480) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_25 c_11_25 (by decide) (by decide)
  by_cases h27 : x≤ 14369344
  · exact local_grid_step (L:=13582912) (U:=14369344) (d:=82) (by omega) (by omega)
      (quantitative_log (l:=13582912) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_26 c_11_26 (by decide) (by decide)
  by_cases h28 : x≤ 15155776
  · exact local_grid_step (L:=14369344) (U:=15155776) (d:=82) (by omega) (by omega)
      (quantitative_log (l:=14369344) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_27 c_11_27 (by decide) (by decide)
  by_cases h29 : x≤ 15942208
  · exact local_grid_step (L:=15155776) (U:=15942208) (d:=82) (by omega) (by omega)
      (quantitative_log (l:=15155776) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_28 c_11_28 (by decide) (by decide)
  by_cases h30 : x≤ 16728640
  · exact local_grid_step (L:=15942208) (U:=16728640) (d:=82) (by omega) (by omega)
      (quantitative_log (l:=15942208) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_29 c_11_29 (by decide) (by decide)
  by_cases h31 : x≤ 17515072
  · exact local_grid_step (L:=16728640) (U:=17515072) (d:=83) (by omega) (by omega)
      (quantitative_log (l:=16728640) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_30 c_11_30 (by decide) (by decide)
  by_cases h32 : x≤ 18301504
  · exact local_grid_step (L:=17515072) (U:=18301504) (d:=83) (by omega) (by omega)
      (quantitative_log (l:=17515072) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_31 c_11_31 (by decide) (by decide)
  by_cases h33 : x≤ 19087936
  · exact local_grid_step (L:=18301504) (U:=19087936) (d:=83) (by omega) (by omega)
      (quantitative_log (l:=18301504) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_32 c_11_32 (by decide) (by decide)
  by_cases h34 : x≤ 19874368
  · exact local_grid_step (L:=19087936) (U:=19874368) (d:=83) (by omega) (by omega)
      (quantitative_log (l:=19087936) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_33 c_11_33 (by decide) (by decide)
  by_cases h35 : x≤ 20660800
  · exact local_grid_step (L:=19874368) (U:=20660800) (d:=84) (by omega) (by omega)
      (quantitative_log (l:=19874368) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_34 c_11_34 (by decide) (by decide)
  by_cases h36 : x≤ 21447232
  · exact local_grid_step (L:=20660800) (U:=21447232) (d:=84) (by omega) (by omega)
      (quantitative_log (l:=20660800) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_35 c_11_35 (by decide) (by decide)
  by_cases h37 : x≤ 22233664
  · exact local_grid_step (L:=21447232) (U:=22233664) (d:=84) (by omega) (by omega)
      (quantitative_log (l:=21447232) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_36 c_11_36 (by decide) (by decide)
  by_cases h38 : x≤ 23020096
  · exact local_grid_step (L:=22233664) (U:=23020096) (d:=84) (by omega) (by omega)
      (quantitative_log (l:=22233664) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_37 c_11_37 (by decide) (by decide)
  by_cases h39 : x≤ 23806528
  · exact local_grid_step (L:=23020096) (U:=23806528) (d:=84) (by omega) (by omega)
      (quantitative_log (l:=23020096) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_38 c_11_38 (by decide) (by decide)
  by_cases h40 : x≤ 24592960
  · exact local_grid_step (L:=23806528) (U:=24592960) (d:=84) (by omega) (by omega)
      (quantitative_log (l:=23806528) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_39 c_11_39 (by decide) (by decide)
  by_cases h41 : x≤ 26165824
  · exact local_grid_step (L:=24592960) (U:=26165824) (d:=85) (by omega) (by omega)
      (quantitative_log (l:=24592960) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_40 c_11_40 (by decide) (by decide)
  by_cases h42 : x≤ 27738688
  · exact local_grid_step (L:=26165824) (U:=27738688) (d:=85) (by omega) (by omega)
      (quantitative_log (l:=26165824) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_41 c_11_41 (by decide) (by decide)
  by_cases h43 : x≤ 29311552
  · exact local_grid_step (L:=27738688) (U:=29311552) (d:=85) (by omega) (by omega)
      (quantitative_log (l:=27738688) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_42 c_11_42 (by decide) (by decide)
  by_cases h44 : x≤ 30884416
  · exact local_grid_step (L:=29311552) (U:=30884416) (d:=85) (by omega) (by omega)
      (quantitative_log (l:=29311552) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_43 c_11_43 (by decide) (by decide)
  by_cases h45 : x≤ 32457280
  · exact local_grid_step (L:=30884416) (U:=32457280) (d:=86) (by omega) (by omega)
      (quantitative_log (l:=30884416) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_44 c_11_44 (by decide) (by decide)
  by_cases h46 : x≤ 34030144
  · exact local_grid_step (L:=32457280) (U:=34030144) (d:=86) (by omega) (by omega)
      (quantitative_log (l:=32457280) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_45 c_11_45 (by decide) (by decide)
  by_cases h47 : x≤ 35603008
  · exact local_grid_step (L:=34030144) (U:=35603008) (d:=86) (by omega) (by omega)
      (quantitative_log (l:=34030144) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_46 c_11_46 (by decide) (by decide)
  by_cases h48 : x≤ 37175872
  · exact local_grid_step (L:=35603008) (U:=37175872) (d:=86) (by omega) (by omega)
      (quantitative_log (l:=35603008) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_47 c_11_47 (by decide) (by decide)
  by_cases h49 : x≤ 38748736
  · exact local_grid_step (L:=37175872) (U:=38748736) (d:=87) (by omega) (by omega)
      (quantitative_log (l:=37175872) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_48 c_11_48 (by decide) (by decide)
  by_cases h50 : x≤ 40321600
  · exact local_grid_step (L:=38748736) (U:=40321600) (d:=87) (by omega) (by omega)
      (quantitative_log (l:=38748736) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_49 c_11_49 (by decide) (by decide)
  by_cases h51 : x≤ 41894464
  · exact local_grid_step (L:=40321600) (U:=41894464) (d:=87) (by omega) (by omega)
      (quantitative_log (l:=40321600) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_50 c_11_50 (by decide) (by decide)
  by_cases h52 : x≤ 43467328
  · exact local_grid_step (L:=41894464) (U:=43467328) (d:=87) (by omega) (by omega)
      (quantitative_log (l:=41894464) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_51 c_11_51 (by decide) (by decide)
  by_cases h53 : x≤ 45040192
  · exact local_grid_step (L:=43467328) (U:=45040192) (d:=87) (by omega) (by omega)
      (quantitative_log (l:=43467328) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_52 c_11_52 (by decide) (by decide)
  by_cases h54 : x≤ 46613056
  · exact local_grid_step (L:=45040192) (U:=46613056) (d:=88) (by omega) (by omega)
      (quantitative_log (l:=45040192) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_53 c_11_53 (by decide) (by decide)
  by_cases h55 : x≤ 48185920
  · exact local_grid_step (L:=46613056) (U:=48185920) (d:=88) (by omega) (by omega)
      (quantitative_log (l:=46613056) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_54 c_11_54 (by decide) (by decide)
  by_cases h56 : x≤ 49758784
  · exact local_grid_step (L:=48185920) (U:=49758784) (d:=88) (by omega) (by omega)
      (quantitative_log (l:=48185920) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_55 c_11_55 (by decide) (by decide)
  by_cases h57 : x≤ 51331648
  · exact local_grid_step (L:=49758784) (U:=51331648) (d:=88) (by omega) (by omega)
      (quantitative_log (l:=49758784) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_56 c_11_56 (by decide) (by decide)
  by_cases h58 : x≤ 52904512
  · exact local_grid_step (L:=51331648) (U:=52904512) (d:=88) (by omega) (by omega)
      (quantitative_log (l:=51331648) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_57 c_11_57 (by decide) (by decide)
  by_cases h59 : x≤ 54477376
  · exact local_grid_step (L:=52904512) (U:=54477376) (d:=88) (by omega) (by omega)
      (quantitative_log (l:=52904512) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_58 c_11_58 (by decide) (by decide)
  by_cases h60 : x≤ 56050240
  · exact local_grid_step (L:=54477376) (U:=56050240) (d:=89) (by omega) (by omega)
      (quantitative_log (l:=54477376) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_59 c_11_59 (by decide) (by decide)
  by_cases h61 : x≤ 57623104
  · exact local_grid_step (L:=56050240) (U:=57623104) (d:=89) (by omega) (by omega)
      (quantitative_log (l:=56050240) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_60 c_11_60 (by decide) (by decide)
  by_cases h62 : x≤ 59195968
  · exact local_grid_step (L:=57623104) (U:=59195968) (d:=89) (by omega) (by omega)
      (quantitative_log (l:=57623104) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_61 c_11_61 (by decide) (by decide)
  by_cases h63 : x≤ 60768832
  · exact local_grid_step (L:=59195968) (U:=60768832) (d:=89) (by omega) (by omega)
      (quantitative_log (l:=59195968) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_62 c_11_62 (by decide) (by decide)
  by_cases h64 : x≤ 62341696
  · exact local_grid_step (L:=60768832) (U:=62341696) (d:=89) (by omega) (by omega)
      (quantitative_log (l:=60768832) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_63 c_11_63 (by decide) (by decide)
  by_cases h65 : x≤ 63914560
  · exact local_grid_step (L:=62341696) (U:=63914560) (d:=89) (by omega) (by omega)
      (quantitative_log (l:=62341696) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_64 c_11_64 (by decide) (by decide)
  by_cases h66 : x≤ 65487424
  · exact local_grid_step (L:=63914560) (U:=65487424) (d:=89) (by omega) (by omega)
      (quantitative_log (l:=63914560) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_65 c_11_65 (by decide) (by decide)
  by_cases h67 : x≤ 67060288
  · exact local_grid_step (L:=65487424) (U:=67060288) (d:=89) (by omega) (by omega)
      (quantitative_log (l:=65487424) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_66 c_11_66 (by decide) (by decide)
  exact local_grid_step (L:=67060288) (U:=71680000) (d:=90) (by omega) (by omega)
      (quantitative_log (l:=67060288) (by decide) (by omega) (by decide +kernel))
      (by decide) c_7_67 c_11_67 (by decide) (by decide)

end A287299ExactFiniteH2
end

section
-- TagWin04
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample04 : WindowData := ⟨12800000,17920000,261,233921419,3577708763,160000000001,400000001,[
⟨5,5059073301,71127163⟩,
⟨7,2953018141,54341680⟩,
⟨11,1432830055,37852742⟩,
⟨13,1096765082,33117444⟩,
⟨17,714010675,26720979⟩,
⟨19,597609122,24446046⟩,
⟨23,440208518,20981147⟩,
⟨29,303798890,17429828⟩,
⟨31,273051313,16524265⟩,
⟨37,205731229,14343334⟩,
⟨41,174569677,13212482⟩,
⟨43,161760862,12718525⟩,
⟨47,140302822,11844950⟩,
⟨53,115766150,10759468⟩,
⟨59,97512381,9874836⟩,
⟨61,92447516,9614964⟩,
⟨67,79561561,8919729⟩,
⟨71,72511957,8515396⟩,
⟨73,69359572,8328240⟩,
⟨79,61125108,7818255⟩,
⟨83,56480435,7515347⟩,
⟨89,50512513,7107216⟩,
⟨97,44013733,6634285⟩,
⟨101,41258058,6423244⟩,
⟨103,39983741,6323270⟩,
⟨107,37619147,6133445⟩,
⟨109,36520826,6043247⟩,
⟨113,34474460,5871496⟩,
⟨127,28598090,5347719⟩,
⟨131,27213783,5216684⟩,
⟨137,25332035,5033094⟩,
⟨139,24751374,4975076⟩,
⟨149,22147513,4706115⟩,
⟨151,21680030,4656182⟩,
⟨157,20369649,4513275⟩,
⟨163,19183278,4379872⟩,
⟨167,18453410,4295744⟩,
⟨173,17440110,4176136⟩,
⟨179,16514223,4063770⟩,
⟨181,16223228,4027807⟩,
⟨191,14885712,3858201⟩,
⟨193,14639670,3826183⟩,
⟨197,14166972,3763904⟩,
⟨199,13939849,3733611⟩,
⟨211,12693198,3562752⟩,
⟨223,11618103,3408534⟩,
⟨227,11292280,3360399⟩,
⟨229,11134898,3336900⟩,
⟨233,10830625,3290992⟩,
⟨239,10398875,3224729⟩,
⟨241,10261143,3203302⟩,
⟨251,9614906,3100792⟩,
⟨257,9258273,3042742⟩
]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample04_ok : ValidWindow sample04 :=
  ⟨by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide,
    by decide +kernel,by decide +kernel⟩
end A287299TaggedTwelve
end

section
-- TagWin05
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample05 : WindowData := ⟨17920000,35840000,329,261685304,4233202097,209422052258,457626543,[
⟨5,6621759458,81374195⟩,
⟨7,3865169496,62170488⟩,
⟨11,1875413817,43306049⟩,
⟨13,1435542465,37888554⟩,
⟨17,934559881,30570573⟩,
⟨19,782203304,27967898⟩,
⟨23,576183570,24003825⟩,
⟨29,397638669,19940880⟩,
⟨31,357393540,18904855⟩,
⟨37,269279102,16409726⟩,
⟨41,228492126,15115956⟩,
⟨43,211726822,14550836⟩,
⟨47,183640656,13551408⟩,
⟨53,151524904,12309546⟩,
⟨59,127632769,11297468⟩,
⟨61,121003428,11000156⟩,
⟨67,104137159,10204762⟩,
⟨71,94910017,9742178⟩,
⟨73,90783900,9528059⟩,
⟨79,80005909,8944603⟩,
⟨83,73926554,8598056⟩,
⟨89,66115213,8131127⟩,
⟨97,57609040,7590062⟩,
⟨101,54002170,7348617⟩,
⟨103,52334232,7234241⟩,
⟨107,49239243,7017068⟩,
⟨109,47801664,6913875⟩,
⟨113,45123201,6717381⟩,
⟨127,37431692,6118145⟩,
⟨131,35619789,5968232⟩,
⟨137,33156792,5758194⟩,
⟨139,32396772,5691817⟩,
⟨149,28988610,5384108⟩,
⟨151,28376727,5326981⟩,
⟨157,26661585,5163486⟩,
⟨163,25108759,5010865⟩,
⟨167,24153444,4914616⟩,
⟨173,22827148,4777777⟩,
⟨179,21615265,4649222⟩,
⟨181,21234386,4608079⟩,
⟨191,19483727,4414038⟩,
⟨193,19161686,4377407⟩,
⟨197,18542977,4306156⟩,
⟨199,18245699,4271499⟩,
⟨211,16613973,4076025⟩,
⟨223,15206793,3899589⟩,
⟨227,14780327,3844520⟩,
⟨229,14574332,3817635⟩,
⟨233,14176073,3765113⟩,
⟨239,13610961,3689304⟩,
⟨241,13430685,3664790⟩,
⟨251,12584833,3547511⟩,
⟨257,12118041,3481098⟩,
⟨263,11678746,3417419⟩,
⟨269,11264756,3356301⟩,
⟨271,11132035,3336471⟩,
⟨277,10748746,3278528⟩,
⟨281,10504982,3241139⟩,
⟨283,10386450,3222802⟩,
⟨293,9825106,3134503⟩,
⟨307,9118093,3019618⟩,
⟨311,8931179,2988508⟩,
⟨313,8840045,2973222⟩,
⟨317,8662248,2943170⟩
]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample05_ok : ValidWindow sample05 :=
  ⟨by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide,
    by decide +kernel,by decide +kernel⟩
end A287299TaggedTwelve
end

section
-- TagWin06
namespace A287299TaggedTwelve
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sample06 : WindowData := ⟨35840000,71680000,415,329702823,5986651818,364624971119,603841843,[
⟨5,11529152852,107373893⟩,
⟨7,6729650964,82034450⟩,
⟨11,3265285109,57142674⟩,
⟨13,2499424602,49994246⟩,
⟨17,1627163261,40338112⟩,
⟨19,1361895054,36903863⟩,
⟨23,1003193863,31673236⟩,
⟨29,692329134,26312149⟩,
⟨31,622258294,24945106⟩,
⟨37,468842147,21652764⟩,
⟨41,397827897,19945624⟩,
⟨43,368637809,19199943⟩,
⟨47,319736953,17881190⟩,
⟨53,263820181,16242543⟩,
⟨59,222221557,14907098⟩,
⟨61,210679204,14514793⟩,
⟨67,181313324,13465264⟩,
⟨71,165247937,12854880⟩,
⟨73,158063949,12572349⟩,
⟨79,139298378,11802474⟩,
⟨83,128713606,11345202⟩,
⟨89,115113271,10729086⟩,
⟨97,100303164,10015147⟩,
⟨101,94023239,9696559⟩,
⟨103,91119189,9545638⟩,
⟨107,85730501,9259077⟩,
⟨109,83227531,9122913⟩,
⟨113,78564056,8863637⟩,
⟨127,65172361,8072941⟩,
⟨131,62017654,7875129⟩,
⟨137,57729328,7597982⟩,
⟨139,56406055,7510397⟩,
⟨149,50472100,7104372⟩,
⟨151,49406751,7028994⟩,
⟨157,46420516,6813261⟩,
⟨163,43716888,6611875⟩,
⟨167,42053588,6484874⟩,
⟨173,39744372,6304314⟩,
⟨179,37634362,6134686⟩,
⟨181,36971212,6080396⟩,
⟨191,33923138,5824358⟩,
⟨193,33362433,5776023⟩,
⟨197,32285198,5682007⟩,
⟨199,31767606,5636276⟩,
⟨211,28926606,5378346⟩,
⟨223,26476564,5145539⟩,
⟨227,25734044,5072874⟩,
⟨229,25375385,5037399⟩,
⟨233,24681977,4968096⟩,
⟨239,23698059,4868066⟩,
⟨241,23384180,4835720⟩,
⟨251,21911467,4680969⟩,
⟨257,21098735,4593336⟩,
⟨263,20333878,4509311⟩,
⟨269,19613079,4428666⟩,
⟨271,19381998,4402500⟩,
⟨277,18714653,4326044⟩,
⟨281,18290236,4276709⟩,
⟨283,18083859,4252513⟩,
⟨293,17106502,4136001⟩,
⟨307,15875522,3984410⟩,
⟨311,15550086,3943360⟩,
⟨313,15391413,3923190⟩,
⟨317,15081849,3883536⟩,
⟨331,14074230,3751564⟩,
⟨337,13675449,3698033⟩,
⟨347,13050353,3612528⟩,
⟨349,12930900,3595956⟩,
⟨353,12697256,3563321⟩,
⟨359,12359426,3515598⟩,
⟨367,11931189,3454156⟩,
⟨373,11625598,3409634⟩,
⟨379,11332525,3366382⟩,
⟨383,11143751,3338226⟩,
⟨389,10870013,3296971⟩,
⟨397,10521668,3243713⟩,
⟨401,10354245,3217802⟩,
⟨409,10032106,3167350⟩
]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sample06_ok : ValidWindow sample06 :=
  ⟨by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide,
    by decide +kernel,by decide +kernel⟩
end A287299TaggedTwelve
end

section
-- LeafH2Exact
namespace A287299ExactFiniteH2
open A287299TaggedTwelve A287299AnalyticAP A287299AnalyticPartition A287299AnalyticTailBridge

set_option maxHeartbeats 0 in
def GridClaim : Prop :=
  ∀ n x : ℕ, 3949120≤ x → x≤ 71680000 → ((99:ℝ)/100)*scale12 x≤ ((lane n x).card:ℝ)

-- Reproduces precisely H2 in the merged reduction.
set_option maxHeartbeats 0 in
def LocalLeaf : Prop := by
  classical
  exact ∀ n : ℕ, n % 4 = 1 → 4096000768000048000003 < n → n ≤ 71680001^3 + 2 →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p =>
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    1 + B.card / Nat.log 2 n < C.card

set_option maxHeartbeats 0 in
theorem exact_if_grid (grid : GridClaim) : LocalLeaf := by
  intro n hm hlo hhi
  have hc : (10:ℕ)^18+3 ≤ 4096000768000048000003 := by decide
  obtain ⟨x, _, hl, hu⟩ := cube_bracket (n:=n) (hc.trans hlo.le)
  have hXL : 16000001≤ x := by
    by_contra! h
    have H := Nat.pow_le_pow_left (show x+1≤ 16000001 by omega) 3
    have hEq : (16000001:ℕ)^3+2 = 4096000768000048000003 := by decide
    omega
  have hXU : x≤ 71680000 := by
    by_contra! h
    have H := Nat.pow_le_pow_left (show 71680001≤ x by omega) 3
    omega
  have hLane := grid n x (by omega) hXU
  have hN : ¬n≤ 2000000 := by omega
  suffices hh : (if n≤ 2000000 then 0 else 1+(bases n).card/Nat.log 2 n)< (clean n).card by
    simpa [hN,bases,clean] using hh
  by_cases a : x≤ 17920000
  · exact exact_at_valid_local sample04_ok hLane
      (by change 12800000≤ x; omega) (by exact a) hm hl hu
  by_cases b : x≤ 35840000
  · exact exact_at_valid_local sample05_ok hLane
      (by change 17920000≤ x; omega) (by exact b) hm hl hu
  exact exact_at_valid_local sample06_ok hLane
    (by change 35840000≤ x; omega) (by exact hXU) hm hl hu

set_option maxHeartbeats 0 in
theorem leaf_H2 : LocalLeaf :=
  exact_if_grid (fun _ _ hL hU => lane_grid hL hU)

end A287299ExactFiniteH2
end

section
-- OfficialLeafH2
theorem OMA.solution : OMA.R_oeis_a287299_R1_H2_R1_H2_R1.H2 :=
  A287299ExactFiniteH2.leaf_H2
end
