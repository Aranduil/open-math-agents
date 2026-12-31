import OMAReductions.R_oeis_a266968_R2
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-
# Two-layer representation counts through 8,388,607

Credit: @retiredrats
Source: https://oeis.org/A266968

The first bitset stores one representation, the second stores
two distinct tuples. On inserting a new coordinate, a collision
between old and new offsets is sound because the coordinate labels
belong to disjoint ranges. The triangular mask is generated with
a balanced recursion in local coordinates. All counts are capped
at two. The kernel verifies the final coverage identity.
-/
namespace MultiplicityBits

def T (k : ℕ) := k*(k+1)/2

def binary : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun h recu a =>
    let b := a+2^h
    recu a ||| (recu b <<< (T b-T a)))

def M : ℕ := (1 <<< 8388608)-1

def shift (f : ℕ → ℕ) (lo : ℕ) (B : ℕ × ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (0,0) (fun j old =>
    let r := B.1 <<< f (lo+j)
    let s := B.2 <<< f (lo+j)
    (old.1 ||| r, old.2 ||| s ||| (old.1 &&& r)))

def trim (B : ℕ × ℕ) := (B.1 &&& M,B.2 &&& M)
def tris : ℕ × ℕ := (binary 12 1 <<< 1,0)
def cubes := trim (shift (fun i => i^3) 1 tris 203)
def quarts := trim (shift (fun i => i^4) 0 cubes 54)
def finalBits := shift (fun i => i^5) 0 quarts 25
def listed (s : List ℕ) : ℕ := s.foldr (fun i z => z ||| (1 <<< i)) 0
def one := listed [2,6,7,14,21,22,26,41,51,184,189,206,225,229,526,708]
def window := ((1 <<< 8388606)-1) <<< 2

def Sound {α : Type} (R : ℕ → α → Prop) (B : ℕ × ℕ) : Prop :=
  (∀ n : ℕ, B.1.testBit n = true → ∃ u, R n u) ∧
  (∀ n : ℕ, B.2.testBit n = true → ∃ u v, u ≠ v ∧ R n u ∧ R n v)

def Layer {α : Type} (R : ℕ → α → Prop) (f : ℕ → ℕ) (lo len n : ℕ)
    (a : ℕ × α) : Prop :=
  lo ≤ a.1 ∧ a.1 < lo+len ∧ f a.1 ≤ n ∧ R (n-f a.1) a.2

theorem truncate_sound {α : Type} {R : ℕ → α → Prop} {B : ℕ × ℕ}
    (ok : Sound R B) : Sound R (trim B) := by
  constructor
  · intro n h
    change (B.1 &&& M).testBit n = true at h
    rw [Nat.testBit_land,Bool.and_eq_true] at h
    exact ok.1 n h.1
  · intro n h
    change (B.2 &&& M).testBit n = true at h
    rw [Nat.testBit_land,Bool.and_eq_true] at h
    exact ok.2 n h.1

theorem extend {α : Type} {R : ℕ → α → Prop} {B : ℕ × ℕ}
    (ok : Sound R B) (f : ℕ → ℕ) (lo len : ℕ) :
    Sound (Layer R f lo len) (shift f lo B len) := by
  induction len with
  | zero =>
    constructor <;> intro n h <;> change (0:ℕ).testBit n = true at h <;> simp at h
  | succ k ih =>
    let c := lo+k
    let old := shift f lo B k
    have up {n : ℕ} {z : ℕ × α} (u : Layer R f lo k n z) : Layer R f lo (k+1) n z :=
      ⟨u.1,by have := u.2.1;omega,u.2.2⟩
    have put {n : ℕ} {z : α} (l : f c ≤ n) (u : R (n-f c) z) :
        Layer R f lo (k+1) n (c,z) :=
      ⟨show lo ≤ c by unfold c;omega,show c < lo+(k+1) by unfold c;omega,l,u⟩
    constructor
    · intro n h
      change (old.1 ||| (B.1 <<< f c)).testBit n = true at h
      rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with a|⟨l,b⟩
      · obtain ⟨x,hx⟩ := ih.1 n a
        exact ⟨x,up hx⟩
      · obtain ⟨y,hy⟩ := ok.1 _ b
        exact ⟨(c,y),put l hy⟩
    · intro n h
      change (old.2 ||| (B.2 <<< f c) ||| (old.1 &&& (B.1 <<< f c))).testBit n = true at h
      rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_lor,Bool.or_eq_true,
        Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_land,Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with (a|⟨l,b⟩)|⟨s,l,t⟩
      · obtain ⟨x,y,d,hx,hy⟩ := ih.2 n a
        exact ⟨x,y,d,up hx,up hy⟩
      · obtain ⟨x,y,d,hx,hy⟩ := ok.2 _ b
        exact ⟨(c,x),(c,y),fun e => d (congrArg Prod.snd e),put l hx,put l hy⟩
      · obtain ⟨x,hx⟩ := ih.1 n s
        obtain ⟨y,hy⟩ := ok.1 _ t
        exact ⟨x,(c,y),fun e => hx.2.1.ne (congrArg Prod.fst e),up hx,put l hy⟩

theorem binary_sound (h a n : ℕ) (bit : (binary h a).testBit n = true) :
    ∃ w : ℕ, a ≤ w ∧ T w = T a+n := by
  induction h generalizing a n with
  | zero =>
    change ((2:ℕ)^0).testBit n = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact ⟨a,le_rfl,by omega⟩
  | succ h ih =>
    let b := a+2^h
    change (binary h a ||| (binary h b <<< (T b-T a))).testBit n = true at bit
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with old|⟨l,v⟩
    · exact ih a n old
    · obtain ⟨w,hw,e⟩ := ih b _ v
      have ab : a ≤ b := Nat.le_add_right _ _
      have t : T a ≤ T b := Nat.div_le_div_right (Nat.mul_le_mul ab (Nat.succ_le_succ ab))
      exact ⟨w,ab.trans hw,by omega⟩

def baseR (n w : ℕ) := 0 < w ∧ T w = n

theorem base : Sound baseR tris := by
  constructor
  · intro n v
    change (binary 12 1 <<< 1).testBit n = true at v
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨w,hw,e⟩ := binary_sound 12 1 _ v.2
    change T w = 1+(n-1) at e
    exact ⟨w,hw,by omega⟩
  · intro n h
    change (0:ℕ).testBit n = true at h
    simp at h

def Valid (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ) :=
  0 < r.2.2.1 ∧ 0 < r.2.2.2 ∧ r.1^5+r.2.1^4+r.2.2.1^3+T r.2.2.2=n

set_option maxRecDepth 12000 in
theorem final_sound : Sound Valid finalBits := by
  have c := truncate_sound (extend base (fun i => i^3) 1 203)
  have q := truncate_sound (extend c (fun i => i^4) 0 54)
  have ok := extend q (fun i => i^5) 0 25
  have decode (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ)
      (h : Layer (Layer (Layer baseR (fun i => i^3) 1 203)
        (fun i => i^4) 0 54) (fun i => i^5) 0 25 n r) : Valid n r := by
    simp only [Layer,baseR] at h
    unfold Valid
    omega
  constructor
  · intro n h
    obtain ⟨x,p⟩ := ok.1 n h
    exact ⟨x,decode _ _ p⟩
  · intro n h
    obtain ⟨x,y,d,p,r⟩ := ok.2 n h
    exact ⟨x,y,d,decode _ _ p,decode _ _ r⟩

theorem onList (s : List ℕ) (n : ℕ) : (listed s).testBit n = true → n ∈ s := by
  induction s with
  | nil => simp [listed]
  | cons k xs ih =>
    change (listed xs ||| (1 <<< k)).testBit n = true → _
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons]
    exact fun h => h.elim (fun a => Or.inr (ih a)) (fun e => Or.inl e.symm)

theorem band (a b n : ℕ) (l : a ≤ n) (h : n < a+b) :
    ((((1:ℕ) <<< b)-1) <<< a).testBit n = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked : finalBits.1 &&& (finalBits.2 ||| one) &&& window = window := by decide +kernel

end MultiplicityBits

open MultiplicityBits

theorem OMA.solution : OMA.R_oeis_a266968_R2.H1 := by
  intro n l h
  have v : window.testBit n = true := band 2 8388606 n l h
  have p : (finalBits.1 &&& (finalBits.2 ||| one) &&& window).testBit n = true :=
    (congrArg (fun a => Nat.testBit a n) checked).trans v
  rw [Nat.testBit_land,Bool.and_eq_true,Nat.testBit_land,Bool.and_eq_true,
    Nat.testBit_lor,Bool.or_eq_true] at p
  obtain ⟨u,hx⟩ := final_sound.1 n p.1.1
  refine ⟨⟨u.1,u.2.1,u.2.2.1,u.2.2.2,hx⟩,?_⟩
  intro outside
  exact final_sound.2 n (p.1.2.resolve_right fun d => outside (onList _ _ d))
