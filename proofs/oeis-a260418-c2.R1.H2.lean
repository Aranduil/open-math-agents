import OMAReductions.R_oeis_a260418_c2_R1
/-
# Two representations for each unlisted n below 2^19

Credit: @retiredrats
Source: https://oeis.org/A260418
The saturation-at-two idea was also noted by @PianothShaveck.
-- Source: https://lefttosolve.com/p/oeis-a260418-c2 (via LTS Wiki)
Here z=2j+1 replaces the two residual forms by the single equation
3n+1=x^4+y^2+j(j+1). Construct the quadratic mask by balanced
recursion, then shift in y and x successively, retaining collisions.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace MultiplicityBits

def T (k : ℕ) := k*(k+1)

def binary : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun h recu a =>
    let b := a+2^h
    recu a ||| (recu b <<< (T b-T a)))

def M : ℕ := (1 <<< 1572864)-1

def shift (f : ℕ → ℕ) (lo : ℕ) (B : ℕ × ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (0,0) (fun j old =>
    let r := B.1 <<< f (lo+j)
    let s := B.2 <<< f (lo+j)
    (old.1 ||| r, old.2 ||| s ||| (old.1 &&& r)))

def trim (B : ℕ × ℕ) := (B.1 &&& M,B.2 &&& M)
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
      have t : T a ≤ T b := Nat.mul_le_mul ab (Nat.succ_le_succ ab)
      exact ⟨w,ab.trans hw,by omega⟩


def baseR (n w : ℕ) := T w = n
def js : ℕ × ℕ := (binary 11 0 &&& M,0)
def pairs := trim (shift (fun i => i^2) 1 js 1254)
def finalBits := shift (fun i => i^4) 0 pairs 36
def listed (s : List ℕ) : ℕ := s.foldr (fun i z => z ||| (1 <<< i)) 0
def one := listed (([0,4,54,159,289,999,1175,1404,16391,39688] : List ℕ).map (fun n => 3*n+1))
def everyThird : ℕ → ℕ :=
  Nat.rec 2 (fun k w => w ||| (w <<< (3*2^k)))

def window := everyThird 19

theorem in_window (k n : ℕ) (h : n < 2^k) : (everyThird k).testBit (3*n+1) = true := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by norm_num at h;omega
    rw [this]
    rfl
  | succ k ih =>
    rw [pow_succ] at h
    change (everyThird k ||| (everyThird k <<< (3*2^k))).testBit (3*n+1) = true
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    by_cases l : n < 2^k
    · exact Or.inl (ih _ l)
    · right
      refine ⟨by omega,?_⟩
      rw [show 3*n+1-3*2^k=3*(n-2^k)+1 by omega]
      exact ih _ (by omega)

theorem base : Sound baseR js := by
  constructor
  · intro n v
    change (binary 11 0 &&& M).testBit n = true at v
    rw [Nat.testBit_land,Bool.and_eq_true] at v
    obtain ⟨w,_,e⟩ := binary_sound 11 0 _ v.1
    exact ⟨w,by simpa [baseR,T] using e⟩
  · intro n h
    change (0:ℕ).testBit n = true at h
    simp at h

set_option maxRecDepth 12000 in
theorem final_sound : Sound (Layer (Layer baseR (fun i => i^2) 1 1254)
    (fun i => i^4) 0 36) finalBits :=
  extend (truncate_sound (extend base (fun i => i^2) 1 1254)) (fun i => i^4) 0 36

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked : (finalBits.2 ||| one) &&& window = window := by decide +kernel

theorem onList (s : List ℕ) (n : ℕ) : (listed s).testBit n = true → n ∈ s := by
  induction s with
  | nil => simp [listed]
  | cons k xs ih =>
    change (listed xs ||| (1 <<< k)).testBit n = true → _
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons]
    exact fun h => h.elim (fun a => Or.inr (ih a)) (fun e => Or.inl e.symm)


theorem decode (n x y j : ℕ)
    (h : Layer (Layer baseR (fun i => i^2) 1 1254) (fun i => i^4) 0 36
      (3*n+1) (x,y,j)) :
    0 < y ∧ 12*n+5=4*x^4+4*y^2+(2*j+1)^2 := by
  simp only [Layer,baseR,T] at h
  refine ⟨by omega,?_⟩
  have : 3*n+1=x^4+y^2+j*(j+1) := by omega
  nlinarith only [this]

end MultiplicityBits

open MultiplicityBits OMA.R_oeis_a260418_c2_R1

theorem OMA.solution : OMA.R_oeis_a260418_c2_R1.H2 := by
  intro n h out
  have a : window.testBit (3*n+1) = true := in_window 19 n h
  have b : ((finalBits.2 ||| one) &&& window).testBit (3*n+1) = true :=
    (congrArg (fun q => Nat.testBit q (3*n+1)) checked).trans a
  rw [Nat.testBit_land,Bool.and_eq_true,Nat.testBit_lor,Bool.or_eq_true] at b
  have no : ¬ one.testBit (3*n+1) = true := by
    intro d
    unfold one at d
    obtain ⟨i,l,e⟩ := List.mem_map.mp (onList _ _ d)
    exact out ((show i = n by omega) ▸ l)
  obtain ⟨⟨x,y,j⟩,⟨u,v,k⟩,ne,p,q⟩ := final_sound.2 _ (b.1.resolve_right no)
  obtain ⟨hy,eq⟩ := decode n x y j p
  obtain ⟨hv,eq'⟩ := decode n u v k q
  refine (two_iff n).mpr ⟨x,y,2*j+1,u,v,2*k+1,hy,by omega,hv,by omega,eq,eq',?_⟩
  simp only [ne_eq,Prod.mk.injEq] at ne ⊢
  omega
