import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H1_R1_H1_R1
import Mathlib

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
def denom (c d f : ℝ) := f + d*(1-f/c)
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Strong
variable {c k z T Q F b : ℝ} {h s : V → ℝ}
namespace Sample
def sqFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*t)
end Sample
end Strong
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Infer
variable {z γ ν β c k e T E P J H R : ℝ} {i : V}
structure Point (δ z γ ν β c k e P B F J u h f r : ℝ) : Prop where
  zero : 0 ≤ f
  full : f ≤ c
  length : 0 ≤ u
  extra : 0 ≤ h
  common : f*(c+2*e-2*z-f-h) ≤ J
  cap : r ≤ 1-(γ*u+ν*h+β*max 0 (f-z))
  large : r ≤ 0.75001 - (γ*u+ν*h+β*max 0 (f-z))/2
  test : ∀ κ b : ℝ, 0 < κ → κ ≤ b → c ≤ b → 1-δ+F ≤ b →
    denom b κ f * (r-P/κ) ≤ κ*(1-f/b)*(1-(γ*u+ν*h+β*max 0 (f-z)))+B
namespace Plan
def exact0 (f : ℝ) : ℝ := if f=0 then 1 else 0
end Plan
open Strong Sample
structure Rates where
  S : ℝ := 0
  B : ℝ := 0
  Q : ℝ := 0
  O : ℝ := 0
  L : ℝ := 0
  H : ℝ := 0
  Y : ℝ := 0
  V : ℝ := 0
def Rates.Good (a : Rates) := 0 ≤ a.S ∧ 0 ≤ a.B ∧ 0 ≤ a.Q ∧ 0 ≤ a.O ∧ 0 ≤ a.L ∧
    0 ≤ a.H ∧ 0 ≤ a.Y ∧ 0 ≤ a.V
end Infer
end
end Packet617
end Bounty
namespace Bounty
namespace Bits
open Finset
open scoped Classical
def word (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, B^i * f i
lemma word_succ (B n : ℕ) (f : ℕ → ℕ) :
    word B (n+1) f = f 0 + B * word B n (fun i => f (i+1)) := by
  unfold word
  rw [sum_range_succ', Nat.pow_zero, one_mul, add_comm, mul_sum]
  simp_rw [pow_succ', mul_assoc]
lemma digit {B n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < B) (hi : i < n) :
    word B n f / B^i % B = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.pow_zero, Nat.div_one, word_succ, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := hf 0 (by omega)
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, word_succ,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf _ (by omega)) (by omega)
def base (b : ℕ) : ℕ := 1 <<< (b+1)
def mid (b : ℕ) : ℕ := 1 <<< b
lemma mid_pos (b : ℕ) : 0 < mid b := by
  unfold mid
  rw [Nat.shiftLeft_eq]
  positivity
lemma base_eq (b : ℕ) : base b = 2 * mid b := by
  simp [base, mid, Nat.shiftLeft_eq, pow_succ']
lemma limb {b n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < base b) (hi : i < n) :
    (word (base b) n f).testBit ((b+1)*i+b) = true ↔ mid b ≤ f i := by
  have h := digit hf hi
  have he : 2 ^ ((b+1)*i+b) = base b ^ i * mid b := by
    simp [base, mid, Nat.shiftLeft_eq, Nat.pow_add, pow_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, he,
    ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_left_div_self, ← base_eq, h]
  have hh := hf i hi
  rw [base_eq] at hh
  constructor
  · intro hx
    by_contra! hn
    rw [Nat.div_eq_of_lt hn] at hx
    omega
  · intro hx
    apply Nat.div_eq_of_lt_le <;> omega
def mask (b n : ℕ) : ℕ :=
  mid b * (((1 <<< ((b+1)*n)) - 1) / (base b - 1))
lemma mask_eq (b n : ℕ) : mask b n = word (base b) n (fun _ => mid b) := by
  have h : 2 ≤ base b := by rw [base_eq]; have := mid_pos b; omega
  have he : 1 <<< ((b+1)*n) = base b ^ n := by
    simp [base, Nat.shiftLeft_eq, pow_mul]
  unfold mask word
  rw [he, ← Nat.geomSum_eq h, ← sum_mul, mul_comm]
def compareWords (b n p q : ℕ) : Bool :=
  let m := mask b n
  (m &&& (p + m - q)) == m
theorem compareWords_sound {b n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j < n, f j < mid b) (hg : ∀ j < n, g j < mid b)
    (hc : compareWords b n (word (base b) n f) (word (base b) n g) = true) :
    ∀ j < n, g j ≤ f j := by
  let M := fun _ : ℕ => mid b
  let t := fun j => f j + mid b - g j
  have hm : ∀ j < n, M j < base b := by
    intro j _
    have := mid_pos b
    rw [base_eq]
    unfold M
    omega
  have ht : ∀ j < n, t j < base b := by
    intro j hj
    have := hf j hj
    rw [base_eq]
    unfold t
    omega
  have he : word (base b) n f + word (base b) n M - word (base b) n g =
      word (base b) n t := by
    apply Nat.sub_eq_of_eq_add
    unfold word
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← mul_add, ← mul_add]
    have := hg j (mem_range.mp hj)
    unfold M t
    congr 1
    omega
  simp only [compareWords, beq_iff_eq, mask_eq] at hc
  rw [he] at hc
  intro j hj
  have h := congrArg (fun x : ℕ => x.testBit ((b+1)*j+b)) hc
  have hh := (limb hm hj).2 le_rfl
  rw [Nat.testBit_and, hh, Bool.true_and] at h
  have hx := (limb ht hj).1 h
  have := mid_pos b
  unfold t at hx
  omega
variable {ι : Type} [Fintype ι]
def code (s e : ι → ℕ) := ∑ j, s j * e j
def mono (x : ι → ℝ) (d e : ι → ℕ) :=
  ∏ j, x j ^ e j * (1 - x j) ^ (d j - e j)
lemma code_add (s a b : ι → ℕ) : code s (a+b) = code s a + code s b := by
  simp [code, mul_add, sum_add_distrib]
lemma mono_add (x : ι → ℝ) {d e f g : ι → ℕ} (h : e ≤ d) (h' : g ≤ f) :
    mono x (d+f) (e+g) = mono x d e * mono x f g := by
  unfold mono
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hj : (d+f) j - (e+g) j = (d j-e j)+(f j-g j) := by
    have h₁ : e j ≤ d j := h j
    have h₂ : g j ≤ f j := h' j
    simp only [Pi.add_apply]
    omega
  rw [hj, Pi.add_apply, pow_add, pow_add]
  ring
abbrev Pair := ℕ × ℕ
def Rep (x : ι → ℝ) (s : ι → ℕ) (b : ℕ) (d : ι → ℕ) (p : Pair) (y : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (m : I → ℕ) (e : I → ι → ℕ), (∀ i, e i ≤ d) ∧
    (∑ i, m i) = p.1 ∧ (∑ i, base b ^ code s (e i) * m i) = p.2 ∧
    (∑ i, (m i : ℝ) * mono x d (e i)) = y
namespace Rep
variable {x : ι → ℝ} {s d f : ι → ℕ} {b : ℕ} {p q : Pair} {y z : ℝ}
theorem term {e : ι → ℕ} (he : e ≤ d) (t : ℕ) :
    Rep x s b d (t, base b ^ code s e * t) ((t : ℝ) * mono x d e) := by
  refine ⟨Unit, inferInstance, fun _ => t, fun _ => e, fun _ => he, ?_, ?_, ?_⟩ <;> simp
theorem zero (d : ι → ℕ) : Rep x s b d 0 0 := by
  change Rep x s b d (0,0) 0
  simpa using term (x:=x) (s:=s) (b:=b) (le_refl d) 0
theorem add (h : Rep x s b d p y) (h' : Rep x s b d q z) :
    Rep x s b d (p+q) (y+z) := by
  obtain ⟨I, hi, a, e, he, ha, hp, hy⟩ := h
  obtain ⟨J, hj, c, g, hg, hc, hq, hz⟩ := h'
  refine ⟨I ⊕ J, inferInstance, Sum.elim a c, Sum.elim e g, ?_, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact he i
    · exact hg j
  · simp [Fintype.sum_sum_type, ha, hc]
  · simp [Fintype.sum_sum_type, hp, hq]
  · simp [Fintype.sum_sum_type, hy, hz]
theorem mul (h : Rep x s b d p y) (h' : Rep x s b f q z) :
    Rep x s b (d+f) (p*q) (y*z) := by
  obtain ⟨I, hi, a, e, he, ha, hp, hy⟩ := h
  obtain ⟨J, hj, c, g, hg, hc, hq, hz⟩ := h'
  refine ⟨I × J, inferInstance, fun ij => a ij.1 * c ij.2,
    fun ij => e ij.1 + g ij.2, fun ij => add_le_add (he _) (hg _), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Prod.fst_mul, ← ha, ← hc, sum_mul_sum]
  · rw [Fintype.sum_prod_type, Prod.snd_mul, ← hp, ← hq, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [code_add, pow_add]
    ring
  · rw [Fintype.sum_prod_type, ← hy, ← hz, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mono_add x (he i) (hg j), Nat.cast_mul]
    ring
end Rep
structure Grid (s d : ι → ℕ) (n : ℕ) : Prop where
  fits : ∀ {e}, e ≤ d → code s e < n
  inj : ∀ {e f}, e ≤ d → f ≤ d → code s e = code s f → e = f
lemma Grid.empty (s d : Fin 0 → ℕ) : Grid s d 1 := by
  constructor
  · intros
    simp [code]
  · intros
    ext i
    exact Fin.elim0 i
lemma Grid.next {m n : ℕ} {s d : Fin (m+1) → ℕ}
    (h0 : s 0 = n) (h : Grid (fun j : Fin m => s j.succ) (fun j => d j.succ) n) :
    Grid s d (n * (d 0 + 1)) := by
  let t := fun j : Fin m => s j.succ
  let cut := fun (e : Fin (m+1) → ℕ) (j : Fin m) => e j.succ
  have he : ∀ e, code s e = n * e 0 + code t (cut e) := by
    intro e
    unfold code
    rw [Fin.sum_univ_succ, h0]
  have ht : ∀ e, e ≤ d → code t (cut e) < n :=
    fun e h' => h.fits (e := cut e) (fun i => h' i.succ)
  constructor
  · intro e h'
    rw [he]
    calc
      _ < n * e 0 + n := Nat.add_lt_add_left (ht e h') _
      _ = n * (e 0 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n (Nat.add_le_add_right (h' 0) _)
  · intro e f he' hf' hcode
    rw [he, he] at hcode
    have hn : n > 0 := Nat.zero_lt_of_lt (ht e he')
    have heq : code t (cut e) = code t (cut f) := by
      have hp := congrArg (fun z => z % n) hcode
      rw [add_comm, add_comm (n * f 0), Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ht e he'), Nat.mod_eq_of_lt (ht f hf')] at hp
      exact hp
    have hcut : cut e = cut f :=
      h.inj (fun j => he' j.succ) (fun j => hf' j.succ) heq
    rw [heq] at hcode
    funext i
    cases i using Fin.cases with
    | zero => exact Nat.mul_left_cancel hn (Nat.add_right_cancel hcode)
    | succ j => exact congrFun hcut j
def UnitBox (x : ι → ℝ) := ∀ j, 0 ≤ x j ∧ x j ≤ 1
lemma Grid.lookup {s d : ι → ℕ} {n : ℕ} {x : ι → ℝ} (h : Grid s d n)
    (hx : UnitBox x) :
    ∃ f : ℕ → ℝ, (∀ i, 0 ≤ f i) ∧ ∀ e, e ≤ d → f (code s e) = mono x d e := by
  classical
  let hits := fun i => ∃ e, e ≤ d ∧ code s e = i
  refine ⟨fun i => if ha : hits i then mono x d ha.choose else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · apply prod_nonneg
      intro j _
      exact mul_nonneg (pow_nonneg (hx j).1 _) (pow_nonneg (sub_nonneg.mpr (hx j).2) _)
    · exact le_rfl
  · intro e he
    have ha : hits (code s e) := ⟨e, he, rfl⟩
    dsimp only
    rw [dif_pos ha, h.inj ha.choose_spec.1 he ha.choose_spec.2]
lemma Rep.read {s d : ι → ℕ} {b n : ℕ} {x : ι → ℝ} {p : Pair} {y : ℝ}
    {f : ℕ → ℝ} (h : Rep x s b d p y) (hg : Grid s d n)
    (hf : ∀ e, e ≤ d → f (code s e) = mono x d e) :
    ∃ a : ℕ → ℕ, (∀ i, a i ≤ p.1) ∧ word (base b) n a = p.2 ∧
      (∑ j ∈ range n, (a j : ℝ) * f j) = y := by
  obtain ⟨I, hi, m, e, he, hm, hp, hy⟩ := h
  let g := fun i => code s (e i)
  have map : ∀ i ∈ (univ : Finset I), g i ∈ range n :=
    fun i _ => mem_range.mpr (hg.fits (he i))
  refine ⟨fun j => ∑ i with g i = j, m i, ?_, ?_, ?_⟩
  · intro i
    rw [← hm]
    exact sum_le_sum_of_subset (filter_subset _ _)
  · rw [← hp, ← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
  · rw [← hy, ← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
    exact congrArg (fun t => (m i : ℝ) * t) (hf _ (he i))
def check (b n : ℕ) (p q : Pair) : Bool :=
  decide (p.1 < mid b) && decide (q.1 < mid b) && compareWords b n p.2 q.2
theorem Rep.sound {s d : ι → ℕ} {b n : ℕ} {x : ι → ℝ} {p q : Pair} {y z : ℝ}
    (h : Rep x s b d p y) (h' : Rep x s b d q z) (hg : Grid s d n)
    (hx : UnitBox x) (hc : check b n p q = true) : z ≤ y := by
  obtain ⟨f, hf, he⟩ := hg.lookup hx
  obtain ⟨a, ha, hp, hy⟩ := h.read hg he
  obtain ⟨c, hc', hq, hz⟩ := h'.read hg he
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ← hp, ← hq] at hc
  have hj := compareWords_sound (fun i _ => (ha i).trans_lt hc.1.1)
    (fun i _ => (hc' i).trans_lt hc.1.2) hc.2
  rw [← hz, ← hy]
  exact sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hj j (mem_range.mp hj'))) (hf j))
structure Pack where
  pos : Pair
  neg : Pair
def Pack.plus (p q : Pack) : Pack := ⟨p.pos + q.pos, p.neg + q.neg⟩
def Pack.minus (p q : Pack) : Pack := ⟨p.pos + q.neg, p.neg + q.pos⟩
def Pack.times (p q : Pack) : Pack :=
  ⟨p.pos * q.pos + p.neg * q.neg, p.pos * q.neg + p.neg * q.pos⟩
def Pack.pass (b n : ℕ) (p : Pack) : Bool := check b n p.pos p.neg
def Pack.const (m : ℕ) : Pack := ⟨(m,m),0⟩
def Pack.aff (b u L H : ℕ) : Pack :=
  ⟨(L+H, L + (H <<< ((b+1)*u))),0⟩
def Valid (x : ι → ℝ) (s : ι → ℕ) (b : ℕ) (d : ι → ℕ) (p : Pack) (w : ℝ) : Prop :=
  ∃ y z, Rep x s b d p.pos y ∧ Rep x s b d p.neg z ∧ y-z=w
namespace Valid
variable {x : ι → ℝ} {s d e : ι → ℕ} {b n : ℕ} {p q : Pack} {y z : ℝ}
theorem plus (h : Valid x s b d p y) (h' : Valid x s b d q z) :
    Valid x s b d (p.plus q) (y+z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, hu.add hw, hv.add ht, by ring⟩
theorem minus (h : Valid x s b d p y) (h' : Valid x s b d q z) :
    Valid x s b d (p.minus q) (y-z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, hu.add ht, hv.add hw, by ring⟩
theorem times (h : Valid x s b d p y) (h' : Valid x s b e q z) :
    Valid x s b (d+e) (p.times q) (y*z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, (hu.mul hw).add (hv.mul ht), (hu.mul ht).add (hv.mul hw), by ring⟩
theorem sound (h : Valid x s b d p y) (hg : Grid s d n)
    (hx : UnitBox x) (hc : Pack.pass b n p = true) : 0 ≤ y := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact sub_nonneg.mpr (hu.sound hv hg hx hc)
theorem const (m : ℕ) : Valid x s b 0 (Pack.const m) m := by
  refine ⟨m, 0, ?_, Rep.zero _, by simp⟩
  change Rep x s b 0 (m,m) _
  simpa [code, mono] using
    Rep.term (x:=x) (s:=s) (b:=b) (le_refl (0 : ι → ℕ)) m
end Valid
def unit [DecidableEq ι] (i : ι) : ι → ℕ := fun j => if i = j then 1 else 0
lemma Valid.aff [DecidableEq ι] {x : ι → ℝ} {s : ι → ℕ} {b : ℕ} (i : ι) (L H : ℕ) :
    Valid x s b (unit i) (Pack.aff b (s i) L H)
      ((L : ℝ)*(1-x i)+(H : ℝ)*x i) := by
  have ha := Rep.term (x:=x) (s:=s) (b:=b) (e:=0) (d:=unit i)
    (fun _ => Nat.zero_le _) L
  have hb := Rep.term (x:=x) (s:=s) (b:=b) (le_refl (unit i)) H
  have hl : mono x (unit i) 0 = 1-x i := by
    simp [mono, unit]
  have hh : mono x (unit i) (unit i) = x i := by
    simp [mono, unit]
  have hs : code s (unit i) = s i := by
    simp [code, unit, mul_ite]
  have hz : code s 0 = 0 := by simp [code]
  rw [hl, hz, pow_zero, one_mul] at ha
  rw [hh, hs, show base b ^ s i * H = H <<< ((b+1) * s i) by
    rw [mul_comm, Nat.shiftLeft_eq, pow_mul]; simp [base, Nat.shiftLeft_eq]] at hb
  exact ⟨_,_, ha.add hb, Rep.zero _, by ring⟩
lemma Valid.pad [DecidableEq ι] {x : ι → ℝ} {s d : ι → ℕ} {b : ℕ} {p : Pack} {y : ℝ}
    (h : Valid x s b d p y) (i : ι) :
    Valid x s b (d+unit i) (p.times (Pack.aff b (s i) 1 1)) y := by
  simpa using h.times (Valid.aff i 1 1)
end Bits
namespace Bits
open Finset
open scoped Classical
abbrev Block (n : ℕ) := Fin n → Pair
variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ} {p q : Pack} {y z : ℝ} {a b m r D : ℕ}
def Cert (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : Pack) (a : ℕ) (y : ℝ) : Prop := Valid x s b d p (a*y)
theorem Cert.add (h : Cert x s b d p a y) (h' : Cert x s b e q a z) (eq : e=d) :
    Cert x s b d (p.plus q) a (y+z) := by
  subst e
  unfold Cert at *
  rw [mul_add]
  exact h.plus h'
theorem Cert.sub (h : Cert x s b d p a y) (h' : Cert x s b e q a z) (eq : e=d) :
    Cert x s b d (p.minus q) a (y-z) := by
  subst e
  unfold Cert at *
  rw [mul_sub]
  exact h.minus h'
theorem Cert.mul (h : Cert x s b d p a y) (h' : Cert x s b e q m z) :
    Cert x s b (d+e) (p.times q) (a*m) (y*z) := by
  unfold Cert at *
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact h.times h'
theorem Cert.scale (h : Cert x s b d p a y) (m : ℕ) :
    Cert x s b d (p.times (Pack.const m)) (a*m) y := by
  unfold Cert at *
  simpa [mul_right_comm] using h.times (Valid.const m)
theorem Cert.lift (h : Cert x s b d p a y) (i : Fin n) :
    Cert x s b (d + unit i) (p.times (Pack.aff b (s i) 1 1)) a y :=
  Valid.pad h i
theorem Cert.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    Cert x s b 0 (Pack.const m) a y := by
  unfold Cert
  rw [h]
  exact Valid.const _
theorem Cert.yes (h : Cert x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : Pack.pass b m p = true) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (Valid.sound h hg hx ok) (by exact_mod_cast pa)
def Inside (D : ℕ) (B : Block n) (x : Fin n → ℝ) :=
  ∀ i, ((B i).1 : ℝ) ≤ D*x i ∧ D*x i ≤ (B i).2
lemma affine_unit {u v y : ℝ} (h : u ≤ y ∧ y ≤ v) :
    ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ u*(1-a)+v*a=y := by
  rcases (h.1.trans h.2).eq_or_lt with e|l
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  have p := sub_pos.mpr l
  refine ⟨(y-u)/(v-u),⟨div_nonneg (sub_nonneg.mpr h.1) p.le,
    (div_le_one p).mpr (by linarith)⟩,?_⟩
  field_simp
  ring
lemma Inside.build {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      Cert t s b (unit i) (Pack.aff b (s i) (B i).1 (B i).2) D (x i) := by
  choose t ht hw using fun i => affine_unit (h i)
  refine ⟨t,ht, fun i => ?_⟩
  unfold Cert
  rw [← hw i]
  exact Valid.aff _ _ _
inductive Tree (n : ℕ) where
  | leaf : ℕ → Tree n
  | fork : Fin n → ℕ → Tree n → Tree n → Tree n
namespace Tree
def lower (B : Block n) (i : Fin n) (m : ℕ) : Block n :=
  fun j => if j = i then ((B j).1,m) else B j
def upper (B : Block n) (i : Fin n) (m : ℕ) : Block n :=
  fun j => if j = i then (m,(B j).2) else B j
def run (f : Block n → ℕ → Bool) : Tree n → Block n → Bool
  | .leaf r, B => f B r
  | .fork i m lo hi, B => run f lo (lower B i m) && run f hi (upper B i m)
theorem good {f : Block n → ℕ → Bool} {P : (Fin n → ℝ) → Prop}
    (sound : ∀ u B r, Inside D B u → f B r = true → P u)
    (t : Tree n) {B : Block n} (hx : Inside D B x) (v : t.run f B = true) : P x := by
  induction t generalizing B with
  | leaf r => exact sound x B r hx v
  | fork i m t q ht hq =>
    have h := Bool.and_eq_true_iff.mp v
    rcases le_total ((D:ℝ)*x i) m with e|e
    · refine ht ?_ h.1
      intro j
      by_cases r : j = i
      · subst j
        simpa [lower] using And.intro (hx i).1 e
      · simpa [lower,r] using hx j
    · refine hq ?_ h.2
      intro j
      by_cases r : j = i
      · subst j
        simpa [upper] using And.intro e (hx i).2
      · simpa [upper,r] using hx j
end Tree
def Proves (n D : ℕ) (test : Block n → Bool) (P : (Fin n → ℝ) → Prop) :=
  ∀ u B, Inside D B u → test B = true → P u
end Bits
namespace Bits
open Finset
open scoped Classical
structure IntWord where
  size : ℕ
  val : ℤ
def IntWord.plus (p q : IntWord) : IntWord := ⟨p.size+q.size,p.val+q.val⟩
def IntWord.minus (p q : IntWord) : IntWord := ⟨p.size+q.size,p.val-q.val⟩
def IntWord.times (p q : IntWord) : IntWord := ⟨p.size*q.size,p.val*q.val⟩
def IntWord.const (m : ℕ) : IntWord := ⟨m,m⟩
def IntWord.aff (b u L H : ℕ) : IntWord :=
  ⟨L+H,↑(L+(H <<< ((b+1)*u)))⟩
def IntWord.bump (p : IntWord) (b u : ℕ) : IntWord :=
  ⟨p.size+p.size,p.val+(p.val <<< ((b+1)*u : ℕ))⟩
def IntWord.pass (b n : ℕ) (p : IntWord) : Bool :=
  let m := mask b n
  decide (p.size < mid b) && ((m &&& (p.val + (m:ℤ)).toNat) == m)
def Pack.compress (p : Pack) : IntWord :=
  ⟨p.pos.1+p.neg.1,(p.pos.2:ℤ)-p.neg.2⟩
lemma Pack.plus_eq (p q : Pack) :
    (p.plus q).compress=p.compress.plus q.compress := by
  simp [Pack.compress,Pack.plus,IntWord.plus]
  constructor <;> ring
lemma Pack.minus_eq (p q : Pack) :
    (p.minus q).compress=p.compress.minus q.compress := by
  simp [Pack.compress,Pack.minus,IntWord.minus]
  constructor <;> ring
lemma Pack.times_eq (p q : Pack) :
    (p.times q).compress=p.compress.times q.compress := by
  simp [Pack.compress,Pack.times,IntWord.times]
  constructor <;> ring
lemma Pack.const_eq (m : ℕ) : (Pack.const m).compress=IntWord.const m := by
  simp [Pack.compress,Pack.const,IntWord.const]
lemma Pack.aff_eq (b u L H : ℕ) :
    (Pack.aff b u L H).compress=IntWord.aff b u L H := by
  simp [Pack.compress,Pack.aff,IntWord.aff]
lemma Pack.bump_eq (p : Pack) (b u : ℕ) :
    (p.times (Pack.aff b u 1 1)).compress=p.compress.bump b u := by
  rw [Pack.times_eq,Pack.aff_eq]
  simp [IntWord.times,IntWord.aff,IntWord.bump,Int.shiftLeft_eq,Nat.shiftLeft_eq]
  constructor <;> ring
lemma Pack.passed {b n : ℕ} {p : Pack} (h : IntWord.pass b n p.compress) :
    Pack.pass b n p := by
  have w : ((p.pos.2:ℤ)-p.neg.2+mask b n).toNat=p.pos.2+mask b n-p.neg.2 := by omega
  simp only [Pack.compress,IntWord.pass,Bool.and_eq_true,w] at h
  have hh : p.pos.1+p.neg.1 < mid b := of_decide_eq_true h.1
  simp only [Pack.pass,check,compareWords,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,by omega⟩,h.2⟩
variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ} {p q : IntWord} {y z : ℝ} {a b m r D : ℕ}
def QR (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : IntWord) (a : ℕ) (y : ℝ) : Prop := ∃ u : Pack, Cert x s b d u a y ∧ u.compress=p
theorem QR.add (h : QR x s b d p a y) (h' : QR x s b e q a z) (eq : e=d) :
    QR x s b d (p.plus q) a (y+z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.add h' eq,u.plus_eq v⟩
theorem QR.sub (h : QR x s b d p a y) (h' : QR x s b e q a z) (eq : e=d) :
    QR x s b d (p.minus q) a (y-z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.sub h' eq,u.minus_eq v⟩
theorem QR.mul (h : QR x s b d p a y) (h' : QR x s b e q m z) :
    QR x s b (d+e) (p.times q) (a*m) (y*z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.mul h',u.times_eq v⟩
theorem QR.scale (h : QR x s b d p a y) (m : ℕ) :
    QR x s b d (p.times (IntWord.const m)) (a*m) y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.scale m,by rw [Pack.times_eq,Pack.const_eq]⟩
theorem QR.lift (h : QR x s b d p a y) (i : Fin n) :
    QR x s b (d + unit i) (p.bump b (s i)) a y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.lift i,u.bump_eq b (s i)⟩
theorem QR.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    QR x s b 0 (IntWord.const m) a y := ⟨_,Cert.atom m a y h,Pack.const_eq m⟩
theorem QR.yes (h : QR x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : IntWord.pass b m p = true) : 0 ≤ y := by
  obtain ⟨u,h,rfl⟩ := h
  exact h.yes hg hx pa (Pack.passed ok)
lemma Inside.compressed {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      QR t s b (unit i) (IntWord.aff b (s i) (B i).1 (B i).2) D (x i) := by
  obtain ⟨t,ht,v⟩ := h.build s b
  exact ⟨t,ht,fun i => ⟨_,v i,Pack.aff_eq ..⟩⟩
end Bits
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Cascade
open Bits
variable {z k L R g H s m M Y q p t x o j w v n f u E P r δ γ h J c F T a : ℝ}
def cv (x : ℕ) : ℝ := x*0.00001
lemma cv_pos {a : ℕ} (h : 0 < a) : 0 < cv a := by unfold cv; positivity
lemma cv_n (a : ℕ) : 0 ≤ cv a := by unfold cv; positivity
lemma cv_m {a b : ℕ} (h : a ≤ b) : cv a ≤ cv b :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by norm_num)
lemma cv_u {a : ℕ} (h : a ≤ 100000) : cv a ≤ 1 :=
  (cv_m h).trans_eq (by norm_num [cv])
end Cascade
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay
open Strong Sample Infer
variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
def den (a t k f : ℝ) := a*f+t*k*(1-f)
def hit (t k f : ℝ) := t*k*(1-f)
def base (p o : ℝ) := (1-p)*(0.75001+0.24999*o)
def off (p o : ℝ) := (1-p)*(0.5+0.5*o)
def al (p o a t k f : ℝ) :=
  off p o*den a t k f+p*hit t k f
def total (p o a t k f : ℝ) :=
  base p o*den a t k f+p*hit t k f
def share (p a k : ℝ) := p*a*k
structure Mix (p t o a k f : ℝ) : Prop where
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  la : 1 ≤ a
  pk : 0 < k
  uk : k ≤ 1
  nf : 0 ≤ f
  uf : f ≤ 1
namespace Mix
variable (m : Mix p t o a k f)
include m
lemma pa : 0 < a := zero_lt_one.trans_le m.la
lemma up : p ≤ 1 := m.pt.trans m.ut
lemma pk' : 0 < t*k := mul_pos m.nt m.pk
lemma tk : t*k ≤ a := ((mul_le_of_le_one_left m.pk.le m.ut).trans m.uk).trans m.la
lemma size : t*k ≤ den a t k f := by
  unfold den
  linarith only [mul_le_mul_of_nonneg_right m.tk m.nf]
lemma positive : 0 < den a t k f := m.pk'.trans_le m.size
lemma outer (j : Point δ z γ ν 0 c k e P B F J u h f r)
    (uc : c ≤ 1) (vv : 1-δ+F ≤ 1) :
    den a t k f * (r-a*P/(t*k)) ≤ hit t k f*(1-(γ*u+ν*h))+a*B := by
  have l := j.test (t*k/a) 1 (div_pos m.pk' m.pa)
    ((div_le_one m.pa).mpr m.tk) uc vv
  simp only [denom,zero_mul,add_zero,div_one] at l
  rw [div_div_eq_mul_div,mul_comm P a] at l
  have h := mul_le_mul_of_nonneg_left l m.pa.le
  have k1 : a*(t*k/a)=t*k := mul_div_cancel₀ _ m.pa.ne'
  unfold den hit
  rw [mul_add a _ B,← mul_assoc,← mul_assoc,mul_add a f,
    ← mul_assoc a (t*k/a),k1] at h
  exact h
lemma cash (j : Point δ z γ ν 0 c k e P B F J u h f r) (np : 0 ≤ P)
    (nν : 0 ≤ ν) (nb : 0 ≤ B) (uc : c ≤ 1) (vv : 1-δ+F ≤ 1) :
    k*den a t k f*(r+(γ*u-min 1 (γ*u))) ≤
      a*P*den a t k f + share p a k*B +
      k*(total p o a t k f-al p o a t k f*(min 1 (γ*u)+ν*h)) := by
  have cap := j.cap
  have lg := j.large
  simp only [zero_mul,add_zero] at cap lg
  have f₁ := mul_le_mul_of_nonneg_left (m.outer j uc vv) (mul_nonneg m.np m.pk.le)
  have f₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m.pt m.pk.le) (mul_nonneg
    (mul_nonneg m.positive.le m.pa.le) np)
  have p : p*k*(den a t k f*(a*P/(t*k))) ≤ a*P*den a t k f := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ m.pk']
    linarith only [f₂]
  have c₁ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) m.no)
  have c₂ := mul_le_mul_of_nonneg_left lg
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
  unfold total al share base off
  rcases le_total (γ*u) 1 with l|l
  · rw [min_eq_right l]
    linarith only [f₁,p,c₁,c₂]
  rw [min_eq_left l]
  have c₃ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg m.pk.le m.positive.le) m.np)
  have iv : 0 ≤ den a t k f-hit t k f := by
    unfold den hit
    linarith only [mul_nonneg m.pa.le m.nf]
  have c₄ := mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.np) iv) (mul_nonneg nν j.extra)
  have c₅ := mul_nonneg (mul_nonneg (mul_nonneg m.np m.pa.le) m.pk.le) nb
  have c₆ := mul_nonneg (mul_nonneg m.pa.le np) m.positive.le
  have c₇ := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
    (sub_nonneg.mpr l)
  have c₈ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
  linarith only [c₁,c₃,c₄,c₅,c₆,c₇,c₈,mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
      (mul_nonneg nν j.extra),
    mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo)]
end Mix
def extraPay (d v R : ℝ) := 2*d*v+v^2*R
def pick (d v g : ℝ) := d+v*max 0 g
lemma pick_fits {R v g : ℝ} (ng : 0 ≤ R) (ug : g ≤ R) :
    (pick d v g)^2 ≤ extraPay d v R * max 0 g + d^2 := by
  have m := le_max_left (0:ℝ) g
  have h := max_le ng ug
  unfold pick extraPay
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg v) m)]
variable {s b m M Y v i L R H₀ : ℝ}
def overall (s b : ℝ) := s+b/2
def charge (s b x y : ℝ) := 2*s*x+b*y
def amount (M s b w z : ℝ) := M+overall s b*w^2*z
structure Stage (δ z k e T γ ν R H₀ c E J P F H n : ℝ) : Prop where
  pd : 0 < δ
  ud : δ < 1
  nz : 0 ≤ z
  pk : 0 < k
  uk : k ≤ 1
  ne : 0 ≤ e
  pg : 0 < γ
  nv : 0 ≤ ν
  nc : 0 ≤ c
  uc : c ≤ 1
  edge : c+k=1+z
  nE : 0 ≤ E
  et : E ≤ T
  nJ : 0 ≤ J
  np : 0 ≤ P
  price : 0.24999*k+P+(γ*E+ν*J) ≤ z
  var : 1-δ+F ≤ 1
  bound : H+n*z ≤ R
  small : H ≤ H₀
lemma between {a b c : ℝ} (n : 0 ≤ E) (u : E ≤ T)
    (l : 0 ≤ a*(b+c*0) - (x+y*0)) (h : 0 ≤ a*(b+c*T) - (x+y*T)) :
    0 ≤ a*(b+c*E) - (x+y*E) := by
  rcases le_total 0 (a*c-y) with i|i
  · linarith only [l,mul_nonneg n i]
  linarith only [h,mul_le_mul_of_nonpos_left u i]
lemma balance {W a A B C D K N O : ℝ}
    (pw : 0 < W) (nh : 0 ≤ h) (nu : 0 ≤ u) (nJ : 0 ≤ J)
    (nk : 0 ≤ k) (mix : k*W*(r+(γ*u-min 1 (γ*u))) ≤
      a*P*W+K*(γ*E+ν*J)+k*(A-B*(min 1 (γ*u)+ν*h)))
    (clip : B ≤ W)
    (one : 0 ≤ W*C-(k*A+K*γ*E))
    (two : 0 ≤ W*D+B*γ)
    (three : 0 ≤ W*O+B*ν*k)
    (four : 0 ≤ W*N-K*ν) :
    k*r ≤ a*P+C+k*D*u+O*h+N*J := by
  apply le_of_mul_le_mul_left _ pw
  have aa := mul_nonneg (mul_nonneg nk (sub_nonneg.mpr clip)) (sub_nonneg.mpr (min_le_right 1 (γ*u)))
  linarith only [mix,aa,one,mul_nonneg (mul_nonneg nk nu) two,mul_nonneg three nh,mul_nonneg four nJ]
lemma Mix.clip (d : Mix p t o a k f) : al p o a t k f ≤ den a t k f := by
  have h : hit t k f ≤ den a t k f := by
    unfold hit den
    linarith only [mul_nonneg d.pa.le d.nf]
  have p' := mul_nonneg (mul_nonneg (sub_nonneg.mpr d.up) (sub_nonneg.mpr d.uo)) d.positive.le
  unfold al off
  linarith only [p',mul_le_mul_of_nonneg_left h d.np]
def menu (z k e γ s b m M Y w v : ℝ) : Rates :=
  { S := s, B := b/2, L := m*γ, H := amount M s b w z, Y := Y,
    Q := extraPay (w*z) v (1-k+e), O := extraPay (w*z) v (1-k+e) }
end Bay
end
end Packet617
namespace Bits
def lookupD {α : Type} (fallback : α) : List α → ℕ → α
  | [], _ => fallback
  | x::_, 0 => x
  | _::xs, i+1 => lookupD fallback xs i
def field20 (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (20*i)) 0xfffff
def readTree {n : ℕ} [NeZero n] : ℕ → ℕ → Tree n
  | 0, x => .leaf (Nat.shiftRight x 4)
  | h+1, x =>
    let i := Nat.land x 15
    bif Nat.beq i 0 then .leaf (Nat.shiftRight x 4) else
      let m := Nat.land (Nat.shiftRight x 4) 0xffffff
      let k := Nat.land (Nat.shiftRight x 28) 0xffff
      let t := Nat.shiftRight x 44
      .fork (Fin.ofNat n (i-1)) m
        (readTree h (Nat.land t (Nat.sub (Nat.shiftLeft 1 k) 1)))
        (readTree h (Nat.shiftRight t k))
end Bits
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay.Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
variable {δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f E P J h u : ℝ} {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ u₀ a c A H : ℝ}
def lerp (t a b : ℝ) := (1-t)*a+t*b
lemma lerp_nonneg (nt : 0 ≤ t) (ut : t ≤ 1) (na : 0 ≤ a) (nb : 0 ≤ b) :
    0 ≤ lerp t a b := add_nonneg (mul_nonneg (sub_nonneg.mpr ut) na) (mul_nonneg nt nb)
variable {d V₀ V₁ F N : ℝ}
lemma interpolate (lo : R₀ ≤ R) (hi : R ≤ R₁) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ R = lerp t R₀ R₁ := by
  rcases eq_or_lt_of_le (lo.trans hi) with eq|lt
  · exact ⟨0,le_rfl,zero_le_one,by unfold lerp; linarith⟩
  have p := sub_pos.mpr lt
  refine ⟨(R-R₀)/(R₁-R₀),div_nonneg (sub_nonneg.mpr lo) p.le,
    (div_le_one p).mpr (by linarith),?_⟩
  unfold lerp
  field_simp
  ring
def rate (δ z T : ℝ) := 2.08*δ+(2.5-1.8*T)*z*z
def reach (δ z : ℝ) := δ*z*(1.04+1.85*z)
def fee (δ T Q : ℝ) := δ*(2.05+T+1.9*Q)
end Bay.Haven
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay.Slate
open Strong Sample Infer
variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}
structure Span (δ : ℝ) : Prop where
  ld : 0.02941 ≤ δ
  ud : δ ≤ 0.04167
lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.ld]
structure Board (δ H m T z Q : ℝ) (b : ℕ) extends Span δ where
  pz : 0 < z
  nt : 0 ≤ T
  ut : T ≤ 0.67
  two : 2 ≤ b
  bm : (b:ℝ) ≤ m
  mb : m ≤ b+0.09
  eq : H+m*z=Q
  nh : 0 ≤ H
  pal : Q ≤ δ*((m+T)^2-m)
  cap : Q ≤ 1.012-1.53*T
namespace Board
variable (s : Board δ H m T z Q b)
include s
lemma hm : 2 ≤ m := (show (2:ℝ) ≤ b by exact_mod_cast s.two).trans s.bm
lemma mz : m*z ≤ Q := by linarith only [s.eq,s.nh]
lemma base : 2*z ≤ Q := (mul_le_mul_of_nonneg_right s.hm s.pz.le).trans s.mz
lemma slope : z ≤ δ*(m-1+2.34*T) := by
  apply le_of_mul_le_mul_left _ (by linarith only [s.hm] : 0 < m)
  linarith only [s.mz,s.pal,mul_nonneg (mul_nonneg s.pd.le s.nt)
    (show 0 ≤ 0.34*m-T by linarith only [s.hm,s.ut])]
lemma trend : z*z ≤ δ*(1.012-1.53*T-z*(1-2.34*T)) := by
  linarith only [mul_le_mul_of_nonneg_right s.slope s.pz.le,
    mul_le_mul_of_nonneg_left (s.mz.trans s.cap) s.pd.le]
lemma bound : z ≤ 0.19 := by
  by_contra! big
  have h : 1.012-1.53*T-z*(1-2.34*T) ≤ 0.822 := by
    linarith only [big,mul_nonneg s.nt (show 0 ≤ 1.53-2.34*z by
      linarith only [s.nt,s.base,s.cap])]
  linarith only [s.trend,(mul_le_mul_of_nonneg_left h s.pd.le).trans
    (mul_le_mul_of_nonneg_right s.ud (by norm_num)),mul_self_le_mul_self
      (by norm_num : (0:ℝ) ≤ 0.19) big.le]
end Board
open Haven (reach fee rate lerp)
def loss (δ z Q : ℝ) := 0.31*δ*z*Q
end Bay.Slate
end
end Packet617
end Bounty
namespace Bounty
namespace Bits
inductive SignedDigit where
  | pos (v : Nat)
  | neg (v : Nat)
namespace SignedDigit
def diff (a b : Nat) : SignedDigit := bif Nat.ble b a then pos (Nat.sub a b) else neg (Nat.sub b a)
def add : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => pos (Nat.add a b)
  | neg a, neg b => neg (Nat.add a b)
  | pos a, neg b => diff a b
  | neg a, pos b => diff b a
def sub : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => diff a b
  | neg a, neg b => diff b a
  | pos a, neg b => pos (Nat.add a b)
  | neg a, pos b => neg (Nat.add a b)
def mul : SignedDigit → SignedDigit → SignedDigit
  | pos a, pos b => pos (Nat.mul a b)
  | neg a, neg b => pos (Nat.mul a b)
  | pos a, neg b => neg (Nat.mul a b)
  | neg a, pos b => neg (Nat.mul a b)
def liftN (k : Nat) : SignedDigit → SignedDigit
  | pos a => pos (Nat.add a (Nat.shiftLeft a k))
  | neg a => neg (Nat.add a (Nat.shiftLeft a k))
def withMask (m : Nat) : SignedDigit → Nat
  | pos a => Nat.add m a
  | neg a => Nat.sub m a
end SignedDigit
structure FastWord where
  size : Nat
  val : SignedDigit
def FastWord.plus (p q : FastWord) : FastWord := ⟨Nat.add p.size q.size,p.val.add q.val⟩
def FastWord.minus (p q : FastWord) : FastWord := ⟨Nat.add p.size q.size,p.val.sub q.val⟩
def FastWord.times (p q : FastWord) : FastWord := ⟨Nat.mul p.size q.size,p.val.mul q.val⟩
def FastWord.const (m : Nat) : FastWord := ⟨m,SignedDigit.pos m⟩
def FastWord.aff (b u L H : Nat) : FastWord :=
  ⟨Nat.add L H,SignedDigit.pos (Nat.add L (Nat.shiftLeft H (Nat.mul (Nat.succ b) u)))⟩
def FastWord.bump (p : FastWord) (b u : Nat) : FastWord :=
  ⟨Nat.add p.size p.size,SignedDigit.liftN (Nat.mul (Nat.succ b) u) p.val⟩
def FastWord.pass (b n : Nat) (p : FastWord) : Bool :=
  let m := mask b n
  Nat.ble (Nat.succ p.size) (mid b) && ((m &&& (p.val.withMask m)) == m)
namespace SignedDigit
def value : SignedDigit → ℤ
  | pos n => n
  | neg n => -(n:ℤ)
theorem difference (a b : ℕ) : (diff a b).value = (a:ℤ)-b := by
  by_cases h : b ≤ a
  · rw [diff,Nat.ble_eq_true_of_le h]
    change ((a-b:ℕ):ℤ) = _
    omega
  · have hb : Nat.ble b a = false := by
      cases t : Nat.ble b a with
      | false => rfl
      | true => exact False.elim (h (Nat.le_of_ble_eq_true t))
    rw [diff,hb]
    change -((b-a:ℕ):ℤ) = _
    omega
theorem sum (p q : SignedDigit) : (p.add q).value=p.value+q.value := by
  cases p <;> cases q <;> simp only [add,difference] <;> simp [value] <;> omega
theorem subtr (p q : SignedDigit) : (p.sub q).value=p.value-q.value := by
  cases p <;> cases q <;> simp only [sub,difference] <;> simp [value] <;> omega
theorem product (p q : SignedDigit) : (p.mul q).value=p.value*q.value := by
  cases p <;> cases q <;> simp [mul,value]
theorem increase (k : ℕ) (p : SignedDigit) :
    (p.liftN k).value=p.value+(p.value <<< k) := by
  cases p <;> simp [liftN,value,Int.shiftLeft_eq,Nat.shiftLeft_eq]
  omega
theorem masked (m : ℕ) (p : SignedDigit) :
    p.withMask m = (p.value + (m:ℤ)).toNat := by
  cases p <;> simp [withMask,value] <;> omega
end SignedDigit
namespace FastWord
def read (p : FastWord) : IntWord := ⟨p.size,p.val.value⟩
theorem sum (p q : FastWord) : (p.plus q).read=p.read.plus q.read := by
  simp [read,plus,IntWord.plus,SignedDigit.sum]
theorem subtr (p q : FastWord) : (p.minus q).read=p.read.minus q.read := by
  simp [read,minus,IntWord.minus,SignedDigit.subtr]
theorem product (p q : FastWord) : (p.times q).read=p.read.times q.read := by
  simp [read,times,IntWord.times,SignedDigit.product]
theorem increase (p : FastWord) (b u : ℕ) : (p.bump b u).read=p.read.bump b u := by
  simp [read,bump,IntWord.bump,SignedDigit.increase]
theorem passed {p : FastWord} {b m : ℕ} (h : pass b m p = true) :
    IntWord.pass b m p.read = true := by
  unfold pass at h
  have arg := Bool.and_eq_true_iff.mp h
  have size := Nat.le_of_ble_eq_true arg.1
  have test := arg.2
  simp only [SignedDigit.masked] at test
  simp only [IntWord.pass,read,Bool.and_eq_true]
  exact ⟨decide_eq_true (show p.size < mid b from size),test⟩
end FastWord
variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ} {p q : FastWord} {y z : ℝ} {a b m r D : ℕ}
def SR (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : FastWord) (a : ℕ) (y : ℝ) : Prop := QR x s b d p.read a y
theorem SR.add (h : SR x s b d p a y) (h' : SR x s b e q a z) (eq : e=d) :
    SR x s b d (p.plus q) a (y+z) := by
  unfold SR at *
  rw [FastWord.sum]
  exact h.add h' eq
theorem SR.sub (h : SR x s b d p a y) (h' : SR x s b e q a z) (eq : e=d) :
    SR x s b d (p.minus q) a (y-z) := by
  unfold SR at *
  rw [FastWord.subtr]
  exact h.sub h' eq
theorem SR.mul (h : SR x s b d p a y) (h' : SR x s b e q m z) :
    SR x s b (d+e) (p.times q) (a*m) (y*z) := by
  unfold SR at *
  rw [FastWord.product]
  exact h.mul h'
theorem SR.scale (h : SR x s b d p a y) (m : ℕ) :
    SR x s b d (p.times (FastWord.const m)) (a*m) y := by
  unfold SR at *
  rw [FastWord.product]
  exact h.scale m
theorem SR.lift (h : SR x s b d p a y) (i : Fin n) :
    SR x s b (d + unit i) (p.bump b (s i)) a y := by
  unfold SR at *
  rw [FastWord.increase]
  exact h.lift i
theorem SR.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    SR x s b 0 (FastWord.const m) a y := QR.atom m a y h
theorem SR.yes (h : SR x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : FastWord.pass b m p = true) : 0 ≤ y :=
  QR.yes h hg hx pa (FastWord.passed ok)
lemma Inside.signedWord {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      SR t s b (unit i) (FastWord.aff b (s i) (B i).1 (B i).2) D (x i) :=
  h.compressed s b
end Bits
namespace Bits
lemma Grid.reorder {n m : ℕ} {s d : Fin n → ℕ}
    (p q : Fin n → Fin n) (e : Fin n → ℕ)
    (hp : ∀ i, p (q i) = i) (hq : ∀ i, q (p i) = i)
    (hd : ∀ i, d (p i) ≤ e i)
    (g : Grid (fun i => s (p i)) e m) : Grid s d m := by
  let σ : Equiv.Perm (Fin n) := ⟨p,q,hq,hp⟩
  have hc (u : Fin n → ℕ) : code (fun i => s (p i)) (fun i => u (p i)) = code s u :=
    Equiv.sum_comp σ (fun i => s i * u i)
  have bound {u : Fin n → ℕ} (hu : u ≤ d) : (fun i => u (p i)) ≤ e :=
    fun i => (hu (p i)).trans (hd i)
  constructor
  · intro u hu
    rw [← hc]
    exact g.fits (bound hu)
  · intro u v hu hv he
    rw [← hc u, ← hc v] at he
    have eq := g.inj (bound hu) (bound hv) he
    funext i
    simpa only [hp] using congrFun eq (q i)
def Tree.slice {n : ℕ} (test : Pair → ℕ → Bool) : Tree n → ℕ → ℕ → Bool
  | .leaf i, l, h => test (l,h) i
  | .fork _ m a b, l, h => slice test a l m && slice test b m h
lemma Tree.point {n : ℕ} {test : Pair → ℕ → Bool} (t : Tree n)
    {l h : ℕ} (x : ℝ) (lo : (l:ℝ) ≤ x) (hi : x ≤ (h:ℝ))
    (ok : t.slice test l h = true) :
    ∃ I i, ((I.1:ℝ) ≤ x ∧ x ≤ (I.2:ℝ)) ∧ test I i = true := by
  induction t generalizing l h with
  | leaf i => exact ⟨(l,h),i,⟨lo,hi⟩,ok⟩
  | fork j m a b ha hb =>
    have w := Bool.and_eq_true_iff.mp ok
    rcases le_total x (m:ℝ) with hm|hm
    · exact ha lo hm w.1
    · exact hb hm hi w.2
end Bits
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Gale.Soar
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def soar0On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))
  let a49 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a82 := FastWord.const 0x61a7
  let a95 := ((((((((FastWord.const 31).times a27).times a15).times a46).times (FastWord.const 50)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a82.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60)
  let a96 := FastWord.const 1
  let a101 := (FastWord.const gW).times a3
  let a102 := a101.times a15
  let a105 := (FastWord.const gV).times a3
  let a111 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a119 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a124 := (((a111.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a119.bump b 15)
  let a165 := (((a95.times (FastWord.const 0x5d21dba000)).minus ((((a54.times (FastWord.const 2)).plus (a62.times a96)).times ((((((((((a1.times a102).times a105).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a105.times a105).times a124)).times a59).bump b 60).plus ((((((a101.times a101).times a15).times a46).times (FastWord.const 0x186a0)).bump b 15).bump b 15))).bump b 1)).bump b 60).minus ((((((((FastWord.const gM).times a3).times (a27.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46)))).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 15).bump b 3)
  let a167 := (FastWord.const gU).times a3
  let a174 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a177 := ((a174.times (FastWord.const 1000)).bump b 60).plus a34
  let a178 := a27.times a177
  let a182 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a178.bump b 3)
  let a208 := (FastWord.const rX).times a3
  let a230 := a62.times ((FastWord.const rY).times a3)
  let a245 := ((a54.times a208).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a52.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a208).bump b 240))).plus ((a230.times ((((((a52.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a96).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a254 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a285 := ((a17.times (((a245.times (FastWord.const 20)).bump b 3).plus ((((a1.times a54).times a208).plus a230).times ((((((a102.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a105.times ((a124.bump b 240).minus a254)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a111.minus a49).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a119).bump b 15)).bump b 240).minus a254)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a303 := (((a165.plus ((((((a54.times a167).times (((((a1.times a182).times a59).times (FastWord.const 20)).bump b 60).minus ((a167.times ((((((a178.times a177).minus ((((a27.times a174).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).times (FastWord.const 20)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 0x4a817c800)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a285.bump b 60).plus ((((((((((a1.times a17).times a167).times a54).times a208).times a182).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a306 := (FastWord.const rP).times a3
  FastWord.pass b 960 ((a25.times a303).minus (((((((((((a17.times ((((a6.minus a306).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a82.times ((FastWord.const rO).times a3)))).times a25).plus ((a306.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 0x8e1bc9bf040000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240))
def soar0 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar0On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
def empty1 (capB : ℕ) (B : Block 4) : Bool :=
  let b := 97
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.aff b 6 (B 0).1 (B 0).2
  let a4 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a5 := a0.times (FastWord.const 0x186a0)
  let a6 := a5.bump b 1
  let a7 := a6.plus a4
  let a8 := FastWord.const 9
  let a9 := a8.times (FastWord.const 1000)
  let a10 := a9.bump b 1
  let a11 := a7.plus a10
  let a12 := a11.times a11
  let a13 := a0.times (FastWord.const 100)
  let a14 := a13.plus a8
  let a15 := a14.times (FastWord.const 0x5f5e100)
  let a16 := a15.bump b 1
  let a17 := a16.bump b 1
  let a18 := a12.minus a17
  let a19 := a3.times a18
  let a20 := a2.times (FastWord.const 0x2540be400)
  let a21 := a20.bump b 6
  let a22 := a21.bump b 1
  let a23 := a22.bump b 1
  let a24 := a19.bump b 3
  let a25 := a23.minus a24
  let a26 := FastWord.const 1
  let a27 := a26.times (FastWord.const 0x989680)
  let a28 := a27.bump b 6
  let a29 := a28.bump b 3
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a25.minus a31
  FastWord.pass b 12 a32
end Gale.Soar
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Bits
open Cascade (cv cv_n cv_u)
def quad (δ : ℝ) := 0.545+5.29*δ
def tilt (δ : ℝ) : ℝ := 1.606-0.38*δ
def pitch (δ : ℝ) := 2+1.04*δ
def phi (δ Q T : ℝ) := Q*(1.06+quad δ*Q)+T*(pitch δ+tilt δ*Q+T)
end Glacier
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Strong.Sample
variable {c k T Q : ℝ} {h s : V → ℝ}
def roundFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)-f+u-E)-k*x-(2*(c+k-(1-δ))+T)*t)
end Strong.Sample
namespace Swell
open Strong Infer
open Strong.Sample (sqFee roundFee)
variable {c b z n A Q T u γ ν β k e P J E H R t₀ K B N L Λ : ℝ}
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
def capCost (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H L : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(a.Q*c+A*n)+
      (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E))) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(a.O*c+B₀*n)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-L-0.24999*k-P-B))-a.V*F
def tariff (t₀ Λ ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*(sqFee δ c k T E f u x s+2*t₀*x*(z+δ-Λ+h-Λ*u)) + a.B*roundFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f
def Suffices (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) + A ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) + B₀ ∧
      k*(r-tariff t₀ Λ ν β z a δ γ c k T E u h f x y s t) + capCost t₀ Λ K A B₀ n a δ z γ c k T E P B J F H R ≤
        R + (k-z)+P+B
open Bay (den hit al total share overall amount charge pick pick_fits extraPay Stage between Mix balance menu)
variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b m M Y v i L R H₀ : ℝ}
def quote (t₀ Λ K δ z k e T _γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-L-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*(3.5*δ)*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)
def test (t₀ Λ δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2*y-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)
def mark (t₀ Λ δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  a*γ+m*(3.5*δ)-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)-2*s*t₀*Λ
def slope (t₀ Λ δ z T γ s b m Y x y : ℝ) :=
  m*(3.5*δ)+Y*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)-2*t₀*s*x*Λ
def primary (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j+test t₀ Λ δ z k e s b w v x y i f+
      mark t₀ Λ δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)
def secondary (t₀ Λ δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope t₀ Λ δ z T γ s b m Y x y+al p o a t k f*γ
def third (t₀ z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k
def fourth (t₀ z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + 2*t₀*s + ν*a-i)-share p a k * ν
structure Pass (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
  nj : 0 ≤ j
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  nx : 0 ≤ x
  ux : x ≤ 1
  ny : 0 ≤ y
  uy : y ≤ 1
  ni : 0 ≤ i
  first : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary t₀ Λ δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third t₀ z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth t₀ z k ν s b M Y w j p t i f
structure Table (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f
def award (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v 0 + test t₀ Λ δ z k e s b w v x y 0 f +
      mark t₀ Λ δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope t₀ Λ δ z T γ s b m Y x y*u +
    k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)*h +
    (amount M s b w z + 2*t₀*s + ν*(1+2*Y))*J
lemma net {δ z k e T γ ν R H₀ L s b m M Y w v j x y i f E P J h u r : ℝ}
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j + test t₀ Λ δ z k e s b w v x y i f +
        mark t₀ Λ δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope t₀ Λ δ z T γ s b m Y x y*u+
      (k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)*h+
      (amount M s b w z + 2*t₀*s + ν*(1+2*Y+j)-i)*J) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]
lemma proceed (d : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (r₀ : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  have g : Mix p t o (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,r₀.zero,r₀.full.trans d.uc⟩
  have v := g.cash r₀ d.np d.nv
    (add_nonneg (mul_nonneg d.pg.le d.nE) (mul_nonneg d.nv d.nJ)) d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  apply Swell.net common p₀.ni p₀.nj tight
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le v g.clip
    (between d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four
lemma settle (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M) (nv : 0 ≤ v)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u) :
    let q := pick (w*z) v (c-z+e-f-h)
    let m₀ := menu z k e (3.5*δ) s b m M Y w v
    k*(r-tariff t₀ Λ ν 0 z m₀ δ γ c k T E u h f x y q q)+
      capCost t₀ Λ K ((w*z)^2) ((w*z)^2) n m₀ δ z γ c k T E P (γ*E+ν*J) J F H L ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have e₁ : 1-k+e-f-h = c-z+e-f-h := by linarith only [g.edge]
  have r₁ : w*z+v*(1-k+e-f-h) ≤ q := by
    rw [e₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ..) nv)
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ charge s b x y by unfold Bay.charge; positivity))
  have w₁ := mul_le_mul_of_nonneg_left g.bound
    (mul_nonneg (mul_nonneg (show 0 ≤ overall s b by unfold overall; positivity) (sq_nonneg w)) g.nz)
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,slope,amount,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,roundFee,amount,overall,zero_mul,add_zero,sub_zero,
    show z+δ=c+k-(1-δ) by linarith only [g.edge]]
  unfold overall at w₁
  unfold Bay.charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,w₁,v₀]
theorem deliver (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (tab : Table t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v) :
    Suffices t₀ Λ K ((w*z)^2) ((w*z)^2) n (menu z k e (3.5*δ) s b m M Y w v)
       δ z γ ν 0 c k e T E P (γ*E+ν*J) J F H L := by
  have n : 0 ≤ 1-k+e := by linarith only [g.uk,g.ne]
  have w₀ := mul_nonneg tab.nw g.nz
  have q : 0 ≤ extraPay (w*z) v (1-k+e) := by
    unfold extraPay
    have := tab.nv
    positivity
  have a : 0 ≤ amount M s b w z := by
    have := tab.nM
    have := tab.ns
    have := tab.nb
    have := g.nz
    unfold amount overall
    positivity
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm (mul_nonneg (by norm_num) g.pd.le),a,tab.nY,le_rfl⟩,
    sq_nonneg _,sq_nonneg _,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,d⟩ := tab.get f r₀.zero (r₀.full.trans g.uc)
  have p₁ := pick_fits (d:=w*z) (v:=v) n
    (show c-z+e-f-h ≤ 1-k+e by linarith only [g.edge,r₀.zero,r₀.extra])
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM tab.nv d.nx d.ny (proceed g tight r₀ tab.nY d)⟩
open Bay.Haven (lerp lerp_nonneg reach rate fee)
open Bay.Slate (loss)
variable {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ Δ : ℝ}
lemma one (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ primary t₀ Λ (Δ-R₀) δ z k e T γ₀ (5*z) 0 L₀ s b m M Y w v j p o t x y i f E)
    (r : 0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f E) :
    0 ≤ primary t₀ Λ (Δ-(lerp u R₀ R₁)) δ z k e T (lerp u γ₀ γ₁) (5*z+u*H₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f E := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold primary quote mark lerp
  dsimp only
  ring
lemma two (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ secondary t₀ Λ δ z k T γ₀ s b m Y j p o t x y f)
    (r : 0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f) :
    0 ≤ secondary t₀ Λ δ z k T (lerp u γ₀ γ₁) s b m Y j p o t x y f := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold secondary slope lerp
  dsimp only
  ring
def Pair (t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f : ℝ) :=
   Pass t₀ Λ (Δ-R₀) δ z k e T γ₀ ν (5*z) 0 L₀ s b m M Y w v j p o t x y i f ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f 0 ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f T ∧
   0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f
theorem Pair.sound (nt : 0 ≤ u) (ut : u ≤ 1)
    (g : Pair t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f) :
    Pass t₀ Λ (Δ-lerp u R₀ R₁) δ z k e T (lerp u γ₀ γ₁) ν (5*z+u*H₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f := by
  obtain ⟨l,r,q,t'⟩ := g
  exact ⟨l.nj,l.np,l.pt,l.nt,l.ut,l.no,l.uo,l.nx,l.ux,l.ny,l.uy,l.ni,
    one nt ut l.first r,one nt ut l.last q,two nt ut l.two t',l.three,l.four⟩
variable {a : ℝ}
def Joint (t₀ Λ Δ δ a z T R₀ R₁ H₁ : ℝ) :=
    ∃ s b m M Y w v, 0 ≤ s ∧ 0 ≤ b ∧ 0 ≤ m ∧ 0 ≤ M ∧ 0 ≤ Y ∧ 0 ≤ w ∧ 0 ≤ v ∧
      ∀ f, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
        Pair t₀ Λ Δ δ z (z*a) (reach δ z) T (fee δ T R₀) (fee δ T R₁) (rate δ z T)
          R₀ R₁ H₁ (loss δ z R₀) (loss δ z R₁) s b m M Y w v j p o t x y i f
lemma Joint.table (g : Joint t₀ Λ Δ δ a z T R₀ R₁ H₁)
    (nt : 0 ≤ u) (ut : u ≤ 1) (eq : R = lerp u R₀ R₁) :
    ∃ s b m M Y w v, Table t₀ Λ (Δ-R) δ z (z*a) (reach δ z) T (fee δ T R) (rate δ z T)
      (5*z+u*H₁) (u*H₁) (loss δ z R) s b m M Y w v := by
  obtain ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,job⟩ := g
  refine ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,pass⟩ := job f nf uf
  have f₁ : fee δ T R = lerp u (fee δ T R₀) (fee δ T R₁) := by rw [eq]; unfold Bay.Haven.fee lerp; ring
  have l₁ : loss δ z R = lerp u (loss δ z R₀) (loss δ z R₁) := by rw [eq]; unfold loss lerp; ring
  rw [f₁,l₁,eq]
  exact ⟨j,p,o,t,x,y,i,pass.sound nt ut⟩
end Swell
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Swell.Heron
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def heron0On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))
  let a47 := (((FastWord.const 31).times a27).times a15).times a46
  let a49 := (a15.times (FastWord.const 100000)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a89 := FastWord.const 24999
  let a102 := (((((a47.times (FastWord.const 10)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).times (FastWord.const 10000)).minus (((a5.plus a9).times (((((((((a15.times (FastWord.const 1000000000000000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60).minus a47).bump b 15).minus (((((((a89.times a17).times (FastWord.const 100000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60))).bump b 15)
  let a103 := FastWord.const 1
  let a108 := (FastWord.const gW).times a3
  let a109 := a108.times a15
  let a112 := (FastWord.const gV).times a3
  let a118 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a126 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a131 := (((a118.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a126.bump b 15)
  let a154 := (a102.times (FastWord.const 40000000)).minus (((((a54.times (FastWord.const 2)).plus (a62.times a103)).times (((((((((a1.times a109).times a112).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a112.times a112).times a131)).times a59).plus ((((((((a108.times a108).times a15).times ((FastWord.const 5).times a15)).times (FastWord.const 20000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3))).bump b 1).bump b 60)
  let a170 := (FastWord.const gU).times a3
  let a177 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a180 := ((a177.times (FastWord.const 1000)).bump b 60).plus a34
  let a181 := a27.times a180
  let a185 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a181.bump b 3)
  let a210 := ((a154.minus (((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)).times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).bump b 60).plus ((((((a54.times a170).times (((((a1.times a185).times a59).times (FastWord.const 100)).bump b 60).minus ((a170.times ((((((a181.times a180).minus ((((a27.times a177).times (FastWord.const 100000000)).bump b 60).bump b 60)).times (FastWord.const 100)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 4000000000)).bump b 1).bump b 15).bump b 3)
  let a212 := (FastWord.const rX).times a3
  let a233 := (FastWord.const rY).times a3
  let a234 := a62.times a233
  let a250 := ((a54.times a212).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a52.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a212).bump b 240))).plus ((a234.times ((((((a52.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a103).times a233).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a259 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a290 := ((a17.times (((a250.times (FastWord.const 20)).bump b 3).plus ((((a1.times a54).times a212).plus a234).times ((((((a109.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a112.times ((a131.bump b 240).minus a259)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a118.minus a49).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a126).bump b 15)).bump b 240).minus a259)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a311 := (FastWord.const rP).times a3
  let a335 := (a25.times (((a210.bump b 240).bump b 240).plus (((((a290.bump b 60).plus ((((((((((a1.times a17).times a170).times a54).times a212).times a185).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60))).minus (((((((((((a17.times ((((a6.minus a311).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a89.times ((FastWord.const rO).times a3)))).times a25).plus ((a311.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 40000000000000000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240)
  FastWord.pass b 960 a335
def heron0 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron0On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
def heron0_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron0 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2))-↑(gM)*0.00001*(3.5*u 0)*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 1000000000000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 100000
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 100000
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 10000000000
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 100000000000000000000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 10
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := p15.scale 1000000000000000000000000
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 3
  have p88 := p87.sub p47 (by decide +kernel)
  have p89 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p90 := p89.mul p17
  have p91 := p88.lift 1
  have p92 := p90.scale 100000000000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := p81.mul p98
  have p100 := p80.scale 10000
  have p101 := p99.lift 1
  have p102 := p100.sub p101 (by decide +kernel)
  have p103 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p104 := p62.mul p103
  have p105 := p54.scale 2
  have p106 := p105.add p104 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p108 := p107.mul p3
  have p109 := p108.mul p15
  have p110 := p1.mul p109
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p112 := p111.mul p3
  have p113 := p110.mul p112
  have p114 := p112.mul p112
  have p115 := p0.scale 10000000000
  have p116 := p115.lift 1
  have p117 := p116.lift 2
  have p118 := p117.sub p17 (by decide +kernel)
  have p119 := p27.mul p15
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p121 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p122 := p121.mul p15
  have p123 := p120.scale 80000
  have p124 := p123.lift 2
  have p125 := p124.add p122 (by decide +kernel)
  have p126 := p119.mul p125
  have p127 := p118.scale 2000000
  have p128 := p127.lift 0
  have p129 := p128.lift 2
  have p130 := p126.lift 1
  have p131 := p129.add p130 (by decide +kernel)
  have p132 := p114.mul p131
  have p133 := p113.scale 200000000000
  have p134 := p133.lift 0
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.add p132 (by decide +kernel)
  have p138 := p137.mul p59
  have p139 := p108.mul p108
  have p140 := p139.mul p15
  have p141 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p142 := p141.mul p15
  have p143 := p140.mul p142
  have p144 := p143.scale 20000000000000000
  have p145 := p144.lift 0
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p138.add p148 (by decide +kernel)
  have p150 := p106.mul p149
  have p151 := p102.scale 40000000
  have p152 := p150.lift 0
  have p153 := p152.lift 3
  have p154 := p151.sub p153 (by decide +kernel)
  have p155 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p156 := p155.mul p3
  have p157 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p158 := p157.mul p27
  have p159 := p156.mul p158
  have p160 := p159.mul p34
  have p161 := p160.scale 200000000000000000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p154.sub p167 (by decide +kernel)
  have p169 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p170 := p169.mul p3
  have p171 := p54.mul p170
  have p172 := p15.lift 0
  have p173 := p27.lift 2
  have p174 := p172.add p173 (by decide +kernel)
  have p175 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p176 := p30.scale 100
  have p177 := p176.add p175 (by decide +kernel)
  have p178 := p177.scale 1000
  have p179 := p178.lift 3
  have p180 := p179.add p34 (by decide +kernel)
  have p181 := p27.mul p180
  have p182 := p174.scale 100000
  have p183 := p182.lift 3
  have p184 := p181.lift 2
  have p185 := p183.sub p184 (by decide +kernel)
  have p186 := p1.mul p185
  have p187 := p186.mul p59
  have p188 := p181.mul p180
  have p189 := p27.mul p177
  have p190 := p189.scale 100000000
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p188.sub p192 (by decide +kernel)
  have p194 := p193.scale 100
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p46.lift 3
  have p198 := p196.sub p197 (by decide +kernel)
  have p199 := p170.mul p198
  have p200 := p187.scale 100
  have p201 := p200.lift 3
  have p202 := p199.lift 1
  have p203 := p201.sub p202 (by decide +kernel)
  have p204 := p171.mul p203
  have p205 := p168.lift 3
  have p206 := p204.scale 4000000000
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p205.add p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p212 := p211.mul p3
  have p213 := p54.mul p212
  have p214 := p52.mul p59
  have p215 := p214.lift 4
  have p216 := p11.scale 10000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p215.sub p219 (by decide +kernel)
  have p221 := p1.mul p220
  have p222 := p27.mul p17
  have p223 := p52.scale 10000000000
  have p224 := p223.lift 1
  have p225 := p224.lift 2
  have p226 := p225.add p222 (by decide +kernel)
  have p227 := p226.mul p212
  have p228 := p221.scale 100000
  have p229 := p227.lift 4
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p213.mul p230
  have p232 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p233 := p232.mul p3
  have p234 := p62.mul p233
  have p235 := p17.mul p103
  have p236 := p235.mul p233
  have p237 := p52.scale 20000000000
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p236.lift 0
  have p241 := p239.sub p240 (by decide +kernel)
  have p242 := p241.lift 4
  have p243 := p11.scale 20000000000
  have p244 := p243.lift 0
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p242.sub p246 (by decide +kernel)
  have p248 := p234.mul p247
  have p249 := p248.scale 50000
  have p250 := p231.add p249 (by decide +kernel)
  have p251 := p1.mul p54
  have p252 := p251.mul p212
  have p253 := p252.add p234 (by decide +kernel)
  have p254 := p131.lift 4
  have p255 := p11.scale 200000000000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p254.sub p259 (by decide +kernel)
  have p261 := p112.mul p260
  have p262 := p109.scale 200000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 1
  have p265 := p264.lift 2
  have p266 := p265.lift 4
  have p267 := p266.add p261 (by decide +kernel)
  have p268 := p253.mul p267
  have p269 := p250.scale 20
  have p270 := p269.lift 2
  have p271 := p270.add p268 (by decide +kernel)
  have p272 := p17.mul p271
  have p273 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p274 := p273.mul p3
  have p275 := p274.mul p11
  have p276 := p118.sub p49 (by decide +kernel)
  have p277 := p1.mul p126
  have p278 := p276.scale 2000000
  have p279 := p278.lift 0
  have p280 := p279.lift 2
  have p281 := p277.lift 1
  have p282 := p280.add p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p283.sub p259 (by decide +kernel)
  have p285 := p275.mul p284
  have p286 := p272.lift 4
  have p287 := p285.scale 1000000000000000
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p286.add p289 (by decide +kernel)
  have p291 := p1.mul p17
  have p292 := p291.mul p170
  have p293 := p292.mul p54
  have p294 := p293.mul p212
  have p295 := p294.mul p185
  have p296 := p290.lift 3
  have p297 := p295.scale 2000000
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 4
  have p301 := p300.lift 4
  have p302 := p296.add p301 (by decide +kernel)
  have p303 := p210.lift 4
  have p304 := p303.lift 4
  have p305 := p302.scale 2
  have p306 := p305.lift 0
  have p307 := p306.lift 3
  have p308 := p304.add p307 (by decide +kernel)
  have p309 := p25.mul p308
  have p310 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p311 := p310.mul p3
  have p312 := p6.sub p311 (by decide +kernel)
  have p313 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p315 := p314.mul p3
  have p316 := p89.mul p315
  have p317 := p313.scale 100000
  have p318 := p317.add p316 (by decide +kernel)
  have p319 := p312.mul p318
  have p320 := p319.mul p25
  have p321 := p311.mul p21
  have p322 := p321.scale 10000000000
  have p323 := p320.add p322 (by decide +kernel)
  have p324 := p17.mul p323
  have p325 := p324.scale 40000000000000000
  have p326 := p325.lift 0
  have p327 := p326.lift 0
  have p328 := p327.lift 1
  have p329 := p328.lift 2
  have p330 := p329.lift 2
  have p331 := p330.lift 3
  have p332 := p331.lift 3
  have p333 := p332.lift 4
  have p334 := p333.lift 4
  have p335 := p309.sub p334 (by decide +kernel)
  refine p335.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def heron1On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))
  let a47 := (((FastWord.const 31).times a27).times a15).times a46
  let a49 := (a15.times (FastWord.const 100000)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a89 := FastWord.const 24999
  let a102 := (((((a47.times (FastWord.const 10)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).times (FastWord.const 10000)).minus (((a5.plus a9).times (((((((((a15.times (FastWord.const 1000000000000000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60).minus a47).bump b 15).minus (((((((a89.times a17).times (FastWord.const 100000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60))).bump b 15)
  let a103 := FastWord.const 1
  let a108 := (FastWord.const gW).times a3
  let a109 := a108.times a15
  let a112 := (FastWord.const gV).times a3
  let a118 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a126 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a131 := (((a118.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a126.bump b 15)
  let a154 := (a102.times (FastWord.const 40000000)).minus (((((a54.times (FastWord.const 2)).plus (a62.times a103)).times (((((((((a1.times a109).times a112).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a112.times a112).times a131)).times a59).plus ((((((((a108.times a108).times a15).times ((FastWord.const 5).times a15)).times (FastWord.const 20000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3))).bump b 1).bump b 60)
  let a159 := ((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)
  let a170 := (FastWord.const gU).times a3
  let a177 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a180 := ((a177.times (FastWord.const 1000)).bump b 60).plus a34
  let a181 := a27.times a180
  let a185 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a181.bump b 3)
  let a210 := ((a154.minus ((((((((a159.times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).bump b 60).plus ((((((a54.times a170).times (((((a1.times a185).times a59).times (FastWord.const 100)).bump b 60).minus ((a170.times ((((((a181.times a180).minus ((((a27.times a177).times (FastWord.const 100000000)).bump b 60).bump b 60)).times (FastWord.const 100)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 4000000000)).bump b 1).bump b 15).bump b 3)
  let a212 := (FastWord.const rX).times a3
  let a233 := (FastWord.const rY).times a3
  let a234 := a62.times a233
  let a250 := ((a54.times a212).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a52.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a212).bump b 240))).plus ((a234.times ((((((a52.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a103).times a233).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a251 := a1.times a54
  let a259 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a290 := ((a17.times (((a250.times (FastWord.const 20)).bump b 3).plus (((a251.times a212).plus a234).times ((((((a109.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a112.times ((a131.bump b 240).minus a259)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a118.minus a49).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a126).bump b 15)).bump b 240).minus a259)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a291 := a1.times a17
  let a320 := a27.times (((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a34).times (FastWord.const 10000000000000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46))
  let a366 := ((((a10.times a320).plus (((((a159.times (FastWord.const 500000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60)).bump b 15).minus (((((a54.times a27).times (((((a1.times a59).bump b 60).plus (((a34.times (FastWord.const 100000)).bump b 15).bump b 3)).times (FastWord.const 100000)).plus ((a291.times a212).bump b 60))).times (FastWord.const 1000)).bump b 1).bump b 3)).minus ((((a62.times ((((((a59.bump b 1).minus (((a52.times (FastWord.const 100000)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a103).times (FastWord.const 50000)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 100000)).plus (((a17.times a233).bump b 1).bump b 60))).times (FastWord.const 100000000)).bump b 1).bump b 3)
  let a381 := (((a210.bump b 240).bump b 240).plus (((((a290.bump b 60).plus (((((((((a291.times a170).times a54).times a212).times a185).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)).plus (((((((a366.minus (((((((a251.times a170).times a181).times (FastWord.const 100000000)).bump b 1).bump b 15).bump b 3).bump b 3)).times a34).times (FastWord.const 400000000)).bump b 15).bump b 3).bump b 240).bump b 240)
  let a384 := (FastWord.const rP).times a3
  let a411 := ((((((((a17.times ((((a6.minus a384).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a89.times ((FastWord.const rO).times a3)))).times a25).plus ((a384.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 1000)).bump b 1).bump b 1).bump b 3).bump b 60).bump b 60).plus ((((((a384.times a10).times a17).times a320).times a34).bump b 15).bump b 240)).times (FastWord.const 40000000000000)
  FastWord.pass b 960 ((a25.times a381).minus ((((a411.bump b 15).bump b 3).bump b 240).bump b 240))
def heron1 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron1On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
def heron1_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron1 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2))-↑(gM)*0.00001*(3.5*u 0)*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))+↑(gM)*0.00001*(3.5*u 0)-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 1000000000000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 100000
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 100000
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 10000000000
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 100000000000000000000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 10
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := p15.scale 1000000000000000000000000
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 3
  have p88 := p87.sub p47 (by decide +kernel)
  have p89 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p90 := p89.mul p17
  have p91 := p88.lift 1
  have p92 := p90.scale 100000000000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := p81.mul p98
  have p100 := p80.scale 10000
  have p101 := p99.lift 1
  have p102 := p100.sub p101 (by decide +kernel)
  have p103 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p104 := p62.mul p103
  have p105 := p54.scale 2
  have p106 := p105.add p104 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p108 := p107.mul p3
  have p109 := p108.mul p15
  have p110 := p1.mul p109
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p112 := p111.mul p3
  have p113 := p110.mul p112
  have p114 := p112.mul p112
  have p115 := p0.scale 10000000000
  have p116 := p115.lift 1
  have p117 := p116.lift 2
  have p118 := p117.sub p17 (by decide +kernel)
  have p119 := p27.mul p15
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p121 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p122 := p121.mul p15
  have p123 := p120.scale 80000
  have p124 := p123.lift 2
  have p125 := p124.add p122 (by decide +kernel)
  have p126 := p119.mul p125
  have p127 := p118.scale 2000000
  have p128 := p127.lift 0
  have p129 := p128.lift 2
  have p130 := p126.lift 1
  have p131 := p129.add p130 (by decide +kernel)
  have p132 := p114.mul p131
  have p133 := p113.scale 200000000000
  have p134 := p133.lift 0
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.add p132 (by decide +kernel)
  have p138 := p137.mul p59
  have p139 := p108.mul p108
  have p140 := p139.mul p15
  have p141 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p142 := p141.mul p15
  have p143 := p140.mul p142
  have p144 := p143.scale 20000000000000000
  have p145 := p144.lift 0
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p138.add p148 (by decide +kernel)
  have p150 := p106.mul p149
  have p151 := p102.scale 40000000
  have p152 := p150.lift 0
  have p153 := p152.lift 3
  have p154 := p151.sub p153 (by decide +kernel)
  have p155 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p156 := p155.mul p3
  have p157 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p158 := p157.mul p27
  have p159 := p156.mul p158
  have p160 := p159.mul p34
  have p161 := p160.scale 200000000000000000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p154.sub p167 (by decide +kernel)
  have p169 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p170 := p169.mul p3
  have p171 := p54.mul p170
  have p172 := p15.lift 0
  have p173 := p27.lift 2
  have p174 := p172.add p173 (by decide +kernel)
  have p175 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p176 := p30.scale 100
  have p177 := p176.add p175 (by decide +kernel)
  have p178 := p177.scale 1000
  have p179 := p178.lift 3
  have p180 := p179.add p34 (by decide +kernel)
  have p181 := p27.mul p180
  have p182 := p174.scale 100000
  have p183 := p182.lift 3
  have p184 := p181.lift 2
  have p185 := p183.sub p184 (by decide +kernel)
  have p186 := p1.mul p185
  have p187 := p186.mul p59
  have p188 := p181.mul p180
  have p189 := p27.mul p177
  have p190 := p189.scale 100000000
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p188.sub p192 (by decide +kernel)
  have p194 := p193.scale 100
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p46.lift 3
  have p198 := p196.sub p197 (by decide +kernel)
  have p199 := p170.mul p198
  have p200 := p187.scale 100
  have p201 := p200.lift 3
  have p202 := p199.lift 1
  have p203 := p201.sub p202 (by decide +kernel)
  have p204 := p171.mul p203
  have p205 := p168.lift 3
  have p206 := p204.scale 4000000000
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p205.add p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p212 := p211.mul p3
  have p213 := p54.mul p212
  have p214 := p52.mul p59
  have p215 := p214.lift 4
  have p216 := p11.scale 10000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p215.sub p219 (by decide +kernel)
  have p221 := p1.mul p220
  have p222 := p27.mul p17
  have p223 := p52.scale 10000000000
  have p224 := p223.lift 1
  have p225 := p224.lift 2
  have p226 := p225.add p222 (by decide +kernel)
  have p227 := p226.mul p212
  have p228 := p221.scale 100000
  have p229 := p227.lift 4
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p213.mul p230
  have p232 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p233 := p232.mul p3
  have p234 := p62.mul p233
  have p235 := p17.mul p103
  have p236 := p235.mul p233
  have p237 := p52.scale 20000000000
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p236.lift 0
  have p241 := p239.sub p240 (by decide +kernel)
  have p242 := p241.lift 4
  have p243 := p11.scale 20000000000
  have p244 := p243.lift 0
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p242.sub p246 (by decide +kernel)
  have p248 := p234.mul p247
  have p249 := p248.scale 50000
  have p250 := p231.add p249 (by decide +kernel)
  have p251 := p1.mul p54
  have p252 := p251.mul p212
  have p253 := p252.add p234 (by decide +kernel)
  have p254 := p131.lift 4
  have p255 := p11.scale 200000000000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p254.sub p259 (by decide +kernel)
  have p261 := p112.mul p260
  have p262 := p109.scale 200000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 1
  have p265 := p264.lift 2
  have p266 := p265.lift 4
  have p267 := p266.add p261 (by decide +kernel)
  have p268 := p253.mul p267
  have p269 := p250.scale 20
  have p270 := p269.lift 2
  have p271 := p270.add p268 (by decide +kernel)
  have p272 := p17.mul p271
  have p273 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p274 := p273.mul p3
  have p275 := p274.mul p11
  have p276 := p118.sub p49 (by decide +kernel)
  have p277 := p1.mul p126
  have p278 := p276.scale 2000000
  have p279 := p278.lift 0
  have p280 := p279.lift 2
  have p281 := p277.lift 1
  have p282 := p280.add p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p283.sub p259 (by decide +kernel)
  have p285 := p275.mul p284
  have p286 := p272.lift 4
  have p287 := p285.scale 1000000000000000
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p286.add p289 (by decide +kernel)
  have p291 := p1.mul p17
  have p292 := p291.mul p170
  have p293 := p292.mul p54
  have p294 := p293.mul p212
  have p295 := p294.mul p185
  have p296 := p290.lift 3
  have p297 := p295.scale 2000000
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 4
  have p301 := p300.lift 4
  have p302 := p296.add p301 (by decide +kernel)
  have p303 := p210.lift 4
  have p304 := p303.lift 4
  have p305 := p302.scale 2
  have p306 := p305.lift 0
  have p307 := p306.lift 3
  have p308 := p304.add p307 (by decide +kernel)
  have p309 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p310 := p309.scale 5000
  have p311 := p310.lift 3
  have p312 := p311.add p34 (by decide +kernel)
  have p313 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p314 := p313.mul p46
  have p315 := p312.scale 10000000000000
  have p316 := p315.lift 0
  have p317 := p316.lift 2
  have p318 := p317.lift 2
  have p319 := p318.add p314 (by decide +kernel)
  have p320 := p27.mul p319
  have p321 := p10.mul p320
  have p322 := p159.scale 500000000000000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 3
  have p327 := p321.add p326 (by decide +kernel)
  have p328 := p54.mul p27
  have p329 := p1.mul p59
  have p330 := p329.lift 3
  have p331 := p34.scale 100000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p291.mul p212
  have p336 := p334.scale 100000
  have p337 := p335.lift 3
  have p338 := p336.add p337 (by decide +kernel)
  have p339 := p328.mul p338
  have p340 := p327.lift 1
  have p341 := p339.scale 1000
  have p342 := p341.lift 0
  have p343 := p342.lift 2
  have p344 := p340.sub p343 (by decide +kernel)
  have p345 := p59.lift 0
  have p346 := p52.scale 100000
  have p347 := p346.lift 1
  have p348 := p347.lift 2
  have p349 := p345.sub p348 (by decide +kernel)
  have p350 := p34.mul p103
  have p351 := p349.lift 3
  have p352 := p350.scale 50000
  have p353 := p352.lift 0
  have p354 := p353.lift 1
  have p355 := p354.lift 2
  have p356 := p351.add p355 (by decide +kernel)
  have p357 := p17.mul p233
  have p358 := p356.scale 100000
  have p359 := p357.lift 0
  have p360 := p359.lift 3
  have p361 := p358.add p360 (by decide +kernel)
  have p362 := p62.mul p361
  have p363 := p362.scale 100000000
  have p364 := p363.lift 0
  have p365 := p364.lift 2
  have p366 := p344.sub p365 (by decide +kernel)
  have p367 := p251.mul p170
  have p368 := p367.mul p181
  have p369 := p368.scale 100000000
  have p370 := p369.lift 0
  have p371 := p370.lift 1
  have p372 := p371.lift 2
  have p373 := p372.lift 2
  have p374 := p366.sub p373 (by decide +kernel)
  have p375 := p374.mul p34
  have p376 := p375.scale 400000000
  have p377 := p376.lift 1
  have p378 := p377.lift 2
  have p379 := p378.lift 4
  have p380 := p379.lift 4
  have p381 := p308.add p380 (by decide +kernel)
  have p382 := p25.mul p381
  have p383 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p384 := p383.mul p3
  have p385 := p6.sub p384 (by decide +kernel)
  have p386 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p387 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p388 := p387.mul p3
  have p389 := p89.mul p388
  have p390 := p386.scale 100000
  have p391 := p390.add p389 (by decide +kernel)
  have p392 := p385.mul p391
  have p393 := p392.mul p25
  have p394 := p384.mul p21
  have p395 := p394.scale 10000000000
  have p396 := p393.add p395 (by decide +kernel)
  have p397 := p17.mul p396
  have p398 := p384.mul p10
  have p399 := p398.mul p17
  have p400 := p399.mul p320
  have p401 := p400.mul p34
  have p402 := p397.scale 1000
  have p403 := p402.lift 0
  have p404 := p403.lift 0
  have p405 := p404.lift 2
  have p406 := p405.lift 3
  have p407 := p406.lift 3
  have p408 := p401.lift 1
  have p409 := p408.lift 4
  have p410 := p407.add p409 (by decide +kernel)
  have p411 := p410.scale 40000000000000
  have p412 := p411.lift 1
  have p413 := p412.lift 2
  have p414 := p413.lift 4
  have p415 := p414.lift 4
  have p416 := p382.sub p415 (by decide +kernel)
  refine p416.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def heron2On (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a33 := FastWord.aff b 60 A3.1 A3.2
  let a38 := FastWord.const capB
  let a60 := a29.times (((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a33).times (FastWord.const 10000000000000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times (a15.times (((((a38.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a29.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a33).bump b 3)))))))
  let a69 := (FastWord.const gS).times a3
  let a71 := (FastWord.const rX).times a3
  let a93 := FastWord.const 1
  let a104 := ((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a29)).times (FastWord.const 500000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60).plus (a4.times a60)).minus ((((((a69.times a71).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a33.bump b 3))).times (FastWord.const 100000000)).bump b 1).bump b 3)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a33.times a93).bump b 1).bump b 3))).times (FastWord.const 5000000000000)).bump b 1).bump b 3)
  let a125 := (FastWord.const rP).times a3
  let a139 := ((a25.times (a104.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a69).times a71).times (a29.times (((((a38.times (FastWord.const 100)).plus (FastWord.const 9)).times (FastWord.const 1000)).bump b 60).plus a33))).times (FastWord.const 1000)).bump b 1).bump b 3).bump b 3))).times (FastWord.const 200000)).plus (((((a6.minus a125).times ((a93.times (FastWord.const 100000)).plus (a93.times ((FastWord.const rO).times a3)))).times a25).plus ((a125.times a21).times (FastWord.const 200000))).times a60)
  FastWord.pass b 960 a139
def heron2 (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  heron2On gY rJ rT gM capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
def heron2_ok (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) : Proves 5 100000 (heron2 gY rJ rT gM capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gM)*0.00001*(3.5*u 0)+↑(gY)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p29 := hr 0
  have p30 := p28.mul p29
  have p31 := p27.mul p30
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p33 := hr 3
  have p34 := p32.scale 5000
  have p35 := p34.lift 3
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p38 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p40 := p39.mul p15
  have p41 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p42 := p41.mul p33
  have p43 := p40.scale 100
  have p44 := p43.lift 3
  have p45 := p42.lift 2
  have p46 := p44.add p45 (by decide +kernel)
  have p47 := p29.mul p46
  have p48 := p38.scale 1000000000000
  have p49 := p48.lift 0
  have p50 := p49.lift 2
  have p51 := p50.lift 3
  have p52 := p51.add p47 (by decide +kernel)
  have p53 := p15.mul p52
  have p54 := p37.mul p53
  have p55 := p36.scale 10000000000000
  have p56 := p55.lift 0
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.add p54 (by decide +kernel)
  have p60 := p29.mul p59
  have p61 := p4.mul p60
  have p62 := p31.scale 500000000000000000
  have p63 := p62.lift 0
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p66.add p61 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p71 := p70.mul p3
  have p72 := p69.mul p71
  have p73 := p72.mul p29
  have p74 := p6.lift 2
  have p75 := p74.add p15 (by decide +kernel)
  have p76 := p1.mul p75
  have p77 := p76.lift 3
  have p78 := p33.lift 2
  have p79 := p77.add p78 (by decide +kernel)
  have p80 := p73.mul p79
  have p81 := p80.scale 100000000
  have p82 := p81.lift 0
  have p83 := p82.lift 2
  have p84 := p67.sub p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p86 := p85.mul p3
  have p87 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p88 := p87.mul p3
  have p89 := p86.mul p88
  have p90 := p15.lift 0
  have p91 := p29.lift 2
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p94 := p33.mul p93
  have p95 := p92.scale 2
  have p96 := p95.lift 3
  have p97 := p94.lift 0
  have p98 := p97.lift 2
  have p99 := p96.add p98 (by decide +kernel)
  have p100 := p89.mul p99
  have p101 := p100.scale 5000000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 2
  have p104 := p84.sub p103 (by decide +kernel)
  have p105 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p106 := p105.mul p3
  have p107 := p1.mul p106
  have p108 := p107.mul p69
  have p109 := p108.mul p71
  have p110 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p111 := p38.scale 100
  have p112 := p111.add p110 (by decide +kernel)
  have p113 := p112.scale 1000
  have p114 := p113.lift 3
  have p115 := p114.add p33 (by decide +kernel)
  have p116 := p29.mul p115
  have p117 := p109.mul p116
  have p118 := p117.scale 1000
  have p119 := p118.lift 0
  have p120 := p119.lift 2
  have p121 := p120.lift 2
  have p122 := p104.sub p121 (by decide +kernel)
  have p123 := p25.mul p122
  have p124 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p125 := p124.mul p3
  have p126 := p6.sub p125 (by decide +kernel)
  have p127 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p128 := p127.mul p3
  have p129 := p93.mul p128
  have p130 := p93.scale 100000
  have p131 := p130.add p129 (by decide +kernel)
  have p132 := p126.mul p131
  have p133 := p132.mul p25
  have p134 := p125.mul p21
  have p135 := p134.scale 200000
  have p136 := p133.add p135 (by decide +kernel)
  have p137 := p136.mul p60
  have p138 := p123.scale 200000
  have p139 := p138.add p137 (by decide +kernel)
  refine p139.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def heron3On (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := (FastWord.const gS).times a3
  let a31 := (FastWord.const gB).times a3
  let a32 := FastWord.const 1
  let a37 := (FastWord.const gW).times a3
  let a49 := (FastWord.const rX).times a3
  let a71 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 2000000000)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 250000)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a93 := (((((((((((FastWord.const gH).times a3).times (FastWord.const 2000000000000000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (a31.times a32)).times a37).times a37).times a15)).plus (((((a1.times ((FastWord.const gU).times a3)).times a29).times a49).times (FastWord.const 200000)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a71.times a4).times (FastWord.const 2))).minus (((((((((a1.times a29).times a49).plus (a31.times ((FastWord.const rY).times a3))).times ((FastWord.const gV).times a3)).times (FastWord.const 1000000)).bump b 1).bump b 3).bump b 3).bump b 60)
  let a109 := (FastWord.const rP).times a3
  let a125 := ((a25.times (((a17.times a93).bump b 240).minus ((((((((((FastWord.const rI).times a3).times a11).times (FastWord.const 1000000000000000000000)).bump b 1).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60))).times (FastWord.const 100000)).plus (((((((a6.minus a109).times ((a32.times (FastWord.const 100000)).plus (a32.times ((FastWord.const rO).times a3)))).times a25).plus ((a109.times a21).times (FastWord.const 200000))).times a71).times a17).bump b 240)
  FastWord.pass b 960 a125
def heron3 (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron3On gY rJ rT gH gS gB gW gU rX rY gV rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
def heron3_ok (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) : Proves 5 100000 (heron3 gY rJ rT gH gS gB gW gU rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p49 := p48.mul p3
  have p50 := p47.mul p49
  have p51 := p50.scale 200000
  have p52 := p51.lift 2
  have p53 := p43.add p52 (by decide +kernel)
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p55 := hr 0
  have p56 := p54.mul p55
  have p57 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p58 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p59 := hr 3
  have p60 := p58.mul p59
  have p61 := p57.scale 250000
  have p62 := p61.lift 3
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := p63.mul p15
  have p65 := p64.mul p15
  have p66 := p56.scale 2000000000
  have p67 := p66.lift 2
  have p68 := p67.lift 2
  have p69 := p68.lift 3
  have p70 := p65.lift 0
  have p71 := p69.add p70 (by decide +kernel)
  have p72 := p71.mul p4
  have p73 := p53.scale 5
  have p74 := p73.lift 0
  have p75 := p74.lift 2
  have p76 := p75.lift 3
  have p77 := p72.scale 2
  have p78 := p76.add p77 (by decide +kernel)
  have p79 := p1.mul p29
  have p80 := p79.mul p49
  have p81 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p82 := p81.mul p3
  have p83 := p31.mul p82
  have p84 := p80.add p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p86 := p85.mul p3
  have p87 := p84.mul p86
  have p88 := p87.scale 1000000
  have p89 := p88.lift 0
  have p90 := p89.lift 2
  have p91 := p90.lift 2
  have p92 := p91.lift 3
  have p93 := p78.sub p92 (by decide +kernel)
  have p94 := p17.mul p93
  have p95 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p96 := p95.mul p3
  have p97 := p96.mul p11
  have p98 := p94.lift 4
  have p99 := p97.scale 1000000000000000000000
  have p100 := p99.lift 0
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.lift 2
  have p105 := p104.lift 3
  have p106 := p98.sub p105 (by decide +kernel)
  have p107 := p25.mul p106
  have p108 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p109 := p108.mul p3
  have p110 := p6.sub p109 (by decide +kernel)
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p112 := p111.mul p3
  have p113 := p32.mul p112
  have p114 := p32.scale 100000
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := p110.mul p115
  have p117 := p116.mul p25
  have p118 := p109.mul p21
  have p119 := p118.scale 200000
  have p120 := p117.add p119 (by decide +kernel)
  have p121 := p120.mul p71
  have p122 := p121.mul p17
  have p123 := p107.scale 100000
  have p124 := p122.lift 4
  have p125 := p123.add p124 (by decide +kernel)
  refine p125.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def heron4On (gY rJ rT gH gS gB gW gU rI rP : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a10 := (a6.plus (a1.times ((FastWord.const gY).times a3))).plus ((FastWord.const rJ).times a3)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a29 := (FastWord.const gS).times a3
  let a37 := (FastWord.const gW).times a3
  let a68 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 2000000000)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 250000)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a75 := ((((((((((FastWord.const gH).times a3).times (FastWord.const 2000000000000000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (((FastWord.const gB).times a3).times (FastWord.const 1))).times a37).times a37).times a15)).plus ((((a1.times ((FastWord.const gU).times a3)).times a29).times (FastWord.const 20000000000)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a68.times a10).times (FastWord.const 2))
  let a92 := ((((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus ((((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11))).times (a75.minus (((((((FastWord.const rI).times a3).times (FastWord.const 10000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60))).minus (((((((FastWord.const rP).times a3).times a10).times a17).times a68).times (FastWord.const 200000)).bump b 240)
  FastWord.pass b 960 a92
def heron4 (gY rJ rT gH gS gB gW gU rI rP : ℕ) (B : Block 5) : Bool :=
  heron4On gY rJ rT gH gS gB gW gU rI rP (B 0) (B 1) (B 2) (B 3) (B 4)
def heron4_ok (gY rJ rT gH gS gB gW gU rI rP : ℕ) : Proves 5 100000 (heron4 gY rJ rT gH gS gB gW gU rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := p47.scale 20000000000
  have p49 := p48.lift 2
  have p50 := p43.add p49 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p52 := hr 0
  have p53 := p51.mul p52
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p55 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p56 := hr 3
  have p57 := p55.mul p56
  have p58 := p54.scale 250000
  have p59 := p58.lift 3
  have p60 := p59.sub p57 (by decide +kernel)
  have p61 := p60.mul p15
  have p62 := p61.mul p15
  have p63 := p53.scale 2000000000
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.lift 0
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p68.mul p10
  have p70 := p50.scale 5
  have p71 := p70.lift 0
  have p72 := p71.lift 2
  have p73 := p72.lift 3
  have p74 := p69.scale 2
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000000000
  have p79 := p78.lift 0
  have p80 := p79.lift 2
  have p81 := p80.lift 2
  have p82 := p81.lift 3
  have p83 := p75.sub p82 (by decide +kernel)
  have p84 := p25.mul p83
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p86 := p85.mul p3
  have p87 := p86.mul p10
  have p88 := p87.mul p17
  have p89 := p88.mul p68
  have p90 := p89.scale 200000
  have p91 := p90.lift 4
  have p92 := p84.sub p91 (by decide +kernel)
  refine p92.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def heron5On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 100000)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 100000000)).bump b 60).bump b 60)))
  let a62 := (((FastWord.const 31).times a27).times a15).times a61
  let a64 := (a15.times (FastWord.const 100000)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a104 := FastWord.const 24999
  let a117 := ((((((a62.times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).times (FastWord.const 100)).minus ((((a5.plus a9).times ((((((((a15.times (FastWord.const 10000000000000000000000)).bump b 1).bump b 1).bump b 60).bump b 60).minus a62).bump b 15).minus ((((((a104.times a17).times (FastWord.const 1000000000000)).bump b 1).bump b 1).bump b 60).bump b 60))).bump b 15).bump b 3)
  let a118 := FastWord.const 1
  let a123 := (FastWord.const gW).times a3
  let a124 := a123.times a15
  let a127 := (FastWord.const gV).times a3
  let a133 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a141 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a146 := (((a133.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a141.bump b 15)
  let a177 := (((a61.times (FastWord.const 100)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))).bump b 60)
  let a191 := ((a69.times (FastWord.const 2)).plus (a77.times a118)).times (((((((((((a1.times a124).times a127).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a127.times a127).times a146)).times a74).bump b 60).bump b 60).plus ((((((a123.times a123).times a15).times ((((((((FastWord.const 5).times a15).times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).bump b 60).plus a177)).times (FastWord.const 20000)).bump b 15).bump b 15))
  let a219 := ((((a117.times (FastWord.const 4000000000)).bump b 3).minus (a191.bump b 1)).minus ((((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)).times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60)).minus ((((((((FastWord.const gH).times a3).times a177).times (FastWord.const 40000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3)
  let a221 := (FastWord.const gU).times a3
  let a228 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a229 := a27.times a228
  let a233 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a229.bump b 3)
  let a256 := (FastWord.const rX).times a3
  let a277 := (FastWord.const rY).times a3
  let a278 := a77.times a277
  let a294 := ((a69.times a256).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a67.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a256).bump b 240))).plus ((a278.times ((((((a67.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a118).times a277).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a303 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a334 := ((a17.times (((a294.times (FastWord.const 20)).bump b 3).plus ((((a1.times a69).times a256).plus a278).times ((((((a124.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a127.times ((a146.bump b 240).minus a303)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a133.minus a64).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a141).bump b 15)).bump b 240).minus a303)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a352 := (((a219.plus ((((((a69.times a221).times ((((a1.times a233).times a74).bump b 60).minus ((((a221.times (((a229.times a228).minus ((((a27.times a52).times (FastWord.const 100000000)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 400000000000)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a334.bump b 60).plus ((((((((((a1.times a17).times a221).times a69).times a256).times a233).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a355 := (FastWord.const rP).times a3
  FastWord.pass b 960 ((a25.times a352).minus (((((((((((a17.times ((((a6.minus a355).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a104.times ((FastWord.const rO).times a3)))).times a25).plus ((a355.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 40000000000000000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240))
def heron5 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron5On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
def heron5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2+(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gM)*0.00001*(3.5*u 0)*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 100000
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 100000000
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 100000000
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 100000
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 100000
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 100000000000000000000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := p15.scale 10000000000000000000000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 3
  have p102 := p101.lift 3
  have p103 := p102.sub p62 (by decide +kernel)
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p105 := p104.mul p17
  have p106 := p103.lift 1
  have p107 := p105.scale 1000000000000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p110.lift 3
  have p112 := p106.sub p111 (by decide +kernel)
  have p113 := p97.mul p112
  have p114 := p96.scale 100
  have p115 := p113.lift 1
  have p116 := p115.lift 2
  have p117 := p114.sub p116 (by decide +kernel)
  have p118 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p119 := p77.mul p118
  have p120 := p69.scale 2
  have p121 := p120.add p119 (by decide +kernel)
  have p122 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p123 := p122.mul p3
  have p124 := p123.mul p15
  have p125 := p1.mul p124
  have p126 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p127 := p126.mul p3
  have p128 := p125.mul p127
  have p129 := p127.mul p127
  have p130 := p0.scale 10000000000
  have p131 := p130.lift 1
  have p132 := p131.lift 2
  have p133 := p132.sub p17 (by decide +kernel)
  have p134 := p27.mul p15
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p136 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p137 := p136.mul p15
  have p138 := p135.scale 80000
  have p139 := p138.lift 2
  have p140 := p139.add p137 (by decide +kernel)
  have p141 := p134.mul p140
  have p142 := p133.scale 2000000
  have p143 := p142.lift 0
  have p144 := p143.lift 2
  have p145 := p141.lift 1
  have p146 := p144.add p145 (by decide +kernel)
  have p147 := p129.mul p146
  have p148 := p128.scale 200000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p74
  have p154 := p123.mul p123
  have p155 := p154.mul p15
  have p156 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p157 := p156.mul p15
  have p158 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p159 := p158.mul p15
  have p160 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p161 := p160.mul p34
  have p162 := p159.scale 100
  have p163 := p162.lift 3
  have p164 := p161.lift 2
  have p165 := p163.add p164 (by decide +kernel)
  have p166 := p27.mul p165
  have p167 := p42.scale 1000000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 2
  have p170 := p169.lift 3
  have p171 := p170.add p166 (by decide +kernel)
  have p172 := p15.mul p171
  have p173 := p61.scale 100
  have p174 := p173.lift 2
  have p175 := p174.lift 2
  have p176 := p172.lift 3
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p157.scale 1000000000000
  have p179 := p178.lift 0
  have p180 := p179.lift 2
  have p181 := p180.lift 3
  have p182 := p181.lift 3
  have p183 := p182.add p177 (by decide +kernel)
  have p184 := p155.mul p183
  have p185 := p153.lift 3
  have p186 := p185.lift 3
  have p187 := p184.scale 20000
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p186.add p189 (by decide +kernel)
  have p191 := p121.mul p190
  have p192 := p117.scale 4000000000
  have p193 := p192.lift 2
  have p194 := p191.lift 0
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p197 := p196.mul p3
  have p198 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p199 := p198.mul p27
  have p200 := p197.mul p199
  have p201 := p200.mul p34
  have p202 := p201.scale 200000000000000000000000000
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 1
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 2
  have p209 := p208.lift 3
  have p210 := p195.sub p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p212 := p211.mul p3
  have p213 := p212.mul p177
  have p214 := p213.scale 40000000000000000000
  have p215 := p214.lift 0
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 2
  have p219 := p210.sub p218 (by decide +kernel)
  have p220 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p221 := p220.mul p3
  have p222 := p69.mul p221
  have p223 := p15.lift 0
  have p224 := p27.lift 2
  have p225 := p223.add p224 (by decide +kernel)
  have p226 := p52.scale 1000
  have p227 := p226.lift 3
  have p228 := p227.add p34 (by decide +kernel)
  have p229 := p27.mul p228
  have p230 := p225.scale 100000
  have p231 := p230.lift 3
  have p232 := p229.lift 2
  have p233 := p231.sub p232 (by decide +kernel)
  have p234 := p1.mul p233
  have p235 := p234.mul p74
  have p236 := p229.mul p228
  have p237 := p27.mul p52
  have p238 := p237.scale 100000000
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p236.sub p240 (by decide +kernel)
  have p242 := p241.sub p61 (by decide +kernel)
  have p243 := p221.mul p242
  have p244 := p235.lift 3
  have p245 := p243.lift 1
  have p246 := p245.lift 2
  have p247 := p246.lift 2
  have p248 := p244.sub p247 (by decide +kernel)
  have p249 := p222.mul p248
  have p250 := p249.scale 400000000000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p219.add p253 (by decide +kernel)
  have p255 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p256 := p255.mul p3
  have p257 := p69.mul p256
  have p258 := p67.mul p74
  have p259 := p258.lift 4
  have p260 := p11.scale 10000000000
  have p261 := p260.lift 0
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p259.sub p263 (by decide +kernel)
  have p265 := p1.mul p264
  have p266 := p27.mul p17
  have p267 := p67.scale 10000000000
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.add p266 (by decide +kernel)
  have p271 := p270.mul p256
  have p272 := p265.scale 100000
  have p273 := p271.lift 4
  have p274 := p272.sub p273 (by decide +kernel)
  have p275 := p257.mul p274
  have p276 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p277 := p276.mul p3
  have p278 := p77.mul p277
  have p279 := p17.mul p118
  have p280 := p279.mul p277
  have p281 := p67.scale 20000000000
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p280.lift 0
  have p285 := p283.sub p284 (by decide +kernel)
  have p286 := p285.lift 4
  have p287 := p11.scale 20000000000
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p286.sub p290 (by decide +kernel)
  have p292 := p278.mul p291
  have p293 := p292.scale 50000
  have p294 := p275.add p293 (by decide +kernel)
  have p295 := p1.mul p69
  have p296 := p295.mul p256
  have p297 := p296.add p278 (by decide +kernel)
  have p298 := p146.lift 4
  have p299 := p11.scale 200000000000
  have p300 := p299.lift 0
  have p301 := p300.lift 1
  have p302 := p301.lift 2
  have p303 := p302.lift 2
  have p304 := p298.sub p303 (by decide +kernel)
  have p305 := p127.mul p304
  have p306 := p124.scale 200000000000
  have p307 := p306.lift 0
  have p308 := p307.lift 1
  have p309 := p308.lift 2
  have p310 := p309.lift 4
  have p311 := p310.add p305 (by decide +kernel)
  have p312 := p297.mul p311
  have p313 := p294.scale 20
  have p314 := p313.lift 2
  have p315 := p314.add p312 (by decide +kernel)
  have p316 := p17.mul p315
  have p317 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p318 := p317.mul p3
  have p319 := p318.mul p11
  have p320 := p133.sub p64 (by decide +kernel)
  have p321 := p1.mul p141
  have p322 := p320.scale 2000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p321.lift 1
  have p326 := p324.add p325 (by decide +kernel)
  have p327 := p326.lift 4
  have p328 := p327.sub p303 (by decide +kernel)
  have p329 := p319.mul p328
  have p330 := p316.lift 4
  have p331 := p329.scale 1000000000000000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p1.mul p17
  have p336 := p335.mul p221
  have p337 := p336.mul p69
  have p338 := p337.mul p256
  have p339 := p338.mul p233
  have p340 := p334.lift 3
  have p341 := p339.scale 2000000
  have p342 := p341.lift 1
  have p343 := p342.lift 2
  have p344 := p343.lift 4
  have p345 := p344.lift 4
  have p346 := p340.add p345 (by decide +kernel)
  have p347 := p254.lift 4
  have p348 := p347.lift 4
  have p349 := p346.scale 2
  have p350 := p349.lift 0
  have p351 := p350.lift 3
  have p352 := p348.add p351 (by decide +kernel)
  have p353 := p25.mul p352
  have p354 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p355 := p354.mul p3
  have p356 := p6.sub p355 (by decide +kernel)
  have p357 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p358 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p359 := p358.mul p3
  have p360 := p104.mul p359
  have p361 := p357.scale 100000
  have p362 := p361.add p360 (by decide +kernel)
  have p363 := p356.mul p362
  have p364 := p363.mul p25
  have p365 := p355.mul p21
  have p366 := p365.scale 10000000000
  have p367 := p364.add p366 (by decide +kernel)
  have p368 := p17.mul p367
  have p369 := p368.scale 40000000000000000
  have p370 := p369.lift 0
  have p371 := p370.lift 0
  have p372 := p371.lift 1
  have p373 := p372.lift 2
  have p374 := p373.lift 2
  have p375 := p374.lift 3
  have p376 := p375.lift 3
  have p377 := p376.lift 4
  have p378 := p377.lift 4
  have p379 := p353.sub p378 (by decide +kernel)
  refine p379.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def heron6On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 100000)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 100000000)).bump b 60).bump b 60)))
  let a62 := (((FastWord.const 31).times a27).times a15).times a61
  let a64 := (a15.times (FastWord.const 100000)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a104 := FastWord.const 24999
  let a117 := ((((((a62.times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).times (FastWord.const 100)).minus ((((a5.plus a9).times ((((((((a15.times (FastWord.const 10000000000000000000000)).bump b 1).bump b 1).bump b 60).bump b 60).minus a62).bump b 15).minus ((((((a104.times a17).times (FastWord.const 1000000000000)).bump b 1).bump b 1).bump b 60).bump b 60))).bump b 15).bump b 3)
  let a118 := FastWord.const 1
  let a123 := (FastWord.const gW).times a3
  let a124 := a123.times a15
  let a127 := (FastWord.const gV).times a3
  let a133 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a141 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a146 := (((a133.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a141.bump b 15)
  let a177 := (((a61.times (FastWord.const 100)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))).bump b 60)
  let a191 := ((a69.times (FastWord.const 2)).plus (a77.times a118)).times (((((((((((a1.times a124).times a127).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a127.times a127).times a146)).times a74).bump b 60).bump b 60).plus ((((((a123.times a123).times a15).times ((((((((FastWord.const 5).times a15).times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).bump b 60).plus a177)).times (FastWord.const 20000)).bump b 15).bump b 15))
  let a200 := ((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)
  let a221 := (FastWord.const gU).times a3
  let a228 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a229 := a27.times a228
  let a233 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a229.bump b 3)
  let a254 := (((((a117.times (FastWord.const 4000000000)).bump b 3).minus (a191.bump b 1)).minus (((((((((a200.times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60)).minus ((((((((FastWord.const gH).times a3).times a177).times (FastWord.const 40000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3)).plus ((((((a69.times a221).times ((((a1.times a233).times a74).bump b 60).minus ((((a221.times (((a229.times a228).minus ((((a27.times a52).times (FastWord.const 100000000)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 400000000000)).bump b 1).bump b 15).bump b 3)
  let a256 := (FastWord.const rX).times a3
  let a277 := (FastWord.const rY).times a3
  let a278 := a77.times a277
  let a294 := ((a69.times a256).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a67.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a256).bump b 240))).plus ((a278.times ((((((a67.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a118).times a277).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a295 := a1.times a69
  let a303 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a334 := ((a17.times (((a294.times (FastWord.const 20)).bump b 3).plus (((a295.times a256).plus a278).times ((((((a124.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a127.times ((a146.bump b 240).minus a303)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a133.minus a64).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a141).bump b 15)).bump b 240).minus a303)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a335 := a1.times a17
  let a363 := a27.times ((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a34).times (FastWord.const 100000000000)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61))
  let a409 := (((((a10.times a363).plus ((((a200.times (FastWord.const 5000000000000000)).bump b 1).bump b 60).bump b 60)).bump b 15).bump b 3).minus (((((a69.times a27).times (((((a1.times a74).bump b 60).plus (((a34.times (FastWord.const 100000)).bump b 15).bump b 3)).times (FastWord.const 100000)).plus ((a335.times a256).bump b 60))).times (FastWord.const 10)).bump b 1).bump b 60)).minus ((((a77.times ((((((a74.bump b 1).minus (((a67.times (FastWord.const 100000)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a118).times (FastWord.const 50000)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 100000)).plus (((a17.times a277).bump b 1).bump b 60))).times (FastWord.const 1000000)).bump b 1).bump b 60)
  let a426 := ((((a254.bump b 240).bump b 240).plus (((((a334.bump b 60).plus (((((((((a335.times a221).times a69).times a256).times a233).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)).bump b 60).plus ((((((((a409.minus (((((((a295.times a221).times a229).times (FastWord.const 1000000)).bump b 1).bump b 15).bump b 3).bump b 60)).times a34).times (FastWord.const 40000000000)).bump b 15).bump b 3).bump b 3).bump b 240).bump b 240)
  let a429 := (FastWord.const rP).times a3
  let a457 := ((((((((a17.times ((((a6.minus a429).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a104.times ((FastWord.const rO).times a3)))).times a25).plus ((a429.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 10)).bump b 1).bump b 1).bump b 60).bump b 60).bump b 60).plus (((((((a429.times a10).times a17).times a363).times a34).bump b 15).bump b 3).bump b 240)).times (FastWord.const 4000000000000000)
  FastWord.pass b 960 ((a25.times a426).minus (((((a457.bump b 15).bump b 3).bump b 3).bump b 240).bump b 240))
def heron6 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron6On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
def heron6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2+(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gM)*0.00001*(3.5*u 0)*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+↑(gM)*0.00001*(3.5*u 0)-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 100000
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 100000000
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 100000000
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 100000
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 100000
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 100000000000000000000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := p15.scale 10000000000000000000000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 3
  have p102 := p101.lift 3
  have p103 := p102.sub p62 (by decide +kernel)
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p105 := p104.mul p17
  have p106 := p103.lift 1
  have p107 := p105.scale 1000000000000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p110.lift 3
  have p112 := p106.sub p111 (by decide +kernel)
  have p113 := p97.mul p112
  have p114 := p96.scale 100
  have p115 := p113.lift 1
  have p116 := p115.lift 2
  have p117 := p114.sub p116 (by decide +kernel)
  have p118 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p119 := p77.mul p118
  have p120 := p69.scale 2
  have p121 := p120.add p119 (by decide +kernel)
  have p122 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p123 := p122.mul p3
  have p124 := p123.mul p15
  have p125 := p1.mul p124
  have p126 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p127 := p126.mul p3
  have p128 := p125.mul p127
  have p129 := p127.mul p127
  have p130 := p0.scale 10000000000
  have p131 := p130.lift 1
  have p132 := p131.lift 2
  have p133 := p132.sub p17 (by decide +kernel)
  have p134 := p27.mul p15
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p136 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p137 := p136.mul p15
  have p138 := p135.scale 80000
  have p139 := p138.lift 2
  have p140 := p139.add p137 (by decide +kernel)
  have p141 := p134.mul p140
  have p142 := p133.scale 2000000
  have p143 := p142.lift 0
  have p144 := p143.lift 2
  have p145 := p141.lift 1
  have p146 := p144.add p145 (by decide +kernel)
  have p147 := p129.mul p146
  have p148 := p128.scale 200000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p74
  have p154 := p123.mul p123
  have p155 := p154.mul p15
  have p156 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p157 := p156.mul p15
  have p158 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p159 := p158.mul p15
  have p160 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p161 := p160.mul p34
  have p162 := p159.scale 100
  have p163 := p162.lift 3
  have p164 := p161.lift 2
  have p165 := p163.add p164 (by decide +kernel)
  have p166 := p27.mul p165
  have p167 := p42.scale 1000000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 2
  have p170 := p169.lift 3
  have p171 := p170.add p166 (by decide +kernel)
  have p172 := p15.mul p171
  have p173 := p61.scale 100
  have p174 := p173.lift 2
  have p175 := p174.lift 2
  have p176 := p172.lift 3
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p157.scale 1000000000000
  have p179 := p178.lift 0
  have p180 := p179.lift 2
  have p181 := p180.lift 3
  have p182 := p181.lift 3
  have p183 := p182.add p177 (by decide +kernel)
  have p184 := p155.mul p183
  have p185 := p153.lift 3
  have p186 := p185.lift 3
  have p187 := p184.scale 20000
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p186.add p189 (by decide +kernel)
  have p191 := p121.mul p190
  have p192 := p117.scale 4000000000
  have p193 := p192.lift 2
  have p194 := p191.lift 0
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p197 := p196.mul p3
  have p198 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p199 := p198.mul p27
  have p200 := p197.mul p199
  have p201 := p200.mul p34
  have p202 := p201.scale 200000000000000000000000000
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 1
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 2
  have p209 := p208.lift 3
  have p210 := p195.sub p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p212 := p211.mul p3
  have p213 := p212.mul p177
  have p214 := p213.scale 40000000000000000000
  have p215 := p214.lift 0
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 2
  have p219 := p210.sub p218 (by decide +kernel)
  have p220 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p221 := p220.mul p3
  have p222 := p69.mul p221
  have p223 := p15.lift 0
  have p224 := p27.lift 2
  have p225 := p223.add p224 (by decide +kernel)
  have p226 := p52.scale 1000
  have p227 := p226.lift 3
  have p228 := p227.add p34 (by decide +kernel)
  have p229 := p27.mul p228
  have p230 := p225.scale 100000
  have p231 := p230.lift 3
  have p232 := p229.lift 2
  have p233 := p231.sub p232 (by decide +kernel)
  have p234 := p1.mul p233
  have p235 := p234.mul p74
  have p236 := p229.mul p228
  have p237 := p27.mul p52
  have p238 := p237.scale 100000000
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p236.sub p240 (by decide +kernel)
  have p242 := p241.sub p61 (by decide +kernel)
  have p243 := p221.mul p242
  have p244 := p235.lift 3
  have p245 := p243.lift 1
  have p246 := p245.lift 2
  have p247 := p246.lift 2
  have p248 := p244.sub p247 (by decide +kernel)
  have p249 := p222.mul p248
  have p250 := p249.scale 400000000000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p219.add p253 (by decide +kernel)
  have p255 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p256 := p255.mul p3
  have p257 := p69.mul p256
  have p258 := p67.mul p74
  have p259 := p258.lift 4
  have p260 := p11.scale 10000000000
  have p261 := p260.lift 0
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p259.sub p263 (by decide +kernel)
  have p265 := p1.mul p264
  have p266 := p27.mul p17
  have p267 := p67.scale 10000000000
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.add p266 (by decide +kernel)
  have p271 := p270.mul p256
  have p272 := p265.scale 100000
  have p273 := p271.lift 4
  have p274 := p272.sub p273 (by decide +kernel)
  have p275 := p257.mul p274
  have p276 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p277 := p276.mul p3
  have p278 := p77.mul p277
  have p279 := p17.mul p118
  have p280 := p279.mul p277
  have p281 := p67.scale 20000000000
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p280.lift 0
  have p285 := p283.sub p284 (by decide +kernel)
  have p286 := p285.lift 4
  have p287 := p11.scale 20000000000
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p286.sub p290 (by decide +kernel)
  have p292 := p278.mul p291
  have p293 := p292.scale 50000
  have p294 := p275.add p293 (by decide +kernel)
  have p295 := p1.mul p69
  have p296 := p295.mul p256
  have p297 := p296.add p278 (by decide +kernel)
  have p298 := p146.lift 4
  have p299 := p11.scale 200000000000
  have p300 := p299.lift 0
  have p301 := p300.lift 1
  have p302 := p301.lift 2
  have p303 := p302.lift 2
  have p304 := p298.sub p303 (by decide +kernel)
  have p305 := p127.mul p304
  have p306 := p124.scale 200000000000
  have p307 := p306.lift 0
  have p308 := p307.lift 1
  have p309 := p308.lift 2
  have p310 := p309.lift 4
  have p311 := p310.add p305 (by decide +kernel)
  have p312 := p297.mul p311
  have p313 := p294.scale 20
  have p314 := p313.lift 2
  have p315 := p314.add p312 (by decide +kernel)
  have p316 := p17.mul p315
  have p317 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p318 := p317.mul p3
  have p319 := p318.mul p11
  have p320 := p133.sub p64 (by decide +kernel)
  have p321 := p1.mul p141
  have p322 := p320.scale 2000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p321.lift 1
  have p326 := p324.add p325 (by decide +kernel)
  have p327 := p326.lift 4
  have p328 := p327.sub p303 (by decide +kernel)
  have p329 := p319.mul p328
  have p330 := p316.lift 4
  have p331 := p329.scale 1000000000000000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p1.mul p17
  have p336 := p335.mul p221
  have p337 := p336.mul p69
  have p338 := p337.mul p256
  have p339 := p338.mul p233
  have p340 := p334.lift 3
  have p341 := p339.scale 2000000
  have p342 := p341.lift 1
  have p343 := p342.lift 2
  have p344 := p343.lift 4
  have p345 := p344.lift 4
  have p346 := p340.add p345 (by decide +kernel)
  have p347 := p254.lift 4
  have p348 := p347.lift 4
  have p349 := p346.scale 2
  have p350 := p349.lift 0
  have p351 := p350.lift 3
  have p352 := p348.add p351 (by decide +kernel)
  have p353 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p354 := p353.scale 5000
  have p355 := p354.lift 3
  have p356 := p355.add p34 (by decide +kernel)
  have p357 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p358 := p357.mul p61
  have p359 := p356.scale 100000000000
  have p360 := p359.lift 0
  have p361 := p360.lift 3
  have p362 := p361.add p358 (by decide +kernel)
  have p363 := p27.mul p362
  have p364 := p10.mul p363
  have p365 := p200.scale 5000000000000000
  have p366 := p365.lift 0
  have p367 := p366.lift 3
  have p368 := p367.lift 3
  have p369 := p364.add p368 (by decide +kernel)
  have p370 := p69.mul p27
  have p371 := p1.mul p74
  have p372 := p371.lift 3
  have p373 := p34.scale 100000
  have p374 := p373.lift 1
  have p375 := p374.lift 2
  have p376 := p372.add p375 (by decide +kernel)
  have p377 := p335.mul p256
  have p378 := p376.scale 100000
  have p379 := p377.lift 3
  have p380 := p378.add p379 (by decide +kernel)
  have p381 := p370.mul p380
  have p382 := p369.lift 1
  have p383 := p382.lift 2
  have p384 := p381.scale 10
  have p385 := p384.lift 0
  have p386 := p385.lift 3
  have p387 := p383.sub p386 (by decide +kernel)
  have p388 := p74.lift 0
  have p389 := p67.scale 100000
  have p390 := p389.lift 1
  have p391 := p390.lift 2
  have p392 := p388.sub p391 (by decide +kernel)
  have p393 := p34.mul p118
  have p394 := p392.lift 3
  have p395 := p393.scale 50000
  have p396 := p395.lift 0
  have p397 := p396.lift 1
  have p398 := p397.lift 2
  have p399 := p394.add p398 (by decide +kernel)
  have p400 := p17.mul p277
  have p401 := p399.scale 100000
  have p402 := p400.lift 0
  have p403 := p402.lift 3
  have p404 := p401.add p403 (by decide +kernel)
  have p405 := p77.mul p404
  have p406 := p405.scale 1000000
  have p407 := p406.lift 0
  have p408 := p407.lift 3
  have p409 := p387.sub p408 (by decide +kernel)
  have p410 := p295.mul p221
  have p411 := p410.mul p229
  have p412 := p411.scale 1000000
  have p413 := p412.lift 0
  have p414 := p413.lift 1
  have p415 := p414.lift 2
  have p416 := p415.lift 3
  have p417 := p409.sub p416 (by decide +kernel)
  have p418 := p417.mul p34
  have p419 := p352.lift 3
  have p420 := p418.scale 40000000000
  have p421 := p420.lift 1
  have p422 := p421.lift 2
  have p423 := p422.lift 2
  have p424 := p423.lift 4
  have p425 := p424.lift 4
  have p426 := p419.add p425 (by decide +kernel)
  have p427 := p25.mul p426
  have p428 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p429 := p428.mul p3
  have p430 := p6.sub p429 (by decide +kernel)
  have p431 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p432 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p433 := p432.mul p3
  have p434 := p104.mul p433
  have p435 := p431.scale 100000
  have p436 := p435.add p434 (by decide +kernel)
  have p437 := p430.mul p436
  have p438 := p437.mul p25
  have p439 := p429.mul p21
  have p440 := p439.scale 10000000000
  have p441 := p438.add p440 (by decide +kernel)
  have p442 := p17.mul p441
  have p443 := p429.mul p10
  have p444 := p443.mul p17
  have p445 := p444.mul p363
  have p446 := p445.mul p34
  have p447 := p442.scale 10
  have p448 := p447.lift 0
  have p449 := p448.lift 0
  have p450 := p449.lift 3
  have p451 := p450.lift 3
  have p452 := p451.lift 3
  have p453 := p446.lift 1
  have p454 := p453.lift 2
  have p455 := p454.lift 4
  have p456 := p452.add p455 (by decide +kernel)
  have p457 := p456.scale 4000000000000000
  have p458 := p457.lift 1
  have p459 := p458.lift 2
  have p460 := p459.lift 2
  have p461 := p460.lift 4
  have p462 := p461.lift 4
  have p463 := p427.sub p462 (by decide +kernel)
  refine p463.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def heron7On (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := a0.times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a33 := FastWord.aff b 60 A3.1 A3.2
  let a38 := FastWord.const edgeB
  let a49 := FastWord.const capB
  let a53 := FastWord.const 9
  let a56 := (((a49.times (FastWord.const 100000)).bump b 60).plus a33).plus ((a53.times (FastWord.const 1000)).bump b 60)
  let a59 := (a49.times (FastWord.const 100)).plus a53
  let a73 := (((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a33).times (FastWord.const 100000000000)).bump b 1).bump b 60).plus ((FastWord.const 19).times (((((a38.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a33))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a38).times a29).times ((a56.times a56).minus (((a59.times (FastWord.const 100000000)).bump b 60).bump b 60)))))
  let a74 := a29.times a73
  let a82 := (FastWord.const gS).times a3
  let a84 := (FastWord.const rX).times a3
  let a107 := FastWord.const 1
  let a118 := ((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a29)).times (FastWord.const 5000000000000000)).bump b 1).bump b 60).bump b 60).plus (a4.times a74)).bump b 3).minus ((((((a82.times a84).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a33.bump b 3))).times (FastWord.const 1000000)).bump b 1).bump b 60)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a33.times a107).bump b 1).bump b 3))).times (FastWord.const 50000000000)).bump b 1).bump b 60)
  let a136 := (FastWord.const rP).times a3
  let a151 := ((a25.times (a118.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a82).times a84).times (a29.times (((a59.times (FastWord.const 1000)).bump b 60).plus a33))).times (FastWord.const 10)).bump b 1).bump b 3).bump b 60))).times (FastWord.const 200000)).plus ((((((a6.minus a136).times ((a107.times (FastWord.const 100000)).plus (a107.times ((FastWord.const rO).times a3)))).times a25).plus ((a136.times a21).times (FastWord.const 200000))).times a74).bump b 3)
  FastWord.pass b 960 a151
def heron7 (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  heron7On gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
def heron7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) : Proves 5 100000 (heron7 gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gM)*0.00001*(3.5*u 0)+↑(gY)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p29 := hr 0
  have p30 := p28.mul p29
  have p31 := p27.mul p30
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p33 := hr 3
  have p34 := p32.scale 5000
  have p35 := p34.lift 3
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p38 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p40 := p39.mul p3
  have p41 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p42 := p41.mul p33
  have p43 := p40.scale 100
  have p44 := p43.lift 3
  have p45 := p44.sub p42 (by decide +kernel)
  have p46 := p38.mul p45
  have p47 := p0.sub p38 (by decide +kernel)
  have p48 := p47.mul p29
  have p49 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p50 := p49.scale 100000
  have p51 := p50.lift 3
  have p52 := p51.add p33 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p54 := p53.scale 1000
  have p55 := p54.lift 3
  have p56 := p52.add p55 (by decide +kernel)
  have p57 := p56.mul p56
  have p58 := p49.scale 100
  have p59 := p58.add p53 (by decide +kernel)
  have p60 := p59.scale 100000000
  have p61 := p60.lift 3
  have p62 := p61.lift 3
  have p63 := p57.sub p62 (by decide +kernel)
  have p64 := p48.mul p63
  have p65 := p46.scale 100000000
  have p66 := p65.lift 0
  have p67 := p66.lift 3
  have p68 := p67.add p64 (by decide +kernel)
  have p69 := p37.mul p68
  have p70 := p36.scale 100000000000
  have p71 := p70.lift 0
  have p72 := p71.lift 3
  have p73 := p72.add p69 (by decide +kernel)
  have p74 := p29.mul p73
  have p75 := p4.mul p74
  have p76 := p31.scale 5000000000000000
  have p77 := p76.lift 0
  have p78 := p77.lift 3
  have p79 := p78.lift 3
  have p80 := p79.add p75 (by decide +kernel)
  have p81 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p82 := p81.mul p3
  have p83 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p84 := p83.mul p3
  have p85 := p82.mul p84
  have p86 := p85.mul p29
  have p87 := p6.lift 2
  have p88 := p87.add p15 (by decide +kernel)
  have p89 := p1.mul p88
  have p90 := p89.lift 3
  have p91 := p33.lift 2
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := p86.mul p92
  have p94 := p80.lift 2
  have p95 := p93.scale 1000000
  have p96 := p95.lift 0
  have p97 := p96.lift 3
  have p98 := p94.sub p97 (by decide +kernel)
  have p99 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p100 := p99.mul p3
  have p101 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p102 := p101.mul p3
  have p103 := p100.mul p102
  have p104 := p15.lift 0
  have p105 := p29.lift 2
  have p106 := p104.add p105 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p108 := p33.mul p107
  have p109 := p106.scale 2
  have p110 := p109.lift 3
  have p111 := p108.lift 0
  have p112 := p111.lift 2
  have p113 := p110.add p112 (by decide +kernel)
  have p114 := p103.mul p113
  have p115 := p114.scale 50000000000
  have p116 := p115.lift 0
  have p117 := p116.lift 3
  have p118 := p98.sub p117 (by decide +kernel)
  have p119 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p120 := p119.mul p3
  have p121 := p1.mul p120
  have p122 := p121.mul p82
  have p123 := p122.mul p84
  have p124 := p59.scale 1000
  have p125 := p124.lift 3
  have p126 := p125.add p33 (by decide +kernel)
  have p127 := p29.mul p126
  have p128 := p123.mul p127
  have p129 := p128.scale 10
  have p130 := p129.lift 0
  have p131 := p130.lift 2
  have p132 := p131.lift 3
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p25.mul p133
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p136 := p135.mul p3
  have p137 := p6.sub p136 (by decide +kernel)
  have p138 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p139 := p138.mul p3
  have p140 := p107.mul p139
  have p141 := p107.scale 100000
  have p142 := p141.add p140 (by decide +kernel)
  have p143 := p137.mul p142
  have p144 := p143.mul p25
  have p145 := p136.mul p21
  have p146 := p145.scale 200000
  have p147 := p144.add p146 (by decide +kernel)
  have p148 := p147.mul p74
  have p149 := p134.scale 200000
  have p150 := p148.lift 2
  have p151 := p149.add p150 (by decide +kernel)
  refine p151.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
structure Rule where
  capB : ℕ
  roofB : ℕ
structure Fare where
  edgeB : ℕ
  gU : ℕ
  gS : ℕ
  gB : ℕ
  gM : ℕ
  gH : ℕ
  gY : ℕ
  gW : ℕ
  gV : ℕ
structure Move where
  rJ : ℕ
  rP : ℕ
  rO : ℕ
  rT : ℕ
  rX : ℕ
  rY : ℕ
  rI : ℕ
def Move.read (i : ℕ) : Move :=
  ⟨Bits.field20 i 0, Bits.field20 i 1, Bits.field20 i 2, Bits.field20 i 3,
   Bits.field20 i 4, Bits.field20 i 5, Bits.field20 i 6⟩
def Fare.acceptOn (p : Fare) (c : Rule) (pick : ℕ → Move) (A0 A1 A2 A3 A4 : Bits.Pair) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 100000 ∧ m.rO ≤ 100000 ∧
    m.rX ≤ 100000 ∧ m.rY ≤ 100000) &&
    heron0On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron1On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron2On p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4 &&
    heron3On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron4On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP A0 A1 A2 A3 A4 &&
    heron5On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron6On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron7On p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4
def Fare.accept (p : Fare) (c : Rule) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  p.acceptOn c pick (B 0) (B 1) (B 2) (B 3) (B 4) i
def low (c : Rule) (z : ℝ) : ℝ := c.capB*z
def bottom (c : Rule) (δ z T : ℝ) : ℝ := z*(c.capB+δ*(7*z+2.79*T))
def price (c : Rule) (δ T : ℝ) : ℝ := δ*(c.capB+0.09+T)
def ceiling (c : Rule) (δ T : ℝ) : ℝ := price c δ T*(c.capB+0.09+T)-δ*(c.capB+0.09)
def high (c : Rule) (δ T : ℝ) : ℝ :=
  δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))
def top (c : Rule) (T : ℝ) : ℝ := c.roofB*0.00001-1.53*T
def rail (c : Rule) (r : ℕ) (δ T : ℝ) : ℝ :=
  r*top c T+(1-(r:ℝ))*δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))
def Fare.goal (p : Fare) (c : Rule) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pair (cv p.gU) (price c δ T) (ceiling c δ T) δ z (z*a) (reach δ z) T
    (fee δ T (bottom c δ z T)) (fee δ T (rail c p.edgeB δ T)) (rate δ z T)
    (bottom c δ z T) (rail c p.edgeB δ T) (rail c p.edgeB δ T-bottom c δ z T) (loss δ z (bottom c δ z T)) (loss δ z (rail c p.edgeB δ T))
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f
lemma half (a : ℝ) : a/2 = a*0.5 := by ring
lemma Fare.sound (p : Fare) (c : Rule) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 100000 B y) (t : p.accept c pick B i = true) :
    p.goal c (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, acceptOn, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    ⟨cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,Bay.base,off,hit,overall,extraPay,charge,pow_two,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,half]

  · exact heron0_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact heron1_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact heron2_ok p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact heron3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact heron4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP y B h b4
  · exact heron5_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact heron6_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact heron7_ok p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b7
def empty1 (capB : ℕ) (B : Block 4) : Bool :=
  let b := 97
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.aff b 6 (B 0).1 (B 0).2
  let a4 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a5 := a0.times (FastWord.const 100000)
  let a6 := a5.bump b 1
  let a7 := a6.plus a4
  let a8 := FastWord.const 9
  let a9 := a8.times (FastWord.const 1000)
  let a10 := a9.bump b 1
  let a11 := a7.plus a10
  let a12 := a11.times a11
  let a13 := a0.times (FastWord.const 100)
  let a14 := a13.plus a8
  let a15 := a14.times (FastWord.const 100000000)
  let a16 := a15.bump b 1
  let a17 := a16.bump b 1
  let a18 := a12.minus a17
  let a19 := a3.times a18
  let a20 := a2.times (FastWord.const 10000000000)
  let a21 := a20.bump b 6
  let a22 := a21.bump b 1
  let a23 := a22.bump b 1
  let a24 := a19.bump b 3
  let a25 := a23.minus a24
  let a26 := FastWord.const 1
  let a27 := a26.times (FastWord.const 10000000)
  let a28 := a27.bump b 6
  let a29 := a28.bump b 3
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a25.minus a31
  FastWord.pass b 12 a32
def empty1_ok (capB : ℕ) : Proves 4 100000 (empty1 capB) (fun u => 0 ≤ ↑(capB)*u 2-u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,3,1]
  let b := 97
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := hr 0
  have p4 := hr 3
  have p5 := p0.scale 100000
  have p6 := p5.lift 3
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p9 := p8.scale 1000
  have p10 := p9.lift 3
  have p11 := p7.add p10 (by decide +kernel)
  have p12 := p11.mul p11
  have p13 := p0.scale 100
  have p14 := p13.add p8 (by decide +kernel)
  have p15 := p14.scale 100000000
  have p16 := p15.lift 3
  have p17 := p16.lift 3
  have p18 := p12.sub p17 (by decide +kernel)
  have p19 := p3.mul p18
  have p20 := p2.scale 10000000000
  have p21 := p20.lift 0
  have p22 := p21.lift 3
  have p23 := p22.lift 3
  have p24 := p19.lift 2
  have p25 := p23.sub p24 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000000 0.00000001 (by norm_num)
  have p27 := p26.scale 10000000
  have p28 := p27.lift 0
  have p29 := p28.lift 2
  have p30 := p29.lift 3
  have p31 := p30.lift 3
  have p32 := p25.sub p31 (by decide +kernel)
  refine p32.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def empty2 (capB roofB : ℕ) (B : Block 4) : Bool :=
  let b := 52
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 2 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.const roofB
  let a4 := FastWord.const 1
  let a5 := a3.times a4
  let a6 := FastWord.const 153
  let a7 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a8 := a6.times a7
  let a9 := a5.times (FastWord.const 100)
  let a10 := a9.bump b 1
  let a11 := a10.minus a8
  let a12 := a2.times (FastWord.const 100)
  let a13 := a12.bump b 1
  let a14 := a11.bump b 2
  let a15 := a13.minus a14
  let a16 := FastWord.const 1
  let a17 := a15.times (FastWord.const 10)
  let a18 := a16.bump b 2
  let a19 := a18.bump b 1
  let a20 := a17.minus a19
  FastWord.pass b 4 a20
def empty2_ok (capB roofB : ℕ) : Proves 4 100000 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 52
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p4 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p7 := hr 3
  have p8 := p6.mul p7
  have p9 := p5.scale 100
  have p10 := p9.lift 3
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := p2.scale 100
  have p13 := p12.lift 3
  have p14 := p11.lift 2
  have p15 := p13.sub p14 (by decide +kernel)
  have p16 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000000 0.00000001 (by norm_num)
  have p17 := p15.scale 10
  have p18 := p16.lift 2
  have p19 := p18.lift 3
  have p20 := p17.sub p19 (by decide +kernel)
  refine p20.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5
def Ready (c : Rule) (δ a z T : ℝ) :=
  low c z ≤ high c δ T → low c z ≤ top c T →
    ∃ r : ℕ, r ≤ 1 ∧ ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      Joint t₀ (price c δ T) (ceiling c δ T) δ a z T
        (bottom c δ z T) (rail c r δ T) (rail c r δ T-bottom c δ z T)
def Page.run (p : Page) (c : Rule) (B : Block 4) :=
  decide (p.fare.edgeB ≤ 1) && p.tree.slice (p.fare.acceptOn c p.pick (B 0) (B 1) (B 2) (B 3)) 0 100000
lemma Page.good (p : Page) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  intro _ _
  let r := p.fare
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨r.edgeB,t.1,cv r.gU,cv_n _,cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  obtain ⟨I,i,hI,good⟩ := p.tree.point ((100000:ℝ)*f)
    (by norm_num; linarith only [nf]) (by norm_num; linarith only [uf]) t.2
  have d : Inside 100000 ![B 0,B 1,B 2,B 3,I] ![y 0,y 1,y 2,y 3,f] := by
    intro j
    fin_cases j
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    exact hI
  exact r.sound c p.pick _ _ i d good
inductive Entry
| page (a : Page)
| void
def Entry.run (p : Entry) (c : Rule) (B : Block 4) : Bool :=
  match p with
  | .page a => a.run c B
  | .void => empty1 c.capB B || empty2 c.capB c.roofB B
lemma Entry.good (p : Entry) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 100000 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  cases p with
  | page a => exact a.good c y B h t
  | void =>
    simp only [run,Bool.or_eq_true] at t
    intro l u
    rcases t with w|w
    · have a := empty1_ok c.capB y B h w
      change 0 ≤ low c (y 2)-high c (y 0) (y 3)-0.00000001 at a
      linarith only [l,a]
    · have a := empty2_ok c.capB c.roofB y B h w
      change 0 ≤ low c (y 2)-top c (y 3)-0.00000001 at a
      linarith only [u,a]
def run (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run c B) B
def Covers (c : Rule) (B : Block 4) :=
  ∀ y, Inside 100000 B y → Ready c (y 0) (y 1) (y 2) (y 3)
lemma cover (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4)
    (z : run c ps t B = true) : Covers c B :=
  fun _ h => Tree.good (P:=fun x => Ready c (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good c x b h) t h z
lemma Covers.join {c : Rule} {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers c (Tree.lower B i m)) (r : Covers c (Tree.upper B i m)) : Covers c B := by
  intro y hy
  rcases le_total ((100000 : ℕ) * y i) m with e|e
  · refine l y (fun j => ?_)
    by_cases k : j = i
    · subst j
      simpa [Tree.lower] using And.intro (hy i).1 e
    simpa [Tree.lower,k] using hy j
  refine r y (fun j => ?_)
  by_cases k : j = i
  · subst j
    simpa [Tree.upper] using And.intro e (hy i).2
  simpa [Tree.upper,k] using hy j
def Sufficient (d a z T Q H m : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ u Λ Δ, 0 ≤ u ∧ d*(m+T) ≤ Λ ∧ d*((m+T)^2-m) ≤ Δ ∧
    ∃ s b n M Y w v, Table u Λ (Δ-Q) d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
      (5*z+H₀) H₀ (loss d z Q) s b n M Y w v
lemma sufficient {c : Rule} {d a z T Q H m : ℝ} (rd : Ready c d a z T)
    (lo : H+bottom c d z T ≤ Q) (lt : low c z ≤ Q) (nh : 0 ≤ H)
    (hi : Q ≤ high c d T) (roof : Q ≤ top c T)
    (nd : 0 ≤ d) (nt : 0 ≤ T) (nm : 1 ≤ m) (um : m ≤ c.capB+0.09) :
    Sufficient d a z T Q H m := by
  obtain ⟨r,ur,u,nu,v⟩ := rd (lt.trans hi) (lt.trans roof)
  have l : bottom c d z T ≤ Q := by linarith only [lo,nh]
  have j : Q ≤ rail c r d T := by
    interval_cases r
    · simpa only [rail,high,Nat.cast_zero,zero_mul,zero_add,sub_zero,one_mul,pow_two] using hi
    simpa only [rail,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero] using roof
  obtain ⟨t,n,w,e⟩ := interpolate l j
  refine ⟨_,?_,u,price c d T,ceiling c d T,nu,?_,?_,v.table n w e⟩
  · unfold lerp at e
    linarith only [e,lo]
  · exact mul_le_mul_of_nonneg_left (add_le_add um le_rfl) nd
  unfold ceiling price
  have h := mul_nonneg (sub_nonneg.mpr um) (show 0 ≤ (c.capB:ℝ)+0.09+m+2*T-1 by
    linarith only [nm,nt,um])
  linarith only [mul_nonneg nd h]
end Swell.Heron
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Glacier
open Bay.Slate (Span)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}
namespace SpanPrice
variable (s : Span δ)
include s
lemma lt : 1.59 ≤ tilt δ := by unfold tilt; linarith only [s.ud]
end SpanPrice
end Glacier
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Swell.Heron
open Bits
def crest125LLPage0 : Entry := .page
  ⟨⟨0,0,0xc7e,0x128f4,0x18f7b,14,967,0x9433,0x11b7⟩,Move.read,
  (Bits.readTree 4 0xfefc0000061a800000061a80000002122807114608e0158c0608d4000002ca7c0000061a800000061a8009c54001e003d091404700493e1650fc013882b70430d402b7040bd96105aa582cf004f0e0499e44f0dc157c0001fc0249f17545d66c30ce8302dc00000302dc11cdc2a68c17d057eb8341d800000341d80000043a186a01538901c880000001abd000000008700186a5013a0030d4501ea0061a85033a00c3505)⟩
def crest125LLList : ℕ → Entry := fun _ => crest125LLPage0
def crest125LLTree : Tree 4 :=
  (.leaf 0)
def crest125LL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x21b1)] :=
  cover _ crest125LLList crest125LLTree _ (by decide +kernel)
def crest125LRLPage0 : Entry := .page
  ⟨⟨1,0,0xc3cc,0x4232,0x3c00,0,0xa4d,0x78d1,0x13cd⟩,Move.read,
  (Bits.readTree 8 0x3798b691000000b691000000720b041cb169e600000169e600000000770124f85fb1008656176e40e00b176e4027840974606d1f8a100000000a1000292c04a30d361bfde16f000000616f00000001ba186a00f43f10710000001071004e1800085003d095013300493e5948c35008405843da00000043da000000568c35008c66034480000003448000000004200124fac230d4024ed40a316000000a31600000186a012add039400000003940000000007900124f5c350096e3810cf80000010cf80000061a804c25c0438c000000438c0000030d40263a8010dc00000010dc00000186a01337d004ac00000002b700000000790001865011e00030d501c300061a50268000c35503bb00186a5051c0030d4507200061a8507c400c3505)⟩
def crest125LRLList : ℕ → Entry := fun _ => crest125LRLPage0
def crest125LRLTree : Tree 4 :=
  (.leaf 0)
def crest125LRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2ac6),(0x21b1,0x4362)] :=
  cover _ crest125LRLList crest125LRLTree _ (by decide +kernel)
def crest125LRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x226f,0x10858,0x190cc,0,804,0x7c77,0x21e3⟩,Move.read,
  (Bits.readTree 8 0xff200000186a000000186a0000000acc60e04030d220000030d2200000000ee02ab98bef2825be061a800000061a8000000259b02eb0c61a6c0000061a6c00000001e00432396bcec368dc61a800000061a80000002e1e436ce061a800000061a8000a20001e0039fbd719483d07c61a800000061a800501034b7c41e9061a800000061a80092ac001e0033e1540470036ee94099003d09140eac0493e1780344759461a800000061a800d86c3b7984d38061a800000061a8012140001e002dc6d607182d5ba30d400000030d400d982000f20155ccb1e2a186a0186a000000186a008f4a09bcb8c3500c350000000c350056528003c803d092808f00493e2d691861a8061a800000061a803276c2ee262949a30d400000030d401a0e6186a011ca71762800000176280c5690c35008e82089468000008946841d38003c801b772808f001e84a80e180249f2e1a8045b502816c000002816c0000030d402276e10984000001098400000000f2005572b85ff112f3061150000006115000000007900249f58c461a804865c0ec44000000ec440000025c861a804ce04075080000007508000002686199c53a4c0552c000000552c00000396e30d4027e4400d360000000d36000001c20186a0158f500002000000000100000000890001865013e00030d501ee00061a502a2000c355035400186a505430030d4507d70061a850b0e00c3505)⟩
def crest125LRRLList : ℕ → Entry := fun _ => crest125LRRLPage0
def crest125LRRLTree : Tree 4 :=
  (.leaf 0)
def crest125LRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x21b1,0x3289)] :=
  cover _ crest125LRRLList crest125LRRLTree _ (by decide +kernel)
def crest125LRRRLLLPage0 : Entry := .page
  ⟨⟨0,0,0x1136f,0x3507,0x1b70,4,0x3b82,0x7c9c,0x10a7⟩,Move.read,
  (Bits.readTree 7 0x68a807d3630d400000030d40000001e75c1a1f461a800000061a8000000001dc0493e16a011b8c1514c30d400000030d40000001dc0c4030cc23186a000000186a003e800008500927c5b8a28bb019dca30d400000030d400b6da10b861a583c5e43d718000003d7180000425ac61a8040e304253000000425300bee40022000f425404ec0124f96d4861a80447dc2ef64000002ef6400000328c61a8046248290e000000290e0000000022000aae57a0861a8047778231cc00000231cc00000229430d40242de0e640000000e6400000000112003d08a027a00493eb5a1186a0123840588e000000588e000000baa0c350093bb81fc08000001fc08000000044800927ad97061a804b0d808d7c0000008d7c000002d6230d4025cee0228e000000228e000001807186a01339400c500000000699000000008900030d5013e00061a501f3000c355035d00186a5062e0030d4508480061a8509aa00c3505)⟩
def crest125LRRRLLLList : ℕ → Entry := fun _ => crest125LRRRLLLPage0
def crest125LRRRLLLTree : Tree 4 :=
  (.leaf 0)
def crest125LRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2d05),(0x3289,0x4362)] :=
  cover _ crest125LRRRLLLList crest125LRRRLLLTree _ (by decide +kernel)
def crest125LRRRLLRPage0 : Entry := .page
  ⟨⟨0,0,0xaa5f,0xa53e,0xdf74,4,0x2a6d,0x8046,0x13dc⟩,Move.read,
  (Bits.readTree 7 0x1dea0009c630d400000030d400000011a1e04304186a000000186a000000000790124f8592aa048a40c350000000c3500000004ed042fba461a800000061a801725c001e40249f16e416ca80d6d716406000001640603c800ad03019e1d2f030d400000030d4010ca019b861a80405184ccfc000004ccfc129043680c350084dc070e880000070e88000000043801b772809d001e84a80f680249f2f68186a010fad0c399000000c399000000849186a0116d20af3a000000af3a0000008d8186a0119140a1cf000000a1cf00000000880027ac5013c002ab9598f186a011a85094360000009436000000a66186a011c52087e600000087e600000000880021915b4b186a012278083ca00000083ca000000cd6186a011dd306e5c0000006e5c0000000088001b775013c001e84502a400249f5ee1186a01186a055e600000055e60000009980c350090748238580000023858000000044800927ad00060cdc4a41c090e800000090e80000027e8306642581a024be00000024be000001a08185aa12cdb00d9e0000000666000000008900030d5013e00061a501f3000c355035c00186a508470030d450b120061a850c5c00c3505)⟩
def crest125LRRRLLRPage1 : Entry := .page
  ⟨⟨0,0x4650,0xb804,0x7f78,0x1195a,0x47e,0xfd9,0x67c4,0x2e76⟩,Move.read,
  (Bits.readTree 5 0xf5950204d186a000000186a0000000b45f81ed18c350000000c350000000003c80927c2ef21498a0c51b186a000000186a0064e30a4d0c350072f70b817000000b8170386d0446c30d4021f8a30d400000030d401a5bc16520c350091ee066e180000066e181fcc00045001e84a80a000249f2f4da30d4025d1c0e858000000e858000001a848c35009b0881ce20000001ce20000005bc4186a01424801d090000000e76000000008b000c355014100186a501f70030d4504180061a8504cb00c3505)⟩
def crest125LRRRLLRPage2 : Entry := .page
  ⟨⟨1,0,0x7bfd,0xc767,0x1154f,17,0x182f,0x8f03,0x1518⟩,Move.read,
  (Bits.readTree 8 0x632d800000c350000000c35000000047d9c04e9861a800000061a8000000001e40493e16672e0d5e430d400000030d4003b7a146bb0ae26186a000000186a0066ac0007900927c5bec5cbd03528050a400000050a400b5782f18c289872c0091b280000091b28111c86b9186a0100d812f470000012f47066b20e8c30d4020de4192ac00000192ac0073e0010e006ddca0274007a12a03da00927cbf9461a80443282bcf8000002bcf800000233c61a804618025e900000025e90000000022000aae5691c61a8046d641f7ac000001f7ac0000031c461a8047598197b000000197b00000000220007a11404f000927d7f5861a80477301388400000138840000029c030d4024702075000000007500000000011200249eb4831861d1299c020020000002002000000a4d8c32309668008040000000802800000535861a404b670023080000002188000002857186a0137bf0156300000002cd000000008a0001865013f00030d501f400061a502a9000c355041200186a506e10030d4509ac0061a850af600c3505)⟩
def crest125LRRRLLRList : ℕ → Entry :=
  Bits.lookupD (crest125LRRRLLRPage2)
    [crest125LRRRLLRPage0,
     crest125LRRRLLRPage1]
def crest125LRRRLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00195e20001003af54)
def crest125LRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x3289,0x4362)] :=
  cover _ crest125LRRRLLRList crest125LRRRLLRTree _ (by decide +kernel)
theorem crest125LRRRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x3289,0x4362)] := by
  refine Covers.join 2 0x2d05 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x3289,0x4362)] 2 0x2d05 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2d05),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x3289,0x4362)] 2 0x2d05 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRLLR
def crest125LRRRLRLPage0 : Entry := .page
  ⟨⟨0,0,0xc566,0x3a4e,0x1a90,0,0x16ff,0x7c8f,0x166e⟩,Move.read,
  (Bits.readTree 8 0x55bec07fd455bec0000027e837818acd1000000acd1000000003980927c2c594847d60c350000000c3500542f8400252d61b6a426826000002682608fb215ac5e14c35d104ad44000004ad4413d302378c35007e0488cc70000008cc70358480043801e84a809d00249f2c86186a0109350bd44000000bd440322e095030d402188a102320000010232000de0010e005572b43861a80449641c9e0000001c9e0004f42990c35008ad3834ae80000034ae80000000438010c8ad61186a0118dd060ff00000060ff000000b4e30d40237700b0d0000000b0d0000000010e0036eea0274003d08a054000493eb82861a804792813e880000013e880000034b8c350090438233f000000233f0000000043800aae2f80186a01219a03b360000003b360000008d1186a01228302ff50000002ff50000000088000f425013b00124f5ada186a012336024890000002489000000e52186a0123c5018e800000018e8000000008800092759f68c350092430092200000009220000004f4461818496300318c000000318c000000022400124d676230b9224dc600e320000000d7a000001473186a01286c0049f000000027300000000890001865013e00030d502a800061a50410000c35506dd00186a50b0f0030d450d270061a850dcb00c3505)⟩
def crest125LRRRLRLList : ℕ → Entry := fun _ => crest125LRRRLRLPage0
def crest125LRRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest125LRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x3289,0x4362)] :=
  cover _ crest125LRRRLRLList crest125LRRRLRLTree _ (by decide +kernel)
def crest125LRRRLRRPage0 : Entry := .page
  ⟨⟨0,0,0x263c,0x10827,0x1936c,10,0xda1,0xa190,0x1961⟩,Move.read,
  (Bits.readTree 6 0xb7260000030d400000030d400000014c5e0000030d400000030d40000001b9420000030d400000030d4000000000f001e848a02380249f0b097f00708186a000000186a003b540b15c800000b98f8c3500b98f81d0505aa6c199d85a1fc61a805a1fc1b580001e401e849404780249f16dc0c10b402fa4a000002fa4a138c01cc5fbf43b8b432cc40000032cc4003fc22c6170835a5c2e838000002e8380019c0021000f425404cc0124f96f41869b0f671092d800000092d8000000f1c6184c40238179b000000179b0000000021800927d6b38c34088b3901cdd8000001cdd8000004501866914a55025ba0009d025ba000000d2e186a0152f100a9e00000007d8000000008800061a5013b000c35501ee00186a503520030d4505560061a85074500c3505)⟩
def crest125LRRRLRRPage1 : Entry := .page
  ⟨⟨0,0x4650,0xc615,0x75fb,0xeb0d,0x485,0x3b89,0x7147,0x37ec⟩,Move.read,
  (Bits.readTree 5 0x47d240380c61a800000061a80000002fc4405dce30d400000030d4000000000f20249f0b7ec550342c31061a800000061a802063028f230d401d3822857a000002857a09cd010e98c35008c89081490000008149033d38004500249f2f0f030d4025d7015340000001534008adc12a4861a804d5a4180740000018074000000022c00927d61330c34a89ed301fba0000001fba00000065a3186a014d18026d1000000131e000000008b000c355014200186a502af0030d45041a0061a8504cd00c3505)⟩
def crest125LRRRLRRPage2 : Entry := .page
  ⟨⟨1,0,0x1633,0x12282,0x1a637,67,0x133a,0xa3c5,0x1c47⟩,Move.read,
  (Bits.readTree 7 0xbf620000030d400000030d40000001f6340000061a800000061a800000023df00000061a800000061a8000000001e004f5894046c05573168b780000061a800000061a80000002d4c40000061a800000061a80000002ffe40000061a800000061a8000000001e00401654047004323972cc40000061a800000061a800000035ba40000061a800000061a8000000001e0039fbd78ccc0000061a800000061a80000003b8d40000061a800000061a80020ac001e0033e1540470036ee94099003d091411400493e17dff80030461a800000061a8005c00203c20076e30d400000030d4004c6a000f2016e36b0d590086d186a000000186a0040c70007900aae6592b30095b8c350000000c3500300f8561a40322460a9061a8060a9012b30001e401e849404780249f16fa000e9442ce840ecb02ce84079a81180300bd6e0d1e1000000d1e1002080e1186180e5110f586000000f58603d3f00084003d095012d00493e5948c3500806505b8c8000005b8c81453051c61a804292c228640000022864000000021400aae56fc30d4021ee00e1a0000000e1a0000001df186a0113ad0599c000000599c0000000085001e845013600249f5d90c35009a4d823b680000023b68000004ce30d4027b600671e000000671e000000010c00249ebea8c3500a29f80f5f8000000f5f8000007118695147e500d4e0000000d4e000000ed8186a015867006990000000435000000008800030d5013700061a501e9000c355034c00186a506100030d45080e0061a850b4600c3505)⟩
def crest125LRRRLRRList : ℕ → Entry :=
  Bits.lookupD (crest125LRRRLRRPage2)
    [crest125LRRRLRRPage0,
     crest125LRRRLRRPage1]
def crest125LRRRLRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00195e20001003af54)
def crest125LRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x3289,0x4362)] :=
  cover _ crest125LRRRLRRList crest125LRRRLRRTree _ (by decide +kernel)
theorem crest125LRRRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] := by
  refine Covers.join 2 0x2d05 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] 2 0x2d05 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] 2 0x2d05 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRLRR
theorem crest125LRRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRLR
def crest125LRRRRLPage0 : Entry := .page
  ⟨⟨1,0,0xfa62,0x5d34,0x4728,28,0x4051,0x7d42,0x142a⟩,Move.read,
  (Bits.readTree 6 0xf65a01a5d186a000000186a000000082650265a0c350000000c350000000003c80927c2da03d93025d2c61a800000061a80000003cc22cce1778e30b2a0000030b2a05b6c0010a0124f8b098536f0391305cdd0000005cdd00c3703400bf7987afd87b670000007b6700aa30004380249f2ccf0c350087a58560d800000560d8000006010c35008e4483e600000003e60000000004400124fac4fc61a80498e81231c000001231c00000334030d40255b0047420000004742000001b92186a013728018760000000d14000000008900061a5013e000c35501f300186a5035b0030d4504c10061a85062300c3505)⟩
def crest125LRRRRLPage1 : Entry := .page
  ⟨⟨1,0,0x98e0,0x98c2,0xa41e,0,0x1a11,0x8353,0x18a1⟩,Move.read,
  (Bits.readTree 9 0x2a4a80000061a800000061a80000003f07c0947c61a800000061a8000000001e00493e1629f60e8fa30404000003040400642138e50a3a5186a000000186a004c6a0007900927c5a30b2c586dbe0b4fe800000b4fe8236507b6308021ce9428f5a0000028f5a07e581ef8c350080e40aa70000000aa700460d842c186a0102630d6c0000000d6c001295000870036ee50139003d09501eb00493e58fe30d40212fe16e9a0000016e9a00000122861a80438f02b158000002b158000000021c00b7196520c3500892a8509f800000509f8000004cf186a0115c709605000000960500000000870027ac5013a002ab95a2430d40231181154600000115460000015c461a8046aac1fc74000001fc74000000021c0086456fb0c35008e0f039b680000039b68000006ac186a011cf00678d000000678d0000000087001b775013a001e84502a000249f5efc30d4023c960b8ae000000b8ae0000010b430d40241d80a44c000000a44c0000000110002ab8b32430d40245f208ed80000008ed80000016ca30d402485a0779600000077960000000110001e84a027800249ebd1830d402462005a9a0000005a9a0000013dd186a0121bf01e850000001e8500000000890009275ae28c209894da8088b000000083d8000005718610984aa60022680000002124000002b7830750258d2008a200000008520000017b818538129910024b000000014000000000890000c35013e000186501f300030d502a800061a50411000c35506e000186a50c780030d450f400061a85108a00c3505)⟩
def crest125LRRRRLList : ℕ → Entry :=
  Bits.lookupD (crest125LRRRRLPage1)
    [crest125LRRRRLPage0]
def crest125LRRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002d053)
def crest125LRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x3289,0x4362)] :=
  cover _ crest125LRRRRLList crest125LRRRRLTree _ (by decide +kernel)
def crest125LRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0x7f48,0xbd81,0xccf8,20,0x2e48,0x8e8e,0x1b02⟩,Move.read,
  (Bits.readTree 6 0x161d0000002dc08000002dc06000001110c0121d186a000000186a000000000790124f85942b830e30c051800000c051800000523dc26298593a800000593a80c608001e40249f16bf5e1b54626f8c0000026f8c09af818417fff0ec880f9c7000000f9c7023920008500493e5870619f8417cc2516c000002516c00028213186a011839076250000007625000000008600249f5c80c350093700234e000000234e0000005aa30d4025eae048e200000048e200000186a013dc3013ac0000000bee000000007900061a5012b000c35501dc00186a503400030d4504960061a8505e000c3505)⟩
def crest125LRRRRRPage1 : Entry := .page
  ⟨⟨1,0,0x4ecd,0xf2b3,0x10e46,0,0x2c7a,0x99c1,0x1dad⟩,Move.read,
  (Bits.readTree 6 0x5479800000be36000000be360000007793800000c350000000c350000000003c00927c2cf9a0029d461a800000061a80025302aa3a09ca430d400000030d400a5c2000f20124f8b6abd0bcc513aa00000013aa004e200cb17f750e2480efbf000000efbf024760008400493e591c61a803eb04295d400000295d400000287186a0107440714a000000714a000000008600249f59ac61a80464d81087800000108780000036430d40276a605f3c0000005f3c00000186a013df3010990000000ab2000000007900061a5012a000c35501dc00186a503400030d4504950061a8505df00c3505)⟩
def crest125LRRRRRPage2 : Entry := .page
  ⟨⟨1,0,0x2f00,0x10282,0x14653,40,0x1471,0xa55c,0x1cb0⟩,Move.read,
  (Bits.readTree 8 0xda8a0000030d400000030d400000016d040000030d400000030d40000001d6680000030d400000030d4000000000f001e848a02380249f0b1a1b00906186a000000186a002d260b14d818d50b7550c3500b755036490003c80493e2da0542c0285e2d4000005e2d42710024917daf0d40d139eb00000139eb06fed0bc30c861c6821801400000180140000000106007a12a026a00927cbd50c35007df084a508000004a508000004fe186a0100a4060f300000060f3000000008700249f5c5830d40242b80779200000077920000018c630d40262b803bfe0000003bfe0000015fc61a805160803b54000b803a80000002acc30d402755e00e9c0000000e9c000001863f140e800002000000000000000000790001865012e00030d501e100061a50295000c355034800186a504ad0030d4506b30061a8507fd00c3505)⟩
def crest125LRRRRRPage3 : Entry := .page
  ⟨⟨1,0,0x41ba,0x1005e,0x11a17,0,0x264a,0xa244,0x1e15⟩,Move.read,
  (Bits.readTree 6 0x506e800000c12d000000c12d0000006e8a800000c350000000c35000000041db801e6061a800000061a8000000001e403d091404740493e166f4001cac30d400000030d4003192154f60481a186a000000186a005e530007900927c5b37006a638b4e4000000b4e403b050585f9a03b68838e600000038e60000002c060f0c418e0314b000000314b000ce40021000f425404c40124f96510c350079e004c700000004c7000000059f186a0105fb06a3b0000006a3b000000008700249f5d9830d4023ed007d7e0000007d7e000001bf230d40255ee03ec00000003ec00000013c1186a014894010e700000009e1000000008900061a5013d000c35501f000186a503560030d4505580061a8506a200c3505)⟩
def crest125LRRRRRList : ℕ → Entry :=
  Bits.lookupD (crest125LRRRRRPage3)
    [crest125LRRRRRPage0,
     crest125LRRRRRPage1,
     crest125LRRRRRPage2]
def crest125LRRRRRTree : Tree 4 :=
  (Bits.readTree 3 0x30800018003c5060000a0075ea80001002d053)
def crest125LRRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] :=
  cover _ crest125LRRRRRList crest125LRRRRRTree _ (by decide +kernel)
theorem crest125LRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRRR
theorem crest125LRRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRRR
theorem crest125LRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x21b1,0x4362)] := by
  refine Covers.join 3 0x3289 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRRR
theorem crest125LR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x21b1,0x4362)] := by
  refine Covers.join 2 0x2ac6 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x21b1,0x4362)] 2 0x2ac6 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2ac6),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x21b1,0x4362)] 2 0x2ac6 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LRR
theorem crest125L : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x4362)] := by
  refine Covers.join 3 0x21b1 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125LR
def crest125RLLPage0 : Entry := .page
  ⟨⟨1,0,0x12719,0x2103,8,6,0x4be7,0x860e,0x12de⟩,Move.read,
  (Bits.readTree 7 0xa23e0618a30d400000030d4000000107680b71a30d400000030d4000000000f00249f0b38742eb9c61a800000061a80043242457ce433a9c46fa80000046fa80000020b153cf0ff021070900000107090280c0008600493e5d430c78219fe18df80000018df8017721e48c35008b80057c880000057c8809d80004300155cafaa30d4023d4011734000001173400000101061a80495a81d830000001d830000000021c007a11404e400927d6350c350095a182f798000002f7980000052d186a013049044ab00000044ab000000008700124f5f5430d4026716065c400000065c400000137030d4026a4c045420000004542000000011000124ebade30d4026eb60240600000024060000015f3186a013ca000d6e00000006ee000000008900030d5013d00061a502a4000c355040a00186a506d00030d45082e0061a8508d100c3505)⟩
def crest125RLLList : ℕ → Entry := fun _ => crest125RLLPage0
def crest125RLLTree : Tree 4 :=
  (.leaf 0)
def crest125RLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2ac6),(0x4362,0x6513)] :=
  cover _ crest125RLLList crest125RLLTree _ (by decide +kernel)
def crest125RLRLLLLPage0 : Entry := .page
  ⟨⟨1,0,0x10750,0x1d1d,48,18,0x26e6,0x8676,0xfe1⟩,Move.read,
  (Bits.readTree 8 0xbdda0c3500bdda00000064c000001061c61a800000061a8000000002140493e1760007483115061a800000061a800f6d033109bac86a078b411800000b411821ab04ad8c3500771c8c137800000c1378430904cb8c350087f7879f100000079f101d5e00044001e84a809e00249f2e618c35008d6606a7a8000006a7a815ac06a58c35008e210544080000054408051f800440016e32f1e0c35008f3b04b7b0000004b7b0000e07bd8c3500901e0482100000048210000007f68c350091278458c000000458c0000000044001312a809e0013d6280f800155cac24c61a8048de021698000002169800000226430d40249fc1008e000001008e0000000112004630b193186a01277b0770e000000770e000000008900219159878c3500953a036090000003609000000530861a804b7041839c000001839c0000000224006ddd404f8007a1140d7400927d6c8a30d402648809bc80000009bc8000001666186a0136c1037490000003749000000008900124f5b4f8c35009cd8814638000001463800000590861a804eca4071a800000071a8000000022400249d6bc630d4027a4201dc80000001dc800000176c186a01428f00d2000000006b8000000008900030d5013e00061a502a8000c355041200186a50b1f0030d450d3a0061a850dea00c3505)⟩
def crest125RLRLLLLList : ℕ → Entry := fun _ => crest125RLRLLLLPage0
def crest125RLRLLLLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2d05),(0x4362,0x543a)] :=
  cover _ crest125RLRLLLLList crest125RLRLLLLTree _ (by decide +kernel)
def crest125RLRLLLRLLPage0 : Entry := .page
  ⟨⟨0,0x4650,0xe75c,0x30f7,0xa131,0x805,0xe22,0x58fd,0x39b2⟩,Move.read,
  (Bits.readTree 6 0x458000f63061a800000061a80000002bc460d87830d400000030d4000000000f20249f0b52c2720e194a230d400000030d400a4f61c6e186a00fb6d186a000000186a0095990b0a061a804968461a800000061a80336d0371e186a012bed1311200000131120a3b70f6b461a804b778352a400000352a41551c0022800dbb94050000f425407d80124f963030c3500994f051e080000051e081ba2050c9186a01372d076d500000076d5006570008b002ab95bcee30d40271aa0af48000000af48000000011600493ebb93c61a804f1540b63c000000b63c00000376f0c3500a1db80af78000000af780000070ca186a014c9600e2a000000069f000000008b00061a50142000c35501f900186a5041e0030d4506f50061a8507a900c3505)⟩
def crest125RLRLLLRLLList : ℕ → Entry := fun _ => crest125RLRLLLRLLPage0
def crest125RLRLLLRLLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] :=
  cover _ crest125RLRLLLRLLList crest125RLRLLLRLLTree _ (by decide +kernel)
def crest125RLRLLLRLRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xe869,0x331e,0x5250,639,0x1b78,0x6ef2,0x22c1⟩,Move.read,
  (Bits.readTree 8 0x23d98c350000000c3500000004c00aa4e10d1630d400000030d40000000010c0249f0b5043835031e186181800000618180c5903ed861a803896461a800000061a80194f82fde30d4022c9030d400000030d4014f6e1e6a186a011f7b115980000011598054a508a6061a80487803e628000003e6281221c2437186a0124f10c697000000c697026300008a0033e1501400036ee501f5003d09502aa00493e59acc61a80499042d3c8000002d3c8069e827ea186a0127670a634000000a634010be0008a002f4d5a44061a804aa60244880000024488000000022800b7196bf3186a012c1808d7d0000008d7d000000bc3061a804d95c1da90000001da900000000228009eb14050000aae5738d186a0136c406ddf0000006ddf000000f8b061a804e14c160e400000160e40000000228007a114050000927d7f63186a013c67043ac00000043ac000000fc1461a80504580bdf0000000bdf0000000022800493d7f62186a014437022a700000022a7000000fd1461a80518d805e400000005e40000000022800249d7ef3186a0148bf00c420000000c42000000fd4061a8052664017bc00000017bc000003feb186a014be70056c00000002a7000000008a0001865014000030d501f600061a50362000c35504ce00186a509c80030d450d520061a850e0500c3505)⟩
def crest125RLRLLLRLRLList : ℕ → Entry := fun _ => crest125RLRLLLRLRLPage0
def crest125RLRLLLRLRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2d05,0x2f44),(0x4362,0x4bce)] :=
  cover _ crest125RLRLLLRLRLList crest125RLRLLLRLRLTree _ (by decide +kernel)
def crest125RLRLLLRLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xf050,0x314e,0x1218,12,0x2742,0x85f9,0x1250⟩,Move.read,
  (Bits.readTree 8 0x2f9d030d402f9d0000001420000005c9f18464186a01846400000000850124f85a2047ed85d428bfd7000000bfd38214d06fc1463f0e00a159d100000159c803f860b6e186a00f04414344000001434405a130bce186a010f5d0f403000000f4030482600088003d095013c00493e5e97186a011ab70a73a000000a73a0151e089c0c35008e47846e680000046e6800000494461a8047f3420fb40000020fb40000000224009eb1404f800aae5672230d40246100f3b4000000f3b400000151f186a0125a906f9a0000006f9a00000000890021915a9a8c350096b103368800000336880000063a461a804af1016a900000016a900000000224006ddd404f8007a1140aa000927d725e30d4025fe60922e000000922e0000018bf186a01338a0337a000000337a000000008900124f5c9b8c35009ad50129e800000129e800000640c61a804dafc065f000000065f0000000022400249d713230d40270d801aac0000001aac0000014619104e2e401a500001001a500000030af186a013ce0000020000000000000000008a0001865013500030d501ea00061a50354000c35504be00186a509b00030d450bcb0061a850c7c00c3505)⟩
def crest125RLRLLLRLRRLList : ℕ → Entry := fun _ => crest125RLRLLLRLRRLPage0
def crest125RLRLLLRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2d05,0x2e24),(0x4362,0x4bce)] :=
  cover _ crest125RLRLLLRLRRLList crest125RLRLLLRLRRLTree _ (by decide +kernel)
def crest125RLRLLLRLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x75b4,0xc459,0x15bf5,868,0x56b,0x7ef0,0x2996⟩,Move.read,
  (Bits.readTree 9 0x72a700000186a000000186a0000000a1ff00f2e186a000000186a0000000d1cf031fb186a000000186a00000000078013d625011c0155cc5fa3f04c52186a000000186a00000009c1b035c00c350000000c350000000003c807a122808e80927c2cce2807e1598c30d400000030d4009c4013bc571bc2edb061a800000061a80239f80021c0249f170445fec0351245c42c000005c42c259202f6030d402136430d400000030d401a8fc106c8c3500941089fd78000009fd785e8184a7e30d402502c2152400000215240edf013900c3500967c07fc30000007fc303f6980045001ab3ad16630d4025b681e3ce000001e3ce0d18814b80c350096ef8757500000075750300d0004500198ead4a430d40261781ba98000001ba9809d4c15740c350097d3068e680000068e681e78800450018cba80a000192d281560019f0a820c001b7728267001e84a82c180249f2d4d830d4025d0e141c400000141c400dc4169b8c350096dd84929000000492900000000450016e32dfda30d4025662102a600000102a60000000114005572bb848c350093e582f228000002f22800000004500124fac0f7186a012b7d033950000003395000000824c30d40264100338800000033880000012790c35009ce00063a800000063a80000041ba186a013bc00071100000003f4000000008b00030d5014100061a501f8000c35502af00186a505870030d450bea0061a850d4f00c3505)⟩
def crest125RLRLLLRLRRRLList : ℕ → Entry := fun _ => crest125RLRLLLRLRRRLPage0
def crest125RLRLLLRLRRRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLLLRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4798)] :=
  cover _ crest125RLRLLLRLRRRLList crest125RLRLLLRLRRRLTree _ (by decide +kernel)
def crest125RLRLLLRLRRRRPage0 : Entry := .page
  ⟨⟨1,0x4650,0xc791,0x683a,0xe6d7,0x7b4,0x1253,0x6770,0x33fd⟩,Move.read,
  (Bits.readTree 7 0x29b500355630d400000030d400000017bb104f83186a000000186a000000000790124f85bc030d400e7b030d400000030d4009c401b9c2eba217d1230d400000030d400f47e001100124f8bb49186a00eb82186a000000186a00bc5e0b3c061a80473c861a800000061a80396c039d4186a012beb14a820000014a820c9d00811c30d4024d34226c600000226c60f0441150461a804bce036cb80000036cb8156d00022c00cf854050800dbb9407e000f42540ab80124f964a30c350099b885375800000537581c0285422186a013550074df00000074df000000008b002ab95c3b430d40267620ad56000000ad56000000011600493eb92b461a804e9cc0bdd8000000bdd80000032b18c35009f8280b430000000b43000000674b186a0147d101190000000086c000000008b00061a50142000c35501f900186a5041e0030d4507ad0061a85091400c3505)⟩
def crest125RLRLLLRLRRRRPage1 : Entry := .page
  ⟨⟨1,0x2af8,0xaba9,0x7c55,0xbe75,825,0x1e8c,0x7309,0x2b7d⟩,Move.read,
  (Bits.readTree 8 0x30c280e2c461a800000061a80000003fa7c1c0b461a800000061a8000000001e00493e16b3133050b121186a000000186a006a340b5a186720d0a517b910000017b910672309a30c350085ab8c350000000c3500564d8646461a8048c204e208000004e20821e84376e30d40249601b70c000001b70c0818000112006ddca027c007a12a03e600927cbfc8186a0127ac0b95d000000b95d02aa8088bc61a804a2082a5f8000002a5f807e8c234d186a012a4009c560000009c56016f60008a002c3f50140002dc65912461a804b1702115c000002115c00000274d186a01305007acf0000007acf000000008a0027ac50140002ab95aa6c61a804c1c41aeb0000001aeb0000003383186a013065056bf00000056bf000000008a001e845014000249f581b430d40260f0084ce00000084ce00000104c861a804d7e00b858000000b858000000022c00493d60508c35009e1e80c5b0000000c5b0000004127186a013efc00be30000000be3000000830e30d402805400bfc0000000bc2000001eee186a01438b00412000000021000000000890001865014000030d501f700061a502ae000c355041c00186a509150030d450be80061a850c9a00c3505)⟩
def crest125RLRLLLRLRRRRList : ℕ → Entry :=
  Bits.lookupD (crest125RLRLLLRLRRRRPage1)
    [crest125RLRLLLRLRRRRPage0]
def crest125RLRLLLRLRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
def crest125RLRLLLRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4798,0x4bce)] :=
  cover _ crest125RLRLLLRLRRRRList crest125RLRLLLRLRRRRTree _ (by decide +kernel)
theorem crest125RLRLLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRLRRRR
theorem crest125RLRLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x2e24 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 2 0x2e24 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2d05,0x2e24),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 2 0x2e24 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRLRRR
theorem crest125RLRLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRLRR
theorem crest125RLRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRLR
def crest125RLRLLLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xfd73,0,0x52bb,0xa76,14,0x4d5c,0x3d9c⟩,Move.read,
  (Bits.readTree 7 0x1940308b400000308b400000180000000192c061a800000061a80000000021c0493e17458000002ee8461a800000061a8015cd8233800000104e8186a000000186a00a62b0d208000004b1c461a800000061a8037e58203e00000095a50919e800000919e85272048620000012b160fa4e000000fa4e08628099660000025c0c1a7c6000001a7c60dd04001160067c2a0284006ddca03f2007a12a055e00927cb4628000004c2a82c014000002c0141594c2b9800000099bc04b7e0000004b7e0233b800458016e32ddb600000137a406b630000006b63012b00008b002ab95db5000000275340966c000000966c000000011600493ebdfc4000004fcb409a780000009a78000003c56800000a2998090d000000090d0000007aad0000014c5c00def00000005fc000000008b00061a50142000c35501f900186a504d50030d4508660061a85091a00c3505)⟩
def crest125RLRLLLRRLList : ℕ → Entry := fun _ => crest125RLRLLLRRLPage0
def crest125RLRLLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLLLRRLList crest125RLRLLLRRLTree _ (by decide +kernel)
def crest125RLRLLLRRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xfabd,0,0x46e,0x526,0x7df,0x68f0,0x2378⟩,Move.read,
  (Bits.readTree 8 0x2c2ee30d402c2ee0000014680000015270b059800000b059800000004300927c2d2e000000752815a500000015a50000000bad000000ad501627f000001627f02d030008800927c5a3680000074288bfe8800000bfe883e998786400000470785ee88000005ee882dad825b50000011e7d108c000000108c0063910a9a0000004868438b440000038b4413b482d3900000123270d646000000d646049190b98c00000491282fc40000002fc400e4ac0022800c9694050000cf85407d800dbb940ab000f42540d840124f96fbc000001259c0ae01000000ae0102df50c4b40000049d2827a500000027a5008e600022800bd3572d600000127b50931a000000931a01c6c0d1ac000004a8881f7c0000001f7c001dec0022800b0fd4050000b71976130000012fcf06f8e0000006f8e000000008a002ab95fca8000004d88c1760c000001760c0000021b28000009c6b025cb80000025cb8000000045800f42280a080124fac3550000013c89039ed00000039ed00000086520000027fea04fd20000004fd2000000011600249eb0a100000051218056c800000056c8000002192000000a3060051c000000051c000000442100000149ef00ac000000004ff000000008b00030d5014200061a501f9000c355036700186a508620030d450ca40061a850e0b00c3505)⟩
def crest125RLRLLLRRRPage1 : Entry := .page
  ⟨⟨1,0x1f40,0xebcb,0x7a0,0,0x514,0xf39,0x6d3e,0x26ed⟩,Move.read,
  (Bits.readTree 9 0xab1e081c50ab1e0000004250000001e7d166fa00000166fa00000000870124f85e880000012d2630d400000030d4007366135c186a00deda170220000017022071c40e130c35008ac20c350000000c35005a6d0460e30d40239f22420000000242000fb8013d30c35008eaa87d870000007d87033bb0536a30d4023f141aaa4000001aaa40a18a001140067c2a0280006ddca03ec007a12a055600927cb64a8c35009023862b980000062b98239085ba830d4024362167480000016748075e000114005e9ab7a40c35009176853730000005373019998615830d40248da1287400000128740486a0011400587ea0280005b8cb91e0c3500933804331800000433180cd18681a30d4024e620f49c000000f49c01e5600114005264bae40c35009508834ea80000034ea80000000450013d6280fb00155caf3ea30d4025faa0b9e4000000b9e4000001068c61a804d66012c400000012c40000000022c007a114050400927d60c88c35009cc781cca8000001cca80000041ee186a013ca402e970000002e97000000839030d4027ce604c3e0000004c3e0000000116001e84a028400249eb06d461a80500c40741400000074140000020cf0c3500a0fd809d800000009d80000000045800493ac1f1186a0142de00e540000000e5400000083c630d402875a0134a000000134a0000000116000926b06f861a805132c013a000000013a00000020fd8c3500a28080142800000013a8000004249186a0145eb0029f000000013b000000008b0000c350142000186501f900030d5036700061a504d5000c35506fa00186a50d610030d4510ed0061a8511a000c3505)⟩
def crest125RLRLLLRRRList : ℕ → Entry :=
  Bits.lookupD (crest125RLRLLLRRRPage1)
    [crest125RLRLLLRRRPage0]
def crest125RLRLLLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
def crest125RLRLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLLLRRRList crest125RLRLLLRRRTree _ (by decide +kernel)
theorem crest125RLRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRRR
theorem crest125RLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLRR
theorem crest125RLRLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 2 0x2d05 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x4362,0x543a)] 2 0x2d05 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2d05),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x4362,0x543a)] 2 0x2d05 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLLR
def crest125RLRLLRLLPage0 : Entry := .page
  ⟨⟨1,0,0xd010,0x28b2,201,10,0x1b49,0x86b9,0x14c6⟩,Move.read,
  (Bits.readTree 10 0xac9309d118ac93000000460000001d93c561b061a80561b000000002140493e1653f067e60a69f800000a69f81e660680273f61b9a821b7e0000021b5203b5216f45e6203dfb03c398000003c398100a00021c0124f97c70c35008bdf0596200000059620166384330c35008d86840cb00000040cb005de0004400155cad318c35008e410380d000000380d0000805740c35009048033c980000033c980000000440010c8adcc8c3500920b82f7d0000002f7d0000006580c3500939f82cac0000002cac00000069e0c3500946002a7b8000002a7b8000000044000cf82809e000dbba80f8000f42281ac00124faec78c350095a882823000000282300000070b8c350096a1025d400000025d40000000044000b71af528c350097a58237a000000237a0000007000c33e89a35020c600000020c600000000440009eaa809e000aae2fbb0c35009a0281cbe8000001cbe800000485461a804d6d80b9f4000000b9f40000000224003d09404f400493d6a2a30d4026d56046a200000046a2000001543186a0138bf01cfb0000001cfb000000a9e0c35009ca900bae0000000bae00000000448003d02809f000493ad4c461a804e784046b400000046b4000002a3630d4027510017e600000017e60000000112000926b4e4186a013ba9006220000000622000000a8c8c35009df680181000000018080000054f861a804f03c0064800000006140000029b7186a013d4f000020000000000000000008a0000615013f0000c3501f4000186502a900030d5041300061a50632000c3550a6b00186a50f560030d4510bb0061a85115e00c3505)⟩
def crest125RLRLLRLLList : ℕ → Entry := fun _ => crest125RLRLLRLLPage0
def crest125RLRLLRLLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4362,0x4bce)] :=
  cover _ crest125RLRLLRLLList crest125RLRLLRLLTree _ (by decide +kernel)
def crest125RLRLLRLRPage0 : Entry := .page
  ⟨⟨1,0,0xfe74,0x2ccc,134,593,0x42e7,0x8d8c,0x1538⟩,Move.read,
  (Bits.readTree 8 0x183cb186a0183cb0000009200000017c0c61a800000061a8000000002180493e16fc0a39018ad030cc00000030cc00bda61d4452dc4338f44fc08000004fc080ba382230cea1e37e1b9c6000001b9c600000176e30d4020cd428cc40000028cc41091200110007a12a026a00927cba8830d4022a7c1b39c000001b39c084ac1d9230d4023166134f200000134f20109c1f5630d402389212bb60000012bb60289600110004f58a0278005572b172186a011c2f08a1c0000008a1c00bb809068c35008e8a03ed30000003ed3000a78004480118c2ca1061a8047cf41ded8000001ded800000261030d40242dc0e55e000000e55e0000000112004014a027c004322b328186a0124d806a930000006a93000000a718c350093c50304300000030430000000044800dbba809f000f422820900124fadd2c61a804a5901593c000001593c0000034ee30d40255ce0978600000097860000000112002ab8bc0d186a012cc6040cb00000040cb000000e010c3500976201a400000001a4000000000448007a12809f000927aefb461a804c23809ffc0000009ffc00000385c30d40264760415e000000415e000001c28186a0132d601a530000001a5300000000890007a05013e0009275e0e0c350099b7809f380000009f3800000701461a804d078035c000000035c0000000022400124d779630d4026a7200dc00000000dc0000001cfa186a0137dc00698000000034c00000000890001865013e00030d502a800061a504c7000c355079b00186a50df50030d4510090061a8510ba00c3505)⟩
def crest125RLRLLRLRPage1 : Entry := .page
  ⟨⟨1,0,0xea71,0x2e44,96,550,0x33cb,0x8852,0x16c0⟩,Move.read,
  (Bits.readTree 7 0xba0b8afd20ba0b800000496000000a4ea2f0d4000002f0d4000000010c0249f0b1a03f9a0bc551809b000001809b085d4080bd9506bb00734300000073430000704598bc1f07b8e885328000008532826288004400249f2dcc0c3500897804c200000004c2000bf387540c35008fbf03923800000392380000041fc61a8049aec17be40000017be40000000224007a11404f400927d67c230d40257080956400000095640000019f8186a012ead0342b000000342b000000008900124f5b788c32f899560138400000013840000006ce861a804cf800670c000000670c000000022400249d6d9630ca426a1e01b160000001b16000001c6d186a013c5800c590000000633000000008900030d5013e00061a502a8000c355041200186a5062f0030d4507900061a85084100c3505)⟩
def crest125RLRLLRLRList : ℕ → Entry :=
  Bits.lookupD (crest125RLRLLRLRPage1)
    [crest125RLRLLRLRPage0]
def crest125RLRLLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000caf1)
def crest125RLRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4bce,0x543a)] :=
  cover _ crest125RLRLLRLRList crest125RLRLLRLRTree _ (by decide +kernel)
theorem crest125RLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLRLR
def crest125RLRLLRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0xeaf2,0x3774,0x8711,0x681,0x3b6c,0x5dae,0x411f⟩,Move.read,
  (Bits.readTree 6 0xa8c3814de8c350000000c3500000006159415a4861a800000061a8000000001e40493e165344a2e4304c461a800000061a80209ac333630d401f0ec2794c000002794c0a50c13448c35008abf8b9e5800000b9e58555c0621630d4025b222242800000224281127a00114007a12a028000927cbf830c350097fa06407800000640782d2704874186a0131fe09995000000999503d1d0008b002ab95aa2e30d4026cc20c0ee000000c0ee000000011600493ebc87861a804f0e80c984000000c9840000039908c3500a11300bbc8000000bbc80000075ed186a014b4201307000000088f000000008b00061a50142000c35501f900186a5041d0030d45063e0061a8506f200c3505)⟩
def crest125RLRLLRRLPage1 : Entry := .page
  ⟨⟨1,0x1f40,0xe7cb,0x29be,0x1949,700,0x3d24,0x74a8,0x2d17⟩,Move.read,
  (Bits.readTree 9 0x44f62f1a8000002f1a80000018b00000035780c15e000000c15e000000004300927c2caf093920bab3186a000000186a00576c0d9c186a00d15c13fee0000013fee02fc709768c35007f648b029000000b02903d358581061a80479c4408780000040878174340022400f425404f80124f97c2a30d4023eae1c00a000001c00a092a01fc5186a0121280bc88000000bc88030cc00089002dc6589a861a80484d02b414000002b414097782387186a01222209e7a0000009e7a01b750008a002932592a861a8048d5423f9c0000023f9c042642638186a01237f08752000000875200b400008a002625501400027ac502ac002ab959e9c61a80491c41eaa0000001eaa000180293a186a0126930758e000000758e000000008a0023185aa7061a804a88c1b6ac000001b6ac00000002280086456e7e186a012e52063b600000063b6000000cce461a804c9481666800000166680000000228006ddd40500007a1140d8800927d787a186a0137ca047c200000047c200000083f830d402754c061ba00000061ba000000011600249eb0a2061a804f88008d580000008d580000021330c3500a02600c050000000c050000000045800493ac2bf186a0141ac011950000001195000000855630d4028542017b600000017b60000000116000926b09d061a8050fd001838000000183800000215b0c3500a22a8017c000000017c00000043ab186a01457f002c00000000157000000008b0000c350142000186501f900030d5036700061a504d5000c355064200186a50e120030d4510300061a8510e300c3505)⟩
def crest125RLRLLRRLList : ℕ → Entry :=
  Bits.lookupD (crest125RLRLLRRLPage1)
    [crest125RLRLLRRLPage0]
def crest125RLRLLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000caf1)
def crest125RLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] :=
  cover _ crest125RLRLLRRLList crest125RLRLLRRLTree _ (by decide +kernel)
def crest125RLRLLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xfac1,3,0x306f,0xa6b,0x210f,0x51a2,0x47a8⟩,Move.read,
  (Bits.readTree 6 0x47245d19c000005d19c0000032c80000028a08c350000000c350000000004380927c2e0c888b8053118c350000000c3500426807f1c61a803e03c5e9cc000005e9cc2c12c2e55186a011ea516c480000016c480d1f90e6cc61a804b8183e3b0000003e3b020adc0022800f425405000124f964bf8c3500981205bdc0000005bdc02d3105424186a0131f108a250000008a2503c750008b002ab95c4bc30d4026ce40a832000000a832000000011600493ebe4b461a80501540b054000000b054000003d0e0c3500a2fd80a400000000a400000007c96186a014d7d0113c00000007a5000000008b00061a50142000c35501f900186a5041e0030d45063f0061a8506f300c3505)⟩
def crest125RLRLLRRRLList : ℕ → Entry := fun _ => crest125RLRLLRRRLPage0
def crest125RLRLLRRRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLLRRRLList crest125RLRLLRRRLTree _ (by decide +kernel)
def crest125RLRLLRRRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xe22f,0x113b,0,0x5b6,0x1e1d,0x6d28,0x2d58⟩,Move.read,
  (Bits.readTree 8 0x1535b082051535b00000093800000062942c556000002c556000000010e0249f0b9f400000297f0616f400000616f414908211a30d401b698267aa00000267aa09c4016bf186a0104231517a000001517a09c5d0d890c35008fdb0714b000000714b029a280044801e84a809f00249f2c7fc30d402418a189b400000189b4084fa13058c35009127851f380000051f3815a1800450016e32d1e230d402462a12a7e0000012a7e0418215240c3500921884431000000443100bb3000450014992d7b430d40249540fca4000000fca4020f216af8c350093028389a800000389a8022e80045001312a80a00013d62815600155cadd7830d402534e0ceb2000000ceb20000019578c350096a102f498000002f4980000000450010c8aed6830d40267e60a07a000000a07a0000000114003d08a03ec00493eb05f461a804e1040f5e4000000f5e40000020a28c35009e6b8154980000015498000000045800927ac1c9186a013f7a01ea40000001ea4000000835c30d402828a0299c000000299c000000011600124eb058c61a8050e5802b280000002b280000020e30c3500a2188029b000000029b0000004250186a01464e0053c0000000286000000008b0001865014200030d501f900061a50367000c35504d500186a50b3b0030d450d5a0061a850e0d00c3505)⟩
def crest125RLRLLRRRRPage1 : Entry := .page
  ⟨⟨1,0x2af8,0xb0f4,0x16c0,211,0x47c,0xde4,0x60a5,0x3f5f⟩,Move.read,
  (Bits.readTree 9 0x4bf2c209c44bf2c000003c70000003509136d800000136d800000000860124f8587e00000169622819800000281980d7a016f9a0e4320da7d000000d94a000000c34186a0109f30e2e8000000e2e80661f0008800493e599d0c3500927a053210000005321020710585461a804a0b421e980000021e980a2882fd230d40252320f3d8000000f3d8039ac18a5186a012a1f06e220000006e220129e000890026255013e0027ac501f3002ab95ce70c350095118341c800000341c8066c0684461a804ae74188540000018854019c000224008f6d74f630d402588a0b85c000000b85c000001ad2186a012de905a360000005a3600000000890022545013e0023185dae0c3500974982b870000002b87000000718861a804c2e014c840000014c840000000224008029404f80086457b3830d40264cc09e3e0000009e3e000001d311863d137a104b5c0000004b5c0000000089001cfd5804c61a804db181120c000001120c0000000228006ddd407d0007a11418c800927d6434186a01374203c320000003c32000000a62c61a804de280cf0c000000cf0c0000000228005571701e186a0138bf024e700000024e7000000008a00124f580f630d402772e0262a000000262a00000103d461a804f970024a800000024a80000020a00c35009fc28023a800000023a80000041a2186a0141ce003ec00000001df000000008b0001865014200030d501f900061a502b0000c35504d200186a50e040030d450f5d0061a85101000c3505)⟩
def crest125RLRLLRRRRList : ℕ → Entry :=
  Bits.lookupD (crest125RLRLLRRRRPage1)
    [crest125RLRLLRRRRPage0]
def crest125RLRLLRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
def crest125RLRLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLLRRRRList crest125RLRLLRRRRTree _ (by decide +kernel)
theorem crest125RLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLRRRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLRRRR
theorem crest125RLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLRRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLRRR
theorem crest125RLRLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 2 0x2d05 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 2 0x2d05 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 2 0x2d05 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLRR
theorem crest125RLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLLR
def crest125RLRLRLLPage0 : Entry := .page
  ⟨⟨1,0,0x10696,0x2898,0,112,0x333b,0x8384,0x1469⟩,Move.read,
  (Bits.readTree 6 0xc2d70c3500c2d700000058c0000016c8461a800000061a8000000002140493e172814b542f5c861a800000061a80095b03620ad160640c8b3e5800000b3e5816dc86e0178ad0fce90d708000000d7080145c0008700493e599f186a0118af09bcb0000009bcb000000c6a186a01242c07eb40000007eb4000000e9e186a0128a70683700000068370000000088001e845013c00249f58f90c3500966d8290e000000290e0000005e9061a804c05c0e90c000000e90c000000022400493d73bc30d4026aba03e800000003e80000001c16186a0141a7019f10000000d24000000008900061a5013e000c35502a800186a504c40030d45062a0061a8506da00c3505)⟩
def crest125RLRLRLLList : ℕ → Entry := fun _ => crest125RLRLRLLPage0
def crest125RLRLRLLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2ac6,0x2d05),(0x4362,0x543a)] :=
  cover _ crest125RLRLRLLList crest125RLRLRLLTree _ (by decide +kernel)
def crest125RLRLRLRLLLPage0 : Entry := .page
  ⟨⟨1,0,0xda3b,0x556c,0x4c6a,987,0x1f98,0x81ca,0x131d⟩,Move.read,
  (Bits.readTree 8 0x29e20ba2430d400000030d400000017d5c2439461a800000061a8000000001dc0493e160f0e5480a36416ed20000016ed2000000a862289e1789830cbc0000030cbc08e2c0010e0124f8b57a2d3f81b3b22f088000002f088082601e5830d401f0e430d400000030d4010d9c113d186a011007120280000012028054f009510c350089ff865f100000065f10117a00044801b772809f001e84a80f900249f2d31461a8046c1c2ad18000002ad18039a02c8830d4023930133f400000133f40000016f5186a011e5a0951800000095180000000089002c3f5013e002dc65bc18c3500905c846870000004687000000650461a8048d1020c480000020c480000000224009eb1404f800aae576a430d4024ab00f1ce000000f1ce000001dcf186a0126fd06e910000006e9100000000890021915f3d8c350094be03225000000322500000079dc61a804b010167b400000167b40000000224006ddd404f8007a1140aa000927d7ce430d4025bf809ec80000009ec8000001e6b186a012f93044b500000044b5000000008900155c5f2a8c3500988a01d0b8000001d0b800000788061a804cb1c0be9c000000be9c0000000224003d09404f800493d7bbe30d4026870049980000004998000001da0186a01358e01943000000194300000000890009275efc8c35009b31009360000000936000000778c61a804db74031b800000031b8000000022400124d7ba030d402706c00ef40000000dc6000001e60186a013a750064b000000032600000000890001865013e00030d502a800061a50412000c35506e600186a50d430030d4510150061a85117a00c3505)⟩
def crest125RLRLRLRLLLList : ℕ → Entry := fun _ => crest125RLRLRLRLLLPage0
def crest125RLRLRLRLLLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2d05,0x2f44),(0x4362,0x4bce)] :=
  cover _ crest125RLRLRLRLLLList crest125RLRLRLRLLLTree _ (by decide +kernel)
def crest125RLRLRLRLLRLPage0 : Entry := .page
  ⟨⟨1,0,0xecda,0x4791,0x24df,53,0x3641,0x84cd,0x14e3⟩,Move.read,
  (Bits.readTree 7 0x1e088c350000000c35000000054301122a30d400000030d4000000000ec0249f0b160beda0c0cf186a000000186a00351c08a116b010cd101652300000165230282d0f861a803dda039930000003993000000302861a8041838438ac00000438ac1579c0022000f425404d80124f978b461a80453302d8c8000002d8c8071dc3eb461a8046dc8239bc00000239bc000000022000aae563ce30d40242060f25c000000f25c00000153f186a0124e5062f200000062f20000000089001e845013e00249f5d2e0c350094118266a000000266a0000006fc461a804b1980d7dc000000d7dc000000022400493d766630d402635a03a3e0000003a3e00000146830d40268d001c0c0000001c0c000001d7a186a0138f900d4e000000069f000000008900030d5013d00061a501f2000c355035c00186a5062e0030d4508440061a8508f500c3505)⟩
def crest125RLRLRLRLLRLList : ℕ → Entry := fun _ => crest125RLRLRLRLLRLPage0
def crest125RLRLRLRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2d05,0x2e24),(0x4362,0x4bce)] :=
  cover _ crest125RLRLRLRLLRLList crest125RLRLRLRLLRLTree _ (by decide +kernel)
def crest125RLRLRLRLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xa12e,0x9e79,0xb3cc,60,0x2668,0x8e45,0x1633⟩,Move.read,
  (Bits.readTree 7 0x359ac0864061a800000061a80000003b80418acc61a800000061a8000000001e00493e16103a1733030d400000030d40042321f113bb40b802184300000018430054b00008500927c5b1e2d6141c30c2e056000002e05608bf61bf0c34e074d78721180000072098001a05268c350082488723b000000723b0140d80044001e84a809d00249f2e340c35008a278524480000052448005506de8c35008e78847fd00000047fd000000004400155cafdf0c3500917083d560000003d560000004b4c61a80498981913c000001913c0000000224007a11404f400927d6f6c30d4024e64099e800000099e80000019bc186a012aeb0366d000000366d000000008900124f5cfb0c350097948142c000000142c000000672461a804c03406e340000006e34000000022400249d72aa30d402638801ce60000001ce6000001a84186a01391500af200000005e2000000008900030d5013e00061a502a8000c355041200186a506e30030d4508fc0061a850a5200c3505)⟩
def crest125RLRLRLRLLRRLList : ℕ → Entry := fun _ => crest125RLRLRLRLLRRLPage0
def crest125RLRLRLRLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4798)] :=
  cover _ crest125RLRLRLRLLRRLList crest125RLRLRLRLLRRLTree _ (by decide +kernel)
def crest125RLRLRLRLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xd5e7,0x45e3,0x246c,0x61d,0x264f,0x8212,0x194d⟩,Move.read,
  (Bits.readTree 9 0x31ea2f9f4000002f9f4000001e20000008ba6182d900000182d900000000850124f85c9c309602e4b46103000000610300feb432045b5343151c5bfd8000005bfd8139c43e1c61a803b5a0521ac00000521ac186b43ebc61a8042e583881000000388100ea440022000f425404f00124f9681230d4022c6217b660000017b6604794156e186a01179b0acd5000000acd5017f40af08c35008c4c84e678000004e67806088004480161fa809f0016e32d9e861a8046644241f400000241f400ca02e1630d40236d8112b000000112b00000000112005264b80e186a011c1b0867a000000867a000000c3a8c35008e6304207000000420700000000448013742e33061a80477742064400000206440000032f230d4023bda1029000000102900000000112004ac4a027c004c4aa0550004f58a0824005572b964186a01201207aa00000007aa0000000d1f0c350090e783ad30000003ad3000000004480118c2ecf061a8048d101c280000001c28000000388a30d40249bc0d72a000000d72a0000000112004014a027c004322bd5a186a01269c066810000006681000000ed88c350094f682f748000002f748000000044800e7eafc9461a804ae641617800000161780000000224006ddd407cc007a114131c00927d612f186a012f4c04e600000004e60000000842c61a804c794112040000011204000000022800557160e0186a01342303a580000003a58000000840861a804daa00d06c000000d06c0000020eb186a01377c02ed90000002ed9000000008a000dbb50140000f42501f600124f583a461a804e0780a4b4000000a4b40000020e7186a0138af023770000002377000000008a000aae5838c61a804e4c0076d400000076d40000020dc186a0139a9017ec00000017ec000000008a0007a0501400009275834061a804e8800485400000048540000020b9186a013ab100c330000000c33000000008a000493583b061a804ec540240000000024000000020e0186a013b4b006090000000609000000008a0002495837c61a804ef7c00e0c0000000d1c000002173186a013d20002f8000000017f000000008a0000c350140000186502ac00030d5041800061a506f0000c3550a7e00186a515ce0030d4517ea0061a85189c00c3505)⟩
def crest125RLRLRLRLLRRRList : ℕ → Entry := fun _ => crest125RLRLRLRLLRRRPage0
def crest125RLRLRLRLLRRRTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4798,0x4bce)] :=
  cover _ crest125RLRLRLRLLRRRList crest125RLRLRLRLLRRRTree _ (by decide +kernel)
theorem crest125RLRLRLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRLLRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRLLRRR
theorem crest125RLRLRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x2e24 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 2 0x2e24 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2d05,0x2e24),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 2 0x2e24 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2e24,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRLLRR
theorem crest125RLRLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRLLR
def crest125RLRLRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0xfc97,0x5ad0,0x2d4b,352,0x54d7,0x7eb8,0x1724⟩,Move.read,
  (Bits.readTree 9 0x42c34055b061a800000061a8000000245a00669e30d400000030d400000019211f2b05423186a000000186a0000000008500f4245012a0124f85dac409b823c8c61a800000061a80000003ef116c30c233186a000000186a0016290008600927c58d3167680ced11825e000001825e02e350ca5186a00e4a2186a000000186a006d4b0c7a186a0104421036a000001036a0374d00088003d095013c00493e5e73186a0117020c1a8000000c1a80176608860c35008d2f0527680000052768000004a4061a80470d027550000002755000000263630d4023c4612f0a0000012f0a0000000112004c4aa027c004f58a03e6005572b3ca186a011fa0091a500000091a5000000a3f8c350090a6845df00000045df000000004480118c2d21861a804951820744000002074400000002240086456a8830d40257c60ec2e000000ec2e00000176f186a012e6606afd0000006afd0000000089001b775013e001e845035d00249f5d1a8c3500984682fc90000002fc9000000776461a804c96014f280000014f280000000224005571627e186a0133db04794000000479400000088a861a804daa00ebf8000000ebf80000000228003d094050000493d6214186a01391a02ce00000002ce000000087a061a804ee1807a280000007a28000000022800249d6247186a013d1901669000000166900000088bc61a804f85403c700000003c70000000022800124d6267186a01402000a0500000008ca00000089e061a8050014012d800000010f000000238b186a0141400038600000001c2000000008a0000c350140000186501f600030d5036200061a504ce000c35507a400186a50e000030d45101c0061a85118000c3505)⟩
def crest125RLRLRLRLRList : ℕ → Entry := fun _ => crest125RLRLRLRLRPage0
def crest125RLRLRLRLRTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] :=
  cover _ crest125RLRLRLRLRList crest125RLRLRLRLRTree _ (by decide +kernel)
theorem crest125RLRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRLR
def crest125RLRLRLRRLLPage0 : Entry := .page
  ⟨⟨1,0,0xe6fd,0x2415,0x54c,0xb30,0x1178,0x7548,0x1946⟩,Move.read,
  (Bits.readTree 8 0xb5aa0c3500b5aa00000050c000000392417e8e186a017e8e00000000870124f8586a0585036099d1800000998f00000076c0afbc0c682168070000016807032150008700927c5cbe1505a0e045176ca00000176ca04d47080b0c350081ac0c350000000c35005156849ec61a8044fc8419680000041968126ec29be30d4022bec1bec8000001bec806786159f186a0118320b970000000b97001bb9000890033e15013e0036ee501f3003d09502a800493e5b938c35008c9b85638800000563880a1785e5861a8046b18270ac00000270ac0235c0022400bd35705a30d402383e1207a000001207a0000018d9186a011dbf08bad0000008bad0000000089002c3f5013e002dc65cca8c35008fa7043890000004389000000696461a80483cc209c800000209c8000000022400a4c9765030d402452a0fb92000000fb92000001c06186a01243d07918000000791800000000890026255013e0027ac502a8002ab95e4f0c3500936f0389c000000389c0000007ab861a804a89419e600000019e600000000224008645605c186a012f55057920000005792000000008a001e84501f400249f58bc061a804d77810dc00000010dc000000228f186a0139db02f480000002f48000000008a00124f58be061a804f1640895c000000895c0000022c0186a013dcb0178c000000178c000000008a0009275898c61a804ff5c03120000000312000000238a186a01454a00c340000000613000000008a00030d5014000061a502ac000c355041800186a50be00030d450f680061a8510c400c3505)⟩
def crest125RLRLRLRRLLList : ℕ → Entry := fun _ => crest125RLRLRLRRLLPage0
def crest125RLRLRLRRLLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLRLRRLLList crest125RLRLRLRRLLTree _ (by decide +kernel)
def crest125RLRLRLRRLRPage0 : Entry := .page
  ⟨⟨1,0,0xf744,0x28d1,3,914,0x280a,0x81af,0x1539⟩,Move.read,
  (Bits.readTree 7 0x17545186a017545000000ca80000010d846109861a806109800000002180493e168104bb40c0fe184d500000184d503e200b0b174cd0c8f01478200000147800306d0ea430d281fdee1aff0000001aff0000041e2830d4021d8e1e96c000001e96c092fe00110007a12a027600927cb25b186a011aa20a79c000000a79c016710a890c35008eee043508000004350800000004480155cadf9061a80490701c9b0000001c9b000000378630d40253f20bad0000000bad00000000112003d08a027c00493ebe22186a012dd5047cf00000047cf000000ed80c350098e68193e000000193e0000000044800927af37c61a804d87806dfc0000006dfc000003b2030d4026e1a01a160000001a16000001f0a186a013c4900d4c000000069c000000008900030d5013e00061a501f3000c355035d00186a506310030d45084c0061a8508fe00c3505)⟩
def crest125RLRLRLRRLRPage1 : Entry := .page
  ⟨⟨1,0,0xefff,0x2c48,17,0x11bb,0x2f29,0x74dd,0x207a⟩,Move.read,
  (Bits.readTree 9 0x17c3e186a017c3e000000ea8000000ab1e30d400000030d40000000010e0249f0bbf01d9903077461a800000061a801147c23322a37a1b6aa2e15c000002e15c09fe61558186a00fdda1709200000170920802d0c278c350088d88a081000000a08103ba10697061a804500839ba40000039ba40e69c0022400dbb9404f800f425407cc0124f97bd430d4022bf4188f000000188f0047ea1fd61869f117620b2ab000000b2ab0175c082d061a8046084293b800000293b8038cc0022800b0fd404fc00b7196186186a0118ec09425000000942500087089ac61a8046aa423ad00000023ad0000000022800a4c9636f186a011c3c0899f000000899f000000924861a8047684212240000021224000080022800989540500009eb140ab000aae5659c186a011f9a07f560000007f560000009b3861a80485281e888000001e8880000000228008c616783186a01241d070b800000070b8000000008a0021915a70461a804a4dc198c000000198c0000002cc6186a012d9c05bca0000005bca000000008a001b7750140001e845036200249f5b1e461a804e59c126e800000126e8000002ce1186a013fbf03beb0000003beb000000b2a861a80506040c494000000c4940000000228003d094050000493d6c80186a0142f3025a400000025a4000000b15c61a80511600668c000000668c000000022800249d6cba186a014538012b000000012b0000000b28c61a80516f0032700000003270000000022800124d6c68186a0146bc006710000000671000000b2c061a8051b2000c9c0000000c9c000002d6a186a014820003290000000196000000008a0000c350140000186501f600030d5036200061a504ce000c35506f000186a50f760030d45124a0061a8512fd00c3505)⟩
def crest125RLRLRLRRLRList : ℕ → Entry :=
  Bits.lookupD (crest125RLRLRLRRLRPage1)
    [crest125RLRLRLRRLRPage0]
def crest125RLRLRLRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002e243)
def crest125RLRLRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLRLRRLRList crest125RLRLRLRRLRTree _ (by decide +kernel)
theorem crest125RLRLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRRLR
def crest125RLRLRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x100bd,0x2fc1,0,0x10b0,0x3712,0x77d6,0x1d87⟩,Move.read,
  (Bits.readTree 9 0x105e0c350000000c3500000007400aa28193f861a800000061a8000000002140493e175704b8284c530bd5e800000bd5e8000005c50732385ca58c350000000c350011c98004400493e2c91c568c8348f861a800000061a80156bc2e2a30d401e87e30d400000030d4010b6018be186a01116414bf00000014bf007cf00d928c35008a1f0788000000078800212600044801b772809f001e84a80f980249f2fbcc61a804598032dd00000032dd00a824211a186a0117a30b885000000b88501c630885061a80460ec29d440000029d4403dbc0022800b0fd4050000b7196315186a01198c09c7e0000009c7e008ba0903861a8046cbc243dc00000243dc000000022800a4c9653b186a011ca008bc60000008bc600000099d861a80478cc21a400000021a40000000022800989540500009eb140ab000aae56748186a01210b07da90000007da9000000a88c61a804918c1cbb4000001cbb400000002280086456ca1186a012991060d700000060d7000000008a001e84501f600249f5b80061a804c600130cc00000130cc000002e3f186a01364a03ec60000003ec6000000b79461a804e2f00cfc8000000cfc80000000228003d094050000493d6dbc186a013ae5027c100000027c1000000b65461a804f41c06c280000006c28000000022800249d6dec186a013e63013d400000013d4000000b75c61a804fd1c035780000003578000000022800124d6de1186a0141050083c000000077c000000b8f861a80506240147c00000010d4000002048186a0142a40034a00000001a4000000008a0000c350140000186501f600030d5036200061a504ce000c35506f000186a50e0b0030d4510df0061a85124600c3505)⟩
def crest125RLRLRLRRRList : ℕ → Entry := fun _ => crest125RLRLRLRRRPage0
def crest125RLRLRLRRRTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLRLRRRList crest125RLRLRLRRRTree _ (by decide +kernel)
theorem crest125RLRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRRR
theorem crest125RLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLRR
theorem crest125RLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 2 0x2d05 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x4362,0x543a)] 2 0x2d05 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2ac6,0x2d05),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x4362,0x543a)] 2 0x2d05 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2d05,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRLR
def crest125RLRLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xebce,0x3518,40,105,0x3cb7,0x88a9,0x17f8⟩,Move.read,
  (Bits.readTree 8 0x2f88030d402f880000001c1000000581f18232186a01823200000000850124f85c4064e10b4eb186a000000186a00720c0d182530c8ea0f08c000000f06d000420e782f61e1e8ac22bd20000022bd2099220010e00927cb24630d402239e139a000000139a00254a166c30d4023ee60f250000000f2500000018c230d4024d480c9bc000000c9bc0000000110003d08a027800493ebcb030d402591c09ec00000009ec000000126e186a01300f0377b000000377b000000008900124f5d228c350099fa00ec00000000ec0000000418061a384d86003a100000003a100000037bc30d4026eea010cc0000000f3800000186271360800003000000000000000000790001865012e00030d501e300061a50298000c355040100186a5061d0030d45077c0061a85082c00c3505)⟩
def crest125RLRLRRLList : ℕ → Entry := fun _ => crest125RLRLRRLPage0
def crest125RLRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4362,0x543a)] :=
  cover _ crest125RLRLRRLList crest125RLRLRRLTree _ (by decide +kernel)
def crest125RLRLRRRLLLLPage0 : Entry := .page
  ⟨⟨1,0,0xc83e,0x4820,0x24b9,96,0x21e2,0x89a9,0x176a⟩,Move.read,
  (Bits.readTree 7 0x2f4c5b0dc000005b0dc000002d34840030ad578453c0ad4a800000003b80927c2fa133be17c8a30d400000030d400f5f21e17ea90cc1f0e1ac000000e1ac00012088a182460f2520ef58000000ef580452c0008800493e5b2a186a01128608ee50000008ee501a120e5f186a011ec106b070000006b0700000082b8c350092ab82c0e0000002c0e0000000044800f422809e80124fad06c61a804a2e011260000001126000000338430d402568a05f1e0000005f1e000000011200249eb913186a013096019ae00000019ae00000092a30d0e2641e017740000c01774000001b1d186a01380400b9e00000005d5000000008900030d5013c00061a501f1000c355035b00186a505780030d4506d90061a85078700c3505)⟩
def crest125RLRLRRRLLLLList : ℕ → Entry := fun _ => crest125RLRLRRRLLLLPage0
def crest125RLRLRRRLLLLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRRRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2d05,0x2e24),(0x4362,0x4bce)] :=
  cover _ crest125RLRLRRRLLLLList crest125RLRLRRRLLLLTree _ (by decide +kernel)
def crest125RLRLRRRLLLRLPage0 : Entry := .page
  ⟨⟨1,0,0x4301,0xe57e,0x120f1,0x952,0xe97,0x7c46,0x24e7⟩,Move.read,
  (Bits.readTree 9 0x19bd00000030d400000030d40000001046c0155b186a000000186a004e20000790124f85906d83eec8c350000000c3500271004f9702e05461a800000061a8020d00001e40249f16ea16ac90cb4c158ac00000158ac06a6209ec2fd721d09e22fce0000022fce079ec1bdc61a803dfc861a800000061a803eaa034e8c35007f928721e800000721e81f3780043801b772809d001e84a80f680249f2ed1186a010b990ba4a000000ba4a019550f0230d4020da413c5e0000013c5e0008c0010e005b8cbe6861a804375024f200000024f20000003e50c350089ed044c100000044c100000000438013d62809d00155cac180c35008c500404c000000404c00000043d0c35008cd283d6d0000003d6d000000004400118c2c670c35008d4283a9c0000003a9c0000004900c35008e060380e000000380e00000000440010052809e0010c8accb0c35008e1f0353080000035308000004da8c35008e110349680000034930000000044000e7ead670c35008d3282e8b0000002e8b0000000044000dbba80f8000f422826000124faddd8c35008f9502a2d8000002a2d80000069c0c3500909f8251a800000251a8000000044000aae2fb40c350090f081fd20000001fd20000004ba061a8047f7c0cff8000000cff80000000224003d09404f400493d710c30d40237e404ed80000004ed8000001db71859f1227b01a9f0000001a9f00000000890009275ecd0c2b80923b0072880000007028000007658615b049bc801c840000001c0800000246a30ac025448007f200000007800000018b51857e12b21001d7000000011100000000890000c35013e000186501f300030d502a800061a50412000c35506e300186a50e9b0030d4511660061a8512b000c3505)⟩
def crest125RLRLRRRLLLRLList : ℕ → Entry := fun _ => crest125RLRLRRRLLLRLPage0
def crest125RLRLRRRLLLRLTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRRRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2e24,0x2f44),(0x4362,0x4798)] :=
  cover _ crest125RLRLRRRLLLRLList crest125RLRLRRRLLLRLTree _ (by decide +kernel)
def crest125RLRLRRRLLLRRPage0 : Entry := .page
  ⟨⟨1,0,0xba81,0x47d0,0x23ee,0x686,0x1825,0x810d,0x1d02⟩,Move.read,
  (Bits.readTree 9 0x1546000002652c00000256fc00000101806c440b8285f63461a805f6340dac00021c0493e17ec12a9a187e6304b200000304b21021814b62c1041a0e02621800000262180793c1d0030d401c5262614600000261460c3ec1b2030d4020df01d3b8000001d3b80a52400110007a12a027800927cb08a186a0114470bd8a000000bd8a037e308a58c35008a9e04ff38000004ff3811ae000448016e32cbf061a804543425278000002527806ffc26fc30d4022b1e10eba0000010eba0234e00112005264b42e186a01165c08008000000800800b4e0a340c35008b8483d540000003d54003a2800448013742d2c461a8045e301d664000001d66400cb42a0830d40230060e28c000000e28c0000000112004ac4a027c004c4aa0550004f58a0824005572b560186a0118a006f110000006f11000000ad18c35008ce083672800000367280005000448011edad7bc61a8046af41aa88000001aa88000002cbe30d40236720d0da000000d0da00000001120044a8a027c004630b6bc186a011c10066310000006631000000b930c35008e63831fb00000031fb0000000044801066adc0861a8047ca417ffc0000017ffc0000000224008029407cc0086456e7e30d40245980b6f4000000b6f40000017f7186a0124f70571b000000571b0000000089001cfd5c430c350093a1027e000000027e00000000044800dbba80f9800f422837300124faedf861a804a19011b500000011b50000003ed430d402524407b500000007b500000000112002ab8bf5f186a012b45034610000003461000000faa8c3500968381535800000153580000000448007a12809f000927afd0461a804ba50081280000008128000003e3630d402600002bfe0000002bfe000000011200124ebf6e186a0130fa010140000001014000000fac8c350098be8056c800000056c8000000044800249afcd061a804ca80018080000001710000002003186a01353e0054700000002a9000000008a0001865013f00030d502a900061a50413000c35506e700186a513a10030d4515bd0061a85166e00c3505)⟩
def crest125RLRLRRRLLLRRList : ℕ → Entry := fun _ => crest125RLRLRRRLLLRRPage0
def crest125RLRLRRRLLLRRTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRRRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2e24,0x2f44),(0x4798,0x4bce)] :=
  cover _ crest125RLRLRRRLLLRRList crest125RLRLRRRLLLRRTree _ (by decide +kernel)
theorem crest125RLRLRRRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2e24,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2e24,0x2f44),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2e24,0x2f44),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2e24,0x2f44),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2e24,0x2f44),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRLLLRR
theorem crest125RLRLRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x2e24 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2d05,0x2f44),(0x4362,0x4bce)] 2 0x2e24 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2d05,0x2e24),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2d05,0x2f44),(0x4362,0x4bce)] 2 0x2e24 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2e24,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRLLLR
def crest125RLRLRRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0x9343,0x6662,0x4bb2,0x434,0x1a09,0x8b62,0x204b⟩,Move.read,
  (Bits.readTree 8 0xdba0000004a80c00000490cc0000032090a5481662a000001662a00000000760124f85ce460c925170020000017002083400c9a2bc9c1924e22eb80000022eb4088721b145ff183c8183c6a8000003c6a813bb40021c0124f97fe8c35008a44053998000005399814a084570c35008bc983ccb8000003ccb8047b0004400155cad700c35008c5e8356f000000356f0000f85b90c35008e128313a800000313a80000000440010c8ae3a8c35008f8802ebf8000002ebf80000066c0c3500905e82c998000002c998000000044000e7eaea10c3500913482a6b0000002a6b0000006c40c350092510283080000028308000000044000cf82809e000dbba8152000f422820600124faec48c350093d3025cd80000025cd8000006f58c350094c90236b000000236b0000000044000b71af4f8c3500955e8210200000021020000007a28c3500962501e960000001e9600000000440009eaa809e000aae2ff88c350096f901c230000001c2300000042d461a804be900cd6c000000cd6c0000000224004321625830d40262200546000000054600000000112001e84a03e400249eb5ce186a0130e601ff90000001ff9000000e5a8c3500987a80ad00000000ad00000000044800493af3d861a804ca9c03fa00000003fa00000025b461a804ca8c02ac40000002ac4000000022000124d795230d402694e00afa0000000afa000001d25186a013857004b5000000026b00000000890001865013e00030d502a700061a50411000c35508ff00186a50e9e0030d4510040061a8510a800c3505)⟩
def crest125RLRLRRRLLRList : ℕ → Entry := fun _ => crest125RLRLRRRLLRPage0
def crest125RLRLRRRLLRTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] :=
  cover _ crest125RLRLRRRLLRList crest125RLRLRRRLLRTree _ (by decide +kernel)
theorem crest125RLRLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRLLR
def crest125RLRLRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x9c9f,0x7de1,0x5f8d,0x680,0x298f,0x87ee,0x21eb⟩,Move.read,
  (Bits.readTree 8 0x98ec1ed0061a800000061a80000002548c229d45c494000005c47800000001e00493e16361dea8169fe30d400000030d400fcaa1a1056f1035e0052dd00000052dd012378278c5e6f039d7c5656c000005656c1cb0c26f861a803fb0043c1c0000043c1c196400022000f425404f00124f969ac61a8043b942ce50000002ce500a7642d5461a8044ce0219700000021970032180022000aae5719461a8046c2c1cc24000001cc2400000340061a8047b941a984000001a9840000000220008645775061a80489041863c000001863c000003bc861a804946c1621c000001621c0000000220006ddd404f0007a1140a9000927d60f030d4024ed809e740000009e74000001297186a012918045440000004544000000008900155c5acb8c3500950081d190000001d1900000067c861a804aa0c0bbc4000000bbc40000000224003d09404f800493d6095186a012ac30237f000000237f000000862c61a804b37c060900000006090000000022800249d6125186a01301400c940000000c9400000086e461a804c7f801e140000001b40000002228186a0134e9004f1000000028a000000008a0001865014000030d501f600061a50362000c355063600186a50a6e0030d450c890061a850d3a00c3505)⟩
def crest125RLRLRRRLRList : ℕ → Entry := fun _ => crest125RLRLRRRLRPage0
def crest125RLRLRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] :=
  cover _ crest125RLRLRRRLRList crest125RLRLRRRLRTree _ (by decide +kernel)
theorem crest125RLRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRLR
def crest125RLRLRRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0xee62,0x338c,91,0x5d3,0x39e9,0x8466,0x1a67⟩,Move.read,
  (Bits.readTree 7 0xbe3d0c3500be3d00000079e000000ae0e307580000030758000000010c0249f0bc003d3c058e90c350000000c35003f2d063e0b46e0642689c1e8000009c1e80e7d86ab8c35007b67881ab00000081ab023e80004400249f2c61061a80468283144800000314480c2c8281630d40235fc1266e000001266e0209600112005572b6a6186a01204d0765e000000765e000000cb88c350093fd030d600000030d60000000044800f422809f00124faf76061a804ba2412f900000012f9000000216e186a013297034e600000034e6000000008a00124f582b861a804de7c072400000007240000002d8461a144e5400365800000036580000022f0186a013ef400cf00000000683000000008a00030d5013e00061a501f4000c355035f00186a506330030d45079b0061a85084d00c3505)⟩
def crest125RLRLRRRRLLPage1 : Entry := .page
  ⟨⟨1,0,0xd2f3,0x31b4,110,0x113c,0x2390,0x724f,0x262c⟩,Move.read,
  (Bits.readTree 9 0x2d1a4297c42d1a4000001a80000001ac485bdf461a805bdf4000000021c0493e173b83b1e859640c0ef800000c0ef832bd071a0a34306cbc0a4ee800000a4ee82421043685bfc03f4985784800000578481f1d021d030d4021dfa1d64c000001d64c09d3a00112007a12a027c00927cb624186a0114300c76f000000c76f039b60b728c35008aed0533180000053318113c800448016e32e30c61a804587c25e4c0000025e4c05e9c325630d4022eb21126600000112660194a00112005264ba5b186a011720082a500000082a50076e0d578c35008be383f1b8000003f1b8024f800448013742ebb061a80462241e21c000001e21c00038365830d40233360ecd6000000ecd60005800112004ac4a027c004c4aa0550004f58a0824005572bb25186a011b4e0727d000000727d000000df98c35008e64037108000003710800000004480118c2f24c61a8047b741a688000001a688000003ab830d402415e0ca4a000000ca4a0000000112004014a027c004322be54186a012239060a500000060a5000000f920c3500922782e040000002e040000000044800e7eafdd861a8049c6c1506000000150600000000224006ddd407cc007a114131c00927d61cb186a012a9e04a880000004a8800000090c461a804bbf0102d400000102d400000002280055716909186a01303302e460000002e46000000008a00124f5aac861a804cb6c085540000008554000002a8b186a013479016b200000016b2000000008a0009275a89c61a804dae002f580000002f58000002b92186a013c6100b3e0000000599000000008a00030d5014000061a502ac000c35504ce00186a50f690030d4511870061a85123a00c3505)⟩
def crest125RLRLRRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest125RLRLRRRRLLPage1)
    [crest125RLRLRRRRLLPage0]
def crest125RLRLRRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002e243)
def crest125RLRLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLRRRRLLList crest125RLRLRRRRLLTree _ (by decide +kernel)
def crest125RLRLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0xc622,0x3b7e,0,0x1133,0x30c3,0x743d,0x29a7⟩,Move.read,
  (Bits.readTree 8 0x161ba06944161ba000000c52000000fec42d77a30d402d77a000000010e0249f0b67019c302fed0608a000000608a0219d82ebc21aa9e1e2c6000001e07000000102b180960f03b0f702000000f70204efd0008900493e59570c350089b005c4b0000005c4b01838050ec61a8045bf82111c000002111c02b2c0022400aae5711e30d4022e820e6e4000000e6e400000185c186a011e1406a010000006a0100000000890021915ce10c350090948301180000030118000006db061a80490e01586c000001586c0000000224006ddd404f8007a1140aa000927d7ac830d4024ec6097de00000097de000001fce186a012aa10419b000000419b000000008900155c58fdc61a804b2140dc38000000dc38000002b36186a012cc202c450000002c45000000008a000f425014000124f5f348c331899a1811a700000011a7000000576430d40261da02ddc0000002ddc000000011400124eb5a40c350099e1805fb00000005fb000000576c30d402695400bcc0000000bb0000001ec2186a0137bc0039c00000001d900000000890001865013f00030d501f500061a50360000c355063600186a50a740030d450bce0061a850c8100c3505)⟩
def crest125RLRLRRRRLRList : ℕ → Entry := fun _ => crest125RLRLRRRRLRPage0
def crest125RLRLRRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLRRRRLRList crest125RLRLRRRRLRTree _ (by decide +kernel)
theorem crest125RLRLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] 1 0x45b3c = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] 1 0x45b3c = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRRLR
def crest125RLRLRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xe0ba,0x3c79,117,0x13c0,0x3ef8,0x77de,0x2761⟩,Move.read,
  (Bits.readTree 7 0x18291186a018291000000ef6000000d9de30d400000030d40000000010e0249f0bcf8235c03041861a800000061a8019560274a2f1a217ee62a6b6000002a6b606634125830d40201c61bf3e000001bf3e000001517186a010fbd105b500000105b5056cd00089003d095013d00493e5d380c35008ae605cf50000005cf5012c98784861a8045f0823d5c0000023d5c02c600022400aae56344186a011a0e07c910000007c9100000094dc61a80478781cb3c000001cb3c00000002280086456659186a0123e70618a000000618a000000008a001e84501f600249f5ab5c61a804b8b01301c000001301c000003057186a0138ee034780000003478000000008a00124f5a43061a805003009f0c0000009f0c0000030b5186a013ec2019fc00000019fc000000008a0009275925861a80506d4037080000003708000003221186a01481100c180000000620000000008a00030d5014000061a502ac000c355041800186a507a40030d4509c20061a850a7500c3505)⟩
def crest125RLRLRRRRRList : ℕ → Entry := fun _ => crest125RLRLRRRRRPage0
def crest125RLRLRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest125RLRLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] :=
  cover _ crest125RLRLRRRRRList crest125RLRLRRRRRTree _ (by decide +kernel)
theorem crest125RLRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRRR
theorem crest125RLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRRR
theorem crest125RLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 2 0x2d05 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 2 0x2d05 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2ac6,0x2d05),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 2 0x2d05 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2d05,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRRR
theorem crest125RLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLRR
theorem crest125RLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRLR
def crest125RLRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x124eb,0x1bc3,26,0x14ad,0x40c0,0x75e6,0x1bfe⟩,Move.read,
  (Bits.readTree 7 0xa7840e97061a800000061a80000003640b92405733186a000000186a000000000860124f85dd60b5a21877430d400000030d40036181f4e271001b9502f87a000002f87a091141371186a00f9101596e000001596e04e9f09a68c35008c5808505800000850581fda80044801e84a809f00249f2e2b061a80475742fff8000002fff8049ac37b830d40242be13d3e0000013d3e0000000112005572bf44186a0127780870d000000870d00000086e461a804c7b81c630000001c6300000000228007a11404fc00927d6938186a0136b90554d000000554d000000b11c61a804f0540f494000000f494000000022800493d6b6a186a0141a8021b800000021b8000000aed061a80512640422c000000422c000002d6a186a014a7100c870000000669000000008a00030d5014000061a501f6000c355036200186a506370030d4508550061a85090800c3505)⟩
def crest125RLRRLLPage1 : Entry := .page
  ⟨⟨1,0,0xfcdb,0x1593,32,0x276f,0x194d,0x65e4,0x2ac2⟩,Move.read,
  (Bits.readTree 8 0x2f47a30d402f47a000001a760000008bb230d400000030d4000000001100249f0be90000001369230d400000030d400000012620afa80bb47186a000000186a003ec70008900927c5bee8a61d073400bcb1800000bcb1834d70676461a804437461a800000061a802b89c201d186a011370127bd00000127bd0779f0936c61a80449403cce4000003cce4113f42714186a0113130e1dc000000e1dc03af809e8061a80453a833c700000033c700bc780022800c9694050000cf85407d800dbb940ab000f42540d840124f9686f186a01161e0bce0000000bce0022ee0a4cc61a7c45e982b3e0000002b3e0060fc0022800bd356a42186a01187209d740000009d7400d1c0ad4c61a80466c024534000002453400e140022800b0fd4050000b7196b75186a011db1087e700000087e7000000b71061a80483d01fc58000001fc580000000228009eb14050000aae56f53186a012687070b300000070b30000009d8c617404fcf41830400000183040000000228007a114050000927d75c8186a01431803b590000003b59000000e92061a80523e8071300000007130000003c9f186a01550c016310000000b48000000008a00061a50140000c35501f600186a507a60030d450be80061a850d5100c3505)⟩
def crest125RLRRLLList : ℕ → Entry :=
  Bits.lookupD (crest125RLRRLLPage1)
    [crest125RLRRLLPage0]
def crest125RLRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002d053)
def crest125RLRRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x543a,0x6513)] :=
  cover _ crest125RLRRLLList crest125RLRRLLTree _ (by decide +kernel)
def crest125RLRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x11245,0x2686,14,0x1a30,0x48bf,0x6ed8,0x24ed⟩,Move.read,
  (Bits.readTree 7 0x65d230d400000030d40000001de2835e30c350000000c350000000003b00927c2fb1061ef0c41d186a000000186a0070f609950b0bc0661f0b197000000b19701a84848a052c7c3faf05a910000005a9101fe74281230d402184a27f120000027f12102ee00112007a12a027c00927cb616186a0119bb0dab9000000dab90449b0cf50c35008d0e85bf70000005bf70164706e4861a8046d10277d800000277d806d0800224009eb1404f800aae57ba630d402379e10fb40000010fb401324101a0c35008e8903bf98000003bf980000000450010c8afa7061a8049ba019e4c0000019e4c0000000224007a11407d000927d6543186a012984051900000005190000000c58461a804aa640e1bc000000e1bc000000022800493d7145186a012fd101edd0000001edd000000c5f46118c4ce8c03e900000003d7400000336b186a01379400bd600000005fb000000008a00030d5014000061a501f6000c355036200186a507a10030d4509c00061a850a7300c3505)⟩
def crest125RLRRLRPage1 : Entry := .page
  ⟨⟨1,0,0xf15d,0x20a4,66,0x2b84,0x2d3f,0x68b3,0x309f⟩,Move.read,
  (Bits.readTree 7 0x2f68c30d402f68c000001fb4000000a5a630d400000030d4000000001100249f0b00c05c500b95b186a000000186a007ea50eba8a4f9872020aa6a800000aa6a82914846b030d401fb142d712000002d71212a12124b0c35008ac907996800000799682d3980045001e84a80a000249f2ddae30d4022d7c16ae00000016ae00669c1ac80c35008c3284df70000004df7010458727230d40232821001e000001001e00d4a00114004f58a0280005572bdb10c35008f4603741000000374100000078bc30d40260160be52000000be520000000114003d08a028000493eb050861a804f61011e200000011e200000020438c3500a13e819fd80000019fd8000000045800927affdc30d4028f680383c000000383c0000015910c3500a587006e380000006e38000004266186a014f9f00b3600000005b9000000008b00030d5014100061a501f7000c355036500186a506f30030d4509140061a8509c900c3505)⟩
def crest125RLRRLRList : ℕ → Entry :=
  Bits.lookupD (crest125RLRRLRPage1)
    [crest125RLRRLRPage0]
def crest125RLRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002d053)
def crest125RLRRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] :=
  cover _ crest125RLRRLRList crest125RLRRLRTree _ (by decide +kernel)
theorem crest125RLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2ac6,0x2f44),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRRLR
def crest125RLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x102e7,0x1f53,0,0x20a7,0x2c7f,0x6918,0x29d5⟩,Move.read,
  (Bits.readTree 8 0x9150c350000000c3500000004b780000032280c350000000c350000000004400927c2e8e03d19843bb0c350000000c350000000602044ee069678c350000000c35001cdc0004400493e2d20c5e9f43486461a800000061a80150d8292030d4020a5030d400000030d4011a421727186a01144313e7b0000013e7b070f20cc10c35008afc86e0b0000006e0b0157280044801b772809f001e84a80f980249f2f34461a80460542e3e8000002e3e804ee03d3030d40232bc14fbe0000014fbe01a1a00112005b8cbff1186a011c95094a100000094a100000080dc61a8048d60229ec00000229ec0000000228009eb1404fc00aae57f6630d402580e0f85a000000f85a0000011ae0c350099a70348300000034830000000045000f422809f80124fad14630d40275220a856000000a8560000016f60c3500a2e781e228000001e228000000045000927aeede30d402953e03f860000003f86000001bdd0c3500a758807d080000007d08000006ffa30d402a116010080000000fb6000001eee186a0154660041d000000022b00000000890001865013f00030d501f500061a502ab000c355041700186a508570030d450b2b0061a850c9300c3505)⟩
def crest125RLRRRPage1 : Entry := .page
  ⟨⟨1,0,0x106b7,0x3719,20,0x210e,0x5e3b,0x685a,0x2fc6⟩,Move.read,
  (Bits.readTree 7 0x8ed003191186a000000186a0000000ef86e3e829080c350000000c350000000004280927c2ca705a5b060580c350000000c35001c0d05562c4c81e07424f300000024f3000036111630c301fb741f9f0000001f9f0002b61328186a010d0b12241000001224105abf00089003d095013d00493e5b000c35008b82866fe80000066fe812f2066ac61a8045eb029f0c0000029f0c0477c0022400aae5770230d4023bea10ec40000010ec4000001d51186a012555070b100000070b10000000089001e845013e00249f5e218c3500989e82c4c8000002c4c8000007fa461a804df540fc14000000fc14000000022400493d6c1f186a013b29022980000002298000000f2d861a804f370043480000004348000003eb5186a01439800af500000005ad000000008a00030d5014000061a501f6000c355036000186a506340030d45084f0061a85090300c3505)⟩
def crest125RLRRRList : ℕ → Entry :=
  Bits.lookupD (crest125RLRRRPage1)
    [crest125RLRRRPage0]
def crest125RLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010422982)
def crest125RLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] :=
  cover _ crest125RLRRRList crest125RLRRRTree _ (by decide +kernel)
theorem crest125RLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRRR
theorem crest125RLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x6513)] := by
  refine Covers.join 3 0x543a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLRR
theorem crest125RL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x4362,0x6513)] := by
  refine Covers.join 2 0x2ac6 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x4362,0x6513)] 2 0x2ac6 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2ac6),(0x4362,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x4362,0x6513)] 2 0x2ac6 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2ac6,0x2f44),(0x4362,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RLR
def crest125RRPage0 : Entry := .page
  ⟨⟨1,0,0x1281f,0x539,4,0x319b,0x1f14,0x5e12,0x2ad9⟩,Move.read,
  (Bits.readTree 5 0x3c1430d400000030d400000018921c5ae09d4c30d400000030d4000000001100249f0b10300000086d4186a000000186a00000009d000000057768c350000000c350021640004480493e2eaec61a80333585e0c8000005e0c823084300c30d4022614235b600000235b611f720011200927cb1a60c350090c9855db80000055db818190585c30d402575e0da1e000000da1e0001c0011400493eb0f90c3088a8940216500000021650000004440186a015d93028040000001513000000008b000c355014100186a502ad0030d4504170061a85058100c3505)⟩
def crest125RRList : ℕ → Entry := fun _ => crest125RRPage0
def crest125RRTree : Tree 4 :=
  (.leaf 0)
def crest125RR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x6513,0x86c4)] :=
  cover _ crest125RRList crest125RRTree _ (by decide +kernel)
theorem crest125R : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x4362,0x86c4)] := by
  refine Covers.join 3 0x6513 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x4362,0x86c4)] 3 0x6513 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x4362,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x4362,0x86c4)] 3 0x6513 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x6513,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest125RR
theorem crest125 : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x86c4)] := by
  refine Covers.join 3 0x4362 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x86c4)] 3 0x4362 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest125L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0,0x86c4)] 3 0x4362 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2f44),(0x4362,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest125R
end Swell.Heron
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Swell.Heron
open Bits
def crest225LLPage0 : Entry := .page
  ⟨⟨0,0,929,0x1323f,0x1aa51,45,0x577,0xac17,0x1758⟩,Move.read,
  (Bits.readTree 4 0x2c49000000c350000000c3500000004caf8389c8c2ef86ae60c2ea8000006253000000c350000000c350016f88003c007a122808e00927c2f7a1000000c350000000c3500336385b4780eb1452dd061a8052dd01f09c001e40249f17c05dd383416430a880000430a8410b0c31b8c22e07f768359400000035940000005b1186a01598d01c210000001aaa000000008700186a5013a0030d4501ea0061a85033300c3505)⟩
def crest225LLList : ℕ → Entry := fun _ => crest225LLPage0
def crest225LLTree : Tree 4 :=
  (.leaf 0)
def crest225LL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x21b1)] :=
  cover _ crest225LLList crest225LLTree _ (by decide +kernel)
def crest225LRLPage0 : Entry := .page
  ⟨⟨0,0,742,0x131f0,0x1dce9,122,0x595,0xae0c,0x1972⟩,Move.read,
  (Bits.readTree 5 0x2aaf000000c350000000c35000000078de00000186a000000186a000000000770155cc59a1700000186a000000186a0000000aec000000186a000000186a00000000078010c8e5c33a00000186a000000186a000b8d0d64000000186a000000186a0026d00007800dbba5011c00f424502640124f85ea5b00000186a000000186a0042f208045000000c350000000c3500302e0003c8055732c736c0271061a800000061a801d21c2e3e803e802bbe030d402bbe009d30000f200f424a023c0124f8b74f303dba17bef16d4e17bef08c050c8c135864c308274800050827480662050a305001d7781c34e000001c34e0c52a0010c007a12a026600927cbe58c21787544035e380000035e38000005dc1869314824028f900002028f9000000bd2186a015e640113d0000000db50000000088000c355013b00186a501ed0030d4503f10061a85068400c3505)⟩
def crest225LRLPage1 : Entry := .page
  ⟨⟨0,0,0x1cbf,0x10b9d,0x14004,0,0x729,0x8b94,0x19d6⟩,Move.read,
  (Bits.readTree 6 0x3afe00000186a000000186a00000008bff00000186a000000186a0000000c49a00000186a000000186a000e840007800f4245011c0124f85f97200135186a000000186a0048080b3028256a0aea80c3500aea8036b80003c80493e2e62d37c1cc622fca6000002fca6125e415e181cd0fece0e800000000e8000020a097e30c4e1c39c186da00000186da02d800010e007a12a027000927cb7786190c3a5ac1a4d4000001a4d4000002a10c341098ef818e100000018e1000000761866614a620106a000000106a000000ebb186a015f7f00a370000000750000000008800061a50137000c35501ea00186a5029d0030d4504af0061a8505f800c3505)⟩
def crest225LRLList : ℕ → Entry :=
  Bits.lookupD (crest225LRLPage1)
    [crest225LRLPage0]
def crest225LRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)
def crest225LRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x21b1,0x3289)] :=
  cover _ crest225LRLList crest225LRLTree _ (by decide +kernel)
def crest225LRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x99ac,0xa36e,0x132b1,751,0x178b,0x7636,0x29f5⟩,Move.read,
  (Bits.readTree 8 0x4877800000c350000000c350000000783480f3c0c350000000c350000000003c00aae62cf2c80f9dc61a800000061a8000000001e40493e165d8a6d984de30c350000000c350015bc84df8ae7f862a70c350000000c350039478004400493e2cb1c604d4363e861a800000061a8027118214d186a010bbc186a000000186a00ceb80b05861a804805454e7c0000054e7c314242f13186a0122ac0fdb9000000fdb9058110008a0039fb5c8c061a80494a4307e000000307e00253c3530186a0124e20b0d3000000b0d3001f00008a0033e1501400036ee502ac003d095036200493e5e0c461a8048cc4276ac00000276ac000003f9f18686121c60778f000000778f000000008a002ab9594bc30d4023f8c0c3f0000000c3f0000000011600493eb386461a80499540dbac000000dbac00000274a8c350096df00d5e0000000d5e0000004eb0186a01323c00d610000000d610000009d7830d40268c400d600000000d60000001eee186a01384100404000000025000000000890001865014000030d501f700061a502ae000c355036500186a505880030d4509cb0061a850b3200c3505)⟩
def crest225LRRLLLList : ℕ → Entry := fun _ => crest225LRRLLLPage0
def crest225LRRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x3af5)] :=
  cover _ crest225LRRLLLList crest225LRRLLLTree _ (by decide +kernel)
def crest225LRRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0xc0f2,0x74e2,0xfa79,0x527,0x2242,0x69e8,0x3132⟩,Move.read,
  (Bits.readTree 6 0x1235a01371186a000000186a0000000c35001b218c350000000c350000000003c80927c2ea230d400feb02f724000002f7200000017762f3c0167f230d400000030d4009cc4001100124f8b887186a00e70c186a000000186a0092870a38461a804611461a800000061a8032fb433d6186a012347124100000012410095790ea3861a804a32c30ef00000030ef00e2a00022800dbb94050000f425407d80124f961800c350096e38453880000045388000005990186a012bc805cce0000005cce000000008b00249f5df4c61a804e8bc0e870000000e8700000030390c35009c4e80c848000000c848000006272186a01438600f05000000076c000000008b00061a50142000c35501f800186a503660030d45063d0061a8507a300c3505)⟩
def crest225LRRLLRLList : ℕ → Entry := fun _ => crest225LRRLLRLPage0
def crest225LRRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] :=
  cover _ crest225LRRLLRLList crest225LRRLLRLTree _ (by decide +kernel)
def crest225LRRLLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x7df4,0xbc36,0x14953,524,0x921,0x7be6,0x2797⟩,Move.read,
  (Bits.readTree 7 0x35c5000000c350000000c350000000656281b5b8c350000000c350000000003c00aae62c50dc166d461a800000061a8000000001e40493e1731140380a8b0186a000000186a0041fb0d2a2b4da180a230d400000030d400fa240010e0124f8bd182f8521b1a22fb96000002fb9613eba1aa2186a010644186a000000186a00cf7a08e3861a80472c44b1d8000004b1d82a1ac2964186a0126260d86c000000d86c03ce70ae2061a80492342e7ac000002e7ac0a8280022800cf854050000dbb9407d800f42540aac0124f96df5186a0122c909ec70000009ec7018260c3b861a80486e4216740000021674000000022800b719745e186a01211f077f700000077f7000000008a002ab95f3e861a80481a8163880000016388000000022800927d61d18c350093848188a800000188a80000043eb186a012e6f0184a000000184a0000009bec61a7c4d8d402de00000002de00000020b5186a013afb008b100000004a3000000008a00030d5014000061a501f7000c35502ae00186a505860030d4509110061a850a7600c3505)⟩
def crest225LRRLLRRLList : ℕ → Entry := fun _ => crest225LRRLLRRLPage0
def crest225LRRLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x3af5,0x4362)] :=
  cover _ crest225LRRLLRRLList crest225LRRLLRRLTree _ (by decide +kernel)
def crest225LRRLLRRRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x8602,0xb255,0x14588,0x46e,746,0x777a,0x264b⟩,Move.read,
  (Bits.readTree 7 0xd5c602c82186a000000186a0000000a3df0244c0c350000000c350000000003c80927c2de6143650aae5186a000000186a004f060a5d1637e0bde0186a000000186a0073e70008800927c5a780c35006bdd0c350000000c35004c02846d630d402064830d400000030d401b6dc15420c35008e888acaf800000acaf85eaa00045002191adf3a30d402434a1a45c000001a45c0481a1a610c3500901404fae8000004fae8000000045001b77280a0001e84a815600249f2f68030d4023f2a101d200000101d2000001254861a80481e415f640000015f64000000022c00927d64480c350094e3818a280000018a280000048de186a012efd0184a000000184a000000b83061a804d984034dc00000034dc0000020b5186a0139bd008b000000004d0000000008a00030d5014000061a501f7000c35502ae00186a5041b0030d4507a80061a85090f00c3505)⟩
def crest225LRRLLRRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0x8716,0xb5f6,0x136cc,638,0x1b97,0x7a90,0x2c2f⟩,Move.read,
  (Bits.readTree 9 0xbe7602b05186a000000186a000000084f881d0d0c350000000c350000000545641841461a800000061a8000000001e403d091404780493e17bc146b20a51c186a000000186a002ea40e4a2c6121709430cf40000030cf40d7880010e0124f8b04c1809d0d8d6186a000000186a009d3b0f358c350087fe8c350000000c350068090520830d4024bba2b7ee000002b7ee1963a15880c35009286897fc00000097fc056ca00045001cfdadc7c30d4024d1221a160000021a160f7fc17ac8c350093948705680000070568208300045001ab3ae1f430d40251001ae16000001ae160755a18d60c3500948486717000000671701a678004500198eae4bc30d40252d418b360000018b3605e1e19960c3500953f05e830000005e830148f000450018cba80a000192d281560019f0a820c001b77282c2001e84a831c80249f2e7b630d4025528168ce00000168ce046141a618c350095f085625000000562500e8e000450018082eaa230d40255b014482000001448202e4000114005e9abb358c350093e90456e800000456e80000000450016e32f47030d4024e5c0f958000000f9580000000114005572b0ee461a80499c01713c000001713c000000022c00927d65b48c3500954b0203f800000203f8000004b15186a012e6002d060000002d06000000008b00124f594b230d4026738031000000003100000001bf90c34f89c0c0056c800000056c8000004bc3186a013be700851000000044b000000008b00030d5014100061a501f8000c355036600186a507ab0030d450ec50061a85102a00c3505)⟩
def crest225LRRLLRRRList : ℕ → Entry :=
  Bits.lookupD (crest225LRRLLRRRPage1)
    [crest225LRRLLRRRPage0]
def crest225LRRLLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
def crest225LRRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x3af5,0x4362)] :=
  cover _ crest225LRRLLRRRList crest225LRRLLRRRTree _ (by decide +kernel)
theorem crest225LRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] 2 0x30a2 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] 2 0x30a2 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLLRRR
theorem crest225LRRLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLLRR
theorem crest225LRRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLLR
def crest225LRRLRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x7f59,0xb13d,0x116b1,482,0x3888,0x80bd,0x379b⟩,Move.read,
  (Bits.readTree 8 0x28e040c75461a800000061a80000003aaa81a16861a800000061a8000000001e00493e17426ea81731e30d400000030d401536012e060c00312a05e15c000005e15c171042edc61a803d5946074400000607442d79c25b230d4023a302a9d8000002a9d815c2c14e3186a011e140ea26000000ea260492d000890036ee5013e003d09501f200493e5c320c3500914c863b680000063b681abb8694861a8048f282ae34000002ae34053340022400b719782230d40246c61221800000122180000000112005572b0aa8c3500926e03dd48000003dd480000052a430d402525a0d4fe000000d4fe0000000114003d08a028000493eba358c3500956482a370000002a37000000454c186a01288f037360000003736000000008b00124f58cde30d402579003a500000003a500000011a0061a804bff003a980000003a980000023438c350098f6003ab00000003ab00000046e6186a013533003a30000000212000000008b0001865014200030d501f900061a502b0000c355041d00186a507a80030d450a790061a850b2600c3505)⟩
def crest225LRRLRLList : ℕ → Entry := fun _ => crest225LRRLRLPage0
def crest225LRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x3af5)] :=
  cover _ crest225LRRLRLList crest225LRRLRLTree _ (by decide +kernel)
def crest225LRRLRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0xee6c,0x42bd,0x8889,0x90b,0x4dc3,0x67db,0x40ca⟩,Move.read,
  (Bits.readTree 6 0x30d400314430d400000030d4000000186a004a40186a000000186a000000000790124f85ba1155f50b24c186a000000186a0073680807c61a803ced457e240000057e241912c300c186a01148f186a000000186a00b95a0f01c61a804a040415dc00000415dc1ea480022800f425405000124f9665d0c350094b685e570000005e57024c78584a186a0129d409a250000009a25036670008b002ab95c01c30d40265220bb1a000000bb1a000000011600493ebe03861a804dc700dc20000000dc20000003c8d0c35009e2f80ce60000000ce60000007b58186a0145530124300000008de000000008b00061a50142000c35501f900186a5041e0030d4506400061a8506f400c3505)⟩
def crest225LRRLRRLList : ℕ → Entry := fun _ => crest225LRRLRRLPage0
def crest225LRRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] :=
  cover _ crest225LRRLRRLList crest225LRRLRRLTree _ (by decide +kernel)
def crest225LRRLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x7542,0xc0d3,0x12199,526,0x341b,0x7bcd,0x365c⟩,Move.read,
  (Bits.readTree 7 0x25ec807b6061a800000061a8000000353681314061a800000061a8000000202400f01230d400000030d4000000000f201e848a023a0249f0b331b0cd8e186a000000186a009ee20f10606d43153457a180000057a18138902a4061a803ced45a614000005a614225103ee861a80451643dd44000003dd4414b4c0022000f425404f00124f96ba030d402424c15fd00000015fd004baa199a186a0124a408a2a0000008a2a00b8a00089002ab95f578c350093b5838f900000038f9000000471830d40258080c03a000000c03a0000000114003d08a027e00493eb7e90c35009582824888000002488800000404a186a012b7f031440000003144000000008b00124f5892830d4026428034d400000034d40000013000c34f89d23006d100000006d08000004671186a013dfe00860000000045e000000008b00030d5014100061a501f8000c355036500186a5063a0030d4508540061a8508f900c3505)⟩
def crest225LRRLRRRLList : ℕ → Entry := fun _ => crest225LRRLRRRLPage0
def crest225LRRLRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x3af5,0x4362)] :=
  cover _ crest225LRRLRRRLList crest225LRRLRRRLTree _ (by decide +kernel)
def crest225LRRLRRRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x5b10,0xd82f,0x15cf9,0x43c,0x1bcb,0x87f4,0x31fe⟩,Move.read,
  (Bits.readTree 8 0x14890055a630d400000030d4000000101b906ead186a000000186a000000000790124f85a304d2083168461a800000061a80138a42e315c870abb9186180000018618081230008600927c5948181e40c57e184d300000184d30885209b88c35007b810c350000000c3500746f077a461a8048a484f868000004f8682ea3c229d186a012ae510589000001058908b66094ac61a804abdc3db9c000003db9c209f025c2186a0128870e109000000e10805d740008a00325a501400033e1501f60036ee502ab003d095036000493e59a8461a804a6d428504000002850400a8c2967186a012a28095910000009591000000008a002dc65ae6c61a8049b3020c900000020c90000000022800aae57319186a01268206edd0000006edd000000d08861a804a6c41546000000154600000000228007a114050000927d611b0c3500935001a358000001a358000004280186a012f5401a090000001a09000000856430d40265c6019d400000019d40000015160c35009bb9002c880000002c8800000430a186a0138920037600000001f3000000008b0001865014100030d501f800061a502af000c355036600186a506f40030d450b340061a850c9800c3505)⟩
def crest225LRRLRRRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0xb9bc,0x8bf9,0xd31e,0x69a,0x5693,0x7336,0x3d26⟩,Move.read,
  (Bits.readTree 8 0x207720069030d400000030d400000013938016f7186a000000186a0000000aaec810ea8c34f000000c34f000000003c8086472e1a800f47861a800000061a8000000001e403d0914070c0493e172c8a93504fd90c350000000c3500587d854a461a803417861a800000061a80271142409186a0104031739200000173920addb0ba9861a8045c0861a800000061a804b18036a1186a0124f51175c000001175c081a40008a0036ee50140003d09501f600493e5f94461a804990c3b9e0000003b9e01942021768c3500932b86f2e8000006f2e82d478469c186a01296e0eb1b000000eb1b06f880008b002c3f50142002dc658ed030d4024d2e17db80000017db80876e1279861a80499e42c13c000002c13c0e2700022c00a4c9661c0c3500946604ba20000004ba20130a800458013d6280fc80155cad26a186a012b63075220000007522000000c5f230d402533e0bb3e000000bb3e0000000116003d08a028400493eb9ecc61a804b2bc1225800000122580000033bb8c350098680190e000000190e0000000045800927ae825186a0133a90241e000000241e000000cff230d4026a920312e000000312e000000011600124eb9de861a804dde40336c000000336c0000033fe8c35009c250031b800000031b80000068fb186a013a910054d00000002a3000000008b0001865014200030d501f900061a50367000c35504d500186a50a8c0030d450d630061a850e1600c3505)⟩
def crest225LRRLRRRRList : ℕ → Entry :=
  Bits.lookupD (crest225LRRLRRRRPage1)
    [crest225LRRLRRRRPage0]
def crest225LRRLRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
def crest225LRRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x3af5,0x4362)] :=
  cover _ crest225LRRLRRRRList crest225LRRLRRRRTree _ (by decide +kernel)
theorem crest225LRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] 2 0x30a2 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] 2 0x30a2 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLRRRR
theorem crest225LRRLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLRRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLRRR
theorem crest225LRRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLRR
theorem crest225LRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRLR
def crest225LRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x2619,0x11250,0x16034,25,0x8e4,0x9cdc,0x1ac1⟩,Move.read,
  (Bits.readTree 6 0xa7560000030d400000030d40000001f5e80000061a800000061a8000000001dc055731695580000061a800000061a80000002f8140000061a800000061a8000000001e0043239761e40000061a800000061a80000003d3a800a1461a800000061a8000000001e0036ee94047003d091409900493e1627ea0182030d400000030d4000000136630172a186a000000186a0000000007900aae65b03500da90c350000000c35000000058f841cbb8604f000000604f00b540001e401e849404780249f16d05dc20345d04d798000004d7980662436a186a00e0bd11fc90000011fc9011030f2c61a803d9a834d4c0000034d4c000000021800f425404e00124f96590c3500800604d310000004d3100000067918650101220644a000000644a000000008700249f594a1862a11abc03aba0000003aba00000089430cf62b15e055c400000055c4000001113186a01583f00be6000000082f000000008900061a5013c000c35501f000186a503560030d45056a0061a8507fe00c3505)⟩
def crest225LRRRLLList : ℕ → Entry := fun _ => crest225LRRRLLPage0
def crest225LRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x3af5)] :=
  cover _ crest225LRRRLLList crest225LRRRLLTree _ (by decide +kernel)
def crest225LRRRLRLLPage0 : Entry := .page
  ⟨⟨1,0,0x4502,0xf910,0x14ca8,405,0x847,0x9c2f,0x182d⟩,Move.read,
  (Bits.readTree 7 0x1398a0000030d400000030d40000001dbb800b6630d400000030d40000001285b00000186a000000186a0000000007900f4245011d0124f859bae0203b8c350000000c35001da78524002bb2861a800000061a80209cc001e40249f177f168830dbf115f080000015f0805ffb0b642f0ce1a93c29820000002982009dae0010e00aae6bf806142c39c0c4c7c8000004c7c80dbdc25e861a803f7a04195800000419580ee582a1861a803ed782fc3c000002fc3c00d740022000dbb9404f000f425407bc0124f96e7461a8041c3829ac00000029ac000000346061a8044310244040000024404000000022000aae57d4461a8044e401e62c000001e62c00000250c30d4022a8a0c6ea000000c6ea0000000112003d08a027a00493eb760186a0111d804ba40000004ba4000000b480c2d10926701bc10000001bc10000000044800927ad828615c84a13c077780000007778000003a30d4025b8e01f320000001f320000016f3186a012fa20078e0000000477000000008900030d5013600061a501eb000c355035500186a506260030d4509a60061a850af000c3505)⟩
def crest225LRRRLRLLList : ℕ → Entry := fun _ => crest225LRRRLRLLPage0
def crest225LRRRLRLLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x3af5,0x4362)] :=
  cover _ crest225LRRRLRLLList crest225LRRRLRLLTree _ (by decide +kernel)
def crest225LRRRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x55c0,0xe4fd,0x135ea,0xa08,0x412,0x84f7,0x1ec6⟩,Move.read,
  (Bits.readTree 7 0x1ba640000030d400000030d40000001103a065d5186a000000186a000000000790124f85cf127030b0df186a000000186a00459c08dc520183249c5e324000005e3240e9fc2020ad5986b3f8bc4d000000bc4d02aa600043803d092809c80493e2f84174800d9131682700000168270349809a4182000dbb714d670000014d6702a02000880055735cb6309a21f7781f782000001f782000d8170e30d40203ea2723200000272320caaa00110008646b90c30d40205321b102000001b10201ee01b7830d40215c2177ce00000177ce000001c8c30d402228c1644a000001644a00000001100067c2a0278006ddca03e0007a12a06ae00927cbde030d4022d781508e000001508e000001f8030d402367013ca20000013ca20000000110005b8cb0c8186a011e0c093e400000093e40000009098c35008fa184480800000448080000000448013d62809f00155cacff861a8045dcc1d668000001d66800000309030d4022d8c0bfee000000bfee0000000112003d08a027c00493ebef6186a0113830497f000000497f000000f7b0c24d091fc819be80000019be8000000044800927af8306110c4a79c072ac00000072ac000003c6030912259c201ece0000001de2000001f0b1857b12e9f007cf0000000482000000008900030d5013e00061a501f3000c355035d00186a507990030d450c830061a850e9800c3505)⟩
def crest225LRRRLRLRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0xeb7,0x12411,0x19a9d,0x73f,11,0x9530,0x2756⟩,Move.read,
  (Bits.readTree 8 0x83af00000186a000000186a000000096cd00057184e500000184e5000000b55a048e3186a000000186a00000000078013d625011c0155cc5cb0607cea186a000000186a0000000e24b0b5571869200000186920000000078010c8e5f6000da2a186a000000186a000f6d08431080490c333800000c333815608003c806ddd2808e807a122813280927c2c90e05d28861a800000061a8017564299e22c17a30d400000030d4011818000f20124f8bfc2ddd0180e4309e000000309e016342151c61a803792c482f000000482f00b6003e70c350085da87151800000715180c16046f8c3500896885d080000005d080000000044001b772809d801e84a80f700249f2d1f8c35008d31050c080000050c08000005e90c35008df3044e800000044e8000000004400155caee90c35008d31839a700000039a700000042e061a804665c17a440000017a440000000224007a11404f400927d69c030d4022bc80949a000000949a000001ba3186a011253035100000003510000000008900124f5874061a803f6900667800000066780000021d8186a01107a00ce60000000ce6000000876c61a80464f0019e000000019e000000203f186a012abf002de00000001ce000000008a0001865014000030d501f600061a502ac000c355041600186a506e70030d4509b10061a850afb00c3505)⟩
def crest225LRRRLRLRList : ℕ → Entry :=
  Bits.lookupD (crest225LRRRLRLRPage1)
    [crest225LRRRLRLRPage0]
def crest225LRRRLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
def crest225LRRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x30a2,0x3200),(0x3af5,0x4362)] :=
  cover _ crest225LRRRLRLRList crest225LRRRLRLRTree _ (by decide +kernel)
theorem crest225LRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] 2 0x30a2 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] 2 0x30a2 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x30a2,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRLRLR
def crest225LRRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x8cd4,0xa5e8,0xaaa6,164,0x191a,0x8d0a,0x1823⟩,Move.read,
  (Bits.readTree 8 0x18b8800e9a30d400000030d40000001d95e0987e30d400000030d4000000000f00249f0b00130abe8186a000000186a0024b80ae09acf05df28c350000000c35002d858004280493e2dd2173cb0d152140d700000140d702beb097f186a00e488186a000000186a00a3740a0c186a0107451302b000001302b081a00ac8186a010b600c20a000000c20a016d9000880036ee5013c003d09501f000493e5be8186a011096098e200000098e2000000df5186a0116f0092d800000092d8000460e6c186a011d48083e000000083e000000000880027ac5013c002ab95f49186a011f190723500000072350000009320c3500911b02eb00000002eb00000000044800f422809e80124fadce061a8048ef41206c000001206c00000339a30d402515a067c400000067c4000000011200249eb8e6186a012f3c01c830000001c83000000ca28c35009923806f880000006f880000067a861a804d1f4022380000001ed00000035a8186a013a5c000020000000000000000008a0001865013f00030d501f400061a502a9000c355041300186a507980030d450a670061a850bbd00c3505)⟩
def crest225LRRRLRRPage1 : Entry := .page
  ⟨⟨1,0,0x312d,0x1020a,0x13db6,0xef9,982,0x8190,0x2836⟩,Move.read,
  (Bits.readTree 7 0x6025800000c350000000c350000000449f01300461a800000061a8000000001e40493e164a941d74c30d400000030d4009c401900a62783bcf0bcf7000000bcf702208043c15c1f0b48017912000001791205c8300087007a125013900927c5c022d0b01ac022e6e6000002e6e60fcb810702f9961a13c2750e000002750e07e3a0011000aae6b3bc30d401d1bc2cd0c000002cd0c1112c162430d40205281e6d2000001e6d20891217fc30d40220b616a1a0000016a1a00000195e30d402279815450000001545000000001100067c2a0278006ddca03e0007a12a054800927cbabc30d4022d1413ac00000013ac0000001c4030d402348c1241800000124180000000110005b8cbe3230d4023078101de00000101de0000000110005572b1aa186a011b5f06c180000006c18000000aba8c35008e3402c338000002c338000000044800f422809f00124fae88c61a8047ea40e068000000e068000002374186a01315b01b490000001b490000008db861a804f798037440000003744000002420186a0155f1006d10000000402000000008a00030d5014000061a501f6000c35502ab00186a506310030d450a680061a850c7200c3505)⟩
def crest225LRRRLRRList : ℕ → Entry :=
  Bits.lookupD (crest225LRRRLRRPage1)
    [crest225LRRRLRRPage0]
def crest225LRRRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010030a23)
def crest225LRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] :=
  cover _ crest225LRRRLRRList crest225LRRRLRRTree _ (by decide +kernel)
theorem crest225LRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRLRR
theorem crest225LRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRLR
def crest225LRRRRLPage0 : Entry := .page
  ⟨⟨1,0,39,0x132e5,0x17e77,6,0x14be,0xb32a,0x2134⟩,Move.read,
  (Bits.readTree 6 0x29e0800000c350000000c350000000744500000186a000000186a000000000770155cc5937b00000186a000000186a0000000a4c700000186a000000186a0000000ada8015d618619000001861900000000780100595011c010c8e5b99f00000186a000000186a0000000c4b500000186a000000186a0000000007800e7ef5cf2700000186a000000186a0005bc0d82c00000186a000000186a0014530007800cf855011c00dbba5026400f424504500124f85e18300000186a000000186a0023270eb4900000186a000000186a0032470007800b71b5f59c00000186a000000186a0041c108052000000c350000000c350028d30003c804f58a808e8055732c322c0271061a800000061a8018808233180138830d400000030d400e5c0000f2010c8eb2e2b01f40186a000000186a006b550a3b1009740c350000000c35002d948003c8036eea808f003d092813400493e2d979c0000061a800000061a80109443020a222e02f2d21a87c2f2d207b3e000f200aae6b813f00000186a000000186a00a7d10c461a80363f44c768000004c76826e6c0020800f4254049c0124f9648c2e40774984e208000004e208000004018440108ec05f3f0000005f3f000000008300249f5a68c2c1091b101cc68000001cc680000050a1863b10a9301d020000001d02000000e89186a014f2800a900000000776000000008800061a5013b000c35501ec00186a5034a0030d4505e70061a850b0c00c3505)⟩
def crest225LRRRRLList : ℕ → Entry := fun _ => crest225LRRRRLPage0
def crest225LRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x3af5)] :=
  cover _ crest225LRRRRLList crest225LRRRRLTree _ (by decide +kernel)
def crest225LRRRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0xd7e,0x12a13,0x18892,0x514,0x1246,0xad36,0x2456⟩,Move.read,
  (Bits.readTree 7 0x244000000061a800000061a80000002c2940000061a800000061a8000000001e00557317317c0000061a800000061a8000000373c00000061a800000061a8000000001e00432397bc7c0041061a800000061a80000003fce800f0861a800000061a80051c0001e0036ee94047003d091409900493e161dc60133630d400000030d40063ac121b900000186a000000186a004f6d0007900aae659f6f000000c350000000c350029180560e40000060e2461a8060e2420478001e401e849404780249f16d4600f5ea30d400000030d40169c21ff17f930e533112ed00000112ed03d640d4c6193c390983e0a4000003e0a411bd80021800f425404dc0124f961d0c35007fb005a378000005a37813ce04d7186a01062d08a970000008a970000000087002ab95b6230d40215720e67a000000e67a000001b9061a74443c8195640000019564000000021c007a11404e800927d615861a80499ac1279c000001279c000002d7061a80486b00cb04000000cb04000000022000493d626230d402461c0395e000000395e00000118a30cc029342019320000001932000001ca7186a0157eb007530000000421000000008900030d5013d00061a501f2000c355035a00186a506260030d45082e0061a850ac200c3505)⟩
def crest225LRRRRRLLList : ℕ → Entry := fun _ => crest225LRRRRRLLPage0
def crest225LRRRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225LRRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x3af5,0x4362)] :=
  cover _ crest225LRRRRRLLList crest225LRRRRRLLTree _ (by decide +kernel)
def crest225LRRRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x1add,0x10606,0x1560c,0x10e3,0x932,0x93fa,0x30ce⟩,Move.read,
  (Bits.readTree 8 0x642e000000c350000000c3500000004250c10fa061a800000061a800ca84001e40493e1696ae0bf1c28d7a0000028c1e00000111143ec0c5d518140003d51813e09c400008500927c596a2ebb419894267a800000267a80748e1e3861174398d846a780000046a780ee4c23d461a803f29842770000004277019bec251861a8041d002eb24000002eb2406a8c0022000dbb9404f000f425407bc0124f9689061a8044028256240000025624000002df861a8046a6820f400000020f4000000312861a80475dc1e348000001e3480000000220009eb1404f000aae574d861a80467181a1e4000001a1e4000003cdc61a804a1c41599c000001599c0000000220007a11404f000927d657c30d4025d9e0860a000000860a000001967186a012c1102dd30000002dd3000000008900124f596e061a804b8d8065bc00000065bc0000025b1186a01433e00ce10000000ce100000096b061a8053594019e800000019e800000248d186a0162b3002fc00000001d8000000008a0001865014000030d501f600061a502ac000c355041600186a5079a0030d450a680061a850bbe00c3505)⟩
def crest225LRRRRRLRPage1 : Entry := .page
  ⟨⟨1,0,0x65c,0x11c82,0x17295,0x11cc,0xd82,0xabed,0x362c⟩,Move.read,
  (Bits.readTree 7 0x5de3000000c350000000c3500000007efb800000c350000000c350025130003c00927c2c885061a8061a800000061a801388432c527801ae18607d400000607d421340002100249f166d163890feb01849900000184990e2a60b7e2f7081b880305dc00000305dc1e6fc1ffc61a6c3ec205fb40000005fb40450803d10c3500832f8752e000000752e033e600043801b772809d001e84a80f680249f2c318c3500823184e290000004e290005d84cc0c350084070428a800000428a800000004400155cada20c3500859d037fd80000037fd8000006600c34108e67030900000a030900000000044000f422809e00124fac40861a80463081226c000001226c000002db030d4022d4e068fc00000068fc000000011200249eb0650c2cb0937c00ce18000000ce18000006b906160453cf802628000000262800000262e186a01539a0059d0000000384000000008a00030d5013f00061a501f5000c355035f00186a5062f0030d4508fa0061a850a4f00c3505)⟩
def crest225LRRRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest225LRRRRRLRPage1)
    [crest225LRRRRRLRPage0]
def crest225LRRRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
def crest225LRRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x30a2,0x3200),(0x3af5,0x4362)] :=
  cover _ crest225LRRRRRLRList crest225LRRRRRLRTree _ (by decide +kernel)
theorem crest225LRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] 2 0x30a2 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRRRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] 2 0x30a2 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x30a2,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRRRLR
def crest225LRRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xe59,0x1259e,0x156e9,0xa4c,0x19fd,0x9a02,0x2dd9⟩,Move.read,
  (Bits.readTree 7 0x101340000030d400000030d4000000167440000030d400000030d4000000000f002ab98bc20c0000030d400000030d40000001f6600000030d400000030d40037b4000f001e848a02380249f0b19ca00593186a000000186a0040500a129000000c350000000c35002759055b440000061a800000061a801fdbc001e401e849404780249f16d8e20aa2a30d400000030d40152b4122180350de7516e480000016e4809c300ff8c3500811f8a77d800000a77d853a8076461a803dfa4371a000000371a00d6380021400dbb9404d800f4254079c0124f97c030d401fd6e1686c000001686c0527a1200c350082b6045568000004556800000004300155cad7830d40212fc0e69c000000e69c0000016a8c3500927602fdc0000002fdc0000000043000f422809c00124faf3030d4025196091a400000091a400000119461a804e1740cf00000000cf00000000021c00493d7408c35009f5900eca8000000eca8000005e830d40287320188c000000188c000001ecb186a0151fb0062900000003bf000000008900030d5013b00061a501ee000c355035300186a5061a0030d4508d20061a850ac100c3505)⟩
def crest225LRRRRRRList : ℕ → Entry := fun _ => crest225LRRRRRRPage0
def crest225LRRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225LRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] :=
  cover _ crest225LRRRRRRList crest225LRRRRRRTree _ (by decide +kernel)
theorem crest225LRRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRRRR
theorem crest225LRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRRR
theorem crest225LRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRRR
theorem crest225LRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRRR
theorem crest225LR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x21b1,0x4362)] := by
  refine Covers.join 3 0x3289 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LRR
theorem crest225L : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x4362)] := by
  refine Covers.join 3 0x21b1 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225LR
def crest225RLLLLLLPage0 : Entry := .page
  ⟨⟨0,0x4650,0xd3d1,0x14af,0x56be,0x778,0,0x520b,0x3dbe⟩,Move.read,
  (Bits.readTree 9 0x40502d4ac000002d4ac0000013c8000001a8b85e824000005e824000000021c0493e16ae82df18304e061a800000061a801a4883a6e30d402004030d400000030d4013fea16098c350093f789e6b0000009e6b04e4586da630d4024b90231d800000231d81148a1cdb0c350093c30782400000078240391780045001cfdafa6c30d4024e0c1c268000001c2680d3421f7b0c350093b086891800000689182fe280045001ab3ac0f7186a0127190cb2f000000cb2f05c91083e630d4024f4a186f600000186f60af620011600663ab0bc861a804a1c82ea98000002ea981463c21fa8c3500944b859a000000059a002651000458018cba80a100192d281580019f0a820e001b77282c4001e84a831f00249f2c50b1869612a4a0a912000000a912044ae08c6030d4025634145300000014530080f000116006020b1cec61a5c4b11c2516800000251680d74c0022c00bd3564d30c3500972d8398e800000398e8053c000458016e32cf40186a0132250646d000000646d000000008b002ab95baa830d4027a1c096960000009696000000011600493eb980861a80508e809f100000009f1000000335d0c3500a49f809608000000960800000672a186a014c66009040000000904000000cefc30d4029bd4009a80000000928000001eee186a0151110041700000001e800000000890001865014000030d501f700061a502ae000c355036500186a507af0030d450ece0061a850f8200c3505)⟩
def crest225RLLLLLLList : ℕ → Entry := fun _ => crest225RLLLLLLPage0
def crest225RLLLLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] :=
  cover _ crest225RLLLLLLList crest225RLLLLLLTree _ (by decide +kernel)
def crest225RLLLLLRLLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xa61c,0x9548,0x12dce,0x5cc,0,0x7276,0x268a⟩,Move.read,
  (Bits.readTree 9 0x4339406f8461a800000061a80000002d2b20500030d400000030d40000001778b6fc82d160c350000000c3500000000043007a122809580927c2fcc15ae509a86186a000000186a0043fc0e3416c0a0bf46186a000000186a007cc30008800927c5ddd0c3500711a0c350000000c35005afd05a5a30d402152430d400000030d401cf041ad00c3500912f0b6dc800000b6dc86e6400045002191afa1630d4024d4a2b814000002b81419e441f958c3500948c09c8e8000009c8e851d900045001dc12c104186a012af30f72b000000f72b04992085a030d402592c1c7b4000001c7b407d58001160070e8a02840073f6b12e461a804b82c348a400000348a40d1a4233c0c350096ae061698000006169815b800045801ab3ac793186a0129b40a83e000000a83e01b730008b0033e1501f90036ee504d3003d095063f00493e596ce30d4024df410cf60000010cf600000138a061a804a7281bc1c000001bc1c000000022c00aae56afe0c350094a802abe0000002abe000000004580124fad6c1186a012e9b03c3e0000003c3e000000ad2c30d40262c2053200000005320000000011600249eb571c61a804d64805c140000005c14000002af60c35009c1f805b800000005b80000005618186a01398b005a200000005a2000000ac6630d4027462005ce00000005b2000001e83186a013c02002d2000000017600000000890000c350140000186501f700030d502ae00061a50365000c35504d300186a506f80030d450e180061a850f7f00c3505)⟩
def crest225RLLLLLRLLLList : ℕ → Entry := fun _ => crest225RLLLLLRLLLPage0
def crest225RLLLLLRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLLLLRLLLList crest225RLLLLLRLLLTree _ (by decide +kernel)
def crest225RLLLLLRLLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xb8e8,0x6bbb,0xec85,0x753,267,0x6406,0x2f57⟩,Move.read,
  (Bits.readTree 8 0x1126403194186a000000186a000000097a98389e0c350000000c350000000003c80927c2ea51582709c0b17f2e0000017f2e020d00e98165d80c680186a000000186a0073380008800927c5df10c350075c80c350000000c3500550605b8430d4023b462fff2000002fff21b75a1d488c350094ec89991000000999104b6c87c5a30d4025ae0219c800000219c80ef0a001140073f6b043061a804b99c3496800000349681413c224b8c35009687859ce80000059ce81ea2000458019f0a80a1001b7728157001e84a81b200249f2c876186a012b0407e310000007e310000009bc830d20256840d0f8000000d0f80000000116005572b7aec61a804a338134c800000134c8000000022c00927d6f110c350098dc0154500000015450000005ec0186a0137550144a000000144a000000ffe061a704ef740284c000000284c000002fd40c35009db7802ce00000002900000006068186a013d46003bf00000001c1000000008b0001865014200030d501f800061a502af000c355036600186a5058b0030d4509d00061a850b3700c3505)⟩
def crest225RLLLLLRLLRLList : ℕ → Entry := fun _ => crest225RLLLLLRLLRLPage0
def crest225RLLLLLRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRLLRLList crest225RLLLLLRLLRLTree _ (by decide +kernel)
def crest225RLLLLLRLLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x99bb,0xa0cb,0x13268,0x5e3,0,0x701a,0x28be⟩,Move.read,
  (Bits.readTree 10 0x2cac40000061a800000061a8000000222da040bc30d400000030d4000000000f202ab98b4d5c02b37186a000000186a0000000dd8b38a82b718c350000000c3500000000042807a122809500927c2e341555409c2e186a000000186a003de80bb41664d0c043186a000000186a007cb20008800927c5bbe0c35006fea0c350000000c35004ed304d7c30d4020f2830d400000030d401adfe17348c3500906a8c350000000c3500761c80045002191aea6e30d402552e27b3a0000027b3a146da1c6b8c350095e708ce50000008ce5038c5875a230d4025c00221d200000221d20d7401d900c350096d207d2e0000007d2e02e2380045001bd8a80a0001c3a280fb001cfdaf7c830d4025c9c1ddee000001ddee0ab081e758c350097938758e000000758e029c007ac230d4025f081cef6000001cef60a36a00114006b90a0280006c54bee38c350097fe070c600000070c60270887c7c30d40260461bca6000001bca6098dc00114006a0abf498c350097e406c638000006c638246987df630d4025f221aab0000001aab008e0a00114006884a0280006948a0558006acebfb10c350097a9868ac80000068ac8225507fba30d4025eb019d9c0000019d9c08734001140066feb00d861a804bb303289c000003289c10298204d8c3500973506315000000631501f1c8004580195da80a100198eac119186a012e6c0c382000000c38203cf8082f630d4025bda17dfe0000017dfe073f8001160063f0b077861a804b5c82eabc000002eabc0dc9c212e0c350096ac05c060000005c0601aec8004580189aa80a10018cba815800192d282c50019f0a8542001b77286ae001e84a876400249f2c29d186a012c5e0b136000000b136031ad086e430d40256c81511800000151180572000116006020b0fd861a804a51c266dc00000266dc084cc0022c00bd3562de8c350093a083f0d0000003f0d00000000458016e32ca44186a01254a06dbf0000006dbf000000008b002ab95a50e30d4024dd20a274000000a274000000011600493eb4dac61a804b3b40e2a8000000e2a80000029a00c350098578138780000013878000000045800927ad388186a0133ba01caa0000001caa000000a65c30d4026bee027f000000027f0000000011600124eb4ba461a804e3240297800000029780000029b40c35009d198030680000002bf800000536d186a013aac002f500000002b6000000a6f630d40275d00031800000002c4000001d90186a013bde0004f00000000270000000089000061501400000c3501f7000186502ae00030d5036500061a504d3000c355064100186a50a8b0030d451a340061a851b9b00c3505)⟩
def crest225RLLLLLRLLRRLList : ℕ → Entry := fun _ => crest225RLLLLLRLLRRLPage0
def crest225RLLLLLRLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRLLRRLList crest225RLLLLLRLLRRLTree _ (by decide +kernel)
def crest225RLLLLLRLLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x97f4,0x9f80,0x12f61,0x645,313,0x6b87,0x2a9b⟩,Move.read,
  (Bits.readTree 9 0x3b324097d061a800000061a80000002b748088d230d400000030d4000000000f20249f0b750557bc26e4861a800000061a800e0a02dfc59f603134c619a800000619a81a650002200249f1700630d401d93e30d400000030d401048613648c350089150c350000000c3500645d05c3630d40253842825200000282520fee800114008646ba008c3500964409681000000968103dae06d5430d4025dc21fbb6000001fbb60ac501c0d8c3500981e874e880000074e88256e00045001c3a280a0001cfdaf2de30d4025ee61b176000001b176082641d9e8c350097f306881000000688101e77077d030d4025e221907a000001907a06f0400114006948a0280006acebe288c3500969e05d170000005d17017a607bb430d40257b21562c000001562c04b2a001140064b4a02800067c2a06c4006ddca0b08007a12a0de000927cbfb90c35009529846df80000046df8000004388186a012916082600000008260000000008b002dc6583a830d40255be0e4e2000000e4e20000000116005572b4a2461a8049d08146100000014610000000022c00927d69af0c3500970581ca40000001ca4000000532b186a01325c027a100000027a1000000008b00124f5a6ee30d4026b3003a1c0000003a1c0000014d0061a804df0804fe00000004fe0000000022c00249d697b8c35009d3f0053000000005300000005358186a013bb70057a000000053e000000a6dc30d402786e0057e0000000538000001e83186a013e09002d6000000016300000000890000c350140000186501f700030d502ae00061a5041c000c355058a00186a508650030d4510360061a85119d00c3505)⟩
def crest225RLLLLLRLLRRRLList : ℕ → Entry := fun _ => crest225RLLLLLRLLRRRLPage0
def crest225RLLLLLRLLRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3cda2),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRLLRRRLList crest225RLLLLLRLLRRRLTree _ (by decide +kernel)
def crest225RLLLLLRLLRRRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0xc297,0x6723,0xc78a,0x553,0xc4f,0x6cd4,0x29db⟩,Move.read,
  (Bits.readTree 9 0x754301e590c350000000c350000000466f81d74861a800000061a8000000001e40493e177d8a044852658bf59000000bf590106806f20b320060730c350000000c350031fc0004400493e2eb1061a803a45c61a800000061a802875c2b98186a011e36186a000000186a00dc7e0debc61a80491bc4ca40000004ca40201f03afc186a01265711d1c0000011d1c0754d0f15861a8049f504093c000004093c194a40022800e1d14050000e7ed7e0c186a01294b0f28a000000f28a05d3e0808e30d40252541eb40000001eb400c4a41031061a804a5f037ff80000037ff81492c0022c00d2914050800d59d610b8c3500960886fb78000006fb782a4c842b2186a012bf60cccf000000cccf0464f0008b00331d5874e30d402596818638000001863807fac112a061a804b4e02eb20000002eb200e9ac0022c00c65d4050800c96940ac000cf854135000dbb941bd800f42541eb00124f962dc8c35009728858e800000058e801a22046e1186a012f650aaf9000000aaf9030020008b00301058f8430d40260101326800000132680431a00116005e9ab278861a804ba981fddc000001fddc000000022c00b71967680c35009667037608000003760800000004580155cad5d3186a012db405c720000005c72000000abaa30d402632c0962800000096280000000116003d08a028400493eb572c61a804d4340e5a4000000e5a4000002ad28c35009c2a013b780000013b78000000045800927ad63e186a013a4801c240000001c24000000ac0430d4027818026aa00000026aa000000011600124eb569861a804f940028580000002858000002adb0c35009f8680296800000028100000056d2186a0140ec004d20000000243000000008b0001865014200030d501f900061a50367000c35504d500186a509d60030d4512630061a8513ca00c3505)⟩
def crest225RLLLLLRLLRRRRList : ℕ → Entry := fun _ => crest225RLLLLLRLLRRRRPage0
def crest225RLLLLLRLLRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3cda2,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRLLRRRRList crest225RLLLLLRLLRRRRTree _ (by decide +kernel)
theorem crest225RLLLLLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x3cda2 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xd48,0xde2),(0x3b150,0x3cda2),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLLRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xd48,0xde2),(0x3cda2,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLLRRRR
theorem crest225RLLLLLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLLRRR
theorem crest225RLLLLLRLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLLRR
theorem crest225RLLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLLR
def crest225RLLLLLRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xad79,0x8e3e,0x112f7,0x5dc,0x1949,0x7045,0x2f90⟩,Move.read,
  (Bits.readTree 6 0x2129402daa30d400000030d400000017847034e2186a000000186a000000000790124f85fec5b9cc227985fe74000005fe740af0030805abf42fecc61a800000061a801b8e0002200249f1701830d401c4f030d400000030d40147ba14848c35008b680c350000000c35006ecb06aa230d402522028e5c0000028e5c1954c1dd78c35009633866e780000066e78228f80045001b77280a0001e84a80fb00249f2c3a0186a012fdd085d700000085d70000009e4030d402686a0aeda000000aeda000000011600493eb696861a804d3a00c694000000c694000002d908c35009ca800bbd8000000bbd8000005cf0186a01434f011ba00000008bb000000008b00061a50142000c35501f900186a503670030d45063e0061a8507a400c3505)⟩
def crest225RLLLLLRLRLPage1 : Entry := .page
  ⟨⟨1,0x4650,0x96ed,0xa368,0x11d54,0x589,0x1887,0x75f2,0x301a⟩,Move.read,
  (Bits.readTree 9 0x727f00dca0c350000000c3500000004c8300a98061a800000061a80000003616a980499d186a000000186a0000000008200f424501270124f85e3457a84247cc603c000000603c00736825385939430a1461a800000061a801b8a0002200249f165ac30d401bb9e30d400000030d4012e9611010c35008cba8c350000000c350069e18589c30d402525227286000002728615c6a190f0c3500926d08604800000860482f840686c30d40253e61e4d4000001e4d40a5ee00114006acebad28c350095e086e4e8000006e4e8225486ef430d40258f41a8c4000001a8c407f481c290c350096c806590000000659001cc1800450018cba80a000192d280fb0019f0a81b1001b772820c001e84a826700249f2f25230d4025c2e1842a000001842a066a61d060c3500975185d008000005d00816f2800450018082f5ac30d40260fa154ba00000154ba0463600114005e9abe538c350099410474c000000474c0046b800450016e32c10d186a01338507b970000007b97000000008b002ab95974630d40264880b732000000b732000000011600493eb4a0461a804e3840c8b4000000c8b400000298f8c35009f6f80c148000000c1480000073a630d402890c018c000000018c00000014e9c61a8050c9c0174c000000174c000002032186a01473c005a600000002e9000000008a0001865014100030d501f700061a502ae000c355036500186a507ab0030d450d5a0061a850ec000c3505)⟩
def crest225RLLLLLRLRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLLLRLRLPage1)
    [crest225RLLLLLRLRLPage0]
def crest225RLLLLLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
def crest225RLLLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLLLLRLRLList crest225RLLLLLRLRLTree _ (by decide +kernel)
def crest225RLLLLLRLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xb428,0x6db9,0xe4cd,0x6c6,0xb67,0x6ebc,0x324d⟩,Move.read,
  (Bits.readTree 8 0x40de80d5cc61a800000061a800000023c3a0eeae30d400000030d4000000000f20249f0b760c350036800bc16000000bc1601b5906fb0b192062dc0c350000000c35003b1d8004400493e2ebf461a803b11c61a800000061a802a2f42bd4186a011bfe186a000000186a00f4e10e03861a804a3b44c064000004c0642e3943f1d186a0125fb10e9e0000010e9e07cec0835e30d40255001e39a000001e39a0d47c00116006aceb0fb861a804b3343a140000003a14019d9822b60c35009695863b580000063b5826e60004580192d280a10019f0a8157801b77281b2801e84a820d80249f2c7b5186a012f8d0b709000000b709043050943830d4025f12160ea00000160ea0831400116005e9ab311c61a804c88c23b280000023b28092980022c00b71968c60c350099148368a800000368a800000004580155cadd52186a013164051500000005150000000008b00249f5b94c30d402726c05a000000005a00000001757861a804f5900552c000000552c00000228a0c34f8a0980054880000005488000005f30186a0143e50085f0000000404000000008b00030d5014200061a501f9000c35502b000186a506430030d450b3f0061a850ca500c3505)⟩
def crest225RLLLLLRLRRLList : ℕ → Entry := fun _ => crest225RLLLLLRLRRLPage0
def crest225RLLLLLRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRLRRLList crest225RLLLLLRLRRLTree _ (by decide +kernel)
def crest225RLLLLLRLRRRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xe9c8,0x3ddc,0x4819,708,0x3475,0x72ad,0x275d⟩,Move.read,
  (Bits.readTree 9 0x6e740a0f630d400000030d4000000112940fa8e30d400000030d4000000000f00249f0b6f839bb43140c61a500000061a5011fe422442e27a1ca5e30d400000030d400cbbc1960186a010ce3186a000000186a009e700801c61a804784051ab80000051ab8221dc230d186a0121780ea01000000ea0104f1b0008a0036ee50140003d09501f500493e5a2f061a804864c36bb80000036bb811c4429f6186a0122020ca80000000ca8003c7b0008a002f4d5acfc61a80489382e5a8000002e5a80c1702cd7186a0123210b103000000b10302a310b60461a804903c2a338000002a338090300022800adf14050000b0fd407d800b7196e41186a01248c0a1d9000000a1d901f1b0bbec61a8049588266c400000266c4061600022800a7d56f7a186a012694087940000008794004fb0008a0029325c44c61a804a6dc1f574000001f5740000000228009eb140ab000aae5751f186a012d6b0736e000000736e000000e7ac61a804c29c1a528000001a52800000002280086457f9f186a0131e30590a000000590a000000008a001e84501f600249f587f030d4026a96089d600000089d60000010e8461a804e8700c00c000000c00c000000022c00493d62250c35009e718113600000011360000004429186a013ecd017640000001764000000008b0009275892230d4027fb40220e000000220e00000111f861a80502d002de40000002de4000000022c00124d62248c3500a0f5002ed00000002ed0000004574186a014427005f200000002d5000000008b0001865014200030d502b000061a5041e000c355058c00186a50e140030d4510ea0061a85119d00c3505)⟩
def crest225RLLLLLRLRRRLList : ℕ → Entry := fun _ => crest225RLLLLLRLRRRLPage0
def crest225RLLLLLRLRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRLRRRLList crest225RLLLLLRLRRRLTree _ (by decide +kernel)
def crest225RLLLLLRLRRRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xa064,0x979f,0x11619,0x574,0xb72,0x734d,0x2cf1⟩,Move.read,
  (Bits.readTree 9 0x780b8141c8c350000000c35000000054f041357461a800000061a8000000001e40493e178c0a42d853da0c350000000c35001cf186058b0f985fed0c350000000c3500445c0004400493e2df0461a8036f2861a800000061a802ab6c2963186a011383186a000000186a00e2b20dc2c61a804aa6c5cb84000005cb843c91839da186a0129d5129c200000129c209fb80008a0039fb5f53461a804af583ef74000003ef741b1443ee4186a012d0b0e596000000e59605e2f0008a0035675821630d4025c521be00000001be000b5ec107bc61a804b7b435efc0000035efc15b980022c00cc7561620c350096a7067ca80000067ca828e40439d186a012c9f0c78f000000c78f04ca90008b0031975014200325a502b00033e15041c0036ee50588003d095063e00493e5891630d40258421810e000001810e090c0115d861a804adb02e554000002e55410f140022c00c04162f60c35009498054b980000054b981c38800458017a6ac80d186a01284a08f5d0000008f5d010a30951030d4024fba106ec00000106ec000000011600587ea0284005b8cb2efc61a8048cc81b5e8000001b5e8000000022c00aae56b0f8c350091db028c800000028c8000000004580124fad732186a01290c0384a000000384a000000ae1430d40258b004d5e0000004d5e000000011600249eb595461a804c3a40541400000054140000023a30c34e899a70050e000000050e0000005839186a0137130093e000000045f000000008b00030d5014200061a501f9000c355036700186a508680030d450f870061a8510ee00c3505)⟩
def crest225RLLLLLRLRRRRLLList : ℕ → Entry := fun _ => crest225RLLLLLRLRRRRLLPage0
def crest225RLLLLLRLRRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x49b3)] :=
  cover _ crest225RLLLLLRLRRRRLLList crest225RLLLLLRLRRRRLLTree _ (by decide +kernel)
def crest225RLLLLLRLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xca8b,0x4ee5,0x77ee,0xb52,0x1055,0x7313,0x25e1⟩,Move.read,
  (Bits.readTree 9 0x470039e68c2ff000000c2ff0000005cfb046b40ba29800000ba29000000003c00927c2ccd85d4a86c388c1d5000000c1d501b35071c8a45305fb80bc36800000bc3682a300004400493e2e20061a80371bc61a800000061a80252682318186a0110cf186a000000186a00edfd0b1fc61a8046b104279c000004279c191d432da186a011ba3102e200000102e2063e10d31861a8047204415b000000415b01ade40022800d59d754a186a011e430dd24000000dd2404dd60da7c61a8047e643288800000328880fc183750186a0120780c147000000c147039370008a0031975014000325a501f60033e1503620036ee50418003d09504ce00493e5dfc861a80483a42d390000002d3900beb038c9186a0121ec0afef000000afef02d580008a0030105e65861a80488f829d3c0000029d3c09c343a67186a0123980a03f000000a03f022510008a002e8950140002f4d5ed3c61a8048d34262700000026270072343c3e186a0123d1092220000009222017f60008a002d025f34461a80498141fcc0000001fcc0011480022800b0fd407d800b7197ed1186a0128e40762a000000762a000000873e30d40258be0daa6000000daa60000000116004f58a0282005572b0f8461a804cc5c1828800000182880000021ed0c35009b688275d800000275d8000000045800f42280a100124fac470186a013987041d600000041d600000088de30d4027570071b600000071b60000000116002ab8b11b061a804ef000bf20000000bf200000022320c35009e548134e000000134e00000000458007a1280a1000927ac440186a013dc101d880000001d88000000880e30d4027de4028800000002880000000011600124eb0e9461a805036002a500000002a5000000220b0c3500a0900028a800000028a80000044db186a01433f00565000000029a000000008b0001865014200030d501f900061a50367000c355064300186a50e180030d4513c70061a85152f00c3505)⟩
def crest225RLLLLLRLRRRRLRList : ℕ → Entry := fun _ => crest225RLLLLLRLRRRRLRPage0
def crest225RLLLLLRLRRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRLRRRRLRList crest225RLLLLLRLRRRRLRTree _ (by decide +kernel)
theorem crest225RLLLLLRLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRLR
def crest225RLLLLLRLRRRRRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x5890,0xc8b9,0x14678,0x51d,0x748,0x78d1,0x3467⟩,Move.read,
  (Bits.readTree 9 0x27cb81a13461a800000061a80000003ebfc265f861a800000061a8000000001e00493e179311dfb0fa5b186a000000186a004e200c48ac458559f0c350000000c350044980004280493e2c120bef086bea8b7c9000000b7c90402f0429061a80409e861a800000061a803a08432a430d40254f422e7a0000022e7a106701d6d186a0130db0de3d000000de3d042740fa58c35009909064a180000064a181a518402630d402656416f640000016f6405164001140064b4a027e0067c2a03e8006ddca0552007a12a06bc00927cb09f0c350099b68581d800000581d811eb8434230d40265661538a000001538a03f7c00114006020b10c0c3500992485225800000522580e45844f230d40262a413b640000013b640302000114005d12a0280005e9ab1740c3500984984bec8000004bec80a21846a830d4025f40123b400000123b40205600114005a04b1c00c350096c6844440000004444005168004500161fa80fb0016e32c88630d40256580f426000000f4260000013a50c350095d7038a100000038a100000000450013d6280a000155cad49430d40255600c46e000000c46e00000196f8c350094fa8278e000000278e0000000045000f42280a000124faff4430d40251fe07828000000782800000107cc61a804b9c40a554000000a554000000022c00493d61150c35009a1080f4f8000000f4f800000420c186a0136b0014db00000014db000000008b0009275835030d402749e015e400000015e4000001074861a804f0e40159c000000159c0000020f50c35009e8f801570000000157000000422b186a013ef8001c600000000ee000000008b0000c350142000186501f900030d502b000061a5041e000c355058b00186a50d5d0030d45119b0061a8512fe00c3505)⟩
def crest225RLLLLLRLRRRRRLList : ℕ → Entry := fun _ => crest225RLLLLLRLRRRRRLPage0
def crest225RLLLLLRLRRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x49b3)] :=
  cover _ crest225RLLLLLRLRRRRRLList crest225RLLLLLRLRRRRRLTree _ (by decide +kernel)
def crest225RLLLLLRLRRRRRRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x52eb,0xcbe5,0x14e63,0x512,0x53f,0x7566,0x3328⟩,Move.read,
  (Bits.readTree 10 0x4e20839a40c350000000c3500000007c98052f10c350000000c350000000003c00927c2ce3182e01061a800000061a80369fc3c88bd9b06bd48b814800000b8148456d07d30c350080540c350000000c350074fd8604861a804a8d84515c000004515c20c9837f230d4025fec1d48c000001d48c0bf581df7186a01330a0cd5c000000cd5c0424d0f578c35009a0385d2f0000005d2f01aa30004480192d2809f0019f0a80f9801b7728154001e84a81ae00249f2ff4c61a804d0642d670000002d6700ccec2036186a01345b0abce000000abce02bba0008a0030105828061a804cf4829698000002969809f642114186a01336709ffc0000009ffc0245f0008a002e8950140002f4d5868c61a804cd4026e640000026e64083d021e4186a01332b09924000000992401f8f0008a002d645883c61a804ca10255bc00000255bc073002248186a0132210925f000000925f01a960008a002ca050140002d025890461a804c224231e800000231e8059b022c1186a012ff80872b000000872b012c50008a002b7c50140002c3f50418002dc658ce861a804bc7c2062c000002062c03970239e186a012dc707a320000007a320077e0008a0029f558fb861a804b0501c680000001c680000000022800a4c9654d186a012c0306b580000006b58000000008a0027ac502ac002ab95a15c61a804af241771400000177140000030a5186a012b7304b840000004b84000000008a001e845014000249f5f3f461a804ab480e540000000e540000003f6f186a0130cf027690000002769000000008a00124f5ff3461a804d8880730c000000730c000003fa3186a01395f013aa00000013aa000000008a0009275fd0c61a804f5f0029340000002934000003f7e186a013f5d0050d000000050d000000fe8061a80500e8009fc00000009fc000003feb186a014229001dc00000000f2000000008a0000c350140000186501f600030d502ac00061a50418000c355058400186a510e30030d45151e0061a8515c300c3505)⟩
def crest225RLLLLLRLRRRRRRLList : ℕ → Entry := fun _ => crest225RLLLLLRLRRRRRRLPage0
def crest225RLLLLLRLRRRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRLRRRRRRLList crest225RLLLLLRLRRRRRRLTree _ (by decide +kernel)
def crest225RLLLLLRLRRRRRRRLPage0 : Entry := .page
  ⟨⟨1,0,0x9d3e,0x92ab,0xaeb4,0x179d,0x2281,0x7c2f,0x269d⟩,Move.read,
  (Bits.readTree 9 0x183f20718030d400000030d40000001cf340f78630d400000030d4000000000f00249f0bb8047d7c283645e5ac000005e5ac055082c0c4da8c33dd8617d800000617d81ad20002200249f168be2eeb019daa2f4d2000002f4d20c30218e1186a00f808186a000000186a00b3460dd10c350088038949f000000949f03f8987e0461a80443dc3bd74000003bd740f07821e0186a0111090e574000000e5740389108cac61a804482839aec0000039aec0fdb00022800c9694050000cf85407d400dbb940aa800f42540d7c0124f962d1186a0114240bf8d000000bf8d01f8908fa861a804529c2d9bc000002d9bc0642c2450186a01150f0ae5e000000ae5e013630008a002e8950140002f4d592bc61a80456002959800000295980324024f3186a0116be09e2c0000009e2c007730008a002d025958861a8045cec25b1c0000025b1c0078425d9186a01181d092b900000092b9000000008a002b7c50140002c3f502ac002dc65998861a80463ac240dc00000240dc0000026fb186a0119b808de50000008de5000000008a0029f559e6861a804699422dec0000022dec000002831186a011b45089160000008916000000008a00286f501400029325a27461a80471ac2116400000211640000029f6186a011def07f6c0000007f6c000000008a002625501400027ac50418002ab95ad8061a8047e581e9d0000001e9d0000002ceb186a012131075720000007572000000008a0023185b7bc61a80490301b090000001b0900000000228008645718b186a01279c061db00000061db000000b93861a444dc1c16b980000016b980000000228006ddd40500007a1140d8800927d7105186a0135dc045c900000045c9000000c57861a804edb00e3c0000000e3c0000003135186a013d4702e8b0000002e8b000000008a000f425014000124f5c45061a804fadc08e500000008e500000030e5186a01401a0184d000000184d000000008a0009275c4c461a8050594047500000004750000003116186a0141d200c0d0000000c0d000000008a0004935c35861a8050b98018b400000018b40000031b1186a0146a50056c00000002ce000000008a0001865014000030d502ac00061a50418000c355063a00186a513060030d4517460061a8518ad00c3505)⟩
def crest225RLLLLLRLRRRRRRRLList : ℕ → Entry := fun _ => crest225RLLLLLRLRRRRRRRLPage0
def crest225RLLLLLRLRRRRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLRRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x40646,0x42298),(0x2ff3,0x304a),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRLRRRRRRRLList crest225RLLLLLRLRRRRRRRLTree _ (by decide +kernel)
def crest225RLLLLLRLRRRRRRRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xc81e,0x4982,0x5334,0x74e,0x253b,0x6fa8,0x2cc7⟩,Move.read,
  (Bits.readTree 11 0x240068e917c040000017c040000008e3a08d8116f470000016f4700000000780124f85bcc1dd6017be83067600000306760cdd6113d186a00d64f164ed00000164ed062310c0f8c3500839a0c350000000c35006a818791861a804716848bc80000048bc81d518228f186a011d5b1049200000104920664408fec61a8047d8c36b6c0000036b6c12dc00022800cf854050000dbb9407d400f42540aa80124f9664a186a011fda0c383000000c38303a6409dcc61a80483202e148000002e1480d1cc0022800bd3568de186a01210f0b004000000b00402ea50a63c61a80488982b3e0000002b3e00b3e429cf186a0121e90a677000000a677027480008a002ca050140002d025a86461a8048b04291600000029160099ec2a70186a0122c90a11a000000a11a0243e0008a002bdd5aab061a8048d50270ac00000270ac080ec2b11186a01233d099ad00000099ad01e1d0ad0061a8048e60264a800000264a8078f00022800aba54050000ac69407d800adf140d8800b0fd4161000b7196b61186a012382095dc00000095dc01b030ae6461a8048e84256c800000256c806e780022800aa216bc9186a01239a093fa00000093fa01a4b0aff861a8048fa024fc80000024fc806bdc0022800a8994050000a95d6c24186a0123a20903400000090340172d0b12861a804901023aac0000023aac0583c0022800a7116c75186a01240b08c630000008c63013ee0b28c61a80490b022b300000022b3004aa00022800a5894050000a64d40ab000a7d56ca8186a0124df08665000000866500e6b0b41c61a804941420ba80000020ba802d400022800a3416d34186a0125bf07ae20000007ae2002b90008a00286f501f60029325b77861a8049e741dae4000001dae4000082edb186a0127830748f000000748f000000008a0026e85be8861a804a43c1c56c000001c56c0000000228009895407d8009eb14272000aae57132186a012cbf06a9c0000006a9c000000d5b461a804c13c1851c000001851c00000002280086457a2e186a013457052800000005280000000008a001e84501f600249f583da30d4026ca607e5e0000007e5e00000106d861a804ec540ae84000000ae84000000022c00493d61310c35009eda80f970000000f970000004241186a013f86015300000001530000000008b0009275855630d40280f201eca0000001eca0000010a6061a805051c029800000002980000000022c00124d61320c3500a13b802a500000002a5000000434a186a0144d70058d00000002a6000000008b0001865014200030d502b000061a5041e000c355058c00186a518be0030d451c490061a851cfc00c3505)⟩
def crest225RLLLLLRLRRRRRRRRList : ℕ → Entry := fun _ => crest225RLLLLLRLRRRRRRRRPage0
def crest225RLLLLLRLRRRRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRLRRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x40646,0x42298),(0x304a,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRLRRRRRRRRList crest225RLLLLLRLRRRRRRRRTree _ (by decide +kernel)
theorem crest225RLLLLLRLRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] := by
  refine Covers.join 2 0x304a ?_ ?_
  · rw [show Tree.lower ![(0xd95,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 2 0x304a = ![(0xd95,0xde2),(0x40646,0x42298),(0x2ff3,0x304a),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRRRRL
  · rw [show Tree.upper ![(0xd95,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 2 0x304a = ![(0xd95,0xde2),(0x40646,0x42298),(0x304a,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRRRRR
theorem crest225RLLLLLRLRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRRRR
theorem crest225RLLLLLRLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRRR
theorem crest225RLLLLLRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRRR
theorem crest225RLLLLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRRR
theorem crest225RLLLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRRR
theorem crest225RLLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLRR
theorem crest225RLLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRLR
def crest225RLLLLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xa39c,0x9960,0x12eab,0x5df,0x98a,0x71bb,0x2798⟩,Move.read,
  (Bits.readTree 6 0x860100b300c350000000c350000000593c80feec61a800000061a8000000001e40493e17670b031846068c284800000c28481b4987790b3a3062278c350000000c350038b60004400493e2f378619803931861a800000061a80264802fa8186a01168616a000000016a000c2ba0f15c61a8048e4c3b638000003b6381518c21718c3500914104f3a0000004f3a006ea00045801b77280a0801e84a80fb80249f2cb33186a0121ad07a380000007a38000000adb830d40249420a672000000a672000000011600493eb588c61a804b5480b8f0000000b8f0000002b6f8c350098c100aec8000000aec8000005876186a013b3d0107d0000000810000000008b00061a50142000c35501f900186a503670030d45063f0061a8507a600c3505)⟩
def crest225RLLLLLRRLLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x67ee,0xcdae,0x16a2c,0x57f,0,0x7401,0x2bbd⟩,Move.read,
  (Bits.readTree 9 0x7e0800000186a000000186a0000000af8601120186a000000186a0000000e38103437186a000000186a00000000078013d625011c0155cc5827a8222c0c350000000c35000000052dec1a41c61a800000061a8000000001e403d091404780493e17e1144500b0bf186a000000186a004f760d282ce7a1694230cca0000030cc80e4a20010e0124f8bfb430d401ac2a30d400000030d40120fc1dad186a010a2d186a000000186a00d1b7090d061a80495405968000000596803360000228010c8d697a186a012cd20f8af000000f8af049ff0b06861a804baa439d440000039d44101f42d4d186a0130280d499000000d499035450008a003874501400039fb5bacc61a804c2903301400000330140c0442f44186a0130220c5b6000000c5b602cad0008a00362a5bf3c61a804bdd02f9b8000002f9b80a0f03052186a012e8a0b6e9000000b6e9023760008a0034a4501400035675c1dc61a804afcc2a4ec000002a4ec06ab831a6186a012a6609b440000009b44010460008a00325a501400033e1504180036ee5063a003d09507a500493e5ca0861a8049dbc2129800000212980000039e7186a0126d10722a000000722a000000008a002ab9586a630d4024bfa0a76e000000a76e000000011600493eb1e4861a804bdb40b870000000b8700000023e30c35009bd580b7f0000000b7f00000047f1186a013bb500b6a0000000b6a000000901e30d4027b3c00b500000000b50000001f04186a01424d00428000000023500000000890001865014000030d501f700061a502ae000c355036500186a505880030d450e0d0061a850f7200c3505)⟩
def crest225RLLLLLRRLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLLLRRLLPage1)
    [crest225RLLLLLRRLLPage0]
def crest225RLLLLLRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
def crest225RLLLLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLLLLRRLLList crest225RLLLLLRRLLTree _ (by decide +kernel)
def crest225RLLLLLRRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xbb2c,0x5dae,0xd153,0x7dd,1,0x6527,0x2f75⟩,Move.read,
  (Bits.readTree 9 0x5ca602a3c0c350000000c35000000072d3848bc0c350000000c350000000003c00927c2e76186a005cdf186a000000186a004e21089b0b070864270c350000000c35003b1e0004480493e2c09230d401de8030d400000030d4015f72195b8c35008b0d0c350000000c350070490740430d402484a27fd80000027fd81418400114008646b057461a804a2784c1e8000004c1e828c5822880c350094938852c800000852c83dce846cd186a0129e70f420000000f42006e520008b003874501420039fb5913830d40256f41b202000001b2020b7f212b2c61a804b664318d400000318d413fd80022c00d59d667d0c3500973c05a610000005a610221b04f36186a012e0b0a75f000000a75f03b8f0008b00325a501420033e1502b00036ee504d5003d095064100493e5a24630d40257c40f222000000f222000001513461a804bb781b07c000001b07c000000022c00aae570408c3500962e0252e800000252e800000004580124fae19f186a013102032a300000032a3000000c2d030d40268cc046140000004614000000011600249eb82c061a804e5d804cbc0000004cbc0000030a08c35009ded8048f800000048f80000061bf186a013d130054400000004c9000000c3bc30d4027b0a005b400000004f2000001ea3186a013f180032a000000017500000000890000c350140000186501f700030d502ae00061a50365000c35504d300186a506f80030d450e1b0061a850f8300c3505)⟩
def crest225RLLLLLRRLRLList : ℕ → Entry := fun _ => crest225RLLLLLRRLRLPage0
def crest225RLLLLLRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRRLRLList crest225RLLLLLRRLRLTree _ (by decide +kernel)
def crest225RLLLLLRRLRRLLPage0 : Entry := .page
  ⟨⟨1,0,0xacac,0x9993,0xdb5f,0x1b88,0x1502,0x759e,0x1fc9⟩,Move.read,
  (Bits.readTree 8 0x5651800000c350000000c35000000048418053cc61a800000061a8000000001e405573165ace069bc30d400000030d400000014344d908173cc61a800000061a80000000021c03d091404b00493e16e344d7a42777061a800000061a8009564217c2a4ce1497830d400000030d4007400130015f8c0d17e186a000000186a00448200089007a125013e00927c5c2e0bfb2073868c2e8800000c2e8825d507d6861a804378461034000006103421f642294186a010f86150400000015040077490008a00432359a6061a80441c84287800000428780c08c27a9186a01121e0e445000000e4450117f0a40861a8044fd83718c000003718c0547c0022800e1d14050000e7ed69ca186a01151c0ca37000000ca3700a360ab1461a80459142fa30000002fa30011880022800d59d6bae186a0118ee0b866000000b866003760b3b061a80466102bf50000002bf50000000022800c9694050000cf8540ab000dbb94133800f425418e40124f96dc6186a011c3a0a615000000a615000000c1e861a8047cf426fac0000026fac000000022800b71972b4186a0124a1089b900000089b9000000008a002ab95cbf861a804c2041d65c000001d65c0000032eb186a0134ea060590000006059000000008a001e845014000249f5cadc61a804e12412b480000012b48000003261186a013a670344b000000344b000000008a00124f5cb1461a804f28c0987c000000987c00000327e186a013d2201a4b0000001a4b000000008a0009275c81861a804f944037680000003768000003325186a0144d400ab500000005c2000000008a00030d5014000061a502ac000c355041800186a507a60030d450ec00061a8510de00c3505)⟩
def crest225RLLLLLRRLRRLLList : ℕ → Entry := fun _ => crest225RLLLLLRRLRRLLPage0
def crest225RLLLLLRRLRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3cda2),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRRLRRLLList crest225RLLLLLRRLRRLLTree _ (by decide +kernel)
def crest225RLLLLLRRLRRLRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x9fc5,0x8e2b,0x108b4,0x11ac,0,0x6ee7,0x2c6f⟩,Move.read,
  (Bits.readTree 11 0x22a2c049b030d400000030d400000012185041c165cc61a800000061a80015500021c0493e16df8505ec28e3461a800000061a801518023c42c3ec18a8430d400000030d40103e0001120124f8bf71186a00e317186a000000186a00b3410c09461a804457861a800000061a803a134377f186a0120ab15a980000015a980a4cb0ea1061a804870c4fb08000004fb08252240022801005940500010c8d7e0e186a01224812e170000012e170859e0feac61a804907443e000000043e00194f80022800ee0960b88c3500926f88287000000828702fc58423a186a0125500fb5e000000fb5e05a3a0008b0039375861830d4024c6e1e38c000001e38c0a9c610f9061a8049cac3a050000003a05013d400022c00dec54050800e1d140ac000e7ed62bc0c3500946e87a000000007a0002d30045fe186a0129380f1ec000000f1ec059e20008b00368c58c9030d4024e8e1d852000001d8520ac3c1190061a804a2d8358440000035844113400022c00d7214050800d8a963a88c350093928740f000000740f02a3e84788186a0128530e3aa000000e3aa051770008b00353658f3a30d402511c1b994000001b994099a000116006a0ab1ee461a804a76c32b8c0000032b8c0fa2c24270c35009520064c100000064c101f3d00045801a21280a1001a52281b3801ab3ac8be186a012a2c0c45c000000c45c03aff0924230d402553017822000001782206944001160066feb25e061a804ad342c4c8000002c4c80b3300022c00cc75654a8c35009605855a400000055a4014b804baf186a012ceb0a385000000a3850242c0008b0031975014200325a503670033e1509d60036ee50e1e003d095104000493e5989030d40259fe102660000010266000001454061a804ad901df2c000001df2c000000022c00b7196b248c3500953d835cf80000035cf800000004580155cad652186a012ea705ad90000005ad9000000ac9830d40264c60940c000000940c0000000116003d08a028400493eb58b461a804d76c0e460000000e460000002afd8c35009c8a013ba80000013ba8000000045800927ad685186a013b2101c3e0000001c3e000000aca030d402798a026c400000026c4000000011600124eb57fc61a804fbf40285c000000285c000002b2d0c35009fdb0027080000002708000005718186a0141eb004640000000225000000008b0001865014200030d501f900061a50367000c35504d500186a508680030d4519890061a851af200c3505)⟩
def crest225RLLLLLRRLRRLRList : ℕ → Entry := fun _ => crest225RLLLLLRRLRRLRPage0
def crest225RLLLLLRRLRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRRLRRLRList crest225RLLLLLRRLRRLRTree _ (by decide +kernel)
theorem crest225RLLLLLRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x3cda2 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xd48,0xde2),(0x3b150,0x3cda2),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRLRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xd48,0xde2),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRLRRLR
def crest225RLLLLLRRLRRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x9c77,0x8e2e,0xee05,0x1c3f,0,0x6ded,0x29b7⟩,Move.read,
  (Bits.readTree 12 0x3a3680e12061a800000061a800000021a8485481850461a800000061a8000000002200493e178004b0442bc0c61a800000061a8012bb027862a43a18e6a30d400000030d4010f10001120124f8b0720c35006d880c350000000c35004b2305bac30d402118a30d400000030d401bed819cf8c35008aba89c378000009c378394786bd030d3a2312a297600000029760164b80011400802ca0280008646bcb08c35008be708dcc0000008dcc036988762630d402312a209480000020948098541dca0c35008c8c87af90000007af90218100045001d5f280a0001dc12f8c230d402332e1e330000001e330081661e5d0c35008cdb8767a000000767a01f0b80045001cccafa1e30d40234141d06a000001d06a076c41eb28c35008d45871cf00000071cf01c6280045001c6aa80a0001c9bafb7c30d402354a1bd26000001bd2606a681efb8c35008d6486ef00000006ef001a9480045001c21afc5e30d40235e61ba5e000001ba5e06a441f2e8c35008d8f06d7e8000006d7e819ed00045001bf0a80a0001c092fd1230d40236921b15e000001b15e064f81f5e0c35008d8d86b6b8000006b6b818bb00045001bc02fde030d40237841abce000001abce062861f8c0c35008dbb0690b800000690b8174580045001b8f280a0001ba7a8156001bd8a82c2001c3a2842e001cfdafea230d402374e1a20c000001a20c05bda1fb18c35008df5867b980000067b98167080045001b6aafefe30d402383219e520000019e52059d61fcf0c35008e078675c000000675c0166500045001b52280a0001b5eaff4c30d402388a1978c000001978c055a61fed0c35008e18064d900000064d9014c680045001b2da80a0001b462c00b186a011cfc0c8a6000000c8a60293f0808e30d4023a821912000000191200538200116006bf2b021861a804754031eec0000031eec0a62c20460c35008f2c0608480000060848122b80045801acba80a1001ae428158001b152c0ba186a011ebf0bef6000000bef602312081ee30d4023bb41789800000178980424000116006a6cb04c861a80477002eb94000002eb94083780022c00d41560d18c35008f2d05c470000005c4700fee04200186a011de90b128000000b12801a1f0008b003442501420034a4503670035675848430d4023e2c152480000015248029b210c6861a8047e6027ecc0000027ecc037980022c00cc7561f00c3500906d84a178000004a17802ba8004580192d280fc8019f0a8656001b7728bab001e84a8cbc00249f2c5bb186a012436089320000008932000000949a30d4024f68100de00000100de0000000116005b8cb288461a804ab7c1c428000001c428000000022c00aae564e50c3500989f8304780000030478000004ab1186a01340a050560000005056000000008b001e845014200249f5953230d4026e6007bb60000007bb60000012bf861a804e9280c7ec000000c7ec00000257c0c35009d8a81435000000143500000000458007a1280a1000927acae3186a013beb01ecd0000001ecd000000951c30d4027b2202ace0000002ace000000011600124eb288861a804ff1402d100000002d100000025338c3500a05a002c000000002c00000004b5a186a01435d0042e0000000229000000008b0001865014200030d501f900061a50367000c355058c00186a5091f0030d4523790061a8524e200c3505)⟩
def crest225RLLLLLRRLRRRList : ℕ → Entry := fun _ => crest225RLLLLLRRLRRRPage0
def crest225RLLLLLRRLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRRLRRRList crest225RLLLLLRRLRRRTree _ (by decide +kernel)
theorem crest225RLLLLLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRLRRR
theorem crest225RLLLLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRLRR
theorem crest225RLLLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRLR
def crest225RLLLLLRRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xaecf,0x880e,0xfb60,0x6f2,0x2756,0x69aa,0x3519⟩,Move.read,
  (Bits.readTree 8 0x45c800416461a800000061a80000002e90606a1830d400000030d4000000000f20249f0bee8b5e3843ba0beff000000beff015e005d50b6f785f088c350000000c35002ba38004400493e2de1461a8039d8861a800000061a802398427bf186a011d75186a000000186a00caa70c89c61a80490cc4b320000004b32025eb038d9186a0126f60f463000000f463059ee0f28061a804a2dc3861c000003861c137cc3e79186a012a5b0d030000000d030042b10008a00325a501400033e1501f60036ee502ac003d095036200493e5801630d40259c215bf40000015bf4054841124861a804c100225b400000225b4002f40022c00b71964d88c350098c983e2e8000003e2e800000004580155cad5e8186a0130ec05ca40000005ca4000000008b00249f5bb1630d4026ee8065520000006552000001799061a804f51c05ff40000005ff4000003e0b186a01423a00c140000000c14000000bea830d40282d800d860000000c60000001eee186a0144bd0041a000000021600000000890001865014000030d501f600061a502ad000c355036400186a506400030d450a830061a850be900c3505)⟩
def crest225RLLLLLRRRLLList : ℕ → Entry := fun _ => crest225RLLLLLRRRLLPage0
def crest225RLLLLLRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLLLLRRRLLList crest225RLLLLLRRRLLTree _ (by decide +kernel)
def crest225RLLLLLRRRLRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x58a9,0xcf7a,0x12a7f,0x853,0x10fb,0x854d,0x29b4⟩,Move.read,
  (Bits.readTree 11 0x30b900c07461a800000061a80000003d37c23c4461a800000061a8000000001e00493e16d44b9d42cbd45d094000005d0940a32c2921512a0c8371705f000001705f04c090008600927c5d762f1381a6682895a000002895a08c42170a30d401fc6230d400000030d4015ce81bb030d40226b4210aa00000210aa0c23c1f7430d40237e21a1be000001a1be04efe1068186a011e540b511000000b511016dd000890033e15013d0036ee501f1003d09502a500493e58c30c35008fe40511c000000511c0046a048a461a804839c26b500000026b5000df8269c30d40246e4160da00000160da03668137c186a01255b0afff000000afff01b8609658c350090ef04b228000004b2280086800448016fb2809f001713a80f9801744a81540017a6acab861a804878c2448c000002448c0000026c830d40247b6119400000011940000000011200587ea027c005b8cb425186a01259f088120000008812000000a7b0c3500939c041bf80000041bf80000000448014992d75461a804a2701fb80000001fb80000002d8e30d40253a80f476000000f4760000000112004c4aa027c004f58a0550005572b7a6186a012862071920000007192000000cf88c350094dd833fa80000033fa80000000448010c8af16c61a8049fd415c440000015c440000000224007a11407cc00927d63c6186a0129cc043ac00000043ac000000b4f861a804ae040b8b4000000b8b4000000022800493d6d59186a0133b8022980000002298000000b54861a804d60405d700000005d70000000022800249d6d5b186a01393f011880000001188000000b54461a804e76002f2c0000002f2c000000022800124d6d10186a013bb10060f000000060f000000b4a061a804f31c00c700000000c4000000205b186a013f8a002400000000136000000008a0000c350140000186501f600030d5036200061a504ce000c355063a00186a510200030d4513a40061a85150600c3505)⟩
def crest225RLLLLLRRRLRLList : ℕ → Entry := fun _ => crest225RLLLLLRRRLRLPage0
def crest225RLLLLLRRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4362,0x4798)] :=
  cover _ crest225RLLLLLRRRLRLList crest225RLLLLLRRRLRLTree _ (by decide +kernel)
def crest225RLLLLLRRRLRRPage0 : Entry := .page
  ⟨⟨1,0x7d00,0x1330,0x11a9d,0x1b4e0,0xd7b,0,0x8bbb,0x31ec⟩,Move.read,
  (Bits.readTree 9 0x849800000186a000000186a0000000c1a70020a186a000000186a0000000d1fe01afa186a000000186a00000000078013d625011c0155cc5ec9106282186a000000186a00000008e9a86ea18c350000000c350008400003c807a122808e80927c2ce3b43f2f861a800000061a80138802a5e81a1ec30d400000030d4012474000f20124f8b5f1763e0a5dc186a000000186a00a4100f9030d401f34430d400000030d4017fc2162e30d40239861eb5a000001eb5a099641a1430d4024e2e17d540000017d54028101c4830d40256b815edc0000015edc014de1cce30d402521014b6a0000014b6a00ade001100064b4a02780067c2a03e0006ddca0548007a12a06ae00927cbd3c30d4024b3a137b000000137b0000001ed230d40253a212ede0000012ede0000000110005e9abf2a30d4024bec11d540000011d540000000110005b8cb136186a012bcc0859f000000859f00000097c0c3500980b83e378000003e3780000000448013d62809f00155cacc6461a804860c1a714000001a714000002eb030d40247240adb0000000adb00000000112003d08a027c00493ebe4e186a012a6b045440000004544000000a0e461a804a2a40c1d0000000c1d0000000022800493d6d40186a0129ce018f700000018f7000000b54061a804e6e8032280000003228000002d56186a01413f006480000000648000000b57461a805138800c900000000c90000002da8186a014c1c0018a00000000e4000000008a0000c350140000186501f600030d502ac00061a50362000c35504cd00186a509bd0030d450df10061a850f3b00c3505)⟩
def crest225RLLLLLRRRLRRList : ℕ → Entry := fun _ => crest225RLLLLLRRRLRRPage0
def crest225RLLLLLRRRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLLLLRRRLRRList crest225RLLLLLRRRLRRTree _ (by decide +kernel)
theorem crest225RLLLLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] 2 0x3151 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] 2 0x3151 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRLRR
theorem crest225RLLLLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] 0 0xd48 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] 0 0xd48 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRLR
def crest225RLLLLLRRRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xb343,0x53ba,0xb614,0x6f9,32,0x694b,0x34ec⟩,Move.read,
  (Bits.readTree 8 0x133501db58606f400000606f4000002fdd42639c5ce40000005ce3c00000001e00493e165d450b682d32861a800000061a801bc283a3630d401e28030d400000030d4015b9816d70c35008f100c350000000c35008a3c0763230d402516a290020000029002197721ede8c3500936c08b4c8000008b4c854ae80045001cfdac131186a0125140fbad000000fbad0773a0874230d402523e1bfc4000001bfc40ce5000116006aceb15d061a804a9d032d100000032d101652c23c58c350095f285d800000005d80027530004580192d280a10019f0a8158001b772820e001e84a826900249f2c9921869912bc40aa8f000000aa8f042dc0983030d4025dc213596000001359606ee600116005e9ab39e061a804c35020a300000020a3008d0c0022c00b7196a200c350099f7831bd00000031bd000000004580155cadc2e186a0134d004aff0000004aff000000008b00249f5ba9430d40271ba06646000000664600000174a461a804edfc08c540000008c54000000022c00493d6e3d0c35009fde8099100000009910000004b291869a1425d0092c000000092c000000baf030d402849c008c000000008bc000001eee186a01453c0041400000001f600000000890001865014000030d501f700061a502ae000c355041c00186a507af0030d450d620061a850e1600c3505)⟩
def crest225RLLLLLRRRRLLList : ℕ → Entry := fun _ => crest225RLLLLLRRRRLLPage0
def crest225RLLLLLRRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRRRRLLList crest225RLLLLLRRRRLLTree _ (by decide +kernel)
def crest225RLLLLLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x940e,0x810c,0x106dd,0xc68,0,0x67f7,0x3a8e⟩,Move.read,
  (Bits.readTree 11 0x1c308093bc30d400000030d40000001063b09415186a000000186a000000000790124f85ad02c5ac0ff062f1e0000002f1e0071aa1e902cdaa17b3c30d400000030d4010a92001100124f8bdca186a00e8ce186a000000186a00b2b00c2c461a80472e461a800000061a80419dc3eca186a012cc21437100000143710cf3c0831430d4024f10225420000022542135e210ed461a804a7a040bcc0000040bcc232f40022c00e1d14050800e7ed63060c3500958887eec0000007eec0441a84751186a012d280fc60000000fc6008dfc0008b00362a5909e30d40257f81de1c000001de1c0ed94124d461a804babc3cd8c000003cd8c20d800022c00d41564dc0c3500975407612800000761283c9184a84186a012f650e9f3000000e9f3073420008b003442501420034a4502b00035675958430d40259321d19a000001d19a0e69c12e1461a804b74839dc40000039dc41cb74258b8c3500975b8670c800000670c82e12800458019a7280a10019bfacb48186a012ed80c9a3000000c9a30592e0977430d4025a721943e000001943e0b2e200116006576a028400663ab31dc61a804bffc305b800000305b814f7c26850c3500982d05ead0000005ead02898800458018fc2cd8f186a0130420b912000000b91204e2609c6830d4026226168f800000168f8095ba0011600626aa028400632ea05600064b4a0c860067c2a151a006ddca1962007a12a1ace00927cb3b1c61a804c6482bd88000002bd88120dc27e00c3500984c8530500000053050206f800458018082d0f0186a0130280a086000000a08603d730a43030d4025ede133d800000133d80715e00116005d12a0284005e9ab4b5c61a804b54022ea80000022ea80b55c29e88c350095ad0361a000000361a002288004580161fa80a10016e32d79f186a01293b0621b000000621b000000008b002ab95c4d230d40252d2092200000009220000000011600493eb8dd861a804b9200c8b4000000c8b40000031870c3500991f811b300000011b30000000045800927ae38d186a013524019760000001976000000c6f230d4026e700228a000000228a000000011600124eb8cd061a804e730023d400000023d40000031be8c35009d6e802418000000235000000647e186a013cdb003bc00000001c2000000008b0001865014200030d501f900061a50367000c35504d500186a50a8d0030d4518d50061a851a3c00c3505)⟩
def crest225RLLLLLRRRRLRList : ℕ → Entry := fun _ => crest225RLLLLLRRRRLRPage0
def crest225RLLLLLRRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLLLLRRRRLRList crest225RLLLLLRRRRLRTree _ (by decide +kernel)
theorem crest225RLLLLLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRLL
  · rw [show Tree.upper ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRLR
def crest225RLLLLLRRRRRLLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x52cd,0xe3c7,0x182be,0xbf5,0,0x74cf,0x2e2d⟩,Move.read,
  (Bits.readTree 11 0x7fa800000186a000000186a0000000d3190004d186a000000186a0000000fe4a00dbb186a000000186a00000000078013d625011c0155cc58de6811b68c350000000c35000000053b301125c61a800000061a8003260001e403d091404780493e17701433208f71186a000000186a006d600854166890bd1d1864e000001864e056eb0008800927c58140c0f0865d20c350000000c350050b30799c61a804411c61a800000061a8039c9c28d9186a012c9311b8a0000011b8a0862c0aefc61a804b5d83eb24000003eb24155802ce5186a012ee40e110000000e11003ac90008a003874501400039fb5bbf461a804c7583a608000003a608119d42ee8186a0130ad0cf7c000000cf7c030590008a00362a5bfac61a804ca7433db00000033db00ca3c305f186a0131cd0c5b5000000c5b502b1d0c73c61a804d7a8359bc00000359bc0ec280022800d1094050000d291407d800d59d7206186a01341d0d4ed000000d4ed03a360c4f861a804cb302f134000002f134093a80022800cec17139186a0131ad0b8e3000000b8e3022dc0008a00337f5c54061a804c0f02cc9c000002cc9c07e7c0022800cc7571d7186a012ef10acc1000000acc101bb40c9d461a804b83429b340000029b34060880022800c65d4050000c9694106000cf8541e9800dbb94272000f425429f40124f97296186a012a9609b1f0000009b1f010d20cfe061a804a400243e000000243e002a1c0022800bd357511186a0125b0081b000000081b0000000008a002dc65dfa461a7c491541d028000001d028000000022800aae560b90c3500912a829e380000029e3800000004580124fac5a7186a012a3b03bc40000003bc40000008ab830d4025f540538c000000538c000000011600249eb169061a804d33807ae80000007ae80000022a48c35009b8a80ab60000000ab60000000045800493ac5ce186a01394e00f540000000f540000008a9e30d40274a00159200000015920000000116000926b147c61a804eee801614000000161400000229d8c35009e3f0015e000000015e0000004547186a013cde0015b000000015b0000008a9c30d4027a1a00156000000015600000186a013d3b000020000000000000000007900003050130000061501e70000c35029e0001865035500030d504c300061a50631000c355079f00186a50b2e0030d45168c0061a8517f200c3505)⟩
def crest225RLLLLLRRRRRLLLList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRLLLPage0
def crest225RLLLLLRRRRRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLLLLRRRRRLLLList crest225RLLLLLRRRRRLLLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRLLRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x3e63,0xefa5,0x18c39,0xf15,43,0x7c74,0x335c⟩,Move.read,
  (Bits.readTree 10 0xd770001d3186a000000186a0000000908b025ec8c350000000c350000000003c80927c2c3c284c6136aa2fb2a000002fb2a0abe01394582f42bf046169c000006169c19a2c0021c0249f1714c5fbb8375c8592a800000592a81967c2ae430d4021d0830d400000030d401b1541d5d186a01308613058000001305809f030f598c3500983d0718900000071890207580044801cfdac18c30d40266f41a508000001a50806f2010c28c35009924861ef00000061ef0176f00045001ab3ac6d430d4026e90195a000000195a006f0a11878c3500993485aca0000005aca0131d8004500198eac6fe30d402636e15f700000015f70045cc11f48c35009858854af00000054af00f7b000450018cba80a000192d281560019f0a820c001b77282c1001e84a831b80249f2c8a230d4025ef8146100000014610035e2125f8c3500972384e5f0000004e5f00b69000450018082ca6a30d4025a7412e0e0000012e0e0265a12d20c350095e58486100000048610076700045001744a80a00017a6acb5c30d4024f26108120000010812007da13798c3500937b03e770000003e77000000004500161fa80a00016e32d09230d4024d220ec96000000ec960000015c88c3500936e836d780000036d780000000450013d6280a000155caddda30d4024ac80be1c000000be1c000001c310c350092038264080000026408000000045000f42280a000124fac00d186a0126eb03ad30000003ad3000000fef461a804c0380a4f0000000a4f0000000022800493d7fdd186a01383a01ecb0000001ecb000000ff3461a804ec900537c000000537c000000022800249d60150c35009f508079580000007958000007fb830d402802a014f400000014f40000000114000926bfd60c3500a12a002ae00000002ae0000007f9230d4028700005500000000550000001feb8c3500a209000a800000000a80000004032186a014558000e40000000077000000008b000061501410000c3501f7000186502ad00030d5041a00061a50586000c35506f300186a50e0f0030d4515260061a85168b00c3505)⟩
def crest225RLLLLLRRRRRLLRLList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRLLRLPage0
def crest225RLLLLLRRRRRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRLLRLList crest225RLLLLLRRRRRLLRLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRLLRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x8db7,0x95df,0x10113,0x134f,17,0x7097,0x3099⟩,Move.read,
  (Bits.readTree 10 0x3ad7c0e92c61a800000061a80000002e445d741b27061a800000061a8003e80002100493e160e4511c82545c5eaec000005eaec1194020ee2b50c1803230d400000030d4010d6e001120124f8bc8b186a00d726186a000000186a00af1e0af5461a804531461a800000061a804070c37c7186a01216a1235e000001235e093280edac61a8048cec4332c000004332c1d8fc3cd4186a0124470f611000000f611065180008a003874501400039fb5f93861a804951838d140000038d141686420378c3500936687067800000706782d3884107186a0126f30d12b000000d12b04f030008b0034a4501420035675842630d4024f1619bfe0000019bfe09ac6109f861a8049f5c324000000032400128280022c00cdfd61660c3500943f060268000006026822328004580198eac3b6186a0129bd0b774000000b77403e610891c30d402533015856000001585606b800011600632ea02840064b4a06ce0067c2a0b16006ddca0f5a007a12a10c600927cb16cc61a804ab3c2a308000002a3080d338235a8c350095e584ff98000004ff981721800458018082c798186a012d02092880000009288024dd0008b002f4d592d830d40252560e706000000e7060000000116005b8cb3a3861a8049e5c19b800000019b80000000022c00aae5699f0c350094b502b170000002b170000005334186a012dc70464c000000464c000000008b001e845014200249f5a62830d402639606c680000006c680000014b7461a804d678096080000009608000000022c00493d69a98c35009c2500d898000000d89800000533a186a013a2e012620000001262000000008b0009275a71630d40276a401ad00000001ad00000014df061a804f0cc024200000002420000000022c00124d699c0c35009ec10025c00000002540000005416186a013fda0045b0000000218000000008b0001865014200030d502b000061a5041e000c355058c00186a50a8d0030d4513d10061a85153a00c3505)⟩
def crest225RLLLLLRRRRRLLRRList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRLLRRPage0
def crest225RLLLLLRRRRRLLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRLLRRList crest225RLLLLLRRRRRLLRRTree _ (by decide +kernel)
theorem crest225RLLLLLRRRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLLRR
theorem crest225RLLLLLRRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLLR
def crest225RLLLLLRRRRRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x817f,0xba84,0x1395d,0x5ab,0x1d8b,0x7c5f,0x314a⟩,Move.read,
  (Bits.readTree 8 0x689e80ed38c350000000c350000000457a80c04461a800000061a80000002a0200af1030d400000030d4000000000f201e848a023c0249f0b490a78d849210c350000000c35002710072d15fee0c4b1186760005f186760714f0008700927c5eec185350d656186a000000186a00936a0dbc0c350087378c350000000c350074e584be030d402530a26f360000026f3614e9e156b0c350094de87861800000786182a6105b9230d40257801bde2000001bde20940017848c3500968f865ff00000065ff01ea88004500192d280a00019f0a80fb001b7728156001e84a81b080249f2e10830d4025f62175160000017516062bc18fa0c35009836055238000005523812d1000450017a6ae6a230d402651c11a260000011a26011f800114005b8cbb858c350099c483d570000003d57000000004500155cac016186a01330705bca0000005bca000000008b00249f597f430d40270b6063b000000063b0000001337c61a804f84005dd80000005dd80000026bd8c3500a0298059b800000059b8000004e88186a01464d0097900000004ba000000008b00030d5014200061a501f9000c35502b000186a5063f0030d450a800061a850be500c3505)⟩
def crest225RLLLLLRRRRRLRLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x4597,0xe06b,0x15f7f,0xa17,0x567,0x760b,0x334d⟩,Move.read,
  (Bits.readTree 9 0x1742008fe230d400000030d400000010d10085d9186a000000186a000000000790124f859da183bed0c350000000c350036b005762a4441529a30d400000030d40174dc0010c0124f8b3e82f30a1af222eb5c000002eb5c122a41242186a00fec9186a000000186a00e6950d160c3500932608a060000008a060451b878ec61a804bbec35288000003528810950205e186a0130e00c431000000c4310380a0844461a804bfe82d104000002d1040b6000022800c9694050000cf85407d400dbb940aa800f42540d7c0124f961e1186a012ea60a7d8000000a7d8025d708a8461a804b1bc269600000026960071e80022800bd35637b186a012a7008e100000008e10013ce0924861a804a58c211c800000211c8034c00022800b0fd4050000b719654e186a0126170749b000000749b000000a1ac61a8049ac41b098000001b0980000000228009eb14050000aae56b9b186a0125e505e190000005e19000000d1f061a804943c12ed80000012ed80000000228007a114050000927d7f1a186a012518039650000003965000000fb4c61a804b4c40a004000000a004000000022800493d7e31186a0136a0015aa00000015aa000000fa2461a804ed4c02a480000002a48000003ec0186a013d6b005320000000532000000fb7c61a804f98c00a480000000a48000003f3b186a0140a8001d700000000f4000000008a0000c350140000186501f600030d502ac00061a50362000c35504ce00186a50a7e0030d450ebd0061a85101400c3505)⟩
def crest225RLLLLLRRRRRLRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLLLRRRRRLRLPage1)
    [crest225RLLLLLRRRRRLRLPage0]
def crest225RLLLLLRRRRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d951)
def crest225RLLLLLRRRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLLLLRRRRRLRLList crest225RLLLLLRRRRRLRLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRLRRLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0xac89,0x685a,0xb7e2,0xdc4,0xd01,0x6bc3,0x3482⟩,Move.read,
  (Bits.readTree 9 0x21e441934461a800000061a8000000316382810861a800000061a8000000001e00493e160cc4c044243445eac0000005eac00df683d645ae342ce9061a800000061a8015180002200249f1758c30d401b12030d400000030d401965414910c350087b98c350000000c35008ea586a2a30d402416222832000002283211f9a1e058c350091c78770e800000770e834f487f5c30d4024ab81afd0000001afd00b60e105a861a8049a2831a980000031a9813f5c0022c00c9694050400cf85407dc00dbb940ab400f42540d8c0124f961c70c350093a385f178000005f17825128448a186a01281c0b5bc000000b5bc044460008b00301058b2630d40251f015cd40000015cd407ec811c7061a804a39c2d320000002d320123140022c00ba254050800bd3563db8c3500951084ff10000004ff101be6849d7186a012d730897400000089740231b0008b002c3f50142002dc65984230d40264fe0d4ea000000d4ea0000000116005572b5a1861a804cc2413ecc0000013ecc000000022c00927d6bd28c35009c0581b6c8000001b6c8000005768186a013b5f025f900000025f9000000008b00124f5afe630d4027b180368800000036880000015f2461a804fce004a700000004a70000000022c00249d6bbc0c3500a0ba004d580000004d580000058d2186a0145e5009a0000000048b000000008b00030d5014200061a502b0000c355041e00186a509d60030d450e1a0061a850f8200c3505)⟩
def crest225RLLLLLRRRRRLRRLList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRLRRLPage0
def crest225RLLLLLRRRRRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRLRRLList crest225RLLLLLRRRRRLRRLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRLRRRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xa9ef,0x79a7,0xa4f3,0xfd0,0x225b,0x72af,0x2f7c⟩,Move.read,
  (Bits.readTree 12 0x58ed023678c350000000c3500000006dab042a08c350000000c350000000003c00927c2f3512a85083e417ae20000017ae201f400bdb144e80c4de17fe00000017fe005dfa0008800927c5a460c2b7868dd0c186800000c18683a6886f7061a80415c861a800000061a803772822de186a0119d0124d600000124d607c3209e3461a8046a383ed50000003ed50168f029fc186a011c5e0e86a000000e86a04ec90ab7c61a80476e4354a000000354a0108dc0022800c9694050000cf85407d800dbb940ab000f42540d840124f96c49186a011e5b0cca1000000cca103cb30b33861a8047ba430d9c0000030d9c0d9140022800c0416d84186a011ef10bd62000000bd620317e0b75861a8047e202ec34000002ec340c21c0022800bbad6e26186a0120130b81a000000b81a02ee90b9c061a6047e942c7a0000002c7a00a68c0022800b89d4050000ba2540ab000bd356ec218698120720afb4000000afb4028110bb8c61a60483202b64c000002b64c09a040022800b6556f0c186a0121300ac2e000000ac2e025c30bd6861a5c47e982a6a0000002a6a008e3c0022800b4cd4050000b5916f9d1869b11ee40a7a3000000a7a3021ef0bfdc61a80483502bef8000002bef80ad883013186a0120fb0af9e000000af9e02b9f0008a002cb850140002cd15bff061a80484202a850000002a850097ac300d186a0121740a99d000000a99d025cd0008a002c875c0d061a80484482a554000002a55409730304b186a0121610a946000000a9460261e0008a002c5750140002c6f502ac002ca0504ce002d025c0b461a804855828ac40000028ac407dd8302c186a01221509db80000009db801a990008a002c0e5c16061a804890426fc80000026fc806524307d186a012265099370000009937016d50008a002bac50140002bdd5c2a061a8048a7825ee80000025ee80574830dd186a0122ca096d500000096d50157e0008a002b4b5c41061a8048a8c24d900000024d900483c3134186a012302092760000009276011b70008a002ae950140002b1a502ac002b7c50584002c3f50d56002dc65c54461a8048ca023bcc0000023bcc03b4031a5186a0123a808ac80000008ac800b080008a002a575c77461a804910420c640000020c6400dfc0022800a7d57280186a01263707d220000007d22000000008a0029325d05861a804a5541d8d0000001d8d00000000228009eb140d8800aae577b1186a012f21067a200000067a2000000853e30d402652a0a6be000000a6be0000000116003d08a028200493eb143c61a804d9d81007400000100740000022630c35009da60164300000016430000000045800927ac561186a013e3f01ffe0000001ffe0000008a7030d402804a02b9c0000002b9c000000011600124eb134061a8050aec02d800000002d8000000229f8c3500a1b5002bf80000002bf8000004619186a01462c00531000000028e000000008b0001865014200030d501f900061a50367000c35504d500186a51b960030d451fd80061a85213f00c3505)⟩
def crest225RLLLLLRRRRRLRRRLList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRLRRRLPage0
def crest225RLLLLLRRRRRLRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x40646,0x42298),(0x30a2,0x30f9),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRLRRRLList crest225RLLLLLRRRRRLRRRLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRLRRRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x903a,0x889e,0xe153,0x13c1,0x5b6,0x6d94,0x3637⟩,Move.read,
  (Bits.readTree 10 0x3af100000061a800000061a80000003861f48a0c34430d400000030d4003e800010a0249f0b10626496140762efd0000002efd008ca01ffa2b41216f9630d400000030d400fdba001100124f8bbd81860e0d915186a000000186a00a41d0a42861a804260c61a800000061a804505034a0186a011ae112bfd0000012bfd0a9b50df6461a8047fbc43af00000043af023f2c0022800e7ed7bac186a0123191104f000001104f0a0150f74461a804913042b240000042b24266a83eab186a0125570fbc7000000fbc7085b00008a0034a4501400035675fdc461a80490903a210000003a2101a68c3fbd186a0125730d1ac000000d1ac0573a0008a00331d5811230d4024c7e18fce0000018fce0a12a1059461a8049b942fc9c000002fc9c12abc0022c00c65d4050800c96940ab800cf854134000dbb9418f000f42541bc80124f9613b8c350093a985dba0000005dba0242c842ed186a0127b20b729000000b7290455e0008b003072586c830d4024ffe1660c000001660c084fa10f8461a804a2042bc38000002bc380fef00022c00beb94050800c04162240c350094930546c800000546c81d4f844d8186a0128330a6f4000000a6f4039ce0008b002eeb58a7230d402522413f5a0000013f5a0694a00116005d12a03f2005e9ab188861a804a774251c400000251c40abcc23ae8c350095ab048538000004853814a0000458016812c854186a012cc2084d800000084d80201e0008b002c3f501f9002dc6594d430d40253440d36e000000d36e00000140e861a804a1d8186800000018680000000022c009eb14050800aae56a7d0c3500943082acb8000002acb80000054fc186a012cb6045870000004587000000008b001e845014200249f5a9cc30d402617006ac80000006ac8000001526c61a804d37c094b000000094b0000000022c00493d6a9a0c35009bbb00d470000000d47000000551a186a013957012060000001206000000008b0009275aae430d40274ce01a3c0000001a3c000001558c61a804ed20023580000002358000000022c00124d6a978c35009e490024f80000002478000005607186a013ed80046f000000021c000000008b0001865014200030d502b000061a5041e000c355058c00186a50f8e0030d4517610061a8518c900c3505)⟩
def crest225RLLLLLRRRRRLRRRRList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRLRRRRPage0
def crest225RLLLLLRRRRRLRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x40646,0x42298),(0x30f9,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRLRRRRList crest225RLLLLLRRRRRLRRRRTree _ (by decide +kernel)
theorem crest225RLLLLLRRRRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] := by
  refine Covers.join 2 0x30f9 ?_ ?_
  · rw [show Tree.lower ![(0xd95,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] 2 0x30f9 = ![(0xd95,0xde2),(0x40646,0x42298),(0x30a2,0x30f9),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLRRRL
  · rw [show Tree.upper ![(0xd95,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] 2 0x30f9 = ![(0xd95,0xde2),(0x40646,0x42298),(0x30f9,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLRRRR
theorem crest225RLLLLLRRRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLRRR
theorem crest225RLLLLLRRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLRR
theorem crest225RLLLLLRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRLR
def crest225RLLLLLRRRRRRLLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x7721,0xc2c1,0x14867,0xa60,0x1288,0x74e5,0x31bb⟩,Move.read,
  (Bits.readTree 9 0x3b6040272c61a800000061a80000002606a038e830d400000030d40000001567f04a66186a000000186a0000000007900f4245011e0124f858ac28e92139b630d400000030d4009c40110a2c5fe17bbe30d400000030d400c7ee001100124f8b141184eb0d6f417a700000017a7007f810f4d0c35008a3d8c350000000c35006a458502a30d4024d082918a000002918a1723c151b8c3500944c07f410000007f4102fd900045001cfdad9dc30d40254dc1d7d4000001d7d40a9a017090c350095d986c648000006c648246300045001ab3adf4e30d4025a561a0b4000001a0b40871618288c350096ae86471000000647101f7e0004500198eae20230d4025c3c1818000000181800737e18c88c3500969885be50000005be5019a4800450018cba80a000192d281560019f0a820c001b77282c2001e84a831c80249f2e46430d40258c8160ae00000160ae05c6419750c350095f40550380000055038150d000450018082e73430d402564014658000001465804aa21a2e8c3500954784e9d0000004e9d010a680045001744a80a00017a6ae8d230d4024cf61049600000104960000000114005b8cbbf70c35009280039b000000039b0000000004500155cac146186a01251f056320000005632000000008b00249f5981e30d402574c05d860000005d86000001333861a804c938058f000000058f00000026ab0c35009a778055680000005568000004e76186a013ae1008db000000045e000000008b00030d5014200061a501f9000c35502b000186a507ab0030d450ec50061a85102c00c3505)⟩
def crest225RLLLLLRRRRRRLLLList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRRLLLPage0
def crest225RLLLLLRRRRRRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLLLLRRRRRRLLLList crest225RLLLLLRRRRRRLLLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0x7ba6,0xb2c7,0xf3e4,0x23bb,0xf8f,0x765e,0x2d51⟩,Move.read,
  (Bits.readTree 9 0xe8a20202c186a000000186a000000099844450191b861a800000061a80021b0002180493e16e984819030d1861a800000061a8013880207a29cca196e230a4e0000030a4e0b400001120124f8bade17d390d912175f800000175f8067f90822061a8041ecc5f8fc000005f8fc3484428d9186a010bdd1155e000001155e0630b0a99c61a80439e03848400000384840b5000022800e7ed6cc9186a01103a0d497000000d4970270b0b7e061a8044470330b400000330b4090a80022800d59d6f311869f111260be29000000be290199a0bedc61a80448502e438000002e43805c940022800cc75704e186a01128e0b31d000000b31d013c80c22c61a7c44d0428d000000028d00019d80022800c65d4050000c96940ab000cf854106000dbb94161000f425418e80124f970bc186a011514099080000009908000700c83c61a80459d02643c000002643c000000022800bd35731a186a0119aa08c180000008c18000000008a002dc65d85061a80476ec20c4c0000020c4c000003951186a01228207a120000007a12000000008a0027ac50140002ab95ebd861a804b7ec1a6a8000001a6a8000003acc186a013ab70573c000000573c000000008a001e845014000249f5ea9c61a804ff9810ddc0000010ddc000003b00186a014607036f400000036f4000000eb8c61a8051d480b334000000b3340000000228003d094050000493d7ab3186a014878022750000002275000000ea3061a805259405e080000005e08000000022800249d7a24186a014b8900c510000000c51000000e9dc61a80530b0017f800000017f8000003b3d186a0150bb004be0000000286000000008a0001865014000030d501f600061a50362000c355058400186a50a7e0030d4511990061a85130200c3505)⟩
def crest225RLLLLLRRRRRRLLRList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRRLLRPage0
def crest225RLLLLLRRRRRRLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLLLLRRRRRRLLRList crest225RLLLLLRRRRRRLLRTree _ (by decide +kernel)
theorem crest225RLLLLLRRRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] 0 0xd95 = ![(0xd48,0xd95),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRLLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] 0 0xd95 = ![(0xd95,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRLLR
def crest225RLLLLLRRRRRRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x8162,0x8dbc,0xfc30,0x107f,2,0x68c1,0x399e⟩,Move.read,
  (Bits.readTree 10 0xc33c05a28186a000000186a000000085a0847bf0bbc3000000bbc3000000003c80927c2e7b1365708a4b175f000000175f004fbd0c98164e50b481185820000018582074ed0008800927c5c130c350072260c350000000c350052e284d0630d40246522c656000002c6561b10818878c3500926a08d720000008d720452e8686830d4024e7a1f734000001f7340c5141ab30c3500945a87323000000732302ac200045001c3a280a0001cfdaee0e30d402523a1bdda000001bdda0a3161be10c350094f906b950000006b950269280045001b152f10c30d402563819db60000019db6090461ca68c350095f5063dd80000063dd8220680045001a52280a0001ab3af44630d40256f21854c000001854c080ee1d4a8c3500961e85fac0000005fac01f4e000450019bfaf5f630d4025a9a174420000017442075de1dae0c3500968b05b0a0000005b0a01c180004500195da80a000198eaf79430d4025ade164d800000164d806bae1e1a8c350096f18571c000000571c01974800450018fc2f93830d4025bea154f400000154f4060bc1e8d0c35009782853488000005348816d78004500189aa80a00018cba815600192d282c20019f0a842e001b772853f001e84a859a00249f2fb1630d4025ef4145740000014574055f61ef88c350097a584ef18000004ef181392800450018392fc9430d4025fd812cac0000012cac0432400114006020bfa68c350098a204810800000481080ea58404e186a0131c0089650000008965017dc0008b002e8950141002f4d5824c30d4026a560e658000000e6580000000116005b8cb17a861a804d9f819fe00000019fe0000000022c00aae568bb8c35009ae1826470000002647000000004580124fad51a186a013c0b035ab00000035ab000000a98e30d40282a004b320000004b32000000011600249eb54f061a805138406cb80000006cb8000002a920c3500a3930093b000000093b0000000045800493ad566186a0148b800d8b0000000d8b000000aaae30d40293880124000000012400000000116000926b54b061a8052cf0012a000000012a0000002aad8c3500a5df00125000000012500000055db186a014d0f001f400000000f4000000008b0000c350142000186501f900030d5036700061a504d5000c355064300186a50bf70030d45180c0061a85197300c3505)⟩
def crest225RLLLLLRRRRRRLRLList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRRLRLPage0
def crest225RLLLLLRRRRRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRRLRLList crest225RLLLLLRRRRRRLRLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x93c7,0x6fa0,0x8427,0x24cb,0,0x6979,0x30e0⟩,Move.read,
  (Bits.readTree 9 0xb2cc248445e790000005e790000002e1063f48294d8b69f000000b69f00fa00004380927c2c7407a5f856720b370800000b37081f4004ad84bf342f0646176800000617681f3cc002240249f178fe2f75a1a9242d7a6000002d7a60eeae10170c350084b98a85a800000a85a858bf0515830d40216c02158a000002158a0db2c15198c350086f206dda8000006dda81ede80045001cfdad93830d4021d541996c000001996c06a6616bd8c350087dd05e808000005e80815c800045001ab3adc9030d40222441593600000159360415417df8c350088d10542e000000542e00f638603230d40224d613bba0000013bba02d400011400632ea02800064b4a03ec0067c2a06c4006ddca099c007a12a0b0800927cb83f0c350089f184ce20000004ce200a640623630d402280212182000001218201a0600114006020b8b08c35008a7a8418f800000418f800ae000450017a6ae52c30d4022dee0fc82000000fc82000081a098c35008c1e83d2a0000003d2a000000004500161fa80a00016e32e9f030d40237480e6b6000000e6b6000001c1b0c35008f8283598800000359880000000450013d6280a000155caf4e430d4024c5c0ba22000000ba22000001d288c35009a3c0264400000026440000000045000f42280a000124faf47430d402724a075c800000075c8000001d470c35009ef9017f580000017f580000074de30d4027f3c04e380000004e380000000114001e84a028000249ebd2f8c3500a07b00ee08000000ee0800000747e30d40284b4028860000002886000000011400124ebcf20c3500a24e8054a800000054a800000746e30d4028a5000a440000000a40000001ed4186a014926003c300000001f500000000890001865013f00030d501f500061a50361000c355058300186a50be90030d45124e0061a8513b700c3505)⟩
def crest225RLLLLLRRRRRRLRRList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRRLRRPage0
def crest225RLLLLLRRRRRRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRRLRRList crest225RLLLLLRRRRRRLRRTree _ (by decide +kernel)
theorem crest225RLLLLLRRRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRLRR
theorem crest225RLLLLLRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRLR
def crest225RLLLLLRRRRRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x8f30,0x8180,0xded2,0x8a5,0xddf,0x70ad,0x3836⟩,Move.read,
  (Bits.readTree 10 0x1b69a0362030d400000030d40000001b08014f9a30d400000030d4000000000f00249f0b8c051e482b36861a800000061a801bc3026b230d401a49c30d400000030d4019f4210d78c350089630c350000000c35008ec4859ac30d4024bac2174800000217481042619950c350093bf877a100000077a1030b90690e30d40250d41be88000001be880b05c00114006acebb028c35009583866cd00000066cd0268106f8230d402558818c5e0000018c5e090ba1c490c350095e705ec20000005ec202138000450018cba80a000192d280fb0019f0a81b1001b772820c001e84a826700249f2f38e30d4025af217dca0000017dca08d281d5b8c3500965705d9a8000005d9a8220d8761a30d40259ce16970000001697007d8e00114005f5ca0280006020bda60c3500977605457000000545701a768782230d4025dfa13b860000013b860574400114005d12a0280005e9abe7d8c350097b304b0b0000004b0b012d387be630d40260f211cd00000011cd003eee00114005a04bf6f8c350098d2840760000004076009518004500161fa80fb0016e32c142186a01375c06c6d0000006c6d000000008b002ab95985030d4026f500a1a4000000a1a4000000011600493eb509c61a804ecb00dde0000000dde00000029f30c35009fd40134000000013400000000045800927ad479186a01427e01b9b0000001b9b000000a89c30d4028918025b800000025b8000000011600124eb4fa461a8051cd0027780000002778000002a230c3500a40d0026400000002640000005502186a014a930044d0000000216000000008b0001865014200030d501f900061a50367000c35504d500186a50bf30030d4511a20061a85125500c3505)⟩
def crest225RLLLLLRRRRRRRLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x3697,0xf215,0x17a73,0x154d,537,0x7d1d,0x3935⟩,Move.read,
  (Bits.readTree 8 0x366700000061a800000061a80000002650205c7430d400000030d4000178000f20249f0bc789e500497c0bed5000000bed482af90790160660be5e17da10000017da10536d0008700927c5d7d17e2f0c17e1617b000001617b0802e0ba90c350080438c350000000c3500764307b7461a80499243ec90000003ec901b89c2322186a012e930c50f000000c50f033da09b2c61a804d44034bf80000034bf81163c277c186a01310a0c31b000000c31b03b870008a00325a501400033e1501f60036ee502ab003d095036000493e59a8061a80499b424c240000024c24050cc28e1186a0122de07c7d0000007c7d000000008a002dc65aeb861a80487701bc94000001bc94000000022800aae57335186a01217205d9e0000005d9e000000f5f461a8047d8c12dfc0000012dfc0000000228007a114050000927d619f0c350091f481d2b0000001d2b00000042f4186a012d34028c000000028c0000000008b00124f584d430d4026f9c02bcc0000002bcc0000010afc61a804f65802ad00000002ad00000021790c3500a01a002a200000002a20000004380186a0145f30038600000001dc000000008b0001865014200030d501f900061a502b0000c355041e00186a507ac0030d450bec0061a850d5100c3505)⟩
def crest225RLLLLLRRRRRRRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLLLRRRRRRRLPage1)
    [crest225RLLLLLRRRRRRRLPage0]
def crest225RLLLLLRRRRRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d951)
def crest225RLLLLLRRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLLLLRRRRRRRLList crest225RLLLLLRRRRRRRLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x8a7c,0x975b,0x11029,0x1878,609,0x6977,0x3bb7⟩,Move.read,
  (Bits.readTree 10 0x1194200000186a000000186a000000097df82c228c350000000c350022600003c80927c2ec0899a105e3e0c350000000c3500271704b8c595f8302a461a800000061a801ca4c002240249f17f14305621ae9c30bb80000030bb81aeaa181b0c350086a78c350000000c350090dc87c9e30d4024a022a108000002a1081d57a10a0061a8049f3450a400000050a4037e0421f30c35009300890fb80000090fb8607800045801c3a280a1001cfdac584186a01231d10a980000010a9808fac08e3e30d4024fee1ed50000001ed500f8fa00116006c54b1f1061a8049dac3932c000003932c1adb8245a0c3500944706dd08000006dd0832e880045801a52280a1001ab3ac9a6186a0128d50d26b000000d26b05fbb0955830d40253641943000000194300b4dc0011600663ab2f6061a804a744318b400000318b415fcc26310c3500953f060c380000060c382a5a000458018fc2ccb9186a012b630b7bc000000b7bc04d980008b003197501f900325a503670033e1506430036ee50867003d095091d00493e59bb830d40257f8161ba00000161ba0924a13c0861a804b23c2a29c000002a29c10cbc0022c00c04167f38c350095cc04dae0000004dae01ce4000458017a6ad253186a0129d908ea90000008ea90305a0a9fc30d40250de106b400000106b404e3c0011600587ea0284005b8cb5cf461a80490f818cac0000018cac000000022c00aae56ffb0c3500928e8256e000000256e000000004580124fae0ff186a012a61033b400000033b4000000c1a030d4025be6047500000004750000000011600249eb815461a804cabc04c040000004c040000030830c35009a390047900000004790000006243186a0138df0089a000000040b000000008b00030d5014200061a501f9000c355036700186a508680030d4512660061a8513cf00c3505)⟩
def crest225RLLLLLRRRRRRRRLList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRRRRLPage0
def crest225RLLLLLRRRRRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRRRRLList crest225RLLLLLRRRRRRRRLTree _ (by decide +kernel)
def crest225RLLLLLRRRRRRRRRPage0 : Entry := .page
  ⟨⟨1,0x7d00,0x98a,0x11a8a,0x1a817,0x1d60,0,0x76b1,0x42ed⟩,Move.read,
  (Bits.readTree 12 0x36a6800000c350000000c3500000005fb7800000c350000000c35000000066b9800000c350000000c3500000007715000518c350000000c350000000003c009896a808e009eb1280e000aae62c5a8003d9c61a800000061a8000000001e40493e16c44db7c16d0c6068c000006068c1b58037429bf0144cc309960000030994173100010a0124f8b2805c8882ea64608e000000608e029bb8225c61a803c0ec61a800000061a802fd602cc461a8047c183e35c000003e35c14704331861a804ae14324b000000324b00af60379061a804dec42e42c000002e42c0867039a461a804ea202c080000002c08006b803a0461a804db6c2a878000002a87805b6c0022000c65d404f000c969407c000cf8540a9000dbb940d6000f425410300124f97b5461a804e78c29a440000029a440512c3b4c61a804d7d828c340000028c34046a40022000c1c97b5861a804ca6028034000002803403e4c3bb861a804c7d42764c000002764c037fc0022000beb9404f000c0417ca061a804d42c272740000027274036583cbc61a804d06026c3c0000026c3c0319c0022000bc717d0461a804d17c268a000000268a002fec3ce461a804c5e82609000000260900292c0022000bae9404f000bbad7d2c61a804c69c25ccc0000025ccc027443d4c61a804c304257c800000257c8023f00022000b9617d8461a804c140253a800000253a8021a03da461a804bd7424e400000024e4001dbc0022000b7d9404f000b89d40a9000ba25415d000bd357dc461a804b9b02497c000002497c01aa03de461a804b51c244580000024458017100022000b6557e3061a804b5e4240d800000240d8014443e3461a804b1ec23dbc0000023dbc011d00022000b52d7e3461a804aec423b140000023b14011080022000b4cd407c000b5917e5861a804aa9c23614000002361400d8c3e7c61a804a68c23128000002312800a200022000b3457e9061a804a0b022be40000022be4006483ea861a8049b242269400000226940024c0022000b1bd404f000b28140a9000b4097edc61a8049948222a800000222a8000003f4861a8049d44220a400000220a4000000022000b0397f7461a8049b0421cc40000021cc4000000022000af75602630d402514210c5c0000010c5c00000104a186a012a8f0852d000000852d0000000089002b1a5013e002b7c5035a002c3f509ae002dc658408c3500962f84215000000421500000042e461a804b8d020c940000020c94000000022400a95d619e30d402595010258000001025800000001120053eab142186a01300707f210000007f210000008db8c350099a083e8a8000003e8a8000000044801437a809f0014992c78461a804bcc01e434000001e4340000025c630d4026bc40ea22000000ea220000000112004c4aa027c004f58a098e005572b3fb186a013ca60711e000000711e000000a148c34d89b64036778000003677800000004480118c2d6f861a804ef901957c000001957c000000022400864570ca30d402882e0b9fa000000b9fa000001b7e186a0149730545900000054590000000089001b775013e001e845035d00249f5f720c3500a391825498000002549800000461e30d40283820810c000000810c0000000114002ab8b2cd0c35008ecc015f280000015f28000000045000927aee9c30d4023ada02d920000002d92000001bb48c35009f3b805b180000005b18000006ef230d4029efc00b5c0000000b5c000001bc08c3500ac120016b800000016b8000006f0a30d402b910002d200000002d2000001bba0c3500af5f8005980000000598000006f1230d402bfa4000b400000000b200000186a0146fb00002000000000100000000790000185012f000030501e50000615029b0000c3503510001865040700030d504bd00061a50573000c355079400186a5225a0030d4527450061a8528a600c3505)⟩
def crest225RLLLLLRRRRRRRRRList : ℕ → Entry := fun _ => crest225RLLLLLRRRRRRRRRPage0
def crest225RLLLLLRRRRRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLLRRRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLLLRRRRRRRRRList crest225RLLLLLRRRRRRRRRTree _ (by decide +kernel)
theorem crest225RLLLLLRRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRRRR
theorem crest225RLLLLLRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRRR
theorem crest225RLLLLLRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRRR
theorem crest225RLLLLLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRRR
theorem crest225RLLLLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRRR
theorem crest225RLLLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRRR
theorem crest225RLLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRRR
theorem crest225RLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLRR
theorem crest225RLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLLR
def crest225RLLLLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xe6a7,35,0x3b74,0xed8,0,0x488e,0x43c6⟩,Move.read,
  (Bits.readTree 9 0x281169a900000169a9000000e1a00000090b83007c000003007c000000010e0249f0bc2000000162f830d400000030d400afa8123c0c350084858c350000000c350054618696430d402508827e680000027e6814782104b461a804a1c846a400000046a4024bbc22438c350094ec87837000000783703cd480045801cfdac8a2186a0129120e188000000e1880712a0956830d40252f81a2e4000001a2e40cec400116006aceb339861a804a6d430b680000030b681798827ae8c3500948a85e6a8000005e6a82d7005092186a0129650b4ee000000b4ee0556a0008b0031975014200325a501f90033e1503670036ee504d5003d095058b00493e5a35830d402543214c7a0000014c7a0968c1515861a804b2c0261680000026168105e80022c00bd356b818c3500972083d798000003d79811a9000458016e32dc34186a01306c06c270000006c27019980008b002ab95dac030d4027e00091220000009122000000011600493ebd11461a805164c097e800000097e8000003a820c3500a5f4808e980000008e98000007579186a014eb60088c000000088c000000ebc630d402a036009ea00000008fc000001eee186a0153220042000000001e000000000890001865014000030d501f700061a502ae000c355036500186a506f80030d450d650061a850e1900c3505)⟩
def crest225RLLLLRLList : ℕ → Entry := fun _ => crest225RLLLLRLPage0
def crest225RLLLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] :=
  cover _ crest225RLLLLRLList crest225RLLLLRLTree _ (by decide +kernel)
def crest225RLLLLRRLLLLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xec11,0x5e1,0x972,0x6dc,0,0x69b8,0x2202⟩,Move.read,
  (Bits.readTree 7 0x55c544fc3055c54000002460000000e4f0b45a000000b45a000000004380927c2c9280000038618b1e9800000b1e980000071a8666a05a0e8ace8000000ace8019990004400493e2e25c61a8039fb45bdfc000005bdfc1ffa423e4186a011a5115acc0000015acc0b1580b2a061a80474c43c7c0000003c7c017cfc3258186a011ef10d82b000000d82b053370d31861a8048ab02904800000290480b2f40022800cf854050000dbb9407d800f42540ab00124f97831186a0124c808703000000870300dbd0f00861a804a17c1d8f0000001d8f0000000022800b7197f3c186a012848070ae00000070ae000000008a002ab95837a30d40261e20b3ee000000b3ee00000109ec61a804e29011aa80000011aa8000000022c007a114050800927d61348c35009df201b168000001b16800000423d186a013ed4025510000002551000000008b00124f585c830d402808e0349200000034920000010a7461a8050758048ac00000048ac000000022c00249d61270c3500a1f2004bb00000004bb00000043a5186a0147b900a7500000004ca000000008b00030d5014200061a502b0000c355041e00186a507ae0030d450b3b0061a850ca300c3505)⟩
def crest225RLLLLRRLLLLList : ℕ → Entry := fun _ => crest225RLLLLRRLLLLPage0
def crest225RLLLLRRLLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRLLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRLLLLList crest225RLLLLRRLLLLTree _ (by decide +kernel)
def crest225RLLLLRRLLLRLPage0 : Entry := .page
  ⟨⟨1,0,0xf033,0x21ab,2,0x1386,0x18c7,0x70f7,0x1ca4⟩,Move.read,
  (Bits.readTree 10 0xb8b48c3500b8b480000044380000019c70c350000000c350000000004400927c2ce100000052b70be46000000be4600000072007600055eb8c350000000c35001b7d8004400493e2d4485e42c359445bf04000005bf0415a14307230d40219b430d400000030d401569a1dab186a0112a3109ed00000109ed04f42084c861a804533038f500000038f500e750235018699115a30d421000000d42103112090b861a7c45b4031fe00000031fe00ac780022800c9694050000cf85407d800dbb940aac00f42540d800124f96515186a0117850b73f000000b73f01dd1095e061a80460e02b964000002b96405e740022800c0416606186a0118630b19c000000b19c01a100994061a80462ec299a000000299a0048a80022800bbad667a186a01192e0a113000000a11300df809af461a80465d8279940000027994031b80022800b89d4050000ba2540ab000bd3566f0186a0119ab098100000009810006a909cc461a80468542586c000002586c018700022800b5916766186a011aaf0919400000091940000009f1861a8046a3823f300000023f30000000022800b2814050000b40967ec186a011b6e08e150000008e15000030a0d861a8046ea8230900000023090000000022800af756858186a011ca308a1b0000008a1b000010008a002b7c501f6002c3f504ce002dc65a46061a80473fc2232c000002232c000002965186a011ed2085710000008571000000008a0029f55a77861a804807c2060c000002060c000000022800a4c96b43186a01215d07cd30000007cd3000000b29c61a8048cd41e06c000001e06c000000022800989540500009eb140d8800aae56c88186a012a55070660000007066000000b20461a804d7b019ca00000019ca000000002280086456cc4186a01389d060320000006032000000b31861a804e97c16d900000016d9000000002280073f56cc8186a013bfc056970000005697000000b32461a804f44c1470c000001470c00000002280067c140500006ddd40ab0007a114106000927d6cca186a013de404ce80000004ce8000000b32861a804fa801201400000120140000000228005b8d6c77186a013efa03ffd0000003ffd000000008a00155c5b1bc61a80500400d76c000000d76c000002c47186a01416602c000000002c00000000008a000f425014000124f5b01461a8050b18087fc00000087fc000002bbe186a01441a0176b000000176b000000008a0009275b07c61a805135c044100000004410000002c03186a01456f00b820000000b82000000008a0004935af1461a8051a000183c00000017e4000002cfd186a0148ff006320000000309000000008a0001865014000030d502ac00061a50418000c35507a600186a518b60030d451cf70061a851e5f00c3505)⟩
def crest225RLLLLRRLLLRLList : ℕ → Entry := fun _ => crest225RLLLLRRLLLRLPage0
def crest225RLLLLRRLLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRLLLRLList crest225RLLLLRRLLLRLTree _ (by decide +kernel)
def crest225RLLLLRRLLLRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xe1d8,0x1b03,0x2ce5,0x99f,683,0x697a,0x24fd⟩,Move.read,
  (Bits.readTree 10 0x599d00afc4599d000000295800000292b8bb56800000bb56800000004380927c2cf90000005f288b7e1000000b7e10000007358b587056508b644000000b64401c8a8004400493e2e29061a803a3d05e9bc000005e9bc2294823c3186a0115e4138680000013868085190b5e061a80467f04782800000478281c3782f7a186a011d050f3fb000000f3fb059c50008a0039fb5c95861a604776038884000003888413f1433e5186a011eae0dac3000000dac304bee0d40461a8047b48387480000038748151780022800d2914050000d59d752d186a01203e0c778000000c77803fd50d7e061a80484d030b9c0000030b9c0f8880022800cc75769e186a0121c30b791000000b791036080ddec61a804872c2c984000002c9840c91837de186a0122000ae5c000000ae5c02f950008a00313550140003197501f600325a503620033e1505840036ee506f0003d09507a600493e5e10061a8048a102a958000002a9580b39c38a5186a0122e30a636000000a63602a0d0008a0030725e41061a8048e8c28664000002866409ac43973186a01237309dc40000009dc4023f20008a002fae501400030105e75461a804906c262f400000262f40801c3a531867c123d3096e300000096e301f2c0008a002eeb5ea8c61a804942423d300000023d300666c0022800ba25407d800bd357b88186a0125d90879800000087980133b0f1e461a80499341ff10000001ff1002fd40022800b4097d63186a012800075320000007532000000008a002c3f501f6002dc65fcd461a804b8b41aab4000001aab4000000022800aae5622f0c35009b5f02cfa8000002cfa8000004457186a013c05049550000004955000000008b001e845014200249f5888c30d4027e4e07064000000706400000113ac61a80503d80b104000000b1040000022728c3500a102011de80000011de80000000458007a1280a1000927ac4b6186a01436c01b7a0000001b7a00000088da30d40289f0025f400000025f4000000011600124eb104461a8051c9c027b000000027b000000222c0c3500a3da0028000000002708000004582186a014997005140000000261000000008b0001865014200030d501f900061a50367000c355058c00186a50ecc0030d4517530061a8518bb00c3505)⟩
def crest225RLLLLRRLLLRRList : ℕ → Entry := fun _ => crest225RLLLLRRLLLRRPage0
def crest225RLLLLRRLLLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRLLLRRList crest225RLLLLRRLLLRRTree _ (by decide +kernel)
theorem crest225RLLLLRRLLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLLLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLLLRR
theorem crest225RLLLLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xd48 = ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xd48 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLLLR
def crest225RLLLLRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0x120cb,0x1940,107,0x3107,0x290f,0x606b,0x27c0⟩,Move.read,
  (Bits.readTree 6 0x44f430d400000030d40000001681e08c1230d400000030d400000014800e05406200186a000000186a0000000008900f4245012d0124f85b088540684ea60c350000000c3500000006a6c38e88311d861a800000061a8011480002240249f16614186a00e401186a000000186a00668f0b43061a80430e85bed4000005bed425bb0365c186a0112491161a000001161a0557e0ea2c61a8045f1c31d200000031d200961c0022800dbb94050000f425407d80124f9604e0c35008e7204ee28000004ee280000047501869d1248108dbf0000008dbf000000008b002ab9590b230d402695c0d478000000d478000000011600493eb1d9461a804f1f00eefc000000eefc00000242f0c35009f3a00de60000000de60000004b11186a01488801bb00000000d74000000008b00061a50142000c35501f900186a5041e0030d4506f60061a85086000c3505)⟩
def crest225RLLLLRRLLRList : ℕ → Entry := fun _ => crest225RLLLLRRLLRPage0
def crest225RLLLLRRLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x5004,0x543a)] :=
  cover _ crest225RLLLLRRLLRList crest225RLLLLRRLLRTree _ (by decide +kernel)
theorem crest225RLLLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLLR
def crest225RLLLLRRLRLLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xe2af,0x659,3,0xa67,0x512,0x6c53,0x28ea⟩,Move.read,
  (Bits.readTree 8 0x53a084d01c53a08000003390000000e190ae75800000ae75800000004380927c2d2c8000004bc80bdf8800000bdf8822a20655861a8039d845b020000005b02020270233f186a0117f716ceb0000016ceb0d7010b1ec61a80466fc42a080000042a081f7383219186a011a970e318000000e31805eb20d2b061a80473a83022800000302281246c0022800cf854050000dbb9407d800f42540ab00124f9781c186a011e4f0b14d000000b14d03f400e6c861a80480dc28d440000028d440d8780022800bd357b63186a0121510924a000000924a028bf0f50061a8048a5c212900000021290078d80022800b0fd4050000b7197eea186a0125a40698c000000698c000060874630d3e251780c33c000000c33c0000000116004f58a0282005572b133861a804c85015a8c0000015a8c0000022610c35009c340235f000000235f0000000045800f42280a100124fac3ae1869e13ea803aae0000003aae0000008aae30d40282120658a000000658a0000000116002ab8b041461a7c50fe80b1cc000000b1cc0000022a10c3500a1c30114c000000114c00000000458007a1280a1000927ac50a186a0144d801ab40000001ab400000089a830d4028c6c024a600000024a6000000011600124eb122061a805206002618000000261800000227f8c3500a43300246000000024600000045dd186a014a48004fe0000000255000000008b0001865014200030d501f900061a50367000c355064300186a50bf60030d450f830061a85103700c3505)⟩
def crest225RLLLLRRLRLLList : ℕ → Entry := fun _ => crest225RLLLLRRLRLLPage0
def crest225RLLLLRRLRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRLRLLList crest225RLLLLRRLRLLTree _ (by decide +kernel)
def crest225RLLLLRRLRLRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x105c4,0xaa6,0,0x580,0x2762,0x6ec6,0x269a⟩,Move.read,
  (Bits.readTree 9 0xb9368bae38b93680000052b0000002e85186a000000186a000000000870124f8596c000000ab66186a000000186a0038170c400c350071ab0c06e800000c06e83c04846e230d4022ac430d400000030d401697c165e8c35008d8589f780000009f78048a90625c30d4023eaa1d160000001d1600ba7000114006ddca0280007a12a03ec00927cbbfb8c350090758637b000000637b023fc0786a30d40242f017dc20000017dc208b581ed88c350091cb8516b000000516b0166d0004500161fa80a00016e32ff7230d40248cc12530000001253003f46107c461a80497302117800000211780497c0022c00a4c9620c0c35009488838ef00000038ef00000000458013d6280fc00155cac967186a012eee064420000006442000000947a30d4026ff80a3dc000000a3dc0000000116003d08a028400493eb2bb861a804ea88110d000000110d00000025770c35009e0301d700000001d700000000045800aae2cacf186a013d99031ea00000031ea000000953c30d4027e5a051ba00000051ba0000000116001e84a028400249eb29c861a80502bc07d480000007d4800000252a8c3500a12100aa00000000aa00000000045800493acac9186a0142ec00f600000000f60000000957030d4028746014b400000014b40000000116000926b2a2c61a80512a00151400000015140000025738c3500a25e0015d00000001518000004bae186a0145a50030f000000016a000000008b0000c350142000186501f900030d5036700061a504d5000c35507b100186a50d650030d45103c0061a8510f000c3505)⟩
def crest225RLLLLRRLRLRLList : ℕ → Entry := fun _ => crest225RLLLLRRLRLRLPage0
def crest225RLLLLRRLRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRLRLRLList crest225RLLLLRRLRLRLTree _ (by decide +kernel)
def crest225RLLLLRRLRLRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xdfd5,0x712,259,0xd68,1,0x69e3,0x2b0d⟩,Move.read,
  (Bits.readTree 11 0x53bc458aa053bc4000003d30000000ee58ae79800000ae79800000004380927c2e4d0000003a160ad17000000ad170000004544000002cde461a800000061a80128b8002240249f177ca30d401d0c62b3b0000002b3b00f76a13340c35008d180afc1800000afc186493860a630d40233042115e000002115e1029c1b210c35008d458710380000071038323d0736230d40236301a250000001a2500b46a1d940c35008e3c8601d800000601d827b88004500192d280a00019f0a80fb001b7728156001e84a81b100249f2fa1230d4023a98170640000017064094761eed0c35008f0385801000000580102253000450018082fd9830d4023bb61519a000001519a07f841fe18c35008f7905233800000523381e4d040f4186a011e3d0b3d1000000b3d104db80008b002e2750141002e89501f7002f4d5820430d4024224156e200000156e208daa1049461a8047ed4261b000000261b00ce9c0022c00b59160cd0c3500904484a9f8000004a9f818c484280186a01206009cf10000009cf103b340008b002ca050142002d025854630d402416611bc40000011bc40579410c6061a804874c22c480000022c480a7e80022c00af7561bf0c35009107041bc00000041bc011cf000458015be280fc80161fa826a8016e32c49c186a01227507dac0000007dac01f4008b7630d40246480edd6000000edd6032fc001160053eab1a6861a80492dc19c400000019c4001ea00022c00a4c964168c3500968902e9d8000002e9d80000000458013d62815800155cac7c71869f12e9c056390000005639000000906a30d40267ee09d280000009d280000000116004322b222c61a804d9541224800000122480000024478c35009c2d0227080000022708000000045800e7eac892186a0139f6041320000004132000000912830d402776a07af60000007af600000001160033e0a02840036eea0560003d08a083c00493eb225c61a804f6180e71c000000e71c00000244c8c35009f6481b070000001b070000000045800b71ac83a186a013f75030600000003060000000008b00155c5906e30d40280ca0513e000000513e000001207c61a80505d4084140000008414000000022c003d094050800493d63f40c3500a15e00cbc0000000cbc000000482d186a01438c014b500000014b5000000904630d402884e0216400000021640000000116000f40a028400124eb205461a80513180328c000000328c0000023ff8c3500a2bb8044480000004448000000045800249ac7d1186a0146730045b000000045b000000906230d4028d0e004c00000000476000001214c61a80519740063400000006340000024288c3500a33900084000000008400000000458000492c8ee186a0146fc001400000000093000000008b000061501f90000c3502b00001865036700030d504d500061a506fa000c3550a8d00186a51a430030d451e860061a851fef00c3505)⟩
def crest225RLLLLRRLRLRRList : ℕ → Entry := fun _ => crest225RLLLLRRLRLRRPage0
def crest225RLLLLRRLRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRLRLRRList crest225RLLLLRRLRLRRTree _ (by decide +kernel)
theorem crest225RLLLLRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLRLRR
theorem crest225RLLLLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xd48 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xd48 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLRLR
def crest225RLLLLRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xe2ba,0x1f91,122,0x29a9,0x14fa,0x6420,0x316d⟩,Move.read,
  (Bits.readTree 8 0x16c34186a016c340000008178000001dfd8c1820c3500c182000000004480927c2c428050a02aca45f524000005f524000002448144e819ef02f9f8000002f9e60977a001120124f8babf1446b0f02616e420000016e4207a450fbc0c3500859d0c350000000c350076cc04e7830d4022038224a000000224a00d69a16310c350087e6073440000007344023a505b6e30d4022594184f000000184f006096001140067c2a0280006ddca03ec007a12a055600927cb86e0c350089538594f000000594f012cc8633630d40229301470000000147000365800114005e9ab8ec0c34f08bc1046e700000046e7005dc000450016e32e88e30d402353e0fcd8000000fcd8000001b928c35008ed983ae48000003ae480000000450013d6280a000155caf0a230d40249820ce56000000ce56000001f4f8c350096ed02a048000002a048000000045000f42280a000124fafb9630d4028902069ea00000069ea000001f4c0c3500a46200c778000000c7780000040a0186a015453014a60000000a71000000008b00061a50141000c35501f700186a506f10030d450a7d0061a850be700c3505)⟩
def crest225RLLLLRRLRRList : ℕ → Entry := fun _ => crest225RLLLLRRLRRPage0
def crest225RLLLLRRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x5004,0x543a)] :=
  cover _ crest225RLLLLRRLRRList crest225RLLLLRRLRRTree _ (by decide +kernel)
theorem crest225RLLLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLRR
theorem crest225RLLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRLR
def crest225RLLLLRRRLLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0xd07b,0x37a3,0x8aed,0x1607,0,0x58bb,0x372e⟩,Move.read,
  (Bits.readTree 8 0xd64e30d400000030d40000001966c118242ef82000002ef8200000000f00249f0bbc230d400d46e30d400000030d4009c401642175cb0c273186a000000186a005f140008900927c5984c61a803f50461a800000061a802b3343792186a01114117d830000017d830c3940f65061a80477944b7b4000004b7b420f9000228010c8d62468c350090e48850f000000850f035558484a186a0123960f346000000f34605d360945030d40249ee1c4a8000001c4a80a79e001160070e8a02840073f6b306861a8049c883451000000345101279427100c3500940185f4c0000005f4c01ed080045801ab3ad034186a01298e0a8d6000000a8d602d970a4be30d40252c4161d800000161d806888001160064b4a02840067c2a0560006ddca09aa007a12a0c8200927cb53b061a804bcb01e270000001e270000002b180c350098ef835ac80000035ac800000004580155cae6bb186a013a8104de00000004de0000000008b00249f5cc3a30d40287400562600000056260000019be461a80521a00504400000050440000033c08c3500a553004c980000004c980000068ce186a014ea30080500000003c5000000008b00030d5014200061a501f9000c35502b000186a504d50030d450bf80061a850d6100c3505)⟩
def crest225RLLLLRRRLLPage1 : Entry := .page
  ⟨⟨1,0,0xbd53,0x4cd1,0x5aa2,0x2c27,0,0x62a0,0x2d01⟩,Move.read,
  (Bits.readTree 8 0x88ba3076800000307680000014fe1107c0f726300aa00000300aa00000001100249f0bfca1cbe2127182f61e000002f61e03b8816d6120e50c5dc186a000000186a00700a0008900927c588485fb183890061a800000061a801f8802941186a010aab1756200000175620b63d0b5b061a80433284ade4000004ade42031400228010c8d72b4186a010ede0fd7b000000fd7b04a7f0d2cc61a804407c34bd40000034bd40c2c00022800e7ed7786186a0111fc0c897000000c89702be40e1c461a80450682d490000002d4900723c0022800d59d79fe1869f114070a35c000000a35c00dc70ecdc61a80456a424c500000024c50000600022800c9694050000cf8540ab000dbb94106000f425416100124f97bf5186a0119b208b420000008b42000000fd2c61a804727c20a080000020a08000000022800b719608e8c350092a5039cb00000039cb000000004580155cac0f4186a01398406355000000635500000081d630d4027bd20a23c000000a23c0000000116003d08a028400493eb035861a80504580f974000000f9740000020520c3500a1c50158d000000158d0000000045800927ac0f2186a01466701f940000001f94000000817830d4028f8602b640000002b64000000011600124eb019861a805273002d4c0000002d4c0000020670c3500a53d002e300000002cf80000041c4186a014d2b004ae0000000264000000008b0001865014200030d501f900061a50367000c35504d500186a508660030d450ecc0061a85103500c3505)⟩
def crest225RLLLLRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLLRRRLLPage1)
    [crest225RLLLLRRRLLPage0]
def crest225RLLLLRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
def crest225RLLLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRRLLList crest225RLLLLRRRLLTree _ (by decide +kernel)
def crest225RLLLLRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0xdbbd,0x1927,28,0x2e19,453,0x5511,0x34a6⟩,Move.read,
  (Bits.readTree 6 0x2c16c30d402c16c0000011950000002e9717e7b186a017e7b00000000890124f859fd00000049100bea4000000bea4000000627c3ae402aec461a800000061a8012878002240249f17c5e2f4b61c94c2f148000002f1480f1c810d38c3500864a890a100000090a1036248509a30d40223d21b72c000001b72c07cb215680c35008c208508b800000508b80abf80045001b77280a0001e84a80fb00249f2ddca30d40239b8105c800000105c80000019be0c34a09168038df80000038df800000004500155caed6a30d4025c180acda000000acda000000011400493eb021c61a804f7540c104000000c1040000020a00c3500a13a80b620000000b620000004360186a014d2f014a00000000a2b000000008b00061a50142000c35501f900186a5041b0030d4506f20061a85085c00c3505)⟩
def crest225RLLLLRRRLRList : ℕ → Entry := fun _ => crest225RLLLLRRRLRPage0
def crest225RLLLLRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x5004,0x543a)] :=
  cover _ crest225RLLLLRRRLRList crest225RLLLLRRRLRTree _ (by decide +kernel)
theorem crest225RLLLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRLR
def crest225RLLLLRRRRLLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0xe129,0,0x1caa,0xb10,0,0x5b4f,0x3a18⟩,Move.read,
  (Bits.readTree 8 0x295720a06229572000001a74000000d2385967c000005967c000000021c0493e171b40000025e1861a800000061a801e85821f800000101be1512c000001512c0829d0c5d00000048038564a400000564a431a783d37000001221b0ffc6000000ffc607d360893400000245341bde0000001bde00d54412140000004970c2f0fc000002f0fc1517c0022c00cf854050800dbb9407e000f42540ab80124f9668100000093ae0567e800000567e8251b84f4c000001284f09c770000009c7703dd50008b002f4d5a2f2000002570a1053e000001053e0557600116005b8cb5c44000004c6d017c880000017c88000000022c00aae5706d8000009dea024398000002439800000004580124fad7c5000001448a034a200000034a2000000c3a40000028d1a043d000000043d0000000011600249eb85140000052a900490000000049000000030ff800000a60b80443800000044380000063890000014f770092f000000041f000000008b00030d5014200061a501f9000c355036700186a506fa0030d450a8a0061a850b3e00c3505)⟩
def crest225RLLLLRRRRLLPage1 : Entry := .page
  ⟨⟨1,0,0xc228,0x21ba,0,0x2bd2,0,0x5d92,0x362d⟩,Move.read,
  (Bits.readTree 9 0x14e28108e514e2800000080500000032378b0820c3500b082000000004480927c2c9a8000002e3745790c000005790c019c82d1c14e221a2ae2d2c8000002d2c80b242001120124f8b13e0baf806e350bf38800000bf388421d849cc30d4021cf8286a400000286a414f72174c8c3500865307387800000738782a5b067ea30d4021b8418f6e0000018f6e084621b608c3500879405c248000005c2481c3e06ef430d40222f415212000001521205c38001140064b4a02800067c2a03ec006ddca0558007a12a06c400927cbccc0c3500886c051e580000051e581567074cc30d402222013b3a0000013b3a04ca000114006020bd870c350088cb04abe8000004abe80fc1877b230d402238a1198c000001198c02f6c00114005d12a0280005e9abe1f0c35008997042e280000042e2808ee87a2630d4022738100e800000100e801b7800114005a04bee70c35008a4803f268000003f26806d387cf630d4022ab60ee20000000ee2000ed6001140056f8a028000587ea0558005b8cbf5c8c35008b8e836f080000036f08000004099186a01186706a030000006a03000000008b002932581fc30d4023a440c6d8000000c6d80000000116004f58a03f0005572b026461a804a5dc15d380000015d380000020348c35009ce28241480000024148000000045800f42280a100124fac047186a013d7f037b600000037b6000000814630d402820605a3a0000005a3a000001023c61a8050a48092ac00000092ac000000022c003d094050800493d60408c3500a1fd00df00000000df00000004063186a01456f012f800000012f8000000008b0009275817c30d4028c8201b840000001b8400000102b061a8051b80025200000002520000000022c00124d60340c3500a3fe80276000000026a000000419a186a014a6d004d8000000025e000000008b0001865014200030d502b000061a5041e000c355064300186a50f850030d4513c90061a85153300c3505)⟩
def crest225RLLLLRRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLLRRRRLLPage1)
    [crest225RLLLLRRRRLLPage0]
def crest225RLLLLRRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010031513)
def crest225RLLLLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRRRLLList crest225RLLLLRRRRLLTree _ (by decide +kernel)
def crest225RLLLLRRRRLRLLPage0 : Entry := .page
  ⟨⟨1,0,0xc17c,0x22b2,0,0x21bd,0,0x6274,0x2ea5⟩,Move.read,
  (Bits.readTree 8 0x3aec00000232aa00000229c4000001a4e000000a5722cbac30d402cbac00000001100249f0be8800000152fe2c020000002c0200000014160c9610b5df178b900000178b904d200008900927c5dc58b52206f280b030000000b030036250785c61a804390c4e6dc000004e6dc2412c25e3186a010e5f0e501000000e501049140a7fc61a804423030fa80000030fa80d6042cc61869f1108b0b77c000000b77c02e850b6e461a80447702b1d8000002b1d80a2980022800c9694050000cf85407d800dbb940ab000f42540d840124f96e12186a011463097dc00000097dc018bf0bcdc61a804541c224100000022410035e40022800bd357042186a01165e07c380000007c38003ae0c55461a80461381d660000001d660000180022800b0fd4050000b71972ad186a0119db071a800000071a8000000d07861a8046d5c1b6cc000001b6cc000000022800a4c974bd186a011f09066d300000066d3000000008a0027ac501f6002ab95de4061a8048e0817b780000017b78000003786186a012faf0571c000000571c000000008a0021915dc1061a804f1841294800000129480000000228007a11407d800927d7769186a0141a403f0e0000003f0e000000dd6c61a8050e380db10000000db1000000002280055717744186a01455a02e690000002e69000000dcb461a8051b780970c000000970c0000000228003d094050000493d771e186a01482e01cb60000001cb6000000dd9c61a80525b405d4c0000005d4c000003762186a0149d9012c600000012c6000000008a0007a0501400009275dd6461a8052924038bc00000038bc000003746186a014ad4009910000000991000000008a0004935dc5861a8052f5c0138c000000138c0000037f2186a014e9300510000000027f000000008a0001865014000030d502ac00061a504ce000c35507a600186a50ec20030d4513040061a85146d00c3505)⟩
def crest225RLLLLRRRRLRLLList : ℕ → Entry := fun _ => crest225RLLLLRRRRLRLLPage0
def crest225RLLLLRRRRLRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRRRLRLLList crest225RLLLLRRRRLRLLTree _ (by decide +kernel)
def crest225RLLLLRRRRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0xc070,0x23a5,0,0x258e,2,0x623d,0x3287⟩,Move.read,
  (Bits.readTree 9 0x151ef186a0151ef000000d6d000000754c15a64186a015a6400000000880124f85b1706a220accb1411f000001411f00000091084e46068b60b17a800000b17a82d7d8004480493e2fd985b8243552c566e800000566e81ecf4229d186a01031e17d830000017d83102400a5b061a80435ac3cbcc000003cbcc17b4c2e7f186a010dca0d0b7000000d0b7047240c1cc61a8043e782d25c000002d25c0d9d00022800cf854050000dbb9407d800f42540ab00124f972ee186a0111560a0e3000000a0e3027a20cfec61a8044a542491c000002491c073dc0022800bd3575c6186a0112a208bd70000008bd7018430d95c61a8044da421440000002144004bf80022800b4097621186a0115ba077f400000077f4007be0008a002c3f501f6002dc65decc61a8045aa41bb8c000001bb8c000303939186a01184d06b160000006b16000000008a0029325e89461a8046d6c1920800000192080000000228009eb1407d800aae57af9186a012464057d000000057d0000000eaf861a804e4281234400000123440000000228007a114050000927d7aa4186a013cc10380c000000380c000000ec5061a804ff900b440000000b440000003b00186a01412c0249f000000249f000000008a000f425014000124f5ebc461a805092c06f5c0000006f5c000003ad1186a014377012f200000012f2000000008a0009275e9ec61a805153c027840000002784000003bd9186a014ada00a4b000000050d000000008a00030d5014000061a502ac000c35504ce00186a50bea0030d450f770061a8510e000c3505)⟩
def crest225RLLLLRRRRLRLRList : ℕ → Entry := fun _ => crest225RLLLLRRRRLRLRPage0
def crest225RLLLLRRRRLRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRRRLRLRList crest225RLLLLRRRRLRLRTree _ (by decide +kernel)
theorem crest225RLLLLRRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4bce,0x5004)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4bce,0x5004)] 1 0x40646 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRRLRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4bce,0x5004)] 1 0x40646 = ![(0xd48,0xde2),(0x40646,0x42298),(0x30a2,0x3151),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRRLRLR
def crest225RLLLLRRRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xbe1c,0x23c0,0,0x2a28,0,0x5c12,0x3705⟩,Move.read,
  (Bits.readTree 8 0x5479457eac54794000003c44000001b0245786461a805786400000002200493e1707819e682b5a4516b000000516b000b282c3a191f0196122c2a8000002c2a807f62001120124f8b03a8b9e586ed50b688800000b68883b610458030d4021c6a270e600000270e612a9815948c35008780071b480000071b4828110612430d4021daa1892a000001892a07b9c198b8c3500885005b5e0000005b5e01ac48682230d40224581554c000001554c05bee001140064b4a02800067c2a03ec006ddca0558007a12a06c400927cbaac8c3500893484bd28000004bd280f5c06e3830d402248211a1c0000011a1c02e5200114005e9abc300c350089b983f738000003f7380570072de30d4022b6a0ec8c000000ec8c009e20011400587ea0280005b8cbd210c35008c448360480000036048000007b2e30d40237300c846000000c8460000000114004f58a0280005572bfc20c3500913082b6c8000002b6c8000007e7a30d40274380907000000090700000000114003d08a028000493ebf880c35009f3381bfe0000001bfe0000007d7c30d402859604e5e0000004e5e000000011400249ebfa58c3500a2ac80e058000000e058000007e5830d4028dc4026280000002628000000011400124ebf6c0c3500a48b804f900000004f9000000406c186a014ec1009bf00000004c9000000008b00030d5014100061a502ad000c355041900186a509c90030d450e0d0061a850f7600c3505)⟩
def crest225RLLLLRRRRLRRList : ℕ → Entry := fun _ => crest225RLLLLRRRRLRRPage0
def crest225RLLLLRRRRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4bce,0x5004)] :=
  cover _ crest225RLLLLRRRRLRRList crest225RLLLLRRRRLRRTree _ (by decide +kernel)
theorem crest225RLLLLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] 2 0x3151 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] 2 0x3151 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRRLRR
theorem crest225RLLLLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] 0 0xd48 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] 0 0xd48 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRRLR
def crest225RLLLLRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xe5f0,0x1cc0,27,0x3627,0x1110,0x5ca4,0x392a⟩,Move.read,
  (Bits.readTree 6 0xb5b50c3500b5b50000005614000000d8d861a800000061a8000000002240493e16d0c000001593430d400000030d400133a1c530dbb00bd59183f900000183f904e290008900927c59c4461a8036ebc5faf4000005faf421bbc29a4186a010cdc1554200000155420aacc0cf5861a80434243f5bc000003f5bc18eb4374d186a0113550bc9d000000bc9d02d6d0008a0036ee50140003d09501f600493e5f26061a8045ca424cec0000024cec05c2821310c35008ebd03a9b8000003a9b800000004580155cac715186a01285a058970000005897000000008b00249f593b230d40281ac0664400000066440000012b0461a8050ca805f340000005f34000002b76186a014fbf013f00000000a81000000008a00061a50141000c35501f800186a5041c0030d4506f40061a85085e00c3505)⟩
def crest225RLLLLRRRRRList : ℕ → Entry := fun _ => crest225RLLLLRRRRRPage0
def crest225RLLLLRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x5004,0x543a)] :=
  cover _ crest225RLLLLRRRRRList crest225RLLLLRRRRRTree _ (by decide +kernel)
theorem crest225RLLLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRRR
theorem crest225RLLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRRR
theorem crest225RLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRRR
theorem crest225RLLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLRR
theorem crest225RLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLLR
def crest225RLLLRLLPage0 : Entry := .page
  ⟨⟨0,0x4650,0xd78c,324,0x18ab,0x866,0x1147,0x56c1,0x48ff⟩,Move.read,
  (Bits.readTree 7 0x53bb41b99053bb4000002ef8000001e300af39800000af39800000004380927c2d68088b8049440bcda800000bcda842680753c61a803cd4c572e400000572e428ff42afc186a011c4715bd30000015bd30d5330d87461a8049558456c400000456c4251b83bf81869f127810cab0000000cab005fe10008a0036ee50140003d09501f600493e5882830d402507815ebc0000015ebc09dc6121ec61a804a5d82506800000250680ed900022c00b71966aa0c3500959e8382e800000382e80f4c8004580155cada42186a01317004b920000004b92000000008b00249f5d2f630d4028142051d000000051d0000001a9a461a805156804bc40000004bc40000020b20c30e8a4a90049d800000049d8000006ccc186a014b8a00794000000036f000000008b00030d5014200061a501f9000c35502b000186a5058c0030d4508630061a85091700c3505)⟩
def crest225RLLLRLLList : ℕ → Entry := fun _ => crest225RLLLRLLPage0
def crest225RLLLRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] :=
  cover _ crest225RLLLRLLList crest225RLLLRLLTree _ (by decide +kernel)
def crest225RLLLRLRLLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xd7f2,0x44b2,0x958a,0x864,0x2347,0x66b1,0x3bee⟩,Move.read,
  (Bits.readTree 6 0xa095800000c350000000c350000000415e41e0c861a800000061a8000000001e40493e16d344ee082d4ac61a800000061a8027ee83fba30d401d9ba30d400000030d4016b4019270c35008e960c06a800000c06a86bce07f0830d40250462a7d0000002a7d01bc4611b4861a8049dec3e5a0000003e5a0225900022c00dbb94050400f425407dc0124f967d38c350095e58557e000000557e022f385bc8186a01313e074c200000074c2003970008b002ab95d70030d4026afe0ada8000000ada8000000011600493ebb46061a804ef700bf48000000bf4800000371b8c35009fc380b040000000b04000000707b186a0147a40131f00000008fc000000008b00061a50142000c35501f900186a5041e0030d4506f60061a8507aa00c3505)⟩
def crest225RLLLRLRLLLPage1 : Entry := .page
  ⟨⟨1,0x4650,0x7a29,0xb35d,0x1158f,0x4b0,0x220d,0x7cdb,0x3457⟩,Move.read,
  (Bits.readTree 8 0x17198066d030d400000030d400000010b6506385186a000000186a000000000790124f859944eddc2ebac61a800000061a80252b02bd05ec50349b45e4a8000005e4a825d3026e830d401eafe30d400000030d401de2a1a4c1867611b7e0e456000000e44a037b40846c61a804a00c39b200000039b20181800022800dbb9404fc00f425407d00124f9663e186a012a330bf93000000bf93036fc0a2d861a804b5d427b5c0000027b5c079880022800b7196bec186a012f9308f750000008f75017e90bc5061a804b73c1e070000001e0700000000228009eb14050000aae572db186a012d05068d300000068d3000000cd846183c4d3dc16664000001664c0000000228007a114050000927d64d00c350096450206300000020630000004967186a01328002cdf0000002cdf000000008b00124f5919630d40272440303c000000303c000001250861a804f18402ebc0000002ebc0000024ba8c35009f08802e100000002e10000004a04186a01415a003fd000000020f000000008b0001865014200030d501f900061a502b0000c355041e00186a508620030d450b360061a850be800c3505)⟩
def crest225RLLLRLRLLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLRLRLLLPage1)
    [crest225RLLLRLRLLLPage0]
def crest225RLLLRLRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
def crest225RLLLRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLLRLRLLLList crest225RLLLRLRLLLTree _ (by decide +kernel)
def crest225RLLLRLRLLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xbea5,0x4273,0x8e63,0x790,0xe13,0x68ae,0x3bb9⟩,Move.read,
  (Bits.readTree 8 0x1c916000002ee76000002ee760000010f2212a0e2e040000002e04000000000f00249f0b41a23d201740c30d400000030d40113141be1186a00ea89165ca00000165ca0ab0e0b0d461a8046bb45f9a0000005f9a03d8d83849186a0126b4130e700000130e70bf0c0fed861a804a3344130c000004130c24c7421af8c3500943407221000000722103e08000458019f0a80a0801b77280fb801e84a815680249f2c762186a0129910beaa000000beaa05bec097fa30d402579013e020000013e020894600116005b8cb45d461a804bea420c380000020c380b92c2bf00c3500992d0355b800000355b80976000458013d6280a100155cadf82186a01380804e200000004e20000000008b00249f5c61830d402769c069fa00000069fa0000018b1461a804f8e4093700000009370000000022c00493d711b0c3500a143009e780000009e780000051011866e14542008d300000008d3000000c63430d4028a6c0092c000000092c000001fdf186a01485600530000000027c00000000890001865014000030d501f700061a502ae000c355041c00186a507af0030d450b3d0061a850bf100c3505)⟩
def crest225RLLLRLRLLRLList : ℕ → Entry := fun _ => crest225RLLLRLRLLRLPage0
def crest225RLLLRLRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLLRLRLLRLList crest225RLLLRLRLLRLTree _ (by decide +kernel)
def crest225RLLLRLRLLRRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xe039,0x3419,0x2dc3,0x42a,0x3397,0x766f,0x2bc7⟩,Move.read,
  (Bits.readTree 8 0x16ec8be3c000000be3c00000076a000000f2c230bf00000030bf0000000010c0249f0b85c34ae02c5c86139000000613901a248226a30d401b41c286ce00000286ce08884186e186a010709160fa00000160fa08ae60e910c35008f328799a800000799a82e0f80044801e84a809f00249f2cdf830d4023f941a82c000001a82c095b014900c350090fc0595f800000595f81a03000450016e32d86a30d402456614142000001414204c4016d50c350091bd84975000000497500df9800450014992dec230d4024878113c400000113c402d6e187e0c3500929603cb80000003cb80030e00045001312a80a00013d62815600155cae59030d4024d7e0dd68000000dd68000001b748c3500960d0328e800000328e80000000450010c8af6d030d40265920ac82000000ac820000000114003d08a03ec00493eb0df861a804dc9810a380000010a3800000219c0c35009dd18171380000017138000000045800927ac3e7186a013e27021040000002104000000878a30d4027fbc02ce00000002ce0000000011600124eb0d9061a805089802eac0000002eac0000021f40c3500a152802cd80000002cd800000450f186a0144e8005d600000002cd000000008b0001865014200030d501f900061a50367000c35504d500186a50b3b0030d450d5a0061a850e0d00c3505)⟩
def crest225RLLLRLRLLRRLList : ℕ → Entry := fun _ => crest225RLLLRLRLLRRLPage0
def crest225RLLLRLRLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLLRLRLLRRLList crest225RLLLRLRLLRRLTree _ (by decide +kernel)
def crest225RLLLRLRLLRRRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x43f1,0xe49e,0x160e6,0x3f4,0xfc9,0x8268,0x32ee⟩,Move.read,
  (Bits.readTree 9 0xec6c06ac230d400000030d40000001988a104b230d400000030d40000001f8d61714030d400000030d4003e80000f001e848a02380249f0b2c6e0e9df186a000000186a004e220a4dd86aad8c350000000c35004e200003c80493e2c3e2f780192222b5d4000002b5d40cc401e3861a803b13861a800000061a8035a403a9c61a8047ef4538a400000538a4335f0236e30d40258c61f602000001f6020d8921258186a012a9f0c7fc000000c7fc0303e000890033e15013e0036ee501f2003d09502a500493e59fd8c350096eb05c5f8000005c5f813550517c61a804b1b82aed4000002aed4079b00022400bd356a5c30d4025a26147a000000147a003184155a186a012bea09d510000009d510144b00089002d025ac48c3500956484bad0000004bad008290573461a804a874247480000024748032780022400adf1404f800b0fd40aa000b7196bfc30d40251bc117c600000117c6010b6164a186a01283a086da00000086da00504000890029f55b438c350093908409080000040908003185c2061a8049dec1fa8c000001fa8c000000022400a1bd404f800a4c96ebe30d4024dfe0f538000000f53800000187e186a0127c00761d000000761d00000000890026255013e0027ac50412002ab95ca18c35009355036fd00000036fd0000006f4c61a8049d7419280000001928000000002240086457dae30d4024fa40b6aa000000b6aa000001e441869e12a66054bc00000054bc0000000089001b775013e001e84502a800249f597d061a804979410300000001030000000329c186a01250f02bd50000002bd5000000008a00124f5df7061a804ad3005d680000005d68000003828186a01302700b750000000b75000000e13c61a804c9f4016a800000016a80000038a9186a01373b003a000000001ef000000008a0001865014000030d501f600061a502ac000c355041800186a50f680030d4512eb0061a85143500c3505)⟩
def crest225RLLLRLRLLRRRLLList : ℕ → Entry := fun _ => crest225RLLLRLRLLRRRLLPage0
def crest225RLLLRLRLLRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x49b3)] :=
  cover _ crest225RLLLRLRLLRRRLLList crest225RLLLRLRLLRRRLLTree _ (by decide +kernel)
def crest225RLLLRLRLLRRRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xb0b5,0x7ebc,0xde35,0x73f,0x2bc5,0x6dbd,0x39d5⟩,Move.read,
  (Bits.readTree 8 0x2341402ea430d400000030d400000015ccc0474e186a000000186a000000000790124f85e8e289f4178ca30d400000030d4010b9616ca186a00e8471795e000001795e07ce908de461a804290861a800000061a8041fd83116186a01290a1452900000145290a9f10de7c61a804a390473cc00000473cc229c83ab8186a012a710f34a000000f34a06a3f0008a0033e1501400036ee501f6003d09502ac00493e5fd0861a804b60c3abb8000003abb81a35820790c3500978586955800000695582b4d800458017a6ac2ec186a012fdb0c081000000c0810498d089c630d4026252151f600000151f606a620011600587ea0284005b8cb1ce461a804c84c2658400000265840a2c8248e0c35009883849f780000049f780ffa800458014992cca6186a0136c0073bc00000073bc000000008b0027ac501f9002ab95a5f630d4026c740cc16000000cc1600000187a061a804d2bc144c400000144c4000000022c007a114050800927d70e78c35009c7481f328000001f328000006195186a013d4102b1c0000002b1c000000008b00124f5c20230d402848c02e060000002e0600000186cc61a805115002bcc0000002bcc00000310f8c3500a296802a680000002a680000062df186a01476a004e80000000259000000008b0001865014200030d501f900061a502b0000c355041e00186a50a8c0030d450e190061a850ecc00c3505)⟩
def crest225RLLLRLRLLRRRLRLList : ℕ → Entry := fun _ => crest225RLLLRLRLLRRRLRLPage0
def crest225RLLLRLRLLRRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRLLRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRLLRRRLRLList crest225RLLLRLRLLRRRLRLTree _ (by decide +kernel)
def crest225RLLLRLRLLRRRLRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0xa213,0x7702,0xb8ab,0x596,0x1950,0x750d,0x32b2⟩,Move.read,
  (Bits.readTree 11 0x34adc03ebc61a800000061a8000000312a0271d461a800000061a8000000001e00493e16b889a05056758c2b7800000c2b783dd5048dc61a80355045b3f8000005b3f81f6543b9230d402107c30d400000030d401d49e13918c35009077896ff00000096ff0509105a2230d4024cda234da00000234da137e617840c3500929e070de00000070de03248000450019f0a80a0001b77280fb001e84a815580249f2e4a430d4024d3a1a04c000001a04c0b2681a0b0c3500937e063fb00000063fb029eb069b830d402509417e060000017e0609b2600114005d12a0280005e9abae60c3500943805d7c0000005d7c0256506c6830d402518c16dd60000016dd608fee00114005ac8bb4f8c35009492059980000005998022b686e0830d402528215ca20000015ca20830200114005940a0280005a04bbb80c350094fb854f100000054f101f0b06ff230d4025450150bc00000150bc07a441c180c3500952005328800000532881dc4800450015d6280a00015eeaf0d230d40254f6148b200000148b2074181c528c3500958c05133000000513301c59800450015a5af1b630d40255bc14040000001404006d601c888c3500957984f110000004f1101a8500045001574a80a000158d281560015be2826700161fa83d30016e32f29630d40257221379400000137940662a1cc68c350095e004d1f0000004d1f01907000450015442f38e30d4025732130560000013056060a41d040c350095c484b888000004b88817dc00045001513280a000152baf46430d40258b6124da00000124da057561d570c350096530473a800000473a81422000450014c9a80a00014faaf65830d40259d811580000001158004a4c1dd90c350096d2843a080000043a08111d800450014682f84430d4025ba2102c000000102c003a78001140050dea03ec005264be7f0c3500976b838fe80000038fe805ce07ea030d4025b6c0cd88000000cd880000000114004c4aa0280004f58a0f4c005572b076c61a804b6b0174f400000174f400000272a8c3500965e0253800000025380000000045800f42280a100124face33186a0131450396000000039600000009bf630d4026b7c04f4a0000004f4a000000011600249eb3a9061a804e1100711800000071180000027430c35009d100099900000009990000000045800493aceeb186a013b1b00df20000000df20000009db430d40277ee012ca00000012ca0000000116000926b3a6061a804f5080136400000013480000027670c35009ecc00151000000013e0000004f4f186a013ea30025f0000000120000000008b0000c350142000186501f900030d5036700061a504d5000c355064300186a519770030d451d030061a851db600c3505)⟩
def crest225RLLLRLRLLRRRLRRList : ℕ → Entry := fun _ => crest225RLLLRLRLLRRRLRRPage0
def crest225RLLLRLRLLRRRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRLLRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRLLRRRLRRList crest225RLLLRLRLLRRRLRRTree _ (by decide +kernel)
theorem crest225RLLLRLRLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRRRLRR
theorem crest225RLLLRLRLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRRRLR
def crest225RLLLRLRLLRRRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xc1e8,0x2a33,0x1b8f,0x595,0x1713,0x7264,0x2fd2⟩,Move.read,
  (Bits.readTree 11 0x546e0000028f220000028f22000001090000001a770550280000055028000000021c0493e16e2040ae85a188b96d000000b96d041c507fc8c350069cd892120000009212027100571061a8041080514b400000514b427100371830d402263e2367c000002367c11d941e31186a011b440dae3000000dae3058d3000890036ee5013e003d09501f300493e5893c61a80475f82e86c000002e86c10e282509186a011dd30affb000000affb03e550971461a8047c142708000000270800b8cc0022800b0fd4050000b719673a186a011f130954300000095430291909ff461a8047d00247dc00000247dc09aa8282c186a01202d08e430000008e43023d80008a002993501400029f55a22c61a8047f8022bac0000022bac0846828c5186a0120960876b000000876b01e600008a0028d05a43461a80481c4209900000020990066282966186a012109080e000000080e0019110008a00280d5014000286f502ac0029325a6fc61a80485b81fcfc000001fcfc05f4029f7186a01214007d8f0000007d8f0164d0008a00277b5a83c61a80486d01ede0000001ede0051bc2a3b186a0121e307a440000007a440139b0008a0027195014000274a5a92461a80489141dbd0000001dbd0042e02aa9186a01225d07492000000749200ed80008a002686501400026e85ac4461a80489241c4c4000001c4c402e7c2b77186a01229406f4d0000006f4d00a6e0008a0025c35ae8461a8048c601a134000001a13400b9400228009589407d8009895418e8009eb142cd000aae56c51186a0124a2064db00000064db000e30b5b061a804923818d8c0000018d8c0000000228008f6d6dea186a01270405f200000005f20000000008a0023185bddc61a804a890162e000000162e0000000022800864573b5186a012e1e050440000005044000000e3d461a804c60c11ee80000011ee80000000228006ddd40500007a114106000927d7d03186a013642039770000003977000000f34461a804e95009ea80000009ea8000000022800493d7d75186a013c8801c4c0000001c4c000000f55061a804f82804cf00000004cf0000000022800249d7cfc186a01401e00a010000000a01000000f5dc61a80501e8013300000001330000003e38186a0142b4005230000000279000000008a0001865014000030d501f600061a50362000c35504ce00186a516940030d4519670061a851a1a00c3505)⟩
def crest225RLLLRLRLLRRRRList : ℕ → Entry := fun _ => crest225RLLLRLRLLRRRRPage0
def crest225RLLLRLRLLRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLLRLRLLRRRRList crest225RLLLRLRLLRRRRTree _ (by decide +kernel)
theorem crest225RLLLRLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x43eea = ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x43eea = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRRRR
theorem crest225RLLLRLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRRR
theorem crest225RLLLRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLRR
theorem crest225RLLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLLR
def crest225RLLLRLRLRLPage0 : Entry := .page
  ⟨⟨0,0x4268,0xa300,0x8821,0xc8ed,723,0x4613,0x7676,0x3c57⟩,Move.read,
  (Bits.readTree 10 0x1a10404d1c30d400000030d400000011d790537c186a000000186a000000000790124f85a104db202a4dc61a800000061a802bab02e1861a8034adc54a280000054a2813898291830d401fe362c10a000002c10a138861bed186a0121e611ecd0000011ecd09fe300089003d095013e00493e59ae461a804a5083bac4000003bac418a0828c9186a012aa00c4c7000000c4c7042bc0008a002dc65b49c61a804bf503280c000003280c141282d99186a012bbf0a644000000a64402c820008a0029325be5861a804b2002819000000281900a3903063186a012d79096bc00000096bc0206d0008a0026e85c45061a804b75c22d540000022d5405ec800228009895407d8009eb140d8800aae57318186a012ee907f3b0000007f3b00cb60d50c61a804c2841c9d0000001c9d00000000228008c6177e7186a01341606b390000006b39000000008a0021915f61061a804d1a016dac0000016dac0000000228007a1140ab000927d66a60c35009a180225c800000225c8000005664186a01373e02ecd0000002ecd000000008b00124f5adf630d40275f6043ae00000043ae0000015b5861a804f51005c180000005c18000000022c00249d6b988c35009f6a0086e000000086e000000571b186a013fda00b5f0000000b5f000000008b0004935adba30d402829600ba00000000ba00000015c8061a805071000b680000000b68000002b980c3500a0ff800b800000000b600000057b4186a0142a10013d000000009b000000008b000061501420000c3501f9000186502b000030d5041e00061a5058c000c35506fa00186a50ecc0030d4510ea0061a85119c00c3505)⟩
def crest225RLLLRLRLRLList : ℕ → Entry := fun _ => crest225RLLLRLRLRLPage0
def crest225RLLLRLRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLLRLRLRLList crest225RLLLRLRLRLTree _ (by decide +kernel)
def crest225RLLLRLRLRRPage0 : Entry := .page
  ⟨⟨1,0x4650,0xd2c7,0x3a2e,0x6be3,0x916,0x3246,0x5cc6,0x45b2⟩,Move.read,
  (Bits.readTree 7 0x1ecee000002fe0a000002fe0a000001609c24dec61a800000061a8000000001dc0493e166f84e9a028df861a800000061a801e56835ee30d401c8042ebfc000002ebfc1482414908c350088810afe3000000afe305e740676c30d4024e6621526000002152613b2600114007a12a028000927cb0a6461a804a9e83055c000003055c1710825fc8c350096e784670000000467001b8a8004580155cad8cb186a0133bd058900000005890000000008b00249f5da4830d402742405e5c0000005e5c000001b95461a804f9b4056f000000056f00000027840c3500a0a58053e000000053e000000707d186a014424009730000000469000000008b00030d5014200061a501f9000c35502b000186a504d50030d4506f60061a8507aa00c3505)⟩
def crest225RLLLRLRLRRPage1 : Entry := .page
  ⟨⟨1,0x1f40,0xc955,0x3fb4,0x26d3,0x4a5,0x3f16,0x73ff,0x334d⟩,Move.read,
  (Bits.readTree 9 0x3b7a000000b48b000000b48b0000005b804bbf0b8d5000000b8d5000000003a00927c2c7c0cb4a0bb9617b050000017b05043ff0d0e186a00c6a813551000001355103bcf0f5a186a010433106ed00000106ed06ce60008800493e5c6f8c35008f258642d800000642d8255e874d061a8047e142aeb8000002aeb80bfc03bbe30d40241a2135d600000135d6043b000112005264be7c186a0122c208b440000008b4401416080dc61a7c4871422020000002202004bc8207a186a01235808056000000805600b4f0008a00256250140002625501f50027ac5035f002ab9584a061a8048b601e1dc000001e1dc00a2c2228186a01226a077460000007746001b80008a0023db587b061a804997c1c1fc000001c1fc0000000228008c616322186a0128b606ba60000006ba6000000928061a804a92019b2c0000019b2c00000002280080294050000864565ce186a012cfe05eb70000005eb7000000a5b461a804c1a0152a800000152a80000000228006ddd40500007a114133800927d6de4186a0133cd04a760000004a76000000d1d861a804d2181002c000001002c00000002280055717cc4186a01353c02dbd0000002dbd000000008a00124f5834a30d4026f220417a000000417a000001060061a804e680059080000005908000000022c00249d608c0c35009e24005ca80000005ca8000004197186a013d08005960000000596000000c35009fcc000ae00000000ae000000427d186a013e86002b3000000014f000000008b0000c350130000186501e700030d5029e00061a5040c000c355062e00186a50f680030d4510d00061a85118300c3505)⟩
def crest225RLLLRLRLRRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLRLRLRRPage1)
    [crest225RLLLRLRLRRPage0]
def crest225RLLLRLRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
def crest225RLLLRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLLRLRLRRList crest225RLLLRLRLRRTree _ (by decide +kernel)
theorem crest225RLLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLRR
theorem crest225RLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRLR
def crest225RLLLRLRRLLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xd141,0x3e90,0x84d6,0x81e,0x2119,0x6830,0x3c54⟩,Move.read,
  (Bits.readTree 8 0x1f3f200000308ec00000308ec0000012f74128ce30d400000030d4000000000f00249f0b80227436168f030d400000030d401051410d20c3500785f8b789800000b789857378651e30d402282830d400000030d40257b21085461a80493a450a7c0000050a7c33e1422b68c35008bf9072ed00000072ed0335904e9f186a0124330eaa7000000eaa707dc70008b0033e1501420036ee501f9003d09502af00493e5a68430d4024c641839200000183920b3ca1633461a804a7282800400000280040fd940022c00b7196f928c350097608372f800000372f800000004580155caeb69186a0134d4053b000000053b0000000008b00249f5d95430d4027c4a072940000007294000001b1e061a805019c09db80000009db8000000022c00493d75e68c3500a21000aa00000000aa00000006c83186a0145a000a0f0000000a0f000000d9d830d4028c86009ba00000009ba000001fc4186a01494d0057f00000002a500000000890001865014000030d501f700061a502ae000c355041c00186a506f80030d450a890061a850b3d00c3505)⟩
def crest225RLLLRLRRLLLList : ℕ → Entry := fun _ => crest225RLLLRLRRLLLPage0
def crest225RLLLRLRRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLLRLRRLLLList crest225RLLLRLRRLLLTree _ (by decide +kernel)
def crest225RLLLRLRRLLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x9c6e,0x9a77,0xf844,0x604,0x2ca7,0x787f,0x35cd⟩,Move.read,
  (Bits.readTree 11 0xf6eb015a1186a000000186a0000000a9e281d430c350000000c350000000003c80927c2d211494f0939f186a000000186a004e2809e0162ec0b694186a000000186a006cb20008800927c5a090c35006aaf8c350000000c3500434b042e830d402046030d3c0000030d3c1e3ac13ab0c34e08d30088e400000088e403d8886b0030d40256a8265a600000265a6164f21bbf0c3500930287be58000007be583e17800450019f0a80a0001b77280fb001e84a815600249f2f7b830d402511c1d224000001d2240d8fa1f240c350094be071cb00000071cb032e487d5030d402520019cdc0000019cdc0a3ee00114005d12a0280005e9abfc68c350094a606239000000623902527040cd186a012ac60bfb9000000bfb9048680008b002d025835830d40257041652400000165240794c10b2461a804b0882abd8000002abd80dbbc0022c00adf14050800b0fd40abc00b71961d38c350096d004cf80000004cf80144a8463d186a012e45091160000009116023c00008b0029325901030d40255d80e8d4000000e8d40000000116004f58a03f2005572b37b061a804a8a0199140000019914000002cd40c350094d5828f500000028f50000000045800f42280a100124fad97e186a012ddc03f3f0000003f3f000000b25230d40264fc058240000005824000000011600249eb671061a804d60807ef00000007ef0000002cd18c35009bb780ac90000000ac90000000045800493ad9f8186a0138c300fcd0000000fcd000000b3b430d40273720156000000015600000000116000926b666061a804ec3c015e400000015e4000002ccd0c35009dc780178000000016780000059e8186a013bbe0017d0000000168000000b3f830d40277ac0018e000000016e00000186a013bc5000020000000000000000007900003050130000061501e70000c35029e0001865035500030d504c300061a50631000c355079f00186a5102f0030d4513bc0061a85152300c3505)⟩
def crest225RLLLRLRRLLRLList : ℕ → Entry := fun _ => crest225RLLLRLRRLLRLPage0
def crest225RLLLRLRRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4362,0x4798)] :=
  cover _ crest225RLLLRLRRLLRLList crest225RLLLRLRRLLRLTree _ (by decide +kernel)
def crest225RLLLRLRRLLRRPage0 : Entry := .page
  ⟨⟨1,0x7d00,0x104b,0x115c1,0x1a4ea,0x177e,59,0x8de1,0x3aca⟩,Move.read,
  (Bits.readTree 9 0xc35200000186a000000186a0000000903201f250c350000000c350000498003c80927c2c984d97416d6c607e400000607e01b58022b8a60e870f60c30f800000c30f05dcd8004380493e2c8a8b678077550c129800000c1298650786850c1f586eb189afb8000009afb8421e04c6861a8047ecc47af80000047af824f9c2b8830d402593a1db50000001db500e8f41756186a0132880d8df000000d8df067720bf78c350098df85809800000580980f9e8004480192d2809f0019f0a80f9801b7728154001e84a81ae00249f2e1a861a804b49c2884800000288480402431d430d40250501314400000131440158c00112005e9ab980186a0123d90901d000000901d006390cfb8c35008e6f0435d000000435d000310004480161fa809f0016e32e96461a80454941f800000001f80000000394630d4022ed00eab4000000eab40000000112004f58a027c005572bdc9186a01084906450000000645000000090e061a8042ad014d000000014d000000000228007a11404fc00927d6dfe186a010ee50427a000000427a000000d9cc61a804111c0a814000000a814000000022800493d7558186a01158f017eb00000017eb000000d5a061a80493a40300c000000300c000003571186a012c2e006020000000602000000b198c34f09a818011180000001118000004dae186a013d18000020000000000000000008b0000c350140000186501f600030d502ac00061a50362000c35504ce00186a50a770030d450eb30061a85101700c3505)⟩
def crest225RLLLRLRRLLRRList : ℕ → Entry := fun _ => crest225RLLLRLRRLLRRPage0
def crest225RLLLRLRRLLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3151,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLLRLRRLLRRList crest225RLLLRLRRLLRRTree _ (by decide +kernel)
theorem crest225RLLLRLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] 2 0x3151 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] 2 0x3151 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3151,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLLRR
theorem crest225RLLLRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] 0 0xd48 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] 0 0xd48 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLLR
def crest225RLLLRLRRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xdc2f,0x1b03,0x528a,0xa2f,0x12cf,0x6171,0x40d5⟩,Move.read,
  (Bits.readTree 8 0x1d754000004b6e4000004b2e0000003da80000039b30c350000000c350000000004380927c2f14876d905ad50c350000000c35004ded84b6830d401f4322c846000002c84616b961c190c35008d2e0b693000000b693079ec046cd186a01254712d590000012d590bf3409f0c30d40249421fbf8000001fbf811db01524861a80490c83bae0000003bae02179c2b7c0c3500925c06e8b8000006e8b83d300004580192d280a10019f0a80fc801b7728158001e84a81b300249f2d979186a01252d0cb02000000cb0206dbd0b89030d4024d12178b200000178b20c85600116005e9ab7d0861a804a0ec2b3cc000002b3cc16474312f0c3500951404db28000004db28254c0004580161fa80a10016e32e5be186a012b6108c7e0000008c7e03e180d0ce30d40257e01091800000109180644400116005264bb4f461a804bfc418bac0000018bac033380022c009eb1407e400aae578b48c350099920297400000029740000006c12186a013512045250000004525000000008b001e845014200249f5e29830d40281ba067620000006762000001c49c61a8050d0408da80000008da8000000022c00493d783a0c3500a3660099b000000099b0000007149186a014828008f300000008f3000000e39230d40291580088e000000088e000001fdf186a014b700053f000000027000000000890001865014000030d501f700061a502ae000c355041c00186a50a8b0030d450ed30061a850f8700c3505)⟩
def crest225RLLLRLRRLRLList : ℕ → Entry := fun _ => crest225RLLLRLRRLRLPage0
def crest225RLLLRLRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLLRLRRLRLList crest225RLLLRLRRLRLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRLLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x98e2,0x8035,0xd98d,0x61d,0x1867,0x718a,0x36ea⟩,Move.read,
  (Bits.readTree 8 0x36e080cb9461a800000061a80000003964824e4061a800000061a8000000001e00493e171f89eec059b70c350000000c350042e58544c61a80386505ab90000005ab901fdf0225c186a010d93186a000000186a0106960b8f861a8049c4c4bc4c000004bc4c2b7e0343e186a0125a410014000001001407f6a0dd4c61a804a40835ac00000035ac0164800022800cf854050000dbb9407d800f42540ab00124f97a97186a012c060b337000000b337040060f9a861a804bce824e0c0000024e0c09d880022800b71961888c35009a1f837fd00000037fd000000004580155cace60186a01353b0539b000000539b000000008b00249f5ac4430d40271a6072bc00000072bc000001577461a804f45009f580000009f58000000022c00493d6aa68c3500a10800aa78000000aa780000042be186a01450300a3a0000000a3a000000acda30d402896c009be00000009be000001faa186a01484b0052c000000028a00000000890001865014000030d501f700061a502ae000c355041c00186a506f60030d450a830061a850b3600c3505)⟩
def crest225RLLLRLRRLRRLLLPage1 : Entry := .page
  ⟨⟨1,0x38a4,0x922d,0xa967,0xf6a3,0x804,0x364f,0x788e,0x3483⟩,Move.read,
  (Bits.readTree 9 0xfc41002a5186a000000186a0000000a9bf013bf0c350000000c350000000003c80927c2cba13f780a6d6186a000000186a0000000f602abea184843066400000306640c9340010e0124f8bfe22f5121c3102f6fa000002f6fa0ea48191b186a01018d186a000000186a00c8ee086b061a8048bb05145400000514542878426ba186a0122fa1180a000001180a073610a23461a80496703b530000003b53015f500022800cf854050000dbb9407d800f42540aac0124f96b7a186a0125f20dcdd000000dcdd04d9f0b41461a804a47c34bd40000034bd41280c0022800bd356e62186a0127fb0c392000000c39203c830bbe461a804a3fc2e0e8000002e0e80cc700022800b4096fae186a0129ec0af94000000af9402c710c17861a804a95c298100000029810091580022800adf14050000b0fd40ab000b719712c186a012bbb09e720000009e7201e740c7c861a804ae88256940000025694058e80022800a7d572a0186a012cca0887500000088750092c0008a0029325d1fc61a804b9781ef08000001ef080000000228009eb140ab000aae578e3186a012e6d06c990000006c99000000895e30d4025c7e0af2e000000af2e0000000116003d08a028200493eb3c2461a804c01810ad40000010ad40000027690c35009ae38170200000017020000000045800927acf6e186a0139790213400000021340000009e9430d402778a02d260000002d26000000011600124eb3ea061a804f5200420c000000420c0000027c90c35009f270059100000005910000000045800249acf4f186a013fe5005b300000005b30000009ed830d40280e00060000000005ca000001ec8186a0142980036900000001ae00000000890000c350140000186501f700030d5036500061a504d3000c355064100186a50eca0030d4512550061a8513bb00c3505)⟩
def crest225RLLLRLRRLRRLLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLRLRRLRRLLLPage1)
    [crest225RLLLRLRRLRRLLLPage0]
def crest225RLLLRLRRLRRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d951)
def crest225RLLLRLRRLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLLRLRRLRRLLLList crest225RLLLRLRRLRRLLLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRLLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xa06f,0x574b,0xa273,0x7b3,15,0x6a02,0x39d6⟩,Move.read,
  (Bits.readTree 9 0x6648000000b5ad000000b5ad0000007f8c83a878a5f0000000a5f0000000003c00927c2fe0143f10a59a17e260000017e26067870c4f8c350070ce8b4bc000000b4bc05a8e04d9c30d4021b6e30d400000030d40272d219c50c3500936188d990000008d9905b678744e30d4024ca81d6b8000001d6b81043e1f0a0c350093a186c158000006c15835c007f8a30d402508e18d140000018d140bfc8001140064b4a02800067c2a03ec006ddca0558007a12a06c400927cb08f461a804a5b831ab40000031ab418b4021b10c350094f5861aa00000061aa03120800458018082c3e2186a012ac10ae2f000000ae2f04f48089ee30d40257a814d500000014d50093f600116005d12a0284005e9ab1a7c61a804abf02c1f0000002c1f015c8023958c350096a604bb68000004bb681f43800458016812c861186a012e950905d000000905d0392d094aa30d40262bc130be00000130be08ade001160056f8a028400587ea0560005b8cb2a8461a804c1681eec4000001eec40a03026b60c350098f70381c800000381c80e9a000458014992d04d186a0134ea059c100000059c1000000008b0027ac501f9002ab95ada230d4026ab808f680000008f68000000011600493eb5fb861a804e8140c434000000c434000002bdc0c35009ea3010f580000010f58000000045800927ad866186a013f24017f500000017f5000000b07e30d40281a8020ae00000020ae000000011600124eb5f9c61a8050c100221c000000221c000002c280c3500a1c98020d000000020d0000005917186a014580004500000000201000000008b0001865014200030d501f900061a50367000c35504d500186a50d690030d4511ac0061a85125f00c3505)⟩
def crest225RLLLRLRRLRRLLRLList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRLLRLPage0
def crest225RLLLRLRRLRRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRLRRLLRLList crest225RLLLRLRRLRRLLRLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRLLRRPage0 : Entry := .page
  ⟨⟨1,0x7d00,0xbc2,0x11b09,0x1a903,0x1b52,0,0x81dd,0x3e85⟩,Move.read,
  (Bits.readTree 11 0x712600000186a000000186a0000000c33600000186a000000186a0000000d7a800000186a000000186a00000000078013d625011c0155cc58ccc805c90c350000000c350000000003c80927c2cd04ddc016d8c6079000000607901b5802b614cf209ad11850200000185020c8540008600927c5e682da921b98a2ff5a000002ff5a190a816ea30b2e1c1982e3da000002e3da1664c1f5230d40245582363e000002363e11c3211f4186a0135910e0a7000000e0a705b5209c60c3500a039860e900000060e90181384ed461a804e6902bbd0000002bbd0079680022400c969404f800cf85407cc00dbb940a9c00f42540d6c0124f9685e30d4026d7e14aaa0000014aaa032de14e2186a01373c09d370000009d37013720aae0c35009d3804d3a0000004d3a0096500044801744a809f0017a6ad68061a804e19c256bc00000256bc03f082ba830d4026922120ba00000120ba017ec00112005a04b61b186a01323108c030000008c03009350b258c350096c38435a000000435a0029d800448015be2809f00161fa81540016e32da0461a804a4d4207500000020750006a02dce30d402510e0fd0c000000fd0c00000001120053eab72a186a01258a07aa20000007aa200000000890029325c248c350094b183b4a0000003b4a00000065e861a804b32c1ca00000001ca000000000224009895404f8009eb140d7400aae5741c30d402490e0d4c8000000d4c8000001cd4186a0129ae06231000000623100000000890021915f648c35008ea58291f000000291f0000000044800f42280f980124facd8e30d4023c7807ff00000007ff000000198e8c35008b33815bc00000015bc0000000045000927aed8030d402521a02d840000002d84000001b728c3500a0cd005aa00000005aa0000006df430d4029b7600b480000000b48000001b830c3500a9dd8016800000001680000006e1830d402ad7a002cc00000002cc000001b878c3500ac1e8005880000000588000004e39186a015daf000020000000000000000008b00003050141000061501f70000c3502ad0001865036300030d5041900061a504cf000c355063b00186a510d60030d4515100061a85167300c3505)⟩
def crest225RLLLRLRRLRRLLRRList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRLLRRPage0
def crest225RLLLRLRRLRRLLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRLRRLLRRList crest225RLLLRLRRLRRLLRRTree _ (by decide +kernel)
theorem crest225RLLLRLRRLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLLRR
theorem crest225RLLLRLRRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLLR
def crest225RLLLRLRRLRRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x7ee7,0x9969,0xe1cb,0x5be,0x2903,0x7040,0x3ea5⟩,Move.read,
  (Bits.readTree 8 0x159be092e030d400000030d40000001e5d010a6e30d400000030d4000000000f00249f0b5312d800ae1c186a000000186a00bbaa0f7630d40184362d68a000002d68a0f3c010cc186a0104031587f000001587f08ecd0b098c3500903f8730e800000730e82c3f00044801e84a809f00249f2f98c61a804aea8307cc00000307cc107842023186a012ded0a1a6000000a1a6029e90008a002dc658b2061a804be2424dcc0000024dcc07cc8241f186a01308d08a4a0000008a4a019650008a0029325942061a804bf441cce4000001cce40000000228009eb1407d800aae5683c186a013089066230000006623000000c31061a804c4f414a700000014a700000000228007a114050000927d7d56186a01312203e4d0000003e4d0000009b2a30d40263d4053ba00000053ba000000011600249eb33d461a804e3c0059c400000059c40000026c98c35009e078056080000005608000004e9f186a01424c008c4000000044c000000008b00030d5014200061a501f9000c355036600186a5085f0030d450a7c0061a850b2d00c3505)⟩
def crest225RLLLRLRRLRRLRLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x4d5a,0xd9e0,0x14162,0x6e7,0x207d,0x8040,0x3b74⟩,Move.read,
  (Bits.readTree 9 0xa4b604b7a186a000000186a0000000e79b08458186a000000186a001c46000780124f8595c3872020c350000000c35007f0807502ebc41a4b82f570000002f57012d1012e430d401ea4a30d400000030d401ad461046186a0122971556100000155610dfb609b30c3500997f877dd00000077dd037c880044801b772809f001e84a80f900249f2d7e461a744cab02d968000002d9680c4c02fae30d402684214ee60000014ee604d981882186a013450099cb00000099cb01cb600089002c3f5013e002dc65ccf8c35009a4704a6d8000004a6d80cdb0682461a804d64423498000002349804c980022400a7d5753030d4026bfc113b600000113b6023be1afb186a01358e083e200000083e200cb40008900286f5013e0029325d780c3500996883be18000003be180000070d061a804cde81cd54000001cd540000000224009895404f8009eb14104800aae57abc30d40266f80d91a000000d91a0000010338c35009a40831d880000031d880000000450010c8ac6d630d40267e20a906000000a9060000000114003d08a03ea00493eb6490c350099e5820180000002018000000772a30d402660e0569e000000569e000000011400249eb067c61a804e6d805c080000005c0800000210b8c35009f2100594000000059400000042e2186a0147c60080d0000000422000000008b00030d5014200061a501f9000c355036500186a50be30030d450eb30061a850f5800c3505)⟩
def crest225RLLLRLRRLRRLRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLRLRRLRRLRLPage1)
    [crest225RLLLRLRRLRRLRLPage0]
def crest225RLLLRLRRLRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d951)
def crest225RLLLRLRRLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLLRLRRLRRLRLList crest225RLLLRLRRLRRLRLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x8f31,0x69ca,0xab7d,0x756,0xedf,0x6d3f,0x3e39⟩,Move.read,
  (Bits.readTree 9 0x32724000005bebc000005bebc000002f9882762458540000005853c00000001e00493e16aa89771051ba0c350000000c35004743848e461a80362b05eaec000005eaec272f83d6a30d402281030cd80000030cd81ee6e13af8c350091e9886ba80000086ba84796058bc30d40253521a6f4000001a6f40be4000114006ddca0280007a12a03ea00927cb93e0c350095d8859908000005990824d286c2230d40259861461e000001461e07bfe1bda0c350097420490b800000490b818330004500161fa80a00016e32f33230d4025db410d380000010d3804fe81dd68c3500983903d738000003d7380f72000450014992fb4230d40263240c990000000c9900093400114004f58a03ec005572b0c5061a804de2815b4c0000015b4c0000028520c35009b468229c800000229c8000000045800f42280a100124fad289186a013aa50354e000000354e000000a4c630d4027e9a049580000004958000000011600249eb4bf461a8050844068e800000068e80000029708c3500a201808e780000008e78000000045800493ad338186a01452e00cfc0000000cfc000000a63e30d4028c560118c000000118c0000000116000926b4ba461a8051e18011f400000011f40000029880c3500a3f28011b000000011a8000005381186a01490f0021300000000ff000000008b0000c350142000186501f900030d5036700061a504d5000c355064300186a50bf50030d450ecb0061a850f7e00c3505)⟩
def crest225RLLLRLRRLRRLRRLList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRLRRLPage0
def crest225RLLLRLRRLRRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRLRRLRRLList crest225RLLLRLRRLRRLRRLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRLRRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x8a96,0x9c92,0xf1b8,0x164c,0x1be0,0x74b0,0x3b2a⟩,Move.read,
  (Bits.readTree 10 0x854b800000c350000000c3500000004a47c120ac61a800000061a8013880001e40493e16dd84921c2f54061a800000061a80138803e0457cbc2b76461a800000061a801f834002200249f1740a30d40188302fba6000002fba6164ba133c8c35007c750c350000000c35008bb3862a430d4023814270de00000270de19a2c1c200c350090c908ba80000008ba8056ef878ce30d40247d420ff00000020ff0133301eeb0c350090c6070cf80000070cf833050004500192d280a00019f0a80fb001b7728156001e84a81b100249f2c009186a0121d40dba1000000dba1060c3081be30d40245401a45e000001a45e0b47600116006020b057461a8048c302fecc000002fecc127b021618c3500924c861a780000061a78287300045801744a80a10017a6ac41c186a0125890c3db000000c3db053170896630d4024bb6183e000000183e00a53200116005ac8b132061a80495782d104000002d1041145c22a68c350092e30583d800000583d8213000045801650280a10016812c5da186a0126330ad79000000ad790408308cbe30d4024d2c1529a000001529a07a86001160057bab1c7861a8049b802a900000002a9000ffa823be8c3500939c85124800000512481c128004580158d280a10015be2815800161fa82c60016e32c7c3186a0127f60987b000000987b02f75091d230d40251501216c000001216c051cc001160053eab27ac61a804a96c218080000021808085500022c00a4c966130c350096320359b000000359b00000000458013d62815800155cad26a186a012d3805e330000005e33000000b02830d4025d4a097f600000097f60000000116003d08a028400493eb5fd461a804cab00e9f4000000e9f4000002bc70c35009b8c8148100000014810000000045800927ad821186a0139e501d820000001d82000000b00630d402775a028160000002816000000011600124eb5ea461a804f8ac029b000000029b0000002c0c0c35009f7000284000000028400000058f2186a014183004b0000000024c000000008b0001865014200030d501f900061a50367000c35504d500186a511b30030d4515f60061a85175e00c3505)⟩
def crest225RLLLRLRRLRRLRRRList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRLRRRPage0
def crest225RLLLRLRRLRRLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRLRRLRRRList crest225RLLLRLRRLRRLRRRTree _ (by decide +kernel)
theorem crest225RLLLRLRRLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLRRR
theorem crest225RLLLRLRRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLRR
theorem crest225RLLLRLRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x43eea = ![(0xd48,0xde2),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x43eea = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRLR
def crest225RLLLRLRRLRRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x8daf,0x7735,0xc85d,0x9df,0xba8,0x6fbc,0x3ac6⟩,Move.read,
  (Bits.readTree 9 0x6794000000c029000000c029000000477681e04857138000005713800000001e40493e17af8995405a778c350000000c350045ab8565061a803687c5711c000005711c273502202186a010599186a000000186a013d590b9e461a804972c4700000000470002a300347e186a0125370eb2d000000eb2d072b10e00061a8049c30359c800000359c817480397f186a0127e10c519000000c5190517c0008a00325a501400033e1501f60036ee502ac003d095036200493e5ec9461a804a6002d280000002d280118583d16186a012a040ab3e000000ab3e041790008a002f4d5fb8861a804b39c25b780000025b780c110207b0c35009782043f080000043f0811f78004580161fa80a08016e32c2ef186a0130fd06d370000006d37004fc090d430d40268f20c4f4000000c4f40000000116004f58a0284005572b39ec61a804d4f415a140000015a14000002a4c0c35009b57022d200000022d20000000045800f42280a100124fad489186a013aaa035610000003561000000a89830d4027dce049fe00000049fe000000011600249eb53a061a80505ec069b400000069b4000002a5e8c3500a1b78090600000009060000000045800493ad459186a0145fa009710000000971000000a97630d4028d8c00922000000092200000153cc61a8051c70008f800000008f8000002f97186a0148be0029d0000000144000000008a0000c350141000186501f800030d502af00061a5041d000c355058b00186a50b400030d450f830061a85103600c3505)⟩
def crest225RLLLRLRRLRRRLLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x2bab,0xfea6,0x18760,0x1db4,556,0x7def,0x3eec⟩,Move.read,
  (Bits.readTree 7 0xdb9c0000030d400000030d40000001c8340000030d400000030d4000000000f002ab98b31ed014d7186a000000186a000000000790124f85ade278ee1315e2ffb4000002ffb40abe2127a2c24c150d430a920000030a920b942001100124f8b08c178ae0c527158f800000158f8091b30cba8c3500764c8c350000000c35007862842ea30d40241302364c000002364c1431612e40c3500953f074b680000074b683e1b04f8230d4024f3a167a000000167a005e90001140067c2a0280006ddca03ec007a12a055600927cb4ed0c3500916284ea00000004ea0010c68587430d4023a4210ec80000010ec8022c400114005b8cb7638c35008b47037a900000037a9000000004500155cae50e30d2e23d7e0c340000000c34000000195c0c34a893658281c800000281c8000000045000f42280a000124fac679186a0116e503a9f0000003a9f0000008cb830d4023f58050960000005096000000011600249eb174861a804abe00569c000000569c0000023118c350098a68054c000000054c00000046e3186a013ebf006eb00000003ae000000008b00030d5014200061a501f9000c355036700186a506f50030d450a810061a850be800c3505)⟩
def crest225RLLLRLRRLRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLRLRRLRRRLLPage1)
    [crest225RLLLRLRRLRRRLLPage0]
def crest225RLLLRLRRLRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d951)
def crest225RLLLRLRRLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLLRLRRLRRRLLList crest225RLLLRLRRLRRRLLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRRLRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x80d8,0x8ab2,0xc853,0x1e1f,0xa48,0x6e14,0x3b63⟩,Move.read,
  (Bits.readTree 10 0x168d60000030d400000030d40000001f2076a0830a38bdbb000000bdbb00fa00004300927c2d7588e4a840878ba8a000000ba8a02af80410852e5830e7c5f94c000005f94c18d80002240249f172f02eb2e1c032306d400000306d41589c10ed8c35007c1e8c350000000c350090988512c30d4022fba219ac00000219ac1187217018c35008d130779b000000779b0382b861fc30d402307c197a000000197a0086d4192e8c35008c7606031000000603101d0b065d830d402331c1701e000001701e068b80011400632ea02800064b4a03ec0067c2a0558006ddca06c4007a12a083000927cb9ab8c35008d638571180000057118166b0681a30d402353814bf20000014bf204d8e00114006020ba718c35008d760514f000000514f0123d86a9a30d402376a14590000001459004bec00114005dd6bad10c35008e55850ab00000050ab012df86be830d40238ca1365800000136580407a00114005c4ea0280005d12a0558005e9abb0b8c34e08e8984a0d8000004a0d80d7786dfc30d4023b9a124b200000124b20370200114005a04bbab8c35008f68041ae80000041ae807848004500161fa80fb0016e32f0fa30d402448e0e532000000e532000001e328c350092e983529800000352980000000450013d6280a000155caf75830d40269220bd12000000bd1200000124d461a804c2d812d300000012d30000000022c007a114050400927d647f8c35009adf81d480000001d4800000048c1186a013a7f028ab00000028ab000000008b00124f5905e30d4027fda02bba0000002bba00000122e461a8050860029e400000029e40000024880c3500a1790028b000000028b00000049cc186a01460e004370000000227000000008b0001865014200030d501f900061a502b0000c355041e00186a50d5d0030d4512560061a8513bf00c3505)⟩
def crest225RLLLRLRRLRRRLRLList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRRLRLPage0
def crest225RLLLRLRRLRRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x42298,0x43eea),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRLRRRLRLList crest225RLLLRLRRLRRRLRLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x774f,0x8902,0x9f7b,0x24a3,0xa0a,0x6d7c,0x3b2f⟩,Move.read,
  (Bits.readTree 11 0x5f660911f17ba50000017ba5000000b40175180dd3c2ee6c000002ee6c03e800010e0249f0b82c1fd1410cf82d9e0000002d9e00abe01ca22663e1a8282e49a000002e49a0d48c001100124f8b6191720d0e0191381900000138190584d0dfd8c35007b048bb84800000bb8486cd887a4c61a80434843e46c000003e46c18fbc22d8186a010cc00d52d000000d52d043c40948061a80434543158c000003158c0dc402596186a010ecc0b530000000b53002c280008a00325a501400033e1501f60036ee502ab003d095036000493e59bc861a80439b42b67c000002b67c09bb4272f186a010f7e0a65e000000a65e021e40008a00301059e8861a8043ed827bb00000027bb0071882847186a010ff009b5f0000009b5f019da0a10461a804443426058000002605805e2c0022800b89d4050000ba25407d800bd3568c1186a0110580951b000000951b0156a0a35861a804458024e580000024e58054280022800b59168fd186a0111e8090260000009026012320a52061a80447b023248000002324803c4c0022800b2814050000b40969a2186a0111f408a9d0000008a9d00d510a6dc61a80448b0222c000000222c002e3c0022800b03969b9186a0112770854600000085460088b0008a002bdd5a7ac61a8044b80207700000020770016042a2a186a01130b07dd30000007dd3001920008a002b1a50140002b7c50362002c3f5063a002dc65a96c61a8044e981ee98000001ee98000282a93186a01145307aab0000007aab000000008a002a575ab2061a80453541e2ec000001e2ec000000022800a7d56b3e186a01162a076b400000076b4000000af1861a8045d0c1d2e4000001d2e4000000022800a1bd4050000a4c96c2c186a011885070cd00000070cd000000b37c61a80470b01b2f4000001b2f4000000022800989540500009eb14133800aae56e21186a011dbc065870000006587000000c28c61a8048bb41754c000001754c00000002280086457353186a0127ad04e5a0000004e5a000000008a001e84501f600249f5eb5061a804c9f40ef38000000ef38000003a9e186a0138f60296b000000296b000000008a00124f5ebf861a804f82c078fc00000078fc000003adb186a01400c0149b000000149b000000008a0009275e9ec61a8050c5802b140000002b14000003acb186a0144370053e000000053e000000ebf861a805134000b380000000ac8000003b7d186a0146b5002130000000114000000008a0000c350140000186501f600030d502ac00061a50418000c355058400186a516940030d451ad50061a851c3d00c3505)⟩
def crest225RLLLRLRRLRRRLRRList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRRLRRPage0
def crest225RLLLRLRRLRRRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRLRRRLRRList crest225RLLLRLRRLRRRLRRTree _ (by decide +kernel)
theorem crest225RLLLRLRRLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x42298,0x43eea),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRLRR
theorem crest225RLLLRLRRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRLR
def crest225RLLLRLRRLRRRRLLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x8499,0x9b87,0xef19,0x1572,0x1b4d,0x7535,0x3c45⟩,Move.read,
  (Bits.readTree 8 0x3e9600000061a800000061a800000020b861021c30d400000030d4000000000f20249f0b61022f2a1a25c30d400000030d4009c401d862ad56180143087200000308720ce06001100124f8b84d186a00c1731742500000174250a9de093b061a804250c5fea4000005fea43a1b82e1c186a011b961254200000125420ad560d25461a80484d44410c000004410c28fe8377b186a0120a10d978000000d97805cfc0008a0033e1501400036ee501f6003d09502ac00493e5eca861a8048860324f400000324f41495c3d52186a01226b0c55e000000c55e0543e0008a002f4d5f9f061a80493b82a100000002a1000e89820238c3500932704b620000004b62015ac8004580161fa80a08016e32c228186a01286b0870900000087090238c08dc030d402589c0d562000000d5620000000116004f58a0284005572b32e861a804ae501771c000001771c000002a948c350095db025af00000025af0000000045800f42280a100124fad50a186a012fdd03a080000003a08000000a95630d40268d8051380000005138000000011600249eb500861a804e6bc057840000005784000002a588c35009dd70053280000005328000005602186a0141660093b000000048d000000008b00030d5014200061a501f9000c355036700186a5091c0030d450ca90061a850e1100c3505)⟩
def crest225RLLLRLRRLRRRRLLList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRRRLLPage0
def crest225RLLLRLRRLRRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLLRLRRLRRRRLLList crest225RLLLRLRRLRRRRLLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x89ad,0x8fa3,0xd6bc,0xb97,0x257b,0x7158,0x3f00⟩,Move.read,
  (Bits.readTree 12 0x7c70800000c350000000c35000000076988454e8c350000000c350000000003c00927c2eb7139f90b837186a000000186a006d9a09908c350069230b80f800000b80f83fab07a7861a80401b861a800000061a8041a3c2913186a01240c1427e000001427e0d71a0bd8461a804979042a680000042a6821b4831fb186a0128250e2ae000000e2ae063720008a0033e1501400036ee501f6003d09502ab00493e5d56c61a804a73834040000003404015c54374b186a012ab80c865000000c8650521d0e06461a804a58c3074c000003074c136c40022800ba254050000bd3578cb186a012ab40b68b000000b68b044b20e7b061a804ad602cfa4000002cfa410d6c3a53186a012b7e0af19000000af1903f710008a002ca050140002d025eb0c61a804afc42ac34000002ac340f1a43b3f186a012c300a7a1000000a7a1039f40008a002bdd5ef1461a804b1782946800000294680df603c15186a012c6e0a4f4000000a4f40385b0008a002b4b5f11c61a804b3302879400000287940d67c3c6f186a012cf909df30000009df3031c80008a002ae950140002b1a502ac002b7c50418002c3f5063a002dc65f2ec61a804b24c277b400000277b40c96c3cfb186a012cf009bf90000009bf9030d20008a002a885f51061a804b49826be00000026be00c1a83d6d186a012d47096ed00000096ed02c500008a002a2650140002a575f75061a804b76c25fec0000025fec0b95c3e40186a012dd5099ed00000099ed0314e0008a0029c45f8a461a804b82c24114000002411409c780022800a64d407d800a7d57eb0186a012e2708d180000008d18024a00fcbc61a804b58c225600000022560084900022800a3417fb3186a012e450850e000000850e01e930008a00286f501f6002932581b630d4025d260fd24000000fd24030c01084061a804be5c1e25c000001e25c04b180022c009ba161930c350098a1834f600000034f60000000045801312a80fc8013d62848a80155cac5fb186a0131c2063e100000063e100000098f030d40262120b5d6000000b5d60000000116004322b501461a804c210133000000013300000000022c007a11407e400927d6bfe8c35009a3101d600000001d6000000057d0186a01398c028710000002871000000008b00124f5b0ea30d402796e03a040000003a04000001611461a804fc2804f340000004f34000000022c00249d6c4c8c3500a040007418000000741800000587c186a014192009cf00000009cf000000008b0004935b15030d402847e00e840000000e8400000162e461a8050ab0018100000001810000002c5a8c3500a16f8026a000000026a00000000458000f3a80a1000124ad8af186a014315003a000000003a0000000b14e30d40286aa004dc00000004dc0000000116000248b62cc61a8050df4007400000000740000002c570c3500a1ce8009a800000009a80000000458000492d869186a0143d1000a900000000a1000000b0e030d40287b6000a800000000a0000001ddb186a014415000260000000012000000008900001850140000030501f7000061503650000c3504d3000186506f800030d5086600061a509d4000c3550b4200186a51f300030d4522bc0061a85236f00c3505)⟩
def crest225RLLLRLRRLRRRRLRList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRRRLRPage0
def crest225RLLLRLRRLRRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLLRLRRLRRRRLRList crest225RLLLRLRRLRRRRLRTree _ (by decide +kernel)
theorem crest225RLLLRLRRLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x49b3)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x49b3)] 0 0xd95 = ![(0xd48,0xd95),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x49b3)] 0 0xd95 = ![(0xd95,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRRLR
def crest225RLLLRLRRLRRRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x7655,0x739c,0xb39f,0x1054,10,0x6791,0x469c⟩,Move.read,
  (Bits.readTree 10 0x2dd90000005942c000005942c000003afbc1eef450650000005065000000001e00493e17e2091fc860d88b78b800000b78b839a084b9861a8032ed85aa64000005aa6427a0c3bfe30d402236e300f600000300f61f6ae129b0c350090c307db00000007db0046100552030d4024b6c1d3b6000001d3b610b9e165f0c3500941585ea10000005ea1029d9000450019f0a80a0001b77280fb001e84a815580249f2e1ca30d402588219c040000019c040de3018dc8c3500967406375800000637583299000450018082e22c30d40254c61413400000141340808a00114005e9ab9678c3500957504cd98000004cd981daf0676a30d402574412c720000012c72073f000114005a04ba690c350095f484b770000004b7701dfd86a8030d402584c12880000001288007474001140057babab20c35009702845ca00000045ca0198b800450015be280fb00161fa81b10016e32ebf030d4025b420fdc0000000fdc004d221b700c3500971283c9d8000003c9d81110800450014faaef5830d4025e220e216000000e2160391000114005264bcae8c3500981a02d270000002d2700000000450013d62815600155cafc5230d4025f5a09f600000009f600000012b6c61a804b950100340000010034000000022c007a114050400927d68760c3500989e01850000000185000000050b4186a0136bf021b500000021b5000000008b00124f5a24230d4027498030e000000030e0000001441c61a804f2b4042680000004268000000022c00249d68a60c35009f1d806158000000615800000513d186a013f56008330000000833000000008b0004935a2c030d40282a800b5000000009ae000001447861a8050590008cc000000087c0000028ac8c3500a0cd0008f000000008800000051bd186a014235000e5000000006e000000008b000061501420000c3501f9000186502b000030d5041e00061a5058c000c35506fa00186a510ef0030d45147b0061a85152e00c3505)⟩
def crest225RLLLRLRRLRRRRRLList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRRRRLPage0
def crest225RLLLRLRRLRRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xd95),(0x43eea,0x45b3c),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRLRRRRRLList crest225RLLLRLRRLRRRRRLTree _ (by decide +kernel)
def crest225RLLLRLRRLRRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0x684b,0x90af,0xa9e2,0x23f5,0x761,0x714e,0x3e6a⟩,Move.read,
  (Bits.readTree 8 0x46dd800000ba2f000000ba2f0000004a8066ad815628bb66800000bb6681b580004400927c2cf18882f03d410afe4800000afe481f4006ea09e5a867548af49000000af4902ac68004400493e2dba05e60432e844b1e0000004b1e0118b8341830d401f2e82df0a000002df0a18e581bdf186a010dd50f958000000f95807cd7082cc61a80431f8368a000000368a014ce421ae186a010f000b4c8000000b4c80308a0008a0033e1501400036ee501f5003d09502aa00493e58bb061a80446a026fec0000026fec07ff82564186a0111fe08ee40000008ee4015cc0993c61a8044a30203a400000203a4026a40022800b0fd4050000b7196736186a0113c0076020000007602000b30a0a061a80457e01c744000001c744000000022800a4c9690a186a01180306ada0000006ada000000008a0027ac501f6002ab95ab7c61a80476e418c3c0000018c3c000002d50186a01229605b380000005b38000000008a0021915c05461a804998c1316400000131640000000228007a11407d800927d7940186a012cbf039fe00000039fe000000e64c61a804dcb00a0dc000000a0dc000000022800493d79e9186a013d0a01d770000001d77000000e71c61a804fcc4050500000005050000000022800249d7967186a01427e00a800000000a80000000e6c461a8050f540147c000000147c000003a5e186a01488c003f20000000212000000008a0001865014000030d501f600061a50362000c35504ce00186a50b340030d450ebf0061a85102700c3505)⟩
def crest225RLLLRLRRLRRRRRRList : ℕ → Entry := fun _ => crest225RLLLRLRRLRRRRRRPage0
def crest225RLLLRLRRLRRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRLRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd95,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRLRRRRRRList crest225RLLLRLRRLRRRRRRTree _ (by decide +kernel)
theorem crest225RLLLRLRRLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xd95 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd48,0xd95),(0x43eea,0x45b3c),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x49b3,0x4bce)] 0 0xd95 = ![(0xd95,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRRRR
theorem crest225RLLLRLRRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRRR
theorem crest225RLLLRLRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x43eea = ![(0xd48,0xde2),(0x42298,0x43eea),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x43eea = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRRR
theorem crest225RLLLRLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRRR
theorem crest225RLLLRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLRR
theorem crest225RLLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRLR
def crest225RLLLRLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xce80,0x647f,0xa236,0x86b,0x5093,0x6c0b,0x4154⟩,Move.read,
  (Bits.readTree 7 0xaf12800000c350000000c3500000005be4010ba461a800000061a8000000001e40493e166c0512bc2baec61a800000061a8026634363a30d401bad030714000003071413aa215670c350085c90bab0000000bab005ffe06d5e30d40249622232c000002232c10e7200114007a12a028000927cb18ec61a804a22031f8c0000031f8c1575428430c3500958a04cc88000004cc881c060004580155cade64186a0131c50630f000000630f000000008b00249f5dd0a30d4026dfe06b2e0000006b2e000001bf4461a804ed780634c000000634c00000264c0c34f89f01005de00000005de0000007260186a01411300ac10000000520000000008b00030d5014200061a501f9000c35502b000186a504d50030d4506f60061a8507aa00c3505)⟩
def crest225RLLLRLRRRLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x56bc,0xc64f,0x11e94,0x821,0x2858,0x7b42,0x405b⟩,Move.read,
  (Bits.readTree 8 0xae7f04444186a000000186a0000000f5e308b03186a000000186a000000000780124f8594bc85a038c350000000c350090880580177b80cbe41631a000001631a07f800bb0186a00f098152bb00000152bb09c4b09060c35008d910733d800000733d82a3100044801e84a809e80249f2e85461a804b64c2fd7c000002fd7c0f28c371c30d4025d5e1423a000001423a04c0000112005b8cbdfc186a0130c00946c000000946c01d350f6d8c350097b8843ca80000043ca80930800448014992c16030d402657c10e840000010e8402f2810968c3500972203a7b8000003a7b8019200045001312a80a00013d62815500155cac4e630d4025b780d91c000000d91c0000012fe0c3500976583209800000320980000000450010c8ad32630d4025c620aa0a000000aa0a0000000114003d08a03ec00493eba248c350097070203d000000203d00000045ec186a012d6002b640000002b64000000008b00124f58dd030d4026a1a02e920000002e920000011d6061a804e4fc02d500000002d500000023c30c35009db8002cc80000002cc800000480c186a013f9e003b100000001ee000000008b0001865014200030d501f900061a502b0000c355041d00186a50a7f0030d450c9b0061a850d4000c3505)⟩
def crest225RLLLRLRRRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLRLRRRLPage1)
    [crest225RLLLRLRRRLPage0]
def crest225RLLLRLRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
def crest225RLLLRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLLRLRRRLList crest225RLLLRLRRRLTree _ (by decide +kernel)
def crest225RLLLRLRRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xcf77,0x3891,0x5ee8,0x9b0,0x3854,0x613a,0x4778⟩,Move.read,
  (Bits.readTree 8 0x7916800000bc09000000bc09000000406c03d840b924000000b924000000003c00927c2d3f89b6304db80c350000000c35004ed88738461a80392145b344000005b344273182b63186a0112791558a000001558a0b5a00dd9c61a8046d0851ec00000051ec033ab43e65186a0124bc100980000010098086390008a0036ee50140003d09501f600493e58dfa30d4024d8c1bd5a000001bd5a0e11012d7861a804a2f82f73c000002f73c1663c0022c00b719681b8c3500950584d030000004d0301deb8563d186a012bd9082f700000082f702aa10008b0027ac50142002ab95ba1030d4025c420beea000000beea0000017a5c61a804d86c1468c000001468c000040022c007a114050800927d77de0c35009c6901d9f0000001d9f0000006f93186a013ca7028af00000028af000000008b00124f5ddf830d402821602b620000002b6200000159e461a7c50d1002914000000291400000382a8c3500a1ae00275800000027580000053ea186a0145cb0061000000002d3000000008b0001865014200030d501f900061a502b0000c355041e00186a508680030d450b3f0061a850bf300c3505)⟩
def crest225RLLLRLRRRRLList : ℕ → Entry := fun _ => crest225RLLLRLRRRRLPage0
def crest225RLLLRLRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLLRLRRRRLList crest225RLLLRLRRRRLTree _ (by decide +kernel)
def crest225RLLLRLRRRRRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xa689,0x5551,0x515d,0xf62,0x2838,0x7299,0x3ab4⟩,Move.read,
  (Bits.readTree 12 0x10d20000002c9b4000002c9b40000014296119f22addc000002addc00000000f00249f0bd483862c2f0ec609ac00000609ac219d8267030d4016ad82bd10000002bd101068016f0186a00f9a214b500000014b50096310c728c35008cc307286800000728682efb80044801e84a809f00249f2c3e230d4023414189ea00000189ea07f02123b8c34e88d2485ad58000005ad581a7884a9230d40236ec14d0a0000014d0a0539c0011400587ea0280005b8cb3590c35008ddb84fad0000004fad0124584e6c30d4023858130f600000130f603ea8001140053eab3f98c35008e3884a990000004a9900e78850a830d40238f21266c000001266c037c0001140051a0b44f8c35008e2884733800000473380b6a8516a30d4023a3a11d4c0000011d4c02ffa0011400507cb47a0c35008e5e8466c000000466c00b2c8523430d402399e11672000001167202a1200114004fb8a028000501aa05580050dea0830005264b4a08c35008e550445100000044510093e8528e30d4023abc10e1e0000010e1e022dc00114004ef6b4c18c35008eb40436a000000436a008c28531c30d4023b4e10cb40000010cb4022c200114004e62b4c20c35008f178429500000042950082e8538230d4023b9010b580000010b580225a00114004e00a0280004e32a0558004e94b4e70c35008eeb8421b800000421b807d8853e230d4023b5c10738000001073801e6000114004d9eb4fa0c35008eef041378000004137807118543c30d4023b4e10382000001038201b0200114004d3ca0280004d6eb5178c35008ecb84038000000403800617854ac30d4023aca0ffb2000000ffb20175c00114004cdab5310c35008ed703fb80000003fb8005c60549830d4023cf40fd68000000fd680166a00114004c7aa0280004caaa0558004d0ca0b08004dd0b52d8c35008f5883f430000003f43005b7854f830d4023eb41022e000001022e01e2e00114004c18b5468c35008fc6840600000004060007870554230d4023f7a100d800000100d801e0800114004bb6a0280004be8b54e8c350090348404b800000404b807e38558c30d402401a0feda000000feda01d0200114004b54b5678c35008f4803b500000003b50001b1800450012c9280fb0012e1ad63630d4023cd40ed62000000ed6200814159c8c35008fa683bed8000003bed8033d00045001298ad6c030d4023dc80e6ea000000e6ea0037400114004a00a03ec004ac4a0de0004c4aa21c8004f58a2d28005572b5e28c35008f8b838b980000038b98002d0581630d40240140e08e000000e08e000b40011400487ab6310c3500904203715000000371500000000450011edada4430d40243640d7f0000000d7f00000016fc0c3500915a834e700000034e7000000004500112a280a000118c2dd6a30d402476c0cbfe000000cbfe00000183a0c3500930a830c500000030c50000000045001005280a00010c8ae24a30d40257e00b2f8000000b2f8000001ad28c350097da027f680000027f68000000045000dbba80a0000f422831d00124faf40e30d4026b1807e4a0000007e4a0000010d1c61a804dccc0abfc000000abfc000000022c00493d61e48c35009d4600f970000000f9700000043a5186a013c4e015370000001537000000008b000927587ee30d4027b3e01f1c0000001f1c0000010f8461a804f960029f800000029f8000000022c00124d61d30c35009fc7002af00000002af0000004495186a01424c004870000000248000000008b0001865014200030d502b000061a5041e000c355058b00186a524d30030d4526f20061a8527a500c3505)⟩
def crest225RLLLRLRRRRRLList : ℕ → Entry := fun _ => crest225RLLLRLRRRRRLPage0
def crest225RLLLRLRRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLLRLRRRRRLList crest225RLLLRLRRRRRLTree _ (by decide +kernel)
def crest225RLLLRLRRRRRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x742c,0xaa59,0xf318,0xf9c,0x304c,0x7121,0x44bd⟩,Move.read,
  (Bits.readTree 11 0x80b5800000c350000000c35000000043a641a3bc61a800000061a8000000001e40493e169009b7905e9c0c350000000c350036e686b60c35005d558b755800000b75583cf005b7c61a803e9f456ce80000056ce8288f03be030d4022b023094e000003094e28390111c8c3500930087549800000754982eda00045001b772809f801e84a80fa00249f2d0d030d402514e1e184000001e1840fae814830c35009407064c200000064c2022fb800450017a6ad51230d40251c8182f200000182f2080ec15880c350094c585c300000005c3001cc8800450016812d72a30d402524615d320000015d32062c6163e0c350095078561980000056198181a85a5430d402561c15f040000015f0406b0800114005634a02800056f8a03ec00587ea06c4005b8cb6910c350095480525100000052510152d85aec30d4025650140a800000140a804da8001140054aeb6eb0c350095af04e988000004e988124685c5230d4025758131d000000131d0041b000114005326a02800053eab7468c3500960384afb0000004afb00f5f05df830d4025816127ac00000127ac03b10001140051a0b79b8c3500962f0468a800000468a80b4d05f5030d40259e811568000001156802a280011400501aa02800050dea0558005264b80d0c350096e70442c000000442c009d1060f830d4025a681094200000109420202400114004e94b85e8c3500970583ee98000003ee9804bc000450013742e2f030d4025a360e86a000000e86a0000000114004c4aa0558004f58a10b8005572b9c20c35009680036b080000036b080000070e230d4025a7e0c890000000c8900000000114004322bef08c3500964982a088000002a088000000045000f42280fb00124facda0186a012bc403f2b0000003f2b000000a84430d4025f6a0564c000000564c000000011600249eb522861a804d1b807e700000007e70000002a2b0c35009b9000ace0000000ace0000000045800493ad48a186a01394a010020000001002000000a8d630d40274ee015a800000015a80000000116000926b521461a804edf8020400000002040000002a3a0c35009e04802b500000002b50000000045800124ad481186a013c890040b000000040b000000a8f030d40279980056c000000056c0000000116000248b4ffc61a804f4f4005c00000000598000002a178c35009eb30005e800000005a00000054b1186a013dc6000800000000041000000008b00003050142000061501f90000c350367000186504d500030d5064300061a507b1000c355091f00186a518c30030d451b970061a851c4a00c3505)⟩
def crest225RLLLRLRRRRRRLLList : ℕ → Entry := fun _ => crest225RLLLRLRRRRRRLLPage0
def crest225RLLLRLRRRRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLLRLRRRRRRLLList crest225RLLLRLRRRRRRLLTree _ (by decide +kernel)
def crest225RLLLRLRRRRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x7218,0x740e,0x79a3,0x23bf,0x436,0x6ddf,0x41db⟩,Move.read,
  (Bits.readTree 11 0x3ab3000000abe4800000abe480000057a03c2e01d078bb94000000bb9401b580004400927c2d9c08766859690b034000000b03403526856905b43c36a5c50bac0000050bac1af24365a30d401da3e28b000000028b00151161bd6186a01051c0ec1a000000ec1a081f20ed80c34f88720069df80000069df83e6500044801b772809f001e84a80f980249f2c6a830d4021bb217c780000017c780a20e11df0c350086f404e9e0000004e9e012d1800450017a6ac8c230d4021e121208e000001208e0385012ed0c35008794846b300000046b300da004d2a30d4021e76116600000011660033ac136c0c3500878f043bc80000043bc80b390004500158d280a00015be280fb00161fa81560016e32cdbc30d4021ff2107d000000107d0026c0138c8c350088138405d000000405d0084e8004500152bacee630d402209a0ff60000000ff6001fe813b90c3500885903edf8000003edf80715800450014e22cef830d40222240f8f8000000f8f801a6c14090c350087e383d698000003d69805ba000450014b1280a00014c9a81560014faacff230d40220f00f1da000000f1da0136413ff8c3500886f03bb38000003bb38043000045001480ad07630d40221360eb4a000000eb4a00d4614150c350088ad03a6f0000003a6f003288004500144fa80a00014682d0c230d402221c0e4c6000000e4c60072a14290c350088db838940000003894001548004500141f2d0b030d40223e00dcc6000000dcc6000260011400501aa03ec0050dea099c005264b4530c35008922036ba80000036ba80000051e430d402254e0d922000000d9220000000114004e94b4980c35008999035d480000035d4800000537630d40225e40d5c0000000d5c00001400114004d0ca0280004dd0b4988c35008ab8834758000003475800000542830d4022b0c0ce78000000ce780000000114004ac4a0280004c4aa0830004f58a1aac005572b52d8c35008b9e032a700000032a7000000564030d4022f900c700000000c70000000001140047b6b5918c35008cf702ff20000002ff2000000004500118c2d8b030d402381a0b838000000b8380000016df8c35008efc02c2a8000002c2a8000000045001005280a00010c8adb0a30d40245fc0a16c000000a16c0000018308c350093c90241d000000241d0000000045000dbba80a0000f422826700124fae99c30d402529e06fdc0000006fdc000001c4c0c35009ab80135500000013550000000045000927af1e230d40274a60388a000000388a000001c670c35009e08809a280000009a28000000045000493af0e030d4027d9c0142a000000142a000001c5d8c35009fed8027500000002750000004f5d186a014733000020000000000000000008b0001865014100030d501f700061a50363000c35504cf00186a51b8f0030d451e630061a851f1700c3505)⟩
def crest225RLLLRLRRRRRRLRList : ℕ → Entry := fun _ => crest225RLLLRLRRRRRRLRPage0
def crest225RLLLRLRRRRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLLRLRRRRRRLRList crest225RLLLRLRRRRRRLRTree _ (by decide +kernel)
theorem crest225RLLLRLRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRRRRLR
def crest225RLLLRLRRRRRRRPage0 : Entry := .page
  ⟨⟨1,0x2af8,0x8639,0x7388,0x7857,0xf82,0x34bc,0x6d52,0x46b7⟩,Move.read,
  (Bits.readTree 10 0x9b810000016f8f0000016f8f000000e9b01544e2e338000002e1ca00000000ee0249f0b75047468270845e1d4000005e1d41634c39e861a8029a8853d840000053d84138803ac061a803f9044176800000417681f0b0002200124f96d3830d4023df415c480000015c48060c81a06186a01219808f430000008f43016860e148c350091728417400000041740061e074c061a8048cc81e4b0000001e4b00135800224009895404f8009eb1407cc00aae57c2c30d4024a3a0e39c000000e39c000041f3f186a0126b006d2b0000006d2b00000000890023185819061a804a2e41a200000001a2000000021cc186a012a12063d500000063d5000000008a00200a5014000219158cb461a804b03817c700000017c700000024c6186a012db505a5d0000005a5d000000008a001cfd5974061a804c334146e800000146e80000000228006ddd407d8007a114133000927d69ca186a01343b047f100000047f1000000bb8861a804de140f80c000000f80c0000000228005571768b186a01384f033e100000033e100000083c430d4026f3c0532600000053260000000116001e84a028200249eb213861a804e33807db80000007db80000024150c35009dc580ab10000000ab10000000045800493ac7c2186a013f1000b240000000b24000000902430d402815800ae60000000ae600000120f461a80505b400ac80000000ac800000240c8c3500a0e9000b380000000af0000004893186a0142a0001020000000083000000008b000061501420000c3501f9000186502b000030d5036700061a504d5000c35507ae00186a50f7a0030d4510e20061a85119500c3505)⟩
def crest225RLLLRLRRRRRRRList : ℕ → Entry := fun _ => crest225RLLLRLRRRRRRRPage0
def crest225RLLLRLRRRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRLRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x4778e,0x493e0),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLLRLRRRRRRRList crest225RLLLRLRRRRRRRTree _ (by decide +kernel)
theorem crest225RLLLRLRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x4778e ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x4778e = ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x4778e = ![(0xd48,0xde2),(0x4778e,0x493e0),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRRRRR
theorem crest225RLLLRLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRRRR
theorem crest225RLLLRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRRR
theorem crest225RLLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRRR
theorem crest225RLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRRR
theorem crest225RLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLRR
theorem crest225RLLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRLR
def crest225RLLLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xcc16,0,0x1c30,0xb4b,0,0x5762,0x48ef⟩,Move.read,
  (Bits.readTree 8 0x9ca60193289ca60000006c90000003b0314db20000014db200000000870124f85bbf00000086f5186a000000186a009c400fcc8000007a800a6b6800000a6b68557c05bce000002424e2925c000002925c1a6a81cbb80000093068828d800000828d84a6387f6c0000024f1417df00000017df00c9b200114006ddca0280007a12a03ec00927cb20bc000004a2d8290f400000290f41512026720000009511045cf00000045cf02186800458016e32d2120000012c2006b8e0000006b8e02c6e0008b002ab95bfb2000002632c086080000008608000000011600493eb9aec0000050ed80948800000094880000033db000000a4410087900000008790000004a970000014bb40083c000000083c000000d13c00000297460081400000007e4000001fc40000014e88004eb000000023e00000000890001865014000030d501f700061a502ae000c355036500186a506410030d4509180061a8509cc00c3505)⟩
def crest225RLLLRRLList : ℕ → Entry := fun _ => crest225RLLLRRLPage0
def crest225RLLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] :=
  cover _ crest225RLLLRRLList crest225RLLLRRLTree _ (by decide +kernel)
def crest225RLLLRRRLLLLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0xdb0d,0,0x11c9,0x756,0,0x61f6,0x399e⟩,Move.read,
  (Bits.readTree 7 0x13b6f05d5413b6f000000af60000005a722a97a000002a97a000000010e0249f0b44e000000fd8c30d400000030d4015e5a1dc8000000ebcd1495800000149580a5390b0a4000004688c56328000005632836a243780000001224311c040000011c040b0fa0f6e4000004977834a4c0000034a4c1d6d80022800dbb94050000f425407d80124f962e600000093d2857a380000057a382f2984a490000012965094fa00000094fa04c840008b002dc659eca000002555c0f614000000f614071361561c000004b0581a888000001a8880aed00022c009eb14050800aae56db58000009abf8227f000000227f000000004580124fad7260000013b06030a200000030a2000000b8c800000279780404e000000404e000000011600249eb6ff000000501b4044340000004434000002e5b800000a0ce003f900000003f90000005e2800000144cc0091600000003fc000000008b00030d5014200061a501f9000c355036700186a506fa0030d4509d10061a850a8500c3505)⟩
def crest225RLLLRRRLLLLList : ℕ → Entry := fun _ => crest225RLLLRRRLLLLPage0
def crest225RLLLRRRLLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRRLLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLLRRRLLLLList crest225RLLLRRRLLLLTree _ (by decide +kernel)
def crest225RLLLRRRLLLRLPage0 : Entry := .page
  ⟨⟨1,0,0xbfbf,0x2cb1,0,0x1607,0x13c8,0x73dd,0x29fe⟩,Move.read,
  (Bits.readTree 11 0x15aa0186a015aa00000008af0000006879165cd186a0165cd00000000880124f8580d042d70c1051812800000181280866a08b70a2b8071bc09dd48000009dd48254a8597861a803f53055748000005574821bc42cd230d402288e1977600000197760789a00112007a12a027c00927cbe83186a0113720b0e5000000b0e502c48082b861a8044fc02898c000002898c089dc2170186a0114be094b000000094b0018bc0008a002c3f50140002dc658ab861a804542823980000002398005158230b186a0115a4087ac00000087ac00f510008a0029f558e3461a804596c215bc00000215bc038b82407186a0115cb081f100000081f100b290008a0028d05906061a80459c01faa8000001faa8022cc2486186a01162407b770000007b77005fc0008a00280d5014000286f502ac002932592fc61a8045a5c1e7d4000001e7d4013c824ed186a0116830782f000000782f003640008a00277b5946061a8045a081db5c000001db5c00964251b186a0116f10754b000000754b001290008a0027195014000274a594b861a8045d2c1d2a0000001d2a000440256f186a0117170736c000000736c0000f0008a0026b75962061a8045d941cb64000001cb640000025b5186a01177d072680000007268000060008a00265550140002686502ac0026e85973461a8045f301c770000001c7700000025e8186a011817071570000007157000000008a0025f45983061a80461301c378000001c378000282629186a01188d070520000007052000000008a002592501400025c3597e861a80466941c038000001c038000002664186a01191b06f4c0000006f4c000000008a002531599d061a804660c1bb08000001bb080000026cf186a01192f06e620000006e62000000008a0024cf50140002500502ac0025625058400262550b340027ac50f78002ab959a8c61a80468941b518000001b5180000026eb186a011a9906c410000006c41000000008a00243d59ce461a8046bfc1acfc000001acfc00000276d186a011bab06a2f0000006a2f000000008a002379501400023db59f3061a8046f981a4d4000001a4d40000027cf186a011d12068090000006809000000008a0022b65a15061a804740419c680000019c680000028b5186a011d4f0661d000000661d000000008a0021f250140002254502ac0023185a27461a8047a78190200000019020000002904186a01201a061d500000061d5000000008a0020cd5a73061a804830817f380000017f38000002aa1186a01215a05dcb0000005dcb000000008a001f475014000200a502ac0021915a9a461a80490681660c000001660c000002bd8186a0126220553e000000553e000000008a001cfd5b5ac61a804a09c143b800000143b8000002dc0186a012cd904c390000004c39000000008a0019f050140001b77502ac001e8450b3400249f5b65861a804c830110e400000110e4000002d97186a013cca03ae50000003ae5000000008a00155c5b5f061a80501cc0c7d0000000c7d0000002db3186a0142ca02c3f0000002c3f000000b6d061a8050de009dfc0000009dfc00000002280036ed40500003d09407d800493d6db3186a014411022b500000022b5000000b6c461a805126c0778c000000778c0000000228002ab96dad186a014516019080000001908000000b69c61a8051628050a000000050a00000000228001e814050000249d6d95186a01461b00f450000000f45000000b6f061a8051b140324c000000324c000002db4186a0146f600a1c0000000a1c000000008a0003d0501400004935b6a861a8051cb401e780000001e78000002d9b186a0147780051e000000051e000000008a0002495b60461a805202c00a940000000a78000002e43186a01497c002930000000149000000008a0000c350140000186502ac00030d504ce00061a507a6000c3550b3400186a528590030d452a780061a852b2c00c3505)⟩
def crest225RLLLRRRLLLRLList : ℕ → Entry := fun _ => crest225RLLLRRRLLLRLPage0
def crest225RLLLRRRLLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x2ff3),(0x4bce,0x5004)] :=
  cover _ crest225RLLLRRRLLLRLList crest225RLLLRRRLLLRLTree _ (by decide +kernel)
def crest225RLLLRRRLLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xd640,0x3039,0,0x2150,0x292f,0x69c4,0x2fec⟩,Move.read,
  (Bits.readTree 10 0x2e20230d402e202000001a60000000b1302fe34000002fe3400000001100249f0bb3011f1016ab230d400000030d400c4da1ac4153410dcbb1660f000001660f05dc00f218c3500808a0b678800000b6788505e045ae30d4021df62545c000002545c0f8fa12e48c350088d586d8e0000006d8e01fe780045001b77280a0001e84a80fa80249f2d79c30d402234c19ae20000019ae2070ae16910c350088a785dce0000005dce015cb800450017a6adb6e30d4022680156ca00000156ca0408e17a50c350089ca851e100000051e100d6185f8e30d402284e1378800000137880294c001140056f8a028000587ea03ec005b8cb84a8c35008a3b04c488000004c4880937061f030d40228e812926000001292601e5a001140054aeb8970c35008a748486f000000486f00625062dc30d4022a9e11b120000011b120138800114005326a02800053eab8d10c35008ae2044de80000044de803560642430d4022b7610c4a0000010c4a0073a001140051a0b9288c35008b14041578000004157800650658830d4022c8c102020000010202000060011400501aa02800050dea0558005264b9818c35008b7283fea0000003fea000008669c30d4022ee00fd58000000fd580000000114004e94b9a60c35008c4503e360000003e3600000000450013742e83630d402325c0f492000000f492000001a5d0c35008d2483bf30000003bf300000000450012b1280a0001312a81b10013d62848900155caeab230d40236d80eb48000000eb48000001b100c35008e2a039a400000039a400000000450011edaedd230d4023a160de12000000de120000000114004630bc3c0c35008f8e8352a000000352a00000074b630d40241ac0cb46000000cb460000000114004014a0280004322bdab8c3500920202e810000002e8100000076f030d4025d280a694000000a69400000001140036eea0280003d08a099c00493ebdba0c35009cb2024ba00000024ba00000076ba30d4027c3007fda0000007fda0000000114002ab8bd9d0c3500a00d81b250000001b25000000764630d40283880583c000000583c0000000114001e84a028000249ebd820c3500a19b810d700000010d700000075ba30d402895602ddc0000002ddc000000011400124ebda28c3500a2c5808568000000856800000765c30d4028c380168000000016800000000114000926bd7a0c3500a395802e000000002e0000000768230d4028e7e005c600000005b2000001ec9186a01491f0036900000001b300000000890000c35013f000186501f500030d5036100061a504cd000c35507a500186a5196b0030d451c410061a851cf500c3505)⟩
def crest225RLLLRRRLLLRRLList : ℕ → Entry := fun _ => crest225RLLLRRRLLLRRLPage0
def crest225RLLLRRRLLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRRLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLLRRRLLLRRLList crest225RLLLRRRLLLRRLTree _ (by decide +kernel)
def crest225RLLLRRRLLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xc152,0x2fcd,0,0x1f19,0x1ae7,0x6ba8,0x335f⟩,Move.read,
  (Bits.readTree 10 0xb0058c3500b0058000005c80000003a0d0b2178c3500b217800000004400927c2e1b037c6859ba8c0a4000000c09c842d305c5851d4c3698052c0c0000052c0c1be40359830d401fe5a2b922000002b92211dba1db4186a010ddf119da00000119da082130827461a80440e835a6c0000035a6c11fc40022800dbb9404fc00f425407d00124f964f2186a01112a0b6a7000000b6a7032ea09e7c61a804453829ff00000029ff00a33c282f186a0112e309923000000992301de00008a002c3f50140002dc65a75061a8044a40244a800000244a805d6c2a59186a01130408b220000008b22012ef0008a0029f55ac4061a8044d88222b000000222b0045bc2b41186a0113c30852e000000852e00e930008a0028d05ad8061a804510420510000002051002cd02ba1186a01149507ecf0000007ecf009820008a00280d5014000286f502ac0029325b03c61a80451b41ed38000001ed38019882c30186a0114f8077c000000077c0003480008a00274a5b1a061a80455801d39c000001d39c003f82cc0186a0115a0073230000007323000000008a002686501400026e85b40c61a80458681c854000001c854000002d5f186a011667071120000007112000000008a0025c35b59461a8045d281bc18000001bc180000000228009589407d800989541338009eb14244800aae56e03186a01182206ce70000006ce7000000ba5c61a804646c1ab7c000001ab7c0000000228008f6d6f35186a011a0b068a400000068a4000000bf8c61a8046bac19a340000019a34000000022800895140500008c617025186a011c6c062800000006280000000c73861a804775c178d400000178d4000000022800802940500008645714f186a0122e10562d000000562d000000d3f461a8049834133f000000133f00000000228006ddd40500007a114161000927d7790186a012c06043d800000043d8000000ddfc61a804d8c00eb74000000eb74000000022800557176ad186a013be802ae00000002ae0000000008a00124f5dcdc61a804fa6c07b880000007b88000003711186a01400e0150b000000150b000000008a0009275dab861a80508e002bec0000002bec00000381b186a01486c00ab90000000554000000008a00030d5014000061a502ac000c35504ce00186a515de0030d4518b30061a85196700c3505)⟩
def crest225RLLLRRRLLLRRRList : ℕ → Entry := fun _ => crest225RLLLRRRLLLRRRPage0
def crest225RLLLRRRLLLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRRLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLLRRRLLLRRRList crest225RLLLRRRLLLRRRTree _ (by decide +kernel)
theorem crest225RLLLRRRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4bce,0x5004)] 1 0x43eea = ![(0xd48,0xde2),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLLLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4bce,0x5004)] 1 0x43eea = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLLLRRR
theorem crest225RLLLRRRLLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x2ff3),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLLLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLLLRR
theorem crest225RLLLRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xd48 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xd48 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLLLR
def crest225RLLLRRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0xe4ff,0x2a32,0,0x2c95,0x2d1f,0x6503,0x34a0⟩,Move.read,
  (Bits.readTree 7 0x5e15c61a805e15c00000221e000000ab9030d400000030d4000000001120249f0b14f07f980ba29186a000000186a007e35085c45453c372985809000000580901783c2544183bb102df15b3e0000015b3e0857e0a13c61a8044f2c37d240000037d2411de00022800f425405000124f97532186a0112990c201000000c2010362b0ddc861a804558429d380000029d38092e00022800b7197939186a01192007dc00000007dc0000000008a002ab95ff0c61a8047e5c1aeb8000001aeb80000022998c350095b602c5d8000002c5d8000000045800f42280a080124fac4e1186a013c32045580000004558000000891630d4028132060ce00000060ce000000011600249eb0f9461a80515b806848000000684800000224e0c3500a3690062c000000062c000000465e186a014ca300bce00000005de000000008b00030d5014200061a501f9000c355036700186a506f60030d4509180061a8509cd00c3505)⟩
def crest225RLLLRRRLLRList : ℕ → Entry := fun _ => crest225RLLLRRRLLRPage0
def crest225RLLLRRRLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x5004,0x543a)] :=
  cover _ crest225RLLLRRRLLRList crest225RLLLRRRLLRTree _ (by decide +kernel)
theorem crest225RLLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLLR
def crest225RLLLRRRLRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xc1f9,0x1b91,0,0xe30,0x1a22,0x6a88,0x3a55⟩,Move.read,
  (Bits.readTree 8 0x280240cd5428024000001038000000848029394000002939400000001100249f0b22c0aff0152182b348000002b3480df201482186a00d0eb125e200000125e204e200c8b0c3500818c0a2d8800000a2d884e7e871d861a80465e838220000003822019b380022400f425404f80124f965de186a011b780bfc5000000bfc50458e09e7461a80477242846800000284680be9c0022800b7196a4b186a011f37090a000000090a0022020ad5461a804835820c180000020c1805bac0022800a4c96cf5186a01209d07799000000779900d840ba8061a80484801bb0c000001bb0c01c540022800989540500009eb140ab000aae57097186a01210f0669b000000669b000700c88061a8048ea01886400000188640000000228008c6172b7186a01299d05aaa0000005aaa000000008a0021915ce8861a804da5814a0c0000014a0c000003c2b186a013036049150000004915000000008a001b7750140001e845036200249f582c430d4026bb6073520000007352000001105061a804f41809ef00000009ef0000000022c00493d624f0c35009fda80e488000000e488000004480186a0141610136c000000136c000000008b000927589ac30d40284c801c540000001c54000001131061a8050c78026300000002630000000022c00124d624a8c3500a21b8026f800000026f8000004550186a014675004850000000237000000008b0001865014200030d502b000061a5041e000c355058c00186a50d5e0030d450f7d0061a85103100c3505)⟩
def crest225RLLLRRRLRList : ℕ → Entry := fun _ => crest225RLLLRRRLRPage0
def crest225RLLLRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] :=
  cover _ crest225RLLLRRRLRList crest225RLLLRRRLRTree _ (by decide +kernel)
theorem crest225RLLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRLR
def crest225RLLLRRRRLLLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0xc651,468,482,0x945,0,0x5953,0x4258⟩,Move.read,
  (Bits.readTree 9 0xe000001eea6000001e7ca000001948000000723451f480000051f48000000021c0493e1681c000001dc706136061a80613602adb8342830d401d0d428ab80000028ab813a72128d0c35008ac88a4ea000000a4ea06dda85df830d4023f3c1f304000001f3040fa441a818c3500913d0724e800000724e83a3506efa30d40246aa174e200000174e20acc0001140067c2a0280006ddca03ec007a12a055800927cbd968c350091f38568580000056858270b879ba30d40249f213d040000013d04087d000114005e9abf7e0c350092c004c380000004c380200704009186a01259c0939a000000939a03d0f0008b002d02581f030d4024c52116b400000116b406cd01080061a8049a442136800000213680c5a00022c00adf14050800b0fd40abc00b719618c8c350093a68400800000040080172f84438186a0127ac079cb00000079cb0295b0008b0029f558a3230d40251fc0dbe2000000dbe203f3800116005264b1ea461a804a76c19488000001948806234252b8c3500956282ca58000002ca58062100045801312a80a10013d6281b380155caccca186a01301b04acb0000004acb000000b0d030d40270ae0783600000078360000000116003d08a028400493eb60e061a804f07c0ba94000000ba94000002c0e0c35009ff000fff0000000fff0000000045800927ad8c4186a0141cd016960000001696000000b15c30d40286e801ea00000001ea0000000011600124eb614c61a80516e80200c000000200c000002c5e8c3500a3410022a000000020880000059ae186a01481c0040f00000001d3000000008b0001865014200030d501f900061a50367000c35504d500186a50e1d0030d4511aa0061a85125e00c3505)⟩
def crest225RLLLRRRRLLLList : ℕ → Entry := fun _ => crest225RLLLRRRRLLLPage0
def crest225RLLLRRRRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x5004)] :=
  cover _ crest225RLLLRRRRLLLList crest225RLLLRRRRLLLTree _ (by decide +kernel)
def crest225RLLLRRRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0xb0f6,0x27e4,0,0x248f,1,0x64e9,0x37ff⟩,Move.read,
  (Bits.readTree 9 0x14590000008614000000834a0000007eb0000001bee0a99a800000a99a800000004400927c2f3082d8585b8c0b7de000000b7d803c618427230d40173b62c0fc000002c0fc10b521f61186a0102061567c000001567c0c4a7092d061a80432d040028000004002820480295e186a010dea0d5b4000000d5b40500f0ab9061a8043e582d388000002d3880e9f80022800cf854050000dbb9407d800f42540aac0124f96dbd186a010fc60a70c000000a70c031810ba9461a80443a0264dc00000264dc09fe40022800bd35705c186a0110c80930f000000930f023c90c3a461a804454423310000002331007d3c0022800b409718c186a0111e508908000000890801d4d0c8dc61a80448bc20a000000020a0005fec0022800adf14050000b0fd40ab000b71972c8186a0112d107c460000007c46012eb0cd2861a8044ecc1daf4000001daf403a600022800a7d57415186a0113d106ff00000006ff0008610d33061a80451141a880000001a88000d0c0022800a1bd4050000a4c97523186a0115a5064780000006478000000da5061a8045dcc183cc00000183cc000000022800989540500009eb14106000aae5770d186a011b4105aa30000005aa3000000e7d861a8047f3c14cd40000014cd400000002280086457984186a012adf046830000004683000000008a001e84501f600249f5e51c61a804ec080dbbc000000dbbc0000039b3186a013eea02c450000002c45000000e6b461a80501c808f380000008f380000000228003d094050000493d799f186a0141d601b390000001b39000000e60061a8050d1404a1c0000004a1c000000022800249d792b186a014567009aa00000009aa000000e65461a8051700012900000001290000003aaa186a014873004a7000000024d000000008a0001865014000030d501f600061a50362000c355058400186a5102e0030d4513bb0061a85146f00c3505)⟩
def crest225RLLLRRRRLLRPage1 : Entry := .page
  ⟨⟨1,0,0xcb8a,0x2aab,0,0x38f6,0x18b7,0x5a6b,0x4181⟩,Move.read,
  (Bits.readTree 7 0x2c6f8207aa2c6f8000001737000000499a179fa00000179fa00000000890124f85c4703cce842c30b966000000b966014ab044941cf2615bfe2f890000002f8900d980001140124f8b39d0a6b58795a0baa5800000baa5841bc8612830d402075c2cbbe000002cbbe1b24a1cfa8c35008667891a800000091a804e878410c186a010dee0f050000000f05005bcb087a030d4021e8819342000001934207f40001160067c2a0284006ddca03f0007a12a055c00927cb1b3461a80445002acc4000002acc40a7dc250c8c350089b604790800000479080ae6000458016e32ce5e186a0114f2078180000007818004870a1e830d40236260da2e000000da2e0000000116004f58a0284005572b424061a804992017d280000017d280000028268c35009dad0278280000027828000000045800f42280a100124fad020186a01410403d240000003d240000009f8c30d4028952055820000005582000000011600249eb3ca061a805238005be80000005be80000027f58c3500a4ee00569000000056900000051b2186a014f9000aba0000000550000000008b00030d5014200061a501f9000c355036700186a507b10030d450b410061a850cac00c3505)⟩
def crest225RLLLRRRRLLRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLRRRRLLRPage1)
    [crest225RLLLRRRRLLRPage0]
def crest225RLLLRRRRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010031513)
def crest225RLLLRRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x5004)] :=
  cover _ crest225RLLLRRRRLLRList crest225RLLLRRRRLLRTree _ (by decide +kernel)
theorem crest225RLLLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x5004)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x5004)] 0 0xd48 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x5004)] 0 0xd48 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRRLLR
def crest225RLLLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0xcf12,0x258c,195,0x349d,0x15cf,0x59bc,0x3fb8⟩,Move.read,
  (Bits.readTree 6 0x5919861a80591980000027f8000000b1722e9e230d402e9e200000001120249f0b48306e890b4e4185c800000185c507ab309e9c61a80344ac5839c000005839c1b1142677186a010a861416f000001416f0a1120bf4c61a80432c04c5cc000004c5cc307503381186a01115b0c9b3000000c9b3042100008a0036ee50140003d09501f600493e5dddc61a80458ac23ecc0000023ecc057543f45186a0116f60711e000000711e000000008a002ab95822e30d4024a8a0acbc000000acbc000000011600493eb226461a804ff480c538000000c5380000024be0c3500a1cd00b888000000b888000004bb4186a014f3e014630000000a3b000000008b00061a50142000c35501f900186a5041c0030d4506f40061a8507a900c3505)⟩
def crest225RLLLRRRRLRList : ℕ → Entry := fun _ => crest225RLLLRRRRLRPage0
def crest225RLLLRRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x5004,0x543a)] :=
  cover _ crest225RLLLRRRRLRList crest225RLLLRRRRLRTree _ (by decide +kernel)
theorem crest225RLLLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x543a)] 3 0x5004 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRRLR
def crest225RLLLRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xa927,0x28a0,0,0x2bef,491,0x6288,0x41a2⟩,Move.read,
  (Bits.readTree 8 0x133a307a5a133a300000096e80000023a20a247800000a247800000004480927c2ca041f9cc2ca8c5702c000005702c1c84c25fa176540c204147950000014795079cd094a061a803f9144939000000493902696c2a36186a010a361160700000116070d10b0bbb861a80435b430340000003034014dec0022800dbb94050000f425407d80124f97530186a010ea90aa50000000aa5003eec0e3c061a8043ae4271c800000271c80cf703a5b186a010f6808dbc0000008dbc026c70008a002c3f50140002dc65f02c61a8043ee41fcd4000001fcd4064283d8c186a0110cb072b000000072b000d620008a0029325fc2c61a80449281a3dc000001a3dc013d0203a0c35008a29030e280000030e28003f00045801312a80a08013d62815680155cac05c186a01192805a410000005a4100000080fc30d40245dc0a442000000a4420000000116004322b006061a804b4b41159c000001159c000000022c007a11407e400927d7fdd186a014031036180000003618000000809e30d4028780056ec00000056ec000001012061a80513a008ca40000008ca4000000022c003d094050800493d601c8c3500a2f600d5f0000000d5f0000004019186a014701012360000001236000000008b0009275ff0461a80523680261000000026100000020178c3500a4818024800000002480000004140186a014bd900499000000024c000000008b0001865014200030d501f800061a50366000c355058a00186a50caa0030d450f820061a85103700c3505)⟩
def crest225RLLLRRRRRPage1 : Entry := .page
  ⟨⟨1,0,0xddbc,0x37a2,0,0x3c35,0x48ff,0x5a2e,0x4861⟩,Move.read,
  (Bits.readTree 6 0x18f800000c33e800000c33e8000006dc06572067ab176d800000176d800000000870124f85b56055c905d008c350000000c35004af3844222bdfc1c63829e620000029e6208ca0127e0c35008525084950000008495032bc8004500249f2ef4630d402256c17398000001739804c961e0d8c35008bea8450d800000450d801328004500155cac1fb186a011dba073e800000073e800000093cc30d40247820bc10000000bc100000000116003d08a028400493eb34f061a804c23c0e2ac000000e2ac000002afe0c35009f6000d6a0000000d6a00000058b9186a014c1f018200000000c0b000000008b00061a50142000c35501f900186a504d30030d45063f0061a8506f400c3505)⟩
def crest225RLLLRRRRRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLLRRRRRPage1)
    [crest225RLLLRRRRRPage0]
def crest225RLLLRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010050044)
def crest225RLLLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4bce,0x543a)] :=
  cover _ crest225RLLLRRRRRList crest225RLLLRRRRRTree _ (by decide +kernel)
theorem crest225RLLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x4bce,0x543a)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x4bce,0x543a)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRRR
theorem crest225RLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRRR
theorem crest225RLLLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRRR
theorem crest225RLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLRR
theorem crest225RLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLLR
def crest225RLLRLLLLLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x4d8e,0xe34d,0x15e70,638,0,0x7615,0x297c⟩,Move.read,
  (Bits.readTree 7 0x2169000000c350000000c350000000718c01fe3186a000000186a000000094ac04399186a000000186a00000000078013d625011b0155cc5ae0b05575186a000000186a0000000b54105351186a000000186a000000000780118c35da4f08b5d186a000000186a00000000078010c8e5822985d098c350000000c350000000003c807a122813280927c2cb8a43851061a800000061a80138802acf617c7630d400000030d400ebe4000f20124f8b2186045035cd051af80000051af80ea102ca061a80430005d100000005d1002af843e9461a80487b03841000000384100bc54246830d40250ec17b960000017b960347a1314186a0126c40a369000000a36900a6c000890033e15013e0036ee501f2003d09502a600493e5a1b8c350093530468c800000468c8000005f6461a804aab41eaf0000001eaf0000000022400aae578c030d40259380cf5a000000cf5a0000010060c350097fc028ee80000028ee8000000045000f422809f80124fad6bc30d4026010063f000000063f00000019678c35009c7680c108000000c10800000698861a805190c033a400000033a40000020b5186a014b44008a300000004af000000008a00030d5013f00061a501f5000c35502ab00186a505800030d4509050061a850a4f00c3505)⟩
def crest225RLLRLLLLLLPage1 : Entry := .page
  ⟨⟨1,0x1f40,0x9c14,0x9b63,0xd382,406,0x1587,0x7cc9,0x1f68⟩,Move.read,
  (Bits.readTree 9 0x2dfc40d90c61a800000061a8000000221160c65030d400000030d4000000000f20249f0b3c89a2084f178be8e800000be8e8000005e614c640c9f4186a000000186a0045ab0008700927c5c871842e0cf4c174fd00000174fd05b5d0a378c3500847f0c350000000c35005a790682061a80476c83ead0000003ead010bb43bca30d40242621ca7e000001ca7e075d01f8c186a0121710c3d2000000c3d2021d5081b061a8048c542cf0c000002cf0c05e4c0022800c969404fc00cf85407d000dbb940aa400f42540d780124f9616a186a01243f0a6e8000000a6e800f9e0899c61a8049690254480000025448000000022800bd3563af186a012778090790000009079000000943061a804a0e022f840000022f84000000022800b0fd4050000b719662918690128f90886e000000886e000000a66461a804a5d01ebbc000001ebbc0000000228009eb14050000aae56b0b1869f12bbd06c940000006c94000000d19c61a804ab70158e000000158e00000000228007a114050000927d744c186a012ff5042560000004256000000cf8c61a804d4dc0ba48000000ba48000000022800493d742f186a01390e022480000002248000000d03861a804ec7805d480000005d48000000022800249d7454186a013cac011240000001124000000d10061a804f61802e3c0000002e3c000000022800124d740d186a013ee0005e700000005e7000000d13461a804fd4c00c6c0000000c040000034da186a0140bc002810000000143000000008a0000c350140000186501f600030d5036200061a504ce000c355063a00186a50bea0030d4510280061a85118d00c3505)⟩
def crest225RLLRLLLLLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLLLLLPage1)
    [crest225RLLRLLLLLLPage0]
def crest225RLLRLLLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
def crest225RLLRLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLLLLLList crest225RLLRLLLLLLTree _ (by decide +kernel)
def crest225RLLRLLLLLRLLPage0 : Entry := .page
  ⟨⟨1,0,0xdcfd,0x5042,0x417c,0xb26,0x256a,0x7862,0x1a12⟩,Move.read,
  (Bits.readTree 9 0x5cd01714461a800000061a80000003ac2044130c350000000c350000000003b80927c2d590e765090fb17b710000017b71000000f3c224dc18f5830ad00000030ace071280010e0124f8bb342d4361c88630c0a0000030c0a08d2c11ef186a00ffa0186a000000186a0099710a3f8c3500892c08531800000853181f8e05cb861a80454543abc4000003abc40bd5c325830d4022b4c1d0f4000001d0f4064fc1932186a01170a0c780000000c780019d30008900325a5013e0033e1501f30036ee502a8003d095035d00493e5cbb8c35008c87059808000005980805a5869b861a804649c2af3c000002af3c01a64358630d40233221487000000148700023c00112005d12a027c005e9abb17186a011a790a0af000000a0af000000db28c35008de104f158000004f1580000800448016812ef6861a804711026eac0000026eac00000388630d4023a081324e000001324e00000001120056f8a027c00587ea0550005b8cbcaa186a011def0969c000000969c000000e928c35008f4304a0a8000004a0a80000000448014faaf62461a8047e74246180000024618000003bd430d402419611dea0000011dea00000001120050dea027c005264be76186a01214908c680000008c68000000f7d0c35009103844ec00000044ec00000000448013742fd0061a8048de0214e800000214e80000000224009895407cc009eb14131c00aae56058186a0124f30800f000000800f000000859461a8049be81eb2c000001eb2c0000000228008c616245186a012948071a500000071a5000000008a0021915942861a804b22c19ba40000019ba4000002611186a01346b05c430000005c43000000008a001b7750140001e845036200249f5983861a804d9c4145c400000145c4000002608186a01381a046790000004679000000008a00155c597a061a804e7a00ef24000000ef240000025b0186a013ba6031120000003112000000008a000f425014000124f595a861a804f46c097ac00000097ac00000253b186a013e6e019e300000019e3000000008a0009275965861a804fd6404ba00000004ba0000002580186a013fd100cc20000000cc2000000008a0004935952061a805035001abc0000001a64000002145186a0143ce006920000000351000000008a0001865014000030d502ac00061a50418000c35506f000186a514640030d4518a10061a851a0700c3505)⟩
def crest225RLLRLLLLLRLLList : ℕ → Entry := fun _ => crest225RLLRLLLLLRLLPage0
def crest225RLLRLLLLLRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLLRLLList crest225RLLRLLLLLRLLTree _ (by decide +kernel)
def crest225RLLRLLLLLRLRLPage0 : Entry := .page
  ⟨⟨1,0,0xc6d3,0x7b36,0x9acd,0x1508,0x1791,0x7889,0x1b0b⟩,Move.read,
  (Bits.readTree 7 0x1a6f40656630d400000030d40000001284421781740061a800000061a80000000021c0493e1687448bb82775061a800000061a800699034f4511b83296461a800000061a800fc6c002200249f16c882f9ec1c7fc303820000030382098a81bf5186a010fb0143cf00000143cf056b708de461a78445a045fb80000045fb80faec248c186a01146d0ed18000000ed18026ec0008a0039fb5979461a8045c8831f980000031f9804350279b186a011ab40b2ce000000b2ce0068a0008a0033e1501400036ee502ac003d095036100493e5a7f461a80470d428e800000028e80000002c78186a011f510998b000000998b000000008a002dc65b7b061a804a0a8223800000022380000000022800aae56ddd186a012ee30748d000000748d000000b72861a804cbd817d8c0000017d8c0000000228007a114050000927d6daa186a01359e049800000004980000000b5a461a804dd840cba0000000cba0000000022800493d6c92186a013a5501bda0000001bda000000b40c61a804ebd8035ec00000035ec000002e4a186a0140b800bbc0000000620000000008a00030d5014000061a501f6000c355036200186a506f00030d450b320061a850c9a00c3505)⟩
def crest225RLLRLLLLLRLRLList : ℕ → Entry := fun _ => crest225RLLRLLLLLRLRLPage0
def crest225RLLRLLLLLRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3cda2),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLLRLRLList crest225RLLRLLLLLRLRLTree _ (by decide +kernel)
def crest225RLLRLLLLLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xc97b,0x71f3,0x7ade,0x11f7,0x2662,0x7879,0x1d88⟩,Move.read,
  (Bits.readTree 10 0xb05103c12186a000000186a0000000df9e070d8186a000000186a000000000780124f8586f104410a7ec186a000000186a0000000ac51349c0cec218645000001864503d5e0008800927c59b08bd2d06de68c350000000c350025b385fc461a8040cb861a800000061a802aa34389430d34225de210760000021076074d41fc3186a0114690e166000000e166023c30892461a804565c38f3c0000038f3c0a260227a1869e1152d0d044000000d044019730008a00331d58b1861a80456e8318200000031820049e423fe186a0115460d378000000d3780204508eb061a8045cdc326280000032628062000022800c4d54050000c65d407d800c96940d8800cf854105c00dbb94133000f425416040124f963661869f1173f0b4a8000000b4a8006d908f2461a8045f242b168000002b168004440022800c041644a186a0118660a8c9000000a8c9000000931061a8046584299200000029920000000022800ba254050000bd356552186a0119fb0a3c9000000a3c9000000972061a8046cd4284a800000284a8000000022800b409665a186a011be609ea60000009ea60000009be061a8047214270280000027028000000022800adf14050000b0fd40ab000b7196789186a011d6d099730000009973000000a09861a80478ec25b800000025b80000000022800a7d56886186a011fa2091f500000091f5000000008a0029325a73461a804857c232f000000232f0000002b40186a0122d20877b000000877b000000008a002625501400027ac50362002ab95b0ac61a80497581f758000001f758000002cde186a0132d00736e000000736e000000008a0021915b37861a804d7ec1a304000001a304000002cdd186a01380d05de80000005de8000000008a001b7750140001e84502ac00249f5b36861a804e6c014b940000014b94000002cd5186a013aee047ba00000047ba000000008a00155c5b33461a804ef440f198000000f198000002cb6186a013c9f0310f000000310f000000008a000f425014000124f5b21061a804f60c096a400000096a4000002c43186a013e53019d700000019d7000000008a0009275b26061a804fc7804ba40000004ba4000002c78186a013f6c00ccc0000000ccc000000008a0004935b0c861a80500fc01a400000001a40000002cf2186a014332005f60000000316000000008a0001865014000030d502ac00061a50418000c35506f000186a513060030d4519680061a851ad000c3505)⟩
def crest225RLLRLLLLLRLRRList : ℕ → Entry := fun _ => crest225RLLRLLLLLRLRRPage0
def crest225RLLRLLLLLRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLLRLRRList crest225RLLRLLLLLRLRRTree _ (by decide +kernel)
theorem crest225RLLRLLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x3cda2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xde2,0xe7b),(0x3b150,0x3cda2),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLRLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLRLRR
theorem crest225RLLRLLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLRLR
def crest225RLLRLLLLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xe92a,0x5aa1,0x45b8,0xc06,0x3371,0x7811,0x1b84⟩,Move.read,
  (Bits.readTree 8 0x9a070397c186a000000186a000000098a1c06e0b6c630d400000030d40000000010e0249f0b6ec38a842b80861a800000061a80000003ef08f6b864c38c325800000c3258134a0004380493e2f430b6c506c788c350000000c3500217c04aec61a803e59861a800000061a80200c8287830d4022484256b400000256b40ac3016d8186a0114c910274000001027403fc40ba20c35008bfb86a0d0000006a0d010b8000448019f0a809f001b77280f9801e84a815400249f2e3b061a80462f0309140000030914056e032fe30d4023378164ce00000164ce0154a00112005e9ab9e8186a011bd80a465000000a465000000d5f8c35008e7c04f9a0000004f9a000000004480161fa809f0016e32ec4061a804805825b4c0000025b4c00000397430d40246661185200000118520000000112004f58a027c005572bf01186a0124dc081440000008144000000872061a804985c1d8c8000001d8c8000000022800864564f2186a01269c0636f000000636f000000008a001e84501f500249f5a3c861a804a6c4132740000013274000002860186a012e6e036290000003629000000008a00124f5a3a461a804c52c09d180000009d180000028c0186a0132d601abb0000001abb000000008a0009275a18861a804d4bc039c000000038a0000002a11186a013a8300d02000000067c000000008a00030d5014000061a502ac000c355041800186a50a770030d450dff0061a850f6500c3505)⟩
def crest225RLLRLLLLLRRLList : ℕ → Entry := fun _ => crest225RLLRLLLLLRRLPage0
def crest225RLLRLLLLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLLRRLList crest225RLLRLLLLLRRLTree _ (by decide +kernel)
def crest225RLLRLLLLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xcaed,0x73df,0x76b0,0x1259,0x287c,0x7726,0x1e5b⟩,Move.read,
  (Bits.readTree 10 0x63fc8182d8c350000000c3500000004761f2680bcdc30d400000030d40000000010c0249f0b12e21bb813d1c30d400000030d400000015fe2710c1867c30d400000030d40089dc001100124f8b2fa17bb40d84617e270000017e27044a20b9c0c350081128c350000000c3500518306d4861a8044a2c41e080000041e080dc3c3d6230d40229041c376000001c376042a010330c34b08b3e86780800000678080ad50434230d4022c0c18d960000018d96020e411310c34f88afe064a100000064a100aa9800450018cba80a000192d280fb0019f0a8155801b77281b0001e84a820a80249f2c6f430d4022a921a13e000001a13e03b0411e38c35008ab6867aa00000067aa00ed4000450018392c56030d4022fd815c180000015c180000000114006020b1970c35008c55855bd00000055bd000000476830d40232ae151d600000151d60000000114005d12a0280005e9ab2138c35008d34853328000005332800000496e30d40236121479e000001479e0000000114005a04b27d0c35008e5504f658000004f65800000004500161fa80fb0016e32cc2030d4023cd01331e000001331e0000013a30c35008ff784a270000004a2700000000450014992d04030d40244ee1155600000115560000000114004f58a03ec005572b5728c350092e183fef8000003fef8000005c2830d402527a0e9d6000000e9d60000000114004322b6d00c35009a760312e800000312e8000000045000f42280fb00124fadaf630d402722e097b000000097b00000016fe0c35009e5881e9f0000001e9f0000005b8e30d4027c900645a000000645a0000000114001e84a028000249eb6be8c35009fdd0136500000013650000005a4e30d4028254035900000003590000000011400124eb6568c3500a1ae0070480000007048000005a1230d40287f000dfe0000000dd4000001eee186a01473b00416000000022900000000890001865013f00030d501f500061a50361000c355058300186a50f770030d45146d0061a8515d500c3505)⟩
def crest225RLLRLLLLLRRRList : ℕ → Entry := fun _ => crest225RLLRLLLLLRRRPage0
def crest225RLLRLLLLLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLLRRRList crest225RLLRLLLLLRRRTree _ (by decide +kernel)
theorem crest225RLLRLLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLRRR
theorem crest225RLLRLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLRR
theorem crest225RLLRLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLLR
def crest225RLLRLLLLRLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x4db3,0xe5e5,0x13c5f,620,0x11fd,0x8e9a,0x23e2⟩,Move.read,
  (Bits.readTree 7 0x209540444461a800000061a8000000301f812664618c8003d4618c8000003a6d41d87461a200000061a2000018001e003d091404700493e162d381430030bf20000030bf2038b0151760d3df178670068c1786703f330007900927c5d5c5d95c390c04dcf4000004dcf40ac903820c350074910c350000000c350055e604a90c350088c7094a600000094a603fbb050f0c350088f286264000000626400f3d80044001b772809e001e84a80f780249f2daa0c3500888f04a810000004a810012186b08c35008d250409a800000409a800000004400155cac01461a80482701b744000001b74400000273e30d40248ae0b3b2000000b3b20000000112003d08a027c00493eb8f8186a012782046140000004614000000869461a804a2bc0c134000000c134000000022800493d658f186a012fcf019e200000019e2000000975861a804d470032e800000032e80000026a1186a0140ed008590000000485000000008a00030d5014000061a501f6000c355036100186a506330030d4509000061a850a4a00c3505)⟩
def crest225RLLRLLLLRLPage1 : Entry := .page
  ⟨⟨1,0,0x52ce,0xdc2c,0x110b4,0xda9,0xe66,0x877f,0x263c⟩,Move.read,
  (Bits.readTree 7 0x1bb020000030d400000030d40000001ff3a0f32e30d400000030d4000000000f00249f0b1e12a190aaee17617000001761002d4b0aa451640330d861518000006151818bec002180249f17c80bbd5866da89de98000009de9815b905968c3170725d0c350000000c350056a585b70c350083da88a7c8000008a7c834e006208c3500859485f738000005f7380dbc80044001b772809e001e84a80f800249f2ee00c350085be84951800000495180123877a0c35008b6283fac0000003fac000000004400155cac3ac61a804797c1b188000001b18800000285030d40243c40b100000000b1000000000112003d08a027c00493eb90a186a0125150450c000000450c000000865061a80496f00bed0000000bed0000000022800493d6414186a012e70019f300000019f3000000913861a804d414035b000000034a00000025b2186a01420600882000000048d000000008a00030d5014000061a501f6000c355036100186a506330030d4509020061a850a6500c3505)⟩
def crest225RLLRLLLLRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLLLRLPage1)
    [crest225RLLRLLLLRLPage0]
def crest225RLLRLLLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
def crest225RLLRLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLLLRLList crest225RLLRLLLLRLTree _ (by decide +kernel)
def crest225RLLRLLLLRRLLLPage0 : Entry := .page
  ⟨⟨1,0,0xccbd,0x63e6,0x5d13,0xe8f,0x26e0,0x7b4d,0x1d9d⟩,Move.read,
  (Bits.readTree 10 0x2c8782b5a8c350000000c3500000004b9c044d28c350000000c350000000003c00927c2d110f8cd0a5e21780f000001780f0000009a312a150bfa1186a000000186a00408e0008800927c58048b76e86eb68c350000000c35002ce60530861a803ecc861a800000061a80297382f6a30d40221b624c9e0000024c9e0bd501a8a186a0112700f130000000f130037420db28c35008aa6867fe00000067fe01204800448019f0a809f001b77280f9801e84a815400249f2f45461a8045ab02f820000002f820060883c4c30d4022d8216c720000016c72025f01e58186a01177e0abf9000000abf900b2500089002e895013e002f4d5f7e8c35008bae854b600000054b6004e307c8061a8045efc29570000002957001b540022400b5917e4c30d402314e142ca00000142ca008081f61186a0118c509e570000009e57001fe00089002ca05013e002d025fca0c35008c8884daf0000004daf0000007f4861a8046568268880000026888000000022400af75600d186a0119ba098e400000098e4000000811061a804690025e880000025e88000000022800ac694050000adf140aa800b0fd415f800b7196076186a011ad10965e000000965e00000082b461a8046d40255d000000255d0001ac0022800a95d60c6186a011c57093cc00000093cc000000844461a804721824a3c0000024a3c000040022800a64d4050000a7d56169186a011c4d090440000009044000000875c61a80475c8236e800000236e8000000022800a1bd4050000a4c96250186a011e7408b2d0000008b2d0000008bb461a8047bfc2229800000222980000000228009ba16320186a0120cb084010000008401000000008a002625501f60027ac5063a002ab95917c61a804888c1fb60000001fb60000002599186a0123de079a700000079a7000000008a002318599e861a80499a01c1cc000001c1cc0000000228008645698f186a012989065ce00000065ce000000a63061a804c4b416d600000016d600000000228006ddd40500007a1140d8800927d6989186a0132f5050a100000050a1000000a61061a804d17c11710000001171000000002280055716973186a0135a703aeb0000003aeb000000a53861a804db940c038000000c0380000000228003d094050000493d691f186a0137e1024df00000024df000000a3d461a804e328064780000006478000000022800249d6889186a013a6e00d1d0000000d1d000000a40061a804ea7001a0800000019a80000029ca186a013d570061a000000031d000000008a0001865014000030d501f600061a50362000c355063a00186a517f70030d451b800061a851ce700c3505)⟩
def crest225RLLRLLLLRRLLLList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLLLPage0
def crest225RLLRLLLLRRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLRRLLLList crest225RLLRLLLLRRLLLTree _ (by decide +kernel)
def crest225RLLRLLLLRRLLRLPage0 : Entry := .page
  ⟨⟨1,0x2af8,0x873d,0xba5b,0x107fa,618,0x2657,0x7eac,0x297f⟩,Move.read,
  (Bits.readTree 8 0xb88a017a7186a000000186a0000000fb39038ea186a000000186a000000092d8830328c350000000c350000000003c807a122808e80927c2c744d8582b6d061a800000061a80065442fe14f320c5fb186a000000186a006a5b0008600927c585f177ba0da18184500000018450076df0eea186a00fe0d186a000000186a00adda0a220c350090c70a16a800000a16a84abb05ddc61a804869040c480000040c48139e4309630d40248261ac5c000001ac5c061a4001120067c2a027c006ddca03e6007a12a054e00927cba32186a0125310c89d000000c89d029470d6e8c350093a185bc58000005bc580eda800448017a6aee4061a804a1a429be40000029be404748390030d4025340136c800000136c80130a0011200587ea027c005b8cbd79186a0129c008f630000008f63000000f598c3500953c84540800000454080000000448014992ff6861a804a99420a040000020a040000000224009eb1407cc00aae5626b186a012a35071c300000071c3000000a6c861a804aa601705400000170540000000228007a114050000927d747c186a012a680463f000000463f000000e8f861a804b6500c164000000c164000000022800493d7998186a0133e8019fb00000019fb000000e87c61a804da6c032240000003224000003b1e186a013d61009ee0000000516000000008a00030d5014000061a501f6000c355036200186a509c10030d450d480061a850eab00c3505)⟩
def crest225RLLRLLLLRRLLRLList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLLRLPage0
def crest225RLLRLLLLRRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLLRRLLRLList crest225RLLRLLLLRRLLRLTree _ (by decide +kernel)
def crest225RLLRLLLLRRLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xbb1c,0x72da,0x6935,0x14ad,0x31f6,0x73c2,0x2700⟩,Move.read,
  (Bits.readTree 9 0x89390486e186a000000186a0000000b71207f96186a000000186a000000000780124f85c2620c0c139ee2eef6000002ee9801f4015fc26b7216ab8303a200000303a207a74001100124f8bf982d17c1b9cc2fdd0000002fdd00b5061439186a00f633178250000017825080be0a918c350087ed091be00000091be02d5b05b1461a8044efc3899c000003899c0d2bc0022400dbb9404f800f425407cc0124f973ce30d4022a8017dee0000017dee03a9a1bad186a0116300adcd000000adcd010e30e5e8c35008b210529a800000529a805200739c61a8045d6827a600000027a60016f40022400adf1404f800b0fd407cc00b7197a6830d4023002130900000013090002bc1da2186a01188d094b100000094b100000000890029f55efc0c35008cca84912000000491200000079b061a80468f023e640000023e64000000022400a1bd404f800a4c97d4630d402375e11a080000011a08000001f3d186a011c0108a750000008a7500000000890026e85fd90c35008e67043f100000043f1000000404e30d4023b4410a9c0000010a9c0000000114004ac4a027e004c4aa0552004f58a0afa005572b0530c35008f360415a000000415a000000424230d4023e9810036000001003600000001140047b6b0d78c35008fff03ebf0000003ebf000000449230d40241520f5c4000000f5c400000001140044a8a0280004630b1088c350091a283afc8000003afc800000462230d4024ac20e1c0000000e1c00000000114004014a0280004322b21b0c350093a9035db80000035db8000004b3030d40251f80cd0c000000cd0c00000001140039fab33d0c350095af02e8e0000002e8e0000000045000dbba80fb000f422831d00124fad3c430d4025d860a492000000a4920000017380c350098d88239d000000239d0000000045000aae2df0e30d402717e066340000006634000000011400249eb80a8c35009e288127c000000127c0000005fd430d4027be8032600000003260000000011400124eb7b70c3500a04b806998000000699800000609230d40284bc011f80000000f40000001eee186a0144ea00414000000021f00000000890001865013f00030d501f500061a50361000c355058300186a514660030d4517390061a8518a000c3505)⟩
def crest225RLLRLLLLRRLLRRLList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLLRRLPage0
def crest225RLLRLLLLRRLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x40646,0x42298),(0x2f44,0x2ff3),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLLRRLLRRLList crest225RLLRLLLLRRLLRRLTree _ (by decide +kernel)
def crest225RLLRLLLLRRLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x7e97,0xa554,0xc394,0x1010,0x1697,0x80e3,0x257d⟩,Move.read,
  (Bits.readTree 7 0x159040996430d400000030d40000001a288140d030d400000030d4000000000f00249f0b35445e78210e45cfe0000005cfe00b6f83828a0af85b1e8bcd8000000bcd802b4e8004380493e2d9e0b8f3071108a3bc800000a3bc81ef78409461a803c5545b96c000005b96c25180217a30d402249a2467a000002467a0f33611fe186a0114ea0c73d000000c73d02860000890036ee5013e003d09501f300493e5a410c35008c338584a800000584a80e5b8551c61a8046e4c26a200000026a20040cc0022400b7196d8830d40236ae108aa00000108aa00000184b186a011de007b080000007b0800000000890027ac5013e002ab95ce80c350090ca038c700000038c70000006e6461a804947019fe80000019fe80000000224008645776a30d4025dbe0bf12000000bf1000000100a0c3500965682a3a8000002a3a8000000045000dbba809f800f422815480124fac3f230d402649a0869000000086900000014330c35009c020173400000017340000000045000927ad98461a80503600865800000086580000028aa186a013eeb0170c000000170c000000008a0009275a0e861a80508ec030580000003058000002937186a014c03009fc0000000530000000008a00030d5014000061a502ab000c355041700186a509c00030d450c930061a850df900c3505)⟩
def crest225RLLRLLLLRRLLRRRList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLLRRRPage0
def crest225RLLRLLLLRRLLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xe2e,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLLRRLLRRRList crest225RLLRLLLLRRLLRRRTree _ (by decide +kernel)
theorem crest225RLLRLLLLRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xe2e ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x49b3,0x4bce)] 0 0xe2e = ![(0xde2,0xe2e),(0x40646,0x42298),(0x2f44,0x2ff3),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLLRRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x49b3,0x4bce)] 0 0xe2e = ![(0xe2e,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLLRRR
theorem crest225RLLRLLLLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLLRR
theorem crest225RLLRLLLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLLR
def crest225RLLRLLLLRRLRLLPage0 : Entry := .page
  ⟨⟨1,0,0x6571,0xc2b2,0x1044d,0x136e,0x51a,0x7f2e,0x2603⟩,Move.read,
  (Bits.readTree 10 0xd57903038186a000000186a0000000ee240a0b7186a000000186a000000000780124f858fc23b6e121422f6c0000002f6ae0932c1a7451638349c861a800000061a8019b940021c0249f174bc5e18836b20580e400004580e413c84233030d401f40e30d400000030d40181181375186a0112990f254000000f2540455b0ae68c3500899805f038000005f0380bc485c5461a80453382baac000002baac037942f5030d4022b8014a300000014a300124c001120064b4a027c0067c2a03e6006ddca0550007a12a06ba00927cb8a8186a0115650a32d000000a32d00bae0cb30c35008d09854b600000054b600a348690061a80456782819c000002819c03188349830d4022ec814050000001405001ad000112005c4ea027c005d12a03e6005e9ab992186a0119c308e970000008e97000000d2a8c35008dba045128000004512800000004480161fa809f0016e32eb3861a80477f020744000002074400000392a30d40242300f156000000f1560000000112004f58a027c005572bdf1186a0125d2068560000006856000000910061a80495ec151fc00000151fc0000000228007a11404fc00927d6999186a0126a00409b000000409b000000a4a061a804b5a40b6cc000000b6cc000000022800493d686c186a013451018fc00000018fc000000a2e061a804ddac030f000000030f0000002998186a014154008ac00000004b1000000008a00030d5014000061a501f6000c355036200186a50a750030d450eb20061a85101800c3505)⟩
def crest225RLLRLLLLRRLRLLList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLRLLPage0
def crest225RLLRLLLLRRLRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLLRRLRLLList crest225RLLRLLLLRRLRLLTree _ (by decide +kernel)
def crest225RLLRLLLLRRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0xb617,0x7793,0x7f42,0x1672,0x23d2,0x7718,0x23a6⟩,Move.read,
  (Bits.readTree 10 0x246e412f8461a800000061a800000030fa02113061a800000061a8000000001e00493e1781086f20525e0bc79000030bc79007d0064e09bd08607a8c350000000c350024908004400493e2d2a05e09435ea05fef8000005fef816094315630d402073c30d400000030d4015b861d76186a0110021100400000110040488c0837061a80449ec3a6dc000003a6dc0ca9c239a186a0111b70e40f000000e40f032c608df861a804523c31630000003163006f740022800c9694050000cf85407d800dbb940aac00f42540d800124f9653d186a01145c0cbdb000000cbdb024930942461a80454902cc94000002cc9403b900022800c0416594186a0115d10b06d000000b06d00d7d0971461a80458102ae08000002ae08026e80022800bbad6607186a0116120a7b0000000a7b000707098dc61a804597028c3c0000028c3c00dbc0022800b89d4050000ba2540ab000bd35665b186a0116ff09f940000009f940010e09a6c61a8045d68275880000027588000000022800b59166f7186a01176209c350000009c350000309c9c61a80460a826bc00000026bc0000000022800b2814050000b4096757186a0118db099b400000099b40000009e8c61a804650c261cc00000261cc000000022800af756801186a011958097410000009741000000a11061a8046780258100000025810000000022800ac694050000adf140ab000b0fd4161000b7196862186a011aba093910000009391000000a3c461a8046f002442c000002442c000000022800a7d56994186a011c8008e910000008e91000000a8c861a8047588230400000023040000000022800a1bd4050000a4c96ad0186a011e620898c000000898c000000ae4c61a8047bc021c440000021c440000000228009ba16c0a186a012022082170000008217000000008a002625501f60027ac504ce002ab95b61061a80487441f404000001f404000002f07186a0123cb077e100000077e1000000008a0023185c1a861a80496ac1b928000001b928000000022800864570e3186a013339064370000006437000000c20061a804e6e816a140000016a100000000228006ddd40500007a1140d8800927d70de186a013c9d04f5b0000004f5b000000c36861a804f8dc112a400000112a4000000022800557170c9186a013fa6039f900000039f9000000c29461a805045c0bd38000000bd380000000228003d094050000493d706c186a014275024690000002469000000c29c61a80511200777c000000777c000003097186a014492018200000001820000000008a0007a0501400009275c20461a805135c049280000004928000003061186a01453a00c620000000c62000000008a0004935c06861a80518cc019680000001968000003056186a01464c003240000000322000000c1f061a8051980006c800000006740000030e6186a01471b0016200000000b7000000008a000061501400000c3501f6000186502ac00030d5041800061a5063a000c355091200186a51b8e0030d451fcf0061a85213600c3505)⟩
def crest225RLLRLLLLRRLRLRList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLRLRPage0
def crest225RLLRLLLLRRLRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLLRRLRLRList crest225RLLRLLLLRRLRLRTree _ (by decide +kernel)
theorem crest225RLLRLLLLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRLR
def crest225RLLRLLLLRRLRRLPage0 : Entry := .page
  ⟨⟨1,0x7d00,0x6e6,0x1285b,0x1a756,0xe31,1,0x83d3,0x3029⟩,Move.read,
  (Bits.readTree 9 0x3fb1000000c350000000c35000000059b0000050c34f000000c34f00000066ac000638c326000000c326000000003c009eb12808e00aae62f37d059008c350000000c35000000041cfc507ac61a800000061a800a8d0001e403d091404740493e164a3630d4030d400000030d400ba3a14aab186a0186a000000186a0083af0007900927c5b707860c10c350000000c3500563906563091c1baa42cf0c000002cf0c10d18143861a8044698454140000045414179e42ff0c3500916b06bd58000006bd5811a2860d186a011b470c136000000c136018c8000870033e15013a0036ee501ed003d095029f00493e5d1e30d4023cbe1618c000001618c01cac1a7461a80465ec29d780000029d78027d80021c00bd357490c3500883384ed88000004ed88028886a1186a010ab10953400000095340012100087002c3f5013a002dc65e1030d402205611eec0000011eec000001e6461a80467c022b000000022b00000000021c00a4c960b861a8048b1c217f400000217f400000232461a804ab88204d000000204d00000000220009895404f0009eb140a8800aae5659c61a804c7841f178000001f17800000282861a804dfa01ddf8000001ddf80000000220008c616acc61a804f3441ca4c000001ca4c000002d8461a80502801b684000001b6840000000220008029404f0008645704861a8050c301a284000001a28400000325c619f8502a418dac0000018dac00000002200073f570f861a804ad20167a000000167a00000000220006ddd407c0007a114130000927d78d061a804cae01419000000141900000020e630d4026acc08d100000008d100000000112002ab8b2ed186a01309703c000000003c00000000ae60c3500926201864800000186480000000448007a12809f000927ae6ec61a8045644094c800000094c800000205018696106f6019400000001940000000008a000927598cc61a803e39c032480000003248000002638186a01092a0064c000000064c00000098f461a80444bc00c980000000c98000002620186a01219b0018a00000000e5000000008a0000c350140000186501f600030d502ac00061a50417000c35506ea00186a511700030d4514e00061a85162a00c3505)⟩
def crest225RLLRLLLLRRLRRLList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLRRLPage0
def crest225RLLRLLLLRRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLLRRLRRLList crest225RLLRLLLLRRLRRLTree _ (by decide +kernel)
def crest225RLLRLLLLRRLRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0xa84d,0x7a98,0x7ae6,0x1840,0x26b4,0x726c,0x2a82⟩,Move.read,
  (Bits.readTree 9 0x3c4602ca00c350000000c35000000053a684b110c350000000c350000000003c00927c2db110b910add916e2f0000016e21000000c5b13a5b0b2e517b880000017b8804c8d0008800927c59560b8de069c88be54800000be5482f7805de861a803b0a061a800000061a80323e82fda30d40220ea23d2e0000023d2e0c8a419e6186a01136d0d41f000000d41f02cfd000890036ee5013e003d09501f300493e5f1c8c350089e28621180000062118117487af061a80453382c784000002c784057200022400bd357eae30d4022bc814660000001466001728103c8c35008b1004da68000004da6802c38416c30d4022e1c1280c000001280c00000001140056f8a028000587ea03ea005b8cb08a8c35008c0b848ce00000048ce000060431430d40231ba11e3e0000011e3e00000001140053eab1018c35008cd484656800000465680000044f230d402350e11470000001147000000001140050dea0280005264b1790c35008db4043df00000043df00000046bc30d402390810a860000010a860000000114004dd0b1f38c35008ea6841650000004165000000490430d4023bda1009c000001009c0000000114004ac4a0280004c4aa0558004f58a0b08005572b2738c35008f6803db40000003db40000004c3830d40240d00ecc2000000ecc20000000114004630b3938c3500915e038a800000038a8000000508c30d4024a480d8c4000000d8c40000000114004014a0280004322b4808c35009404831a580000031a580000058da30d40256680b23a000000b23a00000001140036eea0280003d08a083000493eb84e0c3500973e02759000000275900000064fa30d4026ff40883400000088340000000114002ab8b8e28c35009eb28187c800000187c8000000045000927ae48030d40283020473000000047300000019080c3500a1a580c278000000c278000000045000493ae4bc30d4028994023b000000023b00000019210c3500a2b58060780000006078000000045000249ae40230d4028d5800c5a0000000c5a000001ff9186a014b640066d000000034c00000000890001865013f00030d502ab00061a50417000c355063900186a513b80030d45168c0061a8517f300c3505)⟩
def crest225RLLRLLLLRRLRRRLLList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLRRRLLPage0
def crest225RLLRLLLLRRLRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x40646,0x42298),(0x2ff3,0x304a),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLLRRLRRRLLList crest225RLLRLLLLRRLRRRLLTree _ (by decide +kernel)
def crest225RLLRLLLLRRLRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x9166,0x9e7f,0xbb82,0x1a9e,0x21c6,0x78d4,0x2b11⟩,Move.read,
  (Bits.readTree 9 0x68f78168c8c350000000c350000000797903ae58c350000000c350000000003c00927c2c09086f305faa8c350000000c35002710063d8a0f085c5b8c305000000c3050341c8004400493e2cf5c5ccc034b885e754000005e7541c46c312630d401f04830d400000030d40161ce1b70186a010d18113fd00000113fd05d6c0f748c350087f487728000000772801e5e07ee061a8044d5c3325c000003325c0a1d80022400cf85404f800dbb9407cc00f42540aa00124f961f4186a01136b0bca9000000bca901e1a08b8061a80452342ce74000002ce7405e98232a186a0115410ab39000000ab39011980008a002e8950140002f4d58e5461a804567828f440000028f440315c23e3186a01166809b8a0000009b8a005f20008a002d025913461a8045c28255880000025588006cc24f4186a011713091a300000091a3000000008a002b7c50140002c3f502ac002dc65940461a80465902347400000234740000c2635186a011a940884a000000884a000000008a00293259da861a804702020db80000020db80000028b4186a011d9107e8d0000007e8d000000008a002625501400027ac502ac002ab95a5ac61a804822c1d65c000001d65c000002c73186a01239406b8a0000006b8a000000008a0021915bab461a804a5001673800000167380000000228007a11407d800927d7421186a0130ad045440000004544000000cefc61a804da7c0c204000000c204000000022800493d742d186a013af80235f000000235f000000cff461a804f290060a800000060a8000000022800249d7391186a013f4500ca20000000ca2000000cfc061a80500340188c000000188c0000034c8186a0143f40052200000002aa000000008a0001865014000030d501f600061a50362000c35504ce00186a50ec20030d45124b0061a8513b300c3505)⟩
def crest225RLLRLLLLRRLRRRLRList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLRRRLRPage0
def crest225RLLRLLLLRRLRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x40646,0x42298),(0x304a,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLLRRLRRRLRList crest225RLLRLLLLRRLRRRLRTree _ (by decide +kernel)
theorem crest225RLLRLLLLRRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] := by
  refine Covers.join 2 0x304a ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe2e),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 2 0x304a = ![(0xde2,0xe2e),(0x40646,0x42298),(0x2ff3,0x304a),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRRRLL
  · rw [show Tree.upper ![(0xde2,0xe2e),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 2 0x304a = ![(0xde2,0xe2e),(0x40646,0x42298),(0x304a,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRRRLR
def crest225RLLRLLLLRRLRRRRPage0 : Entry := .page
  ⟨⟨1,0,0x72e2,0xc4a5,0xfeaf,0x1dae,0x15d9,0x7dac,0x2c73⟩,Move.read,
  (Bits.readTree 8 0xf66200000186a000000186a00000008cff02ac10c350000000c350000000003c80927c2c4e892c405c6c8c350000000c3500271006100a4f9062d98c350000000c35003a710004400493e2d1b45e368356205924c000005924c17c20347230d401eefa30d400000030d40184c01d97186a010e9910e420000010e4206c04085b861a80446b0370a800000370a80bbbc2388186a0112530cbfe000000cbfe025300913861a8044dc42fa18000002fa18075d00022800c9694050000cf85407d800dbb940aac00f42540d800124f9652a186a01142a0b0ea000000b0ea01519096d861a804589027b080000027b0801dcc0022800bd3566db186a0116940954600000095460023409f9061a804621023b940000023b94000000022800b0fd4050000b71968bc186a011b06086610000008661000000ad4861a8047a101f324000001f3240000000228009eb14050000aae56d7d186a0123cc06be50000006be5000000d44c61a804a94415f380000015f380000000228007a114050000927d75e7186a0133780440f000000440f000000d5c461a804e7200c038000000c038000000022800493d74c1186a01407201a010000001a01000000d4dc61a8050c280325c000000325c00000364c186a014d42009ab0000000525000000008a00030d5014000061a501f6000c355036200186a509120030d450d530061a850ebb00c3505)⟩
def crest225RLLRLLLLRRLRRRRList : ℕ → Entry := fun _ => crest225RLLRLLLLRRLRRRRPage0
def crest225RLLRLLLLRRLRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xe2e,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLLRRLRRRRList crest225RLLRLLLLRRLRRRRTree _ (by decide +kernel)
theorem crest225RLLRLLLLRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xe2e ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 0 0xe2e = ![(0xde2,0xe2e),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRRRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 0 0xe2e = ![(0xe2e,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRRRR
theorem crest225RLLRLLLLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRRR
theorem crest225RLLRLLLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLRR
theorem crest225RLLRLLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRLR
def crest225RLLRLLLLRRRLPage0 : Entry := .page
  ⟨⟨1,0,0x980e,0x8dbf,0x968f,0xdb5,0x1c9d,0x7e89,0x226c⟩,Move.read,
  (Bits.readTree 8 0x117a60ab2a30d400000030d400000016c5e135bc30d400000030d4000000000f00249f0b48875b3870a60bfca800000bfca8147b063f133020c6f4180cf00000180cf04ace0008700927c5c1c173d30d43514998000001499803bb10fd5186a00f61c186a000000186a00a0af08420c350088ea0927f000000927f039fb047d861a8044f4c329900000032990098340022400dbb9404f800f425407c80124f968c430d4022cfc1554200000155420222615ed186a01171a09bde0000009bde0068f0b368c34f88c55049628000004962800dd0004480161fa809f0016e32dd1061a804644c232d800000232d8000002fb630d402366010fda0000010fda0000000112005264b89a186a011cc7083220000008322000000cb18c35008f2c03f268000003f268000000044801312a809f0013d62815400155cae91461a8047f001e5b8000001e5b800000365030d40242ec0e904000000e9040000000112004630bbb1186a0123c706b7f0000006b7f00000000890021915ef90c3500934f030b780000030b78000007d0061a804b89c15d680000015d680000000224006ddd404f8007a1140d7400927d6117186a01338c0462800000046280000009b0861a804dbf80c384000000c384000000022800493d672b186a013b95023b400000023b40000009c1861a804f59c061480000006148000000022800249d66a1186a01402c00cb00000000cb00000009be061a80504700195800000019040000027ea186a0144e70051100000002a1000000008a0001865014000030d501f600061a50362000c35504ce00186a50d4a0030d45101c0061a85118100c3505)⟩
def crest225RLLRLLLLRRRLList : ℕ → Entry := fun _ => crest225RLLRLLLLRRRLPage0
def crest225RLLRLLLLRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLRRRLList crest225RLLRLLLLRRRLTree _ (by decide +kernel)
def crest225RLLRLLLLRRRRLPage0 : Entry := .page
  ⟨⟨1,0,0x8314,0x900c,0xa087,0x1092,0x9f1,0x7618,0x2678⟩,Move.read,
  (Bits.readTree 9 0x148e423b4c61a800000061a80000003903c1d70857d8c0000057d7800000001e00493e16440908383aa80b02a000e18b01f00fa006131368f0d0da16d770000016d77045ed0008700927c5bba175a80de10139df00000139df02b290f29186a00fc54186a000000186a00b8ba08258c3500885507889000000788901f5c0498861a80449903385000000338500a910258030d4022a5815bea0000015bea02be2001120067c2a027c006ddca03e6007a12a054e00927cb3fb186a01165009f900000009f9000c5b0a358c35008b72049310000004931001a8800448017a6ad3c061a80460f422d140000022d14000502bcc30d4023086111e000000111e000034161a186a011997086a200000086a20000000089002b7c5013e002c3f501f3002dc65b240c35008d87842348000004234800000585c61a7c4785c20be80000420be8000040022400a7d56e0a30d402386e10004000001000400000175d186a011d0007dcb0000007dcb000000008900286f5013e0029325bdb0c35008ee903dc78000003dc7800000602c61a8047b241e54c000001e54c0000000224009ba1706e30d4023fe40ea34000000ea340000000112004c4aa03e6004f58a098e005572b8fd186a012191070940000007094000000ce98c35009199036040000003604000000004480118c2e8dc61a804975c18ed80000018ed80000000224008645786c30d40252120b4bc000000b4bc000001e5b186a012d03050e600000050e60000000089001b775013e001e845035d00249f587e861a804b1fc1011000000101100000027af186a012f0302c3e0000002c3e000000008a00124f5a01c61a804ced00819c000000819c0000027d7186a0135cb0162a000000162a000000008a00092759db461a804e2f802e780000002e780000027d4186a013a6b006a300000006280000009ff461a804eb0c00e880000000ce8000003fc8186a013d97000020000000000000000008a0000c350140000186501f600030d502ac00061a50418000c355058400186a511890030d4515100061a85167600c3505)⟩
def crest225RLLRLLLLRRRRLList : ℕ → Entry := fun _ => crest225RLLRLLLLRRRRLPage0
def crest225RLLRLLLLRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLRRRRLList crest225RLLRLLLLRRRRLTree _ (by decide +kernel)
def crest225RLLRLLLLRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xa4df,0x9054,0x968e,0x15ad,0x295b,0x7c5e,0x2616⟩,Move.read,
  (Bits.readTree 9 0x2f99c0d6b861a800000061a8000000393981d3ac61a800000061a8000000001e00493e176308e9404e680bd46800000bd46807d0056c89acf065358c319000000c3190309d0004400493e2c8f45b784380d861a800000061a801b17c306c30d401f06630d400000030d40153521ad4186a011089134c600000134c6084ec0f7a8c3500881b87bf30000007bf301dea8428430d4021e3e1c972000001c97205fbe10b20c3500891f8695b000000695b012568004500192d280a00019f0a80fa801b7728155001e84a81af80249f2c3a430d402273217cda0000017cda02c7e11490c35008a250570d800000570d80564000450017a6ac75c30d4022a1a14d1a0000014d1a00aec12098c35008ac984f988000004f988000d000450016812c93e30d4022c5a1393800000139380000012838c35008bbf84d070000004d0700000000450015be280a000161fa81560016e32cb3a30d4022ff612efa0000012efa0000013090c35008ca704a7e0000004a7e00000000450014faacc8630d402361811fd20000011fd20000000114005264b3b70c35008e5c845640000004564000000514a30d4023d1210b400000010b400000000114004c4aa0280004f58a06c4005572b4ea0c35008fd483dcb8000003dcb800000598e30d402465c0e21c000000e21c0000000114004322b8368c3500931a8332a800000332a8000005c1830d40266800ba5a000000ba5a00000001140036eea0280003d08a055800493eb8620c350099480244a000000244a000000622430d40270600771000000077100000018770c35009cd801847800000184780000000450007a1280a0000927ae19a30d40275be04a320000004a3200000184a0c35009e1a80cb18000000cb18000000045000493ae1a830d4027b420257600000025760000018598c35009f000065680000006568000000045000249ae0da30d4027dfc00d060000000d02000001eee186a0142db00410000000022d00000000890001865013f00030d502ab00061a50417000c355063900186a510e30030d4515230061a85168a00c3505)⟩
def crest225RLLRLLLLRRRRRList : ℕ → Entry := fun _ => crest225RLLRLLLLRRRRRPage0
def crest225RLLRLLLLRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLLRRRRRList crest225RLLRLLLLRRRRRTree _ (by decide +kernel)
theorem crest225RLLRLLLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x40646 = ![(0xe7b,0xf14),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x40646 = ![(0xe7b,0xf14),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRRRR
theorem crest225RLLRLLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRRR
theorem crest225RLLRLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRRR
theorem crest225RLLRLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLRR
theorem crest225RLLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLLR
def crest225RLLRLLLRLLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x4263,0xf4a2,0x16a56,0xec2,0,0x7faf,0x2744⟩,Move.read,
  (Bits.readTree 9 0x242400000061a800000061a80000003896c0029461a800000061a8000000001e005573165bf20441e30d400000030d4000000000f20249f0b3d89d93048318c153800000c15381cac853115b780c9b717b5b0000017b5b047c70008700927c5b4817a0b0c5b516b5b0000016b5b049f70de8184640da8415db60000015db604a160008800557358500c3500824e0931b000000931b0256a0548461a8046a4c3ba1c000003ba1c0ab602b7230d40238da186de00000186de02048001120073f6b6df186a0119110a99f000000a99f001310c2d8c35008ebf04fc78000004fc780000000448019f0a809f001b7728154001e84a81ae80249f2e74061a804744823d340000023d34000003b9a30d402440a0f954000000f9540000000112005572b05a8c3500948d03476800000347680000040e030d40263ce0ab04000000ab040000000114003d08a028000493eb7578c350093b98213a000000213a0000005cda30d402611805ca40000005ca4000000011400249eb6ac0c35009d6d00d218000000d218000005ab230d40283b401a820000001a820000013a7186a014ac8005ca00000005ca000000b5c061a80519f400d380000000d38000002220186a014a4b002060000000125000000008a0000c350140000186501f500030d502ab00061a50361000c35504cd00186a507a30030d450c940061a850df900c3505)⟩
def crest225RLLRLLLRLLPage1 : Entry := .page
  ⟨⟨1,0x1f40,0x32e9,0x1033f,0x169bf,0xb78,0,0x81d6,0x272e⟩,Move.read,
  (Bits.readTree 7 0x47c5000000c350000000c3500000006afc000000c350000000c350000000003c00aae62c0d9017cec61a800000061a8002c8c001e40493e17209d54050e00bea6800000bea6818a3079c54a5024ef05deb4000005deb0106843c515ecf0c6ee17c5a0000017c5a0675400086007a125013700927c5dce2f162185b22a814000002a81406bcc11b8302fe1bbe027f560000027f5605eca0011000aae6b60830d401ffb826e940000026e940a7fe1b1030d4021a1c1a936000001a936037401dec30d402117c1451200000145120000000110006ddca0278007a12a03e000927cb124186a0115250904c000000904c0000009f40c35008f2e83eee8000003eee800000004480155cade2061a8048cd81aac0000001aac000000354a30d40253340a794000000a7940000000112003d08a027c00493eb90918693136c80442b0000004420000000a39061a804b3080be18000000be18000000022800493d6828186a01384501a040000001a04000000a0a461a80507000348800000034880000028ab186a0154b20070f0000000407000000008a00030d5014000061a501f6000c355036100186a506350030d4509b80061a850bca00c3505)⟩
def crest225RLLRLLLRLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLLRLLPage1)
    [crest225RLLRLLLRLLPage0]
def crest225RLLRLLLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
def crest225RLLRLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLLRLLList crest225RLLRLLLRLLTree _ (by decide +kernel)
def crest225RLLRLLLRLRLLLPage0 : Entry := .page
  ⟨⟨1,0,0xad5e,0x988e,0xcb61,0x1b23,0x169b,0x738b,0x207d⟩,Move.read,
  (Bits.readTree 7 0x438a803d5861a800000061a800000024e9c06db630d400000030d40000001a1c4c8dc16c1061a800000061a80000000021c03d091404b00493e16db84ca7c26d9861a800000061a8009254210829ee814f5030d400000030d40062c21335162700c8fe186a000000186a00398d00089007a125013e00927c5bda8be68074dc0c21b800000c21b824c18778861a8043b084bcfc000004bcfc10f60258a186a01114a1082c000001082c0303809b2c61a8044f1c37f400000037f400650c0022800e7ed6837186a0116930bc13000000bc130036f0a96461a80463902bd30000002bd30000000022800cf854050000dbb940ab000f42540d840124f96cc4186a011bce0a552000000a552000000bd9461a8047b6826cd00000026cd0000000022800b719717c186a01248a0894c000000894c000000008a002ab95cde061a804b1dc1d290000001d290000003367186a01313705f750000005f75000000008a001e845014000249f5ccd061a804d4381284400000128440000032de186a0137ba033b700000033b7000000008a00124f5ccd461a804e9b0097a400000097a40000032ef186a013b2801a1d0000001a1d000000008a0009275c9f861a804f260036cc00000036cc0000033a4186a01431b00ab300000005b5000000008a00030d5014000061a502ac000c355041800186a507a60030d450be80061a850e0600c3505)⟩
def crest225RLLRLLLRLRLLLList : ℕ → Entry := fun _ => crest225RLLRLLLRLRLLLPage0
def crest225RLLRLLLRLRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3cda2),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLRLRLLLList crest225RLLRLLLRLRLLLTree _ (by decide +kernel)
def crest225RLLRLLLRLRLLRLPage0 : Entry := .page
  ⟨⟨1,0,0xaf41,0x8d4f,0xae50,0x1888,0x1a11,0x7943,0x2054⟩,Move.read,
  (Bits.readTree 11 0x35e4c0bc7c61a800000061a80000002930848382e690c350000000c350000000004380927c2d6808fde851c90c350000000c350014f607208a28c863a50c345000000c34502b388004400493e2def05f70437d1058b2c0000058b2c104143b8c30d4020b9c30d400000030d4018a1612a48c34f0878a08ede0000008ede0257984cd630d40221f81dcde000001dcde05dc0001140073f6b44d0c3500893c86f7f8000006f7f8134f8540a30d40226381bd70000001bd700519a15208c350089a1066b980000066b980df380045001a52280a0001ab3ad56e30d40227fe18e040000018e04030f216250c350089a306d0c0000006d0c0151e858bc30d402271a1af52000001af5205172001140065d8b5d80c35008b4d866e200000066e2010a88004500195da80fb00198ead78830d4022bbe17e340000017e34029bc16198c35008a3c05b9d0000005b9d00736800450018fc2d8fa30d4022adc1723a000001723a0230c16770c35008a9c85c290000005c29008f78004500189aa80a00018cba815600192d282c20019f0a83d3001b7728489001e84a84e380249f2d8fe30d4022d6c14ae00000014ae000382168e8c35008bac850bc00000050bc00000000450018082db0630d40231e613a300000013a300000000114005e9ab76d8c35008d3984c230000004c23000000609630d40237d2126dc00000126dc000000011400587ea0280005b8cb8a08c35008f9c045640000004564000000644a30d4025a4a1027e000001027e0000000114004f58a0280005572b9138c3500985383bb30000003bb3000000645030d40266b00dace000000dace0000000114004322b9140c35009ac7031a180000031a1800000644c30d4026e9c0b1f4000000b1f400000001140036eea0280003d08a055800493eb9118c35009c4f827440000002744000000643e30d402731e087e400000087e40000000114002ab8b9070c35009d2e81caf0000001caf00000063e630d40275fe05d5a0000005d5a0000000114001e84a028000249eb8d90c35009df801203800000120380000062b430d4027986031e000000031e0000000011400124eb8708c35009f230068d000000068d000000629230d4027cec00cae0000000cae000001eee186a0141d200411000000022a00000000890001865013f00030d501f500061a50361000c355063900186a50e0b0030d4518b30061a851a1b00c3505)⟩
def crest225RLLRLLLRLRLLRLList : ℕ → Entry := fun _ => crest225RLLRLLLRLRLLRLPage0
def crest225RLLRLLLRLRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLRLRLLRLList crest225RLLRLLLRLRLLRLTree _ (by decide +kernel)
def crest225RLLRLLLRLRLLRRPage0 : Entry := .page
  ⟨⟨1,0,0x9609,0x81f2,0xa7f6,0x1f80,9,0x718d,0x27c3⟩,Move.read,
  (Bits.readTree 8 0x333403eb28c350000000c3500000004970dc7905cc417d7a0000017d7a01f40000870124f85a2c0f2f40d822186a000000186a004e200fa3139170c972185f500000185f5073e50008800927c5c918be84072408b82d000000b82d0327d0798c61a8043d0c49c4c0000049c4c1c5642746186a010eea0fb0d000000fb0d03cc40a19861a804456c3405c000003405c08c440022800e7ed6ab9186a0112320c1f0000000c1f001b3d0ae3c61a8044eac2cf48000002cf4804c080022800d59d6c72186a0115a20a9c6000000a9c600e1d0b6ec61a80455002707c000002707c014f40022800c9694050000cf8540ab000dbb94106000f425413340124f96e31186a01192908e7f0000008e7f000000c38461a8046ff4216c400000216c4000000022800b71972e0186a0122410765b000000765b000000008a002ab95d49861a804de741960c000001960c000003507186a013d6d053990000005399000000008a001e845014000249f5d37461a80505681032800000103280000034a7186a0143ef02cdd0000002cdd000000008a00124f5d41461a8051b5c082d400000082d40000034ca186a0147a00167e000000167e000000008a0009275d1b461a805250802f100000002f10000003588186a0150b10099c0000000513000000008a00030d5014000061a502ac000c355041800186a507a60030d450d540061a850ebc00c3505)⟩
def crest225RLLRLLLRLRLLRRList : ℕ → Entry := fun _ => crest225RLLRLLLRLRLLRRPage0
def crest225RLLRLLLRLRLLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRLRLLRRList crest225RLLRLLLRLRLLRRTree _ (by decide +kernel)
theorem crest225RLLRLLLRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRLLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRLLRR
theorem crest225RLLRLLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x3cda2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xde2,0xe7b),(0x3b150,0x3cda2),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRLLR
def crest225RLLRLLLRLRLRLPage0 : Entry := .page
  ⟨⟨1,0,0x9f54,0x9cce,0xd717,0x1ed6,0xd2c,0x7195,0x23fa⟩,Move.read,
  (Bits.readTree 8 0x77db011490c350000000c350000000508458541865c61a800000061a8000000002140493e171b84c3382607061a800000061a800dca43ff85532c26f9061a800000061a800e56428762c19e1943c30d400000030d4009dbc0011200f424a027a0124f8ba341837d0db26186a000000186a005a6c083a061a80416b861a800000061a802aec023cb186a010e4913d3c0000013d3c06e370008a00432359ef861a80448504268000000426800e3ac29a4186a010fb40edb2000000edb2021c90a87461a8044c54331480000033148042dc0022800e1d14050000e7ed6a7e186a01151b0b140000000b1400007e0b2c861a804607829dd80000029dd8000000022800cf854050000dbb940d8800f425413380124f96e55186a011e1e097520000009752000000d05461a8048f9020d0c0000020d0c000000022800aae57419186a012e4c076230000007623000000d78461a804c5041708800000170880000000228007a114050000927d75ae186a013499047880000004788000000d5b861a804dac00c690000000c690000000022800493d74a9186a0139cd01b1a0000001b1a000000d46861a804ec34034780000003478000003634186a01418a009ff000000055f000000008a00030d5014000061a501f6000c355036200186a5063a0030d450be90061a850e0600c3505)⟩
def crest225RLLRLLLRLRLRLList : ℕ → Entry := fun _ => crest225RLLRLLLRLRLRLPage0
def crest225RLLRLLLRLRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3cda2),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLRLRLRLList crest225RLLRLLLRLRLRLTree _ (by decide +kernel)
def crest225RLLRLLLRLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x9eaf,0x926c,0xbc68,0x2195,0x11d5,0x7051,0x2849⟩,Move.read,
  (Bits.readTree 10 0x196a8074a030d400000030d4000000123a20d9e0bc4230d400000030d4000000001100249f0ba3e239ba1518430d400000030d40069721147148320c3da186990000018699063a90008900927c5dc50c0b206e638b3ca000000b3ca02546843fe30d40210a82da5a000002da5a1179012b98c350085640a5fd000000a5fd0475400045002191ad34630d4021c5a2079c000002079c071b215f40c3500878b079148000007914817aa85a3830d4021ea41cfd0000001cfd00526416c28c350087fa86fbe8000006fbe8123780045001bd8a80a0001c3a280fb001cfdadbe830d40220681aa46000001aa4603bb617250c35008871064cc80000064cc80b0480045001b152de0230d40222b2191de00000191de02d2a17da0c3500885c8670c800000670c80e1980045001a82adef830d40223be181b600000181b60232617d90c3500894d85f6a8000005f6a8087200045001a21280a0001a5228156001ab3ae00830d3c224481715c000001715c01898182c0c34f8893505b9d0000005b9d00609800450019bfae0d430d40227ba169340000016934015b418998c3500895785c038000005c03807888004500195da80a000198eae20230d40226d6151cc00000151cc005d018ab0c35008a9e851bf80000051bf80000000450018cba80a000192d2820c0019f0a842e001b772859a001e84a865000249f2e32e30d4022f0213db80000013db800000197d8c35008c7d84d198000004d1980000000450017a6ae80e30d40236e61229800000122980000000114005b8cbb9f0c35008f28843cf80000043cf800000734030d4024c780fc0e000000fc0e0000000114004f58a0280005572bca58c350097d6836e580000036e5800000724e30d4026a960b4e0000000b4e00000000114003d08a028000493ebcb38c35009dd102707000000270700000072ac30d40279ce087b600000087b60000000114002ab8bca78c35009ecb01c940000001c94000000727c30d4027c4205cc60000005cc60000000114001e84a028000249ebc868c35009f7e011d680000011d680000071ac30d4027f66030ec00000030ec000000011400124ebc360c3500a09f806678000000667800000718230d402836200c780000000c78000001c750c3500a107801bf80000001a5000000521a186a0144c4000020000000000000000008b0000c350141000186501f700030d502ad00061a50419000c35506f100186a50beb0030d45196c0061a851ad500c3505)⟩
def crest225RLLRLLLRLRLRRList : ℕ → Entry := fun _ => crest225RLLRLLLRLRLRRPage0
def crest225RLLRLLLRLRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLRLRLRRList crest225RLLRLLLRLRLRRTree _ (by decide +kernel)
theorem crest225RLLRLLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x3cda2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xde2,0xe7b),(0x3b150,0x3cda2),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xde2,0xe7b),(0x3cda2,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRLRR
theorem crest225RLLRLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRLR
def crest225RLLRLLLRLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xadfd,0x982b,0xbf8c,0x1af6,0x17b3,0x72aa,0x21a1⟩,Move.read,
  (Bits.readTree 7 0x216b801fac30d400000030d40000001257c03693186a000000186a0000000d2c261ac0b45230d400000030d40000000010e01e848a02580249f0b672265561353e30d400000030d40031321d2e28b9e1925030d400000030d4003ba8124c1602d0ce7d1867f000001867f035dd00089007a125013d00927c5baf0bf38871e28c2e4000000c2e402622872b461a8043dd04be60000004be6010f6c245b186a01111810a980000010a98031a6095dc61a804437c374080000037408031b00022800e7ed66da186a01162a0bd1f000000bd1f003df0a3fc61a804609c2c05c000002c05c000ac0022800cf854050000dbb940ab000f42540d840124f96a7b186a011dd909ebd0000009ebd000000beac61a8049010227b000000227b0000000022800aae57406186a012c12074d600000074d6000000c02c61a804e3a818c1c0000018c1c0000000228007a114050000927d73c4186a0134bf04a110000004a11000000cdb861a804de280cea8000000cea8000000022800493d728f186a013b5401c4c0000001c4c000000cc2461a804f298036c400000036c4000003433186a01432600abb00000005b7000000008a00030d5014000061a501f6000c355036200186a5063a0030d450a7c0061a850c9900c3505)⟩
def crest225RLLRLLLRLRRLPage1 : Entry := .page
  ⟨⟨1,0,0xae48,0x92df,0xaab9,0x18b4,0x21ed,0x77ce,0x229f⟩,Move.read,
  (Bits.readTree 8 0x3b1b8079d061a800000061a8000000220a20b6a630d400000030d4000000000f20249f0b578250a613abc30d400000030d40031e21b6e292fc18fa030d3e0000030d3e0761e001100124f8b76f1806d0d52617c190000017c190496e0e138c350082630c350000000c35005bd90432030d40224061eb5a000001eb5a055c212bf8c350089f3068c980000068c980ab70510c30d40228081aa86000001aa8603b6414458c35008b2a0589e800000589e800658004500192d280a00019f0a80fb001b7728156001e84a81b080249f2d27e30d40231a614d840000014d840000015ce8c35008df904e4f0000004e4f00000000450016e32dcaa30d4023db21249600000124960000018ac0c3500910c043e880000043e880000000450013d6280a000155cae69030d40253180ea38000000ea380000019950c35009a160301180000030118000000045000f42280a000124fae61230d40270420942a000000942a0000019ba0c35009e2581e170000001e17000000668a30d4027b620628000000062800000000114001e84a028000249eb9828c35009f6b812fd80000012fd800000656430d4027fa80346e000000346e000000011400124eb91d0c3500a0c7806de80000006de800000652a30d40283f600d620000000d62000001eee186a0145b400412000000023100000000890001865013f00030d501f500061a50361000c355058300186a509c70030d450e090061a850f7100c3505)⟩
def crest225RLLRLLLRLRRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLLRLRRLPage1)
    [crest225RLLRLLLRLRRLPage0]
def crest225RLLRLLLRLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103cda22)
def crest225RLLRLLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLRLRRLList crest225RLLRLLLRLRRLTree _ (by decide +kernel)
def crest225RLLRLLLRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xa555,0x8625,0x9cbd,0x1fb8,0x1276,0x7040,0x27d7⟩,Move.read,
  (Bits.readTree 12 0x2ae1c1204c61a800000061a800000023f83c4181a02c61a800000061a8000000002200493e16d8c454702c07061054000006105405db43f48504bc324ac61378000006137813724002200249f172ec2f98a1c6122d504000002d5040951e10270c350082a20ac9c000000ac9c038af8457c30d4021a7828e000000028e0010d5400114008646b39e8c350086f208391800000839181ee90523630d4021ece1db08000001db0805be8150f8c350087f4070760000007076013fa80045001c3a280a0001cfdad68e30d40221361b156000001b1560467815d48c350088a3867a600000067a600eaf80045001b152d87830d40223461941a000001941a033c416750c34f888750676a800000676a80f9500045001a82ada7430d402229819c240000019c2403e3016920c35008904864a080000064a080db800045001a39adb9c30d3c221c61a154000001a1540447016d68c350088ad8660b800000660b80f3d80045001a14adbc830d402220819ac80000019ac803fc616fe0c3500886e06604800000660480f78800450019fca80a0001a08a8156001a212820c001a52282c2001ab3ada6a30d402268c17e640000017e640283816c48c3500893405ea28000005ea280967800450019d82db1630d402269a1791000000179100258c16d68c350089ca05df18000005df180961800450019a7280a00019bfadb7e30d3c226201677400000167740174416e18c34f889da058a280000058a2804f5000450019762dbea30d3e228021664400000166440188a17038c35008a8c05af58000005af5807c800045001945280a000195da815600198eadc6430d4022906160fe00000160fe015d2171d0c35008a9c857b380000057b38053e80045001914adc9e30d402296a14e1a0000014e1a006d6001140063f0b7480c35008a998525d800000525d8012485da030d4022b4a1434e000001434e000b80011400626aa028000632ea06c40064b4a12240067c2a205c006ddca24a0007a12a277800927cb7888c35008b0784f848000004f848000005f5230d4022e1e1399000000139900000000114006020b8138c35008c1784c210000004c2100000000450017a6ae2d830d40234721273800000127380000019738c35008ddb047740000004774000000004500161fa80a00016e32e7e630d4023d2810c680000010c68000001ba38c350090f703e420000003e4200000000450013d6280a000155caf0ba30d4025bfc0d814000000d814000001c1d0c35009a5002c738000002c738000000045000f42280a000124faf00a30d4027252089f200000089f2000001c2d0c35009ee401c288000001c28800000703630d4027fa805cca0000005cca0000000114001e84a028000249ebbe80c3500a0bd011fb00000011fb0000006f5030d40285b4031120000003112000000011400124ebbf18c3500a2380090d000000090d0000006f9a30d40289ba0187000000018700000000114000926bbed0c3500a33a803b9000000036b0000006fa030d4028ca8006ac000000066c000001e8f186a01486f002f0000000018c00000000890000c35013f000186501f500030d5036100061a504cd000c35506ef00186a50d550030d4521f20061a85235a00c3505)⟩
def crest225RLLRLLLRLRRRList : ℕ → Entry := fun _ => crest225RLLRLLLRLRRRPage0
def crest225RLLRLLLRLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLRLRRRList crest225RLLRLLLRLRRRTree _ (by decide +kernel)
theorem crest225RLLRLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRRR
theorem crest225RLLRLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLRR
theorem crest225RLLRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRLR
def crest225RLLRLLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x3794,0xfa7a,0x17705,0x88b,260,0x8b5f,0x29db⟩,Move.read,
  (Bits.readTree 8 0x16ae2066b630d400000030d4000000107a208220186a000000186a0004cf000790124f85a03383a4a0c350000000c35002710057c2b8481516e30d400000030d400d6b00010c0124f8b0fc2fcb8187102dd30000002dd300e08e10aa186a0101c7186a000000186a00cf8b0af90c35008f6808a218000008a218481f067c461a7c4a3c43621000000362100b4f4352230d402533817c820000017c82038f200112006acebb3b186a012b6c0aed8000000aed8012a70df30c35009593850bf80000050bf805078004480192d2809f0019f0a8154001b77281ae801e84a820900249f2f26061a804a4dc25be80000025be800f043b3030d402533c121be00000121be003a400112005e9abe54186a01275d0878500000087850000000089002dc65830c61a804a3481fa94000001fa9400000237d186a0129860759e000000759e000000008a0027ac50140002ab95975461a80494a81943800000194380000028711869f12a00050ac00000050ac000000008a001e845014000249f5c9e461a80492780f958000000f958000003213186a012c6802bfd0000002bfd000000008a00124f5c55461a804d9b4060880000006088000003182186a013c3f00bfa0000000bfa000000c67061a804fb58017cc00000017cc000003234186a0144f50038f00000001f9000000008a0001865014000030d501f600061a502ac000c355041800186a5090f0030d450e010061a850f5800c3505)⟩
def crest225RLLRLLLRRLLPage1 : Entry := .page
  ⟨⟨1,0x1f40,0x3bc7,0xf39c,0x15a95,0x170e,0x6a5,0x81a4,0x3186⟩,Move.read,
  (Bits.readTree 9 0x348b80000061a800000061a8000000249fa06e8630d400000030d4000000000f20249f0b1884c21c2da4c606740000860674164b83dd0ab34064c08c288800000c28882b760004380493e2f1a0bcac062ec0ade8000000ade8034a70526861a803ebc861a800000061a803137430f230d402240c1f584000001f5840bd961b6a186a011c160c24a000000c24a01dd60e870c35008e85057a380000057a3808428775061a804703c288b400000288b4020200022400c969404f800cf85407cc00dbb940aa000f42540d740124f97d6830d4022b581258c000001258c001a6106b0c35008c49044af00000044af00000000450016e32c63c30d4022b460f204000000f2040000000114005572b3f20c33d88d9e8322c000000322b800000638830d4022eb20a70c000000a70c0000000114003d08a028000493ebb308c350090178213700000021370000006c4030d402517c05c8a0000005c8a000000011400249ebb218c350099f30114a000000114a0000006d8e30d40267d402c7c0000002c7c000000011400124ebae60c35009c640062700000006270000006bd030d40277f800c380000000c38000001afc0c35009ebe8018580000001858000004ef9186a0143b3000020000000000000000008b0000c350141000186501f700030d502ad00061a50419000c355058500186a509120030d450d4f0061a850eb500c3505)⟩
def crest225RLLRLLLRRLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLLRRLLPage1)
    [crest225RLLRLLLRRLLPage0]
def crest225RLLRLLLRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010031513)
def crest225RLLRLLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLLRRLLList crest225RLLRLLLRRLLTree _ (by decide +kernel)
def crest225RLLRLLLRRLRPage0 : Entry := .page
  ⟨⟨1,0x55f0,573,0x12a8b,0x19173,0xf71,1,0x8bec,0x31d9⟩,Move.read,
  (Bits.readTree 8 0x416b000000c350000000c3500000005d9f000870c34e800000c34e800000003c00aae62f0da8427e8c350000000c3500000007d5987c7c0c350000000c350011288003c007a122808e00927c2c5a784e9b061a800000061a801472426f2a222e030d400000030d400d29a1568f17cdc186a000000186a00654300079007a125011e00927c5b8408b0fb8c350000000c3500475d877c60eb835cc4615a800000615a82dc202cf186a01022b1024000000102400452e0cf461a804373c35618000003561809fb4350186a0105b80c03e000000c03e01e27000860033e1501380036ee501ea003d095029b00493e5db461a083f7042b09c000002b09c050f8381185aa0f8200914800000091480000000086002dc65f10617d83c59021dcc0000021dcc000002258c30f0819d03ee88000003ee880000000438013d62809c80155cacbc1864b10089074080000007408000000a9230ccc204e40d48c000000d48c000000010e004322b654618a441b60168800000016880000000021c007a11407b400927d7a20c34c084db023fa80000023fa8000004ee8c33808a988191200000019120000000044000927ac22c61a804e664095080000009508000002a6030d40228840342c000000342c000000011200124ebf321864610eba00cea0000000cea000000939861a583e610018f800000018f800000248d186a0161560030400000001b7000000008a0001865014000030d501f500061a5035f000c35504c600186a509a80030d450d140061a850f0300c3505)⟩
def crest225RLLRLLLRRLRList : ℕ → Entry := fun _ => crest225RLLRLLLRRLRPage0
def crest225RLLRLLLRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLLRRLRList crest225RLLRLLLRRLRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] 0 0xe7b = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] 0 0xe7b = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRLR
def crest225RLLRLLLRRRLLLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x1be7,0x11414,0x19797,0xd60,0,0x7f21,0x313a⟩,Move.read,
  (Bits.readTree 10 0x800800000186a000000186a0000000c34500000186a000000186a0000000d0c400b9a186a000000186a0000000d8f1018b4186a000000186a0000000007801312d5011c013d62501c00155cc5e44e03977186a000000186a0000000f7a506166186a000000186a00000000078010c8e5888505e148c350000000c35000bb98003c807a12280e080927c2cd3884427061a800000061a80138802a3321ab1230d400000030d4011378000f20124f8b0285e0dc3cd2c5d45c000005d45c17c7c3aa0c35007d458afde000000afde04412057c0c35009226085a300000085a302a8d05c10c3500937f06d798000006d798111e80044001cfdae2e8c350095740644e000000644e00b99864d8c350094ca85eb10000005eb1008ce80044001ab3ae5c8c350092cf05870000000587000540869e8c350093b3054c180000054c1802ea86ad8c350092fc85227800000522780180800440018cba809e00192d280f80019f0a81ac001b7728260001e84a82b980249f2eba8c3500921a04f800000004f800000006e68c3500932884e638000004e6380000000440018082f138c3500942784d450000004d450000007418c3500952204c268000004c268000000044001744a809e0017a6af700c3500960d04b060000004b060000007a08c350096f3049e600000049e600000000440016812fd10c350097cb848c500000048c5000000401861a804c4c823d180000023d18000000022400adf1404f400b0fd40a9400b71960d630d4026566119fa00000119fa0000010d5186a01342a08ab50000008ab500000000890029f558798c350098f10431a000000431a00000000448014992c72c61a804d0a020648000002064800000255e30d4026c400f9d6000000f9d60000000112004c4aa027c004f58a06ba005572b39f186a0137b30783800000078380000009c90c34e098fa039758000003975800000004480118c2d38861a804c7801a81c000001a81c00000002240086456e3c30d40264ba0c096000000c0960000019d4186a0132a3056ac00000056ac0000000089001b775013e001e845035d00249f5dd88c350094ae022348000002234800000497a30d4024dea05e760000005e76000000011400249eb6cf8c350094ba00c5e8000000c5e8000005b4a30d4026ba8018ec00000018ec0000016d30c35009dd08032000000003200000005b4e30d4027cd40064400000006440000016d38c35009fe5000c780000000c780000045cc186a0144e0000020000000000000000008b000061501410000c3501f7000186502ad00030d5036300061a50419000c355058400186a512370030d4518890061a8519d300c3505)⟩
def crest225RLLRLLLRRRLLLLList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLLLLPage0
def crest225RLLRLLLRRRLLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLRRRLLLLList crest225RLLRLLLRRRLLLLTree _ (by decide +kernel)
def crest225RLLRLLLRRRLLLRPage0 : Entry := .page
  ⟨⟨1,0,0xa043,0x5b32,0x5bcc,0x1cad,8,0x6dcf,0x2ad6⟩,Move.read,
  (Bits.readTree 11 0x7703169e300000169e30000009b60cf220d5022e39c000002e39c03e800010e0249f0b04a1d47e173d429f260000029f26034801d32235d8199442ee10000002ee100be02001100124f8b6e116ff40e1f0165c600000165c60738d0da50c3500845b8b5d0800000b5d08666d042e830d4021df21c8f6000001c8f60826c12ed0c350087c90670580000067058194f84d6c30d40220b0182ca00000182ca057b000114006aceb3ea0c3500887685d030000005d03013b2050ee30d3c2218e16abc0000016abc04a820011400663ab4720c350088ae057748000005774810b68525430d40224fe14dd40000014dd4035e014eb8c3500890c8564b800000564b810c08004500189aa80a00018cba80fb00192d281b10019f0a8267001b77282c2001e84a831c80249f2d43430d40223d414e440000014e4403a9a15150c3500893a85056000000505600c0a800450018392d44030d40226ca1330000000133000230215478c350089b385040000000504000c90800450017efad49430d402286012f760000012f76021bc152e0c35008a3c84bc88000004bc880844800450017bea80a00017d7281560018082d52430d4022820125c400000125c4019dc15510c35008a31048838000004883805ca0004500178e2d5be30d402287c1214e000001214e0176c15740c35008a46046d100000046d10048e0004500175d280a0001775ad60430d402298e117ca00000117ca00fa015878c35008a95044f900000044f9003250004500172c2d68c30d40229c810fec0000010fec0095a15b00c35008a940431f000000431f001b0000450016fb280a0001713a8156001744a82c20017a6ad6d030d4022ae61068000000106800025e15d88c35008ae30409d800000409d80004800450016b22d82c30d4022ba81005c000001005c0000016158c35008b8d83f8d8000003f8d8000000045001650280a00016812d8b430d4022f9e0fa3c000000fa3c0000016770c35008c6103d980000003d9800000000450015be280a000161fa820c0016e32da9c30d40234900ee68000000ee680000017580c35008de10398b000000398b00000000450014992dee830d4023e580d720000000d7200000000114004f58a03ec005572b95c8c35009101031858000003185800000661030d4025f2c0b5be000000b5be0000000114004322b94f8c35009c0b0266180000026618000000045000f42280fb00124fae5e630d4027b660834800000083480000019728c35009fc101c810000001c810000000045000aae2e58230d40282f606112000000611200000194b8c3500a18a813e200000013e200000000450007a1280a0000927ae57c30d4028aaa044d000000044d000000195e0c3500a2d800ed10000000ed100000000450005572e57230d4028bfa031a400000031a40000019598c3500a321009fe80000009fe80000000450003d0280a0000493ae55230d4028d1401e380000001e3800000194a8c3500a37a0051900000005190000000045000249ae4c430d4028fde00a6e0000000a6e0000019500c3500a40880154000000014d800000489b186a014ac5000020000000000000000008b0000c350141000186501f700030d5036300061a5063b000c355091300186a51b8f0030d4522a90061a85241100c3505)⟩
def crest225RLLRLLLRRRLLLRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLLLRPage0
def crest225RLLRLLLRRRLLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRRRLLLRList crest225RLLRLLLRRRLLLRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLLR
def crest225RLLRLLLRRRLLRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0xa50,0x121cb,0x19fb3,0x12fb,0,0x881e,0x357e⟩,Move.read,
  (Bits.readTree 8 0x7c0500000186a000000186a0000000bdee00000186a000000186a0000000ccb200003186a000000186a00000000078013d625011c0155cc5fa260187f186a000000186a000000089bb852d18c29f000000c29f014c20003c807a122808e80927c2cd2185ac5461a800000061a801388029a501e0ba30d400000030d4013ee2000f20124f8b178b85b85bd98bf58000000bf5804e418593185c40e1b614415000001441505eee0f1a30d402217a1f4fe000001f4fe084da115230d4023ca41972e000001972e039ca11e630d4022efa16c920000016c920253a001100067c2a0278006ddca03de007a12a054400927cb34030d40233cc14d620000014d62010c613ae30d4022be613bf80000013bf80089c00110005e9ab41230d402203a12a920000012a9200000153030d40231561217a000001217a000000011000587ea0278005b8cb65a30d40241001184c000001184c00000179230d4024f8610f120000010f120000000110005264b8d830d4025c4c105c200000105c2000001a2e30d40267aa0fc64000000fc640000000110004c4aa0278004f58a0548005572bb9230d40270fc0f2ee000000f2ee000001d0c30d40278860e966000000e9660000000110004630bd0630d402517c0d696000000d6960000000110004322b05f186a01331c0626300000062630000009450c35009d6c02ca50000002ca50000000044800dbba809f000f42281ad00124fad45c61a804fa8c13f7c0000013f7c00000305c30d4027c8408c3a0000008c3a0000000112002ab8bbdb186a01364103b7e0000003b7e00000082dc61a804a8e00c18c000000c18c0000000228003d09404fc00493d67c9186a011c2b024e800000024e8000000b00461a804287805ccc0000005ccc000000022800249d6b70186a01105800c650000000c65000000add061a80475f4018d800000018d8000002b80186a0138700031100000001c7000000008a0001865014000030d501f600061a50362000c355063700186a50f5d0030d4512dd0061a85142700c3505)⟩
def crest225RLLRLLLRRRLLRLList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLLRLPage0
def crest225RLLRLLLRRRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLRRRLLRLList crest225RLLRLLLRRRLLRLTree _ (by decide +kernel)
def crest225RLLRLLLRRRLLRRLLLPage0 : Entry := .page
  ⟨⟨1,0,0xad4f,0x626d,0x5bd3,0x1afe,0x1654,0x7068,0x2af6⟩,Move.read,
  (Bits.readTree 11 0x7e683f290be20800000be20800000473504f3e0b847800000b847800000003c00927c2ca688a1803a508b22d000000b22d00fa007eb0972f055be8c350000000c35002f200004400493e2d5785b334383fc5f87c000005f87c1d674356230d401f52030d400000030d401c09c1e7c186a010ec111320000001132006c47088d061a804405c3882000000388200fb10242c186a0111760d24f000000d24f035af093c461a7c446782fc28000002fc280a1b80022800c9694050000cf85407d800dbb940aac00f42540d800124f96606186a0112870b88d000000b88d024ad098e061a8044da02ba18000002ba18074cc0022800c04166c3186a0113680a78d000000a78d0187809ccc61a80451782903c000002903c058c82778186a01145b09fdd0000009fdd012fe0008a002e2750140002e89501f6002f4d59e9061a80452bc26edc0000026edc03f4027fd186a0114c909a670000009a6700f060a01061a8045494260b800000260b8035040022800b4cd4050000b591683f186a0114c10963c000000963c00ba80a12461a80454cc250e400000250e4028900022800b3456860186a01156f092970000009297008f90a20061a80455f424230000002423001d280022800b1bd4050000b28140ab000b4096894186a0115be08ed90000008ed9006050a2c461a804576c2336c000002336c0118c0022800b03968c1186a01162b08b040000008b04002ee0a37061a80459802263400000226340077c0022800aeb14050000af756918186a011610087870000008787000150a4a061a8045a1c21b880000021b88000000022800ad2d693f186a0116cd085d800000085d8000030008a002b1a501f6002b7c504ce002c3f509c8002dc65a60861a8045d1c212d800000212d80000029b3186a011803083930000008393000000008a002a575a82c61a80460e8209e400000209e4000002a37186a01190b081560000008156000000008a002993501400029f55a9e461a80465841fd20000001fd20000002ae3186a011ad007cff0000007cff000000008a00286f501400029325aed461a8046c381eb1c000001eb1c000002c46186a011c30078830000007883000000008a0026e85b2b461a80476081d150000001d1500000000228009895407d8009eb1418e800aae56df9186a011f7306fc10000006fc1000000bdec61a80484b41aca0000001aca00000000228008c6170a2186a01238c062dd00000062dd000000008a0021915d06461a8049db8165b400000165b400000340f186a0134be050460000005046000000008a001b7750140001e845036200249f5ce0061a804e2a8100ac00000100ac0000033ed186a013cf3033f300000033f3000000cf4861a804f9b00a91c000000a91c0000000228003d094050000493d73b8186a013fa20203d000000203d000000ce2861a8050368058080000005808000000022800249d7324186a0142e300b7e0000000b7e000000ce6061a8050c7001624000000162400000345d186a0146450056200000002b8000000008a0001865014000030d501f600061a50362000c355058400186a51cfa0030d45213b0061a8522a300c3505)⟩
def crest225RLLRLLLRRRLLRRLLLList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLLRRLLLPage0
def crest225RLLRLLLRRRLLRRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x40646,0x4146f),(0x30a2,0x30f9),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRRRLLRRLLLList crest225RLLRLLLRRRLLRRLLLTree _ (by decide +kernel)
def crest225RLLRLLLRRRLLRRLLRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x2fb5,0xfe80,0x184c6,0x1647,0,0x7d5f,0x380c⟩,Move.read,
  (Bits.readTree 9 0x3a7a000000c350000000c3500000006467800000c350000000c35000000077b6800000c350000000c350000000003c009eb12808e00aae62cc8d40588061a800000061a8000000001e40493e16c4140610724c180a400000180a4065900eac2be86180ca307c600000307c60a65a0010e0124f8ba382f9ea182a82c684000002c6840fb1e15d5186a00f277186a000000186a00e6820ee88c350093ba08c7a8000008c7a84940045c230d402646021344000002134411e6811ae0c3500992586854000000685401dc200045001ab3ac85230d40265ec1816000000181600639012a08c3500998d85b4c8000005b4c8154d84b6830d40263de1611c000001611c04e160011400632ea02800064b4a03ec0067c2a06c4006ddca082e007a12a099800927cb31b8c350098a0055a980000055a98121e04d6a30d402602414b940000014b940420c00114006020b39a8c3500976a8502b000000502b00ee684f4c30d4025990133f200000133f20330000114005d12a0280005e9ab4110c3500958104a268000004a2680ae98515c30d402532e11e420000011e420252000114005a04b4640c350092208423e000000423e005a18004500161fa80fb0016e32d40430d40243660f586000000f5860076215c08c3500904b03a100000003a1000000000450014992da0a30d4023eaa0da30000000da300000000114004f58a03ec005572b8360c35008e8002f378000002f37800000743a30d402357a0981400000098140000000114003d08a028000493eb04a461a804763c0e850000000e8500000020788c3500939a0142480000014248000000045800927ac133186a012fad01db70000001db7000000823630d4026638028600000002860000000011600124eb05a861a804db3003b040000003b040000020978c35009c2f8050e000000050e0000000045800249ac0ff186a013ad80052b000000052b000000823e30d40278160051e000000051e000001e98186a0140970029f000000016000000000890000c350140000186501f700030d5036500061a504d3000c355064100186a50ec90030d4514750061a8515da00c3505)⟩
def crest225RLLRLLLRRRLLRRLLRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLLRRLLRPage0
def crest225RLLRLLLRRRLLRRLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x4146f,0x42298),(0x30a2,0x30f9),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRRRLLRRLLRList crest225RLLRLLLRRRLLRRLLRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x40646,0x42298),(0x30a2,0x30f9),(0x49b3,0x4bce)] := by
  refine Covers.join 1 0x4146f ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe2e),(0x40646,0x42298),(0x30a2,0x30f9),(0x49b3,0x4bce)] 1 0x4146f = ![(0xde2,0xe2e),(0x40646,0x4146f),(0x30a2,0x30f9),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLRRLLL
  · rw [show Tree.upper ![(0xde2,0xe2e),(0x40646,0x42298),(0x30a2,0x30f9),(0x49b3,0x4bce)] 1 0x4146f = ![(0xde2,0xe2e),(0x4146f,0x42298),(0x30a2,0x30f9),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLRRLLR
def crest225RLLRLLLRRRLLRRLRPage0 : Entry := .page
  ⟨⟨1,0x7d00,656,0x1240a,0x1a441,0x1a1a,2,0x7e39,0x3d89⟩,Move.read,
  (Bits.readTree 10 0xe6f60000030d400000030d4000000174820000030d400000030d4000000199f00000030d400000030d4000000000f0027ac4a023802ab98b1089012ce186a000000186a000000000790124f858e134ef186a0186a000000186a004e200be2963e120a030b9c0000030b9c1786c001060124f8b808b74906b808c29c000000c29c0556d8604185430e73d1866500000186650b1410ec430d4022f4e211f800000211f80b580108a30d40250f21a6c0000001a6c006002111830d4023ed01788e000001788e048d8001100067c2a0278006ddca03de007a12a054400927cb26430d40251ce1561a000001561a0316212ba30d4023c18142540000014254026dc00110005e9ab33630d402328413052000001305201d2e139c30d342195a11e300000011e30012b40011000587ea0278005b8cb43230c962163e106e800000106e800002151c30cca21ee20fe02000000fe020000000110005264b60230d12220bc0f4e4000000f4e400000174030d4023a5e0ec86000000ec860000000110004c4aa0278004f58a0548005572b8e830d402735c0e462000000e462000001aba30d402ae880dc20000000dc200000000110004630bb2630d4027c3c0cc08000000cc080000000110004322bf1a30d402d1420bac4000000bac400000114c186a016761052fc00000052fc0000000089001b775013d001e845035900249f59bc8c3500b259024768000002476800000593461a80588500fd30000000fd3000000002240055716c9c30d3e2b95e066720000006672000001eed186a014ccf02c110000002c110000000089000f425013e00124f5968861a804ac94085740000008574000003074186a0104f0015cf00000015cf000000008a0009275c02461a804e33802de80000002de800000301a186a0168cb005b600000005b6000000c08c61a805983000b580000000b5800000315030d402cc68002ee00000002e400000172b186a01654a000e3000000007d00000000890000615013e0000c3501f4000186502aa00030d5036000061a504cc000c35507a000186a510c50030d4514450061a8515a400c3505)⟩
def crest225RLLRLLLRRRLLRRLRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLLRRLRPage0
def crest225RLLRLLLRRRLLRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x40646,0x42298),(0x30f9,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRRRLLRRLRList crest225RLLRLLLRRRLLRRLRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] := by
  refine Covers.join 2 0x30f9 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe2e),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] 2 0x30f9 = ![(0xde2,0xe2e),(0x40646,0x42298),(0x30a2,0x30f9),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLRRLL
  · rw [show Tree.upper ![(0xde2,0xe2e),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] 2 0x30f9 = ![(0xde2,0xe2e),(0x40646,0x42298),(0x30f9,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLRRLR
def crest225RLLRLLLRRRLLRRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x61a,0x1222b,0x1992b,0x17ff,0,0x7ebe,0x3b5a⟩,Move.read,
  (Bits.readTree 10 0xe9f40000030d400000030d40000001766e0000030d400000030d400000019c340000030d400000030d4000000000f0027ac4a023802ab98b0b8a059b5186a000000186a000295000790124f859aa0078a10c350000000c350027100645290c2c25861a800000061a80304b4002040249f16c816e560e020186a000000186a00ac360aaa3086c1c2222687e000002687e0b4861c7c61a804506041330000004133016a84212c61a804b9b4352c400000352c40c9b0213461a8046e302d7fc000002d7fc07bd00022000cf85404f000dbb9407bc00f42540a880124f963d461a80490b82953c000002953c04de0249c61a804770c26e9c0000026e9c0393c0022000bd3565a861a8046bb824c880000024c88027e0268061a804470c22720000002272000f9c0022000b0fd404f000b71967d461a8043fa8209bc00000209bc000002a3061a8047a581f928000001f928000000022000a4c96cb061a804b2ec1e864000001e864000002f6061a804ea581d77c000001d77c0000000220009895404f0009eb140a9000aae5726861a8052cbc1c73c000001c73c00000351c61a8052ddc1b710000001b7100000000220008c61770061a8053a3419780000001978000000002200086457db061a8055548175bc00000175bc00000225230d402adda0a504000000a50400000001120036eea027a003d08a06b200493eb365186a015bfd0484c000000484c000000b0f0c3500aa8401f3c8000001f3c8000000044800aae2e18c61a804be340b5d0000000b5d0000000022400493d64af186a013016017f100000017f1000000bc3861a8052c7c02edc0000002edc000002f1e186a01674d005d800000005d8000000b88c61a805a25000ba40000000ba40000032b030d402d9c40032400000003060000017801869f1672502839000000000700000000890000615013e0000c3501f4000186502aa00030d5036000061a50416000c355063500186a50f5a0030d4512da0061a85142c00c3505)⟩
def crest225RLLRLLLRRRLLRRRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLLRRRPage0
def crest225RLLRLLLRRRLLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xe2e,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRRRLLRRRList crest225RLLRLLLRRRLLRRRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xe2e ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xe2e = ![(0xde2,0xe2e),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLRRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xe2e = ![(0xe2e,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLRRR
theorem crest225RLLRLLLRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLRR
theorem crest225RLLRLLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLLR
def crest225RLLRLLLRRRLRLLLPage0 : Entry := .page
  ⟨⟨1,0,0x8d98,0xa6af,0xd4c0,0x2551,0x17d4,0x72ed,0x2da6⟩,Move.read,
  (Bits.readTree 9 0x1d2ee03f0c30d400000030d4000000171111d9061e3186a000000186a000000000850124f85e501270a09fd6186a000000186a003edf09290a6150604c8c350000000c350033628004480493e2ef9c5e01837f30614b000000614b01ea2c2262186a010677186a000000186a00d3450ab6c61a80431c04904800000490481b4482ca2186a010e7d0f27e000000f27e03b520008a0039fb5bb7461a8043fa8369f000000369f00ada42ffc186a0110a90cd64000000cd640245b0008a0035675c5a861a80447003272c000003272c08e1431f11869f111de0bf3d000000bf3d01bf70008a00331d5c94461a8044c482da0c000002da0c0580832ee186a0113230ad3a000000ad3a00f2b0008a0031975014000325a502ac0033e1504180036ee50584003d095063a00493e5ccc061a804501427a1c0000027a1c0134c3479186a0115c80961c000000961c000000008a002f4d5d56c61a8046558239180000023918000000022800b71978ac186a011c320850d000000850d000000f14061a8047e541eeb8000001eeb80000000228009eb14050000aae57df2186a012aa206b850000006b85000000f72461a804d23c1628800000162880000000228007a114050000927d7da4186a01396f044730000004473000000f54861a804f6a00bee0000000bee0000000022800493d7dbb186a014179022d300000022d3000000f65061a8050a7c05ef00000005ef0000000022800249d7d2a186a0144ce00c6a0000000c6a000000f62461a80515880181c000000181c000003e5f186a01494400500000000029e000000008a0001865014000030d501f600061a50362000c35504ce00186a509c80030d4510e30061a85124c00c3505)⟩
def crest225RLLRLLLRRRLRLLLList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLRLLLPage0
def crest225RLLRLLLRRRLRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLRRRLRLLLList crest225RLLRLLLRRRLRLLLTree _ (by decide +kernel)
def crest225RLLRLLLRRRLRLLRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x45a6,0xea68,0x161fb,0x1659,24,0x764d,0x363b⟩,Move.read,
  (Bits.readTree 11 0x77cb00000186a000000186a0000000f226001cf186a000000186a000000000780155cc59c67813e00c350000000c350000000003c80927c2ceb1452f07556186a000000186a005c8008db1650b08f4e17b9c0000017b9c032580cc015ff80c9761864f000001864f0938700088007a125013c00927c591f0b69006d308c253800000c25385247054a06089c356bc61a800000061a802aa98002240155cd77c830d4021b90304f800000304f81b44211f48c350093e68984280000098428545084c6e30d4024c86208d600000208d60d8f0138b8c350094950725000000072500248980045001c3a280a0001cfdad06e30d40252901b4f6000001b4f60856a14548c3500953686851000000685101e3700045001b152d21230d40255f018a440000018a44068e414e30c350095df061c380000061c381a140541a30d402581617fc00000017fc0063d400114006884a0280006948a03ec006aceb52a8c3500962305e8b8000005e8b818418553630d40257cc17316000001731605c8c001140066feb5718c350095be05b438000005b43816458564c30d40255b8166620000016662054ec00114006576a028000663ab5b60c35009529858020000005802014410577230d40253fc15aa20000015aa204e00001140063f0b5ff8c350094a58552f000000552f012a10589230d402518414e0c0000014e0c046060011400626aa028000632ea05580064b4a0b080067c2a1224006ddca1668007a12a17d200927cb6440c350093dd051a300000051a30102f859c230d4024f3414224000001422403e88001140060e4b68c8c3500930e04e708000004e7080e0885ae830d4024c001352a000001352a035a600114005f5ca0280006020b6d10c3500922e04ac68000004ac680be205c8630d40245e811f500000011f500276800114005d12a0280005e9ab74b0c35008f670417f000000417f004540603430d4023a640f2b8000000f2b8000000011400587ea0280005b8cb8de0c35008e208395680000039568000006b7030d402380c0d4fa000000d4fa0000000114004f58a0280005572bd018c35008d4b82e538000002e5380000045b2186a01184504a690000004a69000000008b001e845014100249f58be230d4023fa807376000000737600000116a461a8049f180a0f4000000a0f4000000022c00493d62fc8c3500970d00ec60000000ec600000045dd186a013136014190000001419000000008b00092758b1230d4026ae6014f000000014f0000001175c61a804de4c0159000000015040000022ee8c35009c4200158000000014e000000460e186a0138b8001e000000001e00000008c1830d40271b20027e000000027e0000000116000124b866213a970000400000000000000000079000061501e70000c35029e0001865035500030d5040c00061a5057a000c35506e800186a50f710030d451cf00061a851f0b00c3505)⟩
def crest225RLLRLLLRRRLRLLRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLRLLRPage0
def crest225RLLRLLLRRRLRLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xe2e,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLRRRLRLLRList crest225RLLRLLLRRRLRLLRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] := by
  refine Covers.join 0 0xe2e ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] 0 0xe2e = ![(0xde2,0xe2e),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLRLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] 0 0xe2e = ![(0xe2e,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLRLLR
def crest225RLLRLLLRRRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x9caf,0x5a39,0x5726,0x2293,379,0x6659,0x3243⟩,Move.read,
  (Bits.readTree 10 0x3ae80b46a000000b46a00000052004e80014068bad7800000bad7800000004400927c2cb50735805dab0a8b7800000a8b780d20045b845e182fe64613e800000613e81cf4c002240249f171da2e1501c7362df38000002df380ebbc1ce9186a0109741516400000151640b33b08d5861a8043ba036ea80000036ea80f0d82858186a010ecc0ce3d000000ce3d034f80a47461a8043e7c2f6f4000002f6f40aa680022800d59d69e1186a01108d0ad2c000000ad2c01f810ac3461a804455c29918000002991806c302b79186a01120309fa50000009fa5016b30008a0031975014000325a501f60033e1503620036ee50418003d09504cd00493e5afdc61a8044b4c26fb00000026fb0050742ca3186a0111d809b730000009b73014a20008a0030725b25861a8044af0251140000025114039a02cde186a0112d609084000000908400b830008a002fae501400030105b47061a8044c682347c000002347c024342d50186a01138e089b100000089b1006760008a002eeb5b4b061a80453b820e480000020e48006cc0022800ba25407d800bd356dd2186a01155e080460000008046000000b95c61a80459fc1f938000001f938000000022800b4096eb0186a0117f507a9b0000007a9b000000008a002c3f501f6002dc65bfd061a80466a01daa0000001daa000000314b186a011b68072bf00000072bf000000008a0029325c8ac61a80479381ad60000001ad600000000228009eb1407d800aae57551186a0121c2063120000006312000000e3b461a80495d416aa80000016aa800000002280086457889186a01335804c520000004c52000000008a001e84501f600249f5e15c61a804ef940ed1c000000ed1c0000038a1186a01411c030760000003076000000e25861a8050b2809d180000009d180000000228003d094050000493d7886186a01444201ddf0000001ddf000000e19461a80517100515c000000515c000000022800249d78ad186a01470700ee60000000ee6000000e26861a8051e58028380000002838000000022800124d7867186a0148b6005240000000524000000e27061a805240c00ae40000000a7c000003929186a014a7d002400000000126000000008a0000c350140000186501f600030d5036200061a504ce000c35506f000186a512500030d4517fe0061a85196700c3505)⟩
def crest225RLLRLLLRRRLRLRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLRLRPage0
def crest225RLLRLLLRRRLRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRRRLRLRList crest225RLLRLLLRRRLRLRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLRLR
def crest225RLLRLLLRRRLRRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x5be,0x122fb,0x1a0b7,0x18c2,0,0x7db6,0x3b3e⟩,Move.read,
  (Bits.readTree 10 0xe5be0000030d400000030d400000017a1c0000030d400000030d40000001b81a0000630d400000030d4000000000f0027ac4a023802ab98b1164025af186a000000186a000000000790124f85d11339e186a0186a000000186a004e200de14a490d4631860100000186010c21d0008400927c5e105beb02e0986097800000609782ace03800c31b06abf0c2b1800000c2b185a9684608c350088c787d9d8000007d9d824da05098c350095bf8675e000000675e012c605240c350089a305a410000005a41009f7800440019f0a809e001b77280f8001e84a815180249f2d860c35008baa852cd80000052cd8051605a88c3500885004e738000004e7380300800440017a6adce8c34e084bf04a5d8000004a5d8011206058c35008539047358000004735800000004400161fa809e0016e32e570c35008cfe8451180000045118000006ae8c350094a3842e980000042e980000000440014992f0b0c35009be6040b980000040b98000007678c3500a12c83e650000003e650000000044001312a809e0013d62815200155caf848c3500961203a260000003a2600000042c861a804eb8c1ac90000001ac900000000224008645654630d4028f9a0c3aa000000c3aa0000014b8186a0145a50578f000000578f0000000089001b775013e001e84502a700249f5bad0c3500a1f9826de00000026de0000006af061a805055411080000001108000000002240055717e4c30d402770c074f600000074f600000128b8c350097c201832000000183200000000450007a12809f800927ad6ee30c1020e4a0317a000000317a0000017888c35007fe18060f800000060f8000005e3030d4022e0200c240000000c2400000178f0c3500915d8018480000001848000005e2e30d402515c003080000000308000001869e11eab00002000000000000000000790000615012f0000c3501e50001865029b00030d5035100061a50407000c35506dc00186a50f4f0030d4512d00061a85143000c3505)⟩
def crest225RLLRLLLRRRLRRLList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLRRLPage0
def crest225RLLRLLLRRRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLRRRLRRLList crest225RLLRLLLRRRLRRLTree _ (by decide +kernel)
def crest225RLLRLLLRRRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x93ca,0x6513,0x65b1,0x2576,974,0x6776,0x36c8⟩,Move.read,
  (Bits.readTree 11 0x14a708f7716c0f0000016c0f000000af90a7310283c176880000017688036b0000880124f8593f0e7a40a89615dd70000015dd703e80089208f9f067c50bc37800000bc37834630004480493e2f24c5f2e8332dc589b000000589b01c3b83dc430d40204782b49a000002b49a184c0125c0c35008659077ba00000077ba02d678522a30d4021bf418d760000018d76069a815c10c3500875c05bc70000005bc70159b0597c30d3e21ec616068000001606804cd4169f8c350087d7054610000005461010ab800450018cba80a000192d280fb0019f0a8156001b77281b1001e84a820b80249f2dbd230d402204c14d100000014d100409817318c350087d0851a380000051a380f0a000450018392dc9c30d402213c139020000013902030a217600c3500882f84d3b8000004d3b80b9d800450017d7280a00018082dd8c30d40222ce12e180000012e18029cc178b0c350088df84ae60000004ae600a6100045001775adf1c30d40222dc1270e000001270e0255a17bb8c3500892a848f980000048f9808d08004500172c2df7230d402242211fc60000011fc601f7c17df0c3500894f04765000000476500791800450016fb280a0001713a8156001744a820c0017a6adfb030d4022568116c600000116c60176018190c3500891b84535000000453500588000450016caae02630d40225fe10e080000010e080107800114005ac8b8318c3500898d0418c000000418c002540616430d40226900ff38000000ff380031400114005940a0280005a04b84b0c35008a6403e358000003e35800008628e30d4022af60f4f8000000f4f800000001140056f8a028000587ea099c005b8cb8d78c35008b6a03b5b8000003b5b800000660830d402315e0e580000000e5800000000114005264b9ea8c35008ddd835b400000035b400000000450013d6280fb00155caee7430d4023d6c0c646000000c646000001d870c3500910402d5d0000002d5d00000000450010c8af71e30d4025aee097be00000097be0000000114003d08a03ec00493ebdaa0c35009c2081d880000001d88000000762e30d4027a1e052000000005200000000011400249ebdc40c3500a04200edc8000000edc80000076ce30d40283e60287a000000287a000000011400124ebd858c3500a21f80548800000054880000076ca30d40289be00a3e0000000a3e000001ec2186a0148e30039500000001e100000000890001865013f00030d501f500061a50361000c35504cd00186a515270030d451a1f0061a851b8800c3505)⟩
def crest225RLLRLLLRRRLRRRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRLRRRPage0
def crest225RLLRLLLRRRLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRRRLRRRList crest225RLLRLLLRRRLRRRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLRRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x3151,0x3200),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLRRR
theorem crest225RLLRLLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLRR
theorem crest225RLLRLLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRLR
def crest225RLLRLLLRRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0xa91e,0x80b7,0x8462,0x16c7,0x20cd,0x75d0,0x25ca⟩,Move.read,
  (Bits.readTree 10 0x2293c14c7061a800000061a8000000304ac234ac61a800000061a8000000001e00493e162c84329022c885ef44000005ef4407d0033244ee7c2ef1c61a800000061a8013b04002200249f169522f2ba1aea43043600000304360b3001888186a010380186a000000186a00b73c0ea18c350087a5080d700000080d701edb0417030d40221601b204000001b2040490611798c350088f10689d000000689d0113f847ce30d3c224501878e000001878e030a6121c0c350089a205f330000005f3300ade800450018cba80a000192d280fb0019f0a8156001b77281b0801e84a820b00249f2ca5030d40224f617d220000017d2202e32129e8c3500898b05cde0000005cde009d6000450018392cb8030d4022546174f000000174f002b48129b8c35008a63056b000000056b0004f2000450017d7280a00018082cafc30d402281e14b4a0000014b4a0062212cf8c35008a598510780000051078004a00045001775acbb830d4022a34140a200000140a20001213008c35008b0204f8a8000004f8a8000300045001713a80a0001744a81560017a6accc030d4022be013bc80000013bc80000413570c35008b1084e618000004e6180005800450016b22cdd430d4022d82136e800000136e80000213988c35008b9584d1e8000004d1e8000080045001650280a00016812ceea30d4022f2a1320400000132040000013da0c35008c1784be48000004be480000000450015eeacfec30d402316412d1a0000012d1a00000141e8c35008c9584aaa0000004aaa000000004500158d280a00015be2815600161fa82c20016e32d11830d40233041283600000128360000014728c35008cdc849728000004972800000004500152bad1fe30d402355c120de00000120de00000001140053eab4c40c35008dea846f880000046f8800000545430d402395e116f000000116f000000001140050dea0280005264b56a8c35008ebc8447e000000447e00000056d230d4023d5a10cf20000010cf20000000114004dd0b5dd8c3500902b040bd80000040bd8000000045001312a80fb0013d6282c200155cada3c30d40244920f8dc000000f8dc00000175c0c350091f603baf8000003baf800000004500118c2e08230d4024a1c0daca000000daca0000000114004322b8ba0c3500982f831a700000031a700000062de30d40272580b23c000000b23c00000001140036eea0280003d08a06c400493eb8b68c35009d9f02755000000275500000062d230d40279b80882400000088240000000114002ab8b8aa0c35009f3881cc90000001cc9000000625830d4027fe405e080000005e080000000114001e84a028000249eb87a8c3500a0ab012150000001215000000624e30d40286d603b880000003b8800000188b8c3500a1d400c058000000c0580000000450003d0280a0000493ae20230d40287be02476000000247600000186f8c3500a21a8062c000000062c0000000045000249ae20a30d40289820124e000000124e0000018798c3500a26d8031300000003130000000045000124ae19c30d4028aa2006460000000642000001e83186a014759002d1000000017b00000000890000c35013f000186502ab00030d5041700061a50639000c355091100186a51daf0030d4522a60061a85240e00c3505)⟩
def crest225RLLRLLLRRRRLLList : ℕ → Entry := fun _ => crest225RLLRLLLRRRRLLPage0
def crest225RLLRLLLRRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLRRRRLLList crest225RLLRLLLRRRRLLTree _ (by decide +kernel)
def crest225RLLRLLLRRRRLRLPage0 : Entry := .page
  ⟨⟨1,0,0x901e,0x9963,0xa3be,0x18cd,0x1ff0,0x79c9,0x2b17⟩,Move.read,
  (Bits.readTree 9 0xabe004720186a000000186a0000000d2ba08e7c186a000000186a000000000780124f85f2a23d7a11a982e9b6000002e9b0044c016de274a418b3230d400000030d400c33c001100124f8b29216f2d0dc4917bca0000017bca0735f0c048c35007bdb8c350000000c35005cd986b7861a80430e0444540000044454187fc3c6030d4021f1e1cd3a000001cd3a06ece10150c350087ef86a900000006a90016448410c30d40223761879e000001879e0427a001140064b4a02800067c2a03ea006ddca0554007a12a06be00927cb0cc8c3500890405df28000005df280e01043c230d4022502164ea00000164ea02a0c00114006020b1108c34f889c1855d600000055d6008520450430d402276e145c000000145c0013aa00114005d12a0280005e9ab16f0c35008a1c04dab0000004dab002198462430d4022b8a12bee0000012bee001c600114005a04b1cd8c35008b1d849690000004969000000481830d4022e9e12100000001210000000001140056f8a028000587ea0558005b8cb2560c35008bd78471380000047138000004a5630d40231541178c000001178c00000001140053eab2c80c35008cc804393000000439300000000450014992cd6e30d402365a104b000000104b00000013fb8c35008e5f83ec18000003ec18000000045001312a80a00013d6281b100155cad14c30d4023f540e904000000e9040000015d08c3500915783546800000354680000000450010c8adb8430d40250800b1c0000000b1c00000000114003d08a03ec00493eb9748c350097108223c800000223c80000064fc30d40267da060180000006018000000011400249eb96f0c35009c320119d800000119d800000654a30d40273f8030420000003042000000011400124eb9140c35009e3a80655800000065580000064ee30d4027ac800cae0000000c860000019670c35009efa001cd00000001aa0000004db8186a0140fb000020000000000000000008b0000c350141000186501f700030d502ad00061a50419000c355058500186a510e50030d4515250061a85168c00c3505)⟩
def crest225RLLRLLLRRRRLRLList : ℕ → Entry := fun _ => crest225RLLRLLLRRRRLRLPage0
def crest225RLLRLLLRRRRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLRLLLRRRRLRLList crest225RLLRLLLRRRRLRLTree _ (by decide +kernel)
def crest225RLLRLLLRRRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xa52f,0x65db,0x5716,0x1dcb,0x171a,0x6da0,0x2fc7⟩,Move.read,
  (Bits.readTree 9 0x51a841f58bdf6800000bdf680000043b38517c8b800800000b800800000003c00927c2cf90873e83a508b1e2000000b1e200fa007c58931105d5d8bf82000000bf8202c140004400493e2e1385e3c8331785ed28000005ed281be68364430d401f51c30d400000030d401bcf61eed186a010d0110504000001050405ab808a3461a8043c2436c840000036c840e0f023f5186a0110f80bfb8000000bfb8028920008a0033e1501400036ee501f5003d09502aa00493e598a861a804479c2bc40000002bc40073f426db186a01131a09f340000009f34011640008a002f4d5a0fc61a8044ce4261780000026178031e0287b186a011459090590000009059006130008a002d025a3c861a8045368225d400000225d4002a82974186a0115b5086ae00000086ae000000008a002b7c50140002c3f502ac002dc65a6e461a8045c54209540000020954000002aea186a01189f07ddd0000007ddd000000008a0029325b02461a8046a441e5e4000001e5e4000002d7e186a011bd7074d300000074d3000000008a002625501400027ac502ac002ab95b8e061a8047b101b18c000001b18c000003176186a0121c90630f000000630f000000008a0021915cadc61a804a78c14d180000014d180000000228007a11407d800927d76a5186a0139d2040900000004090000000d8f861a804fcb40b52c000000b52c000000022800493d76b2186a0142d8020f500000020f5000000da3461a8051178059c400000059c4000000022800249d7629186a0146c800bb40000000bb4000000da3061a8051d84016b400000016b4000003766186a014ad3004fa000000028d000000008a0001865014000030d501f600061a50362000c35504ce00186a50e0c0030d4511970061a8512ff00c3505)⟩
def crest225RLLRLLLRRRRLRRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRRLRRPage0
def crest225RLLRLLLRRRRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRLLLRRRRLRRList crest225RLLRLLLRRRRLRRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xe7b,0xf14),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRRLRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xe7b,0xf14),(0x40646,0x42298),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRRLRR
theorem crest225RLLRLLLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x40646 = ![(0xe7b,0xf14),(0x3e9f4,0x40646),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRRLL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x40646 = ![(0xe7b,0xf14),(0x40646,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRRLR
def crest225RLLRLLLRRRRRLPage0 : Entry := .page
  ⟨⟨1,0,0x9378,0xa07f,0xbd07,0x22ca,0x1ce0,0x7180,0x2db7⟩,Move.read,
  (Bits.readTree 9 0x37488099ac61a800000061a8000000287109f606152186a000000186a000000000860124f85da61233409938186a000000186a0037e408460a306063200c350000000c350033408004480493e2ecb45f88434cdc60824000006082418b403ec230d402108a30d400000030d4018a1a13fc0c3500850309104800000910482ede8522230d4021d161e556000001e55606164001140073f6b5b98c35008793070540000007054013028584a30d40220b4199de00000199de0324600114006aceb6c70c3500887486458000000645800bd205c0030d402226e17d4e0000017d4e021220011400663ab7320c350088fe85ae88000005ae88053985d9230d402264c15f3e0000015f3e00d960011400632ea02800064b4a05580067c2a0830006ddca0b08007a12a0c7200927cb78e8c350089e48521c000000521c000008605e30d4022c7013eb00000013eb00000000114005e9ab8c20c35008bef04d420000004d4200000065bc30d402336c12b560000012b56000000011400587ea0280005b8cb9bd0c35008edb845e680000045e68000006d1e30d4024326103ba00000103ba0000000114004f58a0280005572bcf40c35009244837dc00000037dc000000785630d402656e0b7f0000000b7f00000000114003d08a028000493ebdfb0c35009bec823af00000023af000000771630d40278f4064360000006436000000011400249ebdf30c3500a061812660000001266000000777c30d40283700322c000000322c000000011400124ebda80c3500a1d70068f800000068f800000774230d40288d200cd00000000cd0000001eee186a0149080040e000000023500000000890001865013f00030d501f500061a50361000c35504cd00186a50a7d0030d4511970061a85130000c3505)⟩
def crest225RLLRLLLRRRRRLList : ℕ → Entry := fun _ => crest225RLLRLLLRRRRRLPage0
def crest225RLLRLLLRRRRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLRRRRRLList crest225RLLRLLLRRRRRLTree _ (by decide +kernel)
def crest225RLLRLLLRRRRRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x12cb,0x11314,0x17c29,0x1f03,0,0x7714,0x41ae⟩,Move.read,
  (Bits.readTree 10 0x1aacc0000061a800000061a8000000301680000061a800000061a8000000363900000061a800000061a8000000001e004f589404700557316374c01c8c30d400000030d4000000000f20249f0b5a09a1285cee8bf0c000000bf0c02af8044f150bd09549184eb00000184eb0948b0008700927c587a1774b0c04016275000001627506a3b0cfb186a00f3f9185f800000185f80c0a20f86186a01120e0f7ab000000f7ab054b809350c3500929a873480000007348023d904aec61a8048b043786c000003786c1323825de30d4024e28191ca00000191ca0502400112006948a027c006aceb282186a0123410aeec000000aeec00ef609830c35008ffe852528000005252804558004480192d2809f0019f0a81ae801b7728208801e84a826280249f2cea861a8048208273e400000273e400b5027ec30d4023d92130ba00000130ba0000000112006020b43d186a011d4a0946200000094620000000089002f4d5a800c350091b90481b800000481b800000573c61a804a4c0230100000023010000000022400b0fd404f800b7196d5430d4025cbe10f8c0000010f8c000001796186a01331808381000000838100000000890029325c2c8c3500955983d8c8000003d8c80000000448013d6280f980155caea1861a804bf881c8f0000001c8f0000003a2e30d40267f80d2c0000000d2c00000000112004322b0150c35009c3803057000000305700000047c830d40274f60af74000000af7400000001140036eea0280003d08a055400493eb3cc0c350090838221d000000221d000000697630d4022ce805cda0000005cda000000011400249ebc5e8c35008e0f80bdd8000000bdd800000718e30d402616c017e000000017e0000001c650c35009d72802fe00000002fe000000719a30d4027fe4005fe00000005fe000001c660c3500a13c000bf00000000bf00000051cd186a014aeb000020000000000000000008b000061501410000c3501f7000186502ad00030d5036300061a50419000c355058500186a50e030030d4513a80061a85150d00c3505)⟩
def crest225RLLRLLLRRRRRRList : ℕ → Entry := fun _ => crest225RLLRLLLRRRRRRPage0
def crest225RLLRLLLRRRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLLRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLLRRRRRRList crest225RLLRLLLRRRRRRTree _ (by decide +kernel)
theorem crest225RLLRLLLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x40646 = ![(0xe7b,0xf14),(0x3e9f4,0x40646),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x40646 = ![(0xe7b,0xf14),(0x40646,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRRRR
theorem crest225RLLRLLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRRR
theorem crest225RLLRLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRRR
theorem crest225RLLRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRRR
theorem crest225RLLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLRR
theorem crest225RLLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLLR
def crest225RLLRLLRLLLPage0 : Entry := .page
  ⟨⟨1,0,0xa9fa,0x8330,0x823b,0x44d,0x1874,0x7d2e,0x1a55⟩,Move.read,
  (Bits.readTree 7 0x397702c358c350000000c3500000005501845c58c350000000c350000000003c00927c2fef28616a8b861800000b8618000005f4270ca172e02fc02000002fc02073300010c0124f8bc205d80c356845442000000544200c75c256061a803edac61a800000061a802791426e861a80449403e998000003e9980f1c0295c61a80457282d1c4000002d1c40482c0022000dbb9404f000f425407c00124f96fe861a80465d026fd80000026fd80000032c061a804716424aac0000024aac000000022000b71975bc61a8047e042250400000225040000038ec61a8048b301feb8000001feb80000000220009eb1404f000aae57c8861a804981c1d7cc000001d7cc00000207c30d40251c40d820000000d8200000000112004322b0c5186a012d9e05bc60000005bc60000000089001e84501f200249f5aa98c3500970a823240000002324000000730461a804bc0c0c420000000c420000000022400493d7a9c30d40267e00353c000000353c000001f6d186a01434e017a70000000c06000000008900061a5013e000c35502a800186a507960030d450a650061a850bbb00c3505)⟩
def crest225RLLRLLRLLLPage1 : Entry := .page
  ⟨⟨1,0,0x846b,0xb391,0xc36a,0x7c6,0x133c,0x8051,0x1bf3⟩,Move.read,
  (Bits.readTree 6 0x3543407a5c61a800000061a80000003ab841e78861a800000061a8000000001e00493e16871227408ec117ddc0000017ddc005700e5850a8433ec45f7bc000005f7bc0cd64002180249f164b85dad836db053ec80000053ec80a344343061a803e57861a800000061a8026f203b5c61a803ff0c2d5e8000002d5e8033cc0022000f425404f00124f9638a30d4022c7012dbc0000012dbc0000013e9186a011e37083ce00000083ce0000000089002ab95b828c350091b5837ea00000037ea000000625461a804b4b8193c800000193c80000000224007a11404f800927d6005186a012c6b036a200000036a200000081dc61a804d2bc06b080000006b0800000223a186a01481d0151f0000000b0e000000008a00061a50140000c35501f600186a504ca0030d4506e60061a85084a00c3505)⟩
def crest225RLLRLLRLLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLRLLLPage1)
    [crest225RLLRLLRLLLPage0]
def crest225RLLRLLRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
def crest225RLLRLLRLLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLRLLLList crest225RLLRLLRLLLTree _ (by decide +kernel)
def crest225RLLRLLRLLRPage0 : Entry := .page
  ⟨⟨1,0,0xd2c5,0x7362,0x683f,0x11b6,0x34d2,0x74f1,0x1f34⟩,Move.read,
  (Bits.readTree 8 0xf4b901b10186a000000186a000000086300290b8c350000000c350000000003c80927c2ff610f0a0a488186a000000186a0000000a64139440c51d186a000000186a002e540008800927c58960ba18870ef0c350000000c35001dc5856c061a8040af461a800000061a80233e4331a30d402246622a560000022a56072841c9e186a01151d0ed86000000ed86022940ef40c35008bc2068e200000068e200a16800448019f0a809f001b77280f9801e84a815400249f2ff5861a8045f482dfa8000002dfa8000fc2089186a011a400b22b000000b22b000000008a002f4d5862061a8046e102b2e4000002b2e400000227a186a011d430a73a000000a73a000000008a002c3f50140002dc658e1461a8047b48286d400000286d40000024b1186a01202609c320000009c32000000008a0029325959861a8048ab42475400000247540000000228009eb1407d800aae567f6186a0125ec086820000008682000000ac9861a804a2501ec10000001ec1000000002280086456d8f186a012ddc066740000006674000000008a001e84501f600249f5bb6861a804f20013d4c0000013d4c000002f4a186a01411a040890000004089000000bc3461a8050c680d3d0000000d3d00000000228003d094050000493d6ec0186a0144be028e600000028e6000000ba0061a80518d0070100000007010000000022800249d6dff186a0148bd00eac0000000eac000000b95461a805261c01cb00000001cb0000002f3b186a014ce5005e80000000312000000008a0001865014000030d501f600061a50362000c355058400186a50c9f0030d4510280061a85118f00c3505)⟩
def crest225RLLRLLRLLRPage1 : Entry := .page
  ⟨⟨1,0,0xe14e,0x608d,0x410f,0xd77,0x3631,0x762e,0x1f0d⟩,Move.read,
  (Bits.readTree 8 0x4f8181b608c350000000c3500000004ef0e2cc058f8186a000000186a000000000870124f85ba61cad015dce30d400000030d400000010f8257a81818030cee0000030cee03b30001100124f8bbec2d9bc1bb942ffd4000002ffd407af211bb186a00fde1186a000000186a007f8b09b78c3500890d890818000009081825f6857a461a80452443d890000003d8900cba42d1c30d4022dd619afe0000019afe0313a001120067c2a027c006ddca03e6007a12a055000927cb82e186a0117980bbbe000000bbbe00c890c600c35008c4c85650000000565000093000448017a6ae56061a804699c299c000000299c000000340230d40238341425a000001425a000000011200587ea027c005b8cbab8186a011dbc09be00000009be0000000dc68c35008f8b84b478000004b4780000000448014992ef1461a804897c2364800000236480000000224009eb1407cc00aae57b2630d4024a921054a000001054a000001f99186a0128a20779000000077900000000089002191583b861a804b748193d400000193d40000000228007a11407d000927d6925186a012f6104d7d0000004d7d000000adf861a804cdb80d9c4000000d9c4000000022800493d6ab7186a0138ca01d440000001d44000000adc061a804e990038040000003804000002cfd186a01404d00cdc0000000676000000008a00030d5014000061a501f6000c355036200186a50a750030d450dfd0061a850f6400c3505)⟩
def crest225RLLRLLRLLRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLRLLRPage1)
    [crest225RLLRLLRLLRPage0]
def crest225RLLRLLRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
def crest225RLLRLLRLLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLRLLRList crest225RLLRLLRLLRTree _ (by decide +kernel)
theorem crest225RLLRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRLLR
def crest225RLLRLLRLRLPage0 : Entry := .page
  ⟨⟨1,0,0x5868,0xd35f,0xf534,0xd57,0xe4d,0x85c9,0x25e2⟩,Move.read,
  (Bits.readTree 7 0xd703012b9186a000000186a0000000f06809144186a000000186a000000000780124f859f890dd859718bb01800000bb01016798414147ba0ae6c18179000001817905ca90008700927c58391763c0d134138c600000138c602e6d0bef185a30e80514322000001432205fa60cb0186a010794118170000011817070150d93186a010b930bfa3000000bfa301e79000880036ee5013c003d09501f000493e5f3e186a010ba00918600000091860034708580c35008b1583ee20000003ee2000000004480155cacbd861a804756c1abc0000001abc0000002e0c30d402427c0b5d4000000b5d40000000112003d08a027c00493ebc21186a0123e6043e200000043e200000094d461a80494780bb80000000bb80000000022800493d6475186a012f4d0197f000000197f000000930461a804d6b00357000000033f000000209c186a0141bf00870000000049f000000008a00030d5014000061a501f6000c355036100186a506340030d4509040061a850a6800c3505)⟩
def crest225RLLRLLRLRLPage1 : Entry := .page
  ⟨⟨1,0,0x8488,0xb032,0xae26,0xb8b,0x231b,0x8133,0x2363⟩,Move.read,
  (Bits.readTree 7 0x338380829c61a800000061a800000039ce01da6861a800000061a8000000001e00493e161812e3308af116de100daa16db0000000a0227d8217184308c000000308be096740010e0124f8b2fa2e63c1af442abb0000002abb0067901b9e30d401d70430d400000030d4013dd01b5430d4020af61abe2000001abe2056d800110007a12a027800927cb012186a0116da09f680000009f6800b05090b8c35008e2e042f000000042f0000000004480155cad1e461a8048aec1c744000001c744000002ec230d40254440ba30000000ba300000000112003d08a027c00493ebbfd186a013059048770000004877000000963c61a804c4b40c8c0000000c8c0000000022800493d65ff186a01385f01afb0000001afb0000009a0c61a804edac0344400000034440000027ba186a0144cd00a570000000569000000008a00030d5014000061a501f6000c355036100186a506350030d4508510061a8509b600c3505)⟩
def crest225RLLRLLRLRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLRLRLPage1)
    [crest225RLLRLLRLRLPage0]
def crest225RLLRLLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
def crest225RLLRLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLRLRLList crest225RLLRLLRLRLTree _ (by decide +kernel)
def crest225RLLRLLRLRRLPage0 : Entry := .page
  ⟨⟨1,0,0x7de9,0xb47b,0xc382,0xfa2,0x2212,0x7cc9,0x2802⟩,Move.read,
  (Bits.readTree 7 0x381ec0428861a800000061a80000003d4901a84461a800000061a8000000001e00493e1774210e81b77a30d400000030d40048d014b050b4c2ec0c600b400000600b4103900021c0249f162245c180386d45520c00000552080ca2c349461a803b03461a800000061a8024e84321461a80414cc37a040000037a040c3b40022000f425404f00124f977c861a804612027fd80000027fd80265820aa30d40236e411cc60000011cc600002114a186a011e8e0846d000000846d00000000890027ac5013e002ab959368c350090b403d2a8000003d2a8000004b5061a804a0a01c250000001c2500000000224008645688830d40256a60cdbe000000cdbe0000015d9186a012ecf05ce20000005ce20000000089001b775013e001e84502a800249f5b430c35009a04025468000002546800000739861a804dea40cce4000000cce4000000022400493d68fc186a013aaa01afe0000001afe000000a56c61a804fc88034d800000034d8000002a88186a01497500993000000050c000000008a00030d5014000061a501f6000c355036000186a508520030d450a6e0061a850bd200c3505)⟩
def crest225RLLRLLRLRRLPage1 : Entry := .page
  ⟨⟨1,0,0x6f9d,0xa2ac,0xb039,0xffa,0xaee,0x7d4e,0x2928⟩,Move.read,
  (Bits.readTree 8 0xdd541158830d400000030d4000000181c4165c82e738000002e70a00000000f00249f0be6124ae08c5a157ee00000157b4013c40ce8283ea15e4e2cfce000002cfcc092fe0010e0124f8b5842ea801a1e0254f800000254f805abc1d5c30d401c83623ea80000023ea80a01e1c2a30d40220e2208d000000208d00bbcc1dc630d40227f81679c000001679c039d600110006ddca0278007a12a03e000927cb10a186a0115e9096c100000096c1008ed08fe0c35008bf604381800000438180048000448016e32cc7061a8046a2c1f7a0000001f7a000000289430d4023b4a0ea2e000000ea2e0000000112004f58a027c005572b586186a01213106c250000006c25000000b3d8c3500938e8319e800000319e80000000448010c8ae0e061a804a9f016a740000016a7400000345230d4025caa0a36e000000a36e00000001120036eea027c003d08a055000493ebbad186a0133220416c000000416c00000093c461a804d0000b28c000000b28c000000022800493d67e6186a013968020cd00000020cd0000009ee061a804f178059b800000059b8000000022800249d674f186a01406800bbe0000000bbe0000009e6061a805091c018180000001794000002126186a01478b0048d0000000267000000008a0001865014000030d501f600061a50362000c35504cd00186a50a750030d450d450061a850ea900c3505)⟩
def crest225RLLRLLRLRRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLRLRRLPage1)
    [crest225RLLRLLRLRRLPage0]
def crest225RLLRLLRLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002ff33)
def crest225RLLRLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLRLRRLList crest225RLLRLLRLRRLTree _ (by decide +kernel)
def crest225RLLRLLRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x6d5b,0xb65c,0xc412,0x114f,0x123a,0x7e33,0x2908⟩,Move.read,
  (Bits.readTree 8 0x169100846c30d400000030d40000001ace8143a230d400000030d4000000000f00249f0bf88969483c270b6358000b8b6258049b85bf13f2b0c77617e980000017e980503c0008700927c5b87178e70d03e12e000000012e00024bc0eab186a00f88d186a000000186a00aa330f7b186a01116510fea0000010fea0697a085d8c35008a2d05b780000005b7800c3800044801b772809e801e84a80f880249f2ccd861a80458f026e240000026e2401974292830d4022df411ade0000011ade000be00112005b8cb5b8186a011ab2084130000008413000000b9c0c35008eaf83d688000003d6880000000448013d62809f00155cae3bc61a8047fd01c588000001c58800000358030d40246b20cfa4000000cfa40000000112004322bafd186a012ced0572700000057270000000089001e84501f300249f5816861a804ce5c10ec80000010ec8000002a34186a01366802eb50000002eb5000000008a00124f5a5a061a8050374065c400000065c40000029ae186a0145bf00c8b0000000c8b000000a76c61a8051f14018cc00000018cc000002a86186a014d4b00447000000024d000000008a0001865014000030d501f600061a502ac000c355041800186a5090b0030d450bdc0061a850d4100c3505)⟩
def crest225RLLRLLRLRRRList : ℕ → Entry := fun _ => crest225RLLRLLRLRRRPage0
def crest225RLLRLLRLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLRLRRRList crest225RLLRLLRLRRRTree _ (by decide +kernel)
theorem crest225RLLRLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xfad = ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xfad = ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRLRRR
theorem crest225RLLRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRLRR
theorem crest225RLLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRLR
def crest225RLLRLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x3458,0x101ec,0x15682,0xba5,1,0x820f,0x278d⟩,Move.read,
  (Bits.readTree 7 0x8d7800000186a000000186a0000000d6e100000186a000000186a000000000780155cc5833802dfc8c350000000c350004380003c80927c2dd09e16833028c2b4000000c2b401c85848a2a1ce12cd42f132000002f12c081ea113858708316585bb14000005bb141476c0021c01e849404e40249f17d10bcbf05ff50a879000000a8790178884ca0c0ff869050a059000000a059019fa00044002ab9adf58c35007e7689d640000009d6402c9507528c350085b006c5a0000006c5a010ce8408061a8040f342812000000281200013c0022400dbb9404f400f425407c40124f964f430d402204211d140000011d14000001572186a0118c007c4b0000007c4b0000000089002ab95c368c350093430371480000037148000006bc461a8049cd41507c000001507c0000000224007a11404f800927d66c8186a011fa6042670000004267000000a75c61a804a7e40be70000000be70000000022800493d6944186a0134f5019a200000019a2000000a52c61a804f850033a000000033a00000029de186a015014007170000000402000000008a00030d5014000061a501f6000c355036200186a506360030d4509ba0061a850bcf00c3505)⟩
def crest225RLLRLLRRLLPage1 : Entry := .page
  ⟨⟨1,0,0x6831,0xcace,0xe89f,0x13f8,0xb7e,0x7b90,0x2826⟩,Move.read,
  (Bits.readTree 6 0x3b0c80001c61a800000061a80000003671061705b4f186a000000186a000000000860124f85c5625e3a0e8b630d400000030d40053401b38526f0305f061a800000061a80157ac0021c0249f172845e9c4361bc4fa50000004fa500a710207630d401fd242aa40000002aa400eb0a128c186a010d740df48000000df480296a0a438c350086e18545500000054550050300044801b772809f001e84a80f980249f2d9bc61a8045c2424250000002425000000325c30d4023b640fc32000000fc320000000112005572bd45186a0120fe06ab90000006ab90000008dc461a804859015a140000015a140000000228007a11404fc00927d6a88186a012813034a000000034a0000000ad3c61a804cf300690c000000690c000002ccb186a014aaa011460000000955000000008a00061a50140000c35501f600186a504cb0030d45079e0061a85090400c3505)⟩
def crest225RLLRLLRRLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLRRLLPage1)
    [crest225RLLRLLRRLLPage0]
def crest225RLLRLLRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
def crest225RLLRLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLRRLLList crest225RLLRLLRRLLTree _ (by decide +kernel)
def crest225RLLRLLRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x6be9,0xc113,0xf638,0x1c06,0x50c,0x782d,0x2b36⟩,Move.read,
  (Bits.readTree 9 0x767f807660c350000000c35000000040110d7505f9c186a000000186a000000000870124f85f742452015afc30d400000030d40079c8145629ffe1a55230d2a0000030d2a094f8001100124f8b3bd179d30c468177670000017767049300abd0c350070330b8af800000b8af82d6d00044802ab9ade2061a803e9b461a800000061a802e46430c830d4021d8e22b4c0000022b4c099ba00112008646bbf41869f10e690f33f000000f33f02b9a0e900c350088ab86ddc0000006ddc00e8a076f061a804470c330a400000330a4051280022400e1d1404f800e7ed7c6430d4022584171be00000171be00f821f1a186a01131d0b147000000b147003020fb30c35008a0b055db80000055db8000000044801a522809f001ab3afe0061a80459b029cd40000029cd400000205c186a0118060a2b7000000a2b7000000008a00325a5013f0033e15035e0036ee5057d003d09506e700493e584e461a8046758278a800000278a800000223a186a011b16099a000000099a0000000008a002f4d58a3c61a8047ce0240bc00000240bc000000022800b71964a3186a01230c086f700000086f70000009bec61a8049b741f734000001f7340000000228009eb14050000aae5698f186a0128d306c530000006c53000000bd4461a804d46c163a400000163a40000000228007a114050000927d72a7186a01401a045130000004513000000c86c61a8051de40c50c000000c50c000000022800493d7154186a014f3e01afd0000001afd000000c64c61a8054df40354c000000354c0000034ad186a0160900098e00000004e2000000008a00030d5014000061a501f6000c355036200186a5085c0030d4510d90061a85124000c3505)⟩
def crest225RLLRLLRRLRPage1 : Entry := .page
  ⟨⟨1,0,0x6ead,0xc5fc,0xeaf4,0x1aae,0xc72,0x73e2,0x2b43⟩,Move.read,
  (Bits.readTree 7 0x3ab5c0105861a800000061a800000021ecc0b61030d400000030d4000000000f20249f0bec84ae38266d861a800000061a800cb48320853258232b461a800000061a800fe8035ec56f282fafc617940000061794168580022001e849404f00249f163062e8da1ae4c2f3d0000002f3d008bdc14ed184d30d50616adb0000016adb05276000890055735a708c350081a58a00b000000a00b033920675861a8043b9040fc80000040fc80e7a834f830d40227581cdaa000001cdaa0579e001120073f6bb3b186a0114200b5aa000000b5aa009d40e548c35008b05051a780000051a780024800448019f0a809f001b7728154001e84a81ae80249f2f8e061a8046520267d000000267d000000200f186a011c1f090af00000090af000000008a002dc6585cc61a80482fc2009c000002009c000000022800aae565d3186a0128e106cb50000006cb500000098d861a304ae50172e8001ac172e80000000228007a114050000927d72e6186a012f900458f000000458f000000c91861a804deb00c6f8000000c6f8000000022800493d719b186a013ff901add0000001add000000c78061a805128c035000000003500000003309186a014f7c0088200000004a3000000008a00030d5014000061a501f6000c355036200186a506ef0030d450be20061a850dfd00c3505)⟩
def crest225RLLRLLRRLRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLRRLRPage1)
    [crest225RLLRLLRRLRPage0]
def crest225RLLRLLRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
def crest225RLLRLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLRRLRList crest225RLLRLLRRLRTree _ (by decide +kernel)
theorem crest225RLLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRLR
def crest225RLLRLLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,198,0x12cd8,0x1815d,0xe64,4,0x8e64,0x30c1⟩,Move.read,
  (Bits.readTree 7 0x105460000030d400000030d400000017b4c0000030d400000030d4000000000f002ab98bb7380ef0430d400000030d40000001eb3c1961230d400000030d4003a82000f001e848a02380249f0b10e90f8f8186a000000186a003c650906389c400c350000000c35002be38003c8055732cd67044d5461a800000061a801a04c2a826290fe30d400000030d400c1ca000f200f424a023c0124f8b750212346186a000000186a006e350f30c209061ca8c350000000c35005a07053c30d40208b8245b200000245b20ff8e15d0c35007ba80678f000000678f015d980043001b772809c001e84a80f480249f2d92309a61e4e41266a000001266a0000e1b08c2af07b5f03fbb8000003fbb800000004300155cac1f185af0e97f06b890000006b89000000a8430c102251c0b21c000000b21c000000010e003d08a027400493ebb7461a08437f811be40000011be40000024f8619cc43fdc0c610000000c610000000022000493d7704619a441be806b040000006b0400000312861a8057e0402db80000002db400000236d186a016415005f10000000380000000008a00030d5013e00061a501f2000c355035900186a506230030d4508dd0061a850b7100c3505)⟩
def crest225RLLRLLRRRLPage1 : Entry := .page
  ⟨⟨1,0,0x4541,0xe44f,0x1075d,0x15bf,0x78f,0x7fd6,0x2f64⟩,Move.read,
  (Bits.readTree 6 0x1ba640000030d400000030d400000019c0fc7605a1a186a000000186a001f40000850124f85ab04a65828f885d7940058c5d760116f42a08a64b066bc8be81800000be818296d0004380493e2d170bc2206efe09eff0000009eff019c287758c2c8870df889bf80000089bf8231f07dd8c350084bc87c190000007c1902d180456861a80425642b3cc000002b3cc055c00022400dbb9404f400f425407c40124f9667e30d4021bf81141a000001141a00000156d186a0116a00789200000078920000000089002ab95c6d8c35008d478331c800000331c800000785c61a8046d3814dc80000014dc80000000224007a11404f800927d63de186a012252033160000003316000000b0d461a804ae3c0648c000000648c000002d75186a014aea00f6a0000000882000000008a00061a50140000c35501f600186a504ca0030d45079b0061a85090000c3505)⟩
def crest225RLLRLLRRRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLRRRLPage1)
    [crest225RLLRLLRRRLPage0]
def crest225RLLRLLRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
def crest225RLLRLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLRLLRRRLList crest225RLLRLLRRRLTree _ (by decide +kernel)
def crest225RLLRLLRRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0xa385,0x8f7c,0x8669,0x193d,0x2d10,0x7141,0x2b50⟩,Move.read,
  (Bits.readTree 12 0x5e3b8193c8c350000000c3500000007920f16905918186a000000186a000000000870124f858b011fc10899317ce30000017ce3007800bee139450c1c2186a000000186a0046480008800927c59e28b81c868228c2e5800000c2e5835c185fd461a803df4861a800000061a8026638341230d4021b7424d4a0000024d4a0d85a1dac186a010e970f4ed000000f4ed03d3a0fb60c350087ef870e180000070e18189a87fac61a804442033dec0000033dec094e40022400c969404f800cf85407cc00dbb940aa000f42540d740124f96080186a0112160be82000000be82019c40863c61a80449c82d3a4000002d3a404a2c21f9186a0112dc0ae4e000000ae4e00e460008a002e8950140002f4d5897861a7c44f082a854000002a85402ca822b6186a01136c0a659000000a659008630008a002d6458ab861a80451502841c000002841c00fb42307186a01140409d910000009d91001530008a002ca050140002d0258cc861a804523426c940000026c9400000237d186a0114ce09a640000009a64000810008a002bdd58f0c61a8045424262e800000262e80000023e9186a0115dc097750000009775000000008a002b1a50140002b7c502ac002c3f50584002dc65905861a8045924253fc00000253fc00000248f186a011745092800000009280000000008a0029f55947861a8045fec2401000000240100000025a0186a0118ec08d810000008d81000000008a00286f501400029325976461a80469bc222c800000222c800000271e186a011bc0083a200000083a2000000008a002625501400027ac50418002ab95a14c61a804763c1fa18000001fa180000029b5186a011f1e079600000007960000000008a0023185aa0c61a80487681bf80000001bf8000000002280086456d6a186a012617065580000006558000000c22061a804ad7416c880000016c880000000228006ddd40500007a1140d8800927d751a186a012b6b048d100000048d1000000d4f861a804ca540f218000000f21800000352e186a0134e4031160000003116000000008a000f425014000124f5d43061a804dc580960c000000960c000003524186a013a1901f270000001f27000000d47461a804ea8c0646800000064680000000228001e814050000249d7509186a013b44013040000001304000000d39c61a804f020033780000003378000000022800124d7504186a013cf2009930000000993000000d3d861a804f500019b400000019b400000002280009257514186a013e5f0042f00000003b9000000d47861a804f98400860000000076c00000350a186a013e310012f000000012f000000d42461a804f8e800328000000032800000002280001217351186a013eb1000a00000000053000000008a000030501f6000061502ac0000c350362000186504ce00030d5063a00061a5085c000c3550a7e00186a51a220030d451e600061a851fc800c3505)⟩
def crest225RLLRLLRRRRLLList : ℕ → Entry := fun _ => crest225RLLRLLRRRRLLPage0
def crest225RLLRLLRRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLRRRRLLList crest225RLLRLLRRRRLLTree _ (by decide +kernel)
def crest225RLLRLLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x9514,0x8c30,0x88bc,0x1eff,0x2007,0x701d,0x312e⟩,Move.read,
  (Bits.readTree 12 0x474582ac00c350000000c3500000004f0190500f0f030d400000030d40000000010c0249f0bc4444dfc2c8945d648000005d64804a18393c4ea04305b06196000000619601310c002200249f16b742e51e1b7742fe48000002fe480d3c6196b186a010467186a000000186a00b9600f1c0c35008690085e400000085e402e4b0444830d4021cae1baca000001baca05e5c12160c350088020684d000000684d0143e04ade30d4021f1a18c100000018c100419c12d88c3500881605dfb0000005dfb00cb8800450018cba80a000192d280fb0019f0a8156001b77281b0801e84a820b00249f2ccd430d402200e171b800000171b802f26135c0c3500880785b430000005b4300b3e800450018392cd2a30d402231a16478000001647802702137d0c35008882056f300000056f3007cb04e1a30d402227e157e000000157e001c5800114005efaa0280005f5ca03ec006020b3920c350088b30550700000055070066b84e3030d40223a414c700000014c70012e400114005e38b3b60c350088be8538580000053858054e04f2830d402225e14c8c0000014c8c0142400114005da4b3ca8c350088ba852c000000052c0004cc04f1e30d402238e1488800000148880113800114005d42a0280005d74a0558005dd6b3cd8c350088ea051a080000051a0803ee04f7a30d402233214486000001448600e2400114005ce0b3d70c350089080508a000000508a0031284fac30d40223a6141b600000141b600c6000114005c7ea0280005cb0b3db0c3500894884ffc8000004ffc802d004fac30d402249613cd60000013cd60086a00114005c1cb3ee0c3500893b04ec18000004ec1801c484f9e30d40225aa1383000000138300049a00114005bbca0280005beca0558005c4ea0b08005d12a1390005e9ab4060c3500892084daa0000004daa000de8500e30d4022534134b400000134b4001fe00114005b5ab4070c3500896904cf80000004cf8000700504c30d40225a21330e000001330e0017800114005af8a0280005b2ab4250c3500893e84c5c8000004c5c8000a8506a30d40226681309400000130940000600114005a96b4250c3500899184bda0000004bda0000000045001699a80fb0016b22d0c630d40226f612e360000012e3600000144b0c350089c304b448000004b448000000045001668ad17230d402276e12be40000012be40000014610c35008a1f84aaa8000004aaa8000000045001637a80a0001650281560016812d1e830d40228741298600000129860000014950c35008a1804a188000004a1880000000450016072d27630d402291c12612000001261200000001140057bab4af0c35008ac2848e800000048e8000000534a30d4022bee1214600000121460000000114005634a02800056f8a06c400587ea1668005b8cb4ff8c35008b14847bc00000047bc000000547630d4022d9a11c880000011c8800000001140054aeb5240c35008beb845f080000045f080000000450014faad59630d40231f4112fe00000112fe0000015cd8c35008c920438c000000438c0000000045001437a80a00014992d74830d4023710104aa00000104aa0000016708c35008ec803eb90000003eb90000000045001312a80a00013d62826700155cadc7a30d4023d280e828000000e8280000018708c350091ca8351b800000351b80000000450010c8ae50a30d40256880b33e000000b33e0000000114003d08a03ec00493ebc920c35009b56022d300000022d3000000715a30d4027ac0062100000006210000000011400249ebc848c3500a15e01208000000120800000071c630d4028940031220000003122000000011400124ebc8d8c3500a360809168000000916800000720830d4028ec20188800000018880000000114000926bc650c3500a45b80327800000032500000071f030d40292780065a0000000646000001e83186a014bc3002cf000000017c00000000890000c35013f000186501f500030d5036100061a504cd000c355063900186a526370030d452b2e0061a852c9500c3505)⟩
def crest225RLLRLLRRRRLRList : ℕ → Entry := fun _ => crest225RLLRLLRRRRLRPage0
def crest225RLLRLLRRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLRRRRLRList crest225RLLRLLRRRRLRTree _ (by decide +kernel)
theorem crest225RLLRLLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRRRLL
  · rw [show Tree.upper ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRRRLR
def crest225RLLRLLRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0x8861,0xb0ff,0xb406,0x1bfc,0x2749,0x756c,0x2f04⟩,Move.read,
  (Bits.readTree 8 0x3cc6c0133061a800000061a80000002164a0a71430d400000030d4000000000f20249f0b226240e214b5e30d400000030d4002c3816b6283e21895a30d400000030d400a7a4001100124f8b22b173bf0dd56164150000016415046820be20c35007b0d8c350000000c35004fee8663061a80438d0460240000046024187c83a6e30d4021fb61d536000001d5360611a1e0f186a0112130c475000000c47501745000890033e15013e0036ee501f3003d09502a800493e5f8b8c35008a790531d000000531d001678425e30d4022c141345a000001345a0000000114005b8cb18d8c35008c8e8481400000048140000004a8030d40238a410bf60000010bf60000000114004f58a0280005572b3468c350090ed839c780000039c780000058ca30d40251b60bd2c000000bd2c0000000114003d08a028000493ebbb98c35009516824cb80000024cb8000006e1a30d4026280066f200000066f2000000011400249ebb978c35009c168134500000013450000006e2a30d40273b00344e000000344e000000011400124ebb558c35009e85006d000000006d00000006e3630d4027e6e00f440000000e5a000001ec2186a0143cc0039e00000001f700000000890001865013f00030d501f500061a50361000c35504cd00186a509100030d450c990061a850e0100c3505)⟩
def crest225RLLRLLRRRRRPage1 : Entry := .page
  ⟨⟨1,0,0x9fc8,0x8551,0x6f40,0x1cc9,0x298b,0x6d9a,0x311e⟩,Move.read,
  (Bits.readTree 8 0x215cc146d061a800000061a80000002e4d8232b461a800000061a8000000001e00493e169c03faac2ad8461a800000061a800000038984f0cc2d86461a800000061a800ec90002200249f16a7e2e5cc1a1c030b660000030b660d5081755186a010345186a000000186a00a38d0da48c3500867f089d700000089d702bcd07bc861a80437403a8e0000003a8e00e0fc3f9430d402207018a240000018a2403f08001120067c2a027c006ddca03e6007a12a055000927cb0e38c350088b505a7a0000005a7a00a380446e30d40226381487a000001487a00fd600114005e9ab1a00c350089b104c5d0000004c5d000258481830d4022ac4127880000012788000000011400587ea0280005b8cb28a8c35008b608477380000047738000004c7830d4022ffa1140800000114080000000114005264b3aa0c35008cd08428e000000428e000000510630d402367a1005a000001005a0000000114004c4aa0280004f58a0558005572b40c8c3500906b83b900000003b9000000055b630d40248220db4c000000db4c0000000114004322b6fc8c350093c7831f480000031f4800000625e30d402587a0b3ee000000b3ee00000001140036eea0280003d08a055800493eb99d0c350099a1823fb00000023fb00000070f030d40272be063680000006368000000011400249ebc690c35009f4e812518000001251800000713c30d40281920320e000000320e000000011400124ebc178c3500a1ef006858000000685800000711c30d4028a4200cfa0000000cdc000001eee186a0149ac00410000000022600000000890001865013f00030d501f500061a50361000c35504cd00186a50d550030d4510de0061a85124600c3505)⟩
def crest225RLLRLLRRRRRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLLRRRRRPage1)
    [crest225RLLRLLRRRRRPage0]
def crest225RLLRLLRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010031513)
def crest225RLLRLLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRLLRRRRRList crest225RLLRLLRRRRRTree _ (by decide +kernel)
theorem crest225RLLRLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xfad = ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xfad = ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRRRR
theorem crest225RLLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRRR
theorem crest225RLLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRRR
theorem crest225RLLRLLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLRR
theorem crest225RLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLLR
def crest225RLLRLRLLLLLLPage0 : Entry := .page
  ⟨⟨1,0,0xfad6,0x258a,1,0x170d,0x256f,0x6e26,0x1ea4⟩,Move.read,
  (Bits.readTree 8 0x5fb0061a805fb000000023e000000156a061a800000061a8000000002200493e16a7c000002d4f061a800000061a80000003c94352082fc0c61a800000061a800c158002200249f1700a2f8ae1a9a22f4b6000002f4b60a9301baa186a01098e186a000000186a00a1fa085cc61a8044af846584000004658414b2c256d186a01146c0ee26000000ee260398d09cdc61a8045b983564800000356480b9c00022800cf854050000dbb9407d800f42540aac0124f96896186a0119cf0a600000000a60000a240ab5c61a804723c2537c000002537c000000022800b7196d4f186a011fda08b000000008b00000000c0cc61a8048bb8203e400000203e40000000228009eb14050000aae571a4186a012b6b0709a000000709a000000c81461a804e6fc18c200000018c20000003205186a013bee058b900000058b9000000008a001b7750140001e84501f600249f5c80861a804f71c1391400000139140000031fe186a013f50043ae00000043ae000000008a00155c5c7d861a80502480e3d0000000e3d00000031bf186a01424e02eb60000002eb6000000008a000f425014000124f5c5d461a8050fb0090880000009088000003127186a014590018e600000018e6000000008a0009275c61861a80519d4048a000000048a0000003169186a01471c00c470000000c47000000008a0004935c4b461a80520d0019500000001938000003283186a014ad40065b0000000320000000008a0001865014000030d502ac00061a50418000c35506f000186a50bea0030d450f760061a8510de00c3505)⟩
def crest225RLLRLRLLLLLLList : ℕ → Entry := fun _ => crest225RLLRLRLLLLLLPage0
def crest225RLLRLRLLLLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4bce,0x5004)] :=
  cover _ crest225RLLRLRLLLLLLList crest225RLLRLRLLLLLLTree _ (by decide +kernel)
def crest225RLLRLRLLLLLRPage0 : Entry := .page
  ⟨⟨1,0,0xe772,0x223f,15,0x1ce3,0x147f,0x6903,0x23ba⟩,Move.read,
  (Bits.readTree 8 0xb73c0c3500b73c0000005ee00000019610c295800000c295800000004400927c2eac00000054830be1f000000be1f0000004be83e7bc2ae7061a800000061a800e0c0002240249f175cc303281afc4304d800000304d80cfc01dfc186a010f92160a000000160a0094f20957461a80447943eb14000003eb141169429c1186a01136b0d60a000000d60a030420b0d061a7445238313540000031354096b02d481869f1156c0b64d000000b64d01cdc0008a00325a501400033e1501f60036ee502ac003d095036100493e5b81061a8045dc428d480000028d4803c682f2d186a011870094c300000094c3004ac0008a002f4d5bf0061a8046fec224b800000224b8000000022800b719727c186a011f32080070000008007000000d6b461a80488ac1dae8000001dae80000000228009eb14050000aae57565186a013055068140000006814000000d73c61a804f8d815fe00000015fe00000035c9186a013eb6051ce00000051ce000000008a001b7750140001e84501f600249f5d70c61a80509c0120bc00000120bc0000035c1186a0144fe03e6b0000003e6b000000008a00155c5d6c061a80519100d2cc000000d2cc000003570186a01481b02b6a0000002b6a000000008a000f425014000124f5d48861a80526d8086bc00000086bc0000034e8186a014b3c0171a000000171a000000008a0009275d51c61a8053064043400000004340000003533186a014cb400b560000000b56000000008a0004935d40061a8053714017280000001728000003647186a015078005de00000002e4000000008a0001865014000030d502ac00061a50418000c35506f000186a50ca00030d4510e20061a85124b00c3505)⟩
def crest225RLLRLRLLLLLRList : ℕ → Entry := fun _ => crest225RLLRLRLLLLLRPage0
def crest225RLLRLRLLLLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLRLRLLLLLRList crest225RLLRLRLLLLLRTree _ (by decide +kernel)
theorem crest225RLLRLRLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x2ff3),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLLLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLLLLR
def crest225RLLRLRLLLLRPage0 : Entry := .page
  ⟨⟨1,0,0xdc4d,0x242e,497,0x18a9,0xbc1,0x69df,0x228a⟩,Move.read,
  (Bits.readTree 8 0xb3508c3500b35080000051600000017a38bd6d000000bd6d000000004400927c2dab00000054008b736000000b7360000007aa0689f05c730bd09800000bd0981d380004400493e2ddd85e0a83556c61a800000061a801b81c344c30d402197e2b8a8000002b8a81284e10010c3500892d879d800000079d80236a047b430d402278219cdc0000019cdc0616a129e0c35008b508576a000000576a00e90800450019f0a80a0001b77280fb001e84a815580249f2cf5630d4022e26139c000000139c001fee144c0c35008c3b847d700000047d70035b800450017a6ad32430d402345a10be80000010be80000015620c35008dd4040d380000040d3800000004500161fa80a00016e32d6ec30d4023dd80f4b2000000f4b20000017170c350090fd838c000000038c000000000450013d6280a000155cae08830d4024fb20c594000000c59400000185f0c35009c6e028c080000028c08000000045000f42280a000124fae13e30d40279e207d7e0000007d7e00000188d0c3500a00c01938000000193800000061aa30d402846c0534800000053480000000114001e84a028000249eb8410c3500a20c810310000001031000000607830d4028bcc02c9e0000002c9e000000011400124eb7f28c3500a42c005cd80000005cd800000609c30d40291e600b820000000b5a000001eee186a014bdc00410000000020b00000000890001865013f00030d501f500061a50361000c355058300186a50b330030d450ebf0061a85102700c3505)⟩
def crest225RLLRLRLLLLRList : ℕ → Entry := fun _ => crest225RLLRLRLLLLRPage0
def crest225RLLRLRLLLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLLLR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLRLRLLLLRList crest225RLLRLRLLLLRTree _ (by decide +kernel)
theorem crest225RLLRLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xe7b = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xe7b = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLLLR
def crest225RLLRLRLLLRPage0 : Entry := .page
  ⟨⟨1,0,0xe709,0x1e73,0,0x248a,0xebe,0x5f90,0x2c20⟩,Move.read,
  (Bits.readTree 6 0xb62a0c3500b62a0000006fe00000017d48c350000000c350000000004400927c2fd08000004d010c1ba000000c1ba0000004d103a8f82c5c860c300000060c100d468002240249f174362e3dc1c1002d71a000002d71a0b7361c01186a0110d615c0a0000015c0a0941508b0461a8044ba83ca04000003ca0410ff8253f186a0117940ac50000000ac50018820008a0036ee50140003d09501f500493e5a39861a80471d022a0c0000022a0c000002d18186a012282079240000007924000000008a002ab95bf3061a804bb04173280000017328000000022800927d799f186a013d6e033eb00000033eb000000e97461a8050bd0062900000006290000003c95186a014e8c016100000000ae2000000008a00061a50140000c35501f600186a504180030d4506ee0061a85085700c3505)⟩
def crest225RLLRLRLLLRList : ℕ → Entry := fun _ => crest225RLLRLRLLLRPage0
def crest225RLLRLRLLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x5004,0x543a)] :=
  cover _ crest225RLLRLRLLLRList crest225RLLRLRLLLRTree _ (by decide +kernel)
theorem crest225RLLRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLLR
def crest225RLLRLRLLRLLLPage0 : Entry := .page
  ⟨⟨1,0,0xd8a1,0x2844,0,0x1732,0x14ab,0x721b,0x248a⟩,Move.read,
  (Bits.readTree 9 0x16438147d616438000000a0a0000003ce417257000001725700000000880124f85e540d0d0153d02aca6000022ac28000001b46197f81987e2be24000002be24059dc001100124f8b3561261c0f01f17ecc0000017ecc083400c6f0c350085770c350000000c350057208786861a804420c46fe00000046fe01c208225f186a010ff90f41a000000f41a0544308dbc61a8044b0833bb00000033bb00f5e40022800cf854050000dbb9407d400f42540aa80124f965a3186a0113e60be83000000be83033010992c61a804553c2b2b4000002b2b4099540022800bd3567b1186a01154d0a465000000a465020430a0b461a8045720274fc00000274fc06cc80022800b409687b186a0116d0094bb00000094bb0147b0a44461a8045c5c237b000000237b003d600022800adf14050000b0fd40ab000b719697c186a0117f0086960000008696009740a87061a804619c207480000020748019380022800a7d56a9a186a01192907ae30000007ae3000000ad2061a804671c1e2e4000001e2e4000000022800a1bd4050000a4c96b9a186a011b63074e700000074e7000000b34461a80475901c1f4000001c1f4000000022800989540500009eb14106000aae56da2186a012076068f900000068f9000000c10c61a80494d017fe40000017fe400000002280086456fb5186a01326c051b000000051b0000000008a001e84501f600249f5c0d061a804e260113d800000113d8000003026186a013a4403bd50000003bd5000000008a00155c5bfec61a804f0940cbe0000000cbe0000002fc8186a013dc2029cd00000029cd000000008a000f425014000124f5be7861a804fd0c080380000008038000002f6e186a0140cc015e900000015e9000000008a0009275bf1c61a805069003fe40000003fe4000002fac186a01424000acd0000000acd000000008a0004935bdbc61a8050d64016bc00000016680000030ab186a0145e70059c00000002c3000000008a0001865014000030d502ac00061a50418000c35506f000186a5119a0030d4515250061a85168c00c3505)⟩
def crest225RLLRLRLLRLLLList : ℕ → Entry := fun _ => crest225RLLRLRLLRLLLPage0
def crest225RLLRLRLLRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4bce,0x5004)] :=
  cover _ crest225RLLRLRLLRLLLList crest225RLLRLRLLRLLLTree _ (by decide +kernel)
def crest225RLLRLRLLRLLRLPage0 : Entry := .page
  ⟨⟨1,0,0xd063,0x2552,0,0x1b9e,0xb83,0x694a,0x280c⟩,Move.read,
  (Bits.readTree 8 0x158ea119af158ea000000ad30000005aff168e4186a0168e400000000880124f8586b069550ab2c14bd00000014bd000000092d07bc78549a0b9c3000000b9c301eda8004480493e2e8d461a80339c8585ec00000585ec18044384630d4020ba830d400000030d401d72c11268c3500875a07bf20000007bf20275b84c8630d40221481ae56000001ae560792613eb0c3500897c85e458000005e4581707000450019f0a80a0001b77280fb001e84a815580249f2d3e430d40228fa14d1c0000014d1c03ae815598c35008b0804b918000004b9180930800450017a6ad75c30d4022e3c10fde0000010fde00d2616650c35008c3b83f420000003f42000000004500161fa80a00016e32dabe30d40237700ee3e000000ee3e0000017fc8c35008f8983744000000374400000000450013d6280a000155cae63e30d40244020cb90000000cb900000019b88c350096bc82eab0000002eab00000000450010c8ae5d630d40274f609edc0000009edc0000000114003d08a03ec00493eb9b48c35009fc582183000000218300000061c030d40287e4076ec00000076ec0000000114002ab8b9a48c3500a14a818910000001891000000663e30d40288320506800000050680000000114001e84a028000249eb9760c3500a2b200f780000000f78000000659430d4028d4a02a1a0000002a1a000000011400124eb9378c3500a44d8057c000000057c00000065c830d402918400a880000000a88000001fdf186a014c4700658000000032500000000890001865013f00030d501f500061a50361000c355063900186a50c9f0030d45102b0061a85119400c3505)⟩
def crest225RLLRLRLLRLLRLList : ℕ → Entry := fun _ => crest225RLLRLRLLRLLRLPage0
def crest225RLLRLRLLRLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLRLRLLRLLRLList crest225RLLRLRLLRLLRLTree _ (by decide +kernel)
def crest225RLLRLRLLRLLRRPage0 : Entry := .page
  ⟨⟨1,0,0xc8e6,0x28dc,0,0x1def,0xc2b,0x6ad6,0x2cb4⟩,Move.read,
  (Bits.readTree 8 0x552303bc44552300000032f8000000f7a858f940000058f9400000002200493e161d419cc82cbb0522880000052288000003fd828f0c33f205a50c000005a50c16e98002200249f1727e2c03e1b88829d7a0000029d7a0ba7c1cbc186a01051a17f370000017f370d285088dc61a8043cc842d180000042d1819ab0265e186a010fb90e36b000000e36b04e6b09ef461a8044670300bc00000300bc0e0480022800cf854050000dbb9407d800f42540aac0124f96a4d186a0112350b12f000000b12f02e530abf461a8044f28285cc00000285cc08cbc0022800bd356bf6186a0114b0092300000009230017b40b34c61a80458e4212a400000212a4035280022800b0fd4050000b7196deb186a01177f078730000007873002fc0bd1061a80462b81c940000001c940000380022800a4c96fbb186a011c4a06b3d0000006b3d000000008a0027ac501f6002ab95ca9461a8047de018b200000018b200000035f5186a0122e105a350000005a35000000008a0021915d5e061a804bbb4131b400000131b40000000228007a11407d800927d7538186a01379703b860000003b86000000d66c61a804ecec0c0f4000000c0f400000357e186a013ccb0274d000000274d000000008a000f425014000124f5d5b461a804f8a007784000000778400000354c186a013f8c014540000001454000000008a0009275d3c861a805066802a580000002a58000003656186a01473700ab90000000545000000008a00030d5014000061a502ac000c35504ce00186a50bea0030d450f760061a8510de00c3505)⟩
def crest225RLLRLRLLRLLRRList : ℕ → Entry := fun _ => crest225RLLRLRLLRLLRRPage0
def crest225RLLRLRLLRLLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLRLRLLRLLRRList crest225RLLRLRLLRLLRRTree _ (by decide +kernel)
theorem crest225RLLRLRLLRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] 1 0x40646 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRLLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] 1 0x40646 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRLLRR
theorem crest225RLLRLRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRLLR
def crest225RLLRLRLLRLRLPage0 : Entry := .page
  ⟨⟨1,0,0xe2b3,0x33fd,392,0x14d7,0x2f97,0x6f60,0x2708⟩,Move.read,
  (Bits.readTree 8 0xbebb8c3500bebb8000007d20000006166186a000000186a000000000870124f8599a0c9e21726e2d64c000002d6060000015301b6341a2442de8c000002de8c039e2001100124f8b25b167a50d5e11779a000001779a04ca30a688c35007d9e8b4e5000000b4e503d140591061a8044400488a000000488a016e4c2f1e30d4022b841b672000001b672065ac00112006ddca027c007a12a03e600927cbade186a0117210b9e8000000b9e801da10e740c35008bba055120000005512009720763c61a80460f826b480000026b4801f500022400b0fd404f800b7197c5c30d402335611f2c0000011f2c000001f0d186a011afb08b030000008b0300000000890029325fd88c35008e89043230000004323000000411e30d4023d681032c000001032c0000000114004c4aa027e004f58a0552005572b0b40c3500904203e678000003e67800000449a30d40244c80effe000000effe0000000114004630b1a58c35009218039918000003991800000487630d4024c9a0dc5e000000dc5e0000000114004014a0280004322b2558c3500949c032c580000032c58000004e4c30d40259fc0b6a6000000b6a600000001140036eea0280003d08a083000493eb5438c350098160287380000028738000005b5e30d4026a2608c4e0000008c4e0000000114002ab8b7e28c35009deb8191c800000191c8000000045000927ae16030d4027f3e0488000000048800000018440c3500a0b200c550000000c550000000045000493ae04030d40287b6019ae00000019ae00000185b0c3500a24d8036b00000003408000004bec186a01496b000020000000000000000008b0001865014100030d501f700061a50363000c355058500186a50ebd0030d4511910061a8512f800c3505)⟩
def crest225RLLRLRLLRLRLList : ℕ → Entry := fun _ => crest225RLLRLRLLRLRLPage0
def crest225RLLRLRLLRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4bce,0x5004)] :=
  cover _ crest225RLLRLRLLRLRLList crest225RLLRLRLLRLRLTree _ (by decide +kernel)
def crest225RLLRLRLLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xe1b4,0x3434,601,0x2085,0x2e7a,0x6456,0x2e08⟩,Move.read,
  (Bits.readTree 8 0x5fb2c61a805fb2c000002eec0000018cac61a800000061a8000000002200493e173dc2531824bbc5e324000005e3200000024fe224a2163de2ff46000002ff3e034ce001120124f8b9dc1689f0d91417f8f0000017f8f058470dc40c350084c90c350000000c35004bca0418430d402224a2523800000252380ccd611848c35008a2486a010000006a010186980045001b77280a0001e84a80fa80249f2cf4230d4022b6a1655c000001655c0363e154b0c35008aeb852558000005255808e80571830d4022dde12bc40000012bc400e260011400587ea0280005b8cb6998c35008b6d0462480000046248003f05c1230d402329e10e360000010e360000000114005264b6ed8c35008f0083f860000003f8600000000450013d6280fb00155cae13830d40242380eb3e000000eb3e0000019d28c3500924983600800000360080000000450010c8aea7a30d40256300b6e4000000b6e40000000114003d08a03ec00493ebde30c35009af302363000000236300000076c230d4027bac062e400000062e4000000011400249ebdf78c3500a0a0011e880000011e8800000779430d4028660030b800000030b8000000011400124ebdb20c3500a2e900656800000065680000077bc30d4028d2200ca60000000c72000001eee186a0149de0041a000000021400000000890001865013f00030d501f500061a50361000c35504cd00186a50b330030d450e090061a850f7200c3505)⟩
def crest225RLLRLRLLRLRRList : ℕ → Entry := fun _ => crest225RLLRLRLLRLRRPage0
def crest225RLLRLRLLRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLRLRLLRLRRList crest225RLLRLRLLRLRRTree _ (by decide +kernel)
theorem crest225RLLRLRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x2ff3),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRLRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 2 0x2ff3 = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2ff3,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRLRR
theorem crest225RLLRLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xe7b = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xe7b = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRLR
def crest225RLLRLRLLRRPage0 : Entry := .page
  ⟨⟨1,0,0xe553,0x28c7,12,0x28af,0x23e1,0x63a1,0x321e⟩,Move.read,
  (Bits.readTree 6 0xbbc40c3500bbc400000078a000000278f0c350000000c350000000004400927c2d4b036ac85aa28b8d9000000b8d880000057403c3ac2e5046108000000610800bc48002240249f17e6a30d401a24e2b64a000002b64a09d641e42186a011116186a000000186a00a6730985861a80442944748c000004748c191e828b1186a0114b80cd4b000000cd4b032cf0008a0036ee50140003d09501f500493e5b27061a80461a026a340000026a34044cc30c5186a011ef507ece0000007ece000000008a002ab95d81861a80497c41b2bc000001b2bc0000031741869a13db105f9e0000005f9e000000008a001e845014000249f5ff7c61a804f93c0d984000000d9840000020538c3500a29700cf18000000cf1800000430e186a01520d0172b0000000b80000000008b00061a50142000c35501f800186a504d00030d4507a60061a85090f00c3505)⟩
def crest225RLLRLRLLRRList : ℕ → Entry := fun _ => crest225RLLRLRLLRRPage0
def crest225RLLRLRLLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x5004,0x543a)] :=
  cover _ crest225RLLRLRLLRRList crest225RLLRLRLLRRTree _ (by decide +kernel)
theorem crest225RLLRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLRR
theorem crest225RLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLLR
def crest225RLLRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0xdaaa,0x1ec8,0,0x2a77,0x96f,0x5c8d,0x2f58⟩,Move.read,
  (Bits.readTree 8 0x2cca030d402cca00000010dd0000002b3c17eec0000017eec00000000890124f8594780000052788bd38000000bd380000005d0c345a42f4bc6117c000006117c1185c002240249f160cf185a70e04f186a000000186a007a720957461a80437644da7c000004da7c1f47c2f3b186a010dcd0fe74000000fe740476b0c49061a8043d8436fd00000036fd00d0f40022800e7ed72e0186a0112240b91a000000b91a01e5a0d71c61a8044e502ba90000002ba90062bc36d7186a01150109bb10000009bb1008460008a00325a501400033e1501f60036ee50362003d095041800493e5dde461a8045ffc2341c000002341c000003a5f186a011b06084bd00000084bd000000008a002dc65ef7c61a80488f81d5e4000001d5e4000000022800aae5608a0c3500971d831d500000031d50000007c3230d4028b200a7bc000000a7bc0000000114003d08a028200493eb02e861a80523800fecc000000fecc0000020320c3500a6c80164600000016460000000045800927ac0c5186a01505a0207b000000207b000000814c30d402a3b202c320000002c32000000011600124eb013861a805504002e100000002e1000000205a0c3500aa46802c780000002c780000041de186a01574c00535000000029c000000008b0001865014200030d501f900061a50367000c35504d500186a508640030d450d5e0061a850ec800c3505)⟩
def crest225RLLRLRLRPage1 : Entry := .page
  ⟨⟨1,0,0xc188,0x231f,0,0x29e2,0,0x5dce,0x3589⟩,Move.read,
  (Bits.readTree 8 0x53e684541c53e680000022a800000062462c376000002c37600000001120249f0b192000000b75b15edf0000015edf003650bf206cbf05a9a0ba6c000000ba6c027570004480493e2c2f62fb161b00a305b400000305b410a3c11b98c350086738a19c000000a19c0546e8595c30d40218bc1d106000001d1060ac7c18e68c350086ed862ed00000062ed01e07069be30d4021c2416bbc0000016bbc0632e1aee0c350087c2853b480000053b48140f8004500192d280a00019f0a80fb001b7728156001e84a81b100249f2ed6430d40223d4139920000013992043661c0d0c3500894c046bb00000046bb009fc000450017a6af2ca30d40227920fb48000000fb48009621d690c35008aad03b370000003b37000018004500161fa80a00016e32f6d030d40232360de76000000de76000001f630c35008e320338f000000338f00000000450013d6280a000155caff0430d4024c280b2b6000000b2b6000001fa00c35009ead8252100000025210000000045000f42280a000124fafe4030d40282ac072920000007292000001fb88c3500a2a90175580000017558000007e9830d4028dfe04c500000004c500000000114001e84a028000249ebf9f8c3500a43680e808000000e808000007e4230d40293ce027760000002776000000011400124ebf668c3500a60a0052400000005240000007f0030d40299ea00c820000000b1c000001eee186a014ff00040b000000020e00000000890001865013f00030d501f500061a50361000c355058300186a50b330030d450f770061a8510e100c3505)⟩
def crest225RLLRLRLRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLRLRPage1)
    [crest225RLLRLRLRPage0]
def crest225RLLRLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
def crest225RLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] :=
  cover _ crest225RLLRLRLRList crest225RLLRLRLRTree _ (by decide +kernel)
theorem crest225RLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRLR
def crest225RLLRLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xe56c,0x25ff,25,0x1b51,0x14d6,0x6543,0x25e3⟩,Move.read,
  (Bits.readTree 8 0x2dfb430d402dfb40000015e4000000678430d400000030d4000000001100249f0b75200000158282fee2000002fee2000001e0c1757e1886230c620000030c6207ae6001100124f8b73616c4f0dbae183e500000183e5063510cf70c350085f20b5ff800000b5ff84b6e07f0061a804451c40ee00000040ee01348c2322186a0113b00d3f3000000d3f302eaf091f861a80458b82ce5c000002ce5c069e00022800cf854050000dbb9407d400f42540aa80124f966dd186a0116f70a4c0000000a4c00109809f1c61a804606c25b7c0000025b7c01ac00022800bd356822186a011b67089f100000089f1000000008a002dc65a97461a80479c82034c000002034c000002ce7186a012170077970000007797000000008a0027ac50140002ab95ba5061a8049dd01a100000001a1000000034e1186a012fb2054c300000054c3000000008a001e845014000249f5d2b861a804dca41065c000001065c00000340b186a013c5502ed90000002ed9000000008a00124f5d17461a804fe1c089c000000089c000000343c186a01415e0176a000000176a000000008a0009275cf8861a8050f58030b000000030b0000003586186a01495300aee000000056d000000008a00030d5014000061a502ac000c355041800186a509120030d450c9d0061a850e0500c3505)⟩
def crest225RLLRLRRLPage1 : Entry := .page
  ⟨⟨1,0,0xda99,0x3329,291,0x1e51,0x27d4,0x63b4,0x2efd⟩,Move.read,
  (Bits.readTree 8 0x5e44461a805e444000002c0800000166e061a800000061a8000000002200493e1709823330227d05d4fc000005d49000000224420586161d030a1a0000030a1a041be001120124f8b684169dc0da2815c2e0000015c2e043500c380c350081e08c350000000c350054e686f7c61a80444104764400000476441767c3b1e30d402297c1984c000001984c0552600112006ddca027c007a12a03e600927cb1530c35008a2505f268000005f268114c846e030d40229e415c6c0000015c6c02f1a00114005e9ab2038c35008b1f04eee8000004eee805e104a3630d4022d80125740000012574008ec0011400587ea0280005b8cb2ec8c35008c418454800000045480000004d7830d402349410c2a0000010c2a0000000114005264b3da0c35008dff040c880000040c8800000513e30d4023bf80f9f2000000f9f20000000114004c4aa0280004f58a0558005572b4528c350090e003a718000003a71800000564830d40249e20d6dc000000d6dc0000000114004322b70b0c35009410030e500000030e5000000627430d40257f60afd4000000afd400000001140036eea0280003d08a055800493eb88a8c35009aa08236c800000236c800000717e30d4027794061ec00000061ec000000011400249ebc8f0c35009fdb811fa80000011fa80000071f430d4028396030ea00000030ea000000011400124ebc4b8c3500a2488065c800000065c800000721c30d4028b5400d6e0000000ce2000001eee186a0148ec00416000000021800000000890001865013f00030d501f500061a50361000c35504cd00186a50d550030d4510290061a85119200c3505)⟩
def crest225RLLRLRRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLRRLPage1)
    [crest225RLLRLRRLPage0]
def crest225RLLRLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
def crest225RLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] :=
  cover _ crest225RLLRLRRLList crest225RLLRLRRLTree _ (by decide +kernel)
def crest225RLLRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xefeb,0x302b,946,0x2826,0x29bb,0x5d5b,0x30ab⟩,Move.read,
  (Bits.readTree 9 0xd8c30d400000030d4000000195606d240e1a830d400000030d4000000001100249f0b0560ccc5086f4180af012ac180a1000000a2887e8485ff30c350000000c350015b38004480493e2f4305c1fc36d8060f780000060f78181b03ddc30d40215c62ceaa000002ceaa107b212930c35008820883528000008352826190528a30d40224d81be42000001be42067f415e38c35008990866760000006676014130591c30d40228aa173700000017370034fe001140064b4a02800067c2a03ec006ddca0558007a12a06c200927cb7278c350089df058b100000058b100a3685cce30d4022abe152b800000152b801d7800114006020b7320c35008b6b84c888000004c8880002800450017a6ade6c30d4023236128ba00000128ba0000018340c35008d4b047ee80000047ee800000004500161fa80a00016e32e18430d4023c141118800000111880000019b08c3500909c03faf8000003faf80000000450013d6280a000155cae70c30d40253d00e14a000000e14a000001dc10c3500977182e6a0000002e6a0000000045000f42280a000124fac3a7186a013141047bf00000047bf00000086dc30d4026d46063120000006312000000011600249eb0b1061a804f1e406a100000006a100000021d78c35009fa20073480000006bc000000452f186a0143f300b130000000574000000008b00030d5014200061a501f9000c355036700186a509cd0030d450e0f0061a850f7900c3505)⟩
def crest225RLLRLRRRPage1 : Entry := .page
  ⟨⟨1,0,0xe383,0x3248,80,0x2abb,0x2bd9,0x5d3e,0x34dd⟩,Move.read,
  (Bits.readTree 7 0x17f31186a017f31000000f1d00000066e5186a000000186a000000000880124f8588284f43847a18be0f800000be0a0000005bd43f4c02fb086183400000618300b26c002240249f1609f1711a0d9fc183ae00000183ae0678408acc61a804235461a800000061a802fff42a16186a010e701157c000001157c05ff70bd6861a8043b5c3b8bc000003b8bc12084318f186a010ff90cc68000000cc680329e0008a0033e1501400036ee501f6003d09502ac00493e5ce9861a80448182aea0000002aea006d9c3602186a01148b0907a000000907a004d30008a002dc65e11461a8046288211f000000211f0000003b54186a011bde07bc80000007bc8000000008a0027ac50140002ab95f2a461a8048b301b428000001b4280000022770c350094de02cd80000002cd80000000045800f42280a080124fac617186a0136ba0460000000046000000008ba230d4027772060fa00000060fa000000011600249eb149061a80504d0067e800000067e80000022ec0c3500a18680634800000063480000047a8186a0148a600b320000000592000000008b00030d5014200061a501f9000c355036700186a507ac0030d450b3a0061a850ca400c3505)⟩
def crest225RLLRLRRRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRLRRRPage1)
    [crest225RLLRLRRRPage0]
def crest225RLLRLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
def crest225RLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] :=
  cover _ crest225RLLRLRRRList crest225RLLRLRRRTree _ (by decide +kernel)
theorem crest225RLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRRR
theorem crest225RLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLRR
theorem crest225RLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRLR
def crest225RLLRRLLLLLPage0 : Entry := .page
  ⟨⟨1,0,0x3143,0xfd42,0x149f6,0xf80,0x1461,0x9170,0x2c3b⟩,Move.read,
  (Bits.readTree 9 0x30b3c0000061a800000061a80000002252e0937230d400000030d4000000000f20249f0b2fac0b23d186a000000186a00da3a09ea2e2ec1b9a626dee0000026dee085921150303f81bbe6242a000000242a008792136030d4020cf82824200000282421313e147a30d4020c241b5c2000001b5c2075a600110006ddca0278007a12a03e000927cb64e30d4022a3819820000001982008e00182830d40214fc13070000001307000d3000110005b8cb9a430d4021984112320000011232000001aba30d40228840fef6000000fef60000000110004f58a0278005572bc3430d40234ae0eb7c000000eb7c000001e3630d4023dd20d7ca000000d7ca0000000110004322b0e9186a01197f05a5f0000005a5f0000000089001e84501f100249f5a4d0c3500901f0235000000023500000006e2461a80484000c1e0000000c1e0000000022400493d65c0186981279901a050000001a05000000971c61a804c9f80346400000034640000025eb186a0139110074100000006ed000000978061a804eb0000e7c0000000de000000261d186a013f86001c80000000103000000008a0000c350140000186501f600030d502ac00061a50362000c35504cc00186a509b90030d450c880061a850d2d00c3505)⟩
def crest225RLLRRLLLLLPage1 : Entry := .page
  ⟨⟨1,0,0x50d8,0xe44c,0x10d15,0xf0f,0x22c1,0x89b0,0x2aae⟩,Move.read,
  (Bits.readTree 7 0x663b800000c350000000c35000000043a04126ec61a800000061a8000000001e40493e178460383dc3461a800000061a800fc7c227141790db2f1852f000001852f06fb90008600927c5cf42df5a1b94a291b000000291b0096a41656308f21af82245d600000245d6080b4150c30d40201f81de4e000001de4e0882800110007a12a027800927cb84230d40220ce1335e000001335e0054c1af830d4022fb0109e600000109e60000000110005572bed030d4023b640e250000000e250000001131186a01280605dd10000005dd10000000089001e845013d00249f5a448c3500973a824b780000024b7800000653c61a804d86c0cb30000000cb30000000022400493d65bd186a01379401ade0000001ade0000009f5061a804f6d8035180000003518000002892186a014dd60088300000004ac000000008a00030d5014000061a501f6000c355036000186a506310030d45084c0061a8509aa00c3505)⟩
def crest225RLLRRLLLLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRLLLLLPage1)
    [crest225RLLRRLLLLLPage0]
def crest225RLLRRLLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
def crest225RLLRRLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLRRLLLLLList crest225RLLRRLLLLLTree _ (by decide +kernel)
def crest225RLLRRLLLLRLLPage0 : Entry := .page
  ⟨⟨1,0,0x9bbb,0x9c35,0xa179,0x1020,0x3b71,0x8507,0x268d⟩,Move.read,
  (Bits.readTree 11 0xd94901c3d186a000000186a0000000f4ba06198186a000000186a000000000780124f858882086a1978630d400000030d40000001f404ed782cd245fc20000005fc2016fe80021c0249f173705b0bc3622857c640000057c6410a9824ee30bc81c75e2ad3e000002ad3e0c5a61105186a010aaf0fd1a000000fd1a0474f00089003d095013e00493e5af30c350089c90690e800000690e8165f05b0061a80454042bf80000002bf800503c0022400b71971b830d402299e1472800000147280180219a9186a0115e609b6e0000009b6e005620cf68c35008b4d04a9a8000004a9a8007180044801437a809f0014992e90c61a8045e04247dc00000247dc00084356e30d402302e11e820000011e820000000112004dd0bb39186a01188608ca60000008ca6000000dad0c35008d35844f400000044f400000000448012b12809f001312a81540013d62826380155caece061a80474ec21c640000021c640000037a430d4023b9810b9a0000010b9a000001bf2186a011e9308486000000848600000000890023795013e0023db5e238c35008f57841af80000041af80000071c861a8047d502086400000208640000000224008ad9792c30d402402e1019e000001019e000001ce5186a01205807fa20000007fa200000000890021f25013e002254502a80023185e840c3500908903f2c0000003f2c00000075ec61a804839c1f4cc000001f4cc00000002240084bd7b5630d40243400f7d6000000f7d6000001dfa186a0121ef07ab50000007ab5000000008900206b5013e0020cd5f158c3500914d03cb50000003cb5000000798861a8048ce41e090000001e0900000000224007ea17d5630d40247480edc6000000edc6000001f05186a0123e7075ac00000075ac0000000089001ee55013e001f47502a800200a5057c0021915f978c3500925a83a2b8000003a2b8000007da861a80495441cc28000001cc2800000002240078897ffe30d40249ec0e3d0000000e3d00000010010c350093230383f000000383f0000000045000eaf2809f800ee02c01230d4024e840dbf4000000dbf40000010560c35009416835b480000035b48000000045000e1d280a0000e7eac2b830d402520e0d1a2000000d1a20000011000c3500950e0331700000033170000000045000d59ac5a030d40255aa0c72e000000c72e0000011ba8c350096090307300000030730000000045000c96a80a0000cf828156000dbba8376800f42288c400124fac6be30d4025cea0b71c000000b71c0000012768c3500985602b0c8000002b0c8000000045000b71acdb430d402650e0a136000000a13600000146e8c35009a5d82580000000258000000000450009eaa80a0000aae2d57030d4026c4407df20000007df20000016388c35009cd081977800000197780000000450007a1280a0000927ad90e30d4027b64058e800000058e80000016450c35009f228131f000000131f00000000450005572d91630d4027d820400000000040000000016420c35009fa600ce30000000ce300000000450003d0280a0000493ad92230d402820602d000000002d000000016488c3500a08b009aa00000009aa00000000450002ab2d92430d40282440204a000000204a0000016468c3500a09f0067b800000067b80000000450001e8280a0000249ad90c30d40282c401382000000138200000163c0c3500a0d30034580000003458000000045000124ad92a30d40284c800b5a0000000b5a00000164a8c3500a12f0026e800000026e80000000450000aaad92a30d40284b000818000000081800000164a0c3500a12c801a000000001a00000000045000079a80a00000922d8fc30d402851a00378000000035e00000160d0c3500a14f0006f800000006b800000491d186a01437a000020000000000000000008b00003050141000061501f70000c3504cf0001865063b00030d5091300061a50beb000c355102f00186a528400030d452a5e0061a852bc400c3505)⟩
def crest225RLLRRLLLLRLLList : ℕ → Entry := fun _ => crest225RLLRRLLLLRLLPage0
def crest225RLLRRLLLLRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLLLRLLList crest225RLLRRLLLLRLLTree _ (by decide +kernel)
def crest225RLLRRLLLLRLRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x1393,0x1179e,0x19262,0xdca,17,0x95fa,0x2fc7⟩,Move.read,
  (Bits.readTree 9 0x17d180326e30d400000030d40000001f3c4140c430d400000030d4005892000f00249f0b34c90d797186a000000186a004e200a6f904a4e0c350000000c350056f80003c80493e2c12175bc0bf2715288000001528806a3e0fde30b321a5c82547400000254740b126186630d4022bae2537a000002537a1349c1c5430d402531a1e25a000001e25a0dda01d7830d4024d5e164dc00000164dc02644001100067c2a0278006ddca03e0007a12a054600927cbe8430d4023d4413ad80000013ad800f34109d186a0123d60918f000000918f0000008b50c350094148468f800000468f800000004480161fa809f0016e32c6b861a80489e02112c000002112c0000026c630d4024fee0f656000000f6560000000112004f58a027c005572b548186a012b9a071e500000071e5000000bb58c350096b70343e000000343e00000000448010c8ae09c61a80463b81556c000001556c0000000224007a11407cc00927d7d2c30d40236d00857600000085760000014468c35008bf88172400000017240000000045000927ad55e30d4023db4030a800000030a800000155a8c3500969e006200000000620000000556e30d40267c400c4a0000000c4a00000155c0c35009b870018a000000018a00000042e4186a0144e6000020000000000000000008b0000c350141000186501f700030d502ad00061a50363000c35504ce00186a50a750030d450df70061a850f4100c3505)⟩
def crest225RLLRRLLLLRLRLLList : ℕ → Entry := fun _ => crest225RLLRRLLLLRLRLLPage0
def crest225RLLRRLLLLRLRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x49b3)] :=
  cover _ crest225RLLRRLLLLRLRLLList crest225RLLRRLLLLRLRLLTree _ (by decide +kernel)
def crest225RLLRRLLLLRLRLRLPage0 : Entry := .page
  ⟨⟨1,0x7d00,0,0x127aa,0x1a4c5,0x191e,0,0x89e5,0x3b04⟩,Move.read,
  (Bits.readTree 10 0x3b9a000000c350000000c3500000005cff000000c350000000c350000000664e800000c350000000c350000000003c009eb12808e00aae62c484c0000061a800000061a8000000001e40493e17226c6a0000030d400000030d4009c401a451c5c0000061a800000061a8034bc00020c0249f16ae168dd00000186a000000186a00dc3a0bce304bc0000030d400000030d40185e21d7061a800000061a800000061a804b3883f70c350000000743b800000743b82ac4841d0c35000000060730000006073014d9800440019f0a809d801b77280f7001e84a815080249f2c520c350000000567480000056748101804a30c3500000004e330000004e3300a2484ca0c3500000004a378000004a37808588004400161fa809e0016e32cf48c350000000465480000046548065585240c35000000042bc80000042bc80494000440014992d528c3280000003d5c8000003d5c80000058f0c3378000003b258000003b258000000044001312a809e0013d62815200155cadd10c349800000390600000039060000006218c35000000037028000003702800000004400118c2e520c34e000000330d000000330d00000000440010c8af068c3500000002e570000002e570000007c80c35000000028d000000028d00000000044000dbba809e000f42281ac00124fac61061a800000011d540000011d5400000284030d400000007bde0000007bde0000000112002ab8b79d186a000000034de00000034de000000e400c35000000015fe80000015fe80000000448007a12809f000927addf061a8000000086780000008678000002d3e18655000000171e000000171e000000008a0009275b53861a14000000319c000000304000000345a30d400000000a5e0000000a5e0000016a60c350000000017680000001768000005a9e30d4000000002ea00000002ea00000186a00000000002000000000000000000790000615012f0000c3501e50001865029a00030d5035000061a504bb000c355078f00186a50fff0030d45137e0061a8514da00c3505)⟩
def crest225RLLRRLLLLRLRLRLList : ℕ → Entry := fun _ => crest225RLLRRLLLLRLRLRLPage0
def crest225RLLRRLLLLRLRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLLRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRRLLLLRLRLRLList crest225RLLRRLLLLRLRLRLTree _ (by decide +kernel)
def crest225RLLRRLLLLRLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xaa58,0x699f,0x59e2,0x1a98,0x203f,0x7302,0x2cc3⟩,Move.read,
  (Bits.readTree 9 0x76401ea8060314000006031400000253b025d385caa8000005caa800000001e00493e1696c3aa2c227bc5c844000005c8440de84315042b4034d7c61a800000061a801f600002200249f16c2c2df5a1a3522d4c8000002d4c80ccc219f0186a00f8f815f0d0000015f0d0893c0e580c350086910933780000093378433387ccc61a80441b835b700000035b700fcf80022400dbb9404f800f425407cc0124f96332186a0112580b639000000b639029a3096b861a8044b7c29c380000029c3807b7826e7186a01138909f820000009f820194609d2861a804502825b480000025b480485c0022800adf14050000b0fd407d800b71967c4186a01148308ff20000008ff200cc60a14c61a8045314223dc00000223dc01c500022800a7d56892186a01163b083a600000083a60035b0a56061a80458c81fbe8000001fbe8000200022800a1bd4050000a4c96993186a0117c207ab90000007ab9000000ab1861a80466581d894000001d894000000022800989540500009eb14106000aae56c18186a011b41071860000007186000000b67461a80472bc1b374000001b3740000000228008c616e63186a011fc60647c000000647c000000008a0021915c54861a804917016ca80000016ca80000034f1186a0128c8051b000000051b0000000008a001b7750140001e845036200249f5d15861a804ccb81056000000105600000034b7186a013811035320000003532000000d28061a804e7e00acf8000000acf80000000228003d094050000493d747f186a013b9e0210a000000210a000000d12461a804f4f405a680000005a68000000022800249d73d1186a013fa600bda0000000bda000000d0f061a80500bc016f000000016f0000003521186a01437f0053800000002a6000000008a0001865014000030d501f600061a50362000c355058400186a5102e0030d4513020061a85146a00c3505)⟩
def crest225RLLRRLLLLRLRLRRList : ℕ → Entry := fun _ => crest225RLLRRLLLLRLRLRRPage0
def crest225RLLRRLLLLRLRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLLRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xe2e,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRRLLLLRLRLRRList crest225RLLRRLLLLRLRLRRTree _ (by decide +kernel)
theorem crest225RLLRRLLLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xe2e ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 0 0xe2e = ![(0xde2,0xe2e),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLRLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] 0 0xe2e = ![(0xe2e,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLRLRR
theorem crest225RLLRRLLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLRLR
def crest225RLLRRLLLLRLRRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x31d5,0xf3a2,0x158f5,0x6e8,0x10b4,0x8dc4,0x33ba⟩,Move.read,
  (Bits.readTree 11 0xa064077ac186a000000186a0000000e0c30a9d9186a000000186a003ade000780124f859520076148c350000000c350027100520143449c61a800000061a8027100001e40249f16d7178bb0d11913e720000013e7204c150b82309b01a55030d400000030d401cf22196430d4022a082eb5e000002eb5e2205e1cc230d40243481b814000001b81409e8c00110006ddca0278007a12a03de00927cb1f6186a0130320bea3000000bea303163092b0c350097a7056e500000056e500fc8800448017a6acaac61a804b5002866c000002866c05f0c26ee30d4025c8a134860000013486024a813aa186a012d35094ba00000094ba00eaf00089002b7c5013e002c3f501f3002dc659ef8c35009608847ac80000047ac805908504461a804ab0022764000002276401d140022400a7d5688a30d40252dc1092400000109240071e1482186a01284807f8b0000007f8b000000008900286f5013e0029325a820c3500948203ea90000003ea9000000562c61a804a6e41ec68000001ec680000000224009ba16b9030d40251100ed68000000ed680000000112004c4aa03e6004f58a098e005572b6e2186a0129a3072330000007233000000c088c35009549836d500000036d5000000004480118c2e2c061a8049fbc1934c000001934c0000000224008645772630d40253840b810000000b810000001efd186a012afa0530c000000530c0000000089001b775013e001e845035d00249f58c8061a804ae38127480000012748000002834186a012b32040020000004002000000008a00155c5b37861a804963c0aff4000000aff4000000022800493d74be186a012aa001f460000001f46000000d17061a804b80c0571c000000571c000000022800249d74f0186a01324000f940000000f94000000d1e061a804cf9c02b8c0000002b8c000000022800124d73ef186a01365e005bc00000005bc000000d00461a804df6400b6c0000000b6c000003546186a01386a001e900000001e9000000d20061a804e28800570000000057000000002280002497439186a013a29000df0000000079000000008a000061501f60000c3502ac0001865036200030d504ce00061a5063a000c355085c00186a514610030d45172e0061a85187800c3505)⟩
def crest225RLLRRLLLLRLRRLList : ℕ → Entry := fun _ => crest225RLLRRLLLLRLRRLPage0
def crest225RLLRRLLLLRLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x49b3)] :=
  cover _ crest225RLLRRLLLLRLRRLList crest225RLLRRLLLLRLRRLTree _ (by decide +kernel)
def crest225RLLRRLLLLRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xa494,0x7acf,0x69fb,0x1907,0x3416,0x7893,0x2f7c⟩,Move.read,
  (Bits.readTree 10 0xcafe0bef630d400000030d400000012c9e1386a30d400000030d4000000000f00249f0b0402078216ac630d240000030d241015810bb15fbe0e2711683f000001683f069e10b928c350076160a72c800000a72c835308525861a80443e43a08c000003a08c1064c0022400f425404f80124f9780e30d402249018e0c0000018e0c059661e28186a0112960b7a0000000b7a0022380f528c350089dc053ee80000053ee80b560004480161fa809f0016e32ff4461a8044f5c27ed00000027ed004120201e186a0114660988b000000988b00ad10008a0029f55813c61a7c454ec2443400000244340136c2097186a01161a08b710000008b71000de0008a00286f501400029325853c61a80458502220c000002220c00004218d186a01177d086100000008610000000008a0026e85899461a8045df0213ac00000213ac000082281186a011840083ab00000083ab000000008a0025c358c6c61a8045f7c20ee40000020ee400000230d186a0118f4081520000008152000000008a00250050140002562502ac002625504180027ac506ef002ab958d0061a80465fc2006c000002006c00000237e186a0119f707ee60000007ee6000000008a00243d58f0461a80469841f6cc000001f6cc000002415186a011aa607c8b0000007c8b000000008a002379501400023db58fa061a8046ff81e84c000001e84c000002478186a011ccf077a900000077a9000000008a002254501400023185942461a80476701d4ec000001d4ec00000258c186a011eb6072c100000072c1000000008a0020cd5974061a804814c1c084000001c0840000026d2186a01205f06dda0000006dda000000008a001f475014000200a502ac002191599dc61a8048c0c1a354000001a3540000027a2186a012527063c500000063c5000000008a001cfd5a59c61a804995017b380000017b38000002a93186a0128fa059940000005994000000008a0019f050140001b77502ac001e84509c800249f5b24c61a804a5b813d600000013d60000003121186a012c8f044690000004469000000008a00155c5d36861a804caf80e5d8000000e5d80000034cc186a01377302e8c0000002e8c000000008a000f425014000124f5d2d461a804e4e808dc40000008dc400000347b186a013b3d018430000001843000000008a0009275d30861a804f3bc0477400000047740000034a0186a013da700c170000000c17000000008a0004935d15c61a804fbe8018d000000018d0000003516186a0142ad0052b00000002ab000000008a0001865014000030d502ac00061a50418000c35506f000186a51a1e0030d451c3d0061a851cf100c3505)⟩
def crest225RLLRRLLLLRLRRRList : ℕ → Entry := fun _ => crest225RLLRRLLLLRLRRRPage0
def crest225RLLRRLLLLRLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRRLLLLRLRRRList crest225RLLRRLLLLRLRRRTree _ (by decide +kernel)
theorem crest225RLLRRLLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLRRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLRRR
theorem crest225RLLRRLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x43eea = ![(0xde2,0xe7b),(0x42298,0x43eea),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] 1 0x43eea = ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLRR
theorem crest225RLLRRLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRLR
def crest225RLLRRLLLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xac0a,0x9126,0x8078,0xeb8,0x4252,0x7fa1,0x262f⟩,Move.read,
  (Bits.readTree 8 0x339140897c61a800000061a80000003a8d01855c61a800000061a8000000001e00493e163f07f8405eaf0c350000000c35000000068112d970c4c3182bd00000182bd051e60008700927c5d1616cf20ce251625b000001625b03f3a088f0c146873788b009800000b009833ee8408c61a80419ac43d4c0000043d4c15edc0022400f425404f80124f9642c30d402293a166b600000166b6031401504186a01171c09b6f0000009b6f009b10b0f8c35008cf304581000000458100000000448013d62809f00155cadfe061a8046ffc2136c000002136c00000315e30d4023b740ffbe000000ffbe0000000112004630b951186a011fdc07ac60000007ac6000000d230c3500909283adb0000003adb00000000448010052809f0010c8ae99461a80490fc1b1ec000001b1ec0000038a230d4024f6a0c39e000000c39e00000001120036eea027c003d08a082400493ebe8d186a012b66056d500000056d5000000886861a804b65012d980000012d9800000002280055716801186a012d8c03f300000003f30000000b2dc61a804b8f00cbd0000000cbd00000000228003d094050000493d6ca2186a013050026c700000026c7000000b1d861a804c988069a000000069a0000000022800249d6c02186a01355000dc50000000dc5000000b24461a804d9bc01d580000001c04000002d82186a0139e3005a100000002e4000000008a0001865014000030d501f600061a50362000c355063900186a50c960030d450eb40061a85101a00c3505)⟩
def crest225RLLRRLLLLRRLList : ℕ → Entry := fun _ => crest225RLLRRLLLLRRLPage0
def crest225RLLRRLLLLRRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLLLRRLList crest225RLLRRLLLLRRLTree _ (by decide +kernel)
def crest225RLLRRLLLLRRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,74,0x12872,0x18fe8,0x17fa,0,0x8964,0x3985⟩,Move.read,
  (Bits.readTree 11 0x3aa0000000c350000000c3500000005d0f800000c350000000c3500000006660800000c350000000c350000000003c009eb12808e00aae62c3ce00e60061a800000061a8000d14001e40493e17f1342f00000186a000000186a004e2009e1445b0fad3186a000000186a00e73d0008400927c5d305a1f825f34619b800000619b835aac36d0c0d40654b8c350000000c350062f684558c35008da98c34a000000c34a093ec04af8c350092cc87a120000007a12033b884d40c350091e806a020000006a020287f000440019f0a809e001b77280f8001e84a815180249f2d2b8c35009372060ee00000060ee02278053c0c35008b46053bb80000053bb80879000440018082d510c3500918d051a200000051a200751856a8c350091a504fc88000004fc88060d85758c3500976504eb50000004eb50058680044001713a809e001744a80f80017a6ad808c3500976504dc40000004dc400523858b8c350093be84ccb8000004ccb804b7000440016b22d968c35008ef004bd58000004bd58044c05a40c35008ef004ae90000004ae90039e05aa8c35008ef004a778000004a778037000044001637a809e001650280f80016812db08c35009445049f180000049f18032a85b70c35009445049810000004981002fe800440016072dbd8c35009445049120000004912002d385c40c35009445048a400000048a4002a8000440015d62809e0015eeadca8c350094450483980000048398028105d00c35008c93047c180000047c18024c000440015a5add78c350095528475180000047518021e85de8c35009555046e700000046e7001f600044001574a809e00158d281520015be282ba00161fa847c0016e32de50c35009557846800000004680001d285ea0c35008c5b045f500000045f500185800440015442df28c35009227845a300000045a30017905f98c350092408453c800000453c80155000440015132809e00152badfe0c35008c7b844c700000044c700171060e8c35008fd404421800000442180155800440014c9a809e0014faae1c8c35008cbf04358000000435800111062a8c3500898d842728000004272800a9800440014682e3b8c35008efa841cb00000041cb0008b864a8c35008a4c0410180000041018004380044001406a809e001437a81520014992e550c34f87c3e8402700000040270008f06790c350084e383ed78000003ed780053800440013742e9d0c35008b0c03d770000003d770000006c60c3500a03a83c488000003c4880000000440012b12809e001312a81520013d6284d600155caeec0c35009ff603b060000003b060000007138c34f89f4b039b180000039b180000000440011edaf370c35009ff4038110000003811000000004400118c2f900c35009f1c035980000003598000000401861a8053db419d900000019d900000000224008029404f400864561d230d402a3a00c5b8000000c5b80000011d2186a01539805d930000005d930000000089001cfd593e8c3500ab7c82aa08000002aa08000000044800dbba80f9800f42282bc00124fad36461a8052a8012d140000012d14000002fd430d4028d500836600000083660000000112002ab8bc03186a0142d903860000000386000000086e061a804c7f00bc80000000bc800000000228003d09404fc00493d6a0b1867d10373024a200000024a2000000aea8619843de64062c400000062c4000000022800249d6c1d186a0125ac012070000001207000000afcc61a80420d0031380000003138000000022800124d6c24186920f882006130000000613000000b0b061a8059d8000c240000000c24000002c26186a016760001840000000184000000b08461a8058ef4003040000000300000002c66186a016760000580000000032000000008a00003050140000061501f60000c3502ac0001865036200030d504ce00061a5063a000c355090f00186a525330030d4528b40061a852a1200c3505)⟩
def crest225RLLRRLLLLRRRList : ℕ → Entry := fun _ => crest225RLLRRLLLLRRRPage0
def crest225RLLRRLLLLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLLLRRRList crest225RLLRRLLLLRRRTree _ (by decide +kernel)
theorem crest225RLLRRLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRRR
theorem crest225RLLRRLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLRR
theorem crest225RLLRRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLLR
def crest225RLLRRLLLRLPage0 : Entry := .page
  ⟨⟨1,0,0x36e3,0xe301,0x11451,0xe4a,0x18a1,0x8fe4,0x2fbf⟩,Move.read,
  (Bits.readTree 7 0x66aa80f158c350000000c350000000753f0431e8c350000000c350027100003c00927c2c734c2740461a800000061a80484402730b774060370a6b3000000a6b282c12867e17dec0e15211f800000011f8005c240d4830d401fa18203a800000203a80c45e0010e007a12a027400927cbe4861a804221c2a390000002a39008948240861a8040ac01e960000001e960000000022000aae5641061a8044e501a4ac000001a4ac0000025a461a804844815d8c0000015d8c0000000220007a11404f000927d6b1c61a804a32c10ecc0000010ecc0000037f461a804aeac0bb84000000bb84000000022000493d657a30c44265fa040280004204028000001d70186a012c8c01726000000172600000000890009275953461a804be140306800000030680000025d9186a014423007460000000405000000008a00030d5014000061a502aa000c355041200186a506e10030d4508fa0061a85099f00c3505)⟩
def crest225RLLRRLLLRLPage1 : Entry := .page
  ⟨⟨1,0,0x297c,0xfd7a,0x12de1,0xdbe,0x1bbc,0x99b1,0x2f59⟩,Move.read,
  (Bits.readTree 7 0xc41800000186a000000186a000000080e4026e88c350000000c35001a5e8003c80927c2ca0841c9ec61a800000061a80490c036f170100e04313a650000013a6503cfb0b81806f0e4770d475000000d475000a70e1830d401f820220f000000220f00dab60010e007a12a026e00927cb0c030d4020c7e16932000001693205a88140a30d401f95a108f400000108f40129e00110005572b63430d4020d2e0d7b4000000d7b400000186030d4022c0a0b332000000b3320000000110003d08a027800493ebd6430d402395a08a5e0000008a5e000001366186a011f4002fac0000002fac000000008900124f5e1c8c350091f900cb60000000cb60000004a8861a1c4ccd002ab00000002a9c00000264b186a0145160073a0000000409000000008a00030d5013f00061a501f4000c355035d00186a5062d0030d4508420061a8508e700c3505)⟩
def crest225RLLRRLLLRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRLLLRLPage1)
    [crest225RLLRRLLLRLPage0]
def crest225RLLRRLLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
def crest225RLLRRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLRRLLLRLList crest225RLLRRLLLRLTree _ (by decide +kernel)
def crest225RLLRRLLLRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x9784,0xa908,0xa2bb,0xe61,0x514a,0x8a4c,0x28d8⟩,Move.read,
  (Bits.readTree 8 0xef3500346186a000000186a000000081b5826188c350000000c350000000003c80927c2eb822d9e17dd230d400000030d40128ae145c2c96a1bdde2ad0a000002ad0a0898c12f4186a00cc7215ae10000015ae1060640f3c186a0102da151a200000151a20b5cf00088003d095013d00493e58368c35008a18066a100000066a10173c8480061a8045b6c25894000002589401df40022400aae56a9830d402346410b7c0000010b7c000001677186a011df407b4b0000007b4b00000000890021915be48c350090e18384b000000384b00000065cc61a80494a8194c800000194c80000000224006ddd404f8007a1140aa000927d776230d4024fe60b280000000b280000001e35186a012b5904d270000004d27000000008900155c5867461a804b9d010368000001036800000261d186a0131cc0345d000000345d000000008a000f425014000124f5b4bc61a804ca1409e8c0000009e8c000002d00186a0134f101b040000001b04000000008a0009275b52461a804dcec04fbc0000004fbc000002d2e186a01381500d740000000d74000000008a0004935b3a061a804e6b401b840000001b84000002dfa186a013e310058b00000002e1000000008a0001865014000030d502ac00061a50418000c35506ee00186a50b2c0030d450d490061a850dfb00c3505)⟩
def crest225RLLRRLLLRRLLList : ℕ → Entry := fun _ => crest225RLLRRLLLRRLLPage0
def crest225RLLRRLLLRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x2f44,0x2ff3),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLLRRLLList crest225RLLRRLLLRRLLTree _ (by decide +kernel)
def crest225RLLRRLLLRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x9af4,0x5751,0x30e1,0x1634,0x1a37,0x746f,0x319a⟩,Move.read,
  (Bits.readTree 12 0x6946000002aff0000002aff00000010e806fd0060c22ecac000002ecac06d60001100249f0b0e01bd4415a242c65a000002c65a0d190119815b830ce4b13209000001320905dfc0b938c35006faa891db80000091db830310505c61a8041d9c3bea8000003bea81bf600022400f425404f80124f9731e30d4021d6a17c820000017c820794a1a2e186a01110609fb60000009fb6026a800089002dc65e288c350088978497d800000497d80ecd875ec61a8044550232bc00000232bc063283bb630d402232a10cac0000010cac0278c001120050dea027c005264be24186a01121707fd80000007fd800e820f7d0c350088d503ea88000003ea88064c07c2061a80448f81e8a4000001e8a40281000224009a19404f8009ba17e6a30d40224fe0eeac000000eeac00f841f9c186a01125f076050000007605006b20fcf0c3500895983a310000003a31002a5800448012c92809f0012e1afeec61a8044b0c1cbfc000001cbfc010903fde30d402257c0e55a000000e55a008a200112004a62bff7186a0112ee0705d000000705d002010800861a8044ca41babc000001babc001e00022800933d404fc00940140aa40095894132000989541b9c009eb14241800aae5602c186a01133506e260000006e26000210810061a8044d101b758000001b75800000002280092196042186a01137306d5b0000006d5b000000008a00246e5810061a8044fdc1b334000001b334000002070186a0113fb06c580000006c58000000008a00240c5014000243d581fc61a804515c1af48000001af4800000208a186a0114bc06b490000006b49000000008a0023aa582c461a804536c1ab38000001ab380000020b2186a01154b06a4a0000006a4a000000008a00234850140002379502ac0023db5831861a804563c1a714000001a71400000211e186a01154e0695a000000695a000000008a0022e75843461a80457e01a30c000001a30c000002137186a011612068470000006847000000008a002285501400022b65851861a80459b819efc0000019efc00000218a186a01164f067500000006750000000008a002223585d461a8045bf819ad00000019ad00000021c0186a0116d1066480000006648000000008a0021c1501400021f2502ac00225450584002318586bc61a8045de8196d000000196d00000021e9186a0117710653f000000653f000000008a0021605885061a8045e44193080000019308000002218186a01180c064340000006434000000008a0020fe5014000212f587d861a804632818ca00000018ca000000223e186a0119310622c000000622c000000008a00206b501400020cd58a1061a8046660184a000000184a00000022bd186a011a220601e000000601e000000008a001fa858c8061a804694c17c880000017c88000002350186a011af705e120000005e12000000008a001ee550140001f47502ac00200a506f000219158a6461a804757016f240000016f24000002298186a011f6c0597e000000597e000000008a001dc058ca061a804812815d0c0000015d0c0000023c0186a012126055060000005506000000008a001c3a50140001cfd5917461a804881414b100000014b1000000251c186a0122b8050860000005086000000008a001ab35970c61a8048cfc13074000001307400000002280067c1407d8006ddd41338007a114600000927d675f186a0124c50478c000000478c000000a48c61a804998410bcc0000010bcc0000000228005b8d6a23186a0128dc03a5e0000003a5e000000008a00155c5bbc861a804acc40c3ac000000c3ac000002ee9186a012d540279b000000279b000000008a000f425014000124f5bc4c61a804bff80892c000000892c000002f12186a0130b801d880000001d88000000008a000aae5bc3c61a804c58c062f400000062f4000002f02186a01321e013f600000013f6000000008a0007a0501400009275bbbc61a804cb6c03c840000003c84000002f0a186a0133db00c850000000c85000000bc0861a804d0780284400000028440000000228000f414050000124d6ef7186a013466007950000000795000000bb9c61a804d30c01460000000146000000002280009256efb186a013517003cb00000003cb000000bbc861a804d50800a2c0000000a2c00000002280004916efd186a01356a001e600000001e6000000bbe061a804d5fc00510000000050c00000002280002496f79186a01365900117000000008e000000008a000061501f60000c350362000186504ce00030d506f000061a509c8000c3550d5600186a5301e0030d45323d0061a8532f100c3505)⟩
def crest225RLLRRLLLRRLRList : ℕ → Entry := fun _ => crest225RLLRRLLLRRLRPage0
def crest225RLLRRLLLRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x2ff3,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLLRRLRList crest225RLLRRLLLRRLRTree _ (by decide +kernel)
theorem crest225RLLRRLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x2ff3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x2f44,0x2ff3),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLRRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] 2 0x2ff3 = ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x2ff3,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLRRLR
def crest225RLLRRLLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xbf96,0x6518,0x2782,0x1315,0x4dc9,0x7ab3,0x2cc4⟩,Move.read,
  (Bits.readTree 8 0x66a418d1861a800000061a80000002462c1ebbc5d210000005d20c00000001e00493e173b06c79861020c350000000c350030b2063189de487b2f0c350000000c350034b0860d061a80357dc50af00000050af015f70289030d40206922604800000260481190a00112007a12a027c00927cb613186a0111f60c2e2000000c2e202e3d0c7b8c3500888b84ec00000004ec00071706c9461a804516c22958000002295800e8400224009eb1404f800aae578e630d4022f4e0fcaa000000fcaa000001e28186a011b31078440000007844000000f690c35008ea203976800000397680000000448010052809f0010c8aff2861a8047b3c1b5f0000001b5f00000020ef186a0120350680d000000680d000000008a001cfd5885861a804871818a440000018a44000002333186a01239f05d0e0000005d0e000000008a0019f050140001b77502ab001e84504ca00249f58e1061a804990014b840000014b840000026cf186a01293e047900000004790000000008a00155c5b11461a804ab480f00c000000f00c0000032b7186a012b4d030530000003053000000008a000f425014000124f5ca7c61a804b5a409318000000931800000326f186a012f810190c000000190c000000008a0009275cb3861a804c4300498000000049800000032b3186a0131de00c650000000c65000000008a0004935ca3861a804cd7001b800000001a58000003365186a01367d005a100000002d6000000008a0001865014000030d502ac00061a50418000c35506f000186a50e050030d4510230061a8510d600c3505)⟩
def crest225RLLRRLLLRRRList : ℕ → Entry := fun _ => crest225RLLRRLLLRRRPage0
def crest225RLLRRLLLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLLRRRList crest225RLLRRLLLRRRTree _ (by decide +kernel)
theorem crest225RLLRRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLRRR
theorem crest225RLLRRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLRR
theorem crest225RLLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLLR
def crest225RLLRRLLRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x8dc,0x11ff1,0x1925e,0x15bc,0x5f5,0x9196,0x3952⟩,Move.read,
  (Bits.readTree 8 0xb5e200000186a000000186a00000008650823e20c350000000c350004d78003c80927c2c444c4cc61a8061a800000061a801388426c520082803861554001546155435668002100249f176e16bc20b8251827d000001827d0c8620e14308e41a3a62d712000002d712145c8132230d40226e0251880000025188127fe158230d402410e1dba2000001dba20cb88166430d4023be217c480000017c480534a001100067c2a0278006ddca03e0007a12a054600927cb77830d4022b16149c800000149c802464189830d40211d0125ea00000125ea0118a00110005b8cb9fc30d241fa86105420000010542000001c7230d40207800f316000000f3160000000110004f58a0278005572bf4e30d402148c0e0d6000000e0d6000001161186a0111dc067a000000067a0000000008900219159630c3500860182c680000002c680000000044800f42280f900124fae14861a8047e3011dac0000011dac000002016186a0114dd031f800000031f8000000008a00124f5b8c861a803def0061e400000061e4000002e40186a0118e500c4b0000000c4b000000b91861a804a640018a400000018a4000002e16186a014bbd002f400000001bd000000008a0001865014000030d501f600061a502ac000c355041700186a509050030d450c860061a850de700c3505)⟩
def crest225RLLRRLLRLLPage1 : Entry := .page
  ⟨⟨1,0x4650,0,0x12821,0x18a68,0x19db,166,0x91c0,0x3b2d⟩,Move.read,
  (Bits.readTree 7 0x75a400000186a000000186a0000000c4bd00000186a000000186a000000000780155cc58e22800000c350000000c350000000003c80927c2cc44d4cc0000061a800000061a80138803ac28d580000030d400000030d401b8e00010a0124f8b3e45a98c0000061a800000061a8035b6c238860b500000061a800000061a8033fb82b2061a800000061a800000061a8051da82edc61a8000000316f400000316f40af200022000dbb9404f000f425407c00124f9756c61a8000000291f400000291f40534c391061a8000000258b000000258b003e0c0022000b7197c08615cc000001e8b0000001e8b0000000022000aae5638430b90000000d1b0000000d1b0000001350186990000005a420000005a420000000089001e845013e00249f5da18c33e0000002381000000238100000048e630c9c00000064e400000064e4000000011400249eb7190c2d48000000c188000000c188000006e1861a80000000255c000000255c000002667186a0000000063100000003a8000000008a00030d5013f00061a501f5000c355036000186a506e60030d4509b50061a850b1700c3505)⟩
def crest225RLLRRLLRLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRLLRLLPage1)
    [crest225RLLRRLLRLLPage0]
def crest225RLLRRLLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
def crest225RLLRRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLRRLLRLLList crest225RLLRRLLRLLTree _ (by decide +kernel)
def crest225RLLRRLLRLRLLLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x18e8,0x10209,0x16ef3,0x1176,0,0x885d,0x39a3⟩,Move.read,
  (Bits.readTree 10 0xc4990391f186a000000186a0000000f8c609e19186a000000186a001f40000780124f859811055250c350000000c35002710053cc02115061a800000061a8025a00001e40249f1760176b00c0c014262000001426205e8f0eb430d2a1bf0830d400000030d4019ab6157a30d40236c22371000000237101204818e430d40254e41b70c000001b70c0a1781afe30d40261aa181c600000181c6063c21b5030d4025a5e152440000015244022dc001100064b4a02780067c2a03e0006ddca0548007a12a06ae00927cbbc630d402536413cda0000013cda0166e1cfe30d40258d012ff40000012ff400dbc1e8630d4026cc21344c000001344c014d21f5830d402681a13f9a0000013f9a022c200110005c4ea0278005d12a03e0005e9abd9830d402520a11ce60000011ce6002881e2430d40252ac1165c000001165c0000000110005a04bede30d40256621121a000001121a000001f9e30d40259ec10dd40000010dd400000001100056f8a027800587ea0548005b8cb031186a012e9f084c300000084c300000084b0c3500981e8414e000000414e00000000448014faac2e861a804b7581f974000001f974000000022400a4c9631830d40260be0f3fe000000f3fe00000126a186a0132940759c000000759c00000000890026255013e0027ac5035d002ab959aa0c35009a2e8389700000038970000004dc861a684beec1b2e4000001b2e40000000224008c61695c30d4025dcc0c7f2000000c7f20000000112004322b726186a01331505ba80000005ba8000000d070c35009af60298c000000298c0000000044800dbba809f000f42281ae80124faf63061a804dd54128fc00000128fc0000021ca186a01367b040c400000040c4000000008a00155c5939061a80498d40b29c000000b29c000000022800493d71d7186a01287401eb00000001eb0000000c89861a804ae940505c000000505c000000022800249d709d186a0134a700bc10000000bc1000000c29861a804ec740178400000017840000030ab186a013e3c002f100000002f1000000c2b461a804ff1c005dc00000005dc0000030f7186a0142db000c2000000006d000000008a000061501400000c3501f6000186502ac00030d5036200061a504ce000c35506ef00186a513a10030d4517d60061a85192000c3505)⟩
def crest225RLLRRLLRLRLLLLList : ℕ → Entry := fun _ => crest225RLLRRLLRLRLLLLPage0
def crest225RLLRRLLRLRLLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x49b3)] :=
  cover _ crest225RLLRRLLRLRLLLLList crest225RLLRRLLRLRLLLLTree _ (by decide +kernel)
def crest225RLLRRLLRLRLLLRLPage0 : Entry := .page
  ⟨⟨1,0x7d00,0,0x12570,0x1a316,0x1d99,0,0x8371,0x3f5a⟩,Move.read,
  (Bits.readTree 9 0x3829800000c350000000c3500000005df9000000c350000000c3500000006abd000000c350000000c350000000003c009eb12808e00aae62c62480000061a800000061a8000000001e40493e170e26d820000030d400000030d4009c4010f8a2a9800000c350000000c350079180004300493e2d22169cb00000186a000000186a00dbed08e41834600000186a000000186a00c4320ac1186a000000186a000000186a013ac70bcd186a0000000e69b000000e69b0579c0c59186a0000000c160000000c16002e76000880033e15013c0036ee501f0003d09502a400493e5d07186a0000000adf4000000adf40256e0df7186a00000009d270000009d27018120e6f186a000000095110000009511013d700088002c3f5013c002dc65ef2186a00000008d9f0000008d9f010310f781865200000082ba00000082ba0072f0008800293258078c30b0000003cc10000003cc10000004300618c0000001d4a0000001d4a00000000224009895404f8009eb140a9800aae562b430c20000000dad2000000dad200000130b186480000006508000000650800000000890021915a880c3398000002e410000002e410000005e1461a440000014f340000014f340000000224006ddd404f8007a1140aa000927d752230d38000000956c000000956c000001e6f1868500000040bf00000040bf000000008900155c58b34616fc000000b2ac000000b2ac000000022800493d718c185ae00000017280000001728000000c76c6197800000031000000002f680000031e71869a000000061e00000005eb000000c77861a800000000b640000000b6400000322e186a0000000018400000000d8000000008a0000c350140000186501f600030d502ac00061a50362000c355058200186a50d440030d4510c70061a85122a00c3505)⟩
def crest225RLLRRLLRLRLLLRLList : ℕ → Entry := fun _ => crest225RLLRRLLRLRLLLRLPage0
def crest225RLLRRLLRLRLLLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe2e),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRRLLRLRLLLRLList crest225RLLRRLLRLRLLLRLTree _ (by decide +kernel)
def crest225RLLRRLLRLRLLLRRPage0 : Entry := .page
  ⟨⟨1,0,0x92a7,0x8160,0x841f,0x215c,0x1a03,0x716d,0x33fe⟩,Move.read,
  (Bits.readTree 9 0x2b0783de58c350000000c35000000061c704b8a8ba62000000ba62000000003c00927c2ddc87dbe044d78bba1800000bba18234a86e90909a86c2b8c350000000c35003ec00004400493e2da405c5543812852f980000052f98151743ab630d401e4a230b240000030b241af281f52186a010e7d11802000001180207b32090b061a80433983c050000003c05015830256b186a010f420cad0000000cad0036ea0008a0033e1501400036ee501f5003d09502aa00493e59ef861a80440cc2eba8000002eba80b1782892186a0111000aa85000000aa85020810008a002f4d5a72c61a804476828c580000028c5806cb42a3b186a01127209bf80000009bf8015f10008a002d025aae861a8044b28250f800000250f803f1c2b0c186a0113c608c7f0000008c7f009640008a002b7c50140002c3f502ac002dc65af8461a8044ddc21d8c0000021d8c017782c2e186a0114c9080e800000080e8000700008a0029f55b1cc61a80459381f200000001f200000000022800a4c96dbe186a0117f40780a000000780a000000bc8461a804666c1ce3c000001ce3c000000022800989540500009eb140d8800aae56fea186a011c9706b790000006b79000000ca7c61a80485bc18a980000018a98000000022800864574ec186a0127720533a000000533a000000008a001e84501f600249f5e87c61a804cb58101d400000101d40000039cf186a01386502ce90000002ce9000000008a00124f5e91861a804f194082900000008290000003a21186a013e0a0163a000000163a000000008a0009275e6ec61a805027802e680000002e68000003afe186a014878009d3000000050c000000008a00030d5014000061a502ac000c355041800186a50e0c0030d4511970061a8512ff00c3505)⟩
def crest225RLLRRLLRLRLLLRRList : ℕ → Entry := fun _ => crest225RLLRRLLRLRLLLRRPage0
def crest225RLLRRLLRLRLLLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xe2e,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] :=
  cover _ crest225RLLRRLLRLRLLLRRList crest225RLLRRLLRLRLLLRRTree _ (by decide +kernel)
theorem crest225RLLRRLLRLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] := by
  refine Covers.join 0 0xe2e ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xe2e = ![(0xde2,0xe2e),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLLLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] 0 0xe2e = ![(0xe2e,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLLLRR
theorem crest225RLLRRLLRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] 3 0x49b3 = ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLLLR
def crest225RLLRRLLRLRLLRPage0 : Entry := .page
  ⟨⟨1,0x7d00,73,0x121a8,0x19637,0x1ff0,0x447,0x8ef6,0x44f3⟩,Move.read,
  (Bits.readTree 11 0x1ae7c0000061a800000061a8000000318dc0000061a800000061a8000000001e0055731622c800de830d400000030d4000000000f20249f0bf31358900000186a000000186a004e200b0c517cc445c061a800000061a8034bc0002180249f169f8b2240632d0c340800000c340884f804430bed5873e08c350000000c35007b17056d8c35007b7e8c350000000c3500976305d78c35008dbd0c350000000c3500cf57860b8c350092d086471000000647101d87800440019f0a809e001b77280f8001e84a815200249f2e730c35009f54855f380000055f380a4a06a10c35009b4d0513300000051330077e800440017a6aed78c350099f184d3a8000004d3a8057787178c3500988c0495a000000495a0023987368c350094aa8479300000047930015d000440015be2809e00161fa80f80016e32f590c3500972c045fa00000045fa000b5877d8c35009d3804459800000445980000000440014faafaa0c3500a6900434c000000434c0000007d70c3500a6900423e800000423e8000000044001437a809e0014992fec8c3500a6ac040028000004002800000429061a80556841f054000001f0540000000224009895404f4009eb14103400aae5634a30d402ada20f406000000f40600000120c186a01566407755000000775500000000890023db593b8c3500aeee03a6d0000003a6d0000004b3861a80562e41c644000001c6440000000224008951404f8008c61668a30d402a8e40de9e000000de9e0000013bc186a0158b906ccb0000006ccb00000000890020cd59e70c3500ad468332980000033298000000044801005280f98010c8ad30c61a8057190182f800000182f8000002ba030d402b8720b90e000000b90e00000001120039fab711186a0164be056590000005659000000c3c8c3500b25f028d200000028d20000000044800cf82809f000dbba8154000f42283cd80124fae78c61a805383c12e800000012e80000003b6630d4028f3a084f400000084f40000000112002ab8b1630c3500a0b101cc20000001cc2000000534c30ce8227f205e260000005e260000000114001e84a028000249eba000c3118836f811f100000011f1000000684a30c301fbdc030660000003066000000011400124eba1a0c33507ef500907800000090780000068b430cb22113c0185200000018520000000114000926ba458c32507ee9802f200000002f2000000698230cd81fcfc005e400000005e4000001a5c8c341078ed800bc80000000bc000000696630d1c1d90000176000000017600000186980e55500002000000000000000000790000305012f000061501e50000c35029b0001865035100030d504bd00061a50629000c35508ff00186a518830030d451c060061a851d6900c3505)⟩
def crest225RLLRRLLRLRLLRList : ℕ → Entry := fun _ => crest225RLLRRLLRLRLLRPage0
def crest225RLLRRLLRLRLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRLRLLRList crest225RLLRRLLRLRLLRTree _ (by decide +kernel)
theorem crest225RLLRRLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x43eea = ![(0xde2,0xe7b),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x43eea = ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLLR
def crest225RLLRRLLRLRLRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,414,0x1213b,0x19e49,0x2188,2,0x7f7c,0x4487⟩,Move.read,
  (Bits.readTree 9 0xd2500000030d400000030d400000017a040000030d400000030d40000001a1bc0000030d2a0000030d2a00000000f0027ac4a023802ab98b130e009c4186a000000186a000000000790124f85af84d9f861a8061a800000061a801388037c146900b91f1868100000186810f0790008600927c5db22d4781d77430d400000030d401c00615a0308e21d08630d400000030d4018d3419e030d40229d6251ee00000251ee140a41ca830d4023a3a1bd9a000001bd9a0a3e61eb830d402561c17790000001779003b761f4c30d4024e3815960000001596002216001100064b4a02780067c2a03e0006ddca0548007a12a06b000927cb01a186a0121f80a40d000000a40d00c6b085b0c35009a9204e920000004e92003a5043b861a8047d24262a800000262a8012600022400ba25404f800bd35626a30d4023bf812a380000012a38005da1182186a011cde091cf00000091cf0018200089002d0258de0c350088d9047018000004701800ea0004480161fa80f98016e32c9b061a8046e042212c000002212c00000267a30d4027dd6107c000000107c00000000112005264b3f9186a013b4a07e580000007e58000000a6e8c35009ea483d1f0000003d1f0000000044801312a809f0013d62815400155cad66061a804d4b01cb44000001cb44000002f5c30d40284a60d28e000000d28e0000000112004322ba18186a01434805f320000005f32000000e880c34f89fb102adb8000002adb8000000044800dbba809f000f422815400124fac1a030d40280900993e000000993e0000012cc8c35009b27821d300000021d30000000045000aae2d76030d3c21e1c073280000007328000001a3b0c3298888a01766800000176680000000450007a1280a0000927aeb8e30ca01ed96046b400000046b40000019870c3220831080bce0000000bce0000000045000493ae58230c7a2128c017c600000017c6000001b118c33e082be802ed00000002ed0000006c5a30d4020e90005d800000005d8000001c56186a016a67001d9000000010f00000000890000c35013f000186501f500030d502ab00061a50417000c35506ef00186a510d50030d45150c0061a85167000c3505)⟩
def crest225RLLRRLLRLRLRLList : ℕ → Entry := fun _ => crest225RLLRRLLRLRLRLPage0
def crest225RLLRRLLRLRLRLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x43eea),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRLRLRLList crest225RLLRRLLRLRLRLTree _ (by decide +kernel)
def crest225RLLRRLLRLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x5183,0xb529,0xdfe2,0x1fd8,0x98d,0x7797,0x3c6b⟩,Move.read,
  (Bits.readTree 11 0xa4cf00000186a000000186a0000000d641dbfe057802f482000002f48206d600010e0249f0bc20497cc1efe85857000000585700fa0027c451204341b8591c000000591c016980002200249f160382e6ce1bf5e26ad60000026ad609eba169f184350e58d186a000000186a00f18e0b460c350084e307d880000007d8803c4a0667c61a80436a035060000003506011e90384830d40219441a400000001a400092d81ca1186a010cc60be94000000be94039450008900325a5013e0033e1501f30036ee502a8003d095035d00493e5ece8c350086c20593b000000593b01274076d461a80437f028f800000028f80048f00022400c0417c9430d4021b7a141300000014130020081e6f186a010df909d7d0000009d7d00dee00089002eeb5f338c3500875604c1d8000004c1d804be07a9061a8043b9025b6c0000025b6c024b00022400b89d404f800ba2540aa000bd357dda30d4021dee12b840000012b84011241ef5186a010f000933300000093330065b00089002d955f730c350087f4048ff80000048ff802d607d3c61a80439902414400000241440112c0022400b4cd404f800b5917e3430d4021f6e11c2c0000011c2c004f61f3b186a010fa908ca20000008ca20016800089002cd15fb40c350087b5045b780000045b78004f07d9861a80440e022bc80000022bc8002c80022400b1bd404f800b28140aa000b4097ef830d40220a8113a000000113a0000001f96186a0110970894600000089460000000089002c0e5fe70c350088238446100000044610000007f4061a8044434220f400000220f40001c0022400aeb1404f800af757fe030d402225410f5e0000010f5e0000010058c350088b104393800000439380003800450015a5ac07830d402228010d400000010d400000210278c350088d30430b800000430b8000180045001574a80a000158d281558015be282bf80161fa85938016e32c0c030d402242210b160000010b160000610540c350088b984284800000428480000000450015442c11430d402254e107d800000107d800000001140054aeb0578c350089b604169800000416980000041ea30d402277c1039800000103980002a00114005326a02800053eab0958c35008a2804058000000405800006042ac30d4022a100ff26000000ff2600000001140051a0b0e80c35008a3e83f438000003f43800000443230d402296e0fae6000000fae6000000011400501aa02800050dea0558005264b1050c35008b1c83d9d8000003d9d800000453230d4022dec0f21c000000f21c0000000114004dd0b18a0c35008c0b03b718000003b71800000474830d40231ec0e990000000e9900000000114004ac4a0280004c4aa0558004f58a1224005572b1dc8c35008d988384a800000384a80000048de30d4023dde0d854000000d8540000000114004630b2c00c350090cf8340180000034018000004de430d40246aa0c7d2000000c7d20000000114004014a0280004322b3a88c350093d682dc50000002dc50000004b5e30d4026dce0a48a000000a48a00000001140036eea0280003d08a083000493eb6da0c3500971801eed8000001eed8000006ad030d40260e8056bc00000056bc000000011400249ebacd0c35009ce58101d800000101d8000006b4a30d402747002b3e0000002b3e000000011400124ebadb8c35009f358081480000008148000006b6030d4027c9e015be00000015be0000000114000926ba8c8c35009fdf002e100000002e10000006a6430d402817e005cc00000005c4000001a9f8c3500a09a800ba00000000b80000004e34186a0143d9000020000000000000000008b000061501410000c3501f7000186502ad00030d5041900061a50585000c35506f100186a524040030d4528420061a8529a900c3505)⟩
def crest225RLLRRLLRLRLRRList : ℕ → Entry := fun _ => crest225RLLRRLLRLRLRRPage0
def crest225RLLRRLLRLRLRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRLRLRRList crest225RLLRRLLRLRLRRTree _ (by decide +kernel)
theorem crest225RLLRRLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x43eea = ![(0xde2,0xe7b),(0x42298,0x43eea),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLRL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] 1 0x43eea = ![(0xde2,0xe7b),(0x43eea,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLRR
theorem crest225RLLRRLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRLR
def crest225RLLRRLLRLRRLLPage0 : Entry := .page
  ⟨⟨1,0x38a4,475,0x123e6,0x18b6f,0x1c8f,17,0x8647,0x3f5a⟩,Move.read,
  (Bits.readTree 9 0x1bb780000061a800000061a80000002f3840000061a800000061a8000000358a40000061a400000061a4000000001e004f5894047005573162e460172430d400000030d4000000000f20249f0b74133d0186a0186a000000186a004e200ff8a2a98474f8c33e000000c33e073040004280493e2d03169860ebba186a000000186a00d58b08c1184260db59186a000000186a00bddd0a7e186a010f82149e700000149e70d0040b88186a011c2b0e41c000000e41c054c70c17186a0114510b889000000b88901bdc000880033e15013c0036ee501f0003d09502a400493e5cc8186a0112290a6ea000000a6ea0140e0db9186a0113280979600000097960081e0e31186a010e5b0901d000000901d0046c00088002c3f5013c002dc65eb5186a0108d90896a000000896a001820f4d186a011eb2083ed00000083ed00000000880029325fc2186871039207ba60000007ba600000000880027ac501f0002ab958978c3500910d8394d800000394d8000004b6c61a744e9701a4a8000001a4a80000000224008645698a30d40284c20bd2c000000bd2c000001738186a01457a055cd00000055cd0000000089001b775013e001e84502a800249f5d0e8c3500a0b1825a500000025a500000077e061a804f5cc1086c000001086c000000022400557174c430d4027db8068fa00000068fa00000150f0c34d8893001789000000178900000000450007a12809f800927ae25a30cd22020a0478600000047860000018a00c33187f0300c0a0000000c0a0000000045000493adfac30c92228660180200000018020000018c28c349888a2802fb00000002fb000000631830d40258b4005f600000005f6000001ab0186a016a94001db000000010f00000000890000c35013f000186501f500030d502ab00061a50417000c35506ec00186a50df80030d45117b0061a8512dd00c3505)⟩
def crest225RLLRRLLRLRRLLList : ℕ → Entry := fun _ => crest225RLLRRLLRLRRLLPage0
def crest225RLLRRLLRLRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRLRRLLList crest225RLLRRLLRLRRLLTree _ (by decide +kernel)
def crest225RLLRRLLRLRRLRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0,0x125a7,0x18c4f,0x1e02,348,0x913a,0x3fd9⟩,Move.read,
  (Bits.readTree 8 0x36f7800000c350000000c350000000522e000000c337800000c3378000006e2d000000c350000000c350000000003c009eb12808e00aae62c4d280000061a800000061a8000000001e40493e1678135b100000186a000000186a004e200d3c4ff700000061a800000061a8048440002180249f17690b1d7800000c350000000c35008ba0059d0bf3e000000c350000000c35007ac4071d0c350000000c350000000c35009b6f07700c3500000006d790000006d7902b8280044001b772809e001e84a80f800249f2c37861a80000002959c000002959c0560823f030d400000012bdc0000012bdc01c7600112005b8cb346186a000000088720000008872008800a640c3310000003ce38000003ce380000000448013d62809f00155cada7461a08000001c364000001c36400000318e30d2a000000cfae000000cfae0000000112004322baf21862f000000578600000057860000000089001e84501f300249f5876c618a800000112880000011288000002d31185c00000002f140000002f14000000008a00124f5ca00616640000005fd00000005fd000000329d186240000000bf70000000bf7000000caa46199000000017e800000017e8000002233186a0000000037c0000000202000000008a0001865014000030d501f600061a502ac000c355041800186a5090b0030d450bda0061a850d3e00c3505)⟩
def crest225RLLRRLLRLRRLRList : ℕ → Entry := fun _ => crest225RLLRRLLRLRRLRPage0
def crest225RLLRRLLRLRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRLRRLRList crest225RLLRRLLRLRRLRTree _ (by decide +kernel)
theorem crest225RLLRRLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x43eea = ![(0xe7b,0xf14),(0x42298,0x43eea),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRRLL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] 1 0x43eea = ![(0xe7b,0xf14),(0x43eea,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRRLR
def crest225RLLRRLLRLRRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,64,0x12285,0x185ea,0x212f,0x432,0x724e,0x4649⟩,Move.read,
  (Bits.readTree 9 0xc2fc0000030d400000030d4000000186140000030d400000030d4000000000f002ab98b0e5f007d0186a000000186a000000000790124f85fd899c9800000c350000000c35002710052e289061f5a630d400000030d401cd460010c0124f8b52c5a71423c1861a800000061a803497c226860dc832aa061a800000061a80304f8291061a80412f06103800000610384e3582d6061a80480fc3aa68000003aa6816d3c2f4061a8042a30305ec00000305ec0ab8c0022000cf85404f000dbb9407c000f42540a900124f9726861a80482cc2bf58000002bf5807a3033e061a80471c029a480000029a48066000022000bd35759061a8046ac4279a000000279a005538375861a8045724259680000025968044300022000b0fd404f000b719794c61a7c3e4d023c080000023c08035dc3b8861a803e5e8222bc00000222bc02c280022000a4c97dc8618a8448ec1f394000001f39400000203630c881f2360f0f0000000f0f00000000112004c4aa027a004f58a054a005572b0d5186570fe3e0740900000074090000008d00c33787ed9037e000000037e0000000004480118c2c950619743f6c81a1fc000001a1fc0000000224008645689030d3420cf20c066000000c0660000016a7186a013d86056b400000056b40000000089001b775013e001e845035d00249f5cc98c3500a2db026878000002687800000756461a8051ea810ebc0000010ebc000000022400557162471868b11599039b600000039b6000000a4b461928484940bb68000000bb680000000228003d094050000493d7234185610f33a018040000001804000000d62c617cc3edc402f200000002f20000003596186470ec23005e100000005e1000000d68c619ac3d99400bc00000000bc00000037df186a0164160019600000000d6000000008a0000c350140000186501f600030d502ac00061a50362000c355063800186a50f620030d4512e50061a85144800c3505)⟩
def crest225RLLRRLLRLRRRList : ℕ → Entry := fun _ => crest225RLLRRLLRLRRRPage0
def crest225RLLRRLLRLRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRLRRRList crest225RLLRRLLRLRRRTree _ (by decide +kernel)
theorem crest225RLLRRLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRRR
theorem crest225RLLRRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLRR
theorem crest225RLLRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRLR
def crest225RLLRRLLRRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x157e,0x10ec4,0x167f3,0x15f7,0x1bcc,0x8e13,0x43c3⟩,Move.read,
  (Bits.readTree 8 0x2d2140000061a800000061a80000003faf00000061a800000061a800d4fc001e00493e165e40196c230d400000030d4009c40148480bd92186a000000186a00a4100007900927c5e08b727066150bf78000000bf7804b81061a3052819ad62602000000260200cb3e12d461a803fde03cfd0000003cfd014cd80021c00f425404e40124f97500c35008738052be80000052be80d708744186a01068b07e260000007e260008d00087002ab9596d186a0117bd06ce20000006ce2000000c3b186a0125d805ae70000005ae70000000088001e845013c00249f5fc4186a012aa0046ac00000046ac000000a808c3500941d8187c000000187c0000000044800927afe8861a804a1ec069dc00000069dc000003647186a01296f00c930000000c93000000d93061a804c914019340000001934000003670186a01420a0031400000001c4000000008a0001865014000030d501f600061a502ab000c355041400186a506e20030d4508f80061a850a4200c3505)⟩
def crest225RLLRRLLRRLPage1 : Entry := .page
  ⟨⟨1,0,0x64a5,0xcc4d,0xd682,0x1869,0x3a35,0x889d,0x3488⟩,Move.read,
  (Bits.readTree 8 0x1b74e0000030d400000030d4000000102ad05810186a000000186a000000000790124f8580112e5b064d517765000001776502f2e0834143270c8f817936000001793505a9f0008800927c582a0b9b105e8c8ae58000000ae5802de885aa861a8032220583d800000583d824a2424b030d40214721f8ae000001f8ae0c2a000112007a12a027c00927cb7af186a010ec20ac82000000ac82016e20dac8c350088600483a800000483a8003a073f461a8044fc0217fc00000217fc0000000224009eb1404f800aae57b5e30d40237b40f868000000f868000001f94186a012010072b900000072b900000000890021915878461a8048fe41a418000001a418000002477186a01284d05efd0000005efd000000008a001b7750140001e84502aa00249f59f5061a804aec014e540000014e54000002bb3186a012f8c046bb00000046bb000000008a00155c5c84061a804bd7c0ca40000000ca40000000022800493d7510186a0140c7024e300000024e3000000d23061a8051010067040000006704000000022800249d73ed186a01484900d9e0000000d9e000000d07c61a80529f401af00000001af00000034c2186a0151740047b0000000277000000008a0001865014000030d501f600061a50362000c355058400186a50a790030d450c980061a850e0000c3505)⟩
def crest225RLLRRLLRRLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRLLRRLPage1)
    [crest225RLLRRLLRRLPage0]
def crest225RLLRRLLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
def crest225RLLRRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLRRLLRRLList crest225RLLRRLLRRLTree _ (by decide +kernel)
def crest225RLLRRLLRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x4db1,0xd945,0x1056c,0x1c69,0x2bc3,0x8295,0x3b29⟩,Move.read,
  (Bits.readTree 9 0x1acce0000030d400000030d40000001051c063c3186a000000186a000000000790124f858d4259da18b2430d400000030d400f9ce17a02dbc61b34a2980600000298060b4dc120a183030d6d21676e000001676e0952008010c350081c187c1d0000007c1d027f880044801e84a809f00249f2cd4461a80444542f41c000002f41c08f58285830d402232a14090000001409001d8800112005b8cb4b9186a01156408a9b0000008a9b000000b640c35008b2f8432300000043230000005d8461a80462fc207a400000207a40000000224009895404f8009eb1407cc00aae5702e30d40235780fb0e000000fb0e0000018ea186a011c7d0791c000000791c00000000890023185ce48c35008f2683a4f0000003a4f0000006a9861a80481ac1c028000001c0280000000224008029404f800864576fa30d40245a80d6b6000000d6b6000001cd2186a0123d5066b800000066b80000000089001cfd5ee60c35009335030fa00000030fa0000007c0461a804a25417434000001743400000002240067c1404f8006ddd40aa0007a11415f000927d6042186a012abf05795000000579500000086fc61a804b1fc1462c000001462c0000000228005b8d60fa186a0131e4044b300000044b3000000008a00155c593e861a804d4080e3d4000000e3d4000002d43186a01337f02e530000002e53000000008a000f425014000124f5d5e461a804d77c0950400000095040000035f1186a013600018340000001834000000008a0009275d42c61a804ec90034840000003484000003532186a013e6d006820000000682000000d53061a804ffe400d180000000d04000002d91186a014479000ea0000000083000000008a0000c350140000186501f600030d502ac00061a50418000c35507a600186a510d70030d4512f50061a8513a800c3505)⟩
def crest225RLLRRLLRRRLLList : ℕ → Entry := fun _ => crest225RLLRRLLRRRLLPage0
def crest225RLLRRLLRRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x30a2,0x3151),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRRRLLList crest225RLLRRLLRRRLLTree _ (by decide +kernel)
def crest225RLLRRLLRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x563b,0xc4c0,0xe682,0x2197,0x26e9,0x7b3a,0x3fcd⟩,Move.read,
  (Bits.readTree 11 0xcec600000186a000000186a0000000ed86098b2186a000000186a000000000780124f85e1024f8a1855630d400000030d400ff3a116416ffe0cb5515c040000015c0406a9b0b1e8c23b871358b3f1000000b3f104da7059e061a80406504c624000004c624295ac2d0630d4021ddc1e0e2000001e0e20fcba00112006ddca027c007a12a03e600927cbab1186a010d910b84a000000b84a022f40dfe0c3500873a84f128000004f12807e0800448016e32f92461a80439942465c000002465c019203e3230d4021ec61100c000001100c0000000112005264bee4186a011550083180000008318000000fd60c35008be583f7f0000003f7f0000000044801312a809f0013d62815400155cac12e30d40233d60f5b6000000f5b60000010da8c35008dd683b588000003b58800000004500118c2c5a430d4023b6c0e4da000000e4da0000012058c35008fd88370e800000370e8000000045001005280a00010c8aca3c30d40244c80d344000000d3440000013640c350091e10329f000000329f0000000045000e7eaccb630d402522c0b48c000000b48c00000001140036eea03ec003d08a099c00493eb4c40c350096600273380000027338000005ad430d4026184084c200000084c20000000114002ab8b9f10c3500986f817eb00000017eb0000000045000927af4a630d4027182046ca00000046ca000001d390c35009ce100bd08000000bd08000000045000493af31030d4027bfc019b200000019b2000001cd88c3500a0550032e000000032e000000739430d40283c4006540000000654000001d710c3500a13e80115800000011580000074fa30d4028518002fa00000002fa0000000114000124bd90186a0145170004200000000250000000089000061501f50000c3502ab0001865036100030d5041700061a50583000c35507a500186a510dd0030d4513b10061a85146400c3505)⟩
def crest225RLLRRLLRRRLRList : ℕ → Entry := fun _ => crest225RLLRRLLRRRLRPage0
def crest225RLLRRLLRRRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x3151,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRRRLRList crest225RLLRRLLRRRLRTree _ (by decide +kernel)
theorem crest225RLLRRLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x30a2,0x3151),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRRRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] 2 0x3151 = ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x3151,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRRRLR
def crest225RLLRRLLRRRRPage0 : Entry := .page
  ⟨⟨1,0,0x79e6,0x9c00,0x8f20,0x1f6b,0x3301,0x762b,0x3d00⟩,Move.read,
  (Bits.readTree 8 0x5070800000c350000000c3500000005917856668c350000000c350000000003c00927c2c5808a7e85a308c239000000c23903c080456c5aa143687852958000005295815e4c2a1a302be1e65828db80000028db80db1013bd186a010d840e012000000e01203c8400089003d095013e00493e5d8f0c3500874f060028000006002813cd870a061a8043f742831c000002831c03fac0022400b7197a7830d40224d6114b000000114b0000341e44186a01172208145000000814500000000890027ac5013e002ab95852c61a8045f081f334000001f334000002227186a0119c90783c000000783c000000008a00231858c4c61a8046f501ce70000001ce70000002430186a011da106ef80000006ef8000000008a00200a501400021915930061a80483081a778000001a77800000262c186a012223064a900000064a9000000008a001cfd5929861a804a268168a400000168a40000000228006ddd407d8007a114133800927d6785186a012c39050030000005003000000ac4861a804bfb811648000001164800000002280055716eec186a01348b03a690000003a69000000d21461a804e2bc0ba58000000ba580000000228003d094050000493d7a54186a013d9b024350000002435000000e84c61a804fe8c063600000006360000000022800249d798f186a01434e00d0c0000000d0c000000e73461a805153c019b400000019b4000003ad3186a014a94004500000000252000000008a0001865014000030d501f600061a50362000c355063a00186a50e080030d4510270061a8510db00c3505)⟩
def crest225RLLRRLLRRRRList : ℕ → Entry := fun _ => crest225RLLRRLLRRRRPage0
def crest225RLLRRLLRRRRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLLRRRRList crest225RLLRRLLRRRRTree _ (by decide +kernel)
theorem crest225RLLRRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRRRR
theorem crest225RLLRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRRR
theorem crest225RLLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLRR
theorem crest225RLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLLR
def crest225RLLRRLRLLLPage0 : Entry := .page
  ⟨⟨1,0,0x4c91,0xe467,0xfe40,0xe70,0x1c84,0x8939,0x2b8c⟩,Move.read,
  (Bits.readTree 7 0x6877800000c350000000c3500000007fd40363e0c350000000c350000000003c00927c2c4e283a34861a800000061a801388023113fef0c9bb1854e000001854e070f30008600927c5b762dbfe1bb8e2ad80000002ad800a3641554307de1aef42f620000002f62013bee148e30d40207a62b492000002b49217f4614ee30d40210c21c73c000001c73c08d2800110006ddca0278007a12a03e000927cb7a430d4020c9c13ed00000013ed0007c2184230d4023118122d200000122d20000019b230d40237bc10e380000010e380000000110004f58a0278005572bb4c30d4023d860f7ee000000f7ee000001d5830d40241440e03c000000e03c0000000110004322b070186a011d4705f2c0000005f2c0000000089001e84501f100249f5a078c350090d80256500000025650000006d8461a8047f700cc34000000cc34000000022400493d667b186921225201b100000001b100000009b1861a804abac03cf800000039a80000026f7186a01368600795000000044e000000008a00030d5014000061a501f6000c355036000186a507990030d450a680061a850bbf00c3505)⟩
def crest225RLLRRLRLLLList : ℕ → Entry := fun _ => crest225RLLRRLRLLLPage0
def crest225RLLRRLRLLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4798)] :=
  cover _ crest225RLLRRLRLLLList crest225RLLRRLRLLLTree _ (by decide +kernel)
def crest225RLLRRLRLLRPage0 : Entry := .page
  ⟨⟨1,0,0x96cf,0xaaa2,0x9fd7,0x1640,0x425e,0x7b1e,0x2ce8⟩,Move.read,
  (Bits.readTree 8 0xf1d800000186a000000186a0000000898a8202b8c350000000c350000000003c80927c2efe119240aef1186a000000186a000000092a13d340c19a186a000000186a004eb00008800927c5da7165360e3bb186a000000186a0070320a630c3500722b8b3d3000000b3d3037a584bb461a8042af43deac000003deac0fcdc0022400f425404f80124f9727c30d40220a41a932000001a932054b819f2186a0112d70b100000000b1000101500089002dc65da08c35008a6184c7b0000004c7b000128734061a8045fc4238b800000238b80000000224009eb1404f800aae57be830d4023aaa107d200000107d2000001fee186a0120c60798c000000798c00000000890021915875c61a80495101bb7c000001bb7c0000023fc186a012a0d063ea00000063ea000000008a001b7750140001e84502aa00249f59a1861a804bbe0162a800000162a800000299d186a01340d04d1e0000004d1e000000008a00155c5ba6861a804d7140d9c4000000d9c4000000022800493d743f186a013a02027c100000027c1000000d00461a804f1f806cd40000006cd4000000022800249d736b186a01403200e4f0000000e4f000000cf5061a805089801f5c0000001dc4000002063186a01474d005f6000000032d000000008a0001865014000030d501f600061a50362000c355058400186a50b2e0030d450d4c0061a850eb300c3505)⟩
def crest225RLLRRLRLLRPage1 : Entry := .page
  ⟨⟨1,0,0x91f3,0xb1e1,0xa055,0x1602,0x4297,0x7c1e,0x2da1⟩,Move.read,
  (Bits.readTree 7 0x1cf200000030d400000030d4000000117ad03857186a000000186a000000000790124f85dea23bf4154b630d400000030d400000011e227b101813430d400000030d4009f2e001100124f8bfca2e60c1925e2c3be000002c3be086dc14bf186a00e1181638d000001638d06bf809630c350084c387dba0000007dba0213680044801e84a809f00249f2da3861a80451602ba84000002ba84034e833a630d4022d7e1215e000001215e0000000112005572bc2a186a011ff807c270000007c27000000810c61a804998819a000000019a000000000228007a11404fc00927d64ef186a012f4c04f8a0000004f8a000000b92061a804d4140d9dc000000d9dc000000022800493d739b186a013af501d140000001d14000000cfe861a804fca0039300000003930000003505186a01490d00a2c000000056b000000008a00030d5014000061a501f6000c355036200186a506370030d4508550061a8509bc00c3505)⟩
def crest225RLLRRLRLLRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRLRLLRPage1)
    [crest225RLLRRLRLLRPage0]
def crest225RLLRRLRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
def crest225RLLRRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLRLLRList crest225RLLRRLRLLRTree _ (by decide +kernel)
theorem crest225RLLRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRLLR
def crest225RLLRRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x9579,0x9e48,0x7cea,0xd9d,0x483e,0x84e4,0x2a56⟩,Move.read,
  (Bits.readTree 8 0xb00803051186a000000186a0000000cb7a079bd186a000000186a000000000780124f85c44426cc3060861a800000061a801f4682a9c58890365fc5904c000005904c1269c256c30d40199362d8f4000002d8f40ec7e1d6430d402026225d380000025d3810e7000110007a12a027a00927cbf2830d4022544185b600000185b60523e1149186a0114a0090b200000090b20063400089002ab95a0b0c35008c9d840b680000040b680000054d461a80472ec1dd40000001dd4000000002240086456cee30d402408c0d9e4000000d9e40000017ec186a0123d70624f000000624f0000000089001b775013e001e84502a800249f5d120c3500932182b830000002b83000000719c61a804a65c12d000000012d0000000002240055716083186a012af203f380000003f380000009e4061a804a98c0cbb8000000cbb80000000228003d094050000493d6ca0186a012aed0269d000000269d000000b1c861a804b3f8069380000006938000000022800249d6bf7186a01300600db80000000db8000000b1ec61a804c68001e3c0000001c88000002d19186a0135580052200000002b4000000008a0001865014000030d501f600061a50362000c355063800186a50a750030d450c920061a850d4400c3505)⟩
def crest225RLLRRLRLRList : ℕ → Entry := fun _ => crest225RLLRRLRLRPage0
def crest225RLLRRLRLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] :=
  cover _ crest225RLLRRLRLRList crest225RLLRRLRLRTree _ (by decide +kernel)
theorem crest225RLLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x45b3c = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] 1 0x45b3c = ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRLR
def crest225RLLRRLRRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0,0x127e6,0x16fad,0x18ac,0x5bd,0x89b8,0x3dac⟩,Move.read,
  (Bits.readTree 9 0x1b6b40000061a800000061a80000002d8cc0000061a800000061a8000000323140000061a800000061a8000000001e004f58940470055731613ca0000030d400000030d4000872000f20249f0ba261be0000030d400000030d4009c401d8a241800000c350000000c3500691c0004100493e2cde2d48e0000030d400000030d401869e151460a8c0000061a800000061a8030d043370c350000000c350000000c35009c44872b186a0000000ee30000000ee3005fbe0eea30d40000001616e000001616e0055a0010e0067c2a0274006ddca03da007a12a054000927cbfb061a800000028c200000028c200000021dc61a800000025c440000025c44000000022000b719646c61a800000022e8c0000022e8c00000276c61a8000000202dc00000202dc0000000220009eb1404f000aae56a7461a80000001ead4000001ead4000002ee461a80000001aac4000001aac4000000022000864573a461a800000017ebc0000017ebc0000038e461a80000001697800000169780000000220006ddd404f0007a1140a9000927d608630d40000000963800000096380000012b2186a0000000416d000000416d000000008900155c5afa0c3500000001c060000001c060000006a1061a80000000bb58000000bb580000000224003d09404f800493d6d3c30d400000004dca0000004dca0000016308c3500000000e018000000e018000000045000493adc2a30c14000000185c000000185c000001a82186a000000006d300000006d3000000b8a8619f80000000c280000000c28000002c68186a0000000015800000000d5000000008a0000c350140000186501f500030d502ab00061a50416000c35506ea00186a50c890030d4510070061a85116100c3505)⟩
def crest225RLLRRLRRLLList : ℕ → Entry := fun _ => crest225RLLRRLRRLLPage0
def crest225RLLRRLRRLLTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] :=
  cover _ crest225RLLRRLRRLLList crest225RLLRRLRRLLTree _ (by decide +kernel)
def crest225RLLRRLRRLRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0,0x1222a,0x1755c,0x2024,3,0x8854,0x45be⟩,Move.read,
  (Bits.readTree 9 0xd3e00000030d400000030d4000000176d60000030d400000030d400000019c0c0000030d400000030d4000000000f0027ac4a023802ab98b148100000186a000000186a000000000790124f85f28993c800000c350000000c3500271004e6289920000030d400000030d401b8e00010c0124f8b4545ab580000061a800000061a8032da42108610bc0000061a800000061a8030b88270c61a800000061a800000061a8051d582bc461a80000003925400000392541613c2dcc61a80000002f794000002f7940adc00022000cf85404f000dbb9407c000f42540a900124f9707061a80000002abd8000002abd8085d8340c61a8000000266b000000266b00482435e061a8000000247f400000247f4036440022000b0fd404f000b71977e461a800000022c080000022c08027643a1861a800000021258000002125801ae00022000a4c97bf4618b0000001e34c000001e34c0000000220009eb1407c000aae560bc30d06000000e252000000e2520000011ee186a000000067a300000067a3000000008900219159e48c3500000002ec30000002ec3000000550061a800000015da00000015da00000000224006ddd404f8007a1140aa000927d71e430d4000000095160000009516000001caa186a000000041840000004184000000008900155c583886183c000000c04c000000c04c000000022800493d71661857500000017d700000017d7000000d410618140000002eb00000002eb00000035131865600000005d300000005d3000000d474619f40000000ba40000000ba400000350a186a0000000016500000000ce000000008a0000c350140000186501f600030d502ac00061a50362000c355058200186a50c8e0030d4510110061a85117400c3505)⟩
def crest225RLLRRLRRLRPage1 : Entry := .page
  ⟨⟨1,0x4650,62,0x121a4,0x1606f,0x1f25,692,0x893d,0x46de⟩,Move.read,
  (Bits.readTree 8 0x19fa00000061a800000061a8000000309400000061a800000061a8000000001e0055731625a001a7430d400000030d4000000000f20249f0b7812f43186a0186a000000186a004e200e40a12f870f90c350000000c35006f918004280493e2c0b16a5f0e1ba186a000000186a00c40b0da03087a1a82c30d400000030d4017922100830d402407e30d300000030d302832e114e30d40239061a5a6000001a5a607c9600110006ddca0278007a12a03de00927cb3be30d402229c1598c000001598c043a814f830d3e1f2da13380000001338002a5200110005b8cb68830ce221ece1113e000001113e012ee186630c941d6d00f3f0000000f3f00000000110004f58a0278005572babc30d4028bd40e450000000e450000001d7a30d402908a0d104000000d1040000000110004322bfc630d40263f80b3b0000000b3b00000000110003d08a03e000493eb4051869e12ae1045eb00000045eb000000d680c3220901f8180700000018070000000044800927ad0a830baa22604031b000000031b0000001a828c3138787e805da80000005da8000006a2a30cfe1ea1e00bb00000000bb0000001f52186a0167600035900000001ef00000000890001865013f00030d501f500061a502ab000c355041500186a509010030d450bcf0061a850d3100c3505)⟩
def crest225RLLRRLRRLRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRLRRLRPage1)
    [crest225RLLRRLRRLRPage0]
def crest225RLLRRLRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
def crest225RLLRRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] :=
  cover _ crest225RLLRRLRRLRList crest225RLLRRLRRLRTree _ (by decide +kernel)
theorem crest225RLLRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRRLR
def crest225RLLRRLRRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,95,0x12945,0x162c4,0x1727,0x16cc,0x90b3,0x3f3c⟩,Move.read,
  (Bits.readTree 7 0x199c80000061a800000061a80000002e5300000061a800000061a8000000001e005573160d140000030d400000030d4000000000f20249f0b2c80186a0186a000000186a004e200d0a3260c3500c350000000c35004e200004080493e2f4c5941c445c0619a400000619a434bc021f8bd960c3500c350000000c35007530049d186a00e7191104c000001104c072b900087003d095013a00493e5c2030d3c1ce26156940000015694020b61bb0618f4392282284c000002284c000d80021c00aae560f0619b4396e81d3b0000001d3b000000284461a80493a41805c000001805c0000000220007a11404f000927d72a461a804dd341288000000128800000021da30d4021a12069ca00000069ca000000011200249eb930186100e50501bb00000001bb0000000ba546184037914032400000003240000002d2f186a016382005ab0000000376000000008a00030d5014000061a501f5000c355035e00186a5062c0030d4508430061a85099500c3505)⟩
def crest225RLLRRLRRRPage1 : Entry := .page
  ⟨⟨1,0,0xc5d3,0x6b46,0x28ee,0x272d,0x5b3e,0x6970,0x3cb0⟩,Move.read,
  (Bits.readTree 8 0x151da0000030d400000030d400000010602eb0016b7461a800000061a8003e800021c0493e163001cda41352630d400000030d4009c4016ef132270a362181df00000181df054600008900927c5bfc8ad24874b50bbdc800000bbdc828e68425030d401d8f6300d200000300d2115c81cc1186a010df51284e000001284e0a62500089003d095013f00493e5a23061a8043e04426b000000426b01d6202a5e186a010dfa0c147000000c147023b30008a002dc65b64c61a80439b42c568000002c56805f242e94186a010f490a168000000a16800ada0008a0029325bdb461a80442d424e9c0000024e9c0000030dc186a0111f308ec60000008ec6000000008a002625501400027ac502ac002ab95c62861a80452402256c000002256c0000032ad186a01168e0841e000000841e000000008a0023185cc6861a80466f01fa40000001fa400000033f1186a011c54078d400000078d4000000008a00200a501400021915d71861a80473f41b778000001b7780000038fa186a0120e20625f000000625f000000008a001b7750140001e845041800249f5f4ac61a804922c15bcc0000015bcc000002e67186751384404aad0000004aad000000008a00155c58bbe30d4025c2406be40000006be4000000011600249eb197c61a804efc4075b800000075b80000023898c35009f370071980000007198000004903186a0145cc00b7500000005e7000000008b00030d5014200061a501f9000c355041c00186a50ca40030d450ec40061a85102e00c3505)⟩
def crest225RLLRRLRRRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRLRRRPage1)
    [crest225RLLRRLRRRPage0]
def crest225RLLRRLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010047984)
def crest225RLLRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] :=
  cover _ crest225RLLRRLRRRList crest225RLLRRLRRRTree _ (by decide +kernel)
theorem crest225RLLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x45b3c = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] 1 0x45b3c = ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRRR
theorem crest225RLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 2 0x30a2 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x30a2,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLRR
theorem crest225RLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRLR
def crest225RLLRRRLLLLLPage0 : Entry := .page
  ⟨⟨1,0,0xc43f,0x2e72,124,0x196a,0x1637,0x71ae,0x2cd0⟩,Move.read,
  (Bits.readTree 8 0xac7987af78ac7980000054f80000027100b0c6000000b0c6000000004400927c2d34840ce0583a8b8ec000000b8ec0358c84edc513ac37cb8526e800000526e817d5430e830d401f9e02a138000002a138105641876186a0114a10cf22000000cf2203f0000089003d095013e00493e5851061a8044e182cf3c000002cf3c0baa02291186a01158f095db00000095db0195f0008a002dc6594b461a80457fc225300000022530041f02624186a0116d107c9d0000007c9d006a60008a00293259e4861a8045c081d250000001d250005e8285c186a01195f06f4b0000006f4b000010008a002625501400027ac502ac002ab95a62461a8046c041acb4000001acb4000002aa6186a011d04066fb00000066fb000000008a0023185acdc61a804804817e040000017e0400000002280086456e12186a0123ae056db00000056db000000c67c61a8049c501382000000138200000000228006ddd40500007a1140d8800927d715a186a01317f03e2a0000003e2a000000c42061a804f75c0ad48000000ad48000000022800493d7191186a0140ac01f380000001f38000000c58061a8050924055640000005564000000022800249d70f3186a01449500b2f0000000b2f000000c57061a80514140159c000000159c000003288186a0147e400535000000029a000000008a0001865014000030d501f600061a50362000c35504ce00186a50ca00030d450ebf0061a850f7300c3505)⟩
def crest225RLLRRRLLLLLPage1 : Entry := .page
  ⟨⟨1,0,0xdd7e,0x34f7,74,0x24d0,0x35c6,0x66c5,0x332a⟩,Move.read,
  (Bits.readTree 8 0xbe7c0c3500be7c0000007398000002d388c350000000c350000000004400927c2f1704ab205cdd0c350000000c350046af0400030d4018ac42c57c000002c57c095ec1ee4186a010347164b700000164b7083960943861a80432644eecc000004eecc20c1c274e186a01116e0e76f000000e76f0437f0008a0036ee50140003d09501f500493e5b32461a80447a43187400000318740b7b02fc5186a0112a20b615000000b615023250c3a861a8044db829930000002993005e680022800b0fd4050000b7197219186a01145009748000000974800c380cd6461a8045550225180000022518005100022800a4c974b5186a0116e2083a900000083a9000000d7d861a80463a41fbd4000001fbd4000000022800989540500009eb140ab000aae57748186a011afd07a330000007a33000000e2a861a80474901d590000001d5900000000228008c617a44186a011ec106cda0000006cda000000008a0021915f6f061a8048be418c480000018c480000020360c350094a782c7a8000002c7a8000000045800dbba80a0800f42281b180124faff9430d402681c08e260000008e26000001faa0c3500a1dc018ed00000018ed0000000045000927afff030d4028d2e047c600000047c6000001fe80c3500a40800c368000000c368000000045000493afec630d402949c019780000001978000001ff20c3500a5560031180000003118000004141186a014da8005f600000002fc000000008b0001865014100030d501f700061a50363000c35504cf00186a50d580030d45102f0061a8510e300c3505)⟩
def crest225RLLRRRLLLLLList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRRLLLLLPage1)
    [crest225RLLRRRLLLLLPage0]
def crest225RLLRRRLLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002ff33)
def crest225RLLRRRLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLRRRLLLLLList crest225RLLRRRLLLLLTree _ (by decide +kernel)
def crest225RLLRRRLLLLRPage0 : Entry := .page
  ⟨⟨1,0,0xd3de,0x3935,0,0x1da8,0x3298,0x6c97,0x3012⟩,Move.read,
  (Bits.readTree 8 0x2e880121162e880000001704000000bfa030338000003033800000001100249f0b76c13d42165903089a000003089a0d6d815f014fcb0deb315e550000015e5504ff40ded0c35007bd88b5db000000b5db043cc86abc61a8044d683888c000003888c1056c0022400f425404f80124f96469186a0112440c3ed000000c3ed02edd097c061a804504428eec0000028eec05ea00022800b71967d4186a0115fe08aa40000008aa4005b90a90461a80460a81f73c000001f73c0000000228009eb14050000aae56c75186a011bc8074810000007481000000bcd061a8047c1c1ac3c000001ac3c00000002280086457234186a0122ba061610000006161000000d2c861a804a0cc15d900000015d900000000228006ddd40500007a1140ab000927d7674186a012ec8044ea00000044ea000000e46461a804ed8c0bf60000000bf60000000022800493d7994186a013f18022db00000022db000000e54061a80504cc05fac0000005fac000000022800249d78c8186a0143f900c910000000c91000000e4dc61a805131c018600000001860000003a7d186a0147d30057c00000002bf000000008a0001865014000030d501f600061a50362000c35504ce00186a50a7e0030d450c9d0061a850d5100c3505)⟩
def crest225RLLRRRLLLLRList : ℕ → Entry := fun _ => crest225RLLRRRLLLLRPage0
def crest225RLLRRRLLLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRRLLLLR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] :=
  cover _ crest225RLLRRRLLLLRList crest225RLLRRRLLLLRTree _ (by decide +kernel)
theorem crest225RLLRRRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xe7b = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] 0 0xe7b = ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRLLLLR
def crest225RLLRRRLLLRPage0 : Entry := .page
  ⟨⟨1,0,0xfafb,0x34e4,0,0x2fb4,0x4b5b,0x6367,0x3663⟩,Move.read,
  (Bits.readTree 6 0x253b8c350000000c35000000048e42e5601423061a800000061a8000000002240493e16a7416f521435430d400000030d40000001a1c10a030b4f7185c000000185c0052de0008900927c59a0c61a803222c5a6ac000005a6ac116d825c117f3b10437186a000000186a00926a0a2a861a8044e243eac0000003eac0134d00022800f425405000124f97397186a0115c50b8ed000000b8ed022c50e81461a8046204239640000023964000000022800aae560158c35008fa383cff8000003cff8000007c9230d40260520d7c2000000d7c20000000114003d08a028200493eb2a8861a804de380f350000000f3500000025b90c3500a18000e900000000e900000004e0a186a01501a019d60000000cf3000000008b00061a50142000c35501f900186a504d20030d4506f40061a85085e00c3505)⟩
def crest225RLLRRRLLLRList : ℕ → Entry := fun _ => crest225RLLRRRLLLRPage0
def crest225RLLRRRLLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x5004,0x543a)] :=
  cover _ crest225RLLRRRLLLRList crest225RLLRRRLLLRTree _ (by decide +kernel)
theorem crest225RLLRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 3 0x5004 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x5004)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x543a)] 3 0x5004 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x5004,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRLLLR
def crest225RLLRRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0xd875,0x4204,320,0x238d,0x47cf,0x6a90,0x3733⟩,Move.read,
  (Bits.readTree 8 0x9b6000001838d000001838d000000c520000007d81186a000000186a000000000880124f85d730ab610b641186a000000186a0080cd0d630ae22069660aad2800000aad281ccf078505df483c2984fdcc000004fdcc17258390030d40214fc2372a000002372a1102a00112007a12a027c00927cb0c00c350089c785e988000005e98817d484e2630d402274813df20000013df20310014728c35008af6044cf80000044cf80511800450013d6280a000155cad64a30d40230a40f3f0000000f3f000000165f0c35008e4a037d900000037d900000000450010c8adec830d4023f5e0ca5e000000ca5e0000019540c3500915502d410000002d410000000045000dbba80a0000f422815600124fae57830d4025364090a200000090a200000100f061a804ae200c680000000c680000000022c00493d60550c350097a98122c800000122c800000406f186a013162018da00000018da000000008b0009275fff061a804d054033d000000033d000000205d8c35009abf003df000000037c80000041b0186a0137ce0056500000002b4000000008b0001865014200030d501f800061a50366000c35504d300186a509cd0030d450bec0061a850ca000c3505)⟩
def crest225RLLRRRLLRList : ℕ → Entry := fun _ => crest225RLLRRRLLRPage0
def crest225RLLRRRLLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLLRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] :=
  cover _ crest225RLLRRRLLRList crest225RLLRRRLLRTree _ (by decide +kernel)
theorem crest225RLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] 1 0x45b3c = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] 1 0x45b3c = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRLLR
def crest225RLLRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0xb930,0x27d8,0,0x2958,0x40a,0x5dea,0x3af5⟩,Move.read,
  (Bits.readTree 9 0x28bac1799a28bac0000011620000003de2157a500000157a500000000890124f85b03069720b6c813fdb0000013fdb008d1094204ea18691f0b11b800000b11b835c00004480493e2c0222c7be1abc82ba0e000002ba0e10702113f0c350080a60b9e2800000b9e287b998516030d40217901f85c000001f85c0f00c16e48c350086268694a000000694a0270805f3230d4021be01664a000001664a072aa001140067c2a0280006ddca03ec007a12a055800927cb9470c35008770854330000005433019b88678030d402200413ca40000013ca40595800114005e9abab40c3500883604ba60000004ba60139f86c8430d402209e11fb80000011fb80415400114005a04bb658c3500888104441800000444180d2606f0e30d40222ac103880000010388028ae001140056f8a028000587ea0558005b8cbc250c350088d283d848000003d848071d8723e30d40223ac0e852000000e85200f60001140053eabcce8c3500895d035ed00000035ed0006b800450014992f36a30d4022e4e0ca28000000ca280000000114004f58a0558005572be698c35008d7202edd8000002edd8000007ed430d40240f60abb2000000abb20000000114004322bf7e0c350095a70244400000024440000000045000f42280fb00124fafd7830d4027798070f000000070f0000001f348c35009fc7813bd80000013bd8000000045000927afbb030d402879a02a700000002a70000001f3f8c3500a26c005058000000505800000400e186a014a6c009ab00000004d5000000008b00030d5014100061a501f7000c355036300186a50ca10030d45102f0061a85119800c3505)⟩
def crest225RLLRRRLRPage1 : Entry := .page
  ⟨⟨1,0,0xd93f,0x406b,203,0x2fda,0x4b84,0x61c5,0x41f1⟩,Move.read,
  (Bits.readTree 8 0x4a340000061a800000061a800000027580e22817e8c61a800000061a8007d00002200493e1631c170ce1751630d400000030d401086a1dce14dd60e3b416260000001626005ea70917461a803d2245b438000005b438277b42270186a010efd0f97f000000f97f0543b0008a003d095014000493e5ba7461a80437c435d780000035d780f5ec300d186a0110190b380000000b3800222d0008a002dc65cef461a80442102a1a4000002a1a406dd83572186a0110d809d090000009d090126e0008a0029325dc0061a8044560239f000000239f0012ac3826186a0112ff086b100000086b10002d0008a002625501400027ac502ac002ab95dad861a80460cc1f63c000001f63c00000397e186a011b770735c000000735c000000008a0021915d75061a8049ae01af74000001af740000020110c3500914782ef60000002ef60000000045800dbba80a0800f422815680124fac126186a0128b204a090000004a09000000990630d402607e0654c000000654c000000011600249eb2e5c61a804f57c06dcc0000006dcc00000262e0c35009f8c0068d800000068d8000004e48186a01453100ba500000005e4000000008b00030d5014200061a501f9000c355036700186a50a840030d450ca50061a850d5a00c3505)⟩
def crest225RLLRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRRLRPage1)
    [crest225RLLRRRLRPage0]
def crest225RLLRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
def crest225RLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x30a2,0x3200),(0x4bce,0x543a)] :=
  cover _ crest225RLLRRRLRList crest225RLLRRRLRTree _ (by decide +kernel)
theorem crest225RLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 2 0x30a2 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x30a2),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] 2 0x30a2 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x30a2,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRLR
def crest225RLLRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xd98d,0x3e1d,41,0x202c,0x401f,0x6a3c,0x3385⟩,Move.read,
  (Bits.readTree 7 0x3088c30d403088c000001634000000efea30d400000030d4000000001100249f0b6f015a9c177d0308bc00000308bc0b4f6196117a4d0c6da15b7c0000015b7b03bf10df78c35007b080b46d800000b46d83f3f868d461a8044b543c3a8000003c3a811a7c0022400f425404f80124f96471186a0111050d104000000d1040329b0982061a8044a202be88000002be8806a7c0022800b7196826186a011386092630000009263004570aa2061a804571c217b000000217b00000000228009eb14050000aae56c66186a0119de07c660000007c66000000b9dc61a80478941ca90000001ca90000000022800864570c5186a012298068a200000068a2000000cd9061a8049cf01797400000179740000000228006ddd40500007a1140ab000927d73cb186a012ea904a880000004a88000000f29061a804de500ce10000000ce10000000022800493d7ba7186a01456e01c1e0000001c1e000000f0e061a8051fbc0367c000000367c000003eb4186a014ed100b4900000005bf000000008a00030d5014000061a501f6000c355036200186a509120030d450b310061a850be500c3505)⟩
def crest225RLLRRRRPage1 : Entry := .page
  ⟨⟨1,0,0xd488,0x3fe1,34,0x2c29,0x40cf,0x61c9,0x3d22⟩,Move.read,
  (Bits.readTree 7 0x615f461a80615f40000035940000020a1061a800000061a8000000002200493e1656e16c8010e702f546000002f51003e8017b6107560bb9d1793d000001793d03f3b0008900927c5dd50abdc871dc8b912800000b91282b710472030d401f8442d678000002d6781131212370c3500884287149800000714981eee00045001e84a80a000249f2e22230d4021e2818a880000018a880582c19b98c3500886885590000000559000d57800450016e32ebf630d402257a11d300000011d30005a21c0e0c35008b7a841ba00000041ba00000000450013d6280a000155caf44c30d40236ec0e7de000000e7de000001ec80c350093db8300a000000300a0000000045000f42280a000124fac747186a012e820492d000000492d000000912230d4028020065dc00000065dc000000011600249eb1f5861a8051a8006d500000006d500000024428c3500a4888069200000006920000004b15186a014fd200b16000000059d000000008b00030d5014200061a501f9000c355036700186a507ab0030d4509cc0061a850b3600c3505)⟩
def crest225RLLRRRRList : ℕ → Entry :=
  Bits.lookupD (crest225RLLRRRRPage1)
    [crest225RLLRRRRPage0]
def crest225RLLRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010030a23)
def crest225RLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] :=
  cover _ crest225RLLRRRRList crest225RLLRRRRTree _ (by decide +kernel)
theorem crest225RLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRRR
theorem crest225RLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRRR
theorem crest225RLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2f44,0x3200),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLRR
theorem crest225RLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLLR
def crest225RLRPage0 : Entry := .page
  ⟨⟨1,0,0xe7c2,0x1721,74,0x3f4f,0xca3,0x53b2,0x3a8e⟩,Move.read,
  (Bits.readTree 7 0xb7d38c3500b7d38000005aa4000000de3461a800000061a8000000002240493e1741c000001378a30d400000030d4000c401fa40b3d20ba02186a000000186a004e2e0008900927c5a1b84a5c03a5446022c000006022c272002f3b186a010abc186a000000186a00d8010dfa061a804479844d2c0000044d2c217b43f12186a0111000e655000000e65506489085e230d40221d418f280000018f28099a0001160067c2a0282006ddca03ee007a12a055a00927cb1d8c61a80444882e340000002e34010ecc25ee0c35008907051f300000051f301b5e800458016e32ce3b186a01179a07b360000007b3601cbd0008b002ab95a22430d40255660acd2000000acd2000000011600493eb3ff061a804ee580c86c000000c86c0000028330bfea0a1e980c328000000c32800000537e186a014bfa0113100000008a0000000008b00061a50142000c35501f900186a504d50030d4508640061a8509ce00c3505)⟩
def crest225RLRList : ℕ → Entry := fun _ => crest225RLRPage0
def crest225RLRTree : Tree 4 :=
  (.leaf 0)
def crest225RLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x543a,0x6513)] :=
  cover _ crest225RLRList crest225RLRTree _ (by decide +kernel)
theorem crest225RL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x6513)] := by
  refine Covers.join 3 0x543a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RLR
def crest225RRPage0 : Entry := .page
  ⟨⟨1,0,0xfdae,0x4dd,892,0x6498,0x23ee,0x3e0c,0x4f57⟩,Move.read,
  (Bits.readTree 4 0x5647800000abe280a3b8abe28000005e3c186405da8c000005da8c00000001d40493e162dd000000c34317382186a017382032af0c9d861a8044eb03f8c8000003f8c81653c23250c35009ad103212000000321200000073d8186a014a0d03cbc0000002490000000008b00186a501420030d4501f80061a8502ae00c3505)⟩
def crest225RRList : ℕ → Entry := fun _ => crest225RRPage0
def crest225RRTree : Tree 4 :=
  (.leaf 0)
def crest225RR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x6513,0x86c4)] :=
  cover _ crest225RRList crest225RRTree _ (by decide +kernel)
theorem crest225R : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x86c4)] := by
  refine Covers.join 3 0x6513 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x86c4)] 3 0x6513 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x86c4)] 3 0x6513 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x6513,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest225RR
theorem crest225 : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x86c4)] := by
  refine Covers.join 3 0x4362 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x86c4)] 3 0x4362 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest225L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0,0x86c4)] 3 0x4362 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2f44,0x3200),(0x4362,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest225R
end Swell.Heron
end
end Packet617
end Bounty


private lemma swell_suff_to_cert {δ z k T Q H m E J P F : ℝ}
    (v : Bounty.Packet617.Bay.Slate.Board δ H m T z Q 5)
    (hk1 : 1.85 * z ≤ k) (hk2 : k ≤ 4.001 * z)
    (hE0 : 0 ≤ E) (hET : E ≤ T) (hJ0 : 0 ≤ J) (hP0 : 0 ≤ P) (hF : F ≤ δ)
    (hc0 : 0 ≤ 1 + z - k)
    (hbud : 0.24999 * k + P + (Bounty.Packet617.Bay.Haven.fee δ T Q * E + Bounty.Packet617.Bay.Haven.rate δ z T * J) ≤ z)
    (sp : Bounty.Packet617.Swell.Heron.Sufficient δ (k / z) z T Q H m) :
    let c := 1 + z - k
    let e := δ * z * (1.04 + 1.85 * z)
    let γ := δ * (2.05 + T + 1.9 * Q)
    let ν := 2.08 * δ + (2.5 - 1.8 * T) * z * z
    let L := 0.31 * δ * z * Q
    let B := γ * E + ν * J
    ∃ (sw : Bool), (sw = true → (5 : ℕ) = 5) ∧ ((sw = true → 0.24999 * k + P + B ≤ z - L) →
      ∃ (τ Λ Δ A S M q l p y : ℝ),
        0 ≤ τ ∧ δ * (m + T) ≤ Λ ∧ δ * ((m + T) ^ 2 - m) ≤ Δ ∧
        0 ≤ A ∧ 0 ≤ S ∧ 0 ≤ M ∧ 0 ≤ q ∧ 0 ≤ l ∧ 0 ≤ p ∧ 0 ≤ y ∧
        ∀ u h f r : ℝ, 0 ≤ f → f ≤ c → 0 ≤ u → 0 ≤ h → f * (c + 2 * e - 2 * z - f - h) ≤ J →
          r ≤ 1 - (γ * u + ν * h) → r ≤ 0.75001 - (γ * u + ν * h) / 2 →
          (∀ κ d : ℝ, 0 < κ → κ ≤ d → c ≤ d → 1 - δ + F ≤ d →
            (f + κ * (1 - f / d)) * (r - P / κ) ≤ κ * (1 - f / d) * (1 - (γ * u + ν * h)) + B) →
          ∃ x w s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ w ∧ w ≤ 1 ∧
            s ^ 2 ≤ q * max 0 (c - z + e - f - h) + A ∧
            t ^ 2 ≤ q * max 0 (c - z + e - f - h) + A ∧
            k * (r - (S * (x * (2 * ((1 - δ) * c - f + s - δ * E) - (1 - δ + δ * k) * x - δ * (2 * (c + k) + T) * u) + 2 * τ * x * (z + δ - Λ + h - Λ * u)) +
              M * (w * (2 * (1 - δ - f + t - E) - (if sw then k * w else k) - (2 * (c + k - (1 - δ)) + T) * u)) + l * u + p * h + y * (γ * u + ν * h))) +
              S * ((1 - δ) * c * (1 - c) + δ * (2 * c + T) * E + q * c + A * (if sw then 5 else m) + τ ^ 2 * (Δ - Q) - 2 * τ * ((z + δ - Λ) * c + J - Λ * E)) +
              M * (2 * (1 - δ) * (1 - c) + (2 * (c - (1 - δ)) + T) * E + q * c + A * (if sw then 5 else m)) +
              l * (T - E) + p * (H - J) + y * (2 * (z - (if sw then L else 0) - 0.24999 * k - P - B)) ≤ L + k - z + P + B) := by
  obtain ⟨H₀, low, τ, Λ, Δ, nτ, uΛ, hΔ, s₀, b₀, n₀, M₀, Y₀, w₀, v₀, tab⟩ := sp
  have zz : z * (k / z) = k := mul_div_cancel₀ k v.pz.ne'
  rw [zz] at tab
  have pk : 0 < k := by linarith only [hk1, v.pz]
  have uk : k ≤ 1 := by linarith only [hk2, v.bound]
  have uc : 1 + z - k ≤ 1 := by linarith only [hk1, v.pz]
  have ne_e : 0 ≤ Bounty.Packet617.Bay.Haven.reach δ z := by
    unfold Bounty.Packet617.Bay.Haven.reach; have := v.pd; have := v.pz; positivity
  have pg : 0 < Bounty.Packet617.Bay.Haven.fee δ T Q := by
    unfold Bounty.Packet617.Bay.Haven.fee
    have : 0 ≤ Q := by linarith only [v.base, v.pz]
    have := v.pd; have := v.nt; positivity
  have nv : 0 ≤ Bounty.Packet617.Bay.Haven.rate δ z T := by
    unfold Bounty.Packet617.Bay.Haven.rate
    have : 0 ≤ 2.5 - 1.8 * T := by linarith only [v.ut]
    have := v.pd; have := v.pz; positivity
  have st : Bounty.Packet617.Bay.Stage δ z k (Bounty.Packet617.Bay.Haven.reach δ z) T
      (Bounty.Packet617.Bay.Haven.fee δ T Q) (Bounty.Packet617.Bay.Haven.rate δ z T) (5 * z + H₀) H₀
      (1 + z - k) E J P F H 5 :=
    ⟨v.pd, by linarith only [v.ud], v.pz.le, pk, uk, ne_e, pg, nv, hc0, uc, by ring, hE0, hET, hJ0, hP0, hbud,
      by linarith only [hF], by linarith only [low], low⟩
  refine ⟨true, fun _ => rfl, fun htight => ?_⟩
  have del := Bounty.Packet617.Swell.deliver st (htight rfl) tab
  obtain ⟨hgood, hA, hB₀, hpt⟩ := del
  let a := Bounty.Packet617.Bay.menu z k (Bounty.Packet617.Bay.Haven.reach δ z) (3.5 * δ) s₀ b₀ n₀ M₀ Y₀ w₀ v₀
  refine ⟨τ, Λ, Δ, (w₀ * z) ^ 2, a.S, a.B, a.Q, a.L, a.H, a.Y,
    nτ, uΛ, hΔ, hA, hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2.2.1, hgood.2.2.2.2.2.1, hgood.2.2.2.2.2.2.1, ?_⟩
  intro u h f r nf fc nu nh hcom hr1 hr2 htest
  have pt : Bounty.Packet617.Infer.Point δ z (Bounty.Packet617.Bay.Haven.fee δ T Q) (Bounty.Packet617.Bay.Haven.rate δ z T) 0
      (1 + z - k) k (Bounty.Packet617.Bay.Haven.reach δ z) P
      (Bounty.Packet617.Bay.Haven.fee δ T Q * E + Bounty.Packet617.Bay.Haven.rate δ z T * J) F J u h f r :=
    ⟨nf, fc, nu, nh, by simpa only [Bounty.Packet617.Bay.Haven.reach] using hcom,
      by simpa only [Bounty.Packet617.Bay.Haven.fee, Bounty.Packet617.Bay.Haven.rate, zero_mul, add_zero] using hr1,
      by simpa only [Bounty.Packet617.Bay.Haven.fee, Bounty.Packet617.Bay.Haven.rate, zero_mul, add_zero] using hr2,
      fun κ d hκ hκd hcd hFd => by simpa only [Bounty.Packet617.denom, Bounty.Packet617.Bay.Haven.fee, Bounty.Packet617.Bay.Haven.rate, zero_mul, add_zero] using htest κ d hκ hκd hcd hFd⟩
  obtain ⟨x, w, s, t, nx, ux, nw, uw, hs, ht, hineq⟩ := hpt u h f r pt
  refine ⟨x, w, s, t, nx, ux, nw, uw,
    by dsimp only [a]; simpa only [Bounty.Packet617.Bay.Haven.reach] using hs,
    by dsimp only [a]; simpa only [Bounty.Packet617.Bay.Haven.reach, Bounty.Packet617.Bay.menu] using ht, ?_⟩
  dsimp only [a] at hineq ⊢
  simp only [Bounty.Packet617.Swell.tariff, Bounty.Packet617.Swell.capCost,
    Bounty.Packet617.Strong.Sample.sqFee, Bounty.Packet617.Strong.Sample.roundFee,
    Bounty.Packet617.Bay.menu,
    Bounty.Packet617.Bay.Haven.reach, Bounty.Packet617.Bay.Haven.fee, Bounty.Packet617.Bay.Haven.rate,
    ↓reduceIte, zero_mul, add_zero, sub_zero] at hineq ⊢
  try dsimp only at hineq ⊢
  refine (le_of_eq (by ring)).trans (hineq.trans (le_of_eq (by ring)))

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1_H1_R1.H3 := by
  intro b δ z k T Q H m E J P F hb4 hb5 hb_eq hka1 hka2 hz_hi ld ud lz hk1 hk2 nt ut bm mb eq nh pal cap fail
    hE0 hET hJ0 hP0 hF c e γ ν L B hc0 hbud
  subst hb_eq
  have pz : 0 < z := by linarith only [lz]
  have v : Bounty.Packet617.Bay.Slate.Board δ H m T z Q 5 :=
    ⟨⟨ld, ud⟩, pz, nt, ut, by omega, bm, mb, eq, nh, pal, cap⟩
  have bm5 : (5 : ℝ) ≤ m := by exact_mod_cast bm
  have q : 5 * z ≤ Q := (mul_le_mul_of_nonneg_right bm5 pz.le).trans v.mz
  have q1 : 0.49 ≤ Q := by linarith only [q, lz]
  have q0 : 0 ≤ Q := by linarith only [q1]
  have ut5 : T ≤ 0.345 := by linarith only [cap, lz, q]
  have roof : Q ≤ δ * ((5 + T + 0.09) * (5 + T + 0.09) - (5 + 0.09)) := by
    have h := mul_nonneg (sub_nonneg.mpr v.mb)
      (show 0 ≤ ((5 : ℕ) : ℝ) + 0.09 + m + 2 * T - 1 by norm_num at bm5 ⊢; linarith only [bm5, nt, mb])
    norm_num at h ⊢
    linarith only [pal, mul_nonneg v.pd.le h]
  have rp : 7 * z + 2.79 * T ≤ Bounty.Packet617.Glacier.phi δ Q T := by
    have t₀ : 0.70 ≤ Bounty.Packet617.Glacier.quad δ := by unfold Bounty.Packet617.Glacier.quad; linarith only [ld]
    have r : 1.4 ≤ 1.06 + Bounty.Packet617.Glacier.quad δ * Q := by
      linarith only [q1, mul_le_mul_of_nonneg_right t₀ q0]
    have t : 2.79 ≤ Bounty.Packet617.Glacier.pitch δ + Bounty.Packet617.Glacier.tilt δ * Q + T := by
      unfold Bounty.Packet617.Glacier.pitch
      linarith only [q1, mul_le_mul_of_nonneg_right (Bounty.Packet617.Glacier.SpanPrice.lt v.toSpan) q0, nt, ld]
    unfold Bounty.Packet617.Glacier.phi
    linarith only [q, mul_le_mul_of_nonneg_left r q0, mul_le_mul_of_nonneg_left t nt]
  have fail' : δ * Bounty.Packet617.Glacier.phi δ Q T < m - ((5 : ℕ) : ℝ) := by
    simpa only [Bounty.Packet617.Glacier.phi, Bounty.Packet617.Glacier.quad,
      Bounty.Packet617.Glacier.pitch, Bounty.Packet617.Glacier.tilt] using fail
  have h5 : ((5 : ℕ) : ℝ) + δ * (7 * z + 2.79 * T) ≤ m := by
    rw [add_comm]
    exact le_sub_iff_add_le.mp ((mul_le_mul_of_nonneg_left rp v.pd.le).trans fail'.le)
  have la5 : 2.42 ≤ k / z := (le_div_iff₀ pz).mpr hka1
  have ua5 : k / z ≤ 3 := (div_le_iff₀ pz).mpr hka2
  have rd : Bounty.Packet617.Swell.Heron.Ready ⟨5, 0x18b50⟩ δ (k / z) z T := by
    rcases le_total z 0.121 with hz1 | hz1
    · apply Bounty.Packet617.Swell.Heron.crest125 ![δ, k / z, z, T]
      intro i
      fin_cases i <;> norm_num <;> constructor <;> linarith only [ld, ud, nt, ut5, lz, hz1, la5, ua5]
    · apply Bounty.Packet617.Swell.Heron.crest225 ![δ, k / z, z, T]
      intro i
      fin_cases i <;> norm_num <;> constructor <;> linarith only [ld, ud, nt, ut5, hz1, hz_hi, la5, ua5]
  have sp : Bounty.Packet617.Swell.Heron.Sufficient δ (k / z) z T Q H m := by
    refine Bounty.Packet617.Swell.Heron.sufficient rd ?_ ?_ nh roof ?_ v.pd.le nt (by linarith only [bm5]) mb
    · change H + z * (((5 : ℕ) : ℝ) + δ * (7 * z + 2.79 * T)) ≤ Q
      linarith only [eq, mul_le_mul_of_nonneg_right h5 pz.le]
    · exact (mul_le_mul_of_nonneg_right bm pz.le).trans v.mz
    norm_num [Bounty.Packet617.Swell.Heron.top]
    linarith only [cap]
  exact swell_suff_to_cert v hk1 hk2 hE0 hET hJ0 hP0 hF hc0 hbud sp
