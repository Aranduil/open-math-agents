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
lemma heron0_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron0 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2))-↑(gM)*0.00001*(3.5*u 0)*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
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
lemma heron1_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron1 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2))-↑(gM)*0.00001*(3.5*u 0)*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))+↑(gM)*0.00001*(3.5*u 0)-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))*u 3)) := by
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
lemma heron2_ok (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) : Proves 5 100000 (heron2 gY rJ rT gM capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gM)*0.00001*(3.5*u 0)+↑(gY)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))) := by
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
lemma heron3_ok (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) : Proves 5 100000 (heron3 gY rJ rT gH gS gB gW gU rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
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
lemma heron4_ok (gY rJ rT gH gS gB gW gU rI rP : ℕ) : Proves 5 100000 (heron4 gY rJ rT gH gS gB gW gU rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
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
lemma heron5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2+(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gM)*0.00001*(3.5*u 0)*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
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
lemma heron6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2+(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gM)*0.00001*(3.5*u 0)*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+↑(gM)*0.00001*(3.5*u 0)-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3)) := by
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
lemma heron7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) : Proves 5 100000 (heron7 gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gM)*0.00001*(3.5*u 0)+↑(gY)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))) := by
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
lemma empty1_ok (capB : ℕ) : Proves 4 100000 (empty1 capB) (fun u => 0 ≤ ↑(capB)*u 2-u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-0.00000001) := by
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
lemma empty2_ok (capB roofB : ℕ) : Proves 4 100000 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.53*u 3)-0.00000001) := by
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
def crest125LRRRLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00195e20001003af54)
end Swell.Heron
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Swell.Heron
open Bits
def crest325LLPage0 : Entry := .page
  ⟨⟨0,0,13,0x1358a,0x1b1c4,1,0x14bd,0xae5c,0x1df3⟩,Move.read,
  (Bits.readTree 5 0x593000000186a000000186a0000000f1240000030d400000030d4000000000ee02ab98b2c980000030d400000030d4000000151be0000030d400000030d4000000000f002191cb766e1a66e30d180b48030d180000019db20000030d400000030d4003916000f001b774a023801e848a04c80249f0bc3ee0000030d400000030d40071ea1eaca0000030d400000030d40097b2100b900000186a000000186a005b4300079009eb15011d00aae65928f0699b8c30f01eaa8c30f003fe84693c0271061a800000061a801ee2c001e402191d62b0461a66e2e082138862e08200304143f101f40186a000000186a00755300079006ddd50122007a125026c00927c5b539800000bf2f8c3500bf2f8286d8608a461a8060c644f77c60c6413880001e40155cd6d0c19d8699b87b3c8008f07b3c0000684218427117530b7b0000000b7b00000200083003d095013200493e5c43086c20c400dbfe000000dbfe00000168c32b88c4a8180b800000180b800000701186a015e6400e9f0000000d8d0000000087000c355013500186a501e40030d45048c0061a85091100c3505)⟩
def crest325LLList : ℕ → Entry := fun _ => crest325LLPage0
def crest325LLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x21b1)] :=
  cover _ crest325LLList crest325LLTree _ (by decide +kernel)
def crest325LRLLPage0 : Entry := .page
  ⟨⟨0,0,0,0x13790,0x1fdff,0x6e4,8,0xa89b,0x1d9c⟩,Move.read,
  (Bits.readTree 6 0x5533000000c350000000c35000000074ba800000bfc4000000bfc400000045584000005d09c000005d09c00000001e403d091404740493e1653440000030d400000030d4009c40154aa00000186a000000186a0094f30007900927c5da45bd840000061a800000061a803317421a46102c000004efac000004efac1a06c2a8c6152000000308840000030884000000022000f425404f00124f975646126c0000022ac80000022ac8000003be4618b400000190600000019060000000022000927d608861a8000000105740000010574000003f630c4e00000041ba00000041ba00000115b186a0000000081e00000006ac000000008900061a5013a000c35501ee00186a503560030d4505700061a8506ba00c3505)⟩
def crest325LRLLPage1 : Entry := .page
  ⟨⟨0,0,32,0x12f9e,0x1cc29,0xc0f,0x2050,0xac4c,0x2f83⟩,Move.read,
  (Bits.readTree 7 0x143880000030d400000030d40000001d16a0000030d400000030d4007344000f00249f0b16f700000186a000000186a004e2009de2000000c350000000c350027100526a461a8061a800000061a8025160001e401e849404780249f16cbba061fc30d400000030d4016456172302a41b1fa30d400000030d40192541c2186a00fc4a13a780000013a780996d0bd8c25387cdc85d090000205d090007000042801b772809b001e84a80f300249f2c1a30d401d7b614d420000014d42000001580c34f07cdc848548000184854800000004300155cace630ae0242780cb52000000cb52000000010c00493eb3e861a80488b81277c000001277c000003718c350088e781a048000001a048000000043800927ac8c0c34c8709f0101700000010170000004ac30d1621e36019360000001936000001b80186a0167ba004860000000357000000008900030d5013b00061a501ef000c355035500186a5056b0030d4508220061a850a1100c3505)⟩
def crest325LRLLList : ℕ → Entry :=
  Bits.lookupD (crest325LRLLPage1)
    [crest325LRLLPage0]
def crest325LRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010422982)
theorem crest325LRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x3289)] :=
  cover _ crest325LRLLList crest325LRLLTree _ (by decide +kernel)
def crest325LRLRPage0 : Entry := .page
  ⟨⟨0,0,0x4d4,0x11bb4,0x15b84,5,0x67b,0x9ac9,0x2062⟩,Move.read,
  (Bits.readTree 7 0x1a7c000000c350000000c3500000007c6c00000186a000000186a0000000a6c900000186a000000186a0000000bd0500000186a000000186a001b080007800dbba5011c00f424501bf0124f85d27600000186a000000186a002ca40de9a00000186a000000186a003b350007800b71b5eb5600000186a000000186a004a1e0f8b4002b6186a000000186a00596e00078009eb15011c00aae658388802ee0c350000000c3500349d0459f0032a061a800000061a801e618001e402191d64f0e0233e30d400000030d401147c1419e020da186a000000186a0082b000079006ddd5011e007a125026800927c5b3b28167c0c350000000c350030c30606ac1357461a800000061a801a7bc001e40155cd70964148a02b6b0000002b6b01216410630cec1bfc8243160000024316127881b861a6c3828c37188000003718819fd80020c00dbb9404cc00f425407600124f972c61a803e8502882800000288280915021430d402250a114ea00000114ea005f60010a005b8cb46186a01037b07c6c0000007c6c0000000085002ab95978c31307be502cb88000002cb8800000004280124fac6c30d4028c6606cfc0000006cfc000001ee061a805380006c6c0000006c6c000002030d2a2a344022e200000022de0000015a4186a01641a0062c0000000398000000008900030d5013600061a501e9000c355029b00186a5055e0030d4508ac0061a850dd000c3505)⟩
def crest325LRLRList : ℕ → Entry := fun _ => crest325LRLRPage0
def crest325LRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x3289)] :=
  cover _ crest325LRLRList crest325LRLRTree _ (by decide +kernel)
theorem crest325LRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x3289)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x3289)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x3289)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRLR
def crest325LRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x7ad9,0xad16,0x15a84,0x2960,522,0x60df,0x3ec1⟩,Move.read,
  (Bits.readTree 5 0x1077400cd2186a000000186a0000000ac3d01e8a0c350000000c350000000003c80927c2c25855a30250cc61a800000061a8010dcc2e642e8fc158ae30d400000030d400eab8001120124f8b2f90c35006dd58b001800000b00185bcb8705630d40240d218c2c0000018c2c033a60011400927cb58e861a804dc541bdb4000001bdb400000263b8c34f8a29501a418000001a1600000063b0186a0158fe015d10000000d52000000008b000c355014200186a501f90030d4503650061a8504cf00c3505)⟩
def crest325LRRLLLPage1 : Entry := .page
  ⟨⟨0,0,142,0x136a0,0x1da90,908,49,0xaeea,0x1c45⟩,Move.read,
  (Bits.readTree 7 0x1048c0000030d400000030d4000000142fe0000030c420000030c4200000164340000030d400000030d4000000000f0027ac4a023802ab98b8a040000030d400000030d40000001b2780000030d400000030d4000000000f002191cbd6ac0000030d400000030d4002d801ffce005dc30d400000030d4004bd0000f001b774a023801e848a04c80249f0b1aca009c4186a000000186a0024400994e800000c350000000c35001a900003c8055732d616c0000061a800000061a800a820238adbc000000c350000000c35004e2000041803d092809400493e2c802dfca165cc30d400000030d401893a1ad05ffac3f96461a800000061a8034e94212461a803decc5dc20000005dc2033f0400220010c8d655c61a803f8f83405400000340540002429b061a7c3d4f42d2f8000002d2f8000000022000dbb9404f000f42540a8c0124f96f4c61a7c41e282717400000271740000036a461a80479e4217040000021704000000022000aae5601230d40216b20e0a4000000e0a4000001c4830d3021d660c108000000c1080000000110003d08a027a00493eb76218510121da0349600000034960000009aa30c3826aac0387c0000a0387c0000016830c60269760169c000020169a000001554186a01632e00562000000038e000000008900030d5013900061a501ec000c35502a100186a505720030d4508f30061a850b9100c3505)⟩
def crest325LRRLLLList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLLLPage1)
    [crest325LRRLLLPage0]
def crest325LRRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000caf1)
theorem crest325LRRLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x3af5)] :=
  cover _ crest325LRRLLLList crest325LRRLLLTree _ (by decide +kernel)
def crest325LRRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4268,0xc8ac,0x4342,0x9985,0x864,0x12e7,0x611f,0x3773⟩,Move.read,
  (Bits.readTree 7 0x16dac1827c61a800000061a800000028a8c2584461a800000061a8000000001e00493e16bac4bb14312f861a800000061a80131983ad430d401e85630d400000030d401366416928c35008fb68a639800000a639855b28712a30d4023e74258ee00000258ee13d021de40c3500901b88003000000800303a4f00045001cfdafdf230d40244b419d080000019d08095c610b3061a80497442b8b4000002b8b40d2780022c00cf854050400dbb940ab400f42540d8c0124f963960c3500949a041f600000041f6002a584b22186a012824071c800000071c8000000008b002ab95c03030d402653c0a754000000a754000000011600493eb834461a804e3cc0ba1c000000ba1c0000030c40c35009f1500b0e0000000b0e00000063e4186a01474100f79000000077c000000008b00061a50142000c35501f900186a5041e0030d4508620061a85091600c3505)⟩
def crest325LRRLLRLPage1 : Entry := .page
  ⟨⟨0,0x4268,0xb5bf,0x559c,0xbb23,0x22ca,0xa9d,0x5a02,0x4592⟩,Move.read,
  (Bits.readTree 7 0x153c20b1e230d400000030d40000001d3f21219430d400000030d4000000000f00249f0b2cf186a006733186a000000186a0005bf0dfe8b095064a70c350000000c350036790004480493e2da1630d401e79630d400000030d40159ee1f998c35008129881898000008189823c284634186a011c351389100000138910b1840008b00432359c4a30d402354a2006800000200680ec2a14a1c61a8047df83a8a4000003a8a418c940022c00e7ed6b158c3500910c0502f800000502f812c780045801b77280fc801e84a81b300249f2e0f7186a012b27077530000007753000000e94e30d402542a09f7c0000009f7c000000011600493ebd0dc61a804cb000ad60000000ad60000003a670c35009cb900a700000000a7000000076d6186a01428a00d100000000674000000008b00061a50142000c35501f900186a503670030d4507af0061a85091900c3505)⟩
def crest325LRRLLRLList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLLRLPage1)
    [crest325LRRLLRLPage0]
def crest325LRRLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010033903)
theorem crest325LRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] :=
  cover _ crest325LRRLLRLList crest325LRRLLRLTree _ (by decide +kernel)
def crest325LRRLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x40db,0xf41d,0x19b99,0x527,57,0x7f36,0x299c⟩,Move.read,
  (Bits.readTree 8 0xdf6e0000030d400000030d40000001344a0305630d400000030d400000016bf405bda30d400000030d400000019390084f030d400000030d4000000000f002625aa0238027ac4a038002ab98bbccc0b0e230d400000030d40000001f30a0d73e30d400000030d4000000000f002191cb274709e4d186a000000186a0000000007900f424501c10124f859f3984f6d8c350000000c35002a3387a4578d02b73c6161c000006161c1cdf8002140249f17fa8bdca0633e8b876000000b8760315205910c2f106a7e0c30b800000c30b8415080044002ab9ac1c061a803da8061a800000061a802fb0828fa30d4021e9e2d3d0000002d3d01753e16d0186a011d2011db00000011db005e81000890040165013e0043235bd18c35008d0d06e268000006e26809960647861a8046d7c32f540000032f54026f832fe30d40231de17da20000017da200518001120070e8a027c0073f6b9e4186a0116dc0b31f000000b31f000000df00c35008ce385500000000550000000000448019f0a809f001b77281ae801e84a82be00249f2f81861a8047050282f800000282f8000002060186a011dcb0975d000000975d000000008a002dc65876461a80464b8211940000021194000000022800aae5666f186a011376065fd00000065fd000000be7c61a8045f3416f3c0000016f3c0000000228007a114050000927d74eb186a011196032a900000032a9000000d44861a804780c065d000000065d0000003524186a0123be00cc40000000cc4000000d4b061a80499980198c000000198c000003488186a012af6002f600000001c4000000008a0001865014000030d501f600061a502ac000c355036200186a506ef0030d450dfe0061a850f5400c3505)⟩
def crest325LRRLLRRLLList : ℕ → Entry := fun _ => crest325LRRLLRRLLPage0
def crest325LRRLLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRRLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x3af5,0x4362)] :=
  cover _ crest325LRRLLRRLLList crest325LRRLLRRLLTree _ (by decide +kernel)
def crest325LRRLLRRLRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x6501,0xd545,0x150d4,240,0x1ca1,0x839d,0x2a4e⟩,Move.read,
  (Bits.readTree 7 0x4c7981d240c350000000c3500000007c46839338c350000000c350000000003c00927c2d0a14202cc61a800000061a800a9483d91586f0bce6186270000018627072b70008600927c5b2a17a380dbe9175de00000175de080450a9b8c350082fc8c350000000c350063ec870b061a80464f83d0a8000003d0a8106842038186a011e5c0cf72000000cf7202a080869461a8046e442c440000002c440055340022800cf854050000dbb9407d400f42540aa80124f96333186a0118b0091ab00000091ab000000a39461a8046b581f97c000001f97c000000022800aae56f95186a011ac105d890000005d89000000008a00249f5f0d461a80482540ced4000000ced4000003cb6186a0128bf019330000001933000000ad9c61a804bee8033800000003380000003e11186a01330000851000000046b000000008a00030d5014000061a501f6000c35502ac00186a504ce0030d4508580061a8509af00c3505)⟩
def crest325LRRLLRRLRLList : ℕ → Entry := fun _ => crest325LRRLLRRLRLPage0
def crest325LRRLLRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRRLLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x3af5,0x3f2b)] :=
  cover _ crest325LRRLLRRLRLList crest325LRRLLRRLRLTree _ (by decide +kernel)
def crest325LRRLLRRLRRPage0 : Entry := .page
  ⟨⟨0,0x4650,0xd66a,0x540b,0xa63e,0x83a,0x2c4e,0x6099,0x38f9⟩,Move.read,
  (Bits.readTree 9 0x126b202b34186a000000186a0000000a74b02f580c350000000c350000000003c80927c2c840c35003ad90c350000000c3500271004aa85cc00312d461a800000061a8014888002240249f16308186a00f3bd186a000000186a0098b10da9c61a8048424610ac00000610ac35f9c22448c3500902c0adc5800000adc5862ee0483d186a01210c12c0c0000012c0c09d140008b0039fb598ca30d40244be2097e000002097e0ed8c13a7061a8048f0c3ce98000003ce981b23c0022c00d59d688f0c350092420750780000075078331e05250186a0125690e01a000000e01a05f4b0008b00331d5a6fc30d4024c2c1aab2000001aab20aea61530061a8049a20332840000033284144a00022c00c65d4050800c96940ac000cf854107800dbb94163000f425419080124f96b0a0c350093c6861bb00000061bb0252a85768186a0127fa0ba78000000ba78043720008b0030105b13430d402537a14d5c0000014d5c0641a00116005e9ab6f3861a804b0f0222480000022248000040022c00b71970958c3500959883edf0000003edf000000004580155caeef3186a012ff7058e400000058e4000000008b00249f5dc2c30d4026e64062aa00000062aa000001bd4c61a804ec6405ab80000005ab80000037f68c35009e8f80571000000057100000071b6186a01410b0096d000000046b000000008b00030d5014200061a501f9000c35502b000186a506fa0030d450e1e0061a850f8700c3505)⟩
def crest325LRRLLRRLRRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x5f17,0xbfc6,0x13e06,0x92a,374,0x7f01,0x3062⟩,Move.read,
  (Bits.readTree 8 0xd6da03cf7186a000000186a00000008a380450d8c350000000c350006960003c80927c2dd428ea4100aa2f21e000002f21e07e6210dc2cd2e147c030cea0000030cea0f000001100124f8b3bd1809c0d803186a000000186a00b7f108df861a8045ea056760000005676031fb02d85186a01227a10db70000010db7090670c45461a8049a2c3aafc000003aafc15fa83268186a01277a0d423000000d423040640008a003874501400039fb5cf8861a804a4d03197c000003197c0e1c4354a186a012aa90b45c000000b45c02be40008a0035675dc5061a804b3042ab14000002ab1409c0c38a3186a012e02099020000009902019450008a00325a501400033e1502ac0036ee504ce003d095058400493e5e75861a804afb420bf00000020bf0013cc3dab186a012af0077b000000077b0000000008a002dc6583a630d40252f20d622000000d6220000000116005572b228061a804a73413c940000013c94000000022c00927d64b68c350098a881bfd0000001bfd0000004933186a0134cf026ca00000026ca000000008b00124f5906630d40276b802b860000002b8600000121ac61a804fb6002afc0000002afc0000024458c3500a03a802a980000002a98000004953186a0143de0037200000001d3000000008b0001865014200030d501f900061a502b0000c355041e00186a506f80030d450d5d0061a850ec300c3505)⟩
def crest325LRRLLRRLRRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLLRRLRRPage1)
    [crest325LRRLLRRLRRPage0]
def crest325LRRLLRRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325LRRLLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x3f2b,0x4362)] :=
  cover _ crest325LRRLLRRLRRList crest325LRRLLRRLRRTree _ (by decide +kernel)
theorem crest325LRRLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] := by
  refine Covers.join 3 0x3f2b ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x3af5,0x3f2b)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x3f2b,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRLRR
theorem crest325LRRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRLR
def crest325LRRLLRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x2348,0x10e88,0x19ff2,0x170e,0,0x7bd6,0x2f71⟩,Move.read,
  (Bits.readTree 7 0x849800000186a000000186a0000000bdda00000186a000000186a0000000ddeb00000186a000000186a00000000078013d625011c0155cc5929480e7b8c350000000c350000000003c80927c2c942725c1241c3048e000003048e092381c20a8b2050bf0bbd0800000bbd08297a85ed163500bfcc17d940000017d9405ae100087007a125013900927c58f11771d0ca4415984000001598403e2e0aaf1823a0dc0d13c240000013c24021bf000880055735c9d186a00f2b7141ad00000141ad049050d6d186a00f8610f42b000000f42b00eae000880043235e79186a0105ef0d651000000d651000000f1d186a0109350c935000000c93500000000880039fb5fd5186a010caa0bcc2000000bcc20000008598c3500875905847800000584780000000448019f0a809e801b7728152801e84a820680249f2c6a861a80445882949400000294940000025a230d402265e1343400000134340000000112005b8cb41c186a0115af08fb60000008fb6000000adc8c35008b00042ad00000042ad00000000448013d62809f00155cadec061a80447a01dc84000001dc8400000387e30d40230740c9a6000000c9a60000000112003d08a027c00493eb1b18c34d08d07828be80000028be80000051b230a8625a780706c000000706c000000011400249ebfb11847d135b001bea0000001bea000000a7ac611e44e30c035100000003510000002a361856c13a710067800000003d4000000008a00030d5014000061a501f5000c355036100186a5079f0030d450d400061a850f5700c3505)⟩
def crest325LRRLLRRRLLList : ℕ → Entry := fun _ => crest325LRRLLRRRLLPage0
def crest325LRRLLRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRRLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x3af5,0x3f2b)] :=
  cover _ crest325LRRLLRRRLLList crest325LRRLLRRRLLTree _ (by decide +kernel)
def crest325LRRLLRRRLRPage0 : Entry := .page
  ⟨⟨1,0x4268,0x80e9,0xb252,0x148aa,0x1d4b,0x441,0x6c34,0x3302⟩,Move.read,
  (Bits.readTree 6 0x426380378c61a800000061a800000029a40047aa30d400000030d40000001561584605eab186a000000186a0000000008500f4245012a0124f85f1c15360092d6186a000000186a0052c60bae8b4b7861de8c350000000c350036518004480493e2ceb030c541c2e830d400000030d4015b6a1d8c0c35008a880b329000000b32905f19841d7186a011d421234500000123450825f0008b0043235906c30d402454017910000001791005478141e861a80486f4243580000024358000000022c00dbb94050800f42540abc0124f968d18c350092ac03ffa8000003ffa8000005e2e186a012715053c400000053c4000000008b00249f5baec30d40261ca05d4e0000005d4e000001ea80c35009ee100b4f8000000b4f8000005fb1186a01421f00eab0000000794000000008b00061a50141000c35501f800186a503660030d4506f70061a85086000c3505)⟩
def crest325LRRLLRRRLRPage1 : Entry := .page
  ⟨⟨1,0x4650,0x801d,0xb149,0x141c9,0x1ebd,4,0x6b26,0x3348⟩,Move.read,
  (Bits.readTree 8 0x10f7c00ebc186a000000186a0000000a91e812950c343800000c34380000047c2bfda0ba9c30d400000030d40000400010c01e848a02560249f0b044159c10917c186a000000186a0054350c898b54e8617f8c350000000c350046520004480493e2d5bc30d401d1d630d400000030d4018bd81032461a80455445599000000559902b81c24320c35008d8f0966f000000966f0405e84c22186a011ecb0fb4b000000fb4b04e590008b004016501420043235a1e430d40246da2089800000208980c12014ba461a804879c3e890000003e890179880022c00ee0969f58c3500927b05a728000005a728117100045801cfdad8cc186a012acc08fc90000008fc9000000008b0036ee502b0003d09504d500493e5c42e30d4025ca40ecc4000000ecc4000001871061a804e508151680000015168000000022c00927d714d0c35009fb601dca0000001dca0000006275186a014201029030000002903000000008b00124f5c3cc30d4028af202c100000002c10000001333061a7c52c7802ca00000002ca0000003b75186a01505c0093a00000004e1000000008a00030d5014100061a501f8000c355036600186a504d40030d450a8b0061a850bf500c3505)⟩
def crest325LRRLLRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLLRRRLRPage1)
    [crest325LRRLLRRRLRPage0]
def crest325LRRLLRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325LRRLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x3f2b,0x4362)] :=
  cover _ crest325LRRLLRRRLRList crest325LRRLLRRRLRTree _ (by decide +kernel)
theorem crest325LRRLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 3 0x3f2b ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x3af5,0x3f2b)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x3f2b,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRRLR
def crest325LRRLLRRRRPage0 : Entry := .page
  ⟨⟨0,0x7d00,0x4527,0xeae7,0x18f65,0x624,0xd7d,0x82d5,0x3343⟩,Move.read,
  (Bits.readTree 7 0x2da600f99061a800000061a8000000222d20dc7630d400000030d4000000000f20249f0be4298fc115ac30d400000030d4009c4014105883c2c840618f000030618f0221480021c0249f17868601ac345b861a800000061a802c1d03cca30d40223822b62a000002b62a1825e14e98c3500950b8880f000000880f0457385aa230d4025d941a860000001a86004f14001140073f6b6b40c35009295850c080000050c08000000045001b77280fb001e84a815580249f2e71e30d4024c2611da40000011da4000001cea8c350091e503bde0000003bde000000004500155cac2fc186a012005059070000005907000000008b00249f58ed230d4024f740634600000063460000011e5861a804c17c063a400000063a40000023c60c35009a8580650800000065080000047a9186a013d3b006200000000390000000008b00030d5014200061a501f9000c35502b000186a504d30030d45085e0061a8509c100c3505)⟩
def crest325LRRLLRRRRPage1 : Entry := .page
  ⟨⟨1,0x4268,0x4fe3,0xdf5f,0x17479,0x1e92,0xbb0,0x7592,0x3a2e⟩,Move.read,
  (Bits.readTree 7 0xe4e100000186a000000186a0000000a1000116d0c350000000c350000000003c80927c2d6a89fc704e6f8c350000000c35002f96040245a49c2de7461908000006190811d2c002240249f176b02ffc21b9702ed5c000002ed5c1182213e30c350085550acc3800000acc3863168639c30d40239d822d580000022d58142541a548c35008fc68651800000065180165200045001cfdaedf030d4023db4148200000014820031da00114006ddca03ec007a12a055800927cbed88c35008deb83d960000003d960000004f35186a011a87055280000005528000000008b00249f59c6e30d40252340611200000061120000013a5061a804cd9405fbc0000005fbc0000027678c35009be8805e980000005e98000004fc2186a014097006e100000003c6000000008b00030d5014200061a501f9000c35502b000186a5041d0030d4507aa0061a85091300c3505)⟩
def crest325LRRLLRRRRPage2 : Entry := .page
  ⟨⟨1,0,0x724,0x11d95,0x1aa48,0x2130,14,0x7fc3,0x40d0⟩,Move.read,
  (Bits.readTree 7 0x1c51c0000061a800000061a800000032a6c0000061a800000061a8000000001e005573163304023c030d400000030d4000000000f20249f0b4309c098c3500c350000000c350027100489151d50c69d1852a000001852a09ecd0008700927c585f173550f0d91832600000183260acef0c99185850e47c1143100000114310453e0f3a186a00fb100d1d3000000d1d30239d08730c2fa87cc7051030000005103001ca00044801b772809e801e84a80f880249f2cc9c619e43f79823b900000023b90000002c0e30d402404c10e0c0000010e0c0000000112005572b92d1865d10f8905ef30000005ef3000000008900249f593c4617a44b30c0ce68000000ce680000034b01863e134e9017fb00000017fb00000088f061a8057b800281c000000281c000002e30186a016a7c005ec000000038d000000008a00030d5014000061a501f6000c35502ac00186a504cb0030d45079c0061a85090100c3505)⟩
def crest325LRRLLRRRRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLLRRRRPage2)
    [crest325LRRLLRRRRPage0,
     crest325LRRLLRRRRPage1]
def crest325LRRLLRRRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a001a9020001003f2b4)
theorem crest325LRRLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] :=
  cover _ crest325LRRLLRRRRList crest325LRRLLRRRRTree _ (by decide +kernel)
theorem crest325LRRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRRR
theorem crest325LRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRRR
theorem crest325LRRLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLRR
theorem crest325LRRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLLR
def crest325LRRLRLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x6c5e,0xb95d,0x145ab,0x2cbd,0x2055,0x63c4,0x51ab⟩,Move.read,
  (Bits.readTree 5 0xf43400156186a000000186a0000000a911011660c350000000c350000000003c80927c2ed68a47485f850c350000000c350047c4074a85fbf83796456704000005670426bf8274e186a0116390d021000000d02104a5c0008a00493e5f65061a80499cc1de10000001de100000020838c3500a313020ea00000020ea00000064f3186a0151f00193c0000000f2a000000008b000c355014200186a501f80030d4503630061a85041700c3505)⟩
def crest325LRRLRLPage1 : Entry := .page
  ⟨⟨1,0,0,0x12d13,0x1a4c4,0xf70,0x1ee2,0xa651,0x366c⟩,Move.read,
  (Bits.readTree 8 0x401d000000c350000000c3500000005883000000c350000000c350000000003c00aae62f66c000000c350000000c350018bd8003c00927c2c58140000061a800000061a8019064275d20000030d400000030d4009c401494200000186a000000186a008e3200079007a125011e00927c5b1d9800000c350000000c3500550d0603040000061a800000061a80306502e0c3500000009a740000009a740472c04430d40000001de14000001de140ba1800104006ddca0262007a12a03ac00927cbe061a80000002b378000002b3780000022c61a8000000280840000028084000000021000b71969061a800000024fac0000024fac0000031461a8000000220d400000220d40000000210009eb1404d000aae560030d4000000103de00000103de00000123186a0000000722c000000722c00000000850021915ac8c350000000338d800000338d800000660c3500000002fa28000002fa28000000042000dbba809a800f422814b80124faf4861a8000000140b800000140b800000232186a000000045680000004568000000008600155c5adc61a80000000ec28000000ec2800000367186a0000000309200000030920000000086000f425013800124f58ba30d400000004ba20000004ba20000017e461a800000006ce80000006ce8000000021c00249d63a8619b00000003b5c0000003b5c00000201461a800000001edc0000001edc00000232f186a0000000029900000001b3000000008a0001865013e00030d501f200061a50358000c355061f00186a50ba10030d450e480061a85103700c3505)⟩
def crest325LRRLRLList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLRLPage1)
    [crest325LRRLRLPage0]
def crest325LRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000caf1)
theorem crest325LRRLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x3af5)] :=
  cover _ crest325LRRLRLList crest325LRRLRLTree _ (by decide +kernel)
def crest325LRRLRRLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x9a5b,0x466f,0x8585,0x1c90,922,0x5cdc,0x50b4⟩,Move.read,
  (Bits.readTree 8 0x2b87000000585a800000585a8000003b0858ef818310bc79800000bc7301b580004380927c2fa388ab3061d50c111800000c111839270416030d401d2e42bb74000002bb7416b7e16c08c35008c6e08f980000008f9805397071d630d4023baa24314000002431418cfe1dfa8c35008b0d869e000000069e00325880045001cfdafef430d40236c61900c000001900c0c2e010e6461a8046ba02f2ac000002f2ac16a5c22d28c35008d36858188000005818828a98004580192d280a10019f0a80fc001b77281b2001e84a820d00249f2c7d3186a011a030a4ed000000a4ed049060943830d40233b2131e400000131e407b2000116005e9ab317061a8046e2422d980000022d980c078275d8c35008e6e83f718000003f71812b58004580161fa80a10016e32d0c7186a01208c061770000006177000000008b002ab95b9fc30d4025666094d000000094d0000000011600493eb8b3061a804ff2c0a804000000a8040000031af0c3500a2cd80a190000000a19000000455018698149c900a4a0000000a4a000000c7f030d40292940099a000000099a000001754186a014d38004dc000000028800000000890001865014000030d501f700061a502ae000c355036500186a507af0030d450cab0061a850d5f00c3505)⟩
def crest325LRRLRRLList : ℕ → Entry := fun _ => crest325LRRLRRLPage0
def crest325LRRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] :=
  cover _ crest325LRRLRRLList crest325LRRLRRLTree _ (by decide +kernel)
def crest325LRRLRRRLLLPage0 : Entry := .page
  ⟨⟨1,0x4268,0x6807,0xaffb,0x10180,782,0x1d16,0x834b,0x331d⟩,Move.read,
  (Bits.readTree 9 0x4aa2835770c350000000c3500000007383056a18c350000000c350000000003c00927c2cb44cc742c11c619cc00000619cc2658423c06025831f20564fc00000564fc1ac9c223030d401ef4430d400000030d401ebf818a1186a011e5910c8a0000010c8a078230e148c35008ff9874690000007469030ff8773061a804833c2d9e0000002d9e0073cc0022400cf85404f800dbb9407cc00f42540aa00124f97efa30d40246de13226000001322600e2210f00c350092b40465e800000465e80170000450016e32c93230d4024e1c103f400000103f40000013d68c350093f083c5b8000003c5b80000000450013d6280a000155cad51a30d4024b6a0cfd6000000cfd60000019a80c350092a282a118000002a118000000045000f42280a000124fafcae30d4024d6e082520000008252000001f130c3500959b8168600000016860000000045000927afdde30d4025ff403fce0000003fce000001f228c3500990100b5c0000000b5c0000000045000493afb8030d40268e2018060000001806000001efa0c35009af2802f580000002f58000007c2630d4026d20005de00000005de000001e83186a0138cc0027a000000015800000000890000c35013f000186501f500030d502ab00061a50417000c355058300186a509c60030d450d4e0061a850dff00c3505)⟩
def crest325LRRLRRRLLLList : ℕ → Entry := fun _ => crest325LRRLRRRLLLPage0
def crest325LRRLRRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRRLRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x3af5,0x3f2b)] :=
  cover _ crest325LRRLRRRLLLList crest325LRRLRRRLLLTree _ (by decide +kernel)
def crest325LRRLRRRLLRPage0 : Entry := .page
  ⟨⟨0,0x4650,0xb6ce,0x6c14,0xb2b3,0x6e7,0x36e1,0x7017,0x3c73⟩,Move.read,
  (Bits.readTree 8 0x24d600000030d400000030d400000011a73068f1186a000000186a000000000790124f858ed1390e0b937186a000000186a0095a50d230c350074180bb47800000bb4783f6e050f030d4021d6c30d400000030d40221bc1afb0c35009119897898000009789849270796c30d40241de2106400000210640f1f21003061a80486a43885000000388501757c0022c00cf854050400dbb9407dc00f42540ab40124f9623b8c350091b4068858000006885828ca8468d1869a124600bf6f000000bf6f0441f0008b002f4d591a230d4024c5815b8e0000015b8e06ba212ce861a8049da82769800000276980a0a40022c00b0fd4050800b71966db0c350095498404080000040408026f8541a186a012df20749a000000749a000000008b0027ac50142002ab95b70e30d4026b260ba16000000ba16000000011600493eb91e061a804e0fc0fef0000000fef000000320c8c35009e038163d800000163d8000000045800927ae369186a014066017e500000017e5000000c87c30d402842c016900000001690000001930861a8050b0c015b800000015b800000207a186a01464700620000000030a000000008a0001865014100030d501f800061a502af000c355041d00186a5091e0030d450cac0061a850d6000c3505)⟩
def crest325LRRLRRRLLRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x601d,0xc6cd,0x12c13,0x818,0x2029,0x7d62,0x38e2⟩,Move.read,
  (Bits.readTree 9 0x6237016fa8c350000000c35000000045d7c190f461a800000061a8000000001e40493e16b62799c0ed16301d200000301cc0ca5418c856ac02e1686181c000006181c1a5800021c0249f1730c601c4322e85aa9c000005aa9c224e8305430d401f7a630d400000030d401eef411598c3500914308d550000008d550466484f2630d4024c1c1eb16000001eb160edec151d0c350092da870e480000070e483377857a630d4024d361a57c000001a57c0a17a001140064b4a02800067c2a03ec006ddca0558007a12a06c200927cb6720c3500947285bd08000005bd081b6f05c9e30d402551c14fa80000014fa8055bc00114005e9ab7cb8c350094a204d5c8000004d5c8107e861ea30d4024f8a11cc00000011cc002e9e0011400587ea0280005b8cb8fb0c3500923103c760000003c760000006c0e30d402490a0e036000000e0360000000114004f58a0280005572bd2a8c350091c8830f000000030f0000000461a186a01224504e920000004e92000000008b001e845014100249f5980230d4024b4e079e200000079e20000012f2061a804aeb80a8a0000000a8a0000000022c00493d661d0c3500981d80f5d8000000f5d8000004c15186a013293014ed00000014ed000000008b0009275970e30d4026c5a0162200000016220000012ef061a804dfd0015d000000015d00000025ed8c35009c658015b800000015b0000004c43186a013a8c001de00000000f8000000008b0000c350142000186501f900030d502b000061a5041e000c355058c00186a50b3d0030d450f7e0061a8510e200c3505)⟩
def crest325LRRLRRRLLRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLRRRLLRPage1)
    [crest325LRRLRRRLLRPage0]
def crest325LRRLRRRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325LRRLRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x3f2b,0x4362)] :=
  cover _ crest325LRRLRRRLLRList crest325LRRLRRRLLRTree _ (by decide +kernel)
theorem crest325LRRLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x3af5,0x4362)] := by
  refine Covers.join 3 0x3f2b ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x3af5,0x3f2b)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x3f2b,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRLLR
def crest325LRRLRRRLRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x8d5a,0xa5bf,0xe4e1,854,0x4daf,0x7d22,0x3bf1⟩,Move.read,
  (Bits.readTree 9 0xd19e01a7b186a000000186a00000008c14826280c350000000c350000000003c80927c2e1626f6c16d1a30d400000030d401334a1a502f8821b6c42bf06000002bf060bbd61659186a00fda81617e000001617e09d1a0f5c8c35008d1b0b463000000b463080d00479630d40244ce1f110000001f1100bf3a00114006ddca027e007a12a03e800927cb4b70c3500926c86dcb8000006dcb8272d0587430d4024902187ac00000187ac0753c16c08c350092cf058b480000058b4815de8004500161fa80a00016e32ddee30d4024b52145cc00000145cc0403818528c350092bd84bbb8000004bbb80bbe000450014992e48230d4024bcc10e9a0000010e9a0166800114004f58a03ec005572bb6c0c350094e683bf88000003bf880000078ba30d4025a360db28000000db280000000114004322b096061a804b7001760c000001760c000000022c007a11407dc00927d699b8c350096888236680000023668000005391186a0131e1031000000003100000000008b00124f5a84230d4026b620473a000000473a0000014fc061a804ddf00612c000000612c000000022c00249d69b28c35009cfc00660000000066000000053d9186a013b06006300000000630000000a83c30d40276f4006140000000614000001eb8186a013d940033b00000001aa00000000890000c350140000186501f700030d502ae00061a5041c000c355058a00186a50bf10030d450ec50061a850f7700c3505)⟩
def crest325LRRLRRRLRLList : ℕ → Entry := fun _ => crest325LRRLRRRLRLPage0
def crest325LRRLRRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRRLRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x3af5,0x3f2b)] :=
  cover _ crest325LRRLRRRLRLList crest325LRRLRRRLRLTree _ (by decide +kernel)
def crest325LRRLRRRLRRPage0 : Entry := .page
  ⟨⟨0,0x4650,0x9f52,0x7934,0xad52,0x649,0x3e44,0x731f,0x404c⟩,Move.read,
  (Bits.readTree 8 0xebe200000186a000000186a0000000d6b608838186a000000186a000000000780124f85bac270501433c30d400000030d4012b9413f2186a00e0c614c6a0000014c6a04e780fa30c350082738a62a800000a62a84ff08510a30d40243a41d130000001d1300c1ea00114007a12a027e00927cbb7a8c3500946687919000000791904436871d430d4024b4215abc0000015abc0744000114005b8cbe590c35009379047ee00000047ee0110184176186a0127f207c930000007c930119f0008b0027ac50141002ab958dd830d40256480cd0c000000cd0c00000156dc61a804ba0014bd40000014bd4000000022c007a114050800927d6de48c350098a581fe98000001fe98000005b90186a0135ae02c100000002c10000000008b00124f5b5aa30d402754002f6e0000002f6e0000011da861a784f73402dc80000002dc8000002e0f8c35009eb7002b780000002b78000005d08186a013fda004d90000000264000000008b0001865014200030d501f900061a502b0000c355041e00186a508650030d450a850061a850b3800c3505)⟩
def crest325LRRLRRRLRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0x884e,0xb851,0xfdb0,0xc3b,0x5161,0x7b73,0x3e94⟩,Move.read,
  (Bits.readTree 9 0x387f40000061a800000061a8000000230b80132630d400000030d400000014a2001e7f186a000000186a00000000079010c8e5b28701a5e0c350000000c350000000003c807a12280e180927c2e8f1412b0b62e186a000000186a009b9408cd0c35005d418c350000000c35004e6387b8c61a803f1fc58b9c0000058b9c290b82938186a011cf717e310000017e3111ff80bc5061a8048a204025800000402581b3f00022800dbb94050000f425407d40124f9775a186a0123a51058c000001058c083f30e57c61a804a1f83f3ac000003f3ac224c40022800bd3579d4186a0125230cb7e000000cb7e048c70ee0c61a80494782e404000002e4040e6e80022800b0fd4050000b7197d79186a0124920ab06000000ab0602ee50fe8c61a80491402789400000278940930c0022800a4c960e20c350093088467f000000467f00d4d800458013d6280fb80155cac737186a012b89070aa00000070aa000000abd630d40258f20b5e0000000b5e00000000116003d08a028400493eb714861a804bf08119600000011960000002e090c35009a780184c000000184c0000000045800927adcba186a01389b023240000002324000000b91830d402751c02fda0000002fda000000011600124eb73c461a804f0500461c000000461c000002e6a8c35009e74805ea00000005ea0000000045800249adc81186a013e58006120000000612000000b97030d4027dda005fe00000005fe000001ec9186a0141550036d00000001be00000000890000c350140000186501f700030d5036500061a504d3000c355064100186a50caa0030d450f800061a85103300c3505)⟩
def crest325LRRLRRRLRRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLRRRLRRPage1)
    [crest325LRRLRRRLRRPage0]
def crest325LRRLRRRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325LRRLRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x3f2b,0x4362)] :=
  cover _ crest325LRRLRRRLRRList crest325LRRLRRRLRRTree _ (by decide +kernel)
theorem crest325LRRLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] := by
  refine Covers.join 3 0x3f2b ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x3af5,0x3f2b)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x3f2b,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRLRR
theorem crest325LRRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRLR
def crest325LRRLRRRRLLPage0 : Entry := .page
  ⟨⟨0,0x7d00,0x470f,0xe209,0x168de,0x513,0x1ff2,0x862e,0x3b8c⟩,Move.read,
  (Bits.readTree 8 0x558e024bf8c350000000c350000000407502016c61a800000061a8000000001e40493e1682b41306430d400000030d4009c401f48ad3b060c70c350000000c35003c800004300493e2c890bfa70654e8bea0000000bea004c330576c61a803ff5061a800000061a803e3d420da186a0120a0111d800000111d8087a30984461a8049db43985c000003985c19a1c294d186a012b090c549000000c549031590a8d861a804a6cc2e21c000002e21c0a3d00022800c9694050000cf85407d800dbb940ab000f42540d840124f96b1a186a0128020abb4000000abb4020000afa461a80496e0278d000000278d0056840022800bd356cdb186a0123ad0922c000000922c00c660b83461a80488e821e040000021e0400d640022800b0fd4050000b7196f45186a0120be07e030000007e03000000cc7861a804837c1d3a4000001d3a40000000228009eb14050000aae57508186a011e55063000000006300000000cf6061a8048e18146f800000146f80000000228007a114050000927d65ae8c35008f7001fcd0000001fcd0000004b48186a0123de02b8e0000002b8e000000008b00124f5952630d402550202f2c0000002f2c0000012bc861a804b94002e240000002e2400000258c0c35009824002db80000002db8000004b84186a0134460036600000001d7000000008b0001865014200030d501f900061a502b0000c355041e00186a509ce0030d450e0f0061a850f6600c3505)⟩
def crest325LRRLRRRRLLList : ℕ → Entry := fun _ => crest325LRRLRRRRLLPage0
def crest325LRRLRRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRRLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x3af5,0x3f2b)] :=
  cover _ crest325LRRLRRRRLLList crest325LRRLRRRRLLTree _ (by decide +kernel)
def crest325LRRLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0x4268,0x634d,0xcdf7,0x149ac,0x204e,0x22f0,0x78d3,0x4102⟩,Move.read,
  (Bits.readTree 8 0x1d2bc0000030d400000030d4000000129e8012de186a000000186a0000000a8b08209d8c350000000c350000000003c807a122808f00927c2e708a39d04a0b0c350000000c3500271004b58584f02ffc461a800000061a8019e40002240249f17c6630906188762e052000002e052129e6162c8c3500816f8c350000000c3500885106f6e30d4023b0422714000002271413b141f8e0c35008db707f288000007f28848fe0412c1869911fc00e8a6000000e8a606f4e0008b0035675867e30d3e238c21a332000001a33208f721164461a7c478ec3254c000003254c0f37c0022c00c9694050800cf8540abc00dbb940d9400f4254106c0124f963538c350091a30528e000000528e00fad84b05186a0123de086f400000086f4000000008b002dc65a08e30d40251520f188000000f1880000000116005572b689c61a80495c8163b400000163b4000000022c00927d6d4f8c350097e7020a500000020a50000005a1b186a01354602e4b0000002e4b000000008b00124f5b2de30d402765c032060000003206000001672461a804fa8c031080000003108000002cff8c3500a01a0030580000003058000005aeb186a0143ed003cc000000020e000000008b0001865014200030d501f900061a502b0000c355041e00186a506fa0030d450bf60061a850d5f00c3505)⟩
def crest325LRRLRRRRLRPage1 : Entry := .page
  ⟨⟨1,0x38a4,0x21e3,0x103cf,0x1809c,0x2328,0xa96,0x86ef,0x4061⟩,Move.read,
  (Bits.readTree 8 0xccf100000186a000000186a00000009476811298c350000000c350001480003c80927c2f4913ef1045c617eea0000017eea055f00c7f15fd809b4f186a000000186a005d4d0008800927c5a730bd4405fd28b474000000b4740413987474618b037b044a8f0000004a8f020ac023aa186a0106fa0f44a000000f44a079530a18461a804a5203a858000003a85821ad42a65186a01166709bf20000009bf20082e0008a0033e1501400036ee501f6003d09502ab00493e5b32c61a80425dc219300000021930003503397186a010f10076810000007681000000008a002ab95ef1461a8040ac015a880000015a88000000022800927d60c40c35008b2f01861000000186100000041a8186a012c660189a000000189a000000838230d4026bf6018a400000018a400000188e8c3500a0d1002910000000291000000423d186a01442e0030e00000001c8000000008b0001865014100030d501f800061a502af000c355036600186a505880030d4509140061a850a7b00c3505)⟩
def crest325LRRLRRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLRRRRLRPage1)
    [crest325LRRLRRRRLRPage0]
def crest325LRRLRRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325LRRLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x3f2b,0x4362)] :=
  cover _ crest325LRRLRRRRLRList crest325LRRLRRRRLRTree _ (by decide +kernel)
theorem crest325LRRLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 3 0x3f2b ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x3af5,0x3f2b)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x3f2b,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRRLR
def crest325LRRLRRRRRLPage0 : Entry := .page
  ⟨⟨0,0x7d00,0x4959,0xdbf8,0x14538,0x65f,0x3aa8,0x82e3,0x4895⟩,Move.read,
  (Bits.readTree 8 0xa62003b10186a000000186a0000000ec9907ac1186a000000186a000c81000780124f85983e066e40c350000000c35009218041c2fa82185522fc9e000002fc9e11b5214b830d401ded230d400000030d401e0381512186a011e34149ae00000149ae0d4e70c440c350092f686c340000006c3401f8580044801b772809f001e84a80f900249f2f49861a804af702e9a8000002e9a80adf83c8a30d402517813d3e0000013d3e029e000112005b8cb0158c350093c60459300000045930035a045f830d40250940fd3a000000fd3a0000000114004f58a0280005572b2dd8c350093f6837c600000037c60000005bd230d40251980b5dc000000b5dc0000000114003d08a028000493ebcbb8c3500941c0228a000000228a0000004c64186a01272202eb90000002eb9000000008b00124f59f4630d4025a8e0323c000000323c0000013fe461a804c6ec0317400000031740000028170c350099e18030d800000030d80000050bb186a0137d9003b90000000203000000008b0001865014200030d501f900061a502b0000c355041d00186a5085f0030d450b2f0061a850bd400c3505)⟩
def crest325LRRLRRRRRLList : ℕ → Entry := fun _ => crest325LRRLRRRRRLPage0
def crest325LRRLRRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325LRRLRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x3af5,0x3f2b)] :=
  cover _ crest325LRRLRRRRRLList crest325LRRLRRRRRLTree _ (by decide +kernel)
def crest325LRRLRRRRRRPage0 : Entry := .page
  ⟨⟨1,0x4268,0x5f93,0xc691,0x11def,0x1898,0x3875,0x7623,0x4773⟩,Move.read,
  (Bits.readTree 8 0x1cb460000030d400000030d4000000129d203c99186a000000186a000000000790124f85eea27f8216d2e30d3e0000030d3e0e56e12a417c190c36017e340000017e34098ea0de88c35007c510c350000000c350072bf8454230d402335625ac00000025ac0171ee13650c35008e8e86a9e8000006a9e826d180045001b77280a0001e84a80fa80249f2d91030d402389e1761400000176140785417920c35008f2304f3f8000004f3f812b1800450016e32e4e030d40240c6117be00000117be032c61b1a8c3500917683b0a8000003b0a80004800450013d6280a000155caf51230d4024bbe0cf24000000cf240000011a9861a8049274151340000015134000000022c007a114050400927d6a238c3500924302018800000201880000053e0186a012b1902cf00000002cf0000000008b00124f5a5b230d402652e0318a000000318a0000014c9861a804da58030dc00000030dc0000029b50c35009c34003008000000300800000546f186a013c70003f60000000219000000008b0001865014200030d501f900061a502b0000c355041e00186a508630030d450b390061a850bec00c3505)⟩
def crest325LRRLRRRRRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0x3ccd,0xebcc,0x14c41,0x23df,0x2a3e,0x7ded,0x4d5b⟩,Move.read,
  (Bits.readTree 8 0x3290c0000061a800000061a8000000256dc0246c30d400000030d4000000000f20249f0b3c42688618bec30d400000030d4009c40192c2bc181408230cfc0000030cfc0cd16001100124f8b49e17cec0cdb3171ad00000171ad07b2c0e590c35006e370c350000000c3500861d047a230d4022750251880000025188194e214080c35008f64866dc00000066dc029e680045001b77280a0001e84a80fa80249f2dc1830d4023ba2167cc00000167cc07bdc187a0c350090d304922000000492200577000450016e32e80230d40246900fbd6000000fbd60076c00114005572be248c3500927b82eca8000002eca800000004500124fad16d186a0129c0033890000003389000000a36e30d4026f940336a000000336a000001479061a804f6f80333c000000333c0000028fe0c3500a03c80330800000033080000052c1186a0146730037900000001f5000000008b0001865014200030d501f900061a502b0000c355036700186a5063f0030d4509150061a850a7d00c3505)⟩
def crest325LRRLRRRRRRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRLRRRRRRPage1)
    [crest325LRRLRRRRRRPage0]
def crest325LRRLRRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325LRRLRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x3f2b,0x4362)] :=
  cover _ crest325LRRLRRRRRRList crest325LRRLRRRRRRTree _ (by decide +kernel)
theorem crest325LRRLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 3 0x3f2b ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x3af5,0x3f2b)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x3f2b,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRRRR
theorem crest325LRRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRRR
theorem crest325LRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRRR
theorem crest325LRRLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRRR
theorem crest325LRRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLRR
theorem crest325LRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRLR
def crest325LRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x9e4,0x1286d,0x19410,0xced,298,0x9427,0x2791⟩,Move.read,
  (Bits.readTree 7 0x15c140000030d400000030d40000001fa440125830d400000030d40050cc000f00249f0b4270720000030d400000030d4009c40160539643500461a800000061a80284680020c0249f16240bafd86fb80bc07800000bc078410e04230c350074cf0880c800000880c8141085060c33c0797505cba0000005cba0000000044001e84a809e00249f2e6a8c34807c75844ee00000044ee000000411061980474d0173500000017328000000022400927d602a30ca024940071aa00000071aa0000015ac30d222815604014000000400000000135630d3c289500133a0000001336000001ff1186a01637000594000000037f000000008900030d5013d00061a501f1000c35502a600186a5040f0030d45062a0061a85078500c3505)⟩
def crest325LRRRLLPage1 : Entry := .page
  ⟨⟨1,0,87,0x131fb,0x178ff,0x9db,18,0x9f8f,0x26ad⟩,Move.read,
  (Bits.readTree 6 0x151500000030d400000030d40000001b9f40000030d400000030d40000001f3ca00bb830d400000030d4005fa0000f001e848a02380249f0b1a9800b92186a000000186a0065630aa8401b4e8c350000000c35002e778003c80493e2d5a2dae6165cc30d400000030d40180341d0461a803f9646160400000616042e9ac2390613143c3e02e934000002e934000000022000f425404ec0124f96e5461684446e023f340000023f340000036d0619cc4cca8176840000017684000000022000927d7570c35007db981d128000001d1280000074c30d4028006048560000004856000001cd9186a01650800a4d00000006bc000000008900061a5013b000c35501ee00186a503560030d45056f0061a8506b900c3505)⟩
def crest325LRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRLLPage1)
    [crest325LRRRLLPage0]
def crest325LRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest325LRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x3af5)] :=
  cover _ crest325LRRRLLList crest325LRRRLLTree _ (by decide +kernel)
def crest325LRRRLRLLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x3777,0xfe29,0x16d82,0x10d2,0,0x7ff0,0x2a6f⟩,Move.read,
  (Bits.readTree 9 0x896200000186a000000186a0000000d2e100000186a000000186a0000000f5d400759186a000000186a00000000078013d625011c0155cc59446813758c350000000c350000000003c80927c2d8427b100ed0a30d400000030d400834812f05397031e585ff5c000005ff5c12a243ae0b0fc868f00c047800000c04782e6180043803d092809d00493e2da78bd9d863b10aceb000000aceb019d606ea0c27f86c9c8a622000000a6220190980044002ab9ac37861a803e4d05831000000583101e614247a30d40219241f982000001f9820482400112008646b43c186a01107d0cf0c000000cf0c002be0aaf8c35008ada0613d800000613d8000000044801cfdadaa861a80472a82e470000002e47000000302230d4023f3615c200000015c2000000001120067c2a027c006ddca0550007a12a082400927cb9a5186a0121a20a31a000000a31a000000db90c3500919d84c3e0000004c3e00000000448016e32f52061a804795c21f280000021f28000000022400aae561011869e11403069ef00000069ef000000a62861a804739017cc80000017cc80000000228007a114050000927d6dec186a011d55049df00000049df000000b83461a80483300c74c000000c74c000000022800493d6daf186a0124ad01a660000001a66000000b6e461a804b080035240000003524000002dbc186a012f7b006a900000006a9000000b70461a804c44000d540000000d54000002134186a0134b4001be000000010f000000008a0000c350140000186501f600030d502ac00061a50362000c35504ce00186a508590030d450dff0061a85101700c3505)⟩
def crest325LRRRLRLLPage1 : Entry := .page
  ⟨⟨1,0x55f0,84,0x129a3,0x19df3,0x14f0,4,0x8b22,0x36aa⟩,Move.read,
  (Bits.readTree 8 0xf87c0000030d400000030d4000000183680000030d400000030d4000000000f002ab98bfee20d41230d400000030d4003b6c000f00249f0b2d67186a0186a000000186a004e200a67c0b73e0c350000000c350049080003c80493e2f6c5beb82cb9861a4c0000061a4c2c4f82638c2b2065540c350000000c350060d8861a186a01003e0d86d000000d86d00b1d0dea30d4024794178120000017812000001d6c61a8049e002bc10000002bc10000000021c00cf85404e800dbb9407b400f42540a800124f97e78c350091cb0513d000000513d00000042d8c3500954304b598000004b5980000000440016e32c7e8c35009464845a880000045a88000004db8c350091d28401b800000401b80000000440013d62809e00155cad360c350083538399780000039978000006510c350095fb82eeb8000002eeb8000000044000f422809e00124faff08c350097778246f800000246f800000550061a80454a80d230000000d230000000022400493d7f0a30b9c2213c033b400000033b40000014a28c30b07a910062380000006238000005e2861a7c4006001c900000001c900000026d6186a0167f70029a00000001ab000000008a0001865013f00030d501f500061a502aa000c355041300186a5084a0030d450bc70061a850d1100c3505)⟩
def crest325LRRRLRLLList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRLRLLPage1)
    [crest325LRRRLRLLPage0]
def crest325LRRRLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest325LRRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] :=
  cover _ crest325LRRRLRLLList crest325LRRRLRLLTree _ (by decide +kernel)
def crest325LRRRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x3339,0xfb8d,0x16440,0x1d59,0,0x7c60,0x3086⟩,Move.read,
  (Bits.readTree 9 0x67d9000000c350000000c35000000047d7011bf061a800000061a8000000001e40493e179e89c1c83ec48c350000000c350028bf04cb8a9ad066128bfdd000000bfdd01c8e06580b36e060a08bf6b000000bf6b0267e00044003d092809e00493e2c2085df3837fd05659c000005659c10d30279e308c61c47a2d2aa000002d2aa0abc60011200aae6b682186a00f96614d300000014d30074c70c008c3500840e07b048000007b04810bb8640061a804280c42d100000042d101827000224010059404f8010c8d749830d4021be4191920000019192000001b9a186a0111120bdd0000000bdd000000000890039fb5e6e8c35008a98058b080000058b080000079c861a8045ef4297780000029778000000022400cf85404f800dbb940aa000f4254131c0124f97f6430d40235301241200000124120000011f18c3500910003fa48000003fa4800000004500155cacc8a30d40246a40dba8000000dba80000019108c3500939082d6e8000002d6e8000000045000f42280a000124fae33a30d40269e4091b600000091b60000018e90c35009b1e0186480000018648000000045000927ae27030d4027566034ca00000034ca00000189f8c3500a207806a680000006a6800000628430d402905c00d560000000d560000018a38c3500a50c001ab00000001ab0000004b79186a015384000020000000000000000008b0000c350141000186501f700030d502ad00061a50363000c35504cf00186a507a60030d450e030061a85101e00c3505)⟩
def crest325LRRRLRLRPage1 : Entry := .page
  ⟨⟨1,0x55f0,26,0x124cd,0x19b83,0x1eda,2,0x791d,0x40fd⟩,Move.read,
  (Bits.readTree 8 0xd6760000030d400000030d400000018b260000030d400000030d4000000000f002ab98b134d00960186a000000186a000000000790124f85f689bf4000000c350000000c3500271005ae2a13011d0030d400000030d4013aec0010c0124f8b8345c62c3578061a800000061a802e1c0299860a743173861a800000061a803236c2c7861a8047e585458000000545802a24800220010c8d709861a8040cd844f400000044f402044832986181c2ee1830ba00002830ba0000000022000e7ed765061a8045b3c2d230000002d23000000399461a8046d5c2a27c000002a27c000000022000cf85404f000dbb940a9000f425410300124f97d5061a80485982752c000002752c0000020c230d402611c123c800000123c80000000112005b8cb170186a0113c60842f000000842f0000000089002ab959d38c34f87a72038850000303885000000570461a803e910168700000c168700000000224007a11404f800927d719030d401f48808b460000408b460000014d28c350083f181abd8000001abd8000000045000927ae59430b121f61c02f880000002f88000001fe9186a00fa4400bf20000000bf2000000831061a803e9100102c000000102c0000030aa186a0169e000287000000019b000000008a0001865014000030d501f500061a502ab000c355041600186a5079e0030d450c890061a850dec00c3505)⟩
def crest325LRRRLRLRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRLRLRPage1)
    [crest325LRRRLRLRPage0]
def crest325LRRRLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest325LRRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] :=
  cover _ crest325LRRRLRLRList crest325LRRRLRLRTree _ (by decide +kernel)
theorem crest325LRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRLRLR
def crest325LRRRLRRLPage0 : Entry := .page
  ⟨⟨1,0,0x3d32,0xf2b5,0x12fb5,0x16fb,458,0x7404,0x2df6⟩,Move.read,
  (Bits.readTree 6 0x1a1b20000030d400000030d4000000112d805304186a000000186a00060f000790124f858f22668e0fa4430d400000030d40078741b3454524279445dcc0000005dcc00dec43b08b00286b538b780000000b780026d580043803d092809d00493e2df08bd1c061f70ab95800000ab958174f06b28c22906eac8ac19000000ac1901d5080044002ab9af0f8c35007df9884630000008463014170408c61a804471c303a400000303a400000237c30d402318c1577a000001577a0000000112006ddca027c007a12a03e400927cb384186a011f2d093670000009367000000b138c35009249840120000004012000000004480155cae72461a804888c1828c000001828c000000022400927d6670186a01279d036e500000036e5000000ad7c61a804dbac06d180000006d18000002b6f186a015cbd00ddd000000084b000000008a00061a50140000c35501f600186a504150030d45079b0061a8509b400c3505)⟩
def crest325LRRRLRRLPage1 : Entry := .page
  ⟨⟨1,0,0x353c,0xf691,0x1273a,0x1a15,0xa88,0x7ff6,0x3420⟩,Move.read,
  (Bits.readTree 8 0x66aa000000c350000000c350000000439fc1804061a800000061a8000a34001e40493e16a4097a783bc18c04c000398c04b823a1868e1491e0d299178c300011178c3039a009d515eee0b1921750700000175070592700088007a125013b00927c5d39170bf0c22e15c740000015c7405ed20ed817e270db4b14d960000014d9604e4d0008800557358680c350077500b382800000b38284fc504bb861a8041aec34564000003456405668296a30d402211a16b420000016b4200a7815d8186a01124c0a71d000000a71d00000000890033e15013e0036ee501f3003d09502a800493e5b828c350088d984a858000004a85800000679c61a8046414206700000020670000000022400aae57c9a30d40235d20dbb4000000dbb4000001b281869f12d5705d7c0000005d7c0000000089001e845013e00249f5b1a461a8049adc127c800000127c8000002fa9186a012d0d034cd00000034cd000000008a00124f5bf9861a804ace806a100000006a10000002feb186a01348700d5f0000000d5f000000bfb061a804e2b801ad40000001ad400000300d186a0141ac0034800000001f0000000008a0001865014000030d501f600061a502ac000c355041800186a506ec0030d450b280061a850d4200c3505)⟩
def crest325LRRRLRRLList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRLRRLPage1)
    [crest325LRRRLRRLPage0]
def crest325LRRRLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest325LRRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] :=
  cover _ crest325LRRRLRRLList crest325LRRRLRRLTree _ (by decide +kernel)
def crest325LRRRLRRRPage0 : Entry := .page
  ⟨⟨1,0x4650,27,0x12a9a,0x17dbd,0x14ff,0,0x65fa,0x392b⟩,Move.read,
  (Bits.readTree 7 0x1b9e40000061a800000061a80000002c99c0000061a800000061a80000003186c0000061a800000061a8000000001e004f589404700557317b81c04b0061a800000061a8000000207d20f28a30d400000030d400403e000f201e848a023a0249f0b1d700c81a186a000000186a00511d0a198000000c350000000c35002710058ba4597c861a800000061a800dc58001e401e849404780249f16005af441d4c0607440000060744213403322fb9c1d9d030d400000030d400e59e0010a00aae6b6f0c35006f698c34f800000c34f847b5857230d401d398227e800000227e805c5a0010c008646b548c25d87abb86573800000657380000062030b321eaee16ad20000016ad2000000010c006ddca0270007a12a053800927cbc98c31e0789405020800000502080000043c186a011eb408b340000008b340000000087002ab95a1e30d402518a0ea00000000ea0000000185c61a804dfb01778c000001778c000000021c007a11404e800927d7d60c3500a3d6823f480000023f480000052e8c350091170199480000019948000000044000927afc70c328881ad00e1f8000000e1f80000047f861a8061a80029ec00000029ec0000027c5186a0169e00054f0000000350000000008a00030d5013f00061a501f3000c355035a00186a506250030d450a4e0061a850c3d00c3505)⟩
def crest325LRRRLRRRPage1 : Entry := .page
  ⟨⟨1,0,0x86b,0x11d21,0x16a44,0x1ff7,92,0x7e45,0x410e⟩,Move.read,
  (Bits.readTree 7 0x173940000030d400000030d40000001183a01220186a000000186a000000000790124f8582626c000000030d400000030d4009c40122c53c1430dc86111c000006111c259c00021c0249f162845c8183bac860048000006004829ee8340861a803a9b449868000004986814bf43ed461a803f014314cc00000314cc0285822de30d40206f6150c600000150c60000000112006ddca027a007a12a03e200927cb369186a01167d092ba00000092ba000000b840c345087a7843f480000043f4800000004480155cae6d061a804708818cd00000018cd0000000022400927d7c4830d4029dd6072a000000072a00000010608c3500abe100f400000000f400000007d8c61a805675002c8c0000002c8c00000317e186a016e74005770000000365000000008a00030d5013f00061a501f5000c35502aa00186a504c90030d45079a0061a85090000c3505)⟩
def crest325LRRRLRRRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRLRRRPage1)
    [crest325LRRRLRRRPage0]
def crest325LRRRLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest325LRRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] :=
  cover _ crest325LRRRLRRRList crest325LRRRLRRRTree _ (by decide +kernel)
theorem crest325LRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRLRRR
theorem crest325LRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRLRR
theorem crest325LRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRLR
def crest325LRRRRLPage0 : Entry := .page
  ⟨⟨1,0,0x685,0x12938,0x170cc,0xee8,0x2168,0xa205,0x34e4⟩,Move.read,
  (Bits.readTree 7 0x7c3600000186a000000186a0000000b23700000186a000000186a000000000780155cc5f7270029c186a000000186a001c9c000780124f859257000000c350000000c350027100518c00933061a800000061a80217c8001e40249f1702d7521adfc30d400000030d401651a14e8c14e867a38be64000000be6405a4a86e430d401f3c22609a000002609a11ff61cb8c350078a70708900000070890275780043001b772809c001e84a80f500249f2c29186a00f42f0a17a000000a17a000ef09de30d3e21c44121780000012178000000010e005572b72461a8040e741cbe0000001cbe0000003608c3500916302f630000002f630000000043800f422809d00124fac530c350091698240a800000240a8000005ed0c350091ed0196e800000196e8000000044000927ad880c3458a4b781008800000100880000049e861a185431c028e400000028e4000002510186a01620d005a00000000389000000008a00030d5013f00061a501f3000c355035b00186a506270030d4508ea0061a850a3400c3505)⟩
def crest325LRRRRLPage1 : Entry := .page
  ⟨⟨1,0,18,0x130b7,0x15125,0xad5,0x23cf,0xa8cf,0x3327⟩,Move.read,
  (Bits.readTree 6 0x4d64800000c34c000000c34c0000006da0000000c350000000c3500000007a1a007080c350000000c350009900003c007a122808e00927c2c3e440271061a800000061a8010f2026aa00000030d400000030d4009c40145e0186a0186a000000186a008c1d00079007a125011e00927c5b1b48187f0c350000000c350055a08717f410f8970e774000000e7740000b0af0c35006e2388bde8000008bde83d4000042801e84a809800249f2f0c60fd03af6c23f400000023f40000002f7184c41049f0657d000000657d000000008600249f5a1e30b3c215260738600000073860000019c230c4021526039880000003988000001f4f186a01559e00c930000000789000000008900061a5013d000c35501f000186a503530030d4505540061a85074300c3505)⟩
def crest325LRRRRLList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRRLPage1)
    [crest325LRRRRLPage0]
def crest325LRRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest325LRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x3af5)] :=
  cover _ crest325LRRRRLList crest325LRRRRLTree _ (by decide +kernel)
def crest325LRRRRRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0,0x127ae,0x18d49,0x197b,0xc6d,0x8e62,0x3efa⟩,Move.read,
  (Bits.readTree 8 0x6eb300000186a000000186a0000000ad5e00000186a000000186a0000000c78200000186a000000186a00000000078013d625011c0155cc588ce000000c350000000c350000000003c80927c2c8269400000030d400000030d4009c40168520480000061a800000061a80341000020c0249f167f16bd800000186a000000186a00c85a0aa2307f60000030d400000030d40185501a0861a80000004726800000472681f6f43988c3500000007450800000745082d450799186a0000000aff4000000aff400000000870033e15013a0036ee501ed003d09502a000493e5813186a0000000a36f000000a36f0000008a1186a0000000977300000097730000000088002dc65948186a00000008c000000008c00000000a0d186a0000000810f000000810f00000000880027ac5013c002ab95ad2186a00000007af10000007af1000000bf8186a00000006b2b0000006b2b00000000880021915d2f186a000000060150000006015000000eb1186a0000000557e000000557e0000000088001b775013c001e84502a400249f584d0c35000000025ad80000025ad8000004c5461a8000000106680000010668000000022400557167e830d400000007c720000007c72000001b0e186a00000002ee70000002ee70000000089000f425013e00124f5bab8c350000000137c000000137c0000005ae430d3400000037be00000037be000000011400124eb77a8c309000000062900000006290000006dfc61a800000001b580000001b58000002309186a000000002e500000001d3000000008a0001865013f00030d501f500061a50360000c355063400186a50bd40030d450f520061a8510af00c3505)⟩
def crest325LRRRRRLLPage1 : Entry := .page
  ⟨⟨1,0,0,0x124c7,0x17ebf,0x1f63,0x15da,0x9431,0x47b1⟩,Move.read,
  (Bits.readTree 7 0x625600000186a000000186a0000000bdda00000186a000000186a000000000780155cc583ca800000c350000000c350000000003c80927c2fb09773800000c350000000c3500ae1004e4163eb00000186a000000186a0109a00f3c2f5d40000030d400000030d402336c13ca30d400000030d400000030d402702c144830d40000001c046000001c0460abae00110006ddca0278007a12a03de00927cb6a630d400000013f080000013f08007421a2030d400000010ffa0000010ffa0000000110005572bea830d40000000e3d2000000e3d200000127a186a00000005c470000005c470000000089001e845013d00249f5ba18c350000000240880000024088000007cf061a80000000d230000000d230000000022400493d6ed5185ac00000019690000001969000000d75861854000000313c000000313c000003400186a00000000567000000035f000000008a00030d5014000061a501f6000c355036000186a506310030d4508ff0061a8509af00c3505)⟩
def crest325LRRRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRRRLLPage1)
    [crest325LRRRRRLLPage0]
def crest325LRRRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem crest325LRRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] :=
  cover _ crest325LRRRRRLLList crest325LRRRRRLLTree _ (by decide +kernel)
def crest325LRRRRRLRPage0 : Entry := .page
  ⟨⟨1,0x55f0,17,0x1247a,0x19093,0x2117,0x928,0x8d8a,0x4509⟩,Move.read,
  (Bits.readTree 7 0x3376800000c350000000c3500000004f95000000c30b800000c30b8000006770000000c350000000c350000000003c009eb12808e00aae62c47d80271061a800000061a8000000001e40493e17451377d186a0186a000000186a004e2008c0292e80960030d400000030d401bc2e0010e0124f8b07a2dbce17f5e30d400000030d401a488195830b14199f430d400000030d401a4d01e7030d402042a226ea00000226ea10dd210ef186a0102150e3cc000000e3cc0670a09048c3500820e855a000000055a00017d800448019f0a809f001b77280f9001e84a815300249f2cce061a804303827c940000027c9400000292630d40235621295600000129560000000112005b8cb5e71866e0f128085e200000085e20000000089002ab95ce38c35008353839cd00000039cd0000007c9861a8045904181a400000181a40000000224007a11404f800927d6719186a010a9304d0b0000004d0b000000d0cc619703cd5c0e090000000e090000000022800493d764e184fe0ffe00181d000000181d000000d9bc616183ff800302800000030280000038821868d120780067a0000000387000000008a00030d5014000061a501f6000c355036200186a506eb0030d450a710061a850bd600c3505)⟩
def crest325LRRRRRLRPage1 : Entry := .page
  ⟨⟨1,0x2af8,117,0x12517,0x18292,0x1f5c,0x1a91,0x9c4c,0x4718⟩,Move.read,
  (Bits.readTree 7 0x3102000000c350000000c3500000005fb4800000c350000000c350000000003c00aae62c27940177061a800000061a8000000001e40493e17d2260ae1230030d400000030d402cec01ccc58cb44038861a800000061a804c04c2cec5f66833bac61a800000061a8044ae4385c61a804822061a800000061a8054e183bb061a8041d8c36bd80000036bd8163cc0022000dbb9404f000f425407c00124f9618e30d401ecf41383e000001383e0095c1355186a0106b10851f000000851f0000000089002ab95b640c350083170389d800000389d800000696c61a804d31c162bc0000c162bc0000000224007a11404f800927d6268186a012f65048a500000048a5000000b8d061a7446e680d4b4000000d4b4000000022800493d76c1185bf12491018f600000018f6000000db886191848d88031e400000031e4000003587186a0163820059e0000000379000000008a00030d5014000061a501f6000c355036200186a506360030d4509050061a8509b600c3505)⟩
def crest325LRRRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRRRLRPage1)
    [crest325LRRRRRLRPage0]
def crest325LRRRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem crest325LRRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] :=
  cover _ crest325LRRRRRLRList crest325LRRRRRLRTree _ (by decide +kernel)
theorem crest325LRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3390),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRRRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] 2 0x3390 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3390,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRRRLR
def crest325LRRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0x2ac1,0xfa33,0x113d0,0x1838,0x202d,0x7d0e,0x3be5⟩,Move.read,
  (Bits.readTree 11 0xbeb000000186a000000186a000000080c00365b8c350000000c350000000003c80927c2dbe2494e128262f324000002f3240abe01ae89fcf068508c299000000c29904bc10004300493e2f04172840d4061327e000001327e03f7b0ae9182c60d196109290000010929035570b2a186a01037711eda0000011eda078760c02186a0101a30d31e000000d31e04214000880036ee5013c003d09501f000493e5d1b186a010a740af75000000af7502b430dd4186a010c8e0964e000000964e0102100088002dc65ecd186a010ecf085ee00000085ee000000faf186a0111ef07a8a0000007a8a00000000880027ac5013c002ab95fce186a011b6006d160000006d160000008698c350097a202dea0000002dea0000000044800f422809e80124fad03061a804dae011a040000011a0400000346230d402755c063320000006332000000011200249eb37d8c35009e5b80de18000000de18000005f6a30d4028f4401b160000001b160000017d70c3500a7ed8036880000003688000005f5e30d402a7b6006d400000006d40000017d20c3500aaea000da80000000da8000005f3230d402ad9e001b200000001b200000186a01501100002000000000000000000790000305012f000061501e50000c35029b0001865035100030d5040700061a504bd000c355062700186a50a600030d450d2f0061a850e9300c3505)⟩
def crest325LRRRRRRPage1 : Entry := .page
  ⟨⟨1,0,27,0x121f7,0x1578a,0x1e39,0x15d8,0x981c,0x4b1c⟩,Move.read,
  (Bits.readTree 7 0x31e0000000c350000000c3500000005d6b800000c350000000c350000000003c00aae62c19ac03ff461a800000061a8000000001e40493e167e25d200000030d400000030d4009c40158145a30c6f91869400000186940c4560008500927c5ca45b5003563861a800000061a802bba02a90c25186f698c350000000c35005f378660186a00ed70117f800000117f8074910d6e30d401e1b41b44a000001b44a091580010e006ddca0274007a12a03da00927cbe1461a80377742af64000002af64089f022e4615643ada0202a800000202a8000000022000aae569b8619d43df141c90c000001c90c00000324c61a80488b81732c000001732c0000000220007a11404f000927d7f5061a8049b9011de00000011de0000002aa030d4024dc8066780000006678000000011200249eb00d0c30d08b2080d790000000d79000000651461a8061a8003a6c0002403a6c000002205186a0167600066300000003de000000008a00030d5013f00061a501f5000c355035e00186a5062d0030d4508f80061a850a5a00c3505)⟩
def crest325LRRRRRRList : ℕ → Entry :=
  Bits.lookupD (crest325LRRRRRRPage1)
    [crest325LRRRRRRPage0]
def crest325LRRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010033903)
theorem crest325LRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] :=
  cover _ crest325LRRRRRRList crest325LRRRRRRTree _ (by decide +kernel)
theorem crest325LRRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRRRR
theorem crest325LRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRRR
theorem crest325LRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRRR
theorem crest325LRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRRR
theorem crest325LR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x4362)] := by
  refine Covers.join 3 0x3289 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LRR
theorem crest325L : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x4362)] := by
  refine Covers.join 3 0x21b1 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325LR
def crest325RLLLLLLLPage0 : Entry := .page
  ⟨⟨1,0x4268,0xbda9,0x39d6,0x9053,0xfb9,1,0x50e3,0x3eac⟩,Move.read,
  (Bits.readTree 8 0x3cfa0dd762ea92000002ea92000001fe6c277d45c508000005c50800000001dc0493e16bdc5499421ca45fc68000005fc680067822b02d3d01899e30906000003090609c40001120124f8be9f186a00fc66186a000000186a009df40b70861a804868861a800000061a80331603236186a01205411a680000011a680743c0008a0043235df1861a8048bac3d3a0000003d3a017f143af7186a01254b0e2aa000000e2aa055370f1dc61a804995c342bc00000342bc128600022800e1d14050000e7ed7e13186a0127e10c043000000c04303fc90fea861a6849f542ae30000002ae300c1400022800d59d60cc0c3500966b04515800000451580176800458019f0a80fb801b772820c801e84a82c280249f2c59d186a0134bd072b900000072b9000000ba1030d40263be097180000009718000000011600493eb8b7461a804e5680a470000000a4700000031c48c35009fb5009c000000009c00000006530186a01480200e7400000006da000000008b00061a50142000c35501f900186a503670030d4509cd0061a850b3600c3505)⟩
def crest325RLLLLLLLPage1 : Entry := .page
  ⟨⟨0,0x55f0,0xbedf,0x294b,0x83fb,0xaee,0,0x56a0,0x45e8⟩,Move.read,
  (Bits.readTree 6 0x11f2900000160c400000160c40000008a00ea60122742c352000002c352000000010e0249f0bb3e23f6416c5e30bd00000030bd0141a012fa0c35007d0e0c350000000c350071590765a30d40250c427798000002779815a68121d461a8049f143b434000003b4341cdcc284e8c350096b3050f380000050f381d7d00045801b77280a1001e84a80fc00249f2dbe0186a0136f806bad0000006bad000000e45430d40274e608f0a0000008f0a000000011600493ebc6e061a805061809ba40000009ba40000039418c3500a35f8091c000000091c0000007445186a014e6600e3c00000006aa000000008b00061a50142000c35501f900186a503670030d4506410061a8506f500c3505)⟩
def crest325RLLLLLLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLLLLPage1)
    [crest325RLLLLLLLPage0]
def crest325RLLLLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest325RLLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] :=
  cover _ crest325RLLLLLLLList crest325RLLLLLLLTree _ (by decide +kernel)
def crest325RLLLLLLRPage0 : Entry := .page
  ⟨⟨0,0x4268,0xdba7,0x5cf,0x33dc,0xcce,129,0x56ba,0x3d2a⟩,Move.read,
  (Bits.readTree 8 0x2b3b60277e2b3b6000001f0400000137405b390000005b390000000021c0493e17ef81d9e82dfc861964000006196416024297c186a010fb0186a000000186a00b4ab0f07461a8045a4055ebc0000055ebc2a36c21168c35008eea886ee00000086ee03b4600045802191ac95d18691120bf0e8b2000000e8b20611b09ae230d40244441ab42000001ab420aa1213e4061a804906c31d080000031d08132540022c00e1d14050800e7ed68d38c3500929485a1d8000005a1d81f88853fe186a01270a0a65d000000a65d035e10008b0035675ad3a30d402547a1088c000001088c00018001160067c2a03f2006ddca083c007a12a0b1600927cb706461a804d5dc1ac3c000001ac3c0000035b78c35009fde024880000002488000000004580124faeac3186a0149e00288a000000288a000000d7ba30d4029b6c024c600000024c6000001b21461a8053e540229c000000229c000002112186a015581009b200000004a8000000008a00030d5014100061a501f8000c35502af00186a5041d0030d450a8a0061a850b3e00c3505)⟩
def crest325RLLLLLLRPage1 : Entry := .page
  ⟨⟨0,0x55f0,0xb633,0x1d7f,0x5f92,0xaba,0,0x50f4,0x4c20⟩,Move.read,
  (Bits.readTree 9 0x71a0000000a6f1800000a6f1800000416800000474f8aed1800000aed1800000004400927c2e8487a97859ee8c1d8800000c1d884ed80494a30d402081030d400000030d401a6c21bc78c35008e3d8b1b2000000b1b205f4687ade30d4024a4222c480000022c48107fa00114008646b109861a8049ad43c670000003c6701bd2023cc8c350093d306833800000683382d3b80045801cfdacbcf186a0126a30c3e6000000c3e6052f409bd230d4024ed0169fa00000169fa091b000116006aceb40dc61a804a4082a040000002a0401013429018c3500941f0505b000000505b01b9a0004580192d280a10019f0a8158001b772820f001e84a82c500249f2d4f2186a012f2506c9f0000006c9f000110c3b830d4026f5e0b980000000b9800000000116005572bb98861a804f900115e000000115e0000000022c00927d76ed0c3500a4438130d000000130d0000006eaf186a014d9a011cd00000011cd000000de7630d4029f8c010f600000010f6000001335061a805461400e880000000e880000037e20c3500a89b80113000000010a0000007074186a015210001b400000000cc000000008b0000c350142000186501f900030d502b000061a50367000c355041e00186a506430030d450caf0061a850d6300c3505)⟩
def crest325RLLLLLLRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLLLRPage1)
    [crest325RLLLLLLRPage0]
def crest325RLLLLLLRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest325RLLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] :=
  cover _ crest325RLLLLLLRList crest325RLLLLLLRTree _ (by decide +kernel)
theorem crest325RLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLLL
  · rw [show Tree.upper ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLLR
def crest325RLLLLLRLLLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x9927,0x8113,0xfe56,0xdbd,0,0x686b,0x3197⟩,Move.read,
  (Bits.readTree 8 0x3917810e3461a800000061a8000000209de11b7630d400000030d4000000000f20249f0bae05356c296705c9a8000005c9a80a27420902ccf817d4430d400000030d400f39a001120124f8be78186a00e9f3186a000000186a00b1fb0c3d861a80479745957000000595702c0683671186a0121631193f000001193f06f240008a0043235f2a461a80494d83c70c000003c70c1633020190c3500933d8704100000070410276c0422f186a0127970db28000000db2804ebe0008b003874501420039fb5870430d402563815a040000015a0405b1611fa461a804b9a02250c000002250c000000022c00cf854050800dbb940d9800f425413480124f965f48c3500962783944000000394400000059d9186a012d9204d5b0000004d5b000000008b00249f5b22a30d4026d7205688000000568800000166b861a804f32c052f400000052f4000002d110c35009fd5004ff80000004ff8000005b5d186a0144940075c000000039c000000008b00030d5014200061a501f9000c35502b000186a5041e0030d4509d10061a850b3900c3505)⟩
def crest325RLLLLLRLLLLList : ℕ → Entry := fun _ => crest325RLLLLLRLLLLPage0
def crest325RLLLLLRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLLLLRLLLLList crest325RLLLLLRLLLLTree _ (by decide +kernel)
def crest325RLLLLLRLLLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x71e3,0xc3df,0x158b1,0x1249,4,0x7199,0x2d92⟩,Move.read,
  (Bits.readTree 10 0x10ae80000030d400000030d400000010d6200dfc186a000000186a000000000790155cc59f3c80e918c350000000c35000000057154650587f186a000000186a0001310008300f424501280124f8597714b3b0a1d1186a000000186a0051570f0316a280b93c186560000018656067690008800927c5ddd8c35006db28c350000000c35004d038578230d40219d830d400000030d401c39019728c350091388a0c0800000a0c08461c06b6a30d40246b22699a000002699a120b20011400802ca0280008646bc900c350092e108c9a0000008c9a037e8875d230d4024eb423e660000023e66105b01da08c35009364877cd80000077cd8221500045001d5f280a0001dc12f79a30d40251141bafe000001bafe073a01ea90c350094c4865e900000065e90178380045001c3a280a0001cfdafde630d40256c8172380000017238045881031061a804b2cc2b008000002b00806b7c0022c00d59d60f98c350094558474e000000474e00000000458019f0a80fc001b77282c3001e84a83d400249f2c5fc186a0127a8082270000008227000000901430d00259880d77c000000d77c0000000116005572b41c461a804ac4014b480000014b48000000022c00927d68898c350099b701dba0000001dba00000050d0186a013777029610000002961000000008b00124f5a03030d4027ace02d440000002d4400000141dc61a805034402c0c0000002c0c0000028578c3500a130002b400000002b400000050cf186a01431b002ad00000002ad000000a1aa30d40286f2002b200000002ac00000186a0143cb0000200000000000000000079000061501300000c3501e70001865029e00030d5035500061a5040c000c355057a00186a5079f0030d4510280061a85119000c3505)⟩
def crest325RLLLLLRLLLRLList : ℕ → Entry := fun _ => crest325RLLLLLRLLLRLPage0
def crest325RLLLLLRLLLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x32c8),(0x4362,0x4798)] :=
  cover _ crest325RLLLLLRLLLRLList crest325RLLLLLRLLLRLTree _ (by decide +kernel)
def crest325RLLLLLRLLLRRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x8a75,0xa6a0,0x13659,0x1b80,0,0x6a61,0x3328⟩,Move.read,
  (Bits.readTree 8 0x8ba0008750c350000000c350000000570b809dd461a800000061a80000003f01648805aa1186a000000186a0000000008600f4245012b0124f85f2215994096a7186a000000186a004a740b7c0b8e885c658c350000000c35003caf0004480493e2d10830d401d09230d400000030d40176481f258c35008f130b7d8800000b7d885fa38452e186a011f6814f540000014f540abf60928230d40242f2283c400000283c4143f012cb461a804865848df00000048df01f6a40022c00fa3d40508010059407e4010c8d666e0c3500921387bf60000007bf6028be04eec186a01263b0ea4d000000ea4d04ade0008b003b825a2ec30d4024c8a1e03a000001e03a0a7e214d0461a8049e403503c000003503c103000022c00e1d14050800e7ed6a798c3500952e855ca80000055ca8124005a14186a012dce089440000008944001890008b0033e1501420036ee5041e003d09506f900493e5beb430d40258320e97e000000e97e0000018a3061a804ce14146580000014658000000022c00927d71bb0c35009cbe01c900000001c900000006354186a013cb1027410000002741000000008b00124f5c56630d402822e02a760000002a760000018ca061a8050f38028f800000028f80000031bb0c3500a2888028900000002840000006469186a0147a0003bd00000001df000000008b0001865014200030d501f900061a502b0000c355041e00186a5058c0030d450d670061a850ed000c3505)⟩
def crest325RLLLLLRLLLRRList : ℕ → Entry := fun _ => crest325RLLLLLRLLLRRPage0
def crest325RLLLLLRLLLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x32c8,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLLLLRLLLRRList crest325RLLLLLRLLLRRTree _ (by decide +kernel)
theorem crest325RLLLLLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] 2 0x32c8 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x32c8),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] 2 0x32c8 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x32c8,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLLRR
theorem crest325RLLLLLRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] 0 0xd48 = ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] 0 0xd48 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLLR
def crest325RLLLLLRLLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xa2a6,0x7ec6,0x10b92,0x1c60,1,0x5f3f,0x393d⟩,Move.read,
  (Bits.readTree 8 0x122b20274b186a000000186a000000093229ddc0b9a430d400000030d40000000010e0249f0b06714d8e0a5b0186a000000186a004e210c2c8b53f0646d0c350000000c350041e78004480493e2d35230d401e71e30d400000030d4017dd01f3f8c35008f3b0afbc000000afbc0566404573186a01201714b810000014b810a50a0925c30d402452826254000002625412c420011600802ca0284008646b339061a80491943ea5c000003ea5c17f3028a38c350092d387600000000760002c308536a186a01275f0da81000000da8104e1c0008b003874501420039fb5aa4830d40256b2159ca00000159ca05af41690061a804b78022b740000022b74026900022c00cf854050800dbb940d9c00f4254162c0124f96ffa8c3500985d03a080000003a080000006b4f186a01339504f2d0000004f2d000000008b00249f5d57a30d4027a0c0572a000000572a000001ae0c61a80509b40522400000052240000026e08c3500a3c48053100000005310000005c86186a014ac2008ce000000044f000000008b00030d5014200061a501f9000c35502b000186a5041e0030d450a8b0061a850bf500c3505)⟩
def crest325RLLLLLRLLRLList : ℕ → Entry := fun _ => crest325RLLLLLRLLRLPage0
def crest325RLLLLLRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRLLRLList crest325RLLLLLRLLRLTree _ (by decide +kernel)
def crest325RLLLLLRLLRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x848f,0xac99,0x1049c,0x2936,254,0x6b9f,0x2ba6⟩,Move.read,
  (Bits.readTree 7 0x1df6e048fa30d400000030d4000000131c46a241842461a800000061a80001080021c0493e17cec4cc902773061a800000061a80114a42650295fe17c7e30d400000030d400987417df160d60d65b1862b000001862b0597900089007a125013e00927c580705ec2834c9c6017000000601701686423a7186a00e76f186a000000186a007d070008a00557359d1461a804174451de00000051de01a6682a05186a010f220fdab000000fdab02cf50008a0043235b97c61a784415c367a000000367a0064043013186a0113030b60c000000b60c0007e0008a0039fb5c6d461a8046298294640000029464000000022800dbb9407d800f42540d880124f97669186a0122a7093430000009343000000f71461a80494342036c000002036c000000022800aae57dd1186a012b1406cf50000006cf5000000f76461a804bd181624000000162400000000228007a114050000927d7dc7186a013292044220000004422000000f64861a804d3f80bcdc000000bcdc000000022800493d7cd9186a0138db019d800000019d8000000f4a461a804ec08032880000003288000003dfd186a0142330086700000004a1000000008a00030d5014000061a501f6000c355036200186a5063a0030d450b340061a850d5200c3505)⟩
def crest325RLLLLLRLLRRLLList : ℕ → Entry := fun _ => crest325RLLLLLRLLRRLLPage0
def crest325RLLLLLRLLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3cda2),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRLLRRLLList crest325RLLLLLRLLRRLLTree _ (by decide +kernel)
def crest325RLLLLLRLLRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x828e,0x9dd6,0xe35b,0x287a,360,0x6bdc,0x2f75⟩,Move.read,
  (Bits.readTree 9 0xbba9053da186a000000186a0000000a320fe92076ca186a000000186a000000000880124f85dad11a220bd40186a000000186a0050d009900a8fb860180c2ab000000c2ab02bad0004480493e2f3a85f8a03931460c880000060c881df102483186a0106b11653e000001653e0a4ba0a55061a80417204c0fc000004c0fc1ae582a9a186a010b8c1235200000123520716e0008a004016501400043235b4ac61a8043284416a000000416a0123442e6c186a010c2f0f097000000f097031e60008a003b825bc1861a80436003617000000361700816c2f61186a010e700d03c000000d03c01baf0008a0039375bedc61a8043ee4323a000000323a005e743044186a01107f0c5a7000000c5a7016b40008a0037b150140003874502ac0039fb5c33861a804429c2f35c000002f35c04190314e186a0110f00b321000000b321009040008a00362a5c6cc61a8044d902d1d4000002d1d403240329b186a0111740a981000000a9810037f0008a0034a4501400035675ca7461a804523c2879c000002879c0000033ea186a01164409dc70000009dc7000000008a00325a501400033e1504180036ee5085c003d0950a7e00493e5d25861a80469a8256100000025610000003783186a011df108cfe0000008cfe000000008a002dc65e48861a8049a301ee80000001ee80000000022800aae57d3c186a01305c0687f000000687f000000f4c861a804d6b8155ec00000155ec0000000228007a114050000927d7d1c186a01393c041d800000041d8000000f38c61a804ef380b6c8000000b6c8000000022800493d7d1c186a013ff8021cb00000021cb000000f3b861a805022805c980000005c98000000022800249d7c8b186a01420400c250000000c25000000f31c61a8050b0c017cc00000017cc000003d68186a0146600042d0000000248000000008a0001865014000030d501f600061a50362000c35504ce00186a5085c0030d4513bb0061a85152400c3505)⟩
def crest325RLLLLLRLLRRLRList : ℕ → Entry := fun _ => crest325RLLLLLRLLRRLRPage0
def crest325RLLLLLRLLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3cda2,0x3e9f4),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRLLRRLRList crest325RLLLLLRLLRRLRTree _ (by decide +kernel)
theorem crest325RLLLLLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x3cda2 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xd48,0xde2),(0x3b150,0x3cda2),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x3cda2 = ![(0xd48,0xde2),(0x3cda2,0x3e9f4),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLRRLR
def crest325RLLLLLRLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x8262,0x9de9,0xe638,0x3049,3,0x67cc,0x335c⟩,Move.read,
  (Bits.readTree 9 0x31fdc128c861a800000061a800000033d841e381976c61a800000061a8000000002200493e160dc24b7815a5c308580000030858077f816711494c0cb15186a000000186a007b4a0008900927c58ec05d790368c45f940000005f9401b32028d0186a00e03f186a000000186a008e9d0008a0055735afe861a80408d461a800000061a80342b03085186a010573121ee00000121ee061650c90861a8042a7c450f800000450f81863c0022801005940500010c8d751d186a010c120f63d000000f63d037190da2061a804339440da80000040da815604367d186a010f2a0df2a000000df2a027600008a003abe50140003b825dbd861a8043924328bc00000328bc0604c380b186a010f4c0b78b000000b78b00a770008a003874501400039fb5e1c461a8044e4c290200000029020000003b40186a0116f409b680000009b68000000008a0033e1501400036ee504ce003d09506f000493e5f76c61a8046c182290c000002290c000003d63186a012fcf07d6f0000007d6f000000008a002ab958a0c30d40253f20cb5a000000cb5a00000113f861a804bd2c14c600000014c60000000022c007a114050800927d62748c3500999081ff98000001ff9800000449b186a0136ce02cb70000002cb7000000008b00124f5893030d4027976043a600000043a6000001125061a804f53c05b440000005b44000000022c00249d621a0c35009fc6805fb00000005fb0000004550186a014733007d80000000442000000008b00030d5014200061a502b0000c355041e00186a506f80030d450f800061a8510ea00c3505)⟩
def crest325RLLLLLRLLRRRList : ℕ → Entry := fun _ => crest325RLLLLLRLLRRRPage0
def crest325RLLLLLRLLRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRLLRRRList crest325RLLLLLRLLRRRTree _ (by decide +kernel)
theorem crest325RLLLLLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLRRR
theorem crest325RLLLLLRLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLRR
theorem crest325RLLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLLR
def crest325RLLLLLRLRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x7f01,0xaa69,0x14c2c,0x1c09,0,0x6dc7,0x3b30⟩,Move.read,
  (Bits.readTree 8 0x4c9000000061a800000061a80000002aab60918c30d400000030d4002010000f20249f0bdd62a5281399430d400000030d400a8c016ac167ae0be9c186a000000186a00a4240008900927c59d6861a803829461a800000061a8033b443ddc186a011f0816b1d0000016b1d0f56809aae30d4024f0627f7e0000027f7e1d2d21472061a8049ae445a740000045a742d2bc2a1a0c350093f306e5b0000006e5b02a3e80045801c3a280a1001cfdad6d2186a01287f0ed23000000ed2307e1b0b1f030d40256ce178ce00000178ce0803600116006aceb6d3061a804b824280e400000280e40b4180022c00cf85407e400dbb94107800f425413500124f970100c3500953c839108000003910800000682d186a012d6e04f870000004f87000000008b00249f5cf2630d4026b24057d400000057d4000001a14c61a804e878052e400000052e40000034610c35009e5c80501000000050100000069ea186a0141c00070b0000000391000000008b00030d5014200061a501f9000c35502b000186a5041e0030d4509d40061a850b3d00c3505)⟩
def crest325RLLLLLRLRLLList : ℕ → Entry := fun _ => crest325RLLLLLRLRLLPage0
def crest325RLLLLLRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLLLLRLRLLList crest325RLLLLLRLRLLTree _ (by decide +kernel)
def crest325RLLLLLRLRLRLPage0 : Entry := .page
  ⟨⟨1,0x7d00,0xd7a,0x11ba4,0x1b2d7,0x14af,1,0x868a,0x3933⟩,Move.read,
  (Bits.readTree 10 0x3e3d000000c350000000c3500000006035000000c350000000c35000000069ea800000c350000000c350000000003c009eb12808e00aae62c36cc21c7461a800000061a8000000001e40493e16756416eae30d400000030d4009c40148549b42a38861a800000061a80293500020c0249f1778175cd0bfd5177b300000177b308ef90f2e30d401d5062c75e000002c75e1341816a230d4023f4820cb00000020cb00b73c184030d40253181b0fc000001b0fc052be001100073f6b9fc30d4025ac4182f800000182f8028d21a8430d40256d216ed00000016ed001ef000110006acebaea30d4024ee6159ce00000159ce013b01b3230d4024332144b800000144b8007bc001100064b4a02780067c2a0548006ddca0818007a12a097e00927cbbde30d4023eec1345a000001345a000001d5830d4024a2612ba20000012ba20000000110005e9abee030d4025466122dc00000122dc00000103c186a012ed908d050000008d050000000089002c3f5013d002dc6582b8c350093678421b800000421b80000047f061a804b15c1ec88000001ec880000000224009eb1404f800aae5678c30d4025f500e3ca000000e3ca0000015e0186a0132bb068d700000068d700000000890021915bad8c350095ca02c9d8000002c9d8000000044800f42280f980124faf8c061a804d2a411dcc0000011dcc0000026c7186a0127aa0304d000000304d000000008a00124f5c36c61a804845c0614400000061440000030ed186a0137d100c340000000c34000000c3d461a8050ba80187000000018700000030fc186a0148620030e000000030e000000c3d861a8052c68006180000000618000003103186a015047000bc000000006d000000008a000061501400000c3501f6000186502ac00030d5036200061a50418000c355058300186a50bdd0030d45117a0061a8512ce00c3505)⟩
def crest325RLLLLLRLRLRLList : ℕ → Entry := fun _ => crest325RLLLLLRLRLRLPage0
def crest325RLLLLLRLRLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4362,0x4798)] :=
  cover _ crest325RLLLLLRLRLRLList crest325RLLLLLRLRLRLTree _ (by decide +kernel)
def crest325RLLLLLRLRLRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x4d1b,0xe00d,0x163c8,0x1eb5,0x6db,0x777d,0x3892⟩,Move.read,
  (Bits.readTree 10 0x735f000000c350000000c3500000004d9900e09c61a800000061a8000000001e40493e167b04f40c2b6e06124c000006124c15eac36a85850821a78609a800000609a8129e826842da401624c3073a000003073a0d5d80011200f424a027a0124f8b9db17a4e0bfc718057000001805707fc10f260c11a86b180c350000000c35005b3f00044802ab9aca1e30d40219402cf96000002cf9618d1c17180c35008f33893f700000093f705544861ce30d4023b64205ee00000205ee10024194d8c35008ee987ea80000007ea803ccc066c230d4023dec1e3aa000001e3aa0d26600114006f62a02800070e8a03ec0073f6ba1a0c35008e7b875a000000075a00300c8695030d402428c1d4c4000001d4c40bf8800114006d18ba458c35009012063510000006351014f280045001b152ea4630d402406e17bca0000017bca048281ae08c3500911585a888000005a8880efd80045001a52280a0001ab3aec3430d4024530147cc00000147cc022be1bdc8c3500924104d630000004d630062f0004500192d280a00019f0a8267001b77283d3001e84a842e00249f2f26230d40244dc114420000011442000001e940c35009107840c680000040c680000000450016e32fa8830d40246f00e96e000000e96e0000000114005572b2a0061a80474c4150bc00000150bc000000022c00927d657a0c3500954201ecd8000001ecd8000004aa2186a01312502b250000002b25000000008b00124f595da30d402712403f900000003f900000012b5461a804e954056680000005668000000022c00249d65230c35009ee9805c080000005c08000004a6f186a013ff6005af00000005af000000950e30d40281f2005a600000005a6000001e83186a014495002b6000000017800000000890000c350140000186501f700030d502ae00061a5041c000c355058a00186a508630030d4512550061a85147200c3505)⟩
def crest325RLLLLLRLRLRRList : ℕ → Entry := fun _ => crest325RLLLLLRLRLRRPage0
def crest325RLLLLLRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLLLLRLRLRRList crest325RLLLLLRLRLRRTree _ (by decide +kernel)
theorem crest325RLLLLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] 2 0x32c8 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] 2 0x32c8 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRLRR
theorem crest325RLLLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] 0 0xd48 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] 0 0xd48 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRLR
def crest325RLLLLLRLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xa6c4,0x5d8d,0xbe3f,0x15aa,0,0x5dab,0x3f4f⟩,Move.read,
  (Bits.readTree 9 0xb16c0faba30afe0000030afe0000010b09ac0822548b8d1800000b8d180fa00004300927c2deb893fc84e9c0bd51800000bd5181dc0053c458304300bc61a800000061a801d0d4002240249f163e1186a00eaaa186a000000186a00c0c50d68061a8047f885e49c000005e49c4195021b68c3500924389983800000998385d7b84722186a01236f11b070000011b070abfe0920a30d402460e213fc00000213fc14110001160070e8a02840073f6b2af461a8048f9837820000003782019dc4266e8c3500930e0680f800000680f82fdb80045801ab3acf33186a0126860c730000000c730059b50a0a030d4024ec617cf80000017cf80a78c0011600663ab45e861a804a0e42dbe8000002dbe813b5829508c350094660573080000057308244b800458018cba80a100192d281580019f0a820f001b7728321801e84a837c80249f2d3ab186a012a5b0a001000000a00103e7d0ac8630d40258d6120c400000120c40645200116005e9ab637061a804bb9c1cff4000001cff404ad40022c00b7196e510c350096fe032e300000032e3002558004580155cae663186a012e90048220000004822000000008b00249f5cec830d40266a20639c000000639c0000019c9861a804dc8008a580000008a58000000022c00493d735d0c35009dff809310000000931000000675a186a013e0e008b300000008b3000000cf9630d4027e060091600000008b4000001eee186a0142210041300000001f500000000890001865014000030d501f700061a502ae000c355041c00186a507af0030d450f8a0061a8510f300c3505)⟩
def crest325RLLLLLRLRRLPage1 : Entry := .page
  ⟨⟨1,0x4650,0x9a39,0x6875,0xcb97,0x18a4,0,0x5f65,0x411e⟩,Move.read,
  (Bits.readTree 9 0xd49c100bc30b9e0000030b9e000001231707413162e100000162e100000000790124f85c261296609336179830000017983049830ae08af63862048c350000000c350039270004480493e2c96030d401d88630d400000030d4016a661b048c350091178a03e000000a03e05b6b04311186a0120301191600000119160a40c08e0030d40240fe20b000000020b001286a124c461a804867c3d5b0000003d5b01fbe40022c00e1d14050800e7ed656f8c350091a086a460000006a4602ddd84cda186a01250a0c398000000c398050a20008b00356759dec30d4024cc216738000001673808b7e144f061a804a0cc2943c000002943c0eea40022c00c9694050800cf8540ac000dbb94135400f4254162c0124f969d48c350094d104b788000004b78818a505624186a012a5c0892b000000892b0260e0008b002f4d5b1b630d4025c000db52000000db5200b0000116005b8cb652461a804bb0c186600000018660000000022c00aae572680c350097440246d800000246d800000004580124fae5c8186a0133b70328f000000328f000000cb0c30d4026f960465a000000465a000000011600249eb945461a804f35804ae80000004ae80000032d48c35009f880047480000004748000006607186a014012004780000000462000000cc5230d402811a004ee0000000490000001e83186a01425a002d3000000015c00000000890000c350140000186501f700030d502ae00061a50365000c35504d300186a508660030d450ed30061a85103c00c3505)⟩
def crest325RLLLLLRLRRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLLRLRRLPage1)
    [crest325RLLLLLRLRRLPage0]
def crest325RLLLLLRLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010032c83)
theorem crest325RLLLLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRLRRLList crest325RLLLLLRLRRLTree _ (by decide +kernel)
def crest325RLLLLLRLRRRLLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x6b7f,0xc2c2,0x14d53,0x2168,14,0x6e8e,0x3768⟩,Move.read,
  (Bits.readTree 11 0x415440219461a800000061a800000028e4e03ece30d400000030d40000001f6149d0058be186a000000186a001d8f0008500f4245012a0124f85d9f1457409811186a000000186a007532095a8b46084bd20c2c8800000c2c8828368649c5b15c2fb1861a800000061a80242a00022401e849404f80249f160e91832e0d330186a000000186a00b5ff0c02c61a804184461a800000061a803b9e835ea186a0113d4164b200000164b20d4870e29c61a80469ac4f594000004f5942e7940022801005940500010c8d7c56186a011c47131a800000131a80ace90f83c61a8047b344520000000452002187c0022800ee097ff3186a0120080edc4000000edc4045320810a30d40241361c00a000001c00a0780a0011600726eb059c61a804867836ea80000036ea80ea2821298c3500911386bc78000006bc781c14042b6186a0121970d32c000000d32c035660008b00374f501420037b1501f9003874503660039fb5874c30d40246621bd3c000001bd3c080d010e3c61a8048b403308800000330880c5f80022c00da3162030c3500921d064c480000064c4817f38443a186a01231f0c70a000000c70a02e130008b0035f9588a430d40248561840600000184060558600116006b90a03f2006c54b128461a80493a02eaec000002eaec0992822b48c3500924a857d580000057d580f0300045801a52280a1001ab3ac639186a0127270a5fc000000a5fc018fa0908430d4025000135a400000135a4022d4001160064b4a02840067c2a0c86006ddca1682007a12a1ac600927cb281c61a8049f1420bb40000020bb40000027190c35009493038170000003817000000004580155cad52b186a0129410532f000000532f000000008b00249f5aba030d40263b407762000000776200000156a861a804d5740a478000000a478000000022c00493d6af30c35009caf00f300000000f3000000055c6186a013af8014b400000014b4000000008b0009275aae630d4027aca01598000000159800000156b861a804fa640152c000000152c000002ae78c35009f938014f000000014f0000005598186a013f740015a0000000153000000ab5e30d4027f3200172000000015e000001869713f00000020000000001000000007900003050130000061501e70000c35029e0001865035500030d5040c00061a5057a000c35506e800186a5090d0030d4517520061a85197000c3505)⟩
def crest325RLLLLLRLRRRLLList : ℕ → Entry := fun _ => crest325RLLLLLRLRRRLLPage0
def crest325RLLLLLRLRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRLRRRLLList crest325RLLLLLRLRRRLLTree _ (by decide +kernel)
def crest325RLLLLLRLRRRLRLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x7e45,0xb684,0x12ad3,0x1c71,0x1610,0x6f5e,0x3a1b⟩,Move.read,
  (Bits.readTree 9 0x2027600e6c30d400000030d40000001424a01cc5186a000000186a0000000a9968293e0c350000000c350004178003c807a122808f00927c2e008a46784a840c350000000c350027100475058af4304a861a800000061a8019744002240249f17b3e304f41b6b02cbba000002cbba1187615768c350086028c350000000c350081a086d3c30d402368a25a0e0000025a0e134b01ce60c35008fb78806c800000806c8323c80045001cfdafb7e30d40244e8221fc00000221fc11f281fd10c350090cc07bd70000007bd7033c2840d0186a0121880fb4a000000fb4a071120008b0034a4501410035675808030d40248421937c000001937c08338107d461a804946c2e2e4000002e2e40d6d00022c00c9694050800cf8540d9400dbb94134400f4254161c0124f961e28c350093728543c800000543c814ef045db186a0128fc09d1a0000009d1a022b20008b002f4d58f4c30d40253440fd1a000000fd1a0000000116005b8cb331461a804a0c41c94c000001c94c000000022c00aae56c4c0c3500938d82a7d8000002a7d800000004580124fad96c186a012eaf03c5a0000003c5a000000b24a30d402664c053e000000053e0000000011600249eb624861a804e2a0059dc00000059dc000002c988c35009d758055c000000055c0000005a6b186a0140e0008f90000000479000000008b00030d5014200061a501f9000c355036700186a506fa0030d450d620061a850ecb00c3505)⟩
def crest325RLLLLLRLRRRLRLPage1 : Entry := .page
  ⟨⟨1,0x38a4,0x56f8,0xd94d,0x153a0,0x201c,0xc47,0x72b1,0x3b3b⟩,Move.read,
  (Bits.readTree 8 0xe98200000186a000000186a000000094b180a420c350000000c35000000051c24108c861a800000061a8006d20001e403d091404780493e16ce84f21c2c39461a800000061a801388039b859e982d630606540000060654118cc002200249f175083034e1aede2926800000292680c52a13000c350082e38c350000000c35007f2d860b030d4023fe027872000002787216fb819628c35008fcc876968000007696827c280045001cfdaec4830d40244c22053800000205381138a1be08c3500931907132000000713202a2f80045001ab3aefac30d4024ad2151d800000151d804148001140067c2a03ec006ddca06c4007a12a083000927cbd710c350093f88422f800000422f8000004035186a012a5d077260000007726000000008b002ab959d4230d40248f20a7fe000000a7fe000000011600493eb419461a804bea80f120000000f12000000280d8c35009b138150100000015010000000045800927acf8a186a013db30168d000000168d0000009ffa30d40282b8015d600000015d60000014840c3500a2d080260000000026000000050ee186a01472c003eb000000020a000000008b0001865014100030d501f800061a502af000c355041d00186a506410030d450b3a0061a850ca200c3505)⟩
def crest325RLLLLLRLRRRLRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLLRLRRRLRLPage1)
    [crest325RLLLLLRLRRRLRLPage0]
def crest325RLLLLLRLRRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d951)
theorem crest325RLLLLLRLRRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x49b3)] :=
  cover _ crest325RLLLLLRLRRRLRLList crest325RLLLLLRLRRRLRLTree _ (by decide +kernel)
def crest325RLLLLLRLRRRLRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x81b6,0xa5b4,0x11b80,0x264d,0x80a,0x6776,0x3fa7⟩,Move.read,
  (Bits.readTree 8 0x46aec0000061a800000061a80000002770c09b1830d400000030d400533c000f20249f0b0b2147570898d186a000000186a005dde0bb00b258859b18c350000000c3500453b0004480493e2cb9630ac41b15030d400000030d4016c961a6e0c350087220c350000000c3500920184272186a01199212b610000012b610b33908c5630d4023f741de4c000001de4c0b678001160073f6b2a2c61a804884c3a66c000003a66c171a826530c3500924f8711d800000711d82e5e00045801ab3acd71186a0126040af5f000000af5f032950008b0033e1501f90036ee50367003d095041d00493e5a31030d40253e00ff82000000ff82000001559461a804b84c1c940000001c940000000022c00aae570ba8c3500958e028960000002896000000004580124fae25a186a013170039070000003907000000c45230d40269d804ec00000004ec0000000011600249eb867861a804e72c0546c000000546c0000031178c35009ded8050b000000050b000000634a186a0141390083a000000041f000000008b00030d5014200061a501f9000c355036700186a5058c0030d450a8b0061a850bf500c3505)⟩
def crest325RLLLLLRLRRRLRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0x5b0f,0xd041,0x158bf,0x2618,0,0x6892,0x40de⟩,Move.read,
  (Bits.readTree 8 0x7d6e001e78c350000000c3500000004ee340676861a800000061a80000003614a1804c541869000000186900293d0008200f424501270124f85db714397095b8186a000000186a00826b0a058a976061f28c350000000c350066b10004480493e2c0b630530195b42f192000002f19215e3217af0c3500834a8c350000000c35008b06077d430d40245ee2a0fe000002a0fe1f2821fc60c350091e70928b000000928b0601704132186a0124a910b630000010b630a5150008b003874501410039fb5865c30d4024d1e1d9ca000001d9ca0e94e1122861a8049cb43142c000003142c10ee40022c00d59d63430c350094bc85cfd8000005cfd81e9d84867186a0129a10a922000000a92202fdd0008b00325a501420033e1502b00036ee504d3003d095058900493e593fe30d402464a1216000000121600393a13aa061a8047a0c1da50000001da50000000022c00b71968a68c35008f85835508000003550800000004580155cadbeb186a011ce304d4c0000004d4c000000008b00249f5b96a30d4024ac406d740000006d7400000171ec61a804a978097c400000097c4000000022c00493d6dff8c3500986300a210000000a210000004c88186a01353b009a800000009a8000000b98e30d4026a4e009be000000099e000001ec2186a013a270039b00000001df00000000890001865014000030d501f700061a502ae000c355041c00186a506f80030d450d630061a850ecc00c3505)⟩
def crest325RLLLLLRLRRRLRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLLRLRRRLRRPage1)
    [crest325RLLLLLRLRRRLRRPage0]
def crest325RLLLLLRLRRRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d951)
theorem crest325RLLLLLRLRRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x3200,0x32c8),(0x49b3,0x4bce)] :=
  cover _ crest325RLLLLLRLRRRLRRList crest325RLLLLLRLRRRLRRTree _ (by decide +kernel)
theorem crest325RLLLLLRLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x40646,0x42298),(0x3200,0x32c8),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRRLRR
theorem crest325RLLLLLRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRRLR
def crest325RLLLLLRLRRRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x868c,0xa64f,0x1379e,0x286b,0,0x6327,0x3d8e⟩,Move.read,
  (Bits.readTree 9 0x456080363c61a800000061a80000002a8c20498830d400000030d400000016aa7032f1186a000000186a00000000079010c8e5b58e825b58c350000000c350007c484c216def05c72186a000000186a0027150008700dbba5012c00f424502760124f859c50ae9c844380c350000000c3500368e873c05aa882f27461a800000061a80296a4002240249f1700c186a00e541186a000000186a00d00f08da030d4023c643046400000304641e4d813b8861a80474945209000000520902b54429508c34f88e770a6d5800000a6d586d3f8004580200b280a1002191ad79a186a01211511c190000011c19090590b46030d40241d82409a000002409a1395c16e4461a8048a84470040000047004264280022c00eaf94050800ee096e6c0c34f0913d87f3c8000007f3c8331405e0e186a01234e0f8c4000000f8c40650f0008b0039375bca430d4024a9e19530000001953006d74001160070e8a03f20073f6b823461a804a3482c5a8000002c5a80997833098c3500952484cea8000004cea80a97000458019f0a80a1001b77282c6001e84a83d880249f2ebf2186a012d19075b100000075b1000000dad230d40268140a2fc000000a2fc000000011600493ebb91c61a804e4e80e528000000e5280000037150c35009dde013a780000013a78000000045800927aeea5186a013dd501c5a0000001c5a000000dcd630d4027e8c026fe00000026fe000000011600124ebb86861a80505580289c000000289c0000037308c3500a1200027a000000027a0000006f04186a0144a2003b700000001e8000000008b0001865014200030d501f900061a50367000c35504d500186a506430030d450ed60061a85104000c3505)⟩
def crest325RLLLLLRLRRRRLList : ℕ → Entry := fun _ => crest325RLLLLLRLRRRRLPage0
def crest325RLLLLLRLRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRLRRRRLList crest325RLLLLLRLRRRRLTree _ (by decide +kernel)
def crest325RLLLLLRLRRRRRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x62a2,0xc68c,0x15490,0x29fa,577,0x67b2,0x43fd⟩,Move.read,
  (Bits.readTree 10 0x2051000e5e30d400000030d4000000143a301df9186a000000186a0000000a7490263b8c350000000c350018df0003c807a122808f00927c2c0245250422d5c61a800000061a80228402d702c4fa164ca30c880000030c880aea61cb7170840b2bd186a000000186a0098f400089007a125013e00927c596146097c350c461a800000061a803083c35cf186a00fc51186a000000186a010a680f07461a8046de45d5ac000005d5ac479fc00228010c8d61bd0c350090818965c000000965c062260478e186a01216c112b500000112b50a625093c230d402473c20b360000020b3611fa8129fc61a8048cb441f040000041f04256680022c00e04965840c3500916d07b7e0000007b7e03b4e84b99186a0124710e5f0000000e5f0054090008b00374f501420037b1502b0003874503670039fb597f630d40247f01ac20000001ac20079de1322861a80492b43529c000003529c0f3140022c00da3166730c350092d7066bd00000066bd01c0400045801b152cdcd186a01263e0c37a000000c37a0305b09d6a30d4024eba1732200000173220513800116006948a0284006aceb3dc461a804a2a42a624000002a624070d828cc8c350094d104cf28000004cf2807c70004580192d280a10019f0a826a801b772848f801e84a854580249f2d38e186a012633083300000008330000000beee30d40242a20dffe000000dffe0000000116005572b883061a8048dfc145f400000145f4000000022c00927d71588c350095d481d450000001d45000000627d186a012f550288a000000288a000000008b00124f5c3f030d40268fa02b7a0000002b7a000001894461a804dd5c02a6c0000002a6c0000031420c35009c560029c000000029c000000630d186a013bc20036c00000001d2000000008b0001865014200030d501f900061a502b0000c355041e00186a506430030d4511b00061a8513cf00c3505)⟩
def crest325RLLLLLRLRRRRRList : ℕ → Entry := fun _ => crest325RLLLLLRLRRRRRPage0
def crest325RLLLLLRLRRRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x40646,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRLRRRRRList crest325RLLLLLRLRRRRRTree _ (by decide +kernel)
theorem crest325RLLLLLRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x3e9f4,0x40646),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] 1 0x40646 = ![(0xd48,0xde2),(0x40646,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRRRR
theorem crest325RLLLLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRRR
theorem crest325RLLLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRRR
theorem crest325RLLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLRR
theorem crest325RLLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRLR
def crest325RLLLLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x4268,0x8205,0xa721,0x14401,0x2518,267,0x5eb8,0x3b16⟩,Move.read,
  (Bits.readTree 7 0x45518043dc61a800000061a80000002a31c09ecc30d400000030d4000000000f20249f0b1111556f098bb186a000000186a004e290c7a8b46b863100c350000000c350048708004480493e2d2aa30d401d85230d400000030d40190e01e7e8c35008a7b8b5c1800000b5c18674e84461186a011c5011c970000011c97062590900230d4023f48214a000000214a00b1cc0011600802ca0284008646b2a5c61a80490d82e110000002e11005e6029ad8c350094fd84cd68000004cd68000000045801b77280a1001e84a81b300249f2dadc186a01337606f170000006f17000000b29e30d4027ed80a832000000a826000000011600493eb90a461a80518500c1d8000000c1d80000032548c3500a56100bbf0000000bbf00000065f1186a01577800dfb000000078f000000008b00061a50142000c35501f900186a503670030d4507af0061a85091900c3505)⟩
def crest325RLLLLLRRLLPage1 : Entry := .page
  ⟨⟨1,0x1f40,0x5f00,0xd00f,0x150d2,0x28e7,0,0x699f,0x360d⟩,Move.read,
  (Bits.readTree 8 0x1e3b400d5a30d400000030d40000001330d01c61186a000000186a0000000bd44fd0c1811061a800000061a80013300021803d091404ac0493e17b345070027ac461a800000061a801419427702c154144fe30bee0000030bee0854019d416cdd0b962185be00000185be0727600089007a125013e00927c586a4606203303c61a800000061a801bcb8264a186a00e28b186a000000186a00a6a90008a0055735b0d461a8042790584a000000584a02ec083177186a010f421050b000001050b0407d0d11c61a804446441aa80000041aa8123ec3538186a0112310dd51000000dd5101c000008a003e8f50140004016501f60043235d7f061a8045d88322a800000322a8041e03898186a011a370b0eb000000b0eb000000008a0039fb5ec7461a8048a0c287e000000287e0000000022800dbb9407d800f425413380124f961070c350092828414f000000414f0000004bfd186a012839059e600000059e6000000008b00249f5965c30d4026a4a0655400000065540000012d4861a804f9b4065e400000065e40000025b58c3500a16b0066000000006600000004c2b186a014bd5006af00000003d2000000008b00030d5014200061a501f9000c35502b000186a5041e0030d450a840061a850ca200c3505)⟩
def crest325RLLLLLRRLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLLRRLLPage1)
    [crest325RLLLLLRRLLPage0]
def crest325RLLLLLRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325RLLLLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4798)] :=
  cover _ crest325RLLLLLRRLLList crest325RLLLLLRRLLTree _ (by decide +kernel)
def crest325RLLLLLRRLRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xa376,0x7dfa,0xe17c,0x374f,1,0x5c6d,0x3ab0⟩,Move.read,
  (Bits.readTree 8 0x378f4116d861a800000061a800000025684a6a81945861a800000061a8000000002200493e173f22855a13ab830d400000030d4008040104f8b17e853f88c350000000c35002dbd854d22e80c1846630d400000030d400f5b40011400f424a02800124f8bae78c350067928c164000000c164048c2877da30d401e11630d400000030d401b0420011400aae6b174c61a804387c5abe8000005abe832cd026b50c350089b8093720000009372034c585184186a01120312577000001257707a480a74230d40229402118c000002118c0951000116007d1ea028400802ca03f2008646b55ec61a8045ad442f6c0000042f6c17fec2ba30c34f08b0506af10000006af100f2800045801dc12d86c186a0119b20b4f4000000b4f400a610008b0039fb5b8aa30d4023d781370200000137020000000116006ddca0560007a12a0b1800927cb93e061a804a74c1f340000001f34000000326e0c350098ff02bb78000002bb7800000004580124fae581186a0137da03eac0000003eac000000cabc30d4027326056500000005650000000011600249eb92d461a804f34805df80000005df800000327d8c35009fa9005c500000005c500000065f4186a0144710070100000003ca000000008b00030d5014200061a501f9000c355036700186a504d50030d450bf90061a850e1a00c3505)⟩
def crest325RLLLLLRRLRList : ℕ → Entry := fun _ => crest325RLLLLLRRLRPage0
def crest325RLLLLLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRRLRList crest325RLLLLLRRLRTree _ (by decide +kernel)
theorem crest325RLLLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRRLR
def crest325RLLLLLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4268,0x56cb,0xc9f0,0x15b4c,0x27d0,0x723,0x64eb,0x461b⟩,Move.read,
  (Bits.readTree 9 0x3ed240000061a800000061a800000026c9c093e030d400000030d4001204000f20249f0bbb42734c186ba30d400000030d4009c4012da165c20c8591866c000001866c053e10008900927c5ee60c1b1869328b492000000b49204b0a055fe30d40213e030d400000030d401eb0417b68c35008d7f88b650000008b650438d00045002191aea6c30d402398a2030e000002030e0f9781c600c35008e7187fac8000007fac83ee60732e30d4023cba1f614000001f6140f6ca0011400726ebcff8c35008fe2061dc00000061dc010ef00045001c3a280fb001cfdaf75230d402467817b040000017b0403f8e1e8b8c3500921b854f180000054f1806e800045001ab3afd3830d4024a5c130b800000130b800000001140067c2a03ec006ddca099c007a12a0c7400927cb096061a804abb822a880000022a880000022b08c318898bb83b7d8000003b63000000004580155cad80a186a01265f055c500000055c5000000008b00249f5b13830d40267e805fdc0000005fdc000001638061a804f92805f6c0000005f6c000002c810c3500a172805f300000005f300000059c3186a014b4a0064e0000000387000000008b00030d5014200061a501f9000c35502b000186a504d50030d450bf00061a850d5900c3505)⟩
def crest325RLLLLLRRRLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x4781,0xdf24,0x174ef,0x2661,0,0x6bc7,0x439d⟩,Move.read,
  (Bits.readTree 9 0x76148003d0c350000000c3500000004afa805ad061a800000061a80000002051d3c139e861a800000061a80066c80020003d091404940493e172ec519002631c617f000000617f0183e026042bbb01751e30af40000030af409f2617d916d610bb4a186a000000186a0086ce00089007a125013e00927c5f5e8c1608645c8c2c4800000c2c485b6a05e3a30d402115030d400000030d401d9101a400c35008f390a201000000a2010656600045002191af53030d4023d9c2284c000002284c13ce01e3b8c3500914287b508000007b508397900045001dc12fc5030d40247ac1a172000001a1720706e1fdb8c35009297860d580000060d58175b80045001c3a280a0001cfdac19b186a0127c90b991000000b99102b3d0870e30d402558215a640000015a64043ba00116006aceb136861a804920425e080000025e0803eac0022c00cf85407e400dbb94134400f425418f40124f964618c35009001040d980000040d98000005327186a011c69070720000007072000000008b002ab95b47a30d40235360a178000000a178000000011600493eb6a8461a8049c440edb8000000edb8000002d678c350095f4013e780000013e78000000045800927ad9e9186a01336c016230000001623000000b43830d402706e015ee00000015ee00000168d861a804ea08015cc00000015cc000002d220c35009dd08015b800000015b8000005ae9186a013dbe0018300000000d3000000008b0000c350142000186501f900030d502b000061a50367000c35504d500186a506fa0030d450e180061a85103600c3505)⟩
def crest325RLLLLLRRRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLLRRRLPage1)
    [crest325RLLLLLRRRLPage0]
def crest325RLLLLLRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325RLLLLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4798)] :=
  cover _ crest325RLLLLLRRRLList crest325RLLLLLRRRLTree _ (by decide +kernel)
def crest325RLLLLLRRRRPage0 : Entry := .page
  ⟨⟨1,0x4268,0x71ca,0xa417,0x12c2b,0x2c79,142,0x5aaa,0x48de⟩,Move.read,
  (Bits.readTree 7 0x423d80000061a800000061a800000024dd80c98a30d400000030d4006a40000f20249f0bc8a29312121ec30014000002ff5408ca0198e15d480c288186a000000186a0097440008900927c5a1306174436a5461a800000061a802f52c38d8186a010e55186a000000186a01095c0fa5061a80466b4474a800000474a8285e800228010c8d62f00c35008d4a080088000008008844dc049f7186a0121460d261000000d26103f2f0008b0039fb59b2630d40245bc1529c000001529c0343e1484461a8048fa025b380000025b38032740022c00cf854050800dbb940ac000f425410700124f96b360c350094e003b7e0000003b7e00000066a9186a0127de04ffb0000004ffb000000008b00249f5cc1c30d40263ac0586200000058620000019a1861a804e4d80561800000056180000020ce8c30c0a064805af80000005af80000067b7186a0142910064c000000035c000000008b00030d5014200061a501f9000c35502b000186a5041e0030d45091c0061a850a8500c3505)⟩
def crest325RLLLLLRRRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0x6750,0xbca9,0x14c0a,0x32eb,199,0x61a6,0x4914⟩,Move.read,
  (Bits.readTree 9 0x107d000a7a186a000000186a00000009eb980d4a0c34e000000c34e00000055c1c0a1f861a800000061a8000000001e40432396a2600b26c30d400000030d4004526000f201e848a03860249f0b49014f2208ec5186a000000186a006d2f0e9f8af66868d78c350000000c3500490d8004480493e2dae630a261ae1a30d400000030d4018f261023c61a8043b6861a800000061a804197423998c35008f190a1c9800000a1c986b2300045802191acf52186a011e22118ea00000118ea0b1460a8aa30d402420420cd00000020cd01274c159f861a8048ae03136c000003136c097c80022c00e1d14050800e7ed6c5c8c350091b785afc0000005afc00cfe05b2e186a0125b90ad13000000ad13015630008b0035675baa630d4024ff21329a000001329a014a2001160067c2a03f2006ddca083c007a12a0b1800927cb895c61a804a6741e140000001e1400000036198c350095a3028fc80000028fc800000004580124faecd8186a0132fa03aec0000003aec000000d98e30d4026cda050ae00000050ae000000011600249ebb04861a804f0780582400000058240000036280c35009fd88056f800000056f8000006c6f186a01416c005640000000564000000d90030d402848c0055e000000055e000001e83186a01454a002cc000000018600000000890000c350140000186501f700030d502ae00061a50365000c35504d300186a506410030d450caf0061a850e1900c3505)⟩
def crest325RLLLLLRRRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLLRRRRPage1)
    [crest325RLLLLLRRRRPage0]
def crest325RLLLLLRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325RLLLLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4798,0x4bce)] :=
  cover _ crest325RLLLLLRRRRList crest325RLLLLLRRRRTree _ (by decide +kernel)
theorem crest325RLLLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRRRR
theorem crest325RLLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRRR
theorem crest325RLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLRR
theorem crest325RLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLLR
def crest325RLLLLRLPage0 : Entry := .page
  ⟨⟨1,0x4268,0xd183,0x16e1,0x533d,0x1f91,68,0x475d,0x4bf0⟩,Move.read,
  (Bits.readTree 8 0x7b885c688000005c6880000033b0000001bdd8613c400000613c400000002200493e1673230d400d24c30d400000030d4009c401ba7186a00bd22186a000000186a0062e70008900927c5b09461a80412d861a800000061a802c5203dfe186a011dee172a900000172a90cb410882630d40235a82351600000235161206200116008646b2e9061a80469843f300000003f300200fc27eb8c35008dcb0739a800000739a836ee851e1186a011cbc0d665000000d665063520008b003874501420039fb5a7f030d4023cf218abe0000018abe0b00c158f861a8047e742d720000002d720135940022c00d59d6c498c350091118538380000053838218d05b09186a0124ca098a800000098a80388d0008b00325a501420033e1502b00036ee504d5003d095064200493e5bb6430d4024c060eb7e000000eb7e0172e16f2861a804c73818cf00000018cf0000000022c00aae57cbd8c35009b65024090000002409000000004580124faf930186a0140ef026cb00000026cb000000f3d030d4028e86024a600000024a6000001e96061a8052870023480000002348000003d638c3500a5cb8029080000002548000007bf1186a014d53003250000000172000000008b0001865014200030d501f900061a502b0000c355036700186a5058c0030d450cb00061a850e1a00c3505)⟩
def crest325RLLLLRLList : ℕ → Entry := fun _ => crest325RLLLLRLPage0
def crest325RLLLLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] :=
  cover _ crest325RLLLLRLList crest325RLLLLRLTree _ (by decide +kernel)
def crest325RLLLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xc69a,0x3353,0x2e73,0x30a2,0,0x5bfd,0x32c1⟩,Move.read,
  (Bits.readTree 7 0x2dd9c0a1ec2dd9c000001e78000000eb74302d200000302d200000001100249f0be7c1cf82107362d1f0000002d1f00120218d9100ad0c8961858e000001858e05cf60008900927c595dc61a803790c5382c000005382c17df82bb0186a010a7e0e5fc000000e5fc013040c2c061a80428c84700000000470001c7b000228010c8d75bf186a010b930e3b7000000e3b703d080de8461a8043c7431cc40000031cc40a5680022800e7ed79ae186a0112b80add9000000add9017440f04061a7c455d8248cc00000248cc013840022800cf854050000dbb940ab000f425410600124f97d8e186a011c64081190000008119000000895430d402437a0df20000000df200000000116005572b13d061a804d4c81801000000180100000020348c3500a00d8299200000029920000000045800f42280a100124fac4d4186a013cbc03c500000003c50000000890a30d4027fca054560000005456000000011600249eb0f8461a80511b005bb80000005bb80000022338c3500a31200579000000057900000045d2186a014b700093d00000004b1000000008b00030d5014200061a501f9000c355036700186a506420030d450b3c0061a850ca500c3505)⟩
def crest325RLLLLRRLPage1 : Entry := .page
  ⟨⟨1,0,0xca50,0x1ed5,0,0x3a79,0,0x57ce,0x3d2b⟩,Move.read,
  (Bits.readTree 7 0x55d6455e2c55d640000030ca0000005ea02dea0000002dea000000001120249f0ba63000000ad47173a000000173a0011e60f0b83f6f06cb58c350000000c35003ba00004480493e2dc142e8121bfb0308ea00000308ea136b619ed0c3500866189cb30000009cb304f958401d186a010c9a0eea3000000eea3062bc08e8830d4021bc218dca0000018dca07f321286c61a80441dc29ec00000029ec00ac2c0022c00cf854050800dbb9407e400f42540abc0124f9669e0c350089ad845c900000045c900b6904f79186a011978072e000000072e0000cb0008b002dc659e2030d4024c500ce66000000ce660000000116005572b3ba061a804da601623000000162300000026ff0c35009e55024ec00000024ec0000000045800f42280a100124facece186a013c8b0375e000000375e0000009cec30d4027f0404d9e0000004d9e000000011600249eb37b061a8050e4805374000000537400000274b8c3500a262004e880000004e88000005029186a0149a90098d00000004af000000008b00030d5014200061a501f9000c355036700186a506fa0030d450a8b0061a850bf500c3505)⟩
def crest325RLLLLRRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLLRRLPage1)
    [crest325RLLLLRRLPage0]
def crest325RLLLLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest325RLLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x4bce,0x543a)] :=
  cover _ crest325RLLLLRRLList crest325RLLLLRRLTree _ (by decide +kernel)
def crest325RLLLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xba24,0x2703,0xc4b,0x402e,250,0x4a97,0x4a92⟩,Move.read,
  (Bits.readTree 7 0xb1398c3500b1398000005d3c00000130d05f95861a805f95800000002240493e17d48184843178c59250008b859094058d43998192201b290308ea00000308ea0aef0001120124f8b43b8b81b076670c1c1800000c1c18456a05baa30d4021ec6210f000000210f00b1441c088c350087d2862bb80000062bb818cb87d4a30d402200c1561a000001561a044a8105f461a80446cc2481c000002481c048f80022c00cf854050400dbb9407dc00f42540ab40124f961d80c35008ac403b920000003b92000000495e186a011dbf0678b000000678b000000008b002ab95969030d4025d7c0a01a000000a01a000000011600493eb4a1c61a80501f40b1dc000000b1dc0000029948c3500a3bd00aa18000000aa18000005599186a01537d01079000000083c000000008b00061a50142000c35501f900186a5041e0030d4507ad0061a85091600c3505)⟩
def crest325RLLLLRRRList : ℕ → Entry := fun _ => crest325RLLLLRRRPage0
def crest325RLLLLRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x4bce,0x543a)] :=
  cover _ crest325RLLLLRRRList crest325RLLLLRRRTree _ (by decide +kernel)
theorem crest325RLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] 2 0x3390 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3390),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] 2 0x3390 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3390,0x3520),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLRRR
theorem crest325RLLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLRR
theorem crest325RLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLLR
def crest325RLLLRLLPage0 : Entry := .page
  ⟨⟨0,0x4268,0xc1ef,349,0x6d2,0x82c,0x8a5,0x5b84,0x495f⟩,Move.read,
  (Bits.readTree 8 0x4e3600000210ae000001f7e40000018580000007f50540b800000540b8000000021c0493e16c90000002806852fac0000052fac1389837a630d401ede029e7c0000029e7c138d214608c35008c01894bf80000094bf8505d065f630d40245161f3ea000001f3ea0f54e1c7f8c350090c58665c800000665c82bb30784e30d402443a15e540000015e54085b4001140067c2a0280006ddca03ec007a12a055800927cbfe80c3500923e04d908000004d9081b9e8443b186a0123ec08d080000008d0802c9708cf230d4024a241039200000103920497c0011600587ea0284005b8cb222861a8049ad01b9ec000001b9ec058cc27050c350093d302e7b8000002e7b80347000458013d6280a100155cad3ff186a012f0104e2a0000004e2a000000a34e30d4026dac0894600000089460000000116003d08a028400493eb7aa061a8050f980c610000000c610000002f388c3500a6118112c800000112c8000000045800927aca93186a014f3e018cc00000018cc000000bdfc30d4029f60021080000002108000000011600124eb7ad461a80546bc022540000002254000002f860c3500a9370021380000002138000006064186a01543c003f500000001da000000008b0001865014200030d501f900061a50367000c35504d500186a509d50030d450d620061a850e1600c3505)⟩
def crest325RLLLRLLPage1 : Entry := .page
  ⟨⟨0,0x4268,0xc6e2,226,0xd7b,0x151c,57,0x5ddc,0x4e81⟩,Move.read,
  (Bits.readTree 8 0x132a706892132a7000000c17000000380814580000001458000000000880124f8592580000041100c350000000c350066e78545e30d401f754291f000000291f0164481da00c35008db388d8c8000008d8c852e5048d5186a011e920e6c6000000e6c6081b50a2dc30d4023d7c18f6e0000018f6e0dc3215a1c61a8047c082f2f0000002f2f01a0cc2c710c35008fc205604800000560482df80004580192d280a10019f0a80fc801b7728158001e84a81b300249f2db7d186a01201709f4d0000009f4d053130bc8630d402417c125e800000125e80949200116005e9ab851861a80484bc21edc0000021edc1086c32350c3500911e83e660000003e6601d298004580161fa80a10016e32e78d186a0122ef0696c000000696c02a410de3230d4024ce20c1a8000000c1a8051b200116004f58a0284005572bb65061a804aca411c6c0000011c6c0000035c08c35009b4301daa8000001daa8000000045800f42280a100124faed67186a013a0602c8f0000002c8f000000d9e430d4028a0c03f220000003f22000000011600249ebb22461a80521ac0431800000043180000036aa8c3500a4bf803e300000003e30000006f69186a014ca20089700000003de000000008b00030d5014200061a501f9000c355036700186a5091f0030d450d670061a850e1c00c3505)⟩
def crest325RLLLRLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLRLLPage1)
    [crest325RLLLRLLPage0]
def crest325RLLLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010033903)
theorem crest325RLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] :=
  cover _ crest325RLLLRLLList crest325RLLLRLLTree _ (by decide +kernel)
def crest325RLLLRLRLLLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x8125,0x7ed2,0xebdc,0x1498,5,0x6960,0x443b⟩,Move.read,
  (Bits.readTree 8 0x370ec00000602e800000602e80000027e106ad034d81808c000001808c036b0000860124f85a2012b17095b8173aa00000173aa055f008600ba99051900c350000000c350036c50004480493e2f9a861a80349b861a800000061a803b47c2f96186a010882186a000000186a015e2b0fb0461a8049b1c402f400000402f42874c232e0c350092bf070bc00000070bc0473a84aed186a0125ed0d4ac000000d4ac0869f09a7830d4024e201692400000169240a1d6001160064b4a02840067c2a03f2006ddca055e007a12a06ca00927cb3e4061a804a350295c400000295c4117ac29088c3500953e84b9b0000004b9b01d93000458017a6ad477186a012c9308189000000818902b790008b002dc65b4b030d4025c7c0bf14000000bf140000000116005572b878061a804b91811f840000011f84000000022c00927d71670c3500996e0190280000019028000006261186a01370a023650000002365000000008b00124f5c3d230d4027804025d600000025d600000189bc61a804f9600243400000024340000025ad0c3500a025001f180000001f180000063ab186a0141a50037f00000001b8000000008b0001865014200030d501f900061a502b0000c355041e00186a507b10030d450bf70061a850d6000c3505)⟩
def crest325RLLLRLRLLLLList : ℕ → Entry := fun _ => crest325RLLLRLRLLLLPage0
def crest325RLLLRLRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLLRLRLLLLList crest325RLLLRLRLLLLTree _ (by decide +kernel)
def crest325RLLLRLRLLLRPage0 : Entry := .page
  ⟨⟨1,0x7d00,0xbe8,0x118ee,0x1a9c1,0x20e9,0,0x847c,0x425e⟩,Move.read,
  (Bits.readTree 8 0x1b1040000061a800000061a8000000346580000061a800000061a8000000001e00557316402e01daa30d400000030d4000000000f20249f0bdb89c2082e128c15f000000c15f036b0063914e2509b03185ba00000185ba0c8540008700927c5c6e16ecb0e0441820300000182030c95808e48c350069948c0aa800000c0aa8681e85dec61a80478e04613400000461342488034b830d4024f281cff6000001cff60e56e1c1f186a012d8b0d3cb000000d3cb065fe0e810c350097d085d778000005d7781f888004480192d2809f0019f0a80f9801b7728154001e84a81ae80249f2f83461a804c850297d800000297d8066503d3a30d4024ebe1322e000001322e018d600112005e9abe93186a010f870899400000089940030800089002dc65838061a8043f6c1fcb8000001fcb80000023b2186a011389076ff00000076ff000000008a0027ac50140002ab95962861a803fe7c199c400000199c4000002d9a1866b1044b055040000005504000000008a001e845014000249f5e5f4619b041d54110140000011014000003c47186a00fa4102bbe0000002bbe000000008a00124f5ef2861a8041f2805dd80000005dd8000003be5186a011c0200bbb0000000bbb0000008a2861a804c834011180000001118000003c33186a013950002df00000001aa000000008a0001865014000030d501f600061a502ac000c355041800186a5090f0030d450d4c0061a850eb100c3505)⟩
def crest325RLLLRLRLLLRPage1 : Entry := .page
  ⟨⟨1,0,0x142f,0x110e0,0x18ebc,0x263f,0x8ec,0x8283,0x430f⟩,Move.read,
  (Bits.readTree 8 0x302f80000061a800000061a800000023ef60255030d400000030d4000000000f20249f0b5d84d9242f3845fa50000005fa50157c02408542403210461a800000061a8024244002200249f160462d668146fc2f9a8000002f9a8128e011e517fa60dd0914f600000014f6004c19000890055735a798c24f86e6e8a6d5000000a6d504761061e461a803d8943ff68000003ff6819eb8355630d402085a19a1a0000019a1a078ac1c06186a010a470c86b000000c86b04f0c0e740c350085a685d2d8000005d2d81ea20004480192d2809f0019f0a80f9801b7728154001e84a81ae80249f2f7cc61a8041350264a000000264a000c803f7630d402171011ca00000011ca00000000112005b8cb0da8c350089ce042a900000042a9000000489030d4022b660f782000000f7820000000114004f58a0280005572b41c0c34e88153836080000003608000000601030d20213fc0b490000000b4900000000114003d08a028000493ebd058c30d8922a024150000002415000000726230be22644e062e800000062e8000000011400249ebd110c350099df81283800000128380000074a430cd2266a2031180000003118000000011400124ebd388c32009a5200625000000062500000074fc30cea26d8c00c480000000c48000001ee9186a014c09003cc000000023900000000890001865013f00030d501f500061a50361000c35504cd00186a5090f0030d450e020061a850f6900c3505)⟩
def crest325RLLLRLRLLLRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLRLRLLLRPage1)
    [crest325RLLLRLRLLLRPage0]
def crest325RLLLRLRLLLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010032c83)
theorem crest325RLLLRLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLLRLRLLLRList crest325RLLLRLRLLLRTree _ (by decide +kernel)
theorem crest325RLLLRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] 0 0xd48 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] 0 0xd48 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLLR
def crest325RLLLRLRLLRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x8440,0x7820,0xe50b,0x19e4,612,0x6043,0x4d0c⟩,Move.read,
  (Bits.readTree 9 0x7037800000c05c800000c05c80000042c202a20c82e2f6a4000002f6a403e800010c0249f0b67c25462132422ef18000002ef180abe012c3171890b7c0186a000000186a005dc10008900927c5812c61a8038f505ee9c000005ee9c2fd682f91186a010e72186a000000186a0150750f76461a804a9243fda0000003fda02328c22f28c350094b6879020000007902043ad0482f186a012b740eaff000000eaff084850008b0035675939030d40251581a7da000001a7da0e40e1302c61a804a7d43089c000003089c171280022c00c9694050800cf8540ac000dbb940d9800f425410700124f9674a8c3500955485d0b8000005d0b82a0604f8c186a012adc0ae2a000000ae2a04a1a0008b0030105a0e030d402599813c900000013c9007c0200116005e9ab4be061a804b8082418800000241880cd242ad98c350098010417480000041748141a0004580161fa80a10016e32d85a186a01343b062210000006221000000008b002ab95cdbc30d4026674091f800000091f8000000011600493eba4b061a804e2d00cdcc000000cdcc00000348a0c35009e97011a600000011a60000000045800927ae98b186a01403e0197f000000197f000000d2ea30d40284760229c000000229c000000011600124eba4ac61a8051330023f800000023f80000034be0c3500a2ef8022f000000022f0000006a68186a0148230038900000001b9000000008b0001865014200030d501f900061a50367000c35504d500186a509d60030d450ed40061a85103d00c3505)⟩
def crest325RLLLRLRLLRLLList : ℕ → Entry := fun _ => crest325RLLLRLRLLRLLPage0
def crest325RLLLRLRLLRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRLLRLLList crest325RLLLRLRLLRLLTree _ (by decide +kernel)
def crest325RLLLRLRLLRLRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x8535,0x6168,0xa867,0x1870,0,0x5d8a,0x4dec⟩,Move.read,
  (Bits.readTree 11 0xbc6600000164dc00000164dc000000f2e907b3f1458a000001458a00000000780124f85bd3135ad0ad4317bec0000017bec073410dcc8c35006fb38ae36000000ae360527d84f3830d4023f08254100000025410157b4194a0c35008fa088ad90000008ad904fdd06aae30d40248a21ef76000001ef7610762001140073f6bc3f8c3500914b86c770000006c7702f65873b830d40246d21912000000191200a81a00114006acebdda8c3500918486101800000610182800878fe30d40246d4175f000000175f0096da0011400663abec08c350091af85c3f0000005c3f0250d07bd630d402468c16936000001693608e9e001140063f0bf2c8c350091c7858ce80000058ce822bc07d9030d40246e815be20000015be2085a60011400626aa028000632ea05580064b4a08300067c2a0b08006ddca0de0007a12a0f4c00927cbf9b0c350091c48554d000000554d0204907f8830d40246ec15302000001530207ff21000861a8048ed02a184000002a1840fd9c0022c00c1054050400c1c9601e0c350091c68533a800000533a81ef784078186a0123870a4cf000000a4cf03cc30008b002fdf5811030d40247ec13e960000013e9606ed2103d061a8048ed42884800000288480ec180022c00bdf54050800beb940ac000c04160978c350091d185031000000503101ce484167186a01243109ee40000009ee4038d80008b002f1c5834430d4024866139ee00000139ee06ea4106e461a804923025da80000025da80c6b40022c00bae94050800bbad61058c3500924d04bfa8000004bfa8197704257186a0124a40978a000000978a033120008b002e585852a30d40249ca12bfc0000012bfc063e610acc61a804959c24f0c0000024f0c0c16c0022c00b7d94050800b89d40ac000ba254163000bd3561840c350092d4049370000004937017940433d186a01251608ecc0000008ecc02b7a0008b002d95586f030d4024b6211ad80000011ad80565200116005ac8b0ff861a804980c22ab00000022ab00a4b822460c350093698447000000044700142b00045801650280a10016812c4db186a01277d0810d000000810d0215108c1430d402502c0fb2a000000fb2a03f0c001160056f8a028400587ea09aa005b8cb1bcc61a804a3601c988000001c9880555c24798c350094068384a800000384a80913800458014992cbdd186a012e2905c690000005c69000000008b0027ac501f9002ab95a2e430d4026d820925a000000925a000000011600493eb744461a804e5b80cd04000000cd04000002e7a0c35009efe0119e000000119e0000000045800927add60186a0141350198f000000198f000000ba9030d4028642022ba00000022ba000000011600124eb73ec61a8051690024240000002424000002ea40c3500a35a8023280000002328000005e31186a0149130037b00000001ba000000008b0001865014200030d501f900061a50367000c35504d500186a517690030d451ff00061a8520a400c3505)⟩
def crest325RLLLRLRLLRLRList : ℕ → Entry := fun _ => crest325RLLLRLRLLRLRPage0
def crest325RLLLRLRLLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRLLRLRList crest325RLLLRLRLLRLRTree _ (by decide +kernel)
theorem crest325RLLLRLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRLL
  · rw [show Tree.upper ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRLR
def crest325RLLLRLRLLRRLLLPage0 : Entry := .page
  ⟨⟨1,0x7d00,780,0x12266,0x1b812,0x2258,9,0x689e,0x42e5⟩,Move.read,
  (Bits.readTree 9 0xc35a0000030d400000030d40000001683a0000030d400000030d40000001a7d00000030d400000030d4000000000f0027ac4a023802ab98b15f0009c4186a000000186a000000000790124f85ed04e4bc61a8061a800000061a80138802150a4a103f848c342000000c34207d390004380493e2c320b5d306b808c2c1000000c2c10745a868a8c26d072a18c342000000c342069f507ee8c3500848b082c400000082c4037740493c61a804e8583bc0c000003bc0c1c94825a430d4027a2a18618000001861804b3600112006aceb344186a0138400b309000000b3090122809be8c35009c31056690000005669006e48004480198eacef061a804d0242a114000002a11402c70280430d40262ee1484a000001484a011b00011200632ea027c0064b4a05500067c2a0824006ddca098c007a12a0af400927cb444186a012bd709fd60000009fd6006530a4a0c3500954184e1b0000004e1b00243800448018082d37461a80496d42613400000261340097c2a5230d40240d61290800000129080009c00112005d12a027c005e9ab59f186a0129560923c000000923c000000b108c35009a8b8481a800000481a80000000448016812d96061a804a18c2310c000002310c000000022400b0fd407cc00b7196ec830d4027720110400000011040000001867186a014455083a200000083a200000000890029325cb50c3500a3ad03f7a0000003f7a000000699461a805052c1e790000001e7900000000224009895404f8009eb140aa000aae5769830d4026e7e0e606000000e606000001de2186a013780069c700000069c70000000089002191583e461a804d9dc183280000018328000002497186a012c20057960000005796000000008a001b7750140001e84502aa00249f5a038618cc4256c116200000011620000003565185c210635030040000003004000000008a00124f5da4c616bc3d44c05f140000005f140000036ed186390f32400bd90000000bd9000000dbf061a1c3b670017a800000017a80000036ef186a0121ad002e400000001af000000008a0001865014000030d501f600061a502ac000c355041800186a50eb50030d45150f0061a85167400c3505)⟩
def crest325RLLLRLRLLRRLLLList : ℕ → Entry := fun _ => crest325RLLLRLRLLRRLLLPage0
def crest325RLLLRLRLLRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x3200,0x32c8),(0x4798,0x49b3)] :=
  cover _ crest325RLLLRLRLLRRLLLList crest325RLLLRLRLLRRLLLTree _ (by decide +kernel)
def crest325RLLLRLRLLRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0x8211,0x854e,0xa117,0x30d5,0xdea,0x6401,0x4178⟩,Move.read,
  (Bits.readTree 9 0x119160000030b3a0000030b3a000001eb03241418cac5f1cc000005f1c007d000021c0493e16b744aa34236b0593e000000593c008e202bd8278cc18dfa30d400000030d400d7a0001120124f8bf7717b160df3015dbf0000015dbf0604109e8461a803c79461a800000061a80432842ba9186a010c08100440000010044071c20c60461a8042f6436810000003681011f0034a6186a010c0e0c70d000000c70d034070d80461a80433e82f6e0000002f6e00b30036ac186a010cfe0b494000000b494025440008a0031975014000325a501f60033e1502ac0036ee50362003d095041800493e5dc4061a80437902ad7c000002ad7c0768037a4186a010e770a3a2000000a3a20174a0008a0030105e11c61a8043af026b140000026b1403dac38b0186a01102a0954b000000954b00b820008a002e8950140002f4d5e5fc61a80441ec242c400000242c40233c3a0d186a01115b089c300000089c3003600008a002d025e8ac61a8044da020a740000020a74000040022800b0fd407d800b7197bb7186a01152c07e530000007e53000000f59461a8045b841e81c000001e81c000000022800a4c97dd7186a011b610714a000000714a000000008a0027ac501f6002ab9582e830d4023cac0c1c4000000c1c40000011c0461a804b87813c700000013c70000000022c007a114050800927d63640c35009ade81ecc0000001ecc0000004693186a013aa502aa00000002aa0000000008b00124f58df030d4027daa03e2e0000003e2e0000011b5061a80500cc054c000000054c0000000022c00249d63380c3500a1458058b000000058b0000004785186a014a7d008990000000484000000008b00030d5014200061a502b0000c355041e00186a50ca80030d4511a10061a85130a00c3505)⟩
def crest325RLLLRLRLLRRLLRList : ℕ → Entry := fun _ => crest325RLLLRLRLLRRLLRPage0
def crest325RLLLRLRLLRRLLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x3200,0x32c8),(0x49b3,0x4bce)] :=
  cover _ crest325RLLLRLRLLRRLLRList crest325RLLLRLRLLRRLLRTree _ (by decide +kernel)
theorem crest325RLLLRLRLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x43eea),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x43eea),(0x3200,0x32c8),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x42298,0x43eea),(0x3200,0x32c8),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRRLLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x43eea),(0x3200,0x32c8),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x42298,0x43eea),(0x3200,0x32c8),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRRLLR
def crest325RLLLRLRLLRRLRLPage0 : Entry := .page
  ⟨⟨1,0x7d00,0x1750,0x109f4,0x19e39,0x23c2,20,0x7bbf,0x47b7⟩,Move.read,
  (Bits.readTree 9 0x66d9000000c350000000c3500000004a1a4045d061a800000061a8002638001e40493e17d41498f00000186a000000186a004e2009e315a530c9d6186670000018667076ac0008800927c5f471754c0aeca185c100000185c10d04b0bc60c2b006e020c350000000c3500828687eb861a80467f44901400000490143031424bc186a0133ba110b800000110b80d86409be461a804cfe033e840000033e841a24c2874186a0137bb0c8df000000c8df065760a4ac61a804e3402dd28000002dd281086c0022800c65d4050000c969407d800cf8540ab000dbb940d8400f425410580124f96a23186a013bb90b0e6000000b0e6034120ac1461a804fbdc2aac0000002aac00a9d00022800c0416a8f186a01313c0964f000000964f00e930008a002f4d5ade461a804a99822e780000022e78019842c9b186a012551082bc00000082bc000000008a002c3f50140002dc65b71c61a80481dc1ecdc000001ecdc00000317b186a0120dd073410000007341000000008a0027ac50140002ab95cdd061a2045b88182400000018240000003375186991207904fe90000004fe9000000008a001e845014000249f58d8630d4021c440799000000079900000011d4461a804477c09d340000009d34000000022c00493d63108c3500900f00b3f8000000b3f800000463f186a0129e700b3a0000000b3a000000d1dc61a804d43801288000000128800000232a0c3500986680166800000016680000046a1186a0135ad0017a00000000d6000000008b0000c350142000186501f800030d502af00061a50366000c35504d400186a50b3a0030d4510300061a85119600c3505)⟩
def crest325RLLLRLRLLRRLRLList : ℕ → Entry := fun _ => crest325RLLLRLRLLRRLRLPage0
def crest325RLLLRLRLLRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3200,0x32c8),(0x4798,0x49b3)] :=
  cover _ crest325RLLLRLRLLRRLRLList crest325RLLLRLRLLRRLRLTree _ (by decide +kernel)
def crest325RLLLRLRLLRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x8a2b,0x6902,0x6b83,0x2f11,0xa44,0x6307,0x443e⟩,Move.read,
  (Bits.readTree 9 0x366e800000b36e800000b36e80000073485c5d8130c0ba28800000ba2881b580004400927c2c79039638215c05a588000005a588157c030a0269e6163d62d992000002d9920c3c0001120124f8b13e0bd71864760b871000000b8710449e049c030d401f77c2f436000002f4361eab4149c0c350085f5883e400000083e404df885f6e30d40214da1a9a4000001a9a40949419458c350086030667780000066778237b066c630d40219f817420000001742007032001140064b4a02800067c2a03ec006ddca0558007a12a06c400927cba2f0c350086fb054b500000054b50156886c7230d4021b8614446000001444604a381b6e0c3500870784d2e8000004d2e80f4b00045001744a80a00017a6aef7630d4021bc41272a000001272a031da1c440c3500871f047a680000047a680b16800450016812f24430d4021dc2110ee00000110ee020341ce68c350087d28420f800000420f80692800450015be280a000161fa81560016e32f49030d402219e0fd34000000fd34011fc1d988c3500886c83bf18000003bf180184000450014faaf66230d40226160e306000000e3060000000114005264be130c35008ae3034da80000034da80000000450013d62815600155cafdea30d40235b60c34e000000c34e000001080061a80481a8165d400000165d4000000022c008645627c0c350093298256180000025618000000045800f42280fc00124fac4c1186a0136ac03a100000003a10000000891a30d40275d4050540000005054000000011600249eb0fc061a804ff40056a400000056a40000022408c3500a0b98052c800000052c80000045b1186a01489e008c20000000485000000008b00030d5014200061a501f9000c355036700186a50d5d0030d4511a10061a85130b00c3505)⟩
def crest325RLLLRLRLLRRLRRList : ℕ → Entry := fun _ => crest325RLLLRLRLLRRLRRPage0
def crest325RLLLRLRLLRRLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3200,0x32c8),(0x49b3,0x4bce)] :=
  cover _ crest325RLLLRLRLLRRLRRList crest325RLLLRLRLLRRLRRTree _ (by decide +kernel)
theorem crest325RLLLRLRLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 3 0x49b3 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3200,0x32c8),(0x4798,0x49b3)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRRLRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] 3 0x49b3 = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3200,0x32c8),(0x49b3,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRRLRR
theorem crest325RLLLRLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x43eea ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x43eea = ![(0xd48,0xde2),(0x42298,0x43eea),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x43eea = ![(0xd48,0xde2),(0x43eea,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRRLR
def crest325RLLLRLRLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x4e40,0xbfc7,0x11279,0x3312,4,0x6da1,0x4528⟩,Move.read,
  (Bits.readTree 11 0x330380000061a800000061a80000003ba0828de861a800000061a8013880001e00493e170cc48a382f9245e92c000005e92c1770025f22a35c1b1763073a000003073a0b4c0001120124f8bed7178330e3421856b000001856b0993909dcc61a803e574563600000056360311482dec186a010ba21173d000001173d0a4ca0c36c61a804308c3cec0000003cec01cd600022800e7ed743f186a0109680ca02000000ca02036280d75461a8042a783776c000003776c198983671186a010b480c80e000000c80e03f7b0008a0034a4501400035675dbd461a80434043062400000306240dd6c385b186a010af80c725000000c725046420e12861a804380c31f840000031f84125300022800caed4050000cc75785b186a010f360c436000000c4360487d0e3e861a8043724316d800000316d8128900022800c8a57985186a010b0b0b377000000b377026600008a0031f85e6e861a8042c602a854000002a85406ab40022800c65d40ab000c9694133800cf8541bc000dbb94217000f425424480124f97832186a011328090800000009080000000eda061a804598421fc40000021fc4000000022800b7197d06186a011ecb0736c000000736c000000008a002ab958dc030d08237a00a4a6000000a4a6000000011600493eb1b4461a804ca980fc70000000fc7000000237c0c35009a1c0152e800000152e8000000045800927ac71c186a013cc301f9a0000001f9a0000008ea030d40277b2029c800000029c8000000011600124eb19fc61a804f9e002db00000002db000000234f0c3500a02a802d480000002d48000004713186a0145e20035900000001e3000000008b0001865014200030d501f900061a50367000c35504d500186a507ae0030d4511a10061a85130a00c3505)⟩
def crest325RLLLRLRLLRRRPage1 : Entry := .page
  ⟨⟨1,0,0x3fdf,0xc90d,0x11d02,0x3453,467,0x6ae7,0x4c0b⟩,Move.read,
  (Bits.readTree 8 0x3253c0000061a800000061a80000003b3582e2e861a800000061a8013880001e00493e16d6c4c29c22ce05bf9c000005bf9c0fa0429402a47e177b430d400000030d400d424001120124f8bdd31780d0d05b17ded0000017ded0964109a4061a803ae4c6054800000605483e41429af186a010cec1019900000101990a20c0bf6061a804344835840000003584016ab833a0186a010a970daa8000000daa8076090d2c061a8042ce42dde8000002dde80fd200022800c9694050000cf85407d800dbb940ab000f42540d880124f974f4186a010fd3090a600000090a6000010e02461a8044b2c21f680000021f68000000022800b7197927186a011c4b071770000007177000000008a002ab9583b630d4023fb80bd5c000000bd5c0000011fc461a804a6e0147400000014740000000022c007a114050800927d63e68c350098c801fbe0000001fbe000000481c186a01321202a020000002a02000000008b00124f58ee630d402710402dbc0000002dbc0000011e6461a804f9a402d800000002d800000023d78c3500a083802d480000002d48000004816186a0147f20032b00000001ce000000008b0001865014200030d501f900061a502b0000c355041e00186a507ae0030d450bf10061a850d5a00c3505)⟩
def crest325RLLLRLRLLRRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLRLRLLRRRPage1)
    [crest325RLLLRLRLLRRRPage0]
def crest325RLLLRLRLLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001043eea2)
theorem crest325RLLLRLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRLLRRRList crest325RLLLRLRLLRRRTree _ (by decide +kernel)
theorem crest325RLLLRLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRRR
theorem crest325RLLLRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLRR
theorem crest325RLLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLLR
def crest325RLLLRLRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0xc6f2,0x58bf,0x848e,0x1152,0x4c41,0x6240,0x4bae⟩,Move.read,
  (Bits.readTree 8 0x48c000000061a800000061a800000022bce0ca5c30d400000030d4000000000f20249f0b97e27ecc1547a30d400000030d40113e81f21186a00dee717388000001738809d870b51061a804197861a800000061a8042d103a12186a011a0414d8e0000014d8e0ce0b0842a30d4023f0624bf40000024bf4140281178461a80485fc404a000000404a0201940022c00cf854050800dbb9407e000f42540ab80124f964ea8c3500919906e8f8000006e8f833bf04ff2186a0128b20e515000000e515078ca0a39e30d4024a54184ac00000184ac0ae2c0011600587ea0284005b8cb505861a80498502a8cc000002a8cc105542b7d8c3500936904d980000004d9801a81000458014992d9d7186a012830087c000000087c0025f70008b0027ac501f9002ab95c17c30d402579c0cd88000000cd88000001d04c61a804c25014af40000014af4000000022c007a114050800927d7b610c350099db81fc90000001fc90000007691186a01376102bb40000002bb4000000008b00124f5eb8230d40277b002f240000002f24000001d9e061a804f72402d200000002d20000003b7a8c35009f4e802ba80000002ba8000007853186a0140aa004ff000000025e000000008b0001865014200030d501f900061a502b0000c355041e00186a509d60030d450d650061a850e1900c3505)⟩
def crest325RLLLRLRLRLPage1 : Entry := .page
  ⟨⟨1,0x7d00,0x1033,0x10a34,0x18652,0x200b,0xd90,0x8767,0x4ab1⟩,Move.read,
  (Bits.readTree 8 0xc47f00000186a000000186a00000008f70800000c350000000c350007158003c80927c2d60275641078030be00000030be019faa11482e9d21406c307fe00000307fe160501b90309641a3c62a038000002a03814cc212e7186a01099712c310000012c310bdfa0aab0c35008e6306873000000687302bdc80044801b772809f001e84a80f900249f2e29861a8049ef42bf7c000002bf7c109a833e230d402411c11d7a0000011d7a0227200112005b8cbba7186a011cd6080cc00000080cc00aa20eca8c35008bf503933800000393380000000448013d62809f00155caff0061a804515c1942400000194240000023f31869f1203f052a1000000529b000000008a001e845013f00249f5c78c61a804933c1156c000001156c000003fa6186a010e3d02ba30000002ba3000000008a00124f5fc3c61a8046bf805e240000005e24000003f2a186a012bf500bc70000000bc7000000a0fc61a744fac0013ac00000013ac000003f65186a0143e3002e000000001aa000000008a0001865014000030d501f600061a502ac000c355041800186a508570030d450b290061a850bdb00c3505)⟩
def crest325RLLLRLRLRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLRLRLRLPage1)
    [crest325RLLLRLRLRLPage0]
def crest325RLLLRLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325RLLLRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLLRLRLRLList crest325RLLLRLRLRLTree _ (by decide +kernel)
def crest325RLLLRLRLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x97b7,0x3d31,0x64d3,0x1170,124,0x6015,0x4c7f⟩,Move.read,
  (Bits.readTree 8 0xa2f000000140e700000140e7000000e701a59c24a6c4e60c000004e60c00000002180493e1718c4584828f245bc88000005bc881f2cc3a8a30d401b5f6292e000000292e0150c614e90c350084f189adb0000009adb073328696630d40232001fd30000001fd30169c41dee0c35008ed406f1a8000006f1a8447087e6230d40243aa17b2c0000017b2c0cbce001140067c2a0280006ddca03ec007a12a055800927cb0fc861a8048cd8342840000034284277ec22fa8c35009273058fd00000058fd0320c800458017a6ac771186a0124180959b000000959b049fa093f230d4024ca61227c000001227c0944c0011600587ea0284005b8cb2e2461a8049d2c1c3a4000001c3a40b08828aa0c35009431831b600000031b60118e800458013d6280a100155cad7b0186a012ba4049470000004947000000a64230d402636407bc60000007bc60000000116003d08a028400493eb760861a804d7480b714000000b714000002e998c35009cb700fff0000000fff0000000045800927addb7186a013bae016f600000016f6000000bb4030d4027aae01f2a0000001f2a000000011600124eb755c61a804fe000205c000000205c000002ede8c3500a017001f280000001f28000005ebb186a014216003bf00000001c4000000008b0001865014200030d501f900061a50367000c35504d500186a50a8d0030d450e1a0061a850ece00c3505)⟩
def crest325RLLLRLRLRRLList : ℕ → Entry := fun _ => crest325RLLLRLRLRRLPage0
def crest325RLLLRLRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xd48),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRLRRLList crest325RLLLRLRLRRLTree _ (by decide +kernel)
def crest325RLLLRLRLRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x431a,0xaf15,0xe3d9,0x2364,0,0x7860,0x4592⟩,Move.read,
  (Bits.readTree 10 0xa09400000174870000017487000000cff60d175164d100000164d1036b0000780124f85c3a116ef042a4167480000016748055f00ca51492a0b5a21578a000001578a05c1a0008800927c59560bd3e063df88c3e0000008c3e0198305a3c61a803bf4060ad80000060ad839dac2f4230d4020cc21cee4000001cee40d25c1acb186a0108330cce7000000cce7057e50de70c3500864885e9f8000005e9f8296a000448019f0a809f001b77280f9801e84a815400249f2f76461a8042ec8281b000000281b0098d43e3430d40217bc13294000001329402fe81f7c186a010ba80913f000000913f0101300089002e895013e002f4d5fde0c3500867f046b300000046b300712840c030d4021a94119c200000119c201d8a103d8c35008709845800000004580006d780045001650280a00016812c14830d4021c4010d420000010d42012c410670c350087288418d800000418d8030c000450015eeac1ce30d4021e4e102480000010248009ac107e8c350087d403e9e8000003e9e8007c8004500158d280a00015be2815600161fa82668016e32c28a30d4021f720f72c000000f72c0000010c38c3500880c03d578000003d57800088004500152bac3ac30d402207a0f370000000f3700000010ff0c3500888b83c6a8000003c6a80010000450014c9a80a00014faac4be30d40221e00efae000000efae00000115e0c3500887303b778000003b7780003000450014682c54a30d402253a0ea04000000ea0400000001140050dea03ec005264b18e8c350089d2839838000003983800000475e30d40229160e24e000000e24e0000000114004dd0b1eb0c35008b9b837930000003793000000487830d40231c40da8e000000da8e0000000114004ac4a0280004c4aa0558004f58a0f4c005572b22d0c35008d9b034d900000034d90000004b2c30d4023a160cbb2000000cbb20000000114004630b3820c35008f50831198000003119800000510230d40240f20bccc000000bccc0000000114004014a0280004322b42a8c350092f3029e680000029e6800000579c30d40251a6093ce00000093ce00000001140036eea0280003d08a083000493eb8628c3500941101d0d0000001d0d0000006e6a30d4025718051d000000051d0000000011400249ebb9e0c35009b1f00f6e0000000f6e0000006efa30d4026a74028920000002892000000011400124ebbac8c35009d2f007be80000007be8000006f8230d402723a013f600000013f60000000114000926bb908c35009d54002b300000002af0000006ea830d40278e6007d400000007d4000001beb8c35009dfd8013e800000013e80000000450000922ee9430d402795a0032200000002e8000001d80186a013f0d00027000000001600000000890000615013f0000c3502ab0001865036100030d504cd00061a50639000c35507a500186a51ad30030d451e5c0061a851fc400c3505)⟩
def crest325RLLLRLRLRRRLLList : ℕ → Entry := fun _ => crest325RLLLRLRLRRRLLPage0
def crest325RLLLRLRLRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRLRRRLLList crest325RLLLRLRLRRRLLTree _ (by decide +kernel)
def crest325RLLLRLRLRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x5ed5,0xa6d6,0xbd4c,0x27fb,0x2582,0x7312,0x4954⟩,Move.read,
  (Bits.readTree 9 0x13ea40000030b940000030b94000001b53e15a642e476000002e47600000000f00249f0b60e240301631230c7c0000030c7c0f28814a716ba40d75015bb00000015bb0075620e548c35006ade8a382800000a382844968624061a8041618358dc00000358dc11f4c0022400f425404f80124f97e9830d4021b54177ea00000177ea06b7010318c350087bd04d000000004d0000892000450016e32c61a30d4021e7e11a280000011a2800c5a11c38c350088d20422200000042220000a000450014992c96e30d40225701005800000100580000012c88c35008a7b83df98000003df98000000045001312a80a00013d62815600155cacd4a30d4022d8a0ef7a000000ef7a0000013e48c35008c4f839b000000039b0000000004500118c2d19830d40235ee0dd82000000dd820000015210c35008e380350f000000350f0000000045001005280a00010c8ad6ea30d3c23d7a0cac2000000cac20000016ad8c35008fee0305280000030528000000045000e7ead95230d4024a6e0ac00000000ac0000000001140036eea03ec003d08a099c00493eb8098c3500947f825648000002564800000692430d402594c07ef20000007ef20000000114002ab8be000c350096790168d000000168d0000000045000927ac00d186a01381f021f600000021f6000000805e30d402719002d420000002d42000000011600124ebfd18c35009e42805fa80000005fa8000007fb030d4027d7c00bca0000000bca000001fff0c35009feb00182800000017c800000406d186a014288001e50000000108000000008b0000c350141000186501f700030d502ad00061a5041b000c355063d00186a50f7a0030d4511990061a85124d00c3505)⟩
def crest325RLLLRLRLRRRLRList : ℕ → Entry := fun _ => crest325RLLLRLRLRRRLRPage0
def crest325RLLLRLRLRRRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x4778e,0x493e0),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRLRRRLRList crest325RLLLRLRLRRRLRTree _ (by decide +kernel)
theorem crest325RLLLRLRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x4778e ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x4778e = ![(0xd48,0xde2),(0x45b3c,0x4778e),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLRRRLL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x4778e = ![(0xd48,0xde2),(0x4778e,0x493e0),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLRRRLR
def crest325RLLLRLRLRRRRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x6494,0xa476,0xf6a6,0x2473,0x1a3d,0x6853,0x5544⟩,Move.read,
  (Bits.readTree 11 0x7170800000c350000000c35000000042890227405e280000005e28000004001e40493e16d5c4d4e01fb305e058000005e058157cc224e2b4ee1857a2fe14000002fe100b4c4001120124f8bad7186a00c001176f100000176f10a16d096b461a804181c5f314000005f31440ce82e02186a011f80110fe00000110fe0aa6f0d2e461a8047f603b820000003b8201e81c3856186a01220c0e447000000e447074a20e7b061a80488f832b540000032b54137100022800c9694050000cf85407d800dbb940ab000f42540d880124f97c05186a01218f0c665000000c66504b470f37461a7848f9035f740000035f741b5e83d381869f122810d72c000000d72c06d980008a003041501400030725f49861a7049b4c34a4c0000034a4c194b83d5f1869d127650cefc000000cefc05e040008a002fdf5f80861a7c48a38338d800000338d816e543e1a186991258e0cca9000000cca90588e0008a002f7d50140002fae502ac0030105f7a461a80484c42eb94000002eb9410ae83e65186a0121770b874000000b8740412a0008a002eeb5fb5461a80485802d274000002d2740f91c3f49186a01211d0b0d0000000b0d003b510008a002e2750140002e89502ac002f4d5ff7861a80483042bce0000002bce00e888200f8c3500905e056df80000056df81c86000458016caac05c186a0120bb0ac15000000ac15037d40814a30d40241b015682000001568206e9000116005a66a0284005ac8b035c61a80482382a034000002a0340cfac20928c350090a705442800000544281a8780045801668ac166186a0120c90a609000000a6090323e0831830d40241bc14410000001441005ad4001160058dea0284005940a0560005a04b07cc61a80481d028a040000028a040b6cc21108c3500909d850850000005085016e6800458016072c26d186a0121950a05b000000a05b02d410008b002bdd5855830d402440a1300800000130080470610cdc61a8048878254e400000254e4086500022c00ac694050800adf140d9c00b0fd4247800b71961ae0c3500918384680000000468000d2d0446b186a0123e10863000000086300141b0008b0029f558a4c30d4024d960f91a000000f91a018cc00116005264b1dfc61a8049f281ca30000001ca30020e00022c009eb140ac000aae566448c3500975e8303400000030340000005bc5186a01315004eca0000004eca000000008b001e845014200249f5bf8a30d4026ac8079c200000079c20000017eb861a804e9140a700000000a700000000022c00493d70298c35009f7480ef88000000ef88000005fd9186a014103014fa00000014fa000000008b0009275bef630d4028780015e200000015e20000017ecc61a80515180158c000000158c000002fe90c3500a2fe8015600000001560000005fe2186a014658001530000000153000000bfbc30d4028d080014e000000014e000001869e146a5000020000000000000000007900003050130000061501e70000c35029e0001865035500030d5040c00061a5057a000c35506e800186a51c4e0030d4520910061a8521fa00c3505)⟩
def crest325RLLLRLRLRRRRList : ℕ → Entry := fun _ => crest325RLLLRLRLRRRRPage0
def crest325RLLLRLRLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRLRRRRList crest325RLLLRLRLRRRRTree _ (by decide +kernel)
theorem crest325RLLLRLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLRRRL
  · rw [show Tree.upper ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLRRRR
theorem crest325RLLLRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xd48 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xd48 = ![(0xcaf,0xd48),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xd48 = ![(0xd48,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLRRR
theorem crest325RLLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLRR
theorem crest325RLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRLR
def crest325RLLLRLRRLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x5f24,0xb310,0x13432,0x228e,0xb83,0x69fe,0x4be5⟩,Move.read,
  (Bits.readTree 8 0x1ff360000030d400000030d40000001110c093d1186a000000186a000000000790124f85b1e141f60808f17c6b0000017c6b055f009e18ada805fc48c350000000c350049a70004480493e2fe985fba4343c8605f800000605f8362402f72186a010e0118683000001868312c840ee0861a8048b703e874000003e87424b80217c8c3500913806f750000006f7504179046c7186a0125360a613000000a61302d630008b0033e1501420036ee501f8003d09502ae00493e5959830d40250b01173e000001173e0465813bf461a804b1301be18000001be18000000022c00aae570c08c35009270027c100000027c1000000004580124fae0ce186a01313b02c360000002c36000000c2b230d40271de02ade0000002ade00000186c061a804f148029ec00000029ec00000267a8c35009fa7001f300000001f300000062b4186a01411e0034500000001bb000000008b0001865014200030d501f900061a502b0000c355036700186a5058c0030d45091b0061a850a8400c3505)⟩
def crest325RLLLRLRRLLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x3e78,0xd3fc,0x15338,0x2808,0,0x7177,0x4c4b⟩,Move.read,
  (Bits.readTree 10 0x7bc2802398c350000000c35000000046c4c1592861a800000061a8013880001e40493e16640515281c2305f1b0000005f1b011940248c2c97e174a630d120000030d120bd12001120124f8bcef17d920c94f1649300000164930b8130a7a061a803f4ac61a800000061a804ea9435bd186a01238c119ca00000119ca0b9720e20061a80490b03c934000003c934255700022800e7ed7bec186a01238a0e1e0000000e1e008b380f5d061a8048064334b400000334b41c9343ed1186a0123580d75c000000d75c084d70008a0034a4501400035675ffa461a8048f0835708000003570821198202e8c3500921a85e9d0000005e9d027fc800458019bfac0d7186a0124fc0adde000000adde030f00008b00331d5837830d4025056141e000000141e003e8c001160064b4a055e0067c2a09a2006ddca0c7a007a12a0de600927cb0ce461a804abfc225100000022510027fc23e20c3500963783df40000003df400000000458016e32c8b8186a01285106b1e0000006b1e000000008b002ab95af3030d4023caa09e520000009e52000000011600493eb609c61a804b1840e5e4000000e5e4000002c1d8c350098718136d000000136d0000000045800927ad732186a013806015e400000015e4000000aeba30d4027980015c200000015c20000015dc861a804fbf8015ac00000015ac000002bbe8c3500a00a8015a000000015a0000005816186a01425b0017600000000d1000000008b0000c350142000186501f900030d502b000061a50367000c35504d500186a507b10030d450f850061a8510ee00c3505)⟩
def crest325RLLLRLRRLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLRLRRLLPage1)
    [crest325RLLLRLRRLLPage0]
def crest325RLLLRLRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325RLLLRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4798)] :=
  cover _ crest325RLLLRLRRLLList crest325RLLLRLRRLLTree _ (by decide +kernel)
def crest325RLLLRLRRLRPage0 : Entry := .page
  ⟨⟨1,0x4268,0x49a9,0xcf7b,0x1687c,0x371b,184,0x5b5d,0x5328⟩,Move.read,
  (Bits.readTree 9 0x100f300000186a000000186a0000000990601bb78c350000000c35001eb08003c80927c2cad84d7482972061a800000061a802904031962b78a1736e30d400000030d40149ee001120124f8b2fc0c117064860be33000000be3305aa58670030d40205462f912000002f912249c41f920c35008dfc0a13e000000a13e085dd84334186a0121fa1225000000122500db740008b0039fb58f5a30d4022ffe21272000002127214d141242061a8047f38384f800000384f8221dc0022c00d59d659a0c35008f89868c480000068c483ae904c6a186a011f990cdc4000000cdc40727d0008b00331d59b1230d402421e192ba00000192ba0dfdc13ad061a804899c315bc00000315bc1b8f40022c00c65d4050800c96940ac000cf854107800dbb94162c00f425419040124f967648c350091eb04409000000440900223858a5186a012b170728d000000728d000000008b002ab95c56e30d4023c240a428000000a428000000011600493eb885061a804a0080b658000000b65800000312e8c3500986a80b4e0000000b4e0000006336186a01418800c0200000006d2000000008b00061a50142000c35501f900186a5041e0030d450b410061a850cab00c3505)⟩
def crest325RLLLRLRRLRPage1 : Entry := .page
  ⟨⟨1,0x4650,0x41bc,0xcccf,0x14677,0x2e12,0x460,0x6558,0x534e⟩,Move.read,
  (Bits.readTree 10 0x3d8a80000061a800000061a800000022af40b73e30d400000030d4009c40000f20249f0b88026ab0133f02f946000002f9440abe012c3161720adb2186a000000186a006a4a0008900927c5e8e8bf1e066d88bcf1800000bcf18593484fe830d40208482ea98000002ea982216418e48c35008f4188e2e0000008e2e05aee869b430d40246401f0dc000001f0dc107ea001140073f6bbf60c35008fec86d0b8000006d0b831a2073ca30d40240aa1b0ae000001b0ae0c64a1d6b8c3500915a06b958000006b95831c000045001a52280a0001ab3af6c230d402420817e060000017e060822c1e3c0c350090ce0606a800000606a822ef879cc30d40243a81781a000001781a07ecc00114006576a028000663abeb88c350090fa859560000005956014e907b9e30d402493a15982000001598203ee6001140063f0bf2a8c350091b40551b000000551b00e6d87d9830d40248ec16054000001605405e580011400626aa028000632ea05580064b4a099c0067c2a0de0006ddca10b8007a12a122400927cbf3b0c3500922d0484480000048448000184080186a0126c108cce0000008cce000000008b002f4d584ae30d402560610a800000010a800000000116005b8cb0b3061a804ca001d210000001d1f4000000022c00aae568d98c35009265829360000002936000000004580124fad901186a01309502d580000002d58000000b27e30d402793e02d3e0000002d3e000001657061a805081c02d3c0000002d3c000002cb38c3500a24d002d380000002d38000005a05186a01498c002e600000001a3000000008b0001865014200030d501f900061a502b0000c355036700186a506f90030d4510ec0061a85125500c3505)⟩
def crest325RLLLRLRRLRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLRLRRLRPage1)
    [crest325RLLLRLRRLRPage0]
def crest325RLLLRLRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325RLLLRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRRLRList crest325RLLLRLRRLRTree _ (by decide +kernel)
theorem crest325RLLLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRRLR
def crest325RLLLRLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4268,0x6adc,0xb79e,0x12502,0x2d14,0x2aa2,0x6a6f,0x544c⟩,Move.read,
  (Bits.readTree 9 0x7f92000000c350000000c350000000512800bbf461a800000061a80051bc001e40493e161e428df012a1230d400000030d4009d5a1690167410ad13186a000000186a006efb0008900927c58b7c5f81c323b060fec0000060fec3782c2f3b186a0103ac186a000000186a0131b40ea4861a804627c4d738000004d7383c34c21510c35008e9007dee8000007dee8475a0471c186a011f2b0f554000000f5540914f091ec30d4023148199f800000199f80bb8a001160064b4a02840067c2a03f2006ddca055e007a12a06ca00927cb2d3461a8046d3c328f400000328f41881c27058c35008e338640d800000640d8313c84f2f186a011b510b3a5000000b3a503c8d0008b002e8950142002f4d5a05a30d40239b8143d200000143d203840149c861a80484e425ddc0000025ddc0519c0022c00b0fd4050800b7196a318c35009158040070000004007002dc0004580155cae085186a012fbc05e1a0000005e1a000000008b00249f5cf6630d4028498069160000006916000001a11461a805228c0665800000066580000034520c3500a59700644000000064400000069d1186a015250007d40000000452000000008b00030d5014200061a501f9000c35502b000186a507b10030d450bf80061a850d6200c3505)⟩
def crest325RLLLRLRRRLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x1f4b,0xfe25,0x17cc6,0x2ae7,0xf19,0x7cda,0x50fb⟩,Move.read,
  (Bits.readTree 7 0x19ede0000030d400000030d4000000126910139d186a000000186a001259000790124f85f902818c0852c2ffa6000002ff800abe01a542bc7616f9c30bd60000030bce0bf94001100124f8b5a11762c0d9a516e740000016e7409db10ee00c350072d50c322000000c32207e498494630d402197a25f1e0000025f1e1c628145c8c35008d890696580000069658397900045001b77280a0001e84a80fa80249f2dc3830d4023cc814f640000014f64089c018b80c3500908a042a880000042a880000000450016e32e94230d4022fdc0ee4c000000ee4c0000000114005572be380c350082c482b918000002b91800000004500124facd11186a01094502f870000002f870000009a7830d40236d802fca0000002fca00000165d0c33b89731804ca80000004ca0000004dd1186a0133f9005eb0000000374000000008b00030d5014100061a501f8000c35502af00186a505870030d45085d0061a8509c400c3505)⟩
def crest325RLLLRLRRRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLRLRRRLPage1)
    [crest325RLLLRLRRRLPage0]
def crest325RLLLRLRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest325RLLLRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4362,0x4798)] :=
  cover _ crest325RLLLRLRRRLList crest325RLLLRLRRRLTree _ (by decide +kernel)
def crest325RLLLRLRRRRPage0 : Entry := .page
  ⟨⟨1,0,0x814a,0x4f7a,0x40bf,0x3588,0,0x5704,0x540f⟩,Move.read,
  (Bits.readTree 8 0x29ee00000299b200000299b2000001a3b075040000016b280000016b2804e20000890124f85a3a07ac285b560ac8d800000ac8d83296851b82ec7618b522a852000002a85211ee815f70c350079728a4cf000000a4cf0729e8634c30d401fe4e217da00000217da1ce1c1b4d0c35008380871660000007166047d90721c30d40211161516a000001516a060ea001140067c2a0280006ddca03ec007a12a055800927cbe470c350084a084e780000004e78013d507c3230d402136012120000001212003d1200114005e9abfcb8c3500853b84256000000425600ac6840ec186a010bdf079e600000079e600d780008b002c3f50141002dc6585b230d402188a0deea000000deea00a1c1119061a80437d41a050000001a050000c40022c00a4c962178c35008990030a600000030a600000000458013d6280fc80155cac7c5186a01172305a530000005a53000000930230d4023e0c0a540000000a5400000000116004322b259c61a804a50810fb80000010fb8000000022c007a11407e400927d649a0c35009c5981a638000001a638000004904186a013c69024850000002485000000008b00124f592ec30d4027efe034da00000034da000001255061a80501f0048100000004810000000022c00249d64798c3500a12b804b880000004b88000004a4f186a014939007b10000000400000000008b00030d5014200061a502b0000c355041e00186a50b410030d450ecf0061a850f8400c3505)⟩
def crest325RLLLRLRRRRList : ℕ → Entry := fun _ => crest325RLLLRLRRRRPage0
def crest325RLLLRLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLLRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4798,0x4bce)] :=
  cover _ crest325RLLLRLRRRRList crest325RLLLRLRRRRTree _ (by decide +kernel)
theorem crest325RLLLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRRRR
theorem crest325RLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRRR
theorem crest325RLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLRR
theorem crest325RLLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRLR
def crest325RLLLRRPage0 : Entry := .page
  ⟨⟨1,0x4268,0xbf23,0xd43,0x2c18,0x1c7f,7,0x6032,0x55ae⟩,Move.read,
  (Bits.readTree 7 0x16180000051264000005126400000362c000001510856380000005638000000002200493e166dc0d1ac14ff230d400000030d401596414400c35007f140abe3000000abe305d3406f8830d4023a58241c000000241c0160f8114286179447d984ded0000004ded03f57024768c3500919807ef20000007ef20507e00045801cfdaccc0186a01200e0c1b5000000c1b5060c60a1ec30d4024372151ba00000151ba0a16e001160067c2a0284006ddca0560007a12a06cc00927cb56a461a8048c3823d600000023d600fa182d838c350092d603e618000003e61817e1000458016e32e171186a01250205d360000005d36009b10008b002ab95de8a30d402656208b280000008b28000000011600493ebbdd461a805276809b500000009b5000000382e0c3500a70d008f980000008f980000072d7186a0155c500fbd0000000766000000008b00061a50142000c35501f900186a504d50030d45091d0061a8509d200c3505)⟩
def crest325RLLLRRPage1 : Entry := .page
  ⟨⟨1,0,0xb82f,0x2a34,168,0x361b,0x1109,0x5687,0x4766⟩,Move.read,
  (Bits.readTree 9 0x15c29186a015c2900000097f8000003c350b4f18c3500b4f1800000004480927c2d5981df682dd2c6135c00000613581fee827cf16a090d662151620000015162080e90a45c61a80411c0502f400000502f43030031f6186a010a330fb7f000000fb7f074670e0a461a8042d5c393f400000393f4196983bff186a010a930cecc000000cecc051760f5b061a8042b7c2e4c0000002e4c00f2b00022800c9694050000cf85407d800dbb940ab000f42540d880124f97f30186a010ac70a6b0000000a6b002a88082f030d402150613e440000013e44047861099c61a8042a8425d100000025d100703c0022c00ba254050800bd3561bc0c35008546047d080000047d080a30043fc186a010b9c088ad00000088ad00e0c0008b002d025870e30d4021da810df80000010df8020a00011600587ea03f2005b8cb144061a80441341f570000001f57002824238d8c3500887e039278000003927800c3800458014992c697186a011653069b800000069b8000000008b0027ac501f9002ab95938230d40235e60c406000000c4060000012f0c61a80487d41659c000001659c000000022c00864565a58c3500962f025e280000025e28000000045800f42280fc80124facb1e186a01406d03aa20000003aa200000095a430d402897c051dc00000051dc000000011600249eb28e461a80526380584000000058400000025718c3500a5868053980000005398000004d08186a01510c0099b00000004cf000000008b00030d5014200061a501f9000c355036700186a50bfa0030d45103e0061a8510f300c3505)⟩
def crest325RLLLRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLLRRPage1)
    [crest325RLLLRRPage0]
def crest325RLLLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000caf1)
theorem crest325RLLLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4bce,0x543a)] :=
  cover _ crest325RLLLRRList crest325RLLLRRTree _ (by decide +kernel)
theorem crest325RLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLRR
theorem crest325RLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLLR
def crest325RLLRLLLLLLLPage0 : Entry := .page
  ⟨⟨1,0,0x4e49,0xe84c,0x1429d,0x1950,0x872,0x79bc,0x2c5b⟩,Move.read,
  (Bits.readTree 9 0x10f3a0000030d400000030d40000001cda00066c30d400000030d4000000000f002ab98b2170038c5186a000000186a000000000790124f85a282643816a8030d400000030d4006b8a1ebc5311c3125c5f9f4000005f9f40de182ae057db02f958608e000000608e0161700022001e849404ec0249f17bcc5d0d8312d85cc2c000005cc2c146c420fa300141c05629e6a0000029e6a0778e0011200aae6b3c1186a00ec2a186a000000186a0096c509c18c350082f1894c180000094c182a8580044802191ad3bc61a80441243eea4000003eea40e0502c3430d40216be1a90e000001a90e04102001120073f6b737186a010dc60c133000000c1330140c0bf88c3500865c05a9b0000005a9b006ac00044801ab3ae34461a804297c2a278000002a27801664335030d40212dc13d0e0000013d0e00000001120064b4a027c0067c2a0550006ddca0824007a12a0af800927cba6d186a01093e0960a000000960a000000df38c350086cc04687800000468780000000448016e32f6bc61a80443e820f9c0000020f9c000003fae30d40226c40f524000000f5240000000112004f58a027c005572b1550c35008866834cb80000034cb800000532e30d402262e0ad2a000000ad2a0000000114003d08a028000493eb7b70c296893440229100000022910000005de830aea25a3e0621c000000621c000000011400249eb7450c2f4898a500d040000000d040000005e8630d40268d801ef20000001c220000017a08c35009aa3803dc80000003850000005dc230ce626e36007c00000000702000001f11186a0139f500061000000003700000000890000c35013f000186501f500030d502ab00061a50361000c35504cd00186a5090d0030d45101e0061a85123800c3505)⟩
def crest325RLLRLLLLLLLPage1 : Entry := .page
  ⟨⟨1,0x1f40,0x564b,0xde84,0x151ad,0x1d11,2,0x752a,0x2d74⟩,Move.read,
  (Bits.readTree 7 0x1065e0000030d400000030d40000001f17e0104230d400000030d4000000000f002ab98b304004128186a000000186a000000000790124f85a4813eb109640186a000000186a0055820ed9158c10ab77184cb00000184cb0472609c88b73a85da68b8a0800000b8a0826d580044803d092809e80493e2e72c5d8b0374685fc88000005fc881f2c03d2c30d401ba5a30d400000030d40114280011200aae6b2000c35007caf8c350000000c35006aed84ed030d4022bc61fb48000001fb48074fe00114008646b5d30c35008c1c86cac8000006cac812d705b4a30d402374817a9c0000017a9c02bda001140073f6b7db0c35008ec104cf68000004cf68000000045001b77280fb001e84a81b100249f2ebe430d4023d7a10fa40000010fa4000001d468c3500905a839940000003994000000004500155cac018186a0122eb056e100000056e1000000008b00249f5e22461a344ef40108a000000108a00000020268c35009ab78161500000016150000000045800927afefc30d4027ac0030a800000030a8000001fe10c3500a0ed805fc00000005fc00000040d0186a014c0f00785000000041a000000008b00030d5014100061a501f7000c355036400186a505870030d450a7f0061a850c9c00c3505)⟩
def crest325RLLRLLLLLLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLLLLLLPage1)
    [crest325RLLRLLLLLLLPage0]
def crest325RLLRLLLLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010032c83)
theorem crest325RLLRLLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLRLLLLLLLList crest325RLLRLLLLLLLTree _ (by decide +kernel)
def crest325RLLRLLLLLLRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x40b6,0xed5c,0x14f4a,0x1c3c,0,0x6e4e,0x355a⟩,Move.read,
  (Bits.readTree 8 0xf7900000030d400000030d40000001cd420040c30d400000030d4000000000f002ab98b293502fe6186a000000186a000000000790124f85ca627dce0ed3830d400000030d4008232129c2a8f014b86304100000030410086f617ca2cec2190b22f706000002f7060a05e0011000f424a02780124f8b03817c7b0c7fe15a380000015a38043d109928c2fe86c2d0c350000000c35003dbc80044802ab9ad94061a803f68c61a800000061a80302bc2fae30d40229b820a9a0000020a9a0906400112008646baf3186a0118c50e3f9000000e3f902b4b0e1c8c35008c9d86378000000637800bad0732461a8046a902dcac000002dcac036640022400e1d1404f800e7ed7a9430d40235be1474a000001474a004ec1efa186a0120b6099aa00000099aa00000000890033e15013e0036ee5035d003d09504c700493e582a061a8049a3023000000002300000000253e186a012a5907bf40000007bf4000000008a002ab95aeec61a8049bdc16b540000016b54000000022800927d7abb186a012f780321e000000321e000000eb8c61a80507b4064cc00000064cc000003afe186a0149f500c9b0000000c9b000000ec3461a80536ac0192c000000192c000003bc8186a0155050035f00000001e4000000008a0001865014000030d501f600061a502ac000c355036200186a505840030d450be10061a850dfc00c3505)⟩
def crest325RLLRLLLLLLRList : ℕ → Entry := fun _ => crest325RLLRLLLLLLRPage0
def crest325RLLRLLLLLLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLRLLLLLLRList crest325RLLRLLLLLLRTree _ (by decide +kernel)
theorem crest325RLLRLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] 0 0xe7b = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] 0 0xe7b = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLLLR
def crest325RLLRLLLLLRLLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x7c56,0xb876,0x1234b,0x2448,99,0x6bd6,0x2fc0⟩,Move.read,
  (Bits.readTree 11 0xf3900000030d400000030d40000001b0ac0000030d400000030d4000000120aa0149a186a000000186a00000000079013d625011d0155cc59c3280e6d0c350000000c350000000511ac0c93461a800000061a8000000001e40432397748a2a682cf60c350000000c3500001900043807a12280e880927c2f850a15884d468c350000000c35002419855b8567582d14061a800000061a8014c74345a2c74a1990030cc80000030cc810fe60011200f424a027c0124f8b1540bf7e065068c350000000c3500416d04fd430d401c75230d400000030d40148e00011400aae6b7890c350085858a6da000000a6da042668685e30d40228942580800000258080cb0e1b9d8c350088be8924680000092468342e870f430d40229b42611c000002611c1126200114007d1ea028000802ca03ec008646bd158c35008b0008cee0000008cee03412075c630d3e2303e232f600000232f60d7c61db90c35008af8088d800000088d80305680045001df1a80a0001e22af7e630d4022fbc226fc00000226fc0c0061e0f8c35008b4688530000000853002a8980045001da8af84a30d40230d220aa60000020aa60a0f01df40c35008bc78749e000000749e0188280045001d77a80a0001d902f85a30d4022f881d686000001d686067401e408c35008bfd8736e000000736e0189300045001d2e280a0001d5f2820c001dc12f9e030d40231221cde0000001cde00638a1e808c35008c5b870a980000070a9816e600045001ce52fa5230d40231ba1bd78000001bd78058701ead0c35008c5186e188000006e188155000045001cb4280a0001cccafad430d40231241ab46000001ab4604b841ed20c35008c5086aae0000006aae0130380045001c832fb8a30d40232f41a736000001a73604a4c1f008c35008ccf069ca80000069ca812d000045001c52280a0001c6aa8156001c9bafc7430d40233841a674000001a67404bae1f338c35008cf40688580000068858124380045001c21afd2830d402341c19dbe0000019dbe046721f5e0c35008d1b066040000006604010ab00045001bf0a80a0001c092fde630d4023482195500000019550041541f938c35008cee8644b800000644b80fb080045001bc02fe7a30d40235a218990000001899003a5a00114006e9ea03ec006f62a099c0070e8a14fc0073f6bfc68c35008d7e85f2e0000005f2e00c4f8400a186a011a250bc0b000000bc0b017850008b00368c5808e30d402395217026000001702602c5c00116006c54b034061a804795c2a71c000002a71c031080022c00d59d612d0c3500903684c060000004c0600000000458019f0a81b3001b7728a3b001e84a8ba700249f2c622186a0124e3089da00000089da000000927430d4024e820e67a000000e67a0000000116005572b36ec61a804aa901964000000196400000026dd0c350097b18296380000029638000000045800f42280a100124facdad186a01331903f880000003f880000009b0430d4026c74057a800000057a8000000011600249eb369461a804eab4082c000000082c00000026b10c35009e1c80b480000000b480000000045800493acd6b186a013ec4010ee00000010ee0000009ada30d4027e00016b000000016b00000000116000926b34f461a80500ac0173000000017300000026ad8c3500a07480183800000017a8000004e15186a01427e001e00000000101000000008b0000c350142000186501f900030d5036700061a504d5000c355064300186a5091f0030d4522050061a85242300c3505)⟩
def crest325RLLRLLLLLRLLList : ℕ → Entry := fun _ => crest325RLLRLLLLLRLLPage0
def crest325RLLRLLLLLRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLLRLLList crest325RLLRLLLLLRLLTree _ (by decide +kernel)
def crest325RLLRLLLLLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x77a3,0xafba,0xfac9,0x3188,123,0x63e1,0x34d1⟩,Move.read,
  (Bits.readTree 7 0xe61902b64186a000000186a0000000dd62289e0c6da30d400000030d40000000010e0249f0b1a612efa0a3b7186a000000186a00465a0ac20a4dc060960c350000000c3500261d075745b1602ec405dbcc000005dbcc118400022401e849404f80249f1631b178860dde4176490000017649060740a1ec61a80380f061a800000061a8023d64002280155cd6c521869f1006e1342c000001342c063f90c35861a804107447534000004753415e703284186a0109d2113a600000113a605e800008a004016501400043235d21c61a7c433e03673c000003673c06d88365d186a0110460b660000000b660002cb0008a0039fb5deb461a80460a0285e000000285e0000000022800dbb9407d800f425410600124f97d82186a011f3408f4c0000008f4c000000f9c861a804aa881ef8c000001ef8c000000022800aae562e58c3500969502d148000002d14800000004580124fac643186a013945041db00000041db0000008c1e30d402779605b2c0000005b2c000000011600249eb14ec61a80506d4064a000000064a00000022bf0c3500a28b80631000000063100000049d8186a014f62009f200000004bb000000008b00030d5014200061a501f9000c355036700186a5058a0030d450b3a0061a850d5900c3505)⟩
def crest325RLLRLLLLLRLRList : ℕ → Entry := fun _ => crest325RLLRLLLLLRLRPage0
def crest325RLLRLLLLLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLLRLRList crest325RLLRLLLLLRLRTree _ (by decide +kernel)
theorem crest325RLLRLLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLLRLR
def crest325RLLRLLLLLRRPage0 : Entry := .page
  ⟨⟨1,0,0x7cdd,0xa583,0xdb17,0x2bec,0,0x6718,0x3287⟩,Move.read,
  (Bits.readTree 8 0x620f023c00c350000000c350000000587081e3033de8c350000000c350000000004400927c2f3d08f8b05cf80c350000000c3500225504a7453fc426b9861a800000061a800fe8433482c62c173b830bfe0000030bfe0c0f20011200f424a027c0124f8bdf817f150e2a71837e000001837e078500970061a8041748542940000054294245e42aa6186a01050b127f400000127f4068ee0b0a861a80427ac4536c000004536c18e600022801005940500010c8d6de1186a010dd10e3e2000000e3e202c930c1b461a8043ae0351c800000351c8088743155186a010f9f0bdf2000000bdf200fab0008a003874501400039fb5c96c61a80442e02b37c000002b37c007f4340e186a01106b0ab9c000000ab9c004970008a0035675d0bc61a8045b8c27dfc0000027dfc000000022800cf85407d800dbb94106000f425418e80124f9759b186a011f2908f640000008f64000000ef3861a8049b1c1f28c000001f28c000000022800aae560648c3500965002cea0000002cea000000004580124fac13c186a0138ef041c500000041c500000081d630d40279a805c000000005c00000000011600249eb00bc61a8050b4406498000000649800000203a8c3500a30f0062f000000062f0000004189186a014e9f007db0000000451000000008b00030d5014200061a501f9000c355036700186a5058a0030d450ca50061a850ec300c3505)⟩
def crest325RLLRLLLLLRRList : ℕ → Entry := fun _ => crest325RLLRLLLLLRRPage0
def crest325RLLRLLLLLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLLRRList crest325RLLRLLLLLRRTree _ (by decide +kernel)
theorem crest325RLLRLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLLRR
theorem crest325RLLRLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLLR
def crest325RLLRLLLLRLPage0 : Entry := .page
  ⟨⟨1,0x38a4,0x177e,0x10faa,0x1898f,0x1dbf,0,0x77f3,0x3eec⟩,Move.read,
  (Bits.readTree 8 0x718f00000186a000000186a0000000c65e00000186a000000186a0000000dd3500000186a000000186a00000000078013d625011c0155cc58f24008a68c350000000c350000000003c80927c2db626b08173002fc1e000002fc1e0abe0135c565b42b4ec603b800000603b818eec0021c0249f164b05dab8342985cb08000005cb0821a48378461a803eaec5c978000005c9782da20227630d402259a1e73a000001e73a097b4121b186a01175a0cc20000000cc200223d000890039fb599b0c35008d7c85d700000005d7000b8604ee861a80460a82c1ec000002c1ec045e00022400d59d689230d4022b3614e080000014e080191214ef186a0116af09fa10000009fa1008de0008900325a5013e0033e1502a80036ee50412003d09504c600493e5ac80c3500893784a800000004a80000430596c61a8045b68243200000024320000000022400bd356e1c30d40229b01130800000113080000000112005b8cb8e9186a011c84081a600000081a6000000d840c3500915883ccd0000003ccd00000000448013d62809f00155caf11061a74454d019a140000019a14000002352186a012376059bd00000059bd000000008a001e845013f00249f5b24461a804aa6c121e800000121e8000003831186a011bff02f7e0000002f7e000000008a00124f5e15461a8048988060000000006000000003866186a01339700c0b0000000c0b000000e1b461a804efd0018200000001820000003873186a014b67002eb00000001b1000000008a0001865014000030d501f600061a502ac000c355041800186a5090c0030d450eb20061a85101700c3505)⟩
def crest325RLLRLLLLRLPage1 : Entry := .page
  ⟨⟨1,0x4650,0x422,0x12372,0x18cab,0x193f,8,0x7e1b,0x3ce3⟩,Move.read,
  (Bits.readTree 8 0x1cdb80000061a800000061a80000002e6d80000061a800000061a8000000331cc0000061a800000061a8000000001e004f5894047005573161cbc08f3030d400000030d40002c6000f20249f0b584cd6c61a8061a800000061a801389c27053a6c31f8c617fc00000617fc254a4002100249f1701170540ee5f183e300000183e30a9170bbe30d401d2e02ce92000002ce92129461d5c61a8046abc3c878000003c878112d420dc61a80434ac30c680000030c6807f48228461a8040f8c2bfb8000002bfb805ad00022000cf85404f000dbb9407bc00f42540a880124f96468618343f58c25f640000025f64017c82714617e83f994228640000022864001000022000b7196a78618f041374206080000020608000002e2461a3c3fcd81e3e8000001e3e80000000220009eb1404f000aae5719c61998418fc1aa20000001aa20000003e0061a804e8ec1699c000001699c0000000220007a11404f000927d66de30d402640208b260000008b260000019eb186a01222d031210000003121000000008900124f599c46198841a640650c000000650c000002f23186a0117f400c0f0000000c0f000000bca061a80509240182c000000182c000002e63186a016c29002e100000001af000000008a0001865014000030d501f600061a502ac000c355041600186a5084e0030d450bce0061a850d2d00c3505)⟩
def crest325RLLRLLLLRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLLLRLPage1)
    [crest325RLLRLLLLRLPage0]
def crest325RLLRLLLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
theorem crest325RLLRLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLRLLLLRLList crest325RLLRLLLLRLTree _ (by decide +kernel)
def crest325RLLRLLLLRRLLLPage0 : Entry := .page
  ⟨⟨1,0,0x7771,0xb64e,0xfa4f,0x2d7a,0x9b0,0x6dba,0x349e⟩,Move.read,
  (Bits.readTree 9 0x1d314043c030d400000030d40000001a81160805f07186a000000186a0016c0000850124f8582389692850870c350000000c35002dee0520c514203432061a800000061a8013a80361a2ca181702830c520000030c520c0d80011200f424a027c0124f8b1af8bc5585e180c26e000000c26e038ed84b5a305b41b68430d400000030d40130920011400aae6b4280c3500803e0b5e6800000b5e6850ef0566a30d4020d2427888000002788813eec00114008646b8680c350084530936f800000936f8435d063b430d402165e211f600000211f60b84c00114007704b96f0c35008621071c500000071c5014df068aa30d40219c01be78000001be78050a41a708c350086d206cab8000006cab8128a80045001bd8a80a0001c3a280fb001cfdaeac030d4021c3e19f900000019f9003c8a1ade0c3500878706222000000622200ab300045001b152ec9a30d40220a4182940000018294029821b6b0c350088bd85e300000005e300091500045001a52280a0001ab3aef8630d4021f8c162000000016200011541c4d0c350088008574c000000574c004310004500198eaf0ea30d402268c1449e000001449e00000001140064b4a03ec0067c2a099c006ddca10b8007a12a139000927cbc9a8c35008bb704cee0000004cee000000789a30d40236d81222600000122260000000114005b8cbf0d0c350091ef03f358000003f35800000004500155cafeaa30d4025b260df7c000000df7c0000010e4861a804b8e015c8c0000015c8c000000022c007a114050400927d61be0c350098f18218980000021898000004338186a0134f102eae0000002eae000000008b00124f586b630d4027418045aa00000045aa0000010d1c61a804e87005e800000005e80000000022c00249d61700c35009dd780631000000063100000043c2186a0143bb00864000000049c000000008b00030d5014200061a502b0000c355041e00186a507ad0030d45130d0061a85152c00c3505)⟩
def crest325RLLRLLLLRRLLLList : ℕ → Entry := fun _ => crest325RLLRLLLLRRLLLPage0
def crest325RLLRLLLLRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLRRLLLList crest325RLLRLLLLRRLLLTree _ (by decide +kernel)
def crest325RLLRLLLLRRLLRPage0 : Entry := .page
  ⟨⟨1,0x7d00,9,0x12153,0x1a000,0x21d0,0,0x7797,0x46b2⟩,Move.read,
  (Bits.readTree 10 0x33eb000000c350000000c3500000005dd7800000c350000000c3500000006727800000c350000000c350000000003c009eb12808e00aae62c4bf00b50861a800000061a8000000001e40493e178c26ce00000030d400000030d4009c4012e0a5c809f850c350000000c35005d630004300493e2d0116fed08e9b186a000000186a00acfb080f1868a0ccfa186a000000186a00b342098c186a0121ba0f7bd000000f7bd042d40aa6186a012e730ce6b000000ce6b028820b4f186a01299f0baf8000000baf8019e70b9e186a01162f0b17f000000b17f014b50008800325a5013c0033e1501f00036ee502a4003d095035800493e5c04186a0130e80a955000000a95500e790c33186a01162f0a534000000a53400c56000880030105c64186a010fe80a14e000000a14e00a6b0c99186a0121ba09d830000009d830089300088002e895013c002f4d5ccf186a011980099e800000099e8006e90d08186a0116fd0966500000096650055000088002d025d3e1866811ad30903e000000903e000000d7d1867b104bc08dff0000008dff0000000088002b7c5013c002c3f502a4002dc65dc01868d11ad308bbf0000008bbf000000e041869f1035f0897d000000897d00000000880029f55e58186a014f6d087630000008763000000eab186a014b58085300000008530000000008800286f5013c0029325ece186a014590080970000008097000000fb5186a0156d107e770000007e770000008128c3500aad103e6e0000003e6e00000000448012b12809e801312a80f88013d62826080155cac24061a80579901eb7c000001eb7c0000021d630d402b7000f046000000f04600000001120047b6b141186a0164c50751a000000751a0000008ce0c3500aeac839188000003918800000004480112a2809f00118c2c81461a8057ed01be18000001be180000024f030d402cec00d9fe000000d9fe000000011200419ab2d9186a0148e806a140000006a140000009ab0c3500b3b0033b480000033b48000000044800fa3a809f001005281540010c8acf1461a8059910191bc00000191bc00000289c30d402a4b40c424000000c4240000000112003b80b46c186a0165b505bdc0000005bdc0000000089001cfd5ac48c3500b33802b460000002b460000005b5061a8059d80146a800000146a800000002240067c1404f8006ddd40d74007a114241400927d705c30d4029c7e097840000009784000001bc2186a014e0f042900000004290000000008900155c5821461a80509700e634000000e6340000027111866913af302f040000002f04000000008a000f425014000124f5c3306186c408f808f4c0000008f4c000003549185fc0ebdb018310000001831000000008a0009275d56c61954418800486c000000486c00000355a186491044100c260000000c26000000008a0004935d780618e8418800173c000000173c0000035eb1866110620002e600000002e6000000d798619d040be8005c800000005c80000033361869610441000b70000000069000000008a000061501400000c3501f6000186502ac00030d5041800061a50584000c355085a00186a51c180030d45204f0061a8521b200c3505)⟩
def crest325RLLRLLLLRRLLRList : ℕ → Entry := fun _ => crest325RLLRLLLLRRLLRPage0
def crest325RLLRLLLLRRLLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLRRLLRList crest325RLLRLLLLRRLLRTree _ (by decide +kernel)
theorem crest325RLLRLLLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x3e9f4,0x40646),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRLLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x40646 = ![(0xde2,0xe7b),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRLLR
def crest325RLLRLLLLRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x7326,0x958a,0xbfa2,0x2f33,0,0x6685,0x3d0c⟩,Move.read,
  (Bits.readTree 10 0x3b67049908c350000000c3500000006b00d0950681617e720000017e72022df000870124f85db510c310b0b717cbd0000017cbd039800a470a335869738c350000000c35002dbc0004480493e2c2542f73019f1a2fa9a000002fa9a125ac12a70c3500848d099bc00000099bc049f285dbc30d40211b61fe5a000001fe5a0e37019188c350083ca0701800000070180220b8666230d40215ae1ac96000001ac9606ac8001140070e8a02800073f6ba630c350085390664900000066490167d06a1430d402180e18722000001872204ce000114006c54bae08c34f885c405d2a0000005d2a00fac06db030d40217d2181a200000181a204e001ba38c3500856405bfb0000005bfb00f7e00045001a21280a0001a52280fb001ab3aeec830d40217f016b020000016b0203b8c1c320c3500850505bbc0000005bbc01087000450019bfaeefa30d4021aee14bc80000014bc801f321bd58c35008718050f100000050f1006370004500195da80a000198eaf07630d4021a1e1389e000001389e010a41c4c0c3500874904a370000004a37000ef000450018cba80a000192d2820c0019f0a83d3001b77284e4001e84a853f00249f2f12e30d402236411cf20000011cf2000001d0a8c350089b20452b000000452b00000000450017a6af57c30d4022f6a103de00000103de0000000114005b8cbebb8c35008de8838878000003887800000004500155cac461186a0126b405f700000005f70000000889630d402662009c980000009c980000000116003d08a028400493eb10c461a804de640f16c000000f16c0000021e38c35009eb88154f000000154f0000000045800927ac3fc186a01435501f9c0000001f9c00000087d230d402889402ae20000002ae2000000011600124eb0e2461a8051af002ce40000002ce40000021e10c3500a404802c180000002c180000044a7186a014c3a003c6000000020b000000008b0001865014200030d501f900061a50367000c35504d500186a5091b0030d45147b0061a8515e400c3505)⟩
def crest325RLLRLLLLRRLRList : ℕ → Entry := fun _ => crest325RLLRLLLLRRLRPage0
def crest325RLLRLLLLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLRRLRList crest325RLLRLLLLRRLRTree _ (by decide +kernel)
theorem crest325RLLRLLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRLR
def crest325RLLRLLLLRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0x7fc1,0xafd2,0xe0e2,0x2cc5,0xe5a,0x6d84,0x343f⟩,Move.read,
  (Bits.readTree 8 0x1c7dc04b3830d400000030d400000011a88941031f98c350000000c350003970004300927c2c2304aeb827cf861a800000061a80144d429d428570197a230d400000030d4009d401aba161a70c206186a000000186a005f2400089007a125013e00927c584085ff4c34b6060fb40000060fb41dd98265e186a0109b51682200000168220c07a0c1e461a8042cb0443e800000443e8187e83341186a010b850e8a9000000e8a902cbe0d06c61a80434803606c000003606c08cb00022800e1d14050000e7ed7534186a010e420ca4e000000ca4e01aac0d8e061a8043ef82e928000002e92803d640022800d59d7670186a0113b50a2e5000000a2e5000000008a0033e1501f60036ee50418003d09504ce00493e5e55461a8045bb0269040000026904000003c6f186a011ac7091620000009162000000008a002dc65fbf061a80480bc1fde0000001fde0000000022800aae561b58c3500952d02eaa8000002eaa800000004580124fac3fa186a01358f043e900000043e9000000876a30d402711205e640000005e64000000011600249eb0be861a804f41c0668400000066840000021b20c35009f838063b800000063b8000004460186a0146f6008d400000004ce000000008b00030d5014200061a501f9000c355036700186a506400030d450bf00061a850e0f00c3505)⟩
def crest325RLLRLLLLRRRLLList : ℕ → Entry := fun _ => crest325RLLRLLLLRRRLLPage0
def crest325RLLRLLLLRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x40646),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLRRRLLList crest325RLLRLLLLRRRLLTree _ (by decide +kernel)
def crest325RLLRLLLLRRRLRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x13ee,0x110f8,0x17dbe,0x2168,0,0x6e8c,0x447c⟩,Move.read,
  (Bits.readTree 10 0x3204000000c350000000c35000000068e7000000c350000000c350000000003c00aae62c79c8035cc61a800000061a8000000001e40493e177b1353a070011813f000001813f075300ae62a52012d5830a6e0000030a6e129160010e0124f8b5702d9e8148e22e9b8000002e9b8128e01a2e2fc0c1b1302fa3c000002fa3c110ca0011000aae6befc30d401f15c304e200000304e21969213f2186a012abf139af00000139af0afec0a1c0c350091d38718d800000718d8245400044801cfdad77c61a80494483427000000342700c0e42c2830d4024fea16efa0000016efa02ed400112006aceb6c9186a0129020af67000000af67011770bbb0c3500948a059ee00000059ee00c118004480198eadd5861a80497c428d740000028d74024bc2f5230d402480413d240000013d2400c5e0011200632ea027c0064b4a05500067c2a0824006ddca0af8007a12a0c6000927cb80c186a0123a309abc0000009abc003270c1d8c3500918104c530000004c53000f8800448018392e15461a8047c84254180000025418000000022400c041715630d4023ac21225000000122500000000112005e9ab99e186a0121bb08d180000008d18000000d500c350092d7844810000004481000000004480161fa809f0016e32eda061a8048004204000000020400000003b7430d40249aa0f114000000f1140000000112004f58a027c005572b0320c350093e3037f300000037f3000000470230d40251be0ce2c000000ce2c0000000114004322b3388c35008d7b82b138000002b138000000045000f42280fb00124fae04630d4022e3a085300000008530000001e720c3500887c816a600000016a60000000045000927af9ae30d40236be02e880000002e88000001e740c35009664805d680000005d680000079e030d4026a9600bb00000000bb0000001e7a0c35009cbe00176800000017680000079ea30d4027726002ea00000002ea000001869113f5500002000000000000000000790000615012f0000c3501e50001865029b00030d5035100061a50407000c355057300186a50d3d0030d4515010061a85166600c3505)⟩
def crest325RLLRLLLLRRRLRList : ℕ → Entry := fun _ => crest325RLLRLLLLRRRLRPage0
def crest325RLLRLLLLRRRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLRRRLRList crest325RLLRLLLLRRRLRTree _ (by decide +kernel)
theorem crest325RLLRLLLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x40646 = ![(0xe7b,0xf14),(0x3e9f4,0x40646),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRRLL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] 1 0x40646 = ![(0xe7b,0xf14),(0x40646,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRRLR
def crest325RLLRLLLLRRRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,305,0x11ebc,0x18b7c,0x21af,0,0x75e7,0x490c⟩,Move.read,
  (Bits.readTree 9 0xcddc0000030d400000030d4000000174be0000030d400000030d400000019a040000030d400000030d4000000000f0027ac4a023802ab98b149c00de1186a000000186a000000000790124f85bc099fb0c3500c350000000c35002710073853d142a5c8618a800000618a82401c002140249f16008b8e5860730c333000000c33304f738679186a00f6e11735800000173580a1990f8630d4021b661e4b6000001e4b6088e8116c30d4022aa418e220000018e2204ba0128a30d4022eb216712000001671202d5c130c30d40223dc1544c000001544c0229e001100064b4a02780067c2a03e0006ddca0546007a12a06ac00927cb39e30d4021b101433e000001433e01952143a30d40206e8133240000013324010ac00110005e9ab4da30cbc1d9c211db80000011db80000a15b030d061f4d8114f000000114f0000000011000587ea0278005b8cb69a30d40217ec10c360000010c360000017ca30d4028c141044600000104460000000110005264b89a30d40297b60f682000000f6820000000110004f58a03e0005572bbde30d3e29b220ee0c000000ee0c000001d7230d4029bd80e5e0000000e5e00000000110004630bef030d4029d820dc76000000dc7600000102d186a015003068840000006884000000008900200a5013d00219158790c3500aafa831658000003165800000475461a8055f0017664000001766400000002240073f5640630d402aeca0a346000000a34600000001120036eea03e6003d08a098800493eb446186a0159f0047240000004724000000b978c3500af2581e738000001e738000000044800aae2e9c461a7c432280bbdc000000bbdc000000022400493d67da1864f11ebf0187a000000187a000000db0461a80417c402e400000002e400000036c5186a0173b8005c500000005c5000000db6c61a805cf8000b880000000b880000032ec186a0174ea0017000000000d2000000008a0000c350140000186501f600030d502ac00061a50362000c355058100186a50f5d0030d4513920061a8514f400c3505)⟩
def crest325RLLRLLLLRRRRList : ℕ → Entry := fun _ => crest325RLLRLLLLRRRRPage0
def crest325RLLRLLLLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLLRRRRList crest325RLLRLLLLRRRRTree _ (by decide +kernel)
theorem crest325RLLRLLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRRL
  · rw [show Tree.upper ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRRR
theorem crest325RLLRLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRRR
theorem crest325RLLRLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLRR
theorem crest325RLLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLLR
def crest325RLLRLLLRLLPage0 : Entry := .page
  ⟨⟨1,0,0x6b62,0xb90d,0x102f8,0x2cb5,0,0x6b71,0x32ff⟩,Move.read,
  (Bits.readTree 8 0xdab503482186a000000186a000000094e10f660648d186a000000186a000000000880124f85840096ef84ca38c350000000c3500234384f0c5253430e3861a800000061a80130e834e82c6b2189c430d400000030d400cb960011200f424a027c0124f8b14a0bcfd062f40c0fb000000c0fb03c9584be630d401c07630d400000030d40127b80011400aae6b4568c3500837889ddb0000009ddb0400505b7030d4020d9621200000002120008778181f0c350083898803d000000803d0231d0004500200b280a0002191ae57a30d4020efc1c414000001c41404e8e19968c350085eb066de00000066de00c0f80045001dc12e84e30d40219d2171ee00000171ee00d7e1aaa0c350087330576c000000576c0000000045001c3a280a0001cfdaec4c30d402249a14f3a0000014f3a000001c710c35008b2c84ff08000004ff080000000450019f0a80a0001b772820c001e84a831d00249f2f56c30d4023e16120f600000120f6000001071861a80497901ed50000001ed50000000022c00aae560a20c350095f382ceb8000002ceb800000004580124fac1b3186a013986041e500000041e500000082fe30d40277ba05b460000005b46000000011600249eb026861a80506e80655800000065580000020698c3500a29e80642800000064280000041d5186a014ec3007810000000437000000008b00030d5014200061a501f9000c355036700186a5058b0030d450d5d0061a850f7c00c3505)⟩
def crest325RLLRLLLRLLPage1 : Entry := .page
  ⟨⟨1,0,0x6c0e,0xb4a9,0xec2a,0x2c43,0,0x6983,0x3509⟩,Move.read,
  (Bits.readTree 7 0x63ae023b10c350000000c350000000582082830349b8c350000000c3500013f0004400927c2c1644b44423260617ac00000617ac0dc8422f02a128135a030d400000030d4007f4018f8162dd0cfce1848700000184870519700089007a125013e00927c586005e39030f145ff98000005ff981e3dc248d186a00ded1186a000000186a0091cb0008a00557359d1461a80406d84ddcc000004ddcc1e9142b74186a01073110e360000010e3604ab90b73061a8041e6c415c000000415c013e200022801005940500010c8d6f12186a010b6e0cce9000000cce901a370c35461a8043adc2b08c000002b08c000f80022800e7ed7333186a0112430a46e000000a46e000000d7b461a80455242735c000002735c000000022800cf854050000dbb940ab000f425413380124f97763186a011e8f08d7e0000008d7e000000f76861a80499c41eb6c000001eb6c000000022800aae560bf0c350092ea02bfe8000002bfe800000004580124fac1eb186a013356040a000000040a000000082f230d40270c805b680000005b68000000011600249eb034461a804f8280631800000063180000020878c3500a0e18061d000000061d000000421b186a014b09007720000000423000000008b00030d5014200061a501f9000c355036700186a5058a0030d450bf00061a850e0f00c3505)⟩
def crest325RLLRLLLRLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLLRLLPage1)
    [crest325RLLRLLLRLLPage0]
def crest325RLLRLLLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
theorem crest325RLLRLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4798)] :=
  cover _ crest325RLLRLLLRLLList crest325RLLRLLLRLLTree _ (by decide +kernel)
def crest325RLLRLLLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x96f0,0x71a0,0x899a,0x3434,0,0x58fd,0x3b04⟩,Move.read,
  (Bits.readTree 8 0x1905849100c350000000c3500000005a305dea043f88c07c800000c07c800000004400927c2cb6844488237485f884000005f88407a6c3248278061871430d400000030d400dcf0001120124f8b2b28c2e486c9b8b815800000b815837bc85af030d401fed028e4c0000028e4c1222c18b08c350082ec89440800000944083d44867de30d4020de421ac20000021ac20c2f40011400802ca0280008646baa40c350085b706735000000673500dd68706830d40218b6188be00000188be02bde1ca30c350086e205bf68000005bf68078400045001c3a280a0001cfdaf2bc30d402231e13df20000013df2000161e048c35008a6904b440000004b4400000000450019f0a80a0001b77281b1001e84a82c200249f2fcb630d402321410bf40000010bf4000001153861a8047eb41d018000001d018000000022c00aae564588c350095f482ab48000002ab4800000004580124fac93f186a01351103de80000003de800000091a030d4027312057820000005782000000011600249eb20e461a804fa7405e680000005e680000024480c3500a0a1005c400000005c400000049b9186a0147c7007b40000000424000000008b00030d5014200061a501f9000c355036700186a5058b0030d450bf10061a850d5b00c3505)⟩
def crest325RLLRLLLRLRList : ℕ → Entry := fun _ => crest325RLLRLLLRLRPage0
def crest325RLLRLLLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLRLRList crest325RLLRLLLRLRTree _ (by decide +kernel)
theorem crest325RLLRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLRLR
def crest325RLLRLLLRRLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x15dd,0x10d12,0x18b22,0x247d,78,0x74ec,0x465e⟩,Move.read,
  (Bits.readTree 8 0xcfd80000030d400000030d40000001a8700000030d400000030d4000000000f002ab98b20a10180d186a000000186a000000000790124f859ec2702e0dc7e3030a000003030a0ea601e54555cc26688616b000000616b0254140021c0249f177485c0642a43861a800000061a802b768210e302d41b2542d386000002d3860e7460011200aae6b3fb186a00d9c4186a000000186a00c7f90ad80c35008165891b500000091b503d4480044802191ae07061a80450483d168000003d168172c432e030d402305e18c100000018c1004226001120073f6bad1186a0116710afda000000afda011340e250c3500869e84ce98000004ce980000000448019f0a809f001b7728154001e84a820900249f2f7cc61a80426b822dec0000022dec00000217f1867112fd50809e000000809e000000008a002ab95a37861a804646c1ab50000001ab500000025b2186a0123fc053a400000053a4000000008a001e845014000249f5f1ac61818436500be84000000be840000020360c35008f4080baa0000000baa0000004086186a012ef900bad0000000bad000000812230d4026e0400bae0000000bae000001f04186a014a1e003dc000000023f00000000890001865014000030d501f700061a502ae000c355036400186a5063b0030d450be20061a850d4800c3505)⟩
def crest325RLLRLLLRRLPage1 : Entry := .page
  ⟨⟨1,0x55f0,156,0x11dda,0x184e5,0x2540,0,0x76b3,0x4c71⟩,Move.read,
  (Bits.readTree 7 0x633a00000186a000000186a0000000c56c00000186a000000186a000000000780155cc5884d804e20c350000000c350000000003c80927c2d882694230d4030d400000030d4009c401b38a7b6846408c33a800000c33a84c288004300493e2e191724a0c65a1869600000186960aa5e09041869e0ddc016b7a0000016b7a0a7f90b0f186a00fa810e994000000e99403d610c2e184f70f91a0a2ec000000a2ec0006f000880036ee5013c003d09501f000493e5dd9185b20e3010918700000091870000508038c31987534040220000004022000000004480155cacbc861a804e2181bbc4000001bbc4000002d6430d3e240f20ae58000060ae580000000112003d08a027c00493ebcb8186a01295d046f100000046f100000099546194c3fd5c0c6e0000000c6e0000000022800493d799f1856910f44017020000001702000000e9146185441f6c02db80000002db8000003985186a016bee0054b000000031e000000008a00030d5014000061a501f6000c355036100186a506340030d4509030061a850a6700c3505)⟩
def crest325RLLRLLLRRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLLRRLPage1)
    [crest325RLLRLLLRRLPage0]
def crest325RLLRLLLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
theorem crest325RLLRLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4798)] :=
  cover _ crest325RLLRLLLRRLList crest325RLLRLLLRRLTree _ (by decide +kernel)
def crest325RLLRLLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x8104,0x7fd9,0x9ada,0x3a97,0,0x5bfb,0x463b⟩,Move.read,
  (Bits.readTree 8 0x8d5c1439630b3c0000030b3c000001c7c370781aa685d8e4000005d8e4064000021c0493e172a0222001010230d400000030d400a8c01bd51470c0bb81185dd00000185dd062730008900927c59fb85de64374a861a800000061a802ac0c2f0f186a0109141802400000180240dc2e0cf7061a8042c6c4cf90000004cf9025c8c00228010c8d7a1e186a0109461072e000001072e076090f72461a8041ba4386a800000386a80ce983f17186a0109ba0cd26000000cd26028d10008a003874501400039fb5802a30d40216221700c000001700c02f521071861a8042c5c2b060000002b060042240022c00d59d60d50c350087d40497a800000497a80000000458019f0a80fc801b772820d801e84a82c380249f2c4cf186a01133008ab10000008ab100000090cc30d4022d20104ac00000104ac0000000116005b8cb278461a8047e301c4ac000001c4ac000000022c00aae5676a0c35009469829450000002945000000004580124facf2d186a01342603cfd0000003cfd0000009de630d4026fee054b000000054b0000000011600249eb397461a804f3dc05b5c0000005b5c00000276d0c3500a03d8061700000005d58000004fb5186a0146e70072300000003e7000000008b00030d5014200061a501f9000c355036700186a506430030d450cac0061a850e1600c3505)⟩
def crest325RLLRLLLRRRList : ℕ → Entry := fun _ => crest325RLLRLLLRRRPage0
def crest325RLLRLLLRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLLRRRList crest325RLLRLLLRRRTree _ (by decide +kernel)
theorem crest325RLLRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLRRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLRRR
theorem crest325RLLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xde2,0xf14),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLRR
theorem crest325RLLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLLR
def crest325RLLRLLRLLLPage0 : Entry := .page
  ⟨⟨1,0,0x74b8,0xbcfa,0xe424,0x208b,0xd88,0x7240,0x2d01⟩,Move.read,
  (Bits.readTree 8 0x783f805cd8c350000000c3500000004a8436fc187f461a800000061a8000000002140493e16c644af4026aec61a800000061a800df643c3c53ae024b5061a800000061a800fe8024e42bacc187ae30d400000030d400baf40011200f424a027a0124f8b7a2175c50d84b180f700000180f604f100dc70c35006f190c350000000c3500367e80044802ab9af65461a80400504f988000004f988163903ef830d4021658206da00000206da0617c00112008646b17b8c350086c2872dd00000072dd010ce84bda30d40219541de16000001de1605ab212d90c350087e18647e800000647e808db80045001c3a280a0001cfdacc9a30d40221a8168c400000168c4006d413a10c350089080562400000056240000080045001ab3acf8030d4022b7214676000001467600000001140067c2a03ec006ddca0830007a12a0b0400927cb4ee0c35008cb004d068000004d06800000585030d4023acc1217800000121780000000114005b8cb73f8c35009060040138000004013800000004500155cae93230d40253e20da7e000000da7e000001c438c350097d082d440000002d440000000045000f42280a000124faf06630d4026c1008dfe0000008dfe000001bf88c35009db5018ac00000018ac0000000045000927af05a30d4028602049360000004936000001c010c3500a1ea00c810000000c810000000045000493aee8430d4028cde01aee0000001aee000001bb50c3500a40b8035500000003550000004b9c186a015007006820000000105000000008b0001865014100030d501f700061a50363000c35504cf00186a5085d0030d450f750061a85119200c3505)⟩
def crest325RLLRLLRLLLPage1 : Entry := .page
  ⟨⟨1,0,0x8434,0xb446,0xcae3,0x1f87,0x142d,0x7215,0x2a77⟩,Move.read,
  (Bits.readTree 8 0x3dea00254861a800000061a800000021f520ba0830d400000030d4000000000f20249f0b76425530139c430d400000030d40064f61f1c286bc167c830d400000030d400984613cd15df10c08e186a000000186a005c1a00089007a125013d00927c5c470bfb006ec00c0be800000c0be82bf387d7c61a80408a85dba0000005dba02780821ee186991098513c660000013c66081810008a00432359bc461a80431e04735c000004735c138802741186a010c630f106000000f1060293e0008a003b8259f9061a80435ec3738000000373800736c28bc186a010de50cafd000000cafd0119f0008a003874501400039fb5a5bc61a8043f642ed58000002ed5801f7c2b5f1869e10e820c3cc000000c3cc013ed0008a0035675ac5861a8044f20296ac00000296ac000000022800cf85407d800dbb94133800f425418e40124f96d89186a01168f09c480000009c48000000c0ac61a80467c824b100000024b10000000022800b7197257186a011f53081aa00000081aa000000008a002ab95df5861a804aa20181880000018188000000022800927d78fa186a013869047240000004724000000e16c61a804f6300cac4000000cac4000000022800493d777a186a0143c901bc00000001bc0000000df5061a8051ba0036740000003674000003929186a0150120090c00000004f4000000008a00030d5014000061a501f6000c355036200186a5063a0030d450d540061a850f7100c3505)⟩
def crest325RLLRLLRLLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLRLLLPage1)
    [crest325RLLRLLRLLLPage0]
def crest325RLLRLLRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
theorem crest325RLLRLLRLLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLRLLRLLLList crest325RLLRLLRLLLTree _ (by decide +kernel)
def crest325RLLRLLRLLRPage0 : Entry := .page
  ⟨⟨1,0,0x8d38,0x9c92,0xb93c,0x2ad7,0xbcc,0x634d,0x3367⟩,Move.read,
  (Bits.readTree 8 0x645a81cdc0c350000000c350000000437880d2030820c350000000c350000000004400927c2c0c04ad14230d061a800000061a80089d82578272ca19bd830d400000030d4008560171a15eac0d17f1797f000001797f03d8600089007a125013e00927c5e450bf2d8702f0bfdd000000bfdd03216848ea30d401f7ea30d400000030d4018294132b8c3500850d88e380000008e3802bad00045002191ad48030d40218961d6fa000001d6fa0658416498c35008746072bf80000072bf8192185afe30d4021da61a3ae000001a3ae04b96001140070e8a02800073f6b71c8c3500884e05f030000005f0300ae905eac30d40221cc156c800000156c800c1c00114006aceb8000c350089e784f8c0000004f8c00000000450019f0a80fb001b772820c001e84a82c200249f2e50230d4022e0c12d540000012d54000001aa78c35008d1f84707800000470780000000450016e32ee9630d40241480fd14000000fd140000000114005572bfc30c3500915f02ddc0000002ddc000000004500124fac273186a012c3804293000000429300000083e630d402644805e460000005e46000000011600249eb055061a804e18c0656c000000656c0000020f50c35009e45806ea800000068a80000042f0186a0142ff0085f0000000478000000008b00030d5014200061a501f9000c355036700186a5063f0030d450ca40061a850ec300c3505)⟩
def crest325RLLRLLRLLRPage1 : Entry := .page
  ⟨⟨1,0,0x8e23,0xa0b6,0xb900,0x2e62,0xc93,0x6277,0x3466⟩,Move.read,
  (Bits.readTree 7 0x1c75e01bb230d400000030d400000010a160436e186a000000186a0000000f7b120c405e26186a000000186a0000000008800f4245012d0124f858b0896a884a2d0c350000000c3500140f05cdc51d202a85461a800000061a8011510351a2b7fc1864630d400000030d400d1220011200f424a027c0124f8b0420c16506bc28c043800000c043833a304fe830d401ff762deae000002deae15624156d8c35008559891ff80000091ff8322d00045002191adef430d4021b501ec38000001ec380711818a40c350087db067a100000067a100e7f80045001cfdae6d630d4022314159240000015924002e21aff0c35008a5305187800000518780000000450019f0a80a0001b7728156001e84a820c00249f2efbe30d4023544127140000012714000001f3e8c3500906683fea8000003fea800000004500155cac5f1186a01274505cb80000005cb8000000008b00249f589d630d4026a7e068c800000068c8000001157061a804f544066d800000066d80000022e18c3500a04c8066c000000065b00000046fd186a01480b00873000000048a000000008b00030d5014200061a501f9000c35502b000186a504d30030d4509cd0061a850bec00c3505)⟩
def crest325RLLRLLRLLRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLRLLRPage1)
    [crest325RLLRLLRLLRPage0]
def crest325RLLRLLRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
theorem crest325RLLRLLRLLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLRLLRList crest325RLLRLLRLLRTree _ (by decide +kernel)
theorem crest325RLLRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRLLR
def crest325RLLRLLRLRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x8b0,0x11fd1,0x176c6,0x194e,1,0x74c8,0x3caa⟩,Move.read,
  (Bits.readTree 9 0x6e2400000186a000000186a0000000c5a900000186a000000186a000000000780155cc58960011478c350000000c350000000003c80927c2d08986c02de90c108000000c108036b0069453a5827d586147c000006147c24aa0002140249f16630b95a859160bdef800000bdef04c1284468c3500717b8b0c6000000b0c6049f6056f0c3500866d07acd0000007acd0287d06260c3500881786179000000617901138066f8c350083e085765000000576500c29000440019f0a809e001b77280f8001e84a815200249f2ec20c35007e2604e360000004e360077e07390c30087e8c843b400000043b400000800440016e32fa50c2f407bff83c128000003c12800000004400155cac910618f43fd3019e000000019e00000002ce630d40210660af28000000af280000000112003d08a027c00493ebcdc186a0119f9046650000004665000000996061a80449840c66c000000c66c000000022800493d71c1186a00fb7a017f500000017f5000000c75061a80481380301400000030140000031db186a013364006050000000605000000c78861a804f49400c0c0000000c0c0000031c5186a014feb0017200000000d7000000008a0000c350140000186501f600030d502ac00061a50362000c35504cd00186a508530030d450bd60061a850d3700c3505)⟩
def crest325RLLRLLRLRLPage1 : Entry := .page
  ⟨⟨1,0,0x6236,0xd426,0xe9e8,0x2168,0x1ca8,0x7682,0x350c⟩,Move.read,
  (Bits.readTree 8 0x372bc0000061a800000061a80000002390e0257e30d400000030d400000015d8923c02dcc0c350000000c3500000000043007a122809580927c2d188968104d868c350000000c35001b1486748a78405ef90c350000000c35002c090004400493e2d2ec5ec8c34ca058f140000058f1413db8321630d402010c2f29e000002f29e1657e1eaf186a010a3312ff60000012ff608bba080fc61a80429a4391f000000391f00a4e80022800e7ed6235186a010b630d553000000d5530204908a5461a804356030920000003092004c980022800d59d6358186a010dfb0b392000000b3920096308fbc61a8043ff0297880000029788000900022800c9694050000cf8540ab000dbb94105c00f425413300124f964c1186a01112009cb30000009cb30000009b7061a804519024d240000024d24000000022800b7196849186a011a130822d000000822d000000008a002ab95b78c61a80483001baec000001baec000002bf5186a0135e405eb90000005eb9000000008a001e845014000249f5ecb061a804c3c81234c000001234c000003aee186a01371a032720000003272000000008a00124f5e84c61a804fbe406e000000006e00000003a52186a01440900d9f0000000d9f000000e9e861a80518bc01b040000001b04000003b6e186a014c0e004170000000246000000008a0001865014000030d501f600061a502ac000c355041800186a507a60030d450d530061a850ebb00c3505)⟩
def crest325RLLRLLRLRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLRLRLPage1)
    [crest325RLLRLLRLRLPage0]
def crest325RLLRLLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
theorem crest325RLLRLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLRLLRLRLList crest325RLLRLLRLRLTree _ (by decide +kernel)
def crest325RLLRLLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x6a42,0xa557,0xc005,0x294b,0x440,0x6b71,0x3b19⟩,Move.read,
  (Bits.readTree 8 0x22cb42056861a800000061a80000002bd0711d832c28beed800000beed80fa00004380927c2e0c0955b0371f0b9fc000000b9fc01ef0045d85040830af061a800000061a801db34002240249f176062f05c1a2302b850000002b8500f8d01f27186a0105db13f8b0000013f8b0963209b6861a804253042b0c0000042b0c1eb3028ca186a010a650ccbc000000ccbc028fc0008a0039fb5ac5861a8042e2c2fab4000002fab4082382bcf186a0110d50c793000000c793030c60008a0035675b3b861a8043c802ac30000002ac30051682dd3186a011032098da00000098da003b00008a00325a501400033e1502ac0036ee50418003d09504cd00493e5b8fc61a804510c23978000002397800000309b186a0118860868c000000868c000000008a002dc65c6dc61a804853c1db58000001db58000000022800aae57813186a012921064c400000064c4000000feec61a804c4c81487400000148740000000228007a114050000927d7f65186a0139b5040950000004095000000fd2861a804fa700b16c000000b16c000000022800493d7fa5186a0146070208a000000208a000000fd8c61a8051d74059b000000059b0000000022800249d7eea186a014a4300bd10000000bd1000000fc6061a8053014017540000001754000003ff9186a0150fd003bb000000020b000000008a0001865014000030d501f600061a50362000c35504ce00186a5085c0030d450e0a0061a850f7300c3505)⟩
def crest325RLLRLLRLRRPage1 : Entry := .page
  ⟨⟨1,0,0x7dee,0x98dc,0x9f0a,0x2b22,0xdad,0x6914,0x3b22⟩,Move.read,
  (Bits.readTree 8 0x211781c1c861a800000061a80000003b50d9ba07a9c182360000018236012c0000860124f85f2e11aaa07fba17ebb0000017ebb03322099c8a30005e460c12f800000c12f82ac68004480493e2f5e85e2a4348bc5d324000005d32420a3c214f186a01069c1497e000001497e099120a6d861a80421d8431f800000431f81d0882beb186a0109fb0dd66000000dd66036fc0008a0039fb5b59861a80433f02fa1c000002fa1c08f84302e186a010ee20b982000000b982023900c4cc61a8043ecc299d400000299d4049a00022800c9694050000cf85407d800dbb940d8800f425410600124f971e1186a01115308fdb0000008fdb000330d00861a8045ad821e300000021e30000000022800b7197695186a011a32078850000007885000000008a002ab95f70061a80483cc1980000000198000000021d20c350096538297e000000297e0000000045800f42280a080124fac34f186a013405041120000004112000000860a30d40273ea05a900000005a90000000011600249eb098c61a80503040615800000061580000021628c3500a20c805f280000005f2800000440d186a014cc0008330000000464000000008b00030d5014200061a501f9000c355036700186a506f60030d450bef0061a850d5800c3505)⟩
def crest325RLLRLLRLRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLRLRRPage1)
    [crest325RLLRLLRLRRPage0]
def crest325RLLRLLRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
theorem crest325RLLRLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRLLRLRRList crest325RLLRLLRLRRTree _ (by decide +kernel)
theorem crest325RLLRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRLRR
theorem crest325RLLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRLR
def crest325RLLRLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0x71c1,0xad58,0xd474,0x2c17,16,0x67cc,0x34c0⟩,Move.read,
  (Bits.readTree 8 0x168e80b0b430d400000030d400000016661f6b20dae030d400000030d4001948001100249f0b011123e30a30b186a000000186a00419508f08a7b604cbc8c350000000c35001fd206e08594dc2c1fc61a800000061a8018d900022401e849404f80249f160761749f0db35183dc00000183dc0790d094ec61a803813461a800000061a8025ca0002280155cd686a186a01000414468000001446808ea10b40c61a8040f3040fc80000040fc80f5302f5a186a0106a010da20000010da2053540c20461a8041f303ddc8000003ddc80de800022800fa3d40500010059407d8010c8d71371869f108fb0d884000000d884019630c88861a8042c44333880000033388048080022800ee0972f4186a010c910b807000000b807000db0d0e061a80437d42cdac000002cdac000000022800e1d14050000e7ed74db186a01125a0abf0000000abf0000000de3c61a8045798290280000029028000000022800cf854050000dbb94106000f42541bc00124f9790f186a011e5b0929a000000929a000000fe9061a80494a41edb8000001edb8000000022800aae560b78c350095d502d740000002d74000000004580124fac21c186a0138510418c000000418c00000083c230d40276da05af00000005af0000000011600249eb029861a805041c0677800000067780000020670c3500a23a80670000000067000000041bb186a014d45007430000000426000000008b00030d5014200061a501f9000c355036700186a5058a0030d450e120061a85103100c3505)⟩
def crest325RLLRLLRRLPage1 : Entry := .page
  ⟨⟨1,0,0x8ad4,0x7d90,0x8b13,0x3210,28,0x5811,0x3dd4⟩,Move.read,
  (Bits.readTree 7 0x75221301c30d400000030d400000010a219ef20e9ac2f792000002f79200000001100249f0bc0e1ff64182922fc2e003de2fc2e0655a178e1458b0b8b11865d000001865d05c4a0008900927c584f460a003766857fbc0000057fbc17d8c27ea186a01053413d020000013d0207e940ae8861a804284041b580000041b5812fc800228010c8d703e186a010b0b0d8a3000000d8a3025290c76861a80437e42dc10000002dc1002fc80022800e7ed72c8186a01136b098f200000098f2000000008a0036ee501f6003d095036200493e5de9861a804682021e740000021e74000003d6d186a0121b9075c100000075c1000000008a002ab95881c30d40254320ab3e000000ab3e000000011600493eb1a7061a804dfe80c0d8000000c0d80000023830c3500a00a80bd60000000bd60000004887186a014fc100f6b0000000858000000008b00061a50142000c35501f900186a5041c0030d4508600061a8509c900c3505)⟩
def crest325RLLRLLRRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLRRLPage1)
    [crest325RLLRLLRRLPage0]
def crest325RLLRLLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010047984)
theorem crest325RLLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] :=
  cover _ crest325RLLRLLRRLList crest325RLLRLLRRLTree _ (by decide +kernel)
def crest325RLLRLLRRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,34,0x1205d,0x17429,0x21ce,0,0x7d70,0x489d⟩,Move.read,
  (Bits.readTree 8 0xc97e0000030d400000030d400000018aa40000030d400000030d4000000000f002ab98b10d4009c4186a000000186a000000000790124f858b04ccf00000061a800000061a80138802d514e9b0735a186a000000186a0095b40008600927c5b1e2e350190c030d400000030d4015820113430d401be722df44000002df4415970153c30d401e9fc1bc58000001bc580495c180630d40227b4179f000000179f001f94197830d401d69a157c200000157c200b26001100067c2a0278006ddca03e0007a12a054800927cbb2e30d4025b0c13c940000013c94000001d0c30d4027872125ca00000125ca0000000110005b8cbee030d402152610a660000010a660000000110005572b21d186a013001070010000007001000000aee0c35009cea02dbe8000002dbe8000000044800f422809f00124faede461a804a0f81204000000120400000024dd186a0108800351c000000351c000000008a00124f5dc38614f842c3c05cfc0000005cfc00000373b185ea112a400b970000000b97000000dd08618f04653c017240000001724000003584186a0175cb0028f0000000192000000008a0001865014000030d501f600061a502ac000c355041700186a5079d0030d450b200061a850c8400c3505)⟩
def crest325RLLRLLRRRPage1 : Entry := .page
  ⟨⟨1,0,0x8344,0x7edd,0x89f1,0x3be9,0,0x5a44,0x4678⟩,Move.read,
  (Bits.readTree 7 0x367f800000c33a800000c33a8000007670d41b06bc4176f300000176f301900000870124f85cea885008455f8c350000000c35002a300798451a2c2cdec61a100000061a101a8e8002240249f16c36181370ceef17a320000017a32096f90c3c461a8042d9c47814000004781420c243ebc186a0107e110f8a0000010f8a0809a082f430d402122c1ceac000001ceac07d66001160073f6b07fc61a8043d0824aa80000024aa8001e00022c00dbb9407e000f42540ab80124f9640c8c35008b6f040cd80000040cd8000004fb1186a011ed80708b000000708b000000008b002ab95a22c30d40260460a5ea000000a5ea000000011600493eb40c861a804ed740bab0000000bab00000028598c3500a10e00b5e8000000b5e8000005245186a0151da00f43000000084b000000008b00061a50142000c35501f900186a5041e0030d4507ae0061a85091800c3505)⟩
def crest325RLLRLLRRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRLLRRRPage1)
    [crest325RLLRLLRRRPage0]
def crest325RLLRLLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010047984)
theorem crest325RLLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] :=
  cover _ crest325RLLRLLRRRList crest325RLLRLLRRRTree _ (by decide +kernel)
theorem crest325RLLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRRR
theorem crest325RLLRLLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLRR
theorem crest325RLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLLR
def crest325RLLRLRPage0 : Entry := .page
  ⟨⟨1,0,0xc611,0x20e5,123,0x34a2,381,0x559c,0x3d15⟩,Move.read,
  (Bits.readTree 8 0x2bc7230d402bc7200000147a000000334917e0c186a017e0c00000000890124f85b4800bdf852788babc800000babc8000006e4c348302f47c60340000006034014da8002240249f1655a17e4e0e0c5186a000000186a0094280a7ac61a80430904617400000461741c1043444186a010cb30f406000000f40605a100da4061a80435e83173800000317380cee40022800e7ed7a0a186a010d200b650000000b6500296d0f56061a8043a042b3d0000002b3d008c303e81186a0110790a488000000a48801f610008a00325a501400033e1501f60036ee50362003d095041800493e5ff9c61a8044644258a400000258a4054b420930c350089a88441600000044160055b000458017a6ac213186a0115d7078080000007808000230008b002dc65881230d40238180d4a8000000d4a80000000116005572b28dc61a8049a98167f400000167f40000021550c3500a2610275580000027558000000045800f42280a100124fac9c4186a01459a039e900000039e9000000923030d40298b80539a000000539a000000011600249eb223861a805482c059d800000059d800000248c0c3500aa1c0056080000005608000004b21186a015a1d0090c000000048e000000008b00030d5014200061a501f9000c355036700186a507b00030d450caa0061a850e1400c3505)⟩
def crest325RLLRLRList : ℕ → Entry := fun _ => crest325RLLRLRPage0
def crest325RLLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] :=
  cover _ crest325RLLRLRList crest325RLLRLRTree _ (by decide +kernel)
theorem crest325RLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRLR
def crest325RLLRRLLLLLPage0 : Entry := .page
  ⟨⟨1,0x55f0,5,0x124a1,0x19eb1,0x210e,302,0x8b59,0x4169⟩,Move.read,
  (Bits.readTree 9 0xdb7a0000030d400000030d4000000158a80000030d080000030d08000001a3ee0000030d400000030d4000000000f0027ac4a023802ab98b1657009c4186a000000186a000000000790124f85e784e38c61a8061a800000061a80138802730a3f9865900c350000000c350079680004380493e2c9a8b603063a30c350000000c3500717d07178c23e0667d0c350000000c35006bff8446c61a8040854464ec00000464ec244f025fe30d40253181cd7a000001cd7a0df1a1414186a011b680b36d000000b36d02194000890033e15013e0036ee501f3003d09502a700493e5aab8c35007c8705214800000521480dc785b3861a803e634256f000000256f0052900022400b71970ea30c04200701005a000001005a000001a791862f0eefd07816000000781600000000890027ac5013e002ab95e448c2e787ff00347f000000347f000000451630c042632e0b0a6000000b0a60000000114003d08a027e00493eb5ba0c31e07ff0023ba00000023ba00000068a430bea1ffc0062f800000062f8000000011400249eba850c2cd87ff000bda0000000bda0000006a5230c4a1fa00017a800000017a80000011f80c3500a76a0035380000003538000006a8230d081ece2005e600000005e600000186a0148bb00002000000000000000000790000c35012f000186501e500030d5029b00061a50351000c35504bd00186a508fc0030d450c830061a850de800c3505)⟩
def crest325RLLRRLLLLLPage1 : Entry := .page
  ⟨⟨1,0x55f0,0,0x122a9,0x17fa7,0x1fb1,0x733,0x8e27,0x462c⟩,Move.read,
  (Bits.readTree 7 0x1a8980000061a800000061a800000030b300000061a800000061a8000000001e0055731620640000030d400000030d4000000000f20249f0be6133fd00000186a000000186a004e2009dc51c680000061a800000061a8035a58002180249f16900b61c800000c350000000c35006578842b8c28a800000c350000000c350061f704fe8c35000000089af00000089af03c2705670c3500000006697800000669781ca800044001b772809e001e84a80f800249f2e2e0c350000000559a800000559a810b506980c3500000004d848000004d8480c8c000440016e32ef58c2ae8000003d9f0000003d9f000000004400155cac1f061858000001af40000001af4000000281630d38000000b6ee000000b6ee0000000112003d08a027c00493eb93a186a000000047d600000047d600000086dc618b8000000c5b4000000c5b4000000022800493d729818579000000181d000000181d000000d4d4618280000002f8c0000002f8c000003522186a000000005a8000000034d000000008a00030d5014000061a501f6000c355036100186a506e70030d4509b60061a850b1900c3505)⟩
def crest325RLLRRLLLLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRRLLLLLPage1)
    [crest325RLLRRLLLLLPage0]
def crest325RLLRRLLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
theorem crest325RLLRRLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLRRLLLLLList crest325RLLRRLLLLLTree _ (by decide +kernel)
def crest325RLLRRLLLLRLLPage0 : Entry := .page
  ⟨⟨1,0x38a4,412,0x120b5,0x1a0aa,0x23f3,17,0x840e,0x453d⟩,Move.read,
  (Bits.readTree 9 0x1a29c0000061a800000061a80000002ee340000061a800000061a8000000350240000061a800000061a8000000001e004f5894047005573162f8c0138830d400000030d4000000000f20249f0b0b84dfcc61a8061a800000061a80138802c70a3ad85e508c34e000000c34e079f70004380493e2cf50b57f058668c350000000c35007376877c0c27506cdc8c350000000c350066e28477061a80435c8459fc00000459fc21f10279a30d4024f021c6a8000001c6a80c73e14f1186a0119530ca22000000ca2204ddf0aa58c344081a10598e000000598e011828579861a784bc982d700000002d7000cf940022400c65d404f800c969407cc00cf8540aa000dbb940d7400f425410440124f96ca230d4023f0c148040000014804020f21699186a011e3409d3a0000009d3a00b1a000890030105b7c0c3500910f84cfb8000004cfb804f185df861a804ae0826b7c0000026b7c035b00022400ba25404f800bd356f7c30d402275212540000001254000ba81829186a01139608f620000008f620045800089002d025c450c350083cf8460b000000460b002928004480161fa80f98016e32e5c861a603f7bc2170c000002170c008e434dc30d2a1f3ac1000600000100060000000112005264bb641864e1021e0787c000000787c00000000890027ac501f3002ab95d910c350083a9837840000003784000000413a30cce2174c0ce12000000ce120000000114004322b1b88c30a07c8d02bd90000002bd90000000045000f42280fa80124fad93230c221f4f208a5a0000008a5a000001bbc0c2e087c1f817ae80000017ae8000000045000927aeffe30c7425a48045cc00000045cc000001b278c3290882e80bc10000000bc10000000045000493aecba30c8621cca0177a000000177a000001c228c33c08e2c002e980000002e980000070a230d4023262005d200000005d2000001a41186a0166cc001e3000000011700000000890000c35013f000186501f500030d502ab00061a50417000c355058300186a50eb60030d4513a70061a85150d00c3505)⟩
def crest325RLLRRLLLLRLLList : ℕ → Entry := fun _ => crest325RLLRRLLLLRLLPage0
def crest325RLLRRLLLLRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRRLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] :=
  cover _ crest325RLLRRLLLLRLLList crest325RLLRRLLLLRLLTree _ (by decide +kernel)
def crest325RLLRRLLLLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x610d,0xae60,0xd79e,0x3348,0x126d,0x697c,0x488d⟩,Move.read,
  (Bits.readTree 9 0x2fc640000061a800000061a800000037887b6702cf68bf65000000bf6500fa00004380927c2ffb08cbc044448bdf4000000bdf402af80568c50f042f0c061a040000061a0420d64002240249f17c242f35c1b8f0287ca00000287ca0a144131e0c350078a88c34f000000c34f07c5d8541230d4021b262112200000211220f4f217eb8c350085f886d1e0000006d1e023d08667c30d402161619a760000019a7607f541a568c3500859705bd90000005bd9010d98004500192d280a00019f0a80fb001b7728156001e84a81b100249f2eb1030d4021934145ba00000145ba01aea1b400c3500874a04a740000004a7400108800450017a6aedf430d40225261148000000114800000000114005b8cbd070c35008b08840a780000040a78000007b3e30d40232c60f07e000000f07e0000000114004f58a0280005572beaa0c350093b6832d080000032d0800000461f186a01309d053a400000053a4000000008b001e845014100249f5930a30d4026f42083c400000083c4000001268861a804eee80b1cc000000b1cc000000022c00493d64f38c3500a20f0106e000000106e00000049bf186a01454c0166f000000166f000000008b0009275927c30d402910a017b000000017b000000125bc61a8052a040176000000017600000024c60c3500a5b40017300000001730000004a4b186a014e14001da0000000104000000008b0000c350142000186501f900030d502b000061a5041e000c355058c00186a50a870030d450eca0061a85103300c3505)⟩
def crest325RLLRRLLLLRLRList : ℕ → Entry := fun _ => crest325RLLRRLLLLRLRPage0
def crest325RLLRRLLLLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRRLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x32c8,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRRLLLLRLRList crest325RLLRRLLLLRLRTree _ (by decide +kernel)
theorem crest325RLLRRLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 2 0x32c8 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3200,0x32c8),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLLRLL
  · rw [show Tree.upper ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 2 0x32c8 = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x32c8,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLLRLR
def crest325RLLRRLLLLRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,52,0x120ee,0x18db2,0x24b7,1,0x82da,0x4774⟩,Move.read,
  (Bits.readTree 8 0x3297800000c350000000c3500000005c38000000c350000000c3500000006974800000c350000000c350000000003c009eb12808e00aae62c58dc0271061a800000061a8000000001e40493e160d89b94000000c350000000c35002710056b146db09b26186a000000186a00ef100008700927c598916ca10da18186a000000186a00d9b40e31185360caa8186a000000186a00d34108838c35007fc5889a980000089a98440984bb461a8044b8c389d000000389d019e0427fc30d402527e167260000016726046f4001120067c2a027c006ddca03e6007a12a054e00927cb555186a01277d0a1d2000000a1d20135e0b038c3500909184ce78000004ce780723800448017a6adb1861a7c41030249600000024960026c82f3830d40223cc1189c000001189c00db40011200587ea027c005b8cb85d186330f4e9080af00000080af000000d2f8c32f075b403c460000003c4600000000448013d62809f00155caf1c0617b83f8f81a554000001a55400000226b186440ff5c0594d000000594d000000008a001e845013f00249f5acfc618cc4807411a280000011a28000003844185b71159e030780000003078000000008a00124f5e3f4615dc44b2c05cf40000005cf40000038f9186130f0c500b970000000b9700000092c861a80441c401098000000109800000390e186a017115002c0000000019c000000008a0001865014000030d501f600061a502ac000c355041800186a509c10030d450d480061a850eae00c3505)⟩
def crest325RLLRRLLLLRRList : ℕ → Entry := fun _ => crest325RLLRRLLLLRRPage0
def crest325RLLRRLLLLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRRLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRRLLLLRRList crest325RLLRRLLLLRRTree _ (by decide +kernel)
theorem crest325RLLRRLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] := by
  refine Covers.join 0 0xe7b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xe7b = ![(0xde2,0xe7b),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] 0 0xe7b = ![(0xe7b,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLLRR
theorem crest325RLLRRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLLR
def crest325RLLRRLLLRLPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x1c28,0x10471,0x16244,0x1e48,0x1943,0x7ebf,0x4af7⟩,Move.read,
  (Bits.readTree 7 0xbf2c00000186a000000186a00000009063800000c350000000c350000000003c80927c2e60258a00b9803031200000303120db2e13a454ff8300786073c000006073c1af000021c0249f160085df542db945647800000564781c010323c60fd8350b461a800000061a803b6f8214e30d40213482786a000002786a19d341278186a011a060d117000000d11704c9c000890036ee5013e003d09501f200493e5a9e8c350091dc057ce00000057ce01ba0859e461a8047d3024b040000024b0404f240022400b7196fd230d40234701026e000001026e0112819e1186a011aa40744b000000744b00000000890027ac5013e002ab95df98c35008d03833808000003380800000447c30d40240b60ad40000000ad400000000114003d08a027e00493eb5a88c3500918a822500000002250000000732c30d4023d4a05ee60000005ee6000000011400249eb040061a80483500617000000061700000020890c350096a48061e000000061e00000041c7186a0144630064b000000038f000000008b00030d5014200061a501f9000c355036500186a507a40030d450a760061a850bdb00c3505)⟩
def crest325RLLRRLLLRLPage1 : Entry := .page
  ⟨⟨1,0x55f0,252,0x123a8,0x1746d,0x206a,0x16de,0x8464,0x497c⟩,Move.read,
  (Bits.readTree 7 0x15a5e0000030d400000030d40000001069c00000186a000000186a000000000790124f8583096bf838100c350000000c3500af7805411686711170186a000000186a00d2f00fc62f76e22c4030d400000030d4021528115230d2a1aa181fa8e000001fa8e0d76c00110007a12a027600927cb30430d40211c0171f400000171f20841819bc30a8e205a60f570000000f5700008000110005572be8830bfa211680d5cc000000d5cc00000128f1869c0fc9005a440000005a440000000089001e845013d00249f5bc38c3500938b0237980000023798000007dac61a103e8f80c828000000c828000000022400493d6f36185ec0f8b3019850000001985000000dd58618fc4303c031340000003134000003779186a015d0f005eb0000000373000000008a00030d5014000061a501f6000c355036000186a506310030d45084b0061a8508fc00c3505)⟩
def crest325RLLRRLLLRLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRRLLLRLPage1)
    [crest325RLLRRLLLRLPage0]
def crest325RLLRRLLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
theorem crest325RLLRRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLRRLLLRLList crest325RLLRRLLLRLTree _ (by decide +kernel)
def crest325RLLRRLLLRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0,0x11dfc,0x1989f,0x2c2f,0x502,0x8420,0x4f32⟩,Move.read,
  (Bits.readTree 8 0xbbd00000030d400000030d4000000199b80000030d400000030d4000000000f002ab98b143000000186a000000186a000999000790124f85bf025de00000030d400000030d4032ea61c0c2c22e0000030d400000030d402b1cc137317a9e00000186a000000186a01435b0beb0c350000000c350000000c3500ae778668861a800000033724000003372414e180022400dbb9404f800f425407cc0124f979ce30d4000000151c000000151c0073b21f27186a00000009d9a0000009d9a032870809061a8000000213f800000213f8003180022800b0fd404fc00b719612c186a00000007ddf0000007ddf0000008f6c61a80000001d500000001d5000000000228009eb14050000aae566d9186a00000006a9b0000006a9b000000bbc861a8000000167bc00000167bc0000000228007a114050000927d7af31869000000048270000004827000000fdb061840000000c040000000c040000000022800493d60080c2d80000000b9b8000000b9b8000004037186300000000b8f0000000b8f000000bfdc61a80000000191c000000191c000002233186a000000003760000000216000000008a0001865014000030d501f700061a502ae000c355041a00186a509120030d450be50061a850c9800c3505)⟩
def crest325RLLRRLLLRRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0,0x117ba,0x16f1a,0x2e81,0xbd3,0x8fdb,0x598d⟩,Move.read,
  (Bits.readTree 9 0xb6e000000186a000000186a0000000881f800000c350000000c350000000003c80927c2db412bd700000186a000000186a016ad00c2b1603900000186a000000186a01388008020bd5b000000c350000000c3500934004cb861a800000061a800000061a805199428c830d400000018b180000018b180542800112006ddca027c007a12a03e600927cb6df186a00000009dd20000009dd200bda0d210c35000000041f980000041f9800000004480155cafaec61a80000001bc40000001bc4000000250d186a00000005b950000005b95000000008a001e845013f00249f5ba2461a8000000123c000000123c0000003e431861500000032dd00000032dd000000008a00124f588fc30ac20000002d700000002d7000000112ac618440000002d340000002d34000003cd030d400000000c200000000c20000001133061a340000000b3c0000000b3c0000022ef186a000000001b20000000103000000008a0000c350141000186501f600030d502ad00061a50364000c35504d000186a507a50030d450a780061a850b2b00c3505)⟩
def crest325RLLRRLLLRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRRLLLRRPage1)
    [crest325RLLRRLLLRRPage0]
def crest325RLLRRLLLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
theorem crest325RLLRRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRRLLLRRList crest325RLLRRLLLRRTree _ (by decide +kernel)
theorem crest325RLLRRLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLRR
theorem crest325RLLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLLR
def crest325RLLRRLLRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0x1d6e,0x10339,0x17592,0x2b83,0x94f,0x77c2,0x4f38⟩,Move.read,
  (Bits.readTree 8 0x6404000000c350000000c350000000497e004b2c61a800000061a8000000001e40493e163105010016f3461a800000061a80138802f2457c7825bc0617d000000617d019124002200249f166402e916184542ee1e000002ee1e166a41a63186a00f0b8186a000000186a00fdbd080f061a80482f03ec60000003ec601f51c246f186a0124120d0c0000000d0c00531209be061a8048eec2f844000002f8440f0382835186a0123800a623000000a623011b10008a00325a501400033e1501f60036ee502ac003d095036100493e5a4c861a8049aec26334000002633401ee02bcd186a012b5408a350000008a35000000008a002dc65ba5861a80499401e6b0000001e6b0000000022800aae575f8186a0118c905baa0000005baa000000008a00249f5953630d40226f805f0e0000005f0e0000012b4c61a804b28c05f280000005f280000034d9186a01469a00afe0000000afe000000960230d4027b5600be00000000be0000001f04186a014ca900415000000026700000000890001865014000030d501f600061a502ad000c355036400186a5063c0030d450a7e0061a850be600c3505)⟩
def crest325RLLRRLLRLLPage1 : Entry := .page
  ⟨⟨1,0x55f0,141,0x11fd7,0x1892d,0x2a79,26,0x7ce7,0x49c0⟩,Move.read,
  (Bits.readTree 7 0x2f7c40000061a800000061a8000000239260138830d400000030d4000000000f20249f0be904e1dc61a8061a800000061a8013880280451dfc1d17461a800000061a803f70c002200249f160ec2dc7e1f3b430d400000030d401bf921744185b10eae7186a000000186a00e7cb0df50c350082fd088fd80000088fd84e0c07b9c61a80467942cdec000002cdec07b240022400dbb9404f800f425407cc0124f962d8185fd0e29a08d050000008d05000000a068619083a09c1f378000001f378000000022800aae56e6b1851b0dbf805b670000005b67000000008a00249f5f9f0611d438e680b9a8000000b9a8000002b79186a01365b013920000001392000000fc3461864462ec02de00000002de0000003e9c186a0164140055a0000000335000000008a00030d5014000061a501f6000c35502ac00186a504ce0030d4507a20061a85090900c3505)⟩
def crest325RLLRRLLRLLList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRRLLRLLPage1)
    [crest325RLLRRLLRLLPage0]
def crest325RLLRRLLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000e7b1)
theorem crest325RLLRRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4798)] :=
  cover _ crest325RLLRRLLRLLList crest325RLLRRLLRLLTree _ (by decide +kernel)
def crest325RLLRRLLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x8768,0x618c,0x5ab9,0x3890,952,0x5d9a,0x4ea5⟩,Move.read,
  (Bits.readTree 8 0x248a800000b2ee800000b2ee8000004710295f0092b45cec8000005ceac0dac0002240493e16ad61af58123a82d604000002d5f00abe01c1212f480c23b17f300000017f30065310008900927c5924c5c50c39c905390400000539041f7802b8e186a01001915c4b0000015c4b0f70b0cef061a8042bd03708c000003708c124b43ac4186a01093d0c167000000c167036550fbdc61a80420902d958000002d9580bea8200e8c350084b8853ab00000053ab0121a8004580192d280a08019f0a80fb801b7728156801e84a81b180249f2c13b186a010b0809990000000999001a3e084fa30d40218ea117e200000117e201f7a00116005e9ab109c61a804354420110000002011001abc22e20c3500875e83b878000003b878000f8004580161fa80a10016e32c5c1186a0113db06f100000006f1000000092ae30d4022f920ce44000000ce440000000116004f58a0284005572b2d1061a8047cc416480000001648000000270d0c3500996a024a480000024a48000000045800f42280a100124facdd7186a0139170394200000039420000009b5030d40279d404f240000004f24000000011600249eb343861a80505bc0554800000055480000026c48c3500a1a90052480000005248000004ed9186a014a0a007c6000000041b000000008b00030d5014200061a501f9000c355036700186a5091f0030d450d640061a850ece00c3505)⟩
def crest325RLLRRLLRLRList : ℕ → Entry := fun _ => crest325RLLRRLLRLRPage0
def crest325RLLRRLLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3390,0x3520),(0x4798,0x4bce)] :=
  cover _ crest325RLLRRLLRLRList crest325RLLRRLLRLRTree _ (by decide +kernel)
theorem crest325RLLRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4bce)] 3 0x4798 = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3390,0x3520),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLRLR
def crest325RLLRRLLRRPage0 : Entry := .page
  ⟨⟨1,0x4650,73,0x11b0e,0x192f6,0x3476,47,0x8996,0x5300⟩,Move.read,
  (Bits.readTree 8 0x46e6800000c350000000c3500000006b89000000c350000000c350000000003c00aae62fecd801350c350000000c350005b9849ab80000061a800000061a8013888001e403d091404740493e16fbc4f48c0000061a800000061a80138843fd0511c00000061a800000061a8048448002200249f170582c7461cf4030d400000030d402b92610628be8f8778a8c350000000c3500a69c04f2a30d402172c30cfc0000030cfc30f4615cf8c350089b6099c700000099c70a1b605bf830d4024a6c17cfa0000017cfa0c3f2001140067c2a0280006ddca03ec007a12a055800927cb8930c350088410590c000000590c02d1d8654230d402335814cac0000014cac0a30800114005e9aba108c35008e9f84019800000401980000000450016e32efd830d4024d760edde000000edde0000000114005572b068461a7c4341c1a074000001a0740000039f91869b11216051ad00000051ad000000008a001e845014100249f58fa830d3c208ea0877000000087700000011ff461920454800b604000000b604000000022c00493d7c0b186a0129c501af50000001af5000000f49c61a805450402c780000002c780000024448c33e8851f002d080000002d080000045c3186a01674200257000000018b000000008b0001865014200030d501f800061a502ae000c355041c00186a508610030d450bee0061a850d5600c3505)⟩
def crest325RLLRRLLRRPage1 : Entry := .page
  ⟨⟨1,0,0xab83,0x59c3,0x207f,0x3a11,0x41df,0x5764,0x5286⟩,Move.read,
  (Bits.readTree 7 0x20c0000000bd7c800000bd7c8000004ec02fc88076445e92c000005e9280dac0002240493e16be61c0ea1757e30d400000030d401139a13c38b51886bbe8b2b9800000b2b9835ea0512030d40200b82dd3c000002dd3c1490a18e50c35007f900aa5f800000aa5f88a04867ae30d40214761ccee000001ccee0a5e400114006ddca0280007a12a03ec00927cbd4a0c3500854c85d080000005d0801398878d030d4021b7213e0a0000013e0a022c000114005b8cbf138c350088bb84403800000440380000040a9186a01153b07e440000007e44000000008b0027ac50141002ab95880e30d40230b40e8da000000e8da0000011d5861a80470f41a9bc000001a9bc000000022c00864565728c35008fe602bd90000002bd90000000045800f42280fc80124fad6b6186a01265a042ab00000042ab000000ac6430d402751405d6c0000005d6c000000011600249eb558061a8050564064c800000064c8000002b108c3500a1b98060600000006060000005809186a014abc00a430000000539000000008b00030d5014200061a501f9000c355036700186a508650030d450b3d0061a850bf200c3505)⟩
def crest325RLLRRLLRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRRLLRRPage1)
    [crest325RLLRRLLRRPage0]
def crest325RLLRRLLRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010047984)
theorem crest325RLLRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] :=
  cover _ crest325RLLRRLLRRList crest325RLLRRLLRRTree _ (by decide +kernel)
theorem crest325RLLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x42298,0x45b3c),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLRL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] 1 0x45b3c = ![(0xde2,0xf14),(0x45b3c,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLRR
theorem crest325RLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLLR
def crest325RLLRRLRLLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0,0x1238d,0x173d5,0x215a,0,0x8bdf,0x4397⟩,Move.read,
  (Bits.readTree 8 0x19e3c0000061a800000061a8000000325a40000061a800000061a8000000001e005573162db00000030d400000030d4000000000f20249f0be489a61000000c350000000c35002710050e1460c00000186a000000186a00e6500008700927c596216d9900000186a000000186a00cb8b0e28184f500000186a000000186a00d678087e8c35000000089e200000089e2045cd04b7861a80000002f098000002f098044b427fe30d4000000148320000014832002ca001120067c2a027c006ddca03e6007a12a054e00927cb549186a0000000987b000000987b000000b610c35000000046f100000046f100000000448016e32e13c61a8000000204b000000204b0000000022400aae5792630d40000000dc76000000dc76000001c35186a000000058de00000058de0000000089001e845013e00249f5ad9061a80000001255400000125540000034b71867e00000034b800000034b8000000008a00124f5d9046163c0000005e380000005e380000036641861f0000000bc00000000bc0000000d9cc6198800000017780000001778000002233186a0000000031a00000001ec000000008a0001865014000030d501f600061a502ac000c355041800186a507a10030d450b280061a850c8d00c3505)⟩
def crest325RLLRRLRLLLList : ℕ → Entry := fun _ => crest325RLLRRLRLLLPage0
def crest325RLLRRLRLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] :=
  cover _ crest325RLLRRLRLLLList crest325RLLRRLRLLLTree _ (by decide +kernel)
def crest325RLLRRLRLLRPage0 : Entry := .page
  ⟨⟨1,0x4650,507,0x11805,0x169aa,0x2a0a,122,0x8990,0x5365⟩,Move.read,
  (Bits.readTree 9 0x5e8c00000186a000000186a0000000ca4b00000186a000000186a000000000780155cc58a9f800000c350000000c350000000003c80927c2cb4133a300000186a000000186a004e200bb4289321076e30d2c0000030d2c1d4640010e0124f8b2342d8b4194cc30d400000030d401a132192030d401bf8230d240000030d24192001df030d4024462216e000000216e00f8ca10ad186a012c430c5d5000000c5d502cb608ce0c350096e585832000000583200ee9800448019f0a809f001b77280f9001e84a815300249f2cad861a804a9cc25df40000025df400000280a30d402620e119f400000119f40000000112005b8cb5a1186a013d7f084a200000084a2000000bab8c35009ebb03d540000003d5400000000448013d62809f00155cae56c61a804f6941c0dc000001c0dc00000378030d4027ff40cd54000000cd540000000112004322bd4b186a01188d0587200003058720000000089001e84501f300249f5980c61a804aa6c1177800000117780000032ea1863b11ab1031160000003116000000008a00124f5ff74615ec4748c05a100000005a1000000201c0c31c8896f805970000000597000000404c186a010fef00593000000059300000080ac30d402721c005920000000592000001ee8186a0175fb001bf000000010800000000890000c350140000186501f700030d502ae00061a50364000c35504d000186a509c30030d450d490061a850eaf00c3505)⟩
def crest325RLLRRLRLLRPage1 : Entry := .page
  ⟨⟨1,0,0xb079,0x7a90,0x4b54,0x2f98,0x44e5,0x5fb6,0x41f1⟩,Move.read,
  (Bits.readTree 8 0xbb0500000186a000000186a0000000b0c1c9800be9a30d400000030d40000000010e0249f0b2030fd0c0b0f2186a000000186a0000000bc00997405aa98c350000000c350032990004480493e2c3f62ef761974a30c140000030c140c62c12678c35007ae78c350000000c35006037851a630d40212dc2674000000267400f27e16e00c3500851e0802e000000802e027e785ea430d40217f41b326000001b32606a48001140067c2a0280006ddca03ec007a12a055800927cb8888c3500876685f9b8000005f9b812170698830d4021d5015d400000015d4002c5e1ae50c350087ed84e4c8000004e4c802ae0004500161fa80a00016e32edfc30d4022300128140000012814000001c130c350089da047c500000047c500000000450014992f21030d4022c4e10ec40000010ec40000000114004f58a03ec005572bd898c35008dd583ee30000003ee30000007adc30d40242700e7f6000000e7f60000000114004322bfd28c35009356030ed80000030ed8000000045000f42280fb00124faca4c186a012d6604a770000004a770000009c4a30d40273c0066da00000066da000000011600249eb356061a805029006e6c0000006e6c0000027008c3500a1ad006aa80000006aa8000004fd9186a014b0400a970000000573000000008b00030d5014200061a501f9000c355036700186a509cd0030d450d5b0061a850ec500c3505)⟩
def crest325RLLRRLRLLRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRRLRLLRPage1)
    [crest325RLLRRLRLLRPage0]
def crest325RLLRRLRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
theorem crest325RLLRRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] :=
  cover _ crest325RLLRRLRLLRList crest325RLLRRLRLLRTree _ (by decide +kernel)
theorem crest325RLLRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 3 0x4798 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4798)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] 3 0x4798 = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3200,0x3390),(0x4798,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLRLLR
def crest325RLLRRLRLRPage0 : Entry := .page
  ⟨⟨1,0x4650,16,0x12391,0x1687f,0x202e,0x1619,0x9116,0x4a8a⟩,Move.read,
  (Bits.readTree 8 0x170e40000061a800000061a80000002af2c0000061a800000061a800000030c100000061a380000061a3800000001e004f5894047005573160bfa0000030d400000030d4000000000f20249f0b1312ceb09c40186a000000186a0150e109ee2c07c2206230d400000030d40259401f845ee402c37461a800000061a8043998287c61a803952461a640000061a644dbac294861a8043a8837894000003789413f780022000dbb9404f000f425407bc0124f96ecc61a8043c342dc54000002dc540d12031f461a80408542672000000267200269c0022000b71975bc61a803d484233e800000233e8016443a3061a80487a4201d400000201d40000000220009eb1404f000aae57f1461a804f2b81d40c000001d40c00000227030d4027d800d374000000d3740000000112004322b2ff186a013cc205f2e0000005f2e000000a980c3500a2ca02a808000002a808000000044800dbba809f000f422815380124fadfd461a8052c8012d440000012d4400000371430d4027fd8083d800000083d80000000112002ab8bfbd186a01023e034940000003494000000008900124f5be746169440cd80658400000065840000037b61860f1023e00c390000000c39000000df146196c40cd80186c000000186c0000036bf186a0158cc002ce00000001af000000008a0001865014000030d501f600061a502ac000c35504cb00186a50a6e0030d450d3c0061a850ded00c3505)⟩
def crest325RLLRRLRLRList : ℕ → Entry := fun _ => crest325RLLRRLRLRPage0
def crest325RLLRRLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] :=
  cover _ crest325RLLRRLRLRList crest325RLLRRLRLRTree _ (by decide +kernel)
theorem crest325RLLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x45b3c = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] 1 0x45b3c = ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLRLR
def crest325RLLRRLRRPage0 : Entry := .page
  ⟨⟨1,0x4650,275,0x11cfc,0x17888,0x2b40,68,0x7148,0x4cbb⟩,Move.read,
  (Bits.readTree 10 0xbe7a00000186a000000186a00000008e20808fc0c350000000c350000860003c80927c2f6d1364d00000186a000000186a004e2009af1474707153186a000000186a00ef5d0008800927c5fb916e190f640186a000000186a00dba30b0a8c34106b7b0c350000000c35007140869c061a80414e042d580000042d58247103ae030d4021b001a8ee000001a8ee0bfbe1f96186a011aad0c924000000c924056a50ffd8c35008d59061388000006138828fc0004480198eac0f430d402385413a5e0000013a5e00000107c8c35008e5084d418000004d4180000000450018cba80a000192d281550019f0a81af801b772820a001e84a826480249f2c2e230d402403412d0e0000012d0e00000114a0c3500900d048f680000048f680000000450017a6ac73e30d4024b4e1156200000115620000000114005b8cb3250c350092d3840d600000040d600000052c430d40276f60f204000000f2040000000114004f58a0280005572b6560c350087828362900000036290000006bf030d402108c0b750000000b7500000000114003d08a028000493ebf678c350082490247b000000247b0000007db230cd4205e4063680000006368000000011400249ebfdf8c34f889140115980000011598000007f3230d3c1fb1602fac0000002fac000000011400124ebffd8c32488b8b005ae00000005ae00000040561869c1081a005ac00000005ac00000080c030d4027cd2005aa00000005aa000001016861a8059978005a800000005a80000021b7186a0167f0000c3000000007c000000008a000061501410000c3501f8000186502af00030d5036500061a504d1000c355063d00186a50b370030d4510e00061a85124700c3505)⟩
def crest325RLLRRLRRPage1 : Entry := .page
  ⟨⟨1,0x2af8,6,0x11dfa,0x165bc,0x2afb,0x14d6,0x80ab,0x55cf⟩,Move.read,
  (Bits.readTree 7 0x2c9880000061a800000061a80000002157c0000030d400000030d4000000000f20249f0b7284cd7461a8061a800000061a80138803b50a1728c3500c350000000c350075300004380493e2d930b1560627d0c350000000c350096a087980bed5057fb0c350000000c35008c100495861a8032f0061a800000061a8057514273430d402042a1a6ea000001a6ea09ee000112006ddca027c007a12a03e400927cb608186a010215097c800000097c8000000cab0c35008b14841708000004170800000004480155caf6f861a8046de81bb14000001bb140000022be186a0104cc056660000005666000000008a001e845013f00249f5b49861a804b980122c400000122c4000003c7a186a00f8e60361d000000361d000000008a00124f583de30af8275e602fbe0000002fbe000001086c6185050e0002f940000002f94000003ff2186a0167600052b000000033f000000008a00030d5014100061a501f8000c355036400186a506390030d45090b0061a850a7100c3505)⟩
def crest325RLLRRLRRList : ℕ → Entry :=
  Bits.lookupD (crest325RLLRRLRRPage1)
    [crest325RLLRRLRRPage0]
def crest325RLLRRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem crest325RLLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] :=
  cover _ crest325RLLRRLRRList crest325RLLRRLRRTree _ (by decide +kernel)
theorem crest325RLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3390 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3390),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 2 0x3390 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3390,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLRR
theorem crest325RLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRLR
def crest325RLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xc566,0x34c7,28,0x3b0f,0x2a38,0x575a,0x4923⟩,Move.read,
  (Bits.readTree 7 0x2e3922b3822e3920000016610000006496181c5186a0181c500000000890124f85be38435c04a000bb2c800000bb24013bf0795c35000328a05dac4000005dac417700002240249f16ece17b3b0c8a415fc70000015fc70731d0bc5861a803fb4c5a8bc000005a8bc36054371e186a0109af112280000011228078b10efec61a80432dc32d440000032d440eeb00022800dbb94050000f425407d80124f9606d8c350088de0498a000000498a0052904730186a01175c079c700000079c7000000008b002ab95992030d40242f00d026000000d026000001287c61a804dd041710c000001710c000000022c007a114050800927d69ed8c35009fb1020e600000020e600000053a3186a01448a02d7f0000002d7f000000008b00124f5a5ee30d4029480030ec00000030ec000001a1b0c3500a68b005b500000005b50000005600186a0152a500a22000000051c000000008b00030d5014100061a501f8000c355036600186a506420030d45091a0061a850a8400c3505)⟩
def crest325RLLRRRList : ℕ → Entry := fun _ => crest325RLLRRRPage0
def crest325RLLRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4bce,0x543a)] :=
  cover _ crest325RLLRRRList crest325RLLRRRTree _ (by decide +kernel)
theorem crest325RLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRRR
theorem crest325RLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3200,0x3520),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLRR
theorem crest325RLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLLR
def crest325RLRPage0 : Entry := .page
  ⟨⟨1,0,0xd6ab,0x1589,21,0x56e2,0x7ee,0x46d0,0x526e⟩,Move.read,
  (Bits.readTree 5 0x16857186a016857000000e1000000017c68c350000000c350000000004480927c2f2c00000029b4861a800000061a80021042339076900dd3317da70000017da40568a0008a00927c5da885daec3a7584d2dc000004d2dc16a283add186a01150a0be72000000be720386b0008a00493e5b04230d40234240c4a8000000c4a80000019a88c34d8a37f819fc80000019fc8000006a4c183a014ee101d890000000f2e000000008b000c355014100186a501f80030d4503640061a8504cf00c3505)⟩
def crest325RLRList : ℕ → Entry := fun _ => crest325RLRPage0
def crest325RLRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x543a,0x6513)] :=
  cover _ crest325RLRList crest325RLRTree _ (by decide +kernel)
theorem crest325RL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x6513)] := by
  refine Covers.join 3 0x543a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RLR
def crest325RRPage0 : Entry := .void
def crest325RRList : ℕ → Entry := fun _ => crest325RRPage0
def crest325RRTree : Tree 4 :=
  (.leaf 0)
theorem crest325RR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x6513,0x86c4)] :=
  cover _ crest325RRList crest325RRTree _ (by decide +kernel)
theorem crest325R : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x86c4)] := by
  refine Covers.join 3 0x6513 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x86c4)] 3 0x6513 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x86c4)] 3 0x6513 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x6513,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest325RR
theorem crest325 : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x86c4)] := by
  refine Covers.join 3 0x4362 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x86c4)] 3 0x4362 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest325L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0,0x86c4)] 3 0x4362 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3200,0x3520),(0x4362,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest325R
end Swell.Heron
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Swell.Heron
open Bits
def crest425LLLLPage0 : Entry := .page
  ⟨⟨0,0,42,0x138b9,0x190fc,18,0x2cd2,0xbdcb,0x23ef⟩,Move.read,
  (Bits.readTree 5 0x210b80000061a800000061a80000002c7540000061a800000061a8000000347840000061a800000061a80026f4001e003d091404700493e17c33c0000061a800000061a800b654207bc0138830d400000030d40097fa000f20155ccb1a2100000186a000000186a006bc509aa6804e20c350000000c350046700003c803d092808f00493e2d57000000061a800000061a8025d942c5e09040c944f0480133c4f04400a20002000155cd7830ca02064a209da01bfe209d800472186a00917f0cbbc000000cbbc0000000079003d095012600493e5c35002c20038cb002b8838cb0000007d18642102ef0344a000010344a000000a62186a015e6400fad0000000e020000000088000c355013700186a501dc0030d45047f0061a85071200c3505)⟩
def crest425LLLLPage1 : Entry := .page
  ⟨⟨0,0,432,0x12015,0x1c69a,0x2ef1,22,0x7eef,0x4521⟩,Move.read,
  (Bits.readTree 4 0x1373a0000030cda0064e30cda0000012b1e186a0186a000000186a0005c1000790124f858b6143f90be40186a000000186a00d75909e68b7e80c3500a720800000a72086d3886fbc60f783a1c82bbd8000002bbd806a48002240124f96a0f1866910f6a06e150000306e15000000d091869815990017d900000017d9000000008800186a5013e0030d4502a80061a85035c00c3505)⟩
def crest425LLLLPage2 : Entry := .page
  ⟨⟨0,0,22,0x135d1,0x15148,9,0x2a40,0xb211,0x26d8⟩,Move.read,
  (Bits.readTree 6 0x1cc280000061a800000061a8000000230f80000061a800000061a8000000001e0055731699600000061a800000061a80000002d9880000061a800000061a8000000001e004323971a100000061a800000061a8000000340f83cd3860f000344860f0000000001e0039fbd767980000061a800000061a800000038aa40000061a800000061a800358c001e0033e1540470036ee94099003d09140eb00493e17ae780000061a800000061a80070dc3d4200000061a800000061a800ad54001e002dc6d7fc0c0000061a800000061a800eb28213640138830d400000030d400954e000f2013d62a023a0155ccb1544009c4186a000000186a005af6090f5809a50c350000000c350035e28003c804323acbfc00271061a800000061a801f46c27f4603e8030d400000030d4011df6000f200dbbaa023c00f424a04d00124f8b56c50283c186a000000186a00893d0bd2781ea10c350000000c35002e148003c802ab9ae1a80159f061a800000061a80237f430d40156f42fcf4000002fcf4193cc000f2008646b86a00a46912a780000012a780921e0c35005a6205ade8000005ade800000003c801b772808f001e84a813400249f2e1a802491824f100000024f1000000218619bc381bc185c800000185c8000000021000927d60861a243e4980dce8000040dce80000039a30d302179603692000000369200000157f186a015e6400a980000000758000000008900061a5013a000c35501ea00186a5033f0030d45071d0061a850c4200c3505)⟩
def crest425LLLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLLLPage2)
    [crest425LLLLPage0,
     crest425LLLLPage1]
def crest425LLLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a001bc4200010010d84)
theorem crest425LLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0,0x21b1)] :=
  cover _ crest425LLLLList crest425LLLLTree _ (by decide +kernel)
def crest425LLLRLPage0 : Entry := .page
  ⟨⟨0,0,0x5c5,0x117dd,0x1a5ba,0x48cc,0xbf8,0xaa3f,0x4fef⟩,Move.read,
  (Bits.readTree 3 0x41d0800000bd3e800000bd3e8000004aaec0000061a800000061a800a66c001e40493e17490294b819a5c3036000014303601b61a1b950c0e787439066798000006679826d284ccb186a013e8f037620000003762000000008b0030d4501410061a8501f600c3505)⟩
def crest425LLLRLPage1 : Entry := .page
  ⟨⟨0,0,28,0x113db,0x1114d,0x1dda,0x1d63,0x96f2,0x4aba⟩,Move.read,
  (Bits.readTree 7 0x57e0000000c350000000c3500000007e38000000c350000000c350011d98003c00927c2ca88c0000061a800000061a80138a82af0a5e584f400c350000000c3500520b0004380493e2c5a0ba3b860400c350000000c3500662c865d8c27185ea2093a080000093a084ed50414861a803857827ee80000027ee8000000022400f425404f40124f969d830c7c20c700d6ac000000d6ac000001251868c116510384e000010384e000000e461a2c4594408ca00000008ca000000320619fc456a802c340000002c340000033da186a017b600045400000002e7000000008a00030d5013a00061a501e8000c355029900186a5034e0030d45056b0061a8506c300c3505)⟩
def crest425LLLRLList : ℕ → Entry :=
  Bits.lookupD (crest425LLLRLPage1)
    [crest425LLLRLPage0]
def crest425LLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)
theorem crest425LLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0,0x10d8)] :=
  cover _ crest425LLLRLList crest425LLLRLTree _ (by decide +kernel)
def crest425LLLRRLPage0 : Entry := .page
  ⟨⟨0,0,0xa36,0xf85c,0x1a95f,0x7790,924,0x3f70,0x84fc⟩,Move.read,
  (Bits.readTree 4 0xb8a0000002f8b6000002f8b600000124ed055f218627000001862700eae000790124f859500546f4369fc61a800000061a8035a1023218c35007d66069ff80000069ff84c6185b671860b125c605fbd0000005fbd000000a4d1865714800021190000002119000000008800186a5013f0030d4501f60061a8502ac00c3505)⟩
def crest425LLLRRLList : ℕ → Entry := fun _ => crest425LLLRRLPage0
def crest425LLLRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] :=
  cover _ crest425LLLRRLList crest425LLLRRLTree _ (by decide +kernel)
def crest425LLLRRRLLPage0 : Entry := .page
  ⟨⟨0,0,24,0x13da2,0x1728c,21,0x220c,0xa9f7,0x20a8⟩,Move.read,
  (Bits.readTree 6 0x7f3f00000186a000000186a000000093b200000185ca0021a185ca000000b17c00000186a000000186a00000000078013d625011c0155cc5c4ba00000186a000000186a0000000d95900000186a000000186a00000000078010c8e5f07400000186a000000186a0000000848e005e08c350000000c350003170003c806ddd2808e807a122813280927c2ca27c03d5061a800000061a800420c2ac660b7c830d400000030d400ddb2000f20124f8b5405bb1461a8061a800000061a8027114204c5f4083b42861a800000061a802903c002200155cd6d4c61a8035b243fce4000003fce40000036b061a80383b8314b000000314b0000000022000f425404f00124f962d030d401d9a8126b800000126b80000017451853d0fa6e05d9f0000005d9f000000008900249f5b2430d04206a20708e000020708e00000127c30c302070a03488000000348800000163f186a015e6400b5300000007dc000000008900061a5013d000c35501f000186a5035a0030d4506290061a85077300c3505)⟩
def crest425LLLRRRLLList : ℕ → Entry := fun _ => crest425LLLRRRLLPage0
def crest425LLLRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3a66,0x3d09),(0x10d8,0x21b1)] :=
  cover _ crest425LLLRRRLLList crest425LLLRRRLLTree _ (by decide +kernel)
def crest425LLLRRRLRPage0 : Entry := .page
  ⟨⟨0,0,893,0xf9ba,0xff40,0,0,0xbdfb,0x1fee⟩,Move.read,
  (Bits.readTree 6 0x1228800000c2e1800000c2e18000005154000000c350000000c350027100003c00927c2cab4833e4c504a4000004ffac000002d513ee607530174d900000174d90bd660008600927c5a11174530cf9a129b200000129b20774c08808c2a88638f07d8e0000007d8e031e8853e861a8036c9c38668000003866822c442eb630d401d61e11d8e0000011d8e0092800112006ddca027c007a12a03e600927cb86a186a00eb7407a980000007a98000000c0f8c33906f4a833868000003386800000004480155cae18c613503e40812b240000012b24000000022400927d6cf8309fe2006a05afa0000005afa000001685184da10554017270000001727000000e221862211cb700a6800000006fb000000008800061a5013d000c35501f200186a504110030d4506e40061a85083b00c3505)⟩
def crest425LLLRRRLRPage1 : Entry := .page
  ⟨⟨1,0,2,0x12ba5,0x1269a,0x12b5,0x4461,0xa56a,0x458c⟩,Move.read,
  (Bits.readTree 8 0x13a760000030d400000030d40000001f17e0000030d400000030d4000000000f00249f0b2d0600000186a000000186a003f100a14c210c620186a000000186a007be20008000927c5ee0b7b586af00c350000000c350052ce8443186a010fc01804a000001804a0b8ac0aaa30d401bbac21bac0000021bac0d486184861a803c4a038388000003838812bd43458c3500789405add0000005add00000000438019f0a809d001b77280f6801e84a815000249f2efc186a0109290a889000000a889000000f0630d401e250137d400000137d4000000010e005b8cb04630d401d18611fb80000011fb80000011c430d401d6cc108ac00000108ac0000000110004f58a0278005572b0c830d4020d760fad2000000fad200000157a30d40252240daa8000000daa80000000110004322b7b630d4028bba0c2ac000000c2ac000001a8c30d40269440abd6000000abd600000001100036eea0278003d08a054800493ebe4630d4025224096980000009698000001196186a0130b0041480000004148000000008900155c59fd0c350084400195c800000195c8000000044800927afa1861a00486e8073ac00000073ac00000313518697148c000db90000000db9000000c51461a805799001b740000001b74000002f46186a0167600031000000001ef000000008a0001865014000030d501f600061a502ab000c35504c900186a50a670030d450de40061a850f3500c3505)⟩
def crest425LLLRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LLLRRRLRPage1)
    [crest425LLLRRRLRPage0]
def crest425LLLRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010019444)
theorem crest425LLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x10d8,0x21b1)] :=
  cover _ crest425LLLRRRLRList crest425LLLRRRLRTree _ (by decide +kernel)
theorem crest425LLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x10d8,0x21b1)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x10d8,0x21b1)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3a66,0x3d09),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x10d8,0x21b1)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRLR
def crest425LLLRRRRLPage0 : Entry := .page
  ⟨⟨1,0,2,0x12b91,0x16b99,0x1ee7,0x10c3,0xa256,0x334c⟩,Move.read,
  (Bits.readTree 7 0x5da8000000c350000000c35000000045dc00fa0061a800000061a8006b10001e40493e171704d19c61a8061a800000061a8022dc8251c296740000030d400000030d4013884173615d630c620186a000000186a00cf4100089007a125013e00927c5fb10b7e903bde8c350000000c35006ed004b782f81c1328c30d400000030d401ab8614d58c2c207e800c350000000c350065b1000450027ac280a0002ab9adab630d401e24030d400000030d40201c0179c0c34b87b6007fda0000007fda01d7f800450023182e2b630d4022580190b400000190b40000000114008646bb418c350080fe0599a800000599a800000725a30d4022b8813bfe0000013bfe0000000114006ddca0280007a12a06c400927cbca50c2ae847a483d538000003d5380000071d230b7826e400ae9a000000ae9a000000011400493ebca91869f12dcc036460000003646000000e10061a8057990061a400000061a400000349061a804d8d00554800000055480000032c0186a0167600048e0000000342000000008a00030d5013e00061a501f4000c35502a900186a504150030d4509c40061a850be200c3505)⟩
def crest425LLLRRRRLList : ℕ → Entry := fun _ => crest425LLLRRRRLPage0
def crest425LLLRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3d09,0x3fac),(0x10d8,0x21b1)] :=
  cover _ crest425LLLRRRRLList crest425LLLRRRRLTree _ (by decide +kernel)
def crest425LLLRRRRRLPage0 : Entry := .page
  ⟨⟨0,0,0x3fc,0x10689,0x137b6,0x52c0,0xb09,0x81f0,0x77ca⟩,Move.read,
  (Bits.readTree 4 0xd12f00000186a000000186a00000008b21820f90c177800000c17001c2f8003c80927c2e5004fd70276686131800000613183f7182c7e186050f6720d026000000d0260402c0f6c461a803e9d01a4b0000001a4b00079024b0186a0138800203b0000001bdc000000008a00186a501400030d4501f60061a8502ab00c3505)⟩
def crest425LLLRRRRRLPage1 : Entry := .page
  ⟨⟨0,0,0,0xeb11,0xc255,0x19c7,0x12d1,0x7f07,0x5636⟩,Move.read,
  (Bits.readTree 7 0x10ede000002f060000002f060000001a608000002eb00000002eb0009c40000f00249f0b1bc47c58000005568400000556841388024f8a280800000c350000000c35004e200004380493e2e67178a200000186a000000186a00d0d1087b186a0000000f7dc000000f7dc07aba0b08186a0000000acaf000000acaf046570d51186a000000082de00000082de00000000880036ee5013c003d09501f000493e5f08186a00000006d160000006d16000000a8c0c35000000027318000002731800000004480124fac13c30d400000005a5a0000005a5a00000153d186a000000012f400000012f4000000ccf061a800000002ab00000002ab0000002359186a0000000053b0000000340000000008a00030d5014000061a501f5000c35502ab00186a504140030d4506e30061a85084900c3505)⟩
def crest425LLLRRRRRLList : ℕ → Entry :=
  Bits.lookupD (crest425LLLRRRRRLPage1)
    [crest425LLLRRRRRLPage0]
def crest425LLLRRRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest425LLLRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x10d8,0x1944)] :=
  cover _ crest425LLLRRRRRLList crest425LLLRRRRRLTree _ (by decide +kernel)
def crest425LLLRRRRRRLPage0 : Entry := .page
  ⟨⟨0,0,107,0x10816,0x13cfc,0x6016,0xbef,0x6e71,0x7dc1⟩,Move.read,
  (Bits.readTree 4 0xbe4500000186a000000186a00000008910007b70c350000000c350018370003c80927c2f0804de2461a8061a800000061a801cd082e0d1528904e201865000000186500d5150008a00927c584142ea1c30d4030d400000030d40208381559c61a8036c4c2befc000002befc05c040022c0124f979aa0c2dc8c350031cd00000031cd00000073e5186a0186a002458000000181f000000008b00186a501420030d4502b00061a85041b00c3505)⟩
def crest425LLLRRRRRRLList : ℕ → Entry := fun _ => crest425LLLRRRRRRLPage0
def crest425LLLRRRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLLRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] :=
  cover _ crest425LLLRRRRRRLList crest425LLLRRRRRRLTree _ (by decide +kernel)
def crest425LLLRRRRRRRLPage0 : Entry := .page
  ⟨⟨1,0,0,0x12d8e,0x10931,0x15be,0x46fa,0xa578,0x47ee⟩,Move.read,
  (Bits.readTree 7 0x2dbb000000c350000000c35000000057bc800000c350000000c350000000003c00aae62fbe4000000c350000000c350000000003c00927c2ed6257320000030d400000030d4009c4012b4530000000061a800000061a80215880021c0249f164905c06c0000061a800000061a802cab4387861a80000005d17c000005d17c2fcd421f030d4000000207fa00000207fa0e4b012f5186a0000000c77b000000c77b029450a040c35000000059dc80000059dc80e3f800448019f0a809f001b77280f9801e84a815380249f2d47061a80000002663400000266340000030ac30bc2000000fdd2000000fdd20000000112005572bc22185730000005fe40000005fe4000000008900249f5ab00618ec000000d964000000d9640000036f1186a00000001a660000001a66000000dd3c61a80000000344c000000344c00000395c186a0000000072e000000041a000000008a00030d5014000061a501f6000c35502ac00186a504cb0030d4508520061a8509b700c3505)⟩
def crest425LLLRRRRRRRLList : ℕ → Entry := fun _ => crest425LLLRRRRRRRLPage0
def crest425LLLRRRRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLLRRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3d09,0x3e5a),(0x1944,0x21b1)] :=
  cover _ crest425LLLRRRRRRRLList crest425LLLRRRRRRRLTree _ (by decide +kernel)
def crest425LLLRRRRRRRRLPage0 : Entry := .page
  ⟨⟨1,0,121,0x1081e,0xef22,0x187e,0x1fc0,0xa0d8,0x48ba⟩,Move.read,
  (Bits.readTree 7 0x14d740000030d400000030d40000001cd5e30d4030d400000030d4009c40000f00249f0bd54485cc61a805f274000005f2741388025e8510f83114c61a800000061a802e3a4002200249f164e22de7a0000030d400000030d401388014ac17b290cf9c186a000000186a00d450000890055735c798c350072fb0c1f9800000c1f987cf6868b061a803a45047a300000047a302630400224010c8d79de30d401f9a61a678000001a67805b821e5e186a00e7600c059000000c059022a0000890039fb5807061a783834429f000000029f00001782212186a00ea3509da20000009da2000170008a0033e1501400036ee502aa003d095041400493e5910461a8039ac424d000000024d000000026c5186a00fbe7089fa00000089fa000000008a002dc65a4a4614cc360d81d84c000001d84c000000022800aae5705d185100c978063f700000063f7000000d84c613a442150147a800000147a80000000228007a114050000927d75631856b122c60415d000000415d000000d5a4614bc44dac0b35c000000b35c000000022800493d7500184d711f850178d000000178d000000d42c614c8494d802f780000002f780000039b018656121530070900000003bb000000008a00030d5014000061a501f6000c355036200186a506f00030d450c9a0061a850e0100c3505)⟩
def crest425LLLRRRRRRRRLList : ℕ → Entry := fun _ => crest425LLLRRRRRRRRLPage0
def crest425LLLRRRRRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLLRRRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3e5a,0x3fac),(0x1944,0x21b1)] :=
  cover _ crest425LLLRRRRRRRRLList crest425LLLRRRRRRRRLTree _ (by decide +kernel)
def crest425LLLRRRRRRRRRPage0 : Entry := .page
  ⟨⟨1,0,1,0x110f4,0xeb37,0x1b0d,0x3211,0xa92d,0x4a14⟩,Move.read,
  (Bits.readTree 9 0x5ae8000000c350000000c350000000768b8c3500c350000000c350027100003c00927c2c899861a80618c400000618c41388037a44efa43b45861a800000061a80427c0002200249f16e622d9ca222e030d400000030d401e938105e0c350065e00c350000000c3500933984ffe30d401e25020e640000020e641319414d60c35007894074e080000074e08419980045001cfdad7ec30d401e2501ab8c000001ab8c0eae816a68c350081e98539e800000539e800fd05bf030d401bf5a147b800000147b80000000114006948a0280006aceb74d8c350078940504c800000504c800000601c30d401e250136b800000136b800000001140064b4a02800067c2a06c4006ddca099c007a12a0b0800927cb8cc0c3500765e84b218000004b21800000662c30d401a8e4126f600000126f60000400114005e9aba738c35007894045a000000045a000000000450016e32f1a630d401ed5a103c400000103c4000001dc40c35008ae203c270000003c2700000000450013d6280a000155caf77630d40235780dc5e000000dc5e000001df08c35009a068322c800000322c80000000450010c8af7ec30d40263f60b596000000b596000001dfb8c35008d69828be80000028be8000000045000dbba80a0000f422815600124faf7ba30d4021100090cc00000090cc000001de88c3500973001f6e0000001f6e0000000045000aae2f75830d4025cc006abe0000006abe000001da80c3500973001607800000160780000000450007a1280a0000927af52830d4025cc0045b800000045b8000001d1c0c3240be6e00c028000000c028000000045000493af3ca30bae21100018ca00000018ca000001cf60c2f90c3500031b000000031b00000043661868e0f51c004630000000212000000008b0001865014100030d501f700061a50363000c355063b00186a50ca10030d4513060061a85145f00c3505)⟩
def crest425LLLRRRRRRRRRList : ℕ → Entry := fun _ => crest425LLLRRRRRRRRRPage0
def crest425LLLRRRRRRRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLLRRRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x3e5a,0x3fac),(0x1944,0x21b1)] :=
  cover _ crest425LLLRRRRRRRRRList crest425LLLRRRRRRRRRTree _ (by decide +kernel)
theorem crest425LLLRRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3e5a,0x3fac),(0x1944,0x21b1)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x3e5a,0x3fac),(0x1944,0x21b1)] 1 0x45b3c = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3e5a,0x3fac),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x3e5a,0x3fac),(0x1944,0x21b1)] 1 0x45b3c = ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x3e5a,0x3fac),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRRRRRR
theorem crest425LLLRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] := by
  refine Covers.join 2 0x3e5a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] 2 0x3e5a = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3d09,0x3e5a),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] 2 0x3e5a = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3e5a,0x3fac),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRRRRR
theorem crest425LLLRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRRRR
theorem crest425LLLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x10d8,0x21b1)] := by
  refine Covers.join 3 0x1944 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x10d8,0x21b1)] 3 0x1944 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x10d8,0x1944)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x10d8,0x21b1)] 3 0x1944 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRRR
theorem crest425LLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x10d8,0x21b1)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x10d8,0x21b1)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3d09,0x3fac),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x10d8,0x21b1)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRRR
theorem crest425LLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] := by
  refine Covers.join 2 0x3d09 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] 2 0x3d09 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] 2 0x3d09 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRRR
theorem crest425LLLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRRR
theorem crest425LLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0,0x21b1)] := by
  refine Covers.join 3 0x10d8 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0,0x21b1)] 3 0x10d8 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0,0x10d8)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0,0x21b1)] 3 0x10d8 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLRR
theorem crest425LLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0,0x21b1)] := by
  refine Covers.join 2 0x3a66 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0,0x21b1)] 2 0x3a66 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0,0x21b1)] 2 0x3a66 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLLR
def crest425LLRLLLLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x20e8,0x108ba,0x1c531,0x200e,8,0x8417,0x3949⟩,Move.read,
  (Bits.readTree 7 0x1f9440000061a800000061a8000000346c401454619d800000619d800000001e00557316597c033a630d400000030d4000000000f20249f0bb684ec202636860d440000060d4418f2c2b3057d8c3281c6183c003806183c1bf14002200249f165f82f57417ce630ccc0000030ccc10c34166a185720d0d7124e700000124e703928000890055735d9a0c35007e1c879b880000079b8810d40797c61a8041338416cc00000416cc17758200e186a010f170dd53000000dd53034ac0008a0040165013f004323586d061a80438702c148000002c1480000025bd186a011d580ac5a000000ac5a000020008a0036ee50140003d095036000493e5a90061a80422e8206bc00000206bc00000388818671101e9057510000005751000000008a00249f5f764619c444d440be10000000be10000003e08186a0129b2017d500000017d5000000f88061a804d57c02fc00000002fc0000003665186a014701003ea0000000313000000008a00030d5014000061a501f6000c35502ac00186a504180030d45090e0061a850a7500c3505)⟩
def crest425LLRLLLLPage1 : Entry := .page
  ⟨⟨0,0,0,0x12518,0x1e582,0x29f0,7,0x9ee6,0x3f47⟩,Move.read,
  (Bits.readTree 9 0xe1900000030d400000030d40000001a9b80000030d400000030d4000000000f002ab98b2dd700000186a000000186a00053f000790124f85a931470a00000186a000000186a004e200e6114f2000000186a000000186a0119500008800927c5bf98b8a5000000c350000000c350081b7043e430a220000030d400000030d402306c14858c3500000008dbf8000008dbf8696105b6e30d40000001d69a000001d69a165d8183c0c3500000006b1b8000006b1b8528c863f230d4000000198ae00000198ae13d56195c8c350000000630d000000630d04d22000450018cba80a000192d280fb0019f0a8156001b77281b1001e84a820c00249f2e70030d400000017eda0000017eda1287a1a438c35000000043d700000043d700245000450018082eadc30d4000000108c400000108c40000000114005e9abba60c3500000004064000000406400000000450016e32f6b230d40000000efe4000000efe40000000114005572be940c28200000029c800000029c8000000004500124faf81430a74000000619a000000619a0000015600c3500a3a280d9c8000000d9c800000650461a785502802520000000251c00000342f186a000000003ab0000000309000000008a00030d5013f00061a501f5000c35502ab00186a506ef0030d450be80061a850d5000c3505)⟩
def crest425LLRLLLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLLLLPage1)
    [crest425LLRLLLLPage0]
def crest425LLRLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010422982)
theorem crest425LLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x21b1,0x3289)] :=
  cover _ crest425LLRLLLLList crest425LLRLLLLTree _ (by decide +kernel)
def crest425LLRLLLRPage0 : Entry := .page
  ⟨⟨0,0,0x26d6,0xf4f0,0x19db0,0x3b90,297,0x64ab,0x4bf7⟩,Move.read,
  (Bits.readTree 8 0xd64700000186a000000186a000000095b201f390c350000000c350002d70003c80927c2f870a2a0844888c070800000c070822dc0502054c8c3620460cb40000060cb418cd435382d95c19c6e306ee00000306ee0c7740011200f424a027c0124f8b1538bb070632e8c34c000000c34c0553a04e3c30ad81a74a2993e000002993e0cea40011400aae6b64e0c3500753e0a65c000000a65c0572f85f3230d401f7ee232d400000232d41222218ef8c3500801d8726300000072630270a0004500200b280a0002191ae9a230d40204941b31a000001b31a07c0e1aff8c35008384061da00000061da00d2000045001dc12ee2c30d4020ee815570000001557000000001140073f6bc750c350087bd04ae30000004ae30000000045001b7728156001e84a826700249f2c0c0186a01075607b120000007b120000009cb630a84234f60a702000000a702000000011600493eb3668615884d8f40bb8c000000bb8c0000030f218693157bf01ec30000001ea4000000f0f8c34d8aa36005c780000005c78000004658186a015fb1003e40000000309000000008b00030d5014000061a501f6000c35502ad00186a5041b0030d450a810061a850c9f00c3505)⟩
def crest425LLRLLLRPage1 : Entry := .page
  ⟨⟨0,0,0,0x11620,0x1d73b,0x4210,0,0x7d3c,0x5cf3⟩,Move.read,
  (Bits.readTree 6 0x329ec0000061a800000061a800000023b9c0000030d400000030d4003b98000f20249f0b116147c600000186a000000186a004e200b538aade000000c350000000c350070650004480493e2c46e2e5fe0000030d400000030d40218d216f30c350000000bebd800000bebd88cf806ea430d40000001edde000001edde144441ea70c3500000006194000000619403ebc80045001b77280a0001e84a80fb00249f2c552185bb00000077720000007772000000a88a30912000000a3be000000a3be000000011600493ebbe28c3500000001a208000001a208000004b74186a00000000dd40000000b66000000008b000c355014100186a502af0030d4505870061a8506f100c3505)⟩
def crest425LLRLLLRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLLLRPage1)
    [crest425LLRLLLRPage0]
def crest425LLRLLLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010422982)
theorem crest425LLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x21b1,0x3289)] :=
  cover _ crest425LLRLLLRList crest425LLRLLLRTree _ (by decide +kernel)
theorem crest425LLRLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] := by
  refine Covers.join 2 0x37c3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] 2 0x37c3 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] 2 0x37c3 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLLLR
def crest425LLRLLRLPage0 : Entry := .page
  ⟨⟨1,0,0,0x12fb6,0x1888d,0xf92,0x56c,0xa458,0x2cfb⟩,Move.read,
  (Bits.readTree 6 0x22fb00000061a800000061a8000000344dc0000061a800000061a8000000001e0055731612aa0000030d400000030d4002e6c000f20249f0b8026ab80000030d400000030d4009c401fb14f0400000186a000000186a00a0da0008500927c5dea2d8800000030d400000030d4013880112c2ecb80000030d400000030d40191500011000aae6b7bc305640000030d400000030d40191041a2c30d40000002bda2000002bda217a6200110008646bd7630d40000001a24c000001a24c000001075186a0000000b83d000000b83d00000000890036ee5013d003d09502a500493e59540c350000000509f800000509f800000561c61a800000022fc40000022fc4000000022400aae57050306f4000000b442000000b442000000011200493eb4d830c920000007db20000007db20000011d430d400000002d8e0000002d8e000001f6a186a000000008e4000000068f000000008900061a5013d000c35501f100186a504100030d4508480061a8509a900c3505)⟩
def crest425LLRLLRLPage1 : Entry := .page
  ⟨⟨1,0,0,0x12cec,0x15a8e,0x112a,0x2c50,0xa5a2,0x3d16⟩,Move.read,
  (Bits.readTree 8 0x3724000000c350000000c3500000005779800000c350000000c350000000003c00aae62fbb7800000c350000000c350005ae8003c00927c2c82440000061a800000061a8013880283cc0000030d400000030d400fd04000f20124f8b6c1200000186a000000186a00a9a60f78c195000000c350000000c35005f3c058e30d4000000252580000025258103261620c3500000007483800000748382a0980043001b772809c001e84a80f480249f2e9e30d40000001553c000001553c000001f60c35000000049160000004916000000004300155caccd186a00000007b8a0000007b8a000000bd230d40000000c896000000c896000000010e003d08a027400493ebe2461a8000000135d800000135d800000293461a80000000df4c000000df4c000000022000493d7de4617a400000074cc00000074cc000002136186030000000dae0000000dae0000008b061a80000000211800000021180000026a6186a0000000028a00000001b9000000008a0001865013c00030d501f200061a502a6000c355040d00186a506d70030d4509910061a850adb00c3505)⟩
def crest425LLRLLRLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLLRLPage1)
    [crest425LLRLLRLPage0]
def crest425LLRLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010422982)
theorem crest425LLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x21b1,0x3289)] :=
  cover _ crest425LLRLLRLList crest425LLRLLRLTree _ (by decide +kernel)
def crest425LLRLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0,0x120c1,0x17c22,0x21d7,51,0x8b17,0x3f6b⟩,Move.read,
  (Bits.readTree 8 0xbb9c00000186a000000186a00000008ae8000000c350000000c35000a230003c80927c2e55136f300000186a000000186a004e2009b11536100000186a000000186a004e200bbb15a9000000186a000000186a00b57a00088007a125013c00927c5fef16c0200000186a000000186a00c94109508bd1e800000c350000000c35006b0000044802ab9adbd861a240000061a800000061a8036db8322a30d4000000295f000000295f017a0c1a74186a0000000cde4000000cde400000000890040165013e0043235ddb0c3500000005fb08000005fb08000007bec61a80000002aa24000002aa24000000022400dbb9404f800f42540d740124f97a1e30d26000001272800000127280000014380c35000000042b480000042b4800000004500155cadd0e307b6000000b33a000000b33a000000011400493ebb7c0c217000000171d800000171d8000006e8430b3a0000002e0e0000002e0e000001bb48c31f00000005bd80000005bd80000045d861a8000000016840000001684000002b78186a00000000224000000018f000000008a0001865013f00030d501f500061a502ab000c355036100186a505820030d450a740061a850c8f00c3505)⟩
def crest425LLRLLRRLList : ℕ → Entry := fun _ => crest425LLRLLRRLPage0
def crest425LLRLLRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x21b1,0x3289)] :=
  cover _ crest425LLRLLRRLList crest425LLRLLRRLTree _ (by decide +kernel)
def crest425LLRLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0,0x12c31,0x13f57,0x1371,0x37dc,0xa6a5,0x42f7⟩,Move.read,
  (Bits.readTree 7 0x196ac0000061a800000061a80000002a35c0000061a800000061a8000000001e00557317e6100000061a800000061a8000000001e00493e1653060000030d400000030d4009c401497200000186a000000186a007eea0007900927c5b40b694800000c350000000c3500539b876a3089e0000030d400000030d4017a74135061a80000004928800000492881f2282a38c35000000064a600000064a60000000043801b772809d001e84a80f600249f2e1c18689000000b058000000b058000000d7830d400000014d140000014d14000000010e005b8cbc3861a800000025ba40000025ba4000000021c00aae561ec61a800000020170000002017000000297861a80000001a5d8000001a5d80000000220007a11404f000927d746061a800000014a580000014a5800000235430d40000000793a000000793a000000011200249eba4a185020000001cca0000001cca000000c0046146800000034dc00000034dc0000036aa18675000000084100000003ff000000008a00030d5014000061a501f5000c355035e00186a506df0030d4509a80061a850af200c3505)⟩
def crest425LLRLLRRRPage1 : Entry := .page
  ⟨⟨1,0,0,0x123c5,0x15112,0x1ade,0x3160,0x9b6f,0x4cb8⟩,Move.read,
  (Bits.readTree 8 0x5196800000c350000000c3500000007e09000000c350000000c350000000003c00927c2c1097c4800000c350000000c3500271005514b8f00000186a000000186a009d0e0008300927c5ca0b833800000c350000000c3500543b865230d40000002f72a000002f72a16a681fa0c350000000836500000083650329e843e186a0000000ca4c000000ca4c02f16000870036ee50139003d09501eb00493e59ba30a8e000001292e000001292e0000017586169400000204140000020414000000021c00aae57948c333800000386880000038688000004670c3500000002dfc0000002dfc0000000044000f422809d80124fad950c35000000022d400000022d40000007b48c35000000018c200000018c20000000044000927ade6461a8000000072d000000072d0000003193186a00000000d120000000d12000000fac61a800000001df40000001df40000034d0186a000000002d400000001bc000000008a0001865013c00030d501f200061a502a7000c355040f00186a506dc0030d4509a40061a850b0300c3505)⟩
def crest425LLRLLRRRPage2 : Entry := .page
  ⟨⟨1,0,100,0x12c60,0x14312,0x1c22,0x293e,0x9421,0x4023⟩,Move.read,
  (Bits.readTree 7 0x29fcc0000061a800000061a80000002111e0138830d400000030d4000000000f20249f0b8844c4600000061a800000061a8013880220452c4c3188061a800000061a802a5dc002200249f17c205b5a43dfc061a800000061a80350802cb0309741a80c30d400000030d401da1c1b22186a00ee7b11c870000011c870a7950f010c350078ba05eec8000005eec8143a00044801b772809f001e84a80f980249f2c3b630ab61f76e11c9e0000011c9e00000138e0c2c5873ca03dfa8000003dfa800000004500155cadad8308e61eaee0b508000000b508000000011400493ebb11186a0186a0037900002503790000000fff0c3500c35000d940001a00d94000000743461a8061a8003a880012403a8800000366a186a015e64005ca000000038a000000008a00030d5013f00061a501f4000c35502a900186a504cb0030d45079e0061a85090500c3505)⟩
def crest425LLRLLRRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLLRRRPage2)
    [crest425LLRLLRRRPage0,
     crest425LLRLLRRRPage1]
def crest425LLRLLRRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a001e2820001002a1d4)
theorem crest425LLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x21b1,0x3289)] :=
  cover _ crest425LLRLLRRRList crest425LLRLLRRRTree _ (by decide +kernel)
theorem crest425LLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x21b1,0x3289)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x21b1,0x3289)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x21b1,0x3289)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLLRRR
theorem crest425LLRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] := by
  refine Covers.join 2 0x37c3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] 2 0x37c3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] 2 0x37c3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLLRR
theorem crest425LLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLLR
def crest425LLRLRLLLLLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x5b47,0xbfae,0x177b0,0x406f,533,0x4e5e,0x53d4⟩,Move.read,
  (Bits.readTree 4 0x201420000030d400000030d400000014ae903b31186a000000186a000000000790124f85b040ab4685cdf0c340800000c34003ab205d4830d401c2822795200000279520f200100dc61a80466542efec000002efec001a00022c0124f96ded8c350097e3035bd80000035bd8000006ec5186a015db1028980000001a29000000008b00186a501420030d4502af0061a85036400c3505)⟩
def crest425LLRLRLLLLLList : ℕ → Entry := fun _ => crest425LLRLRLLLLLPage0
def crest425LLRLRLLLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLLLLLList crest425LLRLRLLLLLTree _ (by decide +kernel)
def crest425LLRLRLLLLRLPage0 : Entry := .page
  ⟨⟨1,0,721,0x12796,0x1c21a,0x18b5,35,0x8933,0x34df⟩,Move.read,
  (Bits.readTree 7 0x106240000030d400000030d4000000188480000030d400000030d4000000000f002ab98b24af01900186a000000186a000000000790124f858f04ef6c0000061a800000061a801388036f152640d70118688000001868809e1b0008600927c58a416c5f052081836900000183690a7f70a2b177f20d6db1869700000186970c375000880055735d54182c20be811864900000186490cb650e69186a00f2161576300000157630b3bf000880043235fe2186a00f5c40ca9b000000ca9b0003008d60c35007fbb0590a000000590a0000000044801b772809e801e84a815280249f2cfec61a80402b426e0c0000026e0c000002dee30d402108e10da40000010da40000000112005572ba0f1843c10cf2059940000005994000000008900249f59d20612984a41c0c6b0000000c6b0000002c27185b11447c0185d000000185d000000b0e0619844b5f0030b800000030b8000002afb186a01628900540000000034e000000008a00030d5014000061a501f6000c35502ac00186a504cb0030d4509040061a850a6800c3505)⟩
def crest425LLRLRLLLLRLList : ℕ → Entry := fun _ => crest425LLRLRLLLLRLPage0
def crest425LLRLRLLLLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLLLLRLList crest425LLRLRLLLLRLTree _ (by decide +kernel)
def crest425LLRLRLLLLRRPage0 : Entry := .page
  ⟨⟨1,0x4268,0x3fb0,0xeee7,0x1894f,0x20c7,15,0x73d6,0x3718⟩,Move.read,
  (Bits.readTree 6 0xe1c0000e3186a000000186a00000009bd601bd60c350000000c350000000003c80927c2e028a092859640c350000000c35002f3e044d058e342bb08617a400000617a40d9cc2d702e57c18a38309da00000309da0a2ee0011200f424a027c0124f8be09183a90c6f3185b700000185b70693c08d3861a803830061a800000061a802be54002280155cd6aef186a0108210c8a5000000c8a5000fe0d1e861a80447f0295400000029540000000022800f425405000124f960b18c350089090336a800000336a800000754e30cbc2682e0707000000070700000012ea0c3498a06980ce78000000ce780000049a8186a013eb200bb20000000718000000008b00061a50141000c35501f700186a502ae0030d4505850061a8507a300c3505)⟩
def crest425LLRLRLLLLRRPage1 : Entry := .page
  ⟨⟨0,0,0,0x1257a,0x1c168,0x248d,0,0x8a24,0x3eca⟩,Move.read,
  (Bits.readTree 9 0x6fe600000186a000000186a0000000cf6f00000186a000000186a000000000780155cc58fa3800000c350000000c350000000003c80927c2f2013f3300000186a000000186a004e2009f71550900000186a000000186a00af140008800927c591a0b933800000c350000000c35004e20053a45e7900000061a800000061a8036384002240155cd732e308be0000030d400000030d401c73a1b8b186a0000001415300000141530b7d6000890043235f458c350000000614180000061418000007f2461a80000002f554000002f554000000022400e7ed6206186a0000000ac9d000000ac9d0000008c6861a100000027a400000027a40000000022800cf854050000dbb940aa800f425410500124f96643186a000000095490000009549000000afa461a8000000209200000020920000000022800aae5674f186a00000006bb80000006bb80000009e2061a80000001575800000157580000000228007a114050000927d6783186a000000042590000004259000000e1046182c000000bbac000000bbac000000022800493d7869185d400000017b100000017b1000000b6d861a800000002d800000002d80000002c1b186a000000003e000000003e0000000b06c61a800000000f800000000f80000002309186a0000000017000000000f2000000008a0000c350140000186501f600030d502ac00061a50362000c35504ce00186a507a60030d450d500061a850eb700c3505)⟩
def crest425LLRLRLLLLRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLLLLRRPage1)
    [crest425LLRLRLLLLRRPage0]
def crest425LLRLRLLLLRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest425LLRLRLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3671,0x37c3),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLLLLRRList crest425LLRLRLLLLRRTree _ (by decide +kernel)
theorem crest425LLRLRLLLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] 2 0x3671 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] 2 0x3671 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3671,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLLRR
theorem crest425LLRLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLLR
def crest425LLRLRLLLRLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x782f,0xa59c,0x15bde,0x3fa9,7,0x52d8,0x4e6b⟩,Move.read,
  (Bits.readTree 5 0x224580235030d400000030d400000014ed8053dc186a000000186a000000000790124f85d6e0aba1047200c350000000c350027178490a2d280186b830d400000030d4011ed8001140124f8bc358c350071ec0c350000000c350062d284d25186a011a0d11090000001109008fa40bce830d4023dce1549800000154980070e00116007a12a028400927cbb5e461a804c0381b3b0000001b3b0000002b280c34f09fd781c668000001c6680000079ef186a014842014420000000bf9000000008b000c355014200186a501f90030d45041d0061a85058800c3505)⟩
def crest425LLRLRLLLRLList : ℕ → Entry := fun _ => crest425LLRLRLLLRLPage0
def crest425LLRLRLLLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLLLRLList crest425LLRLRLLLRLTree _ (by decide +kernel)
def crest425LLRLRLLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x2af8,0x43af,0xedba,0x18eb3,0x1fd1,0,0x766b,0x3202⟩,Move.read,
  (Bits.readTree 10 0xfa200000030d400000030d40000001e3e000ce430d400000030d4000000000f002ab98b360903575186a000000186a000000000790124f85ae21434809af3186a000000186a005a1108198b04784bf48c326000000c3260242f853805b65433a4861948000006194815bac0022401e849404f80249f17744300c618d3c2dace000002dace0b71c102f0c35006f020c350000000c35004cd480045002ab9accfc30d402107825d4a0000025d4a0dbde157e8c350087b7084038000008403821cd0584230d402247e1f444000001f44406a9000114008338b6b20c3500894a88a060000008a060333605c0e30d2c229c82109400000210940a970171b0c35008a0406b7b8000006b7b8039780045001f78280a0001fa92dc2c30d4022c0a1938600000193860000000114007d1ea055800802ca0830008646b7908c35008c8a860a500000060a5000000637c30d4023948170de00000170de00000001140073f6ba160c35008f38852bc00000052bc0000000045001b77280fb001e84a837800249f2f4e630d4022f8e10a860000010a860000010bbc61a8045ac815dc40000015dc4000000022c00927d61dd8c3500924f81f058000001f058000004358186a0129d602bb50000002bb5000000008b00124f583dc30d4026118033220000003322000001081c61a804d67c0332c000000332c000003e2630d402793a00eda0000000eda000001ec2186a013e7800389000000022700000000890001865013e00030d501f500061a502ac000c355041a00186a505870030d450e0e0061a85102c00c3505)⟩
def crest425LLRLRLLLRRLLList : ℕ → Entry := fun _ => crest425LLRLRLLLRRLLPage0
def crest425LLRLRLLLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3520,0x3671),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLLLRRLLList crest425LLRLRLLLRRLLTree _ (by decide +kernel)
def crest425LLRLRLLLRRLRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x2b51,0xff60,0x1ad35,0x23e1,4,0x7dbf,0x3c34⟩,Move.read,
  (Bits.readTree 10 0x6f9c00000186a000000186a0000000c06900000186a000000186a0000000f462003e1186a000000186a00000000078013d625011c0155cc58c5a807ea0c350000000c3500000005042010b1861a800000061a8006a78001e403d091404780493e16e104fa642cea86155800000615581d93020b62beb41090a30d400000030d400caee163316b660c86a186880000018688077f500089007a125013e00927c5e850bef6861290c350000000c350041e404488309221a9f630d400000030d40165240011400aae6b5188c35007b170c350000000c350078710607e30d4023a202dbe8000002dbe81df5019158c35008ed309c718000009c71865a90004500200b280a0002191ae97230d4023c30200ba00000200ba1076a1b478c3500906a0794880000079488378906ed830d40242d81c272000001c2720a1f20011400757ca0280007704bbf30c350091ff8579200000057920000000045001cfdaf50e30d4023a1413f040000013f040000000114006ddca06c4007a12a0b0800927cb09c861a804843c2428c000002428c0000021ff8c34b8879c8359e000000359c000000004580155cacb26186a010dbd0537c000000537c000000008b00249f5981230d40239d60758a000000758a0000012fa461a8048c100a1dc000000a1dc000000022c00493d652c8c350095f100bfc8000000bfc8000004a7c186a01322f00bf50000000bf5000000951830d4026a3a00bee0000000bee0000012a5c61a804da1c00be80000000be80000025498c35009b9c000be00000000be00000049a3186a0138b4000ad000000006a000000008b000061501420000c3501f9000186502b000030d5036700061a5041e000c355058c00186a507b10030d450ecc0061a8510ea00c3505)⟩
def crest425LLRLRLLLRRLRList : ℕ → Entry := fun _ => crest425LLRLRLLLRRLRPage0
def crest425LLRLRLLLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3520,0x3671),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLLLRRLRList crest425LLRLRLLLRRLRTree _ (by decide +kernel)
theorem crest425LLRLRLLLRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x3af5,0x4362)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x3af5,0x4362)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3520,0x3671),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x3af5,0x4362)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3520,0x3671),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLRRLR
def crest425LLRLRLLLRRRPage0 : Entry := .page
  ⟨⟨1,0x55f0,0x5532,0xd619,0x184cd,0x24b3,0,0x68f8,0x3c1f⟩,Move.read,
  (Bits.readTree 7 0x1e8aa00d4430d400000030d40000001475d03a56186a000000186a000000000790124f85fdb14f7109478186a000000186a005a750b7d8b273058f50c303000000c30302b63077645dae42ea9461a800000061a801e3b80022401e849404f80249f16825180d30d2771863000000186300a2f50c0cc61a803b3a061a800000061a8034148002280155cd7cb2186a01171b1442900000144290a6220863430d4023f5618b480000018b4801e6a00116008646b26bc61a80478c8281fc00000281fc000000022c00f425407e00124f96e1d0c35008d4003dc10000003dc10000005e46186a0122a6055560000005556000000008b00249f5bafe30d402592005fca0000005fca000001773461a804cff405ef40000005ef4000002efe0c35009c1b005e500000005e50000005e56186a013f86005c30000000351000000008b00030d5014200061a501f9000c35502b000186a5041e0030d4507ae0061a8509cc00c3505)⟩
def crest425LLRLRLLLRRRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x21bb,0xfbd2,0x1a024,0x304b,117,0x6385,0x4cb1⟩,Move.read,
  (Bits.readTree 8 0x35d100000061a800000061a800000025df80581a30d400000030d40010fe000f20249f0b930275fe198b63062200000306220ea601ea42ba820ef202fe7a000002fe7a0ba94179916a510c8cc1858f000001858f0701c00089007a125013d00927c5f108c1a3860e98b2d2800000b2d28227f84550307c6199302de4a000002de4a141c00011400aae6b2d00c2ca886f108e528000008e52835b905daa30d4022f1c298e000000298e0194e618568c35008aca88f668000008f66855fc0004500200b280a0002191ae6c830d40237681e0de000001e0de0dcb21a9e0c35008f150676780000067678158400045001dc12ed7a30d4024ae8172a600000172a60197c001140073f6bc998c35008f1084fd90000004fd90000000045001b7728156001e84a826700249f2c082186a011bfb08d470000008d47000000fe6c61a8044f441cacc000001cacc000000022800aae5696d8c35007d5f8285c800000285c800000004580124fad203186a0111e902d900000002d90000000a49430d4024b0a02d4e0000002d4e00000149c861a804ba3c02d200000002d200000029420c35009973002d000000002d00000004f03186a013a6e002450000000182000000008b0001865014200030d501f900061a502b0000c355036700186a5058b0030d450bf00061a850e0d00c3505)⟩
def crest425LLRLRLLLRRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLLLRRRPage1)
    [crest425LLRLRLLLRRRPage0]
def crest425LLRLRLLLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest425LLRLRLLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3671,0x37c3),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLLLRRRList crest425LLRLRLLLRRRTree _ (by decide +kernel)
theorem crest425LLRLRLLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] 2 0x3671 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] 2 0x3671 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3671,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLRRR
theorem crest425LLRLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLRR
theorem crest425LLRLRLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLLR
def crest425LLRLRLLRLLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x3bed,0xd0a0,0x18417,0x54e6,535,0x5332,0x6e2d⟩,Move.read,
  (Bits.readTree 4 0x1ee000000030d400000030d40000001464f02f91183ef00000183ef0085d000790124f85daf0a50d062888c350000000c3500630986d2230d40156b8264de00000264de119ca1113061a80485e42ed64000002ed6418e740022c0124f973518c35009ef30355980000035598000007733186a015acb024a000000018c7000000008b00186a501420030d4502af0061a85036400c3505)⟩
def crest425LLRLRLLRLLList : ℕ → Entry := fun _ => crest425LLRLRLLRLLPage0
def crest425LLRLRLLRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLLRLLList crest425LLRLRLLRLLTree _ (by decide +kernel)
def crest425LLRLRLLRLRLPage0 : Entry := .page
  ⟨⟨1,0,87,0x122f5,0x196fd,0x1deb,0x1dc4,0x9a39,0x4936⟩,Move.read,
  (Bits.readTree 8 0x344e800000c350000000c3500000005d01000000c350000000c350000000003c00aae62c17cc0304861a800000061a8000000001e40493e17844d63c61a8061a800000061a801388022e29442214b430d400000030d40195a60010a0124f8b838b78987c690c350000000c350057ee054b185080fe051867d000001867d0bd080cba30d40214702316800000231680e7321c5861a803de5c39fd00000039fd0147683ac0c35008510066d300000066d301f98800438019f0a809d001b77280f6801e84a815000249f2fd3186a00f8260a664000000a664000100866186a01023b09b070000009b070000d00088002dc6590c186a0103de08f9f0000008f9f0000009d71869f0f927084e100000084e100000000880027ac5013c002ab95a7c186a012528077260000007726000000cd1186a012b33063180000006318000000e39186a0148d105e5a0000705e5a0000000088001b775013c001e84501f000249f580b0c3500959c826ae00000026ae00000049cc61a804c38010c300000010c3000000002240055716b5430d402403c072200000007220000001a0b186a012e0e02f6e0000002f6e0000000089000f425013e00124f5bbd8c3500a35f01414800040141480000057be30d40243be037da00000037da000000011400124eba6f8c30689d1b0063a800000063a8000006f7461a784e5d401d080002001cf8000003383186a0167c5002af00000001ab000000008a0001865013f00030d501f500061a50360000c355063400186a50b1f0030d450e9d0061a850ffe00c3505)⟩
def crest425LLRLRLLRLRLList : ℕ → Entry := fun _ => crest425LLRLRLLRLRLPage0
def crest425LLRLRLLRLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLLRLRLList crest425LLRLRLLRLRLTree _ (by decide +kernel)
def crest425LLRLRLLRLRRPage0 : Entry := .page
  ⟨⟨1,0x4268,3,0x12bf2,0x1cac8,0x229f,0x637,0x9856,0x3674⟩,Move.read,
  (Bits.readTree 7 0x308d80000061a800000061a800000024c2a0258030d400000030d4000000000f20249f0b4822845030d4030d400000030d4009c401c6e29f0e1399a30d400000030d401f4a0001100124f8b8c1171470fa00186a000000186a00f5c208fb06169c32f0061a800000061a8042f242b31186a00eb661147b000001147b0c25f0c0ec61a8046218286200000028620000000022800dbb94050000f425407d80124f9767b186a011c9708f7e0000008f7e000000df1c61a8037b341ed50000001ed50000000022800aae57800185160decd054670000005467000000008a00249f5da10616cc37b340c938000000c93800000374a186a0186a00136c000000136c000000dc74619c04dc800311c000000311c00000353c186a01676000554000000037c000000008a00030d5014000061a501f6000c35502ac00186a504ce0030d4507a50061a85090d00c3505)⟩
def crest425LLRLRLLRLRRPage1 : Entry := .page
  ⟨⟨1,0x4268,0x1e2d,0xf88b,0x1573e,0x1b2d,0x222a,0x8f8d,0x4680⟩,Move.read,
  (Bits.readTree 10 0xd15c00000186a000000186a00000008266865930c350000000c350007060003c80927c2c9e1353a040c617a0d0000017a04055f008021529709dfd1863c000001863c07bb10008800927c5e60178dd0eb3216d7b0000016d7b06dd30a210c33c06ce80c350000000c35007c458632461a8041bdc4237c000004237c23a28373430d4021d7e19e480000019e480a52c1d28186a0112a70bbe3000000bbe304aff000890033e15013e0036ee501f3003d09502a800493e5f9e8c35008b0e850f000000050f0010330415230d4022bbc15bb40000015bb4079f210990c35008b8e84f220000004f220118780045001744a80a00017a6ac37a30d4022fc0135d800000135d8045d211758c35008bb6050090000005009014278468c30d4022eda13bfe0000013bfe0494200114005940a0280005a04b1928c35008c96849348000004934809c08004500161fa81560016e32c78e30d402321e100a200000100a20000013568c35008d0603b808000003b8080000000450013d6280a000155cad31230d4021f060cf04000000cf040000019358c35008a7182bff0000002bff0000000045000f42280a000124fafb4630d4021ef2085980000008598000001f1a8c35008825815c880000015c88000000045000927af99830d402348c031c800000031c8000001e708c350091db8063f000000063f00000079d430d4024fea00c820000000c82000001f04186a0133bb003a3000000023300000000890001865013f00030d501f500061a502ab000c355041700186a50be80030d450f700061a8510d700c3505)⟩
def crest425LLRLRLLRLRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLLRLRRPage1)
    [crest425LLRLRLLRLRRPage0]
def crest425LLRLRLLRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem crest425LLRLRLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3671,0x37c3),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLLRLRRList crest425LLRLRLLRLRRTree _ (by decide +kernel)
theorem crest425LLRLRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] 2 0x3671 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] 2 0x3671 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3671,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRLRR
theorem crest425LLRLRLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRLR
def crest425LLRLRLLRRLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x4913,0xaa7b,0x13649,0x3748,0,0x5737,0x6443⟩,Move.read,
  (Bits.readTree 6 0x1ad800000030d400000030d4000000106800ac1617ba60000017ba602580000790124f85c5d14444086f316992000001699203e800b5b0afec061358c350000000c350035f38004480493e2c36e2fb421a4222f798000002f79819eb215b88c3500837e8ac76800000ac7688819069da30d40240b21bdf0000001bdf00cc0a1d530c35008ebc852d400000052d401dea80045001b77280a0001e84a80fb00249f2c1e4186a0120cc0784b000000784b000000adbc30d4024d380a20e000000a20e000000011600493eb839861a804b2780acac000000acac00000309b0c35009b9680aaf8000000aaf80000060aa186a014771009a900000005e3000000008b00061a50142000c35501f900186a503670030d45063f0061a8507a800c3505)⟩
def crest425LLRLRLLRRLList : ℕ → Entry := fun _ => crest425LLRLRLLRRLPage0
def crest425LLRLRLLRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLLRRLList crest425LLRLRLLRRLTree _ (by decide +kernel)
def crest425LLRLRLLRRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4268,0x3283,0xea91,0x173a5,0x336e,0x99a,0x7195,0x4fdc⟩,Move.read,
  (Bits.readTree 7 0x388f00000061a800000061a800000026370058c630d400000030d40028d2000f20249f0b02014bf1051b8186a000000186a004e440ae48b3ca0534f8c350000000c3500321f0004480493e2c3bc303241b574275e400000275e40cae6173d0c350088f48a7e4000000a7e406ac38739c30d4023c7e241f000000241f019b521010861a804773c35e900000035e901dc4c22158c3500917f86220800000622083318000458019f0a80a1001b77280fc001e84a815700249f2c714186a01272007bff0000007bff0000009dac30d2e27b6a09ac20000009ac0000000011600493eb606861a804fd380beec000000beec000002c340c3500a63a80bd98000000bd98000005970186a01655400cf4000000076f000000008b00061a50142000c35501f900186a503670030d4506f70061a85086100c3505)⟩
def crest425LLRLRLLRRRLLLPage1 : Entry := .page
  ⟨⟨1,0x4650,0xb3d,0x11d4a,0x1a7ce,0x258f,670,0x8beb,0x3d5b⟩,Move.read,
  (Bits.readTree 6 0x31fa80000061a800000061a8000000254a40321230d400000030d40000ee000f20249f0b220275960b89c307a600000307a60dc201b9829b8c18b2a30c7c0004230c7c1cec2001100124f8b78d177ff0ba641711900000171190ab22084d8619cc3403850bb00000050bb02a640289b186a01080a10cc80000010cc80b5970b4c061a8045db02de34000002de3411d780022800dbb94050000f425407d80124f9726a185ca0f465079270000007927000000f9b06164c3cb8014dac0000014dac000000022800927d79b9186a01127f0313c0000003139000000da2061a544bb7c06e340000006e30000003dca186a015ce400bec0000000730000000008a00061a50140000c35501f600186a503620030d4506390061a8507a100c3505)⟩
def crest425LLRLRLLRRRLLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLLRRRLLLPage1)
    [crest425LLRLRLLRRRLLLPage0]
def crest425LLRLRLLRRRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000d481)
theorem crest425LLRLRLLRRRLLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x3af5,0x3f2b)] :=
  cover _ crest425LLRLRLLRRRLLLList crest425LLRLRLLRRRLLLTree _ (by decide +kernel)
def crest425LLRLRLLRRRLLRPage0 : Entry := .page
  ⟨⟨1,0x7d00,0x1c70,0xfa0e,0x1947b,0x2d95,199,0x658c,0x5240⟩,Move.read,
  (Bits.readTree 10 0x1a76e0000030d400000030d40000001296100000186a000000186a003219000790124f85c061345c09c40186a000000186a006d600e7015fe6093fd185c900002185c007ab80008800927c5c9c0bec30618e0c044800000c04483bc487900603b83565c5ad3c000005ad3c292d0002240155cd64b4186a00f8de16c8a0000016c8a0eed30bc5461a80481a446c200000046c202c4ac312d186a011e6c0f6e3000000f6e3097b80008a0039fb5d0d061a804887c37f980000037f9820ce035e5186a01243f0d04e000000d04e06cae0dae861a804929031f0c0000031f0c17e7837a7186a012b4c0bf04000000bf04047a20008a003442501400034a4501f60035675e07c61a804b050301ac00000301ac13820389c186a012c760a61a000000a61a0107c0008a00337f5e3f461a804af7828d680000028d680379c0022800cc75795a186a01258609a9f0000009a9f006190008a00325a502ac0033e1505840036ee506f0003d09507a600493e5ec3461a804900424ac00000024ac0000003f06186a01229b08a170000008a17000000008a002dc65852430d40230d80f5aa000000f5aa0000000116005572b295c61a803ed1c151400000015140000000022c00927d69770c3500855801eb48000001eb480000053a2186a010b540273f000000273f000000008b00124f5a53030d402288202c420000002c420000014b0861a804720c02c040000002c0400000296b0c3500903d002be00000002be00000050f5186a01279f00262000000017f000000008b0001865014200030d501f900061a502b0000c355041e00186a506f80030d4510340061a85119c00c3505)⟩
def crest425LLRLRLLRRRLLRList : ℕ → Entry := fun _ => crest425LLRLRLLRRRLLRPage0
def crest425LLRLRLLRRRLLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLLRRRLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x3f2b,0x4362)] :=
  cover _ crest425LLRLRLLRRRLLRList crest425LLRLRLLRRRLLRTree _ (by decide +kernel)
theorem crest425LLRLRLLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x3af5,0x4362)] := by
  refine Covers.join 3 0x3f2b ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x3af5,0x3f2b)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRRRLLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x3af5,0x4362)] 3 0x3f2b = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x3f2b,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRRRLLR
def crest425LLRLRLLRRRLRPage0 : Entry := .page
  ⟨⟨1,0,130,0x12034,0x19a05,0x268f,0x226f,0x92a8,0x5219⟩,Move.read,
  (Bits.readTree 8 0xae120000030d400000030d400000017aa20000030d400000030d4000000000f002ab98b04cf005dc186a000000186a000000000790124f85ba84d2f83d48061a800000061a80520843e80b272080710c350000000c35009809858b8bf110777c8c350000000c35008bcc06b78c350086d60c31a000000c31a0b03487308c350085e5869c100000069c10225980044001b772809e001e84a80f800249f2c10461a803eacc278a400000278a40005c253a30d40249721100800000110080000000112005572b5bf186a011a3d070c400000070c4000000d190c3500905c02ddc0000002ddc0000000044800f422809f00124fac1d030d402470408fd80000008fd800000160d0c350094a801a500000001a500000000045000927afb5a30b5226048031b600000031b6000001ee88c31c89dc880634800000063480000050fa30d402765000dfa0000000dfa000001edd186a01388000235000000016f00000000890001865013f00030d501f500061a502ab000c355041700186a506eb0030d4509ba0061a850a6c00c3505)⟩
def crest425LLRLRLLRRRLRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x2f67,0xd4cd,0x14597,0x2d8a,0xdad,0x7393,0x5c11⟩,Move.read,
  (Bits.readTree 10 0x1c27c0000030d400000030d40000001fde414a4c30d400000030d4009c40000f00249f0b5ba27b14083682f4cc000002f4cc0abe010ed161960a265183490000018349062e20008900927c5ce90bf6405db489da78000009da783e938482a30d401cdd030d400000030d4027bfe16300c35008eda077d680000077d684b3d8654a30d40247161cd32000001cd3213da81b398c3500921687144000000714404fbe86f7e30d4024cd21a1fc000001a1fc0d8da0011400663abba20c35008e19059488000005948820da071c030d402453216810000001681008d940011400632ea02800064b4a05580067c2a06c4006ddca0830007a12a099c00927cbce58c350091b3857b480000057b48211c0758630d402493e1585c000001585c080b200114006020bde08c3500921885473800000547381f18078fa30d4024d62156d400000156d40822c00114005dd6be510c3500922b05180800000518081cf687a2e30d3c244e8135a200000135a20518600114005c4ea0280005d12a0558005e9abec78c3500921d04c420000004c420135507c2e30d402466e1208600000120860257e00114005ac8bf3f8c34e891a2045c180000045c180669000450016812fea030d4024d02105240000010524001f00011400587ea0558005b8cb020c61a804b48c1c5fc000001c5fc000000022c00aae565408c35009306829200000002920000000004580124fad847186a012db5038840000003884000000b02c30d402687204e360000004e36000000011600249eb59bc61a804f1f405c880000005c88000002b4b8c3500a136805c400000005c400000056a9186a01452f005c000000005c0000000ad6a30d4028d08005be00000005be000001ea3186a014adb00203000000013c00000000890000c350140000186501f700030d502ae00061a50365000c35504d300186a50d5d0030d45130c0061a85147500c3505)⟩
def crest425LLRLRLLRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLLRRRLRPage1)
    [crest425LLRLRLLRRRLRPage0]
def crest425LLRLRLLRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001003f2b4)
theorem crest425LLRLRLLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3520,0x3671),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLLRRRLRList crest425LLRLRLLRRRLRTree _ (by decide +kernel)
theorem crest425LLRLRLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x3af5,0x4362)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x3af5,0x4362)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRRRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x3af5,0x4362)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3520,0x3671),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRRRLR
def crest425LLRLRLLRRRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xc82,0x10fee,0x1b2fe,0x367a,9,0x82d1,0x4d82⟩,Move.read,
  (Bits.readTree 11 0x345940000061a800000061a800000024ffe027e830d400000030d400278a000f20249f0bdd4276da0ba0c3089000000308900db3814af14eb30e2c6185bf00005185bf0e6030008900927c585545b1fc44e0461260000006126032d64264e178cb0e18e186a000000186a00f68e0008a0055735b680613c03557461a800000061a803dec43093186a00f0ea0fd48000000fd48061470008a0043235d56c61a8043f24453e800000453e82df5037ee186a010f1f0eaee000000eaee08e220008a0039fb5ef7c61a8044eec358a400000358a418c4c3d49186a010b4c0d5de000000d5de05f550008a00362a5f8cc61a80431f434de40000034de417e003eaa186a010d260cc11000000cc11051210008a0035055fc8c61a80436ec32d5c0000032d5c1489c3f5e186a010e0a0caf9000000caf90531a0008a0034735fe0861a8043bd832ae40000032ae415ad43fcb186a010b4f0bec8000000bec803c1e0008a00341150140003442502ac0034a4504180035675fa5861a80450ec256400000025640000000022800cf85418e800dbb941e9800f425424480124f961518c35008547044fc00000044fc0000004bc7186a010cf207ad60000007ad6000000008b002ab9587d030d2c203740c0e0000000c0e0000001301461a80441b414f0c0000014f0c000000022c007a114050800927d661d8c31e0891a01f7c0000001f7c000000458918686121e202dba0000002dba000000008b00124f5956c30be4244f602e180000002e180000012f94618884a7e402da40000002da40000026060c3330922a802d600000002d600000048f61869612e0000253000000018f000000008b0001865014200030d501f900061a502b0000c355041e00186a506fa0030d4511a40061a85130d00c3505)⟩
def crest425LLRLRLLRRRRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x1f8b,0xfe50,0x18bce,0x34db,0x18f6,0x79f2,0x57cd⟩,Move.read,
  (Bits.readTree 9 0x671a000000c350000000c35000000048f9004b7c61a800000061a8004bec001e40493e16e84509c0147e061a800000061a801770429322c4e21710430c160000030c160bfcc001120124f8b0298bb56063f98bfed800000bfed86b4d057ca30d401b24a30d400000030d40259c21aec0c35008a9408391800000839185a528799030d4023b5c1f16a000001f16a18c2a101d061a804706c31b5c0000031b5c1b5c8214d8c35008f1205f7b8000005f7b832f78004580192d280a10019f0a80fc001b7728157001e84a81b200249f2c4fc186a011e010ba88000000ba880629008c5230d4023d1e1683400000168340b02e00116006020b1d4461a8047e202aee8000002aee8123b824430c3500907004e5f8000004e5f8128800045801744a80a10017a6ac8fe186a012662085660000008566000000008b002dc659c4e30d3e24bb6105d200000105d20000000116005572b637061a8043b48158780000015878000000022c00927d6bd70c3500914c018cc00000018cc00000057fb186a013306018b400000018b4000000b04c30d40273cc0189e000000189e0000016080c3500a1d50024080000002408000005557186a0144cb0029700000001b6000000008b0001865014100030d501f800061a502af000c355036600186a508670030d450cad0061a850e1600c3505)⟩
def crest425LLRLRLLRRRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLLRRRRPage1)
    [crest425LLRLRLLRRRRPage0]
def crest425LLRLRLLRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem crest425LLRLRLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3671,0x37c3),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLLRRRRList crest425LLRLRLLRRRRTree _ (by decide +kernel)
theorem crest425LLRLRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] 2 0x3671 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRRRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] 2 0x3671 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3671,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRRRR
theorem crest425LLRLRLLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRRR
theorem crest425LLRLRLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLRR
theorem crest425LLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLLR
def crest425LLRLRLRLLPage0 : Entry := .page
  ⟨⟨0,0,0x3f83,0xc729,0x17194,0x68ff,212,0x4be1,0x6edc⟩,Move.read,
  (Bits.readTree 4 0x18be4000005de80000005dd400000027928085c02ffd8000002ffd800000000f20249f0b505a3cc245e45e0c4000005e0c4000002c88175130b6e0177b000000177b003aaf0008a00927c5e68461a8042a20355f400000355f40e5c42d668c350092d68368b800000368b8000006efd186a017bcf0242a00000019ed000000008b00186a501420030d4501f80061a85035d00c3505)⟩
def crest425LLRLRLRLLPage1 : Entry := .page
  ⟨⟨1,0,0,0x123b7,0x1cbe1,0x2674,0,0x85fa,0x417c⟩,Move.read,
  (Bits.readTree 8 0x39fc800000c350000000c35000000054b8800000c350000000c3500000006975800000c350000000c350000000003c009eb12808e00aae62c800c0000061a800000061a8000000001e40493e178909fe2000000c350000000c3500271004e20aadc000000c350000000c3500590e8004400493e2c55c5b9240000061a800000061a8033aec28882f6600000030d400000030d401b59e0011200aae6b8c3185da00000186a000000186a00e53b0d910c350000000a64b000000a64b061370728c61a80000003350800000335080000000224010059404f8010c8d7c4630d4000000184840000018484000001f92186a0000000bc34000000bc3400000000890039fb5864061a80000002ac1c000002ac1c000000022800dbb9407d000f4254104c0124f960811862c00000090640000009064000000aec461a8000000216500000021650000000022800aae572471838c000000551f000000551f000000008a00249f5e8ec6111c000000b9cc000000b9cc000003a861859300000017180000001718000000eab8618940000002e040000002e0400000209461a800000001b240000001b240000036e6186a000000002360000000182000000008a0001865013e00030d501f400061a502aa000c355036000186a505820030d450b2b0061a850c9200c3505)⟩
def crest425LLRLRLRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLRLLPage1)
    [crest425LLRLRLRLLPage0]
def crest425LLRLRLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000caf1)
theorem crest425LLRLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLRLLList crest425LLRLRLRLLTree _ (by decide +kernel)
def crest425LLRLRLRLRPage0 : Entry := .page
  ⟨⟨0,0,0x4e5d,0xb2f1,0x14f84,0x7ac7,294,0x356c,0x7bb4⟩,Move.read,
  (Bits.readTree 4 0x409000000061a800000061a800000025dea0c8a830d400000030d400109c000f20249f0b2c50a2bb04a698c350000000c3500271b86d062c3521854430488000003048810a62001140124f8b2adc607083a66c5a868000005a8682ba9c2fc20c35008347059098000005909800620004580249f2e93a186a013fbe06a890000006a8900000082ad186a017ce30237c000000180e000000008c00186a501430030d4502b10061a85041d00c3505)⟩
def crest425LLRLRLRLRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0x4936,0xd73e,0x18330,0x39c7,0,0x6609,0x4b99⟩,Move.read,
  (Bits.readTree 9 0x3c59c016a461a800000061a8000000265a80378030d400000030d4000000149d40605d186a000000186a000f3f0007900f4245011e0124f85bf80a6c00490e0c350000000c350030a6843022d9061569a30d400000030d400813614630b986057668c350000000c35004cc180045003d09280a000493e2e9382fd20182ac30d400000030d40195ea1eba8c35006d4c0c350000000c3500769580045002ab9acb28186a010f81175860000017586104aa0a55a30d4022b7c267f400000267f41a42c15b5861a8044c68436e000000436e02a64c2d300c35008da087acd8000007acd8322e05b60186a0118b80fb7f000000fb7f078900008b003dcc50142003e8f501f9004016502b00043235b92a30d40234021ef10000001ef100efde1783861a7847520378580000037858121b00022c00f1156f978c35008e30061f880000061f880fd100045801dc12e18a186a0120e20a9ba000000a9ba000040008b0039fb5c7f630bf6247b211a380000011a360000000116006ddca06ce007a12a0df400927cbb6c861a80467741de10000001de100000036c90c350090d7829f500000029f5000000004580124faed0d186a01287b02dfc0000002dfc000000dbd830d402669202b6c0000002b6c000001b8a461a804e40802af40000002af40000037230c35009de8802ab00000002ab0000006b90186a013fef002290000000161000000008b0001865014200030d501f900061a502b0000c355036700186a504d50030d450d670061a850f8800c3505)⟩
def crest425LLRLRLRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLRLRPage1)
    [crest425LLRLRLRLRPage0]
def crest425LLRLRLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000caf1)
theorem crest425LLRLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLRLRList crest425LLRLRLRLRTree _ (by decide +kernel)
theorem crest425LLRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRLR
def crest425LLRLRLRRLLPage0 : Entry := .page
  ⟨⟨0,0,0xc76,0xf2f3,0x1b9de,0x66d0,431,0x6ed4,0x82e6⟩,Move.read,
  (Bits.readTree 4 0x281080000061a800000061a8000000264dc05f982fddc000002fd5a03f00000f20249f0bf0b146740b52c186a000000186a00e51d0dba4609384007032cd80000032cd8159ec29258c35009dd98365c000000365c0007404fbc186a0186a0022a800000019d3000000008b00186a501420030d4501f80061a8502ad00c3505)⟩
def crest425LLRLRLRRLLList : ℕ → Entry := fun _ => crest425LLRLRLRRLLPage0
def crest425LLRLRLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLRRLLList crest425LLRLRLRRLLTree _ (by decide +kernel)
def crest425LLRLRLRRLRLPage0 : Entry := .page
  ⟨⟨1,0,0,0x12508,0x1c4e1,0x2bbb,592,0x9936,0x42c4⟩,Move.read,
  (Bits.readTree 7 0x6489800000c350000000c35000000049c440000061a800000061a8001dac001e40493e171004e0e80000061a800000061a802710021622a0260000030d400000030d40204e0001120124f8bb8f172fb00000186a000000186a00f94d09e3860ac80000061a800000061a80440382ad1186a000000186a000000186a014fdc0008a0043235bc3c61a800000046ac80000046ac832c5c3142186a0000000f903000000f9030b3c70008a0039fb5d0a861a800000027d5c0000027d5c000000022800dbb9407d800f42540d880124f97af7186a00000008f040000008f04000000804230d40000000fb82000000fb820000000116005572b02ec611140000014e200000014e20000000022c00927d7f5118490000000318a000000318a000000ff8c6138400000060000000006000000003caa1861f00000009ba00000006bb000000008a00061a50140000c35501f600186a5041a0030d45085d0061a8509c600c3505)⟩
def crest425LLRLRLRRLRLPage1 : Entry := .page
  ⟨⟨0,0,65,0x10cca,0x19045,0x3e63,730,0x85ef,0x617f⟩,Move.read,
  (Bits.readTree 10 0x1ac180000030d400000030d400000010f8f00000186a000000186a004e22000790124f8585a89fb38c3500c350000000c35002713058ec50eb01d4c061a800000061a80566fc002240249f1607d1673f0a140186a000000186a01708a0aae86095840bc061a580000061a58563f832e7186a00fb1012edf0000012edf1262f0e2c861a804043430db00000030db01ca783c75186a010f450b90e000000b90e06cd10f99861a8047b582cb60000002cb601a4543f5b186a0100070ae2b000000ae2b065b60008a0031975014000325a501f60033e1502ac0036ee50362003d095041800493e580c830d402000e1562600000156260c7b6103a461a803de142a220000002a220187e80022c00c1c960aa0c3500893d8529c800000529c82fa8841dc186a0116310918600000091860284e0008b002fae501420030105846430d40219080ffdc000000ffdc0000000116005e9ab110861a8040f881e788000001e788000000022c00b71964980c35007ebe838818000003881800000004580155cad272184a610a8c04fe20000004fe2000000008b00249f5a2fe309fe24dc805aea0000005aea0000017a78c34f89d0380ccb8000000ccb800000506c186a016602009c90000000656000000008b00061a50141000c35501f800186a507b00030d450caa0061a850e1400c3505)⟩
def crest425LLRLRLRRLRLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLRRLRLPage1)
    [crest425LLRLRLRRLRLPage0]
def crest425LLRLRLRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem crest425LLRLRLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x37c3,0x3914),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLRRLRLList crest425LLRLRLRRLRLTree _ (by decide +kernel)
def crest425LLRLRLRRLRRPage0 : Entry := .page
  ⟨⟨0,0x4650,0x47b,0x108eb,0x19914,0x51b6,10,0x6a57,0x6c4d⟩,Move.read,
  (Bits.readTree 7 0x349300000061a800000061a8000000216800193830d400000030d40011b01302a02df31869e000001869e0433e0007900f4245011e0124f85d4a89bdb83a980c350000000c350048b3843fa29d8c199da30d3a0000030d3a219da001140124f8b8d70ba5007b660c243000000c24307ae304160186a00fce014c480000014c480dc9709d1430d4020d201d322000001d32213a4415dc461a7c4960838f480000038f48282142e448c35008ca005999000000599903d6d800458019f0a80a1001b77280fc801e84a815800249f2e28a186550e9d6075660000007566000000cc3e30b7e1de120a0d4000000a0d4000000011600493eb4ba061a8051a000bc88000000bc880000027a60c34f0abb380d720000000d720000006469186a016fa0008b100000005ac000000008b00061a50142000c35501f900186a503670030d4506f90061a85086400c3505)⟩
def crest425LLRLRLRRLRRList : ℕ → Entry := fun _ => crest425LLRLRLRRLRRPage0
def crest425LLRLRLRRLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3914,0x3a66),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRLRRLRRList crest425LLRLRLRRLRRTree _ (by decide +kernel)
theorem crest425LLRLRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] := by
  refine Covers.join 2 0x3914 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] 2 0x3914 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x37c3,0x3914),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] 2 0x3914 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3914,0x3a66),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRRLRR
theorem crest425LLRLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRRLR
def crest425LLRLRLRRRPage0 : Entry := .page
  ⟨⟨0,0,0x5501,0x82f1,0xbf43,0x423a,268,0x699e,0x6540⟩,Move.read,
  (Bits.readTree 6 0x7a2c000002645a00000260800000017e360000030d400000030d400c284000f00249f0b779107160d21416f870000016f8704e200f280a4e785add0c1e8800000c1e8037bc8004480493e2d2d82e7141d2162c2be000002c2be15b2a1a2d0c35007bbd07a370000007a37033dd87cbc30d401f2ba111700000011170020e400114007a12a028000927cb2fd861a8040680199300000019930000002a808c1b408c12024dd00000024dd000000004580124fadca030b9a25ca205c2c001aa05c2c0000015a00c205099c0009f080000009e6800000545a182ea1458500a33000000061f000000008b00061a50141000c35501f700186a503650030d4505870061a8506f100c3505)⟩
def crest425LLRLRLRRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0x149a,0xfad3,0x19c5e,0x4b62,150,0x6cd1,0x6604⟩,Move.read,
  (Bits.readTree 8 0x1b79c0000030d400000030d40000001299801822186a000000186a00214e000790124f85bac09e2582ee00c350000000c350046610400229dd01a8fa3091c000003091c1fa86001140124f8b77c8bbdc86afb0c350000000c3500792c87c4c30d4020e8629a940000029a941d1621325861a80471584af80000004af803adf828dc8c34e88d9a88f718000008f7186b8e05202186a01186d0de5b000000de5b0938f0008b003874501420039fb5a79430d402305018ad80000018ad8100501645461a80460e42ea60000002ea601ea342dd40c35008c8b857610000005761038fd0004580192d280a10019f0a80fc801b772820f001e84a826a00249f2dde9186a011dc7076a000000076a0000000cafc30d402230c0a2fa000000a2fa000000011600493eb94d861a80456580af28000000af28000002a7a8c3338ac0900df70000000df700000061a8186a0162350085400000005d1000000008b00061a50142000c35501f900186a503670030d45091d0061a850a8800c3505)⟩
def crest425LLRLRLRRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRLRRRPage1)
    [crest425LLRLRLRRRPage0]
def crest425LLRLRLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000caf1)
theorem crest425LLRLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRLRRRList crest425LLRLRLRRRTree _ (by decide +kernel)
theorem crest425LLRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] 3 0x3af5 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRRR
theorem crest425LLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLRR
theorem crest425LLRLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 2 0x37c3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] 2 0x37c3 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] 2 0x37c3 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRLR
def crest425LLRLRRLLLPage0 : Entry := .page
  ⟨⟨1,0,0xeb9,0x11a8a,0x183a7,0x2044,261,0x7628,0x3a19⟩,Move.read,
  (Bits.readTree 7 0x1d2000000061a800000061a80000003281c0000061a800000061a8000000001e005573163d8e03b4630d400000030d4000000000f20249f0b4644cb3025e6c60e2c0000060e2c182003b38a80a85c768c350000000c350053718004380493e2eee0b71a066e70c350000000c350055be843a060ec8342e45eddc000005eddc1d104002240155cd67d630d401c47a2849800000284980da981593186a00ef5910eb00000010eb0051610b180c35007fca88ebf8000008ebf842cb8004480200b2809f002191addcc61a803f2e833ad80000033ad807288313830d402139a17aa80000017aa801b30001120073f6ba6c1869c0f1310a58b000000a58b00000000890036ee501f3003d095041200493e5ecb0c350080f30499b800000499b8000004020308c42516c0ebac000000ebac0000000114005572b3aa0c2bd8835082f360000002f36000000004500124fae2783095a26b720626a000000626a000001b6d1869f15a1201f860000001f77000000d1c461a804ec64030680000003068000003241186a016afd00521000000034c000000008a00030d5014000061a501f5000c35502ab00186a504cc0030d450a730061a850bd900c3505)⟩
def crest425LLRLRRLLLPage1 : Entry := .page
  ⟨⟨1,0,0xc12,0x11bda,0x15f86,0x1f9f,207,0x7c8e,0x3ba6⟩,Move.read,
  (Bits.readTree 7 0x5bdd800000c350000000c35000000045928109a861a800000061a800126c001e40493e1679897c084ceb0c1c4800000c1c482f18072a14e1b0b562186a000000186a00a3460008700927c5d3b16a460ebba1855a000001855a0b55308280c11a06d280be49800000be4983e3e80044802ab9acddc61a80393a0510fc00000510fc1bad8299c30d401e4c8214d600000214d60aeac00112008646b71f186a00ed230c320000000c320010af0cbd0c347882ea0586100000058610004180044801b772809f001e84a815400249f2f310614803e12c2030c000002030c0000026bb185a41055405f420000005f42000000008a00249f5d340c3500a92f01a868000001a868000006dc061a805d8ac076380000007638000002a3830d402d9ec011dc00000011dc000001076186a01734d0070d0000000475000000008900030d5013e00061a501f3000c35502a800186a504130030d4508500061a8509b600c3505)⟩
def crest425LLRLRRLLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRRLLLPage1)
    [crest425LLRLRRLLLPage0]
def crest425LLRLRRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest425LLRLRRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRRLLLList crest425LLRLRRLLLTree _ (by decide +kernel)
def crest425LLRLRRLLRLLPage0 : Entry := .page
  ⟨⟨1,0,0x1d1f,0x10ca5,0x18130,0x218c,16,0x693c,0x3b93⟩,Move.read,
  (Bits.readTree 7 0x185aa0000030d400000030d400000012287017ae186a000000186a000000000790124f8599426d561647c30950000003095009fc81b405321830e245ffe8000005ffe817afc287858bfc2d090618cc00000618cc1be340022001e849404ec0249f175b05d73434d20619d000000619d01c1f03da060eec383144c268000004c26808050002200155cd620e30a1e1da721ce1c000001ce1c001c8131e186a00fae70db58000000db58005df000890043235a3f8c350084e905fe80000005fe8000000597461a80453402a370000002a370000000022400dbb9404f800f42540aa00124f9720430d40233a0124ee00000124ee000001bef1869d11a6a0874000000087400000000089002ab95877c61a804457c180cc00000180cc000000022800927d7184185b112103032980000003298000000d4fc618dc4cd340643000000064300000030fc61a8052b4c03580000000351800000340e186a015b10005c50000000396000000008a00030d5013e00061a501f4000c35502aa00186a504ca0030d4509060061a850b2000c3505)⟩
def crest425LLRLRRLLRLLPage1 : Entry := .page
  ⟨⟨1,0,0x1182,0x116f1,0x18fb8,0x23b7,70,0x84b2,0x3c24⟩,Move.read,
  (Bits.readTree 8 0x315140000061a800000061a80000002470c05cf430d400000030d4000000000f20249f0bc844cba4261e460e9c0000060e9c1e1d427c05459c391d861a800000061a802a884002200249f166142dccc159c2309b000000309b016a16160e1827e0d38617b240000017b240852f000890055735ccd0c350076d409c4d8000009c4d8346506d3861a803e2e83f164000003f164132a800224010c8d7c1430d40217781bc9e000001bc9e074f21fd1186a0105bc0b7f3000000b7f3009cb000890039fb583f861a8042f9c283000000028300000000022800dbb9407d000f42540d780124f9650a186a0113b308d5a0000008d5a000000a930616c042b841e85c000001e85c000000022800aae571cd1868810ab605f580000005f58000000008a00249f5d2e8616b449c040c728000000c7280000037ea1866b12e150188e000000188e000000c6f186a01446c00b4c0000000b4c000000e02061a8050f74018a400000018a4000002b29186a016889020bc0000000001000000008a0001865014000030d501f400061a502aa000c355036000186a505820030d450a760061a850bdd00c3505)⟩
def crest425LLRLRRLLRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRRLLRLLPage1)
    [crest425LLRLRRLLRLLPage0]
def crest425LLRLRRLLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest425LLRLRRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x3671),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRRLLRLLList crest425LLRLRRLLRLLTree _ (by decide +kernel)
def crest425LLRLRRLLRLRPage0 : Entry := .page
  ⟨⟨1,0x4650,682,0x11ee8,0x19e1d,0x25b3,0,0x6f0c,0x46ff⟩,Move.read,
  (Bits.readTree 8 0x66bd00000186a000000186a0000000bc4700000186a000000186a0000000dbf0000001869500000186950000000078013d625011c0155cc58c26009670c350000000c350000000003c80927c2ca713a0d00000186a000000186a004e200cea2a54a14a5230d400000030d40132380010e0124f8b8142d902179a630d400000030d4016a161c022f3e41a52e30d360000030d3617f920011000aae6b13b185300cc981861000000186100c88d09798c350081440ab3d000000ab3d057ea84e4061a803d8484374400000437441867400224010059404f8010c8d695630d40207561a404000001a40401bf81534186a0102dd0ca81000000ca8100c4d00089003b825ad60c3500756285f128000005f128025200044801cfdadbd061a4c3b8482c2f8000002c2f80000030ee30d402228e14f220000014f2200000001120067c2a027c006ddca06ba007a12a0af800927cb9dd186a01007c099060000009906000000d8c8c3048778f83fca8000003fca800000004480155cac5ee30d141f8e80e3b4000000e3b40000019e1186361051d055fb00000055f10000000089001e845013f00249f5d52c61a804893813b280000013b280000038e0186391193d0348f000000348f000000008a00124f5b71461810460a0062d800000062d8000003af518652119f300b740000000b74000000ec1861a80493fc016dc00000016dc000003952186a016f3c002760000000186000000008a0001865014000030d501f600061a502ac000c355041800186a506ed0030d450dfd0061a850f6300c3505)⟩
def crest425LLRLRRLLRLRList : ℕ → Entry := fun _ => crest425LLRLRRLLRLRPage0
def crest425LLRLRRLLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3671,0x37c3),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRRLLRLRList crest425LLRLRRLLRLRTree _ (by decide +kernel)
theorem crest425LLRLRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] 2 0x3671 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x3671),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLLRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] 2 0x3671 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3671,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLLRLR
def crest425LLRLRRLLRRPage0 : Entry := .page
  ⟨⟨1,0x2af8,279,0x11f35,0x172aa,0x21f9,1,0x7365,0x490c⟩,Move.read,
  (Bits.readTree 8 0x66eb00000186a000000186a0000000a473000001869b000001869b000000ca7500000186a000000186a00000000078013d625011c0155cc58b17807900c350000000c350000000003c80927c2ff44cae461a8061a800000061a801388436f14f7300000186a000000186a004e21083a2b2621904030d400000030d40138840010e00f424a02720124f8b7cc5ab88325c061a800000061a802b80436a8bc8a06edf8c350000000c35005cb800043802ab9ac5e0c26786dab8c350000000c350061be84ce8c35007fc90a9b9000000a9b9052a804ef0c350079ce094a880000094a8844b38004400200b2809e002191ad360c35008776072bb80000072bb8180f858d0c35007dbd068af80000068af810a305b60c34f8760c0641c000000641c00e8980044001c3a2809e001cfdade20c349070fa05fb28000005fb280c7906118c30d872b70596f000000596f007f280044001ab3ae388c28c872b704f548000004f5480004000440019f0a80f8001b7728206001e84a831400249f2eae0c2c486d8f04b7b0000004b7b0000607308c2e888693847a300000047a300000000440016e32fa40c2d9075c1040450000004045000000004400155cac8ec61950448c01c794000001c794000002c0430d4026d120bd58000000bd580000000112003d08a027c00493ebbaa186a012e8504a140000004a14000000944861a8048be00d7bc000000d7bc000000022800493d77211854711323017400000001740000000de3861838439ec02ddc0000002ddc0000035e830d3e2e0b000d440000000d44000001e4b186a0173560030700000001e300000000890001865013e00030d501f400061a502aa000c355041500186a5079b0030d450f550061a85116b00c3505)⟩
def crest425LLRLRRLLRRList : ℕ → Entry := fun _ => crest425LLRLRRLLRRPage0
def crest425LLRLRRLLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRRLLRRList crest425LLRLRRLLRRTree _ (by decide +kernel)
theorem crest425LLRLRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLLRR
theorem crest425LLRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLLR
def crest425LLRLRRLRLPage0 : Entry := .page
  ⟨⟨1,0x4650,3,0x125da,0x17941,0x1df0,0x1885,0xa600,0x443f⟩,Move.read,
  (Bits.readTree 8 0x6cfc00000186a000000186a0000000bdf900000186a000000186a000000000780155cc58746804e20c350000000c350000000003c80927c2f1026bc030d4030d400000030d4009c401310527942823461a800000061a8034ab40021c0249f163f45bce83d90061a800000061a8031ad83688615d03140061a800000061a8036d14212630d4022b8822c5c0000022c5c120aa128818696000000cc90000000cc9002bf809c18c350075b30662f000000662f02e9c800448019f0a809f001b77280f9801e84a815380249f2d3a061a803e63427bb80000027bb8025702cd830d401d398126a000000126a000c5a00112005b8cb7ee185b40e9cc07ee20000007ee20000000089002ab95e240c2cc8831003619000000361900000059046192061a801639000000163900000000224007a11404f800927d6b68186891372004cd10000004cd1000000d06861a0835d600dbcc000000dbcc000000022800493d7cb230d4030d4003a3e0000003a3e000001fd8186a0186a000a040000000a04000000d7c861a0845b00018ac00000018ac0000022a2186a0138800030b00000001eb000000008a0001865014000030d501f500061a502aa000c355041600186a5079f0030d450b260061a850c8b00c3505)⟩
def crest425LLRLRRLRLPage1 : Entry := .page
  ⟨⟨1,0,60,0x1273b,0x14e63,0x1dad,0x1f1d,0x8a17,0x461d⟩,Move.read,
  (Bits.readTree 7 0x29fc80000061a800000061a800000020b6a00fa030d400000030d4000000000f20249f0b8d097d9000000c350000000c350027100409147a70e560186a000000186a00bbcd0008700927c5f442d9a618a0030d400000030d401889217563081e1e41e30d400000030d401b4721c9230d401ce1e23fae0000023fae12d961f1830d401de3e1c0d8000001c0d80d39c00110006ddca0278007a12a03e000927cb1a6185790e351095d300000095d30077f0a3c8c2af07b1703f0d0000003f0d000000004480155cadf08611283d5dc172340000017234000000022400927d64251850a1201d035640000003564000000cf28c3500c35000f208000d00f208000005b2c61a8061a80022a000068022a0000003547186a016760005810000000361000000008a00030d5013f00061a501f4000c35502aa00186a504c90030d4507980061a8508fd00c3505)⟩
def crest425LLRLRRLRLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRRLRLPage1)
    [crest425LLRLRRLRLPage0]
def crest425LLRLRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest425LLRLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRRLRLList crest425LLRLRRLRLTree _ (by decide +kernel)
def crest425LLRLRRLRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0,0x124fc,0x19e40,0x25aa,0x498,0x8a3c,0x42fe⟩,Move.read,
  (Bits.readTree 7 0x17d240000030d400000030d400000011e7900000186a000000186a000000000790124f85e64278c60000030d400000030d4009c401368295800000030d400000030d401fc20001100124f8b0db170eb00000186a000000186a00dd7f0c320c34b000000c350000000c350078478749861a8000000426c800000426c82790c2090186a0000000a4f2000000a4f20000008a4061a800000026cb40000026cb4000000022800cf854050000dbb9407d400f42540aa80124f964b6186a00000008f9c0000008f9c000000a8c061a80000001f5b8000001f5b8000000022800aae570c4185430000005afe0000005afe000000008a00249f5e7c861370000000c08c000000c08c000002d01186a00000001c1e0000001c1e00000092ac61a8000000026d800000026d8000002667186a0000000061400000003e4000000008a00030d5014000061a501f6000c35502ac00186a504ce0030d4508590061a8509c000c3505)⟩
def crest425LLRLRRLRRLLPage1 : Entry := .page
  ⟨⟨1,0,791,0x12050,0x18638,0x2913,0x1449,0x936c,0x4a88⟩,Move.read,
  (Bits.readTree 7 0xba9100000186a000000186a000000089b6003c90c350000000c3500033d0003c80927c2c1e89c7b0c3500c350000000c3500271005e40a3a003da40c350000000c35007d000004400493e2ca18594903020061a800000061a804f6a033d62ffc41e27e30c740000030c742441e1f52186a00f70c1416f000001416f0f89b088d061a803dfe03464400000346441a03c0022800dbb9404fc00f425407d00124f96686186a0104db0910f000000910f001cb0b11461a804197c1f7d8000001f7d8000000022800aae57367185940fc8f05d260000005d26000000008a00249f5f8bc614784a5d40c634000000c6340000034811868e15c2001d110000001d11000000d26461a245703c027f800000027f8000003733186a01644800599000000039a000000008a00030d5014000061a501f6000c35502ac00186a504ce0030d4507a30061a85090b00c3505)⟩
def crest425LLRLRRLRRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRRLRRLLPage1)
    [crest425LLRLRRLRRLLPage0]
def crest425LLRLRRLRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem crest425LLRLRRLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3520,0x3671),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRRLRRLLList crest425LLRLRRLRRLLTree _ (by decide +kernel)
def crest425LLRLRRLRRLRPage0 : Entry := .page
  ⟨⟨1,0,924,0x112c8,0x182c9,0x3cb7,458,0x7532,0x5c1d⟩,Move.read,
  (Bits.readTree 9 0xc75c00000186a000000186a00000008e6000aac0c350000000c35000b060003c80927c2fc30991083a980c350000000c3500426804e9052b4c27a0061a800000061a803deac002240249f17a8c2e284165cc3092600000309261c9d413460c350075750c0a3800000c0a3881c185c8030d4020d8e1fa42000001fa421269a19a40c3500866d86841800000684183a9106d2630d40206861807000000180700d5521c098c3500858305aa00000005aa0031860004500192d280a00019f0a80fb001b7728156001e84a81b100249f2f3d030d40209401597200000159720bac81d670c350082a2853e080000053e082d02000450018082f6ee30d4020ebc13d620000013d620a44a1e750c3500814d0441d800000441d8077700045001744a80a00017a6afb2830d40216760fb84000000fb840000000114005b8cb08ec61a803f99c1d3c0000001d3c0000000022c00aae566a90c23288147829298000002929800000004580124facbba184d113b2d02e160000002e14000000b8c861a305a10406fd40000006fd4000002a701860c1651b009e200000009e2000000a11830cda25ce200b000000000b000000015ab186a016a9400358000000024400000000890001865014000030d501f600061a502ac000c355036300186a5085f0030d450ca20061a850e0b00c3505)⟩
def crest425LLRLRRLRRLRList : ℕ → Entry := fun _ => crest425LLRLRRLRRLRPage0
def crest425LLRLRRLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3671,0x37c3),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRRLRRLRList crest425LLRLRRLRRLRTree _ (by decide +kernel)
theorem crest425LLRLRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] 2 0x3671 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3520,0x3671),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLRRLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] 2 0x3671 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3671,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLRRLR
def crest425LLRLRRLRRRPage0 : Entry := .page
  ⟨⟨1,0,95,0x121be,0x16e93,0x2a2e,0x966,0x84de,0x49e7⟩,Move.read,
  (Bits.readTree 8 0xb05a0000030d400000030d40000001947a0000030d400000030d4000000000f002ab98b1cd0012c0186a000000186a00022f000790124f858e712f9b11170186a000000186a0084d00bbf1493e0e5a0186a000000186a00e7400008800927c597f0b74d88b400c350000000c3500750f06ad0615d03711c61a800000061a80402b82038186a00fea71158a000001158a0b63a08f9861a8044f78396bc00000396bc258c4261e186a00f76f0d0e7000000d0e70884a09cd861a8040f2430ad80000030ad81ec640022800c9694050000cf85407d800dbb940ab000f42540d840124f96899186a00ffb308f6b0000008f6b0067c0a81861a8040028224b000000224b0000140022800bd356b81186a0104b9084ce00000084ce000000008a002dc65bad061a803ea241eaf8000001eaf8000000022800aae57631184fc10ab50591c000000591c000000008a00249f5fe44613584c7180bda0000000bda0000002e07186a0186a001bb80000001bb8000000af6861a8061a800266c000000266c000003dba186a016a94004e3000000032d000000008a00030d5014000061a501f6000c35502ac00186a5063a0030d450a7c0061a850be400c3505)⟩
def crest425LLRLRRLRRRList : ℕ → Entry := fun _ => crest425LLRLRRLRRRPage0
def crest425LLRLRRLRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRRLRRRList crest425LLRLRRLRRRTree _ (by decide +kernel)
theorem crest425LLRLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLRRR
theorem crest425LLRLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLRR
theorem crest425LLRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRLR
def crest425LLRLRRRLLPage0 : Entry := .page
  ⟨⟨1,0,0,0x12248,0x19855,0x26a9,0,0x89f5,0x43fd⟩,Move.read,
  (Bits.readTree 7 0x1c2c80000061a800000061a8000000325a40000061a800000061a8000000001e005573163da40000030d400000030d4000000000f20249f0bce44eb940000061a800000061a80138802b00557e00000061a800000061a801388033f0571fc0000061a800000061a802dd340022001e849404f00249f162c02da6a0000030d400000030d40195be142e17ad800000186a000000186a00d74f000890055735c4e8c321800000c350000000c3500703106b8861a8000000380a400000380a404f0400224010c8d7b6a30c12000001760000000176000000010830c350000000591b000000591b0000000045001b772809f801e84a815480249f2ca9030c0e00000118f800000118f80000019020c1e90000002c528000002c52800000004500124faf730308640000005c4e0000005c4e0000011a78c3500000000e240000000e240000004a9861a8000000031f800000031f8000002b78186a000000005120000000361000000008a00030d5013f00061a501f5000c35502ab00186a504170030d4508560061a850a7100c3505)⟩
def crest425LLRLRRRLLPage1 : Entry := .page
  ⟨⟨1,0,284,0x12173,0x16ffc,0x26e8,15,0x86cd,0x446e⟩,Move.read,
  (Bits.readTree 6 0x2e4f00000061a800000061a80000002313c0712230d400000030d4000ecc000f20249f0bf004caa0445c061a800000061a801b3902e1c528041d4c061a800000061a802106037ac56b3c2e7fc61a800000061a802de500022001e849404f00249f1650c2d8ae19bea30d340000030d34198e4157317abd0d2201867300000186730d83f000890055735d080c350072e68c20d000000c20d06fce0715861a8045e84376d000000376d005a1800224010c8d7e3830a0a199ba1521800000152180001000112007a12a03e600927cb3af0c2fb87ffa8444f800000444f80000041a030ce41d99e0aa16000000aa16000000011400493eb07c8c350098ef01aa28000001aa2800000798861a804f21807ce80000007ce8000003a10186a017132009490000000611000000008a00061a5013f000c35501f500186a503610030d4506ea0061a85090500c3505)⟩
def crest425LLRLRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRRRLLPage1)
    [crest425LLRLRRRLLPage0]
def crest425LLRLRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest425LLRLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRRRLLList crest425LLRLRRRLLTree _ (by decide +kernel)
def crest425LLRLRRRLRPage0 : Entry := .page
  ⟨⟨1,0x4650,0xa3c,0x11172,0x19514,0x2f33,0,0x6a65,0x5046⟩,Move.read,
  (Bits.readTree 7 0x17e640000030d400000030d4000000121f301351186a000000186a00001a000790124f858a513ae605bbe184e000000184df058b70d181497f0e290186a000000186a0081fb0f2316119092da186a000000186a009fc600088007a125013c00927c59dd0b843062538c34b800000c34b85ccf85a105ffd43256c5fe08000005fe082c59c002240155cd759a30d401c6f02914c000002914c120521d68186a00f32f110be00000110be069d50f660c35007d0f0780e000000780e0276f0004480200b2809f002191ac12a30d4020b50176d600000176d60000011388c350089338592900000059290000000045001cfdac89c30d40217181494600000149460000000114006ddca03ec007a12a082a00927cb48d0c350086fa048ef00000048ef0000004ea030d401ee620ee12000000ee060000000114005572bb6c8c2a187e9802e508000002e50800000004500124fafe1e30a2621cba05d180000005d180000011d9c6183445b2c058a800000058a80000023cc0c35008f58805820000000582000000436c186a01592f0044800000002e5000000008b00030d5014200061a501f9000c35502af00186a504d10030d450a7c0061a850c9800c3505)⟩
def crest425LLRLRRRLRPage1 : Entry := .page
  ⟨⟨1,0,0x32f8,0xeb7a,0x13518,0x4424,16,0x646e,0x4f4b⟩,Move.read,
  (Bits.readTree 7 0xde10000d6186a000000186a00000008f1b80da20c31f800000c31f8000004bf12ab606919186a000000186a00150c0008700f4245012c0124f85beb89c070464f8c350000000c35002f23058b8575fc2994c61a800000061a800f2442611161d00a88f186a000000186a0098e40008a007a125013f00927c5b9745d02c323b061a800000061a802c210341c185e60d68e17d760000017d760a22a0008a0055735eb7861a803c774506e400000506e4291a83ec9186a010358110b500000110b50880a084ee30d402002a1fa86000001fa860fc6e0011600802ca0282008646b141061a80422542a9a4000002a9a40000025f18c350087d384ae90000004ae90000000045801b77280a1001e84a81b280249f2d20a1860010f2a06c800000006c80000000b31830bee22e580a808000000a808000000011600493eb1798619f04d0840ca38000000ca380000020978c2e88a23980e1a8000000e1a800000571d186a015db2009fa000000066b000000008b00061a50142000c35501f900186a503670030d4508640061a850a8400c3505)⟩
def crest425LLRLRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRRRLRPage1)
    [crest425LLRLRRRLRPage0]
def crest425LLRLRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest425LLRLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRRRLRList crest425LLRLRRRLRTree _ (by decide +kernel)
theorem crest425LLRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRRLR
def crest425LLRLRRRRLPage0 : Entry := .page
  ⟨⟨1,0,79,0x11fbc,0x1864d,0x3207,0xbc4,0x8ccb,0x4df3⟩,Move.read,
  (Bits.readTree 9 0xbfc100000186a000000186a000000090dc00fa00c350000000c3500024f8003c80927c2f03898d9000000c350000000c35004e20049a4537d81e78061a800000061a803a6f0002240249f179842e2121ec8030d400000030d401f85013c20c34f06fa00bf45000000bf45087150604c30d401f50a23cee0000023cee1a398193a8c35007abc07e5d0000007e5d05cf980045001cfdaea4430d401c5561e4ee000001e4ee168121b618c3500838b86bba8000006bba84f0300045001ab3af09830d402368419006000001900611c2c1d0c8c3500824b85ec88000005ec8842138766e30d4020154120fe00000120fe01cac0011400632ea02800064b4a03ec0067c2a06c4006ddca099c007a12a0b0800927cbe198c35007a908448980000044898000004074186a00f694081d200000081d2000000008b002dc658a5430d401f61c0f168000000f1680000000116005572b20d06132847e98152080000015208000000022c00927d63aa8c28609372017b480000017b4800000775830d362977c035b000000035b0000001d430c34e0a23f804b080000004b080000043ea186a016760004900000000328000000008b00030d5014100061a501f7000c35502ae00186a505890030d450bee0061a850d5700c3505)⟩
def crest425LLRLRRRRLPage1 : Entry := .page
  ⟨⟨1,0x4650,0,0x11e6b,0x15ef1,0x32ed,0x87e,0x94e4,0x4f9e⟩,Move.read,
  (Bits.readTree 6 0x185640000030d400000030d4000000119e000000186a000000186a00158f000790124f85f1612dcf00000186a000000186a009c4009d80a59e800000c350000000c350077890004480493e2fa645c1d80000061a800000061a803f90829da186a00000017b6a0000017b6a10ef00c9e061a800000042674000004267430f643835186a00000009b7d0000009b7d011150008a0036ee50140003d09501f600493e5fdac61a80000002028000000202800000024fb0c26d00000029f280000029f2800000004580124faf8a430d4000000065a200000065a2000001f560c3500000000d320000000d320000004679186a00000000954000000064e000000008b00061a50141000c35501f700186a503640030d45063b0061a8507a400c3505)⟩
def crest425LLRLRRRRLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRLRRRRLPage1)
    [crest425LLRLRRRRLPage0]
def crest425LLRLRRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest425LLRLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] :=
  cover _ crest425LLRLRRRRLList crest425LLRLRRRRLTree _ (by decide +kernel)
def crest425LLRLRRRRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,133,0x10c06,0x17ed6,0x4c29,67,0x72fa,0x6dcb⟩,Move.read,
  (Bits.readTree 9 0x32b340000061a800000061a800000020dde00fa030d400000030d40001ec1299c0266d186a000000186a003ea60007900f4245011e0124f85ac309ac4088b80c350000000c3500426d86d4c533083574c61a300000061a303f910002240249f16751174470d940186a000000186a00e8c50cdac61a7c3ab9c60ca40000060ca449eb83e95186a0111c40f6a4000000f6a408b500834c30d40226821b390000001b3900edbc001160073f6b160461a8044d0432ad40000032ad41b72823ad8c350089a085f1b8000005f1b8327a00045801ab3ac96f186a0118c70b455000000b45505e160975030d4023c201566600000156660af7a001160064b4a02840067c2a0560006ddca083a007a12a09a600927cb387461a8044a9c216880000021688006dc29ca0c35008c6783fb20000083fb200000000458016e32d9c0186a0102870772b000000772b000000008b002ab95c0ba3077a1f8fa09e360000009e36000000011600493eb7cb461a7c4a59810b880000010b88000002f990c342882d8016db80000016db8000000045800927ae085185e111bbf014e400000014e4000000c14830cd4254aa014a000000014a000000183a461a805d20c0147800000014780000022058c34f8a15d801ce8000a801ce800000461a186a017356000fa00000000c0000000008b0000c350142000186501f900030d502b000061a50367000c35504d500186a507b10030d450d660061a850ed000c3505)⟩
def crest425LLRLRRRRRList : ℕ → Entry := fun _ => crest425LLRLRRRRRPage0
def crest425LLRLRRRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3af5,0x4362)] :=
  cover _ crest425LLRLRRRRRList crest425LLRLRRRRRTree _ (by decide +kernel)
theorem crest425LLRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 3 0x3af5 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x3af5)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] 3 0x3af5 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3af5,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRRRR
theorem crest425LLRLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x37c3,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRRR
theorem crest425LLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 2 0x37c3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] 2 0x37c3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] 2 0x37c3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRRR
theorem crest425LLRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLRR
theorem crest425LLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x4362)] := by
  refine Covers.join 3 0x3289 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRLR
def crest425LLRRLLPage0 : Entry := .page
  ⟨⟨0,0,0x1655,0xe937,0x19ab0,0x6b9f,10,0x523b,0x8683⟩,Move.read,
  (Bits.readTree 7 0x345e00000061a800000061a800000021f920259230d400000030d400000013beb05069186a000000186a00122e0007900f4245011e0124f858174510f02177861a800000061a801e4b826d4152e309600186a000000186a00a6720c1f0591f4319c461a800000061a80358f40022801e849405000249f17b33174fc0d174186a000000186a00ee21083e0304fc1b332291c800000291c81452211acc6164c3737861a800000061a80409ac0022c013d61405080155cd65c98c3500742d09e298000009e29869f78515c186a00fa8310d620000010d620b8230a9b830d3e2011a1d586000001d586131ec0011600802ca0284008646b68fc61a803cec8312dc00000312dc1cf0c2fbc8c34f878688553a000000553a02b1d00045801cfdae26b186a01015e096000000009600028c30008b0036ee501f9003d095041e00493e5dd8c308f022c580c72a000000c72a000001a71c61438560180abf8000000abf8000003f4c0c2ff8ac750095b000000095b000000744c186a0186a00056e0000000477000000008b00061a50142000c35501f900186a502b00030d45091e0061a850b4000c3505)⟩
def crest425LLRRLLList : ℕ → Entry := fun _ => crest425LLRRLLPage0
def crest425LLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LLRRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] :=
  cover _ crest425LLRRLLList crest425LLRRLLTree _ (by decide +kernel)
def crest425LLRRLRLLPage0 : Entry := .page
  ⟨⟨1,0,0,0x1295d,0x173f6,0x2090,0xef7,0x939e,0x3d7d⟩,Move.read,
  (Bits.readTree 7 0x380e000000c350000000c3500000006167000000c350000000c350000000003c00aae62c65940000061a800000061a8000000001e40493e17c4099e3000000c350000000c35003bd605dc0aa32800000c350000000c35002710071d8ae1d000000c350000000c35005bbe00044003d092809e00493e2cd505b5b80000061a800000061a80332dc2dae2f9dc0000030d400000030d40197de0011200aae6bbd5186a000000182e400000182e40e4020f4e8c3500000006c098000006c098000000044802191ac3a630d40000001818400000181840000012e68c35000000055b880000055b88000000045001b77280a0001e84a815500249f2d48c30ae800000112d600000112d6000001c688c19e8000002b5d0000002b5d000000004500124faf0623091a00000061320000006132000001c3e8c2f18000000c208000000c20800000497861a800000004af00000004af0000003293186a00000000470000000032f000000008a00030d5013f00061a501f5000c35502ab00186a504170030d4508570061a850a7200c3505)⟩
def crest425LLRRLRLLPage1 : Entry := .page
  ⟨⟨1,0x4650,305,0x11e19,0x180ba,0x2ef8,862,0x7954,0x4bf9⟩,Move.read,
  (Bits.readTree 8 0x5ea5800000c350000000c350000000472d40b44c61a800000061a8002104001e40493e16c4c4d83825e8061a800000061a801eda43e5c52c080000061a800000061a802994c25a62ba801994230d400000030d40184740011200f424a027a0124f8b87116eb80b8451869d000001869d0d7c20e4e0bc55864200c350000000c350071c087b7c6021429f7461a800000061a803a0f400224013d61404f80155cd61f1186a00d6c61866f000001866f0eb8008c8061a803e070579d800000579d836250002280118c164b9186a00f7ee13f570000013f570c58e0973461a8041a0832c100000032c100073c0022801067166d0186a0104bb0c6f4000000c6f40012409ee861a803d5302fdb4000002fdb40003c0022800fa3d4050001005940ab0010c8d68bd186a00f8d70b9aa000000b9aa000000ac2461a80429f02c1f4000002c1f4000000022800e7ed6d6b186a0103a50a45a000000a45a000000008a0036ee501f6003d095063a00493e5caf8619ec3b468229c000000229bc0000022150c1c206cbb02ab10000002ab1000000004580124fac4ad1841a101d302df50000002df5000000eb40c35007bfa00eab8000000e9e00000064de30c7e20b4a018e200000018e2000001f2d186a013fcb0042c000000033f000000008900030d5013f00061a501f4000c35502ab00186a504180030d450c9d0061a850eba00c3505)⟩
def crest425LLRRLRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRLRLLPage1)
    [crest425LLRRLRLLPage0]
def crest425LLRRLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002a1d4)
theorem crest425LLRRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3a66,0x3d09),(0x21b1,0x3289)] :=
  cover _ crest425LLRRLRLLList crest425LLRRLRLLTree _ (by decide +kernel)
def crest425LLRRLRLRLPage0 : Entry := .page
  ⟨⟨0,0,0,0x11cd8,0x1566f,0x3a5b,0x1312,0x90e6,0x576d⟩,Move.read,
  (Bits.readTree 6 0x5fe9000000c350000000c350000000437980000061a800000061a800000024a680000030d400000030d40064b6000f201e848a023c0249f0b36e12f2c00000186a000000186a009c400c8f8a717800000c350000000c35006cd18004480493e2cbf22e26a0000030d400000030d40202ec19898c350000000ba62000000ba620873a87b5430d40000002169000000216901935e1138c61a800000028e1c0000028e1c049f40022c00dbb94050400f425407dc0124f966d18c30580000042120000004212000000522b1845000000055710000005571000000008b00249f5a2b63089e0000005f060000005f060000018f88c3500000000ea30000000ea300000050d1186a00000000a49000000068c000000008b00061a50141000c35501f800186a503660030d45063f0061a8507a900c3505)⟩
def crest425LLRRLRLRLPage1 : Entry := .page
  ⟨⟨1,0,35,0x12d0f,0x12eee,0x1c6d,0x30fc,0xa829,0x412d⟩,Move.read,
  (Bits.readTree 7 0x18a900000061a800000061a80000002e3c40000061a800000061a8000000001e0055731613620138830d400000030d4000000000f20249f0b110263000000030d400000030d4009c401798298721c74030d400000030d4015458001100124f8b43b16f3e0f640186a000000186a00d7550eba0c35006aaa8c21f800000c21f8783a8472a30d4018ea22204400000220441451a13d90c35006f028715f000000715f042070549030d401c46e1511a000001511a01c80001140067c2a0280006ddca03ec007a12a055600927cb65f0c2c9078480478c800000478c800000673430b501b1fa0f9ba000000f9ba0000000114005572bd6b8c22507ce482d560000002d56000000004500124faf27e309a8215260685c000000685c000001f991869f13d3701e3d0000001e3d000000808c61a744ca4c020440000002044000003948186a016c95005ea00000003a4000000008a00030d5014000061a501f5000c35502ab00186a504cd0030d4508590061a8509c100c3505)⟩
def crest425LLRRLRLRLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRLRLRLPage1)
    [crest425LLRRLRLRLPage0]
def crest425LLRRLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest425LLRRLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x21b1,0x2a1d)] :=
  cover _ crest425LLRRLRLRLList crest425LLRRLRLRLTree _ (by decide +kernel)
def crest425LLRRLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0,0x11d59,0x16c6f,0x377c,0x1338,0x972f,0x539b⟩,Move.read,
  (Bits.readTree 9 0xc0e800000186a000000186a00000008edf000000c350000000c3500054b0003c80927c2cad04c3bc0000061a800000061a802710030e229d180000030d400000030d401c89a001120124f8b3740b663800000c350000000c35006fe08584e2efe00000030d400000030d402188e0011400aae6ba130c19f000000c350000000c35008dad070a030d400000029d8e0000029d8e1ee5e00114008646beff8c3500000008cb08000008cb086a1c8410c186a0000000fa10000000fa100be270008b0039fb5898230d40000001cb4e000001cb4e1623a11b1c61a800000036a540000036a5429cf823e40c35000000069b900000069b90500400045801a52280a1001ab3ac90e186a000000095480000009548000000008b0033e1502b00036ee5041d003d095058900493e59b8430d4000000118a600000118a60000013e3461a80000001e7a8000001e7a8000000022c00aae566258c350000000359d800000359d8000004f56186a000000056140000005614000000008b001e845014200249f59d4c3097c0000005f420000005f420000013c44616480000005e4c0000005e4c0000027a50c2f580000005db80000005db8000004c04186a000000004bf0000000334000000008b00030d5014200061a501f9000c35502b000186a5058c0030d450cad0061a850e1700c3505)⟩
def crest425LLRRLRLRRPage1 : Entry := .page
  ⟨⟨1,0,173,0x11bfa,0x14325,0x39a6,0x145d,0x91ff,0x571b⟩,Move.read,
  (Bits.readTree 7 0xbf8200000186a000000186a0000000fcc80cdbe18664000001865e000000910001a480c350000000c350019940003c807a122808e80927c2cf844b4fc2904061a800000061a8029040339e29a201721030d380000030d381b0e4001120124f8b3910b8a406fd00c350000000c35007f2c8698e30d4016e802d8cc000002d8cc20b741fcd0c35007954881d280000081d2860bf84701186a010591099e800000099e8005310008b0036ee50141003d09501f700493e5a03a30d401db2c1070000000107000000014a986145c432f0155b800000155b8000000022c00927d61ca0c350066df019a600004819a60000004625186a00cdbe01a990000501a990000008e5830d4019b7c011e000002011e0000001fe3186a013880004a2000000032c000000008900030d5014000061a501f7000c35502ae00186a5041c0030d4506f50061a85085f00c3505)⟩
def crest425LLRRLRLRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRLRLRRPage1)
    [crest425LLRRLRLRRPage0]
def crest425LLRRLRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem crest425LLRRLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x2a1d,0x3289)] :=
  cover _ crest425LLRRLRLRRList crest425LLRRLRLRRTree _ (by decide +kernel)
theorem crest425LLRRLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x21b1,0x3289)] := by
  refine Covers.join 3 0x2a1d ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x21b1,0x3289)] 3 0x2a1d = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x21b1,0x2a1d)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x21b1,0x3289)] 3 0x2a1d = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x2a1d,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLRLRR
theorem crest425LLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x21b1,0x3289)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x21b1,0x3289)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3a66,0x3d09),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x21b1,0x3289)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLRLR
def crest425LLRRLRRLPage0 : Entry := .page
  ⟨⟨0,0,0,0x116a0,0x1754f,0x444c,0,0x71e6,0x5e5c⟩,Move.read,
  (Bits.readTree 5 0x18afc0000030d400000030d400000011f2d00000186a000000186a001353000790124f85a2d89c7f800000c350000000c350041600692c560300000061a800000061a802e73c002240249f169221747400000186a000000186a00cc310b93c602300000061a800000061a803cf10002280155cd75e6184fc000000ac36000000ac36000000008a00493e58d0030d40000000da9c000000da9c0000014468c3500000001b030000001b0300000056e7186a000000011350000000b7d000000008b000c355014100186a501f80030d45041a0061a85058400c3505)⟩
def crest425LLRRLRRLPage1 : Entry := .page
  ⟨⟨1,0,720,0x120bf,0x15139,0x2675,0xe3e,0x8c85,0x406e⟩,Move.read,
  (Bits.readTree 6 0x17d660000030d400000030d4000000113c1042ec186a000000186a001d74000790124f85c88132c605208186a000000186a00818a09030a65c088b80c350000000c350043348589457cb425330619b800000619b831a3c0022401e849404f80249f17a682e4561843a30d400000030d401ba7a112b0c2c586b9f8c22e800000c22e8617280045002ab9ad0a830d402094c185c400000185c4000e6188e0c3500874a84f2c0000004f2c0000000045001e84a80a000249f2fa8e30d361eb700cb9c000000cb9c000001f548c3500a10a8189d800000189d80000046861a8061a80077c400000077c4000003888186a016760009cb0000000699000000008a00061a5013b000c35501f100186a502a70030d45057e0061a85079c00c3505)⟩
def crest425LLRRLRRLPage2 : Entry := .page
  ⟨⟨1,0,91,0x110ec,0x176b7,0x3d6a,5,0x7f1f,0x5caf⟩,Move.read,
  (Bits.readTree 6 0x650b000000c350000000c35000000045bbc0e24461a800000061a80092c8001e40493e162c826e8c0ea6030d400000030d400e93c17cb14be000000186a000000186a009c420ded8b008864300c350000000c3500613d80044803d092809f00493e2c66a2e29019f7230d400000030d401bec613d40bfef0765b0c350000000c350076f680045002ab9add9830d401d15220daa0000020daa0a836199f8c3500869f85f570000005f570000500045002191af0ce30d402005c14eb80000014eb80000000114007a12a03ec00927cb19e460d144d6d4186cc00000186cc000002a84186a01589603a2d0000003a2d0000008ce8c34a0a8ff80d678000000d678000004b37186a017780007280000000583000000008b00061a50140000c35501f600186a502ad0030d45063b0061a85085a00c3505)⟩
def crest425LLRRLRRLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRLRRLPage2)
    [crest425LLRRLRRLPage0,
     crest425LLRRLRRLPage1]
def crest425LLRRLRRLTree : Tree 4 :=
  (Bits.readTree 2 0x8200001000f1410032002a1d4)
theorem crest425LLRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3d09,0x3fac),(0x21b1,0x3289)] :=
  cover _ crest425LLRRLRRLList crest425LLRRLRRLTree _ (by decide +kernel)
def crest425LLRRLRRRPage0 : Entry := .page
  ⟨⟨0,0,27,0x10c3e,0x14beb,0x5780,0xf3c,0x7c31,0x758c⟩,Move.read,
  (Bits.readTree 5 0x30ba80000061a800000061a8000000225ac0172630d400000030d40050aa000f20249f0b08a09846800000c350000000c350058ce0538e2a1ba1fb5a30d2e0000030d2e1c946001140124f8be498bae107b200c350000000c35007f2284fc1186a00e06f1430100000143010dd8c0bfce30d401d34c13b980000013b98007f200116007a12a028400927cbafcc612503e39818cd40000018cd40000025190c34f8927e01a1f0000001a1f0000006d2f186a0169e0012f00000000c2a000000008b000c355014200186a501f90030d45041d0061a85058900c3505)⟩
def crest425LLRRLRRRPage1 : Entry := .page
  ⟨⟨1,0x55f0,0,0x109eb,0x11627,0x3aeb,0x1200,0x93e5,0x5e2d⟩,Move.read,
  (Bits.readTree 9 0x5f43000000c350000000c3500000007e51800000c350000000c350027100003c00927c2dd6848e280000061a800000061a80271003b04293340000030d400000030d401be1e001120124f8b6f40b508000000c350000000c35007c9a066ee2f4720000030d400000030d40218fc0011400aae6be168c350000000c350000000c3500927d840d0186a00000012bf40000012bf40dcd00008b00432358eca30d40000001fa9a000001fa9a17d3612ce861a80000003a2c8000003a2c82c5d026968c3500000006cf50000006cf5051c280045801c3a280a1001cfdacf60186a0000000cf8e000000cf8e09a390a0f430d40000001921000000192101277a00116006c54b477861a800000024a0c0000024a0c015c40022c00d59d6a338c350000000467d000000467d00000000458019f0a8158001b772826a801e84a832100249f2d4ec186a000000082780000008278000000a7e630d40000000e500000000e5000000000116005572b3d7061a8000000171780000017178000002a790c350000000278f800000278f8000000045800f42280a100124fac218186a000000037ed00000037ed000000825430d4000000056a200000056a2000000011600249eb5080618d800000059c800000059c8000002a318c34b800000059200000005920000005485186a0000000058b000000058b000000a6f0c3500000000119000000011900000052c6186a0000000013300000000c5000000008b0000c350140000186501f700030d502ae00061a50365000c35504d300186a507af0030d450f890061a8510f300c3505)⟩
def crest425LLRRLRRRPage2 : Entry := .page
  ⟨⟨1,0,78,0xf524,0x1396b,0x4dc5,37,0x7b86,0x75ee⟩,Move.read,
  (Bits.readTree 6 0x6014000000c350000000c3500000007f3b800000c350000000c350027100003c00927c2f51c498dc61a8061a800000061a8027100244e1493d0f1dd186a000000186a00ff7e0008a00927c5cf085d93837e8061a800000061a804012422ad0c350072af8c298800000c29889cb084adc186a00fb9610b080000010b080b03a0008b0043235a3fa30d401e2de1a9f0000001a9f01142c16de861a80421fc225800000022580000000022c00dbb94050800f42540ac00124f9716e0c27087fca8370c000000370c00000062e71847e108aa04ccb0000004ccb000000008b00249f5c518308cc25dde052da00000052da000001e950c3500c35000cf60000200cf60000005e15186a016872007760000000555000000008b00061a50141000c35501f800186a503660030d4506f80061a85086300c3505)⟩
def crest425LLRRLRRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRLRRRPage2)
    [crest425LLRRLRRRPage0,
     crest425LLRRLRRRPage1]
def crest425LLRRLRRRTree : Tree 4 :=
  (Bits.readTree 2 0x8200001000f1410032002a1d4)
theorem crest425LLRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x21b1,0x3289)] :=
  cover _ crest425LLRRLRRRList crest425LLRRLRRRTree _ (by decide +kernel)
theorem crest425LLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x21b1,0x3289)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x21b1,0x3289)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3d09,0x3fac),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x21b1,0x3289)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3d09,0x3fac),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLRRR
theorem crest425LLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] := by
  refine Covers.join 2 0x3d09 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] 2 0x3d09 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] 2 0x3d09 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLRR
theorem crest425LLRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRLR
def crest425LLRRRLLPage0 : Entry := .void
def crest425LLRRRLLPage1 : Entry := .page
  ⟨⟨0,0,0x255d,0xebaa,0x17823,0x57b5,26,0x55ae,0x630c⟩,Move.read,
  (Bits.readTree 6 0xde210005c186a000000186a00000009399829948c350000000c350004b80003c80927c2f9904ff4827f2861a800000061a801a46c231d15fba0a4c5186a000000186a004f280bee85929c2eac061a800000061a8029b740022801e849405000249f17b52176d30c2aa186a000000186a00bed508400309441ab8030d400000030d401942c0011600aae6b273861a803fa644f220000004f2202c6c8284e0c35008020867a300000067a301a6e00045802191ad7c1186a01092b09a920000009a92000000008b003d09501f900493e5d2923096a22ff80c0d6000000c0d6000001200461a8057f7c0d634000000d6340000021cb8c3500b71900fc58000000fc5800000578c186a017a1c00a3900000006b0000000008b00061a50142000c35501f900186a502b00030d4506420061a85086300c3505)⟩
def crest425LLRRRLLPage2 : Entry := .void
def crest425LLRRRLLPage3 : Entry := .page
  ⟨⟨1,0,0x39dc,0xc3c2,0x1368d,0x5a8b,8,0x4e22,0x6b64⟩,Move.read,
  (Bits.readTree 5 0x1b4440000030d400000030d4000000115c1112d05088185ef00000185ef00ac5000890124f85b3f09a59059e78bf39800000bf3882b4f86ccc5761c29e1861a800000061a801109c306815f9e0d0b0186a000000186a00ac390008a007a125013f00927c5f8cc5d8503022461a800000061a802fa5c21470c2ab86f2e0ad94000000ad94050f200045802ab9aca51186a00f7190ba02000000ba0200c860b0fa30d401fe3a128e400000128e40000000116007a12a028400927cba3a460d80470e4175b400000175b40000020a78c3500ab1201c7f0000001c7f0000006b42186a0163f70119c0000000b7e000000008b000c355014200186a501f90030d4504d40061a8506f400c3505)⟩
def crest425LLRRRLLPage4 : Entry := .void
def crest425LLRRRLLPage5 : Entry := .page
  ⟨⟨0,0,0x4d3,0x10028,0x195c5,0x61d6,8,0x5683,0x7dce⟩,Move.read,
  (Bits.readTree 5 0x1922e0000030d400000030d400000011cb90150b186a000000186a002d17000790124f85dd709dc484e200c350000000c350045d68543c2a0d21736630d180000030d18222ae001140124f8bde40bb6507d100c238800000c23887cf184e58186a00f3dd135e200000135e20d1d80bbfe30d401e9a21332e000001332e0396400116007a12a028400927cbc860611f44660017f780000017f78000002bb38c3498a8c28189c800000189c800000713a186a016a6d010390000000afa000000008b000c355014200186a501f90030d45041d0061a85058800c3505)⟩
def crest425LLRRRLLPage6 : Entry := .void
def crest425LLRRRLLPage7 : Entry := .page
  ⟨⟨1,0,0xe6d,0xed5f,0x1890e,0x7084,29,0x4fe5,0x8cce⟩,Move.read,
  (Bits.readTree 4 0x172f80000030d400000030d4000000122da02653186a000000186a003622000790124f8593cc4e51c177dc618f400000618f02447c32ab14f660bb47183e200000183e2115160008a00927c58d822f21c1b9322e630000002e6301ef1616dc061a803b8902b738000002b7380c5b80022c0124f97d0a8c34888d780324900000032490002987e3f186a017d7a01ed700000015fa000000008b00186a501420030d4502b00061a85041c00c3505)⟩
def crest425LLRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRRLLPage7)
    [crest425LLRRRLLPage0,
     crest425LLRRRLLPage1,
     crest425LLRRRLLPage2,
     crest425LLRRRLLPage3,
     crest425LLRRRLLPage4,
     crest425LLRRRLLPage5,
     crest425LLRRRLLPage6]
def crest425LLRRRLLTree : Tree 4 :=
  (Bits.readTree 3 0x38600007000caf1a100001c0032bc400e800ebd5308000180032bc600001000caf10032003af5400960422982)
theorem crest425LLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x3289,0x4362)] :=
  cover _ crest425LLRRRLLList crest425LLRRRLLTree _ (by decide +kernel)
def crest425LLRRRLRPage0 : Entry := .page
  ⟨⟨0,0,0xd5b,0xf342,0x1ca4b,0x669d,41,0x541a,0x79ec⟩,Move.read,
  (Bits.readTree 6 0xcf7300000186a000000186a00000009780815b38c350000000c35000c190003c80927c2f7a851420266786165800000616541cbbc2b48157ed0d6c618631000001863108d060d2385acac3943860d580000060d582bce40022801e849405000249f1618e0bc9f86c578c350000000c35006ca204b711860f0e0b8124dc00000124dc069ea0008b0055735af6a30d401f1ac175380000017538011e81863461a5c3fa10232080000023208000000022c00f425405080124f96cc00c34a88f790324a000000324a000000765c30d3c2a94c061b600000061b60000016188c3438ab2000e068000000e068000004f7d186a01835b006ec00000005b1000000008b00061a50141000c35501f700186a502ae0030d45058a0061a8507ab00c3505)⟩
def crest425LLRRRLRPage1 : Entry := .void
def crest425LLRRRLRPage2 : Entry := .page
  ⟨⟨0,0,0x877,0xdc6e,0x18cf9,0x748c,8,0x4f83,0xa2da⟩,Move.read,
  (Bits.readTree 5 0x1676a0000030d400000030d400000011356186a0186a000000186a004e20000790124f85a490800000c350000000c350029bb867702a9821db6630b780000030b7820e20001140124f8b21805fa18383a45a090000005a090376902f8f0c3500772b0766e800000766e84b0c07281186a00f9d6094c200000094c2034a30008b003d095014200493e5d1c830d22213040bbaa000000bbaa0000017b80c34f09eb8013620000001362000000461d186a017cdc010340000000cf9000000008b000c355014100186a501f80030d45041d0061a85057800c3505)⟩
def crest425LLRRRLRPage3 : Entry := .void
def crest425LLRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRRLRPage3)
    [crest425LLRRRLRPage0,
     crest425LLRRRLRPage1,
     crest425LLRRRLRPage2]
def crest425LLRRRLRTree : Tree 4 :=
  (Bits.readTree 2 0x3080001800ebd5200001003af5400320422982)
theorem crest425LLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x3289,0x4362)] :=
  cover _ crest425LLRRRLRList crest425LLRRRLRTree _ (by decide +kernel)
theorem crest425LLRRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] := by
  refine Covers.join 2 0x3d09 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] 2 0x3d09 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] 2 0x3d09 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRRLR
def crest425LLRRRRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,209,0x11910,0x19275,0x3b58,0,0x6520,0x56e1⟩,Move.read,
  (Bits.readTree 7 0x5f97800000c350000000c350000000486300715c61a800000061a8000e64001e40493e17bf84e7201388061a800000061a801cb3429782966030d4030d400000030d4013880188015ef009580186a000000186a00be5d00089007a125013e00927c5f948b7908610b8c350000000c35006d33046cc305781841e2e31e000002e31e13b740011400aae6b4cf0c34e06a960b91f800000b91f872a005b5830d401f26420b180000020b180cc1418000c35008f858608380000060838001a0004500200b280a0002191ae4b630d401fd46166c000000166c0000001bf18c33985769852ce0001b052cc8000000045001b77280a0001e84a81b100249f2fd7430c0c1e0b210b4a0000210b48000001425c60c24435f8141640000014164000000022c00927d67f20c2240900e816080000001608000000690230cfa20bf002d060000402cfe00000143246191c4b21802adc0000002adc0000032c9186a016cde0041c0000000331000000008a00030d5014100061a501f7000c35502ae00186a5041b0030d4509140061a850b3200c3505)⟩
def crest425LLRRRRLLPage1 : Entry := .page
  ⟨⟨1,0,0x2ce5,0xd5ed,0x132d0,0x5dc6,15,0x49eb,0x7167⟩,Move.read,
  (Bits.readTree 5 0x375900000061a800000061a80000003c2220ac0f3e430d400000030d40043000010a0249f0b08089a9a84c688c350000000c3500317a041e22bae614efe30d400000030d400896217cc0b0d4064810c350000000c3500501b00045003d09280a000493e2f7702e8e01a10430d400000030d40188601086c6167836a9061740000006174032bf80022c0155cd64e50c35007ca085ed78000005ed7800a685989186a00f6f509ac20000009ac2000000008b003d095014200493e5d69a305ac22a020ba62000000ba62000001cfb0c3500af5b01d758000001d758000006caf186a01638300f350000000abb000000008b000c355014100186a501f80030d4504d30061a8506f500c3505)⟩
def crest425LLRRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRRRLLPage1)
    [crest425LLRRRRLLPage0]
def crest425LLRRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001003af54)
theorem crest425LLRRRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3a66,0x3d09),(0x3289,0x4362)] :=
  cover _ crest425LLRRRRLLList crest425LLRRRRLLTree _ (by decide +kernel)
def crest425LLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0,93,0x10746,0x16cf6,0x5aff,39,0x66d7,0x78a0⟩,Move.read,
  (Bits.readTree 6 0x6189800000c350000000c350000000410300432461a800000061a80060342500c070c230d400000030d400a272000f201e848a023c0249f0bf37130bd00000186a000000186a00d65c09d7053a7c246e861a800000061a8042548002280249f17835177c911068186a000000186a00f152093b830d401f7d226b0c0000026b0c19a98163e861a803e6b03755400000375542553031838c35007afa047e300000047e300dce80045801b77280a1001e84a80fc80249f2eec9185cb121db072c900000072c9000000dd8430af2249220a018000000a018000000011600493eb6ad861a8061a800b5d8000000b5d8000002dc58c3500c35000b938000000b938000006809186a0173d2006e7000000053c000000008b00061a50142000c35501f900186a503670030d4506420061a8507ad00c3505)⟩
def crest425LLRRRRLRPage1 : Entry := .page
  ⟨⟨1,0x4650,118,0xfd55,0x1747f,0x6f9c,0,0x4317,0x915e⟩,Move.read,
  (Bits.readTree 5 0x5329000000c350000000c35000000045bd80373461a800000061a800ac14001e40493e1616e13074186a0186a000000186a00cade0c1e0535803114c61a7c0000061a7c46bfc002280249f161d90bb1306af00c350000000c35008360057eb186740d97e1478800000147880f19f0d3e030d3a1d044138e400000138e40155e00116007a12a028400927cbda546164432a781a2a8000001a2a8000042eb78c31487a610166980000016698000007b60186a01735600c6a0000000985000000008b000c355014200186a501f90030d45041e0061a85058a00c3505)⟩
def crest425LLRRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRRRLRPage1)
    [crest425LLRRRRLRPage0]
def crest425LLRRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001003af54)
theorem crest425LLRRRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x3289,0x4362)] :=
  cover _ crest425LLRRRRLRList crest425LLRRRRLRTree _ (by decide +kernel)
theorem crest425LLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x3289,0x4362)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3a66,0x3d09),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x3289,0x4362)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3a66,0x3d09),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRRRLR
def crest425LLRRRRRPage0 : Entry := .page
  ⟨⟨1,0x4650,0,0xfc46,0x1788a,0x70aa,0,0x3693,0x958a⟩,Move.read,
  (Bits.readTree 8 0xbe8300000186a000000186a000000082b1800000c350000000c3500000004b4440000061a800000061a800ba7c001e403d091404780493e1628d13e2d00000186a000000186a006b580b3ac54dbc0000061a800000061a802480033e31655100000186a000000186a00ac150008a007a125014000927c5fd545d8c40000061a800000061a8030b5c23b70bfeb800000c350000000c350067d504bad186a00000017e180000017e180cfbd0008b004f58501420055735a43430d400000028b660000028b6615e4c156ec61a80000004ce54000004ce542857c2bcf0c3500000008f3b8000008f3b84c0980045802254a80a10023182d9c9186a0000000c4ba000000c4ba000000008b0043235c6de307c00000013ef40000013ef40000000116007a12a06ce00927cbf5d46018c0000016bf00000016bf000000216b460a940000009ae80000009ae8000003810186a00000001bd50000001bd500000080c9186a000000005e60000000407000000008c00061a50142000c35501fa00186a502b10030d4508680061a850a8a00c3505)⟩
def crest425LLRRRRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0,0xea71,0x153c5,0x80ad,0,0x4814,0xb285⟩,Move.read,
  (Bits.readTree 5 0x5251000000c350000000c350000000440c00000061a800000061a8018380001e40493e16f8f1305000000186a000000186a00c3b30ea0453bf00000061a800000061a80470ac002280249f169400b9d5000000c350000000c35007a2f85a61182b400000186a000000186a0103540008b0055735cf6630d400000021fd20000021fd2160de1f50461a800000026b600000026b60054840022c00f425405080124f97a8d8c350000000330680000033068000004422186a000000033aa00000033aa0000008dbe186a00000000c150000000908000000008c000c355014300186a501fa0030d4504d60061a85064200c3505)⟩
def crest425LLRRRRRList : ℕ → Entry :=
  Bits.lookupD (crest425LLRRRRRPage1)
    [crest425LLRRRRRPage0]
def crest425LLRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010422982)
theorem crest425LLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x3289,0x4362)] :=
  cover _ crest425LLRRRRRList crest425LLRRRRRTree _ (by decide +kernel)
theorem crest425LLRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] := by
  refine Covers.join 2 0x3d09 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] 2 0x3d09 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3d09),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] 2 0x3d09 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3d09,0x3fac),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRRRR
theorem crest425LLRRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRRR
theorem crest425LLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x4362)] := by
  refine Covers.join 3 0x3289 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRRR
theorem crest425LLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x21b1,0x4362)] := by
  refine Covers.join 2 0x3a66 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x21b1,0x4362)] 2 0x3a66 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x21b1,0x4362)] 2 0x3a66 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLRR
theorem crest425LL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0,0x4362)] := by
  refine Covers.join 3 0x21b1 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LLR
def crest425LRLLLPage0 : Entry := .page
  ⟨⟨0,0x4650,0,0xf8ee,0x1742b,0x4a57,0,0x8c6a,0x6fa5⟩,Move.read,
  (Bits.readTree 9 0x6de3000000c350000000c350000000452fc0000061a800000061a8013880001e40493e1687e40000030d400000030d4009c401e351585f00000186a000000186a00d9110008900927c5b9005cb580000061a800000061a8042fcc33d31811500000180da00000180da118640008a0055735f49461a8000000545c400000545c43f2583fb5186a0000001213400000121340d0990008a0046305853430d40000001f74c000001f74c15cd2117c861a800000039190000003919026b6823d98c3500000006b890000006b890476a00045801f47a80a100200b280fc802191ac996186a0000000cd95000000cd95087120951c30d400000018fea0000018fea104140011600788ab2e1061a8000000302c800000302c81eb0c0022c00ee0966dd8c350000000523580000052358221e80045801cfdad255186a00000008bb40000008bb401cd70008b0036ee50367003d09506f800493e5b8ca309a6000000bf02000000bf020000017c0c612d8000000a0e8000000a0e8000002fcd8c2fc00000009cd80000009cd8000004e88186a000000004e800000004bf000000008b00061a50142000c35501f900186a502b00030d450b400061a850c9a00c3505)⟩
def crest425LRLLLList : ℕ → Entry := fun _ => crest425LRLLLPage0
def crest425LRLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0,0x10d8)] :=
  cover _ crest425LRLLLList crest425LRLLLTree _ (by decide +kernel)
def crest425LRLLRLPage0 : Entry := .void
def crest425LRLLRLList : ℕ → Entry := fun _ => crest425LRLLRLPage0
def crest425LRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] :=
  cover _ crest425LRLLRLList crest425LRLLRLTree _ (by decide +kernel)
def crest425LRLLRRLLPage0 : Entry := .page
  ⟨⟨0,0,30,0x11081,0x14742,0x3b49,0x6a7,0x86e5,0x5aa8⟩,Move.read,
  (Bits.readTree 5 0x1993a0000030d400000030d400000011064186a0186a000000186a003877000790124f8598e89aa8800000c350000000c3500401c06848539940000061a800000061a80271d43d642c2da18c4030d400000030d401aa6a0011200f424a027c0124f8b3758ba3c06a2f0c350000000c350076a58581230cb618e1030cc20000030cc21cd2a0011400aae6b9c58c32b08e49854d780000054d7800000004500249f2ceef185c90ffe0062170000006217000000a318c34f8902601af18000001af18000004c6b186a016c7400fdc0000000bb1000000008b000c355014000186a501f70030d4504190061a85063800c3505)⟩
def crest425LRLLRRLLPage1 : Entry := .page
  ⟨⟨0,0,0x1012,0xf622,0x157ec,0x76b2,156,0x3800,0x7d3b⟩,Move.read,
  (Bits.readTree 4 0x1a79c0000030d400000030d4000000108d70292f18580000001858000f35000790124f85b44c53e902ff8461a800000061a80359b82ca60c350076f78685080000068508157e057ac1858a1096006ac00000006ac0000000ec618442136bf014bc00000014bc000000008800186a5013f0030d4501f60061a8502ac00c3505)⟩
def crest425LRLLRRLLPage2 : Entry := .page
  ⟨⟨1,0,0,0x10ab8,0x1242d,0x2aae,0,0x9568,0x476f⟩,Move.read,
  (Bits.readTree 7 0x5e72000000c350000000c3500000007d60000000c350000000c350019f88003c00927c2c21c4a1440000061a800000061a80213402ec628c000000030d400000030d40138801c1015bda00000186a000000186a00d78500089007a125013e00927c592145c4640000061a800000061a803c1182ae417ee000000186a000000186a00f1150b90061a800000061a800000061a804122400228013d61405000155cd7209186a000000146b500000146b50dfd50d1f061a80000002e7e4000002e7e400000002280118c176f1186a0000000afac000000afac000000008a0043235f210618d000000262900000026290000000022800f42540ab00124f9749e186a000000073740000007374000000870830a140000009d3a0000009d3a000000011600493eb09006149c000000b434000000b4340000021808c2fc8000000ae50000000ae50000004039186a000000008e100000005f1000000008b00061a50142000c35501f900186a503660030d4508600061a850a7f00c3505)⟩
def crest425LRLLRRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LRLLRRLLPage2)
    [crest425LRLLRRLLPage0,
     crest425LRLLRRLLPage1]
def crest425LRLLRRLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a001e28200010019444)
theorem crest425LRLLRRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3fac,0x424f),(0x10d8,0x21b1)] :=
  cover _ crest425LRLLRRLLList crest425LRLLRRLLTree _ (by decide +kernel)
def crest425LRLLRRLRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0,0xea02,0xf9e7,0x40f4,2,0x8747,0x71d5⟩,Move.read,
  (Bits.readTree 11 0x263f800000614ec00000614ec000003a2240000061a800000061a8013884001e00493e165ba00000030d400000030d4009c421fa4143b700000186a000000186a010d460008900927c5bce45b2f00000061a800000061a80424cc33e417ff400000186a000000186a0117ef0008a0055735f05861a80000005151c000005151c3d11820c18c35000000089860000008986069b504450186a0000000ee0a000000ee0a0af620008b0040165014200432358f8c30d40000001af16000001af16135dc1263461a8000000328f000000328f02373c0022c00ee0965ba8c3500000005f388000005f388411d84d92186a0000000b645000000b64507b2f09d5830d4000000163e600000163e60ee3c00116006f62a02840070e8a03f20073f6b3ed461a80000002b36c000002b36c1ce1c28798c350000000554f800000554f8393305180186a0000000a82c000000a82c070af0008b0035c85014200362a5a44630d400000014e300000014e300e04c149b861a80000002984400000298441bdc40022c00d4d969568c35000000051f780000051f78368905336186a000000087eb00000087eb019970008b0034d4501420035055a75a30d40000001012a000001012a003b200116006948a06ce006aceb538461a80000001f674000001f674000000022c00cf854190c00dbb94275800f42542fe80124f96c038c3500000003ab90000003ab90000005806186a000000066bf00000066bf000000008b002ab95ae923098a000000970a000000970a000000011600493eb5ae061094000000a564000000a564000002b9d8c2610000000a2b0000000a2b00000059e7186930000000a7d000000060a000000008b00061a50142000c35501f900186a5041e0030d4511b00061a85130a00c3505)⟩
def crest425LRLLRRLRLList : ℕ → Entry := fun _ => crest425LRLLRRLRLPage0
def crest425LRLLRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLRRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x10d8,0x1944)] :=
  cover _ crest425LRLLRRLRLList crest425LRLLRRLRLTree _ (by decide +kernel)
def crest425LRLLRRLRRLPage0 : Entry := .page
  ⟨⟨0,0,152,0xf694,0x13ce3,0x7861,400,0x66fb,0xa6d3⟩,Move.read,
  (Bits.readTree 4 0x63a6000000c350000000c350000000420dc176c860dc80000060db410e00001e40493e16b509cde0c3500c350000000c35004c86869d62ae3630d4030a7c0000030a7c1ed3e001140124f8b233c5ed1461a805c918000005c91846c502f3a0c3500778505b240000005b24043228004580249f2ffbc186a011cc0036650000003017000000008b0030d4501f90061a85036200c3505)⟩
def crest425LRLLRRLRRLList : ℕ → Entry := fun _ => crest425LRLLRRLRRLPage0
def crest425LRLLRRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLRRLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] :=
  cover _ crest425LRLLRRLRRLList crest425LRLLRRLRRLTree _ (by decide +kernel)
def crest425LRLLRRLRRRLLPage0 : Entry := .page
  ⟨⟨0,0,151,0x120b6,0x125f6,0x3dd0,0x1490,0x86b6,0x5aac⟩,Move.read,
  (Bits.readTree 10 0xc47400000186a000000186a0000000fe8a0079e186a000000186a000e1a08fcc81ac10c350000000c3500286a0003c807a122808e80927c2e0b04bc8c2468061a800000061a802ee4c2113147cf07260186a000000186a00d8ee09cf856ad02620061a800000061a803ecec0022801e849405000249f1719e16cf20c377186a000000186a01185c0dff45efcc37b1c61a800000061a804a648002280155cd60d30c350076c78bb28800000bb28897cc0476f186a00eb33139470000013947107810953630d401e550236c600000236c61e7861313461a803b090419e400000419e4370b00022c00fa3d40508010059407e4010c8d675f8c3500732a87db80000007db80638084f93186a00e87a0c1db000000c1db03b310008b003ca75a04430d401fb341614a000001614a01eee0011600788ab449c61a803bbe029f840000029f84010480022c00ee0969920c35007acf8504400000050440000000045801cfdad73e186a00e34209b070000209b07000000008b0036ee5041e003d09506fa00493e5afc030b0e1f6e20f884000000f8840000015e5c6134c421101605c000001605c000000022c00927d6b178c1e5091b1019558000001955800000589e185fa12a7601ad20000001059000000008b000c355014200186a502b00030d450b420061a850d6300c3505)⟩
def crest425LRLLRRLRRRLLPage1 : Entry := .page
  ⟨⟨1,0,2,0x11bf8,0x116c2,0x4387,0x2447,0x8a26,0x605e⟩,Move.read,
  (Bits.readTree 6 0x2f9c40000061a800000061a80000003e4280000061a800000061a800000023b0608d6830d400000030d4007846000f201e848a023a0249f0bd5f12e650bb74186a000000186a009e0a09ef8516842710061a800000061a802ee042eff15a260c620186a000000186a00d77b0008a007a125014000927c5ec785b0f03188061a800000061a803d39c21508bd96860400c350000000c3500835c00045802ab9acdf8186a00dfad17f420000017f42112cc0a86a30d401f4401c2dc000001c2dc068c400116008646b72046147046098298680000029868000000022c00f425407e40124f970250c29b8955e03f228000003f22800000607518526118b3056f900000056f9000000008b00249f5a48e30d4026ffe06b0c0000006b0c000001dfa0c34f89a7f809a600000009a60000006091186a015e6400bd20000000722000000008b00061a50141000c35501f800186a503660030d4506f80061a85091900c3505)⟩
def crest425LRLLRRLRRRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LRLLRRLRRRLLPage1)
    [crest425LRLLRRLRRRLLPage0]
def crest425LRLLRRLRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001001d7a4)
theorem crest425LRLLRRLRRRLL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3fac,0x40fd),(0x1944,0x21b1)] :=
  cover _ crest425LRLLRRLRRRLLList crest425LRLLRRLRRRLLTree _ (by decide +kernel)
def crest425LRLLRRLRRRLRPage0 : Entry := .page
  ⟨⟨0,0x4650,0,0xecfe,0xcc40,0x3249,0xe27,0x91dd,0x685c⟩,Move.read,
  (Bits.readTree 10 0x22010000005fcac000005fcac0000034f540000061a800000061a8013880001e00493e164232000002f502000002f50209c401a501337900000186a000000186a013d800008900927c593945aac80000061a800000061a805130831de186a000000186a000000186a0147b80d2a461a800000061a800000061a80744b800228010c8d7a0a186a0000000dff9000000dff9098a20f45061a8000000336cc00000336cc231c03e9a186a0000000c2a1000000c2a1084630008a003874501400039fb580b230d40000001752400000175240fe321051061a80000002da90000002da901f22420e88c35000000048a900000048a90091f00045801ae4280a1001b152c24a186a000000090910000009091013790869430d400000011cb60000011cb6025c800116006948a0284006aceb111c61a8000000232f400000232f40558023388c3500000004445000000444500a498004580192d280a10019f0a826a801b772837b801e84a843180249f2c8af186a00000007dc80000007dc80000009a5430d40000000ee16000000ee160000000116005b8cb37a4611780000018e340000018e34000000022c00aae566b88c2808000002b820000002b820000004d461850300000047c700000047c7000000008b001e845014200249f599a030a0e0000007144000000714400000131f4613140000009ddc0000009ddc000000022c00493d65f08c22d0000000a880000000a880000004eaa186370000000bc000000006b6000000008b00061a50142000c35502b000186a506430030d450f880061a8510e200c3505)⟩
def crest425LRLLRRLRRRLRPage1 : Entry := .page
  ⟨⟨1,0,2,0x118ae,0xf9b8,0x446b,0x391c,0x8aef,0x6fc5⟩,Move.read,
  (Bits.readTree 7 0x5834800000c350000000c3500000007733000000c350000000c35000000046fd81770061a800000061a800b7b4001e403d091404740493e1714e24dbe23c3030d400000030d40194a2124a8a29b800000c350000000c35004e20055562a6401d3a630d400000030d401f6900011400f424a02800124f8ba360b550888b80c350000000c3500729a0740a2f454131a030d400000030d401ecf20011400aae6b0c78619f43578061a800000061a804237c23e60c350073000c350000000c3500c53a00045802191acf03186a00d6801020200000102020ab5e0a53430d401f3fe1de16000001de16123b8001160073f6b5d8461a8037b34281100000028110000000022c00dbb9407e400f42540d9c0124f9714d8c25b06f6683f910000003f9100000063de1850a0f8e6059820000005982000000008b00249f5c4f630b0625cc00651e000000651e0000018c88618484b9cc0638c000000638c0000031c00c3238a46000628800000062880000064e6186a0161200068200000003d4000000008b00030d5014200061a501f9000c35502b000186a5041e0030d45091d0061a850b3e00c3505)⟩
def crest425LRLLRRLRRRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LRLLRRLRRRLRPage1)
    [crest425LRLLRRLRRRLRPage0]
def crest425LRLLRRLRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001001d7a4)
theorem crest425LRLLRRLRRRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x3fac,0x40fd),(0x1944,0x21b1)] :=
  cover _ crest425LRLLRRLRRRLRList crest425LRLLRRLRRRLRTree _ (by decide +kernel)
theorem crest425LRLLRRLRRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3fac,0x40fd),(0x1944,0x21b1)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x3fac,0x40fd),(0x1944,0x21b1)] 1 0x45b3c = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3fac,0x40fd),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x3fac,0x40fd),(0x1944,0x21b1)] 1 0x45b3c = ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x3fac,0x40fd),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRRRLR
def crest425LRLLRRLRRRRLPage0 : Entry := .page
  ⟨⟨1,0,130,0x10604,0x105f2,0x4012,0x115b,0x8ed5,0x61e5⟩,Move.read,
  (Bits.readTree 11 0x26ccc0000061a800000061a80000003e2fc0000061a800000061a8013880001e00493e177382444e0a41030d400000030d4017f5c13aa0a2ca8c3500c350000000c350051d905cba2b3481310030d400000030d401cb9a0011400f424a02800124f8bd0e8b71186c5f8c350000000c350081c38414417f230d11e186a000000186a0115480008b0055735980630d401c4c829fec0000029fec1f81c14b1461a803c55046bb00000046bb0367d02b4d8c35007aa4880d400000080d406421058cb186a00e23c0f61e000000f61e0be000b3e830d401eeb01e66a000001e66a1785c1698861a803dd743682c000003682c1f9b40022c00f66d6d790c35007887857a180000057a18091b00045801eb5280fc801ee628158001f47a81b380200b2820f002191adb47186a00f2790a375000000a375000000b82230d40211401314e000001314e0000c001160073f6b6e9061a8042b58235f800004235f8000000022c00dbb9407e400f42541be80124f96df80c34f8885303dfb8000103dfb8000005c1c186a01240506b820000006b82000000008b002ab95b55430b7820d4e0a384000000a384000000011600493eb64986154448d880bd18000000bd18000002cfa8c2b80993280b740000000b740000005a30186a015a4100ae800000006ca000000008b00061a50142000c35501f900186a5041e0030d450cb10061a850ed200c3505)⟩
def crest425LRLLRRLRRRRLList : ℕ → Entry := fun _ => crest425LRLLRRLRRRRLPage0
def crest425LRLLRRLRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLRRLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x40fd,0x424f),(0x1944,0x21b1)] :=
  cover _ crest425LRLLRRLRRRRLList crest425LRLLRRLRRRRLTree _ (by decide +kernel)
def crest425LRLLRRLRRRRRPage0 : Entry := .page
  ⟨⟨0,0x4650,0,0xd07b,0xacf6,0x3bfe,0,0x8056,0x82ff⟩,Move.read,
  (Bits.readTree 7 0x1e4a00000058600000005860000000320c4000005bd78000005bd7813880001e00493e167d08d5c000000b280800000b2808271007ff04a3880000061a800000061a805610c002240249f168ef16a2100000186a000000186a01575d0d3a861a800000061a800000061a805cec4382c186a0000000e9c7000000e9c70935a0008a0043235f73861a8000000312fc00000312fc1d5e020740c3500000005778800000577882f9a00045801cfdac49a186a00000008b440000008b440151a0919230d400000010662000001066202714001160067c2a0284006ddca055e007a12a083600927cb35d061824000001c910000001c910000002a7a8c21a0000002f220000002f22000000004580155cad444182d300000044b700000044b7000000008b00249f5a8b430948000000687800000068780000015124611040000008f340000008f34000000022c00493d69e48c1f0800000097f000000097f000000589f186130000000be3000000064c000000008b00061a50142000c35502b000186a504d50030d4509d20061a850b3a00c3505)⟩
def crest425LRLLRRLRRRRRPage1 : Entry := .page
  ⟨⟨1,0,0,0xcadb,0xa9a8,0x3425,0,0x8003,0x82ec⟩,Move.read,
  (Bits.readTree 7 0x3cc6800000aabe000000aabe000000634d000000b1ed800000b1ed827100003c00927c2cfe08caf000000ab3a000000ab3a02710061b048b400000061a800000061a805bd08002240249f17a1a2d2f60000030d400000030d402b8b212760c350000000c350000000c3500bf4f04d3e30d40000001a74a000001a74a0e39a00114008646b53a8c3500000005936800000593682d878591830d400000013afe0000013afe08b42001140073f6b78a8c350000000432c000000432c00f810640230d40000000e922000000e92200000001140067c2a0280006ddca0558007a12a083000927cba990c350000000366100000036610000007a7c30d2c000000c00e000000c00e0000000114005572b203060eac0000010c380000010c38000000022c00927d65c50c22580000012e880000012e88000004c1f184ea00000012840000001284000000c333800000049800000004980000004f4d1863f00000005c10000000316000000008b00030d5013000061a501e7000c355029e00186a504c10030d4509ba0061a850b2300c3505)⟩
def crest425LRLLRRLRRRRRList : ℕ → Entry :=
  Bits.lookupD (crest425LRLLRRLRRRRRPage1)
    [crest425LRLLRRLRRRRRPage0]
def crest425LRLLRRLRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001001d7a4)
theorem crest425LRLLRRLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x40fd,0x424f),(0x1944,0x21b1)] :=
  cover _ crest425LRLLRRLRRRRRList crest425LRLLRRLRRRRRTree _ (by decide +kernel)
theorem crest425LRLLRRLRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x40fd,0x424f),(0x1944,0x21b1)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x40fd,0x424f),(0x1944,0x21b1)] 1 0x45b3c = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x40fd,0x424f),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x40fd,0x424f),(0x1944,0x21b1)] 1 0x45b3c = ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x40fd,0x424f),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRRRRR
theorem crest425LRLLRRLRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] := by
  refine Covers.join 2 0x40fd ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] 2 0x40fd = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3fac,0x40fd),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] 2 0x40fd = ![(0xf14,0x1047),(0x42298,0x493e0),(0x40fd,0x424f),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRRRR
theorem crest425LRLLRRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRRR
theorem crest425LRLLRRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x10d8,0x21b1)] := by
  refine Covers.join 3 0x1944 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x10d8,0x21b1)] 3 0x1944 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x10d8,0x1944)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x10d8,0x21b1)] 3 0x1944 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLRR
theorem crest425LRLLRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x424f),(0x10d8,0x21b1)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x424f),(0x10d8,0x21b1)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3fac,0x424f),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x424f),(0x10d8,0x21b1)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRLR
def crest425LRLLRRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0,0x106f8,0x15519,0x5b3b,0,0x79df,0x6929⟩,Move.read,
  (Bits.readTree 8 0xd1f000000186a000000186a00000008a6d000000c350000000c35001d2f0003c80927c2d0d8271d80000030d400000030d4012bca1b300a7f1800000c350000000c3500608b040ab1630600000186a000000186a00df330008b007a125014100927c5a28c2e9700000030d400000030d401f4bc174f05fb100000061a800000061a804286031fe0c350000000c350000000c3500897b000458027ac280a1002ab9aec58186a00000014b720000014b720eff70e22a30d40000002634c000002634c1c2ea1cfe061a800000031e800000031e80073e80022c0112a5405080118c1792e8c35000000059db80000059db8000007296186a0000000aa7a000000aa7a000000008b004016501420043235e46830d4000000140b400000140b4000001c9e061a800000023bec0000023bec000000022c00dbb94050800f425413540124f9792f8c28880000038630000003863000000725e184b10000004e890000004e89000000008b00249f5e3d6308940000005500000000550000000135f8c3500a11600c1e0000000c1e0000006c83186a000000006fd0000000513000000008b00061a50141000c35501f800186a503660030d450a8c0061a850caf00c3505)⟩
def crest425LRLLRRRLList : ℕ → Entry := fun _ => crest425LRLLRRRLPage0
def crest425LRLLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x424f,0x44f2),(0x10d8,0x21b1)] :=
  cover _ crest425LRLLRRRLList crest425LRLLRRRLTree _ (by decide +kernel)
def crest425LRLLRRRRLPage0 : Entry := .page
  ⟨⟨0,0,49,0xdeed,0xeef0,0x4fc2,0x483,0x790f,0x8884⟩,Move.read,
  (Bits.readTree 5 0x4c64800000bdc0000000bdc0000000729f800000c350000000c350027278003c00927c2cb3880000061a800000061a80138c42a12146480ee60186a000000186a0101580008a00927c5e8405e8243020061a800000061a8043b8826360c3370613387f928000007f928538005c55186a00e96208c760000008c76001170008b003d095014200493e5c8383087c1ffc00b3f2000000b3f200000122d0c33889566016c600000016c60000006306186a01676000fd20000000af6000000008b000c355014100186a501f80030d45041c0061a85057700c3505)⟩
def crest425LRLLRRRRLList : ℕ → Entry := fun _ => crest425LRLLRRRRLPage0
def crest425LRLLRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x10d8,0x1944)] :=
  cover _ crest425LRLLRRRRLList crest425LRLLRRRRLTree _ (by decide +kernel)
def crest425LRLLRRRRRLPage0 : Entry := .void
def crest425LRLLRRRRRLList : ℕ → Entry := fun _ => crest425LRLLRRRRRLPage0
def crest425LRLLRRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] :=
  cover _ crest425LRLLRRRRRLList crest425LRLLRRRRRLTree _ (by decide +kernel)
def crest425LRLLRRRRRRLPage0 : Entry := .page
  ⟨⟨0,0,52,0xe942,0xe1a5,0x5275,0x8d6,0x742b,0x86dd⟩,Move.read,
  (Bits.readTree 8 0x47b2000000c350000000c35000000073f10c3500c350000000c350027100003c00927c2f0804713c0000061a800000061a80271002edd142d400000186a000000186a009c590d534562603e33461a800000061a803905c0022801e849405000249f160400b8fc0647c8c350000000c350078270467f184790cd59186a000000186a0104890008b0055735a34030d401f338232b000000232b0163ea1640461a803cd783bbac000003bbac25e182ecc0c350077610707b800000707b847ce86006186a00ef5c0a252000000a2520050e0008b003e8f50142004016501f90043235c3ea30d401f39e12cdc0000012cdc000001b0246189845b4021ca00000021ca0000000022c00dbb94050800f425410780124f975d98c26a8833e035f600000035f60000006b9d184a5120d804b770000004b77000000008b00249f5d57e3097024dc8053c200000053c20000010310c34e0a02b80c278000000c278000006c8b186a015ec000a390000000618000000008b00061a50141000c35501f800186a503660030d45091e0061a850b3f00c3505)⟩
def crest425LRLLRRRRRRLPage1 : Entry := .page
  ⟨⟨0,0x2af8,0,0xccf8,0xae48,0x4d1b,0x4bb,0x7155,0x96ad⟩,Move.read,
  (Bits.readTree 8 0x804a0000015d850000015d85000000c8fd00000175f800000175f804e20000780124f858ec0000000b895800000b8958271005be4251620000030d400000030d402fca8001140124f8bd660b712000000c350000000c3500a73304bf1186a000000186a000000186a0186570a29430d40000001b3e8000001b3e80fa7400116008646b660061a80000002ec28000002ec281a6f02f258c35000000056c580000056c5830c9060cd186a0000000a581000000a58105be20008b003874501420039fb5c72430d400000010dce0000010dce01e4a19cc061a80000001fbfc000001fbfc036000022c00cf854050800dbb940d9c00f425413540124f9734a0c3500000003976800000397680000066b2186a00000006b830000006b83000000008b002dc65cdb630a96000000ba48000000ba480000000116005572b9b74615600000013c5c0000013c5c0000033208c2ff800000219080000021908000000045800f42280a100124fae640185e600000033770000003377000000cc6830b30000000466a000000466a000000011600249eb96a46158c0000004acc0000004acc00000330c0c2d800000004bb00000004ab8000006798186a000000004f600000002dc000000008b00030d5014200061a501f9000c355036700186a506fa0030d450cb10061a850e0c00c3505)⟩
def crest425LRLLRRRRRRLList : ℕ → Entry :=
  Bits.lookupD (crest425LRLLRRRRRRLPage1)
    [crest425LRLLRRRRRRLPage0]
def crest425LRLLRRRRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem crest425LRLLRRRRRRL : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x424f,0x43a0),(0x1944,0x21b1)] :=
  cover _ crest425LRLLRRRRRRLList crest425LRLLRRRRRRLTree _ (by decide +kernel)
def crest425LRLLRRRRRRRPage0 : Entry := .page
  ⟨⟨0,0,125,0xcc16,0xba77,0x542b,61,0x6928,0x9e5a⟩,Move.read,
  (Bits.readTree 7 0x10566000002d034000002d034000001a07c000002f742000002f74209c40000f00249f0b1fb10000017ca30000017ca304e200b52c500f43ee986197000000619703fba4002280249f17f291723f0ea60186a000000186a00f55e0871630d401ab1830d400000030d402296a0011600aae6b394461a803e7843f150000003f15025ff82abc8c35007dbb06ba78000006ba7840458594b186a0106160c0e5000000c0e5070df0008b004016501420043235bb6230d401ef6015c4a0000015c4a0c76a18b1861a803cc9022a800000022a8007c480022c00e7ed745f0c3500784503d3f8000003d3f8000000045801b77280fc801e84a820f00249f2ebc41859111457064100000006410000000d756309ca23c9208c280000008c28000000011600493ebac68615084a3500990000000099000000035d30c307098008096a000000096a0000004d0f186a01676000aa3000000065d000000008b00061a50142000c35501f900186a503670030d45091e0061a850a7900c3505)⟩
def crest425LRLLRRRRRRRList : ℕ → Entry := fun _ => crest425LRLLRRRRRRRPage0
def crest425LRLLRRRRRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRLLRRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x43a0,0x44f2),(0x1944,0x21b1)] :=
  cover _ crest425LRLLRRRRRRRList crest425LRLLRRRRRRRTree _ (by decide +kernel)
theorem crest425LRLLRRRRRR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] := by
  refine Covers.join 2 0x43a0 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] 2 0x43a0 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x424f,0x43a0),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] 2 0x43a0 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x43a0,0x44f2),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRRRRRR
theorem crest425LRLLRRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRRRRR
theorem crest425LRLLRRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x10d8,0x21b1)] := by
  refine Covers.join 3 0x1944 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x10d8,0x21b1)] 3 0x1944 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x10d8,0x1944)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x10d8,0x21b1)] 3 0x1944 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x1944,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRRRR
theorem crest425LRLLRRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x424f,0x44f2),(0x10d8,0x21b1)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x424f,0x44f2),(0x10d8,0x21b1)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x424f,0x44f2),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x424f,0x44f2),(0x10d8,0x21b1)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x424f,0x44f2),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRRR
theorem crest425LRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] := by
  refine Covers.join 2 0x424f ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] 2 0x424f = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x424f),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] 2 0x424f = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x424f,0x44f2),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRRR
theorem crest425LRLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLRR
theorem crest425LRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0,0x21b1)] := by
  refine Covers.join 3 0x10d8 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0,0x21b1)] 3 0x10d8 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0,0x10d8)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0,0x21b1)] 3 0x10d8 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x10d8,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLLR
def crest425LRLRPage0 : Entry := .void
def crest425LRLRPage1 : Entry := .page
  ⟨⟨0,0x4650,0,0xca94,0xc93e,0x6bfd,0,0x6250,0xbf0a⟩,Move.read,
  (Bits.readTree 7 0x2004c000005e9d8000005e9d800000387180000061a800000061a8000000001e00493e169bc49ab40000061a800000061a80138803840293d20000030d400000030d4010b8a1c9a0b156000000c350000000c35005a9d00045003d092809f80493e2c2eb17c0000000186a000000186a00d0de094a230d40000002cc40000002cc401909a13e6861a8000000473940000047394260740022c013d61405080155cd6b368c3500000007998000000799803f8f05a2c186a0000000dc76000000dc760704b0008b0046305bca630d40000001929200000192920c7be18bc461a80000002e454000002e454165e80022c01005940508010c8d74150c35000000048d100000048d100a2980045801e84a81b380249f2ff42182430000005922000000592200000082bc183a600000024c800000024c8000000803e186a00000000d6400000008fd000000008c000c355014400186a501fb0030d4507b30061a8509d200c3505)⟩
def crest425LRLRPage2 : Entry := .void
def crest425LRLRPage3 : Entry := .void
def crest425LRLRPage4 : Entry := .page
  ⟨⟨0,0,91,0xe8d5,0x130e9,0x8138,4,0x57b2,0x9e36⟩,Move.read,
  (Bits.readTree 5 0x2fc240000061a800000061a80000002159630d4030d400000030d4009c40000f20249f0bc0489cfc844400c350000000c35004b7f04b3a1533b186a0186a000000186a00c7ad0af622d1e213d0030d400000030d401ccde0011600f424a02840124f8bae3c5f2b4351f861a800000061a80410b43c940c35006f0886f480000006f480217280045802ab9ac7b60c35007b82854268000005426800000004600249f2d702186a00f62505a450000005a4500000098a218622186a00251b000000251b0000009122186a0186a000ba00000000896000000008c000c355014400186a501fb0030d4504210061a85064500c3505)⟩
def crest425LRLRPage5 : Entry := .page
  ⟨⟨0,0x4650,2,0xc541,0xdcc3,0xa3a0,0,0x564b,0xcea9⟩,Move.read,
  (Bits.readTree 5 0x49ba800000b695000000b69500000071f40c3500c350000000c350027100003c00927c2c7e9c0000061a800000061a80271003c998a371888b80c350000000c350092080004580493e2d6680bb698c3500c350000000c35008609860c80c18d060400c350000000c3500a1b380046002ab9ae20b0c259847eb07b640000007b640685985e368c35007b568486400000048640186400046001e84a80a200249f2c28b0c34e0800902a0f8000002a0f8000006629186a01174a0281e000000281e000000b626186a017cdc00b3f00000007c7000000008c000c355014300186a501fb0030d4504db0061a85063700c3505)⟩
def crest425LRLRPage6 : Entry := .void
def crest425LRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LRLRPage6)
    [crest425LRLRPage0,
     crest425LRLRPage1,
     crest425LRLRPage2,
     crest425LRLRPage3,
     crest425LRLRPage4,
     crest425LRLRPage5]
def crest425LRLRTree : Tree 4 :=
  (Bits.readTree 4 0x60a100001c108a60800e8011e54f00006000de21820000a008f2a60001000de2100640010d84)
theorem crest425LRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x44f2,0x4a38),(0,0x21b1)] :=
  cover _ crest425LRLRList crest425LRLRTree _ (by decide +kernel)
theorem crest425LRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0,0x21b1)] := by
  refine Covers.join 2 0x44f2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0,0x21b1)] 2 0x44f2 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0,0x21b1)] 2 0x44f2 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x44f2,0x4a38),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRLR
def crest425LRRLLLPage0 : Entry := .void
def crest425LRRLLLList : ℕ → Entry := fun _ => crest425LRRLLLPage0
def crest425LRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRRLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] :=
  cover _ crest425LRRLLLList crest425LRRLLLTree _ (by decide +kernel)
def crest425LRRLLRLLPage0 : Entry := .page
  ⟨⟨0,0,135,0x10584,0x167f6,0x6880,3,0x4f80,0x7fcc⟩,Move.read,
  (Bits.readTree 4 0xbd5200000186a000000186a00000009167017390c2ec000000c2ec000fc8003c80927c2f0ac4f35461a8061a800000061a801ae642fc2158af0db861869f000001869f0cf1d0008a00927c58a72305ee1dc401eab2000001eab20243c1753061428418802aab8000002aab8000000022c0124f96bdb8c3490872d033b800000033b80000007a27186a01735601e43000000148b000000008b00186a501420030d4502b00061a85041b00c3505)⟩
def crest425LRRLLRLLPage1 : Entry := .page
  ⟨⟨1,0,53,0x111db,0x14d34,0x539d,207,0x7062,0x6522⟩,Move.read,
  (Bits.readTree 5 0x199f60000030d400000030d4000000116fc03582186a000000186a002aed000790124f8581904df141b9e861a800000061a80243102b9414e9d00000186a000000186a00ba580ce40586f02f90061a800000061a80362640022801e849405000249f1605b0b9ce8629f0c350000000c350079d884900185a30e10c186a000000186a00ea920008b0055735aa6230c7e1f274155040000015504000000011600927cb9a986165c431081a880000001a8800000023300c323894d4815cc00000015cc00000066fb186a0173e0010010000000aec000000008b000c355014200186a501f90030d45041e0061a85064000c3505)⟩
def crest425LRRLLRLLPage2 : Entry := .page
  ⟨⟨1,0,702,0x101c2,0x17067,0x765a,7,0x49b6,0x80c0⟩,Move.read,
  (Bits.readTree 5 0xb5f700000186a000000186a00000008faa80edb8c350000000c35000e7f8003c80927c2c95c278f20e79430d400000030d4012d801fa88a806888b80c350000000c35005cdf04aeb162520a04d1865700000186570eb8e0008b007a125014100927c5b8302ed9e1f40030d400000030d401caf419c2861a803259c50df80000050df817d580022c0155cd7cde8c2a005ec30552e800000552e800000004580249f2eb45186a00e976063cf00000063cf0000008312186a017cdc0180f000000128c000000008c00186a501430030d4503680061a85058b00c3505)⟩
def crest425LRRLLRLLList : ℕ → Entry :=
  Bits.lookupD (crest425LRRLLRLLPage2)
    [crest425LRRLLRLLPage0,
     crest425LRRLLRLLPage1]
def crest425LRRLLRLLTree : Tree 4 :=
  (Bits.readTree 2 0x8200001000f1410032002a1d4)
theorem crest425LRRLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3fac,0x424f),(0x21b1,0x3289)] :=
  cover _ crest425LRRLLRLLList crest425LRRLLRLLTree _ (by decide +kernel)
def crest425LRRLLRLRPage0 : Entry := .page
  ⟨⟨0,0,79,0xf5bd,0x13ebf,0x7166,0x63c,0x7173,0x989a⟩,Move.read,
  (Bits.readTree 4 0x2dffc0000061a800000061a800000023a28061662f9e6000002f9de017fc000f20249f0b6809d510c3500c350000000c350038e20721a2a4861461a30d2e0000030d2e1fe5c001140124f8b3ff05e7483578061a800000061a804829434230c35007c9d056c580000056c5817628004580249f2f6ec186a0100af0609f000000609f000000854b186a01676002352000000176a000000008c00186a501430030d4502b10061a85041900c3505)⟩
def crest425LRRLLRLRPage1 : Entry := .page
  ⟨⟨1,0,104,0xe59f,0xefcf,0x4648,119,0x826f,0x766c⟩,Move.read,
  (Bits.readTree 6 0x480b800000c19d800000c19d800000705f0c3500c350000000c3500272a8003c00927c2ca5ac61a8061a800000061a80138802533143c30fd00186a000000186a00f6860008a00927c5d1d45df643020061a800000061a804237c23310c350076618a3dc800000a3dc87bd584c16186a00eae00f666000000f6660ac950008b0043235a6d630d4021d861845400000184540fc881751c61a803c6b02054c000002054c00f880022c00dbb94050800f42540ac00124f96ea10c31007b328359500000035950000005d581857d108aa04a330000004a33000000008b00249f5811a30d402959a0540400000054040000013c70c34e8a25b00bc80000000bc80000005cdb186a0169e0008af0000000578000000008b00061a50141000c35501f800186a503660030d4506f80061a85085300c3505)⟩
def crest425LRRLLRLRPage2 : Entry := .page
  ⟨⟨1,0,473,0xe1d8,0x128c8,0x7830,2,0x5c4c,0xa69c⟩,Move.read,
  (Bits.readTree 5 0x2801c0000061a800000061a80000003ffb861a8061a800000061a8013b18001e00493e178402532c0000030d400000030d40154c21fac8a619874830c345000000c34508dee0004500493e2d6eb17cd80e3a918408000001840810dca0e3a230d361f27414edc0000014edc05d220011600927cbe66c61a7c3e5dc1877000000187700000026e80c34a8961f810a280000010a280000063c7186a017356010880000000be3000000008b000c355014200186a501f90030d4503670061a8504d200c3505)⟩
def crest425LRRLLRLRList : ℕ → Entry :=
  Bits.lookupD (crest425LRRLLRLRPage2)
    [crest425LRRLLRLRPage0,
     crest425LRRLLRLRPage1]
def crest425LRRLLRLRTree : Tree 4 :=
  (Bits.readTree 2 0x8200001000f1410032002a1d4)
theorem crest425LRRLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x21b1,0x3289)] :=
  cover _ crest425LRRLLRLRList crest425LRRLLRLRTree _ (by decide +kernel)
theorem crest425LRRLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x424f),(0x21b1,0x3289)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x424f),(0x21b1,0x3289)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3fac,0x424f),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRLLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x424f),(0x21b1,0x3289)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3fac,0x424f),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRLLRLR
def crest425LRRLLRRPage0 : Entry := .void
def crest425LRRLLRRPage1 : Entry := .page
  ⟨⟨1,0,177,0xf78f,0x12e39,0x7d48,2,0x5a75,0x950b⟩,Move.read,
  (Bits.readTree 4 0x18eb60000030d400000030d4000000110ac07132186a000000186a0033f8000790124f85b7044e08829f4c61a800000061a8024bcc384415061186a0186a000000186a00bd6709efe2c92213d0030d400000030d401ca9e0011600f424a02820124f8b7b38610842e1b03c854000003c8540a1603fe90c347879a2853608000005360800000004580249f2d3ad186980fa5c05e7b0000005e7b0000008821186a0186a001dd8000000141e000000008c00186a501430030d4502b10061a8504d400c3505)⟩
def crest425LRRLLRRPage2 : Entry := .void
def crest425LRRLLRRPage3 : Entry := .void
def crest425LRRLLRRPage4 : Entry := .page
  ⟨⟨1,0,39,0xd168,0xdc31,0x7101,3,0x5601,0xb3f4⟩,Move.read,
  (Bits.readTree 5 0x22694000005e214000005e214000003843061a8061a800000061a8013880001e00493e165d5030d4030d400000030d4009c401f000a37e0a00d8c34f800000c34f88a380004500493e2d17d181d70a6e01839600000183961067b0d7dc30c5c1b2cc140020000014002085580011600927cba51061a743996814bbc0000014bbc0000032bc186a00f824021f900000021f900000086d7186a017cdc00fa700000009e3000000008c000c355014200186a501f90030d4503670061a8504c200c3505)⟩
def crest425LRRLLRRPage5 : Entry := .void
def crest425LRRLLRRList : ℕ → Entry :=
  Bits.lookupD (crest425LRRLLRRPage5)
    [crest425LRRLLRRPage0,
     crest425LRRLLRRPage1,
     crest425LRRLLRRPage2,
     crest425LRRLLRRPage3,
     crest425LRRLLRRPage4]
def crest425LRRLLRRTree : Tree 4 :=
  (Bits.readTree 3 0xa10300006000f1410039002a1d48200001000f1410032002a1d400640422982)
theorem crest425LRRLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x424f,0x44f2),(0x21b1,0x3289)] :=
  cover _ crest425LRRLLRRList crest425LRRLLRRTree _ (by decide +kernel)
theorem crest425LRRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] := by
  refine Covers.join 2 0x424f ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] 2 0x424f = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x424f),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] 2 0x424f = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x424f,0x44f2),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRLLRR
theorem crest425LRRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRLLR
def crest425LRRLRPage0 : Entry := .void
def crest425LRRLRList : ℕ → Entry := fun _ => crest425LRRLRPage0
def crest425LRRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRRLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x3289,0x4362)] :=
  cover _ crest425LRRLRList crest425LRRLRTree _ (by decide +kernel)
theorem crest425LRRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x4362)] := by
  refine Covers.join 3 0x3289 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x3289)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x4362)] 3 0x3289 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x3289,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRLR
def crest425LRRRPage0 : Entry := .void
def crest425LRRRList : ℕ → Entry := fun _ => crest425LRRRPage0
def crest425LRRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425LRRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x44f2,0x4a38),(0x21b1,0x4362)] :=
  cover _ crest425LRRRList crest425LRRRTree _ (by decide +kernel)
theorem crest425LRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0x21b1,0x4362)] := by
  refine Covers.join 2 0x44f2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0x21b1,0x4362)] 2 0x44f2 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x44f2),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0x21b1,0x4362)] 2 0x44f2 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x44f2,0x4a38),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRRR
theorem crest425LR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0,0x4362)] := by
  refine Covers.join 3 0x21b1 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0,0x21b1)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0,0x4362)] 3 0x21b1 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0x21b1,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LRR
theorem crest425L : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0,0x4362)] := by
  refine Covers.join 2 0x3fac ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0,0x4362)] 2 0x3fac = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0,0x4362)] 2 0x3fac = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425LR
def crest425RLLLLLLLLLPage0 : Entry := .page
  ⟨⟨1,0x4268,0xa1bc,0x5561,0xbef8,0x2d18,2,0x4db7,0x4ea7⟩,Move.read,
  (Bits.readTree 9 0x1a7601dfb4609b400000609b4000003966426d505d7ac000005d7ac00000001e00493e170981fb501b3f430d400000030d4009c40101e8af82866ba0c350000000c35003c2d0004500493e2e40c30d401f90230d400000030d40183be116fc61a804586055c480000055c483245426808c350088858881100000088110444c850e3186a0114de10ce10000010ce10945f0008b004016501420043235aaa230d4022a321fb60000001fb60113de15f6861a804530438d740000038d74172cc2c948c35008aa006ad68000006ad68217880045801d5f280a1001dc12d9d6186a011a000c8b4000000c8b403b5f0b84c30d402373c172d000000172d005990001160070e8a02840073f6b772c61a804890c254540000025454030400022c00dbb94107800f4254190c0124f974540c3500968603a278000003a278000007636186a01367404fa60000004fa6000000008b00249f5ebac30d4027a66056560000005656000001d8ec61a80510a0054bc00000054bc000003b360c3500a3b700540000000054000000077be186a014c4b0059a00000002f7000000008b00030d5014200061a501f9000c35502b000186a5041e0030d450b430061a850cae00c3505)⟩
def crest425RLLLLLLLLLList : ℕ → Entry := fun _ => crest425RLLLLLLLLLPage0
def crest425RLLLLLLLLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLLLLLLList crest425RLLLLLLLLLTree _ (by decide +kernel)
def crest425RLLLLLLLLRLLPage0 : Entry := .page
  ⟨⟨1,0x1f40,0x790f,0xb13b,0x13a6e,0x3b11,0,0x5e88,0x3e76⟩,Move.read,
  (Bits.readTree 9 0x21e5c0207430d400000030d400000013edf02671186a000000186a0000000a1bb820c50c350000000c350000000003c8086472d265c16c1c61a800000061a8000000370c550d0187f861a800000061a8001d6800220036ee9404b403d091409dc0493e1724a293d412dac30d400000030d400a06e10878b0b6855ed8c350000000c35002c96852862ded21763c30d400000030d40113e00011400f424a02800124f8ba070c06f069d90c350000000c350048cb874dc30d401e87430c120000030c12167ca0011400aae6b0f3861a80426745501800000550182dbc425da8c350086b808d9c0000008d9c0233e84d44186a0110cd11ca70000011ca7062880008b00419c59e7a30d40221362258400000225840b7b41417861a7c4424843ffc0000043ffc164840022c00fd49686d8c35008a308709780000070978099280045801f47a80fc80200b281b3802191ad257186a01166c0c9a4000000c9a4000000ab6030d40231201991e000001991e00000001160073f6b65d061a80487702939c000002939c000000022c00dbb9407e400f4254190c0124f970e98c35008f9803f3b8000003f3b800000618a186a01290105a120000005a12000000008b00249f5c0e830d40260d8068460000006846000001844c61a804d8fc06434000000643400000309f0c35009cd080639800000063980000060d5186a013fe3005db0000000384000000008b00030d5014200061a501f9000c35502b000186a5041e0030d450bf90061a850e1a00c3505)⟩
def crest425RLLLLLLLLRLLList : ℕ → Entry := fun _ => crest425RLLLLLLLLRLLPage0
def crest425RLLLLLLLLRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3520,0x3671),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLLLLLRLLList crest425RLLLLLLLLRLLTree _ (by decide +kernel)
def crest425RLLLLLLLLRLRPage0 : Entry := .page
  ⟨⟨1,0x4650,0x6d35,0xb280,0x14631,0x35f3,44,0x61e2,0x49d4⟩,Move.read,
  (Bits.readTree 10 0x11dfb00000186a000000186a0000000a18181d0a0c350000000c350000f70550a56a031230c350000000c35001cfb80042007a122809480927c2e0c453294247d861a800000061a801f8dc21c11613d0b9821869f000001869f0696d0a5185e0102d82c61a800000061a80249540022801e849405000249f174cd1863d0d8e3186a000000186a00d337094de30d402240830d400000030d402300a14aac61a80468fc5914000000591403ec042b820c350088e808b8a8000008b8a84969059a4186a0118a31033c000001033c06e100008b003e8f50142004016501f90043235b7ba30d40231ac20d460000020d461080217a0061a804690c4102c000004102c212602fdb0c35008e8f07fcc0000007fcc041f700045801d5f280a1001dc12e11f186a011d580fdf4000000fdf4083730c39c30d3823bc01cc5e000001cc5e0ac9400116007332b8a1461a6447bf838d740000038d741475831908c34f08fef8704d800000704d828bf00045801c6aa80a1001c9bae32c186a011fa80b050000000b050006610008b003874503670039fb5ca4830d402452a134e000000134e00000000116006ddca0c86007a12a123e00927cbc23461a80496581e7c0000001e7c00000038420c350095f082a7b8000002a7b800000004580124faefe3186a0131a802f150000002f15000000e09030d4026d5402e360000002e36000001c19861a804e69402e280000002e280000038378c35009d8d002e300000002e3000000707a186a013bd3002e200000002e2000000e0f230d402785e002e000000002e00000018521141d80000200000000000000000079000061501300000c3501e70001865029e00030d5035500061a5040c000c35504c300186a506310030d4510320061a85125300c3505)⟩
def crest425RLLLLLLLLRLRPage1 : Entry := .page
  ⟨⟨1,0,0x9979,0x528d,0x5a97,0x47a1,52,0x48fb,0x53e8⟩,Move.read,
  (Bits.readTree 7 0xe390000005c464000005c4640000024d00b5f80bfe62f40a000002f3dc03e80001120249f0ba2c0d6cd0967a178460000017829055f0085a848f943319461a400000061a4020ae0002280249f16fec183890e34e186a000000186a0099e80ee1461a803f1a85d868000005d8683853c3e09186a01073110ccb0000010ccb06d960008a00432358aa630d4020bdc1dbf8000001dbf80b7ac11f3861a80420802fe70000002fe700a9700022c00e7ed644d8c350086ba847b980000047b98059580045801b77280fc801e84a81b280249f2ccb1186a011807070960000007096000000b59c30d40255da09dc80000009dc8000000011600493eb67c061a804e2a40b20c000000b20c000002d4a0c35009ed680aa50000000aa50000005c64186a0149d100fa20000000834000000008b00061a50142000c35501f900186a503670030d4507ae0061a85091900c3505)⟩
def crest425RLLLLLLLLRLRList : ℕ → Entry :=
  Bits.lookupD (crest425RLLLLLLLLRLRPage1)
    [crest425RLLLLLLLLRLRPage0]
def crest425RLLLLLLLLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010047984)
theorem crest425RLLLLLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3520,0x3671),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLLLLLRLRList crest425RLLLLLLLLRLRTree _ (by decide +kernel)
theorem crest425RLLLLLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3b150,0x3e9f4),(0x3520,0x3671),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLLLRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x4362,0x4bce)] 1 0x3e9f4 = ![(0xcaf,0xde2),(0x3e9f4,0x42298),(0x3520,0x3671),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLLLRLR
def crest425RLLLLLLLLRRPage0 : Entry := .page
  ⟨⟨1,0,0x7315,0x90cb,0xd83f,0x516c,0,0x4f8c,0x5531⟩,Move.read,
  (Bits.readTree 8 0xa332072d8186a000000186a0000000c100f76e07989186a000000186a001f4a000880124f85816847724272e061a800000061a8011800253814a940d30b186a000000186a007d6f0008a00927c5e1e45d0b836e305ffe4000005ffe4227c83f7f186a00e055186a000000186a00b1250008a0055735867030d4020d6c2baf4000002baf415eb21276c61a80411fc45f940000045f9420ebc26ea0c35008256084b080000084b083e288004580200b280a1002191ad204186a0104e70fb9b000000fb9b075940a83e30d4020b081a0de000001a0de05fda00116007704b541c61a80425bc2b6b0000002b6b0000000022c00e7ed6b818c3500885c04bea8000004bea8000000045801b7728158001e84a826a80249f2dd83186a011c2e079070000007907000000c82e30d2a243f20a842000000a842000000011600493eb8d0c60ed84f3280be38000000be380000031cc8c25c0a1e900bc30000000bc3000000643c186a014cfa00b36000000068e000000008b00061a50142000c35501f900186a503670030d4509d40061a850b4000c3505)⟩
def crest425RLLLLLLLLRRList : ℕ → Entry := fun _ => crest425RLLLLLLLLRRPage0
def crest425RLLLLLLLLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3671,0x37c3),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLLLLLRRList crest425RLLLLLLLLRRTree _ (by decide +kernel)
theorem crest425RLLLLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] 2 0x3671 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x3671),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLLLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] 2 0x3671 = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3671,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLLLRR
theorem crest425RLLLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] 0 0xcaf = ![(0xb7d,0xcaf),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] 0 0xcaf = ![(0xcaf,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLLLR
def crest425RLLLLLLLRPage0 : Entry := .page
  ⟨⟨1,0,0xc5d3,0x1bc7,0x677,0x5fc9,81,0x39c5,0x586b⟩,Move.read,
  (Bits.readTree 5 0xb08c8c3500b08c8000007080000000e0f060ae861a8060ae800000002240493e178da0000017b2230d400000030d400341e173a8865e05dd10c350000000c350027100004500493e2c4db186a00e94b17456000001745608bec099bc30d4022a0a1647c000001647c0675c0011600927cbb15061a80491b016e9c0000016e9c0000029600c3500a2de01a650000001a65000000738d186a01532a01e3f0000000f56000000008b000c355014200186a501f90030d4503670061a8504d200c3505)⟩
def crest425RLLLLLLLRList : ℕ → Entry := fun _ => crest425RLLLLLLLRPage0
def crest425RLLLLLLLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4bce,0x543a)] :=
  cover _ crest425RLLLLLLLRList crest425RLLLLLLLRTree _ (by decide +kernel)
theorem crest425RLLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLLR
def crest425RLLLLLLRLLPage0 : Entry := .page
  ⟨⟨1,0x4268,0x8ebb,0x42b9,0x7afe,0x2945,6,0x4f1e,0x5f08⟩,Move.read,
  (Bits.readTree 8 0x2c1fc0000052c000000052c00000003e40c1ebdc4d2cc000004d2cc00000001e00493e16b122210a16c4a30d400000030d4012ce015b48c35006e2f0c350000000c350083498728830d4022d5e20ab20000020ab2125661173c61a804499032924000003292416278257f0c35008ba306a170000006a17035af00045801cfdacf89186a0117fc0cb94000000cb940665c0a3bc30d4022c6416cd60000016cd609c3000116006aceb4ef861a804627c29cf40000029cf4104082ac90c35008df184c640000004c6401ace0004580192d280a10019f0a8158001b772820f001e84a826a00249f2d798186a011c5d07d020000007d020193e0bb5630d40237fa0e554000000e5540237c00116005b8cb8d6461a8048460182a800000182a8000080022c00aae575de0c350099ff024760000002476000000004580124faeb1b186a01435d028910000002891000000d77430d40290c2026d800000026d8000001b08061a8052a3c025a400000025a400000362e0c3500a5c90024e000000024e0000006da9186a014dc400317000000019c000000008b0001865014200030d501f900061a502b0000c355036700186a506430030d450bf90061a850cae00c3505)⟩
def crest425RLLLLLLRLLList : ℕ → Entry := fun _ => crest425RLLLLLLRLLPage0
def crest425RLLLLLLRLLTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLLLRLLList crest425RLLLLLLRLLTree _ (by decide +kernel)
def crest425RLLLLLLRLRLLPage0 : Entry := .page
  ⟨⟨1,0,0x3177,0xd545,0x14332,0x3f3d,0,0x6668,0x5894⟩,Move.read,
  (Bits.readTree 10 0xd82d00000186a000000186a0000000fefa0a2ff186a000000186a004e32000780124f85d97132170b22d177cc00000177cc04e670c770aa7f05a090c350000000c35003d450004480493e2c8122f7c6181042f34c000002f34c0cfda14248c0b2070238bf6d800000bf6d84fdd80045002ab9ad7de30d401f0dc2c46e000002c46e1b38619ee8c350083ab87d850000007d8503da606c9c30d402111e1b720000001b7200c2e4001140073f6bcdf8c350083df86746800000674682cdd8772e30d4020eb418fa00000018fa00ab601e408c3500837b8614400000061440290900045001a52280a0001ab3afa7e30d4021000179b800000179b8097301ee98c350083c2059ab00000059ab01b9b800450019bfafc0030d402128813bd40000013bd400d680011400663abf3c0c3500853004a4f8000004a4f800018004500192d281560019f0a8267001b772831d001e84a837800249f2fe9430d4021d981142000000114200000010b9861a80447bc1fee4000001fee4000000022c00b71963fa8c350087e5839d500000039d5000000004580155cad1221854d11d8a059500000005950000000008b00249f5a1dc30d4025fe808b380000008b3800000146b8616484d02c0b158000000b158000000022c00493d68820c35009c1a811e200000011e20000004c641865d136f3017990000001799000000008b0009275a02e30d10279960268a000000268a000001fb60c31589e778060280000006028000000045000249af18430bd427bda00cda0000000cda0000011338616d05004400c180000000c18000002cd01860014011001ba0000000112000000008a0000c350141000186501f700030d5036400061a504d2000c355064000186a5091b0030d4511a30061a85130c00c3505)⟩
def crest425RLLLLLLRLRLLPage1 : Entry := .page
  ⟨⟨1,0,0x7b01,0x6112,0x6bbe,0x4336,13,0x4d0e,0x5bd4⟩,Move.read,
  (Bits.readTree 6 0x590c0000015db90000015db9000000e1004d3f800000c2e4000000c2e4027100004480927c2e26437fec22cbc59d9c0000059d9c157c0202b134370bd4c17dec0000017dec06d400008a00927c5ba2c5dfb4364245da0c000005da0c2a34032b5186a01047b1251700000125170bf850fb4461a8041bc03206c000003206c0e36422350c350084bc0496b800000496b8081280045801b77280a0801e84a80fb80249f2c8c7186a01121706aec0000006aec000000abae30d4024ccc096a200000096a2000000011600493eb553061a804ff540ac90000000ac90000002aeb8c3500a32f00a6d0000000a6d000000577a186a0156b300eae00000007e3000000008b00061a50142000c35501f900186a503670030d4506400061a8507ab00c3505)⟩
def crest425RLLLLLLRLRLLList : ℕ → Entry :=
  Bits.lookupD (crest425RLLLLLLRLRLLPage1)
    [crest425RLLLLLLRLRLLPage0]
def crest425RLLLLLLRLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010047984)
theorem crest425RLLLLLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLLLRLRLLList crest425RLLLLLLRLRLLTree _ (by decide +kernel)
def crest425RLLLLLLRLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x34ba,0xbbcd,0x114c1,0x401d,0,0x62c2,0x62cd⟩,Move.read,
  (Bits.readTree 10 0xb19200000182c300000182c3000000e19104593180ae00000180ae06d64000780124f85b3b893618229f0bbc3800000bbc382af8064d455f1c2c024615d400000615d4190bc002240249f16318177240d86d163c500000163c509e6c0b8fc61a80396305fb10000005fb10487043152186a010b9c0fa56000000fa560bc8d0e3b061a8041f3c3bdd0000003bdd03121c3cf3186a0107210b23b000000b23b040090fbdc61a80418dc2d764000002d7641103c3ff3186a0106750a6ef000000a6ef0387a0008a0031975014000325a501f60033e1502ac0036ee50362003d095041800493e5819c30d4020d66142900000014290068d81080061a804194c27c640000027c640ccc8212a0c3500838304e278000004e278189b000458017d7280a10018082c2dc186a0106e5099ef00000099ef02f8c0869630d4020e1612dfe0000012dfe05afa00116005dd6b0f0c61a8041cb02506800000250680ad18222d0c35008375048e580000048e5814c380045801713a80a1001744a81580017a6ac4d9186a01070f08ce90000008ce9020ff08ac630d4020f2c11662000001166203a7000116005ac8b173c61a8041f041facc000001facc000180022c00b40963238c350084f503ccf0000003ccf000000004580161fa81580016e32c558186a0113a70676b000000676b000000008b002ab958c6230d40261ce0b1da000000b1da0000014ac861a804c67c1371c000001371c000000022c007a114050800927d69668c35009abf81d850000001d8500000052ff186a01360a027830000002783000000008b00124f5a41630d402763002c480000002c4800000148a061a805070802c440000002c4400000291a8c3500a260802c380000002c38000005117186a014c05002860000000194000000008b0001865014200030d501f900061a502b0000c355041e00186a50e200030d45131a0061a85148400c3505)⟩
def crest425RLLLLLLRLRLRList : ℕ → Entry := fun _ => crest425RLLLLLLRLRLRPage0
def crest425RLLLLLLRLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3520,0x3671),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLLLRLRLRList crest425RLLLLLLRLRLRTree _ (by decide +kernel)
theorem crest425RLLLLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x4362,0x4bce)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x42298,0x45b3c),(0x3520,0x3671),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLRLRLL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x4362,0x4bce)] 1 0x45b3c = ![(0xcaf,0xde2),(0x45b3c,0x493e0),(0x3520,0x3671),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLRLRLR
def crest425RLLLLLLRLRRPage0 : Entry := .page
  ⟨⟨1,0x4268,0x3a3b,0xd036,0x16b7a,0x5585,207,0x5629,0x6e3a⟩,Move.read,
  (Bits.readTree 6 0x39e880000061a800000061a8000000264aa06a8c30d400000030d400803c000f20249f0bbce1478e07c51186a000000186a006e920a42c56e402be94619640000061964325e4002280249f17bb2183020ca9515ed80000015ed80aef909a4a30d4022c0e2882600000288261e7a41796461a8047a983d3d0000003d3d027724343e8c35008d0e8590f800000590f8363c00045801b77280a1001e84a80fc80249f2f5d5186a011dbb078330000007833000000ee6230c9c2487e083600000008360000000011600493eba43c61a3c525e80bf9c000000bf9c0000033578c3478a63880d580000000d58000000795c186a015d840093c0000000601000000008b00061a50142000c35501f900186a503670030d4506420061a8507ad00c3505)⟩
def crest425RLLLLLLRLRRList : ℕ → Entry := fun _ => crest425RLLLLLLRLRRPage0
def crest425RLLLLLLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3671,0x37c3),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLLLRLRRList crest425RLLLLLLRLRRTree _ (by decide +kernel)
theorem crest425RLLLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] 2 0x3671 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x3671),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLRLRL
  · rw [show Tree.upper ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] 2 0x3671 = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3671,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLRLRR
theorem crest425RLLLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xcaf ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] 0 0xcaf = ![(0xb7d,0xcaf),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] 0 0xcaf = ![(0xcaf,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLRLR
def crest425RLLLLLLRRPage0 : Entry := .page
  ⟨⟨1,0,0x9f74,0x246b,0x844,0x50c6,22,0x45eb,0x6a98⟩,Move.read,
  (Bits.readTree 5 0x9fc08603689fc0800000796c07a2008cec5b024391245b01400000002240493e17c0212cb41885a2f110000002f1100dcd418e48c3500797688c198000008c19828900775a30d402103a28b5a0000028b5a1f0a41147861a8043f582362c000002362c02f900022c00f425405040124f967390c35008e9c0358080000035808000005dd2186a012a0b049e200000049e2000000008b00249f5fc4061a80560000cb1c000000cb1c00000276f186a016b53019470000000ff6000000008a000c355014000186a502ae0030d4504d10061a85058600c3505)⟩
def crest425RLLLLLLRRList : ℕ → Entry := fun _ => crest425RLLLLLLRRPage0
def crest425RLLLLLLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4bce,0x543a)] :=
  cover _ crest425RLLLLLLRRList crest425RLLLLLLRRTree _ (by decide +kernel)
theorem crest425RLLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLRL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] 3 0x4bce = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLRR
theorem crest425RLLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] 1 0x42298 = ![(0xb7d,0xde2),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] 1 0x42298 = ![(0xb7d,0xde2),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLLR
def crest425RLLLLLRPage0 : Entry := .page
  ⟨⟨1,0,0x9ece,0x394a,0x3c1e,0x59c8,9,0x3c30,0x63c9⟩,Move.read,
  (Bits.readTree 6 0x33e22c98e000002c98e000001151069c905cbd1711c070921711c00000000890124f85f78066a704dcc0bb29800000bb2980d060595e239001a20630d400000030d400f0ca001140124f8bd760c350078f28be6b000000be6b04dd0048f518693107960e23a000000e23a02a9d0a56230d40206941b81c000001b81c06f6c00116008646b62f461a8041f94271480000027148000002f8e8c350087b38467900000046790000200045801b77280a1001e84a815800249f2e348186a011c8e070810000007081000000d632304182729c0a548000000a548000000011600493ebaa08605e4514480b7a8000000b7a800000355e0c0608a6b080b750000000b750000006c66186191520700c0100000006b3000000008b00061a50142000c35501f900186a503670030d4506f90061a85086400c3505)⟩
def crest425RLLLLLRPage1 : Entry := .page
  ⟨⟨1,0,0x8b0d,0x3471,0x1b5a,0x47a2,1,0x48b5,0x671e⟩,Move.read,
  (Bits.readTree 7 0x1348d01c571348d00000090d91601f000001601f00000000640124f85e1d060ad866258b575000000b57503b8d0680a2e4501c69c303f200000303f21b6dc1dfd8c3500813a079fb80000079fb83bf6849ed186a01019e0b178000000b178034740a59a30d402022812b400000012b40039ea15c5461a80406d41f19c000001f19c013b00022c00cf854050800dbb9407e400f42540abc0124f96af80c350086648363e800000363e8000005ab8186a0118a205eee0000005eee000000008b002ab95b3a230d4025a7e08eca0000008eca000000011600493eb629861a8051b100a684000000a684000002cb30c3500a52f009d880000009d88000005c02186a01581a00f9d0000000829000000008b00061a50142000c35501f900186a5041e0030d4507af0061a85086400c3505)⟩
def crest425RLLLLLRPage2 : Entry := .page
  ⟨⟨1,0,0x8d26,0x25e6,74,0x53d9,14,0x42c5,0x750f⟩,Move.read,
  (Bits.readTree 5 0x49d4020fb049d40000002e0b89b960000009b96000000003180927c2c5261497a1770c2c24c000002c24c0e42610bf061a80360c453060000005306026f0c25098c35008146069bd00000069bd023a005765186a0105f307e120000007e1200c640008b003d095014200493e5c9fa30d40227340bc30000000bc300000017c2c61a804f2e0100ec00000100ec000000022c00927d685a0c3500a5860170f800000170f8000006723186a015c9901af20000000e94000000008b000c355014200186a502b00030d4504d50061a85058b00c3505)⟩
def crest425RLLLLLRList : ℕ → Entry :=
  Bits.lookupD (crest425RLLLLLRPage2)
    [crest425RLLLLLRPage0,
     crest425RLLLLLRPage1]
def crest425RLLLLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00979c800010422982)
theorem crest425RLLLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x4362,0x543a)] :=
  cover _ crest425RLLLLLRList crest425RLLLLLRTree _ (by decide +kernel)
theorem crest425RLLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] := by
  refine Covers.join 2 0x37c3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] 2 0x37c3 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] 2 0x37c3 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLLR
def crest425RLLLLRLLLLLPage0 : Entry := .page
  ⟨⟨1,0,0x56d3,0xca82,0x125f8,0x38d9,0,0x5ee0,0x4212⟩,Move.read,
  (Bits.readTree 7 0x1d66a02c9830d400000030d400000011684602c196f461a800000061a800056c0021c0493e1669426cdc12aae30d400000030d4008d9018b714e710bdd0186a000000186a00521b0ecd0b31e063df0c350000000c35002d5500044803d092809f00493e2cafe2f97a1a42a30d400000030d400c0f014f68c35006ee30c350000000c3500462300045002ab9ada3230d402039026eb00000026eb00e67618ce8c350083c007ada0000007ada01006867ca30d402122e1ad4c000001ad4c000000011400802ca0280008646bb028c3500861286505800000650580002070d230d4021e0e195f400000195f400000001140073f6bcb78c35008baf052cf00000052cf0000000045001b77280fb001e84a820c00249f2f77230d40260081346c000001346c00000124a861a80472a81fd6c000001fd6c000000022c00aae5666c0c2b308f8802d050000002d05000000004580124facc5c186a012e6a0479a000000479a00000097d230d3026738065d000000065d0000000011600249eb3138616704e204064a400000064a40000026368c2e109e588064880000006488000004d15186a014111006340000000396000000008b00030d5014200061a501f9000c355036700186a5058b0030d450b3b0061a850d5a00c3505)⟩
def crest425RLLLLRLLLLLPage1 : Entry := .page
  ⟨⟨1,0x1f40,0x4bb1,0xd56d,0x14887,0x42f6,0,0x611d,0x4d12⟩,Move.read,
  (Bits.readTree 9 0x1ea54009f830d400000030d400000011fa6014311868100000186810000009cd0816d38c350000000c350000000003c8086472ce6401736c61a800000061a800d1a0001e403d0914070c0493e172e027e001286430d400000030d400f7601ad61660b096c3186a000000186a0047060a4b85b8082d41c61a800000061a801eb080022801e849404fc0249f17372180770ce98186a000000186a007f4b0e7486104c376b45950c000005950c2a78c002280155cd610a8c350081748c350000000c3500805e84849186a0111d215fbf0000015fbf0ddb3097b030d4022066264300000026430171280011600802ca0284008646b409461a80443384967400000496742cb4c29130c3500877d8827400000082740479780045801dc12d498186a01100c0e390000000e390050b30ab7a30d402211e1bb76000001bb76094b00011600726eb5ab861a80445fc2e824000002e82402ce80022c00e1d1407e400e7ed6b608c35008dfe04e270000004e270000000045801b772820f001e84a832180249f2e039186a0120fe079e700000079e7000000c61830d40255b20ab14000000ab14000000011600493eb902c61a804d9380efa4000000efa400000320e0c35009d1b0144680000014468000000045800927ae281186a01417d017f100000017f1000000c55e30d4028d5a017cc00000017cc0000018b1061a8052488017b400000017b40000031698c3500a5298017a800000017a800000613b186a014cc10015000000000d2000000008b0000c350142000186501f900030d502b000061a50367000c35504d500186a506430030d450e1e0061a85103e00c3505)⟩
def crest425RLLLLRLLLLLList : ℕ → Entry :=
  Bits.lookupD (crest425RLLLLRLLLLLPage1)
    [crest425RLLLLRLLLLLPage0]
def crest425RLLLLRLLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem crest425RLLLLRLLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x3671),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLRLLLLLList crest425RLLLLRLLLLLTree _ (by decide +kernel)
def crest425RLLLLRLLLLRPage0 : Entry := .page
  ⟨⟨1,0,0x604e,0x9dca,0xd221,0x4a05,140,0x4ed1,0x598e⟩,Move.read,
  (Bits.readTree 7 0x2626420e5061a800000061a800000029c03e0b414b5c6102c000006102c03268002200493e169862508a139822fb06000002fb06057de1f1214ba00cfad186a000000186a006f110008900927c5b4e45fad8375e85bcb8000005bcb821888371a186a01070114c820000014c820906c0efc861a80417bc3d590000003d5901615400228010c8d60b08c3500855505722800000572280002846f0186a01115c0983d000000983d000000008b0036ee50142003d09502ae00493e597ac30d4023a2c0f172000000f1720000017388618504be60167f000000167f0000000022c00927d6e998c33809ddc0170000000017000000005d64186a014a04017150000001715000000e14461a805772c0364000000036400000020b5186a01627e008a40000000523000000008a00030d5014000061a501f7000c35502ae00186a5041c0030d4507ac0061a85091600c3505)⟩
def crest425RLLLLRLLLLRList : ℕ → Entry := fun _ => crest425RLLLLRLLLLRPage0
def crest425RLLLLRLLLLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLRLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3671,0x37c3),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLRLLLLRList crest425RLLLLRLLLLRTree _ (by decide +kernel)
theorem crest425RLLLLRLLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] := by
  refine Covers.join 2 0x3671 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] 2 0x3671 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x3671),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLLLLL
  · rw [show Tree.upper ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] 2 0x3671 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3671,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLLLLR
def crest425RLLLLRLLLRPage0 : Entry := .page
  ⟨⟨1,0,0x6147,0xaf27,0xd8a4,0x3e7f,9,0x5e1c,0x47d0⟩,Move.read,
  (Bits.readTree 9 0xb2bf06347186a000000186a000000083407e2b034c38c350000000c350001700004480927c2df8c4a38c240e461a800000061a800ee3c357a28864179c230d400000030d400987412d50b380854b08c350000000c3500306b80045003d092809f80493e2d7462e1b41ab54308c400000308c41206218d60c0c006bd58c350000000c35005b9400045002ab9ae85a30d402114c3070e000003070e1a7561cc38c350082878951e000000951e04887878a630d4020f32230ca00000230ca10ef40011400802ca0280008646b005861a8041a88432380000043238205ac20e70c3500829987a4b0000007a4b0371a80045801dc12c382186a0106ae0f0dd000000f0dd06e440897030d4020c361c002000001c0020a1520011600726eb149461a80423002ce44000002ce44000000022c00e1d1407e400e7ed62ef0c35008666853e100000053e10000004953186a010fd709ca10000009ca1000000008b0033e1501420036ee504d5003d09506f700493e5930a30d4023a580f678000000f6780000014dac61a804906c156440000015644000000022c00927d69838c35009d78021bc00000021bc0000005321186a013f6102db10000002db1000000008b00124f5a56430d40287fe0309400000030940000014b3061a8052950030ac00000030ac00000296c0c3500a6a40030a800000030a8000005362186a0152a0002e900000001b4000000008b0001865014200030d501f900061a502b0000c355041e00186a5058c0030d450e1b0061a85103b00c3505)⟩
def crest425RLLLLRLLLRPage1 : Entry := .page
  ⟨⟨1,0,0x771e,0x8143,0x8edb,0x4bbb,135,0x4ca8,0x57f3⟩,Move.read,
  (Bits.readTree 6 0x477f077e71746b0000017464000000ad88648383f2b0c350000000c350012c00004480927c2f0b4404982ead061a800000061a8013880234c144de0ca5f186a000000186a006b120008a00927c5ccb46127c36668608940000060894246fc3d84186a0106d71528100000152810990f0867630d40209fe1f8c8000001f8c80c26400116008646b242c61a8042174296000000029600004e027890c350087f884a0d0000004a0d0000000045801b77280a1001e84a815780249f2d64e186a01160c074660000007466000000c15c30d4025c5e0a43e000000a43e000000011600493eb7f1061a804faf00b94c000000b94c000002ffe0c3500a51280b9a8000000b9a80000061a5186a015ccf00c840000000705000000008b00061a50142000c35501f900186a503670030d4506f80061a85086300c3505)⟩
def crest425RLLLLRLLLRList : ℕ → Entry :=
  Bits.lookupD (crest425RLLLLRLLLRPage1)
    [crest425RLLLLRLLLRPage0]
def crest425RLLLLRLLLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010036713)
theorem crest425RLLLLRLLLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLRLLLRList crest425RLLLLRLLLRTree _ (by decide +kernel)
theorem crest425RLLLLRLLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLLLR
def crest425RLLLLRLLRPage0 : Entry := .page
  ⟨⟨1,0,0xc17f,0x1f5c,954,0x5c11,69,0x3a6e,0x5a6f⟩,Move.read,
  (Bits.readTree 5 0x57ce461a8057ce40000038400000006b403043e30d403043e00000001120249f0b559067c60b223174f400000174f4011270bfbc39ed8334f861a800000061a8013e14002280249f17f70186a00ef1112f1f0000012f1f05e950937e30c282239215e5c0000015e5c054ce0011600927cb9a6461a8048d5016d540000016d540000025930c3500a51b01a630000001a6300000071f2186a0156fb01e5a0000000f96000000008b000c355014200186a501f90030d4503660061a8504d100c3505)⟩
def crest425RLLLLRLLRList : ℕ → Entry := fun _ => crest425RLLLLRLLRPage0
def crest425RLLLLRLLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLRLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4bce,0x543a)] :=
  cover _ crest425RLLLLRLLRList crest425RLLLLRLLRTree _ (by decide +kernel)
theorem crest425RLLLLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLLR
def crest425RLLLLRLRLLPage0 : Entry := .page
  ⟨⟨1,0x4650,0,0x112e0,0x19257,0x3fd3,0,0x6b0f,0x6405⟩,Move.read,
  (Bits.readTree 8 0x1e8800000061a800000061a8000000258180000061a800000061a800000036d940000061a800000061a8000000001e004f589404700557317f5b80000061a800000061a8000000255180000030d400000030d4006944000f201e848a023a0249f0bbb2261760000030d400000030d401388011591497400000186a000000186a0101800008900927c5c988b73b000000c350000000c350079768421e30d400000030d400000030d401e29813c70c3500000007bad8000007bad83c660580a30d400000019ccc0000019ccc0bbba17560c3500000005e7e8000005e7e8294d8602030d4000000165a000000165a0096e0001140064b4a02800067c2a03ec006ddca0558007a12a06c400927cb8c70c35000000054c880000054c8822770665630d400000014242000001424207e0a00114005e9aba7d0c35000000042d080000042d080000000450016e32f1ac30d40000000f860000000f8600000000114005572b099c612b400000168900000016890000000022c00927d69658c20900000015cf80000015cf800000533918569000000156c000000156c000000a6e430c10000000153400000015340000014e346195400000015140000001514000002233186a000000002ef00000001fd000000008a0001865014100030d501f800061a502af000c355036600186a506f50030d450b380061a850ca100c3505)⟩
def crest425RLLLLRLRLLPage1 : Entry := .page
  ⟨⟨1,0,0x63c5,0x7162,0x719a,0x3ee7,161,0x5196,0x6498⟩,Move.read,
  (Bits.readTree 7 0x58630000015d6f0000015d6f0000008fe600000186a000000186a005299000780124f85aea109aa09d6714a310000014a3102ee00d41894a186ff40c350000000c35003cf00004480493e2d3342f47e19d9a2c500000002c50013b1815ac8c350081d9087fd00000087fd04af686a5630d4020db0174940000017494055ee1e938c333880020585e800000585e8119507dee30d4020d2a11a420000011a420189a001140067c2a0280006ddca03ec007a12a055800927cbef30c350088f183a968000003a9680000042e3186a011ba5068680000006868000000008b002ab95902430d4024bfa098c200000098c2000000011600493eb46e461a80508200ab58000000ab580000029110c3500a5a080a888000000a888000005419186a015fc800d600000000766000000008b00061a50142000c35501f900186a5041d0030d4507ab0061a85091400c3505)⟩
def crest425RLLLLRLRLLList : ℕ → Entry :=
  Bits.lookupD (crest425RLLLLRLRLLPage1)
    [crest425RLLLLRLRLLPage0]
def crest425RLLLLRLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010036713)
theorem crest425RLLLLRLRLL : Covers ⟨5,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLRLRLLList crest425RLLLLRLRLLTree _ (by decide +kernel)
def crest425RLLLLRLRLRPage0 : Entry := .page
  ⟨⟨1,0x2af8,0x474,0x10eba,0x16a71,0x40ab,4,0x6a12,0x63f6⟩,Move.read,
  (Bits.readTree 7 0xc46500000186a000000186a00000008091802ee0c350000000c35000000049d0006f9861a800000061a800c318001e403d091404780493e17f044b9441d4c061a800000061a8021340272a291aa1409a30b300000030b301df62001120124f8bc54170b80d7011852900000185290da8f0947461a803c41461a300000061a303fbb82c6e186a0115f40f3e5000000f3e507b710c6f461a8045e743427800000342781929c345d186a010f910b4a4000000b4a4050780008a0033e1501400036ee501f6003d09502ac00493e5df0861a804146821ea80000021ea8000cc201f8c35007e8683c758000003c75800000004580155cacb0b1844a10259055eb00000055eb000000008b00249f5912c30a082274e05c440000005c4400000156b061664475500559c000000559c000002b268c31b88f31805480000000548000000527d186a0173640042900000002ca000000008b00030d5014200061a501f9000c35502b000186a504d40030d4508610061a8509ca00c3505)⟩
def crest425RLLLLRLRLRList : ℕ → Entry := fun _ => crest425RLLLLRLRLRPage0
def crest425RLLLLRLRLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLRLRLR : Covers ⟨5,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] :=
  cover _ crest425RLLLLRLRLRList crest425RLLLLRLRLRTree _ (by decide +kernel)
theorem crest425RLLLLRLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLRLR
def crest425RLLLLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xa1b4,0x2ebf,0xa07,0x5377,0xa14,0x4034,0x6bf7⟩,Move.read,
  (Bits.readTree 5 0x2a1801e16e2a18000000115d81005011160bacc055ce8bac981b580004500927c2c58814c0a16bf230d400000030d4010fa61aed0c350075bb88e920000008e92028a0073ce30d402237415288000001528803cc40011400927cb2abc61a8049f90176f400000176f40000024218c34f8a88181af58000001af58000006989186a0162aa01fbd00000010fc000000008b000c355014200186a501f90030d4503650061a85041b00c3505)⟩
def crest425RLLLLRLRRList : ℕ → Entry := fun _ => crest425RLLLLRLRRPage0
def crest425RLLLLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLRLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4bce,0x543a)] :=
  cover _ crest425RLLLLRLRRList crest425RLLLLRLRRTree _ (by decide +kernel)
theorem crest425RLLLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] := by
  refine Covers.join 3 0x4bce ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x4bce)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] 3 0x4bce = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4bce,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLRR
theorem crest425RLLLLRL : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3520,0x37c3),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRLR
def crest425RLLLLRRPage0 : Entry := .page
  ⟨⟨1,0,0x9308,0x3578,0x15a3,0x56d0,4,0x38b5,0x6f71⟩,Move.read,
  (Bits.readTree 7 0x566443668c56644000002192049bc025b0177fd09b05177f9000000008a0124f85aa2057c205f4f0b070000000b06f80ea405606226ca19ac430d020000030d020ad6a001140124f8bbf60c3500762d8c350000000c350052ca04597186a0103fb12de90000012de907fa609aa630d40203c01faec000001faec0b8601430861a804077c3509800000350980f05c0022c01005940508010c8d6a500c350080f585995800000599581118858d4186a010246098a200000098a200d500008b0039fb5b0ca30d40218601024000000102400000000116006ddca03f2007a12a083c00927cb75bc61a8045cb01d098000001d098000002ab98c350096fc0330d800000330d800000004580155cae30c186a01381904c4e0000004c4e000000008b00249f5d28830d4028d62054100000005410000001a6ac61a8053f8c052e800000052e80000035320c3500aa7d005e8800000057c8000006ca7186a015a99005d7000000031d000000008b00030d5014200061a501f9000c35502b000186a504d50030d4509d50061a850b4000c3505)⟩
def crest425RLLLLRRList : ℕ → Entry := fun _ => crest425RLLLLRRPage0
def crest425RLLLLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLLRR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x4362,0x543a)] :=
  cover _ crest425RLLLLRRList crest425RLLLLRRTree _ (by decide +kernel)
theorem crest425RLLLLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] := by
  refine Covers.join 2 0x37c3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] 2 0x37c3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x37c3),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] 2 0x37c3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x37c3,0x3a66),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLRR
theorem crest425RLLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLLR
def crest425RLLLRPage0 : Entry := .page
  ⟨⟨1,0,0x9f72,0x1aba,77,0x85f7,8,0x2580,0x8946⟩,Move.read,
  (Bits.readTree 5 0x5551461a80555140000038400000006e002dd54000002dd5400000001120249f0b3b0062740c68916e780000016e7800bb508280187281cede30d400000030d400cbc8001160124f8b629461a803f8705449800000544981f3c0398d8c350084bd84b4f8000004b4f807048004580249f2cab90c3500954f028f000000028f00000006f22186a015aa00350400000035040000009764186a016702015870000000bd4000000008c000c355014300186a501fb0030d4503690061a8504d500c3505)⟩
def crest425RLLLRList : ℕ → Entry := fun _ => crest425RLLLRPage0
def crest425RLLLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x543a,0x6513)] :=
  cover _ crest425RLLLRList crest425RLLLRTree _ (by decide +kernel)
theorem crest425RLLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x6513)] := by
  refine Covers.join 3 0x543a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLLR
def crest425RLLRLLPage0 : Entry := .page
  ⟨⟨1,0,0x8d90,0x2ff2,0x1744,0x6a82,0,0x2c86,0x804a⟩,Move.read,
  (Bits.readTree 6 0x290d20a1d8290d20000011a182c07c000002c07c00000000c80249f0bbad0cc92098571685f000001685f011360991848f503811c60f300000060f30152b8002280249f1687e8c3500703a8bdc5000000bdc504124051fd186a00ff35121ee00000121ee05e160008b0055735c1a830d401fe041bb74000001bb7406d601a25861a80404442a5dc000002a5dc055bc0022c010c8d76390c350086880402f800000402f8000000045801e84a80fc80249f2f8b7186a0123b6064ed00000064ed000000fa9c3077a27b7e090660000009066000000011600493ebf288613f4524a40a040000000a040000003e968c1b68a907809b100000009b10000007f02186a015aa900cc100000006b4000000008b00061a50142000c35501f900186a503670030d4506fa0061a85086500c3505)⟩
def crest425RLLRLLPage1 : Entry := .void
def crest425RLLRLLPage2 : Entry := .page
  ⟨⟨1,0x7d00,0x24a8,0xb5c0,0x1623f,0x6f27,0,0x3bdc,0xa516⟩,Move.read,
  (Bits.readTree 7 0x5c59800000c2e1800000c2e18000004395c10818609cc00000609cc1b580001e40493e17de029ae60821a2fb54000002fb540b01a19b30b2fb837858c22f800008c22f83363043a2163d11056a186a000000186a00b80e0008b007a125014100927c59f8a30c041b5e630d400000030d401c5fe1ac9c61a80467b845fcc0000045fcc2a5d83a7b0c35008e5e06cfc0000006cfc038ca80045802191ac0558c35008d26855e700000055e7028520450a8c3500938983f610000003f610034580046001b77280a2001e84a815900249f2cb268c3500930982bf50000002bf50000004c1d8c35009e2b0133a800000133a8000004c708c3500a5b00093e800000093e8000006535186a015e4500ad10000000ad100000093ec186a015f74002e60000000206000000008c00030d5014300061a501fb000c35502b300186a5036b0030d4507000061a85092200c3505)⟩
def crest425RLLRLLPage3 : Entry := .void
def crest425RLLRLLPage4 : Entry := .void
def crest425RLLRLLList : ℕ → Entry :=
  Bits.lookupD (crest425RLLRLLPage4)
    [crest425RLLRLLPage0,
     crest425RLLRLLPage1,
     crest425RLLRLLPage2,
     crest425RLLRLLPage3]
def crest425RLLRLLTree : Tree 4 :=
  (Bits.readTree 3 0x1030800018012f39200001004bce4003204229820096003d093)
theorem crest425RLLRLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x543a)] :=
  cover _ crest425RLLRLLList crest425RLLRLLTree _ (by decide +kernel)
def crest425RLLRLRPage0 : Entry := .page
  ⟨⟨1,0,0x7658,0x5462,0x4724,0x66d9,0,0x322c,0x81e2⟩,Move.read,
  (Bits.readTree 6 0x18b9800000adeb000000adeb0000004ad38160c0b9ee000000b9ee000000003c00927c2f3043c748248dc5e55c000005e55c0de943cf023f681b71c30946000003094608c9e1dbd0b50e85d8c0c315000000c31502baa80045003d092809f80493e2cdf9186a00d050174e100000174e1079fb0951230d40200002433000000243300bc3a0011600aae6b61b461a803fe0837f680000037f680e0182fa50c3500810905490000000549000a5800045802191ae6cc186a0106aa083950000008395000000008b003d09501f900493e5e79630d4023ba00ce10000000ce10000001edb86000c4e7f412af00000012af0000000022c00927d7d7b0c1520a1510144b800000144b8000007d06186a015976017f10000000cff000000008b000c355014200186a502b00030d4506430061a85086300c3505)⟩
def crest425RLLRLRPage1 : Entry := .void
def crest425RLLRLRPage2 : Entry := .page
  ⟨⟨1,0x4650,371,0xf2fc,0x17416,0x7cba,0,0x4b56,0xa0f4⟩,Move.read,
  (Bits.readTree 5 0xa56a00000186a000000186a00000008d5d007a60c350000000c35001ef08003c80927c2f8bc4cde82904061a800000061a8035a6c389214f6d0c4531869e000001869e11c460008a00927c59dc22f1301580030d400000030d402027819af461a8039738488f000000488f02eb543dea0c3500775a84c6d8000004c6d8062280045801e84a80a100249f2c3b78c34f072198354b800000354b8000006fea1869d12c2602c960000002c960000008c0c186a017d4000de000000009bf000000008c000c355014300186a501fb0030d4504200061a85058b00c3505)⟩
def crest425RLLRLRPage3 : Entry := .void
def crest425RLLRLRPage4 : Entry := .void
def crest425RLLRLRList : ℕ → Entry :=
  Bits.lookupD (crest425RLLRLRPage4)
    [crest425RLLRLRPage0,
     crest425RLLRLRPage1,
     crest425RLLRLRPage2,
     crest425RLLRLRPage3]
def crest425RLLRLRTree : Tree 4 :=
  (Bits.readTree 3 0x1030800018012f39200001004bce4003204229820096003d093)
theorem crest425RLLRLR : Covers ⟨5,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x543a)] :=
  cover _ crest425RLLRLRList crest425RLLRLRTree _ (by decide +kernel)
theorem crest425RLLRL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x543a)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x543a)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x543a)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLRLR
def crest425RLLRRPage0 : Entry := .void
def crest425RLLRRList : ℕ → Entry := fun _ => crest425RLLRRPage0
def crest425RLLRRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLLRR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x543a,0x6513)] :=
  cover _ crest425RLLRRList crest425RLLRRTree _ (by decide +kernel)
theorem crest425RLLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x6513)] := by
  refine Covers.join 3 0x543a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x543a)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x6513)] 3 0x543a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x543a,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLRR
theorem crest425RLL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x4362,0x6513)] := by
  refine Covers.join 2 0x3a66 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x4362,0x6513)] 2 0x3a66 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3a66),(0x4362,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x4362,0x6513)] 2 0x3a66 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3a66,0x3fac),(0x4362,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLLR
def crest425RLRPage0 : Entry := .void
def crest425RLRList : ℕ → Entry := fun _ => crest425RLRPage0
def crest425RLRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RLR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x6513,0x86c4)] :=
  cover _ crest425RLRList crest425RLRTree _ (by decide +kernel)
theorem crest425RL : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x4362,0x86c4)] := by
  refine Covers.join 3 0x6513 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x4362,0x86c4)] 3 0x6513 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x4362,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x4362,0x86c4)] 3 0x6513 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x6513,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RLR
def crest425RRPage0 : Entry := .void
def crest425RRList : ℕ → Entry := fun _ => crest425RRPage0
def crest425RRTree : Tree 4 :=
  (.leaf 0)
theorem crest425RR : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0x4362,0x86c4)] :=
  cover _ crest425RRList crest425RRTree _ (by decide +kernel)
theorem crest425R : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0x4362,0x86c4)] := by
  refine Covers.join 2 0x3fac ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0x4362,0x86c4)] 2 0x3fac = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x3fac),(0x4362,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0x4362,0x86c4)] 2 0x3fac = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3fac,0x4a38),(0x4362,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest425RR
theorem crest425 : Covers ⟨5,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0,0x86c4)] := by
  refine Covers.join 3 0x4362 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0,0x86c4)] 3 0x4362 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0,0x4362)] by
      funext i; fin_cases i <;> rfl]
    exact crest425L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0,0x86c4)] 3 0x4362 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x3520,0x4a38),(0x4362,0x86c4)] by
      funext i; fin_cases i <;> rfl]
    exact crest425R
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

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1_H1_R1.H4 := by
  intro b δ z k T Q H m E J P F hb4 hb5 hb_eq hka1 hka2 hz_lo ld ud lz hk1 hk2 nt ut bm mb eq nh pal cap fail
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
    rcases le_total z 0.136 with hz1 | hz1
    · apply Bounty.Packet617.Swell.Heron.crest325 ![δ, k / z, z, T]
      intro i
      fin_cases i <;> norm_num <;> constructor <;> linarith only [ld, ud, nt, ut5, hz_lo, hz1, la5, ua5]
    · apply Bounty.Packet617.Swell.Heron.crest425 ![δ, k / z, z, T]
      intro i
      fin_cases i <;> norm_num <;> constructor <;> linarith only [ld, ud, nt, ut5, hz1, v.bound, la5, ua5]
  have sp : Bounty.Packet617.Swell.Heron.Sufficient δ (k / z) z T Q H m := by
    refine Bounty.Packet617.Swell.Heron.sufficient rd ?_ ?_ nh roof ?_ v.pd.le nt (by linarith only [bm5]) mb
    · change H + z * (((5 : ℕ) : ℝ) + δ * (7 * z + 2.79 * T)) ≤ Q
      linarith only [eq, mul_le_mul_of_nonneg_right h5 pz.le]
    · exact (mul_le_mul_of_nonneg_right bm pz.le).trans v.mz
    norm_num [Bounty.Packet617.Swell.Heron.top]
    linarith only [cap]
  exact swell_suff_to_cert v hk1 hk2 hE0 hET hJ0 hP0 hF hc0 hbud sp
