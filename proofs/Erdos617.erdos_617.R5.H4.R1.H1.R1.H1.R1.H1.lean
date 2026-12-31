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
def boxFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)-f+u-E)-k-(2*(c+k-(1-δ))+T)*t)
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
namespace Iris
variable {N : SimpleGraph V} {n : ℕ}
def bare (w l : V → ℝ) (i : V) := w i * max 0 (2-l i)
end Iris
end
end Packet617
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
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Gale
open Strong Infer
variable {c b z n A Q T u γ ν β k e P J E H R t₀ K B N L : ℝ}
open Strong.Sample
variable {Λ : ℝ}
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
def capCost (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(a.Q*c+A*n)+
      (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E))) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(a.O*c+B₀*n)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-0.24999*k-P-B))-a.V*F
def tariff (t₀ Λ ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*(sqFee δ c k T E f u x s+2*t₀*x*(z+δ-Λ+h-Λ*u)) + a.B*boxFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f
def Suffices (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) + A ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) + B₀ ∧
      k*(r-tariff t₀ Λ ν β z a δ γ c k T E u h f x y s t) + capCost t₀ Λ K A B₀ n a δ z γ c k T E P B J F H ≤
        R + (k-z)+P+B
open Bay (den hit al total share overall amount charge pick pick_fits extraPay Stage between Mix balance menu)
variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b m M Y v i L R H₀ : ℝ}
def quote (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*γ*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)
def test (t₀ Λ δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)
def mark (t₀ Λ δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  (a+m)*γ-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)-2*s*t₀*Λ
def slope (t₀ Λ δ z T γ s b m Y x y : ℝ) :=
  (m+Y)*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)-2*t₀*s*x*Λ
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
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z)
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
  apply Gale.net common p₀.ni p₀.nj d.price
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le v g.clip
    (between d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four
lemma settle (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M) (nv : 0 ≤ v)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u) :
    let q := pick (w*z) v (c-z+e-f-h)
    let m₀ := menu z k e γ s b m M Y w v
    k*(r-tariff t₀ Λ ν 0 z m₀ δ γ c k T E u h f x y q q)+
      capCost t₀ Λ K ((w*z)^2) ((w*z)^2) n m₀ δ z γ c k T E P (γ*E+ν*J) J F H ≤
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
  simp only [capCost,m₀,menu,tariff,sqFee,boxFee,amount,overall,zero_mul,add_zero,sub_zero,
    show z+δ=c+k-(1-δ) by linarith only [g.edge]]
  unfold overall at w₁
  unfold Bay.charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,w₁,v₀]
theorem deliver (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tab : Table t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v) :
    Suffices t₀ Λ K ((w*z)^2) ((w*z)^2) n (menu z k e γ s b m M Y w v)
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
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm g.pg.le,a,tab.nY,le_rfl⟩,
    sq_nonneg _,sq_nonneg _,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,d⟩ := tab.get f r₀.zero (r₀.full.trans g.uc)
  have p₁ := pick_fits (d:=w*z) (v:=v) n
    (show c-z+e-f-h ≤ 1-k+e by linarith only [g.edge,r₀.zero,r₀.extra])
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM tab.nv d.nx d.ny (proceed g r₀ tab.nY d)⟩
open Bay.Haven (lerp lerp_nonneg reach rate fee)
open Bay.Slate (loss)
variable {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ Δ : ℝ}
lemma one (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ primary t₀ Λ (Δ-R₀) δ z k e T γ₀ R₀ 0 L₀ s b m M Y w v j p o t x y i f E)
    (r : 0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f E) :
    0 ≤ primary t₀ Λ (Δ-(lerp u R₀ R₁)) δ z k e T (lerp u γ₀ γ₁) (lerp u R₀ R₁) (u*H₁)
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
   Pass t₀ Λ (Δ-R₀) δ z k e T γ₀ ν R₀ 0 L₀ s b m M Y w v j p o t x y i f ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f 0 ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f T ∧
   0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f
theorem Pair.sound (nt : 0 ≤ u) (ut : u ≤ 1)
    (g : Pair t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f) :
    Pass t₀ Λ (Δ-lerp u R₀ R₁) δ z k e T (lerp u γ₀ γ₁) ν (lerp u R₀ R₁) (u*H₁)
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
      R (u*H₁) (loss δ z R) s b m M Y w v := by
  obtain ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,job⟩ := g
  refine ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,pass⟩ := job f nf uf
  have f₁ : fee δ T R = lerp u (fee δ T R₀) (fee δ T R₁) := by rw [eq]; unfold Bay.Haven.fee lerp; ring
  have l₁ : loss δ z R = lerp u (loss δ z R₀) (loss δ z R₁) := by rw [eq]; unfold loss lerp; ring
  rw [f₁,l₁,eq]
  exact ⟨j,p,o,t,x,y,i,pass.sound nt ut⟩
end Gale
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
lemma soar0_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar0 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 5
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 0x2e90edd000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 0x186a0
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 0x186a0
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 0x2540be400
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 0x56bc75e2d63100000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 50
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p83 := p82.mul p17
  have p84 := p15.scale 0x2540be400
  have p85 := p84.lift 1
  have p86 := p85.sub p83 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.scale 0x2540be400
  have p89 := p88.lift 0
  have p90 := p89.lift 0
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 3
  have p95 := p80.sub p94 (by decide +kernel)
  have p96 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p97 := p62.mul p96
  have p98 := p54.scale 2
  have p99 := p98.add p97 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p101 := p100.mul p3
  have p102 := p101.mul p15
  have p103 := p1.mul p102
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p105 := p104.mul p3
  have p106 := p103.mul p105
  have p107 := p105.mul p105
  have p108 := p0.scale 0x2540be400
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.sub p17 (by decide +kernel)
  have p112 := p27.mul p15
  have p113 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p114 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p115 := p114.mul p15
  have p116 := p113.scale 0x13880
  have p117 := p116.lift 2
  have p118 := p117.add p115 (by decide +kernel)
  have p119 := p112.mul p118
  have p120 := p111.scale 0x1e8480
  have p121 := p120.lift 0
  have p122 := p121.lift 2
  have p123 := p119.lift 1
  have p124 := p122.add p123 (by decide +kernel)
  have p125 := p107.mul p124
  have p126 := p106.scale 0x2e90edd000
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.add p125 (by decide +kernel)
  have p131 := p130.mul p59
  have p132 := p101.mul p101
  have p133 := p132.mul p15
  have p134 := p133.mul p46
  have p135 := p131.lift 3
  have p136 := p134.scale 0x186a0
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p135.add p138 (by decide +kernel)
  have p140 := p99.mul p139
  have p141 := p95.scale 0x5d21dba000
  have p142 := p140.lift 0
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p145 := p144.mul p3
  have p146 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p147 := p146.scale 0x1388
  have p148 := p147.lift 3
  have p149 := p148.add p34 (by decide +kernel)
  have p150 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p151 := p150.mul p46
  have p152 := p149.scale 0x1d1a94a2000
  have p153 := p152.lift 0
  have p154 := p153.lift 2
  have p155 := p154.lift 2
  have p156 := p155.add p151 (by decide +kernel)
  have p157 := p27.mul p156
  have p158 := p145.mul p157
  have p159 := p158.mul p34
  have p160 := p143.lift 3
  have p161 := p159.scale 0x77359400
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p160.sub p164 (by decide +kernel)
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p167 := p166.mul p3
  have p168 := p54.mul p167
  have p169 := p15.lift 0
  have p170 := p27.lift 2
  have p171 := p169.add p170 (by decide +kernel)
  have p172 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p173 := p30.scale 100
  have p174 := p173.add p172 (by decide +kernel)
  have p175 := p174.scale 1000
  have p176 := p175.lift 3
  have p177 := p176.add p34 (by decide +kernel)
  have p178 := p27.mul p177
  have p179 := p171.scale 0x186a0
  have p180 := p179.lift 3
  have p181 := p178.lift 2
  have p182 := p180.sub p181 (by decide +kernel)
  have p183 := p1.mul p182
  have p184 := p183.mul p59
  have p185 := p178.mul p177
  have p186 := p27.mul p174
  have p187 := p186.scale 0x5f5e100
  have p188 := p187.lift 3
  have p189 := p188.lift 3
  have p190 := p185.sub p189 (by decide +kernel)
  have p191 := p190.scale 20
  have p192 := p191.lift 2
  have p193 := p192.lift 2
  have p194 := p46.lift 3
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := p167.mul p195
  have p197 := p184.scale 20
  have p198 := p197.lift 3
  have p199 := p196.lift 1
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p168.mul p200
  have p202 := p201.scale 0x4a817c800
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 2
  have p206 := p165.add p205 (by decide +kernel)
  have p207 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p208 := p207.mul p3
  have p209 := p54.mul p208
  have p210 := p52.mul p59
  have p211 := p210.lift 4
  have p212 := p11.scale 0x2540be400
  have p213 := p212.lift 0
  have p214 := p213.lift 1
  have p215 := p214.lift 2
  have p216 := p211.sub p215 (by decide +kernel)
  have p217 := p1.mul p216
  have p218 := p27.mul p17
  have p219 := p52.scale 0x2540be400
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.add p218 (by decide +kernel)
  have p223 := p222.mul p208
  have p224 := p217.scale 0x186a0
  have p225 := p223.lift 4
  have p226 := p224.sub p225 (by decide +kernel)
  have p227 := p209.mul p226
  have p228 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p229 := p228.mul p3
  have p230 := p62.mul p229
  have p231 := p17.mul p96
  have p232 := p52.scale 0x30d40
  have p233 := p232.lift 1
  have p234 := p233.lift 2
  have p235 := p231.lift 0
  have p236 := p234.sub p235 (by decide +kernel)
  have p237 := p236.lift 4
  have p238 := p11.scale 0x30d40
  have p239 := p238.lift 0
  have p240 := p239.lift 1
  have p241 := p240.lift 2
  have p242 := p237.sub p241 (by decide +kernel)
  have p243 := p230.mul p242
  have p244 := p243.scale 0x12a05f200
  have p245 := p227.add p244 (by decide +kernel)
  have p246 := p1.mul p54
  have p247 := p246.mul p208
  have p248 := p247.add p230 (by decide +kernel)
  have p249 := p124.lift 4
  have p250 := p11.scale 0x2e90edd000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p253.lift 2
  have p255 := p249.sub p254 (by decide +kernel)
  have p256 := p105.mul p255
  have p257 := p102.scale 0x2e90edd000
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 2
  have p261 := p260.lift 4
  have p262 := p261.add p256 (by decide +kernel)
  have p263 := p248.mul p262
  have p264 := p245.scale 20
  have p265 := p264.lift 2
  have p266 := p265.add p263 (by decide +kernel)
  have p267 := p17.mul p266
  have p268 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p269 := p268.mul p3
  have p270 := p269.mul p11
  have p271 := p111.sub p49 (by decide +kernel)
  have p272 := p1.mul p119
  have p273 := p271.scale 0x1e8480
  have p274 := p273.lift 0
  have p275 := p274.lift 2
  have p276 := p272.lift 1
  have p277 := p275.add p276 (by decide +kernel)
  have p278 := p277.lift 4
  have p279 := p278.sub p254 (by decide +kernel)
  have p280 := p270.mul p279
  have p281 := p267.lift 4
  have p282 := p280.scale 0x38d7ea4c68000
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p281.add p284 (by decide +kernel)
  have p286 := p1.mul p17
  have p287 := p286.mul p167
  have p288 := p287.mul p54
  have p289 := p288.mul p208
  have p290 := p289.mul p182
  have p291 := p285.lift 3
  have p292 := p290.scale 0x1e8480
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 4
  have p297 := p291.add p296 (by decide +kernel)
  have p298 := p206.lift 4
  have p299 := p298.lift 4
  have p300 := p297.scale 2
  have p301 := p300.lift 0
  have p302 := p301.lift 3
  have p303 := p299.add p302 (by decide +kernel)
  have p304 := p25.mul p303
  have p305 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p306 := p305.mul p3
  have p307 := p6.sub p306 (by decide +kernel)
  have p308 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p309 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p310 := p309.mul p3
  have p311 := p82.mul p310
  have p312 := p308.scale 0x186a0
  have p313 := p312.add p311 (by decide +kernel)
  have p314 := p307.mul p313
  have p315 := p314.mul p25
  have p316 := p306.mul p21
  have p317 := p316.scale 0x2540be400
  have p318 := p315.add p317 (by decide +kernel)
  have p319 := p17.mul p318
  have p320 := p319.scale 0x8e1bc9bf040000
  have p321 := p320.lift 0
  have p322 := p321.lift 0
  have p323 := p322.lift 1
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 3
  have p327 := p326.lift 3
  have p328 := p327.lift 4
  have p329 := p328.lift 4
  have p330 := p304.sub p329 (by decide +kernel)
  refine p330.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def soar1On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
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
  let a145 := (FastWord.const gM).times a3
  let a157 := a27.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46))
  let a165 := (((a95.times (FastWord.const 0x5d21dba000)).minus ((((a54.times (FastWord.const 2)).plus (a62.times a96)).times ((((((((((a1.times a102).times a105).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a105.times a105).times a124)).times a59).bump b 60).plus ((((((a101.times a101).times a15).times a46).times (FastWord.const 0x186a0)).bump b 15).bump b 15))).bump b 1)).bump b 60).minus ((((((a145.times a157).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 15).bump b 3)
  let a167 := (FastWord.const gU).times a3
  let a174 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a177 := ((a174.times (FastWord.const 1000)).bump b 60).plus a34
  let a178 := a27.times a177
  let a182 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a178.bump b 3)
  let a208 := (FastWord.const rX).times a3
  let a229 := (FastWord.const rY).times a3
  let a230 := a62.times a229
  let a245 := ((a54.times a208).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a52.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a208).bump b 240))).plus ((a230.times ((((((a52.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a96).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a246 := a1.times a54
  let a254 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a285 := ((a17.times (((a245.times (FastWord.const 20)).bump b 3).plus (((a246.times a208).plus a230).times ((((((a102.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a105.times ((a124.bump b 240).minus a254)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a111.minus a49).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a119).bump b 15)).bump b 240).minus a254)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a286 := a1.times a17
  let a303 := (((a165.plus ((((((a54.times a167).times (((((a1.times a182).times a59).times (FastWord.const 20)).bump b 60).minus ((a167.times ((((((a178.times a177).minus ((((a27.times a174).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).times (FastWord.const 20)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 0x4a817c800)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a285.bump b 60).plus (((((((((a286.times a167).times a54).times a208).times a182).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a344 := ((((a10.plus a145).times a157).bump b 15).minus (((((a54.times a27).times (((((a1.times a59).bump b 60).plus (((a34.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus ((a286.times a208).bump b 60))).times (FastWord.const 200)).bump b 1).bump b 3)).minus ((((a62.times ((((((a59.bump b 1).minus (((a52.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a96).times (FastWord.const 0xc350)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus (((a17.times a229).bump b 1).bump b 60))).times (FastWord.const 0x1312d00)).bump b 1).bump b 3)
  let a362 := (FastWord.const rP).times a3
  let a389 := ((((((((a17.times ((((a6.minus a362).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a82.times ((FastWord.const rO).times a3)))).times a25).plus ((a362.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 200)).bump b 1).bump b 1).bump b 3).bump b 60).bump b 60).plus ((((((a362.times a10).times a17).times a157).times a34).bump b 15).bump b 240)).times (FastWord.const 0xb5e620f48000)
  FastWord.pass b 960 ((a25.times (a303.plus (((((((a344.minus (((((((a246.times a167).times a178).times (FastWord.const 0x1312d00)).bump b 1).bump b 15).bump b 3).bump b 3)).times a34).times (FastWord.const 0x77359400)).bump b 15).bump b 3).bump b 240).bump b 240))).minus ((((a389.bump b 15).bump b 3).bump b 240).bump b 240))
def soar1 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar1On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
lemma soar1_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar1 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 5
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 0x2e90edd000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 0x186a0
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 0x186a0
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 0x2540be400
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 0x56bc75e2d63100000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 50
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p83 := p82.mul p17
  have p84 := p15.scale 0x2540be400
  have p85 := p84.lift 1
  have p86 := p85.sub p83 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.scale 0x2540be400
  have p89 := p88.lift 0
  have p90 := p89.lift 0
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 3
  have p95 := p80.sub p94 (by decide +kernel)
  have p96 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p97 := p62.mul p96
  have p98 := p54.scale 2
  have p99 := p98.add p97 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p101 := p100.mul p3
  have p102 := p101.mul p15
  have p103 := p1.mul p102
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p105 := p104.mul p3
  have p106 := p103.mul p105
  have p107 := p105.mul p105
  have p108 := p0.scale 0x2540be400
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.sub p17 (by decide +kernel)
  have p112 := p27.mul p15
  have p113 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p114 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p115 := p114.mul p15
  have p116 := p113.scale 0x13880
  have p117 := p116.lift 2
  have p118 := p117.add p115 (by decide +kernel)
  have p119 := p112.mul p118
  have p120 := p111.scale 0x1e8480
  have p121 := p120.lift 0
  have p122 := p121.lift 2
  have p123 := p119.lift 1
  have p124 := p122.add p123 (by decide +kernel)
  have p125 := p107.mul p124
  have p126 := p106.scale 0x2e90edd000
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.add p125 (by decide +kernel)
  have p131 := p130.mul p59
  have p132 := p101.mul p101
  have p133 := p132.mul p15
  have p134 := p133.mul p46
  have p135 := p131.lift 3
  have p136 := p134.scale 0x186a0
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p135.add p138 (by decide +kernel)
  have p140 := p99.mul p139
  have p141 := p95.scale 0x5d21dba000
  have p142 := p140.lift 0
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p145 := p144.mul p3
  have p146 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p147 := p146.scale 0x1388
  have p148 := p147.lift 3
  have p149 := p148.add p34 (by decide +kernel)
  have p150 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p151 := p150.mul p46
  have p152 := p149.scale 0x1d1a94a2000
  have p153 := p152.lift 0
  have p154 := p153.lift 2
  have p155 := p154.lift 2
  have p156 := p155.add p151 (by decide +kernel)
  have p157 := p27.mul p156
  have p158 := p145.mul p157
  have p159 := p158.mul p34
  have p160 := p143.lift 3
  have p161 := p159.scale 0x77359400
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p160.sub p164 (by decide +kernel)
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p167 := p166.mul p3
  have p168 := p54.mul p167
  have p169 := p15.lift 0
  have p170 := p27.lift 2
  have p171 := p169.add p170 (by decide +kernel)
  have p172 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p173 := p30.scale 100
  have p174 := p173.add p172 (by decide +kernel)
  have p175 := p174.scale 1000
  have p176 := p175.lift 3
  have p177 := p176.add p34 (by decide +kernel)
  have p178 := p27.mul p177
  have p179 := p171.scale 0x186a0
  have p180 := p179.lift 3
  have p181 := p178.lift 2
  have p182 := p180.sub p181 (by decide +kernel)
  have p183 := p1.mul p182
  have p184 := p183.mul p59
  have p185 := p178.mul p177
  have p186 := p27.mul p174
  have p187 := p186.scale 0x5f5e100
  have p188 := p187.lift 3
  have p189 := p188.lift 3
  have p190 := p185.sub p189 (by decide +kernel)
  have p191 := p190.scale 20
  have p192 := p191.lift 2
  have p193 := p192.lift 2
  have p194 := p46.lift 3
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := p167.mul p195
  have p197 := p184.scale 20
  have p198 := p197.lift 3
  have p199 := p196.lift 1
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p168.mul p200
  have p202 := p201.scale 0x4a817c800
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 2
  have p206 := p165.add p205 (by decide +kernel)
  have p207 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p208 := p207.mul p3
  have p209 := p54.mul p208
  have p210 := p52.mul p59
  have p211 := p210.lift 4
  have p212 := p11.scale 0x2540be400
  have p213 := p212.lift 0
  have p214 := p213.lift 1
  have p215 := p214.lift 2
  have p216 := p211.sub p215 (by decide +kernel)
  have p217 := p1.mul p216
  have p218 := p27.mul p17
  have p219 := p52.scale 0x2540be400
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.add p218 (by decide +kernel)
  have p223 := p222.mul p208
  have p224 := p217.scale 0x186a0
  have p225 := p223.lift 4
  have p226 := p224.sub p225 (by decide +kernel)
  have p227 := p209.mul p226
  have p228 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p229 := p228.mul p3
  have p230 := p62.mul p229
  have p231 := p17.mul p96
  have p232 := p52.scale 0x30d40
  have p233 := p232.lift 1
  have p234 := p233.lift 2
  have p235 := p231.lift 0
  have p236 := p234.sub p235 (by decide +kernel)
  have p237 := p236.lift 4
  have p238 := p11.scale 0x30d40
  have p239 := p238.lift 0
  have p240 := p239.lift 1
  have p241 := p240.lift 2
  have p242 := p237.sub p241 (by decide +kernel)
  have p243 := p230.mul p242
  have p244 := p243.scale 0x12a05f200
  have p245 := p227.add p244 (by decide +kernel)
  have p246 := p1.mul p54
  have p247 := p246.mul p208
  have p248 := p247.add p230 (by decide +kernel)
  have p249 := p124.lift 4
  have p250 := p11.scale 0x2e90edd000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p253.lift 2
  have p255 := p249.sub p254 (by decide +kernel)
  have p256 := p105.mul p255
  have p257 := p102.scale 0x2e90edd000
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 2
  have p261 := p260.lift 4
  have p262 := p261.add p256 (by decide +kernel)
  have p263 := p248.mul p262
  have p264 := p245.scale 20
  have p265 := p264.lift 2
  have p266 := p265.add p263 (by decide +kernel)
  have p267 := p17.mul p266
  have p268 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p269 := p268.mul p3
  have p270 := p269.mul p11
  have p271 := p111.sub p49 (by decide +kernel)
  have p272 := p1.mul p119
  have p273 := p271.scale 0x1e8480
  have p274 := p273.lift 0
  have p275 := p274.lift 2
  have p276 := p272.lift 1
  have p277 := p275.add p276 (by decide +kernel)
  have p278 := p277.lift 4
  have p279 := p278.sub p254 (by decide +kernel)
  have p280 := p270.mul p279
  have p281 := p267.lift 4
  have p282 := p280.scale 0x38d7ea4c68000
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p281.add p284 (by decide +kernel)
  have p286 := p1.mul p17
  have p287 := p286.mul p167
  have p288 := p287.mul p54
  have p289 := p288.mul p208
  have p290 := p289.mul p182
  have p291 := p285.lift 3
  have p292 := p290.scale 0x1e8480
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 4
  have p297 := p291.add p296 (by decide +kernel)
  have p298 := p206.lift 4
  have p299 := p298.lift 4
  have p300 := p297.scale 2
  have p301 := p300.lift 0
  have p302 := p301.lift 3
  have p303 := p299.add p302 (by decide +kernel)
  have p304 := p10.add p145 (by decide +kernel)
  have p305 := p304.mul p157
  have p306 := p54.mul p27
  have p307 := p1.mul p59
  have p308 := p307.lift 3
  have p309 := p34.scale 0x186a0
  have p310 := p309.lift 1
  have p311 := p310.lift 2
  have p312 := p308.add p311 (by decide +kernel)
  have p313 := p286.mul p208
  have p314 := p312.scale 0x186a0
  have p315 := p313.lift 3
  have p316 := p314.add p315 (by decide +kernel)
  have p317 := p306.mul p316
  have p318 := p305.lift 1
  have p319 := p317.scale 200
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.sub p321 (by decide +kernel)
  have p323 := p59.lift 0
  have p324 := p52.scale 0x186a0
  have p325 := p324.lift 1
  have p326 := p325.lift 2
  have p327 := p323.sub p326 (by decide +kernel)
  have p328 := p34.mul p96
  have p329 := p327.lift 3
  have p330 := p328.scale 0xc350
  have p331 := p330.lift 0
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p329.add p333 (by decide +kernel)
  have p335 := p17.mul p229
  have p336 := p334.scale 0x186a0
  have p337 := p335.lift 0
  have p338 := p337.lift 3
  have p339 := p336.add p338 (by decide +kernel)
  have p340 := p62.mul p339
  have p341 := p340.scale 0x1312d00
  have p342 := p341.lift 0
  have p343 := p342.lift 2
  have p344 := p322.sub p343 (by decide +kernel)
  have p345 := p246.mul p167
  have p346 := p345.mul p178
  have p347 := p346.scale 0x1312d00
  have p348 := p347.lift 0
  have p349 := p348.lift 1
  have p350 := p349.lift 2
  have p351 := p350.lift 2
  have p352 := p344.sub p351 (by decide +kernel)
  have p353 := p352.mul p34
  have p354 := p353.scale 0x77359400
  have p355 := p354.lift 1
  have p356 := p355.lift 2
  have p357 := p356.lift 4
  have p358 := p357.lift 4
  have p359 := p303.add p358 (by decide +kernel)
  have p360 := p25.mul p359
  have p361 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p362 := p361.mul p3
  have p363 := p6.sub p362 (by decide +kernel)
  have p364 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p365 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p366 := p365.mul p3
  have p367 := p82.mul p366
  have p368 := p364.scale 0x186a0
  have p369 := p368.add p367 (by decide +kernel)
  have p370 := p363.mul p369
  have p371 := p370.mul p25
  have p372 := p362.mul p21
  have p373 := p372.scale 0x2540be400
  have p374 := p371.add p373 (by decide +kernel)
  have p375 := p17.mul p374
  have p376 := p362.mul p10
  have p377 := p376.mul p17
  have p378 := p377.mul p157
  have p379 := p378.mul p34
  have p380 := p375.scale 200
  have p381 := p380.lift 0
  have p382 := p381.lift 0
  have p383 := p382.lift 2
  have p384 := p383.lift 3
  have p385 := p384.lift 3
  have p386 := p379.lift 1
  have p387 := p386.lift 4
  have p388 := p385.add p387 (by decide +kernel)
  have p389 := p388.scale 0xb5e620f48000
  have p390 := p389.lift 1
  have p391 := p390.lift 2
  have p392 := p391.lift 4
  have p393 := p392.lift 4
  have p394 := p360.sub p393 (by decide +kernel)
  refine p394.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def soar2On (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a31 := FastWord.aff b 60 A3.1 A3.2
  let a36 := FastWord.const capB
  let a58 := a29.times (((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a31).times (FastWord.const 0x1d1a94a2000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times (a15.times (((((a36.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a29.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a31).bump b 3)))))))
  let a61 := (FastWord.const gS).times a3
  let a63 := (FastWord.const rX).times a3
  let a85 := FastWord.const 1
  let a96 := (((((FastWord.const gM).times a3).plus a4).times a58).minus ((((((a61.times a63).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a31.bump b 3))).times (FastWord.const 0x1312d00)).bump b 1).bump b 3)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a31.times a85).bump b 1).bump b 3))).times (FastWord.const 0xe8d4a51000)).bump b 1).bump b 3)
  let a117 := (FastWord.const rP).times a3
  let a131 := ((a25.times (a96.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a61).times a63).times (a29.times (((((a36.times (FastWord.const 100)).plus (FastWord.const 9)).times (FastWord.const 1000)).bump b 60).plus a31))).times (FastWord.const 200)).bump b 1).bump b 3).bump b 3))).times (FastWord.const 0x30d40)).plus (((((a6.minus a117).times ((a85.times (FastWord.const 0x186a0)).plus (a85.times ((FastWord.const rO).times a3)))).times a25).plus ((a117.times a21).times (FastWord.const 0x30d40))).times a58)
  FastWord.pass b 960 a131
def soar2 (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  soar2On gY rJ rT gM capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
lemma soar2_ok (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) : Proves 5 0x186a0 (soar2 gY rJ rT gM capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p38 := p37.mul p15
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p40 := p39.mul p31
  have p41 := p38.scale 5
  have p42 := p41.lift 3
  have p43 := p40.lift 2
  have p44 := p42.add p43 (by decide +kernel)
  have p45 := p29.mul p44
  have p46 := p36.scale 0x2e90edd000
  have p47 := p46.lift 0
  have p48 := p47.lift 2
  have p49 := p48.lift 3
  have p50 := p49.add p45 (by decide +kernel)
  have p51 := p15.mul p50
  have p52 := p35.mul p51
  have p53 := p34.scale 0x1d1a94a2000
  have p54 := p53.lift 0
  have p55 := p54.lift 2
  have p56 := p55.lift 2
  have p57 := p56.add p52 (by decide +kernel)
  have p58 := p29.mul p57
  have p59 := p28.mul p58
  have p60 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p61 := p60.mul p3
  have p62 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p63 := p62.mul p3
  have p64 := p61.mul p63
  have p65 := p64.mul p29
  have p66 := p6.lift 2
  have p67 := p66.add p15 (by decide +kernel)
  have p68 := p1.mul p67
  have p69 := p68.lift 3
  have p70 := p31.lift 2
  have p71 := p69.add p70 (by decide +kernel)
  have p72 := p65.mul p71
  have p73 := p72.scale 0x1312d00
  have p74 := p73.lift 0
  have p75 := p74.lift 2
  have p76 := p59.sub p75 (by decide +kernel)
  have p77 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p78 := p77.mul p3
  have p79 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p80 := p79.mul p3
  have p81 := p78.mul p80
  have p82 := p15.lift 0
  have p83 := p29.lift 2
  have p84 := p82.add p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p86 := p31.mul p85
  have p87 := p84.scale 2
  have p88 := p87.lift 3
  have p89 := p86.lift 0
  have p90 := p89.lift 2
  have p91 := p88.add p90 (by decide +kernel)
  have p92 := p81.mul p91
  have p93 := p92.scale 0xe8d4a51000
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p76.sub p95 (by decide +kernel)
  have p97 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p98 := p97.mul p3
  have p99 := p1.mul p98
  have p100 := p99.mul p61
  have p101 := p100.mul p63
  have p102 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p103 := p36.scale 100
  have p104 := p103.add p102 (by decide +kernel)
  have p105 := p104.scale 1000
  have p106 := p105.lift 3
  have p107 := p106.add p31 (by decide +kernel)
  have p108 := p29.mul p107
  have p109 := p101.mul p108
  have p110 := p109.scale 200
  have p111 := p110.lift 0
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p96.sub p113 (by decide +kernel)
  have p115 := p25.mul p114
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p117 := p116.mul p3
  have p118 := p6.sub p117 (by decide +kernel)
  have p119 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p120 := p119.mul p3
  have p121 := p85.mul p120
  have p122 := p85.scale 0x186a0
  have p123 := p122.add p121 (by decide +kernel)
  have p124 := p118.mul p123
  have p125 := p124.mul p25
  have p126 := p117.mul p21
  have p127 := p126.scale 0x30d40
  have p128 := p125.add p127 (by decide +kernel)
  have p129 := p128.mul p58
  have p130 := p115.scale 0x30d40
  have p131 := p130.add p129 (by decide +kernel)
  refine p131.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def soar3On (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := (FastWord.const gS).times a3
  let a31 := (FastWord.const gB).times a3
  let a32 := FastWord.const 1
  let a37 := (FastWord.const gW).times a3
  let a49 := (FastWord.const rX).times a3
  let a71 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 0x77359400)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 0x3d090)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a93 := (((((((((((FastWord.const gH).times a3).times (FastWord.const 0x71afd498d0000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (a31.times a32)).times a37).times a37).times a15)).plus (((((a1.times ((FastWord.const gU).times a3)).times a29).times a49).times (FastWord.const 0x30d40)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a71.times a4).times (FastWord.const 2))).minus (((((((((a1.times a29).times a49).plus (a31.times ((FastWord.const rY).times a3))).times ((FastWord.const gV).times a3)).times (FastWord.const 0xf4240)).bump b 1).bump b 3).bump b 3).bump b 60)
  let a109 := (FastWord.const rP).times a3
  let a125 := ((a25.times (((a17.times a93).bump b 240).minus ((((((((((FastWord.const rI).times a3).times a11).times (FastWord.const 0x3635c9adc5dea00000)).bump b 1).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60))).times (FastWord.const 0x186a0)).plus (((((((a6.minus a109).times ((a32.times (FastWord.const 0x186a0)).plus (a32.times ((FastWord.const rO).times a3)))).times a25).plus ((a109.times a21).times (FastWord.const 0x30d40))).times a71).times a17).bump b 240)
  FastWord.pass b 960 a125
def soar3 (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar3On gY rJ rT gH gS gB gW gU rX rY gV rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
lemma soar3_ok (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (soar3 gY rJ rT gH gS gB gW gU rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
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
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p49 := p48.mul p3
  have p50 := p47.mul p49
  have p51 := p50.scale 0x30d40
  have p52 := p51.lift 2
  have p53 := p43.add p52 (by decide +kernel)
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p55 := hr 0
  have p56 := p54.mul p55
  have p57 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p58 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p59 := hr 3
  have p60 := p58.mul p59
  have p61 := p57.scale 0x3d090
  have p62 := p61.lift 3
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := p63.mul p15
  have p65 := p64.mul p15
  have p66 := p56.scale 0x77359400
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
  have p88 := p87.scale 0xf4240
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
  have p99 := p97.scale 0x3635c9adc5dea00000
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
  have p114 := p32.scale 0x186a0
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := p110.mul p115
  have p117 := p116.mul p25
  have p118 := p109.mul p21
  have p119 := p118.scale 0x30d40
  have p120 := p117.add p119 (by decide +kernel)
  have p121 := p120.mul p71
  have p122 := p121.mul p17
  have p123 := p107.scale 0x186a0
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
def soar4On (gY rJ rT gH gS gB gW gU rI rP : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a6 := (FastWord.const 1).times (FastWord.const 0x186a0)
  let a10 := (a6.plus (a1.times ((FastWord.const gY).times a3))).plus ((FastWord.const rJ).times a3)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a29 := (FastWord.const gS).times a3
  let a37 := (FastWord.const gW).times a3
  let a68 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 0x77359400)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 0x3d090)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a75 := ((((((((((FastWord.const gH).times a3).times (FastWord.const 0x71afd498d0000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (((FastWord.const gB).times a3).times (FastWord.const 1))).times a37).times a37).times a15)).plus ((((a1.times ((FastWord.const gU).times a3)).times a29).times (FastWord.const 0x4a817c800)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a68.times a10).times (FastWord.const 2))
  let a92 := ((((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus ((((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11))).times (a75.minus (((((((FastWord.const rI).times a3).times (FastWord.const 0x2386f26fc10000)).bump b 1).bump b 3).bump b 3).bump b 60))).minus (((((((FastWord.const rP).times a3).times a10).times a17).times a68).times (FastWord.const 0x30d40)).bump b 240)
  FastWord.pass b 960 a92
def soar4 (gY rJ rT gH gS gB gW gU rI rP : ℕ) (B : Block 5) : Bool :=
  soar4On gY rJ rT gH gS gB gW gU rI rP (B 0) (B 1) (B 2) (B 3) (B 4)
lemma soar4_ok (gY rJ rT gH gS gB gW gU rI rP : ℕ) : Proves 5 0x186a0 (soar4 gY rJ rT gH gS gB gW gU rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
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
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := p47.scale 0x4a817c800
  have p49 := p48.lift 2
  have p50 := p43.add p49 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p52 := hr 0
  have p53 := p51.mul p52
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p55 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p56 := hr 3
  have p57 := p55.mul p56
  have p58 := p54.scale 0x3d090
  have p59 := p58.lift 3
  have p60 := p59.sub p57 (by decide +kernel)
  have p61 := p60.mul p15
  have p62 := p61.mul p15
  have p63 := p53.scale 0x77359400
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
  have p78 := p77.scale 0x2386f26fc10000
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
  have p90 := p89.scale 0x30d40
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
def soar5On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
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
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 0x186a0)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))
  let a64 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a98 := FastWord.const 0x61a7
  let a111 := (((((((((FastWord.const 31).times a27).times a15).times a61).times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a98.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 60).bump b 60)
  let a112 := FastWord.const 1
  let a117 := (FastWord.const gW).times a3
  let a118 := a117.times a15
  let a121 := (FastWord.const gV).times a3
  let a127 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a135 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a140 := (((a127.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a135.bump b 15)
  let a163 := ((a111.times (FastWord.const 0x5d21dba000)).bump b 3).minus ((((a69.times (FastWord.const 2)).plus (a77.times a112)).times (((((((((((a1.times a118).times a121).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a121.times a121).times a140)).times a74).bump b 60).bump b 60).plus ((((((((a117.times a117).times a15).times a61).times (FastWord.const 0x1e8480)).bump b 15).bump b 15).bump b 3).bump b 3))).bump b 1)
  let a213 := ((((((FastWord.const gH).times a3).times ((((a61.times (FastWord.const 20)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))).bump b 60))).times (FastWord.const 0xad78ebc5ac6200000)).bump b 1).bump b 15).bump b 15
  let a218 := (FastWord.const gU).times a3
  let a225 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a226 := a27.times a225
  let a230 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a226.bump b 3)
  let a252 := (((a163.bump b 60).minus ((((((((((FastWord.const gM).times a3).times (a27.times ((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61)))).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).minus ((a213.bump b 3).bump b 60)).plus (((((((a69.times a218).times ((((a1.times a230).times a74).bump b 60).minus ((((a218.times (((a226.times a225).minus ((((a27.times a52).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 0x5d21dba000)).bump b 1).bump b 15).bump b 3).bump b 60)
  let a254 := (FastWord.const rX).times a3
  let a276 := a77.times ((FastWord.const rY).times a3)
  let a291 := ((a69.times a254).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a67.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a254).bump b 240))).plus ((a276.times ((((((a67.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a112).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a300 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a331 := ((a17.times (((a291.times (FastWord.const 20)).bump b 3).plus ((((a1.times a69).times a254).plus a276).times ((((((a118.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a121.times ((a140.bump b 240).minus a300)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a127.minus a64).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a135).bump b 15)).bump b 240).minus a300)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a353 := (FastWord.const rP).times a3
  let a378 := (a25.times (((a252.bump b 240).bump b 240).plus ((((((a331.bump b 60).plus ((((((((((a1.times a17).times a218).times a69).times a254).times a230).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60).bump b 60))).minus ((((((((((((a17.times ((((a6.minus a353).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a98.times ((FastWord.const rO).times a3)))).times a25).plus ((a353.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 0x8e1bc9bf040000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 60).bump b 240).bump b 240)
  FastWord.pass b 960 a378
def soar5 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar5On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
lemma soar5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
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
  have p43 := p42.scale 0x186a0
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0x5f5e100
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 0x5f5e100
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 0x186a0
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 0x186a0
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2540be400
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 0x56bc75e2d63100000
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
  have p98 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p99 := p98.mul p17
  have p100 := p15.scale 0x2540be400
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p97.mul p102
  have p104 := p103.scale 0x2540be400
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.lift 3
  have p110 := p109.lift 3
  have p111 := p96.sub p110 (by decide +kernel)
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p113 := p77.mul p112
  have p114 := p69.scale 2
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p117 := p116.mul p3
  have p118 := p117.mul p15
  have p119 := p1.mul p118
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.mul p121
  have p123 := p121.mul p121
  have p124 := p0.scale 0x2540be400
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.sub p17 (by decide +kernel)
  have p128 := p27.mul p15
  have p129 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p130 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p131 := p130.mul p15
  have p132 := p129.scale 0x13880
  have p133 := p132.lift 2
  have p134 := p133.add p131 (by decide +kernel)
  have p135 := p128.mul p134
  have p136 := p127.scale 0x1e8480
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p135.lift 1
  have p140 := p138.add p139 (by decide +kernel)
  have p141 := p123.mul p140
  have p142 := p122.scale 0x2e90edd000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.mul p74
  have p148 := p117.mul p117
  have p149 := p148.mul p15
  have p150 := p149.mul p61
  have p151 := p147.lift 3
  have p152 := p151.lift 3
  have p153 := p150.scale 0x1e8480
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p152.add p157 (by decide +kernel)
  have p159 := p115.mul p158
  have p160 := p111.scale 0x5d21dba000
  have p161 := p160.lift 2
  have p162 := p159.lift 0
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p165 := p164.mul p3
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p167 := p166.scale 0x1388
  have p168 := p167.lift 3
  have p169 := p168.add p34 (by decide +kernel)
  have p170 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p171 := p170.mul p61
  have p172 := p169.scale 0x174876e800
  have p173 := p172.lift 0
  have p174 := p173.lift 3
  have p175 := p174.add p171 (by decide +kernel)
  have p176 := p27.mul p175
  have p177 := p165.mul p176
  have p178 := p177.mul p34
  have p179 := p163.lift 3
  have p180 := p178.scale 0x9502f9000
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p179.sub p185 (by decide +kernel)
  have p187 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p188 := p187.mul p3
  have p189 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p190 := p189.mul p15
  have p191 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p192 := p191.mul p34
  have p193 := p190.scale 5
  have p194 := p193.lift 3
  have p195 := p192.lift 2
  have p196 := p194.add p195 (by decide +kernel)
  have p197 := p27.mul p196
  have p198 := p42.scale 0x2e90edd000
  have p199 := p198.lift 0
  have p200 := p199.lift 2
  have p201 := p200.lift 3
  have p202 := p201.add p197 (by decide +kernel)
  have p203 := p15.mul p202
  have p204 := p61.scale 20
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p203.lift 3
  have p208 := p206.sub p207 (by decide +kernel)
  have p209 := p188.mul p208
  have p210 := p209.scale 0xad78ebc5ac6200000
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 3
  have p216 := p186.sub p215 (by decide +kernel)
  have p217 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p218 := p217.mul p3
  have p219 := p69.mul p218
  have p220 := p15.lift 0
  have p221 := p27.lift 2
  have p222 := p220.add p221 (by decide +kernel)
  have p223 := p52.scale 1000
  have p224 := p223.lift 3
  have p225 := p224.add p34 (by decide +kernel)
  have p226 := p27.mul p225
  have p227 := p222.scale 0x186a0
  have p228 := p227.lift 3
  have p229 := p226.lift 2
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p1.mul p230
  have p232 := p231.mul p74
  have p233 := p226.mul p225
  have p234 := p27.mul p52
  have p235 := p234.scale 0x5f5e100
  have p236 := p235.lift 3
  have p237 := p236.lift 3
  have p238 := p233.sub p237 (by decide +kernel)
  have p239 := p238.sub p61 (by decide +kernel)
  have p240 := p218.mul p239
  have p241 := p232.lift 3
  have p242 := p240.lift 1
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p241.sub p244 (by decide +kernel)
  have p246 := p219.mul p245
  have p247 := p246.scale 0x5d21dba000
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p216.add p251 (by decide +kernel)
  have p253 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p254 := p253.mul p3
  have p255 := p69.mul p254
  have p256 := p67.mul p74
  have p257 := p256.lift 4
  have p258 := p11.scale 0x2540be400
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p257.sub p261 (by decide +kernel)
  have p263 := p1.mul p262
  have p264 := p27.mul p17
  have p265 := p67.scale 0x2540be400
  have p266 := p265.lift 1
  have p267 := p266.lift 2
  have p268 := p267.add p264 (by decide +kernel)
  have p269 := p268.mul p254
  have p270 := p263.scale 0x186a0
  have p271 := p269.lift 4
  have p272 := p270.sub p271 (by decide +kernel)
  have p273 := p255.mul p272
  have p274 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p275 := p274.mul p3
  have p276 := p77.mul p275
  have p277 := p17.mul p112
  have p278 := p67.scale 0x30d40
  have p279 := p278.lift 1
  have p280 := p279.lift 2
  have p281 := p277.lift 0
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p11.scale 0x30d40
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p283.sub p287 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 0x12a05f200
  have p291 := p273.add p290 (by decide +kernel)
  have p292 := p1.mul p69
  have p293 := p292.mul p254
  have p294 := p293.add p276 (by decide +kernel)
  have p295 := p140.lift 4
  have p296 := p11.scale 0x2e90edd000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p295.sub p300 (by decide +kernel)
  have p302 := p121.mul p301
  have p303 := p118.scale 0x2e90edd000
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 2
  have p307 := p306.lift 4
  have p308 := p307.add p302 (by decide +kernel)
  have p309 := p294.mul p308
  have p310 := p291.scale 20
  have p311 := p310.lift 2
  have p312 := p311.add p309 (by decide +kernel)
  have p313 := p17.mul p312
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p315 := p314.mul p3
  have p316 := p315.mul p11
  have p317 := p127.sub p64 (by decide +kernel)
  have p318 := p1.mul p135
  have p319 := p317.scale 0x1e8480
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.lift 1
  have p323 := p321.add p322 (by decide +kernel)
  have p324 := p323.lift 4
  have p325 := p324.sub p300 (by decide +kernel)
  have p326 := p316.mul p325
  have p327 := p313.lift 4
  have p328 := p326.scale 0x38d7ea4c68000
  have p329 := p328.lift 1
  have p330 := p329.lift 2
  have p331 := p327.add p330 (by decide +kernel)
  have p332 := p1.mul p17
  have p333 := p332.mul p218
  have p334 := p333.mul p69
  have p335 := p334.mul p254
  have p336 := p335.mul p230
  have p337 := p331.lift 3
  have p338 := p336.scale 0x1e8480
  have p339 := p338.lift 1
  have p340 := p339.lift 2
  have p341 := p340.lift 4
  have p342 := p341.lift 4
  have p343 := p337.add p342 (by decide +kernel)
  have p344 := p252.lift 4
  have p345 := p344.lift 4
  have p346 := p343.scale 2
  have p347 := p346.lift 0
  have p348 := p347.lift 3
  have p349 := p348.lift 3
  have p350 := p345.add p349 (by decide +kernel)
  have p351 := p25.mul p350
  have p352 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p353 := p352.mul p3
  have p354 := p6.sub p353 (by decide +kernel)
  have p355 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p356 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p357 := p356.mul p3
  have p358 := p98.mul p357
  have p359 := p355.scale 0x186a0
  have p360 := p359.add p358 (by decide +kernel)
  have p361 := p354.mul p360
  have p362 := p361.mul p25
  have p363 := p353.mul p21
  have p364 := p363.scale 0x2540be400
  have p365 := p362.add p364 (by decide +kernel)
  have p366 := p17.mul p365
  have p367 := p366.scale 0x8e1bc9bf040000
  have p368 := p367.lift 0
  have p369 := p368.lift 0
  have p370 := p369.lift 1
  have p371 := p370.lift 2
  have p372 := p371.lift 2
  have p373 := p372.lift 3
  have p374 := p373.lift 3
  have p375 := p374.lift 3
  have p376 := p375.lift 4
  have p377 := p376.lift 4
  have p378 := p351.sub p377 (by decide +kernel)
  refine p378.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def soar6On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 0x186a0)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 0x186a0)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))
  let a64 := (a15.times (FastWord.const 0x186a0)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 0x186a0)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a98 := FastWord.const 0x61a7
  let a111 := (((((((((FastWord.const 31).times a27).times a15).times a61).times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 0x56bc75e2d63100000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 0x2540be400)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).minus (((((((((a5.plus a9).times (((a15.times (FastWord.const 0x2540be400)).bump b 15).minus (a98.times a17))).times (FastWord.const 0x2540be400)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 60).bump b 60)
  let a112 := FastWord.const 1
  let a117 := (FastWord.const gW).times a3
  let a118 := a117.times a15
  let a121 := (FastWord.const gV).times a3
  let a127 := (((a0.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).minus a17
  let a135 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 0x13880)).bump b 3).plus ((FastWord.const 37).times a15))
  let a140 := (((a127.times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus (a135.bump b 15)
  let a163 := ((a111.times (FastWord.const 0x5d21dba000)).bump b 3).minus ((((a69.times (FastWord.const 2)).plus (a77.times a112)).times (((((((((((a1.times a118).times a121).times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).plus ((a121.times a121).times a140)).times a74).bump b 60).bump b 60).plus ((((((((a117.times a117).times a15).times a61).times (FastWord.const 0x1e8480)).bump b 15).bump b 15).bump b 3).bump b 3))).bump b 1)
  let a165 := (FastWord.const gM).times a3
  let a176 := a27.times ((((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a34).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61))
  let a213 := ((((((FastWord.const gH).times a3).times ((((a61.times (FastWord.const 20)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 21).times a15).times (FastWord.const 5)).bump b 60).plus (((FastWord.const 53).times a34).bump b 3))))).bump b 60))).times (FastWord.const 0xad78ebc5ac6200000)).bump b 1).bump b 15).bump b 15
  let a218 := (FastWord.const gU).times a3
  let a225 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a226 := a27.times a225
  let a230 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 0x186a0)).bump b 60).minus (a226.bump b 3)
  let a252 := (((a163.bump b 60).minus ((((((((a165.times a176).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).minus ((a213.bump b 3).bump b 60)).plus (((((((a69.times a218).times ((((a1.times a230).times a74).bump b 60).minus ((((a218.times (((a226.times a225).minus ((((a27.times a52).times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 0x5d21dba000)).bump b 1).bump b 15).bump b 3).bump b 60)
  let a254 := (FastWord.const rX).times a3
  let a275 := (FastWord.const rY).times a3
  let a276 := a77.times a275
  let a291 := ((a69.times a254).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 0x2540be400)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x186a0)).minus ((((((a67.times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus (a27.times a17)).times a254).bump b 240))).plus ((a276.times ((((((a67.times (FastWord.const 0x30d40)).bump b 15).bump b 3).minus ((a17.times a112).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 0x30d40)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 0x12a05f200))
  let a292 := a1.times a69
  let a300 := ((((a11.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a331 := ((a17.times (((a291.times (FastWord.const 20)).bump b 3).plus (((a292.times a254).plus a276).times ((((((a118.times (FastWord.const 0x2e90edd000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a121.times ((a140.bump b 240).minus a300)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a127.minus a64).times (FastWord.const 0x1e8480)).bump b 1).bump b 3).plus ((a1.times a135).bump b 15)).bump b 240).minus a300)).times (FastWord.const 0x38d7ea4c68000)).bump b 15).bump b 3)
  let a332 := a1.times a17
  let a392 := (((((a10.plus a165).times a176).bump b 15).bump b 3).minus (((((a69.times a27).times (((((a1.times a74).bump b 60).plus (((a34.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus ((a332.times a254).bump b 60))).times (FastWord.const 10)).bump b 1).bump b 60)).minus ((((a77.times ((((((a74.bump b 1).minus (((a67.times (FastWord.const 0x186a0)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a112).times (FastWord.const 0xc350)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 0x186a0)).plus (((a17.times a275).bump b 1).bump b 60))).times (FastWord.const 0xf4240)).bump b 1).bump b 60)
  let a408 := (((a252.bump b 240).bump b 240).plus ((((((a331.bump b 60).plus (((((((((a332.times a218).times a69).times a254).times a230).times (FastWord.const 0x1e8480)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60).bump b 60)).plus ((((((((a392.minus (((((((a292.times a218).times a226).times (FastWord.const 0xf4240)).bump b 1).bump b 15).bump b 3).bump b 60)).times a34).times (FastWord.const 0x9502f9000)).bump b 15).bump b 3).bump b 3).bump b 240).bump b 240)
  let a411 := (FastWord.const rP).times a3
  let a439 := ((((((((a17.times ((((a6.minus a411).times (((FastWord.const 0x124f9).times (FastWord.const 0x186a0)).plus (a98.times ((FastWord.const rO).times a3)))).times a25).plus ((a411.times a21).times (FastWord.const 0x2540be400)))).times (FastWord.const 10)).bump b 1).bump b 1).bump b 60).bump b 60).bump b 60).plus (((((((a411.times a10).times a17).times a176).times a34).bump b 15).bump b 3).bump b 240)).times (FastWord.const 0xe35fa931a0000)
  FastWord.pass b 960 ((a25.times a408).minus (((((a439.bump b 15).bump b 3).bump b 3).bump b 240).bump b 240))
def soar6 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  soar6On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
lemma soar6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (soar6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(5.25*u 2+2.65*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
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
  have p43 := p42.scale 0x186a0
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0x5f5e100
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 0x5f5e100
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 0x186a0
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 0x186a0
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2540be400
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 0x56bc75e2d63100000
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
  have p98 := SR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p99 := p98.mul p17
  have p100 := p15.scale 0x2540be400
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p97.mul p102
  have p104 := p103.scale 0x2540be400
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.lift 3
  have p110 := p109.lift 3
  have p111 := p96.sub p110 (by decide +kernel)
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p113 := p77.mul p112
  have p114 := p69.scale 2
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p117 := p116.mul p3
  have p118 := p117.mul p15
  have p119 := p1.mul p118
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.mul p121
  have p123 := p121.mul p121
  have p124 := p0.scale 0x2540be400
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.sub p17 (by decide +kernel)
  have p128 := p27.mul p15
  have p129 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p130 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p131 := p130.mul p15
  have p132 := p129.scale 0x13880
  have p133 := p132.lift 2
  have p134 := p133.add p131 (by decide +kernel)
  have p135 := p128.mul p134
  have p136 := p127.scale 0x1e8480
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p135.lift 1
  have p140 := p138.add p139 (by decide +kernel)
  have p141 := p123.mul p140
  have p142 := p122.scale 0x2e90edd000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.mul p74
  have p148 := p117.mul p117
  have p149 := p148.mul p15
  have p150 := p149.mul p61
  have p151 := p147.lift 3
  have p152 := p151.lift 3
  have p153 := p150.scale 0x1e8480
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p152.add p157 (by decide +kernel)
  have p159 := p115.mul p158
  have p160 := p111.scale 0x5d21dba000
  have p161 := p160.lift 2
  have p162 := p159.lift 0
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p165 := p164.mul p3
  have p166 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p167 := p166.scale 0x1388
  have p168 := p167.lift 3
  have p169 := p168.add p34 (by decide +kernel)
  have p170 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p171 := p170.mul p61
  have p172 := p169.scale 0x174876e800
  have p173 := p172.lift 0
  have p174 := p173.lift 3
  have p175 := p174.add p171 (by decide +kernel)
  have p176 := p27.mul p175
  have p177 := p165.mul p176
  have p178 := p177.mul p34
  have p179 := p163.lift 3
  have p180 := p178.scale 0x9502f9000
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p179.sub p185 (by decide +kernel)
  have p187 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p188 := p187.mul p3
  have p189 := SR.atom (x:=t) (s:=s) (b:=b) 21 4 5.25 (by norm_num)
  have p190 := p189.mul p15
  have p191 := SR.atom (x:=t) (s:=s) (b:=b) 53 20 2.65 (by norm_num)
  have p192 := p191.mul p34
  have p193 := p190.scale 5
  have p194 := p193.lift 3
  have p195 := p192.lift 2
  have p196 := p194.add p195 (by decide +kernel)
  have p197 := p27.mul p196
  have p198 := p42.scale 0x2e90edd000
  have p199 := p198.lift 0
  have p200 := p199.lift 2
  have p201 := p200.lift 3
  have p202 := p201.add p197 (by decide +kernel)
  have p203 := p15.mul p202
  have p204 := p61.scale 20
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p203.lift 3
  have p208 := p206.sub p207 (by decide +kernel)
  have p209 := p188.mul p208
  have p210 := p209.scale 0xad78ebc5ac6200000
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 3
  have p216 := p186.sub p215 (by decide +kernel)
  have p217 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p218 := p217.mul p3
  have p219 := p69.mul p218
  have p220 := p15.lift 0
  have p221 := p27.lift 2
  have p222 := p220.add p221 (by decide +kernel)
  have p223 := p52.scale 1000
  have p224 := p223.lift 3
  have p225 := p224.add p34 (by decide +kernel)
  have p226 := p27.mul p225
  have p227 := p222.scale 0x186a0
  have p228 := p227.lift 3
  have p229 := p226.lift 2
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p1.mul p230
  have p232 := p231.mul p74
  have p233 := p226.mul p225
  have p234 := p27.mul p52
  have p235 := p234.scale 0x5f5e100
  have p236 := p235.lift 3
  have p237 := p236.lift 3
  have p238 := p233.sub p237 (by decide +kernel)
  have p239 := p238.sub p61 (by decide +kernel)
  have p240 := p218.mul p239
  have p241 := p232.lift 3
  have p242 := p240.lift 1
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p241.sub p244 (by decide +kernel)
  have p246 := p219.mul p245
  have p247 := p246.scale 0x5d21dba000
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p216.add p251 (by decide +kernel)
  have p253 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p254 := p253.mul p3
  have p255 := p69.mul p254
  have p256 := p67.mul p74
  have p257 := p256.lift 4
  have p258 := p11.scale 0x2540be400
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p257.sub p261 (by decide +kernel)
  have p263 := p1.mul p262
  have p264 := p27.mul p17
  have p265 := p67.scale 0x2540be400
  have p266 := p265.lift 1
  have p267 := p266.lift 2
  have p268 := p267.add p264 (by decide +kernel)
  have p269 := p268.mul p254
  have p270 := p263.scale 0x186a0
  have p271 := p269.lift 4
  have p272 := p270.sub p271 (by decide +kernel)
  have p273 := p255.mul p272
  have p274 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p275 := p274.mul p3
  have p276 := p77.mul p275
  have p277 := p17.mul p112
  have p278 := p67.scale 0x30d40
  have p279 := p278.lift 1
  have p280 := p279.lift 2
  have p281 := p277.lift 0
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p11.scale 0x30d40
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p283.sub p287 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 0x12a05f200
  have p291 := p273.add p290 (by decide +kernel)
  have p292 := p1.mul p69
  have p293 := p292.mul p254
  have p294 := p293.add p276 (by decide +kernel)
  have p295 := p140.lift 4
  have p296 := p11.scale 0x2e90edd000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p295.sub p300 (by decide +kernel)
  have p302 := p121.mul p301
  have p303 := p118.scale 0x2e90edd000
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 2
  have p307 := p306.lift 4
  have p308 := p307.add p302 (by decide +kernel)
  have p309 := p294.mul p308
  have p310 := p291.scale 20
  have p311 := p310.lift 2
  have p312 := p311.add p309 (by decide +kernel)
  have p313 := p17.mul p312
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p315 := p314.mul p3
  have p316 := p315.mul p11
  have p317 := p127.sub p64 (by decide +kernel)
  have p318 := p1.mul p135
  have p319 := p317.scale 0x1e8480
  have p320 := p319.lift 0
  have p321 := p320.lift 2
  have p322 := p318.lift 1
  have p323 := p321.add p322 (by decide +kernel)
  have p324 := p323.lift 4
  have p325 := p324.sub p300 (by decide +kernel)
  have p326 := p316.mul p325
  have p327 := p313.lift 4
  have p328 := p326.scale 0x38d7ea4c68000
  have p329 := p328.lift 1
  have p330 := p329.lift 2
  have p331 := p327.add p330 (by decide +kernel)
  have p332 := p1.mul p17
  have p333 := p332.mul p218
  have p334 := p333.mul p69
  have p335 := p334.mul p254
  have p336 := p335.mul p230
  have p337 := p331.lift 3
  have p338 := p336.scale 0x1e8480
  have p339 := p338.lift 1
  have p340 := p339.lift 2
  have p341 := p340.lift 4
  have p342 := p341.lift 4
  have p343 := p337.add p342 (by decide +kernel)
  have p344 := p252.lift 4
  have p345 := p344.lift 4
  have p346 := p343.scale 2
  have p347 := p346.lift 0
  have p348 := p347.lift 3
  have p349 := p348.lift 3
  have p350 := p345.add p349 (by decide +kernel)
  have p351 := p10.add p165 (by decide +kernel)
  have p352 := p351.mul p176
  have p353 := p69.mul p27
  have p354 := p1.mul p74
  have p355 := p354.lift 3
  have p356 := p34.scale 0x186a0
  have p357 := p356.lift 1
  have p358 := p357.lift 2
  have p359 := p355.add p358 (by decide +kernel)
  have p360 := p332.mul p254
  have p361 := p359.scale 0x186a0
  have p362 := p360.lift 3
  have p363 := p361.add p362 (by decide +kernel)
  have p364 := p353.mul p363
  have p365 := p352.lift 1
  have p366 := p365.lift 2
  have p367 := p364.scale 10
  have p368 := p367.lift 0
  have p369 := p368.lift 3
  have p370 := p366.sub p369 (by decide +kernel)
  have p371 := p74.lift 0
  have p372 := p67.scale 0x186a0
  have p373 := p372.lift 1
  have p374 := p373.lift 2
  have p375 := p371.sub p374 (by decide +kernel)
  have p376 := p34.mul p112
  have p377 := p375.lift 3
  have p378 := p376.scale 0xc350
  have p379 := p378.lift 0
  have p380 := p379.lift 1
  have p381 := p380.lift 2
  have p382 := p377.add p381 (by decide +kernel)
  have p383 := p17.mul p275
  have p384 := p382.scale 0x186a0
  have p385 := p383.lift 0
  have p386 := p385.lift 3
  have p387 := p384.add p386 (by decide +kernel)
  have p388 := p77.mul p387
  have p389 := p388.scale 0xf4240
  have p390 := p389.lift 0
  have p391 := p390.lift 3
  have p392 := p370.sub p391 (by decide +kernel)
  have p393 := p292.mul p218
  have p394 := p393.mul p226
  have p395 := p394.scale 0xf4240
  have p396 := p395.lift 0
  have p397 := p396.lift 1
  have p398 := p397.lift 2
  have p399 := p398.lift 3
  have p400 := p392.sub p399 (by decide +kernel)
  have p401 := p400.mul p34
  have p402 := p401.scale 0x9502f9000
  have p403 := p402.lift 1
  have p404 := p403.lift 2
  have p405 := p404.lift 2
  have p406 := p405.lift 4
  have p407 := p406.lift 4
  have p408 := p350.add p407 (by decide +kernel)
  have p409 := p25.mul p408
  have p410 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p411 := p410.mul p3
  have p412 := p6.sub p411 (by decide +kernel)
  have p413 := SR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p414 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p415 := p414.mul p3
  have p416 := p98.mul p415
  have p417 := p413.scale 0x186a0
  have p418 := p417.add p416 (by decide +kernel)
  have p419 := p412.mul p418
  have p420 := p419.mul p25
  have p421 := p411.mul p21
  have p422 := p421.scale 0x2540be400
  have p423 := p420.add p422 (by decide +kernel)
  have p424 := p17.mul p423
  have p425 := p411.mul p10
  have p426 := p425.mul p17
  have p427 := p426.mul p176
  have p428 := p427.mul p34
  have p429 := p424.scale 10
  have p430 := p429.lift 0
  have p431 := p430.lift 0
  have p432 := p431.lift 3
  have p433 := p432.lift 3
  have p434 := p433.lift 3
  have p435 := p428.lift 1
  have p436 := p435.lift 2
  have p437 := p436.lift 4
  have p438 := p434.add p437 (by decide +kernel)
  have p439 := p438.scale 0xe35fa931a0000
  have p440 := p439.lift 1
  have p441 := p440.lift 2
  have p442 := p441.lift 2
  have p443 := p442.lift 4
  have p444 := p443.lift 4
  have p445 := p409.sub p444 (by decide +kernel)
  refine p445.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def soar7On (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := a0.times (FastWord.const 0x186a0)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 0x2540be400)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a31 := FastWord.aff b 60 A3.1 A3.2
  let a36 := FastWord.const edgeB
  let a47 := FastWord.const capB
  let a51 := FastWord.const 9
  let a54 := (((a47.times (FastWord.const 0x186a0)).bump b 60).plus a31).plus ((a51.times (FastWord.const 1000)).bump b 60)
  let a57 := (a47.times (FastWord.const 100)).plus a51
  let a71 := (((((((FastWord.const 41).times (FastWord.const 0x1388)).bump b 60).plus a31).times (FastWord.const 0x174876e800)).bump b 1).bump b 60).plus ((FastWord.const 19).times (((((a36.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a31))).times (FastWord.const 0x5f5e100)).bump b 1).bump b 60).plus (((a0.minus a36).times a29).times ((a54.times a54).minus (((a57.times (FastWord.const 0x5f5e100)).bump b 60).bump b 60)))))
  let a72 := a29.times a71
  let a75 := (FastWord.const gS).times a3
  let a77 := (FastWord.const rX).times a3
  let a100 := FastWord.const 1
  let a111 := ((((((FastWord.const gM).times a3).plus a4).times a72).bump b 3).minus ((((((a75.times a77).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a31.bump b 3))).times (FastWord.const 0xf4240)).bump b 1).bump b 60)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a31.times a100).bump b 1).bump b 3))).times (FastWord.const 0xba43b7400)).bump b 1).bump b 60)
  let a129 := (FastWord.const rP).times a3
  let a144 := ((a25.times (a111.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a75).times a77).times (a29.times (((a57.times (FastWord.const 1000)).bump b 60).plus a31))).times (FastWord.const 10)).bump b 1).bump b 3).bump b 60))).times (FastWord.const 0x30d40)).plus ((((((a6.minus a129).times ((a100.times (FastWord.const 0x186a0)).plus (a100.times ((FastWord.const rO).times a3)))).times a25).plus ((a129.times a21).times (FastWord.const 0x30d40))).times a72).bump b 3)
  FastWord.pass b 960 a144
def soar7 (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  soar7On gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)
lemma soar7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) : Proves 5 0x186a0 (soar7 gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p38 := p37.mul p3
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p40 := p39.mul p31
  have p41 := p38.scale 100
  have p42 := p41.lift 3
  have p43 := p42.sub p40 (by decide +kernel)
  have p44 := p36.mul p43
  have p45 := p0.sub p36 (by decide +kernel)
  have p46 := p45.mul p29
  have p47 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p48 := p47.scale 0x186a0
  have p49 := p48.lift 3
  have p50 := p49.add p31 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p52 := p51.scale 1000
  have p53 := p52.lift 3
  have p54 := p50.add p53 (by decide +kernel)
  have p55 := p54.mul p54
  have p56 := p47.scale 100
  have p57 := p56.add p51 (by decide +kernel)
  have p58 := p57.scale 0x5f5e100
  have p59 := p58.lift 3
  have p60 := p59.lift 3
  have p61 := p55.sub p60 (by decide +kernel)
  have p62 := p46.mul p61
  have p63 := p44.scale 0x5f5e100
  have p64 := p63.lift 0
  have p65 := p64.lift 3
  have p66 := p65.add p62 (by decide +kernel)
  have p67 := p35.mul p66
  have p68 := p34.scale 0x174876e800
  have p69 := p68.lift 0
  have p70 := p69.lift 3
  have p71 := p70.add p67 (by decide +kernel)
  have p72 := p29.mul p71
  have p73 := p28.mul p72
  have p74 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p75 := p74.mul p3
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p77 := p76.mul p3
  have p78 := p75.mul p77
  have p79 := p78.mul p29
  have p80 := p6.lift 2
  have p81 := p80.add p15 (by decide +kernel)
  have p82 := p1.mul p81
  have p83 := p82.lift 3
  have p84 := p31.lift 2
  have p85 := p83.add p84 (by decide +kernel)
  have p86 := p79.mul p85
  have p87 := p73.lift 2
  have p88 := p86.scale 0xf4240
  have p89 := p88.lift 0
  have p90 := p89.lift 3
  have p91 := p87.sub p90 (by decide +kernel)
  have p92 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p93 := p92.mul p3
  have p94 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p95 := p94.mul p3
  have p96 := p93.mul p95
  have p97 := p15.lift 0
  have p98 := p29.lift 2
  have p99 := p97.add p98 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p101 := p31.mul p100
  have p102 := p99.scale 2
  have p103 := p102.lift 3
  have p104 := p101.lift 0
  have p105 := p104.lift 2
  have p106 := p103.add p105 (by decide +kernel)
  have p107 := p96.mul p106
  have p108 := p107.scale 0xba43b7400
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p91.sub p110 (by decide +kernel)
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p113 := p112.mul p3
  have p114 := p1.mul p113
  have p115 := p114.mul p75
  have p116 := p115.mul p77
  have p117 := p57.scale 1000
  have p118 := p117.lift 3
  have p119 := p118.add p31 (by decide +kernel)
  have p120 := p29.mul p119
  have p121 := p116.mul p120
  have p122 := p121.scale 10
  have p123 := p122.lift 0
  have p124 := p123.lift 2
  have p125 := p124.lift 3
  have p126 := p111.sub p125 (by decide +kernel)
  have p127 := p25.mul p126
  have p128 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p129 := p128.mul p3
  have p130 := p6.sub p129 (by decide +kernel)
  have p131 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p132 := p131.mul p3
  have p133 := p100.mul p132
  have p134 := p100.scale 0x186a0
  have p135 := p134.add p133 (by decide +kernel)
  have p136 := p130.mul p135
  have p137 := p136.mul p25
  have p138 := p129.mul p21
  have p139 := p138.scale 0x30d40
  have p140 := p137.add p139 (by decide +kernel)
  have p141 := p140.mul p72
  have p142 := p127.scale 0x30d40
  have p143 := p141.lift 2
  have p144 := p142.add p143 (by decide +kernel)
  refine p144.yes (m:=960) ?_ ht (by decide +kernel) hc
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
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 0x186a0 ∧ m.rO ≤ 0x186a0 ∧
    m.rX ≤ 0x186a0 ∧ m.rY ≤ 0x186a0) &&
    soar0On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar1On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar2On p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4 &&
    soar3On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar4On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP A0 A1 A2 A3 A4 &&
    soar5On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar6On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar7On p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4
def Fare.accept (p : Fare) (c : Rule) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  p.acceptOn c pick (B 0) (B 1) (B 2) (B 3) (B 4) i
def low (c : Rule) (z : ℝ) : ℝ := c.capB*z
def bottom (c : Rule) (δ z T : ℝ) : ℝ := z*(c.capB+δ*(5.25*z+2.65*T))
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
    (h : Inside 0x186a0 B y) (t : p.accept c pick B i = true) :
    p.goal c (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, acceptOn, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    ⟨cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,Bay.base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,
    sub_zero,half]

  · exact soar0_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact soar1_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact soar2_ok p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact soar3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact soar4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP y B h b4
  · exact soar5_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact soar6_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact soar7_ok p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b7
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
lemma empty1_ok (capB : ℕ) : Proves 4 0x186a0 (empty1 capB) (fun u => 0 ≤ ↑(capB)*u 2-u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,3,1]
  let b := 97
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := hr 0
  have p4 := hr 3
  have p5 := p0.scale 0x186a0
  have p6 := p5.lift 3
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p9 := p8.scale 1000
  have p10 := p9.lift 3
  have p11 := p7.add p10 (by decide +kernel)
  have p12 := p11.mul p11
  have p13 := p0.scale 100
  have p14 := p13.add p8 (by decide +kernel)
  have p15 := p14.scale 0x5f5e100
  have p16 := p15.lift 3
  have p17 := p16.lift 3
  have p18 := p12.sub p17 (by decide +kernel)
  have p19 := p3.mul p18
  have p20 := p2.scale 0x2540be400
  have p21 := p20.lift 0
  have p22 := p21.lift 3
  have p23 := p22.lift 3
  have p24 := p19.lift 2
  have p25 := p23.sub p24 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
  have p27 := p26.scale 0x989680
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
lemma empty2_ok (capB roofB : ℕ) : Proves 4 0x186a0 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 52
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p4 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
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
  have p16 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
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
  decide (p.fare.edgeB ≤ 1) && p.tree.slice (p.fare.acceptOn c p.pick (B 0) (B 1) (B 2) (B 3)) 0 0x186a0
lemma Page.good (p : Page) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  intro _ _
  let r := p.fare
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨r.edgeB,t.1,cv r.gU,cv_n _,cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  obtain ⟨I,i,hI,good⟩ := p.tree.point ((0x186a0:ℝ)*f)
    (by norm_num; linarith only [nf]) (by norm_num; linarith only [uf]) t.2
  have d : Inside 0x186a0 ![B 0,B 1,B 2,B 3,I] ![y 0,y 1,y 2,y 3,f] := by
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
    (h : Inside 0x186a0 B y) (t : p.run c B = true) :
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
  ∀ y, Inside 0x186a0 B y → Ready c (y 0) (y 1) (y 2) (y 3)
lemma cover (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4)
    (z : run c ps t B = true) : Covers c B :=
  fun _ h => Tree.good (P:=fun x => Ready c (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good c x b h) t h z
lemma Covers.join {c : Rule} {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers c (Tree.lower B i m)) (r : Covers c (Tree.upper B i m)) : Covers c B := by
  intro y hy
  rcases le_total ((0x186a0 : ℕ) * y i) m with e|e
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
      Q H₀ (loss d z Q) s b n M Y w v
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
def wave34LLPage0 : Entry := .page
  ⟨⟨0,0,0x6d6,0x11c65,0x1efc3,0x11f4,0x1ea8,0xd7b2,0x3512⟩,Move.read,
  (Bits.readTree 5 0x1850100000184fa000000a2b800000186a000000186a000000000780155cc58654000000c350000000c35002cf20003c80927c2cb0a40000061a800000061a8021400275b00000030c4e0000030c4e2438c000f20124f8b612500000167ef00000167ef1078e0bfab0000005e910000005e910449b0003c80249f2e12902f2b41b840000001b840146ec34030d4020814075980000007598057ee185fb1524800f490000300f490000000079000c355012a00186a501cf0030d4503190061a85046300c3505)⟩
def wave34LLPage1 : Entry := .page
  ⟨⟨0,0x4650,0x9e44,0x474,0,0x44f,19,0x70dc,0x4c87⟩,Move.read,
  (Bits.readTree 9 0x85de01fa0885de00000071200000038a622a860000022a86000000010c0249f0b91861a80218343ef50000003ef50138803ec861a80385283cbd8000003cbd8138bc2c2c30d4022188195820000019582151060011200927cb2758c35008f9e8452e800000452e81fd78561830d4023ccc1012200000101220714816650c35008ecb83b350000003b3501780800450014992dd3430d4023b580db0c000000db0c04f30184b0c35008fbb835928000003592814268636630d40239800c5c6000000c5c603a5800114004ac4a0280004c4aa03ec004f58a06c4005572b9648c35008e8882ff90000002ff900d9c867d430d40239ca0b67c000000b67c02d62001140047b6ba850c35008e7902a008000002a00807f28004500118c2ef1a30d40239e4099240000009924012201d250c35008e7c0230100000023010018d80045001005280a00010c8afa8030d4023c3007fbe0000007fbe000001101861a8048a6c0e25c000000e25c000000022c006ddd40504007a114133c00927d66268c350094bc016ad80000016ad8000004e3b186a01368601f4d0000001f4d000000008b00124f59d1030d4027ba002d900000002d90000001399c61a80511b803e400000003e40000000022c00249d67180c3500a5eb0040900000004090000004e70186a014f10003ea00000003ea0000009db830d402a686004780000000416000001ecb186a0155290021800000000f500000000890000c350140000186501f700030d502ae00061a5041c000c355058a00186a50ec90030d4510320061a8510e500c3505)⟩
def wave34LLList : ℕ → Entry :=
  Bits.lookupD (wave34LLPage1)
    [wave34LLPage0]
def wave34LLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100280a4)
theorem wave34LL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0,0x5014)] :=
  cover _ wave34LLList wave34LLTree _ (by decide +kernel)
def wave34LRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,416,0xb030,0x13b9f,0x545d,0,0x820f,0xb690⟩,Move.read,
  (Bits.readTree 7 0x157af00000157af0000008082000000b545800000b545827100003c80927c2deb0485ec1482061a800000061a80712d824a51645113498186a000000186a01bdc10aca4611a82ab8c61084000006108470e0034fd186a00f6f50c8ee000000c8ee0a24d0ed8461a803be2826ea00000026ea01e5400022800dbb94050000f425407d80124f9619d8c35007ccb840fd00000040fd03351047fb186a00f6ff073fd00000073fd05afd0008b002dc659ad030d401e9780d070000000d0700a25a14ed461a803b8341776c000001776c121980022c009eb14050800aae56d830c3500754302920800000292081d9386837186a00de6f042c400000042c402b6e0008b001e845014200249f5be5830d1a1a70405a460000005a46009b21018861a6c4f7980565800000056580000031f08c3500ab09004cf80000004cf8000006378186a0186a000228000000016c000000008b00030d5014200061a501f9000c35502b000186a506fa0030d4509d20061a850a8700c3505)⟩
def wave34LRLList : ℕ → Entry := fun _ => wave34LRLPage0
def wave34LRLTree : Tree 4 :=
  (.leaf 0)
theorem wave34LRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x280a)] :=
  cover _ wave34LRLList wave34LRLTree _ (by decide +kernel)
def wave34LRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x9448,0x937,0,0x206b,0,0x5f6a,0x76c5⟩,Move.read,
  (Bits.readTree 12 0x2061603d7620616000001d4108d3b0000008d3b000000003100927c2d984000002387c589680000058968271002464186a00f4f90fcd1000000fcd1083000c4a461a80406dc3d580000003d5803251c3b4a186a010acd0d9bf000000d9bf0c3ba0849630d4021ef21616400000161640e490118a061a80445dc2ac84000002ac841c67024548c3500882084d4a8000004d4a82c528004580192d280a10019f0a80fc801b7728157801e84a81b280249f2cb22186a01100d0952f000000952f05475098e430d4021f3811f3c0000011f3c09e5400116006020b375061a8043bf8226ec00000226ec124fc27aa8c3500874d843e080000043e0823c304fd4186a010f020851b000000851b045b80008b002e2750142002e89501f9002f4d5a13830d4021d6c1061e000001061e087441451461a8043b24204cc00000204cc108b428ab8c350087c38400280000040028210c80045801699a80a10016b22d220186a010e5a07f740000007f74040490a4d230d4021d020fd00000000fd0007f7e001160059a2b4ae861a8043a681f3dc000001f3dc0f99c298f0c3500873f83df28000003df281eaf00045801637a80a1001650281580016812d399186a010e0c07a3b0000007a3b03b4e0a7aa30d4021cb80f1d8000000f1d80750e0011600581cb511461a80438dc1e160000001e1600e7d42a5b8c3500870603bdb0000003bdb01ca2054d1186a010e35076c100000076c10388e0008b002b9450142002bac501f9002bdd5aa2830d4021bee0ec0c000000ec0c06f40155e861a80437ac1d4c0000001d4c00db9c0022c00ad2d6af78c350086d683a0d0000003a0d01ad88566c186a010d4e0725500000072550338f0008b002ae950142002b1a502b0002b7c50643002c3f50b44002dc65ad2430d4021bf00e33a000000e33a0679215c2861a80436ec1c1d4000001c1d40c9dc0022c00aa216baa8c35008702037e000000037e001923857c4186a010dd106deb0000006deb030460008b002a2650142002a575b06230d4021ba40db18000000db18060301635061a80434ec1b380000001b3800bb8c0022c00a7116c9e0c350086870353200000035320161e800458014c9a80fc8014faad9ce186a010da3067fa00000067fa02ab30b55e30d4021b080cc18000000cc18051c2001160051a0b6d9861a80436801883c000001883c0945c0022c00a1bd407e400a4c96e808c350087170301780000030178124705e5a186a010fa405edc0000005edc025b40008b0026e85bdbe30d40226860baa0000000baa0052dc00116004c4aa03f2004f58a123e005572b874c61a80458a016b200000016b200af6032e10c35008ac802c058000002c05814918004580118c2e8ea186a0119890459e000000459e015020008b0021915d2be30d40246ec07c7a0000007c7a032201a49c61a80497a40d294000000d294034200022c006ddd40508007a1140d9c00927d74730c35009418015be00000015be00000068e2186a012ea2025a200000025a2000000008b00155c5cf0c30d4026de403aac0000003aac000000011600249eb9b7861a80514e404020000000402000000332d8c3500a3fd0044500000004450000006684186a0148da004370000000437000000cd6030d40292a60047a0000000454000001d98186a014af000077000000003f00000000890000c350140000186501f700030d502ae00061a50365000c355058a00186a5216b0030d4525b20061a85266700c3505)⟩
def wave34LRRLList : ℕ → Entry := fun _ => wave34LRRLPage0
def wave34LRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave34LRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x280a,0x5014)] :=
  cover _ wave34LRRLList wave34LRRLTree _ (by decide +kernel)
def wave34LRRRPage0 : Entry := .void
def wave34LRRRPage1 : Entry := .void
def wave34LRRRPage2 : Entry := .page
  ⟨⟨0,0x4650,0x6dcf,0x1e5c,0,0x300e,0,0x5031,0x9b39⟩,Move.read,
  (Bits.readTree 6 0xf03d005450f03d000000d40a2094a000002094a00000000c60249f0bf94101dc0944c11a4a0000011a4a065fd0cd3861a80397044ad58000004ad582712c3cf2186a010aa30f771000000f7710d794099b030d4020e5a1c392000001c3921e7d014ae461a80441c41dea0000001dea005c400022c00dbb94050800f425407e00124f96da88c35008a4b82fcf0000002fcf00366865d0186a011a7c0502a000000502a000010008b002ab95d89a30d40258b6075f200000075f2000000011600493ebae1c61a804f2bc0834000000083400000036370c35009f93007bc80000007bc8000006ef6186a01477c00c320000000658000000008b00061a50142000c35501f900186a5041e0030d4506f80061a8507ad00c3505)⟩
def wave34LRRRPage3 : Entry := .void
def wave34LRRRPage4 : Entry := .page
  ⟨⟨0,0x4650,0x4ebc,0x3129,0,0x160d,0x901,0x938c,0x8654⟩,Move.read,
  (Bits.readTree 7 0x151940000014e18000001d7c2503e0b18e1baec000001ba4e07474119f0c350054e98457380000045738474f85c6430d4020ca40a6ba000000a6ba0546a12ac861a80433580e0b8000000e0b80555c0022c00927d65390c35008aa80131b000000131b0000004a43186a01183801a5a0000001a5a000000008b00124f5936030d40234b001c280000001c28000001b288c35008dd3003aa80000003aa8000004b39186a011fdd0054000000002d7000000008b00030d5014100061a501f8000c355036600186a504d30030d4505890061a85063d00c3505)⟩
def wave34LRRRList : ℕ → Entry :=
  Bits.lookupD (wave34LRRRPage4)
    [wave34LRRRPage0,
     wave34LRRRPage1,
     wave34LRRRPage2,
     wave34LRRRPage3]
def wave34LRRRTree : Tree 4 :=
  (Bits.readTree 4 0x103080001800f4b8c00e0155d88a0000a001bc420001003c0f4)
theorem wave34LRRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x280a,0x5014)] :=
  cover _ wave34LRRRList wave34LRRRTree _ (by decide +kernel)
theorem wave34LRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRRR
theorem wave34LR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] := by
  refine Covers.join 3 0x280a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x280a)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRR
theorem wave34L : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LR
def wave34RLLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x1247b,7,0,0x8f0,0x8f17,0x475c,0x59c9⟩,Move.read,
  (Bits.readTree 8 0x186a002d34186a000000186a0000000c350020f80c350000000c35000000078b183cf057b8184e200000184e2000000008700f4245012c0124f85fbe30d401402030d400000030d40032d219e630d401fc4e2c852000002c8521afe21ac2186a0136f80d974000000d97405e1c098e861a804e21c2c3cc000002c3cc0ee3429d5186a0139fd0a101000000a10103a1a0008a0021915b7e061a804ebc81f79c000001f79c03d3432e7186a013c8f06a520000006a52000000008a001b7750140001e84502ac00249f5d89061a80519e015340000001534000000238e8c3500a57181cea8000001cea8000000045800927aeae0186a014da301e380000001e380000008d7a186a01500b010d30000000f680000008da1186a0152650089a00000007c8000000913b186a01551e0043100000001db000000008c0001865014400030d501fc00061a502b3000c355042000186a507ad0030d4508610061a85091400c3505)⟩
def wave34RLLPage1 : Entry := .page
  ⟨⟨1,0x4a38,0xb050,980,0,0x842,0xbf5,0x7445,0x5221⟩,Move.read,
  (Bits.readTree 7 0x22f300570a22f30000001a00000000bcdc4a158000004a158000000021c0493e16b5461a80236e4474dc00000474dc1388033e030d401e3e21ca7e000001ca7e09c4011cf0c35008ac886fc40000006fc405b830004500249f2f2fc30d402438213ebc0000013ebc0d82c109f461a80487d42277c000002277c1705423da0c350092fb03faa0000003faa02d26800458013d6280a100155cacdbc186a01211f05ec20000005ec2033240a9c030d402436409d5a0000009d5a0489800116004322b763861a804852c0fd68000000fd68063480022c007a11407e400927d6f848c350094910144180000014418000005edc186a01344d01bf10000001bf1000000008b00124f5bfbe30d4027e44025b200000025b20000017f7c61a80515d0032900000003290000000022c00249d6fbf0c3500a45f8045b00000003d280000060b4186a014c160060800000002bd000000008b00030d5014200061a502b0000c355041e00186a508670030d4509d20061a850a8600c3505)⟩
def wave34RLLList : ℕ → Entry :=
  Bits.lookupD (wave34RLLPage1)
    [wave34RLLPage0]
def wave34RLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002cd33)
theorem wave34RLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0x781e)] :=
  cover _ wave34RLLList wave34RLLTree _ (by decide +kernel)
def wave34RLRPage0 : Entry := .page
  ⟨⟨1,0,0x11490,0x1e2d,1,0x1f98,0x7159,0x9474,0x2a96⟩,Move.read,
  (Bits.readTree 8 0x3918819978c350000000c35000000066b874c98217e0c350000000c350000000004400927c2d5804ae805d1c0bfc6000000bfc60271007db8a68306aa888c4b8000008bd2800068597061a803d9dc5e1f4000005e1f43228c002240124f9729430d402371c188e800000188e8081e012578c35008d0d0452c000000452c007b40595a30d40235640df0e000000df0e0000000114003d08a028000493eb9470c350091a082c110000002c11000000712430d4025edc07b7a0000007b7a000000011400249ebbd60c35009ecc810fc80000010fc800000707430d4028d36020a200000020a2000001c108c3500a4238057080000004e080000053e4186a014d2a000020000000000000000008b0001865014100030d501f700061a502ad000c355041900186a5063a0030d4507a30061a85085700c3505)⟩
def wave34RLRPage1 : Entry := .page
  ⟨⟨1,0,0x10506,0x1bdf,0,0x5068,0x6737,0x796b,0x501e⟩,Move.read,
  (Bits.readTree 6 0x172500f7ac61a800000061a80000003b1ec1874061a800000061a8000000001e00493e17b4c1b254166d030d400000030d4009c401af18c35006a580aac4000000aac402f118688230d402012e2a320000002a32022db80011400927cb1a4461a80453343fd74000003fd742985c27420c35008c59066b600000066b603c390004580155cadca4186a01179407f0b0000007f0b017700d2d230d402399e0c304000000c3040037800116003d08a028400493eb9b4c61a804c1e80f7a8000000f7a80000033e28c3500a31480e8f8000000e8f8000006a06186a014f6e013fa0000000b02000000008b00061a50142000c35501f900186a504d50030d4506410061a8506f600c3505)⟩
def wave34RLRList : ℕ → Entry :=
  Bits.lookupD (wave34RLRPage1)
    [wave34RLRPage0]
def wave34RLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002cd33)
theorem wave34RLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x781e,0xa028)] :=
  cover _ wave34RLRList wave34RLRTree _ (by decide +kernel)
theorem wave34RL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RLR
def wave34RRLLLPage0 : Entry := .void
def wave34RRLLLPage1 : Entry := .page
  ⟨⟨0,0x4a38,0x92da,0xf97,16,0xc67,20,0x6d90,0x5fd4⟩,Move.read,
  (Bits.readTree 7 0x3f32405dd43f3240000020e9087d380000087d3800000003180927c2ec1027100554f88d0b8000008d0b82ee00700061a803bde0399d000000399d01388025cd186a0115250f7ef000000f7ef095b10b8b861a80468e02c930000002c9301edc40022800f425405000124f97ac2186a011f9107742000000774202efb0859430d40247260b9a8000000b9a803ade00116005572b3a3c61a804863c10d980000010d98003f82d1e8c350095d881ae10000001ae10000000045800f42280a100124fada1e186a013825029700000002970000000b41030d4027850038ae00000038ae000000011600249eb66c861a804fec003b980000003b98000002d258c3500a03d8038b800000038b8000005beb186a0143f30061a00000002ef000000008b00030d5014200061a501f9000c355036700186a506420030d4508630061a85091700c3505)⟩
def wave34RRLLLPage2 : Entry := .page
  ⟨⟨0,0x4650,0x8575,0x1412,0,0x20d8,0,0x54fe,0x7e63⟩,Move.read,
  (Bits.readTree 8 0x7d2f0073587d2f0000004efc11125000001112500000000630124f85b58027ed8513f8a52d800000a52d84538049e030d401e6aa2182000000218200f66c177a0c350085f907ad30000007ad306513873ca30d4021f0a1e3ac000001e3ac2073a10ab061a8043858365c000000365c0389a822e88c3500891b847d900000047d901c78800458019f0a80a1001b77280fc001e84a815700249f2c9e3186a0113b2083fb00000083fb02f0e0971c30d4022a6c0f146000000f146049ba00116005e9ab361c61a80458dc1b740000001b74006a8c28008c35008b43032bb80000032bb809930004580161fa80a10016e32d14c186a011a0505c050000005c0500ec30ada630d40237f20a384000000a38400e7200116004f58a0284005572b6ac461a8048d38111a800000111a80000033170c3500983001b5b0000001b5b0000000045800f42280a100124fae608186a013f2602a470000002a47000000cb3030d40286da03bbe0000003bbe000000011600249eb950861a8051c2803ee40000003ee40000032de8c3500a428803cb80000003cb800000680f186a014c1d006400000000320000000008b00030d5014200061a501f9000c355036700186a5091f0030d450caf0061a850d6400c3505)⟩
def wave34RRLLLPage3 : Entry := .page
  ⟨⟨0,0x4a38,0x74b4,0x403b,18,0x177e,0x65b0,0x7c68,0x8b27⟩,Move.read,
  (Bits.readTree 5 0x8b190000008b190000005e99401c4436dac0000036d7000000001e40493e170083632033f484318c000004318c13880370c61a6c32d4c2ed48000002ed480df1827d830d402283e0cca2000000cca20a6d414de0c35008ec7016b700000016b700000049b4186a012bef01de8000000101e000000008b000c355014100186a501f60030d4502aa0061a85035e00c3505)⟩
def wave34RRLLLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLLLPage3)
    [wave34RRLLLPage0,
     wave34RRLLLPage1,
     wave34RRLLLPage2]
def wave34RRLLLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a006d466006e0aaec440001000de21)
theorem wave34RRLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x6419)] :=
  cover _ wave34RRLLLList wave34RRLLLTree _ (by decide +kernel)
def wave34RRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x89ed,0xa9e,5,0x2cdf,90,0x6c27,0x84e2⟩,Move.read,
  (Bits.readTree 5 0x2008005c202008000000186a0040720cf83000000cf7f00000000790124f85de880000061cb88a960000008a960271005cc230d4021c781461e000001461e08fe41743861a8047eec1275c000001275c0613838d28c350098a801026000000102600000074ff186a014591018030000000c18000000008b000c355014200186a501f90030d4502af0061a85036400c3505)⟩
def wave34RRLLRLList : ℕ → Entry := fun _ => wave34RRLLRLPage0
def wave34RRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave34RRLLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] :=
  cover _ wave34RRLLRLList wave34RRLLRLTree _ (by decide +kernel)
def wave34RRLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0x9667,0xbc8,0,0x1090,0,0x685a,0x6448⟩,Move.read,
  (Bits.readTree 7 0x40390097c840390000003e28112b400000112b400000000620124f85f6f000000923e15876000001587609c400f578c35007ce5075430000007543027c08565030d40202502279a000002279a1891819fd8c35008af58694c800000694c846a08737230d402345618450000001845014c3400114006ddca0280007a12a03ec00927cb07c861a804751825c540000025c54125f0230e8c35008d8903c298000003c29815c7000458016e32cab6186a011cc7067aa00000067aa01eb80a05230d4023a900ab90000000ab9001c0000116004f58a0284005572b57d061a804834c11cbc0000011cbc019702cc98c3500993e01a240000001a240000000045800f42280a100124fadef9186a0137b402a3f0000002a3f000000bd7430d402868a03aa80000003aa8000000011600249eb79b061a80528d803d840000003d840000024638c3500a6280036c000000036c00000060a3186a014ef900679000000032a000000008b00030d5014200061a501f9000c355036700186a507b10030d450a880061a850b3c00c3505)⟩
def wave34RRLLRRLLList : ℕ → Entry := fun _ => wave34RRLLRRLLPage0
def wave34RRLLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave34RRLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x36a3),(0x6419,0x781e)] :=
  cover _ wave34RRLLRRLLList wave34RRLLRRLLTree _ (by decide +kernel)
def wave34RRLLRRLRLLPage0 : Entry := .page
  ⟨⟨0,0,0x7834,0x2734,28,0x5539,12,0x657b,0x8088⟩,Move.read,
  (Bits.readTree 5 0x2120e064e62120e000001d164477a400000477a4000000018c0493e16b930b3df0a7be14310000001431007ce008de830d401ed741305e000001305e067321a1c061a8049e3c1270c000001270c0429034278c3500a4ac8116380000011638000006af3186a0158d90184d0000000d03000000008b000c355014200186a501f90030d4502b00061a85036600c3505)⟩
def wave34RRLLRRLRLLList : ℕ → Entry := fun _ => wave34RRLLRRLRLLPage0
def wave34RRLLRRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave34RRLLRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLLList wave34RRLLRRLRLLTree _ (by decide +kernel)
def wave34RRLLRRLRLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x8b93,0x13ca,48,0x1795,125,0x6207,0x7063⟩,Move.read,
  (Bits.readTree 7 0x1f9c002cdc1f9c00000012f80447b800000447b8000000018c0493e166b80000016f582a174000002a1741248012e30c35007165093488000009348850428619030d40219d01e15a000001e15a143ac1e408c3500864087e4b0000007e4b08474042d8186a0116b90a669000000a6690621b0008b0036ee50141003d09501f700493e595f230d40232d410e460000010e4607fde13b7c61a80471a01c4e8000001c4e80b1cc0022c00b71969810c3500908f02f908000002f9080df60598c186a0120d80544100000054410141e0008b0027ac50142002ab95bd6430d4024e58081680000008168000001932461a804eb040d248000000d248000000022c007a114050800927d72620c3500a0d381410000000141000000064b0186a01442701b5f0000001b5f000000008b00124f5c86630d4028ffc01d080000001d0800000192fc61a805233401be00000001be0000003e70186a014dbe007470000000383000000008a00030d5014100061a501f8000c355036600186a507b00030d450a890061a850b3e00c3505)⟩
def wave34RRLLRRLRLRLPage1 : Entry := .page
  ⟨⟨0,0x4650,0x82c5,0x17f1,0,0x2335,2,0x52db,0x812e⟩,Move.read,
  (Bits.readTree 8 0xf98b00baf0f98b000000adec221c200000221c200000000c60249f0b8f20a9000992d146780000014678085030a4ec61a803c45c410e400000410e41f61033b4186a010dc30f5ad000000f5ad0d471081f830d4021da81ebec000001ebec20fda129b861a80437f436f4c0000036f4c3951426da0c350088fa84a948000004a9482461000458019f0a80a1001b77280fc801e84a815780249f2d253186a01133f0894a000000894a03ecb0a8aa30d40228b00fb9e000000fb9e0694400116005e9ab59ac61a80456c41cd4c000001cd4c0acec2c300c35008bd1833ee80000033ee80fc08004580161fa80a10016e32da12186a011a3e05b670000005b67016560be6830d4023c9e09c1e0000009c1e00fe400116004f58a0284005572b901461a80492a0102f000000102f00000035038c35009ec701a4e8000001a4e8000000045800f42280a100124fae9e1186a0142af028950000002895000000d38230d4028a64037a000000037a0000000011600249eba5ac61a805225403a440000003a440000035070c3500a48e00379800000037980000061c1186a014d6b007ec00000003d1000000008b00030d5014200061a501f9000c355036700186a5091f0030d450cb00061a850d6500c3505)⟩
def wave34RRLLRRLRLRLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLLRRLRLRLPage1)
    [wave34RRLLRRLRLRLPage0]
def wave34RRLLRRLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010038463)
theorem wave34RRLLRRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x493e0,0x4f5a1),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLRLList wave34RRLLRRLRLRLTree _ (by decide +kernel)
def wave34RRLLRRLRLRRPage0 : Entry := .page
  ⟨⟨0,0,0x7fd3,0x4888,11,0x4aa6,0x4543,0x5dc8,0x880c⟩,Move.read,
  (Bits.readTree 7 0x130bd00000130bd000000932c082c813363000001336000000000780124f8593903b61c2a5985754c000005754c1b5803c4030aa41c6aa1a330000001a3300000e11ff46159035b7c5262c000005262c608bc0022c0124f968d18c35007fb4073f780000073f78b60e859e7186a0107650884300000088430329e0008b002ab95c1cc30d4021d140c540000000c5400002619ee461a804615013e440000013e44000000022c007a114050800927d740c8c350093ea01db10000001db100000067ac186a01380e029680000002968000000008b00124f5ce1c30d402906802bf00000002bf00000019e5861a805368002acc0000002acc000003ddd186a0158440092900000004e8000000008a00030d5014100061a501f8000c355036600186a506420030d4507ae0061a85086400c3505)⟩
def wave34RRLLRRLRLRRList : ℕ → Entry := fun _ => wave34RRLLRRLRLRRPage0
def wave34RRLLRRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave34RRLLRRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x4f5a1,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLRRList wave34RRLLRRLRLRRTree _ (by decide +kernel)
theorem wave34RRLLRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x4f5a1 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 1 0x4f5a1 = ![(0xf14,0x1047),(0x493e0,0x4f5a1),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 1 0x4f5a1 = ![(0xf14,0x1047),(0x4f5a1,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLRR
theorem wave34RRLLRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLR
def wave34RRLLRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x7d21,0x2457,14,0x5f1f,6,0x5bed,0x8516⟩,Move.read,
  (Bits.readTree 5 0x2190a06f1c2190a0000019dcc491fc00000491fc000000018c0493e1673b0ba5e0b75313c3b0000013c3b06cfa09db230d401fa1c13d120000013d12075161c9d461a804a33c13470000001347007b4038f18c3500a14081147000000114700000074b3186a015b33018a20000000d0a000000008b000c355014200186a501f90030d4502b00061a85036600c3505)⟩
def wave34RRLLRRLRRList : ℕ → Entry := fun _ => wave34RRLLRRLRRPage0
def wave34RRLLRRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave34RRLLRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6e1b,0x781e)] :=
  cover _ wave34RRLLRRLRRList wave34RRLLRRLRRTree _ (by decide +kernel)
theorem wave34RRLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRR
theorem wave34RRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLR
def wave34RRLLRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x7b69,0x3e47,0,0x18d1,0x7135,0x833d,0x8a34⟩,Move.read,
  (Bits.readTree 6 0x46b640000046b6400000250c41bf1c49cd00000049cd000000001e00493e177103b2fc3155844b7c0000044b7c138802bca30d40197661a4e6000001a4e609c40196e186a0119af06aca0000006aca0674f0e50461a80475800c73c000000c73c0742432f30c3500945f80b1f0000000b1f000000689e186a01429b00f870000000855000000008b00061a50142000c35501f800186a502ad0030d4503620061a85041600c3505)⟩
def wave34RRLLRRRList : ℕ → Entry := fun _ => wave34RRLLRRRPage0
def wave34RRLLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave34RRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x55762,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] :=
  cover _ wave34RRLLRRRList wave34RRLLRRRTree _ (by decide +kernel)
theorem wave34RRLLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 1 0x55762 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 1 0x55762 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 1 0x55762 = ![(0xde2,0x1047),(0x55762,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRR
theorem wave34RRLLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xb7d,0xde2),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRR
theorem wave34RRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLR
def wave34RRLRLPage0 : Entry := .void
def wave34RRLRLPage1 : Entry := .page
  ⟨⟨0,0x2af8,0x6a03,0x23c4,0,0x37fb,0,0x721a,0x94f9⟩,Move.read,
  (Bits.readTree 7 0x1f300026f61f300000001fd80428200000042820000000018c0493e1608a0d8a10b248120590000012059069f80df5061a80368f0414c800000414c8218e03cfa186a010ae20f552000000f5520da0d09bc230d402101e1518a000001518a0aafc15bbc61a80425f8227f800000227f80762c2d1e0c3500863783a4d0000003a4d00553800458019f0a80a1001b77280fc801e84a815780249f2dab5186a0115460603c000000603c000000c5da30d4023bb40a6c4000000a6c40000000116005572b931061a804cdd011ac00000011ac000000325e8c3500a0d001ce28000001ce28000000045800f42280a100124fae4ba186a0145c602c3a0000002c3a000000c94830d4028de003ca00000003ca0000000011600249eb90f061a80524a00402000000040200000026ed8c3448a6e5803a480000003a4800000666d186a01500f0054f00000002d7000000008b00030d5014200061a501f9000c355036700186a506430030d4509d40061a850a8a00c3505)⟩
def wave34RRLRLPage2 : Entry := .void
def wave34RRLRLPage3 : Entry := .page
  ⟨⟨0,0x4650,0x4658,0x2ea8,0,0xceb,11,0x9619,0x8643⟩,Move.read,
  (Bits.readTree 8 0x2a5200000027fcc0000027143a68c1d8a436488000003630c0e38023302fef216ad20ebc6000000ebc60bfc01c78186a00ea3c0814a000000814a10c3108b3461a8040a44112900000011290116742a2b186a0105d9033f800000033f80008a0b65461a804253c0b67c000000b67c0000000228006ddd40500007a11407d800927d7157186a010d9f027a000000027a0000000db7861a804437c08950000000895000000002280055717cff186a0114ce018940000001894000000008a00124f5f51461a804648c048a400000048a4000003d2c186a0119b400c540000000c54000000008a0009275f54861a8046b7c024a400000024a4000003d43186a011af70062c000000062c000000008a0004935f47061a8046e4000c8c0000000c8c000003daf186a011e260025a0000000144000000008a0001865014000030d502ac00061a50418000c355063a00186a509110030d4509c60061a850a7a00c3505)⟩
def wave34RRLRLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLRLPage3)
    [wave34RRLRLPage0,
     wave34RRLRLPage1,
     wave34RRLRLPage2]
def wave34RRLRLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a007a5c6006e0aaec440001000de21)
theorem wave34RRLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x6419)] :=
  cover _ wave34RRLRLList wave34RRLRLTree _ (by decide +kernel)
def wave34RRLRRPage0 : Entry := .void
def wave34RRLRRPage1 : Entry := .page
  ⟨⟨1,0,0x7794,0x2872,0,0x5d99,0,0x54f5,0x907f⟩,Move.read,
  (Bits.readTree 6 0x10982022b910982000000854111f1d0000011f1d00000000640124f85bbd830bdc2a2dc55c800000055c802260c31060c3500613589aa58000009aa58550106d0f186a00efc111c660000011c6611adf0e84c30d40213801042200000104220730000116007a12a028400927cbd32061a8046c5c1a850000001a8500c4b03a240c35008f3302cf40000002cf4012fe8004580155caf3bf186a01251e041ff00000041ff008cc0e6e430d40260620678000000067800000000116003d08a028400493ebc22c61a804f23c08a040000008a040000038940c35009f49008520000000852000000741b186a01497300ce200000006cb000000008b00061a50142000c35501f900186a504d50030d4506fa0061a8507b000c3505)⟩
def wave34RRLRRPage2 : Entry := .void
def wave34RRLRRPage3 : Entry := .page
  ⟨⟨0,0x4650,0x499d,0x2b1a,0,0x1102,0,0x8ee1,0x8c3b⟩,Move.read,
  (Bits.readTree 9 0x94f40000009092000000be9d006ff09878000000954300000000780124f859ef12694064ae0bd20000000bd20030a00b588c16f059b503dc50000003dc5038ee845e630d401e6920f568000000f5681de2816b80c350080fa82362800000236282a5806d4830d4020b3e0665000000066500005e1dab0c35008475816e200000016e20000200045000dbba80a0000f42280fb00124fac20d186a01094f023420000002342000000847230d4023a6a03a5e0000003a5e00000108d461a804766005e5c0000005e5c000000022c003d094050800493d61160c35008eef808f380000008f38000004218186a011e3e00c210000000c21000000008b000927583c030d4023ee000c7e0000000c7e000001085061a8047ea000c4c0000000c4c0000021180c35008fdd800c300000000c3000000429f186a0120ef0013d00000000a9000000008b0000c350142000186501f900030d502b000061a5041e000c355064300186a5091b0030d4509d00061a850a8400c3505)⟩
def wave34RRLRRList : ℕ → Entry :=
  Bits.lookupD (wave34RRLRRPage3)
    [wave34RRLRRPage0,
     wave34RRLRRPage1,
     wave34RRLRRPage2]
def wave34RRLRRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a007a5c6006e0aaec440001000de21)
theorem wave34RRLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x6419,0x781e)] :=
  cover _ wave34RRLRRList wave34RRLRRTree _ (by decide +kernel)
theorem wave34RRLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLRR
theorem wave34RRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLR
def wave34RRRPage0 : Entry := .page
  ⟨⟨1,0,0x76e1,0x18b4,0,0x668d,0,0x5213,0x9b22⟩,Move.read,
  (Bits.readTree 5 0x107440336f10744000000c4fa2354e000002354e00000000c60249f0b387842bb8609f09af18000009af1837c8051721869f0d8ed0a5e3000000a5e3000a50b62a30d402223611cfc0000011cfc073d00011600927cbd51c61a804927c129d000000129d00516038d40c34c8a383012e980000012e98000007735186a015bf3016f50000000cbf000000008b000c355014200186a501f90030d4503670061a85041d00c3505)⟩
def wave34RRRPage1 : Entry := .void
def wave34RRRList : ℕ → Entry :=
  Bits.lookupD (wave34RRRPage1)
    [wave34RRRPage0]
def wave34RRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010039e93)
theorem wave34RRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x781e,0xa028)] :=
  cover _ wave34RRRList wave34RRRTree _ (by decide +kernel)
theorem wave34RR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRR
theorem wave34R : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RR
theorem wave34 : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] := by
  refine Covers.join 3 0x5014 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34R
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
namespace Glacier
open Bay.Slate (Span)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}
namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.69 ≤ quad δ := by unfold quad; linarith only [s.ld]
lemma lt : 1.59 ≤ tilt δ := by unfold tilt; linarith only [s.ud]
end SpanPrice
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
namespace Tundra
open Glacier
open Bay.Slate (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}
variable {N : SimpleGraph V} {H : ℕ}
open Gale.Soar (Covers Ready sufficient)
def Four : Prop := Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x4074),(0,0xa028)]
end Tundra
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Gale.Soar
open Bits
def wave14LLLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xc6d8,0x66fd,0xf8a0,2,0,0x6c9a,0x1d9b⟩,Move.read,
  (Bits.readTree 5 0x5156813968c350000000c35000000050e58170c861a800000061a8000000001e40493e1791869f062901735b000001735b000000eb8598342e9a0617ac00000617ac12418002180249f1661461a803c7a850348000005034808a503f9461a804502c347f400000347f400000002200124f974ba30d40244d2108a800000108a8000001b6c8c3500908f81e580000001e580000004658186a01432b027560000000974000000008b000c355014100186a501f60030d45035e0061a8504be00c3505)⟩
def wave14LLLList : ℕ → Entry := fun _ => wave14LLLPage0
def wave14LLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14LLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0,0x280a)] :=
  cover _ wave14LLLList wave14LLLTree _ (by decide +kernel)
def wave14LLRLPage0 : Entry := .page
  ⟨⟨0,0,0x13bb5,753,9,82,0x1d9b,0x7e63,0x1037⟩,Move.read,
  (Bits.readTree 5 0x444230d400000030d400000016400000084ee30d400000030d40000001002c8c193a85f4f8000005f4f800000001fc03d091404bc0493e1740000001cfb461a800000061a80000002ac000002944461a800000061a8000000002100249f160000000364a061a800000061a800d0a42c461a803da345153000000515300e7b435186a0112250d143000000d1430000000082003d095013200493e5c3500901b8541b000000541b00000061a804a61c1e610000001e61000000001e400927d70d402632008d860000008d8600000186a0142ae0445a000000221a0000000079000c355011e00186a502680030d4504760061a8505d600c3505)⟩
def wave14LLRLList : ℕ → Entry := fun _ => wave14LLRLPage0
def wave14LLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14LLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x2cd3),(0x280a,0x5014)] :=
  cover _ wave14LLRLList wave14LLRLTree _ (by decide +kernel)
def wave14LLRRLPage0 : Entry := .page
  ⟨⟨0,0,0x10f45,735,0x17a9,0x4a04,0,0x4727,0x30ee⟩,Move.read,
  (Bits.readTree 4 0x545186a000000186a0000000ec4248e01376461940000006194000000002180493e1655b820e5c5f9d400a9c5f9d4000003ad60000015eca30d400000030d4009c40001120124f8b1ee8c35008022887338000008733808c88582430d4023a261987e000001987e000000011400927cb4ae0c350094fd83d6b8000003d6b80000055f8186a0155ed02ab0000000194c000000008b00186a501410030d4502ad0061a85040600c3505)⟩
def wave14LLRRLPage1 : Entry := .page
  ⟨⟨0,0x4650,0x100fb,0x210e,0xa228,0x5fb,0,0x4421,0x2a5d⟩,Move.read,
  (Bits.readTree 8 0x30d4005b5c30d400000030d4000000186a004b5d186a000000186a0000000c5230d400e0fc30d400000030d40000000010e01e848a02580249f0b52430d4014b2430d400000030d400292c11ac186a00cdaa186a000000186a0069a30008900927c5887c61a803f85861a800000061a801bbcc28f8186a010c0f186a000000186a00b5180008a0055735cc4061a80456a46158400000615842a45c359f186a0112e813fb80000013fb8063680008a0046305e6e061a804763847ac40000047ac4179943d06186a011f1810afa0000010afa0545f0fb5c61a80482b03de94000003de94128840022800fa3d40500010059407d8010c8d60538c350090338696600000069660143104308186a0123680c176000000c1760115d0008b003b8258a7c30d40249ce16666000001666600046001160073f6b274c61a804a5c028e7c0000028e7c000000022c00dbb940ac000f425418f80124f96b1f0c35009dc60381500000038150000006581186a01405903027000000302700000082a4186a01574001b310000000622000000008c000c355014300186a501fa0030d4509d00061a850b3900c3505)⟩
def wave14LLRRLList : ℕ → Entry :=
  Bits.lookupD (wave14LLRRLPage1)
    [wave14LLRRLPage0]
def wave14LLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)
theorem wave14LLRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x280a,0x3c0f)] :=
  cover _ wave14LLRRLList wave14LLRRLTree _ (by decide +kernel)
def wave14LLRRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x119bc,0,0x9215,0x7ce,0,0x4307,0x2cf6⟩,Move.read,
  (Bits.readTree 4 0x1005461a800000061a80000002f6000000300a0c350000000c350000000004380927c2f9180000065a38c350000000c350025d7850140000020bf230d400000030d40175261ebb80000092bf8632b000000632b003688004500249f2cb760000013af60646e000000646e00000086a900000151fb02ce2000000144f000000008c00186a501430030d4502af0061a85036300c3505)⟩
def wave14LLRRRLList : ℕ → Entry := fun _ => wave14LLRRRLPage0
def wave14LLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14LLRRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] :=
  cover _ wave14LLRRRLList wave14LLRRRLTree _ (by decide +kernel)
def wave14LLRRRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x11e8b,0,0x3f70,982,1,0x71a3,0x1d88⟩,Move.read,
  (Bits.readTree 7 0xb60061a800000061a80000003d80000006006186a000000186a000000000860124f8584300000087fe186a000000186a00048b0e30000000bbf1186a000000186a004a520008800927c5d5c000000772a0c350000000c350041700512c0000021bbe30d400000030d40137b016d78000008c6289aa08000009aa083bdd00045002191ae6e60000023eee2129a000002129a0c4a61b50000000911986fd00000006fd00259e80045001cfdaf43a00000248e017d900000017d90071361f48800000947404b0b0000004b0b00000000450019f0a80a0001b7728156001e84a820c00249f2c28800000128e2079380000007938000000b36c000002534009fa80000009fa8000000011600493eb644c000004cbac0affc000000affc000002c9c0000009d2f00b358000000b1e80000060c1000001457e00fc60000000509000000008b00061a50142000c35501f900186a503670030d4508600061a8509c800c3505)⟩
def wave14LLRRRRLList : ℕ → Entry := fun _ => wave14LLRRRRLPage0
def wave14LLRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14LLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x3018),(0x3c0f,0x5014)] :=
  cover _ wave14LLRRRRLList wave14LLRRRRLTree _ (by decide +kernel)
def wave14LLRRRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x1128a,0,0x7c32,0x6b4,0,0x140d,0x37d0⟩,Move.read,
  (Bits.readTree 10 0xbae061a800000061a80000003b7000000595f186a000000186a0000000e40000000ebf830d400000030d40000000010e01e848a02720249f0b6e80000014f7030d400000030d400000013d0000000ef77186a000000186a0042890008900927c58fe80000044d3461a800000061a80172d02b390000011b4a186a000000186a006a0a0bfcc00000487b8619dc00000619dc1e23000228013d61405000155cd7505000001254b1636b000001636b06c350de90000004a3184efb0000004efb01491c394900000129051365a000001365a058a00008a0044a9501400046305eb1c000004a65c4a9cc000004a9cc14be43b8b00000129d11252e000001252e050810efd0000004a97447b380000047b381357c002280107f54050001097d7c7c0000012ae810f420000010f4203aa00f40c000004adc84183400000418340ba64002280104e97d800000012bae0fd9b000000fd9b023b80f850000004b2f83d5b0000003d5b0061dc002280101dd4050001036540ab00106717eb70000012f140e2cc000000e2cc006010809c0000025e1a1ad8c000001ad8c000e200116007d1ea028200802ca0c76008646b0970000004daf42e9d8000002e9d80000022c48000009e790547a800000547a8000000045801b77280a1001e84a84e580249f2d6290000014c1306d640000006d6400000084a30000014c4602882000000288200000084e9000001568b0144e000000144e0000008a27000001618500b1700000003dd000000008c00061a50144000c35501fc00186a502b30030d450ecc0061a85103500c3505)⟩
def wave14LLRRRRRPage1 : Entry := .page
  ⟨⟨0,0x4a38,0x11e53,0,0x7b28,0xaad,0,0x606d,0x2e80⟩,Move.read,
  (Bits.readTree 7 0x1308061a800000061a80000002ae00000030608c350000000c3500000006840000003cf90c350000000c3500000000044007a122809d80927c2d1b4000002b83c61a800000061a8006b5820cb000000e630186a000000186a008a890008a00927c5e6680000042d3061a800000061a802d90c22e80000008ced0c350000000c35005f3a80045802ab9ad58d000001221f166c400000166c40979f0bcf60000024ad0274240000027424104d818e140000049c3c498a800000498a81f4900022c01005940508010c8d747f000000968a85fd58000005fd581acc0762a00000130d90973a000000973a000000008b0036ee50142003d095036700493e5872f0000013b9d0603c000000603c0000008e0c000001416d027f800000027f800000091090000014ea901a9f0000000b8d000000008c000c355014400186a501fc0030d4506fc0061a85086700c3505)⟩
def wave14LLRRRRRList : ℕ → Entry :=
  Bits.lookupD (wave14LLRRRRRPage1)
    [wave14LLRRRRRPage0]
def wave14LLRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010341fc2)
theorem wave14LLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x3c0f,0x5014)] :=
  cover _ wave14LLRRRRRList wave14LLRRRRRTree _ (by decide +kernel)
theorem wave14LLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] := by
  refine Covers.join 2 0x3018 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] 2 0x3018 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x3018),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] 2 0x3018 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLRRRRR
theorem wave14LLRRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] 0 0xde2 = ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLRRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] 0 0xde2 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLRRRR
theorem wave14LLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x280a,0x5014)] := by
  refine Covers.join 3 0x3c0f ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x280a,0x5014)] 3 0x3c0f = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x280a,0x3c0f)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x280a,0x5014)] 3 0x3c0f = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLRRR
theorem wave14LLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x280a,0x5014)] := by
  refine Covers.join 2 0x2cd3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x280a,0x5014)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x2cd3),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x280a,0x5014)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLRR
theorem wave14LL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0,0x5014)] := by
  refine Covers.join 3 0x280a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0,0x280a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LLR
def wave14LRLPage0 : Entry := .page
  ⟨⟨0,0,0xa412,0x7566,0xfb37,0x4a6c,0,0x46cc,0x392e⟩,Move.read,
  (Bits.readTree 5 0x4ae9403a0061a800000061a8000000269100aacc30d400000030d4000000000f20249f0b424155e607d9217e980000017e9800f2d0ee88b4e705b4f0c350000000c35002e898004480493e2d19430d401fd3820a440000020a44011461ad40c3500880c8602d800000602d800000004500249f2cc72186a01282a074c900000074c9000000cc28c3500af97021a780000021a78000005fb8186a0169e2016c60000000af9000000008b000c355014000186a501f70030d4503630061a8504cd00c3505)⟩
def wave14LRLPage1 : Entry := .void
def wave14LRLList : ℕ → Entry :=
  Bits.lookupD (wave14LRLPage1)
    [wave14LRLPage0]
def wave14LRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010039e93)
theorem wave14LRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0,0x280a)] :=
  cover _ wave14LRLList wave14LRLTree _ (by decide +kernel)
def wave14LRRLLPage0 : Entry := .void
def wave14LRRLLPage1 : Entry := .page
  ⟨⟨0,0,0xbd91,0x5a0c,0x8b4b,0x38dd,0,0x53ab,0x37dc⟩,Move.read,
  (Bits.readTree 6 0x74168164a8c350000000c350000000424441523461a800000061a80000003fb8483cc17c6061a800000061a80000000022003d091404b40493e1621023a2413a4030d400000030d400218416ff147b50a64d186a000000186a0032000ccf0b6d8861e70c350000000c350019a500044803d092809f00493e2fbf461a8035b3061a800000061a8013ad03dc030d401fa522813000000281300853a0011200aae6b0be0c35008a6c0702e000000702e0000004da630d40240061768e000001768e0000000114007a12a028000927cb75f0c3500952984a570000004a570000007b1630d4025dc00d4aa000000d4aa000000011400493eb2dbc6121c4f6800e0a8000000e0a80000025f48c3500a39580dc20000000dc2000000545c186a01576101168000000070b000000008b00061a50142000c35501f900186a503650030d45063b0061a85085a00c3505)⟩
def wave14LRRLLPage2 : Entry := .page
  ⟨⟨0,0,0x95a3,0x7b48,0xc655,0x4504,0,0x5925,0x43fb⟩,Move.read,
  (Bits.readTree 5 0x3f3980870861a800000061a800000022d260989030d400000030d4000000101c1288805b70186a000000186a0000000008900f4245012e0124f85afb8991284a490c350000000c3500125486b2455ab0287d8617e400000617e40eac020de172010c017186a000000186a003a8f0008a007a125013f00927c59e7861a8035b9461a800000061a80132f0282f186a010170100620000010062000000008a0055735b45861a8043f5c3470800000347080000034fe186a01197f0afb0000000afb0000000008a003d095014000493e5ffc86132c493241cdd8000001cdd8000002c0f8c03f0a1ef81b2a0000001b2a000000623b186a015b8e01e200000000bed000000008b000c355014200186a501f80030d4504d00061a8506f000c3505)⟩
def wave14LRRLLList : ℕ → Entry :=
  Bits.lookupD (wave14LRRLLPage2)
    [wave14LRRLLPage0,
     wave14LRRLLPage1]
def wave14LRRLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a006d4660001000de21)
theorem wave14LRRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x280a,0x3c0f)] :=
  cover _ wave14LRRLLList wave14LRRLLTree _ (by decide +kernel)
def wave14LRRLRLPage0 : Entry := .void
def wave14LRRLRLList : ℕ → Entry := fun _ => wave14LRRLRLPage0
def wave14LRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14LRRLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] :=
  cover _ wave14LRRLRLList wave14LRRLRLTree _ (by decide +kernel)
def wave14LRRLRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x107e9,0x9b2,0x8469,0xbea,0,0x48ef,0x351d⟩,Move.read,
  (Bits.readTree 6 0x1405003e1f186a000000186a0000000c350028500c33c000000c33c0000005098c35003b628c350000000c3500000000044007a122809680927c2ffa0c350059290c350000000c350000000690c61a803c3bc61a800000061a800f928002240249f16eb8186a0116581869f000001869f058f70df0061a8047820619f000000619f0199143d1e186a0123ae149ac00000149ac050d20008a004f5850140005573587a030d4025bc01a77a000001a77a0000014f2061a804f49c2aa68000002aa68000000022c00f425405080124f9750f0c3500a1120343e000000343e00000074be186a014a2602e9f0000002e9f0000008bed186a015c7c016d600000008d5000000008c000c355014300186a501fa0030d45058a0061a8506f300c3505)⟩
def wave14LRRLRRLPage1 : Entry := .page
  ⟨⟨0,0x4a38,0xeb01,0x29f4,0xa149,0x1e48,0,0x54e3,0x3ceb⟩,Move.read,
  (Bits.readTree 5 0x916a822b60c350000000c35000000061a801cd0861a800000061a8000000001e40493e16df630d401592430d400000030d4002f6c10f50c35006a9f8c350000000c35003e398004500493e2f62230d40216c430d400000030d401125a1186c61a804638c60cd00000060cd02a5840022c0155cd69e38c350090b387393800000739381f81865c4186a0121cf08c4a0000008c4a000000008b003d095014200493e580de186a012feb05fa60000005fa60000008d0e186a01374c02ac50000002ac50000009060186a014862014bc00000009a5000000008c000c355014400186a501fc0030d4504d70061a85064200c3505)⟩
def wave14LRRLRRLPage2 : Entry := .page
  ⟨⟨0,0x4a38,0xfb6e,0,0x529b,0x11f4,0,0x5059,0x3b17⟩,Move.read,
  (Bits.readTree 9 0xcaf0c14d800000c14d80000051a00000035560c350000000c350000000004400927c2d05c000002a4a861a800000061a8007d403e64000001b7c830d400000030d400d7c2001120124f8bb2100000084b58c350000000c350051b80417000000117991862e000001862e0aefc0008b00557359e04000002339a2c164000002c1641289e146080000044d5449c200000049c1c1a57c2a678000008e72898ff80000098ff83e3980045802254a80a10023182d6ab0000011daa114a700000114a706b060b2080000023d64224de00000224de0d700168c0000004821c41f980000041f981971c0022c010365405080106716da1000000904a87efc8000007efc8300885c6600000121570f375000000f375059da0008b003f525bb3a00000244cc1d466000001d4660a90c17b240000048b54381040000038104139800022c00f7314050800fa3d40ac001005941354010c8d700200000091e286a610000006a61023630614e00000124900cc6f000000cc6f041a40008b003c455c53a0000024aac1687c000001687c0516c00116007704b9730000004a0f4267400000026740000000022c00e7ed74940000009259045f500000045f50000100045801b77281b3801e84a854680249f2fb130000013bbc05bcf0000005bcf00000087f900000140af0267b000000267b00000088c300000146f70124100000012410000008abb0000014ede00aad00000004ca000000008c00061a50144000c35501fc00186a502b30030d450ed90061a85104300c3505)⟩
def wave14LRRLRRLList : ℕ → Entry :=
  Bits.lookupD (wave14LRRLRRLPage2)
    [wave14LRRLRRLPage0,
     wave14LRRLRRLPage1]
def wave14LRRLRRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a008c22800010341fc2)
theorem wave14LRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x3c0f,0x5014)] :=
  cover _ wave14LRRLRRLList wave14LRRLRRLTree _ (by decide +kernel)
def wave14LRRLRRRPage0 : Entry := .page
  ⟨⟨0,0x4650,0x10391,0,0x57ec,0x375d,0,0x3e98,0x44e9⟩,Move.read,
  (Bits.readTree 7 0x114ac61a800000061a800000035398c350000000c3500000006234000001bda061a800000061a80000000022403d091404600493e160e4000000a5f6186a000000186a0012440be000000037c8061a800000061a8019ad0002280249f165de000000819b0c350000000c350054b40589100000108bb186a000000186a00b4ef0c1940000021fae2a374000002a374114da00116009eb0a028400aae6ba67c00000449644781800000478181b4c4373f0000008a7407e7b8000007e7b82dda800458023182f3f20000011a550bde1000000bde10273e0008b0043235805d0000012762095340000009534000000008c003d09502b100493e5a148000001330a057320000005732000000aae80000013aa90265e000000265e000000b8d40000014e6e0151800000004b0000000008c000c355014400186a501fc0030d4506fe0061a85086a00c3505)⟩
def wave14LRRLRRRList : ℕ → Entry := fun _ => wave14LRRLRRRPage0
def wave14LRRLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14LRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x3c0f,0x5014)] :=
  cover _ wave14LRRLRRRList wave14LRRLRRRTree _ (by decide +kernel)
theorem wave14LRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] 2 0x36a3 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] 2 0x36a3 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRRLRRR
theorem wave14LRRLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] 0 0xde2 = ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] 0 0xde2 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRRLRR
theorem wave14LRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x280a,0x5014)] := by
  refine Covers.join 3 0x3c0f ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x280a,0x5014)] 3 0x3c0f = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x280a,0x3c0f)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x280a,0x5014)] 3 0x3c0f = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRRLR
def wave14LRRRPage0 : Entry := .void
def wave14LRRRPage1 : Entry := .void
def wave14LRRRPage2 : Entry := .page
  ⟨⟨0,0x4650,0xe2f6,0x527,0x49ba,0x543d,0,0x351c,0x5cf7⟩,Move.read,
  (Bits.readTree 7 0xaccc61a800000061a800000036e861a801ce1861a800000061a8000000002200493e1789830d40163a230d400000030d4001e501da30c350070fb0c350000000c350030a20004500493e2db8e186a010459186a000000186a009a440d55230d40210962c686000002c6861062c1ce8461a8042a9c4e08c000004e08c1954c3c1c0c35008637881cb80000081cb822db80045802625a80a10027ac280fc802ab9afccc186a01149c0b41d000000b41d0071f09489186a01254e090010000009001000000008c003d095014300493e5b381186a01357e0589900000058990000009af8186a014445028b600000028b6000000ce4f186a015664016dd000000038e000000008c000c355014400186a501fc0030d4506470061a8507b200c3505)⟩
def wave14LRRRPage3 : Entry := .void
def wave14LRRRList : ℕ → Entry :=
  Bits.lookupD (wave14LRRRPage3)
    [wave14LRRRPage0,
     wave14LRRRPage1,
     wave14LRRRPage2]
def wave14LRRRTree : Tree 4 :=
  (Bits.readTree 3 0x3080001800f4b8e0000a001bc420001003c0f4)
theorem wave14LRRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x39e9,0x4074),(0x280a,0x5014)] :=
  cover _ wave14LRRRList wave14LRRRTree _ (by decide +kernel)
theorem wave14LRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x280a,0x5014)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x39e9,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRRR
theorem wave14LR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0,0x5014)] := by
  refine Covers.join 3 0x280a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0,0x280a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LRR
theorem wave14L : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0,0x5014)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14LR
def wave14RLLLPage0 : Entry := .page
  ⟨⟨0,0,0x12b42,404,2,4,0x1118,0x8889,0xf54⟩,Move.read,
  (Bits.readTree 6 0x185a0186a0185a0000000bc0000003a6b186a000000186a000000000840124f858480000033c78c350000000c3500000007a80000051050c1028c3500c102805e00004200493e2c540000034e6061a800000061a8010cd82a230d401f00a277c800000277c80815a142186a010e3b0f931000000f931027f00968c35008c55067c300000067c300da480042801b772809b001e84a80f380249f2c9861a80489ec2906000000290600000027e30d402505a11ec00000011ec0000000010a005572bb8186a012bc20805c000000805c000000e60c35009808031d680000031d68000000042800f422809b00124faf3061a804df940f980000000f98000000231186a014cd704493000000219e0000000086000c355013700186a503fb0030d4506bf0061a85082000c3505)⟩
def wave14RLLLList : ℕ → Entry := fun _ => wave14RLLLPage0
def wave14RLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x2cd3),(0x5014,0x781e)] :=
  cover _ wave14RLLLList wave14RLLLTree _ (by decide +kernel)
def wave14RLLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x119cc,0,0x849f,0x7b1,0,0x38dc,0x2ebe⟩,Move.read,
  (Bits.readTree 5 0x7f9430d400000030d4000000155c000001828061a800000061a80000000021c0493e1796c0000031df061a800000061a8012d102655000001038e186a000000186a00aa6b0e7b800000489ec3ffa8000003ffa816b1823ec80000094408547e800000547e80a8500045801e84a80a080249f2dd3000000136f0067ab00000067ab00000087780000014e22027f500000010ac000000008c00186a501430030d4503660061a85041a00c3505)⟩
def wave14RLLRLLList : ℕ → Entry := fun _ => wave14RLLRLLPage0
def wave14RLLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] :=
  cover _ wave14RLLRLLList wave14RLLRLLTree _ (by decide +kernel)
def wave14RLLRLRLPage0 : Entry := .page
  ⟨⟨0,0,0x1458c,63,0xea0,572,0xc83,0x6e81,0x917⟩,Move.read,
  (Bits.readTree 5 0x1fb030d400000030d40000001ac0000004c1c186a000000186a000000000850124f859186a0088af1743c000001743c000000a08000001660030d400000030d40022b00010e0124f8b1b4000001d83430d400000030d4008cf019ca30d4022762211ca00000211ca0407c101c186a0123750c7ff000000c7ff0000000089003d095013d00493e5a450c350096e604ea58000004ea5800000635061a804cd841bacc000001bacc000000022400927d6ff430d40273ac07b860000007b86000001883186a0148db02f3c00000019430000000089000c355013e00186a502a80030d4504c50061a85062400c3505)⟩
def wave14RLLRLRLPage1 : Entry := .page
  ⟨⟨0,0x2af8,0x11a34,0,0x3936,0x4a9,131,0x74fb,0x1f98⟩,Move.read,
  (Bits.readTree 8 0x1fe230d400000030d400000011b80000015fcc61a800000061a80000000021c0493e167f80000023db061a800000061a8002b10218000000185b030d400000030d400959e001120124f8bf4a000000f88d186a000000186a0083cb0bb180000045bc461a800000061a802b754349c000001226c137100000013710079840008a0043235ead80000049538433a000000433a0193043e3400000126d90f92a000000f92a05a8d0fff0000004a0b439198000003919813b580022800e1d14050000e7ed60eb00000094a206800800000680082151843dc0000012aa40bf7a000000bf7a038fd0008b00356758ba6000002554a142da00000142da04600001160067c2a03f2006ddca0836007a12a0b0e00927cb29a4000004ac241ea20000001ea20000002aa18000009516834518000003451800000004580155cad9e50000012e8b04e490000004e49000000008b00249f5b2c00000026de60553000000055300000016794000004ed600569000000053fc000002d3a0000009f64806ee00000005d40000005ba4000001422f00756000000033e000000008b00030d5014200061a501f9000c35502b000186a504d50030d450b3d0061a850ca600c3505)⟩
def wave14RLLRLRLList : ℕ → Entry :=
  Bits.lookupD (wave14RLLRLRLPage1)
    [wave14RLLRLRLPage0]
def wave14RLLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010341fc2)
theorem wave14RLLRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x3018),(0x5014,0x6419)] :=
  cover _ wave14RLLRLRLList wave14RLLRLRLTree _ (by decide +kernel)
def wave14RLLRLRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x1213d,0,0x43ec,0x583,0,0x6be7,0x1bfb⟩,Move.read,
  (Bits.readTree 7 0xcd9c61a800000061a800000023b00000034f68c350000000c350000000004380927c2d788000004e3b0c350000000c3500011c848d8000003399861a800000061a800fa84002240249f16176000000fae6186a000000186a005a060a44c00000448a461a800000061a801dd38002280155cd72870000012259133310000013331056c40e034000004997c41bec0000041bec106a83b1e00000128fc0de26000000de2602b760008a004016501400043235fab8000004b05829f580000029f58000002302000000963a049b980000049b98000000045801b77280a0801e84a81b180249f2cf5d0000012e5d078970000007897000000b9da00000265be0a282000000a282000000011600493eb71bc000004f3b40b064000000b064000002e59000000a1a580c340000000b858000005e780000014c8800d910000000613000000008b00061a50142000c35501f900186a503670030d4508620061a8509cb00c3505)⟩
def wave14RLLRLRRLList : ℕ → Entry := fun _ => wave14RLLRLRRLPage0
def wave14RLLRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x5014,0x6419)] :=
  cover _ wave14RLLRLRRLList wave14RLLRLRRLTree _ (by decide +kernel)
def wave14RLLRLRRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x10e40,0,0x70c7,0x12bd,0,0x507b,0x3b91⟩,Move.read,
  (Bits.readTree 5 0x23e98c350000000c35000000077f1182bc00000182bc00000000630124f85a0680000066f18c350000000c35002a8186694000002290630d400000030d4016064127a8000004a42c401e400000401e416a502d6080000098388526480000052648087700045801e84a80a100249f2e2e00000013fff05ccf0000005ccf00000091580000015536038a70000001998000000008c00186a501430030d4503670061a85041c00c3505)⟩
def wave14RLLRLRRRLPage1 : Entry := .page
  ⟨⟨0,0x4650,0x11ba7,0,0x6f22,0xae8,0,0x5d35,0x3084⟩,Move.read,
  (Bits.readTree 7 0x131cc61a800000061a80000002bc000000302c8c350000000c35000000060b0000003dd08c350000000c3500000000044007a122809d80927c2ca50000002b05861a800000061a80051583b46000001c7f630d400000030d400e9ee001120124f8b9f280000083d20c350000000c350053a707ea8000002373430d400000030d40177620011400aae6b37bc0000048bec61a380000061a382c5482b48000000939a0a98a000000a98a0459985ad80000012a3b11c8e0000011c8e06e7e0008b004016501420043235bf74000002597a1f0a0000001f0a00b8b0194c0000004c01834b280000034b2811c900022c00e7ed75b60000009a1b84a830000004a830085280045801b77280fc801e84a820f00249f2fab30000013cb30604d000000604d000000887f00000141c00285e000000285e0000008b780000014f63019ba0000000b52000000008c000c355014400186a501fb0030d4507b10061a85091b00c3505)⟩
def wave14RLLRLRRRLPage2 : Entry := .page
  ⟨⟨0,0x2af8,0x106a0,0,0x1c24,0x4d0,0,0x7532,0x2140⟩,Move.read,
  (Bits.readTree 9 0x2e7ac30d402e7ac000001154000000b96061a800000061a80000000021c0493e16ab0000001c3b861a800000061a80042e8251e000001688a30d400000030d400b8e6001120124f8b17900000077f40c350000000c35004f7806a440000022ae22fc60000002fc60166d01d750000008d8d8a2f2000000a2f204b9b07bb20000023b442309a000002309a0fe9a0011400802ca0280008646b0658483684784445d4c0000045d4c1fa24218f800000903f0780200000078020347a80045801dc12c4e900000120d10dc68000000dc6805d0d08df200000243081a6b6000001a6b60af1c11fd8000004869432bdc0000032bdc149840022c00dec54050800e1d1407e400e7ed647c80000090dc8613e800000613e8267b84a0400000121c40b9e6000000b9e60473f0008b00362a595e000000242c21504400000150440752a00116006aceb36840000048d44208fc00000208fc000000022c00cf8540ac000dbb94190c00f425421940124f9692b8000009166033170000003317000000589e0000012870045ef00000045ef000000008b00249f5b3d4000002585c05e920000005e920000016734000004bcac080fc00000080fc000000022c00493d6c9e80000099f3009f000000009388000005b790000013a5c0108500000006ed000000008b00061a50142000c35502b000186a5041e0030d450d650061a850ece00c3505)⟩
def wave14RLLRLRRRLList : ℕ → Entry :=
  Bits.lookupD (wave14RLLRLRRRLPage2)
    [wave14RLLRLRRRLPage0,
     wave14RLLRLRRRLPage1]
def wave14RLLRLRRRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00637660001000f141)
theorem wave14RLLRLRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5014,0x5a16)] :=
  cover _ wave14RLLRLRRRLList wave14RLLRLRRRLTree _ (by decide +kernel)
def wave14RLLRLRRRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x10f45,0,0x6e1d,0xfea,0,0x5d1f,0x393e⟩,Move.read,
  (Bits.readTree 5 0x1246461a800000061a800000026a0000001bb2c61a800000061a8000000002200493e1788000000b0121845b000001845b000070e9580000071878c350000000c350038060004480493e2e68e000002282c30d400000030d40163b4128d8000004a7bc410780000041078184f42da180000098c0850a380000050a3808ad00045801e84a80a100249f2f4230000013c6705ff50000005ff50000008d220000013fc30271400000027140000008f640000014ff8015480000000980000000008c000c355014400186a501fb0030d45041f0061a85058600c3505)⟩
def wave14RLLRLRRRRLList : ℕ → Entry := fun _ => wave14RLLRLRRRRLPage0
def wave14RLLRLRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] :=
  cover _ wave14RLLRLRRRRLList wave14RLLRLRRRRLTree _ (by decide +kernel)
def wave14RLLRLRRRRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x10a7c,0,0x277b,0x566,1,0x7058,0x229c⟩,Move.read,
  (Bits.readTree 8 0x5f1c861a805f1c80000022e8000001f8c0c350000000c350000000004380927c2d218000003eee8c350000000c350004da845a8000002ee2061a800000061a8014a80002240249f160b4000000f71a186a000000186a008eb70c4b0000004671c61a800000061a802e10c3689000001200a1225c000001225c0744c0008a0043235f3200000048b503e4a0000003e4a017a5c20320000009234873e800000073e802ab804228000001257d0d359000000d359049080008b003874501420039fb588200000024dc4182a400000182a407bdc1187c000004a2402c2f0000002c2f00cde00022c00d59d641980000094e88488d800000488d80c79800458019f0a80fc801b772820e801e84a82c480249f2cd040000012b7406db00000006db0000000b1aa0000025e380947a000000947a000000011600493eb612c000004de500a118000000a118000002c910000009dc300a5a80000009dd0000005b1800000142b100ff10000000700000000008b00061a50142000c35501f900186a503670030d4509d20061a850b3b00c3505)⟩
def wave14RLLRLRRRRRLList : ℕ → Entry := fun _ => wave14RLLRLRRRRRLPage0
def wave14RLLRLRRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRLRRRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x31bb),(0x5a16,0x6419)] :=
  cover _ wave14RLLRLRRRRRLList wave14RLLRLRRRRRLTree _ (by decide +kernel)
def wave14RLLRLRRRRRRPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x1095a,2,0x28a0,0x588,1,0x6c5e,0x235e⟩,Move.read,
  (Bits.readTree 7 0xbd9a8c3500bd9a80000047f0000003fbc186a000000186a000000000870124f85a1c50aa1514f7c0000014f7c00000091c80000061d70c350000000c3500276f8004480493e2c4b030d40206c030d400000030d4011156198d0c35008f2e8a80d000000a80d03d760710e30d18242ba249b600000249b60cd061da48c3500922007d3d0000007d3d0284b8004500200b280a0002191afd042317c2493a1d09e000001d09e085e41075861a644a81c2b9fc000002b9fc083940022c00e7ed62e18c3500969a843a480000043a48000000045801b77280fc001e84a820d00249f2cee4186a012e4d06f6c0000006f6c000000b22830d40265aa097420000009742000000011600493eb623061a804ee840a404000000a404000002cb90c35009f7d0098f000000098f0000005b18186a014609011a400000007d3000000008b00061a50142000c35501f900186a503670030d4508630061a8509bc00c3505)⟩
def wave14RLLRLRRRRRRPage1 : Entry := .page
  ⟨⟨0,0x2af8,0xf65c,0,0x1985,0x4f1,0,0x75ff,0x2645⟩,Move.read,
  (Bits.readTree 8 0x59ed85a28c59ed80000022e00000014db8be65800000be65800000004380927c2d430000003be98be55800000be55803f484704000002f6845f02c000005f02c13710002240249f1613e000001023e186a000000186a0093e60c6b00000046808556680000055668217fc37280000011c78137170000013717079e50e820000004780847a240000047a241c4380022801005940500010c8d7d0d1230111c28106fb00000106fb05f200f964000004874438b880000038b88130700022800ee097ff700000123670d093000000d093041430835800000249b217d960000017d9606c48001160070e8a02820073f6b0e000000049b382b8b4000002b8b40ada422bd80000093b10514300000051430123a80045801ab3ac77c0000012b47084d100000084d100a1d0008b0033e1501f90036ee504d2003d09506f400493e5987e00000261040e5be000000e5be00000154d0000004d12818aa40000018aa4000000022c00aae56a148000009d62025370000002537000000004580124fad53b0000013e8d0335f000000335f000000aa4200000282f8046280000004628000000011600249eb526800000515d404abc0000004abc0000020a587f2f8a3b5004138000000413800000563e0000014a350090a0000000415000000008b00030d5014200061a501f9000c355036700186a5058c0030d450d620061a850ecb00c3505)⟩
def wave14RLLRLRRRRRRList : ℕ → Entry :=
  Bits.lookupD (wave14RLLRLRRRRRRPage1)
    [wave14RLLRLRRRRRRPage0]
def wave14RLLRLRRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010379a62)
theorem wave14RLLRLRRRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x31bb,0x335e),(0x5a16,0x6419)] :=
  cover _ wave14RLLRLRRRRRRList wave14RLLRLRRRRRRTree _ (by decide +kernel)
theorem wave14RLLRLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] := by
  refine Covers.join 2 0x31bb ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] 2 0x31bb = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x31bb),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] 2 0x31bb = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x31bb,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRRRRRR
theorem wave14RLLRLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRRRRR
theorem wave14RLLRLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRRRR
theorem wave14RLLRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x5014,0x6419)] := by
  refine Covers.join 1 0x341fc ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x5014,0x6419)] 1 0x341fc = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x5014,0x6419)] 1 0x341fc = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRRR
theorem wave14RLLRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] := by
  refine Covers.join 2 0x3018 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] 2 0x3018 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x3018),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] 2 0x3018 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLRR
theorem wave14RLLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] 0 0xde2 = ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] 0 0xde2 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRLR
def wave14RLLRRLPage0 : Entry := .page
  ⟨⟨0,0,0x11f89,0,0xacd,0x398f,0,0x5c17,0x22c7⟩,Move.read,
  (Bits.readTree 5 0xd2c186a000000186a0000000f4600000039a0186a000000186a00000008d780000029a48c350000000c3500000000044807a122809e80927c2d480000001cd7861a800000061a800000032b6000001572e30d400000030d400740a001120124f8b0c600000076d58aacc800000aacc82bec853b000000222481d616000001d616064d219020000008d1c056cb80000056cb8000000045001e84a80a000249f2f71200000256041102c000001102c0000012be8000004cdd4172900000017290000000022c00927d65400000009fda0199c800000199c8000004cb0000001554a01e120000000eac000000008b000c355014200186a502af0030d4504d10061a85063b00c3505)⟩
def wave14RLLRRLList : ℕ → Entry := fun _ => wave14RLLRRLPage0
def wave14RLLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] :=
  cover _ wave14RLLRRLList wave14RLLRRLTree _ (by decide +kernel)
def wave14RLLRRRLLPage0 : Entry := .page
  ⟨⟨0,0,0x1430a,0,0,289,0x18f3,0x882e,0x818⟩,Move.read,
  (Bits.readTree 6 0x1c42186a000000186a00000008fc0000010c6c61a800000061a80000002f60000005c0c186a000000186a0000000008600f424501380124f85850000000f56630d400000030d40000001940000002b80861a800000061a8001fdc0021c0249f16be0000003951061a800000061a800f6343ffc00000445803f014000003f0140000027500000024186194f600000194f60000000112007a12a027a00927cb9270000012c1209e4f0000009e4f000000d700000009b62837e300000037e3000000004480124fae87c00000502bc0f704000000f7040000035e000000283a8039820000003982000001bbe00000149bb01cb60000000e1c000000008900061a5013e000c35501f300186a5035d0030d45057a0061a8506e000c3505)⟩
def wave14RLLRRRLLList : ℕ → Entry := fun _ => wave14RLLRRRLLPage0
def wave14RLLRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x2cd3,0x3018),(0x6419,0x781e)] :=
  cover _ wave14RLLRRRLLList wave14RLLRRRLLTree _ (by decide +kernel)
def wave14RLLRRRLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x10bc0,0,0x6c1d,0x6fa,0,0x4bbd,0x3ba5⟩,Move.read,
  (Bits.readTree 8 0x24fb0c350000000c35000000056b0000006f8b186a000000186a000000000870124f85bb9000000adac186a000000186a000fd509848000006ff60c350000000c35002ae38004480493e2c5ae0000021f0a30d400000030d40123dc19d580000094720c350000000c35005af6073620000025daa28b760000028b761242c00114008646b0174000004c7ec4614c000004614c1edd4221980000099d6881c700000081c7038538462a00000134eb0ef0e000000ef0e065510008b003874501420039fb59066000002701e18e060000018e0609a8213370000004e98c2a6b0000002a6b00e1a80022c00cf854050800dbb940d9c00f4254134c0124f9691d8000009ed2839f700000039f70029b86de00000013b02048b700000048b7000000008b00249f582f600000142d1023d200000023d200000083970000014acb0120d00000011890000008682000001535e00b8e0000000443000000008c00061a50144000c35501fc00186a5036a0030d45091f0061a850a8800c3505)⟩
def wave14RLLRRRLRLLList : ℕ → Entry := fun _ => wave14RLLRRRLRLLPage0
def wave14RLLRRRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x6e1b)] :=
  cover _ wave14RLLRRRLRLLList wave14RLLRRRLRLLTree _ (by decide +kernel)
def wave14RLLRRRLRLRPage0 : Entry := .page
  ⟨⟨0,0,0x13234,0xfaa,0,691,0x2985,0x712e,0xfdf⟩,Move.read,
  (Bits.readTree 6 0x181c186a000000186a000000088c0000016ec061a800000061a8000000002180493e178500000090cd186a000000186a00000009e60d45e188ee30d400000030d40000120010e0124f8b29e297e21bd9630d400000030d400866819d230d402083e30d400000030d400e7221e6230d4022d822271e000002271e0757610eb186a011b370d5aa000000d5aa01d2d000890036ee5013d003d09501f100493e598c8c35009057854688000005468800000568861a8049ba824bf40000024bf4000000022400aae5724a30d402571e0f8bc000000f8bc000001e7c186a012d5e064e500000064e50000000089001e845013e00249f5f558c35009861826b480000026b480000079d461a804cec00d4e4000000d4e4000000022400493d7b6430d40270180396c000000396c000001fa5186a01411a01e090000000e8d000000008900061a5013e000c35502a800186a5057c0030d45084d0061a8509b200c3505)⟩
def wave14RLLRRRLRLRPage1 : Entry := .page
  ⟨⟨0,0,0x1083e,0x415,2,813,5,0x5938,0xea3⟩,Move.read,
  (Bits.readTree 7 0xb01a0c3500b01a0000004820000001dce2fc08000002fc08000000010c0249f0be180000030c00bbeb000000bbeb0000004d6000000b4df186a000000186a0014de0008700927c5834186a00f4cf186a000000186a0054c90c30186a0113180fe02000000fe02022680fa8186a0116ba0c1e2000000c1e2005d808ef8c35008cb7858bb00000058bb0000004b7461a80473e42a018000002a018000000022400cf85404f800dbb9407c800f42540a980124f9680630d402401613cf20000013cf2000001546186a012337094cc00000094cc0000000089002dc65b580c3500932a0457f800000457f800000610861a804a7102043000000204300000000224009eb1404f800aae5728830d40262200df14000000df14000001931186a013b2a05b440000005b440000000089001e845013e00249f5c898c3500a0e40231a800000231a800000637861a80520a40c1a0000000c1a0000000022400493d70cc30d4029d240335c000000335c0000018f6186a015671015140000000b0c000000008900061a5013e000c35502a800186a506e60030d450a6c0061a850bd100c3505)⟩
def wave14RLLRRRLRLRPage2 : Entry := .page
  ⟨⟨0,0x2af8,0x104f8,0,0x260b,0x589,0,0x6de4,0x2904⟩,Move.read,
  (Bits.readTree 7 0x1778e186a01778e000000f7c000000e58c61a800000061a8000000002180493e166d4428ab052e1c0000052e1c000003b68000002f64461a800000061a8012164002200249f17724000001f47030d400000030d40104cc1471800000909609c0f0000009c0f03bdc064de00000252881c610000001c6100975c1c4e00000095f385fca0000005fca01b8a078200000025bdc14dc40000014dc405144001140067c2a0280006ddca03ec007a12a055800927cbfe380000096da03ce08000003ce080000049380000012d1c0685d000000685d000000008b002ab95ab9a0000025d58098340000009834000000011600493eb5a28000004de4c0a464000000a464000002b8b0000009e0d809e200000009e200000058b20000014374010cc000000078d000000008b00061a50142000c35501f900186a5041d0030d4507aa0061a85090200c3505)⟩
def wave14RLLRRRLRLRList : ℕ → Entry :=
  Bits.lookupD (wave14RLLRRRLRLRPage2)
    [wave14RLLRRRLRLRPage0,
     wave14RLLRRRLRLRPage1]
def wave14RLLRRRLRLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a06f34c40001002e753)
theorem wave14RLLRRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x6e1b)] :=
  cover _ wave14RLLRRRLRLRList wave14RLLRRRLRLRTree _ (by decide +kernel)
theorem wave14RLLRRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRLRLR
def wave14RLLRRRLRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x121ab,0,0x6d64,0x5ed,0,0x53d1,0x2f0f⟩,Move.read,
  (Bits.readTree 8 0x2a5c186a000000186a0000000a2c000000b3f830d400000030d400000011f6000000ed3630d400000030d40000000011001e848a02760249f0bd3a0000015a6830d400000030d40039021757000000d66f186a000000186a006daf0008900927c5a4d0000003d59861a800000061a802546c32e30000010a66186a000000186a00ad500008a0055735fcd00000046ad061a800000061a80304e42390000000925a0b3d2000000b3d2060e080045802191acf8600000129241340000000134000a80e0a89600000255cc23b8e0000023b8e1396615a80000004acc441b040000041b0423f0c0022c00e1d14050800e7ed6c8c00000095ba078cb00000078cb041c605bae0000012b900dc08000000dc08076260008b0035675bcd6000002574a1903600000190360d28e18540000004ae682ce30000002ce3016b380022c00c9694050800cf8540ac000dbb94135400f425419080124f972698000009696039cf00000039cf00c50073650000012bec057bb00000057bb000000008b002ab9585d80000012c2503e3a0000003e3a000000008c00249f5860f00000135b701f770000001f77000000876f0000013c430151a000000109800000087b70000013eec00b95000000089300000087bb00000140270059d00000004390000008a6b00000141ab0032400000000fb000000008c0001865014400030d501fc00061a502b4000c355036c00186a505920030d450d6c0061a850ed500c3505)⟩
def wave14RLLRRRLRRLList : ℕ → Entry := fun _ => wave14RLLRRRLRRLPage0
def wave14RLLRRRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6e1b,0x781e)] :=
  cover _ wave14RLLRRRLRRLList wave14RLLRRRLRRLTree _ (by decide +kernel)
def wave14RLLRRRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x1086c,0xc2d,4,0x5d0,0x88d,0x6e29,0x1228⟩,Move.read,
  (Bits.readTree 6 0x5b05061a805b0500000030c00000021b8186a000000186a000000000860124f85932000000d1c82fb0a000002fb0a00000149c000003011861a800000061a8003c980021c0249f166044e200364d461a800000061a8016fb831dc61a80411a85619000000561901b5c0385c61a8045bf0301d400000301d40906c0022000f425404f00124f9641e30d402414a11d820000011d8200000144d186a01273707c3f0000007c3f0000000089002ab95b890c3500970902eaa8000002eaa800000004480124faf17461a804d5040cb70000000cb70000003a1e30d4027004031b800000030ea000001ead186a0140bd019a80000000c48000000008900061a5013e000c35501f300186a504120030d45062e0061a85079400c3505)⟩
def wave14RLLRRRLRRRPage1 : Entry := .page
  ⟨⟨1,0,0x10f98,191,10,0x1293,35,0x7914,0x153b⟩,Move.read,
  (Bits.readTree 6 0x2d4d630d402d4d60000019000dc7c0a20c5ec6c0540c5ec64000000021c0493e16b69613f30282c200000282c2000001a8e000001629a2f2fc000002f2fc034e0001100124f8b27e186a00fc8a1537e000001537e03cb40baa0c35008a9c075bd00000075bd0031b0794461a8047e242b798000002b798000000022400f425404f80124f9651d186a012b71087b000000087b0000000a50061a804fe24181940000018194000000022800927d687b186a014c47035a700000035a7000000a54461a8054ae8063b400000063b4000002a2d186a015a63015120000000abc000000008a00061a50140000c35501f600186a503620030d4505810061a8506da00c3505)⟩
def wave14RLLRRRLRRRPage2 : Entry := .page
  ⟨⟨1,0,0x11d27,0x99e,11,0x1769,0x14cf,0x7a05,0x1bfa⟩,Move.read,
  (Bits.readTree 7 0x17cc5186a017cc50000008f00000004274186a000000186a000000000880124f85c030000008902186a000000186a0000000dcd067eb0ca24186a000000186a0017ca0008800927c5a390c3500772d8c350000000c350030c38653061a80453144e4c4000004e4c415c042074186a01154c115a000000115a0046bf085dc61a80460dc3ab28000003ab280bd680022800e7ed62cc1869411a970c70e000000c70e01ad60928861a80470782ab04000002ab0401cac0022800cf854050000dbb940ab000f42540d840124f9665a186a011f8209adf0000009adf000010a15861a8048ba0244ec00000244ec000000022800b71969de186a0128740822c000000822c000000008a002ab95b8a461a804c904187240000018724000000022800927d6fee186a01401f036240000003624000000eea2f57e28fce0337a000000337a000001986186a014a4501ac50000000d5a000000008900061a5013c000c35501f200186a504ca0030d45090c0061a850a7400c3505)⟩
def wave14RLLRRRLRRRList : ℕ → Entry :=
  Bits.lookupD (wave14RLLRRRLRRRPage2)
    [wave14RLLRRRLRRRPage0,
     wave14RLLRRRLRRRPage1]
def wave14RLLRRRLRRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a06f34c40001002e753)
theorem wave14RLLRRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6e1b,0x781e)] :=
  cover _ wave14RLLRRRLRRRList wave14RLLRRRLRRRTree _ (by decide +kernel)
theorem wave14RLLRRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6e1b,0x781e)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6e1b,0x781e)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6e1b,0x781e)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRLRRR
theorem wave14RLLRRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRLRR
theorem wave14RLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x3018),(0x6419,0x781e)] := by
  refine Covers.join 1 0x341fc ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x3018),(0x6419,0x781e)] 1 0x341fc = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x2cd3,0x3018),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x3018),(0x6419,0x781e)] 1 0x341fc = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x2cd3,0x3018),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRLR
def wave14RLLRRRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x119f1,0,0x6e1a,0x7e2,0,0x1b7c,0x337f⟩,Move.read,
  (Bits.readTree 7 0xc43c61a800000061a80000002ba28c349000000c34900000041800000039550c350000000c3500000000044007a122808b80927c2ef28000005c078c350000000c3500033d056a8000003606461a800000061a8016cf4002240249f166f0000000fc80186a000000186a0079a90bf3000000443d061a800000061a8025c6c002280155cd7b1900000120cc1588f000001588f08d7b0838c0000024c5624f320000024f320ecd8117b8000004aa2038dc00000038dc00e6080022c01005940508010c8d652000000096d304f330000004f330000000045801e84a815780249f2deb6000001333a0580f000000580f0000008a7b000001365e020d100000020d1000000926d00000149bc01a99000000062b000000008c000c355014400186a501fb0030d4506420061a8507ab00c3505)⟩
def wave14RLLRRRRLLLList : ℕ → Entry := fun _ => wave14RLLRRRRLLLPage0
def wave14RLLRRRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x6e1b)] :=
  cover _ wave14RLLRRRRLLLList wave14RLLRRRRLLLTree _ (by decide +kernel)
def wave14RLLRRRRLLRPage0 : Entry := .page
  ⟨⟨0,0,0x11e34,1,9,744,97,0x605c,0xc14⟩,Move.read,
  (Bits.readTree 6 0xb8490c3500b84900000079c000000a59860e6461a8060e6400000002140493e17a00000005fef186a000000186a0000000a3200000151a630d400000030d400400c0010e0124f8b14c30d401e1223079400000307940a958192a30d4022c841da4c000001da4c0369a1034186a011c310bbdf000000bbdf00000090f8c3500912e054c180000054c18000000044801b772809f001e84a80f900249f2d1c061a804a20c25a300000025a30000002ea430d4025d64105ec00000105ec0000000112005572b937186a013ba2063380000006338000000008900249f5c2e8c3500a40b81bb18000001bb1800000430d40296660300e0000002fac0000019ec186a014df6018490000000c51000000008900061a50133000c35501e800186a504070030d4506d90061a85083e00c3505)⟩
def wave14RLLRRRRLLRPage1 : Entry := .page
  ⟨⟨0,0,0x145e5,0,0x9d8,0xaea,0x9a4,0x7d15,0xa76⟩,Move.read,
  (Bits.readTree 5 0x530861a800000061a800000028900000022288c350000000c350000000665000000620b186a000000186a0000000008700f4245013a0124f8588700000086c9186a000000186a0000000c0e000000bb6b186a000000186a0020220008800927c59d70000007bd08b8e7000000b8e70258106e340000046c9838280000003828000000218e00000123c10b999000000b999000000008a003d095013f00493e59648000004acd8241dc00000241dc00000253f0000013292065d800000065d8000000008a00249f591e0000004e2240e03c000000e03c00000261500000146c90340a0000001a03000000008a000c355014000186a502ac0030d4504cc0061a85063400c3505)⟩
def wave14RLLRRRRLLRPage2 : Entry := .page
  ⟨⟨1,0,0x11a50,2,0,0x1fd2,0,0x6826,0x16cc⟩,Move.read,
  (Bits.readTree 7 0x2eca230d402eca200000168a000000690830d400000030d4000000001100249f0b08f0000007853186a000000186a0000000a4c0000005ef70c350000000c350013348004480493e2f97461a803eb0c61a800000061a8010ff022aa186a010ece17c970000017c97059bf0008a0055735a4f061a8044b9446d8c0000046d8c0bae82d3e186a01152c0f3f0000000f3f001bf70bc6061a8045ef8340d800000340d8026cc0022801005940500010c8d712f186a011b0b0bc3a000000bc3a000090ce3c61a80478c82cc50000002cc50000080022800e7ed75a9186a0124210a3f1000000a3f1000000008a0036ee501f6003d095041800493e5dff061a804cde42476000000247600000037fd186a0139e907efe0000007efe000000008a002ab95e18061a804fde01c54c000001c54c000003864186a0142750679d000000679d000000008a0021915df9461a805206815fe80000015fe80000000228007a11407d800927d77ac186a014ea9044490000004449000000dd9061a805572c0bd8c000000bd8c000000022800493d76f1186a01589b019130000001913000000de9061a8055f2402f2c0000002f2c000003886186a015b9500bd200000005d8000000008a00030d5014000061a501f6000c355036200186a506f00030d450c9f0061a850e0900c3505)⟩
def wave14RLLRRRRLLRList : ℕ → Entry :=
  Bits.lookupD (wave14RLLRRRRLLRPage2)
    [wave14RLLRRRRLLRPage0,
     wave14RLLRRRRLLRPage1]
def wave14RLLRRRRLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0614a4400010031bb3)
theorem wave14RLLRRRRLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x6e1b)] :=
  cover _ wave14RLLRRRRLLRList wave14RLLRRRRLLRTree _ (by decide +kernel)
theorem wave14RLLRRRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRLLR
def wave14RLLRRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x1276b,0,0x7a2,0x2f55,20,0x5b5c,0x1dcc⟩,Move.read,
  (Bits.readTree 5 0x5ea30d400000030d40000001bcc0000006cfc30d400000030d4000000101d00000054a9186a000000186a0000000008900f4245013d0124f859a60000003d400c350000000c3500000005df8000002d3ac61a800000061a800b130002240249f16003000000f69615de20000015de204cf40a3b80000045ef037914000003791404768302a00000124000aef8000000aef8000000008a003d095014000493e5e590000004db101c180000001c1800000021fd8000009f33019960000001996000000465500000151e602d020000001575000000008b000c355014200186a501f80030d45041a0061a85058400c3505)⟩
def wave14RLLRRRRLRList : ℕ → Entry := fun _ => wave14RLLRRRRLRPage0
def wave14RLLRRRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6e1b,0x781e)] :=
  cover _ wave14RLLRRRRLRList wave14RLLRRRRLRTree _ (by decide +kernel)
theorem wave14RLLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRLR
def wave14RLLRRRRRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x11525,0,0x6cb9,0xd14,0,0x5a94,0x34b7⟩,Move.read,
  (Bits.readTree 6 0x919a30d400000030d400000012ac000000dc0c30d400000030d4000000001100249f0b2b5000000a94c186a000000186a001fec0edf0000006fba0c350000000c35003b168004480493e2e8520000020ce630d400000030d401376c1f958000008d250c350000000c35005e5500045002ab9acd4800000123a015dc90000015dc90995a0aa8a000002523221fc80000021fc80e82600116008646b7adc000004b7a434110000003411014a20354480000099a98481a000000481a00c0a00045801b77280a1001e84a815800249f2f929000001380e05a9e0000005a9e0000008cff0000013be10251b000000251b0000008f6a0000014a600162b000000097c000000008c000c355014400186a501fb0030d4506430061a8507ad00c3505)⟩
def wave14RLLRRRRRLLList : ℕ → Entry := fun _ => wave14RLLRRRRRLLPage0
def wave14RLLRRRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] :=
  cover _ wave14RLLRRRRRLLList wave14RLLRRRRRLLTree _ (by decide +kernel)
def wave14RLLRRRRRLRLLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x111e3,0,0x2c8f,0x654,0,0x66a3,0x258f⟩,Move.read,
  (Bits.readTree 7 0x60b1861a8060b180000023f80000025db8c350000000c350000000004380927c2cad00550c0ae20800000ae2080000042c800000307ac61a800000061a80131d8002240249f17e04000001f7d430d400000030d401092817618000008feb0bce8800000bce88495606622000002465622cb40000022cb40c58c00114008646bc6d000000935c07637800000763782667877b60000024dc218e060000018e0606e50001140073f6bfa100000093b20440800000044080000000045001b77280fb001e84a81b100249f2c79700000128c90703e000000703e000000b6e200000253e4094f200000094f2000000011600493eb6bfc000004ccac0a05c000000a05c000002dde0000009c0000b0d0000000a338000005d290000013e8b010a40000000746000000008b00061a50142000c35501f900186a503670030d4507aa0061a85090300c3505)⟩
def wave14RLLRRRRRLRLLList : ℕ → Entry := fun _ => wave14RLLRRRRRLRLLPage0
def wave14RLLRRRRRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3018,0x31bb),(0x6419,0x6e1b)] :=
  cover _ wave14RLLRRRRRLRLLList wave14RLLRRRRRLRLLTree _ (by decide +kernel)
def wave14RLLRRRRRLRLRLPage0 : Entry := .page
  ⟨⟨0,0x1f40,0xffef,0,0x750,907,889,0x7d66,0x1efd⟩,Move.read,
  (Bits.readTree 7 0xb2610c3500b26100000051c000000564e2d232000002d232000000010c0249f0b7d4000001d3505895400000589540000038d4000002a93861a800000061a8012e48002200249f174da000001d76630d400000030d4011406138d8000008ac609580800000958083aca06084000002415a1ab38000001ab3808d641b1d000000920e05a218000005a21819360731000000249901325c000001325c03ee0001140067c2a0280006ddca03ec007a12a055800927cbe9b000000929d03a7b8000003a7b8000007dc80000024f7c0d71a000000d71a0000000114005572b1910000004b1fc12cbc0000012cbc000000022c00927d7d6900000133930353f000000353f0000008e1a00000268dc047ec00000047ec000000011600249eb19f0000004e38c04ce80000004ce800000239d0000009d3e0057d80000004f700000048210000013d6400a58000000049c000000008b00030d5014200061a501f9000c355036600186a505890030d4509160061a850a7d00c3505)⟩
def wave14RLLRRRRRLRLRLList : ℕ → Entry := fun _ => wave14RLLRRRRRLRLRLPage0
def wave14RLLRRRRRLRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRRRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3018,0x31bb),(0x6419,0x691a)] :=
  cover _ wave14RLLRRRRRLRLRLList wave14RLLRRRRRLRLRLTree _ (by decide +kernel)
def wave14RLLRRRRRLRLRRPage0 : Entry := .page
  ⟨⟨1,0x2af8,0xf49b,0,0x1762,0x626,0,0x695f,0x2ecb⟩,Move.read,
  (Bits.readTree 11 0x2d34c30d402d34c000001f480000012888bf7c800000bf7c800000004300927c2c3780000039af8bdbc000000bdbc003eb86a40000005b730c350000000c350027320004400493e2e098000003e6c461a800000061a8023328244b0000011cf0186a000000186a00af2009eb400000486ec49b140000049b141df3800228010c8d6c3100000124a40fc6f000000fc6f0616c0bb2c00000497243a6ec000003a6ec15cb4302c000001266b0e098000000e098052010c3080000049e5c35adc0000035adc130800022800dec54050000e1d1407d800e7ed719200000127830d57d000000d57d04c2a0c764000004a0f033f200000033f20122140022800da31726800000127a00d4e8000000d4e804de30cad80000049fe433ddc0000033ddc129800022800d7214050000d8a972ce00000128f60bfe8000000bfe803e010cccc000004a54c2f9fc000002f9fc0f55c336400000128bd0bc09000000bc0903b930008a0034d4501400035055ce18000004a7082e56c000002e56c0e77433b50000012a2e0b7b7000000b7b7038f40008a0034735cf90000004a8002d55c000002d55c0dd2c3415000001297f0b2cf000000b2cf0356c0008a00341150140003442502ac0034a4504ce0035675d108000004a7302c444000002c4440d190346e0000012a960af2b000000af2b033450008a0033b05d278000004a8ac2b388000002b3880c68834c40000012b5c0aa6b000000aa6b030040008a00334e5014000337f5d3d0000004b0582a3a0000002a3a00bccc35230000012b480a563000000a56302c3c0008a0032ec5d534000004af6828b780000028b780ab9c0022800caed407d800cc7575b40000012bba09eb60000009eb6027cf0d850000004b3f026db00000026db0096fc0022800c7e1766e0000012cd6093a100000093a101f860008a003197501f600325a506f00033e150ec20036ee5119a003d095130600493e5dc8c000004b90420f900000020f900463438e20000012fa3073840000007384002880008a002f4d5eb3c000004c5241b4c4000001b4c4000000022800b7197f2b0000013161063060000006306000000008a002ab95941200000265ee092f000000092f0000000011600493eb4f50000004e57c09cb80000009cb8000002a4e8000009eeb009398000000939800000563a0000014519011370000000798000000008b00061a50142000c35501f900186a505880030d45196f0061a851ad700c3505)⟩
def wave14RLLRRRRRLRLRRList : ℕ → Entry := fun _ => wave14RLLRRRRRLRLRRPage0
def wave14RLLRRRRRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRRRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3018,0x31bb),(0x691a,0x6e1b)] :=
  cover _ wave14RLLRRRRRLRLRRList wave14RLLRRRRRLRLRRTree _ (by decide +kernel)
theorem wave14RLLRRRRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3018,0x31bb),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3018,0x31bb),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3018,0x31bb),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3018,0x31bb),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3018,0x31bb),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRLRR
theorem wave14RLLRRRRRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x31bb),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x31bb),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3018,0x31bb),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x31bb),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3018,0x31bb),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRLR
def wave14RLLRRRRRLRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x10671,0,0x224e,0x5e9,0,0x69ef,0x26b9⟩,Move.read,
  (Bits.readTree 9 0xbc350c3500bc3500000044d0000003a67186a000000186a000000000870124f859fe0000007f06186a000000186a000bdf08560000005f9c8c350000000c3500285e0004480493e2fc64000003f87861a800000061a80231782e840000011efe159d800000159d8085b80cdc000000486844aa40000004aa401bb64363b00000123a1115200000011520064250de1000000493483fa18000003fa1815f800022800fa3d40500010059407d8010c8d78e500000126290ea28000000ea2804c960ea080000049b18383dc00000383dc11e1c3b4400000127ae0d728000000d728041d80008a003abe50140003b825f024000004a0343353c000003353c0ef443cd900000129150c3ec000000c3ec036180008a0039375f6b4000004a7f02e994000002e9940bf8c3e880000012a4f0b252000000b25202aa10008a0037b150140003874502ac0039fb5fd74000004aaa422f000000022f0000000219100000094e603f8e0000003f8e00000000458019f0a80a0801b772831d801e84a848980249f2c7860000012b4c06d990000006d99000000b1fa0000025a4c0925c000000925c000000011600493eb61f8000004d8b009e180000009e18000002ca10000009d3980a2780000009b50000005aea0000014132011300000000782000000008b00061a50142000c35501f900186a503670030d450d5b0061a850ec400c3505)⟩
def wave14RLLRRRRRLRRLPage1 : Entry := .page
  ⟨⟨1,0x2af8,0x1046f,0,0x1f37,0x8cc,0,0x648b,0x2870⟩,Move.read,
  (Bits.readTree 9 0x17683186a017683000000a340000006b9e30d400000030d40000000010e0249f0b5d2000000f28e30d400000030d4001f8611a5000000bb96186a000000186a00553d0008900927c5803c000003e6b861a800000061a8024b682f9c0000011e061643b000001643b094640d28000000484e84cad4000004cad41f168371400000123dd103160000010316062fc0008a004016501400043235e8b4000004957c3c290000003c290164f03bab00000127260dc70000000dc7004d9c0008a003b825f5700000049e7034654000003465411b543e3300000127ee0c9a5000000c9a5042400008a0039375fc240000049fb83030400000303040f2a83fe700000127ec0b856000000b8560374f0008a0037b150140003874502ac0039fb581640000024f2214d700000014d700547610b68000004a40422d0c0000022d0c0073c0022c00d59d625880000093ef83e958000003e9580000000458019f0a80fc801b772831e801e84a842f80249f2c91c0000012901068ff00000068ff000000b74c00000255d208b940000008b94000000011600493eb6cc8000004d130096140000009614000002df28000009ca200a1680000009628000005da30000013fd4011100000000738000000008b00061a50142000c35501f900186a503670030d450ca80061a850e1100c3505)⟩
def wave14RLLRRRRRLRRLList : ℕ → Entry :=
  Bits.lookupD (wave14RLLRRRRRLRRLPage1)
    [wave14RLLRRRRRLRRLPage0]
def wave14RLLRRRRRLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100691a4)
theorem wave14RLLRRRRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x31bb,0x335e),(0x6419,0x6e1b)] :=
  cover _ wave14RLLRRRRRLRRLList wave14RLLRRRRRLRRLTree _ (by decide +kernel)
def wave14RLLRRRRRLRRRLPage0 : Entry := .page
  ⟨⟨0,0x1f40,0x10561,0,689,0x565,0x95d,0x8241,0x1cef⟩,Move.read,
  (Bits.readTree 10 0x2cf7230d402cf720000014980000008ec061a800000061a80000000021c0493e17db0000003b6d8b455000000b455001fb048b8000002b75461a800000061a8014814002240249f1612f000000eedf186a000000186a0093c30c7c400000456786097400000609742a2dc36610000011abb11e620000011e62075a80008a0043235f38800000471084257c000004257c1a8f83e690000011dec0f585000000f58505f270008a003b82580000000023e321c260000001c2600a5d01078c0000047f08360f000000360f01362c21620000009059067708000006770823db80045801bd8a80a1001c3a280fc801cfdac3ac000001211c0c5d8000000c5d8041e3089620000024386181c400000181c407d26114b000000488342f228000002f2280eed00022c00d7214050800d8a962d2000000913a05bb08000005bb081c0684622000001222c0b390000000b3900357e0008b00350558d4c00000245d815f360000015f36065c811c9c0000048c742ac78000002ac780bea80022c00d1094050800d29140ac000d59d63cf00000091ca0520580000052058156d848b900000124ab09d650000009d650265d0008b00331d593680000024a94115da00000115da02b88001160064b4a03f20067c2a0df4006ddca1516007a12a17ee00927cb2ffc00000494041d188000001d18800000262d000000938a03685800000368580000000458016e32cc5900000128bf068000000306800000000995600000253a40c67e000000c67e0000000116005264b32bc000004ab2017e740000017e7400000265900000095db02dfb8000002dfb8000000045801312a80a10013d62815800155caccb50000012c9d0584f000000584f00000099700000025af80a944000000a9440000000116004630b32ec000004b94c143c800000143c800000265f0000009791826a000000026a00000000045801005280a10010c8accc00000012fec0498b000000498b0000009986000002615a08ba40000008ba400000001160039fab3314000004c5a0108540000010854000002663800000990e81f2a8000001f2a8000000045800cf8280a1000dbba8158000f42282c600124faccc900000132ca03a910000003a91000000999600000266e406d900000006d900000000116002dc6b3334000004d0500cbf0000000cbf00000026670000009a5781796000000179600000000458009eaa80a1000aae2cccf000001354502b590000002b5900000099a00000026bac04f040000004f040000000116002190b3334000004d9b008ec40000008ec400000265e8000009b9181000000000100000000000458006dda80a10007a128158000927accac00000137d701c3f0000001c3f00000099340000027110030de00000030de000000011600155cb3218000004e4dc0523800000052380000026390000009cf28084f000000084f00000000458003d0280a1000493acc590000013a9700c9b0000000c9b00000098f200000275d0014ce00000014ce00000131b4000004ece80217c000000217c000000022c000f414050800124d66348000009dc88032500000003250000004c640000013bf1004350000000435000000008b000249598f4000002781c00642000000064200000131d4000004f114008600000000860000000022c000491664c8000009e56800f780000000b70000004cda0000013ce700144000000008e000000008b000061501420000c3502b00001865041e00030d5064300061a5091f000c3550ed700186a518d90030d4525b20061a85271a00c3505)⟩
def wave14RLLRRRRRLRRRLList : ℕ → Entry := fun _ => wave14RLLRRRRRLRRRLPage0
def wave14RLLRRRRRLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRRRLRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x31bb,0x335e),(0x6419,0x691a)] :=
  cover _ wave14RLLRRRRRLRRRLList wave14RLLRRRRRLRRRLTree _ (by decide +kernel)
def wave14RLLRRRRRLRRRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xf6fa,0,0x6ee,0x125e,0,0x7264,0x2815⟩,Move.read,
  (Bits.readTree 8 0x162c9186a0162c90000008f70000001da5186a000000186a000000000880124f85ada000000773c1666100000166610051e0ae580000058b30c350000000c350029c08004480493e2c770000001f05230d400000030d40127b2197c8000008b120ace6000000ace60461d86eec00000235b62159a000002159a0cbba00114008646beba8000008edc872db80000072db828cf840d70000011f5b0d2c7000000d2c704654084f400000240cc1821e000001821e07686001160070e8a02840073f6b10a800000488ac2bf24000002bf240bfcc23090000009170850b680000050b68133b80045801ab3ac7ce00000125960818500000081850095a0008b0033e1501f90036ee5041d003d095058900493e59800000002583e0e0de000000e0de0000014f8c000004b8301824c000001824c000000022c00aae5696d0000009a75024660000002466000000004580124fad3e900000138c90323e000000323e000000a74a00000278c40459c000000459c000000011600249eb4bec00000504f404b280000004b280000029df000000a19f8055080000004d500000054e8000001466a009450000000424000000008b00030d5014200061a501f9000c355036700186a5058c0030d450bf70061a850d6000c3505)⟩
def wave14RLLRRRRRLRRRRList : ℕ → Entry := fun _ => wave14RLLRRRRRLRRRRPage0
def wave14RLLRRRRRLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RLLRRRRRLRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x31bb,0x335e),(0x691a,0x6e1b)] :=
  cover _ wave14RLLRRRRRLRRRRList wave14RLLRRRRRLRRRRTree _ (by decide +kernel)
theorem wave14RLLRRRRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x31bb,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x31bb,0x335e),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x31bb,0x335e),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x31bb,0x335e),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x31bb,0x335e),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRRRR
theorem wave14RLLRRRRRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x31bb,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x31bb,0x335e),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x31bb,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x31bb,0x335e),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x31bb,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRRR
theorem wave14RLLRRRRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x31bb ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] 2 0x31bb = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x31bb),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] 2 0x31bb = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x31bb,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLRR
theorem wave14RLLRRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRLR
def wave14RLLRRRRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x115a8,0,0x6204,0xd65,16,0x5d6e,0x3602⟩,Move.read,
  (Bits.readTree 9 0x43ad186a000000186a0000000d7c0000018cd061a800000061a80000003220000001f0a061a800000061a80000000022003d091404e80493e1654a000001549030d400000030d40045aa1d2a000000d93d186a000000186a006f0a0008900927c5cb58000003f98c61a800000061a802687c3dc000000112de186a000000186a00aeee0008a005573597f000000247d02ff10000002ff1017d5e14fc40000049be853eb40000053eb429f3c2c36000000943a09c330000009c3304dff85abf0000012a2d12028000001202808ef50008b003e8f50142004016501f90043235ba60000002570e2161c000002161c106d217f24000004b030403ec00000403ec1f7183084000000960587b8a0000007b8a03c0300045801d5f280a1001dc12e2180000012b7c0e130000000e13006a240c98a00000256e019ec60000019ec60be26001160070e8a02840073f6b9df0000004ad042cf60000002cf601351836d9800000958484520800000452081340000458019f0a80a1001b772826a801e84a83d880249f2f4e40000012b660632300000063230000008ec40000012ab20401d000000401d000000008c00249f58e8a00000133c2021ed00000021ed0000008fa80000013aa10152400000011df00000092f3000001415100be30000000434000000008c00061a50144000c35501fc00186a5036b0030d450cb40061a850e1e00c3505)⟩
def wave14RLLRRRRRRPage1 : Entry := .page
  ⟨⟨1,0,0xf35f,0x789,24,0x2e71,2,0x6800,0x2c95⟩,Move.read,
  (Bits.readTree 9 0x2daec30d402daec000001fee000000557e30d400000030d4000000001100249f0b5470000006fcd186a000000186a0000000ae4002ee0653a8c350000000c350023d48004480493e2f36c61a803f1d861a800000061a80233d82811186a010c4a135a400000135a404d6d0afbc61a80438904355400000435540e6842dfa186a010f850f90d000000f90d02ef80bba061a80440cc390bc00000390bc08ca80022800fa3d40500010059407d8010c8d6fde1865a111c40de6e000000de6e020c90c20061a80446b4358d400000358d4070d00022800f1157101186a0112220cd88000000cd88017330c634619ac44a00315d400000315d404a100022800eaf94050000ee0971ce186a0114100bd12000000bd1200d9f0ca1861a8044f482d064000002d06401f3c0022800e4dd72ca186a0115430aa06000000aa06002a90008a003874501f60039fb5cf3461a8045ca42901c000002901c003b434dd186a01192809f590000009f59000000008a0035675d64461a804719c261cc00000261cc000000022800cf85407d800dbb941bc000f425427200124f9773a186a01228b08ab90000008ab9000000f64c61a804a1e41e644000001e644000000022800aae561a68c35009a2a02cbf0000002cbf000000004580124fac4ac186a015066041a600000041a600000088fc30d402baa205a920000005a92000000011600249eb0ea861a8058e04063e000000063e00000021e68c3500b2d800635000000063500000045af186a016b72009ee0000000509000000008b00030d5014200061a501f9000c355036700186a5058a0030d4510330061a85119d00c3505)⟩
def wave14RLLRRRRRRList : ℕ → Entry :=
  Bits.lookupD (wave14RLLRRRRRRPage1)
    [wave14RLLRRRRRRPage0]
def wave14RLLRRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem wave14RLLRRRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6e1b,0x781e)] :=
  cover _ wave14RLLRRRRRRList wave14RLLRRRRRRTree _ (by decide +kernel)
theorem wave14RLLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRRR
theorem wave14RLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 1 0x341fc ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x6419,0x781e)] 1 0x341fc = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x3018,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x6419,0x781e)] 1 0x341fc = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x3018,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRRR
theorem wave14RLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 2 0x3018 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] 2 0x3018 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x3018),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] 2 0x3018 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x3018,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRRR
theorem wave14RLLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] 0 0xde2 = ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] 0 0xde2 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRRR
theorem wave14RLLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLRR
theorem wave14RLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x5014,0x781e)] := by
  refine Covers.join 2 0x2cd3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x5014,0x781e)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x2cd3),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x5014,0x781e)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2cd3,0x335e),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLLR
def wave14RLRPage0 : Entry := .page
  ⟨⟨1,0,0x130cb,112,58,0xd02,0x18b4,0x7c38,0x13f0⟩,Move.read,
  (Bits.readTree 6 0x11cc0c350000000c3500000006f20000007c4430d400000030d40000001786c5fcc8000005fcc8000000018c03d091404540493e165b80000037af0c350000000c35000000057a000000a2d218337186a0183370096c0008700927c5e78000001a52230d400000030d4008166111430d401f568294320000029432088ce125430d40229b01b19a000001b19a037c800110007a12a027800927cb51a30d4025066139760000013976000001b2a30d402652a0de34000000de34000000011000493eb3dd186a013ba603f190000003f19000000820c00000512dc0ae6800000093e80000021e40000014f5f0150c0000000a0f000000008a00061a50140000c35501f500186a5035d0030d4505780061a8506de00c3505)⟩
def wave14RLRPage1 : Entry := .page
  ⟨⟨1,0,0x12220,0,0xa43,0x37c8,0,0x5ada,0x23b4⟩,Move.read,
  (Bits.readTree 5 0xf46186a000000186a0000000eb100000039b8186a000000186a000000087c80000029380c350000000c3500000000044807a122809e80927c2d08c000001cc3861a800000061a800000024ee000001368e2f818000002f818031581c63000000b72a186a000000186a003f5e00089007a125013e00927c5fe000000073348a65b800000a65b82a1f84dac00000217061d380000001d3800674416700000008d26062ff00000062ff01a9200045001e84a80a000249f2edc400000249b81071e000001071e00000124340000049ca8168fc00000168fc000000022c00927d6467000000994a81a7f000000195d0000004d2c0000014816024b40000000ee2000000008b000c355014200186a502af0030d4504d00061a8506ef00c3505)⟩
def wave14RLRList : ℕ → Entry :=
  Bits.lookupD (wave14RLRPage1)
    [wave14RLRPage0]
def wave14RLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002cd33)
theorem wave14RLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x781e,0xa028)] :=
  cover _ wave14RLRList wave14RLRTree _ (by decide +kernel)
theorem wave14RL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RLR
def wave14RRLLLLPage0 : Entry := .void
def wave14RRLLLLList : ℕ → Entry := fun _ => wave14RRLLLLPage0
def wave14RRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] :=
  cover _ wave14RRLLLLList wave14RRLLLLTree _ (by decide +kernel)
def wave14RRLLLRLLLPage0 : Entry := .page
  ⟨⟨0,0,0x12744,0,362,0x3d3e,1,0x5995,0x22b4⟩,Move.read,
  (Bits.readTree 6 0x14a186a000000186a0000000c75061a800000061a8000000273d6085ee30d3c0000030d3c0000013f10000004cf9186a000000186a000000000890100595012e010c8e5b240000002a960c350000000c350000000618400000193a461a800000061a800000000224036ee9404f803d09140c980493e1748e000001062c30d400000030d400000010c2000000563f8c350000000c35000a8084c5c0000019a8830d400000030d4007d700011400f424a02800124f8b6ae80000078918c350000000c35002cd5064ba0000020c4a30d400000030d400d3461b0c000000858d8a749000000a74902b83800450027ac280a0002ab9af48400000220fe1d8b8000001d8b80312a1f368000008d39866e680000066e6800e680045002191ac2a900000125200aa22000000aa22000000008b003d09501f700493e5a51c00000255a81013000000101300000014e24000004d010167900000016790000000022c00927d69718000009e1e818b180000018b180000055d60000014d7d02dad0000001597000000008b000c355014200186a502b00030d4506f50061a85091600c3505)⟩
def wave14RRLLLRLLLList : ℕ → Entry := fun _ => wave14RRLLLRLLLPage0
def wave14RRLLLRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5014,0x5a16)] :=
  cover _ wave14RRLLLRLLLList wave14RRLLLRLLLTree _ (by decide +kernel)
def wave14RRLLLRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x11729,0,0x760b,0x112c,0,0x357f,0x31e0⟩,Move.read,
  (Bits.readTree 4 0x486a186a000000186a0000000c80000001c06061a800000061a8000000002180493e16480000015afe30a980000030a98000041f82000000e4c5186a000000186a0054450008900927c5e0d0000004604c55d440000055d441c230289e000000977305c038000005c03800000004580249f2d42c0000013acb0610c000000610c00000093d8000001516c0312d0000001582000000008c00186a501430030d4502b00061a85041600c3505)⟩
def wave14RRLLLRLLRLList : ℕ → Entry := fun _ => wave14RRLLLRLLRLPage0
def wave14RRLLLRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5a16,0x6419)] :=
  cover _ wave14RRLLLRLLRLList wave14RRLLLRLLRLTree _ (by decide +kernel)
def wave14RRLLLRLLRRPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x10e26,2,0x316b,0x595,17,0x6963,0x200b⟩,Move.read,
  (Bits.readTree 8 0x6440c350000000c350000000497000000549c186a000000186a000000000870124f85a66186a008ba4186a000000186a00030308e400000064de8c350000000c350022860004480493e2c27430d401f82230d400000030d400c30c14728c35008bd58bf0a000000bf0a03d7680045002ab9ae40e30d4023f1029c580000029c580cd961a3a8c3500911f08eb38000008eb38279d800450023182ee6e30d402468820ec80000020ec8088261c4b8c350091f60788a000000788a01c02800450020ce2f46230d4024bd61b1e4000001b1e404a921e178c3500942405f528000005f528001380045001f47a80a000200b28156002191afb9230d4025d90142ca00000142ca00000114d061a804c4c4237840000023784000000022c00dbb94050400f425416140124f967380c3500999b83a1a8000003a1a8000005a84186a01386304ea80000004ea8000000008b00249f5b3f030d4028594055760000005576000001698861a80522bc05b0800000056c4000002d770c3500a62a806d400000005e18000005c7c186a01504100732000000033a000000008b00030d5014200061a501f9000c35502b000186a5041e0030d450b3b0061a850ca400c3505)⟩
def wave14RRLLLRLLRRPage1 : Entry := .page
  ⟨⟨0,0x4a38,0x1157f,0,0x6b3d,0x8dd,0,0x383d,0x3367⟩,Move.read,
  (Bits.readTree 6 0x25500c350000000c3500000004880000033a58c350000000c35000000052c8000003d6b0c350000000c3500000000044007a122809c00927c2c53c000002feec61a800000061a80000003216000001c0902e824000002e8240003411df8000007d410c350000000c35002af380045003d092809f80493e2e33400000229f230d400000030d400ddf41dec000000914a8c350000000c35003ebf0429d0000012b2212eee0000012eee038810008b004f58501410055735932200000261721cefa000001cefa000001449c000004dc14322e800000322e8000000022c010c8d6a738000009895849ef80000049ef8000000045801e84a80fc80249f2f1200000013a9c0587a000000587a0000008c14000001410d0242200000024220000008f3300000151700181c000000095a000000008c000c355014400186a501fb0030d4506430061a85086300c3505)⟩
def wave14RRLLLRLLRRPage2 : Entry := .page
  ⟨⟨0,0x4a38,0x11667,0,0x6740,0xd58,5,0x54e0,0x3111⟩,Move.read,
  (Bits.readTree 6 0x8dc430d400000030d4000000180c000001d76061a800000061a80000000021c0493e16c580000016be230d400000030d40024f2114e0000006ff98c350000000c35001dbe05b48000001f55e30d400000030d400beea0011400f424a02800124f8bf470000008a4b0c350000000c35003cad04aa20000011e95186a000000186a0087d00a4980000024bea2f3de000002f3de11fa800116009eb0a028400aae6b67a0000004ae2c441d400000441d416d0431fa00000098d905daa0000005daa0000000045802191aea43000001305108ef60000008ef6000000008b003d09501f900493e58ac300000134e1053ee00000053ee00000091050000013eb202499000000249900000093670000014c73018a70000000a72000000008c000c355014400186a501fc0030d4506450061a85086600c3505)⟩
def wave14RRLLLRLLRRList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLLRLLRRPage2)
    [wave14RRLLLRLLRRPage0,
     wave14RRLLLRLLRRPage1]
def wave14RRLLLRLLRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0614a4400010035003)
theorem wave14RRLLLRLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5a16,0x6419)] :=
  cover _ wave14RRLLLRLLRRList wave14RRLLLRLLRRTree _ (by decide +kernel)
theorem wave14RRLLLRLLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5a16,0x6419)] 0 0xf14 = ![(0xde2,0xf14),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5a16,0x6419)] 0 0xf14 = ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLLRR
theorem wave14RRLLLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLLR
def wave14RRLLLRLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x1026e,0,0x66e8,0x2c68,55,0x4035,0x4a88⟩,Move.read,
  (Bits.readTree 4 0xed6061a800000061a8000000211a861a800000061a8000000001900493e17bba000001a24a30d400000030d400a4a810f1000000464b461a800000061a802f4182f7f80000094da05bca0000005bca005e70004580249f2eea00000013c5b060670000006067000000a67400000154a3033b200000017db000000008c00186a501430030d4502b10061a85036600c3505)⟩
def wave14RRLLLRLRLLList : ℕ → Entry := fun _ => wave14RRLLLRLRLLPage0
def wave14RRLLLRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] :=
  cover _ wave14RRLLLRLRLLList wave14RRLLLRLRLLTree _ (by decide +kernel)
def wave14RRLLLRLRLRLLPage0 : Entry := .page
  ⟨⟨0,0,0x10ef5,0x7ec,0,0x32ae,0,0x6831,0x2457⟩,Move.read,
  (Bits.readTree 11 0x5cfec61a805cfec0000024d800000079f630d400000030d4000000001120249f0b9090000008c92186a000000186a0000000f7380000062380c350000000c350007cd04aac30d401961230d400000030d4008b980011400f424a027e0124f8b5be0c35007ab28c350000000c3500310b8603230d402143e2ca0a000002ca0a0d76a0011400aae6bd398c3500854b8abf0800000abf0835728795a30d40212f4237540000023754086a01f108c35008626893c380000093c38299580045002254a80a00023182fe4830d4021b902249200000224920911a1027461a804394c421d000000421d010e3c20990c3500874f07d138000007d1381d958004580206ca80a10020ce2c1f8186a010f250f8cf000000f8cf03b2e0849030d4021eee1e8ea000001e8ea071e800116007f68b0a5c61a8043f103bd8c000003bd8c0d8ac21790c350087ee875478000007547819bd00045801f78280a1001fa92c33d186a01104d0e5f4000000e5f4030fd0873e30d40221081c5d4000001c5d405e5610f3861a80442403813800000381380b6800022c00f7f14050800f8b561f70c3500887286f5a0000006f5a016740441a186a0111030dc0c000000dc0c02b530008b003d9b5886230d40222ce1b10c000001b10c05238111c861a804454435fd80000035fd80a45c0022c00f4e54050800f5a940ac000f7314135400fa3d41ec401005942754010c8d62448c350088cb0697600000069760130a044b3186a01127d0c419000000c41901664089da30d402245e188ae00000188ae03510001160078eca028400794eb142461a8044ac83020c000003020c059e022c20c3500894e85ef20000005ef200a6a80045801df1a80a1001e22ac5da186a0113760b34b000000b34b004e408d6230d40226d216acc0000016acc021fe0011600757ca0284007704b19b061a8045e5427d080000027d08000100022c00e7ed64508c35008f4d8498000000049800000000045801b7728321801e84a893300249f2ca8c186a01354407d190000007d1900000094aa30d40278f20af78000000af78000000011600493eb267461a8050a1c0c130000000c13000000256e8c3500a16c80aec0000000aec0000004ceb186a014a3c017220000000b06000000008b00061a50142000c35501f900186a503670030d4517650061a85198500c3505)⟩
def wave14RRLLLRLRLRLLList : ℕ → Entry := fun _ => wave14RRLLLRLRLRLLPage0
def wave14RRLLLRLRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x5014,0x5a16)] :=
  cover _ wave14RRLLLRLRLRLLList wave14RRLLLRLRLRLLTree _ (by decide +kernel)
def wave14RRLLLRLRLRLRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xee7c,0,0x4423,0xb7d,152,0x59f9,0x4172⟩,Move.read,
  (Bits.readTree 10 0x12b7170a900000170a9000000e9e000000b08c30d400000030d40000000010e0249f0bff40000014a4230d400000030d400287e1998000000dfb2186a000000186a005bf50008900927c5b9980000045f4c5cbec000005cbec1c9f0370d0000011d01186a000000186a00aef10008a005573587680000023ff030d0a0000030d0a1621e11b140000048b9452cf80000052cf8212a40022c0118c1652e800000923f09b708000009b7083d6f04c0200000125c312044000001204406ee90008b00419c59b820000024ea6215f600000215f60c6c813f48000004a06040774000004077417a48285080000094198794f800000794f82a5880045801ee6280a1001f47a80fc80200b281b3802191ad1c80000012a740ed76000000ed76052f30a54a000002518e1c53a000001c53a097a40011600788ab4f38000004a46c37e6c0000037e6c1299c2a35800000959f06d410000006d41023cb00045801d902d4dc0000012bf40d102000000d1020419d0008b003abe501f9003b825abf200000259601917a000001917a0793415c64000004b5882fce0000002fce00d9740022c00e4dd6c0f00000097368571400000057140153c00045801c3a280fc801cfdadaa80000013323086550000008655000000008b0036ee50643003d0950b4400493e5cdea00000280c40dbe2000000dbe2000001f99800000503441209c000001209c000000022c00927d7efc800000a48a8136800000013680000007ed40000014e71012520000001252000000809c00000155a900e06000000065f000000008c00061a50143000c35501fa00186a503680030d4510440061a8511ad00c3505)⟩
def wave14RRLLLRLRLRLRList : ℕ → Entry := fun _ => wave14RRLLLRLRLRLRPage0
def wave14RRLLLRLRLRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x5014,0x5a16)] :=
  cover _ wave14RRLLLRLRLRLRList wave14RRLLLRLRLRLRTree _ (by decide +kernel)
theorem wave14RRLLLRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x5014,0x5a16)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x5014,0x5a16)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x5014,0x5a16)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRLRLR
def wave14RRLLLRLRLRRPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xfa8c,0,0x1bbf,0x2b4f,0,0x5af2,0x395d⟩,Move.read,
  (Bits.readTree 8 0xbc0c0c3500bc0c000000461800000109b061a800000061a8000000002240493e1777e00000113b430d400000030d400221212bb00000063938c350000000c350031140004500493e2f56a000001edc830d400000030d40142e8110d000000440645eda0000005eda0299d00022c0155cd691d80000088f30b2be800000b2be84cbe05580000001145d134af00000134af0802a0008b0046305b22a0000022e70211cc00000211cc0d04e1761400000461d03d9f0000003d9f0177a82fd08000008d06871d480000071d48296c00045801f47a80a100200b280fc802191ae20911b6f11b0e0db88000000db8804c270c87200000239ba17dee0000017dee076f400116007704b99cc0000047f7c270140000027014079d00022c00e7ed75fa00000092420403e800000403e8000000045801b7728158001e84a832180249f2f84a000001309b0680c000000680c000000f6340000026f6208e920000008e92000000011600493ebea64000005001c099f400000099f4000003dc4000000a2818090480000009048000007e180000014ca800e010000000632000000008b00061a50142000c35501f900186a503670030d450b430061a850cae00c3505)⟩
def wave14RRLLLRLRLRRList : ℕ → Entry := fun _ => wave14RRLLLRLRLRRPage0
def wave14RRLLLRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x5014,0x5a16)] :=
  cover _ wave14RRLLLRLRLRRList wave14RRLLLRLRLRRTree _ (by decide +kernel)
theorem wave14RRLLLRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] := by
  refine Covers.join 2 0x3500 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] 2 0x3500 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] 2 0x3500 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRLRR
theorem wave14RRLLLRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRLR
def wave14RRLLLRLRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x1079c,0,0x622b,0x2b31,0,0x39da,0x4814⟩,Move.read,
  (Bits.readTree 5 0x1d4c0c350000000c35000000053500000039c58c350000000c350000000004400927c2ca08000002ad0860fd00000060fd0000002a5f000000e156186a000000186a0072230008a00927c5899a000002277430d400000030d4017caa17f200000048a183b0f8000003b0f8177103a45800000975204e8c8000004e8c80b3480045801e84a80a100249f2f8530000013aa40573f000000573f000000a7fb0000014e100372d0000001825000000008c00186a501430030d4503680061a8504d300c3505)⟩
def wave14RRLLLRLRRLList : ℕ → Entry := fun _ => wave14RRLLLRLRRLPage0
def wave14RRLLLRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] :=
  cover _ wave14RRLLLRLRRLList wave14RRLLLRLRRLTree _ (by decide +kernel)
def wave14RRLLLRLRRRLLPage0 : Entry := .page
  ⟨⟨0,0x1f40,0x10398,0,0x1070,0x1480,0,0x6c19,0x24ba⟩,Move.read,
  (Bits.readTree 8 0x16fb6186a016fb6000000980000000323c186a000000186a000000000880124f85ba00000008142173c500000173c5006010bff0000005da70c350000000c350029bc0004480493e2d0a6000001e57c30d400000030d400e3d217b280000089970c350000000c3500492000045002ab9af1b200000230f826fb80000026fb80e0b21f470000008d93886b500000086b502d73841c20000011cac0f96f000000f96f05044086c40000023b441d75e000001d75e0939800116007d1ea028400802ca03f0008646b13540000047bf03388000000338800d934234f000000901505c4e0000005c4e0118200045801dc12c88000000123d209bb30000009bb3000000008b0039fb597680000024f7e10e100000010e100000000116006ddca0560007a12a0b1400927cb575c000004b3b41b288000001b288000002bbd8000009a6f825a600000025a6000000004580124fad89f00000138dd033c100000033c1000000b0b000000278c6047bc00000047bc000000011600249eb5edc00000504e804d180000004d18000002c44000000a1b5005a0000000050780000059c2000001467e009370000000419000000008b00030d5014200061a501f9000c355036700186a504d50030d450bf70061a850d6000c3505)⟩
def wave14RRLLLRLRRRLLPage1 : Entry := .page
  ⟨⟨0,0x38a4,0x1050e,0,0x38ec,0x821,0,0x661c,0x2a13⟩,Move.read,
  (Bits.readTree 8 0xc13e8c3500c13e80000068200000052e4186a000000186a000000000870124f85ed7000000959c186a000000186a0015830c6080000068368c350000000c35002d558004480493e2dad600000203ec30d400000030d400f2321bdc0000008dbb8c33b800000c33b84bd800045002ab9ac337000001219513e1d0000013e1d07a1609490000002499a2314800000231480d0f41385000000498503f624000003f6241630c280f80000093d20765600000076560280280045801f47a80a100200b280fc802191ad1f000000129980c2a0000000c2a0035a70ae0a0000025adc12f780000012f7800000001160073f6b6664000004a4bc1fc98000001fc98000000022c00dbb9407e400f425413540124f973e4800000986a0349300000034930000006d7700000137110479f000000479f000000008b00249f5da080000027f4a04d0a0000004d0a000001b7280000050e9c048dc00000048dc000003749800000a3248058600000004d78000006f9e0000014946007a90000000356000000008b00030d5014200061a501f9000c35502b000186a5041e0030d450a8b0061a850bf400c3505)⟩
def wave14RRLLLRLRRRLLList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLLRLRRRLLPage1)
    [wave14RRLLLRLRRRLLPage0]
def wave14RRLLLRLRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001005f174)
theorem wave14RRLLLRLRRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x5a16,0x6419)] :=
  cover _ wave14RRLLLRLRRRLLList wave14RRLLLRLRRRLLTree _ (by decide +kernel)
def wave14RRLLLRLRRRLRPage0 : Entry := .page
  ⟨⟨0,0x55f0,0x100e7,0,0x5d3a,0xe6d,0,0x5232,0x40ea⟩,Move.read,
  (Bits.readTree 12 0x829c61a800000061a80000002c40000001e3e861a800000061a8000000002200493e16d2c0000016bce30d400000030d4005b0811c800000071fa0c350000000c35003a6a0004500493e2fc2600000216f830d400000030d40160c812dc400000476e861a800000061a802e99c0022c0155cd6dcd00000090b58c336800000c33685eef0604f000001258916b7a0000016b7a0b56c0008b0046305ca700000024cfa2b384000002b38415bae19f440000049f4052f0c0000052f0c299b43474000000944a09cfd8000009cfd84dfa8004580206ca80a10020ce2ea1e000001291112deb0000012deb095600d72600000253dc250e800000250e81251c1b130000004a7044a270000004a27024efc0022c00fbc14050800fd49768380000095228928380000092838492006dcf0000012a58125720000012572093250dc80000002568e245ba00000245ba123d000116007bf8a0284007c5abbb10000004b1c848964000004896424924378c00000095ee0917280000091728497186ee40000012b91113990000011399087540008b003d8250142003d9b5def600000258862412a000002412a123841beb0000004b1f847bdc0000047bdc243580022c00f54577ef000000964f88f3d8000008f3d8486206f930000012c2610c6d0000010c6d082e80008b003d2150142003d39502b0003d6a504d5003dcc506fa003e8f5091f00401650b440043235df7200000257e22175200000217521051a1bf88000004afb8427b800000427b8205d00022c00f3c1780d0000009628884958000008495840998703b0000012c0d1077b000001077b080140008b003cbf50142003cd85e0de00000258d820b8a0000020b8a0fe261c268000004b23440e000000040e001f63c0022c00f239785f8000009619081b900000081b903ede070f40000012c3d10367000001036707dfa0008b003c5d50142003c76502b0003ca75e2620000025a002017a000002017a0f87c1c55c000004b3183fde0000003fde01edd00022c00f0b178c2800000966b87f2a0000007f2a03d69871ad0000012ce50fc1f000000fc1f079520008b003bfb50142003c145e3d00000025a781f704000001f7040f2541c874000004b5343ec90000003ec901e4980022c00ef297923000000969d07ccb0000007ccb03c10872720000012d4f0f7dc000000f7dc077010008b003b9a50142003bb2502b0003be35058c003c455e52a0000025afc1e872000001e8720e8ae1cbac000004b8c83d68c000003d68c1d78c0022c00eda5798100000096dd079c600000079c603a2f073460000012e570f250000000f250073b80008b003b3850142003b515e6c80000025bb01e2da000001e2da0e65a1ce58000004b7a43c140000003c1401ca200022c00ec1d79e28000009702877600000007760038c3873f80000012e1d0edbf000000edbf070fa0008b003ad650142003aef502b0003b205e8480000025ca01d630000001d6300deac1d234000004bad03a274000003a2741b7740022c00ea357a8300000097b48733e000000733e0365d875530000012f040e353000000e35306a820008b003a2b50142003a5c502b0003abe50868003b825eb680000025e2a1c29e000001c29e0d2ae1d86c000004bd2c37b240000037b2419f040022c00e7297b4000000097e706d098000006d098326d00045801cccaf752000001303e0d525000000d525061b40f03e00000260d81a0e6000001a0e60bd44001160071aaa028400726ebe3c4000004c5bc31c680000031c681622c3d4d80000098f485ed00000005ed00290200045801bd8a80a1001c3a2826a801cfdafc4c000001330b0ae8d000000ae8d0479f0805000000135ab08ed60000008ed601e2a0008c00356758469000001360707ed60000007ed6000000008c0033e1501fb0036ee51b00003d09527de00493e58bb8000001330b06062000000606200000098ef00000135cc03f570000003f57000000008c00249f598bb0000013e0f0215f000000215f00000099e1000001428c00f490000000f490000009aaa00000144e10092800000008040000009ba6000001478700644000000028f000000008c00030d5014400061a501fc000c35502b400186a504240030d452d9b0061a852f0600c3505)⟩
def wave14RRLLLRLRRRLRList : ℕ → Entry := fun _ => wave14RRLLLRLRRRLRPage0
def wave14RRLLLRLRRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x5a16,0x6419)] :=
  cover _ wave14RRLLLRLRRRLRList wave14RRLLLRLRRRLRTree _ (by decide +kernel)
theorem wave14RRLLLRLRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x5a16,0x6419)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x5a16,0x6419)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x5a16,0x6419)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRLR
def wave14RRLLLRLRRRRLLPage0 : Entry := .page
  ⟨⟨0,0,0x116fd,964,0,0x4231,0,0x632d,0x2cb2⟩,Move.read,
  (Bits.readTree 11 0x2f02e30d402f02e0000012230c350000000c3500000006f30000001747061a800000061a80000000022403d0914045c0493e17ea20000012e9030d400000030d4000000134800000063500c350000000c35000e540584230d401bd8230d400000030d40096560011400f424a02800124f8ba640c35007ddb8c34e000000c34e0363687b0a30d402035030d400000030d400e66c10c1861a804109061a800000061a801e9e822a10c350083588b4cb000000b4cb0384100045802625a80a10027ac280fc002ab9ac836186a0106f014b810000014b810613f0927a30d40211a2272ea00000272ea0b2e800116008f6eb2b4861a80425184b9d0000004b9d01502425b68c350084eb09195000000919502727000458022b62cc15186a010a42118530000011853048b90998430d402159221dd80000021dd80880e001160087cca0284008952a0560008c60b36c061a8042bd8436a400000436a41104026fc0c350085d5886148000008614821f880045802160ace26186a010ca31076700000107670413909d1c30d40219ae20770000002077007e5a001160083faa02840084beb3c4c61a80432984012c000004012c0f4f827b48c3498867e87d540000007d5401cc98004580209d2cf8f186a010e810fe03000000fe0303d3609ffe30d2c21a321df16000001df160628e00116008150b3fe861a80437a43b28c000003b28c0bf740022c0101dd407e401036540d9c010671681e0c3500876f0769c800000769c818be051201869d10d9d0eb96000000eb96030bc0008b003fb45a2da30d4021c4e1cc82000001cc8205a6e1483061a804372038ee40000038ee40af780022c00fbc14050800fd4968d18c350087f50682c800000682c80e8c05262186a01110b0cf1e000000cf1e01dfa0008b003dcc50142003e8f5041e00401650a8d0043235a42a30d4022aca196de00000196de0379a1511c61a80451f82c780000002c780031740022c00ee096ab08c35008bcf84fc30000004fc30000000045801cfdad800186a011e42093fe00000093fe000000008b0036ee502b0003d09511b300493e5b38a30d4026ed40fb5a000000fb5a000001660c61a8050360160ec00000160ec000000022c00927d6c6e8c3500a2170181600000018160000004f1a186a0151d3020860000001192000000008b000c355014200186a502b00030d4517690061a85198a00c3505)⟩
def wave14RRLLLRLRRRRLLList : ℕ → Entry := fun _ => wave14RRLLLRLRRRRLLPage0
def wave14RRLLLRLRRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRRRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x5a16,0x5f17)] :=
  cover _ wave14RRLLLRLRRRRLLList wave14RRLLLRLRRRRLLTree _ (by decide +kernel)
def wave14RRLLLRLRRRRLRPage0 : Entry := .page
  ⟨⟨0,0x55f0,0xff84,0,0x615c,0x101f,0,0x4ce1,0x40ab⟩,Move.read,
  (Bits.readTree 10 0x5c6e30d400000030d40000001428000002107c61a800000061a80000000021c0493e16e12000001705c30d400000030d40043b2122800000076418c350000000c350034018004500493e2ff8200000227c230d400000030d401095c12f68000004702461a800000061a8024cac29d180000091800c26c000000c26c05101000458027ac280a1002ab9adc2e00000125a71790c000001790c09efe0bc420000024da62bbb2000002bbb21233400116008f6eb8118000004a390511ec00000511ec213b8314a000000949409c858000009c8583f91063b400000129e312d280000012d28078ee0008b0043e6501420044a9501f90046305c9da00000255cc2468800000246880e81a19920000004aec0480d400000480d41cbe4336e80000095bf88e568000008e56838af800458020fea80a100212fae74e0000012b401123f000001123f06ab00cff4000002583e2181c000002181c0ce7600116008274ba274000004b25041b040000041b041914c34a580000096ab880770000008077030868004580203ba80a100206ca81580020ce2e9e20000012d430fbbd000000fbbd05e0e0d5360000025bc81f0e0000001f0e00b92c00116007f68bacd8000004bb403b094000003b094154600022c00fd49764c00000097cf871b880000071b88281b86df400000130280d88d000000d88d0495c0008b003dcc50142003e8f50367004016508680043235dec400000262fe195ca00000195ca083f21cb04000004cd8029c700000029c7003b500022c00ee097b160000009b2c04ae78000004ae78000000045801cfdafd1200000139c4084300000008430000000008b0036ee502b0003d0950ed700493e58d850000013d1e05308000000530800000099c400000144760234500000023450000009aa00000014a0a010a400000010a40000009b3c0000014d02009bc00000008be0000009c26000001503b00584000000025d000000008c00030d5014400061a501fc000c35502b400186a5036c0030d4514930061a8515fe00c3505)⟩
def wave14RRLLLRLRRRRLRList : ℕ → Entry := fun _ => wave14RRLLLRLRRRRLRPage0
def wave14RRLLLRLRRRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRRRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x5f17,0x6419)] :=
  cover _ wave14RRLLLRLRRRRLRList wave14RRLLLRLRRRRLRTree _ (by decide +kernel)
theorem wave14RRLLLRLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 3 0x5f17 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x5a16,0x5f17)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x5f17,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRRLR
def wave14RRLLLRLRRRRRLPage0 : Entry := .page
  ⟨⟨0,0x38a4,0xe6bb,0,0x1e74,0x17ba,0,0x5abc,0x3c3e⟩,Move.read,
  (Bits.readTree 10 0xb1898678c8b1898000005c600000019068bf21000000bf21000000004400927c2d1c0000001f31460ed00000060ed005cbc3be600000194e230d400000030d400c118001120124f8b92f80000083e70b398800000b39883a078776600000223502f444000002f4441473a0011400aae6b1e1c00000464684d0c4000004d0c41f94427870000008d39090110000009011039f8050e80000011b981121f000001121f06da20008b00419c5a56e0000023a461ff66000001ff660c760152bc00000478d43bf64000003bf64164e82aeb0000008ff0877bc00000077bc02d9700045801ee6280a1001f47a80fc80200b281b3802191ad6c90000011ef90e246000000e246052330af5a000002406c1a628000001a62808f080011600788ab637000000481fc33dc00000033dc0115a02cb0800000907a065038000006503820df80045801d902d9ef00000121720c62a000000c62a03f660b4f80000024372182ca00000182ca07852001160074b8a028400757ca0560007704b6bcc0000048a3c2e528000002e5280db9c2e0d800000918b8583780000058378185b80045801c9badd4800000123f50a7bb000000a7bb02a840bd0600000247c0126c600000126c60220800116006f62a02840070e8a05600073f6b7e500000049c302155c000002155c026f4303d800000949903ee78000003ee780000000458019f0a80a1001b7728434001e84a865900249f2eb410000013728065ce00000065ce000000e6e80000027ec008aec0000008aec000000011600493ebd2100000050e440c0ec000000c0ec000003a1b000000a3ec010c880000010c88000000045800927af4b10000014a71018520000001852000000e94e0000029932020d200000020d2000000011600124ebd2f40000053d90027c4000000241c000003a71000000a82300290800000024580000075d500000151ce003bf00000001ad000000008b0001865014200030d501f900061a50367000c35504d500186a506430030d45148d0061a8515f700c3505)⟩
def wave14RRLLLRLRRRRRLList : ℕ → Entry := fun _ => wave14RRLLLRLRRRRRLPage0
def wave14RRLLLRLRRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRLRRRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x5a16,0x5f17)] :=
  cover _ wave14RRLLLRLRRRRRLList wave14RRLLLRLRRRRRLTree _ (by decide +kernel)
def wave14RRLLLRLRRRRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xebcd,0,0x44b4,0x19af,5,0x48ae,0x4886⟩,Move.read,
  (Bits.readTree 6 0x14cb16dc30000016dc3000000c670000005af1186a000000186a000000000880124f85b6280000054630c350000000c35000e4284352000001c45430d400000030d400cb6c001140124f8bd120c350080b68aa49800000aa3d02122043770000011915186a000000186a00bc790008b0055735a2480000023e922601200000260120eee6161640000049390379ac00000379ac125300022c010c8d70b980000095fb045d080000045d08002d80045801e84a80fc80249f2fabc00000145740592d000000592d0000008a9d0000014b98025d600000025d60000008d780000015a5401dac0000000d77000000008c000c355014400186a501fb0030d45058d0061a8506f800c3505)⟩
def wave14RRLLLRLRRRRRRPage1 : Entry := .page
  ⟨⟨0,0x38a4,0xf531,0,0x25d3,0x1b26,0,0x5db1,0x3828⟩,Move.read,
  (Bits.readTree 9 0xb7f0086e30b7f00000006a98000001f070c350000000c350000000004400927c2dfb4000002276861a800000061a80084602337000000cb6a186a000000186a006c8a0008a00927c5ed54000004044861a800000061a8024214231a0000008a018c27b000000c27b05a8800045802ab9ad4bc00000115501631e000001631e0a0920b0d200000232ac27b180000027b1811e9400116008c60b73080000046a9c4ac98000004ac98219282f690000008d8788b0f8000008b0f83d5a000458020ce2e0e20000011d620fe0f000000fe0f06c660c71c0000023c4a1f8be000001f8be0da74193c80000047cf43f180000003f1801be040022c00f7314050800fa3d407e401005940d9c010c8d72f00000008f6f8739d800000739d830138670800000120290da33000000da33057590008b003c455d098000002418a1a1ae000001a1ae0a2ba1a66800000486f431ed40000031ed412dc00022c00eaf94050800ee097561800000917905b2b8000005b2b81fdd06d9b00000123e30a608000000a608033fc0008b003874501420039fb5e12c000002518e0f370000000f3700000000116006ddca09aa007a12a13ac00927cbf154000004c288185300000018530000003e290000009bbb021748000002174800000004580124fafd930000013b5402dd00000002dd0000000fafe0000027d5e03e660000003e66000000011600249ebf4080000050d58042240000004224000003f05800000a2d00056c00000004880000007f0f000001482b007bb0000000355000000008b00030d5014200061a501f9000c355036700186a504d50030d4510440061a8511af00c3505)⟩
def wave14RRLLLRLRRRRRRList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLLRLRRRRRRPage1)
    [wave14RRLLLRLRRRRRRPage0]
def wave14RRLLLRLRRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
theorem wave14RRLLLRLRRRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x5f17,0x6419)] :=
  cover _ wave14RRLLLRLRRRRRRList wave14RRLLLRLRRRRRRTree _ (by decide +kernel)
theorem wave14RRLLLRLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 3 0x5f17 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x5a16,0x5f17)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x5f17,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRRRR
theorem wave14RRLLLRLRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x5a16,0x6419)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x5a16,0x6419)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRRR
theorem wave14RRLLLRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 2 0x3500 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] 2 0x3500 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] 2 0x3500 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRRR
theorem wave14RRLLLRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRRR
theorem wave14RRLLLRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLRR
theorem wave14RRLLLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x5014,0x6419)] := by
  refine Covers.join 1 0x341fc ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x5014,0x6419)] 1 0x341fc = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x5014,0x6419)] 1 0x341fc = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRLR
def wave14RRLLLRRLPage0 : Entry := .page
  ⟨⟨0,0,0x109d1,503,50,0x4109,0,0x566a,0x2d19⟩,Move.read,
  (Bits.readTree 7 0x17c37186a017c37000000a83c61a800000061a80000003120000000a79c30d400000030d40000000011201e848a022e0249f0bc4d000000850d186a000000186a000000080e00000033b8461a800000061a800be8c002280249f16d05186a00fff2186850000018685054f50d12861a8041328583f000000583f0130c837bf186a010a5f106d200000106d2017ef0008a004f58501400055735f19461a80435b03d580000003d580044203d4b186a0113c30efcd000000efcd00e600008a0046305ff9461a8045ce03173800000317380000000228010c8d62970c34988e99859f000000059f0000000448f186a0136610a401000000a401000000008b0036ee50142003d095036400493e5a30230d4025d0e103fa00000103fa0000015ae061a8052bac173140000017314000000022c00927d6b0b0c3500a93a8197a000000197a0000005893186a01657a027910000001437000000008b000c355014200186a502b00030d4508620061a8509cd00c3505)⟩
def wave14RRLLLRRLList : ℕ → Entry := fun _ => wave14RRLLLRRLPage0
def wave14RRLLLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x36a3,0x39e9),(0x5014,0x6419)] :=
  cover _ wave14RRLLLRRLList wave14RRLLLRRLTree _ (by decide +kernel)
def wave14RRLLLRRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xec38,1,0x1bac,0x3af3,1,0x4cae,0x47e2⟩,Move.read,
  (Bits.readTree 7 0x5d44861a805d448000002dca000000853a30d400000030d4000000001120249f0bc21186a009493186a000000186a0006760ac8861a803458461a800000061a8016ab4002280249f160530c350082690c27c000000c27c0496904bd7186a0106131869c000001869c0abf00a4dc30d40215022925600000292560ef4c00116009eb0a028400aae6b6680619d4431f8475cc00000475cc180a42e7e0c3500882d07cf30000007cf30268f000458023182e0c5186a0114880dcf7000000dcf7038870c9ce30d40230c0180c800000180c8045780011600802ca0284008646ba1b861a80485642609000000260900108039988c350093af0427600000042760000000045801b77280a1001e84a820f00249f2ff3b186a01332106c3e0000006c3e0000008546186a01407b04aaa0000004aaa000000008c00249f584e5186a0147ef028140000002814000000858b186a014e3001348000000134800000087b5186a01566b00c5d00000005de000000008c00061a50144000c35501fc00186a5036b0030d4509da0061a850b4500c3505)⟩
def wave14RRLLLRRRLList : ℕ → Entry := fun _ => wave14RRLLLRRRLPage0
def wave14RRLLLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5014,0x5a16)] :=
  cover _ wave14RRLLLRRRLList wave14RRLLLRRRLTree _ (by decide +kernel)
def wave14RRLLLRRRRLPage0 : Entry := .page
  ⟨⟨0,0,0xcdcd,0x137c,1,0x45f4,0,0x5d1d,0x449d⟩,Move.read,
  (Bits.readTree 6 0xb0148c3500b0148000006dbc00000083b45f6d4000005f6d400000002240493e1784000000136c62fea8000002fea800000128307dad8606b0c2fc000000c2fc0234a8004500493e2d15030d4020212233720000023372030801ab80c3500818089d7c0000009d7c0306180045002ab9afcf630d4020e301d20e000001d20e065da10c2461a8042ea82b500000002b500031500022c010c8d63098c35008ba60474a800000474a8000000045801e84a80fc00249f2d336186a01232906e3f0000006e3f000000b80830d40273a409c6e0000009c6e000000011600493eb6cb061a805065c0ae8c000000ae8c00000396b186a015c62021e0000000122f000000008a000c355014100186a502af0030d45063f0061a8507aa00c3505)⟩
def wave14RRLLLRRRRLList : ℕ → Entry := fun _ => wave14RRLLLRRRRLPage0
def wave14RRLLLRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] :=
  cover _ wave14RRLLLRRRRLList wave14RRLLLRRRRLTree _ (by decide +kernel)
def wave14RRLLLRRRRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x1037d,0,0x2602,0x31c2,0,0x54b5,0x3b9a⟩,Move.read,
  (Bits.readTree 7 0x17fd1186a017fd10000009ff0000002c3c8c350000000c350000000004480927c2f080000002832c61a800000061a8005d6429e2000000d76f186a000000186a00614c0008a00927c5840e0000020c4c30cea0000030cea0fed21351c000004357061a800000061a802377c29c580000089ae0b16f000000b16f04373800458027ac280a1002ab9adad300000115921317d000001317d06dbb0bc9e00000232a420f040000020f040af6e00116008c60b89380000046d2c381b000000381b01052c335e8000008f0385cfc8000005cfc811e90004580200b280a1002191aea500000012d1808efa0000008efa000000008b003d095036700493e5817d00000139d0057e400000057e4000000835a0000014143026c600000026c600000086760000014ec7021f80000000f2c000000008c000c355014400186a501fc0030d4507b40061a85091f00c3505)⟩
def wave14RRLLLRRRRRLPage1 : Entry := .page
  ⟨⟨0,0x2af8,0xedde,0,0xe09,0x32b8,0,0x516d,0x45c8⟩,Move.read,
  (Bits.readTree 10 0x2d10830d402d10800000160d0000002d7b186a000000186a000000000890124f85e10000000428d0c350000000c35000dc28539e0000018d9030d400000030d400d4a4001140124f8bf5e00000080580bcf7000000bcf704c078495f0000010620186a000000186a00b90409fb40000021bd62d55c000002d55c13a4a00116009eb0a028400aae6b5d240000043dfc5411c000005411c24cfc2d3d00000088e5890cc80000090cc83ce4800458023182de8b000001134a10958000001095806b8b0c1b8000002283c20aba0000020aba0d50e18744000004534c3ed94000003ed94192d80022c0103654050801067171740000008b4a87f2b8000007f2b834ae863d7000001161a0e856000000e856059510008b003f525c9d00000022f461ce7a000001ce7a0b54219b84000004596c3d38c000003d38c19b08335f0000008bad06c660000006c660282580045801eb5280a1001ee6280fc801f47a81b380200b282c6002191ae6b40000011a530d11e000000d11e04a0e0d03400000232601866e000001866e082f40011600788aba3b00000046c742cdc0000002cdc00d80c0022c00ee0975830000008ed1848298000004829809b380045801cfdaef650000012662078af00000078af000000008b0036ee50367003d0950a8d00493e5f64800000263100c810000000c810000001ff54000004db94110240000011024000000022c00927d7fb48000009f140123800000012380000004041000000a0ed8086980000008698000005e050000014bac018ae0000000af7000000008b00061a50143000c35501fa00186a503680030d4510450061a8511b000c3505)⟩
def wave14RRLLLRRRRRLList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLLRRRRRLPage1)
    [wave14RRLLLRRRRRLPage0]
def wave14RRLLLRRRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010379a62)
theorem wave14RRLLLRRRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x3846),(0x5a16,0x6419)] :=
  cover _ wave14RRLLLRRRRRLList wave14RRLLLRRRRRLTree _ (by decide +kernel)
def wave14RRLLLRRRRRRPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xed07,0,0x1518,0x3162,0,0x4c29,0x4717⟩,Move.read,
  (Bits.readTree 9 0x16f54186a016f54000000a140000001d780c350000000c350000000004480927c2f0800000023a5061a800000061a8003c6c25e8000000d1ec186a000000186a005da20008a00927c5e7cc000004194061a2c0000061a2c2014421ef00000086ad0c082000000c0820459f04a1a0000010ee8171d700000171d708908099160000022332284f400000284f40e34200116009896a0284009eb0a03f200aae6b3f580000044b204b1d0000004b1d019920289e00000089f3089f800000089f802c4d000458023dbad2bf000001156a10208000001020804f330a9480000022bc41f1c0000001f1c009442155c000000457b83a1f8000003a1f80fd040022c010f99405080112a5407e40118c16b250000008b91072e480000072e481f80056ff00000118950d9d9000000d9d9036e50008b00425f5afd800000231cc19e300000019e3005de416370000004664031fc80000031fc80a9400022c010365405080106716c8b8000008f5f856a700000056a70057c0004580200b281b3802191adc0d000001267f0918e000000918e000000caa60000025a5c103d000000103d00000000116006ddca0284007a12a10d000927cbbea4000004e3b81ad78000001ad78000003f1c8000009db1823e480000023e4800000004580124fafdc2000001439f026a100000026a100000080c100000153360201f0000000eb1000000008c000c355014300186a502b10030d450e200061a850f8b00c3505)⟩
def wave14RRLLLRRRRRRPage1 : Entry := .page
  ⟨⟨0,0x2af8,0xdcf1,3,0x4d2,0x3669,1,0x43a6,0x5045⟩,Move.read,
  (Bits.readTree 8 0xadfd8b9440adfd800000619c00000085885ec34000005ec3400000002240493e1784030d400ec1830d400000030d40030d2151400000063220c350000000c350032840004500493e2f91230d40213222de5e000002de5e1023a11d3061a8042c04558ac00000558ac2300c0022c0155cd6a888c3500865d896bb00000096bb03b7b857fc186a010f020fd67000000fd6705a5c0008b0046305b85430d26220161e470000001e4700aa8a1772461a80447bc37b880000037b88125880022c0106716fc00c35008a39869a280000069a28219b86191186a01154a0c035000000c035034830008b003e8f50142004016502b00043235c5ec30d402316814658000001465803aaa19c8861a504760823d9c0000023d9c03c640022c00e7ed758d8c3500924e03d178000003d178000000045801b77280fc801e84a832180249f2f548186a0130b0064a100000064a1000000fe7230d4027922089940000008994000000011600493ebfb0c61a80511f4093fc00000093fc000003fe50c3500a43f0089f000000089f0000005dce186a015200013560000000905000000008b00061a50142000c35501f900186a503670030d450b430061a850cae00c3505)⟩
def wave14RRLLLRRRRRRList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLLRRRRRRPage1)
    [wave14RRLLLRRRRRRPage0]
def wave14RRLLLRRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010379a62)
theorem wave14RRLLLRRRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3846,0x39e9),(0x5a16,0x6419)] :=
  cover _ wave14RRLLLRRRRRRList wave14RRLLLRRRRRRTree _ (by decide +kernel)
theorem wave14RRLLLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] := by
  refine Covers.join 2 0x3846 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] 2 0x3846 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x3846),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] 2 0x3846 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3846,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRRRRRR
theorem wave14RRLLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRRRRR
theorem wave14RRLLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRRRR
theorem wave14RRLLLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 1 0x341fc ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x5014,0x6419)] 1 0x341fc = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x36a3,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x5014,0x6419)] 1 0x341fc = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRRR
theorem wave14RRLLLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] 2 0x36a3 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] 2 0x36a3 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLRR
theorem wave14RRLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] 0 0xde2 = ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] 0 0xde2 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLLR
def wave14RRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x10577,0,0x6b8d,0x4108,0,0x3005,0x464a⟩,Move.read,
  (Bits.readTree 5 0x49e2186a000000186a0000000aa6a30d3a0000030d3a000001bc70000006d99186a000000186a0000000008900f424501180124f85e190000004f7c8c350000000c35000eee863c0000001b03a30d400000030d40100d8001140124f8b39c4000003eb3861a800000061a802f7082e49000000880e89f8c0000009f8c0382400045802ab9aee180000011b6d0a94c000000a94c000000008b00493e5974c0000012e7b05b060000005b06000000ba250000014869016dd000000099c000000008c00186a501440030d4503690061a8504d400c3505)⟩
def wave14RRLLRLList : ℕ → Entry := fun _ => wave14RRLLRLPage0
def wave14RRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] :=
  cover _ wave14RRLLRLList wave14RRLLRLTree _ (by decide +kernel)
def wave14RRLLRRLLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x11822,0,0x6fcf,0xeca,0,0x3f3c,0x2fd4⟩,Move.read,
  (Bits.readTree 5 0x910430d400000030d400000012460617380000061738000002b100000090d71861b000001861b0001e0008600f424501150124f85a298000005f3c8c350000000c3500052f87c44000003859461a800000061a8016fc4002240249f176b600000109b2186a000000186a0078560848a0000023b882deba000002deba111720011600aae6b443c000004a8f03240c000003240c00adc2cd7000000945f849c400000049c40000000045801e84a80a100249f2fcc7000001328605650000000565000000082890000013c9e025e100000025e1000000983d0000014ba7018c8000000071e000000008c000c355014400186a501fb0030d4504d60061a85064000c3505)⟩
def wave14RRLLRRLLLLList : ℕ → Entry := fun _ => wave14RRLLRRLLLLPage0
def wave14RRLLRRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] :=
  cover _ wave14RRLLRRLLLLList wave14RRLLRRLLLLTree _ (by decide +kernel)
def wave14RRLLRRLLLRLPage0 : Entry := .page
  ⟨⟨0,0,0x131ef,0,0,0x1766,212,0x7280,0xf59⟩,Move.read,
  (Bits.readTree 6 0xbfff8c3500bfff80000047a00000013ed0c350000000c35000000056500000026a28c350000000c3500000000044007a122809e00927c2ed08000003d118c350000000c3500000004afc0000028e8c61a800000061a80048042cd40000018bde30d400000030d4006a7a0011200f424a027c0124f8bc6a000000e7e5186a000000186a004e7e0802c00000414cc5ceb8000005ceb818704002280155cd657300000114441087800000108780318a0a3d40000046ca4315c400000315c40000000228010c8d6d100000011e7a0a59e000000a59e000000008a003d09501f600493e5c52000000498102013000000201300000031030000012def05a0a0000005a0a000000008a00249f5c0e8000004d4c00c6a8000000c6a800000325a00000144b2032d9000000182f000000008a000c355014000186a502ac0030d4506390061a85085700c3505)⟩
def wave14RRLLRRLLLRLPage1 : Entry := .page
  ⟨⟨1,0,0x11caa,0,0,0x2705,0,0x6f4e,0x1898⟩,Move.read,
  (Bits.readTree 8 0x5e23861a805e238000003e8a30d400000030d400000011170000004bbe186a000000186a0000000008900f424501160124f85a490000003fcd8c350000000c35000000066640000030e5c61a800000061a800bcd0002240249f1653200000104bc186a000000186a004de30b0e80000041f3c61a800000061a80168ac2fba0000010dc61664a000001664a0560f0008a004f58501400055735d0140000043ea44dc50000004dc501041c35e300000112111091f000001091f02ad10008a0046305e1c00000044c203d528000003d528083b0399100000114470e393000000e393018020008a00419c5e96c0000045cf02fc24000002fc240000000228010059407d8010c8d7ccd0000011bda0bac2000000bac2000000ff5400000477a42af4c000002af4c000000022800e7ed600c800000969a04f6b0000004f6b0000000045801b77280fb801e84a82c280249f2c01d00000133dc08cfe0000008cfe000000803000000276980f5c0000000f5c00000000116005572bffa800000a0f50348f000000348f0000007f9800000292bc0acf0000000acf00000000114003d08a028000493ebfda800000a7dd8212880000021288000007f10000002a85a05b1c0000005b1c000000011400249ebf8a800000ab1880c090000000c09000000405b0000015dda015d10000000af2000000008b00061a50141000c35502ad00186a505870030d450d5a0061a850ec400c3505)⟩
def wave14RRLLRRLLLRLList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLRRLLLRLPage1)
    [wave14RRLLRRLLLRLPage0]
def wave14RRLLRRLLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001030a522)
theorem wave14RRLLRRLLLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x335e,0x3500),(0x6419,0x6e1b)] :=
  cover _ wave14RRLLRRLLLRLList wave14RRLLRRLLLRLTree _ (by decide +kernel)
def wave14RRLLRRLLLRRPage0 : Entry := .page
  ⟨⟨0,0,0x1335b,0,0x5c9,0x2c86,0,0x6689,0x15f4⟩,Move.read,
  (Bits.readTree 5 0x30d2c30d4030d2c000001e8800000077e230d400000030d4000000121b0000005d35186a000000186a0000000008900f4245013d0124f85b2900000043a38c350000000c350000000769c000002c33461a800000061a80052e022cf000000d2c8186a000000186a0038670008a007a125013f00927c5abe4000003d85861a800000061a80149342fd000000110fd13fc90000013fc9047760008a0055735df9c000004705c3272c000003272c0000020a38960d0952c04c100003b84c100000000045801e84a80a080249f2c5930000012c970810100000081010000008ac60000026a2e0b450000000b450000000011600493eb130c000004f3340c490000000c490000003e000000014bc0024e800000012b9000000008a000c355014100186a502af0030d4505880061a8507a800c3505)⟩
def wave14RRLLRRLLLRRPage1 : Entry := .page
  ⟨⟨0,0,0x1292d,0,0,0x3854,0,0x69e1,0x1ed5⟩,Move.read,
  (Bits.readTree 9 0x6008061a806008000000340e186a000000186a0000000bc98000002e4a8c350000000c3500000000044807a122808b80927c2f09c000002315061a800000061a8000000244a000000b79c186a000000186a001edc0a6800000036d1461a800000061a801108c0022801e849405000249f17202000001011a186a000000186a005f7d0e9d8000004199c61a5c0000061a5c1b2883fc00000010934186940000018694073cb083be00000217862b434000002b4340c21600116009896a0282009eb0a03ee00aae6b12e800000433145161c000005161c1604c22f300000086ea89528800000952882538800458023dbac754186a010eae12a9e0000012a9e04a65090200000021e3c228dc00000228dc07f7600116008ad8b22e00000043ee04261400000426140e8a824b3800000882487f708000007f7081a51000458021f3280a1002254a81580023182ca11000001110a0f4ad000000f4ad02f4d0959a000002232a1d60a000001d60a05456001160084beb2e30000004492438c0c0000038c0c0966c2621000000898286c480000006c4800f790004580206ca80a10020ce2cce400000114200c6e9000000c6e9012af09d1c0000022b28166960000016696001f200116007d1ea028400802ca083c008646b35b061a80481d82ba18000002ba18000002901800000980b84b300000004b300000000045801b77280a1001e84a84eb00249f2d109000001380807e010000007e01000000a1c20000027c1a0af7a000000af7a000000011600493eb41200000050e140beb4000000beb40000028c1800000a19980ac90000000ac9000000531100000149bf018ad0000000bbd000000008b00061a50142000c35501f900186a503670030d4510420061a85126300c3505)⟩
def wave14RRLLRRLLLRRList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLRRLLLRRPage1)
    [wave14RRLLRRLLLRRPage0]
def wave14RRLLRRLLLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001030a522)
theorem wave14RRLLRRLLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x3500,0x36a3),(0x6419,0x6e1b)] :=
  cover _ wave14RRLLRRLLLRRList wave14RRLLRRLLLRRTree _ (by decide +kernel)
theorem wave14RRLLRRLLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x3500 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] 2 0x3500 = ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x335e,0x3500),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLLLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] 2 0x3500 = ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x3500,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLLLRR
theorem wave14RRLLRRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLLLR
def wave14RRLLRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0x11e24,0,0x60d,0x44ae,0,0x45db,0x2b22⟩,Move.read,
  (Bits.readTree 4 0x3082a30d403082a000001d570c350000000c3500000005f18000001566861a800000061a80000000022403d0914045c0493e16500000008b0a186a000000186a000000082f0000002f19461a800000061a800a830002280249f16a4200000101ed1496e000001496e042c20d56c0000047a6830034000003003400000002280124f962398000009d550383c000000383c000000596a0000015d68045c20000002545000000008b00186a501420030d4502ae0061a85041600c3505)⟩
def wave14RRLLRRLLRList : ℕ → Entry := fun _ => wave14RRLLRRLLRPage0
def wave14RRLLRRLLRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6e1b,0x781e)] :=
  cover _ wave14RRLLRRLLRList wave14RRLLRRLLRTree _ (by decide +kernel)
theorem wave14RRLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLLR
def wave14RRLLRRLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x10574,0,0x6045,0x2614,0,0x4605,0x43ed⟩,Move.read,
  (Bits.readTree 6 0xe30861a800000061a80000002c3c000001d26461a800000061a8000000002200493e1797e0000015c0c30d400000030d4003404149900000072248c350000000c35003baa0004500493e2c3cf000001103a186a000000186a00a1fb09f60000002301830d400000030d4017faa0011600aae6b7d3c00000477584bcdc000004bcdc1f7a034340000009235872cc80000072cc82b2100045802191af39c0000012ac3094c100000094c100de90008b003d09501f900493e592190000013c700564a000000564a0000009f8800000141e90249b000000249b000000a2040000015045014a0000000091c000000008c000c355014400186a501fc0030d45058f0061a8506fa00c3505)⟩
def wave14RRLLRRLRLLList : ℕ → Entry := fun _ => wave14RRLLRRLRLLPage0
def wave14RRLLRRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] :=
  cover _ wave14RRLLRRLRLLList wave14RRLLRRLRLLTree _ (by decide +kernel)
def wave14RRLLRRLRLRLLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x1031d,0,0x561a,0xd1d,0,0x4d59,0x3dff⟩,Move.read,
  (Bits.readTree 7 0x2254186a000000186a000000086a000000776d186a000000186a000000000880124f8589300000059888c350000000c35000d9886bbc000003888c61a800000061a801797c002240249f170170000011051186a000000186a007cc60e82400000487c061a800000061a8026a20002280155cd62f280000094150a285000000a285040b704cfd0000012b8a1145500000114550680b0a18c0000025d1a1d42c000001d42c0a13a0011600802ca0284008646b548c000004ce3c28e7c0000028e7c04b382f9d8000009c148488a800000488a800d700045801b77280a1001e84a81b380249f2ebc90000013aee05a2c0000005a2c00000087fa0000013d98024c100000024c10000008a5d0000014c3f01a620000000b67000000008c000c355014400186a501fb0030d4506fa0061a85086400c3505)⟩
def wave14RRLLRRLRLRLLLLList : ℕ → Entry := fun _ => wave14RRLLRRLRLRLLLLPage0
def wave14RRLLRRLRLRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRLLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRLLLLList wave14RRLLRRLRLRLLLLTree _ (by decide +kernel)
def wave14RRLLRRLRLRLLLRPage0 : Entry := .page
  ⟨⟨0,0x1f40,0x10113,0,0xa23,966,0,0x7695,0x1cb4⟩,Move.read,
  (Bits.readTree 9 0x2cf0630d402cf06000001f0800000121f0c350000000c350000000004300927c2e7300000078ec166810000016681003610fca000000b19e186a000000186a0051340008800927c5eec8000007b818c350000000c3500476d8597a00000232c62984200000298420febc18c10000008e2288f618000008f61834780681000000240b62000200000200020b67c0011400802ca0280008646bb5a000000902206fd80000006fd8023290703600000243a419a1c0000019a1c076b000114007704bcdd000000912e06258800000625881b30074fc0000024612176c600000176c6060de0011400726ebda100000091c585966800000596681571878320000024914154200000015420049b200114006f62a02800070e8a05580073f6be8a0000009347047c700000047c70000007dc20000024f68112ae00000112ae0002c00114006aceb02600000049d2820aec0000020aec000000022c00cf85407dc00dbb9418ec00f425421740124f96267000000939d038ab00000038ab00000048bf00000129d8061c000000061c0000000008b002ab95918e0000025bda0a4ce000000a4ce0000012320000004c64410b280000010b28000000022c007a114050800927d64600000009a6f01974000000197400000048a40000013807022bd00000022bd000000008b00124f5926600000272c8031d400000031d400000123f4000004ec70044240000004424000000022c00249d64758000009edd805da00000005050000004a02000001405700a520000000483000000008b00030d5014200061a502b0000c355041e00186a506fa0030d4510380061a85119f00c3505)⟩
def wave14RRLLRRLRLRLLLRPage1 : Entry := .page
  ⟨⟨0,0x2af8,0x10c98,0,0x2292,0xa4d,0,0x71d1,0x2090⟩,Move.read,
  (Bits.readTree 8 0x2f24630d402f246000001c9c000000fe4861a800000061a80000000021c0493e17e30000002166061a800000061a80067043280000001839430d400000030d400c0d0001120124f8b6cf80000079600c350000000c35003f8986f780000021efe30d400000030d4013d5a0011400aae6b0eb800000471a451e980000051e982219c25538000008fcf88d5a0000008d5a038dd84e46000001227a0ef06000000ef06059700008b004016501420043235a5702288c2448a1dc80000001dc800b160152d8000004947832554000003255410c200022c00ee096b86800000935704dbe8000004dbe808c880045801cfdadbbc000001255707b190000007b19000000008b0036ee502b0003d09504d500493e5c194000002512e0caa0000000caa0000001705441e8c4bae01479c000001479c0000030ff000000986401f5d8000001f5d8000000045800f42280a100124fae1fe00000133c502fa80000002fa8000000c3d60000026d80040d000000040d0000000011600249eb8650000004ea74046ec000000452400000312f0000009e348061080000004e4000000635b0000013eaf0094d00000003ee000000008b00030d5014200061a501f9000c355036700186a5058c0030d450bf90061a850d6200c3505)⟩
def wave14RRLLRRLRLRLLLRList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLRRLRLRLLLRPage1)
    [wave14RRLLRRLRLRLLLRPage0]
def wave14RRLLRRLRLRLLLRTree : Tree 4 :=
  (Bits.readTree 1 0x20000100342f3)
theorem wave14RRLLRRLRLRLLLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRLLLRList wave14RRLLRRLRLRLLLRTree _ (by decide +kernel)
theorem wave14RRLLRRLRLRLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLLLR
def wave14RRLLRRLRLRLLRPage0 : Entry := .page
  ⟨⟨1,0,0x11ee8,530,0,0x3cd6,0,0x6128,0x279d⟩,Move.read,
  (Bits.readTree 7 0xbc850c3500bc850000004e1c30d400000030d4000000195b000000567c186a000000186a0000000008900f424501170124f85e8f80000046030c350000000c3500000004a6830d4015fe030d400000030d40044cc14c98c35006a428c350000000c3500243580045003d09280a000493e2e08230d401f85230d400000030d400c8d61b610c350084948c301800000c3018403f00045002ab9ac042186a010d0a125d200000125d20534308c2830d4021e741fba0000001fba007e101241c61a80445983a4a8000003a4a80dbb40022c01005940508010c8d65490c35008c19852a200000052a20002405151186a011e91093b900000093b9000000008b0036ee50142003d095036700493e5a85630d40264c60f808000000f808000001501061a804e028159840000015984000000022c00927d69b48c35009e94817848000001784800000556f186a014b4502ae50000001550000000008b000c355014200186a502b00030d4507af0061a8509d000c3505)⟩
def wave14RRLLRRLRLRLLRList : ℕ → Entry := fun _ => wave14RRLLRRLRLRLLRPage0
def wave14RRLLRRLRLRLLRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x691a,0x6e1b)] :=
  cover _ wave14RRLLRRLRLRLLRList wave14RRLLRRLRLRLLRTree _ (by decide +kernel)
theorem wave14RRLLRRLRLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLLR
def wave14RRLLRRLRLRLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xf125,0,0x40c2,0xca2,29,0x563a,0x4048⟩,Move.read,
  (Bits.readTree 7 0xe611709c000001709c000000f90000000a73630d400000030d40000000010e0249f0b0b10000009dd1186a000000186a001d6a0d510000006b410c350000000c3500323f8004480493e2e03400000227ec30d400000030d40150a4117740000048918560900000056090269bc269d00000092ed89ae58000009ae5845b68509a000001281e0ffcc000000ffcc06b970008b004016501420043235a960000002569c1b2e4000001b2e40aa0a164fc000004b9342db00000002db000fb680022c00e7ed6f3a00000099710411b800000411b805ea00045801b77280fc801e84a820f00249f2eaca00000136dd065f200000065f2000000810300000136cb042cd00000042cd000000008c00249f580a20000013f7f023c300000023c3000000817f00000144a7010d200000010d200000083340000014b5700d9600000005e6000000008c00061a50144000c35501fc00186a5036b0030d45086b0061a8509d500c3505)⟩
def wave14RRLLRRLRLRLRLLList : ℕ → Entry := fun _ => wave14RRLLRRLRLRLRLLPage0
def wave14RRLLRRLRLRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRLRLLList wave14RRLLRRLRLRLRLLTree _ (by decide +kernel)
def wave14RRLLRRLRLRLRLRLPage0 : Entry := .page
  ⟨⟨0,0x38a4,0x1021e,0,0x2d5c,0x821,0,0x6da2,0x2b31⟩,Move.read,
  (Bits.readTree 8 0x5d730488485d7300000035c000000217e0c350000000c350000000004380927c2fcd00000044cb0c350000000c35000fe50682c000003184461a800000061a801a4d8002240249f1705c00000102fd186a000000186a00a8ac08f7600000239662df74000002df7415e2213c700000047f1c4ff20000004ff2025d402971000000916b0890e000000890e03f648004580200b280a1002191ad7ab00000124a6107f200000107f207b970b33a0000024ae41d148000001d1480cd8c00116007704b6fe00000049a6435880000003588016e3c2f460000009433061f200000061f2027fc00045801c3a280a1001cfdae10400000129f30a671000000a67103c5b0cd4000000251ea1047600000104760348e001160067c2a0284006ddca083c007a12a0c8600927cbb4f0000004a6541840c000001840c0000036e0000000983a8214d000000214d000000004580124faef0c000001338602d350000002d35000000ddfc0000026ca803d640000003d64000000011600249ebb9cc000004e8e00415000000041500000037af0000009e078055b000000047a00000070750000013e5f00897000000039b000000008b00030d5014200061a501f9000c355036700186a504d50030d450bfa0061a850d6300c3505)⟩
def wave14RRLLRRLRLRLRLRLList : ℕ → Entry := fun _ => wave14RRLLRRLRLRLRLRLPage0
def wave14RRLLRRLRLRLRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x335e,0x342f),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRLRLRLList wave14RRLLRRLRLRLRLRLTree _ (by decide +kernel)
def wave14RRLLRRLRLRLRLRRPage0 : Entry := .page
  ⟨⟨0,0x38a4,0xefab,0,0x1ddd,0x818,0,0x6845,0x3133⟩,Move.read,
  (Bits.readTree 12 0x2c8b21d53e2c8b20000017d4000000bd705f4a0000005f4a0000000021c0493e17650000001e4605fcd0000005fcd0067e42d68000001808830d400000030d400c590001120124f8b50f80000081e58c350000000c350052e887c2e00000237c42a66e000002a66e13482112ac00000479144bc64000004bc64226142436800000900608f978000008f9784128849fa00000121951036c000001036c0717c0008b003e8f50142004016501f900432359844000002442e2008a000002008a0e26c133ac0000048b4c3c0c8000003c0c8199f40022c00f115670080000091d4075d580000075d5831fc04e7b00000123bb0e67e000000e67e060c10008b003b2059df4000002486c1c352000001c3520bba813ddc00000491d4371dc00000371dc16a140022c00e9714050800eaf940ac000ee096809800000928506dc78000006dc782d2e0504c00000124d10d87d000000d87d058390008b0039ca5a11e00000249f01ac4a000001ac4a0ad7e14360000004971c34ef40000034ef4155440022c00e5a14050800e665688c80000092b4068ee00000068ee02a128515f00000125f10cf58000000cf580528c0008b0039065a3520000024b9219cf40000019cf40a40e14720000004978c332580000033258142880022c00e2f168f300000092ea865898000006589827c58521300000126550caee000000caee04fbf0008b00388c501420038a4502b00038d55041e0039375a4640000024cac19374000001937409de61493c00000499c431d700000031d70134700022c00e16d693980000093110637f800000637f826800529600000125bb0c6cf000000c6cf04d070008b00382a501420038435a58c0000025028187a400000187a4095fc14be4000004a0ac314900000031490131d00022c00dfe569850000009378861a200000061a2025660532500000126aa0c1bd000000c1bd049a10008b0037c9501420037e1502b00038125a6860000024d26180a400000180a40913a14db00000049b7c2fda4000002fda4120400022c00de6169c8800000935105f9a8000005f9a8240e053bd00000127040be7a000000be7a047bf0008b003767501420037805a7ca0000024de817cd20000017cd208fe214fc00000049c902e0a8000002e0a8109d40022c00dcd96a0c000000939205c160000005c160215b8544800000127e30b7fb000000b7fb042eb0008b0037065014200371e502b000374f5058c0037b150b440038745126a0039fb5a8da0000024f6616fc80000016fc808624152540000049ec02dc44000002dc4410a2c0022c00db556a5b80000093f685a950000005a95020a800045801b5ead50700000128750b333000000b333040120aa90000002502816080000001608007b7600116006cb6a0284006d18b5670000004a2b82ba70000002ba700f3102af3000000945d8561a800000561a81d7e00045801afcad62800000128e70a82e000000a82e038250008b0035c8501f900362a5ad9000000252e814836000001483606a8015da0000004a6b0281c400000281c40ca9c0022c00d4156c00800000955d84c6e8000004c6e8167500045801a52280fc801ab3ad9370000012bbf088b700000088b701e9c0b8000000025ab80f1f4000000f1f40207e001160064b4a02840067c2a123e006ddca3ffe007a12a45b400927cb7b74000004b45419c900000019c90000003493000000965f82c0c0000002c0c000000004580155cae814000001333a042360000004236000000008b00249f5d2900000026df405ad20000005ad2000001a440000004ea2c07d2c0000007d2c000000022c00493d74b48000009e4880b720000000b72000000694f0000013e9100f850000000f85000000008b0009275d3300000027f12016c400000016c4000001a648000005021001e8c0000001e8c000000022c00124d74e0800000a0f2002ac800000023c00000069fb000001422a003160000000265000000d3a400000284940030c0000000260000001d8500000142f40004a00000000200000000089000061501400000c3501f7000186502ae00030d5041c00061a5058a000c35506f800186a5091d0030d452cd90061a852e4200c3505)⟩
def wave14RRLLRRLRLRLRLRRList : ℕ → Entry := fun _ => wave14RRLLRRLRLRLRLRRPage0
def wave14RRLLRRLRLRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x342f,0x3500),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRLRLRRList wave14RRLLRRLRLRLRLRRTree _ (by decide +kernel)
theorem wave14RRLLRRLRLRLRLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] := by
  refine Covers.join 2 0x342f ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] 2 0x342f = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x335e,0x342f),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLRLRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] 2 0x342f = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x342f,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLRLRR
theorem wave14RRLLRRLRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLRLR
def wave14RRLLRRLRLRLRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xfbca,0,0x8fd,0x28e6,0,0x600d,0x33ae⟩,Move.read,
  (Bits.readTree 7 0xb4d60c3500b4d60000004524000000b60861a800000061a8000000002240493e1654c00000101662ee70000002ee70018c011330000005c6f8c350000000c35002f9e8004500493e2e73e000001fe4030d400000030d4013fa811d3c0000044ce452e780000052e78232b027230000008a92092b100000092b103d13051a9000001176a101d600000101d6068000008b004016501420043235aa1800000234b41a3f8000001a3f80932e1644800000475542c48c000002c48c0d2d40022c00e7ed6e94800000919203d948000003d948000000045801b77280fc801e84a820f00249f2e7f00000012a42066520000006652000000d39a000002642808d440000008d44000000011600493eba558000004eb3c0982800000098280000035208000009f38008df00000008df0000006c45000001455b011d400000007d8000000008b00061a50142000c35501f900186a503670030d4508670061a8509d200c3505)⟩
def wave14RRLLRRLRLRLRRList : ℕ → Entry := fun _ => wave14RRLLRRLRLRLRRPage0
def wave14RRLLRRLRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x691a,0x6e1b)] :=
  cover _ wave14RRLLRRLRLRLRRList wave14RRLLRRLRLRLRRTree _ (by decide +kernel)
theorem wave14RRLLRRLRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLRR
theorem wave14RRLLRRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x335e,0x3500),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x335e,0x3500),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRLR
def wave14RRLLRRLRLRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xedbe,0,0x3fdc,0xcc4,0,0x4b8a,0x40db⟩,Move.read,
  (Bits.readTree 8 0xa66176420000017642000000ec8000000a99030d400000030d40000000010e0249f0bfbe0000013d9c30d400000030d4002c5e1975000000daca186a000000186a005bbe0008900927c5b7440000043d3c61a800000061a801ffd837440000011fbb181fa00000181fa09b0b0008a005573585b400000246262ad30000002ad3010f3e1170c00000498d4498a000000498a01bb7c0022c0118c164a380000093e18883e000000883e031b584afe000001294b0fb91000000fb91057e40008b00419c5999c00000255e01ce80000001ce800986c13ad0000004b060351440000035144103880022c00fa3d4050801005940ac0010c8d685f0000009708060ce80000060ce81a79853210000012f810a8ec000000a8ec013fb0008b003b825aaea00000264f212552000001255200050001160073f6b69dc000004de58209140000020914000000022c00dbb940ac000f42541be80124f9730f0000009d3b034268000003426800000400a0000009d0f821ec80000021ec800000004600124faffaa00000144c20247e000000247e000000806d0000014ae60115e000000115e000000820a000001527000caa000000058c000000008c00061a50144000c35501fb00186a5036a0030d450bfc0061a850d6500c3505)⟩
def wave14RRLLRRLRLRRLLLList : ℕ → Entry := fun _ => wave14RRLLRRLRLRRLLLPage0
def wave14RRLLRRLRLRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRRLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRRLLLList wave14RRLLRRLRLRRLLLTree _ (by decide +kernel)
def wave14RRLLRRLRLRRLLRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x110aa,0,0x2880,0x1aa8,0,0x68fe,0x280a⟩,Move.read,
  (Bits.readTree 8 0x604d461a80604d40000034300000014e5861a800000061a8000000002200493e16eae0000012a7830d400000030d4003dd0113580000066550c350000000c350031368004500493e2f462000001fdcc30d400000030d40102401141c00000456c461a380000061a38282640022c0155cd69958000008c588b6de000000b6de04cba0569b0000011bab13ae60000013ae6080460008b0046305b4d80000023d862190a000002190a0cf6c17bf40000047fb03dfe4000003dfe41716c30ac800000907a074c500000074c502a9480045801f47a80a100200b280fc802191ae367000001238f0bec3000000bec3039630d2360000024e121249800000124980003a001160073f6bbb1c000004a2541f440000001f440000000022c00dbb9407e400f425416300124f978c88000009608833020000003302000000718700000133460464f000000464f000000008b00249f5e5940000026d76060060000006006000001caf4000004e72c0826c000000826c000000022c00493d79388000009eb90087b800000087b800000745800000143480121a00000007b4000000008b00061a50142000c35502b000186a5041e0030d450b430061a850cae00c3505)⟩
def wave14RRLLRRLRLRRLLRLList : ℕ → Entry := fun _ => wave14RRLLRRLRLRRLLRLPage0
def wave14RRLLRRLRLRRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRRLLRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x341fc,0x379a6),(0x3500,0x35d1),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRRLLRLList wave14RRLLRRLRLRRLLRLTree _ (by decide +kernel)
def wave14RRLLRRLRLRRLLRRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xf1e2,0,0x3ff4,0x11f0,0,0x4b79,0x3f57⟩,Move.read,
  (Bits.readTree 11 0x32b8be27000000be270000004fd0000002db68c350000000c350000000004400927c2d0740000028d9861a800000061a8006efc3ec0000001b8be30d400000030d400c3e6001120124f8bb9980000086e68c350000000c350042b5842050000011828186a000000186a0094350910c0000023b0c2eb58000002eb581327c00116009eb0a028400aae6b3f98000004892457880000005788024aa429e280000091eb8a39d800000a39d843cc8556000000124cc1253c000001253c073fa0008b0044a9501420046305aef00000024c5e22ece0000022ece0dc6e166b00000049d8442e500000042e5019eb02d640000009432881958000008195831ba0004580206ca80a10020ce2dbdf00000129a70f83b000000f83b05d410ba22000002535e1e862000001e8620b6301766c000004a78c3b920000003b92015de80022c00fbc14050800fd496f1400000094fb874c000000074c002a5585ef40000012b0e0edc3000000edc30592c0008b003e2d5bf4a00000258281d900000001d9000b2a0180a8000004a9b03a840000003a840160600022c00f5a94050800f73140ac000fa3d4135401005941be8010c8d703d80000096328685b000000685b022ce861b90000012d310c780000000c78003fd70008b003c455c6020000025c2017d380000017d380745819104000004b8c42c630000002c6300bd480022c00eaf94050800ee0972fe800000990b8484f800000484f8000000045801cfdaebde000001376307cf20000007cf2000000008b0036ee5041e003d0950d6900493e5f30c0000026ed00c5c6000000c5c6000001102e0000027694083520000008352000000011800493eb0f8a0000028b18045e800000045e80000011158000002966e020ea00000020ea00000112c60000029c26013a6000000116400000113440000029e8400ad8000000090e000001126e0000029f9a005a800000004a00000011384000002a02600318000000026a0000011384000002a062001880000000132000001504500002000000000000000000650000305011d000061501d50000c35028d0001865034500030d503fd00061a504b5000c355056d00186a506dc0030d4516950061a8517ff00c3505)⟩
def wave14RRLLRRLRLRRLLRRList : ℕ → Entry := fun _ => wave14RRLLRRLRLRRLLRRPage0
def wave14RRLLRRLRLRRLLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRRLLRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x341fc,0x379a6),(0x35d1,0x36a3),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRRLLRRList wave14RRLLRRLRLRRLLRRTree _ (by decide +kernel)
theorem wave14RRLLRRLRLRRLLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] := by
  refine Covers.join 2 0x35d1 ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] 2 0x35d1 = ![(0xfad,0x1047),(0x341fc,0x379a6),(0x3500,0x35d1),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRLLRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] 2 0x35d1 = ![(0xfad,0x1047),(0x341fc,0x379a6),(0x35d1,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRLLRR
theorem wave14RRLLRRLRLRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRLLR
def wave14RRLLRRLRLRRLRPage0 : Entry := .page
  ⟨⟨1,0,0x11447,757,0,0x4eb0,0,0x59f9,0x312d⟩,Move.read,
  (Bits.readTree 5 0xbb9b8c3500bb9b800000437630d400000030d4000000107a0000002cd88c350000000c3500000000045007a122808c00927c2cada00000123c430d400000030d400000015eb024c8068c18c350000000c35001ce00004500493e2f9b230d402036030d400000030d400cb201173461a80423985a8ac000005a8ac1bfb40022c0155cd679d8c350089ac86f238000006f238147685ce9186a011cf309cc80000009cc8000000008b003d095014200493e5b92630d4027dec0d1b0000000d1b0000001942461a80505e80b918000000b918000003893186a0156b30264700000014e5000000008a000c355014100186a501f80030d4504d30061a85063f00c3505)⟩
def wave14RRLLRRLRLRRLRList : ℕ → Entry := fun _ => wave14RRLLRRLRLRRLRPage0
def wave14RRLLRRLRLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x691a,0x6e1b)] :=
  cover _ wave14RRLLRRLRLRRLRList wave14RRLLRRLRLRRLRTree _ (by decide +kernel)
theorem wave14RRLLRRLRLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRLR
def wave14RRLLRRLRLRRRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xe7b2,0,0x3dfb,0x1937,5,0x508e,0x49e2⟩,Move.read,
  (Bits.readTree 7 0x1ff22d7e4000002d7e4000001848000000a78430d400000030d4000000001100249f0b631000000a43c186a000000186a001ae10830c000003827061a800000061a8018f04002280249f1779d00000119841759e000001759e07cb908364000002363430d400000030d40165480011600aae6b3aa800000480a44c624000004c6241eae82b3080000091b20849100000084910329e85a5500000126a50e3a2000000e3a204fd40008b004016501420043235bd6000000252c417d500000017d500706818ec4000004af28284ec00000284ec087dc0022c00e7ed749c00000097fc83e850000003e850000000045801b77280fc801e84a820f00249f2f6920000013f1e0681a000000681a000000896a000001421e0452a000000452a000000008c00249f589150000014b35024f400000024f400000089f4000001504f0116900000011690000008bae000001576000d970000000622000000008c00061a50144000c35501fc00186a5036b0030d4509220061a850a8d00c3505)⟩
def wave14RRLLRRLRLRRRLLList : ℕ → Entry := fun _ => wave14RRLLRRLRLRRRLLPage0
def wave14RRLLRRLRLRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRRRLLList wave14RRLLRRLRLRRRLLTree _ (by decide +kernel)
def wave14RRLLRRLRLRRRLRLPage0 : Entry := .page
  ⟨⟨0,0x38a4,0xf7e1,0,0x22da,0x84a,0,0x696d,0x2d62⟩,Move.read,
  (Bits.readTree 8 0xb43c06e828b43c00000067700000033531836f000001836f00000000870124f85f2c0000007e74186a000000186a0023b30cdc80000061f78c350000000c350035170004480493e2de42000001ecb6306e600000306e61161a1d0f8000008b078c350000000c3500567b00045002ab9ac64f0000011d2e14a9d0000014a9d096da09b200000024084240e000000240e0102e61466000000489e84247800000424781d19029c8000000918b07b770000007b770352b80045801f47a80a100200b280fc802191ad59b000001251e0e053000000e05305c560afa00000024d8419a7c0000019a7c0a0cc00116007704b6884000004a0102ec90000002ec90111fc2e4d80000094bb8551c800000551c81c6300045801c3a280a1001cfdadf190000012a5e0783d000000783d000000008b0036ee50367003d095064300493e5d64800000253b00be58000000be58000001ad8c000004c5d0105a000000105a0000000022c00927d76540000009a758164d800000164d8000006c9a00000137fd01e4a0000001e4a000000008b00124f5da48000002730002b940000002b94000001b3d8000004ecdc03b6c0000003b6c000000022c00249d76870000009ed90050300000004470000006df2000001400f008f700000003c3000000008b00030d5014200061a502b0000c355041e00186a5058c0030d450d670061a850ed000c3505)⟩
def wave14RRLLRRLRLRRRLRLPage1 : Entry := .page
  ⟨⟨1,0x4a38,0xe55e,0,0x30d2,0xf1e,35,0x544c,0x4334⟩,Move.read,
  (Bits.readTree 9 0x24215fca0000015fca000000913000000456f17d7c0000017d7c00000000880124f8593e00000048670c350000000c3500133487544000003498461a800000061a801ab64002240249f17492000001174b186a000000186a00acd00977600000241bc2a20e000002a20e1377a14d200000048e98492240000049224212402bdf800000925d08c060000008c0603fc70599300000127020faef000000faef06d530008b003e8f50142004016501f90043235b6b20000024dc41b91e000001b91e0a83a1742c000004a0b039e3c0000039e3c1873c0022c00f1156f14000000948206e860000006e8602d9485f5f0000012a580d451000000d451055e30008b003abe50142003b825c11c000002550619634000001963409fc418764000004ad8830da40000030da412c9c0022c00e4dd718e000000964305cb58000005cb5822170646f0000012ce90b174000000b17403ec80008b0037b150142003874502b00039fb5cb540000025c92145120000014512068fc1a26c000004c28824838000002483809b080022c00d59d75360000009900836c800000036c80000f000458019f0a80fc801b77283d8801e84a854680249f2f2b400000138a806093000000609300000080440000013bb7040610000004061000000008c00249f581620000013fe902c900000002c90000000813d00000143f201e8f0000001e8f000000008c00124f580ff00000148b000fdf0000000fdf00000081ba0000014a94008aa0000000803000000821d0000014b6200506000000043d000000829e0000014ca9003b30000000196000000008c0001865014400030d501fc00061a502b4000c355042400186a505930030d4511020061a85126c00c3505)⟩
def wave14RRLLRRLRLRRRLRLList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLRRLRLRRRLRLPage1)
    [wave14RRLLRRLRLRRRLRLPage0]
def wave14RRLLRRLRLRRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103957b2)
theorem wave14RRLLRRLRLRRRLRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x3500,0x35d1),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRRRLRLList wave14RRLLRRLRLRRRLRLTree _ (by decide +kernel)
def wave14RRLLRRLRLRRRLRRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xe90f,0,0x33eb,0x14df,0,0x5253,0x4375⟩,Move.read,
  (Bits.readTree 10 0x1258b4a1800000b4a180000059c80000023d60c350000000c350000000004400927c2d7e00000025f7061a800000061a8008de021b5000000d5e5186a000000186a006ad40008a00927c5e80c000003d5f061a800000061a80239bc22d98000008c048c34a800000c34a85b4480045802ab9ad4990000011c3b170f800000170f80aacb0b0460000023ebe2851a000002851a1271c00116008c60b71dc00000482544b46c000004b46c221742f5880000090ca08f888000008f888411b800458020ce2e0e7000001229610d140000010d14076ad0c47600000247ea2140400000214040ed2600116007ea4b8df80000048fe44164000000416401d4ac322c000000926f0772c000000772c0324d00045801ee6280a1001f47a815800200b2820f002191ae59100000125d60e4b0000000e4b005ec70cda20000024cf21b6ac000001b6ac0b1f40011600788aba0680000049ce43490c000003490c14d1834b80000009412864a080000064a0826bb80045801d5f280a1001dc12eacb00000128dc0c069000000c0690479b0d868000002537216f7a0000016f7a083740011600726ebb608000004ad3429da40000029da40d92c0022c00e1d1407e400e7ed783d8000009762042c080000042c080b22077670000013129071850000007185000000008b0033e1501420036ee50643003d0950bfb00493e5fe440000026d880bfb6000000bfb60000010ec800000276ca080f800000080f8000000011800493eb11280000027ede058d400000058d4000001109e000002872803d900000003d90000000011800249eb102a000002913a01ff00000001ff000000111b000000295ba012240000001074000001127400000297a400abe00000008d600000112880000029878005ea00000004a4000001128e00000298c4002ea000000024c000001d980000014d160006f00000000300000000089000061501410000c3501f9000186502b100030d5036900061a50421000c355059100186a507000030d4514940061a8515ff00c3505)⟩
def wave14RRLLRRLRLRRRLRRList : ℕ → Entry := fun _ => wave14RRLLRRLRLRRRLRRPage0
def wave14RRLLRRLRLRRRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRRRLRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x35d1,0x36a3),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRLRLRRRLRRList wave14RRLLRRLRLRRRLRRTree _ (by decide +kernel)
theorem wave14RRLLRRLRLRRRLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] := by
  refine Covers.join 2 0x35d1 ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] 2 0x35d1 = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x3500,0x35d1),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRRLRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] 2 0x35d1 = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x35d1,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRRLRR
theorem wave14RRLLRRLRLRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRRLR
def wave14RRLLRRLRLRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xe8d1,0xed8,0,0x3fb6,0,0x5ea2,0x3777⟩,Move.read,
  (Bits.readTree 7 0x2cb5630d402cb5600000192e0000003085186a000000186a000000000890124f85e100000004d6b8c350000000c350000000476c1dd6e19ba630d400000030d4007d2e001140124f8b8090c35007f508ac5c000000ac5c02a0a06fae30d34203e23040c000003040c150120011400aae6b069c61a8041de8453f800000453f813b7423d28c350084a407997800000799781ea504a2f186a010c0a0d4a4000000d4a402a930008b00401650142004323599fc30d4021cc41629400000162940216e13f0861a8044a002916000000291600326c0022c00e7ed68ef8c35008c4e0462480000046248000000045801b77280fc801e84a820f00249f2d708186a012530072270000007227000000acd230d402878e0a532000000a532000000011600493eb56a461a80541b40b690000000b690000002b5e8c3500a80300a7e0000000a7e00000058bd186a015961015bb0000000aa5000000008b00061a50142000c35501f900186a503670030d45091d0061a850a8800c3505)⟩
def wave14RRLLRRLRLRRRRList : ℕ → Entry := fun _ => wave14RRLLRRLRLRRRRPage0
def wave14RRLLRRLRLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRLRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x691a,0x6e1b)] :=
  cover _ wave14RRLLRRLRLRRRRList wave14RRLLRRLRLRRRRTree _ (by decide +kernel)
theorem wave14RRLLRRLRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRRR
theorem wave14RRLLRRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3500,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3500,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRRR
theorem wave14RRLLRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x3500 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] 2 0x3500 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x3500),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] 2 0x3500 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3500,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLRR
theorem wave14RRLLRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRLR
def wave14RRLLRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xf899,0x58f,0,0x4830,0,0x60ae,0x3434⟩,Move.read,
  (Bits.readTree 5 0x2de3a30d402de3a0000019be000000333c186a000000186a000000000890124f85e10000000425b8c350000000c3500000004c0400000198b230d400000030d400a8f4001140124f8b9270c350082cf8ac33800000ac338392304353186a0113580e534000000e534024f309eda30cf2235b613b8c0000013b8c0000000116007a12a028400927cb6f5861a804c224187080000018708000002e270c3500a8f80180400000018040000005eac186a015fe4023540000001216000000008b000c355014200186a501f90030d45041d0061a85058800c3505)⟩
def wave14RRLLRRLRRList : ℕ → Entry := fun _ => wave14RRLLRRLRRPage0
def wave14RRLLRRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6e1b,0x781e)] :=
  cover _ wave14RRLLRRLRRList wave14RRLLRRLRRTree _ (by decide +kernel)
theorem wave14RRLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLRR
theorem wave14RRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x6419,0x781e)] := by
  refine Covers.join 1 0x341fc ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x6419,0x781e)] 1 0x341fc = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x6419,0x781e)] 1 0x341fc = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRLR
def wave14RRLLRRRLPage0 : Entry := .page
  ⟨⟨1,0,0x115fe,398,0,0x4954,0,0x5651,0x2cec⟩,Move.read,
  (Bits.readTree 7 0x3061430d40306140000015e08c350000000c35000000046ba186a000000186a00000000063010c8e5d918000002f7b8c350000000c3500000000044807a12280d300927c2fe54000002341061a800000061a800000026dd000000bf99186a000000186a0010730b03861a803733861a800000061a800f33c0022801e849405000249f1738f186a01005a186a000000186a005fe50ef0c61a80415445c438000005c4381825c3fdb186a010b5a12a870000012a870372a0008a004f585014000557358a1230d4021eac2355a000002355a067f611de461a80447dc3b698000003b698067900022c0118c164960c32d88c2185f818000005f818000400045802191acdee186a0122e90a533000000a533000000008b003d09502b000493e5a1da30d402659e10f4c0000010f4c0000017d5861a8050850164e000000164e0000000022c00927d6f5d0c3500a4da818628000001862800000614b186a015b6602883000000141f000000008b000c355014200186a502b00030d4507ae0061a8509cf00c3505)⟩
def wave14RRLLRRRLPage1 : Entry := .page
  ⟨⟨1,0,0xf874,803,0,0x38a2,0,0x53fd,0x33c7⟩,Move.read,
  (Bits.readTree 6 0x2e51030d402e51000000124b0000003210186a000000186a000000000890124f85c140000003a0e0c350000000c3500000005e300000035b1861a800000061a800a0c8002240249f16083186a010100186a000000186a004cb6096d061a804187450b880000050b880c8a82815186a010a9f0fd9d000000fd9d012a00008a004f58501400055735ab7861a8043cac3510c000003510c000002dc8186a0115120c3b1000000c3b1000010008a0043235be9861a804803029ea80000029ea8000000022800f425407d80124f97864186a012bbe082ad00000082ad0000008bca30d402715a0b588000000b588000000011600493eb343861a8054f7c0c934000000c934000002cd2186a016699022ae0000001312000000008a000c355014100186a502ae0030d4506f20061a85085c00c3505)⟩
def wave14RRLLRRRLList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLRRRLPage1)
    [wave14RRLLRRRLPage0]
def wave14RRLLRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001006e1b4)
theorem wave14RRLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x36a3,0x39e9),(0x6419,0x781e)] :=
  cover _ wave14RRLLRRRLList wave14RRLLRRRLTree _ (by decide +kernel)
def wave14RRLLRRRRLLPage0 : Entry := .page
  ⟨⟨0,0,0xd504,0x1116,10,0x45da,0,0x55dc,0x43cb⟩,Move.read,
  (Bits.readTree 7 0x16274186a016274000000d9e800000102c8c116000000c116000000004480927c2f0800000025e24600fc00000600fc0000023a50e50d0c689186a000000186a004e570008a00927c5bfcc61a803c5b8600c000000600c01c8383458186a01019113794000001379405f2d0008a0055735fb2861a4040874455a800000455a8137d820440c3500828f0757e800000757e81a8e000458023182c2bd186a01077f0c989000000c9890210408a6430d40213ca160960000016096024120011600802ca0284008646b19c461a8044190256a000000256a00000023c90c350090bd0432d800000432d8000000045801b77280a1001e84a820e80249f2d147186a01210106ea60000006ea6000000b6e630d402768609d6e0000009d6e000000011600493eb6b2c61a80501d80ac80000000ac8000000233f186a01602402a230000001652000000008a000c355014100186a502af0030d4508640061a8509cf00c3505)⟩
def wave14RRLLRRRRLLList : ℕ → Entry := fun _ => wave14RRLLRRRRLLPage0
def wave14RRLLRRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave14RRLLRRRRLLList wave14RRLLRRRRLLTree _ (by decide +kernel)
def wave14RRLLRRRRLRLLPage0 : Entry := .page
  ⟨⟨0,0,0xf8ec,0xce0,0,0x4648,0,0x5c4e,0x3279⟩,Move.read,
  (Bits.readTree 9 0xb8288c3500b828800000685400000107c861a800000061a8000000002240493e16125000000a49d186a000000186a000000097fc3a9782f1bc60250000006023406b583294186a00cd9a186a000000186a004f6b0008a007a125014000927c5e69061a803eae461a800000061a801b78c21480c3500813f8c11a800000c11a83be40478d186a01053214b550000014b55063cc0008b004f585014200557359b3230d4020f122534000000253400a9a61443461a804220c46348000004634812f6429688c350084720858c800000858c8217b05381186a0109870ff16000000ff1603b250008b0043e6501420044a9501f90046305a88a30d40213da1e5e6000001e5e606602153e861a8042a7439bfc0000039bfc0ab800022c01097d6ae30c3500858e86e488000006e48811e78568a186a010c1b0db79000000db79024cc0008b0040d95014200419c5aea030d4021ac41b432000001b43204b40160a461a804384c34fa80000034fa808a740022c00fd496c718c35008783065a280000065a280ecc859ca186a010f750c21c000000c21c017ef0008b003dcc50142003e8f502b00040165058c0043235b50030d4022056163ea00000163ea01bc21705061a8044960287280000028728009a80022c00ee096ea68c35008b0284c7e0000004c7e0000000045801cfdadbdf186a01264408ec60000008ec6000000008b0036ee502b0003d0950b4400493e5be4630d4026c6e0faa2000000faa20000017cb061a804f39c1b30c000001b30c000000022c00aae56f980c3500a0fd82de78000002de78000005f33186a01445704a720000004a72000000008b001e845014200249f5be5630d4028c880718e000000718e0000017c3461a805205c09b2c0000009b2c000000022c00493d6f510c3500a56a80a350000000a350000006094186a01533a0152d0000000a24000000008b00061a50142000c35502b000186a5058c0030d4513200061a85154200c3505)⟩
def wave14RRLLRRRRLRLLPage1 : Entry := .page
  ⟨⟨1,0,0xfd6c,0x6d1,0,0x51a6,0,0x4cd5,0x3ca7⟩,Move.read,
  (Bits.readTree 5 0xb7920c3500b7920000007750000000f08061a800000061a8000000002240493e1784000000134b030d400000030d400000015a9083e2867c88c350000000c35001c048004500493e2f0e830d40211ec27e080000027e08097ec12fc461a8044198322400000032240034602bbf0c35008e1884e888000004e888000000045801e84a80a100249f2d311186a01482a06a430000006a43000000ce7e30d4028e3205cea0000005cea0000017f9186a0165240256d00000015db0000000089000c355014000186a501f70030d45041b0061a85058600c3505)⟩
def wave14RRLLRRRRLRLLList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLRRRRLRLLPage1)
    [wave14RRLLRRRRLRLLPage0]
def wave14RRLLRRRRLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100691a4)
theorem wave14RRLLRRRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x36a3,0x3846),(0x6419,0x6e1b)] :=
  cover _ wave14RRLLRRRRLRLLList wave14RRLLRRRRLRLLTree _ (by decide +kernel)
def wave14RRLLRRRRLRLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xe7e3,1,0x395c,0x27cc,1,0x4465,0x52af⟩,Move.read,
  (Bits.readTree 6 0x6480b5d8800000b5d88000004704000001576461a800000061a8000000002240493e1784030d4014b8230d400000030d40040b614918c35006efb8c350000000c350037b58004500493e2c281186a01156816c650000016c650841e09cc830d4022e5c2e02c000002e02c145860011600aae6b733c61a804771849e9c0000049e9c202fc325a8c350091ac869810000006981026c580045802191aeea8186a012c16088f000000088f00077e0008b003d09501f900493e589c3186a013e450528800000052880000009828186a01431f022a300000022a30000009b00186a01510301bc20000000c33000000008c000c355014400186a501fc0030d45058f0061a8506fa00c3505)⟩
def wave14RRLLRRRRLRLRLLList : ℕ → Entry := fun _ => wave14RRLLRRRRLRLRLLPage0
def wave14RRLLRRRRLRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRRRLRLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRRRLRLRLLList wave14RRLLRRRRLRLRLLTree _ (by decide +kernel)
def wave14RRLLRRRRLRLRLRLLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xe6a3,0,0x303a,0x1115,0,0x504e,0x4242⟩,Move.read,
  (Bits.readTree 9 0x6a8b123800000b1238000004fc80000022ba0bfff000000bfff000000004400927c2d090000002499061a800000061a8009df83f7e000001a8b230d400000030d400d988001120124f8bbc50000007c040c350000000c35004773043780000011b4f1835e000001835e0ad7e0008b0055735a2d60000023c202bc96000002bc9613b0a1532c00000484184bf34000004bf34216300022c0118c16c7b800000913b88d570000008d5703d2405aee000001242f1044b000001044b06d7a0008b00419c5baee0000024baa204c000000204c00dc7e1794c00000498303c00c000003c00c186a80022c00fd496fc7000000933b875e100000075e103020860aa000001272b0e120000000e120059910008b003dcc50142003e8f502b00040165041e0043235c386000002509e1a742000001a7420a08a18be4000004a37832ae80000032ae812a700022c00f115721900000094af060ba80000060ba82235865870000012aa90b9d7000000b9d703fa70008b003abe50142003b825cd6c00000258b814f3c0000014f3c0645c1a7b4000004b6102324c000002324c001180022c00e1d14050800e7ed765a800000999403c2c0000003c2c0000000045801b772826a801e84a854680249f2fa88000001357e05f250000005f25000000832c0000013a7b03ffa0000003ffa000000008c00249f582d0000001435c02218000000221800000083f2000001478900fbb0000000fbb00000084b50000014982008dc000000080b00000085a50000014c49007630000000327000000008c00030d5014400061a501fc000c35502b400186a504230030d4510490061a8511b300c3505)⟩
def wave14RRLLRRRRLRLRLRLLPage1 : Entry := .page
  ⟨⟨1,0,0xf7ed,0xd4b,0,0x4637,0,0x588f,0x3b8e⟩,Move.read,
  (Bits.readTree 9 0x5aaac61a805aaac0000036700000007efa30d400000030d4000000001120249f0b045000000528f0c350000000c3500000004eb4262321923c30d0e0000030d0e09366001140124f8ba5a0c35007c250c350000000c350047a907c0430d401fa8830d3a0000030d3a11bfc1082061a8040fa05830800000583081dafc0022c013d61405040155cd63f98c3500825e89ea68000009ea68337184ae7186a01059b122fa00000122fa05887097e630d4020f442328200000232820aae600116008952a0284008c60b343461a80422e040758000004075811c9027658c3500849707c828000007c828210e04f61186a0109a60ebeb000000ebeb039600008b0040d95014200419c5a00a30d40214741c4c6000001c4c6066d01428461a8042bc8364e000000364e00b6780022c00fd4968ac0c350085f606c100000006c1001756051ef186a010cc40cf82000000cf820299d0008b003dcc50142003e8f502b0004016504d50043235a43c30d4021c2817bd60000017bd603d5a14e7c61a8043d642beac000002beac056140022c00ee096a098c3500896e04a930000004a930000000045801cfdad5e0186a01199d08aa80000008aa8000000008b0036ee502b0003d09509d600493e5b64630d40249cc0e5d4000000e5d4000001779861a804eb00146600000014660000000022c00927d6ea40c35009f368162c000000162c0000005fbd186a014ccb0273100000013af000000008b000c355014200186a502b00030d450ed50061a85104100c3505)⟩
def wave14RRLLRRRRLRLRLRLLList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLRRRRLRLRLRLLPage1)
    [wave14RRLLRRRRLRLRLRLLPage0]
def wave14RRLLRRRRLRLRLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010066994)
theorem wave14RRLLRRRRLRLRLRLL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3957b),(0x36a3,0x3774),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRRRLRLRLRLLList wave14RRLLRRRRLRLRLRLLTree _ (by decide +kernel)
def wave14RRLLRRRRLRLRLRLRLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xdad8,0,0x23a3,0x1260,0,0x503c,0x47d3⟩,Move.read,
  (Bits.readTree 11 0xa98c815f60a98c80000054d0000001fb70b7f1000000b7f1000000004400927c2d09c0000022de05e5b8000005e5b808ffc3d6c00000199d830d400000030d400dc78001120124f8bac280000081eb8bd46000000bd46046c2840760000011b8b186a000000186a00b3ed0008b00557359b7e00000236ec2b4f2000002b4f213d10144cc00000478f04ebfc000004ebfc243b80022c0118c16a8d8000009036891788000009178841cc056f4000001209f10f8e0000010f8e078e30008b00419c5b22c000002439e206f400000206f40e342168580000048a783e558000003e5581ae940022c00fd496da7000000920007b5e8000007b5e835e585c6000000123d20ee40000000ee40065cf0b9dc00000249241d3f6000001d3f60c6c200116007ad4a0284007b98a03f2007d1ea06ce00802ca09aa008646b7564000004931c384480000038448173982ef3000000925e86e3e8000006e3e82cff80045801e53ade8500000124f40da29000000da290588a0bd980000024a0c1b03a000001b03a0ae8800116007828b7c6000000495f8356940000035694156d42faf00000092d1869798000006979829ef00045801dd9280a1001df1a8158001e22adfaa00000125c20d13c000000d13c052e10bff00000024c0419ef00000019ef00a3ba001160076a2b8134000004983833cb80000033cb814884304500000093028656e000000656e0276400045801d77a80a1001d902e0d3000001264a0c811000000c81104ccf0c2460000024e0a18bce0000018bce096ec0011600751ab85c00000049ce830ec00000030ec0127f030de80000093c7860ca00000060ca0244d80045801d15a80a1001d2e28158001d5f282c6001dc12e20c00000127590bfb8000000bfb80475d0c4bc0000024efc17bdc0000017bdc08c7800116007394b8a980000049e7c2ec88000002ec88110b0317c000000942105c8a8000005c8a8216c00045801cb4280a1001cccae34a00000127b90b761000000b761041a80c73a000002507816a7a0000016a7a080700011600720cb8f7c000004a2302c328000002c3280f4200022c00e355407e400e4dd724680000094aa056e300000056e301d9d0652d00000129980a882000000a8820371f0008b0038125cb820000025438141fe00000141fe0635600116006f62a03f20070e8a0df40073f6b9c94000004ac502657800000265780af84344a000000957c044b480000044b480ae700045801b152ea2d0000012d6607bd10000007bd1000000008b0035675da3600000262600dee4000000dee400000001160067c2a0560006ddca27b0007a12a348e00927cbd024000004df6417a180000017a18000003fd98000009dd201faa8000001faa800000004580124fac063000000a0028160c800000160c8000004059800000a20c80f078000000f078000000046000927ac0a1800000a31d80ad28000000ad2800000409d800000a4198074a800000074a8000000046000493ac08d800000a5568042b00000003e780000040cd800000a5ba0026a800000021000000040d6800000a5e880156800000011580000055250000014cd2002cd0000000137000000008b0000c350143000186501fb00030d502b300061a50423000c355059300186a507010030d4522e10061a85244b00c3505)⟩
def wave14RRLLRRRRLRLRLRLRLList : ℕ → Entry := fun _ => wave14RRLLRRRRLRLRLRLRLPage0
def wave14RRLLRRRRLRLRLRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRRRLRLRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3957b,0x3b150),(0x36a3,0x3774),(0x6419,0x6699)] :=
  cover _ wave14RRLLRRRRLRLRLRLRLList wave14RRLLRRRRLRLRLRLRLTree _ (by decide +kernel)
def wave14RRLLRRRRLRLRLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xe12b,0x1495,0,0x46c7,0,0x5984,0x414b⟩,Move.read,
  (Bits.readTree 9 0xb1d40c3500b1d40000007080000000c58c61a800000061a8000000002240493e16084000000b0d0186a000000186a0000000a3d448ac831a4861a800000061a8012500002280249f17742186a00f43f186a000000186a0078eb0f48461a8040c785b488000005b48822ef0002280155cd65020c3500817d0a4ca800000a4ca83b3e84bed186a01057711bfa0000011bfa05e550008b00463059ebc30d4020d6c2222600000222260b4241426461a8041ecc3e958000003e95812ea00022c01067168fa8c3500845207332800000733281f72853b2186a01098d0ddb5000000ddb50398c0a8fc30d40213961a5a6000001a5a6063d800116007b98a0284007d1ea03f200802ca06ce008646b544461a8042c6433ec80000033ec80c5082aed8c350085d2863e300000063e30163b00045801e22ad68f186a010c6c0c01c000000c01c027cf0aed430d40219aa16f000000016f00044380011600757ca0284007704b5eac61a80438b029d140000029d1405c802cbc8c350087ab04d390000004d390071900045801c3a280a1001cfdad840186a0116f1084a200000084a2000000008b0036ee504d5003d09509d600493e5bb1e30d40245100d9f2000000d9f20000017acc61a804ed50136d400000136d4000000022c00927d6f088c3500a05d0152a000000152a0000004a2b186a0154ba0249200000012e4000000008b000c355014200186a502b00030d450e1e0061a850f8a00c3505)⟩
def wave14RRLLRRRRLRLRLRLRRList : ℕ → Entry := fun _ => wave14RRLLRRRRLRLRLRLRRPage0
def wave14RRLLRRRRLRLRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRRRLRLRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3957b,0x3b150),(0x36a3,0x3774),(0x6699,0x691a)] :=
  cover _ wave14RRLLRRRRLRLRLRLRRList wave14RRLLRRRRLRLRLRLRRTree _ (by decide +kernel)
theorem wave14RRLLRRRRLRLRLRLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3957b,0x3b150),(0x36a3,0x3774),(0x6419,0x691a)] := by
  refine Covers.join 3 0x6699 ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x3957b,0x3b150),(0x36a3,0x3774),(0x6419,0x691a)] 3 0x6699 = ![(0xfad,0x1047),(0x3957b,0x3b150),(0x36a3,0x3774),(0x6419,0x6699)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRLRLRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x3957b,0x3b150),(0x36a3,0x3774),(0x6419,0x691a)] 3 0x6699 = ![(0xfad,0x1047),(0x3957b,0x3b150),(0x36a3,0x3774),(0x6699,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRLRLRR
theorem wave14RRLLRRRRLRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x36a3,0x3774),(0x6419,0x691a)] := by
  refine Covers.join 1 0x3957b ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x379a6,0x3b150),(0x36a3,0x3774),(0x6419,0x691a)] 1 0x3957b = ![(0xfad,0x1047),(0x379a6,0x3957b),(0x36a3,0x3774),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRLRLL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x379a6,0x3b150),(0x36a3,0x3774),(0x6419,0x691a)] 1 0x3957b = ![(0xfad,0x1047),(0x3957b,0x3b150),(0x36a3,0x3774),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRLRLR
def wave14RRLLRRRRLRLRLRRPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xef8b,0,0xe04,0x34e1,0,0x5205,0x448a⟩,Move.read,
  (Bits.readTree 8 0xb4150c3500b4150000005dcc000000bb4061a800000061a8000000002240493e178400000010d8e30d400000030d4003f5416a800000063e98c350000000c350036a08004500493e2c4950000010119181f400000181f409e9a09fac00000219d02de5a000002de5a143a40011600aae6b7e080000043d08551a000000551a025fa8316e800000890709166000000916603e49000458023182e77d000001134d111880000011188073a60d30000000229b61fa5c000001fa5c0cfca00116008338bb1ac00000454cc40b2c0000040b2c1c21036ee8000008bf206b650000006b650282f00045801f47a80a100200b28158002191af0d1000001179f0d321000000d32104d120e5c0000002350616bf40000016bf40755a00116007704bd458000004764025a980000025a9807f380022c00e7ed7d1180000092b603abd8000003abd8000000045801b7728158001e84a837d00249f2c197800000986b030d200000030d2000000419d0000009baf021728000002172800000004600124fac1680000009f2a011dc80000011dc80000041ff000000a08f80834000000083400000066750000014a38017db0000000a83000000008b00061a50143000c35501fb00186a5036b0030d450bff0061a850d6a00c3505)⟩
def wave14RRLLRRRRLRLRLRRList : ℕ → Entry := fun _ => wave14RRLLRRRRLRLRLRRPage0
def wave14RRLLRRRRLRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRRRLRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x3774,0x3846),(0x6419,0x691a)] :=
  cover _ wave14RRLLRRRRLRLRLRRList wave14RRLLRRRRLRLRLRRTree _ (by decide +kernel)
theorem wave14RRLLRRRRLRLRLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] := by
  refine Covers.join 2 0x3774 ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] 2 0x3774 = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x36a3,0x3774),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRLRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] 2 0x3774 = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x3774,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRLRR
theorem wave14RRLLRRRRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRLR
def wave14RRLLRRRRLRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xe4af,0x10ab,0,0x4f3f,0,0x5425,0x457e⟩,Move.read,
  (Bits.readTree 6 0x59a7c61a8059a7c0000038400000006a5e30d400000030d4000000001120249f0bc20000000ac3e186a000000186a0000000ad90459003253861a800000061a80110e0002280249f1758a186a0104f416c6b0000016c6b096ec0970030d4020e7a22bc00000022bc00a61e13f7461a8043538343bc00000343bc0afac0022c010c8d69c50c35008bbd048b800000048b80000000045801e84a80fc80249f2e2f9186a0122ec06f340000006f34000000cbf830d40273b009dba0000009dba000000011600493eb957861a804ff480abfc000000abfc0000026b8186a015aa4025b200000014c2000000008a000c355014100186a502af0030d45058a0061a8506f500c3505)⟩
def wave14RRLLRRRRLRLRRList : ℕ → Entry := fun _ => wave14RRLLRRRRLRLRRPage0
def wave14RRLLRRRRLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRRRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x691a,0x6e1b)] :=
  cover _ wave14RRLLRRRRLRLRRList wave14RRLLRRRRLRLRRTree _ (by decide +kernel)
theorem wave14RRLLRRRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLRR
theorem wave14RRLLRRRRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x3846),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x3846),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x3846),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRLR
def wave14RRLLRRRRLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xe5c5,0xe88,0,0x4027,0,0x55b9,0x36c8⟩,Move.read,
  (Bits.readTree 9 0xb35f8c3500b35f8000006478000000cce061a800000061a8000000002240493e178400000013c6830d400000030d4000000127d096b2865980c350000000c350020178004500493e2e7c230d401f49030c740000030c740d6ae1e618c35007f860bdf4000000bdf4037e6041e3186a01005d15709000001570905fcc0877630d40204fe24c960000024c9608dae00116009896a0284009eb0a03f000aae6b19e461a8040f3444e800000044e800f60023db0c3500825b881c500000081c501ac3800458023dbac883186a0106e10e91e000000e91e023e4094bc30d4020dbc1cfba000001cfba0494012c3461a8041cf8375000000037500074e40022c010f99405080112a5407e40118c165d40c350083f2068e680000068e680a7a04c59186a01085c0c7b1000000c7b100daa0008b00425f5992630d40214f01813400000181340156c00116008338b375061a80432882eaa8000002eaa80255427af8c350086fb0576e000000576e0000000045801f47a80a100200b281b3802191acff9186a0111f90a4dd000000a4dd000000a69c30d4022a6c13998000001399800000001160073f6b56b461a8046e7c23be40000023be4000000022c00dbb9407e400f4254247c0124f96be20c350098bf03add8000003add800000519c186a01448905fe80000005fe8000000b0c630d4029456099da00000099da0000000116003d08a028400493eb612c61a80545c00ec30000000ec30000002c068c3500ac508145380000014538000000045800927ad78e186a015ea6015960000001596000000b06c30d402bbf00148400000014840000012f9186a0165e7009c30000000513000000008900030d5014000061a501f7000c355036500186a5058a0030d4511af0061a85131a00c3505)⟩
def wave14RRLLRRRRLRRLPage1 : Entry := .page
  ⟨⟨1,0,0xe727,0xd63,9,0x4299,0,0x5b8e,0x3837⟩,Move.read,
  (Bits.readTree 5 0x2c9b430d402c9b4000001a820000002cc5186a000000186a000000000890124f85e108000004a400c350000000c3500000004a2819f681adea30d400000030d4007322001140124f8b8e60c3500846388f830000008f83021f8843e5186a010f3a0b53f000000b53f0000009c1a30d40238ba12bdc0000012bdc0000000116007a12a028400927cb611861a804d1d017cfc0000017cfc000002c918c3500a64f816c780000016c78000004f7c186a01610a02259000000122d000000008b000c355014200186a501f90030d45041d0061a85058800c3505)⟩
def wave14RRLLRRRRLRRLList : ℕ → Entry :=
  Bits.lookupD (wave14RRLLRRRRLRRLPage1)
    [wave14RRLLRRRRLRRLPage0]
def wave14RRLLRRRRLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100691a4)
theorem wave14RRLLRRRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3846,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave14RRLLRRRRLRRLList wave14RRLLRRRRLRRLTree _ (by decide +kernel)
def wave14RRLLRRRRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xce29,0x170e,0,0x4d23,0,0x54e7,0x4789⟩,Move.read,
  (Bits.readTree 9 0x160d5186a0160d5000000e100000001e8c8c0670c3500c067000000004480927c2f080000002e47461a800000061a80000002cc411ec80cb8e186a000000186a0044930008a00927c5f17861a803e4105c548000005c5481baf8224d0c350080ca8a55b000000a55b0388f00045802ab9ad24e186a010214131a500000131a5066640a93c30d40208f81f46a000001f46a07e7c00116008c60b619461a804179c3c88c000003c88c0f19c2cf18c3500838f870e200000070e20199d800458020ce2dbf9186a0107830d9a3000000d9a302e7e0b96830d402109a1a260000001a260052d800116007ea4b76a061a804222c321f000000321f008fa02f280c350084ce8601d800000601d80f5a00045801ee6280a1001f47a815800200b2820f002191add4b186a010f0a0c0ff000000c0ff020210c01e30d40215c816224000001622402a120011600788ab822061a8043080286800000028680029e00022c00ee0970ad0c350087e60485780000048578000180045801cfdae3cd186a011682084020000008402000000008b0036ee50367003d095091f00493e5caf630d402597e0eb9a000000eb9a00000195bc61a804f2f419b4c0000019b4c000000022c00aae572b78c3500a21f02b7b0000002b7b000000656f186a014a80046b700000046b7000000008b001e845014200249f5cad030d402985406bf20000006bf2000001946061a8053a68096140000009614000000022c00493d72480c3500a950009fc80000009fc80000066d9186a015cad013040000000951000000008b00061a50142000c35502b000186a5058c0030d4510440061a8511af00c3505)⟩
def wave14RRLLRRRRLRRRList : ℕ → Entry := fun _ => wave14RRLLRRRRLRRRPage0
def wave14RRLLRRRRLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3846,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave14RRLLRRRRLRRRList wave14RRLLRRRRLRRRTree _ (by decide +kernel)
theorem wave14RRLLRRRRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3846,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x379a6 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3846,0x39e9),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x341fc,0x379a6),(0x3846,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3846,0x39e9),(0x6419,0x6e1b)] 1 0x379a6 = ![(0xf14,0x1047),(0x379a6,0x3b150),(0x3846,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRRR
theorem wave14RRLLRRRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x3846 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] 2 0x3846 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] 2 0x3846 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x3846,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLRR
theorem wave14RRLLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRLR
def wave14RRLLRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xceee,0x105b,2,0x511b,0,0x52bc,0x4c32⟩,Move.read,
  (Bits.readTree 5 0x2c6fc30d402c6fc000001c200000001d74186a000000186a000000000890124f85e130000004b368c350000000c35000000051ae1be341959630d400000030d4009bc2001140124f8b9af8c350081738950f800000950f827ad844bc186a010b390bc0a000000bc0a0165f09e9e30d4022c4211ebc0000011ebc0000000116007a12a028400927cb698461a804a6901691400000169140000032bc8c3500a431015fd00000015fd00000067e2186a0160f001c9d0000000e82000000008b000c355014200186a501f90030d45041d0061a85058800c3505)⟩
def wave14RRLLRRRRRList : ℕ → Entry := fun _ => wave14RRLLRRRRRPage0
def wave14RRLLRRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave14RRLLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6e1b,0x781e)] :=
  cover _ wave14RRLLRRRRRList wave14RRLLRRRRRTree _ (by decide +kernel)
theorem wave14RRLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRRR
theorem wave14RRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 1 0x341fc ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x6419,0x781e)] 1 0x341fc = ![(0xde2,0x1047),(0x2d2a8,0x341fc),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x6419,0x781e)] 1 0x341fc = ![(0xde2,0x1047),(0x341fc,0x3b150),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRRR
theorem wave14RRLLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRRR
theorem wave14RRLLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xb7d,0xde2),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xde2,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLRR
theorem wave14RRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLLR
def wave14RRLRPage0 : Entry := .void
def wave14RRLRPage1 : Entry := .page
  ⟨⟨0,0,0xdce2,0xb63,1,0x7341,0,0x46d4,0x4bc7⟩,Move.read,
  (Bits.readTree 6 0xbae00c3500bae00000004d48000000838030d400000030d4000000001140249f0bc20012b509e62186a000000186a00000008674532642c28061a800000061a80099d8254a8c350063f60c350000000c3500320b00045803d09280a080493e2d4f6186a00f4c6186a000000186a0097880c55e30d401f0ae29bb60000029bb60ce001a61c61a803f6b03da00000003da0009ea40022c013d61405080155cd781b0c348882f08589a800000589a800010737a186a011e7308b000000008b00000000008b003d095014200493e586a7186a01364b05e730000005e730000008739186a01547c02e910000002e9100000087de186a0160f30169500000016950000008dde186a016f9600adf00000004e1000000008c00061a50144000c35501fc00186a502b40030d4506470061a85086900c3505)⟩
def wave14RRLRPage2 : Entry := .void
def wave14RRLRPage3 : Entry := .void
def wave14RRLRPage4 : Entry := .page
  ⟨⟨1,0,0xeabc,0x671,0,0x536a,0,0x3f61,0x42c0⟩,Move.read,
  (Bits.readTree 6 0x2e90230d402e902000001b730000003f21186a000000186a000000000890124f85e1000000048960c350000000c3500000004c6425db01b0cc30d400000030d400665e001140124f8bb208c35007f2d8ba17800000ba17823c407bc030d402099c26e360000026e3605e72107f061a8041ff037d8c0000037d8c000000022c013d61405040155cd631f8c350086ea867d180000067d18000004b14186a0114180bf60000000bf60000000008b00432359f0830d4023a9a1444400000144440000000116007a12a03f200927cb6afc61a804c878193c400000193c40000033bd0c3500af8a0194000000019400000006a07186a017881020760000001110000000008b000c355014200186a501f90030d4506410061a8507ac00c3505)⟩
def wave14RRLRPage5 : Entry := .void
def wave14RRLRPage6 : Entry := .page
  ⟨⟨1,0,0xc81f,0x1271,0,0x66f0,0,0x434f,0x580e⟩,Move.read,
  (Bits.readTree 6 0x5963061a80596300000038400000006fb430d400000030d4000000001120249f0bc20000000be1d186a000000186a0000000e88c50ca0311f061a800000061a8014f8c002280249f166dd0c35007acc8c350000000c35004a8d05a3a186a00f8f8179970000017997098ad0c07030d401f9be20b740000020b74078b600116009eb0a028400aae6b985461a8040afc30628000003062804c4036fe0c35008385050f080000050f08000000045802191af3cf186a0112ac08a4c0000008a4c000000008b003d09501f900493e5f53030d402743e0b550000000b550000001ed3061a8056fd00b044000000b044000003df60c3500b18600aa38000000aa38000007e41186a016f0700e4f0000000751000000008b00061a50142000c35501f900186a502b00030d4506fa0061a85086500c3505)⟩
def wave14RRLRPage7 : Entry := .void
def wave14RRLRPage8 : Entry := .void
def wave14RRLRList : ℕ → Entry :=
  Bits.lookupD (wave14RRLRPage8)
    [wave14RRLRPage0,
     wave14RRLRPage1,
     wave14RRLRPage2,
     wave14RRLRPage3,
     wave14RRLRPage4,
     wave14RRLRPage5,
     wave14RRLRPage6,
     wave14RRLRPage7]
def wave14RRLRTree : Tree 4 :=
  (Bits.readTree 5 0x2038600007006e1b4a100001c01b86d000e80d07f08028000f4b8f00006000de21820000a007a5c60001000de2100640064194)
theorem wave14RRLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x39e9,0x4074),(0x5014,0x781e)] :=
  cover _ wave14RRLRList wave14RRLRTree _ (by decide +kernel)
theorem wave14RRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x39e9),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x39e9,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRLR
def wave14RRRPage0 : Entry := .page
  ⟨⟨1,0,0xfcc7,0,0x952,0x91bf,0,0x2214,0x4a51⟩,Move.read,
  (Bits.readTree 4 0x2ff3c30d402ff3c0000015160000001df10c350000000c350000000004500927c2ceec000000f69c30d400000030d4000e9211c84000002d9ec61a800000061a80170800022c0249f16e60000000810f0957680000095768218407bf8000001086a0a9a0000000a9a0000000008b00493e58ccd0000013bf10649600000064960000009dec000001569d038e20000001f37000000008c00186a501440030d4502b20061a85041f00c3505)⟩
def wave14RRRPage1 : Entry := .void
def wave14RRRList : ℕ → Entry :=
  Bits.lookupD (wave14RRRPage1)
    [wave14RRRPage0]
def wave14RRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010039e93)
theorem wave14RRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x781e,0xa028)] :=
  cover _ wave14RRRList wave14RRRTree _ (by decide +kernel)
theorem wave14RR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RRR
theorem wave14R : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x335e),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x335e,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave14RR
theorem wave14 : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0,0xa028)] := by
  refine Covers.join 3 0x5014 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave14L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x2d2a8,0x3b150),(0x2648,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave14R
end Gale.Soar
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Gale.Soar
open Bits
def wave24LLLPage0 : Entry := .page
  ⟨⟨0,0,0x3621,0xe9be,0x1ac4a,0x97e,333,0xb966,0x1fcd⟩,Move.read,
  (Bits.readTree 7 0x47cf0227a0c350000000c350000000491600241461a800000061a800a87c001e40493e17157b20a62c140c800022140c60002e0ac6684fb10c350000000c350041710003c80493e2cf85d0b4306305acd4000005acd4293f8374186a00d07911157000001115705ddc085630d401f04e146b000000146b0031ea0010e007a12a027200927cb5b861a8044250201e400000201e4000003cf0c35008d8e02f878000002f87800000004380124fada28c3500946b01d220000001d220000004fa061a8052a7807afc0000007afc0000030c742d6e8020600000202060000001606186a017703003ea00000002de000000008900030d5012e00061a501e3000c355029700186a503fd0030d4506130061a85076200c3505)⟩
def wave24LLLList : ℕ → Entry := fun _ => wave24LLLPage0
def wave24LLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24LLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0,0x280a)] :=
  cover _ wave24LLLList wave24LLLTree _ (by decide +kernel)
def wave24LLRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0x10536,0,0x18e2,140,0x1c11,0x7f03,0x2d27⟩,Move.read,
  (Bits.readTree 7 0x3010230d4030102000001cc000000342e186a000000186a000000000850124f858f2000001309830d400000030d4004f1a1ad4000001d15e2a0be000002a0be09fc213d90000010646165ea00000165ea089e10ca100000090900743a800000743a82a8180044801e84a809f00249f2c26200000241ee1b1b0000001b1b00998011b500000096b905673000000567301d86800450016e32cc760000025c3e13130000001313005e3614b300000097a303f270000003f2700d3d800450013d6280a000155cada180000026afa0b41e000000b41e000000011400493eb1380000004edd80c3f4000000c3f4000002797000000a02880b428000000b4280000051e20000014a4700ebd000000062f000000008b00061a50142000c35501f900186a505870030d4507a50061a85085800c3505)⟩
def wave24LLRLList : ℕ → Entry := fun _ => wave24LLRLPage0
def wave24LLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24LLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x280a,0x5014)] :=
  cover _ wave24LLRLList wave24LLRLTree _ (by decide +kernel)
def wave24LLRRLPage0 : Entry := .page
  ⟨⟨0,0,0xd5fd,0x1e32,0x298b,0x6270,0x125b,0x65db,0x5b22⟩,Move.read,
  (Bits.readTree 4 0x6a6461a800000061a800000039ba14dae0a6a830d400000030d4000000001120249f0bc1f09eca0d532186a000000186a0046f409d5461a8046c7c3d640000003d64011968228a8c35009b4703f088000003f088000005f61186a016203034cb0000001ebb000000008b00186a501420030d4501f80061a8502ad00c3505)⟩
def wave24LLRRLPage1 : Entry := .page
  ⟨⟨0,0,0x4522,0xd5e8,0x12c23,612,607,0xc389,0x1ed7⟩,Move.read,
  (Bits.readTree 7 0x9ac100000186a000000186a0000000fbe500000186a000000186a000000000780124f859a7b01a1d0c147000000c14701bba853f101f29061a800000061a801d798001e40249f17042e58419cb8304a40000c304a40e5d01f48c1a406aa68a799000000a799041d88447186a00ee7b0d9a9000000d9a903f4b00087003d095013900493e5a8630d401fab60fe8a000000fe8a0000017a061a8047740197f400000197f4000000021c00927d6ff8c3500997d025ed80004025ed80000054b0c35009b9f0195480000019548000000044000927afcf0c35009dab00e5f0000000e5f00000041c30d3c29cf60261c000020261c000001a46186a01517a007cb0000000431000000008900030d5013b00061a501ef000c355035600186a504bc0030d4506d20061a85081c00c3505)⟩
def wave24LLRRLPage2 : Entry := .page
  ⟨⟨0,0x4650,0xbdd2,0x3f04,0x844f,0xb0f,0xb10,0x7580,0x3ce2⟩,Move.read,
  (Bits.readTree 6 0x4e041b2f85fdc8000005fdc8000003568450884acb0c350000000c350000000004380927c2c738c350030d90c0b6000000c0b6000000410861a802c3ac5e104000005e104130cc002240249f17da230d401e0222db6e000002db6e1249617778c35008f7a8a1ff000000a1ff0586c0746a30d4023cb01f11e000001f11e106ae1042861a80474942f788000002f78816cac0022c00dbb94050400f425407dc0124f964fa8c35008f75047e900000047e9014c60532e186a0125630605d000000605d000000008b002ab95c8c630d4025a320a3e6000000a3e6000000011600493eb918c61a804d4b40b838000000b83800000327e8c35009e5a00b298000000b29800000672a186a01470500ac7000000059a000000008b00061a50142000c35501f900186a5041e0030d4506f60061a85085f00c3505)⟩
def wave24LLRRLList : ℕ → Entry :=
  Bits.lookupD (wave24LLRRLPage2)
    [wave24LLRRLPage0,
     wave24LLRRLPage1]
def wave24LLRRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00603060001000de21)
theorem wave24LLRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x280a,0x3c0f)] :=
  cover _ wave24LLRRLList wave24LLRRLTree _ (by decide +kernel)
def wave24LLRRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xfcde,0,0x693f,0x31e9,0xa00,0x463a,0x5c2d⟩,Move.read,
  (Bits.readTree 4 0x95f230d400000030d4000000100a000000c7f030ae00000030ae000000001100249f0b94b000000cd8e186a000000186a004d100d1dc0000042a08508d400000508d427328239600000094fd074bc80000074bc83bd88004580249f2e8db00000133080662300000066230088d0a536000001541c0255d000000126f000000008c00186a501430030d4502b00061a85036500c3505)⟩
def wave24LLRRRLList : ℕ → Entry := fun _ => wave24LLRRRLPage0
def wave24LLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24LLRRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x3c0f,0x5014)] :=
  cover _ wave24LLRRRLList wave24LLRRRLTree _ (by decide +kernel)
def wave24LLRRRRPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xe7e7,3,0x817,563,977,0x7e89,0x2a65⟩,Move.read,
  (Bits.readTree 7 0xabe00a4390abe000000062400000032e42cddc000002cddc000000010c0249f0bcf461a8018b445825c000005825c00000313061a802a880542bc00000542bc0c3f4002200249f16c7830d401c05a2c3c6000002c3c60fe7c10f10c350088170bcb4800000bcb4863138541030d4023eb821ae80000021ae81209617810c35009170060b000000060b00303b00045001b77280a0001e84a80fb00249f2eb6230d40247ca1527400000152740a65a1cb28c3500925984677800000467781fba800450016e32fb6630d4024b6a0f10e000000f10e063de10ad861a80497ac1a6c8000001a6c809fb00022c009eb14050400aae564518c350092d90265380000026538000004d3b186a012bee03e180000003e18000000008b001e845014200249f5961230d4026a3a04f300000004f300000012f4461a804ef6804a740000004a740000026430c35009f148049f000000047e0000004f01186a0141ab007850000000342000000008b00030d5014200061a501f9000c35502b000186a506f70030d4509ce0061a850b3500c3505)⟩
def wave24LLRRRRPage1 : Entry := .page
  ⟨⟨0,0x4a38,0xf40b,0,0x42bb,0xa64,39,0x64df,0x3ab3⟩,Move.read,
  (Bits.readTree 7 0x29a22d256000002d256000001cf00000012cf061a800000061a80000000021c0493e160dc0000012c3030d400000030d40041281a7e000000c989186a000000186a006efc0008900927c5c1d40000040f3c61a800000061a802f1f4239800000090260c350000000c350078c504e590000011f74138e500000138e50c03d0008b0043235aec60000024068246860000024686170421722800000486cc3e114000003e11421f300022c00e7ed70d10000009271063200000006320031df067ac000001280c0a702000000a70204e270008b0033e1501420036ee502b0003d095041e00493e5dda80000025afc0d1f8000000d1f800e7c1f6e4000004d81c115100000011510000000022c00927d7e9e8000009d76812b500000012b50000007e720000013f51010f200000010f200000080b8000001461500cdd000000058d000000008c00061a50143000c35501fa00186a503680030d4508680061a8509d200c3505)⟩
def wave24LLRRRRPage2 : Entry := .page
  ⟨⟨0,0x4a38,0xd2f4,0,0x1ff5,0x644,0x467,0x6ab9,0x4707⟩,Move.read,
  (Bits.readTree 7 0x12844e52c000004e52c000002df8000001d658ab70000000ab70000000004380927c2dfe8000004bc50bcd9000000bcd90426804624000001f2c82add4000002add4171f81a398000008fec09e538000009e538646f8418700000124420ff62000000ff620978c091240000024b8016e140000016e140cae000116006ddca0284007a12a03f000927cb49480000049b44278780000027878157d02bdd80000094300421c000000421c02158800458016e32dde6000001296b06889000000688902dc50008b002ab95da600000025d0e082f400000082f4000000011600493ebb170000004f48c091d400000091d40000036d7800000a25500825800000082580000070940000014b310105100000006fb000000008b00061a50142000c35501f900186a504d50030d4507af0061a85086300c3505)⟩
def wave24LLRRRRList : ℕ → Entry :=
  Bits.lookupD (wave24LLRRRRPage2)
    [wave24LLRRRRPage0,
     wave24LLRRRRPage1]
def wave24LLRRRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a084530400010030183)
theorem wave24LLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x3c0f,0x5014)] :=
  cover _ wave24LLRRRRList wave24LLRRRRTree _ (by decide +kernel)
theorem wave24LLRRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x3c0f,0x5014)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x3c0f,0x5014)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LLRRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x3c0f,0x5014)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LLRRRR
theorem wave24LLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x280a,0x5014)] := by
  refine Covers.join 3 0x3c0f ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x280a,0x5014)] 3 0x3c0f = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x280a,0x3c0f)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x280a,0x5014)] 3 0x3c0f = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LLRRR
theorem wave24LLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x280a,0x5014)] := by
  refine Covers.join 2 0x2cd3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x280a,0x5014)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x280a,0x5014)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LLRR
theorem wave24LL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0,0x5014)] := by
  refine Covers.join 3 0x280a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0,0x280a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LLR
def wave24LRLPage0 : Entry := .page
  ⟨⟨0,0,0xfb0,0x10a3d,0x21a05,0x217e,0,0xd635,0x2fcc⟩,Move.read,
  (Bits.readTree 6 0x18cc80000030d400000030d4000000133a700000186a000000186a003a7e000790124f85b2e1465609c40186a000000186a0071d40f6715c110ddac186a000000186a00cf3e0008800927c5ded8bf55057578bbdf800000bbdf83d6a87f386017430ed86167c000006167c35910002240155cd66311866f0cf9e1501b000001501b0b7e40a51461a803be6848b0c0000048b0c2ce9c00228010c8d6daa186a00ef380c3e6000000c3e605c9a0cb1c61a803f90c264600000026460101f40022800dbb94050000f42540ab00124f977b1186a011462073e500000073e5000000b47461a80438ec169e00001c169e0000000022800927d75d1186a012f600323f000000323f000000dc7461a805ac60059300000005930000002c0a186a0176c3005f1000000053a000000008a00061a50140000c35501f600186a503620030d4507a40061a85090c00c3505)⟩
def wave24LRLPage1 : Entry := .void
def wave24LRLList : ℕ → Entry :=
  Bits.lookupD (wave24LRLPage1)
    [wave24LRLPage0]
def wave24LRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010039e93)
theorem wave24LRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0,0x280a)] :=
  cover _ wave24LRLList wave24LRLTree _ (by decide +kernel)
def wave24LRRLLPage0 : Entry := .void
def wave24LRRLLPage1 : Entry := .page
  ⟨⟨0,0,0x6b86,0x9aea,0xf2de,0x5ea1,5,0x601b,0x6540⟩,Move.read,
  (Bits.readTree 8 0x2015e01e1830d400000030d40000001286702b1d1869f000001869f00000098db021c80c34c800000c34c800000003c8086472cf53013f3461a800000061a80000003a10a17482d4f0c350000000c35000000000438073f7ae3dc52360179ac61a800000061a800000000224036ee94078403d09140cac0493e17ff628044134d830d400000030d4009776152f0b02b84f698c350000000c35003188060c02d6721645a30d400000030d4014b600011400f424a02800124f8bbf10c33a065c60c350000000c350063cd040c9186a010455151c800000151c80d30508f3630d4020dbe291d200000291d21a44012f5c61a804133043b2c0000043b2c256080022c01005940508010c8d683e0c3500817b07973000000797303d5a052d9186a0101e90d8e1000000d8e105f460008b003b825aa5430d40202fe188ac00000188ac093e015f0c61a80401f02c0b4000002c0b40d23c0022c00e1d14050800e7ed6d2b8c3500803984ea10000004ea100cfa80045801b77281b3801e84a82c600249f2debe186a01141d07cef0000007cef000000df3230d40268ca0bf78000000bf78000000011600493ebc3d061a804fcd80bb70000000bb700000038d28c3500a62e80b408000000b408000007393186a015f7900a3f00000005b3000000008b00061a50142000c35501f900186a503670030d4509d50061a850bf600c3505)⟩
def wave24LRRLLList : ℕ → Entry :=
  Bits.lookupD (wave24LRRLLPage1)
    [wave24LRRLLPage0]
def wave24LRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)
theorem wave24LRRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x280a,0x3c0f)] :=
  cover _ wave24LRRLLList wave24LRRLLTree _ (by decide +kernel)
def wave24LRRLRLPage0 : Entry := .void
def wave24LRRLRLList : ℕ → Entry := fun _ => wave24LRRLRLPage0
def wave24LRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24LRRLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] :=
  cover _ wave24LRRLRLList wave24LRRLRLTree _ (by decide +kernel)
def wave24LRRLRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xb9fa,0x3738,0x8b92,0x2510,23,0x56b6,0x53c8⟩,Move.read,
  (Bits.readTree 10 0x36900e7a42f9d2000002f9d2000001b681858e118f830d400000030d4000000001100249f0b4db186a00879a186a000000186a000b370eaa8c350063e10c350000000c3500315c0004480493e2dee830d402211e30d400000030d401766210eb861a8046f1055bc00000055bc02dd30255c8c35008d9b898ec80000098ec8517204eaf186a0119df11d790000011d79096860a19a30d4022aec2104400000210441078a1476c61a8045d44402d400000402d41ea480022c00f7314050800fa3d407e401005940ac0010c8d697c0c35008cb60798e000000798e032730541a186a011a170e8fb000000e8fb057150008b003c455aa8a30d40236c01ce44000001ce440aa361575061a8046788350a400000350a40e6040022c00ec816b0e0c35008e0c065ca80000065ca81a1500045801d5f280fc801dc12d708186a011dcf0c315000000c315030ae0b22230d4023d7a15a7c0000015a7c0400c001160070e8a02840073f6b6bf861a8048a68230480000023048000000022c00dbb94163000f4254247c0124f972dc8c3500967103a4b8000003a4b80000040280c35009ac8827750000002775000000004600124fafff0186a013e9a02abe0000002abe0000008047186a0145450152c000000152c00000081bd186a014e1800a7c0000000585000000008c00061a50144000c35501fb00186a5036a0030d450d6b0061a850ed500c3505)⟩
def wave24LRRLRRLLLList : ℕ → Entry := fun _ => wave24LRRLRRLLLPage0
def wave24LRRLRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24LRRLRRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x3c0f,0x4611)] :=
  cover _ wave24LRRLRRLLLList wave24LRRLRRLLLTree _ (by decide +kernel)
def wave24LRRLRRLLRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xd4e8,0x1b41,0x73de,0x40c3,225,0x3ee3,0x634d⟩,Move.read,
  (Bits.readTree 4 0x3fa1185bb00000185bb000000c2f4030ef8b4ee800000b4ee800048003c80927c2c52a2ee2c1814630d400000030d400abde11bf061a8042ee84df6c000004df6c25fec304b0c350090d7863fd80000063fd82b1c0004580249f2f7cd186a013e6d05f930000005f93000000a868186a01517b0306800000017a8000000008c00186a501430030d4502b10061a85036700c3505)⟩
def wave24LRRLRRLLRPage1 : Entry := .page
  ⟨⟨0,0x2af8,0xdb70,0,612,0x2abe,0,0x5382,0x49b3⟩,Move.read,
  (Bits.readTree 9 0x55c6c578f455c6c0000026cc000000308e2e6d4000002e6d400000001120249f0bc20000000690117b360000017b3600ded08b84000002d8fc61a800000061a80188b8002280249f1719b0000010468186a000000186a00b49a08adc00000220e22a276000002a2761518e133280000043bcc49fa80000049fa8242b02811000000880688012000000801203c6a0004580200b280a1002191ad5bb00000107fe0e4c4000000e4c405fa20ad7c0000021f461c388000001c3880ce0400116007704b626c000004469434d740000034d7417a6c2d8b00000088eb864a800000064a802b9e85c26000001122c0bdcd000000bdcd04e4c0008b0037b150142003874501f90039fb5ba920000022630173220000017322098ee17964000004507c2c7fc000002c7fc11ccc0022c00d8a96f9c8000008ab585183000000518301e1900045801ab3ae1b100000116e30977a000000977a0345a0c8d60000022faa1115c000001115c04f5a001160064b4a02840067c2a06ce006ddca0df4007a12a123e00927cb9928000004734819e900000019e90000003956000000935382cbc0000002cbc000000004580155caf2150000013b110464b000000464b000000008b00249f5e324000002888a04c480000004c48000001ca38000005268c0473800000047380000039a0000000a5fe004750000000456000000753a0000014f97007540000000357000000008b00030d5014200061a501f9000c35502b000186a504d50030d450ed60061a85104100c3505)⟩
def wave24LRRLRRLLRList : ℕ → Entry :=
  Bits.lookupD (wave24LRRLRRLLRPage1)
    [wave24LRRLRRLLRPage0]
def wave24LRRLRRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem wave24LRRLRRLLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x4611,0x5014)] :=
  cover _ wave24LRRLRRLLRList wave24LRRLRRLLRTree _ (by decide +kernel)
theorem wave24LRRLRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x3c0f,0x5014)] := by
  refine Covers.join 3 0x4611 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x3c0f,0x5014)] 3 0x4611 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x3c0f,0x4611)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x3c0f,0x5014)] 3 0x4611 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x4611,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLRRLLR
def wave24LRRLRRLRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xbf97,3,0xabc,0x1288,51,0x589c,0x5730⟩,Move.read,
  (Bits.readTree 8 0x492c40a680492c4000002cac000000bd385085c000005085c00000002200493e1620600000100e030d400000030d4016c2c14560c350077d98c350000000c35007da10735230d402322021cca0000021cca130ee11efc61a8046c283d950000003d950224ec25a10c35008e2e86b990000006b9903a9880045801cfdad02d186a011bde0d367000000d367075570a35a30d40239421698600000169860b9ba00116006aceb4fc861a804747829ec40000029ec414e6c2b278c35008ebf04cb40000004cb4024648004580192d280a10019f0a8158001b772820f001e84a826a00249f2d8e1186a011e6408eeb0000008eeb041ba0b75430d4023d92109ac00000109ac074f400116005e9ab791461a8047fd01c730000001c7300ae740022c00b71972670c3500904582c178000002c178094c0004580155caf172186a012d0603e6e0000003e6e000000008b00249f5e1a230d40276bc044460000004446000001c74861a804fdc003f540000003f540000039378c3500a092003c480000003c4800000744d186a014436006c40000000310000000008b00030d5014200061a501f9000c35502b000186a506430030d450bf90061a850cae00c3505)⟩
def wave24LRRLRRLRList : ℕ → Entry := fun _ => wave24LRRLRRLRPage0
def wave24LRRLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24LRRLRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x3c0f,0x5014)] :=
  cover _ wave24LRRLRRLRList wave24LRRLRRLRTree _ (by decide +kernel)
theorem wave24LRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x3c0f,0x5014)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x3c0f,0x5014)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x3c0f,0x5014)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLRRLR
def wave24LRRLRRRPage0 : Entry := .page
  ⟨⟨0,0,0xaaf6,0x1db1,11,0x5516,4,0x4d0a,0x636a⟩,Move.read,
  (Bits.readTree 7 0x14da80e3bb14da8000000e100000001ff88b5c4800000b5c4800000004480927c2f0800000032fb45bfa8000005bfa8050082d89100970c808186a000000186a005ae10008a00927c5dbbc61a803f54461a800000061a802c05025a80c3500823489b588000009b58843dc85385186a010263101d700000101d705fe30aef230d40204041ad8e000001ad8e07a740011600802ca0284008646b6fdc61a804060c2d284000002d28408578301c0c3500814504c5d0000004c5d0059500045801cfdae446186a010516088180000008818000000cf2030d4021434102f600000102f600000001160067c2a0284006ddca0560007a12a09aa00927cb966461a80460581d0d8000001d0d80000034d78c350092bd8327b000000327b000000004580155cae885186a0139ef04d2b0000004d2b000000008b00249f5cefc30d402a940058700000005870000001a00461a8056ca40564c000000564c0000034278c3500aef70054d800000054d8000006b1c186a0163870068a000000037f000000008b00030d5014200061a501f9000c35502b000186a504d50030d450a8c0061a850bf700c3505)⟩
def wave24LRRLRRRList : ℕ → Entry := fun _ => wave24LRRLRRRPage0
def wave24LRRLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24LRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x3c0f,0x5014)] :=
  cover _ wave24LRRLRRRList wave24LRRLRRRTree _ (by decide +kernel)
theorem wave24LRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] 2 0x36a3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] 2 0x36a3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLRRR
theorem wave24LRRLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLRR
theorem wave24LRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x280a,0x5014)] := by
  refine Covers.join 3 0x3c0f ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x280a,0x5014)] 3 0x3c0f = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x280a,0x3c0f)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x280a,0x5014)] 3 0x3c0f = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x3c0f,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRLR
def wave24LRRRPage0 : Entry := .void
def wave24LRRRPage1 : Entry := .void
def wave24LRRRPage2 : Entry := .page
  ⟨⟨0,0,0x985f,0x2213,15,0x660c,4,0x3d05,0x7ad5⟩,Move.read,
  (Bits.readTree 7 0x27e7a1305e27e7a000001631c573680000057368000000018c0493e16727030380bfdc17cda0000017cda0225e0ea884da343160861a800000061a8013728002280249f1654b8c35007aca8c350000000c350046e30547b186a00fddb182ab00000182ab0ab810b6ca30d401fa6e232d800000232d80af7800116009eb0a028400aae6b8ee061a803f37c3dd60000003dd601123433f38c35007d4e8642d800000642d81043800458023182eb9b186a00feba0bb9c000000bb9c01f470e04a30d401ff6c1478a000001478a020240011600802ca0284008646bc40861a8041ed421ba80000021ba8000003c228c3500887403cfd0000003cfd0000000045801b77280a1001e84a820f00249f2fa5d186a012390064970000006497000000f65430d40283f2091340000009134000000011600493ebe9d061a80532340a0a8000000a0a8000003d9a0c3500a8c78099700000009970000007d08186a015c7200d7b0000000714000000008b00061a50142000c35501f900186a503670030d4509d60061a850b4200c3505)⟩
def wave24LRRRPage3 : Entry := .page
  ⟨⟨0,0,0x83ba,0x2814,134,0x603e,55,0x47e0,0x86dd⟩,Move.read,
  (Bits.readTree 6 0x12041044e012041000000e68627488000002748800000000c60249f0b2e60805a0b7941444e000001444e043eb0e6d03c13832b2461a0c0000061a0c27bac002280249f167610c350073ca0b161000000b16106a1586539186a00f9c311d1f0000011d1f0b5950db4a30d401f7fc171d800000171d80609600116008646bda4061a803fbf422cd00000022cd0040583b890c3500892e03b9a8000003b9a806a280045801b77280a1001e84a815800249f2f5a6186a011eec05e810000005e81000000ea1e30d4027584088ca00000088ca000000011600493ebd07861a8052e2809a040000009a04000003a8e8c3500a67e008ff00000008ff0000007747186a01584700ecd00000007cc000000008b00061a50142000c35501f900186a503670030d4506fa0061a85086500c3505)⟩
def wave24LRRRPage4 : Entry := .void
def wave24LRRRList : ℕ → Entry :=
  Bits.lookupD (wave24LRRRPage4)
    [wave24LRRRPage0,
     wave24LRRRPage1,
     wave24LRRRPage2,
     wave24LRRRPage3]
def wave24LRRRTree : Tree 4 :=
  (Bits.readTree 4 0x1030800018108a60800e000f4b8e0000a001bc420001003c0f4)
theorem wave24LRRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x280a,0x5014)] :=
  cover _ wave24LRRRList wave24LRRRTree _ (by decide +kernel)
theorem wave24LRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x280a,0x5014)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRRR
theorem wave24LR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0,0x5014)] := by
  refine Covers.join 3 0x280a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0,0x280a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LRR
theorem wave24L : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0,0x5014)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24LR
def wave24RLLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x1189d,0,0x86a4,0x65f,104,0x65dc,0x3a54⟩,Move.read,
  (Bits.readTree 5 0x89b030d400000030d400000014ec000001a0c861a800000061a80000000021c0493e16eb4000003150c61a800000061a80184703e4a000001fece2c7de000002c7de158b216fc0000008ce00ab6d000000ab6d06938075a00000025caa20a0e0000020a0e174c800114007a12a028000927cb2d8c000004c41429dbc0000029dbc1d74433910000009d48829ea00000029ea003768004580124fad00f0000013f360354f000000354f00000085f00000014c47014b8000000080f000000008c000c355014300186a502b10030d4504d20061a85058600c3505)⟩
def wave24RLLLLPage1 : Entry := .page
  ⟨⟨0,0,0x13789,0x1b64,0,0,0x550b,0x8e8d,0x14c2⟩,Move.read,
  (Bits.readTree 6 0x277e20455430d400000030d4000000135e804b5a186a000000186a000000000790124f85ac05bbc0b3bd186a000000186a00000008a8535fc3c504456a800000456a806d442498c35008b9b061fc80000061fc80cc504a0186a012886084110000008411000000008700249f5a8a30d4026bba09e200000009e2000000163030d40275c204daa0000004daa00000104f186a01466901f0f0000000fee000000008900061a5013d000c35501f000186a503560030d4504080061a8504b800c3505)⟩
def wave24RLLLLPage2 : Entry := .page
  ⟨⟨0,0,0xffe6,0x1e89,0,0,0x338d,0xa052,0x14fb⟩,Move.read,
  (Bits.readTree 10 0x181df186a0181df000000e800000027c70c350000000c350000000004280927c2d98046d064d98c350000000c3500135185c2134370d6431672400000167240421208db186a00ed7f163e400000163e4060f50860186a01107b0f434000000f4340386100088003d095013c00493e5a2e186a011e980b001000000b001014fc0cbb186a011e4f09dd00000009dd000b010dd5186a011fd308e340000008e34000000e2e186a0122180896b000000896b00000000880026255013c0027ac501f0002ab95e99186a01241f084b700000084b7000000ee7186a0126d507fa20000007fa200000000880023185f5a186a0128ff07ac70000007ac7000000fcc186a012b58075cd00000075cd000000008800200a5013c00219158300c3500969c8387e800000387e800000439061a804be901af7c000001af7c00000002240073f562ce30d40264600cd48000000cd4800000121e186a01343d06195000000619500000000890019f05013e001b77502a8001e845057800249f59610c35009b6002e200000002e200000004e6061a804e3a015bfc0000015bfc0000000224005b8d688c30d402769209c140000009c140000000112002ab8b641186a014037042880000004288000000d180c3500a14381b888000001b8880000000448007a12809f000927ae95861a80513700ad14000000ad1400000349e30d4028eb2048860000004886000001a4e186a01481901d2d0000001d2d00000000890007a05013e0009275d238c3500a46e80b050000000b0500000068dc61a80526e403b6c0000003b6c000000022400124d74aa30d40294f4016140000001614000001a4c186a014ad900766000000076600000000890002495d1b0c3500a5be801de80000001de800000697461a8052edc007d4000000079c0000034bd186a014cec000020000000000000000008a0000615013f0000c3501f40001865035e00030d504c800061a506e7000c3550a7000186a512e40030d4514ff0061a8515af00c3505)⟩
def wave24RLLLLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLLLPage2)
    [wave24RLLLLPage0,
     wave24RLLLLPage1]
def wave24RLLLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00531a60001000de21)
theorem wave24RLLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x5014,0x6419)] :=
  cover _ wave24RLLLLList wave24RLLLLTree _ (by decide +kernel)
def wave24RLLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x1195d,0,0x7af7,0x6e9,0,0x4eb9,0x3d24⟩,Move.read,
  (Bits.readTree 7 0x88aa30d400000030d40000001244000001608461a800000061a80000003530000003b278c350000000c3500000000043807a122809d00927c2cfd80000050060c350000000c35000ee607ea000000692d0c350000000c35003b960004400493e2f15c000003e5b461a800000061a802e4802a4b00000116b5186a000000186a00ea110d7680000049f545a28c000005a28c3d2443cb50000012d261083b000001083b0bc960008a0036ee50140003d09501f600493e58a6c0000025f241ceb2000001ceb215b9a1280c000004bcd03204400000320442627c0022c00b71967d8800000994504e818000004e8183e808004580155cade9100000137a904f8f0000004f8f0106e0008b00249f583f6000001365f02088000000208800000086c800000145f00159200000007d4000000008c000c355014400186a504200030d4506f70061a85085f00c3505)⟩
def wave24RLLLRLList : ℕ → Entry := fun _ => wave24RLLLRLPage0
def wave24RLLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x6419,0x781e)] :=
  cover _ wave24RLLLRLList wave24RLLLRLTree _ (by decide +kernel)
def wave24RLLLRRPage0 : Entry := .page
  ⟨⟨0,0,0x13ad5,0x1778,9,11,0x559b,0x8e11,0x13a5⟩,Move.read,
  (Bits.readTree 6 0x94998127c0c350000000c35000000051ec812fb861a800000061a8000000001e40493e17f0131282cb5861a800000061a80000002c31479e0f5531193b000001193b021c20bce30d4023a4618dc80000018dc80423e1a8861a804b99c203480000020348000000021c00927d605c61a804f4a412de40000012de400000232c30d402811a04b4a0000004b4a000001d9f186a014bbd01cc20000000eaf000000008900061a5013e000c35501f200186a503580030d45040a0061a8504ba00c3505)⟩
def wave24RLLLRRPage1 : Entry := .page
  ⟨⟨0,0,0x10a4d,0x132d,0,0,0x1f0e,0x9eb8,0xfbb⟩,Move.read,
  (Bits.readTree 7 0x5d34061a805d3400000023e0000002f21186a000000186a000000000860124f85964000002b04861a800000061a800a5a021984e2003745456c480000056c480cfe0309461a803dcb85c514000005c5141d124359461a8044d803973400000397340d7540022000f425404f00124f9623230d4023ce2152fa00000152fa027ce1442186a011f78094f900000094f9008350ad98c3500911904275000000427500000000448013d62809f00155cadbf461a8049a301cbf4000001cbf40000034be30d40260680bb6c000000bb6c0000000112003d08a027c00493eba44186a0133d9047fd00000047fd000000cf00c35009bfb8194200000019420000000044800927ae47861a804f2f806e280000006e280000032bc30d4027b7c01b040000001b04000001a6d186a01427300d4100000006a7000000008900030d5013e00061a501f3000c355035d00186a506e60030d4509020061a8509b400c3505)⟩
def wave24RLLLRRPage2 : Entry := .page
  ⟨⟨0,0,0x11d19,0x2467,18,17,0x594b,0xa391,0x154a⟩,Move.read,
  (Bits.readTree 8 0x75d030d400000030d40000001902419ff461a800000061a8000000001dc0493e17d00c90218a2c30d400000030d400a5ec194c3d27c3cfbc604780000060478174782a3c61a803f9204b28c000004b28c14da0002200124f97cc461a804729436d380000036d380c074244c30d4023b0a16e300000016e3002d40139f186a011ea20a237000000a23700b34000890027ac5013e002ab95a838c3500907b04796800000479680000059c061a804926420f280000020f2800000002240086456ff830d40251100f032000000f0320000019f5186a012c1e06c3a0000006c3a0000000089001b775013e001e84502a800249f5e2b0c350097db0300700000030070000007d7061a804ccf814e5c0000014e5c00000002240055716055186a013b17046420000004642000000804861a804f3c80e6ec000000e6ec0000000228003d094050000493d7f8230d4027d080594e000000594e000001f7f186a013ff401e970000001e9700000000890009275f968c3500a108807e800000007e80000007e2061a805097401ed40000001ed4000002064186a0144fd0076d00000003cc000000008a0001865013f00030d501f400061a5035e000c355063400186a50b260030d450c8d0061a850d3e00c3505)⟩
def wave24RLLLRRList : ℕ → Entry :=
  Bits.lookupD (wave24RLLLRRPage2)
    [wave24RLLLRRPage0,
     wave24RLLLRRPage1]
def wave24RLLLRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0845304000100298d3)
theorem wave24RLLLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x6419,0x781e)] :=
  cover _ wave24RLLLRRList wave24RLLLRRTree _ (by decide +kernel)
theorem wave24RLLLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x6419,0x781e)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x6419,0x781e)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x6419,0x781e)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLLRR
theorem wave24RLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLLR
def wave24RLLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xfb7d,0,0x5cb5,0x25f7,385,0x49c4,0x50c0⟩,Move.read,
  (Bits.readTree 5 0x2765186a000000186a0000000824000000788a186a000000186a000000000880124f85b6f0000005e638c350000000c35002fa38647c000001fb1c28bb60000028bb61507e114640000046d9057cf80000057cf83bde82a4500000090d0062c880000062c883c2f00045801e84a80a100249f2eb1e0000012b9f0644c000000644c002500996c00000148600297a00000012ca000000008c00186a501430030d4503670061a85041c00c3505)⟩
def wave24RLLRLLList : ℕ → Entry := fun _ => wave24RLLRLLPage0
def wave24RLLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] :=
  cover _ wave24RLLRLLList wave24RLLRLLTree _ (by decide +kernel)
def wave24RLLRLRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xe7c7,0,0x853,206,441,0x77fd,0x2968⟩,Move.read,
  (Bits.readTree 7 0x2a94a267862a94a000001370000000c4f0b1fc000000b1fc000000004300927c2d3b784a4008c220000008c1f80000059580000054888a7fc000000a7fc01e518004400493e2d32c0000037f5456a3c0000056a3c1ef98202f0000010ff71701400000170140b95b0a01400000479cc41ecc0000041ecc212982d2200000124020dee7000000dee706ed00bf70000004968c2f0cc000002f0cc1648c0022800cf854050000dbb9407d800f42540ab00124f972ef00000126ce09bda0000009bda043200da24000004a0a02161000000216100d3300022800b7197a9f00000128ec06b6f0000006b6f01daa0fd94000004a64815dac0000015dac021e000228009eb14050000aae5628b000000964a0218b000000218b000000004580124facc27000001300302e630000002e6300000097c4000002697e040880000004088000000011600249eb2e64000004e9080438800000043880000026350000009e2a804eb80000004598000004ddc0000013f6900a17000000041a000000008b00030d5014200061a501f9000c355036700186a506f60030d450a830061a850bdb00c3505)⟩
def wave24RLLRLRLPage1 : Entry := .page
  ⟨⟨0,0x4650,0xe29d,0,0x1ef9,0x592,0x106b,0x6482,0x479c⟩,Move.read,
  (Bits.readTree 8 0x37d0a8e0000000a8e0000000493000000378116f780000016f7800000000870124f859310000008f56186a000000186a00a7ad0da180000077068b20f800000b20f85856051100000022b2a30d400000030d40218d019cd80000094860a252800000a25286eb58731c0000025a3e1c1d2000001c1d20fe7400114006ddca0280007a12a03ec00927cb05a8000004ba4c2ff64000002ff641a96422d2000000982b850120000005012029d5800458016e32ca8900000131fc0847c000000847c03ea40a0f800000264c80ed96000000ed9606e7c00116004f58a0284005572b5c10000004d3a813220000001322000d6c34580000009b0781e3c0000001e3c0000000045800f42280a100124faee700000013cda0245d000000245d000000df540000028338020e200000020e2000001c20800000510ac0265000000021fc000003878800000a294802d6800000024500000071f5000001468a003d60000000193000000008b0001865014200030d501f900061a502b0000c355036700186a507b10030d450a880061a850b3c00c3505)⟩
def wave24RLLRLRLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRLRLPage1)
    [wave24RLLRLRLPage0]
def wave24RLLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010422982)
theorem wave24RLLRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x3018),(0x5014,0x6419)] :=
  cover _ wave24RLLRLRLList wave24RLLRLRLTree _ (by decide +kernel)
def wave24RLLRLRRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xee64,0,0x3dc6,0x1560,0xaa2,0x5356,0x4bcd⟩,Move.read,
  (Bits.readTree 5 0x82f0b9fc800000b9fc80000050b0000002a768c350000000c350000000004400927c2c91c000002e01c61a800000061a8013d5c2cb00000010857186a000000186a00a48f0fe4c000004915c4ca94000004ca94252582696000000958205cd00000005cd00287e00045801e84a80a080249f2e1de0000013b1c0614a000000614a00000086440000014059026ef00000026ef00000088fe00000151300195d0000000b7a000000008c000c355014400186a501fb0030d45041e0061a8504d300c3505)⟩
def wave24RLLRLRRLLPage1 : Entry := .page
  ⟨⟨0,0x4650,0xfc83,0,0x3e5e,0x547,0,0x6c6a,0x361b⟩,Move.read,
  (Bits.readTree 7 0x6ee0b6bc800000b6bc8000005a50000004bce186a000000186a00055d000870124f85e000000009068186a000000186a0032380bd9800000623e8be2b800000be2b839470004480493e2d88a000001f2a230d400000030d4017ece10b4000000478345a7f8000005a7f837bc029418000009398084d800000084d8056e205c9800000127330ec60000000ec6009e550c48c000002543218f800000018f8010cb6001160067c2a0284006ddca03f2007a12a056000927cba1d4000004ab942978c000002978c1b5a437b4000000953e844e500000044e502b9a000458016e32f7910000012aa7058370000005837014c30008b002ab95f3400000025bf207b7a0000007b7a000000011600493ebe4c0000004cf740841c000000841c000003d7a0000009ba40071b000000071b0000007dd90000013cb0010bf0000000648000000008b00061a50142000c35501f900186a504d50030d4508670061a8509d000c3505)⟩
def wave24RLLRLRRLLPage2 : Entry := .page
  ⟨⟨0,0x4a38,0xdd4c,7,0x2e3a,0x89d,50,0x5a7b,0x4411⟩,Move.read,
  (Bits.readTree 9 0x20c85514c000005514c000002f20000001f1d8b991000000b991000000004380927c2ece000000562d8c350000000c35002dd684f0630d40216e230d400000030d40155e41d780c350092930c0c8800000c0c8863aa04054186a012724126050000012605093eb0008b00432358f0830d402507c202a200000202a2100aa12e5061a804a46c3b8f0000003b8f01d6e026ce8c3500948686fa00000006fa00365e80045801c3a280a1001cfdacfe0186a012b140d359000000d359067390a40230cc8254501847e000001847e0b47614d2061a804ad242f66c000002f66c161c00022c00d2914050800d59d6a3d8c350095ff05ab98000005ab9829a2855b7186a012bd80ae5b000000ae5b04e770008b00331d5adfc30d402572414ffa0000014ffa0944c1615061a804ad48288800000028880118c80022c00c65d4050800c96940ac000cf854135400dbb941be800f4254219c0124f96cc70c350095ce04af88000004af881ece85c77186a012bf808a280000008a28034e40008b002f4d5bf0630d4025cd40e536000000e53603a1000116005b8cb9adc61a804d2201627c000001627c000000022c00aae57a320c35009e488216f800000216f800000004580124faf402186a01453c023ce00000023ce000000e9f230d402959a0216a000000216a000001d65061a8053508021300000002078000003b1c8c3500a73a0029780000002358000007770186a014ffc003640000000179000000008b0001865014200030d501f900061a502b0000c355036700186a506fa0030d4510430061a8510f700c3505)⟩
def wave24RLLRLRRLLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRLRRLLPage2)
    [wave24RLLRLRRLLPage0,
     wave24RLLRLRRLLPage1]
def wave24RLLRLRRLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00637660001000f141)
theorem wave24RLLRLRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5014,0x5a16)] :=
  cover _ wave24RLLRLRRLLList wave24RLLRLRRLLTree _ (by decide +kernel)
def wave24RLLRLRRLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xf0eb,0,0x3b2b,0xe24,0x64c,0x5ee2,0x4332⟩,Move.read,
  (Bits.readTree 5 0xd6e16e050000016e050000008040000004aa7186a000000186a000000000880124f8586800000058350c350000000c35002e7b058da000002021230d400000030d4015e86101880000048bc04e9fc000004e9fc2a748273d800000949d85bb58000005bb582f0f80045801e84a80a100249f2e40b0000012fcf068ec00000068ec004dd080e40000012fe10434d000000434d000000008c00249f5808700000137b2023ff00000023ff000000836300000146ee01a180000000b46000000008c000c355014400186a502b30030d4504d70061a85058c00c3505)⟩
def wave24RLLRLRRLRLList : ℕ → Entry := fun _ => wave24RLLRLRRLRLPage0
def wave24RLLRLRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRLRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] :=
  cover _ wave24RLLRLRRLRLList wave24RLLRLRRLRLTree _ (by decide +kernel)
def wave24RLLRLRRLRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xe1b3,0,674,0x514,0,0x74f2,0x2ed2⟩,Move.read,
  (Bits.readTree 7 0x29b262379c29b260000011c80000005f60581580000058158000000021c0493e164c4000001a1cc579780000057978006a839c0000002bcfc55e800000055e800eb4c002200249f17320000001d4d230d400000030d4012fcc12ab0000008c2d09d6b8000009d6b84a2085bd400000244dc1c922000001c9220cce419d7800000920d862b800000062b802a6c06d5800000249fa14c420000014c4208054001140067c2a0280006ddca03ec007a12a055800927cbd1b000000926c047d800000047d8018b207ca20000024b141038600000103860554400114005b8cb0a88000004ac381706c000001706c000000022c00aae567030000009723822598000002259800000004580124facfcc000001329b0304000000030400000009eaa0000026db60442c000000442c000000011600249eb3c14000004efdc0477000000047700000027da0000009ef4804be8000000478000000512a0000014138007e10000000389000000008b00030d5014200061a501f9000c355036700186a506410030d4509ce0061a850b3600c3505)⟩
def wave24RLLRLRRLRRLList : ℕ → Entry := fun _ => wave24RLLRLRRLRRLPage0
def wave24RLLRLRRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRLRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x31bb),(0x5a16,0x6419)] :=
  cover _ wave24RLLRLRRLRRLList wave24RLLRLRRLRRLTree _ (by decide +kernel)
def wave24RLLRLRRLRRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xdf77,0,0,0x517,1,0x7402,0x2f7c⟩,Move.read,
  (Bits.readTree 11 0x28f961eed428f96000001308000000683c56d400000056d40000000021c0493e166a4000001a38c567680000056768014803aa4000002980061a800000061a801663c002200249f17566000001e62030d400000030d40136ea133f0000008f0988b3d8000008b3d83d040609400000240221e570000001e5700cfd01992800000908b0717d000000717d02fc2068d6000002426c1a0d8000001a0d80a78e001140070e8a02800073f6bb0b8000009099865b200000065b2028bb06da000000241da1854400000185440972c00114006c54bbca800000909705df48000005df4823c1070ec000002439c172ea00000172ea08cdc1c68800000910a85aa40000005aa4021d980045001a21280a0001a52280fb001ab3af26000000244be15f800000015f8007e9e1cce000000912785635000000563501e8f800450019bfaf40c0000024758154e800000154e8077dc1d1e800000919405407000000540701d00800450019762f4e4000002467014bf20000014bf2070f01d538000009185051f280000051f281b7280045001945280a000195da815600198eaf5b80000024714144fc00000144fc06c281d8700000091dc85007000000500701a1580045001914af688000002481c13ce20000013ce2066341dbd800000920804e300000004e30018c0000450018e3a80a00018fc2f75e00000248f01350e000001350e0605c1df4000000923384c5f0000004c5f0176d800450018b32f84200000248da12daa0000012daa05ac21e2c800000925684a800000004a800160100045001882280a000189aa81560018cba82c200192d284e40019f0a86ab001b77287bc001e84a881700249f2f91c00000249dc125ac00000125ac0548c1e6300000092a88489c800000489c8149180045001851afa080000024a0011eca0000011eca04f4a1ea200000092a60476d800000476d813d500045001820a80a00018392fad60000024bf4114f000000114f0047e21ef30000009317043af80000043af810c7000450017d7280a00018082fc7e0000024e640ffee000000ffee035e21fa4800000939083cb68000003cb680aa180045001744a80a00017a6ac00e0000012aa3065df00000065df000000008b002dc6589440000025df80b87a000000b87a0000000116005572b3cd0000004c404111ec00000111ec000000022c00927d68100000009acd017f400000017f40000004fd80000013979021420000002142000000008b00124f5a0c800000276c202fbc0000002fbc0000014158000004f4980407c000000407c000000022c00249d68180000009fb78046d80000004418000005140000001428e009020000000405000000008b00030d5014200061a502b0000c355041e00186a50bf30030d451d020061a851e6a00c3505)⟩
def wave24RLLRLRRLRRRLList : ℕ → Entry := fun _ => wave24RLLRLRRLRRRLPage0
def wave24RLLRLRRLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRLRRLRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x5a16,0x6419)] :=
  cover _ wave24RLLRLRRLRRRLList wave24RLLRLRRLRRRLTree _ (by decide +kernel)
def wave24RLLRLRRLRRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xdaf6,0,0x2268,0x685,90,0x5b40,0x43c4⟩,Move.read,
  (Bits.readTree 8 0x7f050ef00000050ef0000002cd8000001b5d8b1d9800000b1d9800000004380927c2e720000004e030c350000000c35003b9404e22000001f8b030d400000030d40179d81d0f00000091be89eca8000009eca85baa0485d00000125661197500000119750a63c097dc0000024fb01dee2000001dee211938001160073f6b41e4000004a0a837b600000037b6020b50295600000094c30666f000000666f03ba100045801ab3ad5070000012b400bbef000000bbef06c2e0af06000002577a1581200000158120c1f2001160064b4a02840067c2a0560006ddca083c007a12a09a800927cb68c8000004b458273580000027358158902e8980000097230476f000000476f025ee800458017a6ae02a0000012f76081520000008152041510c71c0000025eee0f3e2000000f3e2079860011600587ea0284005b8cb9c30000004c9701466c000001466c014a00022c00aae5795300000099c381df10000001df1000000004580124faf3fc00000136c7028550000002855000000e7ae000002746c0373e000000373e000000011600249ebcf34000004fbbc03d9c0000003aac000003a55000000a0300043900000003ac00000075d400000142e600843000000034e000000008b00030d5014200061a501f9000c355036700186a507b10030d450d670061a850e1b00c3505)⟩
def wave24RLLRLRRLRRRRList : ℕ → Entry := fun _ => wave24RLLRLRRLRRRRPage0
def wave24RLLRLRRLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRLRRLRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x31bb,0x335e),(0x5a16,0x6419)] :=
  cover _ wave24RLLRLRRLRRRRList wave24RLLRLRRLRRRRTree _ (by decide +kernel)
theorem wave24RLLRLRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x5a16,0x6419)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x5a16,0x6419)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x5a16,0x6419)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x31bb,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRLRRRR
theorem wave24RLLRLRRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] := by
  refine Covers.join 2 0x31bb ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] 2 0x31bb = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x31bb),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] 2 0x31bb = ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRLRRR
theorem wave24RLLRLRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRLRR
theorem wave24RLLRLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRLR
def wave24RLLRLRRRPage0 : Entry := .page
  ⟨⟨0,0x4650,0xe284,0,0xedc,0x605,0x1ae7,0x6d4b,0x4601⟩,Move.read,
  (Bits.readTree 9 0x2608a4ee000000a4ee00000062d000000356e167e300000167e300000000870124f85c040000008d86186a000000186a00ad1208cc4000003d22858ee40000058ee42665032b10000011585186a000000186a01384c08204000002489e26a8a0000026a8a19ffe122dc00000490383c654000003c654231b826a9000000923286fe80000006fe80408284f8d000001254f0cde8000000cde80749e0008b00325a501420033e1501f90036ee502b0003d095036600493e5a4780000024b9e18eba0000018eba0e1f414de000000498102fa8c000002fa8c1aa0c0022c00c0416a62000000933185b730000005b73032800561a00000126da0aefe000000aefe05f380008b002e8950142002f4d5aeea0000024e2c14d140000014d140b122163dc0000049c442856c000002856c154700022c00b4096d4100000093fa84e308000004e308292f05bfa000001284e0933d000000933d04a8a0008b002b7c50142002c3f502b0002dc65bb1e00000251ac1178e000001178e088f217d04000004a51c218c800000218c81017c0022c00a7d57066800000950483cc08000003cc081ab6800458014992e4660000012b26068fd00000068fd026f90008b0027ac502b0002ab95d98e0000025632098a200000098a200b961cc24000004c9900ef78000000ef78000000022c007a114050800927d795e8000009d150174e000000174e00000072740000013d850204b000000204b000000008b00124f5e440000002834c021c000000021c0000001cc240000050c4c0241800000021800000039ca800000a1ef002a2000000023580000074d1000001453c0044200000001c8000000008b0001865014200030d501f900061a502b0000c355041e00186a50e200030d4512680061a85131c00c3505)⟩
def wave24RLLRLRRRList : ℕ → Entry := fun _ => wave24RLLRLRRRPage0
def wave24RLLRLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x5014,0x6419)] :=
  cover _ wave24RLLRLRRRList wave24RLLRLRRRTree _ (by decide +kernel)
theorem wave24RLLRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3018,0x335e),(0x5014,0x6419)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3018,0x335e),(0x5014,0x6419)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3018,0x335e),(0x5014,0x6419)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRRR
theorem wave24RLLRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] := by
  refine Covers.join 2 0x3018 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] 2 0x3018 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x3018),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] 2 0x3018 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3018,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLRR
theorem wave24RLLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRLR
def wave24RLLRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x1029f,0,0x5abb,0x1d1d,980,0x52b6,0x4595⟩,Move.read,
  (Bits.readTree 6 0xa1dc61a800000061a80000003fe8000003b8e8c350000000c350000000004380927c2d7f8000002e51c61a800000061a801bcf8332b000000fb4b186a000000186a00d9aa090ae00000239682cd24000002cd2420218162580000047954451640000045164350a4317d0000008e8b869dd80000069dd853df80045801b77280a1001e84a80fc80249f2f046000001256008f7f0000008f7f0690d091ad0000012b21044c600000044c6000000008c00249f59163000001361502458000000245800000094120000014575013d600000008b5000000008c000c355014400186a502b30030d45058e0061a85064300c3505)⟩
def wave24RLLRRLList : ℕ → Entry := fun _ => wave24RLLRRLPage0
def wave24RLLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] :=
  cover _ wave24RLLRRLList wave24RLLRRLTree _ (by decide +kernel)
def wave24RLLRRRLLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x10153,0,0x50ad,0x6a3,15,0x59f3,0x3ced⟩,Move.read,
  (Bits.readTree 6 0x56dc5fd1c000005fd1c000002b7000000307d8c350000000c350000000004380927c2de90000004b0b0c350000000c3500271004ffc00000320a0604dc00000604dc1bb78002240249f164fb000000fa28186a000000186a00b4af0df8c0000047960610ac00000610ac390b8229e000000943a08e6a0000008e6a0584104d2c0000012a450c8b3000000c8b307ba70008b0036ee50142003d09501f800493e5aec8000002580e1320a000001320a0be94192b0000004b578174700000017470053c40022c00aae57ae5800000966c81f850000001f85000000004580124faff5f00000132b201f300000001f30000000827d0000013fbe01cf60000000acc000000008c000c355014300186a503680030d4506420061a8507ab00c3505)⟩
def wave24RLLRRRLLLLList : ℕ → Entry := fun _ => wave24RLLRRRLLLLPage0
def wave24RLLRRRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRLLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRLLLLList wave24RLLRRRLLLLTree _ (by decide +kernel)
def wave24RLLRRRLLLRLPage0 : Entry := .page
  ⟨⟨0,0,0x130a6,0x1874,10,11,0x3aab,0x9e1e,0x1028⟩,Move.read,
  (Bits.readTree 7 0xa8a461a800000061a80000002ef05d0c06474186a000000186a000000000860124f858e805fe8149fe30d400000030d40000001c5837824302a0619dc00000619dc03c7c0021c0249f1752861a803559c61a800000061a8012d94232630d40209a030d400000030d400f24a1540186a011719143150000014315061ec0b6b8c35008e2d8727300000072730159400044801b772809f001e84a80f980249f2e92061a8047a0c319fc00000319fc0683837aa30d402414214d100000014d10000ce00112005b8cbdb3186a01238e09b460000009b46000000fe18c3500935e04812800000481280000000448013d62809f00155cac1dc30d40258b40fc0a000000fc0a00000106c8c350098130337400000033740000000045000f42280a000124fac17230d40265f609dfe0000009dfe0000010388c35009aba81b460000001b460000000045000927afebc61a804e3dc07530000000753000000217c186a0141e901e890000000f06000000008a00061a5013f000c35502ab00186a506eb0030d4509be0061a850b2400c3505)⟩
def wave24RLLRRRLLLRLPage1 : Entry := .page
  ⟨⟨0,0,0x11be7,0x23e5,0,0,0x4937,0xa0aa,0x15b9⟩,Move.read,
  (Bits.readTree 9 0x5eee30d400000030d4000000127141b63861a800000061a8000000001dc0493e17510561f0abac186a000000186a0000000bde1f0141725030d100000030d1001e000010e0124f8b69430d4019a302d214000002d21406aea1aae30d401f66c29770000002977009c401b7c30d4022cc81fbd6000001fbd607ec400110007a12a027800927cb348186a011a340dc9e000000dc9e02cb70a618c35008db20653f800000653f810630548461a80472102db2c000002db2c048440022400b0fd404f800b7196c2430d402397a15f840000015f8401ade1665186a011d5e0aaf2000000aaf200b2d000890029f55b500c35008eeb850548000005054800f305b9c61a8047b0c271840000027184000240022400a1bd404f800a4c96e8630d4023f0c1333000000133300002817a4186a012043096b500000096b500000000890026e85bfe0c3500909a049ef00000049ef000000616061a80488742441800000244180000000224009589404f800989540aa0009eb1415f000aae5718230d40245be11c580000011c58000001939186a01237b08b570000008b5700000000890023db5cae8c3500927f043258000004325800000004480118c2e8cc61a8049b442020c000002020c00000365630d40250cc0f570000000f5700000000112004014a027c004322bb6a186a012bf5070a600000070a6000000e6f8c350098df0327200000032720000000044800dbba809f000f422826380124fafea061a804d39c164c800000164c800000225e186a0135df04d900000004d90000000008a00155c588e461a804ddf010718000001071800000220d186a0138d9035a800000035a8000000008a000f425014000124f5875861a804e8140a494000000a4940000021b3186a013b2a01beb0000001beb000000008a0009275857c61a804f3c0039a000000039a00000020aa186a01411b0094300000004b5000000008a00030d5014000061a502ac000c355058300186a5123d0030d4514590061a8515be00c3505)⟩
def wave24RLLRRRLLLRLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRRRLLLRLPage1)
    [wave24RLLRRRLLLRLPage0]
def wave24RLLRRRLLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem wave24RLLRRRLLLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x2e75),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRLLLRLList wave24RLLRRRLLLRLTree _ (by decide +kernel)
def wave24RLLRRRLLLRRLPage0 : Entry := .page
  ⟨⟨0,0x1f40,0x11fbc,0,419,0x42b,0x2443,0x7c8a,0x2414⟩,Move.read,
  (Bits.readTree 6 0x5f41461a805f414000002720000001d4c8c350000000c350000000004380927c2ebe000000837b177bf00000177bf000000eb9000000b1f6186a000000186a00376b0008800927c5ce980000073480c350000000c35003ca784be0000002225430d400000030d4015f1617730000008fd489161000000916103aec867e6000002456c19bba0000019bba0834000114006ddca0280007a12a03ec00927cbd6a00000092d804cd10000004cd100d1d043d4186a01262c08c280000008c28011940008b002ab959e4e00000251a40add4000000add4000000011600493eb39a4000004c85c0be78000000be780000027a58000009ade80b3a0000000b3a00000051370000013cef018120000000ae5000000008b00061a50142000c35501f900186a5041d0030d4506f40061a85085b00c3505)⟩
def wave24RLLRRRLLLRRLPage1 : Entry := .page
  ⟨⟨1,0x2af8,0xe234,0,0x8bc,0x63d,0,0x62ac,0x362e⟩,Move.read,
  (Bits.readTree 7 0xa9da893dc8a9da80000040500000019001669f000001669f00000000870124f85ee2000000cd462c480000002c4800000015b2000001633c2a832000002a83206082001100124f8b26c000000ed131729f000001729f07b4e0d268000008f808a319800000a319844398409e0000024f1e1d78c000001d78c0b18c1232800000949f0644700000064470224384cae000002563215180000001518006154001140067c2a0280006ddca03ec007a12a055600927cb4530000009697049b400000049b4011fc856b00000025cf40f10c000000f10c01b1200114005b8cb717800000994f8322f800000322f800000004500155caec180000026a460976e000000976e000000011400493eb3b08000004e0b009c380000009c380000027be8000009ea80093d800000093d80000050d7000001452b00faa0000000719000000008b00061a50142000c35501f900186a504d10030d45085d0061a8509c400c3505)⟩
def wave24RLLRRRLLLRRLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRRRLLLRRLPage1)
    [wave24RLLRRRLLLRRLPage0]
def wave24RLLRRRLLLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100691a4)
theorem wave24RLLRRRLLLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2e75,0x3018),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRLLLRRLList wave24RLLRRRLLLRRLTree _ (by decide +kernel)
def wave24RLLRRRLLLRRRPage0 : Entry := .page
  ⟨⟨1,0x4268,0xd412,0,0x1a16,0x4cb,2,0x5a88,0x4491⟩,Move.read,
  (Bits.readTree 9 0x51d501646c51d50000003e0000000311a15d5e0000015d5e00000000860124f8582d00000092df186a000000186a0063290c8e0000007a9f8aa0d000000aa0d0420204a980000023e8630d400000030d4020700178c800000961e084f700000084f704458069e00000025cb81c914000001c9140e72c1c2500000097cf8691980000069198344a073be000002618e181cc00000181cc0bb20001140064b4a02800067c2a03ec006ddca0558007a12a06c400927cbdc180000098da8577c800000577c8289b87ab20000026566140d800000140d808ee000114005e9abfc080000099b704c930000004c930214884087000001342b0920c000000920c03d880008b002d02582b60000026996107820000010782064bc0011600587ea03f0005b8cb0ef8000004d7541eb04000001eb040b27c23150000009bac0360d800000360d80f7d000458014992c8b00000013888054170000005417003830008b0027ac501f9002ab959dd6000002710e091fe00000091fe0000017c74000004dddc0e950000000e950000000022c007a114050800927d72d50000009d44815ef00000015ef00000065a40000013f6901dcd0000001dcd000000008b00124f5cae00000028a7c01eee0000001eee00000198c40000051f6c025400000002088000003340000000a464002a10000000221000000671e0000014a3d003a80000000182000000008b0001865014200030d501f900061a502b0000c355041e00186a50b410030d450f840061a85103800c3505)⟩
def wave24RLLRRRLLLRRRList : ℕ → Entry := fun _ => wave24RLLRRRLLLRRRPage0
def wave24RLLRRRLLLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRLLLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2e75,0x3018),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRLLLRRRList wave24RLLRRRLLLRRRTree _ (by decide +kernel)
theorem wave24RLLRRRLLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2e75,0x3018),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x2e75,0x3018),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2e75,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x2e75,0x3018),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2e75,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLLRRR
theorem wave24RLLRRRLLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x2e75 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] 2 0x2e75 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x2e75),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] 2 0x2e75 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2e75,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLLRR
theorem wave24RLLRRRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLLR
def wave24RLLRRRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x10185,0,0x4733,0x579,0,0x6078,0x38c9⟩,Move.read,
  (Bits.readTree 7 0x3e245ee14000005ee14000002770000002b970c350000000c350000cb8004380927c2dc600000049db0c350000000c3500171f04d180000030cec61a800000061a801cd60002240249f163dc000000f53b186a000000186a00b6810d9f4000004690461a800000061a8039ee021ce000000926588eed8000008eed8598b84c19000001286b0f5bf000000f5bf09e340a126000002518a19b6c0000019b6c10864001160067c2a0284006ddca03f2007a12a055e00927cb5690000004a3ac2a990000002a9901aee42dc0000000949404827800000482782ceb800458016e32e2710000012a7f0624c000000624c025500008b002ab95e6fa00000255cc0790e000000790e000000011600493ebe638000004c3c4079bc00000079bc000003d7c8000009b308095c00000007bb0000007c970000013b8800e7f000000054e000000008b00061a50142000c35501f900186a504d50030d4508660061a8509cf00c3505)⟩
def wave24RLLRRRLLRLList : ℕ → Entry := fun _ => wave24RLLRRRLLRLPage0
def wave24RLLRRRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRLLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRLLRLList wave24RLLRRRLLRLTree _ (by decide +kernel)
def wave24RLLRRRLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0x11ffe,0x11d6,2,0xe11,0x234d,0x81b5,0x19fe⟩,Move.read,
  (Bits.readTree 7 0xc1190c3500c1190000005f00000004fee186a000000186a000000000870124f85f400000012d9830d400000030d4000000110007f9c199d230d400000030d4007faa001100124f8bf1c30d401afcc30d400000030d400c22411ed186a0105e5186a000000186a00a64a0a9d8c35008ad80952f000000952f0315985fa061a8045f6c3ffd4000003ffd412f80318830d40233881acf4000001acf406586001120067c2a027c006ddca03e6007a12a055000927cb9d6186a011c510bb5f000000bb5f0243c0d8a0c35008f3c04b8c0000004b8c00202800448016e32f1e061a8048690229180000022918000003c1830d40249e4100b600000100b60000000112004f58a027c005572bf18186a012a690715c000000715c000000937461a804b42016fac0000016fac0000000228007a11404fc00927d6859186a0131c0037110000003711000000a4f461a804cbdc067400000006740000002b1b186a013b8d01ebe0000000ebb000000008a00061a50140000c35501f600186a506350030d4509bd0061a850b2400c3505)⟩
def wave24RLLRRRLLRRLPage1 : Entry := .page
  ⟨⟨1,0,0x10daf,0x1a7d,0,0x1259,0x2f18,0x7ac9,0x1fdc⟩,Move.read,
  (Bits.readTree 9 0xc0918c3500c09180000075300000056de186a000000186a000000000870124f85d28049d01899630d400000030d4009846129a186a00cfc71660a000001660a049b60a048c350081260bbda800000bbda8490805eac61a80449e0541bc00000541bc23404334c30d4022a021dce8000001dce8088e200112006ddca027c007a12a03e600927cbe14186a0115710de03000000de0303b0a0f438c35008b7186575000000657501744800448017a6afc4061a80460682dff0000002dff0084c0200e1869a118df0af1c000000af1c01ac1081c061a7046510299480000029948050640022800adf14050000b0fd407d400b71960ef186a01199f0a112000000a112011390856461a80468cc269fc00000269fc031fc0022800a7d56194186a011b700947b000000947b008580887061a8046e3822fdc0000022fdc002a80022800a1bd4050000a4c962511869911ced0873100000087310000508d1861a8047a702085c000002085c000000022800989540500009eb14106000aae563b0186a012196079860000007986000000984461a804928c1bc6c000001bc6c000000022800864567ba186a0129b605d860000005d86000000008a001e84501f600249f5bb4061a804c02011d780000011d78000002e7c186a013851031ad00000031ad000000008a00124f5b6dc61a804f09006b340000006b34000002f81186a0145c501a640000000d09000000008a00061a50140000c35502ac00186a50c9d0030d450f710061a85102400c3505)⟩
def wave24RLLRRRLLRRLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRRRLLRRLPage1)
    [wave24RLLRRRLLRRLPage0]
def wave24RLLRRRLLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem wave24RLLRRRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x2e75),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRLLRRLList wave24RLLRRRLLRRLTree _ (by decide +kernel)
def wave24RLLRRRLLRRRLPage0 : Entry := .page
  ⟨⟨1,0x2af8,0xe315,0,0x7c2,0x6d4,0,0x61e7,0x36cc⟩,Move.read,
  (Bits.readTree 8 0x1541d12e051541d00000086c00000034662ce36000002ce36000000010e0249f0be90000001987c589d000000589d0007b02bec000002bd2454e600000054e600d9e0002200249f164e4000001d41e2d0ae000002d0ae0f6081a480000011bf91502300000150230954c0fff80000093c9077de80000077de8314b0481a000002536e19a380000019a3809e1e12f5000000960005558000000555801c8a800450019f0a80a0001b77280fa801e84a815500249f2d0f400000259fc137dc00000137dc05f1614e480000096fb04975000000497501553000450017a6ad5a20000025f4e0ec48000000ec48021d000114005b8cb6fb800000980102fff0000002fff000000004500155caeba400000265a2091cc00000091cc000000011400493eb3fa4000004d6380951800000095180000028590000009d37008e300000008d1000000520900000141f101009000000070c000000008b00061a50142000c35501f900186a505870030d4509120061a850a7900c3505)⟩
def wave24RLLRRRLLRRRLList : ℕ → Entry := fun _ => wave24RLLRRRLLRRRLPage0
def wave24RLLRRRLLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2e75,0x3018),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRLLRRRLList wave24RLLRRRLLRRRLTree _ (by decide +kernel)
def wave24RLLRRRLLRRRRPage0 : Entry := .page
  ⟨⟨1,0,0xfe47,0x1846,7,0x2545,0x2116,0x821b,0x297a⟩,Move.read,
  (Bits.readTree 10 0x5e7e061a805e7e0000003a240000013f4061a800000061a8000000002200493e1625400000158c830d400000030d400000015320aeed0c8be1858e000001858d04c5e0008900927c5839461a80372f061a800000061a801d3402444186a011016186a000000186a00d3da0b7e061a6c449544b16c000004b16c1f95c33fe186a0111e80f98d000000f98d052810dc3861a8044aa83944c000003944c116cc38a3186a01138b0ddf9000000ddf9041ff0e4f861a8044fc434d280000034d280eab80022800c65d4050000c969407d800cf8540ab000dbb940d8800f425410600124f979c2186a0114c00c9ac000000c9ac034350eb2461a80452643153800000315380c4f43b02186a01152d0c061000000c06102dc20008a002fae501400030105ed0061a80457042f340000002f3400ae6c3ba6186a0115e20b855000000b855028680008a002eeb5efb861a80459442cf1c000002cf1c094743c60186a0116660afe9000000afe90226b0008a002e2750140002e89502ac002f4d5f29061a8045ba42ae74000002ae7407d2c3d12186a0117070a75b000000a75b01c160008a002d645f53061a8045ec428dd00000028dd0065543da4186a01181909f9c0000009f9c0167e0008a002ca050140002d025f8e061a8045f8826da00000026da004c503e90186a01184809711000000971100f8b0008a002bdd5fb6061a80462fc246d800000246d8030780022800adf1407d800b0fd4133800b7197f8d186a0119bf08b6b0000008b6b0074c080ea30d40234781073a000001073a0007e001160053eab041061a8046f281fd7c000001fd7c000000022c00a4c960d10c3500902a03bb38000003bb380000000458013d62815780155cac1a4186a012d1406e020000006e02000000834e30d4026d7a0c91c000000c91c0000000116004322b046061a804ed28155640000015564000000022c007a11407e400927d607f8c35009f3a020b600000020b60000004084186a0141ac02e050000002e05000000008b00124f581b430d40286ba043800000004380000001023c61a805129405cec0000005cec000000022c00249d60260c3500a345805fc80000005fc80000041dc186a014b2500c57000000060d000000008b00030d5014200061a502b0000c355041e00186a513120030d45180c0061a85197600c3505)⟩
def wave24RLLRRRLLRRRRList : ℕ → Entry := fun _ => wave24RLLRRRLLRRRRPage0
def wave24RLLRRRLLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2e75,0x3018),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRLLRRRRList wave24RLLRRRLLRRRRTree _ (by decide +kernel)
theorem wave24RLLRRRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2e75,0x3018),(0x6e1b,0x781e)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x2e75,0x3018),(0x6e1b,0x781e)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x2e75,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x2e75,0x3018),(0x6e1b,0x781e)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x2e75,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLRRRR
theorem wave24RLLRRRLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] := by
  refine Covers.join 2 0x2e75 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] 2 0x2e75 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x2e75),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] 2 0x2e75 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2e75,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLRRR
theorem wave24RLLRRRLLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLRR
theorem wave24RLLRRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLLR
def wave24RLLRRRLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xe2fa,0,0x1d8a,0x6b3,0x1f4a,0x5e05,0x523a⟩,Move.read,
  (Bits.readTree 6 0x14e22bac4000002bac4000001314000000e8185e630000005e630000000021c0493e1642400000293185d030000005d030138803014000001fb1824bc20000024bc20aab011480000008f9e08d540000008d5403854854c4000002668a1c05e000001c05e0d3f400114007a12a028000927cbb1d0000009c7e051648000005164820db87cfa00000271fa0f38c000000f38c03b8000114005572b2344000004fb081418c000001418c000000022c00927d77390000009fda814200000001420000000784e0000014f9001f2f0000000d65000000008b000c355014200186a503650030d4505860061a85063a00c3505)⟩
def wave24RLLRRRLRLPage1 : Entry := .page
  ⟨⟨0,0x4650,0xdce5,0,0x1a64,0x5a1,0xcc3,0x5fab,0x49a6⟩,Move.read,
  (Bits.readTree 9 0x52c52eb40000052eb40000024200000019700b45d800000b45d800000004380927c2c60000000453b0c350000000c350053d686a7c000003c02c5800c000005800c249c427090000011426186a000000186a010b360c66c000004a3f84ecac000004ecac33d0838410000012bca10b5c0000010b5c09f630ecec000004b1943801c000003801c2079c0022800cf854050000dbb9407d800f42540ab00124f97f490000012d9f0d078000000d078078eb082600000025d0417e5c0000017e5c0da1c00116005e9ab0cd4000004bcc82b758000002b7581817c22d980000097a9853aa00000053aa02e1a046e30000012fa90a082000000a082057600008b002b7c50142002c3f501f9002dc65901400000260ba1301000000130100a1aa12560000004c218249040000024904133180022c00a7d5653080000098e8841a080000041a08203b800458014992cd3300000132bf0785700000078570385f0a0ae000002665e0e046000000e0460655600116004c4aa0284004f58a06ce005572b4d20000004da001220c000001220c00000322e8000009a5a81d7a0000001d7a0000000045800f42280a100124faed7e0000013b460228e000000228e000000dd64000002804401f720000001f72000001be9c0000050b600294000000022480000037fb800000a1e0802e6800000023f80000070f60000014513003af000000017f000000008b0001865014200030d501f900061a502b0000c355036700186a50bfa0030d450f870061a85103b00c3505)⟩
def wave24RLLRRRLRLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRRRLRLPage1)
    [wave24RLLRRRLRLPage0]
def wave24RLLRRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem wave24RLLRRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRLRLList wave24RLLRRRLRLTree _ (by decide +kernel)
def wave24RLLRRRLRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x126bf,0,0x1a3a,0x7b9,0x6039,0x596d,0x4d07⟩,Move.read,
  (Bits.readTree 6 0x6f6630d400000030d4000000173d061a800000061a80000000018c0493e17354000002c7fc61a800000061a800c3e83e9a000001f3ba29ffe0000029ffe0b10c166e0000008b490a70f800000a70f8409786ebc00000253dc254b800000254b81357200114007a12a028000927cb1aa0000004c89834080000003408016f9028a48000009a8185088000000508801d170004580155cadf470000013749062040000006204000000008b00249f590a700000138f8030de00000030de000000955f00000148af02939000000113a000000008c000c355014400186a503690030d45058a0061a85063e00c3505)⟩
def wave24RLLRRRLRRLList : ℕ → Entry := fun _ => wave24RLLRRRLRRLPage0
def wave24RLLRRRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRLRRLList wave24RLLRRRLRRLTree _ (by decide +kernel)
def wave24RLLRRRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0x10719,0x2420,0,0x1cf8,0x4013,0x8625,0x28b4⟩,Move.read,
  (Bits.readTree 9 0x14a3186a000000186a0000000a78079bc186a000000186a000000000740124f85c85039b20b5fa186a000000186a0000000f650995e0cf8b1868e000001868e05dc00008800927c5da78c3500664b8b483800000b4838271607a0061a803de685b064000005b064216c43b5430d4022fa82184c000002184c0d0fc00112007a12a027c00927cb4338c35008b69074520000007452029af856d230d4022e2e1ac6e000001ac6e08e62163d0c35008beb861e300000061e301d0e8004500161fa80a00016e32db3630d4023142163b600000163b6059b217bb0c35008c610557400000055740141885fd430d402333e145140000014514043e0001140050dea0280005264b8648c35008cc404cfc0000004cfc00d67062e230d402340e1246400000124640295c00114004dd0b92c0c35008d340470b800000470b809428666630d402357a10fb60000010fb601b3800114004ac4a0280004c4aa0558004f58a099c005572b9f88c35008d8783e7d8000003e7d8023586bd030d40237c60ea90000000ea900000000114004630bb048c3500904283677800000367780000000450010c8af30230d40249140c5e0000000c5e0000001e1d0c3500957902c310000002c310000000045000dbba80a0000f42281b100124faf6ce30d40265b008ebe0000008ebe000001d638c35009b600194780000019478000000045000927af42830d4027666036280000003628000001d598c35009e47006d780000006ab8000004778186a014352012b9000000057a000000008b00030d5014100061a501f7000c355036300186a50e0d0030d45102c0061a85119400c3505)⟩
def wave24RLLRRRLRRRPage1 : Entry := .page
  ⟨⟨1,0x4650,0xd2bb,1,0x18d5,0xba3,494,0x56b9,0x4feb⟩,Move.read,
  (Bits.readTree 8 0xa02580fc58a0258000006a2000000310115fd00000015fd000000000870124f85ae00000008626186a000000186a00b38d0e700c350076b48b615800000b61585d2b0525230d4022c1c30d400000030d40247e619f40c35009452091db80000091db85ac40750430d402570c1f772000001f7721252c1eb78c3500967e869c500000069c503be8800450019f0a80a0001b77280fb001e84a815600249f2c17a1869f12e3d0c402000000c40206e8c086e230d4025d321698e000001698e0c83200116005e9ab15cc61a804bce829078000002907815f2023d08c3500983b04b388000004b38827170004580161fa80a10016e32c9f4186a01311d087530000008753042150991830d40263d00f6b4000000f6b4071be00116005264b3d0061a804cccc1bc88000001bc880ca340022c009eb1407e400aae56a9a0c35009b66022f080000022f080000066c3186a013489038cb00000038cb000000008b001e845014200249f5dc3230d40276b2042500000004250000001bbb861a804fffc03e3c0000003e3c0000037da0c3500a128004cb000000042a0000007105186a01451f00723000000030f000000008b00030d5014200061a501f9000c35502b000186a5091f0030d450cac0061a850d6000c3505)⟩
def wave24RLLRRRLRRRList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRRRLRRRPage1)
    [wave24RLLRRRLRRRPage0]
def wave24RLLRRRLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002e753)
theorem wave24RLLRRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRLRRRList wave24RLLRRRLRRRTree _ (by decide +kernel)
theorem wave24RLLRRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6e1b,0x781e)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6e1b,0x781e)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6e1b,0x781e)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLRRR
theorem wave24RLLRRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLRR
theorem wave24RLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x3018),(0x6419,0x781e)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x3018),(0x6419,0x781e)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x2cd3,0x3018),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x3018),(0x6419,0x781e)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x2cd3,0x3018),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRLR
def wave24RLLRRRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xefb3,0,0x3a63,0xbcf,129,0x64d2,0x3f01⟩,Move.read,
  (Bits.readTree 6 0x5aa8b43b000000b43b00000073a00000042e9186a000000186a000000000870124f85f8f0000008b59186a000000186a0027360c74800000612e8c350000000c350037e40004480493e2da24000001fab830d400000030d4016f1a107740000047eb04d608000004d6082b8f4287600000091d5877c100000077c10442a05a7500000129bb0a959000000a959058a40008b0036ee50142003d09501f900493e5cdc20000025dc00c52c000000c52c00c361f820000004b65c0fc60000000fc60000000022c00927d7ed38000009a2e810df00000010df0000007e6700000139eb010020000000ff8000000806c000001409000c5a0000000532000000008c00061a50143000c35501fa00186a503680030d4506430061a8507ac00c3505)⟩
def wave24RLLRRRRLLLList : ℕ → Entry := fun _ => wave24RLLRRRRLLLPage0
def wave24RLLRRRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRRLLLList wave24RLLRRRRLLLTree _ (by decide +kernel)
def wave24RLLRRRRLLRLLLPage0 : Entry := .page
  ⟨⟨1,0x4268,0xf069,0,0x34b0,0x904,0,0x5edf,0x3c8a⟩,Move.read,
  (Bits.readTree 11 0x4a8b553800000b5538000005b300000041db1865a000001865a00000000870124f85cdf0000008e51186a000000186a001b930a6480000064a20c27f800000c27f8375c0004480493e2ccc40000020f9c30d400000030d40143281c7800000091d40c350000000c3500642c87d9c00000247b0280de00000280de13bd000114008646b17740000049ae8459f400000459f42189824ef80000094190815d000000815d03db704c07000001291f0f91b000000f91b0761209a0c00000254141deac000001deac0e0e800116006f62a02840070e8a03f20073f6b38a4000004a9dc3aa20000003aa201b68c275780000095498730180000073018357b00045801b462cf370000012b1c0e0e6000000e0e6067ce09f8400000257501b8dc000001b8dc0ca5600116006b90a0284006c54b412c000004b03435ddc0000035ddc18810286b800000962f0694a000000694a02f6f80045801a82ad1790000012c3c0d197000000d19705e8c0a384000002594219d6a0000019d6a0b92a001160068e6b4824000004b31c33050000003305016b3029288000009678864bf00000064bf02c8400045801a08a80a1001a2128158001a522820f001ab3ad29d0000012d200c7c3000000c7c30580e0a5d80000025ada18bb20000018bb20add600116006760b4cd0000004b62430c440000030c44153b829c100000096e8860740000006074029c4800458019a7280a10019bfad3d00000012ddf0bf0a000000bf0a0525f0a8320000025bea178a400000178a40a0c8001160065d8b5174000004b82c2e318000002e318138b80022c00caed407e400cc756a7c000000978a8598d800000598d82501855940000012efa0aeb6000000aeb6046d40008b0031f85ac760000025eca156380000015638088fc15ba0000004bff829cd00000029cd0107280022c00c4d54050800c65d40ac000c96941ec400cf8543b5c00dbb9446cc00f42544c7c0124f96bc0000000988804fb28000004fb281e23058d9000001310b0978900000097890363f0008b0030105b46c00000264d2118b000000118b005c5400116005e9ab7484000004d5341b098000001b09802c400022c00b71971f00000009ae302ddc0000002ddc000000004580155caf2ed00000136380436f000000436f000000008b00249f5e5060000027d9a0487c000000487c000001cdb40000050ed4043a000000043a0000003a12800000a304004dc8000000460000000752c00000148fa0076e0000000332000000008b00030d5014200061a501f9000c35502b000186a506fa0030d451afb0061a851c6400c3505)⟩
def wave24RLLRRRRLLRLLLList : ℕ → Entry := fun _ => wave24RLLRRRRLLRLLLPage0
def wave24RLLRRRRLLRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLLRLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3018,0x31bb),(0x6419,0x691a)] :=
  cover _ wave24RLLRRRRLLRLLLList wave24RLLRRRRLLRLLLTree _ (by decide +kernel)
def wave24RLLRRRRLLRLLRPage0 : Entry := .page
  ⟨⟨1,0x2af8,0xe6de,0,0x6ea,0x5f4,0,0x6d88,0x3122⟩,Move.read,
  (Bits.readTree 8 0x549204715054920000002400000000e130b330000000b330000000004380927c2c7980000034508b20e800000b20e8042186bc00000053908c350000000c35002ba68004400493e2e078000003b5b861a800000061a8025fd022eb0000011adb1369f000001369f08e650ab4c0000049464382740000038274180f0302500000126b80bf73000000bf7304ca20cd000000049d842c350000002c35010f1034d5000001271d0a40e000000a40e03b930008a00325a501400033e1501f60036ee502ac003d095036200493e5d9a80000049ef42555400000255540c37c382b000001293b08b960000008b9602a910008a002f4d5e6e8000004b0001bad4000001bad4033240022800b7197dfb0000012c0705cac0000005cac000000008a002ab9591400000025b9e089f800000089f8000000011600493eb42ac000004d37c0944400000094440000028cc0000009c648089b000000089b00000053350000013f7e0113a000000078b000000008b00061a50142000c35501f900186a505880030d4509cb0061a850b3300c3505)⟩
def wave24RLLRRRRLLRLLRList : ℕ → Entry := fun _ => wave24RLLRRRRLLRLLRPage0
def wave24RLLRRRRLLRLLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLLRLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3018,0x31bb),(0x691a,0x6e1b)] :=
  cover _ wave24RLLRRRRLLRLLRList wave24RLLRRRRLLRLLRTree _ (by decide +kernel)
theorem wave24RLLRRRRLLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3018,0x31bb),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3018,0x31bb),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3018,0x31bb),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3018,0x31bb),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3018,0x31bb),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRLLR
def wave24RLLRRRRLLRLRPage0 : Entry := .page
  ⟨⟨1,0x4268,0xe69c,0,0x234f,0xa80,0,0x604b,0x40aa⟩,Move.read,
  (Bits.readTree 8 0x2ac54099cc2ac54000001aa0000000e0ac5c84c000005c84c000000021c0493e17480000001dafc5e428000005e4281388028e20000015ca830d400000030d4014056001120124f8b2d50000007a278c350000000c3500622b06faa000002440c2c0a2000002c0a21a0e6116b00000049d304b470000004b4702afc0247e800000946a880528000008052848be00045801cfdaccc40000012b0c0d9b1000000d9b1079740a31400000257f0191b800000191b80de6c14f7c000004b4a42de5c000002de5c18e9c0022c00c9694050800cf85407e400dbb940d9c00f425410740124f96b37000000967c05507800000550782d4b859290000012cab09d550000009d55051cd0008b002f4d5b7b00000025c8210e420000010e420852600116005b8cb8914000004b65014ed40000014ed4000000022c00aae578ad00000096f701f068000001f06800000004580124faf26f000001315202a9c0000002a9c000000e43c0000026a4603b620000003b62000000011600249ebc778000004e74403dd40000003dd40000039560000009de5804bd800000041a00000073a70000013e51007ab0000000338000000008b00030d5014200061a501f9000c355036700186a506fa0030d450bf90061a850d6200c3505)⟩
def wave24RLLRRRRLLRLRList : ℕ → Entry := fun _ => wave24RLLRRRRLLRLRPage0
def wave24RLLRRRRLLRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3018,0x31bb),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRRLLRLRList wave24RLLRRRRLLRLRTree _ (by decide +kernel)
theorem wave24RLLRRRRLLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x31bb),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x31bb),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3018,0x31bb),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x31bb),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3018,0x31bb),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRLR
def wave24RLLRRRRLLRRLLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xe6f1,0,0x465,0x50b,0,0x7aa1,0x29e6⟩,Move.read,
  (Bits.readTree 10 0x29b02205dc29b020000013e000000074d0587f800000587f8000000021c0493e16b3c000001a870587c000000587c002bf823060000015f302c7ae000002c7ae0960c001120124f8bfe0000000f1a8186a000000186a00a1030bac0000004658c48764000004876421c843a460000011c480fd2a000000fd2a073990f4bc0000047bbc35ba00000035ba0171b80022800e7ed606e800000902c063060000006306028ec8429c000001220f0b3fd000000b3fd045740008b00356758974000002444615b440000015b44082ec116e40000048c28297b000000297b00f0600022c00cc75635e80000091f204ee48000004ee481b09047c2000001248b096900000009690030c50008b0031975014200325a502b00033e15041e0036ee5058a003d095064000493e591a00000024adc118340000011834053e212c800000049c901f07c000001f07c06c400022c00bd3566c7000000951d831b900000031b900000000458016e32d2610000012ae0059ae00000059ae000000008b002ab95a4d20000025d500971c000000971c00000149b4000004c81c0f4d0000000f4d0000000022c007a114050800927d69330000009a8c01750000000175000000052e000000136f4025680000002568000000a580000002710803cf40000003cf40000000116001e84a028400249eb4a64000004e84405d500000005d500000029420000009ddd807e400000007e40000000045800493ad2d50000013c5d00b860000000b86000000a5980000027a5000f780000000f780000000116000926b4bac000004f97c015a0000000122c0000029758000009f4980187000000013580000053160000013e9e00199000000013c000000fbd713ea100002000000000000000000780000615012f0000c3501e60001865029d00030d5040b00061a50579000c355079e00186a50be80030d4513090061a85147200c3505)⟩
def wave24RLLRRRRLLRRLLList : ℕ → Entry := fun _ => wave24RLLRRRRLLRRLLPage0
def wave24RLLRRRRLLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x6419,0x691a)] :=
  cover _ wave24RLLRRRRLLRRLLList wave24RLLRRRRLLRRLLTree _ (by decide +kernel)
def wave24RLLRRRRLLRRLRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xf160,0,0,0x199d,0,0x733c,0x2d68⟩,Move.read,
  (Bits.readTree 8 0x2b53630d402b53600000196800000023482ec9a000002ec9a00000001100249f0bc72000000e6622c64a000002c64a016621b23000000ac8c186a000000186a005eab0008900927c5a9c8000003ce0861a800000061a802933c3af700000112611664e000001664e0b617081d600000229c0242740000024274107d200116008646b1f200000045de83e95c000003e95c1ba3c25878000008d5b06a508000006a5082bf100045801cfdacf890000011b580c924000000c924052180a2f40000023956169580000016958086f800116006aceb4c680000047fe0253dc00000253dc0b2900022c00cf85407e400dbb940d9c00f425413500124f96bd980000092830350380000035038000005a310000012e8b05bd00000005bd0000000008b002ab95b210000002644809ccc0000009ccc00000168ec000004d1f40fa68000000fa68000000022c007a114050800927d6d1a0000009b7e817d500000017d500000059d80000013a3a0214b000000214b000000008b00124f5998a0000027c4002f060000002f060000016878000004f69c041c000000041c0000000022c00249d6d18800000a001804f800000004840000005b5d0000014314009810000000437000000008b00030d5014200061a502b0000c355041e00186a506fa0030d450cb00061a850e1900c3505)⟩
def wave24RLLRRRRLLRRLRList : ℕ → Entry := fun _ => wave24RLLRRRRLLRRLRPage0
def wave24RLLRRRRLLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x691a,0x6e1b)] :=
  cover _ wave24RLLRRRRLLRRLRList wave24RLLRRRRLLRRLRTree _ (by decide +kernel)
theorem wave24RLLRRRRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRRLR
def wave24RLLRRRRLLRRRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xd70e,0,0x1f34,0xbd9,0,0x5b58,0x49df⟩,Move.read,
  (Bits.readTree 12 0xa468016658a46800000078e0000003a6d16406000001640600000000870124f85ec400000082d116b320000016b32022ef0baa80000066028b21c000000b21c027be0004480493e2cf34000001f30a30d400000030d401a9c41d5e800000908b0c2ec800000c2ec879908411d00000125e412f8e0000012f8e0a47c0008b004323590660000024dea20aa80000020aa811868132600000049fb83f708000003f70822afc274700000094a48765680000076568407580045801c3a280a1001cfdad0c300000129480e0df000000e0df078f60a39000000255301ae6a000001ae6a0e5e600116006c54b4b7c000004ad9433b380000033b381b6d42a0f000000956f06538800000653883554854b90000012a990c6d8000000c6d8068440008b003442501420034a4501f90035675ab2e00000256441972800000197280dbb415794000004add82fad0000002fad018c100022c00cdfd6b39000000961505caf0000005caf02f9e8572b0000012bf30b8cd000000b8cd05f300aee4000002584016b840000016b840b9ac00116006514a0284006576a03f200663ab5f00000004b2502ced8000002ced816e242c0c000000963205947000000594702d6e00045801914ad86c0000012ce30b101000000b10105a090b17200000258de15ce60000015ce60afbc0011600638ea02840063f0b6424000004b3d42b134000002b134159d02cb000000096ae85572000000557202ada000458018b32d9b10000012d740a887000000a887053e30b40e0000025a8814d7a0000014d7a0a51e00116006208a028400626aa056000632ea0b180064b4a123e0067c2a1964006ddca1dae007a12a208800927cb6978000004b5dc295940000029594147142d5780000096be0515f800000515f827ce00045801851adaf70000012df609ef50000009ef504ce00008b0030725b77c0000025d7613ca40000013ca409b0c17164000004b93c25dc00000025dc011ce00022c00beb94050800c0416e85800000978e04a0c8000004a0c8227f85dcb0000012f3b090ce00000090ce0428c0008b002eeb5bcd80000025f70112f800000112f80795c00116005d12a03f2005e9ab7f78000004c2542018800000201880da70319080000098af03a518000003a51816530004580161fa80a10016e32e67700000133b00520e000000520e000000008b002ab95ec3000000267f40796a000000796a000000011600493ebdc10000004dfd00a9ac000000a9ac000003b6d0000009e1080e970000000e970000000045800927af7550000013e57015120000001512000000eea000000280c801c620000001c62000000011600124ebde3c0000050598029b400000029b4000003bc5800000a1340037f000000037f0000000045800249af7ab00000142e40052f000000052f000000ef5000000286c6006f000000006f00000000116000492bdf38000005107c00ae4000000089c000003be0000000a21e800ae80000000898000007798000001444e000b8000000008c000000ef3200000288a8000b6000000008c000001445900002000000000000000000650000185011c000030501d30000615028a0000c350341000186504af00030d5061d00061a5078b000c35508f900186a5118d0030d4522b30061a85241c00c3505)⟩
def wave24RLLRRRRLLRRRList : ℕ → Entry := fun _ => wave24RLLRRRRLLRRRPage0
def wave24RLLRRRRLLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x31bb,0x335e),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRRLLRRRList wave24RLLRRRRLLRRRTree _ (by decide +kernel)
theorem wave24RLLRRRRLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x31bb,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x31bb,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRRR
theorem wave24RLLRRRRLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x31bb ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] 2 0x31bb = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x31bb),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] 2 0x31bb = ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLRR
theorem wave24RLLRRRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLLR
def wave24RLLRRRRLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xe5e7,0,0x3154,0x86a,199,0x5a0e,0x40bc⟩,Move.read,
  (Bits.readTree 8 0x71215d750000015d75000000b2600000078c22f464000002f464000000010e0249f0b9620000010d482f556000002f5560471a14ba000000beb1186a000000186a006c260008900927c599f8000003f7e861a800000061a802cfe0399d0000012226186a000000186a00d8b10fddc000004a0704cfc4000004cfc42b9d000228010c8d635200000094d5886c880000086c884d0284a520000012aa40e2be000000e2be07edd0008b0039fb59d9000000256b01a47a000001a47a0eac614450000004aeb030d440000030d441afc40022c00d59d69bc00000095a505ac30000005ac303166056040000012ad60a8f1000000a8f105a5e0008b00325a501420033e1502b00036ee5041e003d095058a00493e5b14200000257ba1258400000125840975417b68000004b6e81fb8c000001fb8c0ef780022c00b719730d80000098f2829aa00000029aa001400004580155caf6b300000131a203d7f0000003d7f000000008b00249f5ece000000272600410c000000410c000001dd34000004fb2403e940000003d84000003c10800000a0cd805460000000446000000794c00000144650067900000002a3000000008b00030d5014200061a501f9000c35502b000186a5058c0030d450bf80061a850d6100c3505)⟩
def wave24RLLRRRRLRLList : ℕ → Entry := fun _ => wave24RLLRRRRLRLPage0
def wave24RLLRRRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRRLRLList wave24RLLRRRRLRLTree _ (by decide +kernel)
def wave24RLLRRRRLRRLPage0 : Entry := .page
  ⟨⟨1,0x2af8,0xe759,0,0x92c,0x9ee,0,0x6b16,0x31fb⟩,Move.read,
  (Bits.readTree 7 0x2aa4e252fe2aa4e0000017b800000070845a8d4000005a8d4000000021c0493e16bf4000001aa385a298000005a298026d4209800000160b42cb24000002cb2408c50001120124f8bbcb000000ef60186a000000186a00987b09e6c00000472c44d41c000004d41c236dc308300000124ac0e0bc000000e0bc0600d0da3c00000494903099c000003099c13a8039a500000126a40a361000000a361039ef0008a0033e1501400036ee501f6003d09502ac00493e5f548000004a054241dc00000241dc0bd1c209c00000095e4037fb80000037fb80745800458016e32c5e70000012d5405c200000005c20000000008b002ab95a3b00000025e56087c200000087c2000000011600493eb526c000004df84093300000009330000002ab80000009dfe0089e000000089e000000570200000143230110b000000077c000000008b00061a50142000c35501f900186a504d40030d4508610061a8509ca00c3505)⟩
def wave24RLLRRRRLRRLPage1 : Entry := .page
  ⟨⟨1,0,0xe666,0x186a,24,0x2c94,0x1219,0x779f,0x3199⟩,Move.read,
  (Bits.readTree 9 0xb4cc0c3500b4cc0000004aa8000000cb646192c000006192c00000002240493e16a1400000143a030b180000030b18012421835087ea0cfb7185160000018516063e90008900927c592e461a803888461a800000061a802133829e9186a010f3f14c590000014c59092160d69c61a80436884bf54000004bf542184438a6186a010c90102a700000102a7063640008a0039fb5ed8061a8043bbc3bfc8000003bfc8152e03c96186a010f430d733000000d7330437e0008a0035675f72461a80441b03159000000315900df4c3fb7186a0110990bd72000000bd7203295080d030d402225416ba00000016ba005b1e0011600632ea02820064b4a03ee0067c2a06c6006ddca099e007a12a0b0a00927cb03d061a80448b02b5f0000002b5f009ea820d68c35008964052da00000052da0110a800458018082c25d186a01138309dc80000009dc801c2d0864a30d402284812ce20000012ce202d4c00116005d12a0284005e9ab0dc061a8045678228d400000228d40375c22c38c35008b1603fe68000003fe6802e88004580161fa80a10016e32c69f186a0119320746300000074630000008df230d40249320d7f0000000d7f00000000116004f58a0284005572b1a1c61a804c5b017a840000017a840000023360c35009ed5026b800000026b80000000045800f42280a100124fac62f186a01407d03c180000003c180000008b5c30d40287d2054f000000054f0000000011600249eb149461a8051ff405a7c0000005a7c0000022e18c3500a4528056500000005650000004743186a014d3f00b410000000582000000008b00030d5014200061a501f9000c355036700186a50a8d0030d4510f40061a85125e00c3505)⟩
def wave24RLLRRRRLRRLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRRRRLRRLPage1)
    [wave24RLLRRRRLRRLPage0]
def wave24RLLRRRRLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem wave24RLLRRRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x31bb),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRRLRRLList wave24RLLRRRRLRRLTree _ (by decide +kernel)
def wave24RLLRRRRLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xe42b,0x14e5,0,0x3fb1,0xa3b,0x6d22,0x3dd8⟩,Move.read,
  (Bits.readTree 8 0x2d95c30d402d95c0000018760000003a3d186a000000186a000000000890124f85e1000000051d18c350000000c350003138436818eb818dd830d400000030d400ab7a001140124f8b6e88c350076200c350000000c350047c60715030d402164a30134000003013416b401edf0c35008639897f880000097f88422b00045002191ac4f3186a010bcd109d000000109d006c1208f2a30d4021bc41b9c0000001b9c00923e001160073f6b2d6461a8043c383347000000334700fe5426388c350088e9061ff00000061ff01dd900045801ab3aceee186a0111520b800000000b8000335b0a18030d40224d014e300000014e3004ab2001160064b4a02840067c2a0560006ddca083c007a12a0b1400927cb477061a804530023368000002336803ec42b128c35008bc18402080000040208051a000458016e32d858186a011ef906ba00000006ba0000000008b002ab95ae2c30d40273b00a43c000000a43c000000011600493eb58b861a80516c40b7d4000000b7d4000002b7a0c3500a4f080ae68000000ae68000005995186a015381013e400000009b2000000008b00061a50142000c35501f900186a504d50030d450b410061a850cac00c3505)⟩
def wave24RLLRRRRLRRRList : ℕ → Entry := fun _ => wave24RLLRRRRLRRRPage0
def wave24RLLRRRRLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLLRRRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRRLRRRList wave24RLLRRRRLRRRTree _ (by decide +kernel)
theorem wave24RLLRRRRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] := by
  refine Covers.join 2 0x31bb ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] 2 0x31bb = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x31bb),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] 2 0x31bb = ![(0xf14,0x1047),(0x3b150,0x42298),(0x31bb,0x335e),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLRRR
theorem wave24RLLRRRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLRR
theorem wave24RLLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRLR
def wave24RLLRRRRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xe9f3,0,0xe30,0xc54,0x340f,0x5a05,0x564f⟩,Move.read,
  (Bits.readTree 6 0x3b0c586b800000586b80000020c4000000ef106043c000006043c00000002200493e1762c0000029d585f76c000005f76c138882097000001028d135d300000135d30567c0b8300000048f645832000000583202cd04383000000128f20cdad000000cdad04b3d0008a003d095014000493e58fa6000002556e13d380000013d3805cbe148a0000004b6701d2ac000001d2ac021080022c00aae56f390000009d5302a8a8000002a8a800000004580124faff4800000142f802bed0000002bed0000008285000001536a021ac0000000f84000000008c000c355014300186a503680030d45058a0061a85063e00c3505)⟩
def wave24RLLRRRRRLPage1 : Entry := .page
  ⟨⟨0,0x4650,0xce5a,0,0x1084,0x539,698,0x6595,0x4861⟩,Move.read,
  (Bits.readTree 8 0x132f802af1132f8000000a1a000000587a29fca0000029fca000000010e0249f0b352000001060430d400000030d40135a81ddc000000ef9b1516500000151650974f0afa00000045d945cdac000005cdac4373c379f000001268b1149c000001149c0aa900f55c000004a56031d080000031d081dcac0022800dbb94050000f425407d80124f962d4800000955e0557280000055728328884a120000012c5c08dbb0000008dbb04f170008b002dc659e700000025c600eaa8000000eaa8077ec155ec000004bd381a248000001a2480d2f40022c009eb14050800aae56e2d80000098d3021bb80000021bb8031f0691d00000132be034800000003480000000008b001e845014200249f5d1920000026c280522c000000522c000001a300000004e77c06f980000006f98000000022c00493d74418000009f1d8073e800000073e80000069870000013ff5008c00000000790000000d3f0000002810a00a300000000806000001eee00000142c10041d00000001b900000000890001865014000030d501f700061a502ae000c355041c00186a508660030d450b3d0061a850bf100c3505)⟩
def wave24RLLRRRRRLPage2 : Entry := .page
  ⟨⟨1,0x4a38,0xc436,0,0x9be,0xaf2,0,0x56eb,0x51fa⟩,Move.read,
  (Bits.readTree 7 0x259680acc825968000001e44000000af94514c800000514c8000000021c0493e171b0000001f5c461a800000061a802a014218b000000ec4914ecc0000014ecc0b31d0bfc40000045bfc5bfe4000005bfe449b0c3c29000001236d0f853000000f85309200086cc000002493a1ab20000001ab200f87e11be000000498802d300000002d300195ec0022c00cf854050800dbb9407e000f42540ab80124f96592800000939f04c630000004c630288f84fd5000001299d07f260000007f2603dbc0008b002dc65ab0e00000255480dcf6000000dcf60645817014000004afc4172340000017234088240022c009eb14050800aae5719a00000098d881d7b0000001d7b000000004580124faedff00000133ab028ab00000028ab000000dbe80000026ee60374e000000374e000000011600249ebb63c000004f0bc03a500000003a500000037300000009f118044c80000003ce0000006fec00000140e400728000000030e000000008b00030d5014200061a501f9000c355036700186a506fa0030d450a8a0061a850b3e00c3505)⟩
def wave24RLLRRRRRLList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRRRRRLPage2)
    [wave24RLLRRRRRLPage0,
     wave24RLLRRRRRLPage1]
def wave24RLLRRRRRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00637660001000f141)
theorem wave24RLLRRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x6419,0x6e1b)] :=
  cover _ wave24RLLRRRRRLList wave24RLLRRRRRLTree _ (by decide +kernel)
def wave24RLLRRRRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xdb91,0,0x9e3,0x8cf,0x216d,0x591f,0x5281⟩,Move.read,
  (Bits.readTree 6 0x1b052b080000052b0800000357800000199c8b3cc000000b3cc000000004380927c2daa00000045928c350000000c35004e2007904000003e444476c000000476c016e7c2b4f0000011e2815b150000015b150b9b70d200000004a58030fa00000030fa0168fc0022800f425405000124f9619e0000009546049ee00000049ee01d4284d2f0000012cec07133000000713301e970008b002ab95b2d000000270f2092880000009288000000011600493ebd460000004ef38097480000009748000003b0e8000009ff2808cb00000008cb000000785c000001474c00f7700000006b5000000008b00061a50142000c35501f900186a5041e0030d45063f0061a8506f300c3505)⟩
def wave24RLLRRRRRRPage1 : Entry := .page
  ⟨⟨1,0,0xcfbf,0x1ea9,0,0x3cc2,0x15b6,0x6d6c,0x45d0⟩,Move.read,
  (Bits.readTree 9 0xb04306ccd0b04300000061b8000001196c5ef10000005ef1000000002240493e17286000001789c2f872000002f872026f81dd70a33e0c9011830e000001830e083b70008900927c5ba3861a8036a605bd30000005bd3021210328f186a01080c1518a000001518a0cb1a0f61461a80433bc3dcb4000003dcb41a00022900c3500867586c300000006c3002a9284905186a010ea60d391000000d391055d90953a30d40221561a3a4000001a3a40b1e2001160064b4a02840067c2a03f2006ddca055e007a12a06ca00927cb322061a804448c2fc44000002fc441213c277f0c350088a605a9a0000005a9a01fe20504e186a0111190ac3e000000ac3e037460008b002e8950142002f4d5a28a30d40223221468a000001468a05dd8149d461a80446f026aa00000026aa009a940022c00b40969b70c3500892a04922800000492280f53054d7186a01123f08a2b0000008a2b0167a0008b002b7c50142002c3f502b0002dc65aa6230d40227660f72a000000f72a00f6a1587461a8045d4c1c630000001c630000000022c00a4c96afc8c35008e6c0355f800000355f80000000458013d6280fc80155cad585186a01283305d9c0000005d9c000000ab0630d4027bfa0981600000098160000000116003d08a028400493eb548861a80524c80ef08000000ef08000002a518c3500a6958152100000015210000000045800927ad51c186a014f7c01eac0000001eac000000aa1030d402a1be0298e000000298e000000011600124eb532861a8054c0402ad40000002ad4000002a990c3500a9b0802bb80000002aa80000056bc186a0155d2004f00000000277000000008b0001865014200030d501f900061a50367000c35504d500186a50d690030d4511b00061a85131a00c3505)⟩
def wave24RLLRRRRRRList : ℕ → Entry :=
  Bits.lookupD (wave24RLLRRRRRRPage1)
    [wave24RLLRRRRRRPage0]
def wave24RLLRRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem wave24RLLRRRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x6e1b,0x781e)] :=
  cover _ wave24RLLRRRRRRList wave24RLLRRRRRRTree _ (by decide +kernel)
theorem wave24RLLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRRR
theorem wave24RLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3018,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3018,0x335e),(0x6419,0x781e)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x3018,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3018,0x335e),(0x6419,0x781e)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x3018,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRRR
theorem wave24RLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 2 0x3018 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] 2 0x3018 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x3018),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] 2 0x3018 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x3018,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRRR
theorem wave24RLLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRRR
theorem wave24RLLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLRR
theorem wave24RLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x5014,0x781e)] := by
  refine Covers.join 2 0x2cd3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x5014,0x781e)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x5014,0x781e)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLLR
def wave24RLRLPage0 : Entry := .page
  ⟨⟨1,0,0x13da0,0xf55,22,531,0x52bb,0xa761,0x122b⟩,Move.read,
  (Bits.readTree 6 0x17b7302725186a000000186a0000000b242027e60c350000000c350000000003c80927c2c4e044341691830d400000030d40000001040475ec404dc47e340000047e340a35c220461a804975c3212c000003212c091642c4461a804c718203f800000203f8000000022000927d7af861a805008c12d280000012d280000035f230d4028f5204a640000004a64000001d17186a01546f01d8b0000000f3f000000008900061a5013e000c35501f200186a5035a0030d45040d0061a8504bf00c3505)⟩
def wave24RLRLPage1 : Entry := .page
  ⟨⟨1,0,0x1066d,0xd60,0,0x231b,0x213e,0x7c71,0x272b⟩,Move.read,
  (Bits.readTree 7 0x603e461a80603e4000002d480000010b8861a800000061a8000000002200493e16d8c000002c57c61a800000061a80087f02cce30d401a6662cb72000002cb7209f4817c1186a0102441299300000129930590f0bfa8c35008f00874f680000074f68265400044801e84a809f00249f2fe8061a80475ec2b228000002b228097e824ee186a011d490973000000097300198b09cb461a8047f2c21f640000021f640472000228009eb14050000aae5688f186a01254e06e2b0000006e2b000000b02461a804c3e816e540000016e540000000228007a114050000927d733f186a0138e6048bd00000048bd000000db8c61a80511700d0b0000000d0b0000000022800493d75da186a014b8101dd60000001dd6000000d86c61a8053d5403a980000003a9800000388a186a01555c00a140000000519000000008a00030d5014000061a501f6000c355036200186a506ef0030d45090e0061a8509c200c3505)⟩
def wave24RLRLPage2 : Entry := .page
  ⟨⟨1,0,0x10734,0x10e6,9,0x1797,0x2a62,0x898f,0x21b3⟩,Move.read,
  (Bits.readTree 9 0x18654186a018654000000efc0000008cac30d400000030d40000000010e0249f0bcec000002d01861a800000061a80060b035943a98039dec59b080000059b0814630221430d401fba4269be00000269be09d4c108b186a011dbc0eceb000000eceb0417400089003d095013e00493e5b4c8c35008ea7856da00000056da00c918696461a8047abc26ae00000026ae003e8039a230d4023cb0110a800000110a80076200112004f58a027c005572bcc2186a01279a074e800000074e8000000fbf0c350099208303f800000303f8000000044800f422809f00124fac93a30d402749c0975000000097500000016370c3500a1b601ab78000001ab78000000045000927add2030d402a28003c0c0000003c0c00000172f8c3500ab650095700000008998000005bfc30d402b1e60136400000011e60000016f20c3500acff0026d00000002400000004679186a015cd8000020000000000000000008b0000c350141000186501f700030d502ad00061a50363000c35504cf00186a508580030d450a760061a850b2900c3505)⟩
def wave24RLRLPage3 : Entry := .page
  ⟨⟨1,0,0x1237f,0,0x542,0x3a4f,0x20c1,0x5550,0x3478⟩,Move.read,
  (Bits.readTree 5 0x441861a800000061a80000002c40000002b4d0c350000000c350000000004380927c2d80000051cd8bb47000000bb470000004b8c000004103c440cc00000440cc15f883bd800000252dc0fa3c000000fa3c000001420000000a21c81d4d0000001d4d000000445b0000015165022bd0000001290000000008b000c355014100186a501f60030d4502ab0061a85035700c3505)⟩
def wave24RLRLList : ℕ → Entry :=
  Bits.lookupD (wave24RLRLPage3)
    [wave24RLRLPage0,
     wave24RLRLPage1,
     wave24RLRLPage2]
def wave24RLRLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000100298d30032000de210064008c234)
theorem wave24RLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x781e,0xa028)] :=
  cover _ wave24RLRLList wave24RLRLTree _ (by decide +kernel)
def wave24RLRRPage0 : Entry := .page
  ⟨⟨1,0,0xfe89,887,6,0x4d54,0x649,0x67af,0x3e07⟩,Move.read,
  (Bits.readTree 6 0xbafe8c3500bafe80000067f8000000eb9061a800000061a8000000002240493e17a64000000fb2c30d400000030d400000012558000005e128c350000000c3500298a0004500493e2e11e30d401c74e30d400000030d40157681a558c35008a5f8c350000000c3500804a04277186a0112a511c720000011c72096070907630d4022f4218fce0000018fce08c7200116006ddca0284007a12a03f000927cb3f7861a8046f142a3cc000002a3cc0d68c2d320c35008ef203ef60000003ef6007728004580155cade59186a01301905b5b0000005b5b009c50008b00249f5baec30d402888e062540000006254000001e1a8c2a80a7ff00c008000000c008000005f99186a01536700f6d000000080d000000008b00061a50141000c35501f800186a5041d0030d4506f70061a85086200c3505)⟩
def wave24RLRRList : ℕ → Entry := fun _ => wave24RLRRPage0
def wave24RLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x781e,0xa028)] :=
  cover _ wave24RLRRList wave24RLRRTree _ (by decide +kernel)
theorem wave24RLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x781e,0xa028)] := by
  refine Covers.join 2 0x2cd3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x781e,0xa028)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x2cd3),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x781e,0xa028)] 2 0x2cd3 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2cd3,0x335e),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLRR
theorem wave24RL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RLR
def wave24RRLLLLPage0 : Entry := .void
def wave24RRLLLLList : ℕ → Entry := fun _ => wave24RRLLLLPage0
def wave24RRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] :=
  cover _ wave24RRLLLLList wave24RRLLLLTree _ (by decide +kernel)
def wave24RRLLLRLLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xd794,0,0x3718,0x2e9e,17,0x3f9d,0x6166⟩,Move.read,
  (Bits.readTree 5 0xacc2c4d6000002c4d600000132d000000456f186a000000186a000000000890124f85df18000005e850c350000000c350027eb8738c0000022fc62edca000002edca15c36142ec0000046f3c3ee8c000003ee8c1b1f8306680000091da84f168000004f16815dd80045801e84a80a100249f2ec270000014606058da00000058da00000097fe0000015e66036aa00000019bb000000008c00186a501430030d4503670061a85041c00c3505)⟩
def wave24RRLLLRLLLLList : ℕ → Entry := fun _ => wave24RRLLLRLLLLPage0
def wave24RRLLLRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] :=
  cover _ wave24RRLLLRLLLLList wave24RRLLLRLLLLTree _ (by decide +kernel)
def wave24RRLLLRLLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xe08f,0,0x2cb4,0xb21,471,0x5a02,0x431d⟩,Move.read,
  (Bits.readTree 7 0x244054ec80000054ec8000003b900000020748ba54000000ba54000000004380927c2fee800000467c8bd95800000bd9580dfa865940000032a4861a800000061a80194a0002240249f16e680000011048186a000000186a00ac07087ea0000023e962e10a000002e10a173421279c00000484e84396400000439641f1280022c010c8d69060000009217875818000007581834298564d00000127080c73f000000c73f0519e0008b0039fb5b678000002535015e860000015e860877418248000004b22c230700000023070095800022c00cf854050800dbb940ac000f425410780124f973938000009bef032860000003286000000791a0000013b98043660000004366000000008b00249f5f14a00000286ae0488a000000488a000001e68c00000520e8043a400000043a4000003d1d800000a52e0041e80000004140000007b940000014d9b007200000000327000000008b00030d5014200061a501f9000c35502b000186a5041e0030d45091e0061a850a8700c3505)⟩
def wave24RRLLLRLLLRLPage1 : Entry := .page
  ⟨⟨0,0x4a38,0xd102,0,0x1abe,0xa72,14,0x60ee,0x4920⟩,Move.read,
  (Bits.readTree 7 0x9d890087d89d8900000078a000000368b15aa30000015aa300000000870124f85ea600000099bd186a000000186a007f280a398000003f30461a800000061a8037e983d3c0000011e0015bb90000015bb90bfa6086aa00000242ba22ac40000022ac411b0800116008646b2b580000048d683da3c000003da3c1f688273e80000092b10693080000069308337280045801cfdad29f00000127d80b264000000b264051ec0aeac00000252dc12d480000012d4807d12001160067c2a0284006ddca0560007a12a083a00927cb7378000004a84c213b000000213b00cdd4318300000096818341b800000341b80956000458016e32ea2c0000013354054fe00000054fe000000008b002ab95e498000002702c0800c000000800c000000011600493ebc73c000004fe0808a2c0000008a2c000003970800000a1a8007fa00000007fa00000074ff00000149eb00f4d00000006bd000000008b00061a50142000c35501f900186a504d50030d4509d40061a850a8800c3505)⟩
def wave24RRLLLRLLLRLList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLLRLLLRLPage1)
    [wave24RRLLLRLLLRLPage0]
def wave24RRLLLRLLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x20000103e9f42)
theorem wave24RRLLLRLLLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x5014,0x5a16)] :=
  cover _ wave24RRLLLRLLLRLList wave24RRLLLRLLLRLTree _ (by decide +kernel)
def wave24RRLLLRLLLRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xd3df,2,0x25f5,0x13a5,28,0x58c2,0x4c63⟩,Move.read,
  (Bits.readTree 7 0xff4529f800000529f8000002b14000000f5ac5b150000005b15000000002200493e16718000001612430d400000030d400c0ae18e80c35008d1d0c350000000c35005cf3047eb186a011ed2143dd00000143dd0936609e4030d4023c7e238ba00000238ba0fbfa14a6861a8047cb03d058000003d058198740022c01005940508010c8d6b3c0c350091418686480000068648283505ad9186a0125480b201000000b20103c3e0008b0039fb5bf9630d40251081306c000001306c054f218d5061a8048a3823bb00000023bb0065ec0022c00cf854050800dbb940ac000f425413540124f975c08c35009ba20322f800000322f8000007c61186a0144a1044460000004446000000008b00249f5f7de30d40299fa0498c000000498c000001f3e061a80547100446c000000446c000003eca8c3500a9e88041680000004168000007f00186a01573e0071c000000033b000000008b00030d5014200061a501f9000c35502b000186a5041e0030d4509d50061a850a8a00c3505)⟩
def wave24RRLLLRLLLRRLPage1 : Entry := .page
  ⟨⟨0,0x38a4,0xd7ff,0,0x101c,0x1ed1,0,0x5683,0x4868⟩,Move.read,
  (Bits.readTree 8 0x53e2c2eb2453e2c000003c50000000a8985b12c000005b12c00000002200493e1702a000000e8b82ea78000002ea78031361040000000606e8c350000000c350032d68004500493e2e58200000221f430d400000030d401651812264000004569451cd80000051cd825bf827f10000008ae90904580000090458413d8532300000118d50f897000000f89706b6f0008b004016501420043235aed600000233b41cacc000001cacc0bf20165740000046de834dd40000034dd4150e00022c00ee096dbb0000008e720616a000000616a024b085d8e0000011f6c0b28c000000b28c03e5b0008b003874501420039fb5bf1e000002429612d200000012d20054b61936400000490381d760000001d76001fd00022c00cf854050800dbb94107800f4254190c0124f974e500000098100314d000000314d00000075ab0000013ec9043c900000043c9000000008b00249f5ea500000028f720496c000000496c000001d8e40000053098044040000004404000003b8e800000a724004cb800000045b80000078510000015160007a90000000375000000008b00030d5014200061a501f9000c35502b000186a5041e0030d450b430061a850cae00c3505)⟩
def wave24RRLLLRLLLRRLList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLLRLLLRRLPage1)
    [wave24RRLLLRLLLRRLPage0]
def wave24RRLLLRLLLRRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010055154)
theorem wave24RRLLLRLLLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5014,0x5a16)] :=
  cover _ wave24RRLLLRLLLRRLList wave24RRLLLRLLLRRLTree _ (by decide +kernel)
def wave24RRLLLRLLLRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xc800,3,0x105c,0x1219,472,0x5255,0x5206⟩,Move.read,
  (Bits.readTree 8 0x26644050f0266440000015ce00000065822a460000002a46000000001100249f0b22200000099a1186a000000186a0072a90b33061a804009061a800000061a803addc20fb0c35008ba90a114000000a11404f5a047d5186a011da2106230000010623080ca0008b00432359f3030d4023f941cd46000001cd460def814f8461a8047e9c342cc00000342cc181882b0f0c3500908706363000000636302dcc00045801c3a280a1001cfdad827186a01227c0b3b8000000b3b804e140b50230d3224682149e800000149e80874200116006aceb740461a6c490e025e600000025e600e8942fd18c34e892c98453f000000453f018430004580192d280a10019f0a8158001b772826a801e84a832180249f2e253186a0126860778400000077840212d0d14830d40254740bc5c000000bc5c0064400116005b8cbbf2c61a804c24c14fbc0000014fbc000000022c00aae57b3f8c35009e6c81fe90000001fe9000000004580124faf7b6186a01403d02bd60000002bd6000000eef230d402883203c9e0000003c9e000000011600249ebdc8c61a80522c403f7c0000003f7c000003be88c3500a52f003c480000003c48000007948186a014d8f007730000000350000000008b00030d5014200061a501f9000c355036700186a506430030d450d680061a850e1d00c3505)⟩
def wave24RRLLLRLLLRRRList : ℕ → Entry := fun _ => wave24RRLLLRLLLRRRPage0
def wave24RRLLLRLLLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLLLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x5014,0x5a16)] :=
  cover _ wave24RRLLLRLLLRRRList wave24RRLLLRLLLRRRTree _ (by decide +kernel)
theorem wave24RRLLLRLLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x5014,0x5a16)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x5014,0x5a16)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x5014,0x5a16)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLLRRR
theorem wave24RRLLLRLLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] := by
  refine Covers.join 2 0x3500 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] 2 0x3500 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] 2 0x3500 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLLRR
theorem wave24RRLLLRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLLR
def wave24RRLLLRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xd80e,0,0x3349,0x2a2c,22,0x40d5,0x5d90⟩,Move.read,
  (Bits.readTree 5 0xac82bf20000002bf200000011bc0000003fb1186a000000186a000000000890124f85d380000005cec0c350000000c35002a6a07014000002316c30d400000030d401736e138000000047b8440d9c0000040d9c1e2502ed9800000936804f590000004f59018ef80045801e84a80a100249f2f3200000013cfc057b500000057b5000000910e00000147e502478000000247800000093d0000001578e0185e0000000b4d000000008c000c355014400186a501fb0030d45041f0061a8504d400c3505)⟩
def wave24RRLLLRLLRLList : ℕ → Entry := fun _ => wave24RRLLLRLLRLPage0
def wave24RRLLLRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRLLRLList wave24RRLLLRLLRLTree _ (by decide +kernel)
def wave24RRLLLRLLRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xdcc9,0,0x2b69,0xb18,0,0x5c6d,0x4443⟩,Move.read,
  (Bits.readTree 10 0x2440541c400000541c4000003ab80000020878b8b8800000b8b8800000004380927c2fc580000047718bb2b800000bb2b80cec062b80000032ed061a800000061a801918c002240249f16d0f000001135c186a000000186a00aad7083ae0000023f682c848000002c848157ac122540000047b044e2fc000004e2fc2495825ec80000090c688751800000875183da30004580200b280a1002191acff900000122e20fcd5000000fcd5071770a3d60000024a241d124000001d1240ca5800116007704b50d000000493d437ed40000037ed417eac2aa5000000932206b3e0000006b3e02cf580045801c9bad69c00000126460d68b000000d68b05c2a0afe60000024ea81a952000001a9520b78216380000004a794366ec00000366ec187780022c00dd3d4050800dec5407e400e1d140d9c00e7ed6cbf00000094e906b818000006b81830468596d00000128850bd63000000bd63049ac0008b00368c5b3da00000252d01683000000168300861a00116006c54b6ccc000004a8402b40c000002b40c0f9442e3e00000095628526a800000526a81c2a80045801a52280a1001ab3adda90000012bf109601000000960102d4c0c1120000025b2a112980000011298045ea001160064b4a02840067c2a09aa006ddca13ac007a12a17f600927cb8e60000004cefc1a400000001a4000000039320000009d4602cdb8000002cdb800000004580155caf7630000013e11042fc00000042fc000000008b00249f5edd60000028c0c048400000004840000001df740000052b70043900000004390000003c35800000a67d0041f800000041500000078d80000014e00004a70000000440000000f1e80000029cee0052a0000000476000001e830000014ff3002df000000014b00000000890000c350140000186501f700030d502ae00061a50365000c355041c00186a506410030d45131e0061a85148700c3505)⟩
def wave24RRLLLRLLRRLLLList : ℕ → Entry := fun _ => wave24RRLLLRLLRRLLLPage0
def wave24RRLLLRLLRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLLRRLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x5a16,0x5f17)] :=
  cover _ wave24RRLLLRLLRRLLLList wave24RRLLLRLLRRLLLTree _ (by decide +kernel)
def wave24RRLLLRLLRRLLRPage0 : Entry := .page
  ⟨⟨0,0x38a4,0xe661,0,0x136b,0x75a,0,0x7263,0x3146⟩,Move.read,
  (Bits.readTree 12 0x5425429a20542540000032600000015bb8b45d800000b45d800000004380927c2ef48000003a470b5bb800000b5bb80d7205ac4000002d3ec61a800000061a801ac84002240249f16a4f000000fbcf186a000000186a00b1ca0fc1000000466a45f5f8000005f5f83423c22c30000008c5f8a192000000a192052c2848b40000011af611898000001189808e4f0008b004016501420043235997000000239d820a200000020a20106ba13a9000000479a03ca44000003ca441e2900022c00ee09684a8000008fd106e9c8000006e9c8355a852f8000001208e0d5cc000000d5cc066660a86e00000243f21a1de000001a1de0c8e200116006f62a02840070e8a03f20073f6b55380000048580323180000032318177842af180000090cf8624a800000624a82d8f80045801b462d68400000122c20bff5000000bff5057fc0ae3000000245221776600000177660a9e200116006b90a0284006c54b5ef40000048e482df98000002df9814a0c2c2a00000091a6059c600000059c6027a300045801a82ad8f400000123990afa4000000afa404c8c0b33200000248401565800000156580926a00116006884a0284006948a0560006aceb68f000000491b829cfc0000029cfc119642d75000000927d851a000000051a0021b2800458019bfadb88000001261c09b810000009b8103d980008b00331d5b9d00000024cf412856000001285606fd6179440000049b482350000000235000c9d80022c00c65d4050800c96940d9c00cf854247c00dbb9432c800f42543b580124f96fdf00000094238401e800000401e81379862e700000129de072290000007229019520008b002f4d5cbb400000255540b96e000000b96e0000000116005b8cb9510000004b44c152500000015250000000022c00aae572a800000098198238b800000238b8000006559000001330f039740000003974000000008b001e845014200249f5caae0000026b7c05754000000575400000197f8000004dc7008a0c0000008a0c0000032ec8000009c4800e128000000e1280000000458007a1280a1000927ae5ae0000013a09015900000001590000000cb0800000277b001d640000001d64000000011600124eb9718000004f29402b280000002b280000032d88000009ec6803a380000003a38000000045800249ae5d20000013dee005650000000565000000cb8e0000027cc00073c000000073c0000000116000492b97b8000004fc3800b2400000008e80000032ef8000009f93800c1800000009400000065ae0000013f28000b5000000008e000000cbc80000027e5c000cc00000000980000013f2f00002000000000000000000650000185011c000030501d30000615028a0000c350341000186504af00030d5061d00061a5078b000c35509b000186a50dfa0030d451db20061a851f1b00c3505)⟩
def wave24RRLLLRLLRRLLRList : ℕ → Entry := fun _ => wave24RRLLLRLLRRLLRPage0
def wave24RRLLLRLLRRLLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLLRRLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x5f17,0x6419)] :=
  cover _ wave24RRLLLRLLRRLLRList wave24RRLLLRLLRRLLRTree _ (by decide +kernel)
theorem wave24RRLLLRLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x5a16,0x6419)] := by
  refine Covers.join 3 0x5f17 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x5a16,0x5f17)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x5f17,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRLLR
def wave24RRLLLRLLRRLRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xdbf6,0,0x203d,0xb21,46,0x5f8a,0x43bd⟩,Move.read,
  (Bits.readTree 7 0xb514228000001422800000082f0000003b2c162c700000162c700000000880124f858618000004de38c350000000c3500433085e5c000001f44a30d400000030d401bcf21190000000466145ff54000005ff543d32426c38000009035893b900000093b90547380045802191ad5f60000011f95103980000010398094740b4aa00000241441c28e000001c28e0fee2001160073f6b7cbc0000048c202fbbc000002fbbc1a0bc3256800000930304f5d0000004f5d0280c800458019f0a80a1001b7728158001e84a820f00249f2eb06000001285c0875c000000875c03ede0e4a400000257700db3c000000db3c0475600116005b8cbe37c000004b7c8143880000014388000000022c00aae57bc9800000994b81ef98000001ef9800000004580124faf9020000013514029840000002984000000f16a0000026fc80399e000000399e000000011600249ebe148000004f03c03c980000003c98000003c928000009ece003fd00000003be0000007a710000014040007ba000000034a000000008b00030d5014200061a501f9000c355036700186a506430030d450b430061a850bf800c3505)⟩
def wave24RRLLLRLLRRLRPage1 : Entry := .page
  ⟨⟨0,0x38a4,0xd107,0,0,0x737,0,0x6e41,0x3a1e⟩,Move.read,
  (Bits.readTree 9 0x4cf3825fa84cf38000003400000000f858a51f800000a51f800000004380927c2e7200000034cb0a5f2000000a5f2008b1050b4000002d08053f040000053f0413880002240249f163a8000000f40e186a000000186a00b4da0ce0c0000046c2c4605400000460542437c20198000008e8087be20000007be20406a043480000011eff0d2bd000000d2bd0694b0008b0039fb58e940000023f9c1866000000186600bf4c124e400000483a02d1d8000002d1d8158140022c00d59d65bb80000090b20563e800000563e8284f04c8a00000121ce0a561000000a56104ba20008b00331d59b4600000244c013cb60000013cb608d5813b100000048ba425d440000025d441062c0022c00c65d4050800c96940ac000cf854107800dbb94163000f425419080124f967fa80000091c6848a900000048a901eb585134000001237908b150000008b150389a0008b0030105a4b600000246a41014c000001014c0615a00116005e9ab5480000004923c1e008000001e0080a9e02bfd800000930303525000000352500dfb0004580161fa80a10016e32dae50000012bb8052660000005266000000008b002ab95bc760000025fa808a560000008a560000017904000004cb300dfe0000000dfe0000000022c007a114050800927d6f118000009ae80157e800000157e8000005e9c00000137a90228c000000228c000000bd1e0000027244037e800000037e80000000116001e84a028400249eb7a2c000004ea7c054880000005488000002f3e8000009e188072180000007218000000045800493aded80000013cbf00a610000000a61000000bd9e0000027b0000df00000000df00000000116000926b7b84000004fb34013c00000001084000002f850000009f7b0016a800000011b0000005f6e0000013f870020600000000e2000000008b0000c350142000186501f900030d5036700061a504d5000c35506fa00186a50cb20030d4513d60061a85153f00c3505)⟩
def wave24RRLLLRLLRRLRList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLLRLLRRLRPage1)
    [wave24RRLLLRLLRRLRPage0]
def wave24RRLLLRLLRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001005f174)
theorem wave24RRLLLRLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRLLRRLRList wave24RRLLLRLLRRLRTree _ (by decide +kernel)
theorem wave24RRLLLRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x5a16,0x6419)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x5a16,0x6419)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x5a16,0x6419)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRLR
def wave24RRLLLRLLRRRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xdb36,2,0x2a8e,0x1d10,11,0x49b6,0x5393⟩,Move.read,
  (Bits.readTree 6 0x1d8155230000015523000000de70000003d5617bb20000017bb200000000880124f85bb10c350044f28c325800000c325813d80422230d4019a1a30d400000030d400dbb4001140124f8baef0c35008b278c350000000c35005b3404cd4186a011bfa14e7b0000014e7b0a3c20a68630d4023fd81f480000001f4800e83800116008646b6c5461a80495fc2d2f8000002d2f811d3c329d0c3500954703eae0000003eae0071e00045801b77280a1001e84a815800249f2f0d1186a013e490551000000055100000008813186a0140cd022b900000022b90000008b34186a014f0c01ddb0000000d25000000008c000c355014400186a501fb0030d45058d0061a8506f800c3505)⟩
def wave24RRLLLRLLRRRLLPage1 : Entry := .page
  ⟨⟨0,0x4a38,0xdd15,0,0x234c,0xeef,46,0x5b77,0x450c⟩,Move.read,
  (Bits.readTree 10 0x536f400424536f400000258c000000ec8c5be68000005be6800000002200493e1655a0000010dfa2edd0000002edd004f481cf5000000c431186a000000186a00743d0008900927c5cf80000004320461a800000061a802ec00258e0000008ecb0aba6000000aba6059a2052a70000011d0f12d790000012d7909ca20ade60000023a4c236dc00000236dc125e8163c40000047ac84192c000004192c2199c0022c00fa3d40508010059407e4010c8d6d8600000090000794e000000794e03d3005d9400000120e50eb04000000eb04076280bd7400000243081c276000001c2760df9a0011600757ca0284007704b7f8800000488a435cb00000035cb01a41430a0800000916486985000000698503336861e2000001230c0ce9e000000ce9e063740008b0038d5501420039375c50c00000246b61955200000195520c1cc18ce4000004906031fb40000031fb417e140022c00e04971fd0000009241863b080000063b083018064c300000125600c70b000000c70b0611f0008b00374f501420037b1502b0003874504d50039fb5cb020000024bfa18a220000018a220c0ea199040000049a7430bd80000030bd817ea40022c00da31734e00000093410599a000000599a0292380045801b152e7e700000127020a611000000a611047140d2ba0000024ff613b1c0000013b1c080cc00116006948a0284006acebab08000004a310242a800000242a80d99c3701800000953b040cb00000040cb0142d8004580192d280a10019f0a826a801b77285fd801e84a876b80249f2f1a6000001338c05d680000005d68000000f9e20000026c8a07d5c0000007d5c000000011600493ebf93c000004e5cc0aa04000000aa04000003efb0000009ea600ecf0000000ecf0000000045800927afdaf00000141fb00f6c0000000f6c000000fcf000000287c2010bc0000000f7e000001fc1800000512cc0145400000010b800000356000000147250058e0000000268000000008a0001865014100030d501f800061a502af000c355041d00186a5058b0030d4515440061a8516ae00c3505)⟩
def wave24RRLLLRLLRRRLLList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLLRLLRRRLLPage1)
    [wave24RRLLLRLLRRRLLPage0]
def wave24RRLLLRLLRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
theorem wave24RRLLLRLLRRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5a16,0x5f17)] :=
  cover _ wave24RRLLLRLLRRRLLList wave24RRLLLRLLRRRLLTree _ (by decide +kernel)
def wave24RRLLLRLLRRRLRPage0 : Entry := .page
  ⟨⟨0,0x55f0,0xe419,0,0x397f,0xe90,0,0x59cd,0x46ee⟩,Move.read,
  (Bits.readTree 11 0x3970571bc00000571bc000002820000001323c5f400000005f40000000002200493e1693c000001201a30d400000030d4009c4010ff80000069638c350000000c35003d8f0004500493e2f86c00000205d630d400000030d4015ca01240c0000046d0861a800000061a80347380022c0155cd6bee8000008d220ac5a000000ac5a05db9861300000011f381339a000001339a0a5b00cc70000002418e23d120000023d12133ce1a3e00000048658459a000000459a025704351a800000915a084f500000084f5046f800045801ee6280a1001f47a80fc80200b28158002191aeb99000001235b10371000001037108aea0d9e8000002471c1f6e0000001f6e010a961b6900000048f9c3dab0000003dab02098c0022c00ef8d4050800f115772a800000926e0789f800000789f83f7986f0500000124a70ec99000000ec9907c010008b003b205df7a0000024a3a1cf66000001cf660f1c41c220000004955c3974000000397401df3c386c80000092af8713d000000713d03ab100045801d15a80a1001d2e280fc801d5f281b3801dc12f13c00000125990e0fd000000e0fd074a50e3380000024b841bd36000001bd360e62600116007394bc81000000498c83729400000372941c7bc3930000000932186d2d0000006d2d0383500045801cb4280a1001cccaf2c500000126bc0d78b000000d78b06e7a0e6380000024dc21a7d0000001a7d00d76a0011600720cbce140000049b1834e980000034e981b01039f680000093920689800000068980352900045801c52280a1001c6aa8158001c9baf44400000126f00cf1c000000cf1c068e50e96a0000024f3e199c400000199c40cefc00116007086bd4500000049e3c32a7c0000032a7c197983ac480000094180647580000064758327780045801bf0a80a1001c092f5e500000128220c658000000c658063030eca2000002505818ac40000018ac40c54e00116006f00bdaa4000004a2602ffbc000002ffbc17a3c0022c00dd3d407e400dec54135400e1d142a3400e7ed7bbe800000948b05dd18000005dd182dc50785300000129580b75c000000b75c0586f0008b00368c5f226000002536615f1e0000015f1e0a5ae00116006c54beb98000004acf029d700000029d70133403e5700000095ea04fc08000004fc08236500045801a52280a1001ab3afe7b0000012cf00941a000000941a03eac082670000012e8d08384000000838402eeb0008c00325a501430033e1504d60036ee51547003d09518da00493e586f5000001340205aec0000005aec0000008c70000001380f03d540000003d54000000008c00249f58dd70000013ab80294500000029450000008d8a0000013e5d01cab0000001cab000000008c00124f58e1c00000140650149600000014960000008e17000001424e00ddc0000000ddc000000008c00092758e60000001434100a2a0000000a2a0000008e5c0000014434006d100000006d1000000008c00049358e8a0000014588004f9000000040f0000008e9400000145cd0028200000002080000008f47000001465c001b300000000b6000000008c0000c350144000186501fc00030d5036c00061a504dc000c355064c00186a507bc0030d45222f0061a85239a00c3505)⟩
def wave24RRLLLRLLRRRLRList : ℕ → Entry := fun _ => wave24RRLLLRLLRRRLRPage0
def wave24RRLLLRLLRRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLLRRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5f17,0x6419)] :=
  cover _ wave24RRLLLRLLRRRLRList wave24RRLLLRLLRRRLRTree _ (by decide +kernel)
theorem wave24RRLLLRLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 3 0x5f17 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5a16,0x5f17)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5f17,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRRLR
def wave24RRLLLRLLRRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xd249,0,0x1688,0x11d6,0,0x6095,0x4a83⟩,Move.read,
  (Bits.readTree 9 0x139de0147a139de000000b3e000000351315c1c0000015c1c00000000880124f85a4f00000041738b224800000b224813f9077c0000002cb8861a800000061a802744c002240249f173f4000000fe6e186a000000186a00ea0c0980400000235d82b004000002b004185c814ed800000474d04b4c8000004b4c829efc2bdf0000008f2d88832000000883204c670004580200b280a1002191adc780000011e090ff96000000ff9608f1d0bd4000000240361d984000001d984107a200116007704b83980000048548367cc00000367cc1de8431c6800000907f8685e800000685e838c7864e700000122140c956000000c95606cea0008b0037b150142003874501f90039fb5cc920000024496186d600000186d60d2d619eb400000487a42efe8000002efe81907c0022c00d8a9748f80000090de05ac30000005ac302fe006a9f00000121a10af96000000af9605bd40008b0034a4501420035675d83e00000243981512400000151240ad681b69c0000048904283700000028370142840022c00cc75779e00000091b704cfd8000004cfd825b2870e400000123cb093270000009327045ed0008b0031975014200325a502b00033e15058c0036ee5091f003d0950b4400493e5e4c00000024b3410aa20000010aa2074a41d8440000049aec1f08c000001f08c0cd7c0022c00bd357cdb00000094f1830e300000030e3009d9000458016e32fc35000001309404f200000004f20000000008b002ab95f88800000269fe084ee00000084ee000001f144000004dc7c0d668000000d668000000022c007a114050800927d7e218000009cac0147300000014730000007bec0000013ca801c7f0000001c7f000000008b00124f5f9180000027cb2028b800000028b8000001f2080000050030036e400000036e4000000022c00249d7e3e000000a11c003e800000003aa8000007cf200000142c40046f00000003d3000000fa08000002860c00504000000040e000001e76000001444b002bf000000013100000000890000c350140000186501f700030d502ae00061a5041c000c355058a00186a509d40030d4515fa0061a85176400c3505)⟩
def wave24RRLLLRLLRRRRList : ℕ → Entry := fun _ => wave24RRLLLRLLRRRRPage0
def wave24RRLLLRLLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRLLRRRRList wave24RRLLLRLLRRRRTree _ (by decide +kernel)
theorem wave24RRLLLRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x5a16,0x6419)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x5a16,0x6419)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRRR
theorem wave24RRLLLRLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 2 0x3500 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] 2 0x3500 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] 2 0x3500 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRRR
theorem wave24RRLLLRLLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLRR
theorem wave24RRLLLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLLR
def wave24RRLLLRLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xbfaf,0,0x120b,0x1c72,210,0x703d,0x5e8e⟩,Move.read,
  (Bits.readTree 5 0x983601eda098360000007c880000015e80a8b0800000a8b0800000004400927c2daa0000002329c5ea88000005ea882904030b200000105e41114d000001114d06d660834800000245e2158ce00000158ce0a4500011600927cb928c000004aba4142380000014238000003d970000009f4c8113800000011380000007e990000014d3001c460000000cf3000000008b000c355014200186a501f90030d4503660061a85041b00c3505)⟩
def wave24RRLLLRLRLPage1 : Entry := .page
  ⟨⟨0,0x4a38,0xbe68,56,0x501,0xa6c,233,0x5bd5,0x5375⟩,Move.read,
  (Bits.readTree 7 0x122230420f12223000000fd200000053ee2796e000002796e000000010e0249f0b95e000000f96630d400000030d4015030113f8c35007c3809ff78000009ff784613062da30d402351624a1c0000024a1c15d4a1eba0c350090d308adb8000008adb868e284456186a01284e0caad000000caa306f460904830d402447414a320000014a3209ff8001160067c2a0284006ddca03f0007a12a055c00927cb317061a8048e8822ef80000022ef80f5b028990c350092a503ad20000003ad201654800458016e32d69b186a0127b6059440000005944011850008b002ab95c93e30d4025daa07a900000007a90000000011600493eba71461a804f1000856c000000856c0000035780c35009fcb007a500000007a50000006d85186a01464500efd00000006a8000000008b00061a50142000c35501f900186a504d50030d4508650061a85091900c3505)⟩
def wave24RRLLLRLRLPage2 : Entry := .page
  ⟨⟨0,0x4a38,0xc0e0,0,0x6dc,0x188a,10,0x5437,0x5a8a⟩,Move.read,
  (Bits.readTree 7 0x24b1a07e1224b1a000001d100000005ab628a8e0000028a8e00000001100249f0b5b200000082b0186a000000186a00b2f30c684000003e5a052eb80000052eb82ef5422b80000008c3c88c870000008c8705598855290000011d200e83d000000e83d08bb20bd4400000238e8170e000000170e00cf3c18f2400000476e8274d000000274d0150380022c00cf854050800dbb9407e400f42540ac00124f9747a000000907403acc0000003acc01b4f0781400000121ec0590c000000590c01e0c0008b002ab95f2f20000025bd8077c200000077c2000000011600493ebe354000004f6ac082880000008288000003d0d000000a0708076d000000076d0000007d07000001472600fd000000006f2000000008b00061a50142000c35501f900186a5041e0030d4507b00061a85086500c3505)⟩
def wave24RRLLLRLRLList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLLRLRLPage2)
    [wave24RRLLLRLRLPage0,
     wave24RRLLLRLRLPage1]
def wave24RRLLLRLRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a006a0060001000f141)
theorem wave24RRLLLRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5014,0x5a16)] :=
  cover _ wave24RRLLLRLRLList wave24RRLLLRLRLTree _ (by decide +kernel)
def wave24RRLLLRLRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xc86d,0,0x1893,0x28f4,50,0x500d,0x66bf⟩,Move.read,
  (Bits.readTree 5 0x2776a073722776a00000141300000032741622d000001622d00000000890124f85e0b80000046f10c350000000c35005ced07022000002077223eb80000023eb81046212e0c00000473a047a940000047a942dd4c2cdb00000093350552e000000552e0315580045801e84a80a100249f2ef750000013098051bb00000051bb0000008a1c0000013aad0217000000021700000008d8800000147d601cd70000000cf9000000008c000c355014400186a501fb0030d45041f0061a8504d400c3505)⟩
def wave24RRLLLRLRRLList : ℕ → Entry := fun _ => wave24RRLLLRLRRLPage0
def wave24RRLLLRLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRLRRLList wave24RRLLLRLRRLTree _ (by decide +kernel)
def wave24RRLLLRLRRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xbdf3,90,964,0x850,362,0x6128,0x5122⟩,Move.read,
  (Bits.readTree 8 0x483700fd40483700000039200000014c709d530000009d53000000004380927c2dec8000003e5d0c350000000c350051fb0432430d401ed30270920000027092115ac18578c35008d29892b880000092b8857270792630d2824ce41fa2e000001fa2e1368410e0461a804868c312e800000312e81a8d823e00c350090e385b0d0000005b0d03037849b5186a0122f70a7b4000000a7b4056690008b00325a501420033e1501f90036ee502af003d095036500493e597de30d402475013960000001396009e36138c461a8048eb02381c000002381c10cd40022c00bd3568420c350092fe04092800000409281cec85335186a0125f6075d700000075d70306e0008b002c3f50142002dc65abfc30d4024d940d426000000d4260529c1714861a804a48014f280000014f28047300022c009eb14050800aae571b90c350098c881dd90000001dd9000000004580124fae993186a013914029730000002973000000d30a30d40279120386c000000386c000000011600249eba4d061a805024c03af80000003af80000034ff0c3500a102803e600000003aa0000006bca186a0144ee007a2000000034e000000008b00030d5014200061a501f9000c355036700186a508680030d450caf0061a850d6300c3505)⟩
def wave24RRLLLRLRRRLList : ℕ → Entry := fun _ => wave24RRLLLRLRRRLPage0
def wave24RRLLLRLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x335e,0x3500),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRLRRRLList wave24RRLLLRLRRRLTree _ (by decide +kernel)
def wave24RRLLLRLRRRRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xb44e,104,59,0xa00,12,0x5926,0x53df⟩,Move.read,
  (Bits.readTree 11 0x2289406a0622894000001068000000515825c600000025c6000000001100249f0b9d0000000f778304f400000304f41551411660c35007f9189b700000009b7004f39065ec30d40230742192c000002192c124401003861a344738c419200000041920280b8215d8c35008e52064e180000064e182ebe80045801cfdac745186a011f1b0cd74000000cd740660f0919230d4023c3e16ad00000016ad00a1881268c61a8047b6c2b3f4000002b3f412a780022c00d2914050800d59d65500c35008f838530d000000530d022ca04bcb186a011f2b0a2de000000a2de0435e0988a30d4023f9613ed20000013ed2081f600116006576a028400663ab330061a8047f7026ba40000026ba40f4dc269f0c35008fc604ad00000004ad001c37800458018fc2cdc6186a0120240930b000000930b0366609c5e30d4024078129e800000129e8071f0001160062ccb3a0061a80480d42504400000250440e1f027660c35008ff984930000000493001b8800045801882280a100189aa81580018cba820f00192d283218019f0a8434001b77284eb001e84a854600249f2cf0b186a01209c0912800000091280367709ebc30d40241b212188000001218806d1a00116006146b3e6c61a8048394237d800000237d80cffc27f80c350090418465080000046508196f00045801820a80a10018392d02f186a01210408aaf0000008aaf031600a0e430d40242e21121600000112160605800116005fbeb433861a804839821f7c0000021f7c0bc8c288a8c350090a684330000000433001708000458017bea80a10017d7281580018082d15d186a01217a084a000000084a002c9f0a36430d4024382108a400000108a4059b800116005e38b47c861a80487c82065c000002065c0a924292f0c35009071840570000004057014ac8004580175d280a1001775ad287186a01221307da50000007da5027290a64430d402453e0f50c000000f50c0494600116005c4ea0284005d12a083c005e9ab4f2461a8048be41e210000001e21008d602a370c3500919083aa48000003aa48103e800458016b22d50f186a01228606fc10000006fc101b530008b002d025ac5e30d40249100ce06000000ce06028520011600587ea0560005b8cb636861a80498d41536c000001536c0002c2e6e8c35009b63025a880000025a880013800458013d6280a100155cae6c4186a01328b044320000004432000000cf1a30d4027c3006f320000006f320000000116003d08a028400493eb9d8c61a8051a900abac000000abac00000339f8c3500a51880eb60000000eb60000000045800927ae7eb186a014b73014f100000014f1000000cfb630d40299a001c4a0000001c4a000000011600124eb9e9461a8053a9401d0c0000001d0c0000034048c3500a78e001e600000001d300000068cb186a0150ac003d500000001c0000000008b0001865014200030d501f900061a50367000c35504d500186a5148f0030d451ffd0061a8520b100c3505)⟩
def wave24RRLLLRLRRRRLList : ℕ → Entry := fun _ => wave24RRLLLRLRRRRLPage0
def wave24RRLLLRLRRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3500,0x36a3),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRLRRRRLList wave24RRLLLRLRRRRLTree _ (by decide +kernel)
def wave24RRLLLRLRRRRRPage0 : Entry := .page
  ⟨⟨0,0x55f0,0xb125,19,4,0xb66,1,0x5a6a,0x5e11⟩,Move.read,
  (Bits.readTree 6 0x43b780f95443b78000002c8e1267c000001267c00000000620124f85fe3000000833d163000000016300084d20a32461a803be8849fb80000049fb82aa143a48186a0110af1305a000001305a0f8030916830d40238161caa8000001caa8134d81411c61a8048d282b0b4000002b0b41a9f40022c00dbb94050800f425407e00124f96cc00c3500940203a8a8000003a8a81d80866a1186a0127d1059370000005937021280008b002ab95e35430d40263ae0703e000000703e000000011600493ebc48c61a804ecec0796000000079600000039410c35009ea3806d200000006d200000074b0186a01435e00fd100000006da000000008b00061a50142000c35501f900186a5041e0030d4506f80061a8507ac00c3505)⟩
def wave24RRLLLRLRRRRRList : ℕ → Entry := fun _ => wave24RRLLLRLRRRRRPage0
def wave24RRLLLRLRRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x3500,0x36a3),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRLRRRRRList wave24RRLLLRLRRRRRTree _ (by decide +kernel)
theorem wave24RRLLLRLRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3500,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x3500,0x36a3),(0x5a16,0x6419)] 1 0x45b3c = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLRRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x3500,0x36a3),(0x5a16,0x6419)] 1 0x45b3c = ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLRRRRR
theorem wave24RRLLLRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 2 0x3500 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] 2 0x3500 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x335e,0x3500),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] 2 0x3500 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3500,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLRRRR
theorem wave24RRLLLRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLRRR
theorem wave24RRLLLRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLRR
theorem wave24RRLLLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x5014,0x6419)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x5014,0x6419)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x5014,0x6419)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRLR
def wave24RRLLLRRLLPage0 : Entry := .page
  ⟨⟨0,0,0xc250,0x18a5,12,0x59c0,9,0x53a0,0x56e6⟩,Move.read,
  (Bits.readTree 8 0x2b39e279242b39e000001c20000000378f17d600000017d6000000000890124f85e128000005d278c350000000c350009f6866ac21012191f630d400000030d400a9b6001140124f8bf988c350081cc0c350000000c35005517858cb186a01049e1396d000001396d07e850c3f630d40206c8228bc00000228bc0d512199fc61a8040d2c3c620000003c620153040022c01005940508010c8d75f70c350081c406d160000006d1601bd006e37186a0104060c77b000000c77b02aa00008b003b825dd7630d4020f221536c000001536c02e10001160073f6bbee061a804432c23a6c0000023a6c011b837d98c35008e60041be80000041be80009000458019f0a80a1001b77281b3801e84a82c600249f2ef76186a0128e70773a000000773a000000dee630d40267ee0cfea000000cfea0000000116005572bbdcc61a804ee441602c000001602c0000037b50c3500a16c023de80000023de8000000045800f42280a100124faef49186a0146e8037500000003750000000dda430d402945a04e520000004e52000000011600249ebb9b861a805381c052e000000052e000000377b0c3500a80400560800000053200000070a2186a0154330074200000003c3000000008b00030d5014200061a501f9000c355036700186a506430030d450cb10061a850e1c00c3505)⟩
def wave24RRLLLRRLLList : ℕ → Entry := fun _ => wave24RRLLLRRLLPage0
def wave24RRLLLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5014,0x5a16)] :=
  cover _ wave24RRLLLRRLLList wave24RRLLLRRLLTree _ (by decide +kernel)
def wave24RRLLLRRLRLPage0 : Entry := .page
  ⟨⟨0,0,0xb98c,0x1464,58,0x8531,53,0x3ab6,0x75aa⟩,Move.read,
  (Bits.readTree 4 0xacc78c3500acc78000007080000000904061a800000061a8000000002240493e178f00000017fc030d400000030d4001d84125dc3eae0315706194400000619441a1900022c0249f170278c3500818109994800000999483b6387f0c186a010bcd0a270000000a270022ee0008b00493e586df186a0130b10615e000000615e00000099ba186a015b650324f0000001b96000000008c00186a501440030d4502b20061a85041e00c3505)⟩
def wave24RRLLLRRLRLList : ℕ → Entry := fun _ => wave24RRLLLRRLRLPage0
def wave24RRLLLRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRRLRLList wave24RRLLLRRLRLTree _ (by decide +kernel)
def wave24RRLLLRRLRRLLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xd2a6,711,0,0x2d22,0,0x5489,0x4b1d⟩,Move.read,
  (Bits.readTree 9 0x14ac60fa1714ac6000000ad600000012408b394800000b394800000004480927c2f0803e4641c9e05c45c000005c45c045782763186a00b84f186a000000186a0067e60008a00927c5ddb461a804419c5f1a0000005f1a02bc9c27ac0c350086cd096a980000096a9842e3056ee186a010ef71073000000107300704b0b69830d4021e421e9c0000001e9c00caa4173f461a80444b8389b400000389b4167c40022c00fa3d40508010059407e4010c8d6f398c34c08b6587005000000700502c530603d186a0112c60d11b000000d11b04ee30008b003c455c27630d4022736191e600000191e609330189a461a8044ec4300ec00000300ec10e000022c00eaf94050800ee0971b88c35008a5705c340000005c3401f1c064a1186a0115310b179000000b179039910008b0039375cb7c30d4022c0e152f000000152f00678019b5861a8045bb827f240000027f240b0180022c00dec54050800e1d140ac000e7ed73ea8c35008c0a849d700000049d7011b306a7f186a01197c08934000000893401ba70008b0035675d92630d4023aae0e06a000000e06a000ba001160067c2a03f2006ddca0f62007a12a151a00927cbc75861a804907c19a540000019a54000003a680c35009b3e82cb70000002cb7000000004580155caf4ca186a013f3404bba0000004bba000000e9aa30d402861807a840000007a840000000116003d08a028400493ebd33c61a805168c0bad4000000bad4000003a418c3500a48d0103800000010380000000045800927af518186a014aec0174f000000174f000000ea1630d402992201f780000001f78000000011600124ebd35861a8053af40213000000020ac000003ab70c3500a7b100276000000022d800000764b186a0150dc0040900000001d9000000008b0001865014200030d501f900061a50367000c35504d500186a507b10030d4513200061a85148b00c3505)⟩
def wave24RRLLLRRLRRLLList : ℕ → Entry := fun _ => wave24RRLLLRRLRRLLPage0
def wave24RRLLLRRLRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRRLRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRRLRRLLList wave24RRLLLRRLRRLLTree _ (by decide +kernel)
def wave24RRLLLRRLRRLRLPage0 : Entry := .page
  ⟨⟨0,0x1f40,0xba6e,0x10c9,0,0x37fa,0,0x5720,0x567b⟩,Move.read,
  (Bits.readTree 7 0x9f9785eee89f978000006a2c000000d6e85675c000005675c00000002240493e1676030d400c76c29ca20000029ca200f3e13fc8a2608554b0be7a800000be7a83f0c8004500493e2efda30d401eeaa30d400000030d401d3ae1331461a804293c4cf78000004cf782316429190c350086f787184800000718482c5f00045802191ada5d186a0110a60ce87000000ce8704f3c0bcdc30d40223c015a660000015a6606a5c001160073f6b8aa061a804503c23d400000023d400731c34200c35008a5483e788000003e7880756000458019f0a80a1001b7728158001e84a820f00249f2ec0d186a011b72068150000006815000000dc8830d40269a00b63a000000b63a0000000116005572ba74861a804e0101408800000140880000033e18c3500a2a701f9c8000001f9c8000000045800f42280a100124faee19186a0148ad030590000003059000000dbda30d402975a042840000004284000000011600249ebb62c61a8053e00045f400000045f400000371c0c3500a8358042780000004278000006fbb186a0154520085800000003fd000000008b00030d5014200061a501f9000c355036700186a506430030d450b430061a850cae00c3505)⟩
def wave24RRLLLRRLRRLRLList : ℕ → Entry := fun _ => wave24RRLLLRRLRRLRLPage0
def wave24RRLLLRRLRRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRRLRRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x5a16,0x5f17)] :=
  cover _ wave24RRLLLRRLRRLRLList wave24RRLLLRRLRRLRLTree _ (by decide +kernel)
def wave24RRLLLRRLRRLRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xbde1,3,0x8b0,0x2469,21,0x3b30,0x6867⟩,Move.read,
  (Bits.readTree 6 0x12ff50544512ff500000095980000015948a908000000a908000000004480927c2e68400000262fc6028000000602801d200339c186a0101df186a000000186a00f74e08d7830d40237801d37c000001d37c0d61e1564861a8047e602ca20000002ca20129042f418c3500918e044f080000044f08179400045801b77280a1001e84a80fc80249f2e808186a012e5305b790000005b790000008457186a0137cb03d130000003d13000000008c00249f583f9186a01412e020ae00000020ae000000873f186a014fd801e460000000d71000000008c000c355014400186a502b30030d45058e0061a85064300c3505)⟩
def wave24RRLLLRRLRRLRRPage1 : Entry := .page
  ⟨⟨0,0x38a4,0xbef5,662,0,0x259d,0,0x52de,0x584c⟩,Move.read,
  (Bits.readTree 9 0x4ca2022ca84ca20000002796000000517829cb20000029cb200000001120249f0bc20186a006e2e159040000015904011030e9e0c350066628b306800000b306827100004480493e2ea1230d4020ed82dd58000002dd5817d6e12d7861a80446cc4af9c000004af9c2251429620c3500899b88662800000866283c9a0561e186a0115230eb34000000eb34065500008b004016501420043235b4fc30d4022c9c1b8c4000001b8c40ba06171b461a8045b2432238000003223813cb00022c00ee096f7e8c35008b6f861138000006113825af85ff3186a0117df0b9f6000000b9f6045ea0008b0039375c24030d4022fc8162cc00000162cc07f3a1883c616b4467182b288000002b2880f5d80022c00dec54050800e1d140ac000e7ed719f0c2e688d22852de80000052de81c54064a8186a0119d909e8d0000009e8d033250008b00362a5cbec30d40234821316a000001316a05e4419d1061a8046a802473400000247340a7980022c00d2914050800d59d74140c35008e1e84265000000426500ff186b59186a011c2807cc30000007cc301a700008b00325a501420033e15041e0036ee50868003d0950a8d00493e5da5c30d402429a0c51a000000c51a0005e1dad461a804c6a8154d000000154d0000000022c00aae57b5b0c35009d9c8240000000024000000007694186a01467003b0f0000003b0f000000008b001e845014200249f5eca430d4029ba405bd40000005bd4000001d8b861a80544e007dec0000007dec000000022c00493d7b660c3500a97400b4b0000000b4b00000076be186a01547800f400000000f40000000008b0009275ed1230d402ad1400fa80000000fa8000001db3c61a8055c1800fbc0000000f70000003b998c3500ab9b0010b00000000fc0000005551186a01585a00262000000011c000000008b0000c350142000186501f900030d502b000061a5041e000c355058c00186a508680030d4513d70061a85154100c3505)⟩
def wave24RRLLLRRLRRLRRList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLLRRLRRLRRPage1)
    [wave24RRLLLRRLRRLRRPage0]
def wave24RRLLLRRLRRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000fad1)
theorem wave24RRLLLRRLRRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x5f17,0x6419)] :=
  cover _ wave24RRLLLRRLRRLRRList wave24RRLLLRRLRRLRRTree _ (by decide +kernel)
theorem wave24RRLLLRRLRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x5a16,0x6419)] := by
  refine Covers.join 3 0x5f17 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x5a16,0x5f17)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLRRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x5a16,0x6419)] 3 0x5f17 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x5f17,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLRRLRR
theorem wave24RRLLLRRLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x3846),(0x5a16,0x6419)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x3846),(0x5a16,0x6419)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x3846),(0x5a16,0x6419)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLRRLR
def wave24RRLLLRRLRRRPage0 : Entry := .page
  ⟨⟨0,0,0xb117,0x1f12,14,0x5c71,15,0x4a04,0x632c⟩,Move.read,
  (Bits.readTree 8 0xa93007cf28a93000000070800000010ee85d730000005d73000000002240493e167680296e09543181ea00000181ea03a710db384faa42f5fc61a800000061a8012a04002280249f162e90c3500789c0a1be800000a1be82d0884c12186a010379169ce00000169ce0917e0008b0055735b34830d402094c227aa00000227aa0baea1899461a80411b83c548000003c548128b433208c350082bb86740000000674001a248004580200b280a1002191aebc3186a01051b0c0c4000000c0c402c590dbd030d4020c38167a600000167a6048ce00116007704bbdd061a8041f5826f200000026f20051000022c00e7ed79ff8c350085528441e800000441e803a7873f4186a01163407b4a0000007b4a000000008b0033e1501420036ee50367003d095058c00493e5e76e30d40243e80df1e000000df1e000001ce9461a804d4d0186140000018614000000022c00aae5794b8c35009f940249b000000249b000000004580124faf333186a014e6f035080000003508000000e5e830d402a4720498e000000498e000000011600249ebca5061a8055ba404d740000004d7400000398c0c3500ac5d804d280000004bf0000007511186a015d970078b00000003d1000000008b00030d5014200061a501f9000c355036700186a5058c0030d450cb20061a850e1e00c3505)⟩
def wave24RRLLLRRLRRRList : ℕ → Entry := fun _ => wave24RRLLLRRLRRRPage0
def wave24RRLLLRRLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRRLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3846,0x39e9),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRRLRRRList wave24RRLLLRRLRRRTree _ (by decide +kernel)
theorem wave24RRLLLRRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] := by
  refine Covers.join 2 0x3846 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] 2 0x3846 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x3846),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] 2 0x3846 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3846,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLRRR
theorem wave24RRLLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLRR
theorem wave24RRLLLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRLR
def wave24RRLLLRRRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,0xa975,0xd19,0,0x36ee,0,0x4d99,0x68ad⟩,Move.read,
  (Bits.readTree 7 0x126680674712668000000f0884ff80000004ff8000000001880493e160d70000009b52186a000000186a00caae0d82c61a803f7885315800000531582f56825fa8c3500826908e018000008e0184ca5851df186a010acc0f66a000000f66a083c80008b0043235b13a30d40219e016450000001645006b1c1780461a80440402fecc000002fecc13dc80022c00e7ed715c8c3500882a04ea30000004ea301781067e4186a011135081830000008183014740008b0033e1501420036ee502b0003d095041e00493e5d85630d4022b840d060000000d060000001c8cc61a804a178163400000016340000000022c00aae578748c35009dea822348000002234800000004580124faf195186a014eae0312d000000312d000000e2a830d402a882044560000004456000000011600249ebc3c861a8055c840482c000000482c00000340b0c3500ac63803e780000003e78000007364186a015bcf0077400000003c1000000008b00030d5014200061a501f9000c355036700186a5058c0030d450a8c0061a850b4200c3505)⟩
def wave24RRLLLRRRLList : ℕ → Entry := fun _ => wave24RRLLLRRRLPage0
def wave24RRLLLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x5014,0x5a16)] :=
  cover _ wave24RRLLLRRRLList wave24RRLLLRRRLTree _ (by decide +kernel)
def wave24RRLLLRRRRPage0 : Entry := .page
  ⟨⟨0,0,0x8f9d,0x2118,27,0x685f,34,0x3f9e,0x8713⟩,Move.read,
  (Bits.readTree 5 0x12d620830812d620000009f3c2957e000002957e00000000c60249f0b82f83e9d05bf18c350000000c35005165849bb186a00f97910f6c0000010f6c054b50b5a230d4021ad8126480000012648035320011600927cbddb861a8049974135e000000135e0000003db80c3500a4e20132680000013268000007da8186a0162d201c7e0000000f1d000000008b000c355014200186a501f90030d4503670061a85041d00c3505)⟩
def wave24RRLLLRRRRPage1 : Entry := .page
  ⟨⟨0,0x2af8,0xb163,0xf3f,0,0x414a,0,0x4f7e,0x6c46⟩,Move.read,
  (Bits.readTree 9 0x134c8087d9134c8000000f93c54918000005491800000001880493e17840000001371c2c234000002c23409c401af80c35004af28c350000000c35004ed10004500493e2c4a1186a00e57d186a000000186a012e910b5ac30d4020320289b200000289b21bb6e1808c61a804399c40f4c0000040f4c23ff00022c010c8d75038c3500888587a508000007a50845c187001186a01105e0deed000000deed079440e53c30d40221021929600000192960caf4001160070e8a02840073f6bd54461a80444342debc000002debc156d43c5d8c35008884857a180000057a18275887a5c186a0110fc0a6c0000000a6c0046960008b0034a4501420035675f74830d402226412cd40000012cd406c221fb5c61a80447dc2214400000221440a2f80022c00c9694050800cf8540d9c00dbb94163000f42541be80124f96007861a8045c641e4dc000001e4dc07700204a061a80498901ad8c000001ad8c06a6c0023000b719604e061a804b850193ec00000193ec06fec203f861a804b6a415478000001547802b4c00230009eb14051000aae5600e061a804c8dc11b880000011b8800000200a461a804ffb40e71c000000e71c0000000230007a114051000927d7fe28c3500a366816b400000016b40000007fa9186a01491e01f160000001f16000000008b00124f58047186a014a410164700000016470000008039186a014b5700f0d0000000f0d000000008c00092758003186a014cf5007ba00000007ba000000820a186a01505b007d500000003b7000000008c00030d5014400061a502b4000c355042200186a508720030d45104f0061a8511ba00c3505)⟩
def wave24RRLLLRRRRList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLLRRRRPage1)
    [wave24RRLLLRRRRPage0]
def wave24RRLLLRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)
theorem wave24RRLLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x5a16,0x6419)] :=
  cover _ wave24RRLLLRRRRList wave24RRLLLRRRRTree _ (by decide +kernel)
theorem wave24RRLLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 3 0x5a16 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x5014,0x5a16)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x5014,0x6419)] 3 0x5a16 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x5a16,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRRR
theorem wave24RRLLLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x5014,0x6419)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x5014,0x6419)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRRR
theorem wave24RRLLLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] 2 0x36a3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] 2 0x36a3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLRR
theorem wave24RRLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLLR
def wave24RRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xc466,0,0x2187,0x37cb,1,0x65e4,0x68f4⟩,Move.read,
  (Bits.readTree 5 0x2a82a082682a82a0000017dd0000002c85175c000000175c000000000890124f85e1000000043c30bd33000000bd3300c6f0584e000001911a30d400000030d400d34a001140124f8b00640000043b585a528000005a5282b7842b350000008ef2869c400000069c402f618693c0000011b8b096130000009613038990008b003d095014200493e5833c00000122e105052000000505200000095440000013aed021b800000021b8000000993e0000014c65011b00000000796000000008c000c355014400186a501fc0030d4504210061a85058c00c3505)⟩
def wave24RRLLRLList : ℕ → Entry := fun _ => wave24RRLLRLPage0
def wave24RRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] :=
  cover _ wave24RRLLRLList wave24RRLLRLTree _ (by decide +kernel)
def wave24RRLLRRLLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xd7bb,0,0x2c78,0x1cd2,25,0x6732,0x51df⟩,Move.read,
  (Bits.readTree 6 0x25f15add0000015add000000da30000003c2617e810000017e8100000000880124f85b7200000045a98c2a7000000c2a7010db040be0000019c0230d400000030d400d6b4001140124f8ba428000008a598c350000000c35005c9e84a38000001223d1513700000151370ad5a0a17e00000249921f1aa000001f1aa0f10c00116008646b63f800000492142ef08000002ef0814644319080000093a104d3f8000004d3f8206480045801b77280a1001e84a815800249f2ef60000001307e0612d000000612d000000857d0000013d2c041b700000041b7000000008c00249f58522000001468a0235a000000235a00000085e20000014bc1010c200000010c200000087f400000152d000c620000000596000000008c00061a50144000c35501fc00186a5036b0030d4506fd0061a85086800c3505)⟩
def wave24RRLLRRLLLLList : ℕ → Entry := fun _ => wave24RRLLRRLLLLPage0
def wave24RRLLRRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRLLLLList wave24RRLLRRLLLLTree _ (by decide +kernel)
def wave24RRLLRRLLLRLLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xdd81,0,0x2390,0xc1a,626,0x5933,0x4712⟩,Move.read,
  (Bits.readTree 7 0x552e009ca4552e0000003bf8000001b2d8b996800000b996800000004380927c2f9f00000041208bdc1000000bdc10115885fe8000003061861a800000061a801ad50002240249f16b1e00000105d7186a000000186a00ad800fcec0000048ab45a318000005a3182d734226f8000009362888fc00000088fc0436000045802191acc6100000128a30ebc5000000ebc5071320a08e00000255c218f9c0000018f9c0b58e001160073f6b52d4000004b1ac2a820000002a82011db82ce980000096cc84ab10000004ab101d00800458019f0a80a1001b7728158001e84a820e80249f2df7d00000131fe060380000006038000000f30a000002623e07dc80000007dc8000000011600493ebe44c000004ea68087600000008760000003d010000009fc7807e900000007e90000007bd3000001462900df100000005f8000000008b00061a50142000c35501f900186a503670030d4508660061a8509cf00c3505)⟩
def wave24RRLLRRLLLRLLLLList : ℕ → Entry := fun _ => wave24RRLLRRLLLRLLLLPage0
def wave24RRLLRRLLLRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRLLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRLLLRLLLLList wave24RRLLRRLLLRLLLLTree _ (by decide +kernel)
def wave24RRLLRRLLLRLLLRLPage0 : Entry := .page
  ⟨⟨0,0x38a4,0xf008,0,0x19b6,0x7bf,22,0x71f0,0x307d⟩,Move.read,
  (Bits.readTree 9 0xad2205b2e8ad220000006780000002e6917514000001751400000000870124f85e75000000755017abb0000017abb0226c0bed0000005b3c8c350000000c3500373c8004480493e2d8ee000001f43230d400000030d40166f8108b00000046ac461a800000061a8038520244a0000008e55893e400000093e404db380045802191ad08c0000011f3d0fe21000000fe21083930aa5200000241fa1d73e000001d73e0f17a15d7c0000048a003614400000361441b1f00022c00e1d14050800e7ed6ce000000091ec0636880000063688308a85c46000001256b0b58a000000b58a055350008b0035675bde80000024d8a149f400000149f40924818738000004a0bc2514c000002514c0f0500022c00c9694050800cf8540ac000dbb94135400f4254190c0124f9724680000093fd830db80000030db8002186941000001294a053cf00000053cf000000008b002ab95cd1803622259a008d740000008d74000001a568000004bb4c0e354000000e354000000022c007a114050800927d74ad80000098ad015928000001592800000693e000001340101d6e0000001d6e000000008b00124f5d3760000026ab002a7a0000002a7a000001a62c000004dbf0039fc00000039fc000000022c00249d74d90000009ca4004dd00000004290000006a0600000139bf0057d000000045f000000d45000000273aa005ce000000047a000001d8e0000013b0e0007f000000003700000000890000c350140000186501f700030d502ae00061a5041c000c355058a00186a508660030d450f8b0061a8510f400c3505)⟩
def wave24RRLLRRLLLRLLLRLList : ℕ → Entry := fun _ => wave24RRLLRRLLLRLLLRLPage0
def wave24RRLLRRLLLRLLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRLLLRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x335e,0x342f),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRLLLRLLLRLList wave24RRLLRRLLLRLLLRLTree _ (by decide +kernel)
def wave24RRLLRRLLLRLLLRRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xe664,0,0x2ec1,0xd32,0,0x5cd6,0x4292⟩,Move.read,
  (Bits.readTree 11 0xf615c780000015c78000000898000000442617add0000017add00000000880124f858e200000046460c2e4000000c2e4015ad870fc000003262c61a800000061a801c5fc002240249f1733f0000010e4e186a000000186a00b7b5095f40000023f0c2f5ea000002f5ea1995414a4000000479f85389800000538982ceec2b20800000909b88eb28000008eb284a688004580200b280a1002191adadd00000122a71084a000001084a088990baac00000246461fef4000001fef41076c17a1c00000491483d45c000003d45c1f5840022c00eaf94050800ee096feb800000925907831800000783183d470607300000125230eba5000000eba5077aa0008b0039995c2220000024b2c1cd92000001cd920e94218744000004974c39a880000039a881d6b80022c00e3554050800e4dd7126800000931586e990000006e990373b8630500000126700db32000000db3206d490c6b20000024d3c1b276000001b2760d83600116006fc2a0284007024b8ee80000049b543633800000363381b14831ff000000937906a3e8000006a3e8347b00045801bc02e45200000127410d1eb000000d1eb067390c94a0000024ed819f020000019f020cb2400116006e3ca0284006e9ea0560006f62a09aa0070e8a0f620073f6b94040000049f44337640000033764192a832a880000093e60658600000065860314e80045801b5eae5a900000127f60c904000000c9040614f0cbfa0000024fb218d9e0000018d9e0bf8a00116006cb6a0284006d18b996c000004a12c312e800000312e8179ac3359000000942306152000000615202e8000045801afcae71300000129320bff0000000bff005b1b0cedc000002525617cba0000017cba0b44800116006b2ea0284006b90a0560006c54b9f20000004a47c2f174000002f174162fc340c000000949c85c7b8000005c7b82b0180045801a9b2e870000001298d0b597000000b597053d60008b0035055d262000002540e1642800000164280a3161a7c0000004a9e82b6d8000002b6d8139480022c00d1094050800d29140d9c00d59d754a8000009587052ca80000052ca8242c06c2c0000012c3b09d6f0000009d6f042210008b00331d5db700000025ab6124ca00000124ca0752c001160064b4a03f20067c2a1688006ddca2a8c007a12a2ed600927cbc40c000004c0bc1cec4000001cec4069603c62000000999002eda8000002eda801d4000458016e32ffbf00000132ee053160000005316000000008b002ab95fd1e000002705a07de40000007de4000000011600493ebffbc000004ebe80aa1c000000aa1c000003fca0000009f3400ed40000000ed40000000045800927aff5700000142cf00f640000000f6400000080340000014476008d000000007e80000008166000001470e007c50000000349000000008c00030d5014400061a501fb000c355036900186a506450030d451e920061a851ffc00c3505)⟩
def wave24RRLLRRLLLRLLLRRList : ℕ → Entry := fun _ => wave24RRLLRRLLLRLLLRRPage0
def wave24RRLLRRLLLRLLLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRLLLRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x342f,0x3500),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRLLLRLLLRRList wave24RRLLRRLLLRLLLRRTree _ (by decide +kernel)
theorem wave24RRLLRRLLLRLLLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] := by
  refine Covers.join 2 0x342f ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] 2 0x342f = ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x335e,0x342f),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLLLRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] 2 0x342f = ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x342f,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLLLRR
theorem wave24RRLLRRLLLRLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLLLR
def wave24RRLLRRLLLRLLRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xde9d,609,0,0x24c1,0,0x64eb,0x3c49⟩,Move.read,
  (Bits.readTree 8 0x2aa222bdf82aa2200000112c000000195a16eca0000016eca00000000890124f85ca40c35002ed80b980800000b98080396871e400000311185f92c000005f92c13880002240249f16b05186a0107b9186a000000186a00a57d0f4d461a8043e6853aa00000053aa025c4c21e48c3500883e894f600000094f603c840464f186a0112ee0fed3000000fed305f860008b00401650142004323593a230d40228dc1d9e8000001d9e80aace12d9461a804569837014000003701412dec0022c00ee0966810c35008b6f864db80000064db81fe204ed41867d117bb0ba0a000000ba0a035b00008b003874501420039fb5a16a30d0223198154980000015498055e4149f461a8046c702721c000002721c0869c0022c00d59d6a500c35008e22847e700000047e700c54056ed186a011d4a08267000000826700d560008b00325a501420033e1502b00036ee5058c003d09507b000493e5b04a30d40246f00dd76000000dd76000001846c61a804cea017f180000017f18000000022c00aae56ffe0c3500a0098244b800000244b800000004580124fae0e1186a0148b6033030000003303000000c13830d402986e046c800000046c8000000011600249eb80b061a805430804aec0000004aec0000030800c3500a9488056480000004df8000006229186a0155da009190000000442000000008b00030d5014200061a501f9000c355036700186a5058c0030d450e1e0061a850f8800c3505)⟩
def wave24RRLLRRLLLRLLRList : ℕ → Entry := fun _ => wave24RRLLRRLLLRLLRPage0
def wave24RRLLRRLLLRLLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x691a,0x6e1b)] :=
  cover _ wave24RRLLRRLLLRLLRList wave24RRLLRRLLLRLLRTree _ (by decide +kernel)
theorem wave24RRLLRRLLLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLLR
def wave24RRLLRRLLLRLRLPage0 : Entry := .page
  ⟨⟨0,0x38a4,0xd807,0,574,0x77f,0,0x7089,0x377a⟩,Move.read,
  (Bits.readTree 11 0x2722a13c1c2722a000001adc00000082e8543000000054300000000021c0493e1765c000001a48c54f5c0000054f5c0678c2bb80000016e7e2c92a000002c92a09c42001120124f8b321800000771d8c350000000c350062f406fb6000002351423de60000023de613cc6115e400000473943f66c000003f66c237a824720000008f8306c5e0000006c5e03b6280045801cfdacd330000011fec0c7bf000000c7bf06bf909f2400000241041825a000001825a0d0801429000000484002e33c000002e33c189d40022c00d2914050800d59d68e50000009065858d700000058d702eb505300000001209f0ab72000000ab720592e0008b00331d5a8be00000240ea1532600000153260b0b415408000004817829a7c0000029a7c159600022c00c7e16acf0000009008051670000005167029ae8564e000001202d0a0d7000000a0d7052650008b00313550142003197502b000325a5041e0033e1506430036ee507b1003d095086700493e5add6000002408e1385c000001385c09cc815e6400000481c02661c000002661c132900022c00c1c96c2400000090a004b0b8000004b0b82505058f700000121bd092b400000092b4047640008b002fae501420030105b30e000002447c116200000011620081b816bc80000048ba82107400000210740ebc80022c00ba254050800bd356e2c800000920883d838000003d8381a3c05f7e00000125cb06dea0000006dea027200008b002c3f50142002dc65c1be00000248e00af70000000af700104c186a4000004a2e812d380000012d38000000022c009eb14050800aae570d7800000950c822a380000022a380000061b50000012b6603f360000003f36000000008b0021915c37400000259420723a000000723a00000186fc000004b7340cbe8000000cbe8000000022c006ddd40508007a1140ac000927d70df800000977a8166d000000166d00000061a40000013053027090000002709000000008b00155c5c30c00000263560422200000042220000018598000004cc0406ba80000006ba8000000022c003d094050800493d70b18000009a3400a2b0000000a2b00000061b6000001350b0107f000000107f000000c36c0000026b5c01a7c0000001a7c0000000116000f40a028400124eb86c0000004d970027ec00000027ec0000030ce0000009b980035d000000035d0000000045800249ae1c1000001377a004fa00000004fa000000c36c0000026fc8006ac00000006ac0000000116000492b8724000004e01c009f000000009f00000030e20000009c1d800d500000000d500000000458000922e1af00000138920016a0000000114000000c2f000000271220015e000000010e000001389100002000000000000000000650000305011c000061501d30000c350341000186504af00030d5061d00061a50842000c3550b1e00186a515200030d451e690061a851fd200c3505)⟩
def wave24RRLLRRLLLRLRLList : ℕ → Entry := fun _ => wave24RRLLRRLLLRLRLPage0
def wave24RRLLRRLLLRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRLLLRLRLList wave24RRLLRRLLLRLRLTree _ (by decide +kernel)
def wave24RRLLRRLLLRLRRPage0 : Entry := .page
  ⟨⟨1,0x38a4,0xd65c,0,0x6b3,0x1606,0,0x60d3,0x4448⟩,Move.read,
  (Bits.readTree 8 0x281f0153c2281f000000186a00000047382b84e000002b84e00000001100249f0b3e9000000619b16317000001631704e200e0f0000005fb28ac55800000ac55827108004480493e2d96e000001e46a30d400000030d401b2241ffc00000089ac0b65c000000b65c06995845c90000011b0311ffc0000011ffc09ace0008b00432359a6400000239ce1f210000001f210108f4143a40000047b1835bc00000035bc01be2c0022c00e7ed6ac80000008fb0862bf80000062bf83220857b400000121200b4df000000b4df059180008b0035675b43000000243f214c120000014c1209d7217368000004858c2695c000002695c119ec0022c00c9694050800cf8540ac000dbb94107800f4254162c0124f96f9e80000091ab041fb80000041fb81b0b06570000001252d06de10000006de1020850008b002dc65d7fa00000257c40a3aa000000a3aa0000000116005572bb2fc000004cb040f8d4000000f8d4000000022c00927d76ee8000009aea8156600000015660000006d90000001397f01dbf0000001dbf000000008b00124f5b18c0000027bf40298e000000298e000001b858000004f4a0039900000003990000000022c00249d77110000009fc08044c80000003ed0000006f4b00000142540081b0000000384000000008b00030d5014200061a502b0000c355041e00186a506fa0030d450d670061a850ed100c3505)⟩
def wave24RRLLRRLLLRLRRList : ℕ → Entry := fun _ => wave24RRLLRRLLLRLRRPage0
def wave24RRLLRRLLLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x691a,0x6e1b)] :=
  cover _ wave24RRLLRRLLLRLRRList wave24RRLLRRLLLRLRRTree _ (by decide +kernel)
theorem wave24RRLLRRLLLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLRR
theorem wave24RRLLRRLLLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x335e,0x3500),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x335e,0x3500),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRLR
def wave24RRLLRRLLLRRLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xd0c3,0,0x1b46,0x1814,0,0x481e,0x5347⟩,Move.read,
  (Bits.readTree 7 0xa3f3013688a3f3000000611000000199a0b501800000b501800000004400927c2d25800000207b05ccc0000005ccc0087e43a7200000184ac30d400000030d400ddd0001120124f8b81400000087898c350000000c3500591c844990000011f4914ae50000014ae50a083094e4000002462e1f5a8000001f5a80e78600116008646b48e400000493d034d940000034d9416f242b2500000093768596780000059678234f00045801cfdadae9000001291a098400000009840035050c0840000025474100c000000100c004008001160067c2a0284006ddca0560007a12a083c00927cb9610000004d93c17b440000017b44000003ff08000009b0001f090000001f09000000004580124faff7800000140d60215f000000215f000000806a00000145cf00f9a0000000f9a000000823b0000014caa00d7900000005e0000000008c00061a50144000c35501fb00186a503690030d4508690061a8509d300c3505)⟩
def wave24RRLLRRLLLRRLLLList : ℕ → Entry := fun _ => wave24RRLLRRLLLRRLLLPage0
def wave24RRLLRRLLLRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRRLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRLLLRRLLLList wave24RRLLRRLLLRRLLLTree _ (by decide +kernel)
def wave24RRLLRRLLLRRLLRLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xe57b,0,0x2972,0xeee,0,0x5d04,0x430a⟩,Move.read,
  (Bits.readTree 11 0x565dc06e28565dc000002624000001038c5e06c000005e06c00000002200493e1664200000110a03070e000003070e062741e3c000000c83e186a000000186a0078140008900927c5d80800000428f061a800000061a802fd8027530000008e988b80d800000b80d86547856940000011ce2144cc00000144cc0b3100b6160000023cda25d520000025d5214dee174700000047f504625c000004625c269180022c00fa3d40508010059407e4010c8d6fa380000090a40818a000000818a046ae061e800000122aa0fa89000000fa89088ae0c63e000002464e1e012000001e012103f00011600757ca0284007704b924c0000048b803bba4000003bba42086c329100000091f70736e000000736e03e2500045801cccae5c500000123fe0e1cd000000e1cd078ee0ccda00000248f61ba9e000001ba9e0ec30001160071aaa028400726eb9c54000004939c3613400000361341cadc33e4000000929786a558000006a558384500045801c092e873000001259b0cfb0000000cfb006d190d2680000024b7419b360000019b360d77a1a644000004981432f8c0000032f8c1aae80022c00dc794050800dd3d407e400dec540d9c00e1d14190c00e7ed74f1000000932a063fd00000063fd033cd86a4100000126320c6ee000000c6ee067270008b0036bd5d5560000024d8018c680000018c680ce3e1ac140000049ab8310840000031084196c40022c00d96d4050800da3175a1800000932e85f280000005f280308d86c0b000001279a0b9da000000b9da05e040008b0035c85014200362a5d990000002503e16ac40000016ac40b58e1b6100000049fec2c414000002c41415dd00022c00d41577258000009423856a100000056a102a6606f1e00000128ea0a9d7000000a9d7052780008b003442501420034a4502b00035675df960000025332142a200000142a2097b81c5e8000004aa9c266ac00000266ac117f00022c00cc75798a00000095e904692000000469201e060004580192d280fc8019f0a848f801b77288d9801e84a8a4780249f2f69f0000013014062b700000062b700977081c20000012ee704fa70000004fa7000000008c002ab95807c00000133f103ca20000003ca2000000008c00249f581f30000013689028ae00000028ae000000819c00000139ef01c4e0000001c4e000000008c00124f581610000013e3000eab0000000eab00000082720000013fe10096f00000007e600000083870000014225007dd000000033f000000008c00030d5014400061a501fc000c355036c00186a505930030d451b040061a851c6e00c3505)⟩
def wave24RRLLRRLLLRRLLRLList : ℕ → Entry := fun _ => wave24RRLLRRLLLRRLLRLPage0
def wave24RRLLRRLLLRRLLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRRLLRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x3500,0x35d1),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRLLLRRLLRLList wave24RRLLRRLLLRRLLRLTree _ (by decide +kernel)
def wave24RRLLRRLLLRRLLRRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xe0e3,0,0x2601,0x1448,0,0x58e1,0x4670⟩,Move.read,
  (Bits.readTree 9 0x2aae2047c42aae200000179a00000080722e8da000002e8da00000001100249f0b6260000008933180cc00000180cc02da808700000003286861a800000061a801d96c002280249f17aa20000010ee7186a000000186a00bf0c0a83c00000234882be26000002be2617992171fc0000046de84c68c000004c68c28460309c8000008e7188eb08000008eb084aea8636a0000011e4f108340000010834089510008b003e8f50142004016501f90043235cb700000023f8e1e76a000001e76a0f96a1a1e400000482643abb4000003abb41ddc034e20000009092070fa80000070fa838e680045801d5f280a1001dc12eb0c00000122380d7bc000000d7bc06af40d8dc000002451a19f6e0000019f6e0cb9c0011600726ebb75c0000048e8031c580000031c581803037a2800000924505f308000005f3082d0180045801bd8a80a1001c3a28158001cfdaf0c100000124f30b666000000b666054710e4940000024aa615c600000015c6009ccc00116006c54bcec00000049ddc278d400000278d4109a00022c00d59d7b6f00000094f40428800000042880164f800458019f0a8158001b77283d8801e84a854680249f2fe8100000132d305b290000005b2900000083c2000001371d03db30000003db3000000008c00249f5852400000139ca029c300000029c300000084da0000013d4001cf20000001cf2000000008c00124f5849c000001418c00f050000000f0500000085850000014332008bc00000007c500000086b900000145b4007970000000338000000008c00030d5014400061a501fc000c355036c00186a504db0030d45104a0061a8511b500c3505)⟩
def wave24RRLLRRLLLRRLLRRList : ℕ → Entry := fun _ => wave24RRLLRRLLLRRLLRRPage0
def wave24RRLLRRLLLRRLLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRRLLRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x35d1,0x36a3),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRLLLRRLLRRList wave24RRLLRRLLLRRLLRRTree _ (by decide +kernel)
theorem wave24RRLLRRLLLRRLLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] := by
  refine Covers.join 2 0x35d1 ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] 2 0x35d1 = ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x3500,0x35d1),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRLLRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] 2 0x35d1 = ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x35d1,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRLLRR
theorem wave24RRLLRRLLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRLLR
def wave24RRLLRRLLLRRLRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xea9f,0,145,0x41d2,0,0x4f27,0x49ee⟩,Move.read,
  (Bits.readTree 6 0x15e70186a015e70000000e100000000c6e8c350000000c350000000004480927c2f080000001a01c61a800000061a801388030c4000000bddb186a000000186a0065c60008a00927c585400000020c5030d400000030d4018024173cc0000042dd052714000005271428c48320f800000887d07cbb0000007cbb0340300045802191aec3a00000117a20b8b8000000b8b803aee0ee1200000238101268e000001268e04dde00116006ddca0284007a12a056000927cbf1d861a6c4d59c185cc00000185cc000003f570000009dc1823058000002305800000004580124fafe3e00000142210259a000000259a000000818f0000015183025d30000001134000000008c000c355014300186a502b10030d4506440061a8507af00c3505)⟩
def wave24RRLLRRLLLRRLRList : ℕ → Entry := fun _ => wave24RRLLRRLLLRRLRPage0
def wave24RRLLRRLLLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x691a,0x6e1b)] :=
  cover _ wave24RRLLRRLLLRRLRList wave24RRLLRRLLLRRLRTree _ (by decide +kernel)
theorem wave24RRLLRRLLLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRLR
def wave24RRLLRRLLLRRRLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xd57b,0,0x1a4b,0x128a,1,0x60f5,0x497f⟩,Move.read,
  (Bits.readTree 10 0x282b80608c282b800000174c00000077ba2bd38000002bd3800000001100249f0b54a00000084d316a280000016a2802a370fd50000005fe30bc56800000bc5683be80004480493e2eb9c000001ffa230d400000030d401df6413b040000046af855bf00000055bf03078c2bab0000008e558a17b800000a17b85c9305ae60000011e6a11279000001127909b910008b004016501420043235bf980000023afc201f400000201f4121f21886000000477203bb8c000003bb8c216640022c00ee0972718000008eae8747780000074778413e8662a0000011d560e08a000000e08a07d050008b0039375ceee0000023aa61b114000001b1140efac1a30400000476c033c040000033c041c4180022c00dec54050800e1d140ac000e7ed75290000008f1b8665800000066580380406af40000011ec60c6b1000000c6b106b5e0008b00368c5d7700000023f3c1886400000188640d4641b1c40000047b6030128000003012819d340022c00d7214050800d8a976950000008fd505e180000005e180323706deb0000011ff60b87b000000b87b061d50008b0035055dd4e00000240dc1684600000168460bd1c1bdac00000482782c170000002c17016f180022c00d1094050800d29140ac000d59d781400000090f10561d000000561d02c60870fb00000122120a8a3000000a8a3056160008b00337f5e35200000244fa1421e000001421e0a0560011600663abcd300000048cb4266280000026628128a03a9f00000091d204d550000004d55026f4000458018cba80a100192d281b38019f0a848f801b77286b4801e84a87c700249f2f68e0000012597084a200000084a2038cd0f4c60000024ca80f786000000f7860641400116005e9abf8f0000004a7a81917c000001917c05d580022c00b7197f0700000097b6027b700000027b7000000004580155cafe17000001369d042ce00000042ce000000fc48000002710006bbc0000006bbc0000000116003d08a028400493ebf89c000004e9640a360000000a360000003ede0000009eb000e518000000e518000000045800927afe5a0000013ef0014770000001477000000fca2000002812001b940000001b94000000011600124ebf9c80000050adc0225c0000001e98000003f62000000a1998024d00000001f40000007f8f0000014459003e700000001ae000000008b0001865014200030d501f900061a50367000c35504d500186a5091f0030d45198f0061a851af900c3505)⟩
def wave24RRLLRRLLLRRRLList : ℕ → Entry := fun _ => wave24RRLLRRLLLRRRLPage0
def wave24RRLLRRLLLRRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRLLLRRRLList wave24RRLLRRLLLRRRLTree _ (by decide +kernel)
def wave24RRLLRRLLLRRRRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xc6e0,0xb6f,0,0x35cc,0,0x5a67,0x5089⟩,Move.read,
  (Bits.readTree 6 0xa3250774b8a32500000065b0000000a3b858904000005890400000002240493e1676030d3a0b9582af4c000002af4c06d6012af0821b05b3c0bbb2000000bbb2036c48004500493e2ed8430d401eb2230d400000030d401bad812a0c61a8042a1853c7c0000053c7c2c4e427db0c3500885807aea0000007aea0339e00045802191ad610186a01160f0bdb3000000bdb3045230bd4c30d40231941113c000001113c037ec00116006ddca0284007a12a056000927cba58461a80473441b534000001b53401a70349d0c350097ca0316d800000316d800000004580155caecae186a013f44045330000004533000000008b00249f5c8c430d40292f6063140000006314000001b5a461a80523c0085fc00000085fc000000022c00493d768a8c3500a68e808c680000008c68000006f2b186a01555c011a40000000859000000008b00061a50142000c35502b000186a504d50030d4508670061a8509d200c3505)⟩
def wave24RRLLRRLLLRRRRList : ℕ → Entry := fun _ => wave24RRLLRRLLLRRRRPage0
def wave24RRLLRRLLLRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x691a,0x6e1b)] :=
  cover _ wave24RRLLRRLLLRRRRList wave24RRLLRRLLLRRRRTree _ (by decide +kernel)
theorem wave24RRLLRRLLLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRRR
theorem wave24RRLLRRLLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3500,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3500,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRRR
theorem wave24RRLLRRLLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x3500 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] 2 0x3500 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x3500),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] 2 0x3500 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3500,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLRR
theorem wave24RRLLRRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLLR
def wave24RRLLRRLLRPage0 : Entry := .page
  ⟨⟨1,0,0xd7ae,0x11b9,0,0x51c4,0,0x5fe6,0x47e5⟩,Move.read,
  (Bits.readTree 6 0xb0f90c3500b0f900000070800000009a5861a800000061a8000000002240493e17870000001432c30d400000030d40017701623847f00671e0c33f800000c33f835678004500493e2fb0e30d401dc9630d400000030d40151d812c2061a804387044e8c0000044e8c1cbbc2dd48c350086e106758000000675801f71862fb186a01138b0936000000093600172a0008b0036ee50142003d09501f900493e5cdbc30d402489a0d804000000d804000001999061a804fb541363c000001363c000000022c00927d72e58c3500a2fa8153f800000153f80000068fc186a015b97024f7000000121a000000008b000c355014200186a502b00030d45058b0061a8506f600c3505)⟩
def wave24RRLLRRLLRList : ℕ → Entry := fun _ => wave24RRLLRRLLRPage0
def wave24RRLLRRLLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6e1b,0x781e)] :=
  cover _ wave24RRLLRRLLRList wave24RRLLRRLLRTree _ (by decide +kernel)
theorem wave24RRLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLLR
def wave24RRLLRRLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xbd16,0,0x914,0x1ed0,246,0x418c,0x6605⟩,Move.read,
  (Bits.readTree 5 0x12a630498912a63000000fee000000284114a7e0000014a7e00000000880124f85af70000003e908c350000000c3500623c85818000001ee8a2aa52000002aa52179bc1da98000008ce408b148000008b1485294846e40000011fb6098b500000098b5045650008b003d095014100493e5b1200000024c8e0c4ae000000c4ae02e1c1d0ac000004c0580f3a4000000f3a4000000022c00927d7dc60000009de78106100000010610000007ec20000014a4801ca30000000cd8000000008b000c355014200186a502b00030d4504d30061a85058800c3505)⟩
def wave24RRLLRRLRLLList : ℕ → Entry := fun _ => wave24RRLLRRLRLLPage0
def wave24RRLLRRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRLRLLList wave24RRLLRRLRLLTree _ (by decide +kernel)
def wave24RRLLRRLRLRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xd49c,1,829,0xafc,0x14a7,0x5fd8,0x4f5c⟩,Move.read,
  (Bits.readTree 8 0x9daa01f3789daa000000474800000191d8aab3800000aab3800000004400927c2fa5800000440f8c33f000000c33f04de08520430d401e2f42ad72000002ad72140221d600c35008ddb8b348000000b3480818d848fb186a011ff1100f400000100f409bc30a38a30d40241e01bb68000001bb6810a881590c61a80488382f4b0000002f4b01b91c0022c00cf854050800dbb9407e400f42540abc0124f96df70c350091a68574200000057420325605eb918699123fc09fb50000009fb50595b0008b002f4d5c37a30d3c2499e124ce00000124ce09e5a193c861a74497e0216300000021630114580022c00b0fd4050800b719741d8c3500938183a170000003a1701c098702218697128c305f240000005f24023640008b0027ac50142002ab95f11030d40256d408cda0000008cda010c81e0e461a804c4480dc48000000dc48000000022c007a114050800927d7beb8c35009a088158f000000158f00000077cd186a01378401d470000001d47000000008b00124f5f10430d40271de029b200000029b2000001e17861a804eb04038a800000038a8000000022c00249d7c328c34109e9b8049780000004050000007a34186a013fcd00876000000038d000000008b00030d5014200061a502b0000c355041e00186a509d60030d450d670061a850e1b00c3505)⟩
def wave24RRLLRRLRLRPage1 : Entry := .page
  ⟨⟨1,0x4a38,0xbfcc,0,177,0xf58,0,0x5ffa,0x5178⟩,Move.read,
  (Bits.readTree 8 0x487141681048714000002b90000000a8184eafc000004eafc00000002200493e162f8000000f7d030d400000030d40159e8168580000077040c350000000c350076d50400800000118601242b000001242b0c0c609cfc00000237ac1ad9e000001ad9e1005e15f4000000473f42ea5c000002ea5c1b9882e9e0000008ef0056e980000056e98333e85fde0000011e7809fc70000009fc705c040008b00325a501420033e1501f90036ee502b0003d095036700493e5c5660000023f561283400000128340a7ce196dc0000047f5021be80000021be8124a40022c00bd357441800000911283861800000386181b7c000458016e32efb700000123c005614000000561401de20008b002ab95e4340000024e4007b5c0000007b5c000001c864000004ba140c7d0000000c7d0000000022c007a114050800927d78f00000009a77013528000001352800000718c00000137b901ae10000001ae1000000008b00124f5e420000002727c026c200000026c2000001c7cc000004eb800349c000000349c000000022c00249d79010000009e90803f6000000039a80000073c40000013fb9007a9000000034e000000008b00030d5014200061a502b0000c355041e00186a508680030d450cb10061a850d6600c3505)⟩
def wave24RRLLRRLRLRList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLRRLRLRPage1)
    [wave24RRLLRRLRLRPage0]
def wave24RRLLRRLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010035003)
theorem wave24RRLLRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRLRLRList wave24RRLLRRLRLRTree _ (by decide +kernel)
theorem wave24RRLLRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLRLR
def wave24RRLLRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0xb336,0x1b0c,1,0x45de,3,0x5fbc,0x567d⟩,Move.read,
  (Bits.readTree 6 0x4f46427adc4f46400000384000000080f02b4b4000002b4b400000001120249f0ba96000000cfcb186a000000186a00aef00dc8461a80356d0554b400000554b4296d43a41186a0107eb1163900000116390a89808e0830d40217a01c436000001c4360cf921373061a8043388254c000000254c0083000022c00dbb94050800f425407e00124f96a1c0c3500894f839438000003943804bc85b1c186a011ad205e460000005e46000000008b002ab95b41430d402603a08f1c0000008f1c000000011600493eb645861a8051a500a264000000a264000002cf90c3500a4600097e800000097e8000005c5d186a0152c3011b900000008d7000000008b00061a50142000c35501f900186a5041e0030d4506f80061a8507ad00c3505)⟩
def wave24RRLLRRLRRList : ℕ → Entry := fun _ => wave24RRLLRRLRRPage0
def wave24RRLLRRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6e1b,0x781e)] :=
  cover _ wave24RRLLRRLRRList wave24RRLLRRLRRTree _ (by decide +kernel)
theorem wave24RRLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLRR
theorem wave24RRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x6419,0x781e)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x6419,0x781e)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x6419,0x781e)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRLR
def wave24RRLLRRRLLLPage0 : Entry := .page
  ⟨⟨0,0,0xbd42,0x12ec,37,0x77ee,16,0x5891,0x6ee2⟩,Move.read,
  (Bits.readTree 4 0x5747061a805747000000384000000056bc30d400000030d4000000001120249f0bc20000000c0b1186a000000186a000f8d0888e2082c191e230d400000030d400c8c8001160124f8b47d061a80428fc5400c000005400c213b8370f0c3500872d852898000005289811900004580249f2f974186a0140aa05ec00000005ec00000008df5186a01628c035110000001c30000000008c00186a501430030d4502b10061a85041d00c3505)⟩
def wave24RRLLRRRLLLList : ℕ → Entry := fun _ => wave24RRLLRRRLLLPage0
def wave24RRLLRRRLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRRLLLList wave24RRLLRRRLLLTree _ (by decide +kernel)
def wave24RRLLRRRLLRLLLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xc4f4,2,0x168c,0x2210,11,0x3e98,0x607d⟩,Move.read,
  (Bits.readTree 7 0x504740c7f4504740000020b0000000662a2c75e000002c75e00000001120249f0b92e186a00863816c000000016c00016600e138c35006d920b6f3000000b6f3027120004480493e2e58030d402368e2f0f2000002f0f21541a1224461a804706449df00000049df01f72427a00c35008f8f87e630000007e63032eb052b81869e11ffe0d963000000d9630501f0008b004016501420043235acc430d4024488171ce00000171ce076f81694c61a8049a0427fa00000027fa00af980022c00e7ed6f690c3500948883a070000003a070000000045801b77280fc801e84a820f00249f2e8fd186a013598060e300000060e3000000849d186a014320041050000004105000000008c00249f58442186a014e03022d700000022d70000008532186a0152e7010570000001057000000870b186a015a4900d9e0000000634000000008c00061a50144000c35501fc00186a5036b0030d45086b0061a8509d500c3505)⟩
def wave24RRLLRRRLLRLLLLList : ℕ → Entry := fun _ => wave24RRLLRRRLLRLLLLPage0
def wave24RRLLRRRLLRLLLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRLLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRRLLRLLLLList wave24RRLLRRRLLRLLLLTree _ (by decide +kernel)
def wave24RRLLRRRLLRLLLRPage0 : Entry := .page
  ⟨⟨0,0x1f40,0xd985,0x6ab,0,0x39b8,0,0x5a8b,0x477e⟩,Move.read,
  (Bits.readTree 9 0xaba50b10a0aba50000006c00000000892c5d9d0000005d9d000000002240493e1676030d400e8282e01c000002e01c021b8170208bf6860230c350000000c3500338e8004500493e2c220186a00fb381743400000174340916a0979a30d402118e2fe6c000002fe6c17e0a0011600aae6b6a9461a80424244b1b8000004b1b82094c31700c350085bc0825c000000825c035d1067c2186a010cf80fd24000000fd24069c90d34a30d4021c6e1c990000001c9900b2fc00116007d1ea028400802ca03f2008646bb0dc61a80439ac3610800000361081426c36b90c3500875b868008000006800825a080045801e22aee6a186a010fcf0c4b4000000c4b40431c0dfa830d4021fb817fe00000017fe0081420011600757ca0284007704bc3cc61a80443982dc30000002dc300e98c39110c3500893885a8f0000005a8f01d6180045801c9baf30d186a0113e00a656000000a65602ee80008b003874501f90039fb5eb7a30d4022a7a12b540000012b54040c21dd7861a8046d2822f840000022f84068500022c00d59d7b510c3500930a03aab0000003aab000f4000458019f0a80fc801b772837d001e84a84eb00249f2f6e7186a012d4206c1f0000006c1f000000ede630d402622c0ca84000000ca840000000116005b8cbdbf861a804d2c4179700000017970000003b840c35009c3282bb58000002bb580000000458013d6280a100155caf66d186a013b2e04f390000004f39000000ee3630d4027fc4092c400000092c40000000116004322bdc8c61a8050fe01092c000001092c000003b950c3500a2fa81d988000001d988000000045800dbba80a1000f422815800124faf72f186a0146d30340a000000340a000000ee6630d4028f4a059ac00000059ac0000000116002ab8bdcac61a805223c096cc00000096cc000003b7f8c3500a4f500f678000000f6780000000458007a1280a1000927af6cb186a014b43017a900000017a9000000ed6a30d4029980020060000002006000000011600124ebda1461a8053b04020fc00000020e4000003b7e0c3500a7a300265000000022c0000007805186a0150c30045e0000000204000000008b0001865014200030d501f900061a50367000c355064300186a50bfb0030d45176b0061a8518d600c3505)⟩
def wave24RRLLRRRLLRLLLRList : ℕ → Entry := fun _ => wave24RRLLRRRLLRLLLRPage0
def wave24RRLLRRRLLRLLLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRLLLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRRLLRLLLRList wave24RRLLRRRLLRLLLRTree _ (by decide +kernel)
theorem wave24RRLLRRRLLRLLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLLLR
def wave24RRLLRRRLLRLLRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xca9f,3,0x1845,0x2476,22,0x44bf,0x5d3c⟩,Move.read,
  (Bits.readTree 10 0x28d4405a7c28d44000001188000000359016acd0000016acd00000000890124f85db60c350043cc0ba5b000000ba5b00f780499630d40191c030d400000030d400e3de001140124f8bccc8c350087388b0f8800000b0f8842ac843d9186a0119ff1797b000001797b0afe80008b0055735a15230d402385a25afe0000025afe113b61612061a80479144119c000004119c1cc102e4d0c35008f810782480000078248339085efe186a011f5e0e9b3000000e9b3063d20c03630d4023f8e1c616000001c6160c05a00116007b98a0284007d1ea03f200802ca0560008646b848c61a8047f2835c600000035c6015f8c313b8c3500903c86b898000006b8982ce400045801e22ae3d8186a0121430d884000000d88405c430c8b430d40244f01abe6000001abe60b6c200116007640b934c61a80485ec3238800000323881427c32c18c350090da063f700000063f70285980045801d2e280a1001d5f28158001dc12e613186a0121fa0c2e9000000c2e904d3c0ccea30d402459a17296000001729608b9400116007332b9b8461a8048e382c220000002c2200fe740022c00e4dd74230c350091fb05674000000567401f0986968186a0125f50a642000000a642039e20008b0037b150142003874503670039fb5d53230d4024c8412c3a0000012c3a058581b63061a8049bd422b340000022b3408dd00022c00d59d782b8c350094540385d000000385d0040f800458019f0a80fc801b77284eb001e84a86b480249f2f568186a01376a05e570000005e5700000089ba186a01415803f140000003f14000000008c00249f58aa1186a0146e802c8a0000002c8a0000008aa2186a014b4a01e370000001e37000000008c00124f58a63186a01505300fb60000000fb60000008afd186a0152730083f00000007d60000008b96186a015395005a100000004830000008c33186a0154e20034c0000000177000000008c0001865014400030d501fc00061a502b4000c355042400186a505930030d4514950061a85160000c3505)⟩
def wave24RRLLRRRLLRLLRList : ℕ → Entry := fun _ => wave24RRLLRRRLLRLLRPage0
def wave24RRLLRRRLLRLLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x691a,0x6e1b)] :=
  cover _ wave24RRLLRRRLLRLLRList wave24RRLLRRRLLRLLRTree _ (by decide +kernel)
theorem wave24RRLLRRRLLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLLR
def wave24RRLLRRRLLRLRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xc0a5,0,0x6c1,0x20f0,944,0x4382,0x647d⟩,Move.read,
  (Bits.readTree 6 0x98f38274b898f380000045d0000000a9fc5501c000005501c00000002240493e170ea0000012f6c308a400000308a40eb98195900000080f78c350000000c350078798480c00000118391415800000141580a25d09b3400000237901de88000001de880e0c000116008646b51e400000481542ce64000002ce6412a542ed7800000914c0467f000000467f0193e80045801b77280a1001e84a815800249f2e7a40000012c7905b560000005b56000000829d000001381b03da60000003da6000000008c00249f5823f00000141c4020f600000020f6000000835a00000145b900f3f0000000f3f00000085690000014c4f00e900000000674000000008c00061a50144000c35501fc00186a5036b0030d4506fd0061a8507b200c3505)⟩
def wave24RRLLRRRLLRLRLLList : ℕ → Entry := fun _ => wave24RRLLRRRLLRLRLLPage0
def wave24RRLLRRRLLRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRRLLRLRLLList wave24RRLLRRRLLRLRLLTree _ (by decide +kernel)
def wave24RRLLRRRLLRLRLRLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xc74f,0,0xcca,0x1340,0,0x5b8d,0x513d⟩,Move.read,
  (Bits.readTree 10 0x2657809c1026578000001868000000691c29c360000029c3600000001100249f0b44c00000098f7186a000000186a0079570c8d4000004048461a800000061a803c8ac24858000008c9d899f480000099f484f6c051290000011acb12a190000012a1909fce0a94e0000023b2420dcc0000020dcc118300011600802ca0284008646b641c00000475e83c5f0000003c5f01f95c2d830000008f1886f3c8000006f3c838ef00045801dc12dd480000011f520d0d8000000d0d8068460bd000000023fb6196c600000196c60cabc0011600726eb7f200000047fdc3180c000003180c1892c3085000000903986033000000603302f8e00045801bd8a80a1001c3a28158001cfdae251000001211c0ba38000000ba3805a990c5f4000002427416dce0000016dce0b0c200116006d18b8e7800000486182ccb4000002ccb415754322100000090e7857ad80000057ad8299300045801ae4280a1001b152e4e000000122130aab0000000aab004f970cb660000024448155f800000155f80a1a600116006a0ab98ec0000048c542934c000002934c12fec33790000009152050aa00000050aa024a080045801a21280a1001a5228158001ab3ae7a3000001232909da90000009da9046970d0ba000002470813546000001354608912001160066feba3d8000004905024f400000024f400fd400022c00cc757539800000922984668800000466881ce306bfd00000124ed086d200000086d2035530008b0031975014200325a503670033e15091f0036ee50d69003d0950f8e00493e5daf80000024ab00fab0000000fab005c741c41000000494c81cf84000001cf84098200022c00bd357a29800000944602d740000002d7400345800458016e32f9df000001317304f4f0000004f4f000000008b002ab95f3d20000027166085860000008586000001e7d8000004ede80d790000000d790000000022c007a114050800927d7ce60000009f07014c280000014c2800000799d000001415601c890000001c89000000008b00124f5f49200000285c2028b600000028b6000001e8f800000511ec036e800000036e8000000022c00249d7d06800000a344003b380000003970000007b980000014956007fc000000037b000000008b00030d5014200061a502b0000c355041e00186a508680030d4518d80061a85198d00c3505)⟩
def wave24RRLLRRRLLRLRLRLList : ℕ → Entry := fun _ => wave24RRLLRRRLLRLRLRLPage0
def wave24RRLLRRRLLRLRLRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3774),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRRLLRLRLRLList wave24RRLLRRRLLRLRLRLTree _ (by decide +kernel)
def wave24RRLLRRRLLRLRLRRLLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0xbdf1,11,733,0x1c40,23,0x497c,0x6096⟩,Move.read,
  (Bits.readTree 7 0x4abc416f944abc4000003fec0000009d7052cf80000052cf800000002200493e17148000000f2be2a652000002a652042741db0000000cb3b1630000000163000500c0008900927c5c7c461a804029061a800000061a803b44423b00c35008b8d89e4b0000009e4b0514784c9b186a011d610f086000000f086076eb0008b0043235a96430d4023dd61a47e000001a47e0c97e161e061a80486bc2c8e8000002c8e813b980022c00e7ed6e688c350091d8049ff00000049ff01c05861ea186a0125d007e760000007e76026bb0008b0033e1501420036ee502b0003d095041e00493e5cbe430d40262f00b1ac000000b1ac000001f84061a804d57c0ec3c000000ec3c000000022c00927d7ed58c35009f3680fc70000000fc70000007ee6186a0141e200e750000000e7500000080d1186a01482900f37000000069c000000008c00061a50143000c35501fa00186a503680030d4508680061a8509d200c3505)⟩
def wave24RRLLRRRLLRLRLRRLLPage1 : Entry := .page
  ⟨⟨0,0x1f40,0xc2c2,0xf49,0,0x380b,0,0x55f0,0x543c⟩,Move.read,
  (Bits.readTree 9 0x1410c0bed61410c000000d8c0000001aef0af03000000af03000000004480927c2c91a000001124a30d400000030d400033215ac06e7a05f3e0c350000000c350042f08004500493e2f31e30d40203d62d4d0000002d4d0172ac1456c61a80426884e6b4000004e6b4250e02c640c350085aa8872b800000872b83bcd85d71186a010acb0fd7d000000fd7d06ddf0be9830d40216f01d8b6000001d8b60c71400116007d1ea028400802ca03f2008646b84bc61a804310436b400000036b401613431d40c3500864f86969800000696982996864c5186a010cd20ca92000000ca9204da00008b003abe50142003b825cb3630d4021bd81854a000001854a090c419af461a80438cc2e90c000002e90c109a00022c00e4dd73cd8c350087a9058f800000058f801e358688d186a0110d00aee1000000aee103ba40008b0037b150142003874502b00039fb5d38e30d402227a1507c000001507c06d6e1abc861a804471c27fbc0000027fbc0bf400022c00d8a975ba0c350089c78485680000048568117200045801ab3aee22186a01146a0832f000000832f017260e1d430d4022baa0f594000000f5940216e001160064b4a02840067c2a06ce006ddca10d0007a12a168800927cbc4b061a80474dc197ec00000197ec0000038978c35009b5102c9d0000002c9d000000004580155caf133186a013e1e04b450000004b45000000e27230d4028626079fa00000079fa0000000116003d08a028400493ebc4e061a80513040b9a4000000b9a400000387f8c3500a38700ffc0000000ffc0000000045800927af09f186a014a3f010be00000010be000000e2d430d402950800fc80000000fc80000012cf186a015149009de00000004d1000000008900030d5014000061a501f7000c355036500186a506410030d4512670061a8513d300c3505)⟩
def wave24RRLLRRRLLRLRLRRLLList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLRRRLLRLRLRRLLPage1)
    [wave24RRLLRRRLLRLRLRRLLPage0]
def wave24RRLLRRRLLRLRLRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000ffa1)
theorem wave24RRLLRRRLLRLRLRRLL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3e9f4,0x40646),(0x3774,0x3846),(0x6419,0x6699)] :=
  cover _ wave24RRLLRRRLLRLRLRRLLList wave24RRLLRRRLLRLRLRRLLTree _ (by decide +kernel)
def wave24RRLLRRRLLRLRLRRLRPage0 : Entry := .page
  ⟨⟨1,0x1f40,0xb9b9,0x10be,0,0x3b8f,0,0x4e19,0x5a56⟩,Move.read,
  (Bits.readTree 6 0x4f690302784f6900000038400000006b2e2b34c000002b34c00000001120249f0b2b280000046f50c0cb800000c0cb8000004c1622ae21794e2ece4000002ece40dd6c001140124f8bcb28c350081d40b458800000b458858e60511c186a0109be135c900000135c908f320ad2e30d4021cd01cf8a000001cf8a0b36a00116008646b741861a8044dac28eac0000028eac0a288332d8c35008b430417f000000417f00ab400045801b77280a1001e84a815800249f2edef186a01231d05f9e0000005f9e000000e26c30d4028692088420000008842000000011600493ebc28c61a805300c093f800000093f80000038e58c3500a72b00886000000088600000073ca186a0156e0011e1000000087d000000008b00061a50142000c35501f900186a503670030d4506f90061a85086500c3505)⟩
def wave24RRLLRRRLLRLRLRRLRList : ℕ → Entry := fun _ => wave24RRLLRRRLLRLRLRRLRPage0
def wave24RRLLRRRLLRLRLRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRLRLRRLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3e9f4,0x40646),(0x3774,0x3846),(0x6699,0x691a)] :=
  cover _ wave24RRLLRRRLLRLRLRRLRList wave24RRLLRRRLLRLRLRRLRTree _ (by decide +kernel)
theorem wave24RRLLRRRLLRLRLRRL : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3e9f4,0x40646),(0x3774,0x3846),(0x6419,0x691a)] := by
  refine Covers.join 3 0x6699 ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x3e9f4,0x40646),(0x3774,0x3846),(0x6419,0x691a)] 3 0x6699 = ![(0xfad,0x1047),(0x3e9f4,0x40646),(0x3774,0x3846),(0x6419,0x6699)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRLRRLL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x3e9f4,0x40646),(0x3774,0x3846),(0x6419,0x691a)] 3 0x6699 = ![(0xfad,0x1047),(0x3e9f4,0x40646),(0x3774,0x3846),(0x6699,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRLRRLR
def wave24RRLLRRRLLRLRLRRRPage0 : Entry := .page
  ⟨⟨0,0x1f40,0xb1d8,0x154b,0,0x353a,0,0x577c,0x575c⟩,Move.read,
  (Bits.readTree 9 0x4ce7421a604ce740000021b50a67d800000a67d800000003180927c2c7bc0000010ce430d400000030d400000014290a02c852d28bd5d000000bd5d040140004500493e2f3b430d401d13230d400000030d40207fa1330461a80420d04f3e8000004f3e82b40c2a7b0c350083fa8865c000000865c03bd2057e2186a010ae50ee78000000ee78066bd0008b004016501420043235b8ba30d402169c1bc26000001bc260b9481779461a80433b032f240000032f241416c0022c00ee09703a0c3500868f062d700000062d70266486159186a010dea0bde5000000bde50478c0008b0039375c4fa30d4021c3616cfc0000016cfc084cc18e7061a8043a2c2c0f0000002c0f00f9340022c00dec54050800e1d140ac000e7ed72458c350087cd85503000000550301d24865a5186a01106d0a4db000000a4db036f60008b00362a5cda230d40221e413c680000013c68063c219f9061a80446b4259e800000259e80ae340022c00d2914050800d59d749a8c350088fd047ad00000047ad012c486a78186a01128208870000000887001fa70008b00331d5d64a30d402282a0f67c000000f67c027fa001160064b4a03f20067c2a09aa006ddca123e007a12a168800927cbb03061a80469d41da44000001da4404e4c35fb0c3500917e034f480000034f480350800458017a6aebb6186a012c2a060be00000060be000000008b002dc65d77030d40261900b4d2000000b4d2000001af0461a804d5d414f5c0000014f5c000000022c009eb14050800aae575e48c35009cb28269700000026970000006bd2186a013d30046780000004678000000008b0021915d7b230d40281e407f640000007f64000001af8061a80514fc0e39c000000e39c000000022c006ddd40508007a1140ac000927d75ea0c3500a38c8192980000019298000006bc4186a01484102ba80000002ba8000000008b00155c5d76830d40292a4049a200000049a2000001aed061a8052948076b000000076b0000000022c003d094050800493d75d78c3500a5aa00b3a0000000b3a0000006b9d186a014c7900f2c0000000f2c000000008b0009275d7ee30d40299a6016260000001626000001afb061a805357801dc40000001dc4000000022c00124d75d28c3500a726001f980000001ed000000568f186a0150a4004ef0000000256000000008b0001865014200030d502b000061a5041e000c35506fa00186a50d690030d45198f0061a851afb00c3505)⟩
def wave24RRLLRRRLLRLRLRRRList : ℕ → Entry := fun _ => wave24RRLLRRRLLRLRLRRRPage0
def wave24RRLLRRRLLRLRLRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRLRLRRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x40646,0x42298),(0x3774,0x3846),(0x6419,0x691a)] :=
  cover _ wave24RRLLRRRLLRLRLRRRList wave24RRLLRRRLLRLRLRRRTree _ (by decide +kernel)
theorem wave24RRLLRRRLLRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x3774,0x3846),(0x6419,0x691a)] := by
  refine Covers.join 1 0x40646 ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x3774,0x3846),(0x6419,0x691a)] 1 0x40646 = ![(0xfad,0x1047),(0x3e9f4,0x40646),(0x3774,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRLRRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x3774,0x3846),(0x6419,0x691a)] 1 0x40646 = ![(0xfad,0x1047),(0x40646,0x42298),(0x3774,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRLRRR
theorem wave24RRLLRRRLLRLRLR : Covers ⟨4,0x18b50⟩ ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] := by
  refine Covers.join 2 0x3774 ?_ ?_
  · rw [show Tree.lower ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] 2 0x3774 = ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3774),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRLRL
  · rw [show Tree.upper ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] 2 0x3774 = ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x3774,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRLRR
theorem wave24RRLLRRRLLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] := by
  refine Covers.join 0 0xfad ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] 0 0xfad = ![(0xf14,0xfad),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] 0 0xfad = ![(0xfad,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRLR
def wave24RRLLRRRLLRLRRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xc016,8,0xcb4,0x2830,40,0x4389,0x6727⟩,Move.read,
  (Bits.readTree 7 0x134c40425a134c4000000a2b00000018a68abf8000000abf8000000004480927c2f13c00000272e861a800000061a8020b7439b0186a010d731625f000001625f0ba5a0a3d830d4022f3827edc0000027edc13f7a166d061a8046380459380000045938221542ea90c35008d7d8791f000000791f039648004580200b280a1002191ae162186a011c470cd68000000cd6805a4e0cb4030d4023f7e15dea0000015dea08c8c001160073f6baaa861a8048b202623800000262380dab438420c35009238840e680000040e681238000458019f0a80a1001b7728158001e84a826a80249f2f517186a012ef405b000000005b0000000088ed186a01413803dfc0000003dfc000000008c00249f58894186a014a680211f000000211f00000089af186a014e0300f490000000f490000008bb4186a0154ab00ec5000000069e000000008c00061a50144000c35501fc00186a5036b0030d4509220061a8509d700c3505)⟩
def wave24RRLLRRRLLRLRRList : ℕ → Entry := fun _ => wave24RRLLRRRLLRLRRPage0
def wave24RRLLRRRLLRLRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x691a,0x6e1b)] :=
  cover _ wave24RRLLRRRLLRLRRList wave24RRLLRRRLLRLRRTree _ (by decide +kernel)
theorem wave24RRLLRRRLLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x6e1b)] := by
  refine Covers.join 3 0x691a ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x691a)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x6e1b)] 3 0x691a = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x691a,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLRR
theorem wave24RRLLRRRLLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x3846),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x3846),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x3846),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRLR
def wave24RRLLRRRLLRRLPage0 : Entry := .page
  ⟨⟨1,0,0xbc20,0x1cc4,0,0x5487,0,0x504d,0x5448⟩,Move.read,
  (Bits.readTree 8 0xab8e0aa0c8ab8e00000070800000010ec05cb18000005cb1800000002240493e166d00018d0c269186a000000186a0035200cef8489a03101061a800000061a8014c6c002280249f164608c350071a40bf05000000bf05044ff84b92186a01029317011000001701109f580008b0055735b56030d402013423c440000023c440d18a18af061a80409003dab0000003dab013c4033af0c3500816d072d300000072d30227e8692e186a0103fb0d448000000d44803a260008b003e8f50142004016501f90043235cf4c30d4021a1a19cfe0000019cfe06c9a1b3cc61a8041a942d1d4000002d1d4095800022c00ee0976820c35008606852f880000052f880dfe06d14186a01117c0970c000000970c0117a0008b003874501420039fb5d9d030d4022e4c1031c000001031c000001b3c061a8048d341e9dc000001e9dc000000022c00cf854050800dbb94107800f42541be80124f976470c350098000380380000038038000006c93186a013953061610000006161000000008b002ab95d92230d40280440a48c000000a48c000001b25061a8051df810b9c0000010b9c000000022c007a114050800927d76400c3500a4a9819a180000019a18000006c31186a014c6f023a800000023a8000000008b00124f5d98430d4029c60033580000003358000001b2b861a8053dc8045800000004580000000022c00249d76360c3500a8bd0049680000004870000006df8186a0155fd008970000000436000000008b00030d5014200061a502b0000c355041e00186a506fa0030d450f8e0061a8510fa00c3505)⟩
def wave24RRLLRRRLLRRLList : ℕ → Entry := fun _ => wave24RRLLRRRLLRRLPage0
def wave24RRLLRRRLLRRLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3846,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRRLLRRLList wave24RRLLRRRLLRRLTree _ (by decide +kernel)
def wave24RRLLRRRLLRRRPage0 : Entry := .page
  ⟨⟨1,0,0xa58b,0x22c4,0,0x64c9,0,0x424b,0x6f81⟩,Move.read,
  (Bits.readTree 7 0xa5a8077578a5a8000000708000000155045a664000005a66400000002240493e163c6080bf08668180070000018007044200f46c446183142461a800000061a801e3e8002280249f166e20c3500795b8c350000000c35006de986720186a0101f212a480000012a4807af60e21a30d402036e1fc74000001fc740b3521d2f861a8040f78366d000000366d010b580022c01005940508010c8d7cb10c350082ac05e0c8000005e0c817f987c6b186a010a510a04f000000a04f01dee0008b0039fb5f96830d402287210e220000010e2201b4c1f35861a8047d0c1fe90000001fe9003a6c0022c00cf854050800dbb940ac000f425413540124f97e220c3500956b0359f800000359f8000007c3b186a013b9205d920000005d92000000008b002ab95f88230d402868609e0c0000009e0c000001f0a461a8053a4c102c800000102c8000000022c007a114050800927d7dfe8c3500a9060190200000019020000007be9186a015553022290000002229000000008b00124f5f8fa30d402ae72031260000003126000001f1a861a8056264042840000004284000000022c00249d7e150c3500ad620044900000004490000007dac186a015ff7008290000000407000000008b00030d5014200061a502b0000c355041e00186a506fa0030d450cb20061a850e1e00c3505)⟩
def wave24RRLLRRRLLRRRPage1 : Entry := .page
  ⟨⟨1,0,0xb53d,0x1b20,44,0x72f8,37,0x3f59,0x6fc3⟩,Move.read,
  (Bits.readTree 5 0xa6f908f108a6f90000007080000000d9ac5e4f8000005e4f800000002240493e178a20000018e5230d400000030d400312211d6c4484c31e3461a800000061a8018aa40022c0249f16bca0c3500811f0adc1800000adc18489f871e1186a010ccd0a0cf000000a0cf029290008b00493e5866d186a013c89056ad00000056ad000000880a186a0143b8026d600000026d60000008b06186a01598f020f3000000109f000000008c000c355014400186a501fc0030d45036a0061a8504d600c3505)⟩
def wave24RRLLRRRLLRRRList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLRRRLLRRRPage1)
    [wave24RRLLRRRLLRRRPage0]
def wave24RRLLRRRLLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000100691a4)
theorem wave24RRLLRRRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3846,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRRLLRRRList wave24RRLLRRRLLRRRTree _ (by decide +kernel)
theorem wave24RRLLRRRLLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x3846,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x3e9f4 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x3846,0x39e9),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3b150,0x3e9f4),(0x3846,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x3846,0x39e9),(0x6419,0x6e1b)] 1 0x3e9f4 = ![(0xf14,0x1047),(0x3e9f4,0x42298),(0x3846,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRRR
theorem wave24RRLLRRRLLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x3846 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] 2 0x3846 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] 2 0x3846 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x3846,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLRR
theorem wave24RRLLRRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLLR
def wave24RRLLRRRLRPage0 : Entry := .page
  ⟨⟨1,0,0xbc95,0x132f,36,0x7474,15,0x5a82,0x68f3⟩,Move.read,
  (Bits.readTree 4 0x56d4c61a8056d4c00000384000000049d230afa0000030afa00000001120249f0bc20000000b764186a000000186a000dee0881c200361931c30d400000030d400bd98001160124f8b4cc861a804253c5629c000005629c2454838240c3500866c850fb80000050fb812770004580249f2fcfd186a013a7c055d700000055d70000008ad1186a01605c034fb0000001bb0000000008c00186a501430030d4502b10061a85041d00c3505)⟩
def wave24RRLLRRRLRList : ℕ → Entry := fun _ => wave24RRLLRRRLRPage0
def wave24RRLLRRRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6e1b,0x781e)] :=
  cover _ wave24RRLLRRRLRList wave24RRLLRRRLRTree _ (by decide +kernel)
theorem wave24RRLLRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRLR
def wave24RRLLRRRRLLPage0 : Entry := .page
  ⟨⟨0,0,0x9e1e,0x1f47,21,0x6a0f,9,0x5af8,0x8444⟩,Move.read,
  (Bits.readTree 5 0x27af214f3627af20000012fb8586b000000586b0000000018c0493e17de00f7520fc3c2d5a4000002d5a4073ae1dae869d1866308c350000000c3500522e0004500493e2d161186a00de75186a000000186a00efff0b41030d40210c81aa26000001aa260969e1aa7061a8042cfc22734000002273406cfc0022c00f425405080124f977328c350093c98289280000028928000007fb7186a0158a2034530000001c2a000000008b00186a501420030d4503670061a8504d200c3505)⟩
def wave24RRLLRRRRLLList : ℕ → Entry := fun _ => wave24RRLLRRRRLLPage0
def wave24RRLLRRRRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRRRLLList wave24RRLLRRRRLLTree _ (by decide +kernel)
def wave24RRLLRRRRLRLLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0xb2a2,265,3,0x1730,1,0x56b6,0x5d12⟩,Move.read,
  (Bits.readTree 9 0x2332a0939a2332a00000180a098fe80000098fe800000003100927c2d4f0000002008861a800000061a802e5143015186a01032114a7f0000014a7f0af6c08afa30d402163c26a700000026a701644c12e2061a8045b2040550000004055021e780022c010c8d69980c35008bcc0691a800000691a8314905804186a0118200ca6f000000ca6f05f9c0b41c30d4023366178fe00000178fe0ad34001160070e8a02840073f6b720861a8046b3c2d4c4000002d4c414e4c2f318c35008e8c0501e800000501e8217180045801ab3ae116186a011cca094520000009452039d40c7fa30d4023f281293c000001293c07df2001160064b4a02840067c2a0560006ddca09aa007a12a0c8600927cb9a3c61a8047bc01f184000001f18409c5034c40c350090508392a800000392a80faa800458017a6aec92186a0121f906115000000611500ecf0008b002dc65e77830d4024a9e09e320000009e320000000116005572bd12861a804c96410b980000010b98000003a208c35009f7801b378000001b378000000045800f42280a100124faf417186a014837029f600000029f6000000e77c30d40299aa03a840000003a84000000011600249ebd17461a805390c053c400000053c4000003a278c3500a7da8071180000007118000000045800493af41c186a0151a0007410000000741000000e91430d402a3fe007540000000728000001d26861a80548a0007d000000007500000030021869e1534b0021800000000f8000000008a0000c350141000186501f800030d502af00061a5041d000c355058b00186a509d50030d4510fa0061a8511af00c3505)⟩
def wave24RRLLRRRRLRLLList : ℕ → Entry := fun _ => wave24RRLLRRRRLRLLPage0
def wave24RRLLRRRRLRLLTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x45b3c),(0x36a3,0x3846),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRRRLRLLList wave24RRLLRRRRLRLLTree _ (by decide +kernel)
def wave24RRLLRRRRLRLRPage0 : Entry := .page
  ⟨⟨1,0x4a38,0x9983,0xd89,0,0x1501,1,0x58ed,0x65c0⟩,Move.read,
  (Bits.readTree 9 0x83e5014ed083e5000000419811b940000011b9400000000630124f859760000004ec20b2c5800000b2c584e2004dae30d401ddd424e6a0000024e6a138dc1aab8c350085d388b040000008b0406a3f041ba186a0115cd0c878000000c878067460944e30d18233601b08e000001b08e12ea41309461a8046ca8323cc00000323cc205f80022c00d59d66c60c35008cf6050948000005094825da85036186a011fd60b2cc000000b2cc062e40a41630d40232d4149d600000149d60a9d60011600632ea02840064b4a03f20067c2a06ce006ddca083c007a12a09a800927cb453061a8047510218bc00000218bc0d56029bf8c35008f1583c560000003c5601456000458017a6ad5c0186a01202506d6f0000006d6f01e4c0b0e030d40242780ca26000000ca2602e520011600587ea0284005b8cb6bf061a8048a64152b800000152b80112c30d98c3500923f82623000000262300000000458013d6280a100155cae787186a012e500422a000000422a000000cfe830d4027aee06bcc0000006bcc0000000116003d08a028400493eb9fc461a80509f40a45c000000a45c0000033ee0c3500a2ad80e040000000e040000000045800927ae866186a0146e9014340000001434000000d07430d40290ea01b8c0000001b8c000000011600124eb9fd461a8052a1001c700000001c700000034290c3500a57d801bc80000001bb0000006950186a014cb40039900000001ae000000008b0001865014200030d501f900061a50367000c35504d500186a50a8d0030d4510430061a8510f800c3505)⟩
def wave24RRLLRRRRLRLRList : ℕ → Entry := fun _ => wave24RRLLRRRRLRLRPage0
def wave24RRLLRRRRLRLRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x36a3,0x3846),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRRRLRLRList wave24RRLLRRRRLRLRTree _ (by decide +kernel)
theorem wave24RRLLRRRRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x36a3,0x3846),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x45b3c ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x36a3,0x3846),(0x6419,0x6e1b)] 1 0x45b3c = ![(0xf14,0x1047),(0x42298,0x45b3c),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRRLRLL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x36a3,0x3846),(0x6419,0x6e1b)] 1 0x45b3c = ![(0xf14,0x1047),(0x45b3c,0x493e0),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRRLRLR
def wave24RRLLRRRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x9841,0x260a,0,0x597e,0,0x4894,0x7276⟩,Move.read,
  (Bits.readTree 8 0x26a181024026a1800000198c853dd80000053dd8000000018c0493e16400027fb0be7216d000000016d00054e30f2984142c2ad9461a800000061a8029108002280249f166a90c35006bce0c350000000c35007b4585a52186a00fe9d16990000001699011c820c5c630d40203401e0d6000001e0d60c51200116008646bb4d061a80405a4323a000000323a00ffd438498c350082498562000000056200166200045801cfdaf0d6186a010e2209f290000009f29026410e1ec30d4022508124dc00000124dc03b7c00116006acebc46061a8045bb821910000002191005520389d0c35008db903db20000003db2006e00004580192d280a10019f0a8158001b772820f001e84a82c600249f2f12b186a01202f06f8d0000006f8d006570e23630d40254d20c9d6000000c9d60000000116005b8cbc48c61a804c5a8178b000000178b00000038958c35009aca02bb38000002bb380000000458013d6280a100155caf132186a013c630508c000000508c000000e27030d40288cc0934000000093400000000116004322bc22461a8052b2c0fcdc000000fcdc000000022c007a11407e400927d782f8c3500a7008186b800000186b8000007047186a014fd7021650000002165000000008b00124f5e1c430d402a1be02fee0000002fee000001c33461a8054644040e800000040e8000000022c00249d78448c3500a98d0042f800000042f800000720c186a01583c0083e0000000420000000008b00030d5014200061a502b0000c355041e00186a5091f0030d450f8e0061a8510fa00c3505)⟩
def wave24RRLLRRRRLRRPage1 : Entry := .page
  ⟨⟨1,0,0x89ed,0x2a76,0,0x5a01,0,0x461c,0x7f73⟩,Move.read,
  (Bits.readTree 7 0x1264f058bd1264f000000e5fc28024000002802400000000c60249f0b4f6072750af0314f1e0000014f1e053c00d84c39a0834b9461a800000061a80241cc002280249f169f18c350063b40c350000000c3500798c05817186a00fba913df60000013df6145bc0d6b230d402029a1734e000001734e0830a1c38861a8042cac2798400000279840ba40388b8c350089c304357000000435700ee4000458019f0a80a1001b77280fc801e84a815800249f2f129186a011bd906c8a0000006c8a00e6e0e1d230d4025e560aef0000000aef00000000116005572bc36861a804f6f012990000001299000000385b0c3500a23c81e938000001e938000000045800f42280a100124faf0b7186a01463a02ea10000002ea1000000e13c30d4028fdc03fc40000003fc4000000011600249ebc0c061a8052b8004350000000435000000386f0c3500a5870040000000004000000007256186a015030007ce00000003ec000000008b00030d5014200061a501f9000c355036700186a506430030d4509d60061a850b4100c3505)⟩
def wave24RRLLRRRRLRRList : ℕ → Entry :=
  Bits.lookupD (wave24RRLLRRRRLRRPage1)
    [wave24RRLLRRRRLRRPage0]
def wave24RRLLRRRRLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001045b3c2)
theorem wave24RRLLRRRRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x3846,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave24RRLLRRRRLRRList wave24RRLLRRRRLRRTree _ (by decide +kernel)
theorem wave24RRLLRRRRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 2 0x3846 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] 2 0x3846 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x36a3,0x3846),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] 2 0x3846 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x3846,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRRLRR
theorem wave24RRLLRRRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRRLR
def wave24RRLLRRRRRPage0 : Entry := .page
  ⟨⟨1,0,0x96d0,0x1d29,0,0x6236,0,0x4499,0x7d70⟩,Move.read,
  (Bits.readTree 5 0x12e4707f7112e47000000970829a400000029a4000000000c60249f0b54403d65063be0bf09800000bf098408f849e4186a00ed6a116a700000116a70659b0aea030d40214581265c000001265c038b00011600927cbcc6c61a80489f81337c000001337c000003a7a8c3500a90c813680000001368000000776a186a016cd701ce30000000f40000000008b000c355014200186a501f90030d4503670061a85041d00c3505)⟩
def wave24RRLLRRRRRList : ℕ → Entry := fun _ => wave24RRLLRRRRRPage0
def wave24RRLLRRRRRTree : Tree 4 :=
  (.leaf 0)
theorem wave24RRLLRRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6e1b,0x781e)] :=
  cover _ wave24RRLLRRRRRList wave24RRLLRRRRRTree _ (by decide +kernel)
theorem wave24RRLLRRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRRR
theorem wave24RRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 1 0x42298 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x6419,0x781e)] 1 0x42298 = ![(0xde2,0x1047),(0x3b150,0x42298),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x6419,0x781e)] 1 0x42298 = ![(0xde2,0x1047),(0x42298,0x493e0),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRRR
theorem wave24RRLLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRRR
theorem wave24RRLLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xb7d,0xde2),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xde2,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLRR
theorem wave24RRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLLR
def wave24RRLRLPage0 : Entry := .void
def wave24RRLRLPage1 : Entry := .page
  ⟨⟨0,0x2af8,0xaca7,0x889,0,0x64b7,0,0x3659,0x859a⟩,Move.read,
  (Bits.readTree 7 0x1480b0e5641480b000000e10000000191e0b4cc800000b4cc800000004480927c2f08023d5825ea05ef4c000005ef4c0000022278c350065250c350000000c350033c50004580493e2dd59186a0100491701e000001701e09b940d70430d4020de430cf40000030cf417bba1d02c61a8041c8c4d7c0000004d7c02248c0022c013d61405080155cd7f530c3500831e887780000008778038fc841f28c3500834787587800000758782d41000460023182c4e38c35008351065f980000065f9822d10485d0c350082ee85a540000005a5401ae68004600200b280a2002191acd1b0c3500813b05e598000005e5981ebd04fd30c350083778493e800000493e80fd980046001cfdad0638c3500898b8369900000036990024c80046001b77280fe001e84a826d80249f2cf9b8c35008e998303300000030330000004f548c35009d8e822c480000022c4800000004600124facf080c3500ae640130d000000130d0000004f590c3500b14e0093580000009358000006f4a186a0168d80088d000000088d000000a1c4186a0169fb0054a00000002b7000000008c00030d5014300061a501fb000c35502b300186a504230030d450b4f0061a850cbb00c3505)⟩
def wave24RRLRLPage2 : Entry := .void
def wave24RRLRLList : ℕ → Entry :=
  Bits.lookupD (wave24RRLRLPage2)
    [wave24RRLRLPage0,
     wave24RRLRLPage1]
def wave24RRLRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a007a5c60001000de21)
theorem wave24RRLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x5014,0x6419)] :=
  cover _ wave24RRLRLList wave24RRLRLTree _ (by decide +kernel)
def wave24RRLRRPage0 : Entry := .void
def wave24RRLRRPage1 : Entry := .page
  ⟨⟨1,0,0xab78,0x1c53,0,0x6e4a,0,0x3e3b,0x7309⟩,Move.read,
  (Bits.readTree 7 0xa983894580a9838000007080000001a8f05c5d461a805c5d400000002240493e16760027e309acb181fb00000181fb045270fb144643c344b461a800000061a8019438002280249f16a8b8c350079250c1e6800000c1e684fe105e7c186a00fd621289b000001289b075420008b0055735e3a030d401f4ae218fc00000218fc0d16c1dad861a803e9483b2b8000003b2b8154640022c0118c17e270c35007cf80691200000069120224687df7186a0101510b626000000b626031a90008b00401650142004323582d0186a010324086760000008676007fd084d3186a0116d10758c000000758c000000008c0036ee50144003d095042000493e583a8186a012b4a0639f000000639f00000082fe186a0141150486b000000486b000000008c00249f5826c186a014f3d027a600000027a6000000833f186a0153eb012c600000012c600000085b2186a015e3600e280000000727000000008c00061a50144000c35501fc00186a5036c0030d4509260061a850a9200c3505)⟩
def wave24RRLRRPage2 : Entry := .void
def wave24RRLRRPage3 : Entry := .page
  ⟨⟨0,0x4650,0xa6fd,0x418,0,0x4669,0,0x3ac6,0x877b⟩,Move.read,
  (Bits.readTree 7 0x2397a0760a2397a000001a588a150800000a150800000003100927c2dfb6000001239c30d400000030d401a8aa14a4461a8040dc04f01c000004f01c30f0039768c3500840c88e490000008e490597b07dc5186a0109fd0ea13000000ea13071f208321186a010ada0cb67000000cb6705cb20008c00401650143004323588e9186a010c3b0af86000000af86048e108e78186a0111020a504000000a504046fb0008c0039fb593f2186a0114f8075e300000075e3019670008c0036ee501fc003d095042200493e5983a186a0120d605730000000573000000097ca186a01403803e2c0000003e2c000000008c00249f598a2186a014c7502c090000002c0900000085bd186991524c01ce10000001ce1000000008c00124f5985d186a01514b00f990000000f990000009acf186a0157a400e0500000006c9000000008c00061a50144000c35502b400186a504240030d4509290061a8509df00c3505)⟩
def wave24RRLRRPage4 : Entry := .void
def wave24RRLRRPage5 : Entry := .void
def wave24RRLRRList : ℕ → Entry :=
  Bits.lookupD (wave24RRLRRPage5)
    [wave24RRLRRPage0,
     wave24RRLRRPage1,
     wave24RRLRRPage2,
     wave24RRLRRPage3,
     wave24RRLRRPage4]
def wave24RRLRRTree : Tree 4 :=
  (Bits.readTree 4 0xa10300006006e1b4820000a00dc368006e08453040138007a5c60001000de21)
theorem wave24RRLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x6419,0x781e)] :=
  cover _ wave24RRLRRList wave24RRLRRTree _ (by decide +kernel)
theorem wave24RRLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLRR
theorem wave24RRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x39e9),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x39e9,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRLR
def wave24RRRPage0 : Entry := .page
  ⟨⟨1,0,0xa31b,0xf70,0,0x6c17,0,0x39dd,0x78f1⟩,Move.read,
  (Bits.readTree 7 0x2923c1fe8a2923c000001c20000000246f1616e000001616e00000000890124f85e100000005f280b0ab800000b0ab8000005e80108361db4430d400000030d400c590001140124f8bf810c350084a809ba70000009ba7031bb056ae186a0109370b003000000b0030100a0c42030d4022c5410a460000010a460000000116007a12a028400927cbb88461a804a9281a35c000001a35c000003e000c3500a1060252d000000252d000000004580124fafb0b186a015b8502b150000002b15000000b77e30d402d34a0254a000000254a000001ed5461a80598dc02b040000002b040000020b5186a0170a8008b500000004f4000000008a00030d5014100061a501f8000c35502af00186a5041d0030d4506410061a8507ac00c3505)⟩
def wave24RRRPage1 : Entry := .void
def wave24RRRList : ℕ → Entry :=
  Bits.lookupD (wave24RRRPage1)
    [wave24RRRPage0]
def wave24RRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010039e93)
theorem wave24RRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x781e,0xa028)] :=
  cover _ wave24RRRList wave24RRRTree _ (by decide +kernel)
theorem wave24RR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RRR
theorem wave24R : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x335e),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x335e,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave24RR
theorem wave24 : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0,0xa028)] := by
  refine Covers.join 3 0x5014 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave24L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x3b150,0x493e0),(0x2648,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave24R
end Gale.Soar
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
namespace Tundra
open Bits
open scoped Classical
lemma doneFour : Four := by
  unfold Four
  refine Gale.Soar.Covers.join 1 242000 ?_ ?_
  · rw [show Tree.lower ![(2941,4167),(185000,400100),(9800,16500),(0,41000)] 1 242000 = ![(2941,4167),(185000,242000),(9800,16500),(0,41000)] by
      funext i; fin_cases i <;> rfl]
    exact Gale.Soar.wave14
  · rw [show Tree.upper ![(2941,4167),(185000,400100),(9800,16500),(0,41000)] 1 242000 = ![(2941,4167),(242000,400100),(9800,16500),(0,41000)] by
      funext i; fin_cases i <;> rfl]
    refine Gale.Soar.Covers.join 1 300000 ?_ ?_
    · rw [show Tree.lower ![(2941,4167),(242000,400100),(9800,16500),(0,41000)] 1 300000 = ![(2941,4167),(242000,300000),(9800,16500),(0,41000)] by
        funext i; fin_cases i <;> rfl]
      exact Gale.Soar.wave24
    · rw [show Tree.upper ![(2941,4167),(242000,400100),(9800,16500),(0,41000)] 1 300000 = ![(2941,4167),(300000,400100),(9800,16500),(0,41000)] by
        funext i; fin_cases i <;> rfl]
      exact Gale.Soar.wave34
end Tundra
end Packet617
end Bounty


private lemma gale_suff_to_cert {b : ℕ} {δ z k T Q H m E J P F : ℝ}
    (v : Bounty.Packet617.Bay.Slate.Board δ H m T z Q b)
    (hk1 : 1.85 * z ≤ k) (hk2 : k ≤ 4.001 * z)
    (hE0 : 0 ≤ E) (hET : E ≤ T) (hJ0 : 0 ≤ J) (hP0 : 0 ≤ P) (hF : F ≤ δ)
    (hc0 : 0 ≤ 1 + z - k)
    (hbud : 0.24999 * k + P + (Bounty.Packet617.Bay.Haven.fee δ T Q * E + Bounty.Packet617.Bay.Haven.rate δ z T * J) ≤ z)
    (std : Bounty.Packet617.Gale.Soar.Sufficient δ (k / z) z T Q H m) :
    let c := 1 + z - k
    let e := δ * z * (1.04 + 1.85 * z)
    let γ := δ * (2.05 + T + 1.9 * Q)
    let ν := 2.08 * δ + (2.5 - 1.8 * T) * z * z
    let L := 0.31 * δ * z * Q
    let B := γ * E + ν * J
    ∃ (sw : Bool), (sw = true → b = 5) ∧ ((sw = true → 0.24999 * k + P + B ≤ z - L) →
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
  obtain ⟨H₀, low, τ, Λ, Δ, nτ, uΛ, hΔ, s₀, b₀, n₀, M₀, Y₀, w₀, v₀, tab⟩ := std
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
      (Bounty.Packet617.Bay.Haven.fee δ T Q) (Bounty.Packet617.Bay.Haven.rate δ z T) Q H₀
      (1 + z - k) E J P F H m :=
    ⟨v.pd, by linarith only [v.ud], v.pz.le, pk, uk, ne_e, pg, nv, hc0, uc, by ring, hE0, hET, hJ0, hP0, hbud,
      by linarith only [hF], v.eq.le, low⟩
  have del := Bounty.Packet617.Gale.deliver st tab
  obtain ⟨hgood, hA, hB₀, hpt⟩ := del
  let a := Bounty.Packet617.Bay.menu z k (Bounty.Packet617.Bay.Haven.reach δ z) (Bounty.Packet617.Bay.Haven.fee δ T Q) s₀ b₀ n₀ M₀ Y₀ w₀ v₀
  refine ⟨false, by simp, fun _ => ⟨τ, Λ, Δ, (w₀ * z) ^ 2, a.S, a.B, a.Q, a.L, a.H, a.Y,
    nτ, uΛ, hΔ, hA, hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2.2.1, hgood.2.2.2.2.2.1, hgood.2.2.2.2.2.2.1, ?_⟩⟩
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
  simp only [Bounty.Packet617.Gale.tariff, Bounty.Packet617.Gale.capCost,
    Bounty.Packet617.Strong.Sample.sqFee, Bounty.Packet617.Strong.Sample.boxFee,
    Bounty.Packet617.Bay.menu,
    Bounty.Packet617.Bay.Haven.reach, Bounty.Packet617.Bay.Haven.fee, Bounty.Packet617.Bay.Haven.rate,
    Bounty.Packet617.Bay.Slate.loss,
    Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, sub_zero] at hineq ⊢
  try dsimp only at hineq ⊢
  refine (le_of_eq (by ring)).trans (hineq.trans (le_of_eq (by ring)))

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1_H1_R1.H1 := by
  intro b δ z k T Q H m E J P F hb4 hb5 hb_eq ld ud lz hk1 hk2 nt ut bm mb eq nh pal cap fail
    hE0 hET hJ0 hP0 hF c e γ ν L B hc0 hbud
  subst hb_eq
  have pz : 0 < z := by linarith only [lz]
  have v : Bounty.Packet617.Bay.Slate.Board δ H m T z Q 4 :=
    ⟨⟨ld, ud⟩, pz, nt, ut, by omega, bm, mb, eq, nh, pal, cap⟩
  have bm4 : (4 : ℝ) ≤ m := by exact_mod_cast bm
  have q : 4 * z ≤ Q := (mul_le_mul_of_nonneg_right bm4 pz.le).trans v.mz
  have q1 : 0.392 ≤ Q := by linarith only [q, lz]
  have q0 : 0 ≤ Q := by linarith only [q1]
  have p : 5.25 * z + 2.65 * T ≤ Bounty.Packet617.Glacier.phi δ Q T := by
    have r : 1.3125 ≤ 1.06 + Bounty.Packet617.Glacier.quad δ * Q := by
      linarith only [q1, mul_le_mul_of_nonneg_right (Bounty.Packet617.Glacier.SpanPrice.lw v.toSpan) q0]
    have t : 2.65 ≤ Bounty.Packet617.Glacier.pitch δ + Bounty.Packet617.Glacier.tilt δ * Q + T := by
      unfold Bounty.Packet617.Glacier.pitch
      linarith only [q1, mul_le_mul_of_nonneg_right (Bounty.Packet617.Glacier.SpanPrice.lt v.toSpan) q0, nt, ld]
    unfold Bounty.Packet617.Glacier.phi
    linarith only [q, mul_le_mul_of_nonneg_left r q0, mul_le_mul_of_nonneg_left t nt]
  have fail' : δ * Bounty.Packet617.Glacier.phi δ Q T < m - ((4 : ℕ) : ℝ) := by
    simpa only [Bounty.Packet617.Glacier.phi, Bounty.Packet617.Glacier.quad,
      Bounty.Packet617.Glacier.pitch, Bounty.Packet617.Glacier.tilt] using fail
  have lower : ((4 : ℕ) : ℝ) + δ * (5.25 * z + 2.65 * T) ≤ m := by
    rw [add_comm]
    exact le_sub_iff_add_le.mp ((mul_le_mul_of_nonneg_left p v.pd.le).trans fail'.le)
  have roof : Q ≤ δ * ((4 + T + 0.09) * (4 + T + 0.09) - (4 + 0.09)) := by
    have h := mul_nonneg (sub_nonneg.mpr v.mb)
      (show 0 ≤ ((4 : ℕ) : ℝ) + 0.09 + m + 2 * T - 1 by norm_num at bm4 ⊢; linarith only [bm4, nt, mb])
    norm_num at h ⊢
    linarith only [pal, mul_nonneg v.pd.le h]
  have ut4 : T ≤ 0.41 := by linarith only [cap, lz, q]
  have uz4 : z ≤ 0.165 := by
    by_contra! h
    have uh : T ≤ 0.231 := by linarith only [cap, h, q]
    have w := v.mb
    norm_num at w
    linarith only [h, ud, v.slope, mul_le_mul_of_nonneg_left
      (show m - 1 + 2.34 * T ≤ 3.64 by linarith only [w, uh]) v.pd.le]
  have la : 1.85 ≤ k / z := (le_div_iff₀ pz).mpr hk1
  have ua : k / z ≤ 4.001 := (div_le_iff₀ pz).mpr hk2
  have rd : Bounty.Packet617.Gale.Soar.Ready ⟨4, 0x18b50⟩ δ (k / z) z T := by
    apply Bounty.Packet617.Tundra.doneFour ![δ, k / z, z, T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [ld, ud, nt, ut4, lz, uz4, la, ua]
  have std : Bounty.Packet617.Gale.Soar.Sufficient δ (k / z) z T Q H m := by
    refine Bounty.Packet617.Gale.Soar.sufficient rd ?_ ?_ nh roof ?_ v.pd.le nt (by linarith only [bm4]) mb
    · change H + z * (((4 : ℕ) : ℝ) + δ * (5.25 * z + 2.65 * T)) ≤ Q
      linarith only [eq, mul_le_mul_of_nonneg_right lower pz.le]
    · exact (mul_le_mul_of_nonneg_right bm pz.le).trans v.mz
    norm_num [Bounty.Packet617.Gale.Soar.top]
    linarith only [cap]
  exact gale_suff_to_cert v hk1 hk2 hE0 hET hJ0 hP0 hF hc0 hbud std
