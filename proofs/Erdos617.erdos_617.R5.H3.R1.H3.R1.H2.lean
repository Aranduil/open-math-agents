import OMAReductions.R_Erdos617_erdos_617_R5_H3_R1_H3_R1
import Mathlib

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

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
lemma run_fork {f : Block n → ℕ → Bool} {i : Fin n} {m : ℕ} {lo hi : Tree n} {B : Block n}
    (h1 : lo.run f (lower B i m) = true) (h2 : hi.run f (upper B i m) = true) :
    (Tree.fork i m lo hi).run f B = true := by
  simp only [Tree.run, h1, h2, Bool.and_self]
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

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {δ : ℝ}
namespace Fold
def loss (δ z T γ : ℝ) := z*((0.32*z+1.16*δ)*z+0.017*δ+0.429*γ*T)
def ask (δ z T : ℝ) := δ*(2+T)*(1+z)/((1-δ)*(1-0.4*z))
end Fold
namespace Coast
def speed (d z q : ℝ) := (2-(2.5-0.44*d)*q)*q+(1-0.16*d)*(z^2-q^2)
end Coast
namespace March
def spend (δ z T : ℝ) := (0.32*z+1.16*δ)*z+0.017*δ+0.429*Fold.ask δ z T*T
def den (δ z : ℝ) := (1-δ)*(1-0.4*z)
def askN (z T : ℝ) := (2+T)*(1+z)
def spentN (δ z T : ℝ) :=
  den δ z*((0.32*z+1.16*δ)*z+0.017*δ)+0.429*δ*askN z T*T
end March
namespace Bay.Reef
def fee (δ z T : ℝ) := δ*(1.78+12*z+0.81*T)
def factor (δ z : ℝ) := 2.12*δ+1.18*z*z
end Bay.Reef
namespace Bay
structure Span (δ : ℝ) : Prop where
  large : 0.01428 ≤ δ
  small : 46*δ ≤ 1
lemma Span.top (s : Span δ) : δ ≤ 0.02174 := by linarith only [s.small]
lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.large]
lemma Span.sd (s : Span δ) : δ < 1 := by linarith only [s.top]
def upper (δ z T : ℝ) := if z ≤ 0.0805 then Fold.ask δ z T else Reef.fee δ z T
def limit (δ z T d : ℝ) := if d = 1 then Fold.ask δ z T else upper δ z T
lemma factor_nn (s : Span δ) (z : ℝ) : 0 ≤ Reef.factor δ z := by
  unfold Reef.factor; linarith only [s.pd, sq_nonneg z]
end Bay
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {δ : ℝ}
namespace Mast
open Bits
open Cascade (cv cv_n cv_u)
open March (den askN spentN spend)
def quad (δ : ℝ) := 0.515+8.2*δ
def tilt (δ : ℝ) := 1.52+11.53*δ
def phi (δ Q T : ℝ) := Q*(1.08+quad δ*Q)+T*(2.023+tilt δ*Q+T)
def psi (T : ℝ) := T*(2.023+T)
def floor (δ z T : ℝ) := z*z+δ*(1-2.31*T)*z
def spare (δ z T : ℝ) := δ*(1+2*δ-1.625*T)-floor δ z T
def base (δ z T p : ℝ) := p*3*z*δ+(1-p)*floor δ z T
def wave (z T : ℝ) := 1.78+12*z+0.81*T
def factor (δ z : ℝ) := 2.12*δ+1.18*z*z
def angle (δ z T D F G e ρ C V : ℝ) :=
  let y := z*(D-F)-δ*G*e
  let u := (z+ρ*z*z)*(D*D)+y*D-C*y*y
  let v := e*D-y
  u*(δ*1.08*(D*D)+quad δ*(2*V*(D*D)-δ*u)+δ*tilt δ*(T*D-v)*D) +
    v*(D*D)*(δ*2.023*D+tilt δ*V*D+δ*(2*T*D-v))+(y-z*D)*(D*D*D)
def finalTerm (δ z T e : ℝ) :=
  let D := den δ z
  let y := z*(D-spentN δ z T)-δ*askN z T*e
  let U := (T-e)*D+y
  δ*phi δ (2*z) T*(D*D)-δ*U*(2.023*D+U)+(y-z*D)*D
def rebate (δ z T p : ℝ) :=
  let n := factor δ z
  (2-n)*(δ*1.08+p*quad δ*δ*(4*z-2*z*z)+
    (1-p)*(quad δ*(0.964*floor δ z T-(2*z+z*z)*δ)+δ*tilt δ*(z-2.3*δ)))+
    δ*n*(2.023-1.8*z)-n
def case0 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) 0 0.84 2.9 (base δ z T p)
def case1 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) T 0.84 2.9 (base δ z T p)
def case2 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) 0 1 3.5 (base δ z T p)
def case3 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) T 1 3.5 (base δ z T p)
def case5 (δ z T p : ℝ) :=
  angle δ z T 1 0 (wave z T) T 1 3.5 (base δ z T p)
def check (b : ℕ → ℕ → Block 3 → Bool) (B : Block 3) (i : ℕ) :=
  decide (i%100001 ≤ 100000) && b (i%100001) (i/100001) B
lemma verify (b : ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a c : ℕ, Proves 3 100000 (b a c)
      (fun u => 0 ≤ j (u 0) (u 1) (u 2) (cv a) - cv c * spare (u 0) (u 1) (u 2)))
    {B : Block 3} (t : Tree 3) (ok : t.run (check b) B = true)
    {δ z T : ℝ} (ix : Inside 100000 B ![δ,z,T]) (pos : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j δ z T p := by
  refine Tree.good (P:=fun u => 0 ≤ spare (u 0) (u 1) (u 2) →
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j (u 0) (u 1) (u 2) p) ?_ t ix ok pos
  intro u B i h q g
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨_,cv_n _,cv_u q.1,(mul_nonneg (cv_n _) g).trans (sub_nonneg.mp (r _ _ _ _ h q.2))⟩
def cell2 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 326
  let a0 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 2
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 18 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 100000)
  let a8 := a7.bump b 18
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 500000)
  let a13 := a12.bump b 2
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := a18.times a15
  let a20 := a19.times (IntWord.const 100000)
  let a21 := a20.bump b 2
  let a22 := a17.plus a21
  let a23 := IntWord.const 7
  let a24 := a23.times a18
  let a25 := a24.times a18
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.minus a25
  let a28 := IntWord.const 27
  let a29 := a6.times a28
  let a30 := a29.times a16
  let a31 := IntWord.const 103
  let a32 := IntWord.const 41
  let a33 := a32.times a6
  let a34 := a31.times (IntWord.const 2500)
  let a35 := a34.bump b 18
  let a36 := a35.plus a33
  let a37 := IntWord.const 2
  let a38 := IntWord.const percent
  let a39 := IntWord.const 1
  let a40 := a38.times a39
  let a41 := IntWord.const 3
  let a42 := a40.times a41
  let a43 := a42.times a0
  let a44 := a43.times a6
  let a45 := a7.minus a40
  let a46 := IntWord.const 231
  let a47 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a48 := a46.times a47
  let a49 := a5.times (IntWord.const 10000000)
  let a50 := a49.bump b 1
  let a51 := a50.minus a48
  let a52 := a6.times a51
  let a53 := a52.times a0
  let a54 := a1.times (IntWord.const 10000000)
  let a55 := a54.bump b 18
  let a56 := a55.bump b 1
  let a57 := a53.bump b 2
  let a58 := a56.plus a57
  let a59 := a45.times a58
  let a60 := a44.times (IntWord.const 10000000)
  let a61 := a60.bump b 2
  let a62 := a61.bump b 1
  let a63 := a62.plus a59
  let a64 := a37.times a63
  let a65 := a64.times a16
  let a66 := a6.times a27
  let a67 := a66.times (IntWord.const 5000000)
  let a68 := a67.bump b 1
  let a69 := a65.minus a68
  let a70 := a36.times a69
  let a71 := a30.times (IntWord.const 2000000000000000000000)
  let a72 := a71.bump b 18
  let a73 := a72.bump b 2
  let a74 := a73.bump b 2
  let a75 := a74.bump b 1
  let a76 := a75.plus a70
  let a77 := IntWord.const 38
  let a78 := IntWord.const 1153
  let a79 := a78.times a6
  let a80 := a77.times (IntWord.const 400000)
  let a81 := a80.bump b 18
  let a82 := a81.plus a79
  let a83 := a6.times a82
  let a84 := a47.times a15
  let a85 := IntWord.const 0
  let a86 := a85.times (IntWord.const 5000000000000000)
  let a87 := a86.bump b 18
  let a88 := a87.bump b 2
  let a89 := a88.bump b 2
  let a90 := a89.minus a18
  let a91 := a84.bump b 2
  let a92 := a90.bump b 1
  let a93 := a91.minus a92
  let a94 := a83.times a93
  let a95 := a94.times a15
  let a96 := a95.times (IntWord.const 50000000000)
  let a97 := a96.bump b 2
  let a98 := a76.plus a97
  let a99 := a27.times a98
  let a100 := a90.times a16
  let a101 := IntWord.const 2023
  let a102 := a6.times a101
  let a103 := a102.times a15
  let a104 := a82.times a63
  let a105 := a104.times a15
  let a106 := a103.times (IntWord.const 1000000000000000000000)
  let a107 := a106.bump b 18
  let a108 := a107.bump b 2
  let a109 := a108.bump b 2
  let a110 := a109.bump b 1
  let a111 := a110.plus a105
  let a112 := a37.times a47
  let a113 := a112.times a15
  let a114 := a113.bump b 2
  let a115 := a114.minus a92
  let a116 := a6.times a115
  let a117 := a116.times (IntWord.const 10000000000000000000)
  let a118 := a117.bump b 18
  let a119 := a118.bump b 2
  let a120 := a111.plus a119
  let a121 := a100.times a120
  let a122 := a121.times (IntWord.const 10000)
  let a123 := a122.bump b 2
  let a124 := a99.plus a123
  let a125 := IntWord.const levy
  let a126 := a125.times a39
  let a127 := a37.times a6
  let a128 := a8.plus a127
  let a129 := IntWord.const 13
  let a130 := a129.times a47
  let a131 := a128.times (IntWord.const 8)
  let a132 := a131.bump b 1
  let a133 := a130.bump b 18
  let a134 := a132.minus a133
  let a135 := a6.times a134
  let a136 := a135.times (IntWord.const 1250000)
  let a137 := a136.bump b 2
  let a138 := a137.bump b 2
  let a139 := a58.bump b 18
  let a140 := a138.minus a139
  let a141 := a126.times a140
  let a142 := a141.times (IntWord.const 62500000000000000000000000000000000000000000000000000000000)
  let a143 := a142.bump b 18
  let a144 := a143.bump b 18
  let a145 := a144.bump b 18
  let a146 := a145.bump b 18
  let a147 := a146.bump b 2
  let a148 := a147.bump b 2
  let a149 := a148.bump b 2
  let a150 := a149.bump b 2
  let a151 := a150.bump b 2
  let a152 := a151.bump b 2
  let a153 := a124.minus a152
  IntWord.pass b 126 a153
def cell2_ok (percent levy : ℕ) : Proves 3 100000 (cell2 percent levy) (fun u => 0 ≤ case2 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case2,angle,sub_self,add_zero,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![18,2,1]
  let b := 326
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 100000
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 500000
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := p18.mul p15
  have p20 := p19.scale 100000
  have p21 := p20.lift 1
  have p22 := p17.add p21 (by decide +kernel)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p24 := p23.mul p18
  have p25 := p24.mul p18
  have p26 := p22.scale 2
  have p27 := p26.sub p25 (by decide +kernel)
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p29 := p6.mul p28
  have p30 := p29.mul p16
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p33 := p32.mul p6
  have p34 := p31.scale 2500
  have p35 := p34.lift 0
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p40 := p38.mul p39
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p42 := p40.mul p41
  have p43 := p42.mul p0
  have p44 := p43.mul p6
  have p45 := p7.sub p40 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p47 := hr 2
  have p48 := p46.mul p47
  have p49 := p5.scale 10000000
  have p50 := p49.lift 2
  have p51 := p50.sub p48 (by decide +kernel)
  have p52 := p6.mul p51
  have p53 := p52.mul p0
  have p54 := p1.scale 10000000
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p53.lift 1
  have p58 := p56.add p57 (by decide +kernel)
  have p59 := p45.mul p58
  have p60 := p44.scale 10000000
  have p61 := p60.lift 1
  have p62 := p61.lift 2
  have p63 := p62.add p59 (by decide +kernel)
  have p64 := p37.mul p63
  have p65 := p64.mul p16
  have p66 := p6.mul p27
  have p67 := p66.scale 5000000
  have p68 := p67.lift 2
  have p69 := p65.sub p68 (by decide +kernel)
  have p70 := p36.mul p69
  have p71 := p30.scale 2000000000000000000000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 2
  have p76 := p75.add p70 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p79 := p78.mul p6
  have p80 := p77.scale 400000
  have p81 := p80.lift 0
  have p82 := p81.add p79 (by decide +kernel)
  have p83 := p6.mul p82
  have p84 := p47.mul p15
  have p85 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p86 := p85.scale 5000000000000000
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 1
  have p90 := p89.sub p18 (by decide +kernel)
  have p91 := p84.lift 1
  have p92 := p90.lift 2
  have p93 := p91.sub p92 (by decide +kernel)
  have p94 := p83.mul p93
  have p95 := p94.mul p15
  have p96 := p95.scale 50000000000
  have p97 := p96.lift 1
  have p98 := p76.add p97 (by decide +kernel)
  have p99 := p27.mul p98
  have p100 := p90.mul p16
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p102 := p6.mul p101
  have p103 := p102.mul p15
  have p104 := p82.mul p63
  have p105 := p104.mul p15
  have p106 := p103.scale 1000000000000000000000
  have p107 := p106.lift 0
  have p108 := p107.lift 1
  have p109 := p108.lift 1
  have p110 := p109.lift 2
  have p111 := p110.add p105 (by decide +kernel)
  have p112 := p37.mul p47
  have p113 := p112.mul p15
  have p114 := p113.lift 1
  have p115 := p114.sub p92 (by decide +kernel)
  have p116 := p6.mul p115
  have p117 := p116.scale 10000000000000000000
  have p118 := p117.lift 0
  have p119 := p118.lift 1
  have p120 := p111.add p119 (by decide +kernel)
  have p121 := p100.mul p120
  have p122 := p121.scale 10000
  have p123 := p122.lift 1
  have p124 := p99.add p123 (by decide +kernel)
  have p125 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p126 := p125.mul p39
  have p127 := p37.mul p6
  have p128 := p8.add p127 (by decide +kernel)
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p130 := p129.mul p47
  have p131 := p128.scale 8
  have p132 := p131.lift 2
  have p133 := p130.lift 0
  have p134 := p132.sub p133 (by decide +kernel)
  have p135 := p6.mul p134
  have p136 := p135.scale 1250000
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p58.lift 0
  have p140 := p138.sub p139 (by decide +kernel)
  have p141 := p126.mul p140
  have p142 := p141.scale 62500000000000000000000000000000000000000000000000000000000
  have p143 := p142.lift 0
  have p144 := p143.lift 0
  have p145 := p144.lift 0
  have p146 := p145.lift 0
  have p147 := p146.lift 1
  have p148 := p147.lift 1
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 1
  have p152 := p151.lift 1
  have p153 := p124.sub p152 (by decide +kernel)
  refine p153.yes (m:=126) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def tree2 : Tree 3 :=
  (.leaf 0)
def pass2 : tree2.run (check cell2) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel
theorem result2 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case2 δ z T p :=
  verify cell2 case2 cell2_ok _ pass2 hx sp
def cell3 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 379
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 9
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 81 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 100000)
  let a8 := a7.bump b 81
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 500000)
  let a13 := a12.bump b 9
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := IntWord.const 2
  let a20 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a21 := a19.times (IntWord.const 100000)
  let a22 := a21.bump b 1
  let a23 := a22.plus a20
  let a24 := a7.bump b 9
  let a25 := a24.plus a0
  let a26 := a23.times a25
  let a27 := a6.times a26
  let a28 := a27.times a20
  let a29 := a18.times (IntWord.const 20000)
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a28.bump b 9
  let a33 := a31.minus a32
  let a34 := a33.times a15
  let a35 := a17.bump b 1
  let a36 := a35.bump b 1
  let a37 := a34.times (IntWord.const 5)
  let a38 := a37.bump b 9
  let a39 := a36.plus a38
  let a40 := IntWord.const 7
  let a41 := a40.times a33
  let a42 := a41.times a33
  let a43 := a39.times (IntWord.const 800000000)
  let a44 := a43.bump b 1
  let a45 := a44.bump b 1
  let a46 := a45.minus a42
  let a47 := IntWord.const 27
  let a48 := a6.times a47
  let a49 := a48.times a16
  let a50 := IntWord.const 103
  let a51 := IntWord.const 41
  let a52 := a51.times a6
  let a53 := a50.times (IntWord.const 2500)
  let a54 := a53.bump b 81
  let a55 := a54.plus a52
  let a56 := IntWord.const percent
  let a57 := IntWord.const 1
  let a58 := a56.times a57
  let a59 := IntWord.const 3
  let a60 := a58.times a59
  let a61 := a60.times a0
  let a62 := a61.times a6
  let a63 := a7.minus a58
  let a64 := IntWord.const 231
  let a65 := a64.times a20
  let a66 := a5.times (IntWord.const 10000000)
  let a67 := a66.bump b 1
  let a68 := a67.minus a65
  let a69 := a6.times a68
  let a70 := a69.times a0
  let a71 := a1.times (IntWord.const 10000000)
  let a72 := a71.bump b 81
  let a73 := a72.bump b 1
  let a74 := a70.bump b 9
  let a75 := a73.plus a74
  let a76 := a63.times a75
  let a77 := a62.times (IntWord.const 10000000)
  let a78 := a77.bump b 9
  let a79 := a78.bump b 1
  let a80 := a79.plus a76
  let a81 := a19.times a80
  let a82 := a81.times a16
  let a83 := a6.times a46
  let a84 := a82.times (IntWord.const 80)
  let a85 := a84.bump b 1
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a87.minus a83
  let a89 := a55.times a88
  let a90 := a49.times (IntWord.const 160000000000000000000000)
  let a91 := a90.bump b 81
  let a92 := a91.bump b 9
  let a93 := a92.bump b 9
  let a94 := a93.bump b 1
  let a95 := a94.bump b 1
  let a96 := a95.bump b 1
  let a97 := a96.bump b 1
  let a98 := a97.plus a89
  let a99 := IntWord.const 38
  let a100 := IntWord.const 1153
  let a101 := a100.times a6
  let a102 := a99.times (IntWord.const 400000)
  let a103 := a102.bump b 81
  let a104 := a103.plus a101
  let a105 := a6.times a104
  let a106 := a20.times a15
  let a107 := a106.times (IntWord.const 20000)
  let a108 := a107.bump b 9
  let a109 := a108.bump b 1
  let a110 := a109.minus a33
  let a111 := a109.minus a110
  let a112 := a105.times a111
  let a113 := a112.times a15
  let a114 := a113.times (IntWord.const 200000000)
  let a115 := a114.bump b 9
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a98.plus a117
  let a119 := a46.times a118
  let a120 := a110.times a16
  let a121 := IntWord.const 2023
  let a122 := a6.times a121
  let a123 := a122.times a15
  let a124 := a104.times a80
  let a125 := a124.times a15
  let a126 := a123.times (IntWord.const 1000000000000000000000)
  let a127 := a126.bump b 81
  let a128 := a127.bump b 9
  let a129 := a128.bump b 9
  let a130 := a129.bump b 1
  let a131 := a130.plus a125
  let a132 := a19.times a20
  let a133 := a132.times a15
  let a134 := a133.times (IntWord.const 20000)
  let a135 := a134.bump b 9
  let a136 := a135.bump b 1
  let a137 := a136.minus a110
  let a138 := a6.times a137
  let a139 := a131.bump b 1
  let a140 := a138.times (IntWord.const 500000000000000)
  let a141 := a140.bump b 81
  let a142 := a141.bump b 9
  let a143 := a139.plus a142
  let a144 := a120.times a143
  let a145 := a144.times (IntWord.const 16000000000)
  let a146 := a145.bump b 9
  let a147 := a146.bump b 1
  let a148 := a147.bump b 1
  let a149 := a148.bump b 1
  let a150 := a149.bump b 1
  let a151 := a119.plus a150
  let a152 := a33.minus a31
  let a153 := a16.times a15
  let a154 := a152.times a153
  let a155 := a154.times (IntWord.const 1600000000000000000000000000000000000000)
  let a156 := a155.bump b 81
  let a157 := a156.bump b 81
  let a158 := a157.bump b 9
  let a159 := a158.bump b 9
  let a160 := a159.bump b 9
  let a161 := a160.bump b 1
  let a162 := a161.bump b 1
  let a163 := a162.bump b 1
  let a164 := a163.bump b 1
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a151.plus a166
  let a168 := IntWord.const levy
  let a169 := a168.times a57
  let a170 := a19.times a6
  let a171 := a8.plus a170
  let a172 := IntWord.const 13
  let a173 := a172.times a20
  let a174 := a171.times (IntWord.const 8)
  let a175 := a174.bump b 1
  let a176 := a173.bump b 81
  let a177 := a175.minus a176
  let a178 := a6.times a177
  let a179 := a178.times (IntWord.const 1250000)
  let a180 := a179.bump b 9
  let a181 := a180.bump b 9
  let a182 := a75.bump b 81
  let a183 := a181.minus a182
  let a184 := a169.times a183
  let a185 := a184.times (IntWord.const 2000000000000000000000000000000000000000000000000000000000000000000000)
  let a186 := a185.bump b 81
  let a187 := a186.bump b 81
  let a188 := a187.bump b 81
  let a189 := a188.bump b 81
  let a190 := a189.bump b 9
  let a191 := a190.bump b 9
  let a192 := a191.bump b 9
  let a193 := a192.bump b 9
  let a194 := a193.bump b 9
  let a195 := a194.bump b 9
  let a196 := a195.bump b 1
  let a197 := a196.bump b 1
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a200.bump b 1
  let a202 := a201.bump b 1
  let a203 := a167.minus a202
  IntWord.pass b 567 a203
def cell3_ok (percent levy : ℕ) : Proves 3 100000 (cell3 percent levy) (fun u => 0 ≤ case3 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case3,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![81,9,1]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 100000
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 500000
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p20 := hr 2
  have p21 := p19.scale 100000
  have p22 := p21.lift 2
  have p23 := p22.add p20 (by decide +kernel)
  have p24 := p7.lift 1
  have p25 := p24.add p0 (by decide +kernel)
  have p26 := p23.mul p25
  have p27 := p6.mul p26
  have p28 := p27.mul p20
  have p29 := p18.scale 20000
  have p30 := p29.lift 2
  have p31 := p30.lift 2
  have p32 := p28.lift 1
  have p33 := p31.sub p32 (by decide +kernel)
  have p34 := p33.mul p15
  have p35 := p17.lift 2
  have p36 := p35.lift 2
  have p37 := p34.scale 5
  have p38 := p37.lift 1
  have p39 := p36.add p38 (by decide +kernel)
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p41 := p40.mul p33
  have p42 := p41.mul p33
  have p43 := p39.scale 800000000
  have p44 := p43.lift 2
  have p45 := p44.lift 2
  have p46 := p45.sub p42 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p48 := p6.mul p47
  have p49 := p48.mul p16
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p52 := p51.mul p6
  have p53 := p50.scale 2500
  have p54 := p53.lift 0
  have p55 := p54.add p52 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p58 := p56.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p60 := p58.mul p59
  have p61 := p60.mul p0
  have p62 := p61.mul p6
  have p63 := p7.sub p58 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p65 := p64.mul p20
  have p66 := p5.scale 10000000
  have p67 := p66.lift 2
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := p6.mul p68
  have p70 := p69.mul p0
  have p71 := p1.scale 10000000
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p70.lift 1
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := p63.mul p75
  have p77 := p62.scale 10000000
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.add p76 (by decide +kernel)
  have p81 := p19.mul p80
  have p82 := p81.mul p16
  have p83 := p6.mul p46
  have p84 := p82.scale 80
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 2
  have p88 := p87.sub p83 (by decide +kernel)
  have p89 := p55.mul p88
  have p90 := p49.scale 160000000000000000000000
  have p91 := p90.lift 0
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 2
  have p98 := p97.add p89 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p101 := p100.mul p6
  have p102 := p99.scale 400000
  have p103 := p102.lift 0
  have p104 := p103.add p101 (by decide +kernel)
  have p105 := p6.mul p104
  have p106 := p20.mul p15
  have p107 := p106.scale 20000
  have p108 := p107.lift 1
  have p109 := p108.lift 2
  have p110 := p109.sub p33 (by decide +kernel)
  have p111 := p109.sub p110 (by decide +kernel)
  have p112 := p105.mul p111
  have p113 := p112.mul p15
  have p114 := p113.scale 200000000
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p98.add p117 (by decide +kernel)
  have p119 := p46.mul p118
  have p120 := p110.mul p16
  have p121 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p122 := p6.mul p121
  have p123 := p122.mul p15
  have p124 := p104.mul p80
  have p125 := p124.mul p15
  have p126 := p123.scale 1000000000000000000000
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 1
  have p130 := p129.lift 2
  have p131 := p130.add p125 (by decide +kernel)
  have p132 := p19.mul p20
  have p133 := p132.mul p15
  have p134 := p133.scale 20000
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.sub p110 (by decide +kernel)
  have p138 := p6.mul p137
  have p139 := p131.lift 2
  have p140 := p138.scale 500000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p139.add p142 (by decide +kernel)
  have p144 := p120.mul p143
  have p145 := p144.scale 16000000000
  have p146 := p145.lift 1
  have p147 := p146.lift 2
  have p148 := p147.lift 2
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p119.add p150 (by decide +kernel)
  have p152 := p33.sub p31 (by decide +kernel)
  have p153 := p16.mul p15
  have p154 := p152.mul p153
  have p155 := p154.scale 1600000000000000000000000000000000000000
  have p156 := p155.lift 0
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p151.add p166 (by decide +kernel)
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p169 := p168.mul p57
  have p170 := p19.mul p6
  have p171 := p8.add p170 (by decide +kernel)
  have p172 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p173 := p172.mul p20
  have p174 := p171.scale 8
  have p175 := p174.lift 2
  have p176 := p173.lift 0
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p6.mul p177
  have p179 := p178.scale 1250000
  have p180 := p179.lift 1
  have p181 := p180.lift 1
  have p182 := p75.lift 0
  have p183 := p181.sub p182 (by decide +kernel)
  have p184 := p169.mul p183
  have p185 := p184.scale 2000000000000000000000000000000000000000000000000000000000000000000000
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 0
  have p189 := p188.lift 0
  have p190 := p189.lift 1
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 1
  have p195 := p194.lift 1
  have p196 := p195.lift 2
  have p197 := p196.lift 2
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p200.lift 2
  have p202 := p201.lift 2
  have p203 := p167.sub p202 (by decide +kernel)
  refine p203.yes (m:=567) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=81) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def tree3 : Tree 3 :=
  (.leaf 100000)
def pass3 : tree3.run (check cell3) ![(1428,2174),(0,8050),(0,62000)] = true := by
  decide +kernel
theorem result3 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,8050),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case3 δ z T p :=
  verify cell3 case3 cell3_ok _ pass3 hx sp
def cell5 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 337
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 9
  let a4 := a3.plus a1
  let a5 := IntWord.aff b 45 (B 0).1 (B 0).2
  let a6 := IntWord.const 89
  let a7 := IntWord.const 12
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 2000)
  let a10 := a9.bump b 9
  let a11 := a10.plus a8
  let a12 := IntWord.const 81
  let a13 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a14 := a12.times a13
  let a15 := a11.times (IntWord.const 100)
  let a16 := a15.bump b 1
  let a17 := a14.bump b 9
  let a18 := a16.plus a17
  let a19 := a5.times a18
  let a20 := a19.times a13
  let a21 := a0.times (IntWord.const 1000000000000)
  let a22 := a21.bump b 45
  let a23 := a22.bump b 1
  let a24 := a23.bump b 1
  let a25 := a24.minus a20
  let a26 := a4.times (IntWord.const 10000000)
  let a27 := a26.bump b 45
  let a28 := a27.bump b 1
  let a29 := a28.bump b 1
  let a30 := a25.bump b 9
  let a31 := a29.plus a30
  let a32 := IntWord.const 7
  let a33 := a32.times a25
  let a34 := a33.times a25
  let a35 := a31.times (IntWord.const 200000000000000000)
  let a36 := a35.bump b 45
  let a37 := a36.bump b 1
  let a38 := a37.bump b 1
  let a39 := a38.minus a34
  let a40 := IntWord.const 27
  let a41 := a5.times a40
  let a42 := IntWord.const 103
  let a43 := IntWord.const 41
  let a44 := a43.times a5
  let a45 := a42.times (IntWord.const 2500)
  let a46 := a45.bump b 45
  let a47 := a46.plus a44
  let a48 := IntWord.const 2
  let a49 := IntWord.const percent
  let a50 := IntWord.const 1
  let a51 := a49.times a50
  let a52 := IntWord.const 3
  let a53 := a51.times a52
  let a54 := a53.times a0
  let a55 := a54.times a5
  let a56 := IntWord.const 1
  let a57 := a56.times (IntWord.const 100000)
  let a58 := a57.minus a51
  let a59 := IntWord.const 231
  let a60 := a59.times a13
  let a61 := a56.times (IntWord.const 10000000)
  let a62 := a61.bump b 1
  let a63 := a62.minus a60
  let a64 := a5.times a63
  let a65 := a64.times a0
  let a66 := a1.times (IntWord.const 10000000)
  let a67 := a66.bump b 45
  let a68 := a67.bump b 1
  let a69 := a65.bump b 9
  let a70 := a68.plus a69
  let a71 := a58.times a70
  let a72 := a55.times (IntWord.const 10000000)
  let a73 := a72.bump b 9
  let a74 := a73.bump b 1
  let a75 := a74.plus a71
  let a76 := a48.times a75
  let a77 := a5.times a39
  let a78 := a76.times (IntWord.const 200000000000000000)
  let a79 := a78.bump b 45
  let a80 := a79.bump b 45
  let a81 := a80.bump b 1
  let a82 := a81.bump b 1
  let a83 := a82.bump b 1
  let a84 := a83.minus a77
  let a85 := a47.times a84
  let a86 := a41.times (IntWord.const 400000000000000000000000000000000000000)
  let a87 := a86.bump b 45
  let a88 := a87.bump b 45
  let a89 := a88.bump b 45
  let a90 := a89.bump b 9
  let a91 := a90.bump b 9
  let a92 := a91.bump b 1
  let a93 := a92.bump b 1
  let a94 := a93.bump b 1
  let a95 := a94.bump b 1
  let a96 := a95.plus a85
  let a97 := IntWord.const 38
  let a98 := IntWord.const 1153
  let a99 := a98.times a5
  let a100 := a97.times (IntWord.const 400000)
  let a101 := a100.bump b 45
  let a102 := a101.plus a99
  let a103 := a5.times a102
  let a104 := a13.times (IntWord.const 1000000000000)
  let a105 := a104.bump b 45
  let a106 := a105.bump b 9
  let a107 := a106.bump b 1
  let a108 := a107.minus a25
  let a109 := a107.minus a108
  let a110 := a103.times a109
  let a111 := a110.times (IntWord.const 10000000000000000)
  let a112 := a111.bump b 45
  let a113 := a112.bump b 9
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a96.plus a115
  let a117 := a39.times a116
  let a118 := IntWord.const 2023
  let a119 := a5.times a118
  let a120 := a102.times a75
  let a121 := a119.times (IntWord.const 1000000000000000000000)
  let a122 := a121.bump b 45
  let a123 := a122.bump b 9
  let a124 := a123.bump b 9
  let a125 := a124.bump b 1
  let a126 := a125.plus a120
  let a127 := a48.times a13
  let a128 := a127.times (IntWord.const 1000000000000)
  let a129 := a128.bump b 45
  let a130 := a129.bump b 9
  let a131 := a130.bump b 1
  let a132 := a131.minus a108
  let a133 := a5.times a132
  let a134 := a126.bump b 1
  let a135 := a133.times (IntWord.const 10000000)
  let a136 := a135.bump b 9
  let a137 := a134.plus a136
  let a138 := a108.times a137
  let a139 := a138.times (IntWord.const 2000000000000000000000000000000000)
  let a140 := a139.bump b 45
  let a141 := a140.bump b 45
  let a142 := a141.bump b 45
  let a143 := a142.bump b 9
  let a144 := a143.bump b 1
  let a145 := a144.bump b 1
  let a146 := a145.bump b 1
  let a147 := a146.bump b 1
  let a148 := a117.plus a147
  let a149 := a25.minus a24
  let a150 := a149.times (IntWord.const 200000000000000000000000000000000000000000000000000000000000000)
  let a151 := a150.bump b 45
  let a152 := a151.bump b 45
  let a153 := a152.bump b 45
  let a154 := a153.bump b 45
  let a155 := a154.bump b 45
  let a156 := a155.bump b 9
  let a157 := a156.bump b 9
  let a158 := a157.bump b 9
  let a159 := a158.bump b 1
  let a160 := a159.bump b 1
  let a161 := a160.bump b 1
  let a162 := a161.bump b 1
  let a163 := a162.bump b 1
  let a164 := a163.bump b 1
  let a165 := a148.plus a164
  let a166 := IntWord.const levy
  let a167 := a166.times a50
  let a168 := a48.times a5
  let a169 := a57.bump b 45
  let a170 := a169.plus a168
  let a171 := IntWord.const 13
  let a172 := a171.times a13
  let a173 := a170.times (IntWord.const 8)
  let a174 := a173.bump b 1
  let a175 := a172.bump b 45
  let a176 := a174.minus a175
  let a177 := a5.times a176
  let a178 := a177.times (IntWord.const 1250000)
  let a179 := a178.bump b 9
  let a180 := a179.bump b 9
  let a181 := a70.bump b 45
  let a182 := a180.minus a181
  let a183 := a167.times a182
  let a184 := a183.times (IntWord.const 2000000000000000000000000000000000000000000000000000000000)
  let a185 := a184.bump b 45
  let a186 := a185.bump b 45
  let a187 := a186.bump b 45
  let a188 := a187.bump b 45
  let a189 := a188.bump b 9
  let a190 := a189.bump b 9
  let a191 := a190.bump b 1
  let a192 := a191.bump b 1
  let a193 := a192.bump b 1
  let a194 := a193.bump b 1
  let a195 := a194.bump b 1
  let a196 := a195.bump b 1
  let a197 := a196.bump b 1
  let a198 := a165.minus a197
  IntWord.pass b 315 a198
def cell5_ok (percent levy : ℕ) : Proves 3 100000 (cell5 percent levy) (fun u => 0 ≤ case5 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case5,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![45,9,1]
  let b := 337
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := hr 0
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 89 50 1.78 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 12 1 12 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 2000
  have p10 := p9.lift 1
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 81 100 0.81 (by norm_num)
  have p13 := hr 2
  have p14 := p12.mul p13
  have p15 := p11.scale 100
  have p16 := p15.lift 2
  have p17 := p14.lift 1
  have p18 := p16.add p17 (by decide +kernel)
  have p19 := p5.mul p18
  have p20 := p19.mul p13
  have p21 := p0.scale 1000000000000
  have p22 := p21.lift 0
  have p23 := p22.lift 2
  have p24 := p23.lift 2
  have p25 := p24.sub p20 (by decide +kernel)
  have p26 := p4.scale 10000000
  have p27 := p26.lift 0
  have p28 := p27.lift 2
  have p29 := p28.lift 2
  have p30 := p25.lift 1
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p33 := p32.mul p25
  have p34 := p33.mul p25
  have p35 := p31.scale 200000000000000000
  have p36 := p35.lift 0
  have p37 := p36.lift 2
  have p38 := p37.lift 2
  have p39 := p38.sub p34 (by decide +kernel)
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p41 := p5.mul p40
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p43 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p44 := p43.mul p5
  have p45 := p42.scale 2500
  have p46 := p45.lift 0
  have p47 := p46.add p44 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p51 := p49.mul p50
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p53 := p51.mul p52
  have p54 := p53.mul p0
  have p55 := p54.mul p5
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p57 := p56.scale 100000
  have p58 := p57.sub p51 (by decide +kernel)
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p60 := p59.mul p13
  have p61 := p56.scale 10000000
  have p62 := p61.lift 2
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := p5.mul p63
  have p65 := p64.mul p0
  have p66 := p1.scale 10000000
  have p67 := p66.lift 0
  have p68 := p67.lift 2
  have p69 := p65.lift 1
  have p70 := p68.add p69 (by decide +kernel)
  have p71 := p58.mul p70
  have p72 := p55.scale 10000000
  have p73 := p72.lift 1
  have p74 := p73.lift 2
  have p75 := p74.add p71 (by decide +kernel)
  have p76 := p48.mul p75
  have p77 := p5.mul p39
  have p78 := p76.scale 200000000000000000
  have p79 := p78.lift 0
  have p80 := p79.lift 0
  have p81 := p80.lift 2
  have p82 := p81.lift 2
  have p83 := p82.lift 2
  have p84 := p83.sub p77 (by decide +kernel)
  have p85 := p47.mul p84
  have p86 := p41.scale 400000000000000000000000000000000000000
  have p87 := p86.lift 0
  have p88 := p87.lift 0
  have p89 := p88.lift 0
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.add p85 (by decide +kernel)
  have p97 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p99 := p98.mul p5
  have p100 := p97.scale 400000
  have p101 := p100.lift 0
  have p102 := p101.add p99 (by decide +kernel)
  have p103 := p5.mul p102
  have p104 := p13.scale 1000000000000
  have p105 := p104.lift 0
  have p106 := p105.lift 1
  have p107 := p106.lift 2
  have p108 := p107.sub p25 (by decide +kernel)
  have p109 := p107.sub p108 (by decide +kernel)
  have p110 := p103.mul p109
  have p111 := p110.scale 10000000000000000
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 2
  have p115 := p114.lift 2
  have p116 := p96.add p115 (by decide +kernel)
  have p117 := p39.mul p116
  have p118 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p119 := p5.mul p118
  have p120 := p102.mul p75
  have p121 := p119.scale 1000000000000000000000
  have p122 := p121.lift 0
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p125.add p120 (by decide +kernel)
  have p127 := p48.mul p13
  have p128 := p127.scale 1000000000000
  have p129 := p128.lift 0
  have p130 := p129.lift 1
  have p131 := p130.lift 2
  have p132 := p131.sub p108 (by decide +kernel)
  have p133 := p5.mul p132
  have p134 := p126.lift 2
  have p135 := p133.scale 10000000
  have p136 := p135.lift 1
  have p137 := p134.add p136 (by decide +kernel)
  have p138 := p108.mul p137
  have p139 := p138.scale 2000000000000000000000000000000000
  have p140 := p139.lift 0
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 1
  have p144 := p143.lift 2
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p146.lift 2
  have p148 := p117.add p147 (by decide +kernel)
  have p149 := p25.sub p24 (by decide +kernel)
  have p150 := p149.scale 200000000000000000000000000000000000000000000000000000000000000
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 0
  have p154 := p153.lift 0
  have p155 := p154.lift 0
  have p156 := p155.lift 1
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p158.lift 2
  have p160 := p159.lift 2
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p148.add p164 (by decide +kernel)
  have p166 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p167 := p166.mul p50
  have p168 := p48.mul p5
  have p169 := p57.lift 0
  have p170 := p169.add p168 (by decide +kernel)
  have p171 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p172 := p171.mul p13
  have p173 := p170.scale 8
  have p174 := p173.lift 2
  have p175 := p172.lift 0
  have p176 := p174.sub p175 (by decide +kernel)
  have p177 := p5.mul p176
  have p178 := p177.scale 1250000
  have p179 := p178.lift 1
  have p180 := p179.lift 1
  have p181 := p70.lift 0
  have p182 := p180.sub p181 (by decide +kernel)
  have p183 := p167.mul p182
  have p184 := p183.scale 2000000000000000000000000000000000000000000000000000000000
  have p185 := p184.lift 0
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 0
  have p189 := p188.lift 1
  have p190 := p189.lift 1
  have p191 := p190.lift 2
  have p192 := p191.lift 2
  have p193 := p192.lift 2
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p196.lift 2
  have p198 := p165.sub p197 (by decide +kernel)
  refine p198.yes (m:=315) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def tree5 : Tree 3 :=
  (Bits.readTree 1 0x32054dc8000010079183)
def pass5 : tree5.run (check cell5) ![(1428,2174),(8050,14400),(0,62000)] = true := by
  decide +kernel
theorem result5 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(8050,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case5 δ z T p :=
  verify cell5 case5 cell5_ok _ pass5 hx sp
def cell6 (B : Block 3) : Bool :=
  let b := 395
  let a0 := IntWord.aff b 45 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 5 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 27
  let a6 := IntWord.const 103
  let a7 := IntWord.const 41
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 2500)
  let a10 := a9.bump b 45
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 200000000000000)
  let a14 := a13.bump b 45
  let a15 := a14.bump b 45
  let a16 := a15.bump b 5
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 2023
  let a21 := IntWord.const 38
  let a22 := IntWord.const 1153
  let a23 := a22.times a0
  let a24 := a21.times (IntWord.const 400000)
  let a25 := a24.bump b 45
  let a26 := a25.plus a23
  let a27 := a26.times a4
  let a28 := a20.times (IntWord.const 100000000000000)
  let a29 := a28.bump b 45
  let a30 := a29.bump b 45
  let a31 := a30.bump b 5
  let a32 := a31.plus a27
  let a33 := a32.bump b 1
  let a34 := a19.times (IntWord.const 1000000000000)
  let a35 := a34.bump b 45
  let a36 := a35.bump b 45
  let a37 := a36.bump b 5
  let a38 := a33.plus a37
  let a39 := a19.times a38
  let a40 := a18.bump b 1
  let a41 := a40.bump b 1
  let a42 := a39.times (IntWord.const 5000)
  let a43 := a42.bump b 45
  let a44 := a43.bump b 5
  let a45 := a41.plus a44
  let a46 := a0.times a45
  let a47 := IntWord.const 1
  let a48 := a47.times (IntWord.const 100000)
  let a49 := a48.bump b 45
  let a50 := a49.minus a0
  let a51 := IntWord.const 2
  let a52 := a51.times a3
  let a53 := a47.times (IntWord.const 50000000000)
  let a54 := a53.bump b 45
  let a55 := a54.bump b 5
  let a56 := a55.minus a52
  let a57 := a50.times a56
  let a58 := a57.times a57
  let a59 := a46.times a58
  let a60 := a19.times a57
  let a61 := IntWord.const 8
  let a62 := a61.times a3
  let a63 := IntWord.const 29
  let a64 := a63.times a0
  let a65 := a64.times (IntWord.const 100000)
  let a66 := a65.bump b 5
  let a67 := a62.plus a66
  let a68 := a67.times a3
  let a69 := IntWord.const 17
  let a70 := a69.times a0
  let a71 := a70.times (IntWord.const 25000000000000)
  let a72 := a71.bump b 45
  let a73 := a72.bump b 5
  let a74 := a73.bump b 5
  let a75 := a68.plus a74
  let a76 := a57.times a75
  let a77 := IntWord.const 429
  let a78 := a77.times a0
  let a79 := a1.times (IntWord.const 100000)
  let a80 := a79.bump b 1
  let a81 := a80.plus a19
  let a82 := a47.times (IntWord.const 10000000000)
  let a83 := a82.bump b 45
  let a84 := a83.bump b 5
  let a85 := a84.plus a3
  let a86 := a81.times a85
  let a87 := a78.times a86
  let a88 := a87.times a19
  let a89 := a76.bump b 1
  let a90 := a89.bump b 1
  let a91 := a88.times (IntWord.const 1250000000)
  let a92 := a91.bump b 45
  let a93 := a92.bump b 45
  let a94 := a93.bump b 5
  let a95 := a94.bump b 5
  let a96 := a90.plus a95
  let a97 := a57.times (IntWord.const 2500000000000000000000)
  let a98 := a97.bump b 45
  let a99 := a98.bump b 45
  let a100 := a99.bump b 5
  let a101 := a100.bump b 5
  let a102 := a101.bump b 1
  let a103 := a102.bump b 1
  let a104 := a103.minus a96
  let a105 := a3.times a104
  let a106 := a60.times (IntWord.const 250000000000000000000000000)
  let a107 := a106.bump b 45
  let a108 := a107.bump b 45
  let a109 := a108.bump b 45
  let a110 := a109.bump b 5
  let a111 := a110.bump b 5
  let a112 := a111.bump b 5
  let a113 := a112.bump b 1
  let a114 := a113.plus a105
  let a115 := a0.times a114
  let a116 := a20.times a57
  let a117 := a116.times (IntWord.const 25000000000000000000000000000)
  let a118 := a117.bump b 45
  let a119 := a118.bump b 45
  let a120 := a119.bump b 45
  let a121 := a120.bump b 5
  let a122 := a121.bump b 5
  let a123 := a122.bump b 5
  let a124 := a123.bump b 1
  let a125 := a124.bump b 1
  let a126 := a125.plus a114
  let a127 := a115.times a126
  let a128 := a59.times (IntWord.const 12500000000000000000000000000000000000)
  let a129 := a128.bump b 45
  let a130 := a129.bump b 45
  let a131 := a130.bump b 45
  let a132 := a131.bump b 5
  let a133 := a132.bump b 5
  let a134 := a133.bump b 5
  let a135 := a134.bump b 5
  let a136 := a135.bump b 1
  let a137 := a136.bump b 1
  let a138 := a137.minus a127
  let a139 := a3.times a57
  let a140 := a139.times (IntWord.const 2500000000000000000000)
  let a141 := a140.bump b 45
  let a142 := a141.bump b 45
  let a143 := a142.bump b 5
  let a144 := a143.bump b 5
  let a145 := a144.bump b 1
  let a146 := a145.bump b 1
  let a147 := a105.minus a146
  let a148 := a147.times a57
  let a149 := a148.times (IntWord.const 2500000000000000000000000000000000000)
  let a150 := a149.bump b 45
  let a151 := a150.bump b 45
  let a152 := a151.bump b 45
  let a153 := a152.bump b 45
  let a154 := a153.bump b 5
  let a155 := a154.bump b 5
  let a156 := a155.bump b 5
  let a157 := a156.bump b 1
  let a158 := a157.bump b 1
  let a159 := a138.plus a158
  IntWord.pass b 540 a159
def cell6_ok : Proves 3 100000 cell6 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) 0) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![45,5,1]
  let b := 395
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 2500
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 200000000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p23 := p22.mul p0
  have p24 := p21.scale 400000
  have p25 := p24.lift 0
  have p26 := p25.add p23 (by decide +kernel)
  have p27 := p26.mul p4
  have p28 := p20.scale 100000000000000
  have p29 := p28.lift 0
  have p30 := p29.lift 0
  have p31 := p30.lift 1
  have p32 := p31.add p27 (by decide +kernel)
  have p33 := p32.lift 2
  have p34 := p19.scale 1000000000000
  have p35 := p34.lift 0
  have p36 := p35.lift 0
  have p37 := p36.lift 1
  have p38 := p33.add p37 (by decide +kernel)
  have p39 := p19.mul p38
  have p40 := p18.lift 2
  have p41 := p40.lift 2
  have p42 := p39.scale 5000
  have p43 := p42.lift 0
  have p44 := p43.lift 1
  have p45 := p41.add p44 (by decide +kernel)
  have p46 := p0.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p48 := p47.scale 100000
  have p49 := p48.lift 0
  have p50 := p49.sub p0 (by decide +kernel)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p52 := p51.mul p3
  have p53 := p47.scale 50000000000
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.sub p52 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p57.mul p57
  have p59 := p46.mul p58
  have p60 := p19.mul p57
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p62 := p61.mul p3
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p64 := p63.mul p0
  have p65 := p64.scale 100000
  have p66 := p65.lift 1
  have p67 := p62.add p66 (by decide +kernel)
  have p68 := p67.mul p3
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p70 := p69.mul p0
  have p71 := p70.scale 25000000000000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p68.add p74 (by decide +kernel)
  have p76 := p57.mul p75
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p78 := p77.mul p0
  have p79 := p1.scale 100000
  have p80 := p79.lift 2
  have p81 := p80.add p19 (by decide +kernel)
  have p82 := p47.scale 10000000000
  have p83 := p82.lift 0
  have p84 := p83.lift 1
  have p85 := p84.add p3 (by decide +kernel)
  have p86 := p81.mul p85
  have p87 := p78.mul p86
  have p88 := p87.mul p19
  have p89 := p76.lift 2
  have p90 := p89.lift 2
  have p91 := p88.scale 1250000000
  have p92 := p91.lift 0
  have p93 := p92.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 1
  have p96 := p90.add p95 (by decide +kernel)
  have p97 := p57.scale 2500000000000000000000
  have p98 := p97.lift 0
  have p99 := p98.lift 0
  have p100 := p99.lift 1
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.sub p96 (by decide +kernel)
  have p105 := p3.mul p104
  have p106 := p60.scale 250000000000000000000000000
  have p107 := p106.lift 0
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 1
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.add p105 (by decide +kernel)
  have p115 := p0.mul p114
  have p116 := p20.mul p57
  have p117 := p116.scale 25000000000000000000000000000
  have p118 := p117.lift 0
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 2
  have p125 := p124.lift 2
  have p126 := p125.add p114 (by decide +kernel)
  have p127 := p115.mul p126
  have p128 := p59.scale 12500000000000000000000000000000000000
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p132.lift 1
  have p134 := p133.lift 1
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p137.sub p127 (by decide +kernel)
  have p139 := p3.mul p57
  have p140 := p139.scale 2500000000000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p105.sub p146 (by decide +kernel)
  have p148 := p147.mul p57
  have p149 := p148.scale 2500000000000000000000000000000000000
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 0
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 1
  have p157 := p156.lift 2
  have p158 := p157.lift 2
  have p159 := p138.add p158 (by decide +kernel)
  refine p159.yes (m:=540) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def pass6 : cell6 ![(1428,2174),(0,248000),(0,62000)] = true := by decide +kernel
theorem result6 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,248000),(0,62000)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T 0 :=
  cell6_ok _ _ hx pass6
def cell7 (B : Block 3) : Bool :=
  let b := 395
  let a0 := IntWord.aff b 45 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 5 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 27
  let a6 := IntWord.const 103
  let a7 := IntWord.const 41
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 2500)
  let a10 := a9.bump b 45
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 200000000000000)
  let a14 := a13.bump b 45
  let a15 := a14.bump b 45
  let a16 := a15.bump b 5
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 2023
  let a21 := IntWord.const 38
  let a22 := IntWord.const 1153
  let a23 := a22.times a0
  let a24 := a21.times (IntWord.const 400000)
  let a25 := a24.bump b 45
  let a26 := a25.plus a23
  let a27 := a26.times a4
  let a28 := a20.times (IntWord.const 100000000000000)
  let a29 := a28.bump b 45
  let a30 := a29.bump b 45
  let a31 := a30.bump b 5
  let a32 := a31.plus a27
  let a33 := a32.bump b 1
  let a34 := a19.times (IntWord.const 1000000000000)
  let a35 := a34.bump b 45
  let a36 := a35.bump b 45
  let a37 := a36.bump b 5
  let a38 := a33.plus a37
  let a39 := a19.times a38
  let a40 := a18.bump b 1
  let a41 := a40.bump b 1
  let a42 := a39.times (IntWord.const 5000)
  let a43 := a42.bump b 45
  let a44 := a43.bump b 5
  let a45 := a41.plus a44
  let a46 := a0.times a45
  let a47 := IntWord.const 1
  let a48 := a47.times (IntWord.const 100000)
  let a49 := a48.bump b 45
  let a50 := a49.minus a0
  let a51 := IntWord.const 2
  let a52 := a51.times a3
  let a53 := a47.times (IntWord.const 50000000000)
  let a54 := a53.bump b 45
  let a55 := a54.bump b 5
  let a56 := a55.minus a52
  let a57 := a50.times a56
  let a58 := a57.times a57
  let a59 := a46.times a58
  let a60 := IntWord.const 8
  let a61 := a60.times a3
  let a62 := IntWord.const 29
  let a63 := a62.times a0
  let a64 := a63.times (IntWord.const 100000)
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := a66.times a3
  let a68 := IntWord.const 17
  let a69 := a68.times a0
  let a70 := a69.times (IntWord.const 25000000000000)
  let a71 := a70.bump b 45
  let a72 := a71.bump b 5
  let a73 := a72.bump b 5
  let a74 := a67.plus a73
  let a75 := a57.times a74
  let a76 := IntWord.const 429
  let a77 := a76.times a0
  let a78 := a1.times (IntWord.const 100000)
  let a79 := a78.bump b 1
  let a80 := a79.plus a19
  let a81 := a47.times (IntWord.const 10000000000)
  let a82 := a81.bump b 45
  let a83 := a82.bump b 5
  let a84 := a83.plus a3
  let a85 := a80.times a84
  let a86 := a77.times a85
  let a87 := a86.times a19
  let a88 := a75.bump b 1
  let a89 := a88.bump b 1
  let a90 := a87.times (IntWord.const 1250000000)
  let a91 := a90.bump b 45
  let a92 := a91.bump b 45
  let a93 := a92.bump b 5
  let a94 := a93.bump b 5
  let a95 := a89.plus a94
  let a96 := a57.times (IntWord.const 2500000000000000000000)
  let a97 := a96.bump b 45
  let a98 := a97.bump b 45
  let a99 := a98.bump b 5
  let a100 := a99.bump b 5
  let a101 := a100.bump b 1
  let a102 := a101.bump b 1
  let a103 := a102.minus a95
  let a104 := a3.times a103
  let a105 := a0.times a85
  let a106 := a105.times a19
  let a107 := a106.times (IntWord.const 12500000000000000000000)
  let a108 := a107.bump b 45
  let a109 := a108.bump b 45
  let a110 := a109.bump b 45
  let a111 := a110.bump b 5
  let a112 := a111.bump b 5
  let a113 := a112.bump b 5
  let a114 := a104.minus a113
  let a115 := a0.times a114
  let a116 := a20.times a57
  let a117 := a116.times (IntWord.const 25000000000000000000000000000)
  let a118 := a117.bump b 45
  let a119 := a118.bump b 45
  let a120 := a119.bump b 45
  let a121 := a120.bump b 5
  let a122 := a121.bump b 5
  let a123 := a122.bump b 5
  let a124 := a123.bump b 1
  let a125 := a124.bump b 1
  let a126 := a125.plus a114
  let a127 := a115.times a126
  let a128 := a59.times (IntWord.const 12500000000000000000000000000000000000)
  let a129 := a128.bump b 45
  let a130 := a129.bump b 45
  let a131 := a130.bump b 45
  let a132 := a131.bump b 5
  let a133 := a132.bump b 5
  let a134 := a133.bump b 5
  let a135 := a134.bump b 5
  let a136 := a135.bump b 1
  let a137 := a136.bump b 1
  let a138 := a137.minus a127
  let a139 := a3.times a57
  let a140 := a139.times (IntWord.const 2500000000000000000000)
  let a141 := a140.bump b 45
  let a142 := a141.bump b 45
  let a143 := a142.bump b 5
  let a144 := a143.bump b 5
  let a145 := a144.bump b 1
  let a146 := a145.bump b 1
  let a147 := a114.minus a146
  let a148 := a147.times a57
  let a149 := a148.times (IntWord.const 2500000000000000000000000000000000000)
  let a150 := a149.bump b 45
  let a151 := a150.bump b 45
  let a152 := a151.bump b 45
  let a153 := a152.bump b 45
  let a154 := a153.bump b 5
  let a155 := a154.bump b 5
  let a156 := a155.bump b 5
  let a157 := a156.bump b 1
  let a158 := a157.bump b 1
  let a159 := a138.plus a158
  IntWord.pass b 540 a159
def cell7_ok : Proves 3 100000 cell7 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) (u 2)) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![45,5,1]
  let b := 395
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 2500
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 200000000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p23 := p22.mul p0
  have p24 := p21.scale 400000
  have p25 := p24.lift 0
  have p26 := p25.add p23 (by decide +kernel)
  have p27 := p26.mul p4
  have p28 := p20.scale 100000000000000
  have p29 := p28.lift 0
  have p30 := p29.lift 0
  have p31 := p30.lift 1
  have p32 := p31.add p27 (by decide +kernel)
  have p33 := p32.lift 2
  have p34 := p19.scale 1000000000000
  have p35 := p34.lift 0
  have p36 := p35.lift 0
  have p37 := p36.lift 1
  have p38 := p33.add p37 (by decide +kernel)
  have p39 := p19.mul p38
  have p40 := p18.lift 2
  have p41 := p40.lift 2
  have p42 := p39.scale 5000
  have p43 := p42.lift 0
  have p44 := p43.lift 1
  have p45 := p41.add p44 (by decide +kernel)
  have p46 := p0.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p48 := p47.scale 100000
  have p49 := p48.lift 0
  have p50 := p49.sub p0 (by decide +kernel)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p52 := p51.mul p3
  have p53 := p47.scale 50000000000
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.sub p52 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p57.mul p57
  have p59 := p46.mul p58
  have p60 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p61 := p60.mul p3
  have p62 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p63 := p62.mul p0
  have p64 := p63.scale 100000
  have p65 := p64.lift 1
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := p66.mul p3
  have p68 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p69 := p68.mul p0
  have p70 := p69.scale 25000000000000
  have p71 := p70.lift 0
  have p72 := p71.lift 1
  have p73 := p72.lift 1
  have p74 := p67.add p73 (by decide +kernel)
  have p75 := p57.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p77 := p76.mul p0
  have p78 := p1.scale 100000
  have p79 := p78.lift 2
  have p80 := p79.add p19 (by decide +kernel)
  have p81 := p47.scale 10000000000
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p83.add p3 (by decide +kernel)
  have p85 := p80.mul p84
  have p86 := p77.mul p85
  have p87 := p86.mul p19
  have p88 := p75.lift 2
  have p89 := p88.lift 2
  have p90 := p87.scale 1250000000
  have p91 := p90.lift 0
  have p92 := p91.lift 0
  have p93 := p92.lift 1
  have p94 := p93.lift 1
  have p95 := p89.add p94 (by decide +kernel)
  have p96 := p57.scale 2500000000000000000000
  have p97 := p96.lift 0
  have p98 := p97.lift 0
  have p99 := p98.lift 1
  have p100 := p99.lift 1
  have p101 := p100.lift 2
  have p102 := p101.lift 2
  have p103 := p102.sub p95 (by decide +kernel)
  have p104 := p3.mul p103
  have p105 := p0.mul p85
  have p106 := p105.mul p19
  have p107 := p106.scale 12500000000000000000000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 1
  have p113 := p112.lift 1
  have p114 := p104.sub p113 (by decide +kernel)
  have p115 := p0.mul p114
  have p116 := p20.mul p57
  have p117 := p116.scale 25000000000000000000000000000
  have p118 := p117.lift 0
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 2
  have p125 := p124.lift 2
  have p126 := p125.add p114 (by decide +kernel)
  have p127 := p115.mul p126
  have p128 := p59.scale 12500000000000000000000000000000000000
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p132.lift 1
  have p134 := p133.lift 1
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p137.sub p127 (by decide +kernel)
  have p139 := p3.mul p57
  have p140 := p139.scale 2500000000000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 0
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p114.sub p146 (by decide +kernel)
  have p148 := p147.mul p57
  have p149 := p148.scale 2500000000000000000000000000000000000
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 0
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 1
  have p157 := p156.lift 2
  have p158 := p157.lift 2
  have p159 := p138.add p158 (by decide +kernel)
  refine p159.yes (m:=540) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def pass7 : cell7 ![(1428,2174),(0,248000),(0,62000)] = true := by decide +kernel
theorem result7 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,248000),(0,62000)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T T :=
  cell7_ok _ _ hx pass7
def cell8 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 173
  let a0 := IntWord.const 2
  let a1 := IntWord.const 53
  let a2 := IntWord.aff b 10 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := IntWord.const 59
  let a5 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a6 := a4.times a5
  let a7 := a6.times a5
  let a8 := a3.times (IntWord.const 200000)
  let a9 := a8.bump b 2
  let a10 := a9.bump b 2
  let a11 := a7.bump b 10
  let a12 := a10.plus a11
  let a13 := a0.times (IntWord.const 500000000000)
  let a14 := a13.bump b 10
  let a15 := a14.bump b 2
  let a16 := a15.bump b 2
  let a17 := a16.minus a12
  let a18 := IntWord.const 27
  let a19 := a2.times a18
  let a20 := IntWord.const percent
  let a21 := IntWord.const 1
  let a22 := a20.times a21
  let a23 := IntWord.const 103
  let a24 := IntWord.const 41
  let a25 := a24.times a2
  let a26 := a23.times (IntWord.const 2500)
  let a27 := a26.bump b 10
  let a28 := a27.plus a25
  let a29 := a22.times a28
  let a30 := a29.times a2
  let a31 := IntWord.const 4
  let a32 := a31.times a5
  let a33 := a0.times a5
  let a34 := a33.times a5
  let a35 := a32.times (IntWord.const 100000)
  let a36 := a35.bump b 2
  let a37 := a36.minus a34
  let a38 := a30.times a37
  let a39 := a19.times (IntWord.const 20000000000000000000)
  let a40 := a39.bump b 10
  let a41 := a40.bump b 2
  let a42 := a41.bump b 2
  let a43 := a42.plus a38
  let a44 := IntWord.const 1
  let a45 := a44.times (IntWord.const 100000)
  let a46 := a45.minus a22
  let a47 := IntWord.const 241
  let a48 := a5.times a5
  let a49 := IntWord.const 231
  let a50 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a51 := a49.times a50
  let a52 := a44.times (IntWord.const 10000000)
  let a53 := a52.bump b 1
  let a54 := a53.minus a51
  let a55 := a2.times a54
  let a56 := a55.times a5
  let a57 := a48.times (IntWord.const 10000000)
  let a58 := a57.bump b 10
  let a59 := a58.bump b 1
  let a60 := a56.bump b 2
  let a61 := a59.plus a60
  let a62 := a47.times a61
  let a63 := a33.times (IntWord.const 100000)
  let a64 := a63.bump b 2
  let a65 := a64.plus a48
  let a66 := a65.times a2
  let a67 := a66.times (IntWord.const 25000)
  let a68 := a67.bump b 1
  let a69 := a62.minus a68
  let a70 := a28.times a69
  let a71 := IntWord.const 38
  let a72 := IntWord.const 1153
  let a73 := a72.times a2
  let a74 := a71.times (IntWord.const 400000)
  let a75 := a74.bump b 10
  let a76 := a75.plus a73
  let a77 := a2.times a76
  let a78 := IntWord.const 23
  let a79 := a78.times a2
  let a80 := a5.times (IntWord.const 10)
  let a81 := a80.bump b 10
  let a82 := a79.bump b 2
  let a83 := a81.minus a82
  let a84 := a77.times a83
  let a85 := a70.bump b 10
  let a86 := a84.times (IntWord.const 12500000)
  let a87 := a86.bump b 2
  let a88 := a87.bump b 1
  let a89 := a85.plus a88
  let a90 := a46.times a89
  let a91 := a43.times (IntWord.const 25000)
  let a92 := a91.bump b 10
  let a93 := a92.bump b 1
  let a94 := a93.plus a90
  let a95 := a17.times a94
  let a96 := a2.times a12
  let a97 := IntWord.const 2023
  let a98 := IntWord.const 9
  let a99 := a98.times a5
  let a100 := a97.times (IntWord.const 500)
  let a101 := a100.bump b 2
  let a102 := a101.minus a99
  let a103 := a96.times a102
  let a104 := a103.times (IntWord.const 25000000000000000000)
  let a105 := a104.bump b 10
  let a106 := a105.bump b 10
  let a107 := a106.bump b 2
  let a108 := a107.bump b 1
  let a109 := a95.plus a108
  let a110 := a12.times (IntWord.const 1250000000000000000000000000000)
  let a111 := a110.bump b 10
  let a112 := a111.bump b 10
  let a113 := a112.bump b 10
  let a114 := a113.bump b 2
  let a115 := a114.bump b 2
  let a116 := a115.bump b 1
  let a117 := a109.minus a116
  let a118 := IntWord.const levy
  let a119 := a118.times a21
  let a120 := a0.times a2
  let a121 := a45.bump b 10
  let a122 := a121.plus a120
  let a123 := IntWord.const 13
  let a124 := a123.times a50
  let a125 := a122.times (IntWord.const 8)
  let a126 := a125.bump b 1
  let a127 := a124.bump b 10
  let a128 := a126.minus a127
  let a129 := a2.times a128
  let a130 := a129.times (IntWord.const 1250000)
  let a131 := a130.bump b 2
  let a132 := a131.bump b 2
  let a133 := a61.bump b 10
  let a134 := a132.minus a133
  let a135 := a119.times a134
  let a136 := a135.times (IntWord.const 62500000000000000000)
  let a137 := a136.bump b 10
  let a138 := a137.bump b 10
  let a139 := a138.bump b 2
  let a140 := a139.bump b 2
  let a141 := a117.minus a140
  IntWord.pass b 50 a141
def cell8_ok (percent levy : ℕ) : Proves 3 100000 (cell8 percent levy) (fun u => 0 ≤ rebate (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![10,2,1]
  let b := 173
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 53 25 2.12 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 59 50 1.18 (by norm_num)
  have p5 := hr 1
  have p6 := p4.mul p5
  have p7 := p6.mul p5
  have p8 := p3.scale 200000
  have p9 := p8.lift 1
  have p10 := p9.lift 1
  have p11 := p7.lift 0
  have p12 := p10.add p11 (by decide +kernel)
  have p13 := p0.scale 500000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 1
  have p16 := p15.lift 1
  have p17 := p16.sub p12 (by decide +kernel)
  have p18 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p19 := p2.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p22 := p20.mul p21
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p25 := p24.mul p2
  have p26 := p23.scale 2500
  have p27 := p26.lift 0
  have p28 := p27.add p25 (by decide +kernel)
  have p29 := p22.mul p28
  have p30 := p29.mul p2
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 4 1 4 (by norm_num)
  have p32 := p31.mul p5
  have p33 := p0.mul p5
  have p34 := p33.mul p5
  have p35 := p32.scale 100000
  have p36 := p35.lift 1
  have p37 := p36.sub p34 (by decide +kernel)
  have p38 := p30.mul p37
  have p39 := p19.scale 20000000000000000000
  have p40 := p39.lift 0
  have p41 := p40.lift 1
  have p42 := p41.lift 1
  have p43 := p42.add p38 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p45 := p44.scale 100000
  have p46 := p45.sub p22 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 241 250 0.964 (by norm_num)
  have p48 := p5.mul p5
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p50 := hr 2
  have p51 := p49.mul p50
  have p52 := p44.scale 10000000
  have p53 := p52.lift 2
  have p54 := p53.sub p51 (by decide +kernel)
  have p55 := p2.mul p54
  have p56 := p55.mul p5
  have p57 := p48.scale 10000000
  have p58 := p57.lift 0
  have p59 := p58.lift 2
  have p60 := p56.lift 1
  have p61 := p59.add p60 (by decide +kernel)
  have p62 := p47.mul p61
  have p63 := p33.scale 100000
  have p64 := p63.lift 1
  have p65 := p64.add p48 (by decide +kernel)
  have p66 := p65.mul p2
  have p67 := p66.scale 25000
  have p68 := p67.lift 2
  have p69 := p62.sub p68 (by decide +kernel)
  have p70 := p28.mul p69
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p73 := p72.mul p2
  have p74 := p71.scale 400000
  have p75 := p74.lift 0
  have p76 := p75.add p73 (by decide +kernel)
  have p77 := p2.mul p76
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) 23 10 2.3 (by norm_num)
  have p79 := p78.mul p2
  have p80 := p5.scale 10
  have p81 := p80.lift 0
  have p82 := p79.lift 1
  have p83 := p81.sub p82 (by decide +kernel)
  have p84 := p77.mul p83
  have p85 := p70.lift 0
  have p86 := p84.scale 12500000
  have p87 := p86.lift 1
  have p88 := p87.lift 2
  have p89 := p85.add p88 (by decide +kernel)
  have p90 := p46.mul p89
  have p91 := p43.scale 25000
  have p92 := p91.lift 0
  have p93 := p92.lift 2
  have p94 := p93.add p90 (by decide +kernel)
  have p95 := p17.mul p94
  have p96 := p2.mul p12
  have p97 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p99 := p98.mul p5
  have p100 := p97.scale 500
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p96.mul p102
  have p104 := p103.scale 25000000000000000000
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p95.add p108 (by decide +kernel)
  have p110 := p12.scale 1250000000000000000000000000000
  have p111 := p110.lift 0
  have p112 := p111.lift 0
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p109.sub p116 (by decide +kernel)
  have p118 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p119 := p118.mul p21
  have p120 := p0.mul p2
  have p121 := p45.lift 0
  have p122 := p121.add p120 (by decide +kernel)
  have p123 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p124 := p123.mul p50
  have p125 := p122.scale 8
  have p126 := p125.lift 2
  have p127 := p124.lift 0
  have p128 := p126.sub p127 (by decide +kernel)
  have p129 := p2.mul p128
  have p130 := p129.scale 1250000
  have p131 := p130.lift 1
  have p132 := p131.lift 1
  have p133 := p61.lift 0
  have p134 := p132.sub p133 (by decide +kernel)
  have p135 := p119.mul p134
  have p136 := p135.scale 62500000000000000000
  have p137 := p136.lift 0
  have p138 := p137.lift 0
  have p139 := p138.lift 1
  have p140 := p139.lift 1
  have p141 := p117.sub p140 (by decide +kernel)
  refine p141.yes (m:=50) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=10) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def tree8 : Tree 3 :=
  (Bits.readTree 2 0x21cd76b304167052a186a000015000e1020063001c202)
def pass8 : tree8.run (check cell8) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel
theorem result8 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ rebate δ z T p :=
  verify cell8 rebate cell8_ok _ pass8 hx sp
def cell0 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 510
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 2500000)
  let a5 := a4.bump b 9
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 153 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 100000)
  let a10 := a9.bump b 153
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 500000)
  let a15 := a14.bump b 9
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 8
  let a21 := a20.times a0
  let a22 := IntWord.const 29
  let a23 := a22.times a8
  let a24 := a21.bump b 153
  let a25 := a23.bump b 9
  let a26 := a24.plus a25
  let a27 := a26.times a0
  let a28 := IntWord.const 17
  let a29 := a28.times a8
  let a30 := a29.times (IntWord.const 2500)
  let a31 := a30.bump b 9
  let a32 := a31.bump b 9
  let a33 := a27.plus a32
  let a34 := a17.times a33
  let a35 := IntWord.const 429
  let a36 := a35.times a8
  let a37 := IntWord.const 2
  let a38 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a39 := a37.times (IntWord.const 100000)
  let a40 := a39.bump b 1
  let a41 := a40.plus a38
  let a42 := a9.bump b 9
  let a43 := a42.plus a0
  let a44 := a41.times a43
  let a45 := a36.times a44
  let a46 := a45.times a38
  let a47 := a34.times (IntWord.const 8)
  let a48 := a47.bump b 1
  let a49 := a48.bump b 1
  let a50 := a46.bump b 153
  let a51 := a50.bump b 9
  let a52 := a51.bump b 9
  let a53 := a49.plus a52
  let a54 := a17.times (IntWord.const 2000000000000)
  let a55 := a54.bump b 153
  let a56 := a55.bump b 9
  let a57 := a56.bump b 9
  let a58 := a57.bump b 1
  let a59 := a58.bump b 1
  let a60 := a59.minus a53
  let a61 := a0.times a60
  let a62 := a61.times a17
  let a63 := a19.times (IntWord.const 800000)
  let a64 := a63.bump b 153
  let a65 := a64.bump b 9
  let a66 := a65.bump b 1
  let a67 := a66.bump b 1
  let a68 := a67.plus a62
  let a69 := IntWord.const 29
  let a70 := a69.times a61
  let a71 := a70.times a61
  let a72 := a68.times (IntWord.const 2000000000000000000)
  let a73 := a72.bump b 153
  let a74 := a73.bump b 9
  let a75 := a74.bump b 9
  let a76 := a75.bump b 9
  let a77 := a76.bump b 1
  let a78 := a77.bump b 1
  let a79 := a78.minus a71
  let a80 := IntWord.const 27
  let a81 := a8.times a80
  let a82 := a81.times a18
  let a83 := IntWord.const 103
  let a84 := IntWord.const 41
  let a85 := a84.times a8
  let a86 := a83.times (IntWord.const 2500)
  let a87 := a86.bump b 153
  let a88 := a87.plus a85
  let a89 := IntWord.const percent
  let a90 := IntWord.const 1
  let a91 := a89.times a90
  let a92 := IntWord.const 3
  let a93 := a91.times a92
  let a94 := a93.times a0
  let a95 := a94.times a8
  let a96 := a9.minus a91
  let a97 := a0.times a0
  let a98 := IntWord.const 231
  let a99 := a98.times a38
  let a100 := a7.times (IntWord.const 10000000)
  let a101 := a100.bump b 1
  let a102 := a101.minus a99
  let a103 := a8.times a102
  let a104 := a103.times a0
  let a105 := a97.times (IntWord.const 10000000)
  let a106 := a105.bump b 153
  let a107 := a106.bump b 1
  let a108 := a104.bump b 9
  let a109 := a107.plus a108
  let a110 := a96.times a109
  let a111 := a95.times (IntWord.const 10000000)
  let a112 := a111.bump b 9
  let a113 := a112.bump b 1
  let a114 := a113.plus a110
  let a115 := a37.times a114
  let a116 := a115.times a18
  let a117 := a8.times a79
  let a118 := a116.times (IntWord.const 4000000000000000000)
  let a119 := a118.bump b 153
  let a120 := a119.bump b 153
  let a121 := a120.bump b 9
  let a122 := a121.bump b 9
  let a123 := a122.bump b 9
  let a124 := a123.bump b 9
  let a125 := a124.bump b 1
  let a126 := a125.bump b 1
  let a127 := a126.bump b 1
  let a128 := a127.minus a117
  let a129 := a88.times a128
  let a130 := a82.times (IntWord.const 8000000000000000000000000000000000000000)
  let a131 := a130.bump b 153
  let a132 := a131.bump b 153
  let a133 := a132.bump b 153
  let a134 := a133.bump b 9
  let a135 := a134.bump b 9
  let a136 := a135.bump b 9
  let a137 := a136.bump b 9
  let a138 := a137.bump b 9
  let a139 := a138.bump b 9
  let a140 := a139.bump b 1
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.bump b 1
  let a144 := a143.plus a129
  let a145 := IntWord.const 38
  let a146 := IntWord.const 1153
  let a147 := a146.times a8
  let a148 := a145.times (IntWord.const 400000)
  let a149 := a148.bump b 153
  let a150 := a149.plus a147
  let a151 := a8.times a150
  let a152 := a38.times a17
  let a153 := IntWord.const 0
  let a154 := a153.times (IntWord.const 10000000000000000000000000000)
  let a155 := a154.bump b 153
  let a156 := a155.bump b 153
  let a157 := a156.bump b 9
  let a158 := a157.bump b 9
  let a159 := a158.bump b 9
  let a160 := a159.bump b 9
  let a161 := a160.bump b 1
  let a162 := a161.bump b 1
  let a163 := a162.minus a61
  let a164 := a152.times (IntWord.const 2000000000000)
  let a165 := a164.bump b 153
  let a166 := a165.bump b 9
  let a167 := a166.bump b 9
  let a168 := a167.bump b 9
  let a169 := a168.bump b 1
  let a170 := a169.minus a163
  let a171 := a151.times a170
  let a172 := a171.times a17
  let a173 := a172.times (IntWord.const 100000000000000000)
  let a174 := a173.bump b 153
  let a175 := a174.bump b 9
  let a176 := a175.bump b 9
  let a177 := a176.bump b 9
  let a178 := a177.bump b 1
  let a179 := a178.bump b 1
  let a180 := a144.plus a179
  let a181 := a79.times a180
  let a182 := a163.times a18
  let a183 := IntWord.const 2023
  let a184 := a8.times a183
  let a185 := a184.times a17
  let a186 := a150.times a114
  let a187 := a186.times a17
  let a188 := a185.times (IntWord.const 1000000000000000000000)
  let a189 := a188.bump b 153
  let a190 := a189.bump b 9
  let a191 := a190.bump b 9
  let a192 := a191.bump b 1
  let a193 := a192.plus a187
  let a194 := a37.times a38
  let a195 := a194.times a17
  let a196 := a195.times (IntWord.const 2000000000000)
  let a197 := a196.bump b 153
  let a198 := a197.bump b 9
  let a199 := a198.bump b 9
  let a200 := a199.bump b 9
  let a201 := a200.bump b 1
  let a202 := a201.minus a163
  let a203 := a8.times a202
  let a204 := a193.bump b 9
  let a205 := a204.bump b 1
  let a206 := a203.times (IntWord.const 5000000)
  let a207 := a205.plus a206
  let a208 := a182.times a207
  let a209 := a208.times (IntWord.const 400000000000000000000000000000000000)
  let a210 := a209.bump b 153
  let a211 := a210.bump b 153
  let a212 := a211.bump b 153
  let a213 := a212.bump b 9
  let a214 := a213.bump b 9
  let a215 := a214.bump b 9
  let a216 := a215.bump b 9
  let a217 := a216.bump b 9
  let a218 := a217.bump b 9
  let a219 := a218.bump b 1
  let a220 := a219.bump b 1
  let a221 := a220.bump b 1
  let a222 := a221.bump b 1
  let a223 := a181.plus a222
  let a224 := a0.times a17
  let a225 := a224.times (IntWord.const 2000000000000)
  let a226 := a225.bump b 153
  let a227 := a226.bump b 9
  let a228 := a227.bump b 9
  let a229 := a228.bump b 1
  let a230 := a229.bump b 1
  let a231 := a61.minus a230
  let a232 := a18.times a17
  let a233 := a231.times a232
  let a234 := a233.times (IntWord.const 40000000000000000000000000000000000000000000000000000000000000000)
  let a235 := a234.bump b 153
  let a236 := a235.bump b 153
  let a237 := a236.bump b 153
  let a238 := a237.bump b 153
  let a239 := a238.bump b 153
  let a240 := a239.bump b 9
  let a241 := a240.bump b 9
  let a242 := a241.bump b 9
  let a243 := a242.bump b 9
  let a244 := a243.bump b 9
  let a245 := a244.bump b 9
  let a246 := a245.bump b 9
  let a247 := a246.bump b 9
  let a248 := a247.bump b 9
  let a249 := a248.bump b 1
  let a250 := a249.bump b 1
  let a251 := a250.bump b 1
  let a252 := a251.bump b 1
  let a253 := a252.bump b 1
  let a254 := a253.bump b 1
  let a255 := a223.plus a254
  let a256 := IntWord.const levy
  let a257 := a256.times a90
  let a258 := a37.times a8
  let a259 := a10.plus a258
  let a260 := IntWord.const 13
  let a261 := a260.times a38
  let a262 := a259.times (IntWord.const 8)
  let a263 := a262.bump b 1
  let a264 := a261.bump b 153
  let a265 := a263.minus a264
  let a266 := a8.times a265
  let a267 := a266.times (IntWord.const 1250000)
  let a268 := a267.bump b 9
  let a269 := a268.bump b 9
  let a270 := a109.bump b 153
  let a271 := a269.minus a270
  let a272 := a257.times a271
  let a273 := a272.times (IntWord.const 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a274 := a273.bump b 153
  let a275 := a274.bump b 153
  let a276 := a275.bump b 153
  let a277 := a276.bump b 153
  let a278 := a277.bump b 153
  let a279 := a278.bump b 153
  let a280 := a279.bump b 153
  let a281 := a280.bump b 153
  let a282 := a281.bump b 9
  let a283 := a282.bump b 9
  let a284 := a283.bump b 9
  let a285 := a284.bump b 9
  let a286 := a285.bump b 9
  let a287 := a286.bump b 9
  let a288 := a287.bump b 9
  let a289 := a288.bump b 9
  let a290 := a289.bump b 9
  let a291 := a290.bump b 9
  let a292 := a291.bump b 9
  let a293 := a292.bump b 9
  let a294 := a293.bump b 9
  let a295 := a294.bump b 9
  let a296 := a295.bump b 1
  let a297 := a296.bump b 1
  let a298 := a297.bump b 1
  let a299 := a298.bump b 1
  let a300 := a299.bump b 1
  let a301 := a300.bump b 1
  let a302 := a301.bump b 1
  let a303 := a255.minus a302
  IntWord.pass b 1683 a303
def cell0_ok (percent levy : ℕ) : Proves 3 100000 (cell0 percent levy) (fun u => 0 ≤ case0 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case0,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![153,9,1]
  let b := 510
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 2500000
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 100000
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 500000
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p21 := p20.mul p0
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p23 := p22.mul p8
  have p24 := p21.lift 0
  have p25 := p23.lift 1
  have p26 := p24.add p25 (by decide +kernel)
  have p27 := p26.mul p0
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p29 := p28.mul p8
  have p30 := p29.scale 2500
  have p31 := p30.lift 1
  have p32 := p31.lift 1
  have p33 := p27.add p32 (by decide +kernel)
  have p34 := p17.mul p33
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p36 := p35.mul p8
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := hr 2
  have p39 := p37.scale 100000
  have p40 := p39.lift 2
  have p41 := p40.add p38 (by decide +kernel)
  have p42 := p9.lift 1
  have p43 := p42.add p0 (by decide +kernel)
  have p44 := p41.mul p43
  have p45 := p36.mul p44
  have p46 := p45.mul p38
  have p47 := p34.scale 8
  have p48 := p47.lift 2
  have p49 := p48.lift 2
  have p50 := p46.lift 0
  have p51 := p50.lift 1
  have p52 := p51.lift 1
  have p53 := p49.add p52 (by decide +kernel)
  have p54 := p17.scale 2000000000000
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.lift 1
  have p58 := p57.lift 2
  have p59 := p58.lift 2
  have p60 := p59.sub p53 (by decide +kernel)
  have p61 := p0.mul p60
  have p62 := p61.mul p17
  have p63 := p19.scale 800000
  have p64 := p63.lift 0
  have p65 := p64.lift 1
  have p66 := p65.lift 2
  have p67 := p66.lift 2
  have p68 := p67.add p62 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p70 := p69.mul p61
  have p71 := p70.mul p61
  have p72 := p68.scale 2000000000000000000
  have p73 := p72.lift 0
  have p74 := p73.lift 1
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p76.lift 2
  have p78 := p77.lift 2
  have p79 := p78.sub p71 (by decide +kernel)
  have p80 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p81 := p8.mul p80
  have p82 := p81.mul p18
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p85 := p84.mul p8
  have p86 := p83.scale 2500
  have p87 := p86.lift 0
  have p88 := p87.add p85 (by decide +kernel)
  have p89 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p90 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p91 := p89.mul p90
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p93 := p91.mul p92
  have p94 := p93.mul p0
  have p95 := p94.mul p8
  have p96 := p9.sub p91 (by decide +kernel)
  have p97 := p0.mul p0
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p99 := p98.mul p38
  have p100 := p7.scale 10000000
  have p101 := p100.lift 2
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p8.mul p102
  have p104 := p103.mul p0
  have p105 := p97.scale 10000000
  have p106 := p105.lift 0
  have p107 := p106.lift 2
  have p108 := p104.lift 1
  have p109 := p107.add p108 (by decide +kernel)
  have p110 := p96.mul p109
  have p111 := p95.scale 10000000
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.add p110 (by decide +kernel)
  have p115 := p37.mul p114
  have p116 := p115.mul p18
  have p117 := p8.mul p79
  have p118 := p116.scale 4000000000000000000
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p125.lift 2
  have p127 := p126.lift 2
  have p128 := p127.sub p117 (by decide +kernel)
  have p129 := p88.mul p128
  have p130 := p82.scale 8000000000000000000000000000000000000000
  have p131 := p130.lift 0
  have p132 := p131.lift 0
  have p133 := p132.lift 0
  have p134 := p133.lift 1
  have p135 := p134.lift 1
  have p136 := p135.lift 1
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p138.lift 1
  have p140 := p139.lift 2
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.lift 2
  have p144 := p143.add p129 (by decide +kernel)
  have p145 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p146 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p147 := p146.mul p8
  have p148 := p145.scale 400000
  have p149 := p148.lift 0
  have p150 := p149.add p147 (by decide +kernel)
  have p151 := p8.mul p150
  have p152 := p38.mul p17
  have p153 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p154 := p153.scale 10000000000000000000000000000
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.sub p61 (by decide +kernel)
  have p164 := p152.scale 2000000000000
  have p165 := p164.lift 0
  have p166 := p165.lift 1
  have p167 := p166.lift 1
  have p168 := p167.lift 1
  have p169 := p168.lift 2
  have p170 := p169.sub p163 (by decide +kernel)
  have p171 := p151.mul p170
  have p172 := p171.mul p17
  have p173 := p172.scale 100000000000000000
  have p174 := p173.lift 0
  have p175 := p174.lift 1
  have p176 := p175.lift 1
  have p177 := p176.lift 1
  have p178 := p177.lift 2
  have p179 := p178.lift 2
  have p180 := p144.add p179 (by decide +kernel)
  have p181 := p79.mul p180
  have p182 := p163.mul p18
  have p183 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p184 := p8.mul p183
  have p185 := p184.mul p17
  have p186 := p150.mul p114
  have p187 := p186.mul p17
  have p188 := p185.scale 1000000000000000000000
  have p189 := p188.lift 0
  have p190 := p189.lift 1
  have p191 := p190.lift 1
  have p192 := p191.lift 2
  have p193 := p192.add p187 (by decide +kernel)
  have p194 := p37.mul p38
  have p195 := p194.mul p17
  have p196 := p195.scale 2000000000000
  have p197 := p196.lift 0
  have p198 := p197.lift 1
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 2
  have p202 := p201.sub p163 (by decide +kernel)
  have p203 := p8.mul p202
  have p204 := p193.lift 1
  have p205 := p204.lift 2
  have p206 := p203.scale 5000000
  have p207 := p205.add p206 (by decide +kernel)
  have p208 := p182.mul p207
  have p209 := p208.scale 400000000000000000000000000000000000
  have p210 := p209.lift 0
  have p211 := p210.lift 0
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p220.lift 2
  have p222 := p221.lift 2
  have p223 := p181.add p222 (by decide +kernel)
  have p224 := p0.mul p17
  have p225 := p224.scale 2000000000000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 2
  have p230 := p229.lift 2
  have p231 := p61.sub p230 (by decide +kernel)
  have p232 := p18.mul p17
  have p233 := p231.mul p232
  have p234 := p233.scale 40000000000000000000000000000000000000000000000000000000000000000
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 0
  have p238 := p237.lift 0
  have p239 := p238.lift 0
  have p240 := p239.lift 1
  have p241 := p240.lift 1
  have p242 := p241.lift 1
  have p243 := p242.lift 1
  have p244 := p243.lift 1
  have p245 := p244.lift 1
  have p246 := p245.lift 1
  have p247 := p246.lift 1
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p249.lift 2
  have p251 := p250.lift 2
  have p252 := p251.lift 2
  have p253 := p252.lift 2
  have p254 := p253.lift 2
  have p255 := p223.add p254 (by decide +kernel)
  have p256 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p257 := p256.mul p90
  have p258 := p37.mul p8
  have p259 := p10.add p258 (by decide +kernel)
  have p260 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p261 := p260.mul p38
  have p262 := p259.scale 8
  have p263 := p262.lift 2
  have p264 := p261.lift 0
  have p265 := p263.sub p264 (by decide +kernel)
  have p266 := p8.mul p265
  have p267 := p266.scale 1250000
  have p268 := p267.lift 1
  have p269 := p268.lift 1
  have p270 := p109.lift 0
  have p271 := p269.sub p270 (by decide +kernel)
  have p272 := p257.mul p271
  have p273 := p272.scale 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p274 := p273.lift 0
  have p275 := p274.lift 0
  have p276 := p275.lift 0
  have p277 := p276.lift 0
  have p278 := p277.lift 0
  have p279 := p278.lift 0
  have p280 := p279.lift 0
  have p281 := p280.lift 0
  have p282 := p281.lift 1
  have p283 := p282.lift 1
  have p284 := p283.lift 1
  have p285 := p284.lift 1
  have p286 := p285.lift 1
  have p287 := p286.lift 1
  have p288 := p287.lift 1
  have p289 := p288.lift 1
  have p290 := p289.lift 1
  have p291 := p290.lift 1
  have p292 := p291.lift 1
  have p293 := p292.lift 1
  have p294 := p293.lift 1
  have p295 := p294.lift 1
  have p296 := p295.lift 2
  have p297 := p296.lift 2
  have p298 := p297.lift 2
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p300.lift 2
  have p302 := p301.lift 2
  have p303 := p255.sub p302 (by decide +kernel)
  refine p303.yes (m:=1683) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=153) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def tree0 : Tree 3 :=
  (Bits.readTree 9 0x12a06b550047a6095434f40b342bb3db2426136974266ef73000080001c24401b00220ecc02e0025d78ee226bbc2556337800080007e90a43d6fc020b61b703c520c88000f8010b31003580441d9fca57fb0d5d0e020003e011076600d4003f484029a012ebc603ca0046504062a016b48606c4005460577c05e412a06b5500413b62c0001000189c10039002d691c2a999b04d88d4d0b903c140003e000e12200d40062704016c007918716db6ec1f8b082c3612e970000f8034fa9803500135615c07ce50001f005ad23c7e463000001001fa420000802d691803c80119410000400f230c074c00a8c080e7c01e460e65ca7a434edf0b000004025d78c013002d690c000200f23060001000e10200f2001c202)
def pass0 : tree0.run (check cell0) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel
theorem result0 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case0 δ z T p :=
  verify cell0 case0 cell0_ok _ pass0 hx sp
def cell1 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 511
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 2500000)
  let a5 := a4.bump b 9
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 153 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 100000)
  let a10 := a9.bump b 153
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 500000)
  let a15 := a14.bump b 9
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 8
  let a21 := a20.times a0
  let a22 := IntWord.const 29
  let a23 := a22.times a8
  let a24 := a21.bump b 153
  let a25 := a23.bump b 9
  let a26 := a24.plus a25
  let a27 := a26.times a0
  let a28 := IntWord.const 17
  let a29 := a28.times a8
  let a30 := a29.times (IntWord.const 2500)
  let a31 := a30.bump b 9
  let a32 := a31.bump b 9
  let a33 := a27.plus a32
  let a34 := a17.times a33
  let a35 := IntWord.const 429
  let a36 := a35.times a8
  let a37 := IntWord.const 2
  let a38 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a39 := a37.times (IntWord.const 100000)
  let a40 := a39.bump b 1
  let a41 := a40.plus a38
  let a42 := a9.bump b 9
  let a43 := a42.plus a0
  let a44 := a41.times a43
  let a45 := a36.times a44
  let a46 := a45.times a38
  let a47 := a34.times (IntWord.const 8)
  let a48 := a47.bump b 1
  let a49 := a48.bump b 1
  let a50 := a46.bump b 153
  let a51 := a50.bump b 9
  let a52 := a51.bump b 9
  let a53 := a49.plus a52
  let a54 := a17.times (IntWord.const 2000000000000)
  let a55 := a54.bump b 153
  let a56 := a55.bump b 9
  let a57 := a56.bump b 9
  let a58 := a57.bump b 1
  let a59 := a58.bump b 1
  let a60 := a59.minus a53
  let a61 := a0.times a60
  let a62 := a8.times a44
  let a63 := a62.times a38
  let a64 := a63.times (IntWord.const 100000000)
  let a65 := a64.bump b 153
  let a66 := a65.bump b 9
  let a67 := a66.bump b 9
  let a68 := a67.bump b 9
  let a69 := a61.minus a68
  let a70 := a69.times a17
  let a71 := a19.times (IntWord.const 800000)
  let a72 := a71.bump b 153
  let a73 := a72.bump b 9
  let a74 := a73.bump b 1
  let a75 := a74.bump b 1
  let a76 := a75.plus a70
  let a77 := IntWord.const 29
  let a78 := a77.times a69
  let a79 := a78.times a69
  let a80 := a76.times (IntWord.const 2000000000000000000)
  let a81 := a80.bump b 153
  let a82 := a81.bump b 9
  let a83 := a82.bump b 9
  let a84 := a83.bump b 9
  let a85 := a84.bump b 1
  let a86 := a85.bump b 1
  let a87 := a86.minus a79
  let a88 := IntWord.const 27
  let a89 := a8.times a88
  let a90 := a89.times a18
  let a91 := IntWord.const 103
  let a92 := IntWord.const 41
  let a93 := a92.times a8
  let a94 := a91.times (IntWord.const 2500)
  let a95 := a94.bump b 153
  let a96 := a95.plus a93
  let a97 := IntWord.const percent
  let a98 := IntWord.const 1
  let a99 := a97.times a98
  let a100 := IntWord.const 3
  let a101 := a99.times a100
  let a102 := a101.times a0
  let a103 := a102.times a8
  let a104 := a9.minus a99
  let a105 := a0.times a0
  let a106 := IntWord.const 231
  let a107 := a106.times a38
  let a108 := a7.times (IntWord.const 10000000)
  let a109 := a108.bump b 1
  let a110 := a109.minus a107
  let a111 := a8.times a110
  let a112 := a111.times a0
  let a113 := a105.times (IntWord.const 10000000)
  let a114 := a113.bump b 153
  let a115 := a114.bump b 1
  let a116 := a112.bump b 9
  let a117 := a115.plus a116
  let a118 := a104.times a117
  let a119 := a103.times (IntWord.const 10000000)
  let a120 := a119.bump b 9
  let a121 := a120.bump b 1
  let a122 := a121.plus a118
  let a123 := a37.times a122
  let a124 := a123.times a18
  let a125 := a8.times a87
  let a126 := a124.times (IntWord.const 4000000000000000000)
  let a127 := a126.bump b 153
  let a128 := a127.bump b 153
  let a129 := a128.bump b 9
  let a130 := a129.bump b 9
  let a131 := a130.bump b 9
  let a132 := a131.bump b 9
  let a133 := a132.bump b 1
  let a134 := a133.bump b 1
  let a135 := a134.bump b 1
  let a136 := a135.minus a125
  let a137 := a96.times a136
  let a138 := a90.times (IntWord.const 8000000000000000000000000000000000000000)
  let a139 := a138.bump b 153
  let a140 := a139.bump b 153
  let a141 := a140.bump b 153
  let a142 := a141.bump b 9
  let a143 := a142.bump b 9
  let a144 := a143.bump b 9
  let a145 := a144.bump b 9
  let a146 := a145.bump b 9
  let a147 := a146.bump b 9
  let a148 := a147.bump b 1
  let a149 := a148.bump b 1
  let a150 := a149.bump b 1
  let a151 := a150.bump b 1
  let a152 := a151.plus a137
  let a153 := IntWord.const 38
  let a154 := IntWord.const 1153
  let a155 := a154.times a8
  let a156 := a153.times (IntWord.const 400000)
  let a157 := a156.bump b 153
  let a158 := a157.plus a155
  let a159 := a8.times a158
  let a160 := a38.times a17
  let a161 := a160.times (IntWord.const 2000000000000)
  let a162 := a161.bump b 153
  let a163 := a162.bump b 9
  let a164 := a163.bump b 9
  let a165 := a164.bump b 9
  let a166 := a165.bump b 1
  let a167 := a166.minus a69
  let a168 := a166.minus a167
  let a169 := a159.times a168
  let a170 := a169.times a17
  let a171 := a170.times (IntWord.const 100000000000000000)
  let a172 := a171.bump b 153
  let a173 := a172.bump b 9
  let a174 := a173.bump b 9
  let a175 := a174.bump b 9
  let a176 := a175.bump b 1
  let a177 := a176.bump b 1
  let a178 := a152.plus a177
  let a179 := a87.times a178
  let a180 := a167.times a18
  let a181 := IntWord.const 2023
  let a182 := a8.times a181
  let a183 := a182.times a17
  let a184 := a158.times a122
  let a185 := a184.times a17
  let a186 := a183.times (IntWord.const 1000000000000000000000)
  let a187 := a186.bump b 153
  let a188 := a187.bump b 9
  let a189 := a188.bump b 9
  let a190 := a189.bump b 1
  let a191 := a190.plus a185
  let a192 := a37.times a38
  let a193 := a192.times a17
  let a194 := a193.times (IntWord.const 2000000000000)
  let a195 := a194.bump b 153
  let a196 := a195.bump b 9
  let a197 := a196.bump b 9
  let a198 := a197.bump b 9
  let a199 := a198.bump b 1
  let a200 := a199.minus a167
  let a201 := a8.times a200
  let a202 := a191.bump b 9
  let a203 := a202.bump b 1
  let a204 := a201.times (IntWord.const 5000000)
  let a205 := a203.plus a204
  let a206 := a180.times a205
  let a207 := a206.times (IntWord.const 400000000000000000000000000000000000)
  let a208 := a207.bump b 153
  let a209 := a208.bump b 153
  let a210 := a209.bump b 153
  let a211 := a210.bump b 9
  let a212 := a211.bump b 9
  let a213 := a212.bump b 9
  let a214 := a213.bump b 9
  let a215 := a214.bump b 9
  let a216 := a215.bump b 9
  let a217 := a216.bump b 1
  let a218 := a217.bump b 1
  let a219 := a218.bump b 1
  let a220 := a219.bump b 1
  let a221 := a179.plus a220
  let a222 := a0.times a17
  let a223 := a222.times (IntWord.const 2000000000000)
  let a224 := a223.bump b 153
  let a225 := a224.bump b 9
  let a226 := a225.bump b 9
  let a227 := a226.bump b 1
  let a228 := a227.bump b 1
  let a229 := a69.minus a228
  let a230 := a18.times a17
  let a231 := a229.times a230
  let a232 := a231.times (IntWord.const 40000000000000000000000000000000000000000000000000000000000000000)
  let a233 := a232.bump b 153
  let a234 := a233.bump b 153
  let a235 := a234.bump b 153
  let a236 := a235.bump b 153
  let a237 := a236.bump b 153
  let a238 := a237.bump b 9
  let a239 := a238.bump b 9
  let a240 := a239.bump b 9
  let a241 := a240.bump b 9
  let a242 := a241.bump b 9
  let a243 := a242.bump b 9
  let a244 := a243.bump b 9
  let a245 := a244.bump b 9
  let a246 := a245.bump b 9
  let a247 := a246.bump b 1
  let a248 := a247.bump b 1
  let a249 := a248.bump b 1
  let a250 := a249.bump b 1
  let a251 := a250.bump b 1
  let a252 := a251.bump b 1
  let a253 := a221.plus a252
  let a254 := IntWord.const levy
  let a255 := a254.times a98
  let a256 := a37.times a8
  let a257 := a10.plus a256
  let a258 := IntWord.const 13
  let a259 := a258.times a38
  let a260 := a257.times (IntWord.const 8)
  let a261 := a260.bump b 1
  let a262 := a259.bump b 153
  let a263 := a261.minus a262
  let a264 := a8.times a263
  let a265 := a264.times (IntWord.const 1250000)
  let a266 := a265.bump b 9
  let a267 := a266.bump b 9
  let a268 := a117.bump b 153
  let a269 := a267.minus a268
  let a270 := a255.times a269
  let a271 := a270.times (IntWord.const 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a272 := a271.bump b 153
  let a273 := a272.bump b 153
  let a274 := a273.bump b 153
  let a275 := a274.bump b 153
  let a276 := a275.bump b 153
  let a277 := a276.bump b 153
  let a278 := a277.bump b 153
  let a279 := a278.bump b 153
  let a280 := a279.bump b 9
  let a281 := a280.bump b 9
  let a282 := a281.bump b 9
  let a283 := a282.bump b 9
  let a284 := a283.bump b 9
  let a285 := a284.bump b 9
  let a286 := a285.bump b 9
  let a287 := a286.bump b 9
  let a288 := a287.bump b 9
  let a289 := a288.bump b 9
  let a290 := a289.bump b 9
  let a291 := a290.bump b 9
  let a292 := a291.bump b 9
  let a293 := a292.bump b 9
  let a294 := a293.bump b 1
  let a295 := a294.bump b 1
  let a296 := a295.bump b 1
  let a297 := a296.bump b 1
  let a298 := a297.bump b 1
  let a299 := a298.bump b 1
  let a300 := a299.bump b 1
  let a301 := a253.minus a300
  IntWord.pass b 1683 a301
def cell1_ok (percent levy : ℕ) : Proves 3 100000 (cell1 percent levy) (fun u => 0 ≤ case1 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case1,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![153,9,1]
  let b := 511
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 2500000
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 100000
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 500000
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p21 := p20.mul p0
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p23 := p22.mul p8
  have p24 := p21.lift 0
  have p25 := p23.lift 1
  have p26 := p24.add p25 (by decide +kernel)
  have p27 := p26.mul p0
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p29 := p28.mul p8
  have p30 := p29.scale 2500
  have p31 := p30.lift 1
  have p32 := p31.lift 1
  have p33 := p27.add p32 (by decide +kernel)
  have p34 := p17.mul p33
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p36 := p35.mul p8
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := hr 2
  have p39 := p37.scale 100000
  have p40 := p39.lift 2
  have p41 := p40.add p38 (by decide +kernel)
  have p42 := p9.lift 1
  have p43 := p42.add p0 (by decide +kernel)
  have p44 := p41.mul p43
  have p45 := p36.mul p44
  have p46 := p45.mul p38
  have p47 := p34.scale 8
  have p48 := p47.lift 2
  have p49 := p48.lift 2
  have p50 := p46.lift 0
  have p51 := p50.lift 1
  have p52 := p51.lift 1
  have p53 := p49.add p52 (by decide +kernel)
  have p54 := p17.scale 2000000000000
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.lift 1
  have p58 := p57.lift 2
  have p59 := p58.lift 2
  have p60 := p59.sub p53 (by decide +kernel)
  have p61 := p0.mul p60
  have p62 := p8.mul p44
  have p63 := p62.mul p38
  have p64 := p63.scale 100000000
  have p65 := p64.lift 0
  have p66 := p65.lift 1
  have p67 := p66.lift 1
  have p68 := p67.lift 1
  have p69 := p61.sub p68 (by decide +kernel)
  have p70 := p69.mul p17
  have p71 := p19.scale 800000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 2
  have p75 := p74.lift 2
  have p76 := p75.add p70 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p78 := p77.mul p69
  have p79 := p78.mul p69
  have p80 := p76.scale 2000000000000000000
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p82.lift 1
  have p84 := p83.lift 1
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.sub p79 (by decide +kernel)
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p89 := p8.mul p88
  have p90 := p89.mul p18
  have p91 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p93 := p92.mul p8
  have p94 := p91.scale 2500
  have p95 := p94.lift 0
  have p96 := p95.add p93 (by decide +kernel)
  have p97 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p99 := p97.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p101 := p99.mul p100
  have p102 := p101.mul p0
  have p103 := p102.mul p8
  have p104 := p9.sub p99 (by decide +kernel)
  have p105 := p0.mul p0
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p107 := p106.mul p38
  have p108 := p7.scale 10000000
  have p109 := p108.lift 2
  have p110 := p109.sub p107 (by decide +kernel)
  have p111 := p8.mul p110
  have p112 := p111.mul p0
  have p113 := p105.scale 10000000
  have p114 := p113.lift 0
  have p115 := p114.lift 2
  have p116 := p112.lift 1
  have p117 := p115.add p116 (by decide +kernel)
  have p118 := p104.mul p117
  have p119 := p103.scale 10000000
  have p120 := p119.lift 1
  have p121 := p120.lift 2
  have p122 := p121.add p118 (by decide +kernel)
  have p123 := p37.mul p122
  have p124 := p123.mul p18
  have p125 := p8.mul p87
  have p126 := p124.scale 4000000000000000000
  have p127 := p126.lift 0
  have p128 := p127.lift 0
  have p129 := p128.lift 1
  have p130 := p129.lift 1
  have p131 := p130.lift 1
  have p132 := p131.lift 1
  have p133 := p132.lift 2
  have p134 := p133.lift 2
  have p135 := p134.lift 2
  have p136 := p135.sub p125 (by decide +kernel)
  have p137 := p96.mul p136
  have p138 := p90.scale 8000000000000000000000000000000000000000
  have p139 := p138.lift 0
  have p140 := p139.lift 0
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 1
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p150.lift 2
  have p152 := p151.add p137 (by decide +kernel)
  have p153 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p154 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p155 := p154.mul p8
  have p156 := p153.scale 400000
  have p157 := p156.lift 0
  have p158 := p157.add p155 (by decide +kernel)
  have p159 := p8.mul p158
  have p160 := p38.mul p17
  have p161 := p160.scale 2000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 2
  have p167 := p166.sub p69 (by decide +kernel)
  have p168 := p166.sub p167 (by decide +kernel)
  have p169 := p159.mul p168
  have p170 := p169.mul p17
  have p171 := p170.scale 100000000000000000
  have p172 := p171.lift 0
  have p173 := p172.lift 1
  have p174 := p173.lift 1
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.lift 2
  have p178 := p152.add p177 (by decide +kernel)
  have p179 := p87.mul p178
  have p180 := p167.mul p18
  have p181 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p182 := p8.mul p181
  have p183 := p182.mul p17
  have p184 := p158.mul p122
  have p185 := p184.mul p17
  have p186 := p183.scale 1000000000000000000000
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p189.lift 2
  have p191 := p190.add p185 (by decide +kernel)
  have p192 := p37.mul p38
  have p193 := p192.mul p17
  have p194 := p193.scale 2000000000000
  have p195 := p194.lift 0
  have p196 := p195.lift 1
  have p197 := p196.lift 1
  have p198 := p197.lift 1
  have p199 := p198.lift 2
  have p200 := p199.sub p167 (by decide +kernel)
  have p201 := p8.mul p200
  have p202 := p191.lift 1
  have p203 := p202.lift 2
  have p204 := p201.scale 5000000
  have p205 := p203.add p204 (by decide +kernel)
  have p206 := p180.mul p205
  have p207 := p206.scale 400000000000000000000000000000000000
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 0
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 1
  have p217 := p216.lift 2
  have p218 := p217.lift 2
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p179.add p220 (by decide +kernel)
  have p222 := p0.mul p17
  have p223 := p222.scale 2000000000000
  have p224 := p223.lift 0
  have p225 := p224.lift 1
  have p226 := p225.lift 1
  have p227 := p226.lift 2
  have p228 := p227.lift 2
  have p229 := p69.sub p228 (by decide +kernel)
  have p230 := p18.mul p17
  have p231 := p229.mul p230
  have p232 := p231.scale 40000000000000000000000000000000000000000000000000000000000000000
  have p233 := p232.lift 0
  have p234 := p233.lift 0
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 0
  have p238 := p237.lift 1
  have p239 := p238.lift 1
  have p240 := p239.lift 1
  have p241 := p240.lift 1
  have p242 := p241.lift 1
  have p243 := p242.lift 1
  have p244 := p243.lift 1
  have p245 := p244.lift 1
  have p246 := p245.lift 1
  have p247 := p246.lift 2
  have p248 := p247.lift 2
  have p249 := p248.lift 2
  have p250 := p249.lift 2
  have p251 := p250.lift 2
  have p252 := p251.lift 2
  have p253 := p221.add p252 (by decide +kernel)
  have p254 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p255 := p254.mul p98
  have p256 := p37.mul p8
  have p257 := p10.add p256 (by decide +kernel)
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p259 := p258.mul p38
  have p260 := p257.scale 8
  have p261 := p260.lift 2
  have p262 := p259.lift 0
  have p263 := p261.sub p262 (by decide +kernel)
  have p264 := p8.mul p263
  have p265 := p264.scale 1250000
  have p266 := p265.lift 1
  have p267 := p266.lift 1
  have p268 := p117.lift 0
  have p269 := p267.sub p268 (by decide +kernel)
  have p270 := p255.mul p269
  have p271 := p270.scale 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p272 := p271.lift 0
  have p273 := p272.lift 0
  have p274 := p273.lift 0
  have p275 := p274.lift 0
  have p276 := p275.lift 0
  have p277 := p276.lift 0
  have p278 := p277.lift 0
  have p279 := p278.lift 0
  have p280 := p279.lift 1
  have p281 := p280.lift 1
  have p282 := p281.lift 1
  have p283 := p282.lift 1
  have p284 := p283.lift 1
  have p285 := p284.lift 1
  have p286 := p285.lift 1
  have p287 := p286.lift 1
  have p288 := p287.lift 1
  have p289 := p288.lift 1
  have p290 := p289.lift 1
  have p291 := p290.lift 1
  have p292 := p291.lift 1
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 2
  have p296 := p295.lift 2
  have p297 := p296.lift 2
  have p298 := p297.lift 2
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p253.sub p300 (by decide +kernel)
  refine p301.yes (m:=1683) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=153) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def tree1 : Tree 3 :=
  (Bits.readTree 3 0x270173900000400a8c0b0d40186a000015000e102004100791830082001c202)
def pass1 : tree1.run (check cell1) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel
theorem result1 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case1 δ z T p :=
  verify cell1 case1 cell1_ok _ pass1 hx sp
end Mast
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Mast
open Coast
open Bay (Span)
open March (den askN spentN spend)
open Fold (ask loss)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}
structure Basin (δ z T Q : ℝ) : Prop where
  span : Span δ
  nz : 0 < z
  uz : z ≤ 0.144
  nt : 0 ≤ T
  ut : T ≤ 0.62
  small : Q+1.625*T ≤ 1+2*δ
  big : floor δ z T ≤ δ*Q
  mass : 3*z ≤ Q
namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.63 ≤ quad δ := by unfold quad; linarith only [s.large]
lemma uw : quad δ ≤ 0.7 := by unfold quad; linarith only [s.top]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.68 ≤ tilt δ := by unfold tilt; linarith only [s.large]
lemma ut : tilt δ ≤ 1.8 := by unfold tilt; linarith only [s.top]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice
namespace Basin
variable (r : Basin δ z T Q)
include r
lemma pd : 0 < δ := r.span.pd
lemma nd : 0 ≤ δ := r.pd.le
lemma q1 : Q ≤ 1.044 := by linarith only [r.small,r.nt,r.span.top]
lemma sp : 0 ≤ spare δ z T := by
  unfold spare
  linarith only [r.big,mul_le_mul_of_nonneg_left r.small r.nd]
lemma box : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T] := by
  intro i
  fin_cases i <;> norm_num <;> constructor <;>
    linarith only [r.span.large,r.span.top,r.uz,r.nz,r.ut,r.nt]
lemma value (np : 0 ≤ p) (up : p ≤ 1) : base δ z T p ≤ δ*Q := by
  unfold base
  linarith only [mul_le_mul_of_nonneg_left r.big (sub_nonneg.mpr up),
    mul_le_mul_of_nonneg_left r.mass (mul_nonneg np r.nd)]
end Basin
def left (Q z ρ C q : ℝ) := Q-((z+ρ*z*z)+q-C*q*q)
def Out (δ z T Q ρ C q E : ℝ) :=
  z-q ≤ δ*(phi δ Q T-phi δ (left Q z ρ C q) (T+q-E))
lemma scale {D F G : ℝ} (e : z*(D-F)-δ*G*E = q*D) :
    angle δ z T D F G E ρ C u =
    ((δ*(1.08+quad δ*(0-((z+ρ*z*z)+q-C*q*q))+tilt δ*(T+q-E))*
      ((z+ρ*z*z)+q-C*q*q)+δ*(E-q)*(2.023+(T+(T+q-E)))+(q-z))+
      (2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q))*u)*D^4 := by
  unfold angle
  rw [e]
  dsimp only
  ring
open SpanPrice
lemma growing (s : Span δ) (zq : q ≤ z) (nz : 0 ≤ z) (uz : z ≤ 0.144) (lq : -0.05 ≤ q)
    (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) :
    0 ≤ 2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q) := by
  have k := mul_le_mul_of_nonneg_right uc (sq_nonneg q)
  have n := mul_nonneg nr (sq_nonneg z)
  have i := mul_nonneg (pt s).le ne
  rcases le_total q 0 with h|h
  · have a : 1.175*q ≤ (z+ρ*z*z)+q-C*q*q := by
      linarith only [nz,k,n,mul_nonneg (sub_nonneg.mpr lq) (neg_nonneg.mpr h)]
    linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
      mul_le_mul_of_nonpos_right (uw s) h,mul_le_mul_of_nonpos_right (lt s) h,h]
  have a : 1.49*q ≤ (z+ρ*z*z)+q-C*q*q := by
    linarith only [k,n,mul_le_mul_of_nonneg_right (zq.trans uz) h,h,zq]
  linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
    mul_le_mul_of_nonneg_right (lw s) h,mul_le_mul_of_nonneg_right (ut s) h,h]
lemma Basin.convert {D F G : ℝ} (r : Basin δ z T Q)
    (v : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ angle δ z T D F G E ρ C (base δ z T p))
    (pd : 0 < D) (e : z*(D-F)-δ*G*E = q*D)
    (zq : q ≤ z) (lq : -0.05 ≤ q) (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) :
    Out δ z T Q ρ C q E := by
  obtain ⟨p,np,up,b⟩ := v
  rw [scale e] at b
  have l := nonneg_of_mul_nonneg_left b (pow_pos pd 4)
  have j := mul_le_mul_of_nonneg_left (r.value np up)
    (growing r.span zq r.nz.le r.uz lq nr uc ne)
  unfold Out phi left
  linarith only [l,j]
structure Band (δ z T : ℝ) : Prop where
  s : Span δ
  pz : 0 < z
  uz : z ≤ 0.144
  nt : 0 ≤ T
  ut : T ≤ 0.62
  room : ask δ z T*T+1.9*z*z < 1.96*δ
namespace Band
variable (r : Band δ z T)
include r
lemma dn : 0 < den δ z :=
  mul_pos (sub_pos.mpr r.s.sd) (by linarith only [r.uz])
lemma ask_eq : den δ z*ask δ z T = δ*askN z T := by
  change den δ z*(δ*(2+T)*(1+z)/den δ z) = _
  rw [mul_div_cancel₀ _ r.dn.ne']
  unfold askN
  ring
lemma spent : spentN δ z T = den δ z*spend δ z T := by
  unfold spentN spend
  linarith only [congrArg (fun x => x*T) r.ask_eq]
lemma askpos : 0 ≤ ask δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  exact div_nonneg (by positivity) r.dn.le
lemma asklo : 0.92 ≤ den δ z := by
  unfold den
  have a : 0.978 ≤ 1-δ := by linarith only [r.s.top]
  have b : 0.942 ≤ 1-0.4*z := by linarith only [r.uz]
  linarith only [mul_le_mul a b (by norm_num) (by linarith only [a] : 0 ≤ 1-δ)]
lemma asks : ask δ z T ≤ 0.1 := by
  apply le_of_mul_le_mul_left _ r.dn
  rw [r.ask_eq]
  have n : askN z T ≤ 2.62*1.144 :=
    mul_le_mul (by linarith only [r.ut]) (by linarith only [r.uz]) (by linarith only [r.pz]) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left n r.s.pd.le,r.s.top,r.asklo]
lemma sf0 : 0 ≤ spend δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  have := r.askpos
  unfold spend
  positivity
lemma sf1 : spend δ z T ≤ 1.04*δ := by
  unfold spend
  linarith only [r.room,mul_le_mul_of_nonneg_right r.uz r.s.pd.le,sq_nonneg z,r.s.pd]
lemma enough : z*spend δ z T+ask δ z T*T ≤ 2.3*δ := by
  linarith only [r.room,sq_nonneg z,mul_le_mul r.uz r.sf1 r.sf0 (by norm_num),r.s.pd]
lemma cheap (ne : 0 ≤ E) (et : E ≤ T) :
    -0.05 ≤ z*(1-spend δ z T)-ask δ z T*E ∧ z*(1-spend δ z T)-ask δ z T*E ≤ z := by
  have e := mul_le_mul_of_nonneg_left et r.askpos
  have a : spend δ z T ≤ 1 := by linarith only [r.sf1,r.s.top]
  constructor
  · linarith only [e,r.room,r.s.top,sq_nonneg z,mul_nonneg r.pz.le (sub_nonneg.mpr a)]
  linarith only [mul_nonneg r.pz.le r.sf0,mul_nonneg r.askpos ne]
lemma charge (E : ℝ) :
    z*(den δ z-spentN δ z T)-δ*askN z T*E =
      (z*(1-spend δ z T)-ask δ z T*E)*den δ z := by
  rw [r.spent,← r.ask_eq]
  ring
end Band
def timing (δ z T γ ρ C L : ℝ) :=
  0 ≤ γ ∧ γ ≤ 0.1 ∧ 0 ≤ L ∧ z*L+γ*T ≤ 2.3*δ ∧
    0.84 ≤ ρ ∧ ρ ≤ 1 ∧ 2.9 ≤ C ∧ C ≤ 3.5
def Ends (δ z T Q γ ρ C L : ℝ) :=
  timing δ z T γ ρ C L ∧
  Out δ z T Q ρ C (z*(1-L)-γ*0) 0 ∧ Out δ z T Q ρ C (z*(1-L)-γ*T) T
lemma Basin.low (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (ask δ z T) 0.84 2.9 (spend δ z T) := by
  have i := b.cheap le_rfl b.nt
  have j := b.cheap b.nt le_rfl
  exact ⟨⟨b.askpos,b.asks,b.sf0,b.enough,le_rfl,by norm_num,le_rfl,by norm_num⟩,
    r.convert (result0 r.box r.sp) b.dn (b.charge 0) i.2 i.1 (by norm_num) (by norm_num) le_rfl,
    r.convert (result1 r.box r.sp) b.dn (b.charge T) j.2 j.1 (by norm_num) (by norm_num) b.nt⟩
lemma Basin.high (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (Bay.upper δ z T) 1 3.5 0 := by
  have a : Out δ z T Q 1 3.5 z 0 := r.convert (result2 r.box r.sp) b.dn
    (by ring) le_rfl (by linarith only [r.nz]) zero_le_one le_rfl le_rfl
  refine ⟨?_,by simpa using a,?_⟩
  · unfold Bay.upper
    split
    · exact ⟨b.askpos,b.asks,le_rfl,by linarith only [b.enough,mul_nonneg b.pz.le b.sf0],by norm_num,le_rfl,by norm_num,le_rfl⟩
    next n =>
      have k : 0 ≤ wave z T := by unfold wave; linarith only [r.nz,r.nt]
      have m : wave z T ≤ 4.02 := by unfold wave; linarith only [r.uz,r.ut]
      have u : T ≤ 0.5 := by linarith only [n,r.small,r.mass,r.span.top]
      have g : Bay.Reef.fee δ z T = δ*wave z T := rfl
      rw [g]
      exact ⟨mul_nonneg r.nd k,
        (mul_le_mul r.span.top m k (by norm_num)).trans (by norm_num),le_rfl,
        by linarith only [mul_le_mul_of_nonneg_left (mul_le_mul m u r.nt (by norm_num : (0:ℝ) ≤ 4.02)) r.nd,r.nd],
        by norm_num,le_rfl,by norm_num,le_rfl⟩
  unfold Bay.upper
  split
  next l =>
    have bx : Inside 100000 ![(1428,2174),(0,8050),(0,62000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.large,r.span.top,r.nz,l,r.nt,r.ut]
    refine r.convert (result3 bx r.sp) b.dn ?_ ?_ ?_ zero_le_one le_rfl r.nt
    · rw [← b.ask_eq]
      ring
    · linarith only [mul_nonneg b.askpos r.nt]
    linarith only [r.nz,b.room,r.span.top,sq_nonneg z]
  next g =>
    have bx : Inside 100000 ![(1428,2174),(8050,14400),(0,62000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.large,r.span.top,r.uz,g,r.nt,r.ut]
    have k : 0 ≤ wave z T := by unfold wave; linarith only [r.nz,r.nt]
    have m : wave z T ≤ 4.02 := by unfold wave; linarith only [r.uz,r.ut]
    rw [show Bay.Reef.fee δ z T = δ*wave z T from rfl]
    refine r.convert (result5 bx r.sp) zero_lt_one (by ring)
      (by linarith only [mul_nonneg (mul_nonneg r.nd k) r.nt]) ?_ zero_le_one le_rfl r.nt
    linarith only [g,mul_le_mul (mul_le_mul r.span.top m k (by norm_num)) r.ut
      r.nt (by norm_num : (0:ℝ) ≤ 0.02174*4.02)]
def HalfOut (δ z T q E : ℝ) :=
  z-q ≤ δ*(phi δ (2*z) T-psi (T+q-E))
lemma Band.expand (b : Band δ z T) (c : 0 ≤ finalTerm δ z T E) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*E) E := by
  unfold finalTerm at c
  dsimp only at c
  rw [b.charge E] at c
  generalize z*(1-spend δ z T)-ask δ z T*E = w at c ⊢
  unfold HalfOut
  apply le_of_mul_le_mul_right _ (mul_pos b.dn b.dn)
  unfold psi
  linarith only [c]
lemma Band.two (b : Band δ z T) (h : z ≤ 2.48*δ) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*0) 0 ∧
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*T) T := by
  have l := div_nonneg b.pz.le b.s.pd.le
  have r := (div_le_iff₀ b.s.pd).mpr h
  have g : Inside 100000 ![(1428,2174),(0,248000),(0,62000)] ![δ,z/δ,T] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [b.s.large,b.s.top,l,r,b.nt,b.ut]
  have c := result6 g
  have d := result7 g
  rw [mul_div_cancel₀ _ b.s.pd.ne'] at c d
  exact ⟨b.expand c,b.expand d⟩
end Mast
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Mast
open Coast
open Bay (Span)
open March (den askN spentN spend)
open Fold (ask loss)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}
open SpanPrice
variable {X Y U V i q₀ q₁ : ℝ}
def mix (i a b : ℝ) := (1-i)*a+i*b
lemma bridged (nt : 0 ≤ T) (ne : 0 ≤ E) (et : E ≤ T) :
    ∃ i, 0 ≤ i ∧ i ≤ 1 ∧ i*T=E := by
  rcases nt.eq_or_lt with e|p
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  exact ⟨E/T,div_nonneg ne p.le,(div_le_one p).mpr et,div_mul_cancel₀ _ p.ne'⟩
lemma mix_left (ni : 0 ≤ i) (ui : i ≤ 1) (nc : 0 ≤ C) :
    left Q z ρ C (mix i x y) ≤ mix i (left Q z ρ C x) (left Q z ρ C y) := by
  unfold left mix
  linarith only [mul_nonneg (mul_nonneg nc (mul_nonneg ni (sub_nonneg.mpr ui))) (sq_nonneg (x-y))]
lemma mix_phi (s : Span δ) (ni : 0 ≤ i) (ui : i ≤ 1)
    (u : V ≤ U) (h : tilt δ*(Y-X) ≤ U-V) :
    phi δ (mix i X Y) (mix i U V) ≤ mix i (phi δ X U) (phi δ Y V) := by
  have b : 0 ≤ quad δ*(X-Y)^2+(U-V)*(U-V-tilt δ*(Y-X)) :=
    add_nonneg (mul_nonneg (pw s).le (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h))
  unfold phi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) b]
lemma phi_diff (δ X Y U V : ℝ) :
    phi δ Y V-phi δ X U =
      (Y-X)*(1.08+quad δ*(X+Y)+tilt δ*V)+(V-U)*(2.023+tilt δ*X+U+V) := by
  unfold phi
  ring
lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.05 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]
lemma safe_left (r : Basin δ z T Q) (n : -0.05 ≤ q) (u : q ≤ z)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1) (nc : 0 ≤ C) (uc : C ≤ 3.5) :
    0 ≤ left Q z ρ C q ∧ left Q z ρ C q ≤ 1.2 := by
  have q2 : q*q ≤ 0.021 := by
    linarith only [mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr (u.trans r.uz)),u,r.uz]
  unfold left
  constructor
  · linarith only [mul_nonneg nc (sq_nonneg q),mul_le_mul_of_nonneg_right ur (sq_nonneg z),
      mul_le_mul_of_nonneg_right r.uz r.nz.le,r.mass,r.nz,u]
  linarith only [r.q1,r.nz,n,mul_nonneg nr (sq_nonneg z),
    mul_le_mul_of_nonneg_right uc (sq_nonneg q),q2]
lemma combine (ni : 0 ≤ i) (ui : i ≤ 1) (nd : 0 ≤ δ)
    (h0 : z-q₀ ≤ δ*(p-X)) (h1 : z-q₁ ≤ δ*(p-Y))
    (h : u ≤ mix i X Y) :
    z-mix i q₀ q₁ ≤ δ*(p-u) := by
  unfold mix at *
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ui),
    mul_le_mul_of_nonneg_left h1 ni,mul_le_mul_of_nonneg_left h nd]
lemma chord (r : Basin δ z T Q) (nh : 0 ≤ C) (uh : C ≤ 3.5)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1)
    (n1 : -0.05 ≤ q₁) (z0 : q₀ ≤ z) (ord : q₁ ≤ q₀) (step : q₀-q₁ ≤ 0.1*T)
    (p0 : Out δ z T Q ρ C q₀ 0) (p1 : Out δ z T Q ρ C q₁ T)
    (ni : 0 ≤ i) (ui : i ≤ 1) (et : i*T=E) :
    Out δ z T Q ρ C (mix i q₀ q₁) E := by
  let q := mix i q₀ q₁
  let U := T+q₀-0
  let V := T+q₁-T
  let X := left Q z ρ C q₀
  let Y := left Q z ρ C q₁
  have yx : Y-X ≤ 1.35*(q₀-q₁) := by
    have b : -0.35 ≤ C*(q₁+q₀) := by
      linarith only [uh,mul_le_mul_of_nonneg_left (by linarith only [n1,ord] : -0.1 ≤ q₁+q₀) nh]
    unfold Y X left
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr ord)]
  have h : tilt δ*(Y-X) ≤ U-V := by
    unfold U V
    linarith only [mul_le_mul_of_nonneg_left yx (pt r.span).le,
      mul_le_mul_of_nonneg_right (ut r.span) (sub_nonneg.mpr ord),step,ord]
  have a := mix_phi r.span ni ui
    (show V ≤ U by unfold V U; linarith only [ord,r.nt]) h
  have fq : q₁ ≤ q := by
    unfold q mix
    linarith only [mul_nonneg (sub_nonneg.mpr ui) (sub_nonneg.mpr ord)]
  have gq : q ≤ q₀ := by
    unfold q mix
    linarith only [mul_nonneg ni (sub_nonneg.mpr ord)]
  have ru : -0.05 ≤ mix i U V := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (show V ≤ U by
      unfold V U; linarith only [ord,r.nt]) (sub_nonneg.mpr ui),
      show -0.05 ≤ V by unfold V; linarith only [n1]]
  have b := phi_rise r.span (safe_left r (n1.trans fq) (gq.trans z0) nr ur nh uh).1
    (mix_left ni ui nh) ru
  have e : T+q-E=mix i U V := by unfold U V q mix; linarith only [et]
  unfold Out at *
  apply combine ni ui r.nd p0 p1
  rw [e]
  exact b.trans a
lemma interval (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T) :
    Out δ z T Q ρ C (z*(1-L)-γ*E) E := by
  obtain ⟨⟨ng,ug,nl,cap,nr,ur,nc,uc⟩,p0,p1⟩ := u
  obtain ⟨i,ni,ui,f⟩ := bridged r.nt ne et
  have c := chord r (by linarith only [nc] : 0 ≤ C) uc (by linarith only [nr] : 0 ≤ ρ) ur
    (by linarith only [cap,r.span.small,r.nz] : -0.05 ≤ z*(1-L)-γ*T)
    (by linarith only [mul_nonneg r.nz.le nl] : z*(1-L)-γ*0 ≤ z)
    (by linarith only [mul_nonneg ng r.nt]) (by linarith only [mul_le_mul_of_nonneg_right ug r.nt])
    p0 p1 ni ui f
  rw [show mix i (z*(1-L)-γ*0) (z*(1-L)-γ*T) = z*(1-L)-γ*E by
    unfold mix; rw [← f]; ring] at c
  exact c
lemma later (r : Basin δ z T Q) (h : timing δ z T γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (l : -0.05 ≤ q) (u : q ≤ j) (m : j ≤ z) (cash : Out δ z T Q ρ C q E) :
    Out δ z T Q ρ C j E := by
  obtain ⟨ng,ug,nl,cap,nr,ur,nc,uc⟩ := h
  let X := left Q z ρ C q
  let Y := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  have n : 0 ≤ C := by linarith
  have v : 0 ≤ ρ := by linarith
  have a : Y-X ≤ j-q := by
    have t : C*(j+q) ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_left
        (by linarith only [m,u,r.uz] : j+q ≤ 0.288) n,uc]
    unfold X Y left
    linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr u)]
  have x1 : 0 ≤ X ∧ X ≤ 1.2 := safe_left r l (u.trans m) v ur n uc
  have y1 : 0 ≤ Y ∧ Y ≤ 1.2 := safe_left r (l.trans u) m v ur n uc
  have u1 : U ≤ 0.8 := by unfold U; linarith only [u,m,r.uz,r.ut,ne]
  have v1 : -0.05 ≤ V ∧ V ≤ 0.8 := by unfold V; constructor <;>
    linarith only [l,u,m,r.uz,r.ut,ne,et]
  have k0 : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le (add_nonneg x1.1 y1.1),
      mul_le_mul_of_nonneg_left v1.1 (pt r.span).le,ut r.span]
  have k1 : 1.08+quad δ*(X+Y)+tilt δ*V ≤ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add x1.2 y1.2) (pw r.span).le,
      mul_le_mul_of_nonneg_left v1.2 (pt r.span).le,ut r.span,uw r.span]
  have k2 : 2.023+tilt δ*X+U+V ≤ 6 := by
    linarith only [mul_le_mul_of_nonneg_left x1.2 (pt r.span).le,ut r.span,u1,v1.2]
  have k3 : phi δ Y V-phi δ X U ≤ 11*(j-q) := by
    rw [phi_diff,show V-U=j-q by unfold U V; ring]
    linarith only [mul_le_mul_of_nonneg_right a k0,
      mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left k2 (sub_nonneg.mpr u)]
  have k4 := mul_le_mul_of_nonneg_left k3 r.nd
  change z-q ≤ δ*(phi δ Q T-phi δ X U) at cash
  change z-j ≤ δ*(phi δ Q T-phi δ Y V)
  linarith only [k4,cash,mul_le_mul_of_nonneg_right r.span.small (sub_nonneg.mpr u),
    mul_nonneg r.nd (sub_nonneg.mpr u)]
lemma pay (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (m : j ≤ z) (cash : z ≤ j+γ*E+z*L) :
    Out δ z T Q ρ C j E := by
  have l : -0.05 ≤ z*(1-L)-γ*E := by
    linarith only [u.1.2.2.2.1,r.span.small,r.nz,mul_le_mul_of_nonneg_left et u.1.1]
  exact later r u.1 ne et l (by linarith only [cash]) m (interval r u ne et)
lemma mix_psi (ni : 0 ≤ i) (ui : i ≤ 1) :
    psi (mix i U V) ≤ mix i (psi U) (psi V) := by
  unfold psi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) (sq_nonneg (U-V))]
lemma half_pay (b : Band δ z T) (h : z ≤ 2.48*δ) (ne : 0 ≤ E) (et : E ≤ T)
    (uq : q ≤ z) (cash : z ≤ q+ask δ z T*E+z*spend δ z T) :
    HalfOut δ z T q E := by
  let j := z*(1-spend δ z T)-ask δ z T*E
  have u : j ≤ q := by unfold j; linarith only [cash]
  have w : HalfOut δ z T j E := by
    obtain ⟨a,d⟩ := b.two h
    obtain ⟨i,ni,ui,f⟩ := bridged b.nt ne et
    unfold HalfOut at a d ⊢
    rw [show j=mix i (z*(1-spend δ z T)-ask δ z T*0) (z*(1-spend δ z T)-ask δ z T*T) by
      unfold j mix; rw [← f]; ring]
    apply combine ni ui b.s.pd.le a d
    refine le_trans ?_ (mix_psi ni ui)
    apply le_of_eq
    congr 1
    unfold mix
    linarith only [f]
  have l : psi (T+q-E)-psi (T+j-E) ≤ 4*(q-j) := by
    unfold psi
    linarith only [mul_le_mul_of_nonneg_right
      (show 2.023+(T+q-E)+(T+j-E) ≤ 4 by linarith only [b.ut,b.uz,u,uq,ne]) (sub_nonneg.mpr u)]
  unfold HalfOut at *
  linarith only [w,mul_le_mul_of_nonneg_left l b.s.pd.le,
    mul_le_mul_of_nonneg_right b.s.small (sub_nonneg.mpr u),mul_nonneg b.s.pd.le (sub_nonneg.mpr u)]
lemma half_move (b : Band δ z T) (h : z ≤ 2.48*δ) (f : 2*z ≤ Q)
    (ne : 0 ≤ E) (et : E ≤ T) (uq : q ≤ z)
    (d1 : d=0 ∨ d=1)
    (cash : z ≤ q+ask δ z T*E+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ Q T-psi (T+q-E)) := by
  have v := phi_rise b.s (by linarith only [b.pz] : 0 ≤ 2*z) f (by linarith only [b.nt] : -0.05 ≤ T)
  have c : z ≤ q+ask δ z T*E+z*spend δ z T := by
    rw [show loss δ z T (ask δ z T) = z*spend δ z T by rfl] at cash
    rcases d1 with rfl|rfl <;> linarith only [cash,mul_nonneg b.pz.le b.sf0]
  exact (half_pay b h ne et uq c).trans (mul_le_mul_of_nonneg_left (sub_le_sub v le_rfl) b.s.pd.le)
lemma Band.fee_top (b : Band δ z T) : factor δ z ≤ 0.072 := by
  unfold factor
  linarith only [b.s.top,mul_le_mul b.uz b.uz b.pz.le (by norm_num : (0:ℝ) ≤ 0.144)]
lemma Band.fee_pos (b : Band δ z T) : 0 ≤ factor δ z := Bay.factor_nn b.s _
lemma Basin.residual (r : Basin δ z T Q) (b : Band δ z T)
    (x1 : 4*z-2*z*z-2*j ≤ X) (x2 : 0.964*Q-(2*z+z*z) ≤ X)
    (ju : j ≤ U) (lj : z-2.3*δ ≤ j) (nj : 0 ≤ j) :
    factor δ z ≤ δ*(2-factor δ z)*(1.08+quad δ*X+tilt δ*U) +
      δ*factor δ z*(2.023-1.8*z) := by
  obtain ⟨p,np,up,hp⟩ := result8 r.box r.sp
  have a : quad δ*(4*z-2*z*z) ≤ quad δ*X+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left x1 (pw r.span).le,
      mul_le_mul_of_nonneg_right (uw r.span) nj,mul_le_mul_of_nonneg_right (lt r.span) nj,
      mul_le_mul_of_nonneg_left ju (pt r.span).le,nj]
  have c : quad δ*(0.964*floor δ z T-(2*z+z*z)*δ)+δ*tilt δ*(z-2.3*δ) ≤
      δ*(quad δ*X+tilt δ*U) := by
    have d : 0.964*floor δ z T-(2*z+z*z)*δ ≤ δ*X := by
      linarith only [r.big,mul_le_mul_of_nonneg_left x2 r.nd]
    linarith only [mul_le_mul_of_nonneg_left d (pw r.span).le,
      mul_le_mul_of_nonneg_left (lj.trans ju) (mul_nonneg r.nd (pt r.span).le)]
  have q : δ*1.08+p*quad δ*δ*(4*z-2*z*z)+
      (1-p)*(quad δ*(0.964*floor δ z T-(2*z+z*z)*δ)+δ*tilt δ*(z-2.3*δ)) ≤
      δ*(1.08+quad δ*X+tilt δ*U) := by
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg np r.nd),
      mul_le_mul_of_nonneg_left c (sub_nonneg.mpr up)]
  unfold rebate at hp
  linarith only [hp,mul_le_mul_of_nonneg_left q (show 0 ≤ 2-factor δ z by linarith only [b.fee_top])]
lemma phi_below (s : Span δ) (nx : -0.144 ≤ X) (xy : X ≤ Y) (u : 0 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have h : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add nx (nx.trans xy)) (pw s).le,
      uw s,mul_nonneg (pt s).le u]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) h]
lemma guard (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (jq : q ≤ j) (uj : j ≤ z) (sc : j-q ≤ factor δ z*h)
    (lj : z-2.3*δ ≤ j) (et : E ≤ T) (u : timing δ z T γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q) :
    j-q ≤ δ*(phi δ (left Q z ρ C j) (T+j-E)-phi δ X (T+q-E)) := by
  let Y := left Q z ρ C q-2*h
  let Z := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  let n := factor δ z
  have h1 := b.fee_top
  have nj := nq.trans jq
  have k : 0 ≤ C := by linarith only [u.2.2.2.2.2.2.1]
  have v : 0 ≤ ρ := by linarith only [u.2.2.2.2.1]
  have m : ρ ≤ 1 := u.2.2.2.2.2.1
  have yx : X ≤ Y := by unfold Y; linarith only [ux]
  have ly : -z ≤ Y := by linarith only [lx,yx,nq]
  have lt : Y+((2-n)*h) ≤ Z := by
    unfold Y Z n left
    linarith only [sc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nq jq 2) k]
  have a : 4*z-2*z*z-2*j ≤ Y+Z := by
    unfold Y Z left
    linarith only [ph,jq,mul_nonneg k (sq_nonneg q),mul_nonneg k (sq_nonneg j),
      mul_le_mul_of_nonneg_right m (sq_nonneg z),mul_le_mul_of_nonneg_right r.uz r.nz.le,r.nz]
  have c : 0.964*Q-(2*z+z*z) ≤ Y+Z := by
    unfold Z left
    linarith only [sc,sh,mul_le_mul_of_nonneg_right h1 nh,
      lx.trans yx,mul_nonneg k (sq_nonneg j),
      mul_le_mul_of_nonneg_right m (sq_nonneg z)]
  have ny : 0 ≤ Y+Z := by linarith only [a,uj,r.nz,mul_le_mul_of_nonneg_right r.uz r.nz.le]
  have ju : j ≤ V := by unfold V; linarith only [et]
  have nu : 0 ≤ U := by unfold U; linarith only [et,nq]
  have nv := nj.trans ju
  have sub : V-U=j-q := by unfold V U; ring
  have l := r.residual b a c ju lj nj
  have ab : 0 ≤ 1.08+quad δ*(Y+Z)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le ny,mul_nonneg (pt r.span).le nv]
  have ac : 2.023-1.8*z ≤ 2.023+tilt δ*Y+U+V := by
    linarith only [nu,nv,mul_le_mul_of_nonneg_left ly (pt r.span).le,
      mul_le_mul_of_nonneg_right (SpanPrice.ut r.span) r.nz.le]
  have p : (2-n)*h*(1.08+quad δ*(Y+Z)+tilt δ*V)+(j-q)*(2.023-1.8*z)
      ≤ phi δ Z V-phi δ X U := by
    linarith only [phi_diff δ Y Z U V,phi_below r.span (by linarith only [lx,r.uz,nq]) yx nu,
      mul_le_mul_of_nonneg_right (show (2-n)*h ≤ Z-Y by linarith only [lt]) ab,
      mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr jq),
      congrArg (fun x => x*(2.023+tilt δ*Y+U+V)) sub]
  have low : 0 ≤ 1-δ*(2.023-1.8*z) := by
    linarith only [r.span.top,mul_nonneg r.nd r.nz.le]
  change j-q ≤ δ*(phi δ Z V-phi δ X U)
  unfold n at p
  linarith only [mul_le_mul_of_nonneg_right l nh,mul_le_mul_of_nonneg_right sc low,
    mul_le_mul_of_nonneg_left p r.nd]
lemma refund (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (u : Ends δ z T Q γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q)
    (price : z ≤ q+γ*E+factor δ z*h+z*L) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  let j := min z (q+factor δ z*h)
  have jq : q ≤ j := le_min uq (le_add_of_nonneg_right (mul_nonneg b.fee_pos nh))
  have uj : j ≤ z := min_le_left ..
  have sc : j-q ≤ factor δ z*h := sub_le_iff_le_add'.mpr (min_le_right ..)
  have p : z ≤ j+γ*E+z*L := by
    unfold j
    rcases le_total z (q+factor δ z*h) with i|i
    · rw [min_eq_left i]
      linarith only [mul_nonneg u.1.1 ne,mul_nonneg r.nz.le u.1.2.2.1]
    rw [min_eq_right i]
    linarith only [price]
  have lj : z-2.3*δ ≤ j := by
    linarith only [p,mul_le_mul_of_nonneg_left et u.1.1,u.1.2.2.2.1]
  have a := guard r b nh ph sh nq jq uj sc lj et u.1 lx ux
  have c := pay r u ne et uj p
  unfold Out at c
  linarith only [a,c]
theorem move (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (d1 : d=0 ∨ d=1)
    (lx : -z+q ≤ X) (ux : X+speed d z q+2*h ≤ Q+q-z)
    (price : z ≤ q+Bay.limit δ z T d*E+Bay.Reef.factor δ z*h+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  rw [show loss δ z T (ask δ z T) = z*spend δ z T from rfl,
    show Bay.Reef.factor δ z = factor δ z from rfl] at price
  unfold speed at ux
  rcases d1 with rfl|rfl
  · refine refund r b nh ph sh nq uq ne et (r.high b) lx ?_ (by simpa [Bay.limit] using price)
    unfold left
    linarith only [ux]
  refine refund r b nh ph sh nq uq ne et (r.low b) lx ?_ (by simpa [Bay.limit] using price)
  unfold left
  linarith only [ux]
end Mast
end
end Packet617

end Bounty

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H3_R1_H3_R1.H2 := by
  classical
  intro δ ld ud
  dsimp only
  intro z T Q q E d pz uz nt ut hroom ne et uq hd
  have sp : Bounty.Packet617.Bay.Span δ := ⟨ld, ud⟩
  have bd : Bounty.Packet617.Mast.Band δ z T := ⟨sp, pz, uz, nt, ut, hroom⟩
  constructor
  · intro hz hq hcash
    exact Bounty.Packet617.Mast.half_move bd hz hq ne et uq hd
      (by simpa only [Bounty.Packet617.Fold.loss, Bounty.Packet617.Fold.ask, mul_assoc] using hcash)
  · intro h X hsm hbg hms nh ph sh nq lx ux hprice
    have bs : Bounty.Packet617.Mast.Basin δ z T Q := ⟨sp, pz, uz, nt, ut, hsm, hbg, hms⟩
    have hprice' : z ≤ q + Bounty.Packet617.Bay.limit δ z T d * E +
        Bounty.Packet617.Bay.Reef.factor δ z * h + d * Bounty.Packet617.Fold.loss δ z T (Bounty.Packet617.Fold.ask δ z T) := by
      by_cases h1 : d = 1 <;> by_cases h2 : z ≤ 0.0805 <;>
        simp only [Bounty.Packet617.Bay.limit, Bounty.Packet617.Bay.upper, Bounty.Packet617.Bay.Reef.fee,
          Bounty.Packet617.Bay.Reef.factor, Bounty.Packet617.Fold.loss, Bounty.Packet617.Fold.ask,
          h1, h2, or_true, or_false, ite_true, ite_false, mul_assoc] at hprice ⊢ <;>
        exact hprice
    exact Bounty.Packet617.Mast.move bs bd nh ph sh nq uq ne et hd lx
      (by simpa only [Bounty.Packet617.Coast.speed, add_assoc] using ux) hprice'
