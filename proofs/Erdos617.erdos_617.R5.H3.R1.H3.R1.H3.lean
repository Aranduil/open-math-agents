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
namespace Bits
open Finset
open scoped Classical
namespace Lamp
noncomputable section
def amount (s m Y L a z d : ℝ) :=
  L*(0.35*z*z+1.25*d*z+0.009*d)-(1-L)*0.0097*m+
    (a-1)*(1-s*(1+z-a*z))-2*Y*(1-0.24999*a)
def bar (o u : ℝ) := 0.75001-0.5*u+o*(0.24999-0.5*u)
end
end Lamp
end Bits
namespace Bits
open Finset
open scoped Classical
namespace Lamp
variable {s m Y b R h U L a z t e u d p q x o i : ℝ}
noncomputable def blend (b Y p q k t u o : ℝ) :=
  p*(q*k*(b-t)/((1+2*Y)*b*t+q*k*(b-t)))*(1-u)+(1-p)*bar o u
noncomputable def share (b Y p q k t : ℝ) :=
  p*(1+2*Y)*k*b/((1+2*Y)*b*t+q*k*(b-t))
end Lamp
end Bits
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
namespace Bits
open Finset
open scoped Classical
namespace Stone
def single (rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU : ℕ) (B : Block 6) : Bool :=
  let b := 342
  let a0 := Pack.const 1
  let a1 := Pack.aff b 32 (B 1).1 (B 1).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 32 1 1)
  let a4 := a3.plus a1
  let a5 := Pack.const 2
  let a6 := Pack.const rateY
  let a7 := Pack.const 1
  let a8 := a6.times a7
  let a9 := a5.times a8
  let a10 := a2.plus a9
  let a11 := Pack.const bandB
  let a12 := a11.times a7
  let a13 := a10.times a12
  let a14 := Pack.aff b 8 (B 2).1 (B 2).2
  let a15 := a13.times a14
  let a16 := Pack.const ratioQ
  let a17 := a16.times a7
  let a18 := Pack.aff b 192 (B 0).1 (B 0).2
  let a19 := a18.times a1
  let a20 := a17.times a19
  let a21 := a12.times (Pack.aff b 8 1 1)
  let a22 := a21.minus a14
  let a23 := a20.times a22
  let a24 := a15.times (Pack.const 100000)
  let a25 := a24.times (Pack.aff b 192 1 1)
  let a26 := a25.times (Pack.aff b 32 1 1)
  let a27 := a26.plus a23
  let a28 := Pack.const flagL
  let a29 := a28.times a7
  let a30 := Pack.const 8
  let a31 := a30.times a1
  let a32 := Pack.const 29
  let a33 := Pack.aff b 1 (B 5).1 (B 5).2
  let a34 := a32.times a33
  let a35 := a31.times (Pack.aff b 1 1 1)
  let a36 := a34.times (Pack.aff b 32 1 1)
  let a37 := a35.plus a36
  let a38 := a37.times a1
  let a39 := Pack.const 17
  let a40 := a39.times a33
  let a41 := a40.times (Pack.const 2500)
  let a42 := a41.times (Pack.aff b 32 1 1)
  let a43 := a42.times (Pack.aff b 32 1 1)
  let a44 := a38.plus a43
  let a45 := a29.times a44
  let a46 := a2.times (Pack.aff b 192 1 1)
  let a47 := a18.minus a46
  let a48 := Pack.const rateS
  let a49 := a48.times a7
  let a50 := a4.times (Pack.const 100000)
  let a51 := a50.times (Pack.aff b 192 1 1)
  let a52 := a51.minus a19
  let a53 := a49.times a52
  let a54 := a0.times (Pack.const 1000000000000000)
  let a55 := a54.times (Pack.aff b 192 1 1)
  let a56 := a55.times (Pack.aff b 32 1 1)
  let a57 := a56.minus a53
  let a58 := a47.times a57
  let a59 := a45.times (Pack.const 4000)
  let a60 := a59.times (Pack.aff b 192 1 1)
  let a61 := a60.times (Pack.aff b 192 1 1)
  let a62 := a58.times (Pack.aff b 32 1 1)
  let a63 := a62.times (Pack.aff b 1 1 1)
  let a64 := a61.plus a63
  let a65 := Pack.const 24999
  let a66 := a65.times a18
  let a67 := a0.times (Pack.const 10000000000)
  let a68 := a67.times (Pack.aff b 192 1 1)
  let a69 := a68.minus a66
  let a70 := a9.times a69
  let a71 := a70.times (Pack.const 100000)
  let a72 := a71.times (Pack.aff b 192 1 1)
  let a73 := a72.times (Pack.aff b 32 1 1)
  let a74 := a73.times (Pack.aff b 32 1 1)
  let a75 := a74.times (Pack.aff b 1 1 1)
  let a76 := a64.minus a75
  let a77 := Pack.const flagI
  let a78 := a77.times a7
  let a79 := Pack.const 49
  let a80 := a79.times a33
  let a81 := Pack.aff b 4 (B 3).1 (B 3).2
  let a82 := a1.times a81
  let a83 := a80.times (Pack.const 4000)
  let a84 := a83.times (Pack.aff b 32 1 1)
  let a85 := a84.times (Pack.aff b 4 1 1)
  let a86 := a82.times (Pack.aff b 1 1 1)
  let a87 := a85.minus a86
  let a88 := Pack.const 19
  let a89 := a88.times a1
  let a90 := a89.times a1
  let a91 := a87.times (Pack.const 10)
  let a92 := a91.times (Pack.aff b 32 1 1)
  let a93 := a90.times (Pack.aff b 4 1 1)
  let a94 := a93.times (Pack.aff b 1 1 1)
  let a95 := a92.minus a94
  let a96 := a78.times a95
  let a97 := a76.times (Pack.aff b 4 1 1)
  let a98 := a96.times (Pack.const 10000)
  let a99 := a98.times (Pack.aff b 192 1 1)
  let a100 := a99.times (Pack.aff b 192 1 1)
  let a101 := a97.minus a100
  let a102 := Pack.const rateX
  let a103 := a102.times a7
  let a104 := Pack.const shiftX
  let a105 := a104.times a7
  let a106 := a52.times (Pack.aff b 8 1 1)
  let a107 := a14.times (Pack.const 100000)
  let a108 := a107.times (Pack.aff b 192 1 1)
  let a109 := a108.times (Pack.aff b 32 1 1)
  let a110 := a106.minus a109
  let a111 := a105.times a110
  let a112 := a103.times (Pack.const 10000000000)
  let a113 := a112.times (Pack.aff b 192 1 1)
  let a114 := a113.times (Pack.aff b 32 1 1)
  let a115 := a114.times (Pack.aff b 8 1 1)
  let a116 := a115.plus a111
  let a117 := a49.times a116
  let a118 := Pack.const 107
  let a119 := a118.times a1
  let a120 := a118.times (Pack.const 100000)
  let a121 := a120.times (Pack.aff b 32 1 1)
  let a122 := a121.plus a119
  let a123 := a122.times a33
  let a124 := a0.times (Pack.const 1000000000000)
  let a125 := a124.times (Pack.aff b 32 1 1)
  let a126 := a125.times (Pack.aff b 1 1 1)
  let a127 := a126.plus a123
  let a128 := a127.times a14
  let a129 := a0.times (Pack.const 100000000000000000)
  let a130 := a129.times (Pack.aff b 32 1 1)
  let a131 := a130.times (Pack.aff b 8 1 1)
  let a132 := a131.times (Pack.aff b 1 1 1)
  let a133 := a132.minus a128
  let a134 := Pack.const flagH
  let a135 := a134.times a7
  let a136 := a135.times a47
  let a137 := a136.times a1
  let a138 := a133.times (Pack.aff b 192 1 1)
  let a139 := a137.times (Pack.const 100)
  let a140 := a139.times (Pack.aff b 8 1 1)
  let a141 := a140.times (Pack.aff b 1 1 1)
  let a142 := a138.minus a141
  let a143 := a5.times a142
  let a144 := Pack.const rateR
  let a145 := a144.times a7
  let a146 := a145.times a33
  let a147 := a146.times a19
  let a148 := a0.times (Pack.const 100000000000000000000)
  let a149 := a148.times (Pack.aff b 192 1 1)
  let a150 := a149.times (Pack.aff b 32 1 1)
  let a151 := a150.times (Pack.aff b 1 1 1)
  let a152 := a151.plus a147
  let a153 := a152.times a116
  let a154 := a143.times (Pack.const 1000000000000000000)
  let a155 := a154.times (Pack.aff b 192 1 1)
  let a156 := a155.times (Pack.aff b 32 1 1)
  let a157 := a156.minus a153
  let a158 := a117.times a157
  let a159 := Pack.const 2
  let a160 := a159.times a1
  let a161 := a0.times (Pack.const 500000)
  let a162 := a161.times (Pack.aff b 32 1 1)
  let a163 := a162.minus a160
  let a164 := a117.times a163
  let a165 := a8.times (Pack.const 500000000000000000000)
  let a166 := a165.times (Pack.aff b 192 1 1)
  let a167 := a166.times (Pack.aff b 32 1 1)
  let a168 := a167.times (Pack.aff b 32 1 1)
  let a169 := a168.times (Pack.aff b 8 1 1)
  let a170 := a164.minus a169
  let a171 := Pack.const rateM
  let a172 := a171.times a7
  let a173 := a172.times a1
  let a174 := a173.times (Pack.const 5000000000000000)
  let a175 := a174.times (Pack.aff b 192 1 1)
  let a176 := a175.times (Pack.aff b 32 1 1)
  let a177 := a176.times (Pack.aff b 8 1 1)
  let a178 := a170.minus a177
  let a179 := Pack.aff b 2 (B 4).1 (B 4).2
  let a180 := a178.times a179
  let a181 := a158.times (Pack.aff b 2 1 1)
  let a182 := a180.times (Pack.const 2000000000000000000000000)
  let a183 := a182.times (Pack.aff b 192 1 1)
  let a184 := a183.times (Pack.aff b 192 1 1)
  let a185 := a184.times (Pack.aff b 32 1 1)
  let a186 := a185.times (Pack.aff b 8 1 1)
  let a187 := a186.times (Pack.aff b 1 1 1)
  let a188 := a181.minus a187
  let a189 := Pack.const ratioP
  let a190 := a189.times a7
  let a191 := a2.minus a190
  let a192 := Pack.const 75001
  let a193 := Pack.const 1
  let a194 := a193.times a179
  let a195 := a192.times (Pack.const 2)
  let a196 := a195.times (Pack.aff b 2 1 1)
  let a197 := a196.minus a194
  let a198 := Pack.const flagB
  let a199 := a198.times a7
  let a200 := a65.times (Pack.const 2)
  let a201 := a200.times (Pack.aff b 2 1 1)
  let a202 := a201.minus a194
  let a203 := a199.times a202
  let a204 := a197.times (Pack.const 100000)
  let a205 := a204.plus a203
  let a206 := a191.times a205
  let a207 := a206.times (Pack.const 5000000000000000000000000000000000000000)
  let a208 := a207.times (Pack.aff b 192 1 1)
  let a209 := a208.times (Pack.aff b 192 1 1)
  let a210 := a209.times (Pack.aff b 192 1 1)
  let a211 := a210.times (Pack.aff b 32 1 1)
  let a212 := a211.times (Pack.aff b 32 1 1)
  let a213 := a212.times (Pack.aff b 32 1 1)
  let a214 := a213.times (Pack.aff b 8 1 1)
  let a215 := a214.times (Pack.aff b 8 1 1)
  let a216 := a215.times (Pack.aff b 1 1 1)
  let a217 := a188.minus a216
  let a218 := a18.times a217
  let a219 := a101.times (Pack.const 10000000000000000000000000000000000000000)
  let a220 := a219.times (Pack.aff b 192 1 1)
  let a221 := a220.times (Pack.aff b 192 1 1)
  let a222 := a221.times (Pack.aff b 32 1 1)
  let a223 := a222.times (Pack.aff b 8 1 1)
  let a224 := a223.times (Pack.aff b 8 1 1)
  let a225 := a224.times (Pack.aff b 2 1 1)
  let a226 := a218.times (Pack.aff b 4 1 1)
  let a227 := a225.plus a226
  let a228 := a10.times (Pack.const 100000)
  let a229 := a228.times (Pack.aff b 32 1 1)
  let a230 := a229.plus a173
  let a231 := a81.times a230
  let a232 := a231.times (Pack.const 1000000000000000000000000000000000000000000000)
  let a233 := a232.times (Pack.aff b 192 1 1)
  let a234 := a233.times (Pack.aff b 192 1 1)
  let a235 := a234.times (Pack.aff b 192 1 1)
  let a236 := a235.times (Pack.aff b 192 1 1)
  let a237 := a236.times (Pack.aff b 32 1 1)
  let a238 := a237.times (Pack.aff b 32 1 1)
  let a239 := a238.times (Pack.aff b 8 1 1)
  let a240 := a239.times (Pack.aff b 8 1 1)
  let a241 := a240.times (Pack.aff b 2 1 1)
  let a242 := a241.times (Pack.aff b 1 1 1)
  let a243 := a227.plus a242
  let a244 := a27.times a243
  let a245 := a18.times a190
  let a246 := a245.times a17
  let a247 := a246.times a19
  let a248 := a247.times a22
  let a249 := a2.times (Pack.aff b 2 1 1)
  let a250 := a249.minus a179
  let a251 := a248.times a250
  let a252 := a81.times a190
  let a253 := a252.times a10
  let a254 := a253.times a19
  let a255 := a254.times a12
  let a256 := a251.times (Pack.aff b 4 1 1)
  let a257 := a255.times (Pack.const 100000)
  let a258 := a257.times (Pack.aff b 192 1 1)
  let a259 := a258.times (Pack.aff b 8 1 1)
  let a260 := a259.times (Pack.aff b 2 1 1)
  let a261 := a256.plus a260
  let a262 := a261.times (Pack.const 1000000000000000000000000000000000000000000000)
  let a263 := a262.times (Pack.aff b 192 1 1)
  let a264 := a263.times (Pack.aff b 192 1 1)
  let a265 := a264.times (Pack.aff b 192 1 1)
  let a266 := a265.times (Pack.aff b 32 1 1)
  let a267 := a266.times (Pack.aff b 32 1 1)
  let a268 := a267.times (Pack.aff b 32 1 1)
  let a269 := a268.times (Pack.aff b 8 1 1)
  let a270 := a269.times (Pack.aff b 8 1 1)
  let a271 := a270.times (Pack.aff b 1 1 1)
  let a272 := a244.minus a271
  let a273 := a4.times a272
  let a274 := a27.times a81
  let a275 := a274.times a49
  let a276 := a275.times a163
  let a277 := Pack.const rateU
  let a278 := a277.times a7
  let a279 := a46.minus a18
  let a280 := a278.times a279
  let a281 := a280.times a1
  let a282 := a56.plus a281
  let a283 := a19.times a116
  let a284 := a282.times (Pack.const 10000000000)
  let a285 := a284.times (Pack.aff b 192 1 1)
  let a286 := a285.times (Pack.aff b 32 1 1)
  let a287 := a286.times (Pack.aff b 8 1 1)
  let a288 := a287.plus a283
  let a289 := a276.times a288
  let a290 := a289.times (Pack.const 2000000000000000000000000)
  let a291 := a290.times (Pack.aff b 192 1 1)
  let a292 := a291.times (Pack.aff b 192 1 1)
  let a293 := a292.times (Pack.aff b 32 1 1)
  let a294 := a293.times (Pack.aff b 8 1 1)
  let a295 := a294.times (Pack.aff b 2 1 1)
  let a296 := a295.times (Pack.aff b 1 1 1)
  let a297 := a273.minus a296
  Pack.pass b 1152 a297
def single_ok (rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU : ℕ) : Proves 6 100000 (single rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU) (fun u => 0 ≤ (1+u 1)*(((1+2*(↑(rateY)*0.00001))*(↑(bandB)*0.00001)*u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(↑(bandB)*0.00001-u 2))*(↑(flagL)*0.00001*((0.32*u 1+1.16*u 5)*u 1+0.017*u 5)+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-2*(↑(rateY)*0.00001)*(1-0.24999*u 0)-↑(flagI)*0.00001*(1.96*u 5-u 1*u 3-1.9*u 1*u 1)+u 0*(↑(rateS)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2))*(2*(1-(1+(1.07+1.07*u 1)*u 5)*u 2-↑(flagH)*0.00001*(u 0-1)*u 1)-(1+↑(rateR)*0.00001*u 5*(u 0*u 1))*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2)))-(↑(rateS)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2))*(1-0.4*u 1)-↑(rateY)*0.00001-↑(rateM)*0.00001*u 1)*u 4-(1-↑(ratioP)*0.00001)*(0.75001-0.5*u 4+↑(flagB)*0.00001*(0.24999-0.5*u 4)))+u 3*(1+2*(↑(rateY)*0.00001)+↑(rateM)*0.00001*u 1))-(u 0*(↑(ratioP)*0.00001)*(↑(ratioQ)*0.00001)*(u 0*u 1)*(↑(bandB)*0.00001-u 2)*(1-u 4)+u 3*(↑(ratioP)*0.00001)*(1+2*(↑(rateY)*0.00001))*(u 0*u 1)*(↑(bandB)*0.00001)))-((1+2*(↑(rateY)*0.00001))*(↑(bandB)*0.00001)*u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(↑(bandB)*0.00001-u 2))*u 3*(↑(rateS)*0.00001)*(1-0.4*u 1)*(1+↑(rateU)*0.00001*(1-u 0)*u 1+u 0*u 1*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2)))) := by
  intro u B hx hc
  let s : Fin 6 → ℕ := ![192,32,8,4,2,1]
  let b := 342
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) rateY 1 (↑rateY) (by simp)
  have p7 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p8 := p6.mul p7
  have p9 := p5.mul p8
  have p10 := p2.add p9 (by decide +kernel)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) bandB 1 (↑bandB) (by simp)
  have p12 := p11.mul p7
  have p13 := p10.mul p12
  have p14 := hr 2
  have p15 := p13.mul p14
  have p16 := Cert.atom (x:=t) (s:=s) (b:=b) ratioQ 1 (↑ratioQ) (by simp)
  have p17 := p16.mul p7
  have p18 := hr 0
  have p19 := p18.mul p1
  have p20 := p17.mul p19
  have p21 := p12.lift 2
  have p22 := p21.sub p14 (by decide +kernel)
  have p23 := p20.mul p22
  have p24 := p15.scale 100000
  have p25 := p24.lift 0
  have p26 := p25.lift 1
  have p27 := p26.add p23 (by decide +kernel)
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p29 := p28.mul p7
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p31 := p30.mul p1
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p33 := hr 5
  have p34 := p32.mul p33
  have p35 := p31.lift 5
  have p36 := p34.lift 1
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p37.mul p1
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p40 := p39.mul p33
  have p41 := p40.scale 2500
  have p42 := p41.lift 1
  have p43 := p42.lift 1
  have p44 := p38.add p43 (by decide +kernel)
  have p45 := p29.mul p44
  have p46 := p2.lift 0
  have p47 := p18.sub p46 (by decide +kernel)
  have p48 := Cert.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p49 := p48.mul p7
  have p50 := p4.scale 100000
  have p51 := p50.lift 0
  have p52 := p51.sub p19 (by decide +kernel)
  have p53 := p49.mul p52
  have p54 := p0.scale 1000000000000000
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.sub p53 (by decide +kernel)
  have p58 := p47.mul p57
  have p59 := p45.scale 4000
  have p60 := p59.lift 0
  have p61 := p60.lift 0
  have p62 := p58.lift 1
  have p63 := p62.lift 5
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p66 := p65.mul p18
  have p67 := p0.scale 10000000000
  have p68 := p67.lift 0
  have p69 := p68.sub p66 (by decide +kernel)
  have p70 := p9.mul p69
  have p71 := p70.scale 100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 5
  have p76 := p64.sub p75 (by decide +kernel)
  have p77 := Cert.atom (x:=t) (s:=s) (b:=b) flagI 1 (↑flagI) (by simp)
  have p78 := p77.mul p7
  have p79 := Cert.atom (x:=t) (s:=s) (b:=b) 49 25 1.96 (by norm_num)
  have p80 := p79.mul p33
  have p81 := hr 3
  have p82 := p1.mul p81
  have p83 := p80.scale 4000
  have p84 := p83.lift 1
  have p85 := p84.lift 3
  have p86 := p82.lift 5
  have p87 := p85.sub p86 (by decide +kernel)
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p89 := p88.mul p1
  have p90 := p89.mul p1
  have p91 := p87.scale 10
  have p92 := p91.lift 1
  have p93 := p90.lift 3
  have p94 := p93.lift 5
  have p95 := p92.sub p94 (by decide +kernel)
  have p96 := p78.mul p95
  have p97 := p76.lift 3
  have p98 := p96.scale 10000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p97.sub p100 (by decide +kernel)
  have p102 := Cert.atom (x:=t) (s:=s) (b:=b) rateX 1 (↑rateX) (by simp)
  have p103 := p102.mul p7
  have p104 := Cert.atom (x:=t) (s:=s) (b:=b) shiftX 1 (↑shiftX) (by simp)
  have p105 := p104.mul p7
  have p106 := p52.lift 2
  have p107 := p14.scale 100000
  have p108 := p107.lift 0
  have p109 := p108.lift 1
  have p110 := p106.sub p109 (by decide +kernel)
  have p111 := p105.mul p110
  have p112 := p103.scale 10000000000
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 2
  have p116 := p115.add p111 (by decide +kernel)
  have p117 := p49.mul p116
  have p118 := Cert.atom (x:=t) (s:=s) (b:=b) 107 100 1.07 (by norm_num)
  have p119 := p118.mul p1
  have p120 := p118.scale 100000
  have p121 := p120.lift 1
  have p122 := p121.add p119 (by decide +kernel)
  have p123 := p122.mul p33
  have p124 := p0.scale 1000000000000
  have p125 := p124.lift 1
  have p126 := p125.lift 5
  have p127 := p126.add p123 (by decide +kernel)
  have p128 := p127.mul p14
  have p129 := p0.scale 100000000000000000
  have p130 := p129.lift 1
  have p131 := p130.lift 2
  have p132 := p131.lift 5
  have p133 := p132.sub p128 (by decide +kernel)
  have p134 := Cert.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p135 := p134.mul p7
  have p136 := p135.mul p47
  have p137 := p136.mul p1
  have p138 := p133.lift 0
  have p139 := p137.scale 100
  have p140 := p139.lift 2
  have p141 := p140.lift 5
  have p142 := p138.sub p141 (by decide +kernel)
  have p143 := p5.mul p142
  have p144 := Cert.atom (x:=t) (s:=s) (b:=b) rateR 1 (↑rateR) (by simp)
  have p145 := p144.mul p7
  have p146 := p145.mul p33
  have p147 := p146.mul p19
  have p148 := p0.scale 100000000000000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 5
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p116
  have p154 := p143.scale 1000000000000000000
  have p155 := p154.lift 0
  have p156 := p155.lift 1
  have p157 := p156.sub p153 (by decide +kernel)
  have p158 := p117.mul p157
  have p159 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p160 := p159.mul p1
  have p161 := p0.scale 500000
  have p162 := p161.lift 1
  have p163 := p162.sub p160 (by decide +kernel)
  have p164 := p117.mul p163
  have p165 := p8.scale 500000000000000000000
  have p166 := p165.lift 0
  have p167 := p166.lift 1
  have p168 := p167.lift 1
  have p169 := p168.lift 2
  have p170 := p164.sub p169 (by decide +kernel)
  have p171 := Cert.atom (x:=t) (s:=s) (b:=b) rateM 1 (↑rateM) (by simp)
  have p172 := p171.mul p7
  have p173 := p172.mul p1
  have p174 := p173.scale 5000000000000000
  have p175 := p174.lift 0
  have p176 := p175.lift 1
  have p177 := p176.lift 2
  have p178 := p170.sub p177 (by decide +kernel)
  have p179 := hr 4
  have p180 := p178.mul p179
  have p181 := p158.lift 4
  have p182 := p180.scale 2000000000000000000000000
  have p183 := p182.lift 0
  have p184 := p183.lift 0
  have p185 := p184.lift 1
  have p186 := p185.lift 2
  have p187 := p186.lift 5
  have p188 := p181.sub p187 (by decide +kernel)
  have p189 := Cert.atom (x:=t) (s:=s) (b:=b) ratioP 1 (↑ratioP) (by simp)
  have p190 := p189.mul p7
  have p191 := p2.sub p190 (by decide +kernel)
  have p192 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p193 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p194 := p193.mul p179
  have p195 := p192.scale 2
  have p196 := p195.lift 4
  have p197 := p196.sub p194 (by decide +kernel)
  have p198 := Cert.atom (x:=t) (s:=s) (b:=b) flagB 1 (↑flagB) (by simp)
  have p199 := p198.mul p7
  have p200 := p65.scale 2
  have p201 := p200.lift 4
  have p202 := p201.sub p194 (by decide +kernel)
  have p203 := p199.mul p202
  have p204 := p197.scale 100000
  have p205 := p204.add p203 (by decide +kernel)
  have p206 := p191.mul p205
  have p207 := p206.scale 5000000000000000000000000000000000000000
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 0
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p215.lift 5
  have p217 := p188.sub p216 (by decide +kernel)
  have p218 := p18.mul p217
  have p219 := p101.scale 10000000000000000000000000000000000000000
  have p220 := p219.lift 0
  have p221 := p220.lift 0
  have p222 := p221.lift 1
  have p223 := p222.lift 2
  have p224 := p223.lift 2
  have p225 := p224.lift 4
  have p226 := p218.lift 3
  have p227 := p225.add p226 (by decide +kernel)
  have p228 := p10.scale 100000
  have p229 := p228.lift 1
  have p230 := p229.add p173 (by decide +kernel)
  have p231 := p81.mul p230
  have p232 := p231.scale 1000000000000000000000000000000000000000000000
  have p233 := p232.lift 0
  have p234 := p233.lift 0
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 1
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p239.lift 2
  have p241 := p240.lift 4
  have p242 := p241.lift 5
  have p243 := p227.add p242 (by decide +kernel)
  have p244 := p27.mul p243
  have p245 := p18.mul p190
  have p246 := p245.mul p17
  have p247 := p246.mul p19
  have p248 := p247.mul p22
  have p249 := p2.lift 4
  have p250 := p249.sub p179 (by decide +kernel)
  have p251 := p248.mul p250
  have p252 := p81.mul p190
  have p253 := p252.mul p10
  have p254 := p253.mul p19
  have p255 := p254.mul p12
  have p256 := p251.lift 3
  have p257 := p255.scale 100000
  have p258 := p257.lift 0
  have p259 := p258.lift 2
  have p260 := p259.lift 4
  have p261 := p256.add p260 (by decide +kernel)
  have p262 := p261.scale 1000000000000000000000000000000000000000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 0
  have p265 := p264.lift 0
  have p266 := p265.lift 1
  have p267 := p266.lift 1
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.lift 2
  have p271 := p270.lift 5
  have p272 := p244.sub p271 (by decide +kernel)
  have p273 := p4.mul p272
  have p274 := p27.mul p81
  have p275 := p274.mul p49
  have p276 := p275.mul p163
  have p277 := Cert.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p278 := p277.mul p7
  have p279 := p46.sub p18 (by decide +kernel)
  have p280 := p278.mul p279
  have p281 := p280.mul p1
  have p282 := p56.add p281 (by decide +kernel)
  have p283 := p19.mul p116
  have p284 := p282.scale 10000000000
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p287.add p283 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 2000000000000000000000000
  have p291 := p290.lift 0
  have p292 := p291.lift 0
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 5
  have p297 := p273.sub p296 (by decide +kernel)
  refine p297.yes (m:=1152) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=192) rfl ?_
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def sweep (rateS flagL rateY rateM flagH rateR rateU : ℕ) (B : Block 6) : Bool :=
  let b := 322
  let a0 := Pack.const 1
  let a1 := Pack.aff b 16 (B 1).1 (B 1).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 16 1 1)
  let a4 := a3.plus a1
  let a5 := Pack.const rateS
  let a6 := Pack.const 1
  let a7 := a5.times a6
  let a8 := Pack.aff b 4 (B 2).1 (B 2).2
  let a9 := Pack.aff b 128 (B 0).1 (B 0).2
  let a10 := a9.times a1
  let a11 := a2.times (Pack.aff b 4 1 1)
  let a12 := a11.minus a8
  let a13 := a10.times a12
  let a14 := a8.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 128 1 1)
  let a16 := a15.times (Pack.aff b 16 1 1)
  let a17 := a16.plus a13
  let a18 := a7.times a17
  let a19 := Pack.const 2
  let a20 := a19.times a1
  let a21 := a0.times (Pack.const 500000)
  let a22 := a21.times (Pack.aff b 16 1 1)
  let a23 := a22.minus a20
  let a24 := a23.times a23
  let a25 := a18.times a24
  let a26 := Pack.const flagL
  let a27 := a26.times a6
  let a28 := Pack.const 8
  let a29 := a28.times a1
  let a30 := Pack.const 29
  let a31 := Pack.aff b 1 (B 5).1 (B 5).2
  let a32 := a30.times a31
  let a33 := a29.times (Pack.aff b 1 1 1)
  let a34 := a32.times (Pack.aff b 16 1 1)
  let a35 := a33.plus a34
  let a36 := a35.times a1
  let a37 := Pack.const 17
  let a38 := a37.times a31
  let a39 := a38.times (Pack.const 2500)
  let a40 := a39.times (Pack.aff b 16 1 1)
  let a41 := a40.times (Pack.aff b 16 1 1)
  let a42 := a36.plus a41
  let a43 := a27.times a42
  let a44 := a2.times (Pack.aff b 128 1 1)
  let a45 := a9.minus a44
  let a46 := a4.times (Pack.const 100000)
  let a47 := a46.times (Pack.aff b 128 1 1)
  let a48 := a47.minus a10
  let a49 := a7.times a48
  let a50 := a0.times (Pack.const 1000000000000000)
  let a51 := a50.times (Pack.aff b 128 1 1)
  let a52 := a51.times (Pack.aff b 16 1 1)
  let a53 := a52.minus a49
  let a54 := a45.times a53
  let a55 := a43.times (Pack.const 4000)
  let a56 := a55.times (Pack.aff b 128 1 1)
  let a57 := a56.times (Pack.aff b 128 1 1)
  let a58 := a54.times (Pack.aff b 16 1 1)
  let a59 := a58.times (Pack.aff b 1 1 1)
  let a60 := a57.plus a59
  let a61 := Pack.const 2
  let a62 := Pack.const rateY
  let a63 := a62.times a6
  let a64 := a61.times a63
  let a65 := Pack.const 24999
  let a66 := a65.times a9
  let a67 := a0.times (Pack.const 10000000000)
  let a68 := a67.times (Pack.aff b 128 1 1)
  let a69 := a68.minus a66
  let a70 := a64.times a69
  let a71 := a70.times (Pack.const 100000)
  let a72 := a71.times (Pack.aff b 128 1 1)
  let a73 := a72.times (Pack.aff b 16 1 1)
  let a74 := a73.times (Pack.aff b 16 1 1)
  let a75 := a74.times (Pack.aff b 1 1 1)
  let a76 := a60.minus a75
  let a77 := Pack.aff b 2 (B 3).1 (B 3).2
  let a78 := Pack.const rateM
  let a79 := a78.times a6
  let a80 := a79.times a1
  let a81 := a67.times (Pack.aff b 16 1 1)
  let a82 := a81.plus a80
  let a83 := a77.times a82
  let a84 := a76.times (Pack.aff b 2 1 1)
  let a85 := a83.times (Pack.const 100000)
  let a86 := a85.times (Pack.aff b 128 1 1)
  let a87 := a86.times (Pack.aff b 128 1 1)
  let a88 := a87.times (Pack.aff b 16 1 1)
  let a89 := a88.times (Pack.aff b 1 1 1)
  let a90 := a84.plus a89
  let a91 := a17.times a90
  let a92 := a9.times a13
  let a93 := a92.times (Pack.const 1000000000000000)
  let a94 := a93.times (Pack.aff b 128 1 1)
  let a95 := a94.times (Pack.aff b 16 1 1)
  let a96 := a95.times (Pack.aff b 16 1 1)
  let a97 := a96.times (Pack.aff b 2 1 1)
  let a98 := a97.times (Pack.aff b 1 1 1)
  let a99 := a91.minus a98
  let a100 := a77.times a10
  let a101 := a100.times (Pack.const 100000000000000000000)
  let a102 := a101.times (Pack.aff b 128 1 1)
  let a103 := a102.times (Pack.aff b 128 1 1)
  let a104 := a103.times (Pack.aff b 16 1 1)
  let a105 := a104.times (Pack.aff b 16 1 1)
  let a106 := a105.times (Pack.aff b 4 1 1)
  let a107 := a106.times (Pack.aff b 1 1 1)
  let a108 := a99.minus a107
  let a109 := a25.times a108
  let a110 := a80.times a17
  let a111 := a13.times (Pack.const 10000000000)
  let a112 := a111.times (Pack.aff b 16 1 1)
  let a113 := a112.plus a110
  let a114 := a9.times a113
  let a115 := Pack.const 107
  let a116 := a115.times a1
  let a117 := a115.times (Pack.const 100000)
  let a118 := a117.times (Pack.aff b 16 1 1)
  let a119 := a118.plus a116
  let a120 := a119.times a31
  let a121 := a0.times (Pack.const 1000000000000)
  let a122 := a121.times (Pack.aff b 16 1 1)
  let a123 := a122.times (Pack.aff b 1 1 1)
  let a124 := a123.plus a120
  let a125 := a124.times a8
  let a126 := a0.times (Pack.const 100000000000000000)
  let a127 := a126.times (Pack.aff b 16 1 1)
  let a128 := a127.times (Pack.aff b 4 1 1)
  let a129 := a128.times (Pack.aff b 1 1 1)
  let a130 := a129.minus a125
  let a131 := Pack.const flagH
  let a132 := a131.times a6
  let a133 := a132.times a45
  let a134 := a133.times a1
  let a135 := a130.times (Pack.aff b 128 1 1)
  let a136 := a134.times (Pack.const 100)
  let a137 := a136.times (Pack.aff b 4 1 1)
  let a138 := a137.times (Pack.aff b 1 1 1)
  let a139 := a135.minus a138
  let a140 := a61.times a139
  let a141 := a18.times a23
  let a142 := a140.times a141
  let a143 := Pack.const rateR
  let a144 := a143.times a6
  let a145 := a144.times a31
  let a146 := a145.times a10
  let a147 := a0.times (Pack.const 100000000000000000000)
  let a148 := a147.times (Pack.aff b 128 1 1)
  let a149 := a148.times (Pack.aff b 16 1 1)
  let a150 := a149.times (Pack.aff b 1 1 1)
  let a151 := a150.plus a146
  let a152 := a151.times a113
  let a153 := a142.times (Pack.const 200)
  let a154 := a152.times (Pack.aff b 4 1 1)
  let a155 := a153.minus a154
  let a156 := a114.times a155
  let a157 := a109.times (Pack.const 400000000)
  let a158 := a157.times (Pack.aff b 4 1 1)
  let a159 := a156.times (Pack.aff b 16 1 1)
  let a160 := a159.times (Pack.aff b 2 1 1)
  let a161 := a158.plus a160
  let a162 := a4.times a161
  let a163 := a77.times a7
  let a164 := a163.times a17
  let a165 := a164.times a24
  let a166 := Pack.const rateU
  let a167 := a166.times a6
  let a168 := a44.minus a9
  let a169 := a167.times a168
  let a170 := a169.times a1
  let a171 := a52.plus a170
  let a172 := a141.times a171
  let a173 := a10.times a113
  let a174 := a173.times (Pack.const 500000)
  let a175 := a172.plus a174
  let a176 := a165.times a175
  let a177 := a176.times (Pack.const 800)
  let a178 := a177.times (Pack.aff b 128 1 1)
  let a179 := a178.times (Pack.aff b 16 1 1)
  let a180 := a179.times (Pack.aff b 4 1 1)
  let a181 := a180.times (Pack.aff b 1 1 1)
  let a182 := a162.minus a181
  Pack.pass b 640 a182
def sweep_ok (rateS flagL rateY rateM flagH rateR rateU : ℕ) : Proves 6 100000 (sweep rateS flagL rateY rateM flagH rateR rateU) (fun u => 0 ≤ (1+u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*((1-0.4*u 1)*(1-0.4*u 1))*((u 2+u 0*u 1*(1-u 2))*(↑(flagL)*0.00001*((0.32*u 1+1.16*u 5)*u 1+0.017*u 5)+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-2*(↑(rateY)*0.00001)*(1-0.24999*u 0)+u 3*(1+↑(rateM)*0.00001*u 1))-u 0*(u 0*u 1*(1-u 2))-u 3*(u 0*u 1))+u 0*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2)))*(2*(1-(1+(1.07+1.07*u 1)*u 5)*u 2-↑(flagH)*0.00001*(u 0-1)*u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1))-(1+↑(rateR)*0.00001*u 5*(u 0*u 1))*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2)))))-u 3*(↑(rateS)*0.00001)*(u 2+u 0*u 1*(1-u 2))*((1-0.4*u 1)*(1-0.4*u 1))*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1)*(1+↑(rateU)*0.00001*(1-u 0)*u 1)+u 0*u 1*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2))))) := by
  intro u B hx hc
  let s : Fin 6 → ℕ := ![128,16,4,2,2,1]
  let b := 322
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p7 := p5.mul p6
  have p8 := hr 2
  have p9 := hr 0
  have p10 := p9.mul p1
  have p11 := p2.lift 2
  have p12 := p11.sub p8 (by decide +kernel)
  have p13 := p10.mul p12
  have p14 := p8.scale 10000000000
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p13 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p20 := p19.mul p1
  have p21 := p0.scale 500000
  have p22 := p21.lift 1
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := p23.mul p23
  have p25 := p18.mul p24
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p27 := p26.mul p6
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p29 := p28.mul p1
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p31 := hr 5
  have p32 := p30.mul p31
  have p33 := p29.lift 5
  have p34 := p32.lift 1
  have p35 := p33.add p34 (by decide +kernel)
  have p36 := p35.mul p1
  have p37 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p38 := p37.mul p31
  have p39 := p38.scale 2500
  have p40 := p39.lift 1
  have p41 := p40.lift 1
  have p42 := p36.add p41 (by decide +kernel)
  have p43 := p27.mul p42
  have p44 := p2.lift 0
  have p45 := p9.sub p44 (by decide +kernel)
  have p46 := p4.scale 100000
  have p47 := p46.lift 0
  have p48 := p47.sub p10 (by decide +kernel)
  have p49 := p7.mul p48
  have p50 := p0.scale 1000000000000000
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p52.sub p49 (by decide +kernel)
  have p54 := p45.mul p53
  have p55 := p43.scale 4000
  have p56 := p55.lift 0
  have p57 := p56.lift 0
  have p58 := p54.lift 1
  have p59 := p58.lift 5
  have p60 := p57.add p59 (by decide +kernel)
  have p61 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p62 := Cert.atom (x:=t) (s:=s) (b:=b) rateY 1 (↑rateY) (by simp)
  have p63 := p62.mul p6
  have p64 := p61.mul p63
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p66 := p65.mul p9
  have p67 := p0.scale 10000000000
  have p68 := p67.lift 0
  have p69 := p68.sub p66 (by decide +kernel)
  have p70 := p64.mul p69
  have p71 := p70.scale 100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 5
  have p76 := p60.sub p75 (by decide +kernel)
  have p77 := hr 3
  have p78 := Cert.atom (x:=t) (s:=s) (b:=b) rateM 1 (↑rateM) (by simp)
  have p79 := p78.mul p6
  have p80 := p79.mul p1
  have p81 := p67.lift 1
  have p82 := p81.add p80 (by decide +kernel)
  have p83 := p77.mul p82
  have p84 := p76.lift 3
  have p85 := p83.scale 100000
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 5
  have p90 := p84.add p89 (by decide +kernel)
  have p91 := p17.mul p90
  have p92 := p9.mul p13
  have p93 := p92.scale 1000000000000000
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 1
  have p97 := p96.lift 3
  have p98 := p97.lift 5
  have p99 := p91.sub p98 (by decide +kernel)
  have p100 := p77.mul p10
  have p101 := p100.scale 100000000000000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 1
  have p105 := p104.lift 1
  have p106 := p105.lift 2
  have p107 := p106.lift 5
  have p108 := p99.sub p107 (by decide +kernel)
  have p109 := p25.mul p108
  have p110 := p80.mul p17
  have p111 := p13.scale 10000000000
  have p112 := p111.lift 1
  have p113 := p112.add p110 (by decide +kernel)
  have p114 := p9.mul p113
  have p115 := Cert.atom (x:=t) (s:=s) (b:=b) 107 100 1.07 (by norm_num)
  have p116 := p115.mul p1
  have p117 := p115.scale 100000
  have p118 := p117.lift 1
  have p119 := p118.add p116 (by decide +kernel)
  have p120 := p119.mul p31
  have p121 := p0.scale 1000000000000
  have p122 := p121.lift 1
  have p123 := p122.lift 5
  have p124 := p123.add p120 (by decide +kernel)
  have p125 := p124.mul p8
  have p126 := p0.scale 100000000000000000
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 5
  have p130 := p129.sub p125 (by decide +kernel)
  have p131 := Cert.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p132 := p131.mul p6
  have p133 := p132.mul p45
  have p134 := p133.mul p1
  have p135 := p130.lift 0
  have p136 := p134.scale 100
  have p137 := p136.lift 2
  have p138 := p137.lift 5
  have p139 := p135.sub p138 (by decide +kernel)
  have p140 := p61.mul p139
  have p141 := p18.mul p23
  have p142 := p140.mul p141
  have p143 := Cert.atom (x:=t) (s:=s) (b:=b) rateR 1 (↑rateR) (by simp)
  have p144 := p143.mul p6
  have p145 := p144.mul p31
  have p146 := p145.mul p10
  have p147 := p0.scale 100000000000000000000
  have p148 := p147.lift 0
  have p149 := p148.lift 1
  have p150 := p149.lift 5
  have p151 := p150.add p146 (by decide +kernel)
  have p152 := p151.mul p113
  have p153 := p142.scale 200
  have p154 := p152.lift 2
  have p155 := p153.sub p154 (by decide +kernel)
  have p156 := p114.mul p155
  have p157 := p109.scale 400000000
  have p158 := p157.lift 2
  have p159 := p156.lift 1
  have p160 := p159.lift 3
  have p161 := p158.add p160 (by decide +kernel)
  have p162 := p4.mul p161
  have p163 := p77.mul p7
  have p164 := p163.mul p17
  have p165 := p164.mul p24
  have p166 := Cert.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p167 := p166.mul p6
  have p168 := p44.sub p9 (by decide +kernel)
  have p169 := p167.mul p168
  have p170 := p169.mul p1
  have p171 := p52.add p170 (by decide +kernel)
  have p172 := p141.mul p171
  have p173 := p10.mul p113
  have p174 := p173.scale 500000
  have p175 := p172.add p174 (by decide +kernel)
  have p176 := p165.mul p175
  have p177 := p176.scale 800
  have p178 := p177.lift 0
  have p179 := p178.lift 1
  have p180 := p179.lift 2
  have p181 := p180.lift 5
  have p182 := p162.sub p181 (by decide +kernel)
  refine p182.yes (m:=640) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=128) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
structure Rule where
  S : ℕ
  M : ℕ
  Y : ℕ
  B : ℕ
  R : ℕ
  H : ℕ
  U : ℕ
  L : ℕ
structure Move where
  P : ℕ
  Q : ℕ
  X : ℕ
  O : ℕ
  I : ℕ
  F : ℕ
def Rule.static (r : Rule) (g : Move) (B : Block 6) :=
  single r.Y r.B g.Q r.L r.S g.I g.X g.F r.H r.R r.M g.P g.O r.U B
def Rule.dynamic (r : Rule) (B : Block 6) :=
  sweep r.S r.L r.Y r.M r.H r.R r.U B
def Move.ok (g : Move) (r : Rule) (B : Block 6) : Bool :=
  decide (0 < g.Q ∧ g.P ≤ g.Q ∧ g.Q ≤ 100000 ∧ g.O ≤ 100000 ∧
    g.X + g.F ≤ 100000 ∧ (g.F = 0 ∨ 100000 ≤ (B 0).1))
def Rule.check (r : Rule) (pick : ℕ → Move) (B : Block 6) (i : ℕ) : Bool :=
  match i with
  | 0 => decide (1960000 * (B 5).2 ≤ 10 * (B 1).1 * (B 3).1 + 19 * (B 1).1 * (B 1).1)
  | 1 => decide (10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1)
  | 2 => decide (r.Y = 0 ∧ r.B = 100000 ∧ 14000 ≤ (B 2).1 ∧
          82000 ≤ r.S ∧ r.M ≤ 46000) && r.dynamic B
  | j+3 => (pick j).ok r B && r.static (pick j) B
noncomputable section
def cv (x : ℕ) : ℝ := x*0.00001
theorem cv_n (x : ℕ) : 0 ≤ cv x := by unfold cv; positivity
theorem cv_one : cv 100000 = 1 := by norm_num [cv]
theorem cv_mono {u v : ℕ} (h : u ≤ v) : cv u ≤ cv v :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)
def amount (s m Y L a z d : ℝ) :=
  L*((0.32*z+1.16*d)*z+0.017*d)+
    (a-1)*(1-s*(1+z-a*z))-2*Y*(1-0.24999*a)
def value (h a z t d : ℝ) := 1-(1+(1.07+1.07*z)*d)*t-h*(a-1)*z
def bar (o u : ℝ) := 0.75001-0.5*u+o*(0.24999-0.5*u)
def den (Y b a z t q : ℝ) := (1+2*Y)*b*t+q*(a*z)*(b-t)
def ticket (s m Y b R h U L a z t e u d p q x o i : ℝ) :=
  let D := den Y b a z t q
  (1+z)*(D*(amount s m Y L a z d-i*(1.96*d-z*e-1.9*z*z)+a*(s*x*(2*value h a z t d-(1+R*d*(a*z))*x)-
    (s*x*(1-0.4*z)-Y-m*z)*u-(1-p)*bar o u)+e*(1+2*Y+m*z))-
     (a*p*q*(a*z)*(b-t)*(1-u)+e*p*(1+2*Y)*(a*z)*b))-
    D*e*s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)
def pace (s m Y R h U L a z t e d : ℝ) :=
  let w := a*z*(1-t)
  let D := t+w
  let X := w+m*z*D
  (1+z)*(s*D*((1-0.4*z)*(1-0.4*z))*(D*(amount s m Y L a z d+e*(1+m*z))-a*w-e*(a*z))+
     a*X*(2*value h a z t d*(s*D*(1-0.4*z))-(1+R*d*(a*z))*X))-e*s*D*((1-0.4*z)*(1-0.4*z))*(s*D*(1-0.4*z)*(1+U*(1-a)*z)+a*z*X)
theorem Rule.static_ok (r : Rule) (g : Move) :
    Proves 6 100000 (r.static g)
    (fun u => 0 ≤ ticket (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R)
      (cv r.H) (cv r.U) (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (cv g.P)
      (cv g.Q) (cv g.X+cv g.F*(1+u 1-u 0*u 1-u 2)) (cv g.O) (cv g.I)) :=
  single_ok r.Y r.B g.Q r.L r.S g.I g.X g.F r.H r.R r.M g.P g.O r.U
theorem Rule.dynamic_ok (r : Rule) :
    Proves 6 100000 r.dynamic
    (fun u => 0 ≤ pace (cv r.S) (cv r.M) (cv r.Y) (cv r.R)
      (cv r.H) (cv r.U) (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 5)) :=
  sweep_ok r.S r.L r.Y r.M r.H r.R r.U
end
def budRule : Rule := ⟨100000,42900,0,100000,107000,0,100000,100000⟩
def budBox : Block 6 := ![⟨0,100000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def budMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨12000,12000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨12000,12000,75000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨20000,20000,63500,0,43156,0⟩,
    ⟨12000,12000,63500,0,0,0⟩,
    ⟨30000,30000,75000,0,0,0⟩,
    ⟨40000,40000,63500,0,0,0⟩,
    ⟨30000,30000,62500,0,0,0⟩,
    ⟨40000,40000,62500,0,60544,0⟩,
    ⟨30000,30000,62500,0,26261,0⟩,
    ⟨40000,40000,62500,0,60826,0⟩,
    ⟨40000,40000,63500,0,68747,0⟩,
    ⟨30000,30000,62500,0,43509,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨30000,30000,63500,0,64663,0⟩,
    ⟨40000,40000,62500,0,67742,0⟩,
    ⟨20000,20000,70000,100000,0,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨20000,20000,63500,100000,43196,0⟩,
    ⟨12000,12000,63500,100000,0,0⟩,
    ⟨30000,30000,70000,100000,0,0⟩,
    ⟨40000,40000,63500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,0,0⟩,
    ⟨40000,40000,60000,100000,60547,0⟩,
    ⟨30000,30000,62500,100000,26258,0⟩,
    ⟨40000,40000,62500,100000,60823,0⟩,
    ⟨40000,40000,63500,100000,68732,0⟩,
    ⟨30000,30000,62500,100000,43504,0⟩,
    ⟨64000,64000,50000,100000,0,0⟩,
    ⟨30000,30000,63500,100000,64649,0⟩,
    ⟨40000,40000,62500,100000,67730,0⟩,
    ⟨64000,64000,70000,0,0,0⟩,
    ⟨50000,50000,55000,0,0,0⟩,
    ⟨50000,50000,60000,0,0,0⟩,
    ⟨40000,40000,55000,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨64000,64000,60000,0,66441,0⟩,
    ⟨50000,50000,60000,0,42280,0⟩,
    ⟨64000,64000,60000,0,47596,0⟩,
    ⟨50000,50000,55000,0,59204,0⟩,
    ⟨64000,64000,60000,100000,76021,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨80000,80000,50000,0,64547,0⟩,
    ⟨80000,80000,50000,0,72058,0⟩,
    ⟨64000,64000,40000,100000,0,0⟩,
    ⟨50000,50000,55000,100000,0,0⟩,
    ⟨40000,40000,55000,100000,0,0⟩,
    ⟨50000,50000,50000,100000,46927,0⟩,
    ⟨50000,50000,50000,100000,49578,0⟩,
    ⟨50000,50000,50000,100000,50976,0⟩,
    ⟨50000,50000,50000,100000,62839,0⟩,
    ⟨64000,64000,50000,100000,56913,0⟩,
    ⟨80000,80000,40000,100000,0,0⟩,
    ⟨50000,50000,55000,100000,76416,0⟩,
    ⟨80000,80000,40000,100000,70832,0⟩,
    ⟨50000,50000,40000,100000,0,0⟩,
    ⟨64000,64000,50000,100000,78265,0⟩,
    ⟨100000,100000,40000,0,69574,0⟩,
    ⟨100000,100000,30000,0,38711,0⟩,
    ⟨100000,100000,30000,0,49762,0⟩,
    ⟨80000,80000,30000,100000,0,0⟩,
    ⟨80000,80000,30000,100000,25700,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,20000,0,42840,0⟩,
    ⟨80000,80000,20000,100000,0,0⟩,
    ⟨80000,80000,30000,100000,67202,0⟩,
    ⟨100000,100000,20000,0,69476,0⟩,
    ⟨100000,100000,10000,0,75205,0⟩,
    ⟨100000,100000,0,0,0,0⟩,
    ⟨100000,100000,10000,0,73233,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
private def budSub_0 : Tree 6 := (.fork 4 50000 (.fork 2 3125 (.leaf 3) (.fork 1 7500 (.fork 1 3750 (.fork 1 1875 (.leaf 4) (.leaf 5)) (.leaf 5)) (.leaf 5))) (.fork 2 3125 (.leaf 6) (.fork 1 7500 (.fork 1 3750 (.fork 1 1875 (.leaf 7) (.leaf 8)) (.leaf 8)) (.leaf 8))))
private def budRun_0 : budSub_0.run (budRule.check budMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 2 6250) = true := by
  decide +kernel
private def budSub_1 : Tree 6 := (.fork 1 7500 (.fork 1 3750 (.leaf 9) (.fork 2 7812 (.leaf 10) (.leaf 11))) (.leaf 12))
private def budRun_1 : budSub_1.run (budRule.check budMove) (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 2 9375) = true := by
  decide +kernel
private def budSub_2 : Tree 6 := (.fork 0 50000 (.leaf 13) (.fork 0 75000 (.fork 3 50000 (.leaf 14) (.fork 3 75000 (.leaf 15) (.fork 3 87500 (.leaf 16) (.fork 1 7500 (.leaf 17) (.leaf 0))))) (.fork 3 50000 (.leaf 15) (.fork 3 75000 (.fork 3 62500 (.leaf 18) (.fork 1 7500 (.leaf 19) (.leaf 0))) (.fork 3 87500 (.fork 1 7500 (.fork 0 87500 (.leaf 20) (.fork 3 81250 (.fork 1 3750 (.leaf 21) (.fork 2 10937 (.leaf 22) (.leaf 23))) (.leaf 1))) (.leaf 0)) (.leaf 1))))))
private def budRun_2 : budSub_2.run (budRule.check budMove) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 2 9375) = true := by
  decide +kernel
private def budSub_3 : Tree 6 := (.fork 1 7500 (.fork 1 3750 (.leaf 24) (.fork 2 7812 (.leaf 25) (.leaf 26))) (.leaf 27))
private def budRun_3 : budSub_3.run (budRule.check budMove) (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 2 9375) = true := by
  decide +kernel
private def budSub_4 : Tree 6 := (.fork 0 50000 (.leaf 28) (.fork 0 75000 (.fork 3 50000 (.leaf 29) (.fork 3 75000 (.leaf 30) (.fork 3 87500 (.leaf 31) (.fork 1 7500 (.leaf 32) (.leaf 0))))) (.fork 3 50000 (.leaf 30) (.fork 3 75000 (.fork 3 62500 (.leaf 33) (.fork 1 7500 (.leaf 34) (.leaf 0))) (.fork 3 87500 (.fork 1 7500 (.fork 0 87500 (.leaf 35) (.fork 3 81250 (.fork 1 3750 (.leaf 36) (.fork 2 10937 (.leaf 37) (.leaf 38))) (.leaf 1))) (.leaf 0)) (.leaf 1))))))
private def budRun_4 : budSub_4.run (budRule.check budMove) (Tree.upper (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 2 9375) = true := by
  decide +kernel
private def budSub_5 : Tree 6 := (.fork 1 7500 (.leaf 39) (.leaf 40))
private def budRun_5 : budSub_5.run (budRule.check budMove) (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 4 50000) 0 50000) = true := by
  decide +kernel
private def budSub_6 : Tree 6 := (.fork 0 75000 (.fork 3 50000 (.leaf 41) (.fork 3 75000 (.fork 3 62500 (.leaf 42) (.fork 1 7500 (.leaf 43) (.leaf 0))) (.fork 3 87500 (.leaf 44) (.fork 1 7500 (.leaf 45) (.leaf 0))))) (.fork 3 50000 (.leaf 46) (.fork 3 75000 (.fork 3 62500 (.leaf 47) (.fork 1 7500 (.leaf 43) (.leaf 0))) (.fork 3 87500 (.fork 1 7500 (.leaf 48) (.leaf 0)) (.leaf 1)))))
private def budRun_6 : budSub_6.run (budRule.check budMove) (Tree.lower (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 4 50000) 0 50000) 2 18750) = true := by
  decide +kernel
private def budSub_7 : Tree 6 := (.fork 3 50000 (.leaf 49) (.fork 3 75000 (.leaf 50) (.fork 3 87500 (.leaf 51) (.fork 1 7500 (.leaf 49) (.leaf 0)))))
private def budRun_7 : budSub_7.run (budRule.check budMove) (Tree.upper (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 4 50000) 0 50000) 2 18750) = true := by
  decide +kernel
private def budSub_8 : Tree 6 := (.fork 0 50000 (.fork 1 7500 (.leaf 52) (.leaf 53)) (.fork 2 18750 (.fork 0 75000 (.fork 3 50000 (.leaf 53) (.fork 3 75000 (.leaf 54) (.fork 3 87500 (.leaf 55) (.fork 1 7500 (.leaf 56) (.leaf 0))))) (.fork 3 50000 (.leaf 57) (.fork 3 75000 (.fork 3 62500 (.leaf 58) (.fork 1 7500 (.leaf 59) (.leaf 0))) (.fork 3 87500 (.fork 1 7500 (.fork 1 3750 (.leaf 60) (.leaf 61)) (.leaf 0)) (.leaf 1))))) (.fork 1 7500 (.fork 4 75000 (.leaf 62) (.leaf 63)) (.leaf 64))))
private def budRun_8 : budSub_8.run (budRule.check budMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (budBox) 2 50000) 2 25000) 2 12500) 4 50000) = true := by
  decide +kernel
private def budSub_9 : Tree 6 := (.leaf 2)
private def budRun_9 : budSub_9.run (budRule.check budMove) (Tree.lower (Tree.upper (Tree.lower (budBox) 2 50000) 2 25000) 0 50000) = true := by
  decide +kernel
private def budSub_10 : Tree 6 := (.leaf 2)
private def budRun_10 : budSub_10.run (budRule.check budMove) (Tree.lower (Tree.upper (Tree.upper (Tree.lower (budBox) 2 50000) 2 25000) 0 50000) 3 50000) = true := by
  decide +kernel
private def budSub_11 : Tree 6 := (.fork 2 37500 (.leaf 65) (.leaf 66))
private def budRun_11 : budSub_11.run (budRule.check budMove) (Tree.lower (Tree.upper (Tree.upper (Tree.upper (Tree.lower (budBox) 2 50000) 2 25000) 0 50000) 3 50000) 4 50000) = true := by
  decide +kernel
private def budSub_12 : Tree 6 := (.fork 2 37500 (.fork 1 7500 (.fork 4 75000 (.leaf 67) (.fork 2 31250 (.fork 0 75000 (.leaf 68) (.leaf 69)) (.fork 4 87500 (.fork 0 75000 (.leaf 70) (.leaf 71)) (.leaf 72)))) (.fork 2 31250 (.fork 3 75000 (.leaf 73) (.leaf 0)) (.leaf 74))) (.fork 1 7500 (.fork 0 75000 (.leaf 2) (.fork 1 3750 (.leaf 2) (.fork 1 5625 (.fork 3 75000 (.leaf 2) (.fork 3 87500 (.leaf 2) (.leaf 1))) (.fork 3 75000 (.leaf 2) (.leaf 75))))) (.leaf 75)))
private def budRun_12 : budSub_12.run (budRule.check budMove) (Tree.upper (Tree.upper (Tree.upper (Tree.upper (Tree.lower (budBox) 2 50000) 2 25000) 0 50000) 3 50000) 4 50000) = true := by
  decide +kernel
private def budSub_13 : Tree 6 := (.fork 2 75000 (.fork 0 50000 (.leaf 76) (.fork 1 7500 (.leaf 2) (.fork 3 50000 (.leaf 2) (.fork 2 62500 (.leaf 77) (.leaf 2))))) (.fork 3 50000 (.fork 2 87500 (.leaf 2) (.fork 3 25000 (.fork 0 50000 (.leaf 76) (.fork 2 93750 (.leaf 2) (.leaf 2))) (.leaf 76))) (.leaf 2)))
private def budRun_13 : budSub_13.run (budRule.check budMove) (Tree.upper (budBox) 2 50000) = true := by
  decide +kernel
def budTree : Tree 6 := (.fork 2 50000 (.fork 2 25000 (.fork 2 12500 (.fork 2 6250 budSub_0 (.fork 4 50000 (.fork 2 9375 budSub_1 budSub_2) (.fork 2 9375 budSub_3 budSub_4))) (.fork 4 50000 (.fork 0 50000 budSub_5 (.fork 2 18750 budSub_6 budSub_7)) budSub_8)) (.fork 0 50000 budSub_9 (.fork 3 50000 budSub_10 (.fork 4 50000 budSub_11 budSub_12)))) budSub_13)
def budRun : budTree.run (budRule.check budMove) budBox = true :=
  (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork budRun_0 (Tree.run_fork (Tree.run_fork budRun_1 budRun_2) (Tree.run_fork budRun_3 budRun_4))) (Tree.run_fork (Tree.run_fork budRun_5 (Tree.run_fork budRun_6 budRun_7)) budRun_8)) (Tree.run_fork budRun_9 (Tree.run_fork budRun_10 (Tree.run_fork budRun_11 budRun_12)))) budRun_13)
def seedRule : Rule := ⟨94000,42900,0,100000,107000,100000,74000,100000⟩
def seedBox : Block 6 := ![⟨100000,105600⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def seedMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨12000,12000,70000,0,21938,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨0,100000,66500,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨20000,20000,70000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,21942,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨0,100000,66500,100000,0,0⟩,
    ⟨0,100000,55000,100000,0,0⟩,
    ⟨40000,40000,63500,0,0,0⟩,
    ⟨30000,30000,66500,0,0,0⟩,
    ⟨30000,30000,62500,0,0,0⟩,
    ⟨30000,30000,62500,0,60959,0⟩,
    ⟨20000,20000,65000,0,47121,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨30000,30000,62500,0,63671,0⟩,
    ⟨40000,40000,63500,100000,0,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,60954,0⟩,
    ⟨20000,20000,65000,100000,47126,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨30000,30000,62500,100000,63669,0⟩,
    ⟨64000,64000,60000,0,53823,0⟩,
    ⟨50000,50000,60000,0,67045,0⟩,
    ⟨50000,50000,60000,0,0,0⟩,
    ⟨64000,64000,50000,0,65669,0⟩,
    ⟨64000,64000,50000,100000,59638,0⟩,
    ⟨50000,50000,55000,100000,67225,0⟩,
    ⟨50000,50000,60000,100000,0,0⟩,
    ⟨64000,64000,40000,100000,68782,0⟩,
    ⟨100000,100000,50000,0,63997,0⟩,
    ⟨100000,100000,30000,0,59895,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
private def seedSub_0 : Tree 6 := (.fork 2 3125 (.fork 2 1562 (.leaf 3) (.fork 3 50000 (.leaf 4) (.leaf 5))) (.fork 3 50000 (.fork 3 25000 (.leaf 6) (.leaf 7)) (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 8) (.leaf 9)) (.leaf 4)) (.leaf 4))))
private def seedRun_0 : seedSub_0.run (seedRule.check seedMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (seedBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) = true := by
  decide +kernel
private def seedSub_1 : Tree 6 := (.fork 4 75000 (.fork 2 3125 (.fork 2 1562 (.leaf 10) (.fork 3 50000 (.leaf 11) (.leaf 12))) (.fork 3 50000 (.fork 3 25000 (.leaf 13) (.leaf 14)) (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 15) (.leaf 16)) (.leaf 11)) (.leaf 11)))) (.leaf 17))
private def seedRun_1 : seedSub_1.run (seedRule.check seedMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (seedBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) = true := by
  decide +kernel
private def seedSub_2 : Tree 6 := (.fork 4 50000 (.fork 3 50000 (.fork 3 25000 (.leaf 18) (.fork 3 37500 (.leaf 19) (.fork 1 7500 (.leaf 20) (.leaf 21)))) (.fork 2 9375 (.fork 3 75000 (.leaf 22) (.leaf 23)) (.leaf 24))) (.fork 3 50000 (.fork 3 25000 (.leaf 25) (.fork 3 37500 (.leaf 26) (.fork 1 7500 (.leaf 27) (.leaf 28)))) (.fork 2 9375 (.fork 3 75000 (.leaf 29) (.leaf 30)) (.leaf 31))))
private def seedRun_2 : seedSub_2.run (seedRule.check seedMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (seedBox) 2 50000) 2 25000) 2 12500) 2 6250) = true := by
  decide +kernel
private def seedSub_3 : Tree 6 := (.fork 4 50000 (.fork 2 18750 (.fork 3 50000 (.leaf 32) (.fork 3 75000 (.leaf 33) (.fork 3 87500 (.fork 1 7500 (.leaf 34) (.leaf 0)) (.leaf 1)))) (.leaf 35)) (.fork 2 18750 (.fork 3 50000 (.leaf 36) (.fork 3 75000 (.leaf 37) (.fork 3 87500 (.fork 1 7500 (.leaf 38) (.leaf 0)) (.leaf 1)))) (.fork 3 50000 (.leaf 2) (.leaf 39))))
private def seedRun_3 : seedSub_3.run (seedRule.check seedMove) (Tree.upper (Tree.lower (Tree.lower (seedBox) 2 50000) 2 25000) 2 12500) = true := by
  decide +kernel
private def seedSub_4 : Tree 6 := (.fork 1 7500 (.leaf 2) (.fork 2 37500 (.fork 4 50000 (.leaf 40) (.leaf 41)) (.leaf 2)))
private def seedRun_4 : seedSub_4.run (seedRule.check seedMove) (Tree.upper (Tree.lower (seedBox) 2 50000) 2 25000) = true := by
  decide +kernel
private def seedSub_5 : Tree 6 := (.leaf 2)
private def seedRun_5 : seedSub_5.run (seedRule.check seedMove) (Tree.lower (Tree.upper (seedBox) 2 50000) 2 75000) = true := by
  decide +kernel
private def seedSub_6 : Tree 6 := (.leaf 2)
private def seedRun_6 : seedSub_6.run (seedRule.check seedMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.upper (seedBox) 2 50000) 2 75000) 3 50000) 2 87500) 3 25000) 2 81250) = true := by
  decide +kernel
private def seedSub_7 : Tree 6 := (.leaf 2)
private def seedRun_7 : seedSub_7.run (seedRule.check seedMove) (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.upper (seedBox) 2 50000) 2 75000) 3 50000) 2 87500) 3 25000) 2 81250) 3 12500) 1 7500) = true := by
  decide +kernel
private def seedSub_8 : Tree 6 := (.fork 2 84375 (.leaf 2) (.fork 3 6250 (.fork 1 11250 (.leaf 2) (.fork 2 85937 (.leaf 2) (.fork 3 3125 (.fork 1 13125 (.leaf 2) (.fork 2 86718 (.fork 3 1562 (.fork 1 14062 (.leaf 2) (.fork 2 86327 (.fork 0 102800 (.leaf 2) (.leaf 2)) (.fork 0 102800 (.leaf 2) (.leaf 2)))) (.leaf 2)) (.fork 3 1562 (.fork 1 14062 (.leaf 2) (.fork 2 87109 (.fork 0 102800 (.leaf 2) (.leaf 2)) (.fork 0 102800 (.leaf 2) (.leaf 2)))) (.leaf 2)))) (.leaf 2)))) (.leaf 2)))
private def seedRun_8 : seedSub_8.run (seedRule.check seedMove) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.upper (seedBox) 2 50000) 2 75000) 3 50000) 2 87500) 3 25000) 2 81250) 3 12500) 1 7500) = true := by
  decide +kernel
private def seedSub_9 : Tree 6 := (.leaf 2)
private def seedRun_9 : seedSub_9.run (seedRule.check seedMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.upper (seedBox) 2 50000) 2 75000) 3 50000) 2 87500) 3 25000) 2 81250) 3 12500) = true := by
  decide +kernel
private def seedSub_10 : Tree 6 := (.leaf 2)
private def seedRun_10 : seedSub_10.run (seedRule.check seedMove) (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.upper (seedBox) 2 50000) 2 75000) 3 50000) 2 87500) 3 25000) = true := by
  decide +kernel
private def seedSub_11 : Tree 6 := (.fork 3 25000 (.fork 2 93750 (.leaf 2) (.leaf 2)) (.leaf 42))
private def seedRun_11 : seedSub_11.run (seedRule.check seedMove) (Tree.upper (Tree.lower (Tree.upper (Tree.upper (seedBox) 2 50000) 2 75000) 3 50000) 2 87500) = true := by
  decide +kernel
private def seedSub_12 : Tree 6 := (.leaf 2)
private def seedRun_12 : seedSub_12.run (seedRule.check seedMove) (Tree.upper (Tree.upper (Tree.upper (seedBox) 2 50000) 2 75000) 3 50000) = true := by
  decide +kernel
def seedTree : Tree 6 := (.fork 2 50000 (.fork 2 25000 (.fork 2 12500 (.fork 2 6250 (.fork 4 50000 seedSub_0 seedSub_1) seedSub_2) seedSub_3) seedSub_4) (.fork 2 75000 seedSub_5 (.fork 3 50000 (.fork 2 87500 (.fork 3 25000 (.fork 2 81250 seedSub_6 (.fork 3 12500 (.fork 1 7500 seedSub_7 seedSub_8) seedSub_9)) seedSub_10) seedSub_11) seedSub_12)))
def seedRun : seedTree.run (seedRule.check seedMove) seedBox = true :=
  (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork seedRun_0 seedRun_1) seedRun_2) seedRun_3) seedRun_4) (Tree.run_fork seedRun_5 (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork seedRun_6 (Tree.run_fork (Tree.run_fork seedRun_7 seedRun_8) seedRun_9)) seedRun_10) seedRun_11) seedRun_12)))
def stemRule : Rule := ⟨90000,42900,0,100000,107000,100000,74000,100000⟩
def stemBox : Block 6 := ![⟨105600,118000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def stemMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,75000,0,0,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨5000,5000,70000,0,23897,0⟩,
    ⟨20000,20000,66500,0,0,0⟩,
    ⟨12000,12000,66500,0,41447,0⟩,
    ⟨5000,5000,66500,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,75000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,23901,0⟩,
    ⟨30000,30000,70000,100000,0,0⟩,
    ⟨12000,12000,66500,100000,41467,0⟩,
    ⟨5000,5000,66500,100000,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨30000,30000,65000,0,0,0⟩,
    ⟨30000,30000,65000,0,62321,0⟩,
    ⟨30000,30000,66500,0,0,0⟩,
    ⟨20000,20000,63500,0,36758,0⟩,
    ⟨20000,20000,63500,0,55136,0⟩,
    ⟨40000,40000,62500,0,67658,0⟩,
    ⟨20000,20000,65000,0,66756,0⟩,
    ⟨30000,30000,62500,0,68540,0⟩,
    ⟨30000,30000,63500,100000,0,0⟩,
    ⟨30000,30000,65000,100000,62313,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨20000,20000,63500,100000,36791,0⟩,
    ⟨20000,20000,63500,100000,55129,0⟩,
    ⟨40000,40000,60000,100000,67491,0⟩,
    ⟨20000,20000,65000,100000,66753,0⟩,
    ⟨30000,30000,62500,100000,68537,0⟩,
    ⟨64000,64000,62500,0,68190,0⟩,
    ⟨50000,50000,60000,0,70125,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨80000,80000,55000,0,78360,0⟩,
    ⟨64000,64000,50000,100000,70505,0⟩,
    ⟨50000,50000,55000,100000,69746,0⟩,
    ⟨80000,80000,55000,100000,0,0⟩,
    ⟨80000,80000,40000,100000,78099,0⟩,
    ⟨100000,100000,30000,0,77928,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
private def stemSub_0 : Tree 6 := (.fork 2 3125 (.fork 2 1562 (.fork 1 7500 (.fork 3 25000 (.fork 2 781 (.leaf 3) (.fork 1 3750 (.leaf 4) (.leaf 3))) (.leaf 3)) (.leaf 3)) (.fork 3 25000 (.fork 3 12500 (.leaf 5) (.leaf 6)) (.leaf 7))) (.fork 3 25000 (.fork 3 12500 (.leaf 8) (.leaf 5)) (.fork 1 7500 (.leaf 5) (.fork 3 37500 (.leaf 9) (.leaf 10)))))
private def stemRun_0 : stemSub_0.run (stemRule.check stemMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (stemBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) = true := by
  decide +kernel
private def stemSub_1 : Tree 6 := (.fork 2 3125 (.fork 2 1562 (.fork 1 7500 (.fork 3 25000 (.fork 2 781 (.leaf 11) (.fork 1 3750 (.leaf 12) (.leaf 11))) (.leaf 11)) (.leaf 11)) (.fork 3 25000 (.fork 3 12500 (.leaf 13) (.leaf 14)) (.leaf 15))) (.fork 3 25000 (.fork 3 12500 (.leaf 16) (.leaf 13)) (.fork 1 7500 (.leaf 13) (.fork 3 37500 (.leaf 17) (.leaf 18)))))
private def stemRun_1 : stemSub_1.run (stemRule.check stemMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (stemBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) = true := by
  decide +kernel
private def stemSub_2 : Tree 6 := (.fork 1 7500 (.fork 3 75000 (.fork 4 50000 (.fork 2 3125 (.leaf 19) (.leaf 6)) (.fork 2 3125 (.leaf 20) (.leaf 14))) (.leaf 1)) (.leaf 21))
private def stemRun_2 : stemSub_2.run (stemRule.check stemMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (stemBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) = true := by
  decide +kernel
private def stemSub_3 : Tree 6 := (.fork 4 50000 (.fork 3 50000 (.fork 2 9375 (.fork 3 25000 (.leaf 22) (.fork 3 37500 (.leaf 23) (.fork 1 7500 (.leaf 24) (.fork 3 43750 (.fork 1 11250 (.leaf 25) (.leaf 0)) (.leaf 26))))) (.leaf 27)) (.fork 2 9375 (.leaf 28) (.leaf 29))) (.fork 3 50000 (.fork 2 9375 (.fork 3 25000 (.leaf 30) (.fork 3 37500 (.leaf 31) (.fork 1 7500 (.leaf 32) (.fork 3 43750 (.fork 1 11250 (.leaf 33) (.leaf 0)) (.leaf 34))))) (.leaf 35)) (.fork 2 9375 (.leaf 36) (.leaf 37))))
private def stemRun_3 : stemSub_3.run (stemRule.check stemMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (stemBox) 2 50000) 2 25000) 2 12500) 2 6250) = true := by
  decide +kernel
private def stemSub_4 : Tree 6 := (.fork 4 50000 (.fork 2 18750 (.fork 3 50000 (.leaf 38) (.fork 3 75000 (.fork 3 62500 (.leaf 39) (.fork 1 7500 (.leaf 40) (.leaf 0))) (.leaf 1))) (.leaf 41)) (.fork 2 18750 (.fork 3 50000 (.leaf 42) (.fork 3 75000 (.fork 3 62500 (.leaf 43) (.fork 1 7500 (.leaf 44) (.leaf 0))) (.leaf 1))) (.leaf 45)))
private def stemRun_4 : stemSub_4.run (stemRule.check stemMove) (Tree.upper (Tree.lower (Tree.lower (stemBox) 2 50000) 2 25000) 2 12500) = true := by
  decide +kernel
private def stemSub_5 : Tree 6 := (.fork 1 7500 (.leaf 2) (.fork 3 50000 (.leaf 2) (.fork 1 11250 (.fork 2 37500 (.leaf 46) (.leaf 2)) (.leaf 0))))
private def stemRun_5 : stemSub_5.run (stemRule.check stemMove) (Tree.upper (Tree.lower (stemBox) 2 50000) 2 25000) = true := by
  decide +kernel
private def stemSub_6 : Tree 6 := (.fork 2 75000 (.leaf 2) (.leaf 2))
private def stemRun_6 : stemSub_6.run (stemRule.check stemMove) (Tree.upper (stemBox) 2 50000) = true := by
  decide +kernel
def stemTree : Tree 6 := (.fork 2 50000 (.fork 2 25000 (.fork 2 12500 (.fork 2 6250 (.fork 3 50000 (.fork 4 50000 stemSub_0 stemSub_1) stemSub_2) stemSub_3) stemSub_4) stemSub_5) stemSub_6)
def stemRun : stemTree.run (stemRule.check stemMove) stemBox = true :=
  (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork stemRun_0 stemRun_1) stemRun_2) stemRun_3) stemRun_4) stemRun_5) stemRun_6)
def leafRule : Rule := ⟨85400,42900,0,100000,107000,100000,74000,100000⟩
def leafBox : Block 6 := ![⟨118000,135000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def leafMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨12000,12000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,6041,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨20000,20000,70000,0,69928,0⟩,
    ⟨12000,12000,70000,0,30216,0⟩,
    ⟨5000,5000,66500,0,0,0⟩,
    ⟨5000,5000,66500,0,30424,0⟩,
    ⟨30000,30000,75000,0,64761,0⟩,
    ⟨40000,40000,70000,0,0,0⟩,
    ⟨20000,20000,75000,0,46356,0⟩,
    ⟨20000,20000,66500,0,67932,0⟩,
    ⟨20000,20000,66500,0,71192,0⟩,
    ⟨12000,12000,75000,0,48298,0⟩,
    ⟨20000,20000,66500,0,77960,0⟩,
    ⟨20000,20000,66500,0,0,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨20000,20000,65000,0,71038,0⟩,
    ⟨12000,12000,66500,0,45348,0⟩,
    ⟨12000,12000,66500,0,53268,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,75000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,6035,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨12000,12000,66500,100000,25925,0⟩,
    ⟨12000,12000,66500,100000,29262,0⟩,
    ⟨5000,5000,66500,100000,0,0⟩,
    ⟨100000,100000,66500,0,0,0⟩,
    ⟨30000,30000,65000,100000,61817,0⟩,
    ⟨20000,20000,66500,100000,71061,0⟩,
    ⟨20000,20000,66500,100000,71287,0⟩,
    ⟨20000,20000,66500,100000,0,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨20000,20000,65000,100000,70991,0⟩,
    ⟨12000,12000,65000,100000,42035,0⟩,
    ⟨12000,12000,66500,100000,51018,0⟩,
    ⟨0,100000,55000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨40000,40000,65000,0,0,0⟩,
    ⟨30000,30000,70000,0,53368,0⟩,
    ⟨30000,30000,70000,0,69728,0⟩,
    ⟨40000,40000,66500,0,0,0⟩,
    ⟨30000,30000,70000,0,60805,0⟩,
    ⟨30000,30000,66500,0,58315,0⟩,
    ⟨30000,30000,66500,0,71099,0⟩,
    ⟨40000,40000,70000,0,76887,0⟩,
    ⟨20000,20000,62500,0,59621,0⟩,
    ⟨30000,30000,65000,0,78967,0⟩,
    ⟨20000,20000,62500,0,51382,0⟩,
    ⟨30000,30000,65000,0,0,0⟩,
    ⟨20000,20000,63500,0,65387,0⟩,
    ⟨30000,30000,63500,0,73225,0⟩,
    ⟨20000,20000,62500,0,67988,0⟩,
    ⟨20000,20000,63500,0,68664,0⟩,
    ⟨30000,30000,62500,0,78670,0⟩,
    ⟨40000,40000,70000,0,70435,0⟩,
    ⟨50000,50000,66500,0,74945,0⟩,
    ⟨40000,40000,62500,0,77603,0⟩,
    ⟨20000,20000,65000,0,76909,0⟩,
    ⟨80000,80000,60000,0,0,0⟩,
    ⟨30000,30000,63500,0,79152,0⟩,
    ⟨30000,30000,60000,0,0,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨40000,40000,62500,100000,72424,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨30000,30000,63500,100000,78516,0⟩,
    ⟨20000,20000,62500,100000,51355,0⟩,
    ⟨30000,30000,65000,100000,0,0⟩,
    ⟨20000,20000,62500,100000,65984,0⟩,
    ⟨30000,30000,63500,100000,73194,0⟩,
    ⟨20000,20000,62500,100000,66961,0⟩,
    ⟨20000,20000,63500,100000,0,0⟩,
    ⟨20000,20000,63500,100000,68241,0⟩,
    ⟨30000,30000,62500,100000,73102,0⟩,
    ⟨30000,30000,62500,100000,75676,0⟩,
    ⟨20000,20000,62500,100000,61799,0⟩,
    ⟨40000,40000,60000,100000,73349,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨40000,40000,60000,100000,69794,0⟩,
    ⟨40000,40000,60000,100000,76448,0⟩,
    ⟨20000,20000,62500,100000,70824,0⟩,
    ⟨40000,40000,60000,100000,0,0⟩,
    ⟨30000,30000,60000,100000,71130,0⟩,
    ⟨20000,20000,60000,100000,50681,0⟩,
    ⟨80000,80000,55000,0,57038,0⟩,
    ⟨64000,64000,50000,100000,29809,0⟩,
    ⟨64000,64000,66500,0,65719,0⟩,
    ⟨64000,64000,60000,0,54587,0⟩,
    ⟨64000,64000,62500,0,78248,0⟩,
    ⟨50000,50000,60000,0,76389,0⟩,
    ⟨80000,80000,60000,0,71839,0⟩,
    ⟨64000,64000,50000,0,63717,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨64000,64000,50000,100000,79096,0⟩,
    ⟨40000,40000,55000,100000,71800,0⟩,
    ⟨50000,50000,50000,100000,70555,0⟩,
    ⟨64000,64000,50000,100000,71299,0⟩,
    ⟨100000,100000,55000,0,73886,0⟩,
    ⟨100000,100000,30000,0,67629,0⟩,
    ⟨100000,100000,20000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
private def leafSub_0 : Tree 6 := (.leaf 3)
private def leafRun_0 : leafSub_0.run (leafRule.check leafMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 2 3125) 3 25000) 2 1562) 4 25000) = true := by
  decide +kernel
private def leafSub_1 : Tree 6 := (.fork 4 37500 (.leaf 4) (.fork 3 12500 (.fork 2 781 (.fork 0 126500 (.fork 1 3750 (.fork 2 390 (.fork 1 1875 (.fork 3 6250 (.fork 2 195 (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 4)) (.leaf 5)) (.fork 1 5625 (.fork 3 6250 (.fork 2 390 (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 4))) (.leaf 4)) (.leaf 5)) (.fork 1 3750 (.fork 2 781 (.leaf 4) (.leaf 5)) (.leaf 4))))
private def leafRun_1 : leafSub_1.run (leafRule.check leafMove) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 2 3125) 3 25000) 2 1562) 4 25000) 1 7500) = true := by
  decide +kernel
private def leafSub_2 : Tree 6 := (.fork 3 12500 (.fork 2 781 (.leaf 4) (.fork 3 6250 (.leaf 6) (.leaf 4))) (.leaf 7))
private def leafRun_2 : leafSub_2.run (leafRule.check leafMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 2 3125) 3 25000) 2 1562) 4 25000) 1 7500) = true := by
  decide +kernel
private def leafSub_3 : Tree 6 := (.fork 3 12500 (.fork 0 126500 (.fork 1 7500 (.leaf 8) (.fork 3 6250 (.leaf 9) (.leaf 6))) (.fork 1 7500 (.leaf 8) (.fork 1 11250 (.leaf 8) (.leaf 6)))) (.leaf 10))
private def leafRun_3 : leafSub_3.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 2 3125) 3 25000) 2 1562) = true := by
  decide +kernel
private def leafSub_4 : Tree 6 := (.fork 2 1562 (.leaf 4) (.fork 3 37500 (.fork 1 7500 (.leaf 6) (.leaf 7)) (.leaf 7)))
private def leafRun_4 : leafSub_4.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 2 3125) 3 25000) = true := by
  decide +kernel
private def leafSub_5 : Tree 6 := (.fork 1 7500 (.leaf 11) (.fork 2 4687 (.fork 3 12500 (.leaf 12) (.fork 3 18750 (.leaf 13) (.fork 1 11250 (.leaf 14) (.leaf 15)))) (.fork 3 12500 (.leaf 16) (.fork 3 18750 (.fork 1 11250 (.leaf 17) (.fork 4 25000 (.leaf 18) (.leaf 19))) (.fork 1 11250 (.leaf 20) (.fork 4 25000 (.leaf 21) (.leaf 22)))))))
private def leafRun_5 : leafSub_5.run (leafRule.check leafMove) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 2 3125) 3 25000) = true := by
  decide +kernel
private def leafSub_6 : Tree 6 := (.fork 2 4687 (.fork 3 37500 (.fork 1 7500 (.leaf 8) (.leaf 6)) (.leaf 6)) (.fork 4 25000 (.leaf 5) (.fork 3 37500 (.fork 1 7500 (.leaf 23) (.fork 3 31250 (.fork 1 11250 (.fork 2 5468 (.leaf 24) (.leaf 25)) (.leaf 0)) (.leaf 26))) (.leaf 27))))
private def leafRun_6 : leafSub_6.run (leafRule.check leafMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 2 3125) 3 25000) = true := by
  decide +kernel
private def leafSub_7 : Tree 6 := (.fork 4 56250 (.fork 3 12500 (.fork 2 781 (.fork 0 126500 (.fork 1 3750 (.fork 2 390 (.fork 1 1875 (.fork 3 6250 (.fork 2 195 (.leaf 28) (.leaf 29)) (.leaf 28)) (.leaf 28)) (.leaf 29)) (.fork 1 5625 (.fork 3 6250 (.fork 2 390 (.leaf 28) (.leaf 29)) (.leaf 28)) (.leaf 28))) (.leaf 28)) (.leaf 29)) (.fork 1 3750 (.fork 2 781 (.leaf 28) (.leaf 29)) (.leaf 28))) (.leaf 30))
private def leafRun_7 : leafSub_7.run (leafRule.check leafMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 4 75000) 2 3125) 4 62500) 3 25000) 2 1562) 1 7500) = true := by
  decide +kernel
private def leafSub_8 : Tree 6 := (.fork 3 12500 (.fork 2 781 (.leaf 28) (.fork 0 126500 (.leaf 31) (.fork 3 6250 (.leaf 31) (.leaf 30)))) (.leaf 30))
private def leafRun_8 : leafSub_8.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 4 75000) 2 3125) 4 62500) 3 25000) 2 1562) 1 7500) = true := by
  decide +kernel
private def leafSub_9 : Tree 6 := (.fork 3 12500 (.fork 1 7500 (.leaf 32) (.fork 3 6250 (.leaf 32) (.leaf 31))) (.leaf 33))
private def leafRun_9 : leafSub_9.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 4 75000) 2 3125) 4 62500) 3 25000) 2 1562) = true := by
  decide +kernel
private def leafSub_10 : Tree 6 := (.fork 2 1562 (.leaf 28) (.fork 3 37500 (.fork 1 7500 (.leaf 31) (.leaf 30)) (.leaf 30)))
private def leafRun_10 : leafSub_10.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 4 75000) 2 3125) 4 62500) 3 25000) = true := by
  decide +kernel
private def leafSub_11 : Tree 6 := (.leaf 34)
private def leafRun_11 : leafSub_11.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 4 75000) 2 3125) 4 62500) = true := by
  decide +kernel
private def leafSub_12 : Tree 6 := (.fork 3 25000 (.fork 3 12500 (.leaf 35) (.fork 2 4687 (.fork 1 7500 (.leaf 32) (.fork 0 126500 (.leaf 36) (.fork 3 18750 (.leaf 37) (.leaf 38)))) (.fork 1 7500 (.leaf 39) (.fork 3 18750 (.leaf 40) (.fork 1 11250 (.leaf 41) (.leaf 42)))))) (.fork 2 4687 (.fork 3 37500 (.fork 1 7500 (.leaf 32) (.leaf 38)) (.leaf 31)) (.fork 3 37500 (.fork 1 7500 (.leaf 43) (.fork 3 31250 (.fork 1 11250 (.fork 2 5468 (.leaf 44) (.leaf 45)) (.leaf 0)) (.leaf 46))) (.leaf 47))))
private def leafRun_12 : leafSub_12.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 4 75000) 2 3125) = true := by
  decide +kernel
private def leafSub_13 : Tree 6 := (.leaf 48)
private def leafRun_13 : leafSub_13.run (leafRule.check leafMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 4 50000) 4 75000) = true := by
  decide +kernel
private def leafSub_14 : Tree 6 := (.fork 2 3125 (.leaf 49) (.fork 4 50000 (.leaf 6) (.leaf 31)))
private def leafRun_14 : leafSub_14.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) = true := by
  decide +kernel
private def leafSub_15 : Tree 6 := (.leaf 50)
private def leafRun_15 : leafSub_15.run (leafRule.check leafMove) (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) 1 7500) = true := by
  decide +kernel
private def leafSub_16 : Tree 6 := (.fork 2 7812 (.fork 3 12500 (.leaf 51) (.fork 3 18750 (.leaf 52) (.fork 1 11250 (.leaf 53) (.fork 0 126500 (.leaf 54) (.fork 3 21875 (.fork 1 13125 (.leaf 55) (.leaf 0)) (.fork 1 13125 (.leaf 56) (.leaf 0))))))) (.leaf 57))
private def leafRun_16 : leafSub_16.run (leafRule.check leafMove) (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) 1 7500) 2 9375) 3 25000) = true := by
  decide +kernel
private def leafSub_17 : Tree 6 := (.fork 1 11250 (.fork 2 7812 (.fork 4 25000 (.leaf 9) (.fork 5 1562 (.leaf 58) (.fork 3 37500 (.fork 3 31250 (.leaf 59) (.fork 0 126500 (.leaf 60) (.fork 3 34375 (.fork 1 9375 (.leaf 61) (.fork 2 7031 (.leaf 62) (.leaf 63))) (.leaf 64)))) (.leaf 65)))) (.leaf 66)) (.leaf 0))
private def leafRun_17 : leafSub_17.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) 1 7500) 2 9375) 3 25000) = true := by
  decide +kernel
private def leafSub_18 : Tree 6 := (.fork 3 25000 (.fork 4 25000 (.leaf 67) (.leaf 68)) (.fork 1 11250 (.leaf 69) (.leaf 0)))
private def leafRun_18 : leafSub_18.run (leafRule.check leafMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) 1 7500) 2 9375) = true := by
  decide +kernel
private def leafSub_19 : Tree 6 := (.fork 2 9375 (.leaf 70) (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 71) (.leaf 72)) (.fork 1 7500 (.leaf 73) (.leaf 0))) (.leaf 1)))
private def leafRun_19 : leafSub_19.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) = true := by
  decide +kernel
private def leafSub_20 : Tree 6 := (.fork 3 12500 (.leaf 74) (.fork 1 7500 (.leaf 74) (.leaf 75)))
private def leafRun_20 : leafSub_20.run (leafRule.check leafMove) (Tree.lower (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) 3 25000) = true := by
  decide +kernel
private def leafSub_21 : Tree 6 := (.fork 2 7812 (.fork 3 37500 (.fork 1 7500 (.leaf 76) (.fork 3 31250 (.fork 1 11250 (.leaf 77) (.leaf 0)) (.fork 1 11250 (.fork 0 126500 (.leaf 78) (.fork 3 34375 (.fork 1 9375 (.leaf 79) (.fork 2 7031 (.leaf 80) (.leaf 81))) (.leaf 82))) (.leaf 0)))) (.fork 1 7500 (.leaf 83) (.leaf 84))) (.fork 3 37500 (.fork 1 7500 (.leaf 74) (.leaf 85)) (.fork 1 7500 (.leaf 74) (.fork 3 43750 (.fork 1 11250 (.leaf 86) (.leaf 0)) (.leaf 87)))))
private def leafRun_21 : leafSub_21.run (leafRule.check leafMove) (Tree.lower (Tree.upper (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) 3 25000) 2 9375) = true := by
  decide +kernel
private def leafSub_22 : Tree 6 := (.fork 3 37500 (.leaf 88) (.fork 1 7500 (.leaf 89) (.fork 3 43750 (.fork 1 11250 (.leaf 90) (.leaf 0)) (.fork 1 11250 (.leaf 91) (.leaf 0)))))
private def leafRun_22 : leafSub_22.run (leafRule.check leafMove) (Tree.upper (Tree.upper (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) 3 25000) 2 9375) = true := by
  decide +kernel
private def leafSub_23 : Tree 6 := (.fork 2 9375 (.leaf 92) (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 93) (.leaf 94)) (.leaf 95)) (.leaf 1)))
private def leafRun_23 : leafSub_23.run (leafRule.check leafMove) (Tree.upper (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) 2 6250) 4 50000) 3 50000) = true := by
  decide +kernel
private def leafSub_24 : Tree 6 := (.fork 1 7500 (.fork 4 50000 (.leaf 96) (.leaf 97)) (.fork 4 50000 (.fork 2 18750 (.fork 3 50000 (.fork 2 15625 (.fork 3 25000 (.leaf 98) (.fork 1 11250 (.leaf 99) (.leaf 0))) (.leaf 100)) (.fork 1 11250 (.fork 3 75000 (.leaf 101) (.leaf 0)) (.leaf 0))) (.fork 3 50000 (.leaf 102) (.fork 1 11250 (.leaf 103) (.leaf 0)))) (.fork 3 50000 (.fork 3 25000 (.leaf 104) (.leaf 105)) (.fork 2 18750 (.fork 2 15625 (.leaf 106) (.leaf 107)) (.leaf 108)))))
private def leafRun_24 : leafSub_24.run (leafRule.check leafMove) (Tree.upper (Tree.lower (Tree.lower (leafBox) 2 50000) 2 25000) 2 12500) = true := by
  decide +kernel
private def leafSub_25 : Tree 6 := (.fork 1 7500 (.leaf 2) (.fork 4 50000 (.fork 2 37500 (.leaf 109) (.leaf 2)) (.fork 2 37500 (.leaf 110) (.leaf 111))))
private def leafRun_25 : leafSub_25.run (leafRule.check leafMove) (Tree.upper (Tree.lower (leafBox) 2 50000) 2 25000) = true := by
  decide +kernel
private def leafSub_26 : Tree 6 := (.leaf 2)
private def leafRun_26 : leafSub_26.run (leafRule.check leafMove) (Tree.upper (leafBox) 2 50000) = true := by
  decide +kernel
def leafTree : Tree 6 := (.fork 2 50000 (.fork 2 25000 (.fork 2 12500 (.fork 2 6250 (.fork 3 50000 (.fork 4 50000 (.fork 2 3125 (.fork 3 25000 (.fork 2 1562 (.fork 4 25000 leafSub_0 (.fork 1 7500 leafSub_1 leafSub_2)) leafSub_3) leafSub_4) (.fork 3 25000 leafSub_5 leafSub_6)) (.fork 4 75000 (.fork 2 3125 (.fork 4 62500 (.fork 3 25000 (.fork 2 1562 (.fork 1 7500 leafSub_7 leafSub_8) leafSub_9) leafSub_10) leafSub_11) leafSub_12) leafSub_13)) leafSub_14) (.fork 4 50000 (.fork 3 50000 (.fork 1 7500 leafSub_15 (.fork 2 9375 (.fork 3 25000 leafSub_16 leafSub_17) leafSub_18)) leafSub_19) (.fork 3 50000 (.fork 3 25000 leafSub_20 (.fork 2 9375 leafSub_21 leafSub_22)) leafSub_23))) leafSub_24) leafSub_25) leafSub_26)
def leafRun : leafTree.run (leafRule.check leafMove) leafBox = true :=
  (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork leafRun_0 (Tree.run_fork leafRun_1 leafRun_2)) leafRun_3) leafRun_4) (Tree.run_fork leafRun_5 leafRun_6)) (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork leafRun_7 leafRun_8) leafRun_9) leafRun_10) leafRun_11) leafRun_12) leafRun_13)) leafRun_14) (Tree.run_fork (Tree.run_fork (Tree.run_fork leafRun_15 (Tree.run_fork (Tree.run_fork leafRun_16 leafRun_17) leafRun_18)) leafRun_19) (Tree.run_fork (Tree.run_fork leafRun_20 (Tree.run_fork leafRun_21 leafRun_22)) leafRun_23))) leafRun_24) leafRun_25) leafRun_26)
end Stone
end Bits
namespace Bits
open Finset
open scoped Classical
namespace Stone
variable {s m Y b R h U L a z t e u d p q x o i : ℝ}
structure Spot (a z t e d : ℝ) : Prop where
  pa : 0 < a
  pz : 0 < z
  uz : z ≤ 0.15
  nt : 0 ≤ t
  ut : t ≤ 1
  uc : t ≤ 1+z-a*z
  max : e+0.24998*a < 1
  product : z*e+1.9*z*z < 1.96*d
def Wins (s m Y b R h U L a z t e u d : ℝ) : Prop :=
  ∃ p q x o i : ℝ, 0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    0 ≤ o ∧ o ≤ 1 ∧ 0 ≤ i ∧
    0 ≤ ticket s m Y b R h U L a z t e u d p q x o i
lemma pct {v : ℕ} (h : v ≤ 100000) : cv v ≤ 1 := (cv_mono h).trans_eq cv_one
lemma Inside_low {x : Fin 6 → ℝ} {B : Block 6} (g : Inside 100000 B x) (j : Fin 6) :
    cv (B j).1 ≤ x j := by
  have h := (g j).1
  norm_num at h
  unfold cv
  linarith
lemma top_choice (lo : 0.14 ≤ t) (hi : t ≤ 1) (pm : 0 ≤ m) (lm : m ≤ 0.46)
    (ps : 0.82 ≤ s) (nz : 0 ≤ z) (uz : z ≤ 0.15) (na : 0 ≤ a) (ua : a ≤ 1.35) :
    let w := a*z*(1-t)
    let D := t+w
    0 < D ∧ 0 ≤ w+m*z*D ∧ w+m*z*D ≤ s*D*(1-0.4*z) := by
  intro w D
  have n : 0 ≤ w := mul_nonneg (mul_nonneg na nz) (sub_nonneg.mpr hi)
  have pw : 0 < D := by unfold D; linarith only [n,lo]
  have aw : w ≤ 0.203 := by
    unfold w
    linarith only [mul_le_mul ua uz nz (by norm_num),mul_nonneg (mul_nonneg na nz)
      (by linarith : 0 ≤ t)]
  have m' : m*z ≤ 0.069 := by linarith only [mul_le_mul lm uz nz (by norm_num)]
  refine ⟨pw,add_nonneg n (mul_nonneg (mul_nonneg pm nz) pw.le),?_⟩
  have e : w ≤ 0.6*D := by unfold D; linarith only [lo,aw]
  linarith only [e,mul_le_mul_of_nonneg_right m' pw.le,
    mul_le_mul (mul_le_mul_of_nonneg_right ps pw.le)
      (by linarith only [uz] : 0.94 ≤ 1-0.4*z) (by norm_num) (mul_nonneg (by linarith only [ps]) pw.le),pw]
lemma pace_win (w : Spot a z t e d) (ua : a ≤ 1.35) (pm : 0 ≤ m) (lm : m ≤ 0.46)
    (lo : 0.14 ≤ t) (ps : 0.82 ≤ s) (av : 0 ≤ pace s m 0 R h U L a z t e d) :
    Wins s m 0 1 R h U L a z t e u d := by
  obtain ⟨pD,px,ux⟩ := top_choice lo w.ut pm lm ps w.pz.le w.uz w.pa.le ua
  let W := a*z*(1-t)
  let D := t+W
  let X := W+m*z*D
  let x := X/(s*D*(1-0.4*z))
  have pos : 0 < s*D*(1-0.4*z) := mul_pos (mul_pos (by linarith) pD) (by linarith only [w.uz])
  have hx : x * (s*D*(1-0.4*z)) = X := div_mul_cancel₀ _ pos.ne'
  refine ⟨1,1,x,0,0,zero_le_one,le_rfl,one_pos,le_rfl,div_nonneg px pos.le,
      (div_le_one pos).mpr ux,le_rfl,zero_le_one,le_rfl,?_⟩
  apply nonneg_of_mul_nonneg_left _ (mul_pos pos (show 0 < 1-0.4*z by linarith only [w.uz]))
  apply le_trans av
  apply le_of_eq
  have eq : den 0 1 a z t 1 = D := by simp [den,D,W]
  unfold pace ticket
  dsimp only
  rw [eq]
  change (1+z)*(s*D*((1-0.4*z)*(1-0.4*z))*(D*(amount s m 0 L a z d+e*(1+m*z))-a*W-e*(a*z))+
    a*X*(2*value h a z t d*(s*D*(1-0.4*z))-(1+R*d*(a*z))*X))-
      e*s*D*((1-0.4*z)*(1-0.4*z))*(s*D*(1-0.4*z)*(1+U*(1-a)*z)+a*z*X) = _
  rw [← hx]
  unfold X at hx
  unfold W at hx ⊢
  linear_combination (1+z)*s*D*(1-0.4*z)^2*a*u*hx
def Certifies (r : Rule) (u : Fin 6 → ℝ) :=
    Spot (u 0) (u 1) (u 2) (u 3) (u 5) →
    (cv r.B = 1 → u 0 ≤ 1.35) →
    Wins (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U)
      (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
theorem Rule.verify (r : Rule) (pick : ℕ → Move) (u : Fin 6 → ℝ) (B : Block 6) (i : ℕ)
    (hx : Inside 100000 B u) (ok : r.check pick B i = true) : Certifies r u := by
  intro w st
  match i with
  | 0 =>
    have m : 1960000 * (B 5).2 ≤ 10 * (B 1).1 * (B 3).1 + 19 * (B 1).1 * (B 1).1 := of_decide_eq_true ok
    have m' : (1960000:ℝ) * ↑(B 5).2 ≤ 10 * ↑(B 1).1 * ↑(B 3).1 + 19 * ↑(B 1).1 * ↑(B 1).1 := by exact_mod_cast m
    have b := mul_le_mul (Inside_low hx 1) (Inside_low hx 3) (cv_n _) w.pz.le
    have c := mul_le_mul (Inside_low hx 1) (Inside_low hx 1) (cv_n _) w.pz.le
    have e := (hx 5).2
    norm_num at e
    unfold cv at b c
    linarith only [b,c,e,m',w.product]
  | 1 =>
    have m : 10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1 := of_decide_eq_true ok
    have m' : (10000000000:ℝ) ≤ 100000 * ↑(B 3).1 + 24998 * ↑(B 0).1 := by exact_mod_cast m
    have a := Inside_low hx 0
    have e := Inside_low hx 3
    unfold cv at a e
    linarith only [a,e,m',w.max]
  | 2 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨y,b,t,s,m⟩,l⟩ := ok
    have uB : cv r.B = 1 := by rw [b,cv_one]
    have nY : cv r.Y = 0 := by rw [y]; norm_num [cv]
    have a := r.dynamic_ok _ _ hx l
    rw [nY] at a
    rw [nY,uB]
    apply pace_win w (st uB) (cv_n _) _ _ _ a
    · exact (cv_mono m).trans (by norm_num [cv])
    · exact le_trans (by norm_num [cv]) ((cv_mono t).trans (Inside_low hx 2))
    · exact le_trans (by norm_num [cv]) (cv_mono s)
  | j+3 =>
    simp only [check,Move.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨q,g,v,o,x,k⟩,e⟩ := ok
    have qp : 0 < cv (pick j).Q := by unfold cv; positivity
    have mx : cv (pick j).X + cv (pick j).F ≤ 1 := by
      have b := pct x
      unfold cv at *
      rw [Nat.cast_add,add_mul] at b
      exact b
    refine ⟨_,_,_,_,_,cv_n _,cv_mono g,qp,pct v,?_,?_,cv_n _,pct o,cv_n _,
      r.static_ok (pick j) _ _ hx e⟩
    · exact add_nonneg (cv_n _) (mul_nonneg (cv_n _) (sub_nonneg.mpr w.uc))
    · rcases k with h|h
      · rw [h]
        norm_num [cv] at mx ⊢
        linarith only [mx,show (0:ℝ) ≤ ↑(pick j).F by positivity]
      · have a := cv_one.ge.trans ((cv_mono h).trans (Inside_low hx 0))
        have u' : 1+u 1-u 0*u 1-u 2 ≤ 1 := by
          linarith only [w.nt,mul_le_mul_of_nonneg_right a w.pz.le]
        exact le_trans (add_le_add le_rfl (mul_le_of_le_one_right (cv_n _) u')) mx
def Gives (a z d s m Y b R h U L : ℝ) :=
   ∀ t e u, Spot a z t e d → 0 ≤ e → 0 ≤ u → u ≤ 1 → Wins s m Y b R h U L a z t e u d
lemma to_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,15000),(0,100000),(0,100000),(0,100000),(625,2500)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,w.uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]
lemma use_run {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,15000),(0,100000),(0,100000),(0,100000),(625,2500)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  exact Tree.good (r.verify pick) T (to_cube w ne nu uu ld ud a0 a1) run w step
lemma budGives (z : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 1 0.429 0 1 1.07 0 1 1 := by
  have k := use_run (lo:=0) (hi:=100000) (a:=a) (z:=z) (r:=budRule)
    (pick:=budMove) (T:=budTree) budRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,budRule]; linarith)
  norm_num [cv,budRule] at k ⊢
  exact k
lemma seedGives (z : ℝ) (a0 : 1 ≤ a) (a1 : a ≤ 1.056) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.94 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=100000) (hi:=105600) (a:=a) (z:=z) (r:=seedRule)
    (pick:=seedMove) (T:=seedTree) seedRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,seedRule]; linarith)
  norm_num [cv,seedRule] at k ⊢
  exact k
lemma stemGives (z : ℝ) (a0 : 1.056 ≤ a) (a1 : a ≤ 1.18) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.9 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=105600) (hi:=118000) (a:=a) (z:=z) (r:=stemRule)
    (pick:=stemMove) (T:=stemTree) stemRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,stemRule]; linarith)
  norm_num [cv,stemRule] at k ⊢
  exact k
lemma leafGives (z : ℝ) (a0 : 1.18 ≤ a) (a1 : a ≤ 1.35) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.854 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=118000) (hi:=135000) (a:=a) (z:=z) (r:=leafRule)
    (pick:=leafMove) (T:=leafTree) leafRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,leafRule]; linarith)
  norm_num [cv,leafRule] at k ⊢
  exact k
open Lamp (blend share)
noncomputable def toll (s m Y U a z x : ℝ) :=
  s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) - (1+2*Y) - m*z
lemma den_pos (ba : 1 ≤ b) (ny : 0 ≤ Y) (na : 0 < a) (nz : 0 < z)
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q) : 0 < den Y b a z t q := by
  have pb : 0 < b := lt_of_lt_of_le zero_lt_one ba
  have h : 0 ≤ b-t := sub_nonneg.mpr (ut.trans ba)
  unfold den
  rcases nt.eq_or_lt with e|e
  · subst t; simp; positivity
  positivity
lemma charge (ba : 1 ≤ b) (ny : 0 ≤ Y) (na : 0 < a) (nz : 0 < z)
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q)
    (ni : 0 ≤ i) (cr : z*e+1.9*z*z < 1.96*d)
    (ok : 0 ≤ ticket s m Y b R h U L a z t e u d p q x o i) :
    a*(blend b Y p q (a*z) t u o + (s*x*(1-0.4*z)-Y-m*z)*u -
      s*x*(2*value h a z t d - (1+R*d*(a*z))*x)) +
      e*(toll s m Y U a z x+share b Y p q (a*z) t) ≤ amount s m Y L a z d := by
  have pd := den_pos ba ny na nz nt ut pq
  unfold ticket at ok
  dsimp only at ok
  unfold blend toll share
  change 0 < (1+2*Y)*b*t+q*(a*z)*(b-t) at pd
  unfold den at ok
  generalize (1+2*Y)*b*t+q*(a*z)*(b-t) = D at ok pd ⊢
  field_simp
  unfold Lamp.bar
  unfold bar at ok
  linarith only [ok,mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 1+z by linarith only [nz]) pd.le) ni) (show 0 ≤ 1.96*d-z*e-1.9*z*z by linarith only [cr])]
end Stone
end Bits
namespace Bits
open Finset
open scoped Classical
namespace Stone
variable {s m Y b R h U L a z t e u d p q x o i : ℝ}
def tidewaxRule : Rule := ⟨85100,0,0,100001,107000,100000,74000,0⟩
def tidewaxBox : Block 6 := ![⟨135000,160000⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tidewaxMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨500,500,75000,0,0,0⟩,
    ⟨2000,2000,75000,0,0,0⟩,
    ⟨1000,1000,75000,0,0,0⟩,
    ⟨50000,50000,75000,0,0,0⟩,
    ⟨7500,7500,75000,0,0,0⟩,
    ⟨4000,4000,75000,0,0,0⟩,
    ⟨37500,37500,75000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨75000,75000,75000,0,0,0⟩,
    ⟨7500,7500,85000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨10500,10500,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨500,500,75000,100000,0,0⟩,
    ⟨2000,2000,75000,100000,0,0⟩,
    ⟨1000,1000,75000,100000,0,0⟩,
    ⟨100000,100000,75000,0,0,0⟩,
    ⟨7500,7500,75000,100000,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨0,100000,66500,100000,0,0⟩,
    ⟨0,100000,60000,100000,0,0⟩,
    ⟨100000,100000,70000,0,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨10500,10500,70000,100000,0,0⟩,
    ⟨7500,7500,60000,100000,0,0⟩,
    ⟨62500,62500,70000,0,0,0⟩,
    ⟨12500,12500,70000,0,0,0⟩,
    ⟨7500,7500,66500,0,0,0⟩,
    ⟨75000,75000,66500,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨12500,12500,70000,100000,0,0⟩,
    ⟨7500,7500,66500,100000,0,0⟩,
    ⟨100000,100000,66500,0,0,0⟩,
    ⟨15000,15000,65000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨0,100000,66500,0,0,0⟩,
    ⟨10500,10500,65000,0,0,0⟩,
    ⟨10500,10500,65000,100000,0,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨25000,25000,70000,0,0,0⟩,
    ⟨25000,25000,65000,0,0,0⟩,
    ⟨75000,75000,65000,0,0,0⟩,
    ⟨15000,15000,63500,0,0,0⟩,
    ⟨25000,25000,63500,0,0,0⟩,
    ⟨25000,25000,62500,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨75000,75000,55000,100000,0,0⟩,
    ⟨75000,75000,63500,100000,0,0⟩,
    ⟨25000,25000,65000,100000,0,0⟩,
    ⟨15000,15000,63500,100000,0,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨25000,25000,63500,100000,0,0⟩,
    ⟨25000,25000,62500,100000,0,0⟩,
    ⟨25000,25000,60000,100000,0,0⟩,
    ⟨4000,4000,50000,100000,0,0⟩,
    ⟨75000,75000,60000,100000,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
private def tidewaxSub_0 : Tree 6 := (.fork 4 25000 (.leaf 3) (.fork 3 12500 (.fork 2 781 (.fork 1 2700 (.leaf 4) (.fork 4 37500 (.leaf 4) (.fork 2 390 (.fork 2 195 (.leaf 4) (.leaf 5)) (.fork 3 6250 (.leaf 6) (.leaf 7))))) (.fork 1 2700 (.leaf 8) (.fork 0 147500 (.fork 1 4050 (.leaf 9) (.fork 4 37500 (.leaf 10) (.fork 0 141250 (.fork 3 6250 (.leaf 11) (.fork 2 1171 (.leaf 12) (.leaf 13))) (.leaf 13)))) (.leaf 13)))) (.leaf 14)))
private def tidewaxRun_0 : tidewaxSub_0.run (tidewaxRule.check tidewaxMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 4 50000) 2 1562) = true := by
  decide +kernel
private def tidewaxSub_1 : Tree 6 := (.fork 1 2700 (.leaf 15) (.fork 4 25000 (.leaf 16) (.fork 3 12500 (.leaf 8) (.fork 2 2343 (.fork 3 18750 (.leaf 17) (.leaf 13)) (.leaf 18)))))
private def tidewaxRun_1 : tidewaxSub_1.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 4 50000) 2 1562) = true := by
  decide +kernel
private def tidewaxSub_2 : Tree 6 := (.fork 4 75000 (.fork 4 62500 (.fork 3 12500 (.fork 2 781 (.fork 1 2700 (.leaf 19) (.fork 2 390 (.fork 2 195 (.leaf 19) (.leaf 20)) (.fork 3 6250 (.leaf 21) (.leaf 22)))) (.fork 1 2700 (.leaf 23) (.fork 0 147500 (.fork 1 4050 (.leaf 24) (.fork 0 141250 (.fork 3 6250 (.leaf 23) (.fork 2 1171 (.leaf 25) (.leaf 26))) (.leaf 26))) (.leaf 26)))) (.leaf 27)) (.leaf 28)) (.leaf 29))
private def tidewaxRun_2 : tidewaxSub_2.run (tidewaxRule.check tidewaxMove) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 4 50000) 2 1562) = true := by
  decide +kernel
private def tidewaxSub_3 : Tree 6 := (.fork 1 2700 (.leaf 30) (.fork 4 75000 (.fork 3 12500 (.leaf 30) (.fork 2 2343 (.fork 3 18750 (.leaf 31) (.leaf 26)) (.leaf 32))) (.leaf 33)))
private def tidewaxRun_3 : tidewaxSub_3.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 4 50000) 2 1562) = true := by
  decide +kernel
private def tidewaxSub_4 : Tree 6 := (.fork 4 50000 (.fork 2 1562 (.leaf 14) (.leaf 13)) (.fork 2 1562 (.leaf 27) (.leaf 26)))
private def tidewaxRun_4 : tidewaxSub_4.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) = true := by
  decide +kernel
private def tidewaxSub_5 : Tree 6 := (.fork 4 50000 (.fork 3 25000 (.leaf 34) (.fork 2 4687 (.fork 3 37500 (.leaf 35) (.leaf 36)) (.fork 3 37500 (.leaf 37) (.leaf 38)))) (.fork 3 25000 (.leaf 30) (.fork 2 4687 (.fork 3 37500 (.leaf 39) (.leaf 40)) (.fork 3 37500 (.leaf 41) (.leaf 42)))))
private def tidewaxRun_5 : tidewaxSub_5.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) = true := by
  decide +kernel
private def tidewaxSub_6 : Tree 6 := (.fork 3 75000 (.fork 2 3125 (.leaf 43) (.fork 4 50000 (.fork 2 4687 (.leaf 44) (.fork 2 5468 (.leaf 45) (.leaf 38))) (.fork 2 4687 (.leaf 28) (.fork 2 5468 (.leaf 46) (.leaf 42))))) (.leaf 1))
private def tidewaxRun_6 : tidewaxSub_6.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) = true := by
  decide +kernel
private def tidewaxSub_7 : Tree 6 := (.leaf 47)
private def tidewaxRun_7 : tidewaxSub_7.run (tidewaxRule.check tidewaxMove) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) = true := by
  decide +kernel
private def tidewaxSub_8 : Tree 6 := (.fork 2 9375 (.fork 1 2700 (.leaf 41) (.fork 4 25000 (.leaf 48) (.fork 1 4050 (.leaf 41) (.fork 4 37500 (.leaf 49) (.fork 2 7812 (.fork 3 62500 (.fork 0 147500 (.leaf 50) (.fork 0 153750 (.leaf 50) (.fork 3 56250 (.leaf 51) (.fork 2 7031 (.fork 3 59375 (.leaf 50) (.leaf 52)) (.leaf 47))))) (.fork 2 7031 (.leaf 52) (.fork 3 68750 (.leaf 53) (.leaf 1)))) (.leaf 54)))))) (.leaf 55))
private def tidewaxRun_8 : tidewaxSub_8.run (tidewaxRule.check tidewaxMove) (Tree.lower (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 3 75000) 4 50000) = true := by
  decide +kernel
private def tidewaxSub_9 : Tree 6 := (.fork 2 9375 (.fork 1 2700 (.leaf 56) (.fork 4 75000 (.fork 1 4050 (.leaf 57) (.fork 4 62500 (.fork 2 7812 (.fork 3 62500 (.fork 0 147500 (.leaf 58) (.fork 0 153750 (.leaf 58) (.fork 3 56250 (.leaf 47) (.fork 2 7031 (.fork 3 59375 (.leaf 58) (.leaf 59)) (.leaf 60))))) (.fork 2 7031 (.leaf 59) (.fork 3 68750 (.leaf 61) (.leaf 1)))) (.leaf 62)) (.leaf 63))) (.leaf 64))) (.leaf 65))
private def tidewaxRun_9 : tidewaxSub_9.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 3 75000) 4 50000) = true := by
  decide +kernel
private def tidewaxSub_10 : Tree 6 := (.leaf 1)
private def tidewaxRun_10 : tidewaxSub_10.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 3 75000) = true := by
  decide +kernel
private def tidewaxSub_11 : Tree 6 := (.leaf 56)
private def tidewaxRun_11 : tidewaxSub_11.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.lower (Tree.lower (tidewaxBox) 2 50000) 2 25000) 2 12500) = true := by
  decide +kernel
private def tidewaxSub_12 : Tree 6 := (.leaf 66)
private def tidewaxRun_12 : tidewaxSub_12.run (tidewaxRule.check tidewaxMove) (Tree.upper (Tree.lower (tidewaxBox) 2 50000) 2 25000) = true := by
  decide +kernel
private def tidewaxSub_13 : Tree 6 := (.fork 2 75000 (.fork 4 50000 (.leaf 67) (.leaf 68)) (.leaf 68))
private def tidewaxRun_13 : tidewaxSub_13.run (tidewaxRule.check tidewaxMove) (Tree.upper (tidewaxBox) 2 50000) = true := by
  decide +kernel
def tidewaxTree : Tree 6 := (.fork 2 50000 (.fork 2 25000 (.fork 2 12500 (.fork 2 6250 (.fork 3 50000 (.fork 2 3125 (.fork 3 25000 (.fork 4 50000 (.fork 2 1562 tidewaxSub_0 tidewaxSub_1) (.fork 2 1562 tidewaxSub_2 tidewaxSub_3)) tidewaxSub_4) tidewaxSub_5) tidewaxSub_6) (.fork 3 50000 tidewaxSub_7 (.fork 3 75000 (.fork 4 50000 tidewaxSub_8 tidewaxSub_9) tidewaxSub_10))) tidewaxSub_11) tidewaxSub_12) tidewaxSub_13)
def tidewaxRun : tidewaxTree.run (tidewaxRule.check tidewaxMove) tidewaxBox = true :=
  (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork tidewaxRun_0 tidewaxRun_1) (Tree.run_fork tidewaxRun_2 tidewaxRun_3)) tidewaxRun_4) tidewaxRun_5) tidewaxRun_6) (Tree.run_fork tidewaxRun_7 (Tree.run_fork (Tree.run_fork tidewaxRun_8 tidewaxRun_9) tidewaxRun_10))) tidewaxRun_11) tidewaxRun_12) tidewaxRun_13)
def tiderindRule : Rule := ⟨85500,0,3800,100001,107000,100000,74000,0⟩
def tiderindBox : Block 6 := ![⟨160000,212000⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tiderindMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨500,500,70000,0,0,0⟩,
    ⟨1000,1000,70000,0,0,0⟩,
    ⟨15000,15000,70000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨500,500,70000,100000,0,0⟩,
    ⟨1000,1000,70000,100000,0,0⟩,
    ⟨100000,100000,70000,0,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,60000,100000,0,0⟩,
    ⟨37500,37500,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨37500,37500,63500,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨15000,15000,65000,100000,0,0⟩,
    ⟨0,100000,65000,0,0,0⟩,
    ⟨75000,75000,63500,0,0,0⟩,
    ⟨25000,25000,60000,0,0,0⟩,
    ⟨25000,25000,60000,100000,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
private def tiderindSub_0 : Tree 6 := (.leaf 3)
private def tiderindRun_0 : tiderindSub_0.run (tiderindRule.check tiderindMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) = true := by
  decide +kernel
private def tiderindSub_1 : Tree 6 := (.leaf 4)
private def tiderindRun_1 : tiderindSub_1.run (tiderindRule.check tiderindMove) (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) 0 186000) 1 2700) = true := by
  decide +kernel
private def tiderindSub_2 : Tree 6 := (.leaf 4)
private def tiderindRun_2 : tiderindSub_2.run (tiderindRule.check tiderindMove) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) 0 186000) 1 2700) 4 37500) = true := by
  decide +kernel
private def tiderindSub_3 : Tree 6 := (.leaf 5)
private def tiderindRun_3 : tiderindSub_3.run (tiderindRule.check tiderindMove) (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) 0 186000) 1 2700) 4 37500) 2 390) 0 173000) 1 4050) = true := by
  decide +kernel
private def tiderindSub_4 : Tree 6 := (.fork 2 195 (.fork 0 166500 (.fork 1 4725 (.leaf 5) (.fork 4 43750 (.leaf 4) (.fork 3 3125 (.fork 2 97 (.fork 0 163250 (.fork 1 5062 (.leaf 5) (.fork 0 161625 (.fork 4 46875 (.leaf 4) (.fork 3 1562 (.fork 1 5231 (.leaf 5) (.fork 0 160812 (.fork 4 48437 (.leaf 4) (.fork 3 781 (.fork 2 48 (.leaf 5) (.leaf 6)) (.leaf 5))) (.leaf 5))) (.leaf 5))) (.leaf 5))) (.leaf 5)) (.leaf 6)) (.leaf 5)))) (.leaf 5)) (.fork 3 3125 (.leaf 7) (.leaf 6)))
private def tiderindRun_4 : tiderindSub_4.run (tiderindRule.check tiderindMove) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) 0 186000) 1 2700) 4 37500) 2 390) 0 173000) 1 4050) 3 6250) = true := by
  decide +kernel
private def tiderindSub_5 : Tree 6 := (.leaf 5)
private def tiderindRun_5 : tiderindSub_5.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) 0 186000) 1 2700) 4 37500) 2 390) 0 173000) 1 4050) 3 6250) = true := by
  decide +kernel
private def tiderindSub_6 : Tree 6 := (.leaf 5)
private def tiderindRun_6 : tiderindSub_6.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) 0 186000) 1 2700) 4 37500) 2 390) 0 173000) = true := by
  decide +kernel
private def tiderindSub_7 : Tree 6 := (.fork 3 6250 (.fork 3 3125 (.leaf 8) (.leaf 9)) (.leaf 7))
private def tiderindRun_7 : tiderindSub_7.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) 0 186000) 1 2700) 4 37500) 2 390) = true := by
  decide +kernel
private def tiderindSub_8 : Tree 6 := (.leaf 5)
private def tiderindRun_8 : tiderindSub_8.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) 0 186000) = true := by
  decide +kernel
private def tiderindSub_9 : Tree 6 := (.fork 3 6250 (.leaf 8) (.leaf 10))
private def tiderindRun_9 : tiderindSub_9.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 25000) 2 781) = true := by
  decide +kernel
private def tiderindSub_10 : Tree 6 := (.leaf 11)
private def tiderindRun_10 : tiderindSub_10.run (tiderindRule.check tiderindMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) 0 186000) 1 2700) = true := by
  decide +kernel
private def tiderindSub_11 : Tree 6 := (.leaf 12)
private def tiderindRun_11 : tiderindSub_11.run (tiderindRule.check tiderindMove) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) 0 186000) 1 2700) 4 62500) 2 390) 0 173000) 1 4050) = true := by
  decide +kernel
private def tiderindSub_12 : Tree 6 := (.fork 2 195 (.fork 0 166500 (.fork 1 4725 (.leaf 12) (.fork 4 56250 (.fork 3 3125 (.fork 2 97 (.fork 0 163250 (.fork 1 5062 (.leaf 12) (.fork 0 161625 (.fork 4 53125 (.fork 3 1562 (.fork 1 5231 (.leaf 12) (.fork 0 160812 (.fork 4 51562 (.fork 3 781 (.fork 2 48 (.leaf 12) (.leaf 13)) (.leaf 12)) (.leaf 12)) (.leaf 12))) (.leaf 12)) (.leaf 12)) (.leaf 12))) (.leaf 12)) (.leaf 13)) (.leaf 12)) (.leaf 12))) (.leaf 12)) (.fork 3 3125 (.leaf 14) (.leaf 13)))
private def tiderindRun_12 : tiderindSub_12.run (tiderindRule.check tiderindMove) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) 0 186000) 1 2700) 4 62500) 2 390) 0 173000) 1 4050) 3 6250) = true := by
  decide +kernel
private def tiderindSub_13 : Tree 6 := (.leaf 12)
private def tiderindRun_13 : tiderindSub_13.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) 0 186000) 1 2700) 4 62500) 2 390) 0 173000) 1 4050) 3 6250) = true := by
  decide +kernel
private def tiderindSub_14 : Tree 6 := (.leaf 12)
private def tiderindRun_14 : tiderindSub_14.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) 0 186000) 1 2700) 4 62500) 2 390) 0 173000) = true := by
  decide +kernel
private def tiderindSub_15 : Tree 6 := (.fork 3 6250 (.fork 3 3125 (.leaf 15) (.leaf 16)) (.leaf 14))
private def tiderindRun_15 : tiderindSub_15.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) 0 186000) 1 2700) 4 62500) 2 390) = true := by
  decide +kernel
private def tiderindSub_16 : Tree 6 := (.leaf 17)
private def tiderindRun_16 : tiderindSub_16.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) 0 186000) 1 2700) 4 62500) = true := by
  decide +kernel
private def tiderindSub_17 : Tree 6 := (.leaf 12)
private def tiderindRun_17 : tiderindSub_17.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) 0 186000) = true := by
  decide +kernel
private def tiderindSub_18 : Tree 6 := (.fork 3 6250 (.leaf 15) (.leaf 18))
private def tiderindRun_18 : tiderindSub_18.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) 2 781) = true := by
  decide +kernel
private def tiderindSub_19 : Tree 6 := (.leaf 19)
private def tiderindRun_19 : tiderindSub_19.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) 4 50000) 4 75000) = true := by
  decide +kernel
private def tiderindSub_20 : Tree 6 := (.fork 4 50000 (.leaf 5) (.leaf 12))
private def tiderindRun_20 : tiderindSub_20.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) 3 12500) = true := by
  decide +kernel
private def tiderindSub_21 : Tree 6 := (.fork 3 12500 (.leaf 20) (.fork 4 50000 (.leaf 21) (.leaf 22)))
private def tiderindRun_21 : tiderindSub_21.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) 2 1562) = true := by
  decide +kernel
private def tiderindSub_22 : Tree 6 := (.fork 4 50000 (.leaf 5) (.leaf 12))
private def tiderindRun_22 : tiderindSub_22.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) 3 25000) = true := by
  decide +kernel
private def tiderindSub_23 : Tree 6 := (.fork 3 25000 (.leaf 23) (.fork 4 50000 (.leaf 24) (.leaf 25)))
private def tiderindRun_23 : tiderindSub_23.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) 2 3125) = true := by
  decide +kernel
private def tiderindSub_24 : Tree 6 := (.leaf 26)
private def tiderindRun_24 : tiderindSub_24.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) 3 50000) = true := by
  decide +kernel
private def tiderindSub_25 : Tree 6 := (.fork 3 50000 (.leaf 27) (.fork 4 50000 (.leaf 28) (.leaf 29)))
private def tiderindRun_25 : tiderindSub_25.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) 2 6250) = true := by
  decide +kernel
private def tiderindSub_26 : Tree 6 := (.leaf 30)
private def tiderindRun_26 : tiderindSub_26.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (Tree.lower (tiderindBox) 2 50000) 2 25000) 2 12500) = true := by
  decide +kernel
private def tiderindSub_27 : Tree 6 := (.leaf 31)
private def tiderindRun_27 : tiderindSub_27.run (tiderindRule.check tiderindMove) (Tree.upper (Tree.lower (tiderindBox) 2 50000) 2 25000) = true := by
  decide +kernel
private def tiderindSub_28 : Tree 6 := (.fork 2 75000 (.leaf 32) (.leaf 33))
private def tiderindRun_28 : tiderindSub_28.run (tiderindRule.check tiderindMove) (Tree.upper (tiderindBox) 2 50000) = true := by
  decide +kernel
def tiderindTree : Tree 6 := (.fork 2 50000 (.fork 2 25000 (.fork 2 12500 (.fork 2 6250 (.fork 3 50000 (.fork 2 3125 (.fork 3 25000 (.fork 2 1562 (.fork 3 12500 (.fork 4 50000 (.fork 4 25000 tiderindSub_0 (.fork 2 781 (.fork 0 186000 (.fork 1 2700 tiderindSub_1 (.fork 4 37500 tiderindSub_2 (.fork 2 390 (.fork 0 173000 (.fork 1 4050 tiderindSub_3 (.fork 3 6250 tiderindSub_4 tiderindSub_5)) tiderindSub_6) tiderindSub_7))) tiderindSub_8) tiderindSub_9)) (.fork 4 75000 (.fork 2 781 (.fork 0 186000 (.fork 1 2700 tiderindSub_10 (.fork 4 62500 (.fork 2 390 (.fork 0 173000 (.fork 1 4050 tiderindSub_11 (.fork 3 6250 tiderindSub_12 tiderindSub_13)) tiderindSub_14) tiderindSub_15) tiderindSub_16)) tiderindSub_17) tiderindSub_18) tiderindSub_19)) tiderindSub_20) tiderindSub_21) tiderindSub_22) tiderindSub_23) tiderindSub_24) tiderindSub_25) tiderindSub_26) tiderindSub_27) tiderindSub_28)
def tiderindRun : tiderindTree.run (tiderindRule.check tiderindMove) tiderindBox = true :=
  (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork tiderindRun_0 (Tree.run_fork (Tree.run_fork (Tree.run_fork tiderindRun_1 (Tree.run_fork tiderindRun_2 (Tree.run_fork (Tree.run_fork (Tree.run_fork tiderindRun_3 (Tree.run_fork tiderindRun_4 tiderindRun_5)) tiderindRun_6) tiderindRun_7))) tiderindRun_8) tiderindRun_9)) (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork tiderindRun_10 (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork tiderindRun_11 (Tree.run_fork tiderindRun_12 tiderindRun_13)) tiderindRun_14) tiderindRun_15) tiderindRun_16)) tiderindRun_17) tiderindRun_18) tiderindRun_19)) tiderindRun_20) tiderindRun_21) tiderindRun_22) tiderindRun_23) tiderindRun_24) tiderindRun_25) tiderindRun_26) tiderindRun_27) tiderindRun_28)
def tidetwigRule : Rule := ⟨89000,0,12000,100001,107000,100000,74000,0⟩
def tidetwigBox : Block 6 := ![⟨212000,256000⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tidetwigMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨37500,37500,60000,0,0,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def tidetwigTree : Tree 6 :=
  (Bits.readTree 7 0x2c28000200493e0e4203860a1030000600030d3003900061a3006c000c353009f00186a300d20030d4301060061a83013a00c3503)
def tidetwigRun : tidetwigTree.run (tidetwigRule.check tidetwigMove) tidetwigBox = true := by
  decide +kernel
def tidebarkRule : Rule := ⟨90000,0,18500,100001,107000,100000,74000,0⟩
def tidebarkBox : Block 6 := ![⟨256000,300000⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tidebarkMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨7500,7500,75000,0,0,0⟩,
    ⟨15000,15000,70000,0,0,0⟩,
    ⟨37500,37500,65000,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def tidebarkTree : Tree 6 :=
  (Bits.readTree 6 0x2824000200493e0e03860a1030000600061a30039000c353006c00186a3009f0030d4300d20061a83010600c3503)
def tidebarkRun : tidebarkTree.run (tidebarkRule.check tidebarkMove) tidebarkBox = true := by
  decide +kernel
def tidefernRule : Rule := ⟨90900,0,25000,100001,107000,100000,74000,0⟩
def tidefernBox : Block 6 := ![⟨300000,400100⟩,⟨0,5400⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨1428,2174⟩]
def tidefernMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,62500,100000,0,0⟩,
    ⟨15000,15000,75000,0,0,0⟩,
    ⟨37500,37500,70000,0,0,0⟩,
    ⟨75000,75000,55000,0,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def tidefernTree : Tree 6 :=
  (Bits.readTree 6 0x24203860a1030000600c35050039000c353006c00186a3009f0030d4300d20061a83010600c3503)
def tidefernRun : tidefernTree.run (tidefernRule.check tidefernMove) tidefernBox = true := by
  decide +kernel
lemma tidetight_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (uz : z ≤ 0.054) (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,5400),(0,100000),(0,100000),(0,100000),(1428,2174)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]
lemma tideuse_short {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,5400),(0,100000),(0,100000),(0,100000),(1428,2174)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (uz : z ≤ 0.054) (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  exact Tree.good (r.verify pick) T (tidetight_cube w ne nu uu uz ld ud a0 a1) run w step
lemma tidewaxGives (a0 : 1.35 ≤ a) (a1 : a ≤ 1.6) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.851 0 0 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=135000) (hi:=160000) (a:=a) (z:=z) (r:=tidewaxRule)
    (pick:=tidewaxMove) (T:=tidewaxTree) tidewaxRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tidewaxRule])
  norm_num [cv,tidewaxRule] at k ⊢
  exact k
lemma tiderindGives (a0 : 1.6 ≤ a) (a1 : a ≤ 2.12) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.855 0 0.038 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=160000) (hi:=212000) (a:=a) (z:=z) (r:=tiderindRule)
    (pick:=tiderindMove) (T:=tiderindTree) tiderindRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tiderindRule])
  norm_num [cv,tiderindRule] at k ⊢
  exact k
lemma tidetwigGives (a0 : 2.12 ≤ a) (a1 : a ≤ 2.56) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.89 0 0.12 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=212000) (hi:=256000) (a:=a) (z:=z) (r:=tidetwigRule)
    (pick:=tidetwigMove) (T:=tidetwigTree) tidetwigRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tidetwigRule])
  norm_num [cv,tidetwigRule] at k ⊢
  exact k
lemma tidebarkGives (a0 : 2.56 ≤ a) (a1 : a ≤ 3) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.9 0 0.185 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=256000) (hi:=300000) (a:=a) (z:=z) (r:=tidebarkRule)
    (pick:=tidebarkMove) (T:=tidebarkTree) tidebarkRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tidebarkRule])
  norm_num [cv,tidebarkRule] at k ⊢
  exact k
lemma tidefernGives (a0 : 3 ≤ a) (a1 : a ≤ 4.001) (uz : z ≤ 0.054)
    (ld : 0.01428 ≤ d) (ud : d ≤ 0.02174) :
    Gives a z d 0.909 0 0.25 1.00001 1.07 1 0.74 0 := by
  have k := tideuse_short (lo:=300000) (hi:=400100) (a:=a) (z:=z) (r:=tidefernRule)
    (pick:=tidefernMove) (T:=tidefernTree) tidefernRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,tidefernRule])
  norm_num [cv,tidefernRule] at k ⊢
  exact k
end Stone
end Bits
end Bounty

namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
structure Web (V : Type) where
  link : V → V → Prop
  diag : ∀ x, link x x
  sym : ∀ {x y}, link x y → link y x
variable {G : Web V}
def Web.hit (G : Web V) (x y : V) : ℝ := if G.link x y then 1 else 0
lemma Web.on (h : G.link x y) : G.hit x y = 1 := if_pos h
lemma Web.off (h : ¬G.link x y) : G.hit x y = 0 := if_neg h
lemma Web.self (G : Web V) (x : V) : G.hit x x = 1 := Web.on (G.diag x)
lemma Web.flip (G : Web V) (x y : V) : G.hit x y = G.hit y x := by
  have a : G.link x y ↔ G.link y x := ⟨G.sym,G.sym⟩
  simp only [hit,a]
lemma Web.nn (G : Web V) (x y : V) : 0 ≤ G.hit x y := by
  unfold hit; split <;> norm_num
lemma Web.ub (G : Web V) (x y : V) : G.hit x y ≤ 1 := by
  unfold hit; split <;> norm_num
def Cap (G : Web V) (X : Finset V) (a : ℕ) :=
  ∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬G.link x y) → I.card ≤ a
def Full (G : Web V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, G.link x y
def rect (G : Web V) (X Y : Finset V) (w v : V → ℝ) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, w i * v j * G.hit i j
def sq (G : Web V) (X : Finset V) (w : V → ℝ) := rect G X X w w
def load (G : Web V) (X : Finset V) (w : V → ℝ) (x : V) :=
  ∑ y ∈ X, w y * G.hit x y
def Nonneg (X : Finset V) (v : V → ℝ) := ∀ x ∈ X, 0 ≤ v x
def Positive (X : Finset V) (w : V → ℝ) := ∀ x ∈ X, 0 < w x
def normCost (X : Finset V) (w v : V → ℝ) := ∑ x ∈ X, (v x)^2 / w x
def Pal (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → sq G X v ≤
    (1-δ) * normCost X w v + δ * (∑ x ∈ X, l x * v x)^2
def energy (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  sq G X w - 2 * ∑ i ∈ X, w i + a
def lengthCost (X : Finset V) (w l : V → ℝ) :=
  ∑ i ∈ X, w i * (l i-1)
structure System (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) : Prop where
  pos : Positive X w
  len : ∀ i ∈ X, 1 ≤ l i
  cap : Cap G X a
  pal : Pal G X w l δ
lemma Nonneg.mono (h : Nonneg X v) (s : Y ⊆ X) : Nonneg Y v := fun i hi => h i (s hi)
lemma Positive.mono (h : Positive X v) (s : Y ⊆ X) : Positive Y v := fun i hi => h i (s hi)
lemma Positive.nn (h : Positive X v) : Nonneg X v := fun i hi => (h i hi).le
lemma Nonneg.sum (h : Nonneg X v) : 0 ≤ ∑ i ∈ X, v i := sum_nonneg h
lemma rect_load (G : Web V) (X Y : Finset V) (w v : V → ℝ) :
    rect G X Y w v = ∑ i ∈ X, w i * load G Y v i := by
  simp only [rect, load, mul_sum, mul_assoc]
lemma rect_sym (G : Web V) (X Y : Finset V) (w v : V → ℝ) :
    rect G X Y w v = rect G Y X v w := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.flip i j,mul_comm (w i)]
lemma rect_add (G : Web V) (X Y : Finset V) (w v t : V → ℝ) :
    rect G X Y (w+v) t = rect G X Y w t + rect G X Y v t := by
  simp only [rect_load,Pi.add_apply,add_mul,sum_add_distrib]
lemma sq_add (G : Web V) (X : Finset V) (w v : V → ℝ) :
    sq G X (w+v) = sq G X w + 2 * rect G X X w v + sq G X v := by
  unfold sq
  rw [rect_add,rect_sym G X X w (w+v),rect_sym G X X v (w+v),rect_add,rect_add,
    rect_sym G X X v w]
  ring
lemma rect_left (G : Web V) (h : Y ⊆ X) (Z : Finset V) (w v : V → ℝ) :
    rect G X Z w v = rect G (X \ Y) Z w v + rect G Y Z w v :=
  (sum_sdiff h).symm
lemma rect_right (G : Web V) (h : Y ⊆ X) (Z : Finset V) (w v : V → ℝ) :
    rect G Z X w v = rect G Z (X \ Y) w v + rect G Z Y w v := by
  rw [rect_sym,rect_left G h,rect_sym G (X\Y),rect_sym G Y]
lemma sq_split (G : Web V) (h : Y ⊆ X) (w : V → ℝ) :
    sq G X w = sq G (X\Y) w + 2 * rect G Y (X\Y) w w + sq G Y w := by
  unfold sq
  rw [rect_left G h,rect_right G h,rect_right G h,rect_sym G (X\Y) Y]
  ring
lemma rect_nn (G : Web V) (hw : Nonneg X w) (hv : Nonneg Y v) :
    0 ≤ rect G X Y w v :=
  sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (mul_nonneg (hw i hi)
    (hv j hj)) (G.nn i j)
lemma rect_upper (G : Web V) (hw : Nonneg X w) (hv : Nonneg Y v) :
    rect G X Y w v ≤ (∑ i ∈ X, w i) * ∑ j ∈ Y, v j := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj =>
    mul_le_of_le_one_right (mul_nonneg (hw i hi) (hv j hj)) (G.ub i j)
lemma sq_upper (G : Web V) (hw : Nonneg X w) :
    sq G X w ≤ (∑ i ∈ X, w i)^2 := by
  rw [sq,pow_two]
  exact rect_upper G hw hw
lemma sq_full (h : Full G X) (w : V → ℝ) :
    sq G X w = (∑ i ∈ X, w i)^2 := by
  rw [pow_two,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j hj => by rw [Web.on (h i hi j hj),mul_one]
lemma sq_erase (G : Web V) (hx : x ∈ X) (e : w x = 0) :
    sq G (X.erase x) w = sq G X w := by
  have h := sq_split G (singleton_subset_iff.mpr hx) w
  rw [sdiff_singleton_eq_erase] at h
  simpa [sq,rect,e] using h.symm
def transferOne (x y : V) (c : ℝ) (i : V) : ℝ :=
  (if y=i then c else 0) - (if x=i then c else 0)
lemma shift_total (hx : x ∈ X) (hy : y ∈ X) (c : ℝ) (w : V → ℝ) :
    ∑ i ∈ X, transferOne x y c i * w i = c * w y - c * w x := by
  simp [transferOne,sub_mul,ite_mul,sum_sub_distrib,hx,hy]
lemma shift_rect (G : Web V) (hx : x ∈ X) (hy : y ∈ X) (c : ℝ) (v : V → ℝ) :
    rect G X X (transferOne x y c) v = c * load G X v y - c * load G X v x := by
  rw [rect_load,shift_total hx hy]
lemma shift_sq (hx : x ∈ X) (hy : y ∈ X) (link : G.link x y) (c : ℝ) :
    sq G X (transferOne x y c) = 0 := by
  unfold sq
  rw [shift_rect G hx hy]
  unfold load
  rw [shift_total hx hy,shift_total hx hy,Web.on link,Web.on (G.sym link),G.self,G.self]
  ring
lemma Cap.mono (h : Cap G X a) (sub : Y ⊆ X) : Cap G Y a :=
  fun I si => h I (si.trans sub)
theorem Cap.lower (h : Cap G X a) (nw : Nonneg X w) :
    (∑ i ∈ X, w i)^2 ≤ (a:ℝ) * sq G X w := by
  induction X using Finset.strongInductionOn generalizing w with
  | _ X ih =>
    by_cases free : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
    · have n := h X (by rfl) free
      have q : sq G X w = ∑ i ∈ X, (w i)^2 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem i hi,G.self,mul_one,pow_two]
        intro j hj ne
        rw [Web.off (free i hi j hj ne.symm),mul_zero]
      have f : (∑ i ∈ X, w i)^2 ≤ (X.card:ℝ)*∑ i ∈ X, (w i)^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ)) w
      rw [q]
      exact f.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n)
        (sum_nonneg fun _ _ => sq_nonneg _))
    push Not at free
    obtain ⟨i,hi,j,hj,ne,l⟩ := free
    suffices ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.link x y → load G X w y ≤ load G X w x →
        (∑ k ∈ X, w k)^2 ≤ (a:ℝ) * sq G X w by
      rcases le_total (load G X w i) (load G X w j) with a|a
      · exact this j hj i hi ne.symm (G.sym l) a
      · exact this i hi j hj ne l a
    intro x hx y hy ne l less
    let u := transferOne x y (w x)
    have e : (w+u) x = 0 := by simp [u,transferOne,ne.symm]
    have hn : Nonneg (X.erase x) (w+u) := by
      intro i h
      obtain ⟨n,a⟩ := mem_erase.mp h
      simp only [Pi.add_apply,u,transferOne,if_neg n.symm,sub_zero]
      exact add_nonneg (nw _ a) (by split; exact nw _ hx; exact le_rfl)
    have p := ih _ (erase_ssubset hx) (h.mono (erase_subset ..)) hn
    have t : ∑ i ∈ X, u i = 0 := by
      simpa [u] using shift_total hx hy (w x) (fun _ => 1)
    rw [sq_erase G hx e,sum_erase_eq_sub hx,e,sub_zero] at p
    simp only [Pi.add_apply] at p
    rw [Finset.sum_add_distrib,
      t,add_zero,sq_add,rect_sym] at p
    unfold u at p
    rw [shift_sq hx hy l,shift_rect G hx hy] at p
    exact p.trans (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left less (nw _ hx)]) (by positivity))
def row (G : Web V) (X : Finset V) (x : V) := X.filter (G.link x)
lemma row_sub (G : Web V) (X : Finset V) (x : V) : row G X x ⊆ X := filter_subset ..
lemma row_mem (G : Web V) (hx : x ∈ X) : x ∈ row G X x := mem_filter.mpr ⟨hx,G.diag x⟩
lemma row_sum (G : Web V) (X : Finset V) (v : V → ℝ) (x : V) :
    ∑ i ∈ row G X x, v i = load G X v x := by
  simp [row,load,Web.hit,sum_filter]
def gather (E : Finset W) (f : W → V) (v : W → ℝ) (i : V) :=
  ∑ e ∈ E, if f e = i then v e else 0
lemma gather_nn {E : Finset W} {u : W → ℝ} (f : W → V) (hn : Nonneg E u) (i : V) :
    0 ≤ gather E f u i :=
  sum_nonneg fun e he => by split; exact hn e he; exact le_rfl
lemma gather_sum {E : Finset W} {f : W → V} (hf : ∀ e ∈ E, f e ∈ Y)
    (u : W → ℝ) (t : V → ℝ) :
    ∑ i ∈ Y, gather E f u i * t i = ∑ e ∈ E, u e * t (f e) := by
  simp only [gather,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e he => by rw [sum_ite_eq,if_pos (hf e he)]
lemma gather_total {E : Finset W} {f : W → V} (hf : ∀ e ∈ E, f e ∈ Y)
    (u : W → ℝ) :
    ∑ i ∈ Y, gather E f u i = ∑ e ∈ E, u e := by
  simpa using gather_sum hf u (fun _ => 1)
structure Arcs (V W : Type) where
  E : Finset W
  fst : W → V
  snd : W → V
  wt : W → ℝ
namespace Arcs
variable {D : Arcs V W}
def both (D : Arcs V W) (v : W → ℝ) := gather D.E D.fst v + gather D.E D.snd v
def pay (D : Arcs V W) := D.both D.wt
def total (D : Arcs V W) := ∑ e ∈ D.E, D.wt e
def defect (D : Arcs V W) (Y : Finset V) (w l : V → ℝ) :=
  ∑ x ∈ Y, (w x - D.pay x)*(l x-1)
def cost (D : Arcs V W) (l : V → ℝ) (e : W) := l (D.fst e) + l (D.snd e)
structure Ready (D : Arcs V W) (G : Web V) (Y : Finset V) : Prop where
  pos : Positive D.E D.wt
  left : ∀ e ∈ D.E, D.fst e ∈ Y
  right : ∀ e ∈ D.E, D.snd e ∈ Y
  gap : ∀ e ∈ D.E, ¬G.link (D.fst e) (D.snd e)
def Test (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ : ℝ) :=
  ∀ v : W → ℝ, Nonneg D.E v →
    (1-δ) * normCost Y w (D.both v) ≤
      (1-δ) * normCost D.E D.wt v + sq G Y (gather D.E D.snd v)
structure Valid (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ : ℝ) : Prop
    extends Ready D G Y where
  le : ∀ x ∈ Y, D.pay x ≤ w x
  test : D.Test G Y w δ
lemma both_nn {u : W → ℝ} (h : Nonneg D.E u) (x : V) : 0 ≤ D.both u x :=
  add_nonneg (gather_nn _ h x) (gather_nn _ h x)
lemma Ready.pay_nn (h : D.Ready G Y) (x : V) : 0 ≤ D.pay x := both_nn h.pos.nn x
lemma Ready.total_nn (h : D.Ready G Y) : 0 ≤ D.total := h.pos.nn.sum
lemma Ready.paid (h : D.Ready G Y) : (∑ x ∈ Y, D.pay x) = 2*D.total := by
  simp only [pay,both,Pi.add_apply,sum_add_distrib,gather_total h.left,gather_total h.right,
    total,two_mul]
lemma Ready.integrate (h : D.Ready G Y) (v : W → ℝ) (l : V → ℝ) :
    ∑ x ∈ Y, D.both v x * l x = ∑ e ∈ D.E, v e * D.cost l e := by
  simp only [both,cost,Pi.add_apply,add_mul,sum_add_distrib,gather_sum h.left,
    gather_sum h.right,mul_add]
def attach (D : Arcs V W) (G : Web V) : Web (V ⊕ W) where
  link
    | .inl x, .inl y => G.link x y
    | .inl x, .inr i => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inl x => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inr j => G.link (D.fst i) (D.fst j) ∨ G.link (D.fst i) (D.snd j) ∨
        G.link (D.snd i) (D.fst j)
  diag x := by cases x with
    | inl a => exact G.diag a
    | inr i => exact Or.inl (G.diag _)
  sym := by
    intro x y h
    cases x <;> cases y
    · exact G.sym h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl (G.sym h)
      · exact .inr (.inr (G.sym h))
      · exact .inr (.inl (G.sym h))
lemma Ready.lower_cap (h : D.Ready G (row G X x)) (hx : x ∈ X)
    (cap : Cap G X (a+1)) :
    Cap (D.attach G) ((X \ row G X x).disjSum D.E) a := by
  intro I sub ind
  let Y := row G X x
  have sy : Y ⊆ X := row_sub ..
  have lf (v : V) (hv : v ∈ I.toLeft) : v ∈ X \ Y :=
    inl_mem_disjSum.mp (sub (mem_toLeft.mp hv))
  have rt (e : W) (he : e ∈ I.toRight) : e ∈ D.E :=
    inr_mem_disjSum.mp (sub (mem_toRight.mp he))
  have avoid (i : W) (hi : i ∈ I.toRight) (v : V) (hv : v ∈ I.toLeft) :
      ¬ G.link (D.fst i) v ∧ ¬ G.link (D.snd i) v :=
    not_or.mp (ind _ (mem_toRight.mp hi) _ (mem_toLeft.mp hv) (by simp))
  have both (i : W) (hi : i ∈ I.toRight) (j : W) (hj : j ∈ I.toRight)
      (ne : i ≠ j) : ¬G.link (D.fst i) (D.fst j) ∧ ¬G.link (D.snd i) (D.fst j) := by
    have t := ind _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (by simp [ne])
    exact ⟨fun e => t (.inl e),fun e => t (.inr (.inr e))⟩
  have inj : Set.InjOn D.fst (I.toRight : Set W) := by
    intro i hi j hj eq
    by_contra ne
    exact (both i hi j hj ne).1 (by rw [eq]; exact G.diag _)
  let F := I.toRight.image D.fst
  have ss : F ⊆ Y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h.left e (rt e he)
  let J := I.toLeft ∪ F
  have dis : Disjoint I.toLeft F := disjoint_left.mpr fun v hv hm =>
    (mem_sdiff.mp (lf v hv)).2 (ss hm)
  have size : J.card = I.card := by
    rw [show J = _ from rfl,card_union_of_disjoint dis,show F = _ from rfl,
      card_image_of_injOn inj,card_toLeft_add_card_toRight]
  have sj : J ⊆ X := union_subset (fun v hv => (mem_sdiff.mp (lf v hv)).1) (ss.trans sy)
  have extra : ∃ y ∈ Y, ∀ v ∈ J, ¬G.link y v := by
    by_cases ne : I.toRight.Nonempty
    · obtain ⟨e,he⟩ := ne
      refine ⟨D.snd e,h.right _ (rt e he),?_⟩
      intro v hv
      rcases mem_union.mp hv with m|m
      · exact (avoid _ he _ m).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      by_cases eq : e=i
      · subst i; exact mt G.sym (h.gap _ (rt e he))
      · exact (both e he i hi eq).2
    · refine ⟨x,row_mem G hx,fun v hv => ?_⟩
      rcases mem_union.mp hv with m|m
      · have e := mem_sdiff.mp (lf v m)
        exact fun t => e.2 (mem_filter.mpr ⟨e.1,t⟩)
      obtain ⟨i,hi,_⟩ := mem_image.mp m
      exact (ne ⟨i,hi⟩).elim
  obtain ⟨y,hy,plus⟩ := extra
  have absent : y ∉ J := fun m => plus y m (G.diag _)
  have bill := cap (insert y J) (insert_subset_iff.mpr ⟨sy hy,sj⟩)
  rw [card_insert_of_notMem absent,size] at bill
  apply Nat.le_of_succ_le_succ
  apply bill
  intro p hp q hq ne
  rcases mem_insert.mp hp with rfl|p'
  · exact plus _ ((mem_insert.mp hq).resolve_left ne.symm)
  rcases mem_insert.mp hq with rfl|q'
  · exact mt G.sym (plus _ p')
  rcases mem_union.mp p' with pp|pp <;> rcases mem_union.mp q' with qq|qq
  · exact ind _ (mem_toLeft.mp pp) _ (mem_toLeft.mp qq) (by simp [ne])
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    exact mt G.sym (avoid _ hj _ pp).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (avoid _ hi _ qq).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (both i hi j hj (fun e => ne (congrArg D.fst e))).1
def cross (D : Arcs V W) (G : Web V) (Z : Finset V) (u : W → ℝ) (v : V → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ Z, u i * v j * (D.attach G).hit (.inr i) (.inl j)
def internal (D : Arcs V W) (G : Web V) (u : W → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ D.E, u i * u j * (D.attach G).hit (.inr i) (.inr j)
lemma attach_sq (D : Arcs V W) (G : Web V) (Z : Finset V) (f : V ⊕ W → ℝ) :
    sq (D.attach G) (Z.disjSum D.E) f =
      sq G Z (f ∘ Sum.inl) + 2 * D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) +
        D.internal G (f ∘ Sum.inr) := by
  simp only [sq,rect,sum_disjSum,sum_add_distrib,Function.comp_apply]
  have h : ∑ i ∈ Z, ∑ j ∈ D.E,
      f (.inl i) * f (.inr j) * (D.attach G).hit (.inl i) (.inr j) =
      D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_comm (f _),(D.attach G).flip]
    rfl
  rw [h]
  unfold internal cross
  have b (x y : V) : (D.attach G).hit (.inl x) (.inl y) = G.hit x y := rfl
  simp only [b,Function.comp_apply]
  ring
lemma Ready.cross_le (h : D.Ready G Y) {u : W → ℝ} (nu : Nonneg D.E u)
    (nv : Nonneg Z v) :
    D.cross G Z u v ≤ rect G Y Z (D.both u) v := by
  rw [rect_load,h.integrate]
  unfold cross cost load
  refine sum_le_sum fun e he => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have t : (D.attach G).hit (.inr e) (.inl i) ≤ G.hit (D.fst e) i + G.hit (D.snd e) i := by
    by_cases b : (D.attach G).link (.inr e) (.inl i)
    · rw [Web.on b]
      rcases b with b|b
      · rw [Web.on b]; exact le_add_of_nonneg_right (G.nn ..)
      · rw [Web.on b]; exact le_add_of_nonneg_left (G.nn ..)
    rw [Web.off b]
    exact add_nonneg (G.nn ..) (G.nn ..)
  rw [← mul_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left t (mul_nonneg (nu e he) (nv i hi))
lemma Ready.inside_le (h : D.Ready G Y) {u : W → ℝ} (nu : Nonneg D.E u) :
    D.internal G u + sq G Y (gather D.E D.snd u) ≤ sq G Y (D.both u) := by
  unfold both
  rw [sq_add, ← sub_le_iff_le_add,add_sub_cancel_right]
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f u) (gather D.E g u) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, u e * u j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  have m : ∀ a b c : ℝ, b = c → a + 2*b = a + (b+c) := fun _ _ _ e => by rw [← e,two_mul]
  rw [m _ _ _ (rect_sym G Y Y (gather D.E D.fst u) (gather D.E D.snd u)),
      sq,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nu _ hi) (nu _ hj))
  have a := G.nn (D.fst i) (D.fst j)
  have b := G.nn (D.fst i) (D.snd j)
  have c := G.nn (D.snd i) (D.fst j)
  by_cases d : (D.attach G).link (.inr i) (.inr j)
  · rw [Web.on d]
    rcases d with d|d|d <;> rw [Web.on d] <;> linarith
  rw [Web.off d]
  positivity
def newW (D : Arcs V W) (w : V → ℝ) : V ⊕ W → ℝ := Sum.elim w D.wt
def newL (D : Arcs V W) (l : V → ℝ) : V ⊕ W → ℝ := Sum.elim l (D.cost l)
lemma rect_eq_of_agree (G : Web V) {w' v' : V → ℝ} (a : ∀ i ∈ X, w i = w' i)
    (b : ∀ i ∈ Y, v i = v' i) : rect G X Y w v = rect G X Y w' v' :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [a i hi,b j hj]
lemma Valid.palette (h : D.Valid G Y w δ) (pal : Pal G X w l δ) (s : Y ⊆ X) :
    Pal (D.attach G) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro f nf
  let v := f ∘ Sum.inl
  let u := f ∘ Sum.inr
  let g := fun i => if i ∈ Y then D.both u i else v i
  have nv : Nonneg (X\Y) v := fun i hi => nf _ (inl_mem_disjSum.mpr hi)
  have nu : Nonneg D.E u := fun i hi => nf _ (inr_mem_disjSum.mpr hi)
  have g₁ (i : V) (hi : i ∈ X\Y) : g i = v i := if_neg (mem_sdiff.mp hi).2
  have g₂ (i : V) (hi : i ∈ Y) : g i = D.both u i := if_pos hi
  have b := pal g (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ i a]; exact both_nn nu _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact nv _ eq)
  rw [sq_split G s,sq,sq,rect_eq_of_agree G g₁ g₁,
    rect_eq_of_agree G g₂ g₂,rect_eq_of_agree G g₂ g₁] at b
  have ll : ∑ x ∈ X, l x * g x = ∑ i ∈ (X\Y).disjSum D.E, D.newL l i * f i := by
    rw [← sum_sdiff s,sum_disjSum]
    congr 1
    · apply sum_congr rfl; intro i hi; rw [g₁ i hi]; rfl
    · calc
        _ = ∑ i ∈ Y, D.both u i * l i :=
          sum_congr rfl fun i hi => by rw [g₂ i hi,mul_comm]
        _ = _ := by rw [h.integrate]; exact sum_congr rfl fun _ _ => mul_comm ..
  have n : normCost X w g + normCost D.E D.wt u =
      normCost ((X\Y).disjSum D.E) (D.newW w) f + normCost Y w (D.both u) := by
    unfold normCost
    rw [← sum_sdiff s,sum_disjSum,add_right_comm]
    congr 1
    · congr 1
      apply sum_congr rfl
      intro i hi
      rw [g₁ i hi]
      rfl
    · apply sum_congr rfl; intro i hi; rw [g₂ i hi]
  rw [ll] at b
  rw [attach_sq]
  have t := h.test u nu
  have c := h.cross_le nu nv
  have p := h.inside_le nu
  unfold sq at *
  dsimp only [v,u] at *
  linarith only [b,t,c,p,congrArg ((1-δ) * ·) n]
lemma Valid.step (h : D.Valid G (row G X x) w δ) (s : System G X w l δ (a+1)) (hx : x ∈ X) :
    System (D.attach G) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) δ a := by
  refine ⟨?_,?_,h.lower_cap hx s.cap,h.palette s.pal (row_sub ..)⟩
  · rintro (i|i) hi
    · exact s.pos _ (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
    · exact h.pos _ (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · exact s.len _ (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
    · have he := inr_mem_disjSum.mp hi
      have e := s.len _ (row_sub G X x (h.left _ he))
      have t := s.len _ (row_sub G X x (h.right _ he))
      change 1 ≤ l (D.fst i) + l (D.snd i)
      linarith
lemma new_total (D : Arcs V W) (s : Y ⊆ X) (w : V → ℝ) :
    ∑ i ∈ (X\Y).disjSum D.E, D.newW w i =
      (∑ i ∈ X, w i) - (∑ i ∈ Y, w i) + D.total := by
  rw [sum_disjSum,← sum_sdiff s,add_sub_cancel_right]
  rfl
lemma Ready.new_length (h : D.Ready G Y) (s : Y ⊆ X) (w l : V → ℝ) :
    lengthCost ((X\Y).disjSum D.E) (D.newW w) (D.newL l) =
      lengthCost X w l + D.total - D.defect Y w l := by
  have p := h.integrate D.wt l
  have t := h.paid
  unfold lengthCost defect
  rw [sum_disjSum,← sum_sdiff s]
  change _ + (∑ i ∈ D.E, D.wt i * (D.cost l i-1)) = _
  simp only [newW, newL, Sum.elim_inl, sub_mul,mul_sub,mul_one,sum_sub_distrib]
  unfold pay total at *
  linarith
lemma Valid.defect_nn (h : D.Valid G Y w δ) (len : ∀ x ∈ Y, 1 ≤ l x) :
    0 ≤ D.defect Y w l := sum_nonneg fun x hx =>
  mul_nonneg (sub_nonneg.mpr (h.le x hx)) (sub_nonneg.mpr (len x hx))
lemma Valid.residual (h : D.Valid G Y w δ) :
    Nonneg Y (w-D.pay) := fun i hi => sub_nonneg.mpr (h.le i hi)
def scale (D : Arcs V W) (s : ℝ) : Arcs V W :=
  { D with wt := fun i => s * D.wt i }
lemma scale_total (D : Arcs V W) (s : ℝ) : (D.scale s).total = s * D.total := by
  simp only [total,scale,mul_sum]
lemma scale_pay (D : Arcs V W) (s : ℝ) (i : V) : (D.scale s).pay i = s * D.pay i := by
  simp only [scale,pay,both,gather,Pi.add_apply,mul_add,mul_sum,mul_ite,mul_zero]
lemma Valid.scale_of (h : D.Valid G Y w δ) (d : δ ≤ 1) {s : ℝ} (p : 0 < s) (u : s ≤ 1) :
    (D.scale s).Valid G Y w δ := by
  refine ⟨⟨fun i hi => mul_pos p (h.pos _ hi),h.left,h.right,h.gap⟩,?_,?_⟩
  · intro i hi
    rw [scale_pay]
    exact (mul_le_of_le_one_left (h.pay_nn _) u).trans (h.le _ hi)
  intro v nv
  refine (h.test v nv).trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr d)
  unfold normCost
  apply sum_le_sum
  intro i hi
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos p (h.pos _ hi))
    (mul_le_of_le_one_left (h.pos _ hi).le u)
def empty (V : Type) : Arcs V V := ⟨∅,id,id,fun _ => 0⟩
lemma empty_total : (empty V).total = 0 := by simp [empty,total]
lemma empty_pay (x : V) : (empty V).pay x = 0 := by simp [pay,empty,both,gather]
lemma empty_valid (G : Web V) (nw : Nonneg Y w) (δ : ℝ) :
    (empty V).Valid G Y w δ := by
  refine ⟨⟨by simp [Positive,empty],by simp [empty],by simp [empty],by simp [empty]⟩,
    fun x hx => by simpa [empty_pay] using nw x hx,?_⟩
  intro v hn
  simp [empty,normCost,both,gather,sq,rect]
end Arcs
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
namespace Arcs
lemma Ready.no_load (h : D.Ready G Y) (e : D.pay x = 0) (v : W → ℝ) : D.both v x = 0 := by
  have t {f : W → V} (ha : gather D.E f D.wt x = 0) : gather D.E f v x = 0 := by
    apply sum_eq_zero
    intro i hi
    have p := single_le_sum (f:=fun j => if f j = x then D.wt j else 0)
      (fun j hj => by split; exact (h.pos _ hj).le; exact le_rfl) hi
    change _ ≤ gather D.E f D.wt x at p
    rw [ha] at p
    split
    · rename_i a
      rw [if_pos a] at p
      exact ((h.pos _ hi).not_ge p).elim
    · rfl
  have a := gather_nn D.fst h.pos.nn x
  have b := gather_nn D.snd h.pos.nn x
  change gather D.E D.fst D.wt x + gather D.E D.snd D.wt x = 0 at e
  unfold both
  rw [Pi.add_apply,t (f:=D.fst) (by linarith),t (f:=D.snd) (by linarith),add_zero]
lemma Ready.out (h : D.Ready G P) (hx : x ∉ P) : D.pay x = 0 := by
  have l (e : W) (he : e ∈ D.E) : D.fst e ≠ x := fun a => hx (a ▸ h.left _ he)
  have r (e : W) (he : e ∈ D.E) : D.snd e ≠ x := fun a => hx (a ▸ h.right _ he)
  unfold pay both
  simp only [Pi.add_apply,gather]
  rw [sum_eq_zero (fun e he => if_neg (l _ he)),
    sum_eq_zero (fun e he => if_neg (r _ he)),add_zero]
end Arcs
def missed (G : Web V) (C : Finset V) (x : V) :=
  C.filter (fun i => ¬G.link x i)
def holes (G : Web V) (C : Finset V) (w : V → ℝ) (x : V) :=
  ∑ i ∈ missed G C x, w i
def denom (c d f : ℝ) := f + d*(1-f/c)
variable {c : ℝ}
lemma len_nonneg (nw : Nonneg X w) (le : ∀ i ∈ X, 1 ≤ l i) : 0 ≤ lengthCost X w l :=
  sum_nonneg fun _ hi => mul_nonneg (nw _ hi) (sub_nonneg.mpr (le _ hi))
lemma len_mono (nw : Nonneg X w) (le : ∀ i ∈ X, 1 ≤ l i) (sub : Y ⊆ X) :
    lengthCost Y w l ≤ lengthCost X w l :=
  sum_le_sum_of_subset_of_nonneg sub fun _ hi _ => mul_nonneg (nw _ hi) (sub_nonneg.mpr (le _ hi))
lemma Pal.subset (h : Pal G X w l δ) (sub : Y ⊆ X) : Pal G Y w l δ := by
  intro v nv
  let u := fun i => if i ∈ Y then v i else 0
  have p := h u fun i _hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl
  have a : sq G X u = sq G Y v := by
    have k (i : V) : ∑ j ∈ Y, u i * v j * G.hit i j = ∑ j ∈ X, u i * u j * G.hit i j := by
      rw [← sum_sdiff sub (f:=fun j => u i * u j * G.hit i j)]
      rw [sum_eq_zero (s:=X\Y) (fun j hj => by simp [u,(mem_sdiff.mp hj).2]),zero_add]
      exact sum_congr rfl fun j hj => by simp [u,hj]
    rw [sq,rect,sq,rect]
    simp_rw [← k]
    rw [← sum_sdiff sub (f:=fun i => ∑ j ∈ Y, u i * v j * G.hit i j)]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have b : normCost X w u = normCost Y w v := by
    rw [normCost,← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have e : (∑ i ∈ X, l i * u i) = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  rwa [a,b,e] at p
lemma holes_add (G : Web V) (C : Finset V) (w : V → ℝ) (x : V) :
    holes G C w x + load G C w x = ∑ i ∈ C, w i := by
  rw [holes,missed,sum_filter,load,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by by_cases h : G.link x i <;> simp [Web.hit,h]
def extra (X : Finset V) (w l φ : V → ℝ) :=
  ∑ i ∈ X, w i * (l i-1)*φ i
namespace System
variable {q z m : ℝ}
lemma energy_nn (h : System G X w l δ a) (pa : 0 < a) :
    0 ≤ energy G X w a := by
  have p : (0:ℝ) < a := by exact_mod_cast pa
  unfold energy
  apply nonneg_of_mul_nonneg_right _ p
  linarith only [h.cap.lower h.pos.nn,sq_nonneg ((∑ i ∈ X, w i)-(a:ℝ))]
lemma energy_mass (h : System G X w l δ a) (pa : 0 < a) :
    2*(∑ i ∈ X, w i) ≤ sq G X w + a := by
  have n := h.energy_nn pa
  unfold energy at n
  linarith
lemma min_row (_h : System G X w l δ a) (tot : 0 < ∑ i ∈ X, w i) :
    ∃ (x : V) (z : ℝ), x ∈ X ∧ (∑ i ∈ row G X x, w i) = 1+z ∧
      (∀ i ∈ X, 1+z ≤ load G X w i) := by
  have ne : X.Nonempty := by
    by_contra! e
    simp [e] at tot
  obtain ⟨x,hx,u⟩ := exists_min_image X (load G X w) ne
  refine ⟨x,load G X w x-1,hx,?_,?_⟩
  · rw [row_sum]; ring
  · simpa using u
lemma test (h : System G X w l δ a) :
    sq G X w ≤ (1-δ)*(∑ i ∈ X, w i) + δ*((∑ i ∈ X, w i)+lengthCost X w l)^2 := by
  have k := h.pal w h.pos.nn
  have e : normCost X w w = ∑ i ∈ X, w i :=
    sum_congr rfl fun i hi => by have := h.pos _ hi; field_simp
  have u : (∑ i ∈ X, l i * w i) = (∑ i ∈ X, w i)+lengthCost X w l := by
    rw [lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by ring
  rwa [e,u] at k
lemma scale (h : System G X w l δ a) (ud : δ ≤ 1)
    (pq : 0 < q) (uq : q ≤ 1) :
    System G X (fun i => q*w i) l δ a := by
  refine ⟨fun i hi => mul_pos pq (h.pos _ hi),h.len,h.cap,?_⟩
  intro v nv
  apply (h.pal _ nv).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ud)
  exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos pq (h.pos _ hi))
    (mul_le_of_le_one_left (h.pos.nn _ hi) uq)
lemma clique (h : System G X w l δ 1) : Full G X := by
  intro i hi j hj
  by_contra e
  have ne : i ≠ j := by rintro rfl; exact e (G.diag _)
  have sub : ({i,j} : Finset V) ⊆ X := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have m := h.cap _ sub
  simp only [card_pair ne] at m
  apply (by decide : ¬(2 ≤ 1))
  apply m
  simp only [mem_insert,mem_singleton]
  rintro x (rfl|rfl) y (rfl|rfl) a
  · exact (a rfl).elim
  · exact e
  · exact mt G.sym e
  · exact (a rfl).elim
end System
end
end Packet617
end Bounty

namespace Bounty
namespace Topology617
open scoped Classical
section
structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)
namespace SpernerCube
abbrev G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)
end SpernerCube
variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}
def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1
def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}
def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J
def is_boundary_face I := ∃! J, @is_face SC n1 I J
def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I
def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0
def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p
def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q
def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q
lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}
section simplex_properties
lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}
lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}
lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}
lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}
end simplex_properties
lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}
section simplex_child
def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }
def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)
lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}
lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}
lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}
lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}
lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}
lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}
lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}
lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}
lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}
lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}
end simplex_child
section cases_ABCD
lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}
lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}
lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}
lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}
lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}
lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}
def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}
lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}
lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}
def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩
lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}
lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}
lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}
lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}
lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}
lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}
lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}
lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}
lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}
lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}
lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}
lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}
lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}
lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}
lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}
lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}
lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}
lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}
lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}
end cases_ABCD
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end
section
section completeness
lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}
lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}
lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}
lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}
lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}
lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}
end completeness
section handshake
variable {A B : Type*}
variable [Fintype A] [Fintype B]
lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}
lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}
lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}
end handshake
lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  -- the predicates are given explicitly so that the decidability instances of
  -- `handshake_1` can be resolved before unification determines them
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}
section induction_step
variable (SC : SpernerCube)
variable {n1 : ℕ}
def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)
lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}
lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}
lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC (hn1 := hn1) v1]
  rw [← child_map_applied SC (hn1 := hn1) v2]
  rw [h1]
}
lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}
abbrev child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }
end induction_step
lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}
theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              show j.1 < k
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}
theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end
section
variable {n : ℕ}
def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }
noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n
lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}
lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}
lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}
noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩
noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }
lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}
lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}
theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end
section
lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}
theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}
lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩
lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end
section
theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
end
section
open Filter
def closedGraph {X Y} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Set Y) : Prop :=
    IsClosed { z : X × Y | z.2 ∈ f z.1}
def convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
  (x : V) (a : Fin k → ℝ) (y: Fin k → V) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ x = ∑ i, a i • y i
lemma mem_of_convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
  (x : V) {a : Fin k → ℝ} {y: Fin k → V} (h0 : convex_comb x a y)
  s (h1 : Convex ℝ s) (h2 : ∀ i, y i ∈ s): x ∈ s := by {
  unfold convex_comb at h0
  rw [h0.2.2]
  apply Convex.sum_mem h1 (fun i _ ↦ h0.1 i) h0.2.1 fun i a ↦ h2 i
}
lemma sub_ICC_of_convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
    (x : V) {a : Fin k → ℝ} {y: Fin k → V} (h0 : convex_comb x a y)
    : a ∈ Set.Icc 0 1 := by {
  simp only [Set.mem_Icc]
  apply And.intro h0.1
  have h2 := h0.1
  have h1 := h0.2.1
  intro i
  simp only [Pi.one_apply]
  rw [←h1]
  apply Finset.single_le_sum (fun i a ↦ h2 i)
  simp only [Finset.mem_univ]
}
lemma caratheodory_1 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) k (h1 : k = Module.finrank ℝ V) {x} (h2 : x ∈ convexHull ℝ s)
    : ∃ (z : Fin (k+1)→ V), ∃ a, Set.range z ⊆ s ∧ convex_comb x a z := by {
  obtain ⟨I ,hI,z1,α, h3⟩  := eq_pos_convex_span_of_mem_convexHull h2
  have h4 : hI.card ≤ k + 1 := by {
    apply le_trans $ AffineIndependent.card_le_finrank_succ h3.2.1
    rw [h1,add_le_add_iff_right]
    exact Submodule.finrank_le (vectorSpan ℝ (Set.range z1))
  }
  let g1 := hI.equivFin
  let g2 : Fin (hI.card) → Fin (k+1) := fun i ↦ Fin.ofNat _ i.1
  let g3 := g2 ∘ g1
  have hg3 : Function.Injective g3 := by {
    unfold g3
    refine (Equiv.injective_comp g1 g2).mpr ?_
    intro i1 i2 h5
    unfold g2 at h5
    simp only [Fin.ofNat_eq_cast] at h5
    rw [←Fin.val_eq_val] at h5 ⊢
    rwa [Fin.val_cast_of_lt, Fin.val_cast_of_lt] at h5 <;> omega
  }
  have hsne : s.Nonempty := convexHull_nonempty_iff.mp (Set.nonempty_of_mem h2)
  obtain ⟨sdef, hsdef⟩ := hsne
  let β := Function.extend g3 α (fun _ ↦ 0)
  let z2 := Function.extend g3 z1 (fun _ ↦ sdef)
  have h5 : Set.range z2 ⊆ s := by {
    intro y hy
    obtain ⟨i1, hi1⟩ := hy
    rw [← hi1]
    unfold z2
    by_cases h5 : ∃ i2, g3 i2 = i1
    {
      apply h3.1
      obtain ⟨i2, hi2⟩ := h5
      use i2
      rw [←hi2,Function.Injective.extend_apply hg3]
    }
    rwa [Function.extend_apply' _ _ _ h5]
  }
  use z2, β
  have h6 : ∑ i, β i = 1 := by {
    rw [←h3.2.2.2.1]
    symm
    apply Fintype.sum_of_injective g3 hg3
    exact fun i a ↦ Function.extend_apply' α (fun x ↦ 0) i a
    exact fun i ↦ Eq.symm (Function.Injective.extend_apply hg3 α (fun x ↦ 0) i)
  }
  have h7 : x = ∑ i, β i • z2 i := by {
    rw [←h3.2.2.2.2]
    apply Fintype.sum_of_injective g3 hg3
    intro i h7
    simp only [smul_eq_zero]
    exact Or.inl $ Function.extend_apply' α (fun x ↦ 0) i h7
    intro i
    unfold β z2
    rw [Function.Injective.extend_apply hg3,Function.Injective.extend_apply hg3]
  }
  have h9 i : 0 ≤ β i := by {
    unfold β
    have h12 : 0 ≤ α := fun i ↦ le_of_lt (h3.2.2.1 i)
    apply Function.extend_nonneg h12
    rfl
  }
  apply And.intro h5
  apply And.intro h9 (And.intro h6 h7)
}
lemma set_valued_map_approx_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcmpct : IsCompact s) (hcvx : Convex ℝ s) (hne : s.Nonempty) (f : s → Set V)
    (h1 : ∀ x, f x ⊆ s ∧ Convex ℝ (f x) ∧ (f x).Nonempty)
    k (hk : k = Module.finrank ℝ V) (eps : ℝ ) (heps : 0 < eps)
    : ∃ a : s, ∃ (y : Fin (k+1)→ s), ∃ z, ∃ α, convex_comb a.1 α z
    ∧ ∀ i, dist a (y i) < eps ∧ (z i ) ∈ f (y i)  := by {
  let eb (x : s) := Metric.ball x eps
  let G : s → Set V := fun x ↦ convexHull ℝ {z | ∃ y, dist x y < eps ∧ z ∈ f y}
  have hG1 : ∀ x, Convex ℝ (G x) := by {
    intro x
    exact convex_convexHull ℝ {z | ∃ y, dist x y < eps ∧ z ∈ f y}
  }
  have : CompactSpace ↑s := isCompact_iff_compactSpace.mp hcmpct
  have h2 := exists_continuous_forall_mem_convex_of_local_const hG1
  have h3 : ∃ g : C(s, V), ∀ x, g x ∈ G x := by {
    apply h2
    intro x
    obtain ⟨z, hz⟩ := (h1 x).2.2
    use z
    apply Metric.eventually_nhds_iff.mpr
    use eps
    apply And.intro heps
    intro y h3
    apply subset_convexHull
    use x
  }
  obtain ⟨g, hg⟩ := h3
  have h6 : ∀ x, g x ∈ s := by {
      intro x
      suffices h6 : G x ⊆ s  by {exact h6 (hg x)}
      unfold G
      apply convexHull_min _ hcvx
      intro z h5
      obtain ⟨y, hy⟩ := h5
      apply (h1 y).1 hy.2
    }
  have h5 : ∃ x, g x = x := by {
    let g2 : s → s := fun x ↦ ⟨g x, h6 x⟩
    have h7 : Continuous g2 := Continuous.subtype_mk g.continuous h6
    let g3 : C(s,s) := ⟨g2, h7⟩
    have brouwer_fpt := brouwer_fixed_point s hcvx hcmpct hne g3
    obtain ⟨x, hx⟩ := brouwer_fpt
    use x
    nth_rewrite 2 [←hx]
    rfl
  }
  obtain ⟨a, ha⟩ := h5
  have h5 : a.1 ∈ G a := by {
    rw [←ha]
    exact hg a
  }
  obtain ⟨z, ⟨α, h7⟩ ⟩ := caratheodory_1 _ k hk h5
  use a
  have h8 i : ∃ y, dist a y < eps ∧ (z i) ∈ f y := by {
    apply h7.1
    use i
  }
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice h8
  use y, z, α
  tauto
}
theorem kakutani_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : s → Set V) (hcg : closedGraph f)
    (h1 : ∀ x, f x ⊆ s ∧ Convex ℝ (f x) ∧ (f x).Nonempty)
    : ∃ x : s, x.1 ∈ f x := by {
  let k := Module.finrank ℝ V
  have h2 := set_valued_map_approx_fixed_point s hcmpct hcvx hne f h1 k rfl
  have h31 (i : ℕ) : 0 < (1:ℝ )/(i+1) := Nat.one_div_pos_of_nat
  have h3 (i : ℕ) := h2 ((1:ℝ )/(i + 1)) (h31 i)
  have h5 i := Prod.exists'.mpr (Prod.exists'.mpr (Prod.exists'.mpr (h3 i)))
  obtain ⟨B,h6⟩ := Classical.axiomOfChoice h5
  clear h2 h3 h5
  let Btype := ((↑s × (Fin (k + 1) → ↑s)) × (Fin (k + 1) → V)) × (Fin (k + 1) → ℝ)
  let sB : Set Btype := (Set.univ ×ˢ {x | ∀ i, x i ∈ s}) ×ˢ (Set.Icc 0 1)
  have hBc : IsCompact sB := by {
    have : CompactSpace ↑s := isCompact_iff_compactSpace.mp hcmpct
    apply IsCompact.prod
    apply IsCompact.prod
    {
      apply isCompact_univ_iff.mpr
      apply instCompactSpaceProd
    }
    exact isCompact_pi_infinite fun i ↦ hcmpct
    exact isCompact_Icc
  }
  have h4 i : B i ∈ sB := by {
    unfold sB
    apply And.intro
    apply And.intro trivial
    intro i2
    apply (h1 ((B i).1.1.2 i2)).1
    exact ((h6 i).2 i2).2
    exact sub_ICC_of_convex_comb _ (h6 i).1
  }
  obtain ⟨B0, hB0, φ, h3⟩ := hBc.isSeqCompact h4
  let A := B ∘ φ
  have hA2 : Tendsto A atTop (nhds B0) := h3.2
  let x i := (A i).1.1.1
  let y j i := (A i).1.1.2 j
  let z j i := (A i).1.2 j
  let α j i := (A i).2 j
  let xxx := B0.1.1.1
  have ha2 j : Tendsto (α j) atTop (nhds (B0.2 j)) := by {
    exact (continuous_apply j).seqContinuous (Tendsto.snd_nhds hA2)
  }
  have hz2 j : Tendsto (z j) atTop (nhds (B0.1.2 j)) := by {
    exact (continuous_apply j).seqContinuous (Tendsto.fst_nhds hA2).snd_nhds
  }
  have hx2 : Tendsto x atTop (nhds xxx) :=  (Tendsto.fst_nhds hA2).fst_nhds.fst_nhds
  have hy2 j: Tendsto (y j) atTop (nhds xxx) := by {
    have h8 i : dist (x i) (y j i) < 1 / (↑(φ i) + 1) := ((h6 (φ i)).2 j).1
    have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
    apply tendsto_of_tendsto_of_dist hx2
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ h7
    intro i
    apply le_trans (le_of_lt (h8 i))
    simp only [one_div]
    apply inv_anti₀ (Nat.cast_add_one_pos i)
    simp only [add_le_add_iff_right, Nat.cast_le]
    exact h3.1.le_apply
  }
  have h8 j : B0.1.2 j ∈ f (xxx) := by {
    let yzj i := (y j i, z j i)
    have h10 i: yzj i ∈ {x | x.2 ∈ f x.1} := ((h6 (φ i)).2 j).2
    have h11 : Tendsto yzj atTop (nhds (xxx, B0.1.2 j))
        := Tendsto.prodMk_nhds (hy2 j) (hz2 j)
    exact hcg.isSeqClosed h10 h11
  }
  have h9 : convex_comb xxx.1 B0.2 B0.1.2 := by {
    apply And.intro
    {
      intro j
      apply ge_of_tendsto' (ha2 j)
      exact fun i ↦ (h6 (φ i)).1.1 j
    }
    apply And.intro
    {
      have h12 := tendsto_finsetSum Finset.univ (fun i _ ↦ ha2 i)
      have h11 i : ∑ c, α c i = 1 := (h6 (φ i)).1.2.1
      simp only [h11, tendsto_const_nhds_iff] at h12
      exact h12.symm
    }
    have h11 i : x i = ∑ j, α j i • z j i := (h6 (φ i)).1.2.2
    have h12 j := Tendsto.smul (ha2 j) (hz2 j)
    have h13 := tendsto_finsetSum Finset.univ (fun i _ ↦ h12 i)
    simp only [← h11] at h13
    have h14 : Tendsto (fun i ↦ (x i).1) atTop (nhds xxx.1) := by {
      apply continuous_subtype_val.seqContinuous hx2
    }
    apply tendsto_nhds_unique h14 h13
  }
  use xxx
  apply mem_of_convex_comb xxx.1 h9 _ (h1 xxx).2.1 h8
}
end
end Topology617
namespace Game617
open Finset
open scoped Classical
noncomputable section
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem equilibrium (S : Set V) (co : Convex ℝ S) (cp : IsCompact S) (ne : S.Nonempty)
    (f : V → V → ℝ) (ct : Continuous (fun p : V × V => f p.1 p.2))
    (aff : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      f x (a • y + b • z) = a * f x y + b * f x z) :
    ∃ x ∈ S, ∀ y ∈ S, f x y ≤ f x x := by
  let F : S → Set V := fun x => {y | y ∈ S ∧ ∀ z ∈ S, f x z ≤ f x y}
  have cl : Topology617.closedGraph F := by
    have eq : {p : S × V | p.2 ∈ F p.1} =
        {p : S × V | p.2 ∈ S} ∩ (⋂ z ∈ S, {p : S × V | f p.1 z ≤ f p.1 p.2}) := by
      ext p
      simp [F]
    rw [Topology617.closedGraph,eq]
    refine (cp.isClosed.preimage continuous_snd).inter (isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le ?_ ?_)
    · exact ct.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
    · exact ct.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have map (x : S) : F x ⊆ S ∧ Convex ℝ (F x) ∧ (F x).Nonempty := by
    refine ⟨fun y hy => hy.1,?_,?_⟩
    · intro y hy z hz a b ha hb hab
      refine ⟨co hy.1 hz.1 ha hb hab,?_⟩
      intro i hi
      rw [aff _ x.property _ hy.1 _ hz.1 a b ha hb hab]
      linarith only [congrArg (· * f x i) hab,
        mul_le_mul_of_nonneg_left (hy.2 i hi) ha,mul_le_mul_of_nonneg_left (hz.2 i hi) hb]
    · have g : Continuous (f x) := ct.comp (continuous_const.prodMk continuous_id)
      obtain ⟨y,hy,m⟩ := cp.exists_isMaxOn ne g.continuousOn
      exact ⟨y,hy,fun _ hi => m hi⟩
  obtain ⟨x,hx⟩ := Topology617.kakutani_fixed_point S co cp ne F cl map
  exact ⟨x,x.property,hx.2⟩
end
section
variable {U D T : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
theorem saddle_point (X : Set U) (Y : Set D) (Z : Set T)
    (cx : Convex ℝ X) (cy : Convex ℝ Y) (cz : Convex ℝ Z)
    (kx : IsCompact X) (ky : IsCompact Y) (kz : IsCompact Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (nz : Z.Nonempty)
    (f : U → D → T → ℝ) (h : D → T → T → ℝ)
    (cf : Continuous (fun p : U × D × T => f p.1 p.2.1 p.2.2))
    (ch : Continuous (fun p : D × T × T => h p.1 p.2.1 p.2.2))
    (af : ∀ u v y t (a b : ℝ), a+b=1 → f (a • u + b • v) y t = a*f u y t+b*f v y t)
    (bf : ∀ u y w t (a b : ℝ), a+b=1 → f u (a • y + b • w) t = a*f u y t+b*f u w t)
    (ah : ∀ y t v w (a b : ℝ), a+b=1 → h y t (a • v + b • w) = a*h y t v+b*h y t w) :
    ∃ u ∈ X, ∃ y ∈ Y, ∃ t ∈ Z,
      (∀ v ∈ X, f v y t ≤ f u y t) ∧
      (∀ d ∈ Y, f u y t ≤ f u d t) ∧
      (∀ z ∈ Z, h y t z ≤ h y t t) := by
  let S := X ×ˢ (Y ×ˢ Z)
  let g := fun (p q : U × D × T) =>
    f q.1 p.2.1 p.2.2 - f p.1 q.2.1 p.2.2 + h p.2.1 p.2.2 q.2.2
  have ct : Continuous (fun p : (U × D × T) × (U × D × T) => g p.1 p.2) := by
    have a : Continuous (fun p : (U × D × T) × (U × D × T) => (p.2.1,p.1.2)) := by fun_prop
    have b : Continuous (fun p : (U × D × T) × (U × D × T) => (p.1.1,p.2.2.1,p.1.2.2)) :=
      by fun_prop
    have c : Continuous (fun p : (U × D × T) × (U × D × T) => (p.1.2.1,p.1.2.2,p.2.2.2)) :=
      by fun_prop
    exact ((cf.comp a).sub (cf.comp b)).add (ch.comp c)
  have aff (p : U × D × T) (_ : p ∈ S) (q : U × D × T) (_ : q ∈ S)
      (r : U × D × T) (_ : r ∈ S) (a b : ℝ) (_ : 0 ≤ a) (_ : 0 ≤ b) (e : a+b=1) :
      g p (a • q+b • r) = a*g p q+b*g p r := by
    simp only [g,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    rw [af _ _ _ _ _ _ e,bf _ _ _ _ _ _ e,ah _ _ _ _ _ _ e]
    ring
  obtain ⟨⟨u,y,t⟩,⟨hu,hy,ht⟩,opt⟩ := equilibrium S (cx.prod (cy.prod cz))
    (kx.prod (ky.prod kz)) (nx.prod (ny.prod nz)) g ct aff
  refine ⟨u,hu,y,hy,t,ht,?_,?_,?_⟩
  · intro v hv
    have p := opt (v,y,t) ⟨hv,hy,ht⟩
    dsimp only [g] at p
    linarith
  · intro d hd
    have p := opt (u,d,t) ⟨hu,hd,ht⟩
    dsimp only [g] at p
    linarith
  · intro z hz
    simpa [g] using opt (u,y,z) ⟨hu,hy,hz⟩
end
abbrev Moment (I : Type) := I → I → ℝ
variable {I : Type} {Q R : Moment I} {w y t r : I → ℝ}
def pureM (x : I → ℝ) : Moment I := fun i j => x i*x j
def LinearTest (f : Moment I → ℝ) :=
  ∀ (P Q : Moment I) (a b : ℝ), f (a • P + b • Q) = a * f P + b * f Q
def Gram (Q : Moment I) :=
  ∀ f : Moment I →ₗ[ℝ] ℝ, (∀ x, 0 ≤ f (pureM x)) → 0 ≤ f Q
namespace Gram
lemma check (h : Gram Q) (f : Moment I → ℝ) (lin : LinearTest f)
    (pos : ∀ x, 0 ≤ f (pureM x)) : 0 ≤ f Q := by
  let g : Moment I →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun x y => by simpa using lin x y 1 1
    map_smul' := fun a x => by simpa using lin x 0 a 0 }
  exact h g pos
lemma zero : Gram (0 : Moment I) := fun f _ => by rw [map_zero]
lemma pure (x : I → ℝ) : Gram (pureM x) := fun _ p => p x
lemma combo (h : Gram Q) (g : Gram R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Gram (a • Q + b • R) := by
  intro f p
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (h _ p)) (mul_nonneg hb (g _ p))
lemma diag (h : Gram Q) (i : I) : 0 ≤ Q i i := h.check (fun M => M i i)
  (fun _ _ _ _ => rfl) (fun _ => mul_self_nonneg _)
lemma bound (h : Gram Q) (i j : I) : |Q i j| ≤ Q i i + Q j j := by
  have p := h.check (fun M => M i i + M j j + 2*M i j)
    (by intro A B a b; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
    (fun x => by unfold pureM; linarith only [sq_nonneg (x i+x j)])
  have q := h.check (fun M => M i i + M j j - 2*M i j)
    (by intro A B a b; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
    (fun x => by unfold pureM; linarith only [sq_nonneg (x i-x j)])
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma closed [Fintype I] : IsClosed {Q : Moment I | Gram Q} := by
  have e : {Q : Moment I | Gram Q} =
      ⋂ f : Moment I →ₗ[ℝ] ℝ, ⋂ _ : ∀ x, 0 ≤ f (pureM x), {Q | 0 ≤ f Q} := by
    ext Q
    simp [Gram]
  rw [e]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le continuous_const f.continuous_of_finiteDimensional
end Gram
variable [Fintype I]
def volume (w : I → ℝ) (Q : Moment I) := ∑ i, w i * Q i i
def domain (w : I → ℝ) (M : ℝ) : Set (Moment I) := {Q | Gram Q ∧ volume w Q ≤ M}
lemma volume_linear (w : I → ℝ) : LinearTest (volume w) := by
  intro A B a b
  unfold volume
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [mul_add,mul_left_comm]
lemma volume_cont (w : I → ℝ) : Continuous (volume w) := by
  unfold volume
  fun_prop
lemma volume_nonneg (pw : ∀ i, 0 < w i) (h : Gram Q) : 0 ≤ volume w Q :=
  sum_nonneg fun i _ => mul_nonneg (pw i).le (h.diag i)
lemma volume_pure (w y : I → ℝ) : volume w (pureM y) = ∑ i, w i * (y i)^2 := by
  simp [volume,pureM,pow_two]
lemma domain_convex (w : I → ℝ) (M : ℝ) : Convex ℝ (domain w M) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨hP.1.combo hQ.1 ha hb,?_⟩
  rw [volume_linear w]
  linarith only [congrArg (· * M) hab,mul_le_mul_of_nonneg_left hP.2 ha,
    mul_le_mul_of_nonneg_left hQ.2 hb]
lemma domain_zero (w : I → ℝ) {M : ℝ} (h : 0 ≤ M) : (0 : Moment I) ∈ domain w M :=
  ⟨Gram.zero,by simpa [volume]⟩
lemma domain_compact (pw : ∀ i, 0 < w i) (M : ℝ) : IsCompact (domain w M) := by
  let B := fun i j => M/w i + M/w j
  refine (isCompact_Icc (a:=-B) (b:=B)).of_isClosed_subset
    (Gram.closed.inter (isClosed_le (volume_cont w) continuous_const)) ?_
  intro Q hQ
  have j (i : I) : Q i i ≤ M/w i := by
    rw [le_div_iff₀ (pw i),mul_comm]
    exact (single_le_sum (f:=fun k => w k*Q k k)
      (fun k _ => mul_nonneg (pw k).le (hQ.1.diag k)) (mem_univ i)).trans hQ.2
  have b (i k : I) : -B i k ≤ Q i k ∧ Q i k ≤ B i k :=
    abs_le.mp ((hQ.1.bound i k).trans (add_le_add (j i) (j k)))
  exact ⟨fun i k => (b i k).1,fun i k => (b i k).2⟩
lemma domain_raise (pw : ∀ i, 0 < w i) {M : ℝ} (h : Gram Q) (c : volume w Q < M)
    (x : I → ℝ) :
    ∃ a : ℝ, 0 < a ∧ Q + a • pureM x ∈ domain w M := by
  have p := volume_nonneg pw (Gram.pure x)
  let a := (M-volume w Q)/(volume w (pureM x)+1)
  have pa : 0 < a := div_pos (sub_pos.mpr c) (by linarith)
  have y : a*(volume w (pureM x)+1) = M-volume w Q :=
    div_mul_cancel₀ _ (by linarith)
  refine ⟨a,pa,?_⟩
  rw [← one_smul ℝ Q]
  refine ⟨h.combo (Gram.pure x) zero_le_one pa.le,?_⟩
  rw [volume_linear w]
  linarith only [y,pa]
def spend (w y : I → ℝ) := ∑ i, w i * y i
def fees (w : I → ℝ) (M : ℝ) : Set (I → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ spend w y ≤ M}
lemma spend_combo (w y t : I → ℝ) (a b : ℝ) :
    spend w (a • y + b • t) = a*spend w y + b*spend w t := by
  unfold spend
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [mul_add,mul_left_comm]
lemma spend_nn (pw : ∀ i, 0 < w i) (ny : ∀ i, 0 ≤ y i) : 0 ≤ spend w y :=
  sum_nonneg fun i _ => mul_nonneg (pw i).le (ny i)
lemma fees_convex (w : I → ℝ) (M : ℝ) : Convex ℝ (fees w M) := by
  intro y p t q a b ha hb e
  refine ⟨fun i => add_nonneg (mul_nonneg ha (p.1 i)) (mul_nonneg hb (q.1 i)),?_⟩
  rw [spend_combo]
  linarith only [mul_le_mul_of_nonneg_left p.2 ha,mul_le_mul_of_nonneg_left q.2 hb,
    congrArg (· * M) e]
lemma fees_zero (w : I → ℝ) {M : ℝ} (h : 0 ≤ M) : (0 : I → ℝ) ∈ fees w M :=
  ⟨fun _ => le_rfl,by simpa [spend]⟩
lemma fees_compact (pw : ∀ i, 0 < w i) (M : ℝ) : IsCompact (fees w M) := by
  have e : fees w M = Set.Ici 0 ∩ {y | spend w y ≤ M} := rfl
  rw [e]
  refine (isCompact_Icc (a:= (0 : I → ℝ)) (b:=fun i => M / w i)).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_le (by unfold spend; fun_prop) continuous_const)) ?_
  intro y h
  refine ⟨h.1,fun i => ?_⟩
  rw [le_div_iff₀ (pw i),mul_comm]
  exact (single_le_sum (f:=fun k => w k*y k)
    (fun k _ => mul_nonneg (pw k).le (h.1 k)) (mem_univ i)).trans h.2
lemma fees_raise (pw : ∀ i, 0 < w i) {M : ℝ} (p : ∀ i, 0 ≤ y i) (c : spend w y < M)
    (t : I → ℝ) (nt : ∀ i, 0 ≤ t i) :
    ∃ a : ℝ, 0 < a ∧ y + a • t ∈ fees w M := by
  have nn := spend_nn pw nt
  let a := (M-spend w y)/(spend w t+1)
  have pa : 0 < a := div_pos (sub_pos.mpr c) (by linarith)
  have j : a*(spend w t+1) = M-spend w y := div_mul_cancel₀ _ (by linarith)
  refine ⟨a,pa,fun i => add_nonneg (p i) (mul_nonneg pa.le (nt i)),?_⟩
  rw [← one_smul ℝ y,spend_combo]
  linarith only [j,pa]
omit [Fintype I] in
lemma box_best (E : Finset I) (w y : I → ℝ) {M : ℝ} (by' : y ∈ Set.Icc 0 (fun _ => M))
    (best : ∀ x ∈ Set.Icc 0 (fun _ => M), (∑ i ∈ E, w i*x i) ≤ ∑ i ∈ E, w i*y i)
    {i : I} (hi : i ∈ E) :
    w i * M ≤ w i * y i ∧ 0 ≤ w i*y i := by
  have h (a : ℝ) (na : 0 ≤ a) (ua : a ≤ M) : w i * a ≤ w i * y i := by
    let x := fun j => if j=i then a else y j
    have low (j : I) : 0 ≤ x j := by unfold x; split; exact na; exact by'.1 _
    have high (j : I) : x j ≤ M := by unfold x; split; exact ua; exact by'.2 _
    have eq (j : I) : w j*x j = (if j=i then w i*a - w i*y i else 0) + w j*y j := by
      by_cases e : j=i <;> simp [x,e]
    have s := best x ⟨low,high⟩
    simp only [eq,sum_add_distrib,sum_ite_eq',if_pos hi] at s
    linarith
  have nm := (by'.1 i).trans (by'.2 i)
  exact ⟨h M nm le_rfl,by simpa using h 0 le_rfl nm⟩
structure Tester (I : Type) where
  diag : (I → ℝ) → I → Moment I → ℝ
  pair : (I → ℝ) → I × I → Moment I → ℝ
  cdiag : ∀ i, Continuous (fun p : (I → ℝ) × Moment I => diag p.1 i p.2)
  cpair : ∀ i, Continuous (fun p : (I → ℝ) × Moment I => pair p.1 i p.2)
  lin : ∀ t i, LinearTest (pair t i)
namespace Tester
variable (S : Tester I) {E : Finset (I × I)} {θ : ℝ} {u : I × I → ℝ} {c : I → ℝ}
def price (r : I → ℝ) (e : I × I) := 1-r e.1-r e.2
def value (S : Tester I) (r t : I → ℝ) (p : (I → ℝ) × Moment I) (e : I × I) :=
  price r e - p.1 e.1 - p.1 e.2 - S.pair t e p.2
def payoff (S : Tester I) (E : Finset (I × I)) (w r : I → ℝ) (u : I × I → ℝ)
    (p : (I → ℝ) × Moment I) (t : I → ℝ) : ℝ :=
  spend w p.1 + volume w p.2 + ∑ e ∈ E, S.value r t p e * u e
def coeff (S : Tester I) (r : I → ℝ) (θ : ℝ) (p : (I → ℝ) × Moment I) (t : I → ℝ) (i : I) :=
  θ - (2*S.diag t i p.2 + r i + p.1 i)
omit [Fintype I] in
lemma pair_zero (t : I → ℝ) (e : I × I) : S.pair t e 0 = 0 := by
  simpa using S.lin t e 0 0 0 0
lemma payoff_left (E : Finset (I × I)) (w r : I → ℝ) (u v : I × I → ℝ)
    (p : (I → ℝ) × Moment I) (t : I → ℝ) (a b : ℝ) (h : a+b=1) :
    S.payoff E w r (a • u+b • v) p t =
      a*S.payoff E w r u p t + b*S.payoff E w r v p t := by
  have q : ∑ e ∈ E, S.value r t p e * (a • u+b • v) e =
      a*(∑ e ∈ E, S.value r t p e * u e) + b*(∑ e ∈ E, S.value r t p e * v e) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  unfold payoff
  rw [q]
  linarith only [congrArg (· * (spend w p.1 + volume w p.2)) h]
lemma payoff_right (E : Finset (I × I)) (w r : I → ℝ) (u : I × I → ℝ)
    (p q : (I → ℝ) × Moment I) (t : I → ℝ) (a b : ℝ) (h : a+b=1) :
    S.payoff E w r u (a • p+b • q) t =
      a*S.payoff E w r u p t + b*S.payoff E w r u q t := by
  have j : ∑ e ∈ E, S.value r t (a • p+b • q) e * u e =
      a*(∑ e ∈ E, S.value r t p e * u e) + b*(∑ e ∈ E, S.value r t q e * u e) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [value,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [S.lin t e]
    linarith only [congrArg (· * (price r e * u e)) h]
  unfold payoff
  rw [j,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_fst,Prod.smul_snd,Prod.smul_snd,
    spend_combo,volume_linear w]
  ring
def ceiling (w : I → ℝ) := (∑ i, w i)+1
def Chooses (S : Tester I) (E : Finset (I × I)) (r : I → ℝ) (θ : ℝ)
    (c t : I → ℝ) (Q : Moment I) : Prop :=
  ∀ i : I, (0 < t i → ∃ j, r i = r j ∧
    (∀ a, (i,a) ∈ E → (j,a) ∈ E) ∧ (∀ a, (a,i) ∈ E → (a,j) ∈ E) ∧
    2*S.diag t j Q+r j+c j ≤ θ) ∧
    (t i < 1 → θ ≤ 2*S.diag t i Q+r i+c i)
structure Equil (S : Tester I) (E : Finset (I × I)) (w r : I → ℝ) (θ : ℝ)
    (u : I × I → ℝ) (c t : I → ℝ) (Q : Moment I) : Prop where
  pw : ∀ i, 0 < w i
  nr : ∀ i, 0 ≤ r i
  box : u ∈ Set.Icc 0 (fun _ => ceiling w)
  fe : c ∈ fees w (ceiling w)
  gr : Q ∈ domain w (ceiling w)
  cube : t ∈ Set.Icc 0 (fun _ => 1)
  primal : ∀ v ∈ Set.Icc 0 (fun _ => ceiling w),
      S.payoff E w r v (c,Q) t ≤ S.payoff E w r u (c,Q) t
  dual : ∀ d ∈ fees w (ceiling w), ∀ R ∈ domain w (ceiling w),
      S.payoff E w r u (c,Q) t ≤ S.payoff E w r u (d,R) t
  threshold : S.Chooses E r θ c t Q
lemma ceiling_pos (pw : ∀ i, 0 < w i) : 0 < ceiling w := by
  unfold ceiling
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (pw i).le) zero_lt_one
variable {S}
lemma Equil.lower (h : S.Equil E w r θ u c t Q) :
    spend w c + volume w Q ≤ S.payoff E w r u (c,Q) t := by
  have p := h.primal 0 ⟨le_rfl,fun _ => (ceiling_pos h.pw).le⟩
  simpa [payoff] using p
lemma Equil.upper (h : S.Equil E w r θ u c t Q) :
    S.payoff E w r u (c,Q) t ≤ (∑ i, w i) - ∑ e ∈ E, u e := by
  have a : (fun _ : I => (1:ℝ)) ∈ fees w (ceiling w) := by
    refine ⟨fun _ => zero_le_one,?_⟩
    simp [spend,ceiling]
  apply (h.dual _ a _ (domain_zero w (ceiling_pos h.pw).le)).trans
  have e : spend w (fun _ => 1) + volume w 0 = ∑ i, w i := by simp [spend,volume]
  rw [payoff,e,sub_eq_add_neg,← sum_neg_distrib,add_le_add_iff_left]
  refine sum_le_sum fun e he => ?_
  simp only [value,price,S.pair_zero]
  have n : 0 ≤ u e := h.box.1 e
  linarith only [mul_nonneg (h.nr e.1) n,mul_nonneg (h.nr e.2) n]
lemma Equil.interior (h : S.Equil E w r θ u c t Q) :
    spend w c < ceiling w ∧ volume w Q < ceiling w ∧ (∑ e ∈ E, u e) < ceiling w := by
  have n : 0 ≤ ∑ e ∈ E, u e := sum_nonneg fun e _ => h.box.1 e
  have a := spend_nn h.pw h.fe.1
  have b := volume_nonneg h.pw h.gr.1
  have y := h.lower.trans h.upper
  unfold ceiling
  exact ⟨by linarith,by linarith,by linarith⟩
lemma Equil.bounds (h : S.Equil E w r θ u c t Q) (e : I × I) (he : e ∈ E) :
    price r e ≤ S.pair t e Q + c e.1 + c e.2 := by
  have v (x : I × I → ℝ) (hx : x ∈ Set.Icc 0 (fun _ => ceiling w)) :
      ∑ i ∈ E, S.value r t (c,Q) i*x i ≤ ∑ i ∈ E, S.value r t (c,Q) i*u i := by
    have a := h.primal x hx
    rwa [payoff,payoff,add_le_add_iff_left] at a
  have a := (box_best E _ _ h.box v he).1
  have l : u e < ceiling w :=
    (single_le_sum (f:=u) (fun i _ => h.box.1 i) he).trans_lt h.interior.2.2
  have b : S.value r t (c,Q) e ≤ 0 :=
    nonpos_of_mul_nonpos_left (by linarith only [a]) (sub_pos.mpr l)
  simp only [value] at b
  linarith only [b]
lemma Equil.value_bound (h : S.Equil E w r θ u c t Q) :
    spend w c + volume w Q ≤ ∑ e ∈ E, price r e * u e := by
  apply h.lower.trans
  have z := (ceiling_pos h.pw).le
  simpa [payoff,spend,volume,value,S.pair_zero] using h.dual _ (fees_zero w z) _ (domain_zero w z)
lemma Equil.charge (h : S.Equil E w r θ u c t Q) {x : I → ℝ} (nx : ∀ i, 0 ≤ x i) :
    ∑ e ∈ E, u e*(x e.1 + x e.2) ≤ spend w x := by
  obtain ⟨a,pa,ok⟩ := fees_raise h.pw h.fe.1 h.interior.1 x nx
  have y := h.dual _ ok _ h.gr
  have g : spend w (c+a • x) = spend w c + a*spend w x := by
    simpa using spend_combo w c x 1 a
  have q : (∑ e ∈ E, S.value r t (c+a • x,Q) e * u e) =
      (∑ e ∈ E, S.value r t (c,Q) e*u e) - a*∑ e ∈ E, u e*(x e.1+x e.2) := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  simp only [payoff,g,q] at y
  apply le_of_mul_le_mul_left _ pa
  linarith only [y]
lemma Equil.test (h : S.Equil E w r θ u c t Q) (x : I → ℝ) :
    ∑ e ∈ E, u e*S.pair t e (pureM x) ≤ volume w (pureM x) := by
  obtain ⟨a,pa,ok⟩ := domain_raise h.pw h.gr.1 h.interior.2.1 x
  have y := h.dual _ h.fe _ ok
  have g : volume w (Q+a • pureM x) = volume w Q+a*volume w (pureM x) := by
    simpa using volume_linear w Q (pureM x) 1 a
  have q : (∑ e ∈ E, S.value r t (c,Q+a • pureM x) e * u e) =
      (∑ e ∈ E, S.value r t (c,Q) e*u e) - a*∑ e ∈ E, u e*S.pair t e (pureM x) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have l : S.pair t e (Q+a • pureM x) = S.pair t e Q+a*S.pair t e (pureM x) := by
      simpa using S.lin t e Q (pureM x) 1 a
    simp only [value,l]
    ring
  simp only [payoff,g,q] at y
  apply le_of_mul_le_mul_left _ pa
  linarith only [y]
end Tester
end
end Game617
namespace Game617
open Finset
open scoped Classical
noncomputable section
namespace Projected
variable {I : Type} [Fintype I] {σ b a s : ℝ} {w t x y : I → ℝ} {Q : Moment I} {i j : I}
def root (b s : ℝ) := 1 / (b+Real.sqrt (b*(b-s)))
lemma root_pos (hb : 0 < b) (s : ℝ) : 0 < b+Real.sqrt (b*(b-s)) := by positivity
lemma identity (hb : 0 < b) (u : s ≤ b) :
    2*root b s - s*(root b s)^2 = 1/b := by
  have h := root_pos hb s
  have e := Real.sq_sqrt (mul_nonneg hb.le (sub_nonneg.mpr u))
  unfold root
  field_simp
  linarith only [e]
def square (w t : I → ℝ) := ∑ i, w i * (t i)^2
def dot (w t x : I → ℝ) := ∑ i, w i * t i * x i
def width (σ : ℝ) (w t : I → ℝ) := max σ (square w t)
def coeff (σ : ℝ) (w t : I → ℝ) := root (width σ w t) (square w t)
def adjust (σ : ℝ) (w t x : I → ℝ) :=
  fun i => x i - coeff σ w t * t i * dot w t x
lemma positive (hs : 0 < σ) (w t : I → ℝ) : 0 < width σ w t :=
  lt_of_lt_of_le hs (le_max_left ..)
lemma square_le (σ : ℝ) (w t : I → ℝ) : square w t ≤ width σ w t := le_max_right ..
lemma normalized (hs : 0 < σ) (w t : I → ℝ) :
    2*coeff σ w t - square w t*(coeff σ w t)^2 = 1/width σ w t :=
  identity (positive hs _ _) (square_le ..)
lemma dot_comm (w x y : I → ℝ) : dot w x y = dot w y x :=
  sum_congr rfl fun i hi => by ring
lemma self_dot (w x : I → ℝ) : dot w x x = square w x :=
  sum_congr rfl fun i hi => by ring
lemma right (σ : ℝ) (w t x y : I → ℝ) :
    dot w x (adjust σ w t y) =
      dot w x y - coeff σ w t * dot w t y * dot w t x := by
  simp only [dot,adjust]
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by ring
lemma symmetry (σ : ℝ) (w t x y : I → ℝ) :
    dot w (adjust σ w t x) y = dot w x (adjust σ w t y) := by
  rw [dot_comm,right,right,dot_comm w y x]
  ring
lemma square_adjust (hs : 0 < σ) (w t x : I → ℝ) :
    square w (adjust σ w t x) = square w x - (dot w t x)^2 / width σ w t := by
  rw [← self_dot,right,dot_comm,right,right,self_dot,self_dot]
  have h := normalized hs w t
  simp only [div_eq_mul_inv] at *
  linarith only [congrArg (· * (dot w t x)^2) h]
lemma inner_width (hs : 0 < σ) (w t x : I → ℝ) :
    (dot w t (adjust σ w t x))^2 =
      (width σ w t-square w t)*((dot w t x)^2/width σ w t) := by
  have h := normalized hs w t
  have q : (width σ w t) * (width σ w t)⁻¹ = 1 := mul_inv_cancel₀ (positive hs _ _).ne'
  rw [right,self_dot]
  simp only [div_eq_mul_inv] at *
  linarith only [congrArg (· * (square w t*(dot w t x)^2)) h,congrArg (· * (dot w t x)^2) q]
def quad (v : I → ℝ) (Q : Moment I) := ∑ i, ∑ j, v i * v j * Q i j
lemma quad_linear (v : I → ℝ) : LinearTest (quad v) := by
  intro A B a b
  unfold quad
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
lemma quad_pure (v x : I → ℝ) : quad v (pureM x) = (∑ i, v i*x i)^2 := by
  rw [pow_two,sum_mul]
  unfold quad pureM
  exact sum_congr rfl fun i hi => by
    rw [mul_sum]; exact sum_congr rfl fun j hj => by ring
def vec (σ : ℝ) (w t : I → ℝ) (i j : I) :=
  (if j=i then 1 else 0) - coeff σ w t * t i * (w j*t j)
lemma vec_sum (σ : ℝ) (w t x : I → ℝ) (i : I) :
    ∑ j, vec σ w t i j*x j = adjust σ w t x i := by
  simp only [vec,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,
    ite_true,adjust,dot,mul_sum,mul_assoc]
lemma vec_cont (hs : 0 < σ) (w : I → ℝ) (i j : I) :
    Continuous (fun t => vec σ w t i j) := by
  have d : Continuous (fun t => square w t) := by unfold square; fun_prop
  have e : Continuous (fun t => width σ w t) := by unfold width; fun_prop
  have u : Continuous (fun t => coeff σ w t) := by
    unfold coeff root
    exact continuous_const.div (by fun_prop) (fun t => (root_pos (positive hs _ _) _).ne')
  unfold vec
  fun_prop
def testing (hs : 0 < σ) (w : I → ℝ) : Tester I where
  diag t i := quad (vec σ w t i)
  pair t e := quad (vec σ w t e.1 + vec σ w t e.2)
  lin _ _ := quad_linear _
  cdiag i := by
    unfold quad
    have c (j : I) : Continuous (fun p : (I → ℝ) × Moment I => vec σ w p.1 i j) :=
      (vec_cont hs w i j).comp continuous_fst
    fun_prop
  cpair e := by
    simp only [quad,Pi.add_apply]
    have c (i j : I) : Continuous (fun p : (I → ℝ) × Moment I => vec σ w p.1 i j) :=
      (vec_cont hs w i j).comp continuous_fst
    fun_prop
lemma diag_on (hs : 0 < σ) (w t : I → ℝ) (i : I) (x : I → ℝ) :
    (testing hs w).diag t i (pureM x) = (adjust σ w t x i)^2 := by
  simp only [testing,quad_pure,vec_sum]
lemma pair_on (hs : 0 < σ) (w t : I → ℝ) (e : I × I) (x : I → ℝ) :
    (testing hs w).pair t e (pureM x) =
      (adjust σ w t x e.1+adjust σ w t x e.2)^2 := by
  simp only [testing,quad_pure,Pi.add_apply,add_mul,sum_add_distrib,vec_sum]
lemma diag_linear (hs : 0 < σ) (w t : I → ℝ) (i : I) :
    LinearTest ((testing hs w).diag t i) := quad_linear _
lemma diag_pos (hs : 0 < σ) (w t : I → ℝ) (h : Gram Q) (i : I) :
    0 ≤ (testing hs w).diag t i Q :=
  h.check _ (diag_linear hs w t i) fun x => by rw [diag_on]; exact sq_nonneg _
lemma pair_le (hs : 0 < σ) (w t : I → ℝ) (h : Gram Q) (e : I × I) :
    (testing hs w).pair t e Q ≤ 2*(testing hs w).diag t e.1 Q +
      2*(testing hs w).diag t e.2 Q := by
  apply sub_nonneg.mp
  apply h.check (fun Q => 2*(testing hs w).diag t e.1 Q + 2*(testing hs w).diag t e.2 Q -
      (testing hs w).pair t e Q)
  · intro A B a b
    dsimp only
    rw [diag_linear hs w t e.1,diag_linear hs w t e.2,(testing hs w).lin t e]
    ring
  intro x
  rw [diag_on,diag_on,pair_on]
  linarith only [sq_nonneg (adjust σ w t x e.1-adjust σ w t x e.2)]
variable {E : Finset (I × I)} {u v : I × I → ℝ} {r c : I → ℝ} {θ : ℝ}
lemma primal {hs : 0 < σ} (h : (testing hs w).Equil E w r θ u c t Q)
    (p : I → ℝ) (integ : ∀ y : I → ℝ, (∑ i, p i*y i) = ∑ e ∈ E, v e*(y e.1+y e.2))
    (null : ∀ e ∈ E, u e = 0 → v e = 0) :
    (∑ i, (p i)^2/w i) - (∑ i, p i*t i)^2/width σ w t ≤ ∑ e ∈ E, (v e)^2/u e := by
  let x := fun i => p i / w i
  let z := adjust σ w t x
  let y := adjust σ w t z
  have dx (y : I → ℝ) : dot w x y = ∑ i, p i*y i :=
    sum_congr rfl fun i _ => by unfold x; have := h.pw i; field_simp
  have nx : square w x = ∑ i, (p i)^2/w i := by
    exact sum_congr rfl fun i _ => by unfold x; have := h.pw i; field_simp
  have cost : square w z = ∑ i, p i*y i := by
    rw [← dx,← self_dot]
    exact symmetry σ w t x z
  have le := h.test z
  rw [volume_pure] at le
  simp only [pair_on] at le
  have b : 2*(∑ e ∈ E, v e*(y e.1+y e.2)) ≤
      ∑ e ∈ E, (v e)^2/u e + ∑ e ∈ E, u e*(y e.1+y e.2)^2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have nu : 0 ≤ u e := h.box.1 _
    rcases nu.eq_or_lt with a|a
    · rw [null _ he a.symm,← a]; simp
    field_simp
    linarith only [sq_nonneg (v e-u e*(y e.1+y e.2))]
  rw [← integ,← cost] at b
  change (∑ e ∈ E, u e*(y e.1+y e.2)^2) ≤ square w z at le
  rw [← nx,← dx,dot_comm,← square_adjust hs]
  change square w z ≤ _
  linarith only [le,b]
variable {C H L : Finset I} {f κ d : ℝ}
def vol (w : I → ℝ) (C : Finset I) (Q : Moment I) := ∑ i ∈ C, w i * Q i i
omit [Fintype I] in
lemma vol_linear (w : I → ℝ) (C : Finset I) : LinearTest (vol w C) := by
  intro A B a b
  unfold vol
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [mul_add,mul_left_comm]
def focused (C : Finset I) (x : I → ℝ) := ∀ i ∉ C, x i = 0
lemma focus {σ : ℝ} (ht : focused C t) (hx : focused C x) (w : I → ℝ) :
    focused C (adjust σ w t x) := by
  intro j hj
  simp [adjust,ht _ hj,hx _ hj]
lemma dot_cut (w x : I → ℝ) (hy : focused C y) :
    dot w x y = ∑ i ∈ C, w i*x i*y i := by
  exact (sum_subset (subset_univ C) fun i _ hi => by rw [hy i hi,mul_zero]).symm
lemma square_cut (w : I → ℝ) (hy : focused C y) :
    square w y = ∑ i ∈ C, w i*(y i)^2 := by
  exact (sum_subset (subset_univ C) fun i _ hi => by rw [hy i hi]; ring).symm
omit [Fintype I] in
lemma weighted_Cauchy (pw : ∀ i, 0 < w i) (y : I → ℝ) (H : Finset I) :
    (∑ i ∈ H, w i*y i)^2 ≤ (∑ i ∈ H, w i) * ∑ i ∈ H, w i*(y i)^2 := by
  rcases H.eq_empty_or_nonempty with e|ne
  · simp [e]
  have p := fun (i : I) (_ : i ∈ H) => pw i
  have q := (div_le_iff₀ (sum_pos p ne)).mp
    (sq_sum_div_le_sum_sq_div H (fun i => w i*y i) p)
  rw [mul_comm]
  apply q.trans_eq
  congr 1
  exact sum_congr rfl fun i _ => by have := pw i; field_simp
lemma linear_square (pw : ∀ i, 0 < w i) (x : I → ℝ)
    (h : focused C y) (pk : 0 < κ) (d : ℝ) :
    2*d * dot w x y ≤ d^2 * vol w C (pureM x)/κ + κ*square w y := by
  rw [dot_cut w x h,square_cut w h,vol,mul_sum,mul_sum,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold pureM
  field_simp
  linarith only [mul_nonneg (pw i).le (sq_nonneg (d*x i-κ*y i))]
lemma vector_bound (_hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (pd : 0 < d)
    (bound : ∀ v, focused H v →
      (∑ j ∈ H, w j*v j)^2 + κ * square w (adjust σ w t v) ≤ d * square w v)
    (i : I) (x : I → ℝ) :
    (∑ j ∈ H, w j*(adjust σ w t x i+adjust σ w t x j)^2) ≤
      d*((adjust σ w t x i)^2+vol w C (pureM x)/κ) := by
  let y := adjust σ w t x
  let v := fun j => if j ∈ H then y i + y j else 0
  have vh : focused H v := fun _ e => if_neg e
  have vC : focused C v := fun j e => vh _ (fun z => e (h z))
  have vi (j : I) (hj : j ∈ H) : v j = y i + y j := if_pos hj
  have weight : (∑ j ∈ H, w j*(y i+y j)^2) = square w v := by
    rw [square_cut w vh]
    exact sum_congr rfl fun j hj => by rw [vi j hj]
  have e : square w v = y i*(∑ j ∈ H, w j*v j) + dot w x (adjust σ w t v) := by
    rw [← symmetry,show adjust σ w t x = y from rfl,dot_cut w y vh,mul_sum,
      ← sum_add_distrib,square_cut w vh]
    exact sum_congr rfl fun j hj => by rw [vi j hj]; ring
  have q := linear_square pw x (focus (σ:=σ) ht vC w) pk d
  change (∑ j ∈ H, w j*(y i+y j)^2) ≤ d*((y i)^2+_)
  rw [weight]
  apply le_of_mul_le_mul_left _ pd
  rw [mul_div_assoc] at q
  linarith only [q,bound v vh,sq_nonneg (d*y i - ∑ j ∈ H, w j*v j),
    congrArg (fun z => 2*d*z) e]
lemma gram_bound (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (pd : 0 < d)
    (bound : ∀ v, focused H v →
      (∑ j ∈ H, w j*v j)^2 + κ * square w (adjust σ w t v) ≤ d * square w v)
    (i : I) (hq : Gram Q) :
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      d * ((testing hs w).diag t i Q + vol w C Q / κ) := by
  apply sub_nonneg.mp
  apply hq.check (fun Q => d * ((testing hs w).diag t i Q + vol w C Q / κ) -
      ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q)
  · intro A B a b
    dsimp only
    have e : ∑ j ∈ H, w j * (testing hs w).pair t (i,j) (a • A + b • B) =
        a*(∑ j ∈ H, w j * (testing hs w).pair t (i,j) A) +
        b*(∑ j ∈ H, w j * (testing hs w).pair t (i,j) B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [(testing hs w).lin t (i,j)]; ring
    rw [e,diag_linear hs w t i,vol_linear w C]
    ring
  intro x
  simp only [diag_on,pair_on,sub_nonneg]
  exact vector_bound hs pw ht h pk pd bound i x
lemma plain (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (i : I) (hq : Gram Q) :
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      ((∑ j ∈ H, w j)+κ) * ((testing hs w).diag t i Q + vol w C Q/κ) := by
  have n : 0 ≤ ∑ j ∈ H, w j := sum_nonneg fun j _ => (pw j).le
  refine gram_bound hs pw ht h pk (by positivity) ?_ i hq
  intro v hv
  have e := weighted_Cauchy pw v H
  rw [← square_cut w hv] at e
  rw [square_adjust hs]
  linarith only [e,mul_nonneg pk.le (div_nonneg (sq_nonneg (dot w t v)) (positive hs w t).le)]
lemma sharp (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (cap : width σ w t ≤ b) (ku : κ ≤ b)
    (on : ∀ j ∈ H, t j = 1) (i : I) (hq : Gram Q) :
    let f := ∑ j ∈ H, w j
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      (f+κ*(1-f/b)) * ((testing hs w).diag t i Q + vol w C Q/κ) := by
  intro f
  have n : 0 ≤ f := sum_nonneg fun j _ => (pw j).le
  have pb := pk.trans_le ku
  have m := sub_nonneg.mpr ((div_le_one pb).mpr ku)
  have d : 0 < f+κ*(1-f/b) := by
    rw [show f+κ*(1-f/b) = κ + (1-κ/b)*f by ring]
    exact add_pos_of_pos_of_nonneg pk (mul_nonneg m n)
  refine gram_bound hs pw ht h pk d ?_ i hq
  intro v hv
  have e := weighted_Cauchy pw v H
  rw [← square_cut w hv] at e
  have j : dot w t v = ∑ i ∈ H, w i*v i := by
    rw [dot_cut w t hv]
    exact sum_congr rfl fun j hj => by simp [on j hj]
  have y := div_le_div_of_nonneg_left (sq_nonneg (dot w t v)) (positive hs _ _) cap
  rw [square_adjust hs]
  rw [← j] at e ⊢
  change _ ≤ f * square w v at e
  have z := mul_le_mul_of_nonneg_left e m
  simp only [div_eq_mul_inv] at z y ⊢
  linarith only [z,mul_le_mul_of_nonneg_left y pk.le]
lemma off (hs : 0 < σ) (w : I → ℝ) (h : Gram Q) (i : I) (ti : t i = 0) :
    (testing hs w).diag t i Q ≤ Q i i := by
  apply sub_nonneg.mp
  apply h.check (fun R => R i i - (testing hs w).diag t i R)
  · intro A B a b
    dsimp only
    rw [diag_linear hs w t i]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  intro x
  simp only [diag_on,adjust,ti,mul_zero,zero_mul,sub_zero,pureM,pow_two,sub_self,le_refl]
lemma control (hs : 0 < σ) (_pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : Gram Q) :
    ∑ i ∈ C, w i * (testing hs w).diag t i Q ≤ vol w C Q := by
  apply sub_nonneg.mp
  apply h.check (fun R => vol w C R - ∑ i ∈ C, w i * (testing hs w).diag t i R)
  · intro A B a b
    dsimp only
    rw [vol_linear w C]
    have e : ∑ j ∈ C, w j * (testing hs w).diag t j (a • A+b • B) =
        a*(∑ j ∈ C, w j * (testing hs w).diag t j A)+
        b*(∑ j ∈ C, w j * (testing hs w).diag t j B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [diag_linear hs w t j]; ring
    rw [e]; ring
  intro x
  simp only [diag_on,vol,pureM,← pow_two,sub_nonneg]
  have a : square w (adjust σ w t x) ≤ square w x := by
    rw [square_adjust hs]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (positive hs _ _).le)
  unfold square at a
  rw [← sum_sdiff (subset_univ C),← sum_sdiff (subset_univ C)
    (f:=fun i => w i*(x i)^2)] at a
  have e : ∑ i ∈ univ\C, w i*(adjust σ w t x i)^2 = ∑ i ∈ univ\C, w i*(x i)^2 := by
    exact sum_congr rfl fun i hi => by simp [adjust,ht _ (mem_sdiff.mp hi).2]
  rwa [e,add_le_add_iff_left] at a
lemma split (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : Gram Q) (s : Disjoint L C) :
    (∑ i ∈ L, w i * (testing hs w).diag t i Q) + vol w C Q ≤ volume w Q := by
  have a : vol w (L∪C) Q ≤ volume w Q := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => mul_nonneg (pw i).le (h.diag i))
  apply le_trans _ a
  unfold vol
  rw [sum_union s]
  exact add_le_add_left (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (off hs w h i (ht _ (disjoint_left.mp s hi))) (pw i).le)) _
lemma unaltered (σ : ℝ) (w : I → ℝ) (dis : ∀ i, t i=0 ∨ x i=0) :
    adjust σ w t x = x := by
  have e : dot w t x = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rcases dis i with a|a <;> simp [a]
  funext i; simp [adjust,e]
lemma outside_test {hs : 0 < σ} (h : (testing hs w).Equil E w r θ u c t Q)
    (x : I → ℝ) (dis : ∀ i, t i=0 ∨ x i=0) :
    ∑ e ∈ E, u e*(x e.1+x e.2)^2 ≤ square w x := by
  have q := h.test x
  simp only [pair_on,unaltered σ w dis,volume_pure] at q
  exact q
def norm (hs : 0 < σ) (w t c : I → ℝ) (Q : Moment I) :=
  fun i => (testing hs w).diag t i Q + c i
def budget (w c : I → ℝ) (C : Finset I) (Q : Moment I) :=
  vol w C Q + ∑ j ∈ C, w j * c j
variable {hs : 0 < σ}
lemma norm_nn (h : (testing hs w).Equil E w r θ u c t Q) (i : I) :
    0 ≤ norm hs w t c Q i :=
  add_nonneg (diag_pos hs w t h.gr.1 i) (h.fe.1 i)
lemma low (h : (testing hs w).Equil E w r θ u c t Q) (hi : t i < 1) :
    θ ≤ 2*norm hs w t c Q i + r i := by
  unfold norm
  linarith only [(h.threshold i).2 hi,h.fe.1 i]
lemma clear (h : (testing hs w).Equil E w r θ u c t Q) (lt : θ < 1/2)
    (hi : 0 < t i) (hj : 0 < t j) : (i,j) ∉ E := by
  intro e
  obtain ⟨x,_,m,_,a⟩ := (h.threshold i).1 hi
  obtain ⟨y,_,_,n,f⟩ := (h.threshold j).1 hj
  have b := h.bounds _ (n _ (m _ e))
  unfold Tester.price at b
  dsimp only at b
  have d := pair_le hs w t h.gr.1 (x,y)
  dsimp only at d
  linarith only [a,f,b,d,lt]
lemma used (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t) :
    ∑ i ∈ C, w i*norm hs w t c Q i ≤ budget w c C Q := by
  simp only [norm,budget,mul_add,sum_add_distrib]
  exact add_le_add_left (control hs h.pw ht h.gr.1) _
lemma expense (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t)
    (s : Disjoint L C) :
    (∑ i ∈ L, w i*norm hs w t c Q i)+budget w c C Q ≤
      ∑ e ∈ E, Tester.price r e * u e := by
  have a : (∑ i ∈ L∪C, w i*c i) ≤ spend w c :=
    sum_le_sum_of_subset_of_nonneg (subset_univ ..)
      (fun i _ _ => mul_nonneg (h.pw i).le (h.fe.1 i))
  rw [sum_union s] at a
  simp only [norm,budget,mul_add,sum_add_distrib]
  linarith only [a,split hs h.pw ht h.gr.1 s,h.value_bound]
lemma size (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t)
    (sc : ∑ i ∈ C, w i ≤ b) (sb : σ ≤ b) : width σ w t ≤ b := by
  refine max_le sb ?_
  rw [square_cut w ht]
  refine le_trans (sum_le_sum ?_) sc
  intro i _
  exact mul_le_of_le_one_right (h.pw i).le (pow_le_one₀ (h.cube.1 i) (h.cube.2 i))
lemma adjust_fee (h : (testing hs w).Equil E w r θ u c t Q)
    (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (kd : κ ≤ d) (fd : (∑ j ∈ H, w j) ≤ d)
    (bound : (∑ j ∈ H, w j*(testing hs w).pair t (i,j) Q) ≤
      d*((testing hs w).diag t i Q+vol w C Q/κ)) :
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      d*(norm hs w t c Q i+budget w c C Q/κ) := by
  have q (j : I) (hj : j ∈ H) :
      w j * Tester.price r (i,j) ≤ w j*(testing hs w).pair t (i,j) Q+w j*c i+w j*c j := by
    have u := mul_le_mul_of_nonneg_left (h.bounds _ (miss _ hj)) (h.pw j).le
    dsimp only at u
    linarith only [u]
  have p := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at p
  have a : (∑ j ∈ H, w j*c j) ≤ (∑ j ∈ C, w j*c j) :=
    sum_le_sum_of_subset_of_nonneg sub fun j _ _ => mul_nonneg (h.pw _).le (h.fe.1 _)
  have b : (∑ j ∈ C, w j*c j) ≤ d*((∑ j ∈ C, w j*c j)/κ) := by
    rw [← mul_div_assoc,le_div_iff₀ pk,mul_comm]
    exact mul_le_mul_of_nonneg_right kd (sum_nonneg fun j _ => mul_nonneg (h.pw _).le (h.fe.1 _))
  unfold norm budget
  rw [add_div]
  linarith only [p,bound,a,b,mul_le_mul_of_nonneg_right fd (h.fe.1 i)]
lemma rough_price (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) :
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      ((∑ j ∈ H, w j)+κ)*(norm hs w t c Q i+budget w c C Q/κ) :=
  adjust_fee h miss sub pk (le_add_of_nonneg_left (sum_nonneg fun j _ => (h.pw j).le))
    (le_add_of_nonneg_right pk.le) (plain hs h.pw ht sub pk i h.gr.1)
lemma sharp_price (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (ku : κ ≤ b) (sc : (∑ i ∈ C, w i) ≤ b) (sb : σ ≤ b)
    (on : ∀ j ∈ H, t j = 1) :
    let f := ∑ j ∈ H, w j
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      (f+κ*(1-f/b))*(norm hs w t c Q i+budget w c C Q/κ) := by
  intro f
  have n : 0 ≤ f := sum_nonneg fun j _ => (h.pw j).le
  have l : f ≤ b := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (h.pw i).le)).trans sc
  have b' := pk.trans_le ku
  have u : κ ≤ f+κ*(1-f/b) := by
    rw [show f+κ*(1-f/b)=κ + f*(1-κ/b) by ring]
    exact le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr ((div_le_one b').mpr ku)))
  have z := le_add_of_nonneg_right (a:=f) (mul_nonneg pk.le
    (sub_nonneg.mpr ((div_le_one b').mpr l)))
  exact adjust_fee h miss sub pk u z (sharp hs h.pw ht sub pk (size h ht sc sb) ku on i h.gr.1)
end Projected
end
end Game617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
open Game617
structure Book (G : Web V) (Y C J : Finset V) (w l g : V → ℝ)
    (δ θ a : ℝ) (D : Arcs V W) : Prop where
  valid : D.Valid G Y w δ
  sub : C ⊆ Y
  sub' : J ⊆ C
  cl : Full G C
  side : ∀ e ∈ D.E, D.fst e ∉ C
  heavy : ∀ e ∈ D.E, D.snd e ∉ C →
    load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e)
  test : ∀ v : V → ℝ, (∀ i ∈ C, v i = 0) →
    (∑ e ∈ D.E, D.wt e*(D.cost v e)^2) ≤ ∑ i ∈ Y, w i*(v i)^2
  positive : Nonneg Y g
  large : ∀ i ∈ Y\J, θ ≤ 2*g i+l i
  allocated : (∑ i ∈ C, w i*g i) ≤ a
  value : (∑ i ∈ Y\C, w i*g i) + a ≤ D.total - ∑ i ∈ Y, D.pay i*l i
  rough : ∀ i ∈ Y, ∀ H ⊆ C, (∀ j ∈ H, ¬ G.link i j) →
    ∀ κ : ℝ, 0 < κ →
      (∑ j ∈ H, w j*(1-l i-l j)) ≤ ((∑ j ∈ H, w j)+κ)*(g i + a/κ)
  sharp : ∀ i ∈ Y, ∀ H ⊆ J, (∀ j ∈ H, ¬ G.link i j) →
    ∀ κ b : ℝ, 0 < κ → κ ≤ b → (∑ i ∈ C, w i) ≤ b → 1-δ ≤ b →
      (∑ j ∈ H, w j*(1-l i-l j)) ≤ denom b κ (∑ j ∈ H, w j)*(g i + a/κ)
  pair : ∀ i ∈ Y, ∀ j ∈ Y, ¬G.link i j → ∀ b : ℝ, 0 < b →
    1-l i-l j ≤ (1+b)*g i+(1+1/b)*g j
namespace Desk
def market (G : Web V) (Y : Finset V) := (Y ×ˢ Y).filter fun e => ¬ G.link e.1 e.2
def stocked (Y : Finset V) (w : V → ℝ) := fun i => if i ∈ Y then w i else 1
def rows (C : Finset V) (p : V → ℝ) (e : V × V) :=
  e.1 ∈ C ∨ (e.2 ∉ C ∧ p e.2 < p e.1)
def select (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ) :
    Arcs V (V × V) where
  E := (market G Y).filter (fun e => 0 < u e)
  fst := fun e => if rows C p e then e.2 else e.1
  snd := fun e => if rows C p e then e.1 else e.2
  wt := u
variable {u : V × V → ℝ} {i j : V} {θ : ℝ} {J : Finset V}
lemma mem {e : V × V} : e ∈ market G Y ↔ e.1 ∈ Y ∧ e.2 ∈ Y ∧ ¬ G.link e.1 e.2 := by
  simp [market,and_assoc]
lemma ready (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ) :
    (select G Y C u p).Ready G Y := by
  refine ⟨fun e he => (mem_filter.mp he).2,?_,?_,?_⟩
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split <;> assumption
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split <;> assumption
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split
    · exact mt G.sym a
    · exact a
lemma cost (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p x : V → ℝ) (e : V × V) :
    (select G Y C u p).cost x e = x e.1 + x e.2 := by
  simp only [Arcs.cost,select]
  split
  · exact add_comm ..
  · rfl
lemma funded (nn : Nonneg (market G Y) u) (C : Finset V) (p : V → ℝ) (f : V × V → ℝ) :
    ∑ e ∈ (select G Y C u p).E, f e*u e = ∑ e ∈ market G Y, f e*u e := by
  apply sum_subset (filter_subset ..)
  intro e he a
  have zero := le_antisymm (le_of_not_gt (fun pos => a (mem_filter.mpr ⟨he,pos⟩))) (nn _ he)
  rw [zero,mul_zero]
lemma pay_eq (_nn : Nonneg (market G Y) u) (C : Finset V) (p q : V → ℝ) :
    (select G Y C u p).pay = (select G Y C u q).pay := by
  have g (x : V → ℝ) :
      ∑ i ∈ Y, (select G Y C u p).pay i*x i =
      ∑ i ∈ Y, (select G Y C u q).pay i*x i := by
    rw [Arcs.pay,Arcs.pay,(ready ..).integrate,(ready ..).integrate]
    simp only [cost]
    exact sum_congr rfl fun _ _ => rfl
  funext i
  by_cases h : i ∈ Y
  · simpa [h] using g (fun j => if i=j then 1 else 0)
  · rw [(ready ..).out h,(ready ..).out h]
lemma side (cl : Full G C) {e : V × V} (he : e ∈ (select G Y C u p).E) :
    (select G Y C u p).fst e ∉ C := by
  obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
  simp only [select]
  by_cases h : rows C p e
  · rw [if_pos h]
    rcases h with h|h
    · exact fun m => a (cl _ h _ m)
    · exact h.1
  · rw [if_neg h]; exact (not_or.mp h).1
def priority (G : Web V) (Y C : Finset V) (u : V × V → ℝ) :=
  load G Y (select G Y C u 0).pay
lemma heavy (nn : Nonneg (market G Y) u) (C : Finset V)
    (e : V × V) :
    let D := select G Y C u (priority G Y C u)
    D.snd e ∉ C → load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e) := by
  intro D
  have h : load G Y D.pay = priority G Y C u := by
    unfold D priority
    rw [pay_eq nn C _ 0]
  rw [h]
  simp only [D,select]
  by_cases b : rows C (priority G Y C u) e
  · rw [if_pos b,if_pos b]
    unfold rows at b
    intro a
    exact ((b.resolve_left a).2).le
  · rw [if_neg b,if_neg b]
    unfold rows at b
    intro a
    exact le_of_not_gt (fun h => b (.inr ⟨a,h⟩))
lemma stocked_here {i : V} (h : i ∈ Y) (w : V → ℝ) : stocked Y w i = w i :=
  if_pos h
lemma integrate (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ)
    (v : V × V → ℝ) (x : V → ℝ) :
    (∑ i ∈ Y, (select G Y C u p).both v i*x i) =
       ∑ e ∈ (select G Y C u p).E, v e*(x e.1+x e.2) := by
  simp only [(ready ..).integrate,cost]
lemma payoff (nn : Nonneg (market G Y) u) (C : Finset V) (p l : V → ℝ) :
    (∑ e ∈ market G Y, Tester.price (stocked Y l) e*u e) =
    (select G Y C u p).total - ∑ i ∈ Y, (select G Y C u p).pay i*l i := by
  rw [← funded nn C p,Arcs.pay,integrate,Arcs.total,← sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨a,b,k⟩ := mem.mp (mem_filter.mp he).1
  rw [Tester.price,stocked_here a,stocked_here b]
  change _ = u e - u e*(l e.1+l e.2)
  ring
variable [Fintype V]
variable {Q : Moment V} {c : V → ℝ} {hs : 0 < 1-δ}
structure Play (G : Web V) (Y C J : Finset V) (w l : V → ℝ) (hs : 0 < 1-δ) (θ : ℝ)
    (u : V × V → ℝ) (c t : V → ℝ) (Q : Moment V) : Prop where
  game : (Projected.testing hs (stocked Y w)).Equil (market G Y) (stocked Y w)
    (stocked Y l) θ u c t Q
  level : θ < 1/2
  sup : C = Y.filter (fun i => 0 < t i)
  top : J = Y.filter (fun i => t i = 1)
namespace Play
variable (h : Play G Y C J w l hs θ u c t Q)
include h
lemma sub : C ⊆ Y := h.sup.symm ▸ filter_subset ..
lemma top_sub : J ⊆ C := by
  rw [h.sup,h.top]
  exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (mem_filter.mp hi).2.symm ▸ zero_lt_one⟩
lemma nonneg : Nonneg (market G Y) u := fun e _ => h.game.box.1 e
lemma full : Full G C := by
  rw [h.sup]
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨d,e⟩ := mem_filter.mp hj
  by_contra f
  exact Projected.clear h.game h.level b e (mem.mpr ⟨a,d,f⟩)
lemma focus : Projected.focused C t := by
  intro i hi
  apply le_antisymm _ (h.game.cube.1 i)
  apply le_of_not_gt
  intro e
  by_cases y : i ∈ Y
  · exact hi (by rw [h.sup]; exact mem_filter.mpr ⟨y,e⟩)
  obtain ⟨j,u,_,_,a⟩ := (h.game.threshold i).1 e
  rw [← u,stocked,if_neg y] at a
  linarith only [a,h.level,h.game.fe.1 j,Projected.diag_pos hs (stocked Y w) t h.game.gr.1 j]
lemma pay (p : V → ℝ) (i : V) (hi : i ∈ Y) : (select G Y C u p).pay i ≤ w i := by
  let v := fun j => if i=j then (1:ℝ) else 0
  have n (j : V) : 0 ≤ v j := by unfold v; split <;> norm_num
  have a := h.game.charge n
  have eq : (∑ e ∈ market G Y, u e*(v e.1+v e.2)) =
     ∑ j ∈ Y, (select G Y C u p).pay j*v j := by
    rw [Arcs.pay,integrate]
    change _ = ∑ e ∈ (select G Y C u p).E, u e*(v e.1+v e.2)
    simp only [mul_comm (u _)]
    exact (funded h.nonneg C p (fun e => v e.1+v e.2)).symm
  rw [eq] at a
  simpa [Game617.spend,v,hi,stocked] using a
lemma test (p v : V → ℝ) (off : ∀ i ∈ C, v i = 0) :
    (∑ e ∈ (select G Y C u p).E, (select G Y C u p).wt e*((select G Y C u p).cost v e)^2)
      ≤ ∑ i ∈ Y, w i*(v i)^2 := by
  let x := fun i => if i ∈ Y then v i else 0
  have dis (i : V) : t i = 0 ∨ x i = 0 := by
    by_cases e : i ∈ C
    · right; simp [x,h.sub e,off i e]
    · exact .inl (h.focus _ e)
  have a := Projected.outside_test h.game x dis
  have r : Projected.square (stocked Y w) x = ∑ i ∈ Y, w i * (v i)^2 := by
    unfold Projected.square
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [x,hi])]
    exact sum_congr rfl fun i hi => by simp [stocked,x,hi]
  rw [r] at a
  apply le_trans _ a
  simp only [cost]
  have b := funded h.nonneg C p (fun e => (x e.1+x e.2)^2)
  apply le_of_eq
  simp only [mul_comm (u _)]
  rw [← b]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
  change u e * _ = _
  simp only [x,if_pos l,if_pos r,mul_comm (u e)]
lemma primal (p : V → ℝ) (v : V × V → ℝ) :
    let D := select G Y C u p
    normCost Y w (D.both v) - (∑ i ∈ Y, D.both v i*t i)^2/
      Projected.width (1-δ) (stocked Y w) t ≤ normCost D.E D.wt v := by
  intro D
  let z := fun e => if e ∈ D.E then v e else 0
  let b := D.both v
  have bz (i : V) (out : i ∉ Y) : b i = 0 :=
    (ready G Y C u p).no_load ((ready G Y C u p).out out) _
  have e (x : V → ℝ) :
      (∑ i, b i*x i) = ∑ e ∈ market G Y, z e*(x e.1+x e.2) := by
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [bz i hi])]
    unfold b D
    rw [integrate]
    simp only [z,D,select,ite_mul,zero_mul]
    rw [sum_filter]
    exact sum_congr rfl fun e he => by simp [he]
  have z0 (e : V × V) (he : e ∈ market G Y) (hu : u e = 0) : z e = 0 := by
    simp [z,D,select,hu]
  have t₁ : (∑ i, (b i)^2/stocked Y w i) = normCost Y w b := by
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [bz i hi])]
    exact sum_congr rfl fun i hi => by rw [stocked_here hi]
  have t₂ : (∑ i, b i*t i) = (∑ i ∈ Y, b i*t i) :=
    (sum_subset (subset_univ Y) (fun i _ hi => by rw [bz i hi,zero_mul])).symm
  have t₃ : (∑ e ∈ market G Y, (z e)^2/u e) = normCost D.E D.wt v := by
    rw [← sum_subset (show D.E ⊆ market G Y from filter_subset ..)
      (fun e _ hi => by simp [z,hi])]
    exact sum_congr rfl fun i hi => by rw [show z i = v i from if_pos hi]; rfl
  have m := Projected.primal h.game b e z0
  rw [t₁,t₂,t₃] at m
  exact m
lemma valid (p : V → ℝ) : (select G Y C u p).Valid G Y w δ := by
  let D := select G Y C u p
  have hD : D.Ready G Y := ready ..
  refine ⟨hD,h.pay p,?_⟩
  intro v nv
  let s := gather D.E D.snd v
  have ns : Nonneg Y s := fun i _ => gather_nn D.snd nv i
  have nn : 0 ≤ ∑ i ∈ Y, D.both v i * t i :=
    sum_nonneg fun i _ => mul_nonneg (Arcs.both_nn nv _) (h.game.cube.1 _)
  have bound : (∑ i ∈ Y, D.both v i * t i) ≤ ∑ i ∈ C, s i := by
    rw [← sum_sdiff h.sub]
    rw [sum_eq_zero (s:=Y\C) (fun i hi => by rw [h.focus i (mem_sdiff.mp hi).2,mul_zero]),zero_add]
    refine sum_le_sum fun i hi => ?_
    have g : gather D.E D.fst v i = 0 := by
      exact sum_eq_zero fun e he => if_neg (fun (eq : D.fst e = i) => side (p:=p) (u:=u) h.full he (eq.symm ▸ hi))
    rw [Arcs.both,Pi.add_apply,g,zero_add]
    exact mul_le_of_le_one_right (ns i (h.sub hi)) (h.game.cube.2 _)
  have ineq : (∑ i ∈ Y, D.both v i*t i)^2 ≤ sq G Y s := by
    apply (pow_le_pow_left₀ nn bound 2).trans
    rw [sq_split G h.sub,sq_full h.full]
    exact le_add_of_nonneg_left (add_nonneg (rect_nn G (ns.mono sdiff_subset)
      (ns.mono sdiff_subset)) (mul_nonneg (by norm_num)
        (rect_nn G (ns.mono h.sub) (ns.mono sdiff_subset))))
  have part : (1-δ)*((∑ i ∈ Y, D.both v i*t i)^2/Projected.width (1-δ) (stocked Y w) t)
      ≤ sq G Y s := by
    apply le_trans _ ineq
    rw [← mul_div_assoc,div_le_iff₀ (Projected.positive hs _ _),mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _)
  change (1-δ)*normCost Y w (D.both v) ≤ (1-δ)*normCost D.E D.wt v + sq G Y s
  have q := h.primal p v
  dsimp only at q
  unfold D at *
  linarith only [part,mul_le_mul_of_nonneg_left q hs.le]
lemma pair (hi : i ∈ Y) (hj : j ∈ Y) (miss : ¬G.link i j) (b : ℝ) (pb : 0 < b) :
    let g := Projected.norm hs (stocked Y w) t c Q
    1-l i-l j ≤ (1+b)*g i + (1+1/b)*g j := by
  intro g
  let S := Projected.testing hs (stocked Y w)
  have u : S.pair t (i,j) Q ≤ (1+b)*S.diag t i Q + (1+1/b)*S.diag t j Q := by
    apply sub_nonneg.mp
    apply h.game.gr.1.check (fun Q =>
      (1+b)*S.diag t i Q + (1+1/b)*S.diag t j Q-S.pair t (i,j) Q)
    · intro A B a d
      dsimp only [S]
      rw [Projected.diag_linear hs _ t i,Projected.diag_linear hs _ t j,
        (Projected.testing hs _).lin t (i,j)]
      ring
    intro x
    simp only [S,Projected.pair_on,Projected.diag_on]
    field_simp
    linarith only [sq_nonneg (b*Projected.adjust (1-δ) (stocked Y w) t x i -
      Projected.adjust (1-δ) (stocked Y w) t x j)]
  have v := h.game.bounds (i,j) (mem.mpr ⟨hi,hj,miss⟩)
  simp only [Tester.price,stocked_here hi,stocked_here hj] at v
  unfold g Projected.norm
  unfold S at u
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [v,u,mul_nonneg pb.le (h.game.fe.1 i),
    mul_nonneg (inv_pos.mpr pb).le (h.game.fe.1 j)]
lemma book :
    Book G Y C J w l (Projected.norm hs (stocked Y w) t c Q) δ θ
      (Projected.budget (stocked Y w) c C Q) (select G Y C u (priority G Y C u)) := by
  let g := Projected.norm hs (stocked Y w) t c Q
  have eq (H : Finset V) (s : H ⊆ Y) (x : V → ℝ) :
      ∑ i ∈ H, stocked Y w i*x i = ∑ i ∈ H, w i*x i :=
    sum_congr rfl fun i hi => by rw [stocked_here (s hi)]
  have sz (H : Finset V) (s : H ⊆ Y) : ∑ i ∈ H, stocked Y w i = ∑ i ∈ H, w i :=
    sum_congr rfl fun i hi => stocked_here (s hi) _
  have same (H : Finset V) (s : H ⊆ Y) (i : V) (hi : i ∈ Y) :
      (∑ j ∈ H, stocked Y w j * Tester.price (stocked Y l) (i,j)) =
        ∑ j ∈ H, w j*(1-l i-l j) :=
    sum_congr rfl fun j hj => by simp only [Tester.price,stocked_here hi,stocked_here (s hj)]
  refine ⟨h.valid _,h.sub,h.top_sub,h.full,fun e he => side h.full he,fun e _ => heavy h.nonneg C e,
    h.test _,fun i _ => Projected.norm_nn h.game i,?_,?_,?_,?_,?_,fun i hi j hj => h.pair hi hj⟩
  · intro i hi
    have ti : t i < 1 := by
      apply lt_of_le_of_ne (h.game.cube.2 i)
      intro top
      exact (mem_sdiff.mp hi).2 (by rw [h.top]; exact mem_filter.mpr ⟨(mem_sdiff.mp hi).1,top⟩)
    have r := Projected.low h.game ti
    rwa [stocked_here (mem_sdiff.mp hi).1] at r
  · rw [← eq C h.sub]; exact Projected.used h.game h.focus
  · rw [← eq (Y\C) sdiff_subset,← payoff h.nonneg]
    exact Projected.expense h.game h.focus (disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2)
  · intro i hi H sub miss κ pk
    have m : ∀ j ∈ H, (i,j) ∈ market G Y :=
      fun j hj => mem.mpr ⟨hi,h.sub (sub hj),miss j hj⟩
    have r := Projected.rough_price h.game h.focus m sub pk
    rwa [same _ (sub.trans h.sub) i hi,sz _ (sub.trans h.sub)] at r
  · intro i hi H sub miss κ b pk ku ge ub
    have s := sub.trans h.top_sub
    have m : ∀ j ∈ H, (i,j) ∈ market G Y :=
      fun j hj => mem.mpr ⟨hi,h.sub (s hj),miss j hj⟩
    have on (j : V) (hj : j ∈ H) : t j=1 := by
      have a := sub hj
      rw [h.top] at a
      exact (mem_filter.mp a).2
    rw [← sz _ h.sub] at ge
    have r := Projected.sharp_price h.game h.focus m s pk ku ge ub on
    dsimp only at r
    rw [same _ (s.trans h.sub) i hi,sz _ (s.trans h.sub)] at r
    exact r
end Play
end Desk
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Arcs
def ordered (D : Arcs V W) (G : Web V) (R : W → W → Prop) : Web (V ⊕ W) where
  link
    | .inl x, .inl y => G.link x y
    | .inl x, .inr i => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inl x => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inr j => G.link (D.fst i) (D.fst j) ∨ (R j i ∧ G.link (D.fst i) (D.snd j)) ∨
        (R i j ∧ G.link (D.snd i) (D.fst j))
  diag x := by cases x with
    | inl a => exact G.diag a
    | inr i => exact Or.inl (G.diag _)
  sym := by
    intro x y h
    cases x <;> cases y
    · exact G.sym h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl (G.sym h)
      · exact .inr (.inr ⟨h.1,G.sym h.2⟩)
      · exact .inr (.inl ⟨h.1,G.sym h.2⟩)
def Early (R : W → W → Prop) := ∀ S : Finset W, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, R i j
variable {R : W → W → Prop}
lemma Ready.ordered_cap (early : Early R) (h : D.Ready G (row G X x)) (hx : x ∈ X)
    (cap : Cap G X (a+1)) :
    Cap (D.ordered G R) ((X \ row G X x).disjSum D.E) a := by
  intro I sub ind
  let Y := row G X x
  have sy : Y ⊆ X := row_sub ..
  have lf (v : V) (hv : v ∈ I.toLeft) : v ∈ X \ Y :=
    inl_mem_disjSum.mp (sub (mem_toLeft.mp hv))
  have rt (e : W) (he : e ∈ I.toRight) : e ∈ D.E :=
    inr_mem_disjSum.mp (sub (mem_toRight.mp he))
  have avoid (i : W) (hi : i ∈ I.toRight) (v : V) (hv : v ∈ I.toLeft) :
      ¬ G.link (D.fst i) v ∧ ¬ G.link (D.snd i) v :=
    not_or.mp (ind _ (mem_toRight.mp hi) _ (mem_toLeft.mp hv) (by simp))
  have both (i : W) (hi : i ∈ I.toRight) (j : W) (hj : j ∈ I.toRight)
      (ne : i ≠ j) : ¬G.link (D.fst i) (D.fst j) ∧ (R i j → ¬G.link (D.snd i) (D.fst j)) := by
    have t := ind _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (by simp [ne])
    exact ⟨fun e => t (.inl e),fun r e => t (.inr (.inr ⟨r,e⟩))⟩
  have inj : Set.InjOn D.fst (I.toRight : Set W) := by
    intro i hi j hj eq
    by_contra ne
    exact (both i hi j hj ne).1 (by rw [eq]; exact G.diag _)
  let F := I.toRight.image D.fst
  have ss : F ⊆ Y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h.left e (rt e he)
  let J := I.toLeft ∪ F
  have dis : Disjoint I.toLeft F := disjoint_left.mpr fun v hv hm =>
    (mem_sdiff.mp (lf v hv)).2 (ss hm)
  have size : J.card = I.card := by
    rw [show J = _ from rfl,card_union_of_disjoint dis,show F = _ from rfl,
      card_image_of_injOn inj,card_toLeft_add_card_toRight]
  have sj : J ⊆ X := union_subset (fun v hv => (mem_sdiff.mp (lf v hv)).1) (ss.trans sy)
  have extra : ∃ y ∈ Y, ∀ v ∈ J, ¬G.link y v := by
    by_cases ne : I.toRight.Nonempty
    · obtain ⟨e,he,first⟩ := early _ ne
      refine ⟨D.snd e,h.right _ (rt e he),?_⟩
      intro v hv
      rcases mem_union.mp hv with m|m
      · exact (avoid _ he _ m).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      by_cases eq : e=i
      · subst i; exact mt G.sym (h.gap _ (rt e he))
      · exact (both e he i hi eq).2 (first _ hi)
    · refine ⟨x,row_mem G hx,fun v hv => ?_⟩
      rcases mem_union.mp hv with m|m
      · have e := mem_sdiff.mp (lf v m)
        exact fun t => e.2 (mem_filter.mpr ⟨e.1,t⟩)
      obtain ⟨i,hi,_⟩ := mem_image.mp m
      exact (ne ⟨i,hi⟩).elim
  obtain ⟨y,hy,plus⟩ := extra
  have absent : y ∉ J := fun m => plus y m (G.diag _)
  have bill := cap (insert y J) (insert_subset_iff.mpr ⟨sy hy,sj⟩)
  rw [card_insert_of_notMem absent,size] at bill
  apply Nat.le_of_succ_le_succ
  apply bill
  intro p hp q hq ne
  rcases mem_insert.mp hp with rfl|p'
  · exact plus _ ((mem_insert.mp hq).resolve_left ne.symm)
  rcases mem_insert.mp hq with rfl|q'
  · exact mt G.sym (plus _ p')
  rcases mem_union.mp p' with pp|pp <;> rcases mem_union.mp q' with qq|qq
  · exact ind _ (mem_toLeft.mp pp) _ (mem_toLeft.mp qq) (by simp [ne])
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    exact mt G.sym (avoid _ hj _ pp).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (avoid _ hi _ qq).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (both i hi j hj (fun e => ne (congrArg D.fst e))).1
def inside (D : Arcs V W) (G : Web V) (R : W → W → Prop) (u : W → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ D.E, u i * u j * (D.ordered G R).hit (.inr i) (.inr j)
lemma ordered_sq (R : W → W → Prop) (D : Arcs V W) (G : Web V) (Z : Finset V) (f : V ⊕ W → ℝ) :
    sq (D.ordered G R) (Z.disjSum D.E) f =
      sq G Z (f ∘ Sum.inl) + 2 * D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) +
        D.inside G R (f ∘ Sum.inr) := by
  simp only [sq,rect,sum_disjSum,sum_add_distrib,Function.comp_apply]
  have h : ∑ i ∈ Z, ∑ j ∈ D.E,
      f (.inl i) * f (.inr j) * (D.ordered G R).hit (.inl i) (.inr j) =
      D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_comm (f _),(D.ordered G R).flip]
    rfl
  rw [h]
  unfold inside cross
  have b (x y : V) : (D.ordered G R).hit (.inl x) (.inl y) = G.hit x y := rfl
  have j (x : W) (y : V) : (D.ordered G R).hit (.inr x) (.inl y) =
      (D.attach G).hit (.inr x) (.inl y) := rfl
  simp only [b,j,Function.comp_apply]
  ring
lemma ordered_hit_le (D : Arcs V W) (G : Web V) (R : W → W → Prop) (x y : V ⊕ W) :
    (D.ordered G R).hit x y ≤ (D.attach G).hit x y := by
  by_cases h : (D.ordered G R).link x y
  · rw [Web.on h]; apply le_of_eq; symm; apply Web.on
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl h
      · exact .inr (.inl h.2)
      · exact .inr (.inr h.2)
  rw [Web.off h]
  exact Web.nn ..
lemma ordered_le (D : Arcs V W) (G : Web V) (R : W → W → Prop)
    {S : Finset (V ⊕ W)} {v : V ⊕ W → ℝ} (nn : Nonneg S v) :
    sq (D.ordered G R) S v ≤ sq (D.attach G) S v :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (D.ordered_hit_le G R i j) (mul_nonneg (nn _ hi) (nn _ hj))
lemma Valid.ordered_step (h : D.Valid G (row G X x) w δ)
    (s : System G X w l δ (a+1)) (hx : x ∈ X) (early : Early R) :
    System (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) δ a := by
  have p := h.step s hx
  exact ⟨p.pos,p.len,h.ordered_cap early hx s.cap,
    fun v nv => (D.ordered_le G R nv).trans (p.pal _ nv)⟩
lemma pair_count (D : Arcs V W) (G : Web V) {i j : W}
    (a : ¬R j i) :
    (D.ordered G R).hit (.inr i) (.inr j) ≤
      G.hit (D.fst i) (D.fst j) + G.hit (D.snd i) (D.fst j) := by
  have l := G.nn (D.fst i) (D.fst j)
  have r := G.nn (D.snd i) (D.fst j)
  by_cases e : (D.ordered G R).link (.inr i) (.inr j)
  · rw [Web.on e]
    rcases e with e|e|e
    · rw [Web.on e]; linarith
    · exact (a e.1).elim
    · rw [Web.on e.2]; linarith
  rw [Web.off e]
  exact add_nonneg l r
lemma inside_pair [LinearOrder W] (D : Arcs V W) (G : Web V) (i j : W) :
    (D.ordered G (· ≤ ·)).hit (.inr i) (.inr j) +
    (D.ordered G (· ≥ ·)).hit (.inr i) (.inr j) ≤
      2*G.hit (D.fst i) (D.fst j) + G.hit (D.fst i) (D.snd j) +
      G.hit (D.snd i) (D.fst j) := by
  rcases lt_trichotomy i j with l|e|l
  · have a := D.pair_count (R:=(· ≤ ·)) (i:=i) (j:=j) G l.not_ge
    have b := D.pair_count (R:=(· ≥ ·)) (i:=j) (j:=i) G l.not_ge
    rw [Web.flip,G.flip (D.fst j),G.flip (D.snd j)] at b
    linarith
  · subst j; simp only [Web.self]; linarith only [G.nn (D.fst i) (D.snd i),G.nn (D.snd i) (D.fst i)]
  · have a := D.pair_count (R:=(· ≥ ·)) (i:=i) (j:=j) G l.not_ge
    have b := D.pair_count (R:=(· ≤ ·)) (i:=j) (j:=i) G l.not_ge
    rw [Web.flip,G.flip (D.fst j),G.flip (D.snd j)] at b
    linarith
lemma Ready.average [LinearOrder W] (h : D.Ready G Y) :
    D.inside G (· ≤ ·) D.wt + D.inside G (· ≥ ·) D.wt ≤
    2*(sq G Y D.pay - rect G Y Y (gather D.E D.snd D.wt) D.pay) := by
  let p := gather D.E D.fst D.wt
  let s := gather D.E D.snd D.wt
  have red : 2*(sq G Y D.pay - rect G Y Y s D.pay) =
      2*rect G Y Y p p + rect G Y Y p s + rect G Y Y s p := by
    change 2*(rect G Y Y (p+s) D.pay - _) = _
    rw [rect_add,show D.pay = p+s from rfl,rect_sym G Y Y p (p+s),rect_add,rect_sym G Y Y s p]
    ring
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f D.wt) (gather D.E g D.wt) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, D.wt e * D.wt j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  unfold s p at red
  rw [red,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [inside,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have t := mul_le_mul_of_nonneg_left (D.inside_pair G i j)
    (mul_nonneg (h.pos.nn i hi) (h.pos.nn j hj))
  linarith only [t]
lemma Ready.save_order [Fintype W] (h : D.Ready G Y) :
    ∃ R, Early R ∧ D.inside G R D.wt + rect G Y Y (gather D.E D.snd D.wt) D.pay ≤
      sq G Y D.pay := by
  let : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have pair := h.average
  by_cases e : D.inside G (· ≤ ·) D.wt ≤ D.inside G (· ≥ ·) D.wt
  · exact ⟨(· ≤ ·),fun S n => ⟨S.min' n,min'_mem _ _,fun _ m => min'_le _ _ m⟩,by linarith⟩
  exact ⟨(· ≥ ·),fun S n => ⟨S.max' n,max'_mem _ _,fun _ m => le_max' _ _ m⟩,by linarith⟩
def margin (D : Arcs V W) (Y : Finset V) (w f : V → ℝ) :=
  ∑ i ∈ Y, (w i-D.pay i)*f i
def surplus (G : Web V) (X : Finset V) (w : V → ℝ) (z : ℝ) :=
  fun i => load G X w i - (1+z)
def gone (G : Web V) (Y : Finset V) (v : V → ℝ) := (∑ i ∈ Y, v i)^2 - sq G Y v
def returned (D : Arcs V W) (G : Web V) (Y : Finset V) :=
  rect G Y Y (gather D.E D.snd D.wt) D.pay
lemma Valid.ordered_drop (h : D.Valid G Y w δ) (sub : Y ⊆ X)
    (nw : Nonneg X w) (a : ℕ)
    {z : ℝ} (n : (∑ i ∈ Y, w i) = 1+z)
    (save : D.inside G R D.wt + D.returned G Y ≤ sq G Y D.pay) :
    energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
      2*D.total + z^2 - 4*D.total^2 + D.returned G Y + gone G Y (w-D.pay) +
      2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  let t := w-D.pay
  have nt : (∑ i ∈ Y, t i) = (1+z)-2*D.total := by
    simp only [t,Pi.sub_apply,sum_sub_distrib,h.paid,n]
  have m : (1+z-2*D.total)*(1+z)+D.margin Y w (surplus G X w z) = rect G Y X t w := by
    rw [← nt,rect_load,sum_mul,margin,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by simp only [surplus,t,Pi.sub_apply]; ring
  rw [rect_right G sub] at m
  have e : rect G Y Y t w = rect G Y Y t t + rect G Y Y t D.pay := by
    rw [rect_sym,rect_sym G Y Y t D.pay]
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have d : rect G Y (X\Y) w w = rect G Y (X\Y) t w +
      rect G Y (X\Y) D.pay w := by
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have v := sq_add G Y t D.pay
  rw [show t + D.pay = w from sub_add_cancel ..] at v
  have k : gone G Y (w-D.pay) = ((1+z)-2*D.total)^2 - sq G Y t := by rw [← nt]; rfl
  have p := h.cross_le h.pos.nn (nw.mono (sdiff_subset (t:=Y)))
  unfold energy
  rw [ordered_sq,new_total D sub,n,sq_split G sub,Nat.cast_add,Nat.cast_one]
  have c : D.newW w ∘ Sum.inl = w := rfl
  have l : D.newW w ∘ Sum.inr = D.wt := rfl
  rw [c,l]
  change D.cross G (X\Y) D.wt w ≤ rect G Y (X\Y) D.pay w at p
  change rect G Y Y t w = sq G Y t + rect G Y Y t D.pay at e
  linarith only [e,m,d,v,k,p,save]
structure Pattern (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (δ : ℝ) : Prop
    extends D.Valid G Y w δ where
  sub : C ⊆ Y
  cl : Full G C
  side : ∀ e ∈ D.E, D.fst e ∉ C
  heavy : ∀ e ∈ D.E, D.snd e ∉ C →
    load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e)
  outer : ∀ v : V → ℝ, (∀ i ∈ C, v i = 0) →
    (∑ e ∈ D.E, D.wt e*(D.cost v e)^2) ≤ ∑ i ∈ Y, w i*(v i)^2
lemma Pattern.of_book (h : Book G Y C J w l g δ θ A₀ D) : D.Pattern G Y C w δ :=
  ⟨h.valid,h.sub,h.cl,h.side,h.heavy,h.test⟩
lemma Valid.margin_nn (h : D.Valid G Y w δ) (nf : Nonneg Y f) : 0 ≤ D.margin Y w f :=
  sum_nonneg fun _ hi => mul_nonneg (h.residual _ hi) (nf _ hi)
lemma Pattern.scale (h : D.Pattern G Y C w δ) (d : δ ≤ 1)
    {s : ℝ} (ps : 0 < s) (us : s ≤ 1) : (D.scale s).Pattern G Y C w δ := by
  refine ⟨h.scale_of d ps us,h.sub,h.cl,h.side,?_,?_⟩
  · intro e he hs
    have a (i : V) : load G Y (D.scale s).pay i = s*load G Y D.pay i := by
      simp only [load,scale_pay,mul_sum,mul_assoc]
    rw [a,a]
    exact mul_le_mul_of_nonneg_left (h.heavy e he hs) ps.le
  · intro v on
    apply le_trans _ (h.outer v on)
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (h.pos.nn _ hi) us) (sq_nonneg _)
lemma Pattern.thin (h : D.Pattern G Y C w δ) (d : δ ≤ 1) {q : ℝ} (p : 0 < q)
    (u : q ≤ D.total) :
    ∃ E : Arcs V W, E.Pattern G Y C w δ ∧ E.total = q ∧
      ∀ f, Nonneg Y f → D.margin Y w f ≤ E.margin Y w f := by
  have dz := p.trans_le u
  have g := (div_le_one dz).mpr u
  refine ⟨D.scale (q/D.total),h.scale d (div_pos p dz) g,?_,?_⟩
  · rw [scale_total,div_mul_cancel₀ _ dz.ne']
  intro f nf
  refine sum_le_sum fun i hi => ?_
  rw [scale_pay]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_of_le_one_left (h.pay_nn _) g) _) (nf _ hi)
def away (D : Arcs V W) (C : Finset V) (e : W) :=
  if D.snd e ∈ C then 0 else D.wt e
def innerMass (D : Arcs V W) (C : Finset V) := ∑ e ∈ D.E, D.away C e
def inLoad (D : Arcs V W) (C : Finset V) := D.both (D.away C)
lemma Ready.away_bounds (h : D.Ready G Y) (C : Finset V) :
    Nonneg D.E (D.away C) ∧ ∀ e ∈ D.E, D.away C e ≤ D.wt e := by
  constructor <;> intro e he <;> unfold away <;> split
  · exact le_rfl
  · exact h.pos.nn e he
  · exact h.pos.nn e he
  · exact le_rfl
lemma Ready.inner_bounds (h : D.Ready G Y) (C : Finset V) :
    0 ≤ D.innerMass C ∧ D.innerMass C ≤ D.total :=
  ⟨(h.away_bounds C).1.sum,sum_le_sum (h.away_bounds C).2⟩
lemma Ready.in_bounds (h : D.Ready G Y) (C : Finset V) (i : V) :
    0 ≤ D.inLoad C i ∧ D.inLoad C i ≤ D.pay i := by
  obtain ⟨a,b⟩ := h.away_bounds C
  have g (f : W → V) : gather D.E f (D.away C) i ≤ gather D.E f D.wt i := by
    refine sum_le_sum fun e he => ?_
    split
    · exact b _ he
    · exact le_rfl
  exact ⟨both_nn a i,add_le_add (g _) (g _)⟩
lemma Pattern.in_off (h : D.Pattern G Y C w δ) (i : V) (hi : i ∈ C) :
    D.inLoad C i = 0 := by
  unfold inLoad both
  rw [Pi.add_apply]
  have a : gather D.E D.fst (D.away C) i = 0 :=
    sum_eq_zero fun j hj => by simp only [ite_eq_right_iff]; exact fun (e : D.fst j = i) => (h.side _ hj (e.symm ▸ hi)).elim
  have b : gather D.E D.snd (D.away C) i = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · next e => simp [away,e,hi]
    · rfl
  rw [a,b,add_zero]
lemma Pattern.count (h : D.Pattern G Y C w δ) :
    D.total + 3*D.innerMass C ≤ ∑ i ∈ Y\C, w i := by
  let v := fun i => if i ∈ C then (0:ℝ) else 1
  have q := h.outer v (fun i hi => if_pos hi)
  rw [← sum_sdiff h.sub] at q
  have a : ∑ i ∈ C, w i*(v i)^2 = 0 :=
    sum_eq_zero fun i hi => by simp [v,hi]
  have b : ∑ i ∈ Y\C, w i*(v i)^2 = ∑ i ∈ Y\C, w i :=
    sum_congr rfl fun i hi => by simp [v,(mem_sdiff.mp hi).2]
  rw [a,b,add_zero] at q
  apply le_trans _ q
  rw [total,innerMass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold cost away v
  split_ifs with e j
  all_goals first | exact (h.side _ hi ‹_›).elim | norm_num <;> linarith
def unused (D : Arcs V W) (C : Finset V) (w : V → ℝ) (i : V) :=
  min (D.inLoad C i) (w i-D.pay i)
lemma Pattern.unused_nn (h : D.Pattern G Y C w δ) : Nonneg Y (D.unused C w) :=
  fun i hi => le_min (h.in_bounds C i).1 (h.residual i hi)
lemma Pattern.unused_total (h : D.Pattern G Y C w δ) :
    D.innerMass C ≤ ∑ i ∈ Y\C, D.unused C w i := by
  let S := (Y\C).filter (fun i => w i-D.pay i ≤ D.inLoad C i)
  let v := fun i => if i ∈ S then (1:ℝ) else 0
  let u := fun i => 1-v i
  have on (i : V) (hi : i ∈ C) : v i = 0 :=
    if_neg (fun e => (mem_sdiff.mp (mem_filter.mp e).1).2 hi)
  have eq (i : V) (hi : i ∈ Y) : D.unused C w i =
      w i*(v i)^2 - D.pay i*v i + D.inLoad C i*u i := by
    by_cases b : i ∈ C
    · have k := sub_nonneg.mpr (h.le i hi)
      simp [unused,h.in_off i b,min_eq_left k,u,on i b]
    by_cases e : w i-D.pay i ≤ D.inLoad C i
    · have a : i ∈ S := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,b⟩,e⟩
      simp [unused,u,v,a,min_eq_right e]
    · have a : i ∉ S := fun m => e (mem_filter.mp m).2
      simp [unused,u,v,a,min_eq_left (le_of_not_ge e)]
  have y : (∑ i ∈ Y\C, D.unused C w i) = ∑ i ∈ Y, D.unused C w i := by
    rw [← sum_sdiff h.sub]
    have a : (∑ i ∈ C, D.unused C w i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp only [unused,h.in_off i hi,min_eq_left (sub_nonneg.mpr (h.le i (h.sub hi)))]
    rw [a,add_zero]
  rw [y,sum_congr rfl eq,sum_add_distrib,sum_sub_distrib,Arcs.pay,inLoad,h.integrate,h.integrate]
  apply le_trans _ (add_le_add (sub_le_sub (h.outer v on) le_rfl) le_rfl)
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have j : D.cost u i = 2-D.cost v i := by unfold cost u; ring
  rw [j]
  have g : D.cost v i = 0 ∨ D.cost v i = 1 ∨ D.cost v i = 2 := by
    unfold cost v
    split_ifs <;> norm_num
  obtain ⟨n,m⟩ := h.away_bounds C
  rcases g with a|a|a <;> rw [a] <;> linarith only [n i hi,m i hi]
lemma Pattern.in_clique (h : D.Pattern G Y C w δ) :
    ∑ i ∈ C, D.pay i = D.total-D.innerMass C := by
  let v := fun i => if i ∈ C then (1:ℝ) else 0
  have e : ∑ i ∈ Y, D.pay i*v i = ∑ i ∈ C, D.pay i := by
    rw [← sum_sdiff h.sub]
    have a : ∑ i ∈ Y\C, D.pay i*v i = 0 :=
      sum_eq_zero fun i hi => by simp [v,(mem_sdiff.mp hi).2]
    rw [a,zero_add]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← e,pay,h.integrate,total,innerMass,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [cost,v,if_neg (h.side i hi),away]
  split <;> ring
lemma Pattern.collect (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + 1/2*rect G Y Y (D.inLoad C) D.pay ≤ D.returned G Y := by
  have j (i : V) (hi : i ∈ C) : D.total-D.innerMass C ≤ load G Y D.pay i := by
    rw [← h.in_clique]
    calc
      _ = ∑ z ∈ C, D.pay z * G.hit i z :=
        sum_congr rfl fun z hz => by rw [Web.on (h.cl _ hi _ hz),mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h.sub
        fun z _ _ => mul_nonneg (h.pay_nn _) (G.nn _ _)
  rw [returned,rect_load,rect_load,gather_sum h.right,inLoad,h.integrate,
    pow_two,show (D.total-D.innerMass C)*(D.total-D.innerMass C) =
      (∑ e ∈ D.E, (D.wt e-D.away C e)*(D.total-D.innerMass C)) by
        rw [← sum_mul,sum_sub_distrib]; rfl,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : D.snd i ∈ C
  · simp only [away,if_pos e,mul_zero,sub_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (j _ e) (h.pos.nn i hi)
  simp only [away,if_neg e,sub_self,zero_mul,zero_add,cost]
  linarith only [mul_le_mul_of_nonneg_left (h.heavy _ hi e) (h.pos.nn _ hi)]
lemma gone_rows (G : Web V) (Y : Finset V) (v : V → ℝ) :
    gone G Y v = ∑ i ∈ Y, ∑ j ∈ Y, v i*v j*(1-G.hit i j) := by
  simp only [gone, pow_two, sq, rect,mul_sub,mul_one,sum_sub_distrib,← mul_sum,← sum_mul]
lemma gone_mono (G : Web V) (nv : Nonneg Y v) (h : ∀ i ∈ Y, v i ≤ w i) :
    gone G Y v ≤ gone G Y w := by
  rw [gone_rows,gone_rows]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (mul_le_mul (h _ hi) (h _ hj) (nv _ hj)
      ((nv _ hi).trans (h _ hi))) (sub_nonneg.mpr (G.ub _ _))
lemma Pattern.recovery (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + 1/2*D.innerMass C^2 ≤
      D.returned G Y + 1/2*gone G Y (w-D.pay) := by
  have a : D.innerMass C ≤ ∑ i ∈ Y, D.unused C w i :=
    h.unused_total.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i hi _ => h.unused_nn _ hi))
  have b := pow_le_pow_left₀ (h.inner_bounds C).1 a 2
  have e := gone_mono G h.unused_nn (w := w-D.pay) (fun i _ => min_le_right ..)
  have f : sq G Y (D.unused C w) ≤ rect G Y Y (D.inLoad C) D.pay := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (mul_le_mul (min_le_left ..) ((min_le_left ..).trans (h.in_bounds C j).2)
        (h.unused_nn _ hj) (h.in_bounds C i).1) (G.nn _ _)
  unfold gone at *
  linarith only [b,e,f,h.collect]
lemma Pattern.recovery' (h : D.Pattern G Y C w δ) :
    1/3*D.total^2 ≤ D.returned G Y + gone G Y (w-D.pay) := by
  have e : 0 ≤ gone G Y (w-D.pay) :=
    sub_nonneg.mpr (sq_upper G h.residual)
  linarith only [e,h.recovery,sq_nonneg (2*D.total-3*D.innerMass C)]
end Arcs
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
def Box (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → (∀ i ∈ X, v i ≤ w i) →
    sq G X v ≤ (∑ i ∈ X, l i*v i)^2 - 2*(1-δ)*((∑ i ∈ X, l i*v i)-1)
lemma Box.mono (h : Box G X w l δ) (s : ∀ i ∈ X, v i ≤ w i) : Box G X v l δ :=
  fun f nf uf => h f nf (fun i hi => (uf i hi).trans (s _ hi))
namespace Arcs
lemma both_mono (D : Arcs V W) {u v : W → ℝ} (uv : ∀ i ∈ D.E, u i ≤ v i) (i : V) :
    D.both u i ≤ D.both v i := by
  have a (f : W → V) : gather D.E f u i ≤ gather D.E f v i := by
    refine sum_le_sum fun e he => ?_
    split
    · exact uv _ he
    · exact le_rfl
  exact add_le_add (a _) (a _)
lemma Valid.box (h : D.Valid G Y w δ) (pal : Box G X w l δ) (s : Y ⊆ X)
    (R : W → W → Prop) :
    Box (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro f nf uf
  apply le_trans (ordered_le D G R nf)
  let v := f ∘ Sum.inl
  let u := f ∘ Sum.inr
  let g := fun i => if i ∈ Y then D.both u i else v i
  have nv : Nonneg (X\Y) v := fun i hi => nf _ (inl_mem_disjSum.mpr hi)
  have nu : Nonneg D.E u := fun i hi => nf _ (inr_mem_disjSum.mpr hi)
  have g₁ (i : V) (hi : i ∈ X\Y) : g i = v i := if_neg (mem_sdiff.mp hi).2
  have g₂ (i : V) (hi : i ∈ Y) : g i = D.both u i := if_pos hi
  have b := pal g (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ i a]; exact both_nn nu _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact nv _ eq) (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ _ a]; apply le_trans _ (h.le i a); exact both_mono D (fun e he => uf _ (inr_mem_disjSum.mpr he)) _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact uf _ (inl_mem_disjSum.mpr eq))
  rw [sq_split G s,sq,sq,rect_eq_of_agree G g₁ g₁,
    rect_eq_of_agree G g₂ g₂,rect_eq_of_agree G g₂ g₁] at b
  have ll : ∑ x ∈ X, l x * g x = ∑ i ∈ (X\Y).disjSum D.E, D.newL l i * f i := by
    rw [← sum_sdiff s,sum_disjSum]
    congr 1
    · apply sum_congr rfl; intro i hi; rw [g₁ i hi]; rfl
    · calc
        _ = ∑ i ∈ Y, D.both u i * l i :=
          sum_congr rfl fun i hi => by rw [g₂ i hi,mul_comm]
        _ = _ := by rw [h.integrate]; exact sum_congr rfl fun _ _ => mul_comm ..
  rw [ll] at b
  rw [attach_sq]
  have c := h.cross_le nu nv
  have p := h.inside_le nu
  have e : 0 ≤ sq G Y (gather D.E D.snd u) :=
    rect_nn G (fun i _ => gather_nn _ nu i) (fun i _ => gather_nn _ nu i)
  unfold sq at *
  dsimp only [v,u] at *
  linarith only [b,c,p,e]
end Arcs
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Loss
variable {z k A E τ T : ℝ} {i : V} {φ : V → ℝ}
lemma empty (G : Web V) (pw : Positive Y w) (δ : ℝ) :
    (Arcs.empty V).Pattern G Y ∅ w δ := by
  refine ⟨Arcs.empty_valid G pw.nn δ,empty_subset _,by simp [Full],
    by simp [Arcs.empty],by simp [Arcs.empty],?_⟩
  intro v _
  simp only [Arcs.empty,sum_empty]
  exact sum_nonneg fun i hi => mul_nonneg (pw.nn _ hi) (sq_nonneg _)
end Loss
end
end Packet617
end Bounty

namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Upper
variable {q z m : ℝ}
theorem arranged [Fintype W] (h : System G X w l δ (a+1)) (v : D.Pattern G Y C w δ)
    (sub : Y ⊆ X) (n : (∑ i ∈ Y, w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) :
    ∃ R, Arcs.Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        2*D.total+z^2-11/3*D.total^2 ≤ energy G X w (a+1) := by
  obtain ⟨R,er,s⟩ := v.save_order
  have k := v.ordered_drop sub h.pos.nn a n (R:=R) s
  have t : 0 ≤ D.margin Y w (Arcs.surplus G X w z) :=
    v.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  exact ⟨R,er,by linarith only [k,t,v.recovery']⟩
end Upper
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Strong
variable {c k z T Q F b : ℝ} {h s : V → ℝ}
structure Sample (G : Web V) (Y C : Finset V) (w l h : V → ℝ) (c k T : ℝ) : Prop where
  pos : Positive Y w
  len : ∀ i ∈ Y, 1 ≤ l i
  sub : C ⊆ Y
  cl : Full G C
  mass : (∑ i ∈ C, w i) = c
  other : (∑ i ∈ Y\C, w i) = k
  low : Nonneg (Y\C) h
  high : ∀ i ∈ Y\C, h i ≤ 1
  up : lengthCost Y w l ≤ T
def weighted (w h : V → ℝ) (x : V) := w x * h x
def probe (C : Finset V) (w h : V → ℝ) (x : V) :=
  if x ∈ C then w x else weighted w h x
def fee (G : Web V) (Y C : Finset V) (w h : V → ℝ) :=
  ∑ i ∈ Y\C, weighted w h i * holes G C w i
namespace Sample
lemma inside (i : V) (hi : i ∈ C) : probe C w h i = w i := if_pos hi
lemma outside (i : V) (hi : i ∈ Y\C) : probe C w h i = weighted w h i :=
  if_neg (mem_sdiff.mp hi).2
variable (m : Sample G Y C w l h c k T)
include m
lemma wn : Nonneg (Y\C) (weighted w h) :=
  fun i hi => mul_nonneg (m.pos.nn i (mem_sdiff.mp hi).1) (m.low i hi)
lemma pn : Nonneg Y (probe C w h) := by
  intro i hi
  by_cases g : i ∈ C
  · rw [inside _ g]; exact m.pos.nn _ hi
  have t := mem_sdiff.mpr ⟨hi,g⟩
  rw [outside _ t]
  exact m.wn i t
lemma pu (i : V) (hi : i ∈ Y) : probe C w h i ≤ w i := by
  by_cases g : i ∈ C
  · rw [inside _ g]
  have t := mem_sdiff.mpr ⟨hi,g⟩
  rw [outside _ t]
  exact mul_le_of_le_one_right (m.pos.nn i hi) (m.high _ t)
lemma weight : (∑ i ∈ Y, l i * probe C w h i) =
    c + (∑ i ∈ Y\C, weighted w h i) + lengthCost C w l + extra (Y\C) w l h := by
  have a : (∑ i ∈ C, l i * probe C w h i) = c + lengthCost C w l := by
    rw [← m.mass,lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [inside _ hi]; ring
  have b : (∑ i ∈ Y\C, l i * probe C w h i) =
      (∑ i ∈ Y\C, weighted w h i) + extra (Y\C) w l h := by
    rw [extra,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [outside _ hi]; unfold weighted; ring
  rw [← sum_sdiff m.sub,a,b]
  ring
lemma norm : normCost Y w (probe C w h) = c + ∑ i ∈ Y\C, w i*(h i)^2 := by
  rw [normCost,← sum_sdiff m.sub,add_comm,← m.mass]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [inside _ hi]; have := m.pos i (m.sub hi); field_simp
  · refine sum_congr rfl fun i hi => ?_
    rw [outside _ hi]; unfold weighted; have := m.pos i (mem_sdiff.mp hi).1; field_simp
lemma form : sq G Y (probe C w h) =
    sq G (Y\C) (weighted w h) + 2*(c * (∑ i ∈ Y\C, weighted w h i) - fee G Y C w h) + c^2 := by
  rw [sq_split G m.sub,sq_full m.cl,sum_congr rfl (inside (w:=w) (h:=h) (C:=C)),m.mass]
  rw [sq,sq,rect_sym G C,Arcs.rect_eq_of_agree G
      (outside (w:=w) (h:=h) (C:=C) (Y:=Y)) (outside (w:=w) (h:=h) (C:=C) (Y:=Y)),
    Arcs.rect_eq_of_agree G (outside (w:=w) (h:=h) (C:=C) (Y:=Y))
      (inside (w:=w) (h:=h) (C:=C)),rect_load G (Y\C) C,mul_sum _ _ c,fee,← sum_sub_distrib]
  congr 3
  refine sum_congr rfl fun i hi => ?_
  rw [show load G C w i = c - holes G C w i by linarith only [holes_add G C w i,m.mass]]
  ring
lemma bounds : (∑ i ∈ Y\C, weighted w h i) ≤ k ∧
    0 ≤ lengthCost C w l ∧ 0 ≤ extra (Y\C) w l h ∧
    lengthCost C w l + extra (Y\C) w l h ≤ T ∧
    (∑ i ∈ Y\C, weighted w h i)^2 ≤ k * ∑ i ∈ Y\C, w i * (h i)^2 := by
  have p := m.pos.mono (sdiff_subset (s:=Y) (t:=C))
  have a (i : V) (hi : i ∈ Y\C) : 0 ≤ w i*(l i-1) :=
    mul_nonneg (p.nn _ hi) (sub_nonneg.mpr (m.len _ (mem_sdiff.mp hi).1))
  refine ⟨?_,len_nonneg (m.pos.nn.mono m.sub) (fun _ hi => m.len _ (m.sub hi)),
    sum_nonneg fun i hi => mul_nonneg (a i hi) (m.low _ hi),?_,?_⟩
  · rw [← m.other]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (p.nn _ hi) (m.high _ hi)
  · apply le_trans _ m.up
    have u : lengthCost Y w l = lengthCost C w l + lengthCost (Y\C) w l := by
      rw [add_comm]; exact (sum_sdiff m.sub).symm
    rw [u]
    exact add_le_add le_rfl (sum_le_sum fun i hi => mul_le_of_le_one_right (a i hi) (m.high _ hi))
  · rw [← m.other]
    rcases (Y\C).eq_empty_or_nonempty with e|ne
    · simp [e]
    have l := (div_le_iff₀ (sum_pos p ne)).mp (sq_sum_div_le_sum_sq_div (Y\C) (weighted w h) p)
    rw [mul_comm]
    apply l.trans_eq
    congr 1
    exact sum_congr rfl fun i hi => by unfold weighted; have := p i hi; field_simp
omit m in
lemma charge {a e j t : ℝ} (na : a ≤ k) (ne : 0 ≤ e) (nj : 0 ≤ j) (u : e+j ≤ t) :
    (c+a+e+j)^2 ≤ (c+a)^2+(2*c+t)*e+2*a*e+(2*(c+k)+t)*j := by
  linarith only [mul_le_mul_of_nonneg_right u (add_nonneg ne nj),
    mul_le_mul_of_nonneg_right na nj]
def sqFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*t)
lemma square (p : Pal G Y w l δ) (pd : 0 ≤ δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * sqFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      (1-δ)*c*(1-c) + δ*(2*c+T)*lengthCost C w l + Q := by
  have t := p _ m.pn
  rw [m.weight,m.form,m.norm] at t
  obtain ⟨a,b,e,j,d⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := 2*((1-δ)*c-δ*lengthCost C w l)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (1-δ+δ*k)*(∑ i ∈ Y\C, w i*(h i)^2) -
    δ*(2*(c+k)+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold sqFee weighted; ring)
  · linarith only [t,ret,mul_le_mul_of_nonneg_left r pd,mul_le_mul_of_nonneg_left d pd]
def boxFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)-f+u-E)-k-(2*(c+k-(1-δ))+T)*t)
lemma box (p : Box G Y w l δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * boxFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      2*(1-δ)*(1-c) + (2*(c-(1-δ))+T)*lengthCost C w l + Q := by
  have t := p _ m.pn m.pu
  rw [m.weight,m.form] at t
  obtain ⟨a,b,e,j,_⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := (2*((1-δ)-lengthCost C w l)-k)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (2*(c+k-(1-δ))+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold boxFee weighted; ring)
  · linarith only [t,ret,r,mul_le_mul_of_nonneg_right a m.wn.sum]
end Sample
def Free (G : Web V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
def Prize (G : Web V) (X : Finset V) (s : V → ℝ) (Q : ℝ) :=
  ∀ I ⊆ X, Free G I → (∑ i ∈ I, (s i)^2) ≤ Q
theorem Prize.quad (h : Prize G X s Q) (nw : Nonneg X w) :
    2*(∑ i ∈ X, w i*s i) - Q ≤ sq G X w := by
  induction X using Finset.strongInductionOn generalizing w with
  | _ X ih =>
    by_cases free : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
    · have n := h X (by rfl) free
      have q : sq G X w = ∑ i ∈ X, (w i)^2 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem i hi,G.self,mul_one,pow_two]
        intro j hj ne
        rw [Web.off (free i hi j hj ne.symm),mul_zero]
      rw [q]
      apply le_trans (sub_le_sub le_rfl n)
      rw [mul_sum,← sum_sub_distrib]
      exact sum_le_sum fun i _ => by linarith only [sq_nonneg (s i - w i)]
    push Not at free
    obtain ⟨i,hi,j,hj,ne,l⟩ := free
    suffices ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.link x y →
        load G X w y-s y ≤ load G X w x-s x →
        2*(∑ i ∈ X, w i*s i) - Q ≤ sq G X w by
      rcases le_total (load G X w i-s i) (load G X w j-s j) with a|a
      · exact this j hj i hi ne.symm (G.sym l) a
      · exact this i hi j hj ne l a
    intro x hx y hy ne l less
    let u := transferOne x y (w x)
    have e : (w+u) x = 0 := by simp [u,transferOne,ne.symm]
    have hn : Nonneg (X.erase x) (w+u) := by
      intro i h
      obtain ⟨n,a⟩ := mem_erase.mp h
      simp only [Pi.add_apply,u,transferOne,if_neg n.symm,sub_zero]
      exact add_nonneg (nw _ a) (by split; exact nw _ hx; exact le_rfl)
    have p := ih _ (erase_ssubset hx) (fun I sub => h I (sub.trans (erase_subset ..))) hn
    rw [sq_erase G hx e,sum_erase_eq_sub hx,e,zero_mul,sub_zero] at p
    simp only [Pi.add_apply,add_mul] at p
    rw [sum_add_distrib,sq_add,rect_sym] at p
    unfold u at p
    rw [shift_sq hx hy l,shift_rect G hx hy,shift_total hx hy] at p
    linarith only [p,mul_le_mul_of_nonneg_left less (nw _ hx)]
def cover (G : Web V) (X I : Finset V) :=
  X.filter fun j => ∃ i ∈ I, G.link i j
def Wide (G : Web V) (X : Finset V) (w : V → ℝ) (b : ℝ) :=
  ∀ I ⊆ X, Free G I → (I.card:ℝ)*b ≤ ∑ j ∈ cover G X I, w j
lemma cover_sub (G : Web V) (X I : Finset V) : cover G X I ⊆ X := filter_subset ..
lemma cap_rest {I : Finset V} (cap : Cap G X a) (s : I ⊆ X) (n : Free G I) :
    Cap G (X\cover G X I) (a-I.card) := by
  intro J t g
  have cross (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ J) : ¬ G.link i j :=
    fun e => (mem_sdiff.mp (t hj)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (t hj)).1,i,hi,e⟩)
  have d : Disjoint I J := disjoint_left.mpr fun i hi hj => cross i hi i hj (G.diag i)
  have m := cap (I ∪ J) (union_subset s (t.trans sdiff_subset)) (by
    intro x hx y hy ne
    rcases mem_union.mp hx with xI|xJ <;> rcases mem_union.mp hy with yI|yJ
    · exact n _ xI _ yI ne
    · exact cross _ xI _ yJ
    · exact fun e => cross _ yI _ xJ (G.sym e)
    · exact g _ xJ _ yJ ne)
  rw [card_union_of_disjoint d] at m
  omega
lemma cover_bound {I : Finset V} (G : Web V) (sub : C ⊆ X) (pw : Nonneg X w) :
    (∑ j ∈ cover G X I, w j) ≤ (∑ i ∈ C, w i) + ∑ i ∈ I, load G (X\C) w i := by
  simp only [cover,sum_filter, load]
  rw [← sum_sdiff sub,sum_comm (s:=I),add_comm]
  refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun j hj => ?_)
  · split
    · exact le_rfl
    exact pw j (sub hj)
  · have nn : ∀ i ∈ I, 0 ≤ w j * G.hit i j :=
      fun i _ => mul_nonneg (pw _ (mem_sdiff.mp hj).1) (G.nn _ _)
    split
    · rename_i e
      obtain ⟨i,hi,y⟩ := e
      simpa only [Web.on y,mul_one] using single_le_sum nn hi
    exact sum_nonneg nn
variable {I : Finset V}
lemma load_cut (G : Web V) (sub : C ⊆ X) (w : V → ℝ) (x : V) :
    load G (X\C) w x + load G C w x = load G X w x := sum_sdiff sub
lemma Wide.sum (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X)
    (sub : I ⊆ X) (h : Free G I) :
    (∑ i ∈ I, (b-load G (X\C) w i)) ≤ ∑ j ∈ C, w j := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [m I sub h,cover_bound (I:=I) G s pw]
lemma Wide.capped (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X)
    (sub : I ⊆ X) (h : Free G I) (ub : ∀ i ∈ I, t i ≤ max 0 (b-load G (X\C) w i)) :
    (∑ i ∈ I, t i) ≤ ∑ j ∈ C, w j := by
  let J := I.filter fun i => 0 ≤ b-load G (X\C) w i
  have j : J ⊆ I := filter_subset ..
  have d := m.sum pw s (j.trans sub) (fun x hx y hy => h x (j hx) y (j hy))
  apply le_trans (sum_le_sum ub)
  have u : (∑ i ∈ I, max 0 (b-load G (X\C) w i)) = ∑ i ∈ J, (b-load G (X\C) w i) := by
    rw [show J = _ from rfl,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact max_eq_right (by assumption)
    exact max_eq_left (le_of_not_ge (by assumption))
  rwa [u]
def net (G : Web V) (X C : Finset V) (w : V → ℝ) (b : ℝ) (i : V) :=
  max 0 (b - load G (X\C) w i)
lemma net_eq (G : Web V) (w : V → ℝ) (s : C ⊆ X) (wt : (∑ j ∈ C,w j) = c)
    (b z : ℝ) (i : V) :
    net G X C w b i = max 0 (c-z+(b-1)-holes G C w i-Arcs.surplus G X w z i) := by
  unfold net Arcs.surplus
  congr 1
  linarith only [wt,holes_add G C w i,load_cut G s w i]
lemma Wide.pair (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X) (cl : Full G C)
    (wt : (∑ i ∈ C,w i) = c) (ix : x ∈ X) (z : ℝ) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) :
    holes G C w x * (c+2*(b-1)-2*z-holes G C w x-Arcs.surplus G X w z x) ≤
      ∑ i ∈ C,w i * Arcs.surplus G X w z i := by
  have y : ∀ i ∈ C, load G C w i = c := by
    intro i hi
    rw [← wt,load]
    exact sum_congr rfl fun j hj => by rw [Web.on (cl i hi j hj),mul_one]
  have nn (i : V) (hi : i ∈ C) : 0 ≤ Arcs.surplus G X w z i := by
    exact sub_nonneg.mpr (mi _ (s hi))
  unfold holes
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show missed G C x ⊆ C from filter_subset ..)
    (fun i hi _ => mul_nonneg (pw i (s hi)) (nn i hi)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ic,n⟩ := mem_filter.mp hi
  have ne : x ≠ i := fun e => n (e ▸ G.diag x)
  have u : Free G {x,i} := by
    intro j hj k hk nk
    simp only [mem_insert,mem_singleton] at hj hk
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
    · exact (nk rfl).elim
    · exact n
    · exact fun h => n (G.sym h)
    · exact (nk rfl).elim
  have p := m.sum pw s (insert_subset ix (singleton_subset_iff.mpr (s ic))) u
  rw [sum_insert (by simpa using ne),sum_singleton,wt] at p
  refine mul_le_mul_of_nonneg_left ?_ (pw _ (s ic))
  unfold Arcs.surplus
  change c + 2*(b-1) - 2*z - holes G C w x - _ ≤ _
  linarith only [load_cut G s w x,load_cut G s w i,y i ic,p,holes_add G C w x,wt]
lemma box_subset (p : Box G X w l δ) (s : Y ⊆ X) (pw : Nonneg X w) :
    Box G Y w l δ := by
  intro v nv uv
  let u := fun i => if i ∈ Y then v i else 0
  have e (i : V) (hi : i ∈ Y) : u i = v i := if_pos hi
  have n (i : V) (hi : i ∈ X\Y) : u i = 0 := if_neg (mem_sdiff.mp hi).2
  have t := p u (fun i hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl)
    (fun i hi => by unfold u; split; exact uv _ ‹_›; exact pw _ hi)
  have a : sq G (X\Y) u = 0 := by
    rw [sq,rect_load]; exact sum_eq_zero fun i hi => by rw [n i hi,zero_mul]
  have d : rect G Y (X\Y) u u = 0 := by
    rw [rect_sym,rect_load]; exact sum_eq_zero fun i hi => by rw [n i hi,zero_mul]
  have r : ∑ i ∈ X, l i * u i = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff s,sum_eq_zero (s:=X\Y) (fun i hi => by rw [n i hi,mul_zero]),zero_add]
    exact sum_congr rfl fun i hi => by rw [e i hi]
  rw [r,sq_split G s,a,d,zero_add,mul_zero,zero_add,sq,Arcs.rect_eq_of_agree G e e] at t
  exact t
lemma drop_set (pw : Nonneg X w) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (sub : Y ⊆ X)
    {u : ℕ} (le : u ≤ a) :
    energy G (X\Y) w (a-u) + (u:ℝ) - (1-z)*(∑ i ∈ Y,w i) ≤ energy G X w a := by
  have j : (1+z)*(∑ i ∈ Y,w i) ≤ rect G Y X w w := by
    rw [mul_sum,rect_load]
    exact sum_le_sum fun i hi => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (mi _ (sub hi)) (pw _ (sub hi))
  rw [rect_right G sub] at j
  rw [energy,energy,sq_split G sub,Nat.cast_sub le,← sum_sdiff sub]
  unfold sq
  linarith only [j,rect_nn G (pw.mono sub) (pw.mono (sdiff_subset (t:=Y)))]
lemma empty_cap (cap : Cap G Y 0) : Y = ∅ := by
  by_contra! h
  obtain ⟨i,hi⟩ := h
  simpa using cap {i} (singleton_subset_iff.mpr hi) (by simp)
lemma make_wide (sys : System G X w l δ a) (box : Box G X w l δ)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (lo : 0 ≤ z) (hi : z ≤ 1)
    (pd : 0 < δ) {p e : ℝ} (np : 0 ≤ p) (ne : 0 ≤ e) (pe : e ≤ δ*p*(z-e))
    (m : (a:ℝ)+δ*(p*energy G X w a) ≤ ∑ i ∈ X,w i)
    (lower : ∀ b : ℕ, 0 < b → b < a → ∀ U ⊆ X, System G U w l δ b → Box G U w l δ →
      energy G U w b ≤ energy G X w a → (∑ i ∈ U,w i) + (a:ℝ) +
        δ*(p*(energy G X w a-energy G U w b)) ≤ (∑ i ∈ X,w i) + (b:ℝ)) :
    Wide G X w (1+e) := by
  intro I s g
  have sa := sys.cap I s g
  have sc := cover_sub G X I
  have n := cap_rest sys.cap s g
  have u := drop_set sys.pos.nn mi sc sa
  have e_le : e ≤ z := by
    by_contra! h
    linarith only [ne,pe,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg pd.le np) (sub_nonpos.mpr h.le),lo,h]
  by_contra! hu
  have i : 0 ≤ (I.card:ℝ) := by positivity
  have a' : energy G (X \ cover G X I) w (a-I.card) + (I.card:ℝ)*(z-e) ≤ energy G X w a := by
    linarith only [u,mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr hi),
      mul_nonneg (mul_nonneg lo ne) i]
  have t := mul_le_mul_of_nonneg_left a' (mul_nonneg pd.le np)
  by_cases he : a = I.card
  · rw [he,tsub_self] at n
    have d := empty_cap n
    rw [he,tsub_self,d,energy] at a'
    simp only [sq,rect,sum_empty,Nat.cast_zero] at a'
    have w' := sum_sdiff (f:=w) sc
    rw [d,sum_empty,zero_add] at w'
    rw [he] at m
    linarith only [hu,w',m,mul_le_mul_of_nonneg_left a' (mul_nonneg pd.le np),
      mul_le_mul_of_nonneg_left pe i]
  have pa : 0 < I.card := by
    by_contra! h
    rw [show I.card = 0 by omega,Nat.cast_zero,zero_mul] at hu
    exact hu.not_ge (sys.pos.nn.mono sc).sum
  have sub := sdiff_subset (s:=X) (t:=cover G X I)
  have h := lower (a-I.card) (by omega) (by omega) _ sub
    ⟨sys.pos.mono sub,fun _ hj => sys.len _ (sub hj),n,sys.pal.subset sub⟩
    (box_subset box sub sys.pos.nn) (by linarith only [a',mul_nonneg i (sub_nonneg.mpr e_le)])
  rw [Nat.cast_sub sa] at h
  linarith only [h,t,mul_le_mul_of_nonneg_left pe i,hu,sum_sdiff (f:=w) sc]
lemma cut_weights {m : ℝ} (h : System G X w l δ a) (pa : 0 < a) (box : Box G X w l δ) (ud : δ ≤ 1)
    (lb : (a:ℝ) ≤ m) (ub : m ≤ ∑ i ∈ X, w i) :
    ∃ v, System G X v l δ a ∧ Box G X v l δ ∧ (∑ i ∈ X, v i) = m ∧
      energy G X v a ≤ energy G X w a ∧ lengthCost X v l ≤ lengthCost X w l := by
  have pm : 0 < m := lt_of_lt_of_le (by exact_mod_cast pa) lb
  let q := m / ∑ i ∈ X, w i
  have pt := pm.trans_le ub
  have pq : 0 < q := div_pos pm pt
  have uq : q ≤ 1 := (div_le_one pt).mpr ub
  let v := fun i => q*w i
  have hh := h.scale ud pq uq
  have e : ∑ i ∈ X, v i = m := by unfold v; rw [← mul_sum]; exact div_mul_cancel₀ _ pt.ne'
  refine ⟨v,hh,box.mono (fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq),e,?_,?_⟩
  · have u : sq G X v = q^2*sq G X w := by
      simp only [sq,rect,mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      unfold v; ring
    have g := hh.energy_mass pa
    change 2*(∑ i ∈ X, v i) ≤ sq G X v + a at g
    rw [e,u] at g
    have j : (∑ i ∈ X, w i) ≤ sq G X w := by linarith only [h.energy_mass pa,lb,ub]
    have eq : q*(∑ i ∈ X, w i) = m := div_mul_cancel₀ _ pt.ne'
    have b : (∑ i ∈ X, w i) ≤ q*sq G X w := by
      apply le_of_mul_le_mul_left _ pq
      linarith only [g,lb,eq]
    rw [energy,energy,u,e]
    linarith only [eq,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr uq),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr uq)]
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (h.pos.nn i hi) uq)
      (sub_nonneg.mpr (h.len _ hi))
end Strong
end
end Packet617
namespace Game617
open Finset
open scoped Classical
noncomputable section
namespace Projected
variable {I : Type} [Fintype I] {σ b a d f κ : ℝ} {w t x y : I → ℝ} {Q : Moment I} {i j : I} {C H : Finset I}
def piece (w t : I → ℝ) := fun i => w i * t i
def spread (w t : I → ℝ) (C : Finset I) :=
  ∑ i ∈ C, w i * t i * (1-t i)
def fraction (hs : 0 < σ) (w t : I → ℝ) (C : Finset I) (Q : Moment I) :=
  vol w C Q - ∑ i ∈ C, w i * (1-t i) * (testing hs w).diag t i Q
def portion (hs : 0 < σ) (w t c : I → ℝ) (C : Finset I) (Q : Moment I) :=
  fraction hs w t C Q + ∑ i ∈ C, piece w t i * c i
lemma spread_sum (ht : focused C t) (w : I → ℝ) :
    square w t + spread w t C = ∑ i ∈ C, piece w t i := by
  rw [square_cut w ht,spread,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold piece; ring
lemma max_range (ht : focused C t) (w : I → ℝ) :
    width σ w t + spread w t C = max (σ+spread w t C) (∑ i ∈ C, piece w t i) := by
  rw [width,max_add,spread_sum ht]
lemma signed_add {x y v A B S : ℝ} (ev : 0 ≤ v) (ea : 0 ≤ A) (eb : 0 ≤ B)
    (es : 0 ≤ S) (a : x^2 ≤ v*A) (b : y^2 ≤ B*S) :
    (x-y)^2 ≤ (v+B)*(A+S) := by
  by_contra! n
  have c : v*S+B*A < -2*x*y := by linarith only [n,a,b]
  have d := pow_lt_pow_left₀ c (by positivity) (by decide : 2 ≠ 0)
  linarith only [d,mul_le_mul a b (sq_nonneg _) (mul_nonneg ev ea),sq_nonneg (v*S-B*A)]
lemma two_sides {u v S A : ℝ} (pk : 0 < κ) (uk : κ ≤ b)
    (nf : 0 ≤ f) (uf : f ≤ b) (le : S ≤ A)
    (a : u^2 ≤ f*S) (e : u^2 ≤ (b-f)*(A-S)) :
    f*v^2+2*v*u+S ≤ (f+κ*(1-f/b))*(v^2+A/κ) := by
  have pb := pk.trans_le uk
  rcases uf.eq_or_lt with y|y
  · rw [y,sub_self,zero_mul] at e
    have g : u = 0 := by nlinarith only [e]
    rw [g,y,div_self pb.ne',sub_self,mul_zero,add_zero]
    have j : 0 ≤ S := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans a) (by linarith)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left le pk.le,mul_le_mul_of_nonneg_right uk (j.trans le)]
  have r := sub_pos.mpr y
  field_simp
  apply le_of_mul_le_mul_left _ r
  linarith only [sq_nonneg (κ*(b-f)*v-b*u),mul_le_mul_of_nonneg_left a
    (mul_nonneg (sub_nonneg.mpr uk) r.le),mul_le_mul_of_nonneg_left e
      (show 0 ≤ f*b+κ*(b-f) from add_nonneg (mul_nonneg nf pb.le) (mul_nonneg pk.le r.le))]
lemma fraction_on (hs : 0 < σ) (ht : focused C t) (w x : I → ℝ) :
    fraction hs w t C (pureM x) =
       (∑ j ∈ C, piece w t j*(adjust σ w t x j)^2) + (dot w t x)^2 / width σ w t := by
  have a := square_adjust hs w t x
  unfold square at a
  rw [← sum_sdiff (subset_univ C),← sum_sdiff (subset_univ C)
    (f:=fun i => w i*(x i)^2)] at a
  have e : ∑ i ∈ univ\C, w i*(adjust σ w t x i)^2 = ∑ i ∈ univ\C, w i*(x i)^2 := by
    exact sum_congr rfl fun i hi => by simp [adjust,ht _ (mem_sdiff.mp hi).2]
  rw [e] at a
  have r : (∑ j ∈ C, w j*(adjust σ w t x j)^2) =
      (∑ j ∈ C, piece w t j*(adjust σ w t x j)^2) +
      (∑ j ∈ C, w j*(1-t j)*(adjust σ w t x j)^2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold piece; ring
  simp only [fraction,diag_on,vol,pureM,← pow_two]
  linarith only [a,r]
omit [Fintype I] in
lemma partial_CS (nw : ∀ i ∈ H, 0 < w i) (y : I → ℝ) :
    (∑ i ∈ H, w i*y i)^2 ≤ (∑ i ∈ H, w i) * ∑ i ∈ H, w i*(y i)^2 := by
  rcases H.eq_empty_or_nonempty with e|ne
  · simp [e]
  have q := (div_le_iff₀ (sum_pos nw ne)).mp
    (sq_sum_div_le_sum_sq_div H (fun i => w i*y i) nw)
  rw [mul_comm]
  apply q.trans_eq
  congr 1
  exact sum_congr rfl fun i hi => by have := nw i hi; field_simp
lemma fraction_pure (hs : 0 < σ) (ht : focused C t)
    (p : ∀ i ∈ C, 0 < piece w t i) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : width σ w t + spread w t C ≤ b)
    (i : I) (x : I → ℝ) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j*(adjust σ w t x i+adjust σ w t x j)^2) ≤
      (f+κ*(1-f/b))*((adjust σ w t x i)^2+fraction hs w t C (pureM x)/κ) := by
  intro f
  let y := adjust σ w t x
  let A := fraction hs w t C (pureM x)
  let S (U : Finset I) := ∑ j ∈ U, piece w t j*(y j)^2
  let M (U : Finset I) := ∑ j ∈ U, piece w t j * y j
  let R := (dot w t x)^2 / width σ w t
  have nr : 0 ≤ R := div_nonneg (sq_nonneg _) (positive hs _ _).le
  have nf : 0 ≤ f := sum_nonneg fun j hj => (p j (sub hj)).le
  have nf' : 0 ≤ ∑ j ∈ C\H, piece w t j := sum_nonneg fun j hj => (p j (mem_sdiff.mp hj).1).le
  have gap := sub_nonneg.mpr (square_le σ w t)
  have m : (width σ w t-square w t) + (∑ j ∈ C\H,piece w t j) ≤ b-f := by
    unfold f
    linarith only [ub,spread_sum ht w,sum_sdiff sub (f:=piece w t)]
  have le : f ≤ b := by linarith only [nf',m,gap]
  have eqA : R + S (C\H) = A-S H := by
    unfold A
    rw [fraction_on hs ht]
    have eq : S (C\H)+S H=S C := sum_sdiff sub
    unfold S y at eq ⊢
    unfold R
    linarith only [eq]
  have n : 0 ≤ S (C\H) := sum_nonneg fun j hj =>
    mul_nonneg (p j (mem_sdiff.mp hj).1).le (sq_nonneg _)
  have e : (M C)^2 ≤ (width σ w t-square w t)*R := by
    have k : M C = dot w t y := by
      rw [dot_comm,dot_cut w y ht]
      exact sum_congr rfl fun j _ => by unfold piece; ring
    rw [k]
    exact (inner_width hs w t x).le
  have c := partial_CS (H:=C\H) (fun j hj => p j (mem_sdiff.mp hj).1) y
  have v := (signed_add gap nr nf' n e c).trans (mul_le_mul_of_nonneg_right m (add_nonneg nr n))
  have k : M C - M (C\H) = M H := by
    have eq : M (C\H)+M H=M C := sum_sdiff sub
    linarith
  change (M C-M (C\H))^2 ≤ (b-f)*(R+S (C\H)) at v
  rw [k,eqA] at v
  have q := two_sides (v:=y i) pk uk nf le (by linarith only [eqA,n,nr] : S H ≤ A)
    (partial_CS (H:=H) (fun j hj => p j (sub hj)) y) v
  apply le_trans _ q
  unfold S f
  rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by unfold y; ring)
lemma residual_linear (hs : 0 < σ) (w t : I → ℝ) (C : Finset I) :
    LinearTest (fraction hs w t C) := by
  intro A B a b
  simp only [fraction]
  rw [vol_linear w C]
  have q : (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i (a • A + b • B)) =
      a * (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i A) +
      b * (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i B) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [diag_linear hs w t i]; ring
  rw [q]
  ring
lemma fraction_gram (hs : 0 < σ) (ht : focused C t)
    (p : ∀ i ∈ C, 0 < piece w t i) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : width σ w t + spread w t C ≤ b)
    (i : I) (hq : Gram Q) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) Q) ≤
      (f+κ*(1-f/b))*((testing hs w).diag t i Q+fraction hs w t C Q/κ) := by
  intro f
  let d := f+κ*(1-f/b)
  apply sub_nonneg.mp
  apply hq.check (fun Q => d*((testing hs w).diag t i Q+fraction hs w t C Q/κ) -
      ∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) Q)
  · intro A B a b
    dsimp only
    have e : ∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) (a • A+b • B) =
        a*(∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) A) +
        b*(∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [(testing hs _).lin t (i,j)]; ring
    rw [e,diag_linear hs w t i,residual_linear hs w t C]
    ring
  intro x
  simp only [diag_on,pair_on,sub_nonneg]
  exact fraction_pure hs ht p sub pk uk ub i x
variable {E : Finset (I×I)} {u : I×I → ℝ} {c r : I → ℝ} {θ : ℝ} {hs : 0 < σ}
lemma portion_eq (hs : 0 < σ) (w t c : I → ℝ) (C : Finset I) (Q : Moment I) :
    portion hs w t c C Q + (∑ i ∈ C,w i*(1-t i)*norm hs w t c Q i) = budget w c C Q := by
  unfold portion fraction budget
  have a : (∑ i ∈ C,w i*(1-t i)*norm hs w t c Q i) + (∑ i ∈ C,piece w t i*c i) =
      (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i Q) + (∑ i ∈ C, w i*c i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold piece norm; ring
  linarith only [a]
lemma pro_rata (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (p : ∀ i ∈ C, 0 < piece w t i)
    (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : σ + spread w t C ≤ b)
    (uc : (∑ i ∈ C,piece w t i) ≤ b) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j * Tester.price r (i,j)) ≤
      (f+κ*(1-f/b))*(norm hs w t c Q i+portion hs w t c C Q/κ) := by
  intro f
  let d := f+κ*(1-f/b)
  have n : 0 ≤ f := sum_nonneg fun j hj => (p j (sub hj)).le
  have l : f ≤ b := (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (p i hi).le)).trans uc
  have b' := pk.trans_le uk
  have kd : κ ≤ d := by
    unfold d
    rw [show f+κ*(1-f/b)=κ + f*(1-κ/b) by ring]
    exact le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr ((div_le_one b').mpr uk)))
  have fd : f ≤ d := le_add_of_nonneg_right (mul_nonneg pk.le
    (sub_nonneg.mpr ((div_le_one b').mpr l)))
  have ub' : width σ w t + spread w t C ≤ b := by rw [max_range ht]; exact max_le ub uc
  have bound := fraction_gram hs ht p sub pk uk ub' i h.gr.1
  have q (j : I) (hj : j ∈ H) :
      piece w t j * Tester.price r (i,j) ≤ piece w t j*(testing hs w).pair t (i,j) Q+
        piece w t j*c i+piece w t j*c j := by
    have v := mul_le_mul_of_nonneg_left (h.bounds _ (miss _ hj)) (p j (sub hj)).le
    dsimp only at v
    linarith only [v]
  have z := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at z
  have a : (∑ j ∈ H, piece w t j*c j) ≤ (∑ j ∈ C, piece w t j*c j) :=
    sum_le_sum_of_subset_of_nonneg sub fun j hj _ => mul_nonneg (p j hj).le (h.fe.1 j)
  have v : (∑ j ∈ C,piece w t j*c j) ≤ d*((∑ j ∈ C,piece w t j*c j)/κ) := by
    rw [← mul_div_assoc,le_div_iff₀ pk,mul_comm]
    exact mul_le_mul_of_nonneg_right kd (sum_nonneg fun j hj => mul_nonneg (p j hj).le (h.fe.1 j))
  unfold norm portion
  rw [add_div]
  unfold d f at v fd
  dsimp only at bound
  unfold f
  linarith only [z,bound,a,v,mul_le_mul_of_nonneg_right fd (h.fe.1 i)]
end Projected
end
end Game617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
open Game617
namespace Soft
def main (w t : V → ℝ) : V → ℝ := Projected.piece w t
def rem (w t : V → ℝ) : V → ℝ := fun i => w i * (1-t i)
def part (Y : Finset V) (t : V → ℝ) := Y.filter fun i => 0 < t i
def tail (Y : Finset V) (t : V → ℝ) := Y.filter fun i => t i < 1
def variance (Y : Finset V) (w t : V → ℝ) := Projected.spread w t (part Y t)
structure Cut (Y : Finset V) (t : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ t i
  ub : ∀ i, t i ≤ 1
  off : ∀ i ∉ Y, t i = 0
lemma main_add (w t : V → ℝ) (i : V) : main w t i + rem w t i = w i := by
  unfold main Projected.piece rem; ring
lemma part_sub (Y : Finset V) (t : V → ℝ) : part Y t ⊆ Y := filter_subset ..
lemma tail_sub (Y : Finset V) (t : V → ℝ) : tail Y t ⊆ Y := filter_subset ..
namespace Cut
variable (d : Cut Y t)
include d
lemma extend (s : Y ⊆ X) : Cut X t := ⟨d.nn,d.ub,fun _ hi => d.off _ fun h => hi (s h)⟩
lemma on_part {i : V} (hi : i ∉ part Y t) : t i = 0 := by
  by_cases g : i ∈ Y
  · exact le_antisymm (le_of_not_gt (fun h => hi (mem_filter.mpr ⟨g,h⟩))) (d.nn _)
  exact d.off i g
lemma on_tail {i : V} (hi : i ∈ Y) (h : i ∉ tail Y t) : t i = 1 :=
  le_antisymm (d.ub i) (le_of_not_gt fun e => h (mem_filter.mpr ⟨hi,e⟩))
lemma main_sum (w u : V → ℝ) :
    (∑ i ∈ part Y t,main w t i*u i) = ∑ i ∈ Y,main w t i*u i := by
  rw [← sum_sdiff (part_sub Y t),sum_eq_zero (s:=Y\part Y t) (fun i hi => by
    simp [main,Projected.piece,d.on_part (mem_sdiff.mp hi).2]),zero_add]
lemma rem_sum (w u : V → ℝ) :
    (∑ i ∈ tail Y t,rem w t i*u i) = ∑ i ∈ Y,rem w t i*u i := by
  rw [← sum_sdiff (tail_sub Y t),sum_eq_zero (s:=Y\tail Y t) (fun i hi => by
    simp [rem,d.on_tail (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]),zero_add]
lemma split (w u : V → ℝ) :
    (∑ i ∈ part Y t,main w t i*u i)+(∑ i ∈ tail Y t,rem w t i*u i) = ∑ i ∈ Y,w i*u i := by
  rw [d.main_sum,d.rem_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← add_mul,main_add]
lemma rest (w u : V → ℝ) :
    (∑ i ∈ tail Y t,rem w t i*u i) =
      (∑ i ∈ Y\part Y t,w i*u i)+(∑ i ∈ part Y t,rem w t i*u i) := by
  rw [d.rem_sum,← sum_sdiff (part_sub Y t)]
  congr 1
  exact sum_congr rfl fun i hi => by simp [rem,d.on_part (mem_sdiff.mp hi).2]
lemma total (w : V → ℝ) :
    (∑ i ∈ part Y t,main w t i)+(∑ i ∈ tail Y t,rem w t i) = ∑ i ∈ Y,w i := by
  simpa using d.split w (fun _ => 1)
end Cut
structure Chart (G : Web V) (Y : Finset V) (w l t g : V → ℝ) (δ θ a : ℝ)
    (D : Arcs V W) : Prop where
  pat : D.Pattern G Y (part Y t) w δ
  cut : Cut Y t
  cl : Full G (part Y t)
  positive : Nonneg Y g
  large : ∀ i ∈ tail Y t, θ ≤ 2*g i+l i
  allocated : (∑ i ∈ part Y t,main w t i*g i) ≤ a
  value : (∑ i ∈ tail Y t,rem w t i*g i) + a ≤ D.total - ∑ i ∈ Y, D.pay i*l i
  sharp : ∀ i ∈ Y, ∀ κ b : ℝ, 0 < κ → κ ≤ b → (∑ j ∈ part Y t,main w t j) ≤ b →
      1-δ+variance Y w t ≤ b →
      (∑ j ∈ missed G (part Y t) i, main w t j*(1-l i-l j)) ≤
        denom b κ (holes G (part Y t) (main w t) i)*(g i + a/κ)
lemma main_pos (p : Positive Y w) (t : V → ℝ) : Positive (part Y t) (main w t) :=
  fun _ h => mul_pos (p _ (mem_filter.mp h).1) (mem_filter.mp h).2
lemma rem_pos (p : Positive Y w) (t : V → ℝ) : Positive (tail Y t) (rem w t) :=
  fun _ h => mul_pos (p _ (mem_filter.mp h).1) (sub_pos.mpr (mem_filter.mp h).2)
open Desk
lemma record [Fintype V] {u : V×V → ℝ} {c : V → ℝ} {hs : 0 < 1-δ} {Q : Moment V}
    (h : Play G Y (part Y t) J w l hs θ u c t Q) (pw : Positive Y w) :
    Chart G Y w l t (Projected.norm hs (stocked Y w) t c Q) δ θ
      (Projected.portion hs (stocked Y w) t c (part Y t) Q)
      (select G Y (part Y t) u (priority G Y (part Y t) u)) := by
  let C := part Y t
  let g := Projected.norm hs (stocked Y w) t c Q
  let A := Projected.portion hs (stocked Y w) t c C Q
  have d : Cut Y t := ⟨h.game.cube.1,h.game.cube.2,
    fun i hi => h.focus i (fun e => hi (h.sub e))⟩
  have b := h.book
  have eq (i : V) (hi : i ∈ C) : Projected.piece (stocked Y w) t i = main w t i := by
    unfold main Projected.piece; rw [stocked_here (h.sub hi)]
  have z : A + (∑ i ∈ C,rem w t i*g i) = Projected.budget (stocked Y w) c C Q := by
    rw [← Projected.portion_eq hs (stocked Y w) t]
    congr 1
    exact sum_congr rfl fun i hi => by rw [stocked_here (h.sub hi)]; rfl
  refine ⟨Arcs.Pattern.of_book b,d,b.cl,b.positive,?_,?_,?_,?_⟩
  · intro i hi
    have a := Projected.low h.game (mem_filter.mp hi).2
    rwa [stocked_here (tail_sub Y t hi)] at a
  · have y : (∑ i ∈ C,main w t i*g i) + (∑ i ∈ C,rem w t i*g i) =
        ∑ i ∈ C,w i*g i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_mul,main_add]
    exact le_of_add_le_add_right (y.le.trans (b.allocated.trans z.ge))
  · rw [d.rest,add_assoc,add_comm (∑ i ∈ part Y t,rem w t i * _),z]
    exact b.value
  intro i hi κ M pk uk uc us
  let H := missed G C i
  have s : H ⊆ C := filter_subset ..
  have k : ∀ j ∈ C, 0 < Projected.piece (stocked Y w) t j :=
    fun j hj => (main_pos pw t j hj).trans_eq (eq j hj).symm
  have miss (j : V) (hj : j ∈ H) : (i,j) ∈ market G Y :=
    mem.mpr ⟨hi,h.sub (s hj),(mem_filter.mp hj).2⟩
  have v : Projected.spread (stocked Y w) t C = variance Y w t :=
    sum_congr rfl fun j hj => by rw [stocked_here (h.sub hj)]
  have r := Projected.pro_rata h.game h.focus k miss s pk uk (v.symm ▸ us)
    ((sum_congr rfl eq).le.trans uc)
  have y : (∑ j ∈ H, Projected.piece (stocked Y w) t j * Tester.price (stocked Y l) (i,j)) =
       (∑ j ∈ H, main w t j*(1-l i-l j)) := by
    refine sum_congr rfl fun j hj => ?_
    simp only [Tester.price,stocked_here hi,stocked_here (h.sub (s hj)),eq _ (s hj)]
  dsimp only at r
  rw [y,sum_congr rfl (fun j hj => eq j (s hj))] at r
  exact r
end Soft
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Soft
open Strong Game617
def copies (X : Finset V) (t : V → ℝ) := (part X t).disjSum (tail X t)
def orig : V ⊕ V → V := Sum.elim id id
def double (G : Web V) : Web (V ⊕ V) where
  link i j := G.link (orig i) (orig j)
  diag _ := G.diag _
  sym e := G.sym e
def divide (w t : V → ℝ) := Sum.elim (main w t) (rem w t)
def combine (t : V → ℝ) (v : V ⊕ V → ℝ) (i : V) :=
  (if 0 < t i then v (.inl i) else 0) + (if t i < 1 then v (.inr i) else 0)
variable {v' : V ⊕ V → ℝ} {I : Finset (V ⊕ V)} {b : ℝ}
lemma sum_fold (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) :
    (∑ i ∈ copies X t, v i) = ∑ i ∈ X, combine t v i := by
  rw [copies,sum_disjSum]
  simp only [part,tail,sum_filter,combine,sum_add_distrib]
lemma fold_mul (t : V → ℝ) (v : V ⊕ V → ℝ) (u : V → ℝ) (i : V) :
    combine t (fun j => v j * u (orig j)) i = combine t v i * u i := by
  simp only [combine,add_mul,ite_mul,zero_mul,orig,Sum.elim_inl,Sum.elim_inr,id_eq]
lemma fold_load (G : Web V) (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ)
    (i : V ⊕ V) :
    load (double G) (copies X t) v i = load G X (combine t v) (orig i) := by
  rw [load,sum_fold,load]
  exact sum_congr rfl fun j _ => fold_mul t v (G.hit (orig i)) j
lemma fold_sq (G : Web V) (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) :
    sq (double G) (copies X t) v = sq G X (combine t v) := by
  rw [sq,rect_load,sq,rect_load]
  simp_rw [fold_load]
  rw [sum_fold]
  exact sum_congr rfl fun i _ => fold_mul t v (load G X (combine t v)) i
lemma fold_len (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) (l : V → ℝ) :
    (∑ i ∈ copies X t,(l ∘ orig) i * v i) = ∑ i ∈ X, l i*combine t v i := by
  rw [sum_fold]
  refine sum_congr rfl fun i _ => ?_
  simp only [combine,mul_add,mul_ite,mul_zero,orig,Sum.elim_inl,Sum.elim_inr,id_eq,Function.comp_apply]
lemma in_left (i : V) : Sum.inl i ∈ copies X t ↔ i ∈ X ∧ 0 < t i := by
  simp [copies,part]
lemma in_right (i : V) : Sum.inr i ∈ copies X t ↔ i ∈ X ∧ t i < 1 := by
  simp [copies,tail]
lemma orig_mem {i : V ⊕ V} (hi : i ∈ copies X t) : orig i ∈ X := by
  cases i with
  | inl j => exact ((in_left _).mp hi).1
  | inr j => exact ((in_right _).mp hi).1
lemma sub_copy (s : Y ⊆ X) (t : V → ℝ) : copies Y t ⊆ copies X t := by
  rintro (i|i) hi
  · obtain ⟨a,b⟩ := (in_left _).mp hi
    exact (in_left _).mpr ⟨s a,b⟩
  obtain ⟨a,b⟩ := (in_right _).mp hi
  exact (in_right _).mpr ⟨s a,b⟩
lemma copy_pos (p : Positive X w) (t : V → ℝ) : Positive (copies X t) (divide w t) := by
  rintro (i|i) hi
  · exact main_pos p t _ (inl_mem_disjSum.mp hi)
  exact rem_pos p t _ (inr_mem_disjSum.mp hi)
lemma combine_nn (hv : Nonneg (copies X t) v') : Nonneg X (combine t v') := by
  intro i hi
  unfold combine
  refine add_nonneg ?_ ?_
  · split
    · exact hv _ ((in_left i).mpr ⟨hi,by assumption⟩)
    exact le_rfl
  split
  · exact hv _ ((in_right i).mpr ⟨hi,by assumption⟩)
  exact le_rfl
lemma combine_ub (h : ∀ i ∈ copies X t, v' i ≤ divide w t i) (w' : V ⊕ V → ℝ)
    (eq : w' = divide w t) (i : V) (hi : i ∈ X) :
    combine t v' i ≤ combine t w' i := by
  subst w'
  unfold combine
  apply add_le_add
  · split
    · exact h _ ((in_left i).mpr ⟨hi,by assumption⟩)
    exact le_rfl
  split
  · exact h _ ((in_right i).mpr ⟨hi,by assumption⟩)
  exact le_rfl
lemma Cut.recombine (d : Cut X t) (w : V → ℝ) : combine t (divide w t) = w := by
  funext i
  have a : (if 0 < t i then divide w t (.inl i) else 0) = main w t i := by
    split
    · rfl
    have z : t i = 0 := le_antisymm (le_of_not_gt (by assumption)) (d.nn i)
    simp [main,Projected.piece,z]
  have b : (if t i < 1 then divide w t (.inr i) else 0) = rem w t i := by
    split
    · rfl
    have z : t i = 1 := le_antisymm (d.ub i) (le_of_not_gt (by assumption))
    simp [rem,z]
  exact (congrArg₂ (·+·) a b).trans (main_add w t i)
lemma Cut.recover (d : Cut X t) (w : V → ℝ) (J : Finset V) :
    (∑ i ∈ copies J t, divide w t i) = ∑ i ∈ J, w i := by
  rw [sum_fold,d.recombine]
lemma Cut.copy_box (d : Cut X t) (p : Box G X w l δ) :
    Box (double G) (copies X t) (divide w t) (l ∘ orig) δ := by
  intro v nv hv
  rw [fold_len,fold_sq]
  refine p _ (combine_nn nv) ?_
  intro i hi
  have k := combine_ub hv _ rfl i hi
  rwa [d.recombine] at k
lemma split_norm {x y u v : ℝ} (pu : 0 < u) (pv : 0 < v) :
    (x+y)^2/(u+v) ≤ x^2/u+y^2/v := by
  field_simp
  linarith only [sq_nonneg (x*v-y*u)]
lemma Cut.copy_norm (d : Cut X t) (pw : Positive X w) (v : V ⊕ V → ℝ) :
    normCost X w (combine t v) ≤ normCost (copies X t) (divide w t) v := by
  rw [normCost,normCost,sum_fold]
  refine sum_le_sum fun i hi => ?_
  unfold combine
  by_cases h : 0 < t i
  · by_cases g : t i < 1
    · rw [if_pos h,if_pos h,if_pos g,if_pos g]
      exact (by
        have k := split_norm (x:=v (Sum.inl i)) (y:=v (Sum.inr i))
          (main_pos pw t i (mem_filter.mpr ⟨hi,h⟩)) (rem_pos pw t i (mem_filter.mpr ⟨hi,g⟩))
        rw [main_add] at k
        exact k)
    have z : t i = 1 := le_antisymm (d.ub i) (le_of_not_gt g)
    simp [divide,main,Projected.piece,z]
  have z : t i = 0 := le_antisymm (le_of_not_gt h) (d.nn i)
  simp [divide,rem,z]
lemma Cut.copy_pal (d : Cut X t) (p : Pal G X w l δ) (pw : Positive X w) (ud : δ ≤ 1) :
    Pal (double G) (copies X t) (divide w t) (l ∘ orig) δ := by
  intro v nv
  rw [fold_len,fold_sq]
  exact (p _ (combine_nn nv)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (d.copy_norm pw v) (sub_nonneg.mpr ud)) le_rfl)
lemma Cut.copy_load (d : Cut X t) (G : Web V) (w : V → ℝ) (J : Finset V)
    (i : V ⊕ V) :
    load (double G) (copies J t) (divide w t) i = load G J w (orig i) := by
  rw [fold_load,d.recombine]
lemma Cut.copy_cost (d : Cut X t) (w l : V → ℝ) (J : Finset V) :
    lengthCost (copies J t) (divide w t) (l ∘ orig) = lengthCost J w l := by
  simp only [lengthCost,mul_sub,sum_sub_distrib,mul_one,d.recover]
  simp_rw [mul_comm (divide w t _)]
  rw [fold_len,d.recombine]
  simp_rw [mul_comm (l _)]
lemma cover_fold (G : Web V) (X : Finset V) (t : V → ℝ) (I : Finset (V ⊕ V)) :
    cover (double G) (copies X t) I = copies (cover G X (I.image orig)) t := by
  ext i
  have a : (∃ j ∈ I, (double G).link j i) ↔ ∃ j ∈ I.image orig, G.link j (orig i) := by
    constructor
    · rintro ⟨j,hj,e⟩
      exact ⟨orig j,mem_image_of_mem _ hj,e⟩
    rintro ⟨j,hj,e⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact ⟨k,hk,e⟩
  rw [cover,mem_filter,a]
  cases i <;> simp only [in_left,in_right] <;> rw [cover,mem_filter] <;> simp only [orig,Sum.elim_inl,Sum.elim_inr,id_eq] <;> tauto
lemma Cut.copy_wide (d : Cut X t) (a : Wide G X w b) :
    Wide (double G) (copies X t) (divide w t) b := by
  intro I s g
  have u : I.image orig ⊆ X := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact orig_mem (s hx)
  have e : Free G (I.image orig) := by
    intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact g _ hx _ hy (fun e => ne (congrArg _ e))
  have inj : Set.InjOn orig (I : Set (V ⊕ V)) := by
    intro x hx y hy eq
    by_contra ne
    exact g x hx y hy ne (show G.link (orig x) (orig y) by rw [eq]; exact G.diag _)
  rw [cover_fold,d.recover,← card_image_of_injOn inj]
  exact a _ u e
def front (Y : Finset V) (t : V → ℝ) := (part Y t).disjSum (∅ : Finset V)
lemma front_sub (Y : Finset V) (t : V → ℝ) : front Y t ⊆ copies Y t := by
  rintro (i|i) hi
  · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp hi)
  simp [front] at hi
lemma rest_copy (Y : Finset V) (t : V → ℝ) :
    @SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t) = (∅ : Finset V).disjSum (tail Y t) := by
  ext i
  cases i <;> simp [front,copies]
lemma front_sum (Y : Finset V) (t : V → ℝ) (f : V ⊕ V → ℝ) :
    ∑ i ∈ front Y t,f i = ∑ i ∈ part Y t, f (.inl i) := by simp [front]
lemma back_sum (Y : Finset V) (t : V → ℝ) (f : V ⊕ V → ℝ) :
    ∑ i ∈ @SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t),f i = ∑ i ∈ tail Y t, f (.inr i) := by
  simp [rest_copy]
lemma front_full (h : Full G (part Y t)) : Full (double G) (front Y t) := by
  intro i hi j hj
  have a (k : V ⊕ V) (hk : k ∈ front Y t) : orig k ∈ part Y t := by
    cases k
    · exact inl_mem_disjSum.mp hk
    simp [front] at hk
  exact h _ (a _ hi) _ (a _ hj)
lemma front_cost (Y : Finset V) (t w l : V → ℝ) :
    lengthCost (front Y t) (divide w t) (l ∘ orig) = lengthCost (part Y t) (main w t) l := by
  rw [lengthCost,front_sum]; rfl
lemma front_holes (G : Web V) (Y : Finset V) (t w : V → ℝ) (i : V) :
    holes (double G) (front Y t) (divide w t) (.inr i) = holes G (part Y t) (main w t) i := by
  rw [holes,missed,sum_filter,front_sum,holes,missed,sum_filter]
  rfl
variable {c k T z E₀ ρ : ℝ} {h u : V → ℝ}
structure Survey (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ c k b T : ℝ) : Prop where
  pos : Positive X w
  len : ∀ i ∈ X, 1 ≤ l i
  sub : Y ⊆ X
  cut : Cut Y t
  cl : Full G (part Y t)
  mass : (∑ i ∈ part Y t,main w t i) = c
  other : (∑ i ∈ tail Y t,rem w t i) = k
  up : lengthCost Y w l ≤ T
  pal : Pal G X w l δ
  box : Box G X w l δ
  wide : Wide G X w b
  lo : 0 ≤ δ
  hi : δ ≤ 1
def Bonus (G : Web V) (X Y : Finset V) (w t u : V → ℝ) (c b z ρ : ℝ) :=
  0 ≤ ρ ∧ ∀ i ∈ tail Y t, (u i)^2 ≤ ρ * max 0
    (c-z+(b-1)-holes G (part Y t) (main w t) i-Arcs.surplus G X w z i)
namespace Survey
variable (m : Survey G X Y w l t δ c k b T)
include m
lemma sample (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t,h i ≤ 1) :
    Sample (double G) (copies Y t) (front Y t) (divide w t) (l ∘ orig) (h ∘ orig) c k T := by
  refine ⟨copy_pos (m.pos.mono m.sub) _,fun _ hi => m.len _ (m.sub (orig_mem hi)),front_sub ..,
    front_full m.cl,?_,?_,?_,?_,?_⟩
  · rw [front_sum]; exact m.mass
  · rw [back_sum]; exact m.other
  · rintro (i|i) hi
    · simp [rest_copy] at hi
    rw [rest_copy] at hi
    exact a _ (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · simp [rest_copy] at hi
    rw [rest_copy] at hi
    exact d _ (inr_mem_disjSum.mp hi)
  rw [m.cut.copy_cost]
  exact m.up
lemma reward (a : Bonus G X Y w t u c b z ρ) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t)) (u ∘ orig) (ρ*c) := by
  have e := m.cut.extend m.sub
  have v := e.copy_wide m.wide
  have sub := sub_copy m.sub t
  have s := (front_sub Y t).trans sub
  have wt : (∑ i ∈ front Y t, divide w t i) = c := by rw [front_sum]; exact m.mass
  intro I si g
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  have r := v.capped (copy_pos m.pos t).nn s ((si.trans sdiff_subset).trans sub)
    g (t:=net (double G) (copies X t) (front Y t) (divide w t) b) (fun i _ => le_rfl)
  rw [wt] at r
  apply le_trans _ (mul_le_mul_of_nonneg_left r a.1)
  rw [mul_sum]
  refine sum_le_sum ?_
  rintro (i|i) hi
  · have j := si hi
    simp [rest_copy] at j
  have j := si hi
  rw [rest_copy] at j
  rw [net_eq _ _ s wt b z,front_holes,Arcs.surplus,e.copy_load]
  exact a.2 _ (inr_mem_disjSum.mp j)
lemma square (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Bonus G X Y w t u c b z ρ) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+ρ*c := by
  have j := m.sample a d
  have x := j.square (m.cut.copy_pal (m.pal.subset m.sub) (m.pos.mono m.sub) m.hi)
    m.lo ((m.reward y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x
lemma box_bound (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Bonus G X Y w t u c b z ρ) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.boxFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+ρ*c := by
  have j := m.sample a d
  have x := j.box (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((m.reward y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x
lemma common (mi : ∀ i ∈ X,1+z ≤ load G X w i) {i : V} (hi : i ∈ tail Y t) :
    let f := holes G (part Y t) (main w t) i
    f * (c+2*(b-1)-2*z-f-Arcs.surplus G X w z i) ≤
      ∑ j ∈ part Y t,main w t j * Arcs.surplus G X w z j := by
  have e := m.cut.extend m.sub
  have v := e.copy_wide m.wide
  have s := (front_sub Y t).trans (sub_copy m.sub t)
  have wt : (∑ i ∈ front Y t,divide w t i) = c := by rw [front_sum]; exact m.mass
  have j := v.pair (copy_pos m.pos t).nn s (front_full m.cl) wt
    (sub_copy m.sub t (inr_mem_disjSum.mpr hi)) z (by
      intro i hi; rw [e.copy_load]; exact mi _ (orig_mem hi))
  rw [front_holes,front_sum] at j
  simp only [Arcs.surplus,e.copy_load] at j
  exact j
end Survey
end Soft
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Savings
open Matrix
variable [Fintype V]
def act (A : Matrix V V ℝ) (g : V → V → ℝ) := ∑ i, ∑ j, A i j * g i j
def tens (A B : Matrix V V ℝ) (g : V → V → ℝ) :=
  act A (fun i j => act B (fun k l => g i k * g j l))
lemma tens_nn {A B : Matrix V V ℝ} (pa : A.PosSemidef) (pb : B.PosSemidef)
    (g : V → V → ℝ) : 0 ≤ tens A B g := by
  have a := (pa.kronecker pb).dotProduct_mulVec_nonneg (fun i => g i.1 i.2)
  simp only [dotProduct,mulVec,star_trivial,Fintype.sum_prod_type,
    kroneckerMap_apply, mul_sum] at a
  apply a.trans_eq
  unfold tens act
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma tens_le {R A : Matrix V V ℝ} (p : (R-A).PosSemidef) (q : (R+A).PosSemidef)
    (g : V → V → ℝ) : tens A A g ≤ tens R R g := by
  have t : tens (R-A) (R+A) g + tens (R+A) (R-A) g =
      2 * tens R R g - 2 * tens A A g := by
    simp only [tens,act,Matrix.sub_apply,Matrix.add_apply,mul_sum,← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  linarith only [t,tens_nn p q g,tens_nn q p g]
lemma psd {A : Matrix V V ℝ} (sy : ∀ i j, A i j = A j i)
    (p : ∀ u : V → ℝ, 0 ≤ act A (fun i j => u i * u j)) : A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact IsHermitian.ext fun i j => by simp [sy i j]
  intro u
  apply (p u).trans_eq
  simp only [act,dotProduct,mulVec,star_trivial,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
def cushion (Y : Finset V) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i ∈ Y then if i=j then w i else 0 else 0
omit [Fintype V] in
lemma cushion_sym (Y : Finset V) (w : V → ℝ) (i j : V) :
    cushion Y w i j = cushion Y w j i := by
  by_cases e : i=j
  · subst i; rfl
  simp [cushion,e,Ne.symm e]
lemma cushion_act (Y : Finset V) (w : V → ℝ) (g : V → V → ℝ) :
    act (cushion Y w) g = ∑ i ∈ Y,w i*g i i := by
  simp [act,cushion,ite_mul]
def joined (D : Arcs V W) (C : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ e ∈ D.E,
    ((if D.fst e = i ∧ D.snd e = j then D.away C e else 0) +
      (if D.snd e = i ∧ D.fst e = j then D.away C e else 0))
omit [Fintype V] in
lemma joined_sym (D : Arcs V W) (C : Finset V) (i j : V) :
    joined D C i j = joined D C j i := by
  unfold joined
  simp only [Matrix.of_apply]
  exact sum_congr rfl fun _ _ => by simp only [and_comm,add_comm]
lemma joined_act (D : Arcs V W) (C : Finset V) (g : V → V → ℝ) :
    act (joined D C) g = ∑ e ∈ D.E, D.away C e*(g (D.fst e) (D.snd e)+g (D.snd e) (D.fst e)) := by
  simp only [act,joined,Matrix.of_apply,sum_mul]
  simp_rw [sum_comm (t:=D.E)]
  refine sum_congr rfl fun e _ => ?_
  simp [add_mul,ite_mul,ite_and,sum_add_distrib,mul_add]
omit [Fintype V] in
lemma boundary (h : D.Pattern G Y C w δ) (u : V → ℝ) :
    (∑ e ∈ D.E,D.away C e*(u (D.fst e)*u (D.snd e)+u (D.snd e)*u (D.fst e))) ≤
      ∑ i ∈ Y\C, (w-D.pay) i * (u i*u i) := by
  let g := fun i => if i ∈ C then 0 else u i
  have eq (i : V) (hi : i ∈ C) : g i=0 := if_pos hi
  have bound := h.outer g eq
  have a : ∑ i ∈ Y\C,(w-D.pay) i * (u i*u i) = ∑ i ∈ Y,(w i-D.pay i)*(g i)^2 := by
    rw [← sum_sdiff h.sub,sum_eq_zero (s:=C) (fun i hi => by simp [eq i hi]),add_zero]
    exact sum_congr rfl fun i hi => by simp only [Pi.sub_apply,g,if_neg (mem_sdiff.mp hi).2,pow_two]
  rw [a]
  simp only [sub_mul,sum_sub_distrib]
  rw [Arcs.pay,h.integrate]
  apply le_trans _ (sub_le_sub bound le_rfl)
  rw [← sum_sub_distrib]
  refine le_of_eq (sum_congr rfl ?_)
  intro e he
  by_cases a : D.snd e ∈ C
  · simp only [Arcs.away,if_pos a,Arcs.cost,eq _ a]; ring
  simp only [Arcs.away,if_neg a,Arcs.cost,g,if_neg (h.side e he)]
  ring
lemma psd_pair (h : D.Pattern G Y C w δ) :
    (cushion (Y\C) (w-D.pay)-joined D C).PosSemidef ∧
    (cushion (Y\C) (w-D.pay)+joined D C).PosSemidef := by
  constructor
  · refine psd (fun i j => by simp only [Matrix.sub_apply,cushion_sym _ _ i j,joined_sym _ _ i j]) ?_
    intro u
    rw [show ∀ R A : Matrix V V ℝ, ∀ g, act (R-A) g = act R g - act A g from by
      intros; simp only [act,Matrix.sub_apply,sub_mul,sum_sub_distrib],
      cushion_act,joined_act,sub_nonneg]
    exact boundary h _
  · refine psd (fun i j => by simp only [Matrix.add_apply,cushion_sym _ _ i j,joined_sym _ _ i j]) ?_
    intro u
    rw [show ∀ R A : Matrix V V ℝ, ∀ g, act (R+A) g = act R g + act A g from by
      intros; simp only [act,Matrix.add_apply,add_mul,sum_add_distrib],
      cushion_act,joined_act,← neg_le_iff_add_nonneg]
    have a := boundary h (fun i => |u i|)
    simp only [← abs_mul,abs_mul_self] at a
    apply le_trans _ a
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro e he
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ ((h.away_bounds C).1 e he)
    rw [neg_add]
    exact add_le_add (neg_le_abs _) (neg_le_abs _)
def gap (G : Web V) (i j : V) := 1-G.hit i j
lemma tens_gap (G : Web V) (Y : Finset V) (v : V → ℝ) :
    tens (cushion Y v) (cushion Y v) (gap G) = Arcs.gone G Y v := by
  rw [tens,cushion_act,Arcs.gone_rows]
  refine sum_congr rfl fun i _ => ?_
  rw [cushion_act,mul_sum]
  exact sum_congr rfl fun j _ => by
    by_cases a : G.link i j <;> simp [gap,Web.hit,a]
lemma row_join (h : D.Ready G Y) (C : Finset V) (f : V → ℝ) :
    act (joined D C) (fun i _ => f i) = ∑ i ∈ Y, D.inLoad C i*f i := by
  rw [joined_act,Arcs.inLoad,h.integrate]
  rfl
lemma col_join (h : D.Ready G Y) (C : Finset V) (f : V → ℝ) :
    act (joined D C) (fun _ j => f j) = ∑ i ∈ Y, D.inLoad C i*f i := by
  rw [joined_act,Arcs.inLoad,h.integrate]
  exact sum_congr rfl fun i _ => by rw [Arcs.cost,add_comm]
lemma join_const (D : Arcs V W) (C : Finset V) (x : ℝ) :
    act (joined D C) (fun _ _ => x) = 2*D.innerMass C*x := by
  rw [joined_act,← sum_mul,Arcs.innerMass]
  ring
omit [Fintype V] in
lemma joined_nonneg (h : D.Ready G Y) (C : Finset V) (i j : V) :
    0 ≤ joined D C i j := by
  simp only [joined,Matrix.of_apply]
  exact sum_nonneg fun e he => add_nonneg
    (by split; exact (h.away_bounds C).1 _ he; exact le_rfl)
    (by split; exact (h.away_bounds C).1 _ he; exact le_rfl)
lemma act_minus (A : Matrix V V ℝ) (u v : V → V → ℝ) :
    act A (fun i j => u i j-v i j) = act A u-act A v := by
  simp only [act,mul_sub,sum_sub_distrib]
lemma tensor_return (h : D.Pattern G Y C w δ) :
    4*D.innerMass C ^ 2 ≤ 2*sq G Y (D.inLoad C)+Arcs.gone G (Y\C) (w-D.pay) := by
  obtain ⟨a,b⟩ := psd_pair h
  have z := tens_le a b (gap G)
  rw [tens_gap] at z
  let A := joined D C
  have q (i j : V) :
      2*D.innerMass C*1 - load G Y (D.inLoad C) i - load G Y (D.inLoad C) j ≤
      act A (fun k l => gap G i k * gap G j l) := by
    change 2*D.innerMass C*1 - (∑ k ∈ Y,D.inLoad C k * G.hit i k) -
      (∑ l ∈ Y,D.inLoad C l * G.hit j l) ≤ _
    rw [← join_const,← row_join h.toReady,← col_join h.toReady,← act_minus,← act_minus]
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    apply mul_le_mul_of_nonneg_left _ (joined_nonneg h.toReady C k l)
    unfold gap
    linarith only [mul_nonneg (G.nn i k) (G.nn j l)]
  have t : act A (fun i j => 2*D.innerMass C*1 - load G Y (D.inLoad C) i -
      load G Y (D.inLoad C) j) ≤ Arcs.gone G (Y\C) (w-D.pay) := by
    apply le_trans _ z
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (q i j) (joined_nonneg h.toReady C i j)
  unfold A at t
  rw [act_minus,act_minus,join_const,row_join h.toReady,col_join h.toReady] at t
  rw [sq,rect_load]
  linarith only [t]
omit [Fintype V] in
lemma gone_cut (_nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G Y v = Arcs.gone G (Y\C) v + Arcs.gone G C v +
      2 * ∑ i ∈ Y\C,v i * holes G C v i := by
  have hh : ∑ i ∈ Y\C,v i * holes G C v i =
      (∑ i ∈ Y\C,v i)*(∑ i ∈ C,v i) - rect G C (Y\C) v v := by
    rw [rect_sym,rect_load,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sub,show (∑ i ∈ C,v i) - load G C v i = holes G C v i by
      linarith only [holes_add G C v i]]
  rw [hh,Arcs.gone,Arcs.gone,Arcs.gone,sq_split G sub,← sum_sdiff sub]
  ring
omit [Fintype V] in
lemma gone_increase (nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G (Y\C) v + 2*(∑ i ∈ Y\C,v i * holes G C v i) ≤ Arcs.gone G Y v := by
  have b : 0 ≤ Arcs.gone G C v := sub_nonneg.mpr (sq_upper _ (nv.mono sub))
  rw [gone_cut nv sub]
  linarith only [b]
omit [Fintype V] in
lemma gone_limit (nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G (Y\C) v ≤ Arcs.gone G Y v := by
  apply le_trans _ (gone_increase nv sub)
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) (sum_nonneg fun i hi => mul_nonneg (nv _ (mem_sdiff.mp hi).1)
    (sum_nonneg fun j hj => nv j (sub (mem_filter.mp hj).1)))
theorem returned (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + D.innerMass C^2 ≤ D.returned G Y + Arcs.gone G Y (w-D.pay) / 4 := by
  have m : sq G Y (D.inLoad C) ≤ rect G Y Y (D.inLoad C) D.pay :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.in_bounds C j).2 (h.in_bounds C i).1) (G.nn _ _)
  linarith only [h.collect,m,tensor_return h,gone_limit (G:=G) h.residual h.sub]
theorem half (h : D.Pattern G Y C w δ) :
    D.total^2/2 + 3/4 * Arcs.gone G Y (w-D.pay) ≤ D.returned G Y + Arcs.gone G Y (w-D.pay) := by
  linarith only [returned h,sq_nonneg (D.total-2*D.innerMass C)]
def SpreadBound (D : Arcs V W) (Y C : Finset V) (w : V → ℝ) (δ : ℝ) :=
  ∀ F ⊆ C, ∀ a : ℝ, let P := ∑ i ∈ F,D.pay i
    2*a*P-a^2*((∑ i ∈ Y\C,w i)-4*D.innerMass C)-P^2/(1-δ) ≤ ∑ i ∈ F, (w-D.pay) i
omit [Fintype V] in
lemma support_paid (h : D.Pattern G Y C w δ) (s : F ⊆ C) :
    ∑ i ∈ F,D.pay i = ∑ e ∈ D.E,if D.snd e ∈ F then D.wt e else 0 := by
  let v : V → ℝ := fun i => if i ∈ F then 1 else 0
  have e : ∑ i ∈ Y,D.pay i*v i = ∑ i ∈ F,D.pay i := by
    rw [← sum_sdiff (s.trans h.sub),sum_eq_zero (s:=Y\F) (fun i hi => by
      simp [v,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← e,Arcs.pay,h.integrate]
  exact sum_congr rfl fun i hi => by
    simp only [Arcs.cost,v,if_neg (fun e => h.side i hi (s e)),zero_add,mul_ite,mul_one,mul_zero]
omit [Fintype V] in
lemma norm_minor (pw : Positive Y w) (f x : V → ℝ) :
    2*(∑ i ∈ Y,x i*f i) - (∑ i ∈ Y,w i*(f i)^2) ≤ normCost Y w x := by
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have a := pw i hi
  apply (le_div_iff₀ a).mpr
  linarith only [sq_nonneg (w i*f i-x i)]
omit [Fintype V] in
theorem spread_of (h : D.Pattern G Y C w δ) (pw : Positive Y w)
    (ud : δ < 1) (t : V → ℝ) (nt : Nonneg Y t) (ub : ∀ i ∈ Y,t i ≤ 1)
    (off : ∀ i ∉ C,t i = 0)
    (p : ∀ v, normCost Y w (D.both v) - (∑ i ∈ Y,D.both v i*t i)^2/(1-δ) ≤
       normCost D.E D.wt v) : SpreadBound D Y C w δ := by
  intro F s a P
  let v := fun e => if D.snd e ∈ F then D.wt e else 2*a*D.away C e
  let f := fun i => if i ∈ C then if i ∈ F then (1:ℝ) else 0 else a
  have e : (∑ i ∈ Y, D.both v i*t i)^2 ≤ P^2 := by
    rw [h.integrate]
    unfold P
    rw [support_paid h s]
    apply pow_le_pow_left₀
    · refine sum_nonneg fun i hi => ?_
      unfold Arcs.cost v Arcs.away
      rw [off _ (h.side i hi),zero_add]
      by_cases b : D.snd i ∈ C
      · rw [if_pos b,mul_zero]
        apply mul_nonneg _ (nt _ (h.right i hi))
        split; exact h.pos.nn i hi; exact le_rfl
      rw [off _ b,mul_zero]
    refine sum_le_sum fun i hi => ?_
    unfold Arcs.cost v Arcs.away
    rw [off _ (h.side i hi),zero_add]
    by_cases b : D.snd i ∈ C
    · rw [if_pos b,mul_zero]
      split
      · exact mul_le_of_le_one_right (h.pos.nn i hi) (ub _ (h.right i hi))
      rw [zero_mul]
    rw [off _ b,mul_zero,if_neg (fun e => b (s e))]
  have r : (∑ i ∈ Y, w i*(f i)^2) = (∑ i ∈ Y\C,w i)*a^2+∑ i ∈ F,w i := by
    rw [← sum_sdiff h.sub,sum_mul]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [f,(mem_sdiff.mp hi).2]
    rw [← sum_sdiff s,sum_eq_zero (s:=C\F) (fun i hi => by
      simp [f,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [f,s hi,hi]
  have q : 2*(∑ i ∈ Y,D.both v i*f i) - normCost D.E D.wt v =
      (1+2*a)*P+4*a^2*D.innerMass C := by
    unfold P
    rw [h.integrate,normCost,support_paid h s,Arcs.innerMass,mul_sum,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have n := h.pos i hi
    simp only [v,Arcs.cost,f,Arcs.away,if_neg (h.side i hi)]
    by_cases g : D.snd i ∈ F
    · rw [if_pos g,if_pos (s g),if_pos g,if_pos g,if_pos (s g)]
      field_simp
      ring
    simp only [if_neg g]
    split <;> field_simp <;> ring
  have j := norm_minor pw f (D.both v)
  rw [r] at j
  simp only [Pi.sub_apply,sum_sub_distrib]
  unfold P at *
  linarith only [p v,q,j,div_le_div_of_nonneg_right e (sub_nonneg.mpr ud.le)]
open Game617 Desk Soft
open Arcs
omit [Fintype V] in
lemma split_return (h : D.Pattern G Y C w δ) :
    rect G C Y D.pay D.pay + (1/2)*rect G Y Y (D.inLoad C) D.pay ≤ D.returned G Y := by
  let v := fun i => if i ∈ C then load G Y D.pay i else 0
  have a : (∑ i ∈ Y,D.pay i*v i) = rect G C Y D.pay D.pay := by
    rw [← sum_sdiff h.sub,sum_eq_zero (s:=Y\C) (fun i hi => by simp [v,(mem_sdiff.mp hi).2]),
      zero_add,rect_load]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← a,Arcs.returned,rect_load,rect_load,gather_sum h.right,Arcs.inLoad,Arcs.pay,
    h.integrate,h.integrate,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : D.snd i ∈ C
  · simp [Arcs.away,e,Arcs.cost,v,h.side i hi,Arcs.pay]
  have j := mul_le_mul_of_nonneg_left (h.heavy _ hi e) (h.pos.nn _ hi)
  unfold Arcs.pay at j
  simp only [Arcs.away,if_neg e,Arcs.cost,v,Arcs.pay,if_neg (h.side i hi)]
  linarith only [j]
omit [Fintype V] in
lemma mixed (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + (1/2)*sq G Y (D.inLoad C) +
      (3/2)*rect G Y C (D.inLoad C) D.pay ≤ D.returned G Y := by
  have r := split_return h
  rw [rect_right G h.sub C D.pay D.pay,rect_right G h.sub Y (D.inLoad C) D.pay] at r
  have s : rect G C C D.pay D.pay = (D.total-D.innerMass C)^2 := by
    rw [← sq, sq_full h.cl,h.in_clique]
  have a (T : Finset V) (v : V → ℝ) :
      rect G C T (D.inLoad C) v = 0 := by
    rw [rect_load]
    exact sum_eq_zero fun i hi => by rw [h.in_off i hi,zero_mul]
  have b (v : V → ℝ) : rect G Y C v (D.inLoad C) = 0 := by rw [rect_sym,a]
  have u : sq G Y (D.inLoad C) ≤ rect G Y (Y\C) (D.inLoad C) D.pay := by
    rw [sq,rect_right G h.sub,b,add_zero]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.in_bounds C j).2 (h.in_bounds C i).1) (G.nn _ _)
  have q : rect G Y C (D.inLoad C) D.pay ≤ rect G C (Y\C) D.pay D.pay := by
    rw [rect_left G h.sub,a,add_zero,rect_sym G C]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.in_bounds C i).2 (h.pay_nn _)) (G.nn _ _)
  linarith only [r,s,u,q]
lemma unit_mix {j x y L r : ℝ} (nx : 0 ≤ x) (ny : 0 ≤ y) (hx : x ≤ j) (hy : y ≤ j)
    (r0 : 0 ≤ r) (r1 : r ≤ 3/2) (r2 : r ≤ 4*L*j) :
    r*j ≤ 3/2*(j-x+(j-y))+4*L*x*y := by
  have u := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  rcases (nx.trans hx).eq_or_lt with e|pj
  · rw [← e,show x=0 by linarith,show y=0 by linarith]
    norm_num
  apply le_of_mul_le_mul_left _ pj
  linarith only [mul_le_mul_of_nonneg_left u r0,
    mul_le_mul_of_nonneg_right r2 (mul_nonneg nx ny),
    mul_le_mul_of_nonneg_left r1 (mul_nonneg pj.le (add_nonneg
      (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)))]
omit [Fintype V] in
lemma collect_scaled (h : D.Pattern G Y C w δ) {ρ r : ℝ}
    (p : 0 ≤ ρ) (nr : 0 ≤ r) (ur : r ≤ 3/2) (u : r ≤ 4*ρ*(D.total-D.innerMass C)) :
    r*(D.total-D.innerMass C)*D.innerMass C ≤
       3/2*rect G Y C (D.inLoad C) D.pay +
       2*ρ * ∑ i ∈ Y\C,(w-D.pay) i * (holes G C D.pay i * holes G C D.pay i) := by
  have t := boundary h (holes G C D.pay)
  let j := D.total-D.innerMass C
  have b (i : V) : 0 ≤ holes G C D.pay i ∧ holes G C D.pay i ≤ j := by
    refine ⟨sum_nonneg (fun _ _ => h.pay_nn _),?_⟩
    unfold j
    rw [← h.in_clique]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => h.pay_nn _)
  have e (i : V) : load G C D.pay i = j - holes G C D.pay i := by
    unfold j
    linarith only [h.in_clique,holes_add G C D.pay i]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by positivity)))
  rw [Arcs.innerMass,rect_load,Arcs.inLoad,h.integrate,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [Arcs.cost,e,e]
  have a := b (D.fst i)
  have c := b (D.snd i)
  unfold j at *
  rw [← Arcs.innerMass]
  linarith only [mul_le_mul_of_nonneg_left
    (unit_mix a.1 c.1 a.2 c.2 nr ur u) ((h.away_bounds C).1 _ hi)]
omit [Fintype V] in
lemma cross_bound (h : D.Pattern G Y C w δ) (y : SpreadBound D Y C w δ)
    {l : ℝ} (pl : 0 < l) (k : (∑ i ∈ Y\C,w i)-4*D.innerMass C ≤ l) :
    2*(1/l-1/(1-δ))*(∑ i ∈ Y\C, (w-D.pay) i * (holes G C D.pay i * holes G C D.pay i)) +
      Arcs.gone G (Y\C) (w-D.pay) ≤ Arcs.gone G Y (w-D.pay) := by
  rw [add_comm]
  apply le_trans _ (gone_increase h.residual h.sub)
  refine add_le_add le_rfl ?_
  rw [mul_assoc,mul_sum,mul_sum _ _ (2:ℝ),mul_sum]
  apply sum_le_sum
  intro i hi
  let z := holes G C D.pay i
  have e := y (missed G C i) (filter_subset ..) (z/l)
  have v : (1/l-1/(1-δ))*(z*z) ≤ holes G C (w-D.pay) i := by
    change 2*(z/l)*z-(z/l)^2*((∑ i ∈ Y\C,w i)-4*D.innerMass C)-z^2/(1-δ) ≤ _ at e
    apply le_trans _ e
    have eq : (z/l)^2*l=z^2/l := by field_simp
    simp only [div_eq_mul_inv] at eq ⊢
    simp only [div_eq_mul_inv] at e
    linarith only [eq,mul_le_mul_of_nonneg_left k (sq_nonneg (z*l⁻¹))]
  have n := h.residual i (mem_sdiff.mp hi).1
  dsimp only [z] at v
  linarith only [mul_le_mul_of_nonneg_left v n]
theorem recover (h : D.Pattern G Y C w δ) (y : SpreadBound D Y C w δ)
    {l r : ℝ} (pl : 0 < l) (k : (∑ i ∈ Y\C,w i)-4*D.innerMass C ≤ l)
    (u : l ≤ 1-δ) (nr : 0 ≤ r) (ur : r ≤ 3/2)
    (cost : r*l*(1-δ) ≤ 4*(1-δ-l)*(D.total-D.innerMass C)) :
    (D.total-D.innerMass C)^2+D.innerMass C^2+r*(D.total-D.innerMass C)*D.innerMass C ≤
      D.returned G Y+Arcs.gone G Y (w-D.pay) := by
  have t := pl.trans_le u
  have c : r ≤ 4*(1/l-1/(1-δ))*(D.total-D.innerMass C) := by
    field_simp
    linarith only [cost]
  have b := collect_scaled h (sub_nonneg.mpr (one_div_le_one_div_of_le pl u)) nr ur c
  have n : 0 ≤ Arcs.gone G (Y\C) (w-D.pay) :=
    sub_nonneg.mpr (sq_upper _ (h.residual.mono sdiff_subset))
  linarith only [mixed h,tensor_return h,cross_bound h y pl k,b,n]
namespace Gain
variable {z q j n l S u a : ℝ}
structure Data (z q j n l S u : ℝ) : Prop where
  size : j+n=q
  nj : 0 ≤ j
  nn : 0 ≤ n
  row : q ≤ z
  cap : z ≤ 0.224
  sig : 0.94 ≤ S
  cover : j ≤ l
  bound : l+4*n ≤ 4.001*z
  paid : j^2+n^2 ≤ u
  extra : 0 < l → ∀ r, 0 ≤ r → r ≤ 3/2 → r*l*S ≤ 4*(S-l)*j →
    j^2+n^2+r*j*n ≤ u
namespace Data
variable (dta : Data z q j n l S u)
include dta
lemma nq : 0 ≤ q := dta.size ▸ add_nonneg dta.nj dta.nn
lemma alternative :
    q^2 ≤ u+1/2*j*n ∨
      ∀ t : ℝ, q^2 ≤ u+(2-8*t)*j*n+4*t^2*l*n+4*j^2*n/S := by
  have ps : 0 < S := by linarith only [dta.sig]
  have ls : l ≤ S := by linarith only [dta.bound,dta.nn,dta.cap,dta.sig]
  have e : q^2=j^2+n^2+2*j*n := by rw [← dta.size]; ring
  rcases (dta.nj.trans dta.cover).eq_or_lt with el|pl
  · have z : j=0 := by linarith only [el,dta.nj,dta.cover]
    left; linarith only [dta.paid,e,congrArg (· * n) z]
  let r := 4*(S-l)*j/(l*S)
  have nr : 0 ≤ r := div_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ls)) dta.nj) (mul_pos pl ps).le
  rcases le_total (3/2:ℝ) r with h|h
  · left
    have c := dta.extra pl (3/2) (by norm_num) le_rfl (by
      rw [mul_assoc]; exact (le_div_iff₀ (mul_pos pl ps)).mp h)
    linarith only [e,c]
  right
  have c := dta.extra pl r nr h (by
    rw [mul_assoc]; exact (div_mul_cancel₀ _ (mul_pos pl ps).ne').le)
  intro t
  have hh : (8*t*j-4*t^2*l)-4*j^2/S ≤ r*j := by
    unfold r
    field_simp
    linarith only [mul_nonneg ps.le (sq_nonneg (j-t*l))]
  have g := mul_le_mul_of_nonneg_right hh dta.nn
  rw [sub_mul,div_mul_eq_mul_div] at g
  linarith only [c,e,g]
end Data
end Gain
theorem gain {z : ℝ} (h : D.Pattern G Y C w δ) (s : SpreadBound D Y C w δ)
    (ud : δ ≤ 0.06) (qz : D.total ≤ z) (uz : z ≤ 0.224)
    (sz : (∑ i ∈ Y\C,w i) ≤ 4.001*z) :
    Gain.Data z D.total (D.total-D.innerMass C) (D.innerMass C)
      ((∑ i ∈ Y\C,w i)-4*D.innerMass C) (1-δ)
      (D.returned G Y + Arcs.gone G Y (w-D.pay)) := by
  have nn : 0 ≤ D.innerMass C := sum_nonneg (h.away_bounds C).1
  have nj : 0 ≤ D.total-D.innerMass C := by
    rw [← h.in_clique]
    exact sum_nonneg fun _ _ => h.pay_nn _
  refine ⟨by ring,nj,nn,qz,uz,by linarith only [ud],by linarith only [h.count],
    by linarith only [sz],?_,?_⟩
  · have a : 0 ≤ Arcs.gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ h.residual)
    linarith only [returned h,a]
  · intro pl r nr ur hr
    exact recover h s pl le_rfl (by linarith only [ud,uz,sz,nn]) nr ur hr
end Savings
end
end Packet617
namespace Game617
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {w : I → ℝ}
namespace Tester
variable (S : Tester I)
lemma payoff_adaptive (E : Finset (I × I)) (w : I → ℝ) {r : (I → ℝ) → I → ℝ} (hr : Continuous r) :
    Continuous (fun p : (I × I → ℝ) × ((I → ℝ) × Moment I) × (I → ℝ) =>
      S.payoff E w (r p.2.2) p.1 p.2.1 p.2.2) := by
  unfold payoff spend volume value price
  apply Continuous.add
  · fun_prop
  refine continuous_finsetSum _ fun e _ => Continuous.mul (Continuous.sub ?_ ?_) ?_
  · fun_prop
  · exact (S.cpair e).comp (by fun_prop :
      Continuous (fun p : (I × I → ℝ) × ((I → ℝ) × Moment I) × (I → ℝ) =>
        (p.2.2,p.2.1.2)))
  · fun_prop
end Tester
end
end Game617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Track
open Game617 Desk Soft Savings
variable [Fintype V]
variable {z γ ν β c k s j n : ℝ} {i : V}
open Arcs
def front (G : Web V) (Y : Finset V) (w t : V → ℝ) := holes G Y (main w t)
def deep (G : Web V) (Y : Finset V) (w t : V → ℝ) (z : ℝ) :=
  fun i => max 0 (front G Y w t i-z)
def price (G : Web V) (X Y : Finset V) (w l : V → ℝ) (z γ ν β : ℝ) (t : V → ℝ) :=
  fun i => γ*(l i-1)+ν*surplus G X w z i+β*deep G Y w t z i
omit [Fintype V] in
lemma continuous_price (G : Web V) (X Y : Finset V) (w l : V → ℝ) (z γ ν β : ℝ) :
    Continuous (price G X Y w l z γ ν β) := by
  unfold price deep front holes main Projected.piece
  fun_prop
omit [Fintype V] in
lemma front_eq (d : Cut Y t) (w : V → ℝ) (G : Web V) (i : V) :
    front G Y w t i = holes G (part Y t) (main w t) i := by
  unfold front holes
  have s : missed G (part Y t) i ⊆ missed G Y i := filter_subset_filter _ (part_sub ..)
  rw [← sum_sdiff s]
  have e (j : V) (hj : j ∈ missed G Y i\missed G (part Y t) i) : main w t j = 0 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    have h : j ∉ part Y t := fun u => b (mem_filter.mpr ⟨u,(mem_filter.mp a).2⟩)
    simp [main,Projected.piece,d.on_part h]
  rw [sum_eq_zero e,zero_add]
omit [Fintype V] in
lemma front_zero (d : Cut Y t) (cl : Full G (part Y t)) (w : V → ℝ)
    (hi : i ∈ part Y t) : front G Y w t i = 0 := by
  rw [front_eq d,holes]
  exact sum_eq_zero fun j hj =>
    ((mem_filter.mp hj).2 (cl i hi j (mem_filter.mp hj).1)).elim
omit [Fintype V] in
lemma deep_zero (d : Cut Y t) (cl : Full G (part Y t)) (w : V → ℝ) (nz : 0 ≤ z)
    (hi : i ∈ part Y t) : deep G Y w t z i = 0 := by
  unfold deep
  rw [front_zero d cl w hi,max_eq_left (by linarith : 0-z ≤ 0)]
omit [Fintype V] in
lemma paid_eq (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (z γ ν β : ℝ) :
    D.margin Y w (price G X Y w l z γ ν β t) =
      γ*D.defect Y w l + ν*D.margin Y w (surplus G X w z)+β*D.margin Y w (deep G Y w t z) := by
  unfold margin defect price
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
omit [Fintype V] in
lemma priced {L : V → ℝ} (h : Chart G Y w L t g δ θ A₀ D) :
    A₀+(∑ i ∈ part Y t,main w t i*L i)+(∑ i ∈ tail Y t,rem w t i*(g i+L i)) ≤
      D.total + D.margin Y w L := by
  have e : D.margin Y w L = (∑ i ∈ Y,w i*L i)-(∑ i ∈ Y,D.pay i*L i) := by
    rw [margin,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sub_mul .. 
  simp only [mul_add,sum_add_distrib]
  linarith only [h.value,h.cut.split w L,e]
end Track
namespace Infer
open Arcs Track Soft Game617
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
structure Plan (G : Web V) (X Y : Finset V) (w l t g : V → ℝ)
    (δ z γ ν β c k e T E P J H : ℝ) (D : Arcs V W) : Prop where
  survey : Survey G X Y w l t δ c k (1+e) T
  book : Chart G Y w (price G X Y w l z γ ν β t) t g δ 0.49998 P D
  tube : Savings.SpreadBound D Y (part Y t) w δ
  nz : 0 ≤ z
  nγ : 0 ≤ γ
  nν : 0 ≤ ν
  nβ : 0 ≤ β
  edge : c+k=1+z
  low : ∀ i ∈ X, 1+z ≤ load G X w i
  high : (∑ i ∈ X,w i * surplus G X w z i) ≤ H
  len : lengthCost (part Y t) (main w t) l = E
  gap : (∑ i ∈ part Y t, main w t i * surplus G X w z i) = J
  bad : D.total+D.margin Y w (price G X Y w l z γ ν β t) < z
namespace Plan
variable (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m
lemma pos : Positive Y w := m.survey.pos.mono m.survey.sub
lemma wc : Positive (part Y t) (main w t) := main_pos m.pos _
lemma wk : Positive (tail Y t) (rem w t) := rem_pos m.pos _
lemma nc : 0 ≤ c := m.survey.mass ▸ m.wc.nn.sum
lemma nk : 0 ≤ k := m.survey.other ▸ m.wk.nn.sum
lemma nP : 0 ≤ P := le_trans (sum_nonneg fun i hi =>
  mul_nonneg (m.wc.nn i hi) (m.book.positive _ (part_sub _ _ hi))) m.book.allocated
lemma nE : 0 ≤ E := m.len ▸ len_nonneg m.wc.nn fun i hi =>
  m.survey.len i (m.survey.sub (part_sub _ _ hi))
lemma nH : Nonneg X (surplus G X w z) := fun _ hi => sub_nonneg.mpr (m.low _ hi)
lemma nJ : 0 ≤ J := m.gap ▸ sum_nonneg fun _ hi =>
  mul_nonneg (m.wc.nn _ hi) (m.nH _ (m.survey.sub (part_sub _ _ hi)))
lemma degree : (∑ i ∈ tail Y t,rem w t i * surplus G X w z i) ≤ H-J := by
  rw [le_sub_iff_add_le',← m.gap,m.book.cut.split]
  exact le_trans (sum_le_sum_of_subset_of_nonneg m.survey.sub fun _ hi _ =>
    mul_nonneg (m.survey.pos.nn _ hi) (m.nH _ hi)) m.high
lemma length : (∑ i ∈ tail Y t,rem w t i * (l i-1)) ≤ T-E := by
  rw [le_sub_iff_add_le',← m.len,lengthCost]
  rw [m.book.cut.split w (fun i => l i-1)]
  exact m.survey.up
lemma nL : Nonneg Y (price G X Y w l z γ ν β t) :=
  fun i hi => add_nonneg (add_nonneg
    (mul_nonneg m.nγ (sub_nonneg.mpr (m.survey.len i (m.survey.sub hi))))
    (mul_nonneg m.nν (m.nH i (m.survey.sub hi)))) (mul_nonneg m.nβ (le_max_left ..))
lemma paid : ∑ i ∈ part Y t,main w t i * price G X Y w l z γ ν β t i = γ*E+ν*J := by
  rw [← m.len,← m.gap,lengthCost,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  unfold price
  rw [deep_zero m.book.cut m.book.cl w m.nz hi]
  ring
lemma last : (∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i)) +
    P+(γ*E+ν*J) ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t) := by
  rw [← m.paid]
  linarith only [priced m.book]
lemma cost : 0.24999*k + P+(γ*E+ν*J) +
     (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 < z := by
  have v : 0.24999*k + (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 ≤
      ∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i) := by
    rw [← m.survey.other,mul_sum,sum_div,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (m.book.large i hi) (m.wk.nn _ hi)]
  linarith only [v,m.last,m.bad]
lemma budget : 0.24999*k + P+(γ*E+ν*J) < z := by
  have t : 0 ≤ ∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i :=
    sum_nonneg fun i hi => mul_nonneg (m.wk.nn _ hi) (m.nL _ (tail_sub _ _ hi))
  linarith only [m.cost,t]
lemma length_surcharge :
    γ*(∑ i ∈ tail Y t,rem w t i * (l i - 1)) ≤ 2*(z-0.24999*k-P-γ*E-ν*J) := by
  have g : γ*(∑ i ∈ tail Y t,rem w t i * (l i - 1)) ≤
      ∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (m.wk.nn _ hi)
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg m.nν (m.nH i (m.survey.sub (tail_sub _ _ hi))))) (le_add_of_nonneg_right
        (mul_nonneg m.nβ (le_max_left ..)))
  linarith only [g,m.cost]
lemma high_cost (hi : i ∈ tail Y t) :
    1 ≤ 4.001*g i+2.001*price G X Y w l z γ ν β t i := by
  linarith only [m.book.large i hi,m.nL i (tail_sub _ _ hi)]
lemma point (hi : i ∈ tail Y t) :
    Point δ z γ ν β c k e P (γ*E+ν*J) (variance Y w t) J (l i-1)
      (surplus G X w z i) (front G Y w t i)
      (1-g i-price G X Y w l z γ ν β t i) := by
  have yi := tail_sub _ _ hi
  let C := part Y t
  let F := missed G C i
  have s : F ⊆ C := filter_subset ..
  have fe := front_eq m.book.cut w G i
  refine ⟨?_,?_,sub_nonneg.mpr (m.survey.len i (m.survey.sub yi)),m.nH i (m.survey.sub yi),
    ?_,?_,?_,?_⟩
  · rw [fe]
    exact sum_nonneg (m.wc.nn.mono s)
  · rw [fe,← m.survey.mass]
    exact sum_le_sum_of_subset_of_nonneg s fun _ hj _ => m.wc.nn _ hj
  · have a := m.survey.common m.low hi
    dsimp only at a
    rw [fe,← m.gap]
    linarith only [a]
  · unfold price deep
    linarith only [m.book.positive i yi]
  · have a := m.book.large _ hi
    unfold price deep at a ⊢
    linarith only [a]
  intro κ b pk u hc hb
  let L := price G X Y w l z γ ν β t
  have a := m.book.sharp _ yi κ b pk u (m.survey.mass.le.trans hc) hb
  have b : (∑ j ∈ F,main w t j * L j) ≤ γ*E+ν*J := by
    apply le_trans _ m.paid.le
    exact sum_le_sum_of_subset_of_nonneg s fun _ hj _ =>
      mul_nonneg (m.wc.nn _ hj) (m.nL _ (part_sub _ _ hj))
  dsimp only [L,F,C] at b
  simp only [mul_sub _ (1-price _ _ _ _ _ _ _ _ _ _ _) _,sum_sub_distrib,← sum_mul] at a
  unfold price deep at a b ⊢
  rw [fe] at a ⊢
  unfold denom holes at a ⊢
  linarith only [a,b]
def exact0 (f : ℝ) : ℝ := if f=0 then 1 else 0
lemma variance_dual (a : ℝ) :
    variance Y w t ≤
      a^2*(∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i)) +
      (1-a)^2*(4.001*P+2.001*(γ*E+ν*J)) := by
  let L := price G X Y w l z γ ν β t
  have r : (∑ i ∈ part Y t,rem w t i) ≤
      ∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i) := by
    rw [m.book.cut.rem_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (part_sub Y t) ?_)
    · exact sum_le_sum fun i hi => by
        rw [front_zero m.book.cut m.book.cl w hi]; simp [exact0]
    intro i hi _
    exact mul_nonneg (mul_nonneg (m.pos.nn _ hi) (sub_nonneg.mpr (m.book.cut.ub _))) (by
      unfold exact0; split <;> norm_num)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left r (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left m.book.allocated
    (by norm_num : (0:ℝ)≤4.001)) (mul_le_mul_of_nonneg_left m.paid.le (by norm_num : (0:ℝ)≤2.001)))
      (sq_nonneg _)))
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have s := part_sub _ _ hi
  have n := m.pos.nn i s
  have y := m.wc.nn i hi
  have n₁ := m.book.positive i s
  have n₂ := m.nL i s
  rcases (m.book.cut.ub i).eq_or_lt with b|b
  · change w i*t i*(1-t i) ≤ _
    rw [b,sub_self,mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg n (sub_nonneg.mpr (m.book.cut.ub _))))
      (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg y n₁))
        (mul_nonneg (by norm_num) (mul_nonneg y n₂))))
  have g := m.high_cost (i:=i) (mem_filter.mpr ⟨s,b⟩)
  have e := mul_le_mul_of_nonneg_left g (mul_nonneg (sq_nonneg (1-a)) y)
  unfold main Projected.piece at e ⊢
  unfold rem
  linarith only [e,mul_nonneg n (sq_nonneg (t i-a))]
lemma et : E ≤ T := by
  have n : 0 ≤ ∑ i ∈ tail Y t,rem w t i * (l i-1) :=
    sum_nonneg fun _ hi =>
      mul_nonneg (m.wk.nn _ hi) (sub_nonneg.mpr (m.survey.len _ (m.survey.sub (tail_sub _ _ hi))))
  linarith only [n,m.length]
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
def priceCap (a : Rates) (δ z _γ c k T E P B J F H : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+a.Q*c) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+a.O*c) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-0.24999*k-P-B))-a.V*F
def bill (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*sqFee δ c k T E f u x s + a.B*boxFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u)-a.V*Plan.exact0 f
def Claim (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) ∧
      k*(r-bill a δ γ c k T E u h f x y s t) + priceCap a δ z γ c k T E P B J F H ≤
        R + (k-z)+P+B
namespace Plan
variable (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m
def rate (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  bill a δ γ c k T E (l i-1) (surplus G X w z i) (front G Y w t i) (x i) (y i) (p i) (q i)
lemma sum_rate {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (n : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Bonus G X Y w t p c (1+e) z a.Q) (q' : Bonus G X Y w t q c (1+e) z a.O) :
    (∑ i ∈ tail Y t,rem w t i * rate G X Y w l t δ z γ c k T E a x y p q i) ≤
      priceCap a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold priceCap
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (m.survey.square n u p' m.len) as')
    (mul_le_mul_of_nonneg_left (m.survey.box_bound n' u' q' m.len) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show γ*(∑ i ∈ tail Y t,rem w t i * (l i-1)) ≤
      2*(z-0.24999*k-P-(γ*E+ν*J)) by linarith only [m.length_surcharge]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold rate bill
    rw [front_eq m.book.cut]
    ring)
theorem apply_claim (pk : 0 < k) {a : Rates}
    (claim : Claim a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2 _ _ _ _ (m.point hi)
  let cap := priceCap a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H
  let cost := rate G X Y w l t δ z γ c k T E a x y p q
  have bp : Bonus G X Y w t p c (1+e) z a.Q := by
    refine ⟨claim.1.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Bonus G X Y w t q c (1+e) z a.O := by
    refine ⟨claim.1.2.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    m.sum_rate claim.1 nx ux ny uy bp bq
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+P+(γ*E+ν*J)) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (m.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := m.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,m.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * cost i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← m.survey.other]
      conv_rhs => rhs; lhs; rw [← m.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]
lemma outside_price : 0 ≤ (1-δ)*c*(1-c)+δ*(2*c+T)*E := by
  have p : Bonus G X Y w t (fun _ => 0) c (1+e) z 0 := ⟨le_rfl,fun i _ => by simp⟩
  simpa [sqFee] using m.survey.square (fun _ _ => (le_rfl : (0:ℝ) ≤ 0))
    (fun _ _ => zero_le_one) p m.len
lemma powerful (high : δ*(2+T) ≤ (1-δ)*γ) (ud : δ < 1) : 0 < k := by
  by_contra! no
  have b : 1 ≤ c := by linarith only [no,m.edge,m.nz]
  have n := m.nE.trans m.et
  have h : δ*(2*c+T) ≤ (1-δ)*γ*c := by
    linarith only [mul_le_mul_of_nonneg_right high m.nc,
      mul_le_mul_of_nonneg_left b (mul_nonneg m.survey.lo n)]
  have g : γ*E < z := by linarith only [m.budget,m.nk,m.nP,mul_nonneg m.nν m.nJ]
  linarith only [m.outside_price,mul_le_mul_of_nonneg_right h m.nE,
    mul_lt_mul_of_pos_left (lt_of_lt_of_le g (by linarith only [m.edge,no] : z ≤ c-1))
      (mul_pos (sub_pos.mpr ud) (zero_lt_one.trans_le b))]
end Plan
end Infer
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Sharp
open Arcs
def Gap (X : Finset V) (l : V → ℝ) := ∀ i ∈ X, l i = 1 ∨ 2 ≤ l i
namespace Gap
lemma one (X : Finset V) : Gap X (fun _ => 1) := fun _ _ => .inl rfl
lemma mono (g : Gap X l) (s : Y ⊆ X) : Gap Y l := fun i hi => g i (s hi)
lemma lower (g : Gap X l) (i : V) (hi : i ∈ X) : 1 ≤ l i := by rcases g i hi with h|h <;> linarith
lemma update (g : Gap X l) (h : D.Ready G Y) (s : Y ⊆ X) :
    Gap ((X\Y).disjSum D.E) (D.newL l) := by
  rintro (i|i) hi
  · exact g i (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
  have a := inr_mem_disjSum.mp hi
  right
  change 2 ≤ l (D.fst i)+l (D.snd i)
  linarith only [g.lower _ (s (h.left _ a)),g.lower _ (s (h.right _ a))]
end Gap
variable {T m d M S u b c : ℝ}
def den (δ T : ℝ) := (1-δ)^2+δ*T
def due (δ T : ℝ) := T*(2-3*δ+T)
def cut (δ T : ℝ) := δ*(1-δ+T)
lemma cutoff (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) :
    0 < den δ T ∧ 0 ≤ cut δ T ∧ cut δ T ≤ den δ T := by
  have h : 0 < 1-δ := by linarith
  unfold den cut
  refine ⟨by positivity,by positivity,?_⟩
  linarith only [mul_nonneg h.le (by linarith only [ud] : 0 ≤ 1-2*δ)]
lemma identity (δ T m M b c : ℝ) (hb : b = den δ T) (hc : c = cut δ T) :
    let X := b*(m-1)-δ*due δ T
    (b*m-c*M)^2 - (1-δ)*(b^2*m-(2*b*c-c^2)*M) -
      δ*(b*(m+T)-c*(M+T))^2 =
      (1-δ)*((X+c*(T-M))^2+b*X+c^2*(T-M)) := by
  intro X
  simp only [X,hb,hc,den,due,cut]
  ring
lemma scalar (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) (u : M ≤ T)
    (hb : b = den δ T) (hc : c = cut δ T)
    (test : (b*m-c*M)^2 ≤ (1-δ)*(b^2*m-(2*b*c-c^2)*M)+δ*(b*(m+T)-c*(M+T))^2) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have p : 0 < 1-δ := by linarith
  have a := (cutoff pd ud nt).1
  have i := identity δ T m M b c hb hc
  dsimp only at i
  by_contra! h
  rw [← hb] at a h
  have v := mul_pos p (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (sq_nonneg (b*(m-1)-δ*due δ T + c*(T-M))) (mul_pos a (sub_pos.mpr h)))
      (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr u)))
  linarith only [v,i,test]
def long (l : V → ℝ) (i : V) : ℝ := if l i = 1 then 0 else 1
def tweak (w l : V → ℝ) (b c : ℝ) (i : V) := w i * (b-c*long l i)
lemma estimate (p : Pal G X w l δ) (pw : Positive X w) (g : Gap X l)
    (cl : Full G X) (pd : 0 ≤ δ) (ud : δ ≤ 1/2)
    (mass : ∑ i ∈ X,w i = m) (len : lengthCost X w l = T) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have nt : 0 ≤ T := len ▸ len_nonneg pw.nn g.lower
  let M := ∑ i ∈ X,w i * long l i
  have u : M ≤ T := by
    rw [← len]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pw.nn _ hi)
    rcases g i hi with e|e
    · simp [long,e]
    unfold long; split <;> linarith only [e]
  let b := den δ T
  let c := cut δ T
  obtain ⟨ab,nc,cb⟩ := cutoff pd ud nt
  have n : Nonneg X (tweak w l b c) := by
    intro i hi
    apply mul_nonneg (pw.nn _ hi)
    unfold long b c
    split <;> linarith only [cb,ab]
  have cost : normCost X w (tweak w l b c) = b^2*m-(2*b*c-c^2)*M := by
    unfold normCost M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e := pw i hi
    unfold tweak long
    split <;> field_simp <;> ring
  have sum : ∑ i ∈ X, tweak w l b c i = b*m-c*M := by
    unfold M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold tweak; ring
  have t : ∑ i ∈ X,l i*tweak w l b c i = b*(m+T)-c*(M+T) := by
    unfold M
    rw [← mass,← len,lengthCost,← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold tweak long
    split
    · rw [‹l i=1›]; ring
    ring
  have q := p _ n
  rw [sq_full cl,sum,cost,t] at q
  exact scalar pd ud nt u rfl rfl q
lemma line (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (nt : 0 ≤ T) :
    due δ T ≤ den δ T * ((2+1.04*δ+T)*T) := by
  have h : (2-3*δ+T) ≤ den δ T * (2+1.04*δ+T) := by
    unfold den
    linarith only [mul_le_mul_of_nonneg_left ud pd,pow_nonneg pd 3,
      mul_nonneg pd (sq_nonneg T),mul_nonneg (sq_nonneg δ) nt,pd]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h nt).trans_eq (by ring) |>.trans' (by unfold due; exact le_of_eq (by ring))
lemma last (s : System G X w l δ 1) (g : Gap X l)
    (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (len : lengthCost X w l = T) :
    (∑ i ∈ X,w i) ≤ 1+δ*((2+1.04*δ+T)*T) := by
  have nt : 0 ≤ T := len ▸ len_nonneg s.pos.nn s.len
  have a := estimate s.pal s.pos g s.clique pd (by linarith) rfl len
  apply le_of_mul_le_mul_left _ (cutoff pd (by linarith : δ ≤ 1/2) nt).1
  linarith only [a,mul_le_mul_of_nonneg_left (line pd ud nt) pd]
end Sharp
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
namespace Bright
open Finset Bits.Lamp Infer
open scoped Classical
noncomputable section
variable {δ z γ ν β c k e P B F J u h f r t b s m Y R U L a d w v p q x o i κ : ℝ}
lemma denom_pos (pb : 1 ≤ b) (nt : 0 ≤ t) (ut : t ≤ 1) (p : 0 < κ) :
    0 < denom b κ t := by
  have nn : 0 ≤ 1-t/b := sub_nonneg.mpr ((div_le_one (by linarith : 0 < b)).mpr (ut.trans pb))
  unfold denom
  rcases nt.eq_or_lt with y|y
  · rw [← y]; simpa
  positivity
lemma fraction_error {b' : ℝ} (pb : 1 ≤ b) (ub : b ≤ b')
    (nt : 0 ≤ t) (low : t*b' = f*b+t*L) (nl : 0 ≤ L) :
    0 ≤ t/b-f/b' ∧ t/b-f/b' ≤ t*L := by
  have p : 0 < b := by linarith
  have q := p.trans_le ub
  have one : 1 ≤ b*b' := one_le_mul_of_one_le_of_one_le pb (pb.trans ub)
  have eq : t/b-f/b'=t*L/(b*b') := by field_simp; linarith only [low]
  rw [eq]
  exact ⟨by positivity,div_le_self (by positivity) one⟩
lemma ratio {b' : ℝ} (pb : 1 ≤ b) (ub : b ≤ b') (nt : 0 ≤ t) (ut : t ≤ 1)
    (tf : t ≤ f) (low : t*b' = f*b+t*L) (nl : 0 ≤ L)
    (nw : 0 ≤ w) (uw : w ≤ 1) (pk : 0 < κ) (kc : κ ≤ k)
    (nb : 0 ≤ B) (pay : denom b' κ f*r ≤ κ*(1-f/b')*w+B) :
    r ≤ (κ*(1-t/b)*w+B)/denom b κ t + k*L := by
  obtain ⟨a,y⟩ := fraction_error pb ub nt low nl
  let D := denom b κ t
  let D' := denom b' κ f
  have p : 0 < D := denom_pos pb nt ut pk
  have v : 0 ≤ 1-t/b := sub_nonneg.mpr ((div_le_one (by linarith : 0 < b)).mpr (ut.trans pb))
  have l : t ≤ D := le_add_of_nonneg_right (mul_nonneg pk.le v)
  have d : D ≤ D' := by
    unfold D D' denom
    linarith only [tf,mul_nonneg pk.le a]
  have ax : t*(1-f/b') - f*(1-t/b) ≤ t*t*L := by
    linarith only [mul_le_mul_of_nonneg_left y nt,
      mul_le_mul_of_nonneg_right tf v]
  have wx : (t*(1-f/b')-f*(1-t/b))*w ≤ t*t*L :=
    le_trans (mul_le_mul_of_nonneg_right ax nw) (mul_le_of_le_one_right (by positivity) uw)
  have kx := mul_le_mul_of_nonneg_left wx pk.le
  have fine : κ*(t*t*L) ≤ D*D'*(k*L) := by
    have pd : 0 < D' := p.trans_le d
    calc
      _ = t*t*(κ*L) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul l (l.trans d) nt p.le)
        (mul_le_mul_of_nonneg_right kc nl) (mul_nonneg pk.le nl) (by positivity)
  rw [← sub_le_iff_le_add,le_div_iff₀ p]
  apply le_of_mul_le_mul_left _ (p.trans_le d)
  have h : D*(κ*(1-f/b')*w)-D'*(κ*(1-t/b)*w) =
      κ*((t*(1-f/b')-f*(1-t/b))*w) := by unfold D D' denom; ring
  change D'*r ≤ _ at pay
  linarith only [mul_le_mul_of_nonneg_left pay p.le, mul_le_mul_of_nonneg_right d nb,
    h,kx,fine]
lemma point_bounds (h₀ : Point δ z γ 0 0 c k e P B F J u h f r) :
    r ≤ 1-γ*u ∧ r ≤ 0.75001-γ*u/2 := by
  simpa using And.intro h₀.cap h₀.large
lemma priced (h₀ : Point δ z γ 0 0 c k e P B F J u h f r)
    (no : 0 ≤ o) (uo : o ≤ 1) :
    r+(γ*u-min 1 (γ*u)) ≤ bar o (min 1 (γ*u)) := by
  obtain ⟨a,b⟩ := point_bounds h₀
  unfold bar
  rcases le_total 1 (γ*u) with e|e
  · rw [min_eq_left e]
    linarith only [a,uo]
  · rw [min_eq_right e]
    linarith only [mul_le_mul_of_nonneg_left a no,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr uo)]
lemma centered (h₀ : Point δ z γ 0 0 c k e P B F J u h f r)
    (nu : 0 ≤ γ*u) (nb : 0 ≤ B) (np : 0 ≤ P)
    (pb : 1 ≤ b) (ub : c ≤ max 1 c*b+L)
    (ul : 1-δ+F ≤ max 1 c*b+L) (nl : 0 ≤ L)
    (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f = max 1 c*t)
    (pk : 0 < κ) (kc : κ ≤ k) (uk : k ≤ 1) :
    r+(γ*u-min 1 (γ*u)) ≤ P/κ +
      (κ*(1-t/b)*(1-min 1 (γ*u))+B)/denom b κ t + k*L := by
  have kb := pk.trans_le kc
  have v : 0 ≤ 1-t/b := sub_nonneg.mpr ((div_le_one (by linarith : 0 < b)).mpr (ut.trans pb))
  have dp := denom_pos pb nt ut pk
  have w : b ≤ max 1 c*b+L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_left (by linarith) (le_max_left ..)) nl
  rcases le_total 1 (γ*u) with e|e
  · rw [min_eq_left e,sub_self,mul_zero,zero_add]
    apply le_trans (b:=0)
    · linarith only [(point_bounds h₀).1]
    positivity
  rw [min_eq_right e,sub_self,add_zero]
  have p := h₀.test _ _ pk (kc.trans (uk.trans (pb.trans w))) ub ul
  simp only [zero_mul,add_zero] at p
  have g := ratio pb w nt ut
    (show t ≤ f by rw [eq]; exact le_mul_of_one_le_left nt (le_max_left ..))
    (by rw [eq]; ring) nl (sub_nonneg.mpr e) (sub_le_self 1 nu) pk kc nb p
  linarith only [g]
lemma piece {w : ℝ} (pb : 1 ≤ b) (nt : 0 ≤ t) (ut : t ≤ 1)
    (pk : 0 < k) (ny : 0 ≤ Y) (pq : 0 < q) (eq : κ=q*k/(1+2*Y)) :
    k*(p*((κ*(1-t/b)*(1-w)+B)/denom b κ t)+(1-p)*bar o w) =
      k*blend b Y p q k t w o+B*share b Y p q k t := by
  have pn : 0 < 1+2*Y := by positivity
  have b0 : 0 < b := by linarith
  have pκ := eq.symm ▸ (by positivity : 0 < q*k/(1+2*Y))
  have dp := denom_pos pb nt ut (show 0 < κ from pκ)
  have v : (1+2*Y)*b*t+q*k*(b-t) = (1+2*Y)*b*denom b κ t := by
    unfold denom
    rw [eq]
    field_simp
  unfold blend share
  rw [v]
  generalize denom b κ t = y at dp ⊢
  rw [eq]
  field_simp
  ring
lemma mixed (h₀ : Point δ z γ 0 0 c k e P B F J u h f r)
    (nu : 0 ≤ γ*u) (nb : 0 ≤ B) (np : 0 ≤ P)
    (pb : 1 ≤ b) (ub : c ≤ max 1 c*b+L)
    (ul : 1-δ+F ≤ max 1 c*b+L) (nl : 0 ≤ L)
    (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f = max 1 c*t)
    (pk : 0 < k) (uk : k ≤ 1) (ny : 0 ≤ Y)
    (lp : 0 ≤ p) (up : p ≤ q) (pq : 0 < q) (uq : q ≤ 1)
    (no : 0 ≤ o) (uo : o ≤ 1) :
    k*(r+(γ*u-min 1 (γ*u))) ≤
      k*blend b Y p q k t (min 1 (γ*u)) o + B*share b Y p q k t +
      (1+2*Y)*P+k^2*L := by
  let N := 1+2*Y
  let A := q*k/N
  have pn : 0 < N := by unfold N; positivity
  have pa : 0 < A := by unfold A; positivity
  have ua : A ≤ k := by
    unfold A
    rw [div_le_iff₀ pn]
    unfold N
    linarith only [mul_le_mul_of_nonneg_right uq pk.le,mul_nonneg pk.le ny]
  have h1 := centered h₀ nu nb np pb ub ul nl nt ut eq pa ua uk
  have h2 := priced h₀ no uo
  have h3 := piece (o:=o) (w:=min 1 (γ*u)) (p:=p) (B:=B) (κ:=A) pb nt ut pk ny pq rfl
  have h4 : k*p*(P/A) ≤ (1+2*Y)*P := by
    unfold A N
    field_simp
    linarith only [mul_le_mul_of_nonneg_right up np]
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h1 (mul_nonneg pk.le lp),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg pk.le (sub_nonneg.mpr (up.trans uq))),
    mul_le_mul_of_nonneg_right (up.trans uq) (mul_nonneg (sq_nonneg k) nl)]
end
end Bright
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Climb
open Arcs Track Soft Infer Bright Strong
variable {z γ c d e T J H P K Q k : ℝ}
lemma rest_le (u : Cut Y t) (p : Positive Y w) :
    (∑ i ∈ Y\part Y t, w i) ≤ ∑ i ∈ tail Y t,rem w t i := by
  have j := u.rest w (fun _ => 1)
  simp only [mul_one] at j
  rw [j]
  exact le_add_of_nonneg_right (sum_nonneg fun i hi =>
    mul_nonneg (p.nn i (part_sub _ _ hi)) (sub_nonneg.mpr (u.ub i)))
lemma def_le (h : System G X w l δ a) (sub : Y ⊆ X)
    (v : D.Valid G Y w δ) : D.defect Y w l ≤ lengthCost X w l := by
  apply le_trans _ (len_mono h.pos.nn h.len sub)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (sub_le_self _ (v.pay_nn _)) (sub_nonneg.mpr (h.len i (sub hi)))
end Climb
end
end Packet617
end Bounty

namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Multiply
open Strong
variable {n : ℕ}
def extend (G : Web V) (n : ℕ) : Web (V × Fin n) where
  link i j := G.link i.1 j.1
  diag _ := G.diag _
  sym := G.sym
def copies (X : Finset V) (n : ℕ) := X ×ˢ (univ : Finset (Fin n))
def divide (w : V → ℝ) (n : ℕ) (j : V × Fin n) := w j.1/n
def combine (f : V × Fin n → ℝ) (i : V) := ∑ j, f (i,j)
def same (l : V → ℝ) (n : ℕ) (i : V × Fin n) := l i.1
lemma member {j : V × Fin n} : j ∈ copies X n ↔ j.1 ∈ X := by simp [copies]
lemma fold_sum (X : Finset V) (f : V × Fin n → ℝ) :
    ∑ i ∈ copies X n, f i = ∑ i ∈ X, combine f i := sum_product .. 
lemma fold_load (G : Web V) (X : Finset V) (v : V × Fin n → ℝ) (i : V × Fin n) :
    load (extend G n) (copies X n) v i = load G X (combine v) i.1 := by
  rw [load,fold_sum,load]
  exact sum_congr rfl fun j _ => by rw [combine,combine,sum_mul]; rfl
lemma fold_sq (G : Web V) (X : Finset V) (v : V × Fin n → ℝ) :
    sq (extend G n) (copies X n) v = sq G X (combine v) := by
  rw [sq,rect_load,fold_sum,sq,rect_load]
  refine sum_congr rfl fun j _ => ?_
  simp only [combine,fold_load,sum_mul]
lemma fold_len (X : Finset V) (l : V → ℝ) (v : V × Fin n → ℝ) :
    ∑ i ∈ copies X n,same l n i * v i = ∑ i ∈ X,l i * combine v i := by
  rw [fold_sum]
  exact sum_congr rfl fun j _ => by rw [combine,combine,mul_sum]; rfl
lemma lower {v : V × Fin n → ℝ} (nn : Nonneg (copies X n) v) : Nonneg X (combine v) :=
  fun _ hi => sum_nonneg fun _ _ => nn _ (member.mpr hi)
lemma cap (h : Cap G X a) (n : ℕ) : Cap (extend G n) (copies X n) a := by
  intro I s f
  have inj : Set.InjOn Prod.fst (↑I : Set (V × Fin n)) := by
    intro i hi j hj a
    exact by_contra fun ne => f _ hi _ hj ne (show G.link i.1 j.1 by rw [a]; exact G.diag _)
  rw [← card_image_of_injOn inj]
  apply h
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact member.mp (s hj)
  intro i hi j hj ne
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  exact f k hk m hm fun e => ne (congrArg Prod.fst e)
variable [NeZero n]
lemma fold_divide (w : V → ℝ) (n : ℕ) [NeZero n] : combine (divide w n) = w := by
  ext i
  simp only [combine,divide,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)
omit [NeZero n] in
lemma norm_le (nw : Positive X w) (v : V × Fin n → ℝ) :
    normCost X w (combine v) ≤ normCost (copies X n) (divide w n) v := by
  rw [normCost,normCost,fold_sum]
  refine sum_le_sum fun i hi => ?_
  have p := nw i hi
  have q := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => v (i,j))
  rw [card_univ,Fintype.card_fin] at q
  simp only [combine,divide,← sum_div]
  field_simp
  linarith only [q]
lemma system (h : System G X w l δ a) (ud : δ ≤ 1) (n : ℕ) [NeZero n] :
    System (extend G n) (copies X n) (divide w n) (same l n) δ a := by
  refine ⟨fun _ hi => div_pos (h.pos _ (member.mp hi)) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)),
    fun _ hi => h.len _ (member.mp hi),cap h.cap n,?_⟩
  intro u nn
  rw [fold_sq,fold_len]
  exact (h.pal _ (lower nn)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (norm_le h.pos u) (sub_nonneg.mpr ud)) _)
lemma box (h : Box G X w l δ) (n : ℕ) [NeZero n] :
    Box (extend G n) (copies X n) (divide w n) (same l n) δ := by
  intro u nn p
  rw [fold_sq,fold_len]
  apply h _ (lower nn)
  conv_rhs => rw [← fold_divide w n]
  exact fun _ hi => sum_le_sum fun _ _ => p _ (member.mpr hi)
omit [NeZero n] in
lemma gap (h : Sharp.Gap X l) (n : ℕ) : Sharp.Gap (copies X n) (same l n) :=
  fun _ hi => h _ (member.mp hi)
lemma total (X : Finset V) (w : V → ℝ) (n : ℕ) [NeZero n] :
    (∑ i ∈ copies X n, divide w n i) = ∑ i ∈ X, w i := by rw [fold_sum,fold_divide]
lemma energy_eq (G : Web V) (X : Finset V) (w : V → ℝ) (a n : ℕ) [NeZero n] :
    energy (extend G n) (copies X n) (divide w n) a = energy G X w a := by
  rw [energy,energy,total,fold_sq,fold_divide]
lemma length_eq (X : Finset V) (w l : V → ℝ) (n : ℕ) [NeZero n] :
    lengthCost (copies X n) (divide w n) (same l n) = lengthCost X w l := by
  rw [lengthCost,lengthCost,fold_sum]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin n,divide w n (i,j)*(l i-1)) = _
  rw [← sum_mul]
  exact congrArg (·*(l i-1)) (congrFun (fold_divide w n) i)
omit [NeZero n] in
lemma row_eq (G : Web V) (X : Finset V) (x : V × Fin n) :
    row (extend G n) (copies X n) x = copies (row G X x.1) n := by
  ext j
  simp only [row,mem_filter,member]
  rfl
def ramp (n : ℕ) (t : V → ℝ) (i : V × Fin n) :=
  min 1 (max 0 ((n:ℝ)*t i.1-i.2.val))
omit [NeZero n] in
lemma ramp_cont (V : Type) (n : ℕ) : Continuous (ramp (V:=V) n) := by
  unfold ramp
  fun_prop
omit [NeZero n] in
lemma ramp_low (n : ℕ) (t : V → ℝ) : 0 ≤ ramp n t := fun _ => le_min zero_le_one (le_max_left ..)
omit [NeZero n] in
lemma ramp_top (n : ℕ) (t : V → ℝ) : ramp n t ≤ fun _ => 1 := fun _ => min_le_left ..
omit [NeZero n] in
lemma on {i : V × Fin n} (h : 0 < ramp n t i) : 0 < (n:ℝ)*t i.1-i.2.val :=
  lt_of_not_ge fun g => by simp [ramp,max_eq_left g] at h
omit [NeZero n] in
lemma below {i : V × Fin n} (h : ramp n t i < 1) : (n:ℝ)*t i.1-i.2.val < 1 := by
  by_contra! g
  exact (not_lt.mpr (le_min le_rfl (le_max_of_le_right g))) h
omit [NeZero n] in
lemma thin_row (n : ℕ) (t : V → ℝ) (i : V) :
    ∑ j : Fin n,ramp n t (i,j)*(1-ramp n t (i,j)) ≤ 1 := by
  let p := fun j => 0 < ramp n t (i,j) ∧ ramp n t (i,j) < 1
  have eq (j) (e : ¬p j) : ramp n t (i,j)*(1-ramp n t (i,j)) = 0 := by
    rcases eq_or_lt_of_le (ramp_low n t (i,j)) with a|a
    · simp [← a]
    have u := le_of_not_gt fun h => e ⟨a,h⟩
    rw [le_antisymm (ramp_top n t (i,j)) u]
    norm_num
  by_cases u : ∃ j, p j
  · obtain ⟨j,hj⟩ := u
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact (mul_le_of_le_one_right hj.1.le (sub_le_self _ hj.1.le)).trans hj.2.le
    intro k _ ne
    apply eq
    intro e
    have v := on hj.1
    have u := on e.1
    have x := below hj.2
    have y := below e.2
    simp only at u v x y
    rcases lt_or_gt_of_ne ne with b|b
    · have a : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt b
      linarith only [a,v,y]
    have a : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt b
    linarith only [a,u,x]
  rw [sum_eq_zero (fun j _ => eq j (fun g => u ⟨j,g⟩))]
  exact zero_le_one
open Game617 Soft
lemma low_variance (pw : Nonneg Y w) (n : ℕ) [NeZero n] (t : V → ℝ) :
    variance (copies Y n) (divide w n) (ramp n t) ≤ (∑ i ∈ Y,w i)/n := by
  unfold variance Projected.spread
  refine le_trans (sum_le_sum_of_subset_of_nonneg (part_sub ..) ?_) ?_
  · intro i hi _
    exact mul_nonneg (mul_nonneg (div_nonneg (pw _ (member.mp hi)) (Nat.cast_nonneg n))
      (ramp_low n t i)) (sub_nonneg.mpr (ramp_top n t i))
  rw [copies,sum_product,sum_div]
  refine sum_le_sum fun i hi => ?_
  simp only [divide,mul_assoc,← mul_sum]
  exact mul_le_of_le_one_right (div_nonneg (pw _ ‹_›) (Nat.cast_nonneg n)) (thin_row n t _)
variable [Fintype V]
abbrev Copies (V : Type) (n : ℕ) := V × Fin n
abbrev Dual (V : Type) (n : ℕ) := (Copies V n → ℝ) × Moment (Copies V n)
def direct (S : Tester (Copies V n)) (r : Copies V n → ℝ) (θ : ℝ)
    (p : Dual V n) (t : V → ℝ) (i : V) :=
  univ.sup' univ_nonempty fun j : Fin n => S.coeff r θ p (ramp n t) (i,j)
def choice (S : Tester (Copies V n)) (r : Copies V n → ℝ) (θ : ℝ)
    (p : Dual V n) (t z : V → ℝ) :=
  ∑ i, direct S r θ p t i * z i
def Uniform (E : Finset (Copies V n × Copies V n)) (r : Copies V n → ℝ) :=
  ∀ (i : V) (j k : Fin n), r (i,j) = r (i,k) ∧
    (∀ a, ((i,j),a) ∈ E → ((i,k),a) ∈ E) ∧
    (∀ a, (a,(i,j)) ∈ E → (a,(i,k)) ∈ E)
lemma choose (S : Tester (Copies V n)) (E : Finset (Copies V n × Copies V n))
    (r : Copies V n → ℝ) (θ : ℝ) (p : Dual V n) (t : V → ℝ)
    (un : Uniform E r) (ht : t ∈ Set.Icc 0 (fun _ => 1))
    (best : ∀ z ∈ Set.Icc 0 (fun _ => 1), choice S r θ p t z ≤ choice S r θ p t t) :
    S.Chooses E r θ p.1 (ramp n t) p.2 := by
  rintro ⟨i,j⟩
  have a := box_best univ (direct S r θ p t) t ht best (mem_univ i)
  constructor
  · intro b
    have q := on b
    change 0 < (n:ℝ)*t i-j.val at q
    have f : 0 < t i := pos_of_mul_pos_right (by linarith only [q,Nat.cast_nonneg (α:=ℝ) j.val]
      : 0 < (n:ℝ)*t i) (Nat.cast_nonneg _)
    have k := nonneg_of_mul_nonneg_left a.2 f
    unfold direct at k
    obtain ⟨u,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
      (fun j : Fin n => S.coeff r θ p (ramp n t) (i,j))
    rw [eq] at k
    exact ⟨(i,u),(un i j u).1,(un i j u).2.1,(un i j u).2.2,sub_nonneg.mp k⟩
  intro b
  have q := below b
  change (n:ℝ)*t i-j.val < 1 at q
  have u : t i < 1 := by
    by_contra! e
    have m : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    linarith only [m,q,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have f : direct S r θ p t i ≤ 0 := by
    by_contra! y
    linarith only [a.1,mul_pos y (sub_pos.mpr u)]
  have m := (le_sup' (fun j : Fin n => S.coeff r θ p (ramp n t) (i,j)) (mem_univ j)).trans f
  exact sub_nonpos.mp m
variable (S : Tester (Copies V n)) {R : (Copies V n → ℝ) → Copies V n → ℝ}
open Game617.Tester
lemma choice_cont (hr : Continuous R) (θ : ℝ) :
    Continuous (fun p : Dual V n × (V → ℝ) × (V → ℝ) =>
      choice S (R (ramp n p.2.1)) θ p.1 p.2.1 p.2.2) := by
  let D := Dual V n × (V → ℝ) × (V → ℝ)
  let f : D → Copies V n → ℝ := fun p => ramp n p.2.1
  have ct : Continuous f := (ramp_cont _ _).comp (continuous_fst.comp continuous_snd)
  have h (i : V) (j : Fin n) :
      Continuous (fun p : D => S.coeff (R (f p)) θ p.1 (f p) (i,j)) := by
    have e : Continuous (fun p : D => S.diag (f p) (i,j) p.1.2) :=
      (S.cdiag (i,j)).comp (ct.prodMk (continuous_snd.comp continuous_fst))
    have a : Continuous (fun p : D => R (f p) (i,j)) :=
      (continuous_apply (i,j)).comp (hr.comp ct)
    have b : Continuous (fun p : D => p.1.1 (i,j)) :=
      (continuous_apply (i,j)).comp (continuous_fst.comp continuous_fst)
    exact continuous_const.sub (((continuous_const.mul e).add a).add b)
  have k (i : V) :
      Continuous (fun p : D => direct S (R (f p)) θ p.1 p.2.1 i) :=
    Continuous.finset_sup'_apply (f:=fun (j : Fin n) (p : D) =>
      S.coeff (R (f p)) θ p.1 (f p) (i,j)) univ_nonempty (fun j _ => h i j)
  exact continuous_finsetSum _ fun i _ =>
    (k i).mul ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
lemma choice_combo (r : Copies V n → ℝ) (θ : ℝ) (p : Dual V n) (t x y : V → ℝ)
    (a b : ℝ) :
    choice S r θ p t (a • x+b • y) = a*choice S r θ p t x+b*choice S r θ p t y := by
  unfold choice
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring
theorem equilibrium (E : Finset (Copies V n × Copies V n)) {w : Copies V n → ℝ}
    (pw : ∀ i, 0 < w i) (hr : Continuous R) (nr : ∀ t i, 0 ≤ R t i)
    (un : ∀ t, Uniform E (R t)) (θ : ℝ) :
    ∃ u c t Q, S.Equil E w (R (ramp n t)) θ u c (ramp n t) Q := by
  have pc := (ceiling_pos pw).le
  have ct := ramp_cont V n
  obtain ⟨u,h,⟨c,Q⟩,⟨a,b⟩,t,l,u1,d1,t1⟩ := saddle_point
    (Set.Icc 0 (fun _ : Copies V n × Copies V n => ceiling w))
    (fees w (ceiling w) ×ˢ domain w (ceiling w))
    (Set.Icc 0 (fun _ : V => (1:ℝ))) (convex_Icc ..)
    ((fees_convex ..).prod (domain_convex ..)) (convex_Icc ..)
    isCompact_Icc ((fees_compact pw _).prod (domain_compact pw _)) isCompact_Icc
    ⟨0,le_rfl,fun _ => pc⟩ ⟨(0,0),fees_zero w pc,domain_zero w pc⟩
    ⟨0,le_rfl,fun _ => zero_le_one⟩
    (fun u p t => S.payoff E w (R (ramp n t)) u p (ramp n t))
    (fun p t => choice S (R (ramp n t)) θ p t)
    ((S.payoff_adaptive E w hr).comp (by fun_prop : Continuous
      (fun p : ((Copies V n × Copies V n) → ℝ) × Dual V n × (V → ℝ) =>
        (p.1,p.2.1,ramp n p.2.2)))) (choice_cont S hr θ)
    (fun u v p t => S.payoff_left E w (R (ramp n t)) u v p (ramp n t))
    (fun u p q t => S.payoff_right E w (R (ramp n t)) u p q (ramp n t))
    (fun p t x y a b _ => choice_combo S (R (ramp n t)) θ p t x y a b)
  exact ⟨u,c,t,Q,pw,nr _,h,a,b,⟨ramp_low n t,ramp_top n t⟩,u1,
    fun d hd R hR => d1 (d,R) ⟨hd,hR⟩,choose S _ _ _ _ _ (un _) l t1⟩
open Desk Savings Track
omit [NeZero n] [Fintype V] in
lemma uniform {L : Copies V n → ℝ} (f : ∀ i j k, L (i,j) = L (i,k)) :
    Uniform (market (extend G n) (copies Y n)) (stocked (copies Y n) L) := by
  intro i j k
  refine ⟨?_,?_,?_⟩
  · simp only [stocked,member,f i j k]
  · intro a h
    rw [Desk.mem] at h ⊢
    exact ⟨member.mpr ((member (j:=(i,j))).mp h.1),h.2⟩
  intro a h
  rw [Desk.mem] at h ⊢
  exact ⟨h.1,member.mpr ((member (j:=(i,j))).mp h.2.1),h.2.2⟩
omit [NeZero n] [Fintype V] in
lemma uniform_price (w l : V → ℝ) (z γ ν β : ℝ) (t : Copies V n → ℝ) (i : V) (j k : Fin n) :
    Track.price (extend G n) (copies X n) (copies Y n) (divide w n) (same l n) z γ ν β t (i,j) =
    Track.price (extend G n) (copies X n) (copies Y n) (divide w n) (same l n) z γ ν β t (i,k) := by
  unfold Track.price same Arcs.surplus deep Track.front
  rw [fold_load,fold_load]
  rfl
theorem acquire (G : Web V) (pw : Positive Y w) (n : ℕ) [NeZero n]
    (L : (Copies V n → ℝ) → Copies V n → ℝ) (ct : Continuous L)
    (nl : ∀ t, Nonneg (copies Y n) (L t))
    (cl : ∀ t i j k, L t (i,j) = L t (i,k))
    (ud : δ < 1) (ht : θ < 1/2) :
    ∃ (t g : Copies V n → ℝ) (a : ℝ) (D : Arcs (Copies V n) (Copies V n × Copies V n)),
      Chart (extend G n) (copies Y n) (divide w n) (L t) t g δ θ a D ∧
      SpreadBound D (copies Y n) (part (copies Y n) t) (divide w n) δ ∧
      variance (copies Y n) (divide w n) t ≤ (∑ i ∈ Y,w i)/n := by
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let U := copies Y n
  let W := divide w n
  let R := extend G n
  have pos : Positive U W := fun i hi => div_pos (pw _ (member.mp hi)) pn
  have a (i : Copies V n) : 0 < stocked U W i := by unfold stocked; split; exact pos _ ‹_›; norm_num
  have b (t : Copies V n → ℝ) (i : Copies V n) : 0 ≤ stocked U (L t) i := by
    unfold stocked; split; exact nl t _ ‹_›; norm_num
  have c : Continuous fun t => stocked U (L t) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ U
    · simp only [stocked,hi,ite_true]
      fun_prop
    simp only [stocked,hi,ite_false]
    fun_prop
  have s := sub_pos.mpr ud
  obtain ⟨u,c,t,Q,h⟩ := Multiply.equilibrium (Projected.testing s (stocked U W)) (market R U)
    a c b (fun t => uniform (cl t)) θ
  let e := ramp n t
  have y : Play R U (part U e) (U.filter (fun i => e i=1)) W (L e) s θ u c e Q := ⟨h,ht,rfl,rfl⟩
  have B := record y pos
  refine ⟨_,_,_,_,B,spread_of B.pat pos ud e (fun i _ => h.cube.1 i) (fun i _ => h.cube.2 i)
    y.focus ?_,low_variance pw.nn n t⟩
  intro v
  apply le_trans _ (y.primal _ v)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) s (le_max_left ..))
end Multiply
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {δ : ℝ}
namespace Fold
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}
lemma discount (p : Point δ z γ ν β c k e P (γ*E+ν*J) F J u h f r)
    (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    Point δ z γ 0 0 c k e (P+ν*J) (γ*E) F J u h f r := by
  have a : 0 ≤ ν*h := mul_nonneg nν p.extra
  have b : 0 ≤ β*max 0 (f-z) := mul_nonneg nβ (le_max_left ..)
  refine ⟨p.zero,p.full,p.length,p.extra,p.common,by linarith only [a,b,p.cap],
    by linarith only [a,b,p.large],?_⟩
  intro J' w pj jw cw fw
  have pw := pj.trans_le jw
  have w1 : 0 ≤ 1-f/w := sub_nonneg.mpr ((div_le_one pw).mpr (p.full.trans cw))
  have j1 : J' ≤ denom w J' f := by
    unfold denom
    apply le_of_mul_le_mul_left _ pw
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right jw p.zero]
  have i : ν*J ≤ denom w J' f * (ν*J/J') := by
    rw [← mul_div_assoc,le_div_iff₀ pj]
    linarith only [mul_le_mul_of_nonneg_right j1 (mul_nonneg nν nJ)]
  rw [add_div]
  linarith only [p.test _ _ pj jw cw fw,i,mul_nonneg (mul_nonneg pj.le w1) (add_nonneg a b)]
open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}
def coarse (s m Y R U a z δ t k B r w x : ℝ) :=
  k*(r + (s*x*(1-0.4*z)-Y-m*z)*w - s*x*(2*t-(1+R*δ*k)*x)) +
    B*toll s m Y U a z x
lemma coarse_cost {H : ℝ}
    (h₀ : Point δ z γ 0 0 c k e P B F J u h f r) (nu : 0 ≤ γ*u)
    (nb : 0 ≤ B) (np : 0 ≤ P) (pk : 0 < k) (uk : k ≤ 1)
    (pb : 1 ≤ b) (ub : c ≤ max 1 c*b+0)
    (uf : 1-δ+F ≤ max 1 c*b+0)
    (ns : 0 ≤ s) (us : s ≤ 1) (ny : 0 ≤ Y) (nm : 0 ≤ m)
    (spot : Spot a z t (B/z) δ) (eq : f = max 1 c*t) (ak : a*z = k)
    (win : Wins s m Y b R H U L a z t (B/z) (min 1 (γ*u)) δ) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧
      coarse s m Y R U a z δ (value H a z t δ) k B r (γ*u) x ≤
        z*amount s m Y L a z δ + (1+2*Y)*P := by
  obtain ⟨p,q,x,o,i,lp,up,pq,uq,nx,ux,no,uo,ni,g⟩ := win
  refine ⟨x,nx,ux,?_⟩
  have bill := charge pb ny spot.pa spot.pz spot.nt spot.ut pq ni spot.product g
  rw [ak] at bill
  have zb := mul_le_mul_of_nonneg_left bill spot.pz.le
  rw [mul_add z,← mul_assoc z (B/z),show ∀ A : ℝ, z*(a*A)= k*A by
      intro A; rw [← mul_assoc,mul_comm z,ak],mul_div_cancel₀ _ spot.pz.ne'] at zb
  have bound := mixed h₀ nu nb np pb ub uf (le_refl 0) spot.nt spot.ut eq
    pk uk ny lp up pq uq no uo
  have ls : s*x*(1-0.4*z)-Y-m*z ≤ 1 := by
    linarith only [mul_le_of_le_one_right ns ux,us,ny,mul_nonneg nm spot.pz.le,mul_nonneg (mul_nonneg ns nx) spot.pz.le]
  have c1 := mul_le_mul_of_nonneg_right ls
    (mul_nonneg pk.le (sub_nonneg.mpr (min_le_right 1 (γ*u))))
  unfold coarse
  linarith only [zb,bound,c1]
open Strong Sample
variable {H W : ℝ}
def terms (s m z δ γ : ℝ) : Rates := { S := s/(1-δ), L := m*z*γ }
def loss (δ z T γ : ℝ) := z*((0.32*z+1.16*δ)*z+0.017*δ+0.429*γ*T)
lemma compare (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*k ≤ (1-δ)*(1+R*δ*k))
    (m3 : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z))
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    let pay := terms s m z δ γ
    k*(r-bill pay δ γ c k T E u h f x 0 0 0) +
      priceCap pay δ z γ c k T E P B J F H ≤
    coarse s m 0 R U a z δ t k (γ*E) r (γ*u) x+
      (s*c*(1-c)+m*z*γ*T+(γ*E)) := by
  intro pay
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) = s*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse toll
  rw [eq]
  simp only [bill,priceCap,pay,terms,sqFee,zero_mul,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]
lemma cash_out (edge : c+k=1+z) (ak : a*z=k) :
    z*amount s 0.429 0 1 a z δ + (1+2*0)*(P+ν*J) +
      (s*c*(1-c)+0.429*z*γ*T+(γ*E)) =
      loss δ z T γ + (k-z)+P+(γ*E+ν*J) := by
  unfold amount loss
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  ring
def ask (δ z T : ℝ) := δ*(2+T)*(1+z)/((1-δ)*(1-0.4*z))
structure Frame (δ z γ c k a T E P F : ℝ) : Prop where
  ld : 0.00625 ≤ δ
  ud : δ ≤ 0.025
  pz : 0 < z
  uz : z ≤ 0.15
  edge : c+k=1+z
  pk : 0 < k
  ak : a*z=k
  nt : 0 ≤ T
  ut : T ≤ 0.62
  price : γ = ask δ z T
  ne : 0 ≤ E
  et : E ≤ T
  np : 0 ≤ P
  room : γ*T+1.9*z*z < 1.96*δ
  deal : 1-δ+F ≤ 1
  budget : γ*E+0.24999*k < z
namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g
lemma pa : 0 < a := pos_of_mul_pos_left (g.ak.symm ▸ g.pk) g.pz.le
lemma pd : 0 < δ := by linarith only [g.ld]
lemma sd : δ < 1 := by linarith only [g.ud]
lemma den : 0 < 1-δ := sub_pos.mpr g.sd
lemma shrink : 0 < 1-0.4*z := by linarith only [g.uz]
lemma pg : 0 < γ := by
  rw [g.price,ask]
  have := g.pd
  have := g.pz
  have := g.nt
  exact div_pos (by positivity) (mul_pos g.den g.shrink)
lemma ua : a ≤ 4.001 := by
  have m := mul_nonneg g.pg.le g.ne
  apply le_of_mul_le_mul_right _ g.pz
  linarith only [g.ak,g.budget,m,g.pz]
lemma uk : k ≤ 0.601 := by
  rw [← g.ak]
  linarith only [mul_le_mul g.ua g.uz g.pz.le (by norm_num)]
lemma ultra : (1-δ)*γ*(1-0.4*z) = δ*(2+T)*(1+z) := by
  rw [mul_comm _ γ,mul_assoc γ,g.price,ask,div_mul_cancel₀ _ (mul_pos g.den g.shrink).ne']
lemma len : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z) := by
  rw [g.edge,g.ultra]
  linarith only [mul_nonneg (mul_nonneg g.pd.le g.nt) g.pz.le]
lemma allowance (nx : 0 ≤ x)
    (hh : (a ≤ 1 ∧ U = 1) ∨ (1 ≤ a ∧ U = 0.74)) :
    δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by
  have e : 0 ≤ ((2+T)*U-2)*((1-a)*z) := by
    rcases hh with ⟨aa,uu⟩|⟨aa,uu⟩ <;> rw [uu]
    · exact mul_nonneg (by linarith only [g.nt]) (mul_nonneg (sub_nonneg.mpr aa) g.pz.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [g.ut])
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr aa) g.pz.le)
  rw [g.ultra,mul_assoc (_*(2+T)),mul_div_cancel₀ _ (by linarith only [g.pz] : 1+z≠0),
    g.ak,mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ g.pd.le
  linarith only [e,g.edge,g.ak,mul_nonneg (mul_nonneg g.nt g.pk.le) nx]
lemma slope : 1-δ+δ*k ≤ (1-δ)*(1+1.07*δ*k) := by
  linarith only [mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.07*(1-δ)-1)
    (mul_nonneg g.pd.le g.pk.le)]
lemma norm (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f=max 1 c*t)
    (hh : (a ≤ 1 ∧ h = 0) ∨ (1 ≤ a ∧ h = 1)) :
    (1-δ)*value h a z t δ ≤ (1-δ)*c-f := by
  have cap : max 1 c ≤ 1+z :=
    max_le (by linarith only [g.pz]) (by linarith only [g.edge,g.pk,g.uz])
  have p : δ*(max 1 c) ≤ (1-δ)*((1.07+1.07*z)*δ) := by
    linarith only [mul_le_mul_of_nonneg_left cap g.pd.le,
      mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.07*(1-δ)-1)
        (mul_nonneg g.pd.le (by linarith only [g.pz] : 0 ≤ 1+z))]
  have a' : (1-δ)*((1+(1.07+1.07*z)*δ)*t) ≥ max 1 c*t-(1-δ)*((max 1 c-1)*t) := by
    linarith only [mul_le_mul_of_nonneg_right p nt]
  rw [eq]
  unfold value
  rcases hh with ⟨aa,rfl⟩|⟨aa,rfl⟩
  · have c1 : 1 ≤ c := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_right c1] at a' ⊢
    linarith only [a',mul_nonneg g.den.le (mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr ut))]
  · have c1 : c ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_left c1] at a' ⊢
    linarith only [a',congrArg ((1-δ)*·) g.edge,congrArg ((1-δ)*·) g.ak]
lemma make_spot (ff : 0 ≤ f) (uf : f ≤ c) :
    ∃ t, f=max 1 c*t ∧ Spot a z t (γ*E/z) δ := by
  have m : 1 ≤ max 1 c := le_max_left ..
  have p : 0 < max 1 c := lt_of_lt_of_le zero_lt_one m
  refine ⟨f/(max 1 c),(mul_div_cancel₀ _ p.ne').symm,
    g.pa,g.pz,g.uz,div_nonneg ff p.le,(div_le_one p).mpr (uf.trans (le_max_right ..)),?_,?_,?_⟩
  · exact (div_le_self ff m).trans (by linarith only [uf,g.edge,g.ak])
  · apply lt_of_mul_lt_mul_right _ g.pz.le
    rw [add_mul,div_mul_cancel₀ _ g.pz.ne']
    linarith only [g.budget,g.ak,g.pk]
  · rw [mul_div_cancel₀ _ g.pz.ne']
    linarith only [g.room,mul_le_mul_of_nonneg_left g.et g.pg.le]
lemma claim (G : Gives a z δ s 0.429 0 1 1.07 W U 1)
    (ns : 0 ≤ s) (us : s ≤ 1) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J)
    (hu : (a ≤ 1 ∧ W = 0 ∧ U = 1) ∨ (1 ≤ a ∧ W = 1 ∧ U = 0.74)) :
    Claim (terms s 0.429 z δ γ) δ z γ ν β c k e T E P (γ*E+ν*J) J F H (loss δ z T γ) := by
  constructor
  · exact ⟨div_nonneg ns g.den.le,le_rfl,le_rfl,le_rfl,
      mul_nonneg (mul_nonneg (by norm_num) g.pz.le) g.pg.le,le_rfl,le_rfl,le_rfl⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have ub : c ≤ max 1 c*1+0 := by simpa using le_max_right (1:ℝ) c
  have uf : 1-δ+F ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using g.deal.trans (le_max_left ..)
  obtain ⟨x,nx,ux,cost⟩ := coarse_cost (discount P₁ nν nβ nJ) nu nb
    (add_nonneg g.np (mul_nonneg nν nJ)) g.pk (by linarith only [g.uk]) le_rfl ub uf ns us
    le_rfl (by norm_num) spot eq g.ak win
  refine ⟨x,0,0,0,nx,ux,le_rfl,zero_le_one,by simp [terms],by simp [terms],?_⟩
  refine (compare g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=W) spot.nt spot.ut eq (by tauto)) g.slope g.len (g.allowance (U:=U) nx (by tauto))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_out (E:=E) g.edge g.ak)
theorem low (aa : a ≤ 1.35) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H (loss δ z T γ) := by
  rcases le_total a 1 with i|i
  · exact ⟨_,g.claim (budGives z g.pa.le i g.ld g.ud) (by norm_num) le_rfl nν nβ nJ
      (.inl ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.056 with j|j
  · exact ⟨_,g.claim (seedGives z i j g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.18 with b|b
  · exact ⟨_,g.claim (stemGives z j b g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩
  exact ⟨_,g.claim (leafGives z b aa g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩
end Frame
end Fold
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {δ : ℝ}
namespace Fold
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}
open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}
open Strong Sample
variable {H W : ℝ}
def marks (s Y δ : ℝ) : Rates := { S := s/(1-δ), Y := Y }
lemma compare_marks (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*k ≤ (1-δ)*(1+R*δ*k))
    (m3 : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z))
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    let pay := marks s Y δ
    k*(r-bill pay δ γ c k T E u h f x 0 0 0) +
      priceCap pay δ z γ c k T E P B J F H ≤
    coarse s 0 Y R U a z δ t k (γ*E) r (γ*u) x+
      (s*c*(1-c)+(1+2*Y)*(γ*E)+2*Y*(z-0.24999*k-P-B)) := by
  intro pay
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) = s*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse toll
  rw [eq]
  simp only [bill,priceCap,pay,marks,sqFee,zero_mul,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]
lemma cash_marks (edge : c+k=1+z) (ak : a*z=k) :
    z*amount s 0 Y 0 a z δ + (1+2*Y)*(P+ν*J) +
      (s*c*(1-c)+(1+2*Y)*(γ*E)+2*Y*(z-0.24999*k-P-(γ*E+ν*J))) =
      0+(k-z)+P+(γ*E+ν*J) := by
  unfold amount
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  ring
namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g
lemma claim_high (G : Gives a z δ s 0 Y 1.00001 1.07 1 0.74 0)
    (ns : 0 ≤ s) (us : s ≤ 1) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J)
    (hu : 1 ≤ a) (ny : 0 ≤ Y) :
    Claim (marks s Y δ) δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  constructor
  · exact ⟨div_nonneg ns g.den.le,le_rfl,le_rfl,le_rfl,
      le_rfl,le_rfl,ny,le_rfl⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have mb : max 1 c ≤ max 1 c*1.00001+0 := by
    rw [add_zero]
    exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) (by norm_num)
  have ub := (le_max_right ..).trans mb
  have uf := g.deal.trans ((le_max_left ..).trans mb)
  obtain ⟨x,nx,ux,cost⟩ := coarse_cost (discount P₁ nν nβ nJ) nu nb
    (add_nonneg g.np (mul_nonneg nν nJ)) g.pk (by linarith only [g.uk]) (by norm_num) ub uf ns us
    ny le_rfl spot eq g.ak win
  refine ⟨x,0,0,0,nx,ux,le_rfl,zero_le_one,by simp [marks],by simp [marks],?_⟩
  refine (compare_marks g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=1) spot.nt spot.ut eq (.inr ⟨hu,rfl⟩)) g.slope g.len (g.allowance (U:=0.74) nx (.inr ⟨hu,rfl⟩))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_marks (E:=E) g.edge g.ak)
end Frame
end Fold
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Boost
open Strong Soft Arcs Track Infer
variable {c b z n A Q T u γ ν β k e P J E H R : ℝ}
def Grant (G : Web V) (X Y : Finset V) (w t p : V → ℝ) (c b z Q A : ℝ) :=
  0 ≤ Q ∧ 0 ≤ A ∧ ∀ i ∈ tail Y t, (p i)^2 ≤ Q * max 0
    (c-z+(b-1)-holes G (part Y t) (main w t) i-Arcs.surplus G X w z i) + A
lemma projected_cap (m : Cap G X a) (sub : Y ⊆ X) :
    Cap (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) a := by
  intro I h j
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  have inj : Set.InjOn (orig (V:=V)) (I : Set (V ⊕ V)) := by
    intro i hi k hk e
    by_contra ne
    exact j i hi k hk ne (show G.link (orig i) (orig k) by rw [e]; exact G.diag _)
  rw [← card_image_of_injOn inj]
  apply m
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact sub (orig_mem (mem_sdiff.mp (h hu)).1)
  intro i hi k hk ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  exact j u hu v hv fun d => ne (congrArg orig d)
lemma reward (m : Survey G X Y w l t δ c k b T) (h : Cap G X a) (nn : (a:ℝ) ≤ n)
    (y : Grant G X Y w t p c b z Q A) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) (p ∘ orig) (Q*c+A*n) := by
  let f := fun i => Real.sqrt (max 0 ((p i)^2 - A))
  have v : Bonus G X Y w t f c b z Q := by
    refine ⟨y.1,fun i hi => ?_⟩
    unfold f
    rw [Real.sq_sqrt (le_max_left ..)]
    exact max_le (mul_nonneg y.1 (le_max_left ..))
      (sub_le_iff_le_add.mpr (y.2.2 _ hi))
  intro I s j
  have r := m.reward v I s j
  have u : (I.card:ℝ) ≤ n := (by exact_mod_cast projected_cap (t:=t) h m.sub I s j : (I.card:ℝ) ≤ a).trans nn
  apply le_trans _ (add_le_add r (mul_le_mul_of_nonneg_left u y.2.1))
  rw [mul_comm A,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Function.comp_apply,f,Real.sq_sqrt (le_max_left ..)]
  exact sub_le_iff_le_add.mp (le_max_right ..)
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
lemma square (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+(ρ*c+A*n) := by
  have j := m.sample a d
  have x := j.square (m.cut.copy_pal (m.pal.subset m.sub) (m.pos.mono m.sub) m.hi)
    m.lo ((reward m cap nn y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x
lemma box_bound (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.boxFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+(ρ*c+A*n) := by
  have j := m.sample a d
  have x := j.box (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((reward m cap nn y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x
open Strong.Sample
def capCost (A B₀ n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(a.Q*c+A*n)) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(a.O*c+B₀*n)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-0.24999*k-P-B))-a.V*F
def tariff (ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*sqFee δ c k T E f u x s + a.B*boxFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f
def Suffices (A B₀ n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) + A ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) + B₀ ∧
      k*(r-tariff ν β z a δ γ c k T E u h f x y s t) + capCost A B₀ n a δ z γ c k T E P B J F H ≤
        R + (k-z)+P+B
section
variable {B₀ : ℝ} (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m
def job (ν β : ℝ) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  tariff ν β z a δ γ c k T E (l i-1) (surplus G X w z i) (Track.front G Y w t i) (x i) (y i) (p i) (q i)
lemma sum_rate (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c (1+e) z a.Q A) (q' : Grant G X Y w t q c (1+e) z a.O B₀) :
    (∑ i ∈ tail Y t,rem w t i * job ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (square m.survey cap nn nk u p' m.len) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' q' m.len) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-0.24999*k-P-(γ*E+ν*J)) by linarith only [m.cost]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff
    rw [price,deep,front_eq m.book.cut]
    ring)
theorem apply_charge (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (claim : Suffices A B₀ n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H
  let cost := job ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c (1+e) z a.Q A := by
    refine ⟨claim.1.2.2.1,claim.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c (1+e) z a.O B₀ := by
    refine ⟨claim.1.2.2.2.1,claim.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m cp nn claim.1 nx ux ny uy bp bq
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+P+(γ*E+ν*J)) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (m.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := m.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,m.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * cost i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← m.survey.other]
      conv_rhs => rhs; lhs; rw [← m.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]
end
end Boost
end
end Packet617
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
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Coast
open Bits
variable {δ A H m T z d R r b t s D v : ℝ}
def pay (B : Block 1) : Bool :=
  let b := 130
  let a0 := Pack.const 49
  let a1 := Pack.const 76
  let a2 := Pack.aff b 1 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := a3.times a2
  let a5 := a0.times (Pack.const 400000000)
  let a6 := a5.times (Pack.aff b 1 1 1)
  let a7 := a6.times (Pack.aff b 1 1 1)
  let a8 := a7.minus a4
  let a9 := Pack.const 39
  let a10 := a8.times a9
  let a11 := Pack.const 1
  let a12 := Pack.const 2
  let a13 := a12.times a2
  let a14 := a11.times (Pack.const 500000)
  let a15 := a14.times (Pack.aff b 1 1 1)
  let a16 := a15.minus a13
  let a17 := a10.times a16
  let a18 := Pack.const 13
  let a19 := Pack.const 231
  let a20 := a19.times a2
  let a21 := a18.times (Pack.const 1250000)
  let a22 := a21.times (Pack.aff b 1 1 1)
  let a23 := a22.minus a20
  let a24 := a17.times a23
  let a25 := a24.times a23
  let a26 := Pack.const 2
  let a27 := a26.times a23
  let a28 := Pack.const 21
  let a29 := a28.times (Pack.const 5000)
  let a30 := a29.times (Pack.aff b 1 1 1)
  let a31 := a30.minus a2
  let a32 := Pack.const 40
  let a33 := a32.times a2
  let a34 := a33.times a2
  let a35 := a31.times (Pack.const 100000)
  let a36 := a35.times (Pack.aff b 1 1 1)
  let a37 := a36.minus a34
  let a38 := a27.times (Pack.const 1000)
  let a39 := a38.times (Pack.aff b 1 1 1)
  let a40 := a39.plus a37
  let a41 := a11.times (Pack.const 100000)
  let a42 := a41.times (Pack.aff b 1 1 1)
  let a43 := a42.plus a2
  let a44 := a40.times a43
  let a45 := a44.times a37
  let a46 := a45.times (Pack.const 2000000)
  let a47 := a25.minus a46
  let a48 := Pack.const 1
  let a49 := a48.times (Pack.const 200000000000000000000000000000)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.times (Pack.aff b 1 1 1)
  let a52 := a51.times (Pack.aff b 1 1 1)
  let a53 := a52.times (Pack.aff b 1 1 1)
  let a54 := a53.times (Pack.aff b 1 1 1)
  let a55 := a47.minus a54
  Pack.pass b 6 a55
def pay_ok : Proves 1 100000 pay (fun u => 0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01) := by
  intro u B hx hc
  let s : Fin 1 → ℕ := ![1]
  let b := 130
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 49 25 1.96 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 76 1 76 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := p3.mul p2
  have p5 := p0.scale 400000000
  have p6 := p5.lift 0
  have p7 := p6.lift 0
  have p8 := p7.sub p4 (by decide +kernel)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 39 40 0.975 (by norm_num)
  have p10 := p8.mul p9
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p2
  have p14 := p11.scale 500000
  have p15 := p14.lift 0
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p10.mul p16
  have p18 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p20 := p19.mul p2
  have p21 := p18.scale 1250000
  have p22 := p21.lift 0
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := p17.mul p23
  have p25 := p24.mul p23
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p27 := p26.mul p23
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) 21 20 1.05 (by norm_num)
  have p29 := p28.scale 5000
  have p30 := p29.lift 0
  have p31 := p30.sub p2 (by decide +kernel)
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 40 1 40 (by norm_num)
  have p33 := p32.mul p2
  have p34 := p33.mul p2
  have p35 := p31.scale 100000
  have p36 := p35.lift 0
  have p37 := p36.sub p34 (by decide +kernel)
  have p38 := p27.scale 1000
  have p39 := p38.lift 0
  have p40 := p39.add p37 (by decide +kernel)
  have p41 := p11.scale 100000
  have p42 := p41.lift 0
  have p43 := p42.add p2 (by decide +kernel)
  have p44 := p40.mul p43
  have p45 := p44.mul p37
  have p46 := p45.scale 2000000
  have p47 := p25.sub p46 (by decide +kernel)
  have p48 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100 0.01 (by norm_num)
  have p49 := p48.scale 200000000000000000000000000000
  have p50 := p49.lift 0
  have p51 := p50.lift 0
  have p52 := p51.lift 0
  have p53 := p52.lift 0
  have p54 := p53.lift 0
  have p55 := p47.sub p54 (by decide +kernel)
  refine p55.yes (m:=6) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def pay_test : Tree.run (fun b _ => pay b) ((.fork 0 8500 (.leaf 0) (.leaf 0)) : Tree 1) ![(2000,15000)] = true := by decide +kernel
lemma pay_all (u : Fin 1 → ℝ) (hu : Inside 100000 ![(2000,15000)] u) :
    0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01 := by
  exact Tree.good (D:=100000) (f:=(fun b _ => pay b)) (P:=fun u => 0 ≤ (1.96-76*u 0*u 0)*0.975*(1-0.4*u 0)*(1.625-2.31*u 0)*(1.625-2.31*u 0)-(2*(1.625-2.31*u 0)+(1.05-u 0-40*u 0*u 0))*(1+u 0)*(1.05-u 0-40*u 0*u 0)-0.01) (fun x b _ => pay_ok x b)
    _ hu pay_test
lemma pay_range (lo : 0.02 ≤ z) (hi : z ≤ 0.15) :
    0 ≤ (1.96-76*z*z)*0.975*(1-0.4*z)*(1.625-2.31*z)*(1.625-2.31*z)-(2*(1.625-2.31*z)+(1.05-z-40*z*z))*(1+z)*(1.05-z-40*z*z)-0.01 := by
  refine pay_all (fun _ => z) ?_
  intro i
  fin_cases i
  norm_num
  constructor <;> linarith
structure Zone (δ A H m T z : ℝ) : Prop where
  pd : 0.00625 ≤ δ
  ud : δ ≤ 0.025
  bm : 2 ≤ m
  nt : 0 ≤ T
  na : 0 ≤ A
  safe : A+1.625*T ≤ 1
  pz : 0 < z
  nh : 0 ≤ H
  av : H+m*z ≤ A+2*δ
  pal : H+m*z ≤ δ*((m+T)^2-m)
namespace Zone
variable (h : Zone δ A H m T z)
include h
lemma nd : 0 < δ := by linarith only [h.pd]
lemma pm : 0 < m := by linarith only [h.bm]
lemma ut : T ≤ 0.62 := by linarith only [h.safe,h.na]
lemma broad : z ≤ 0.525 := by
  linarith only [h.nh,h.av,h.ud,h.safe,h.nt,mul_le_mul_of_nonneg_right h.bm h.pz.le]
lemma small : z ≤ δ*(m-1+2.31*T) := by
  have aux : T*T ≤ 0.31*m*T :=
    mul_le_mul_of_nonneg_right (by linarith only [h.ut,h.bm]) h.nt
  apply le_of_mul_le_mul_left _ h.pm
  linarith only [h.nh,h.pal,mul_le_mul_of_nonneg_left aux h.nd.le]
lemma curve : z*z ≤ δ*(A+2*δ+(-1+2.31*T)*z) := by
  linarith only [mul_le_mul_of_nonneg_left (show m*z ≤ A+2*δ by linarith only [h.nh,h.av])
    h.nd.le,mul_le_mul_of_nonneg_right h.small h.pz.le]
lemma weak : z*z ≤ δ*(1+2*δ-z-(1.625-2.31*z)*T) := by
  linarith only [h.curve,mul_le_mul_of_nonneg_left h.safe h.nd.le]
lemma range : z ≤ 0.15 := by
  have u : 0 ≤ (1.625-2.31*z)*T :=
    mul_nonneg (by linarith only [h.broad]) h.nt
  by_contra! x
  linarith only [h.weak,mul_le_mul_of_nonneg_left (by linarith only [u,x,h.ud] :
    1+2*δ-z-(1.625-2.31*z)*T ≤ 0.90) h.nd.le, h.ud,
    mul_lt_mul_of_pos_left x h.pz,x]
end Zone
lemma chord {a c e : ℝ} (pa : 0 < a) (pc : 0 ≤ c) (pd : 0 < D)
    (ht : D*T ≤ R) (nt : 0 ≤ T)
    (right : 0 < a*D*D+e*D*R-c*R*R) : 0 < a+e*T-c*T*T := by
  rcases le_total 0 (e-c*T) with l|l
  · linarith only [pa,mul_nonneg l nt]
  have p := mul_nonneg pd.le nt
  have d := sub_nonneg.mpr ht
  have r : 0 ≤ R := p.trans ht
  apply pos_of_mul_pos_right _ (mul_nonneg pd.le pd.le)
  linarith only [right,mul_nonneg (mul_nonneg (neg_nonneg.mpr l) pd.le) d,
    mul_nonneg (mul_nonneg pc r) d]
lemma bound (lz : 0.02 ≤ z) (uz : z ≤ 0.15) (nt : 0 ≤ T)
    (ut : (1.625-2.31*z)*T ≤ 1.05-z-40*z*z) :
    (2+T)*(1+z)*T <
    (1.96-1.9*(1.05-z-(1.625-2.31*z)*T))*0.975*(1-0.4*z) := by
  have p := pay_range lz uz
  have u : 0 < 1-0.4*z := by linarith
  have r := chord (a:=(1.96-1.9*(1.05-z))*0.975*(1-0.4*z))
    (c:=1+z) (e:=1.9*(1.625-2.31*z)*0.975*(1-0.4*z)-2*(1+z))
    (mul_pos (mul_pos (by linarith) (by norm_num)) u) (by linarith) (by linarith)
    ut nt (by linarith only [p])
  linarith only [r]
namespace Zone
variable (h : Zone δ A H m T z)
include h
lemma room : Fold.ask δ z T*T+1.9*z*z < 1.96*δ := by
  have d : 0 < 1-δ := by linarith only [h.ud]
  have g : 0 < 1-0.4*z := by linarith only [h.range]
  unfold Fold.ask
  rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt,div_lt_iff₀ (mul_pos d g)]
  have B : δ*(2+T)*(1+z)*T < (1.96*δ-1.9*z*z)*(0.975*(1-0.4*z)) := by
    rcases le_total z 0.02 with l|l
    · have e : (2+T)*(1+z)*T ≤ 2.62*1.02*0.62 :=
        mul_le_mul (mul_le_mul (by linarith only [h.ut]) (by linarith only [l])
          (by linarith only [h.pz]) (by norm_num)) h.ut h.nt (by norm_num)
      have v : 1.83*δ ≤ 1.96*δ-1.9*z*z := by
        linarith only [mul_le_mul l l h.pz.le (by norm_num),h.pd]
      linarith only [mul_le_mul v (show 0.975*0.992 ≤ 0.975*(1-0.4*z) by linarith only [l])
        (by norm_num) (by linarith only [v,h.nd]),mul_le_mul_of_nonneg_left e h.nd.le,h.nd]
    have j : z*z ≤ δ*(1.05-z-(1.625-2.31*z)*T) := by
      linarith only [h.weak,mul_le_mul_of_nonneg_left h.ud h.nd.le]
    have i : (1.625-2.31*z)*T ≤ 1.05-z-40*z*z := by
      apply le_of_mul_le_mul_left _ h.nd
      linarith only [j,mul_le_mul_of_nonneg_right h.ud (mul_nonneg h.pz.le h.pz.le)]
    have q := mul_lt_mul_of_pos_left (bound l h.range h.nt i) h.nd
    linarith only [q,mul_le_mul_of_nonneg_right j g.le]
  have u : 0 ≤ 1.96*δ-1.9*z*z := by
    have j : 0 ≤ δ*(2+T)*(1+z)*T := by
      have := h.nd
      have := h.pz
      have := h.nt
      positivity
    exact nonneg_of_mul_nonneg_left (j.trans B.le) (by positivity)
  linarith only [B,mul_le_mul_of_nonneg_right h.ud (mul_nonneg u g.le)]
end Zone
end Coast
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Coast
open Arcs Track Soft Infer Strong Fold Cascade
variable {z γ c d e T J H P K Q k A m : ℝ}
lemma ask_high (nd : 0 ≤ δ) (ud : δ < 1) (nt : 0 ≤ T) (nz : 0 ≤ z)
    (uz : z ≤ 0.15) : δ*(2+T) ≤ (1-δ)*ask δ z T := by
  have h : 0 < 1-0.4*z := by linarith
  have r := mul_pos (sub_pos.mpr ud) h
  rw [ask,← mul_div_assoc,le_div_iff₀ r]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ud.le) nd)
    (by linarith : 0 ≤ 2+T)) nz]
lemma tight {q j n b S u : ℝ} (h : Savings.Gain.Data z q j n b S u)
    (sz : b+4*n ≤ 1.35*z) :
    1.94*q^2 + 0.84*(z^2-q^2) ≤ z^2+u := by
  have hi : q+3*n ≤ 1.35*z := by linarith only [h.cover,sz,h.size]
  rcases h.alternative with t|t
  · linarith only [t,mul_le_mul_of_nonneg_right hi h.nq,
      mul_nonneg h.nq (sub_nonneg.mpr h.row),congrArg (·*n) h.size,
      sq_nonneg q,sq_nonneg n,sq_nonneg (z-q)]
  have d : 4*j^2*n/S ≤ j*n := by
    apply (div_le_iff₀ (by linarith only [h.sig] : 0 < S)).mpr
    linarith only [mul_le_mul_of_nonneg_right (show 4*j ≤ S by
        linarith only [h.size,h.nn,h.sig,h.cap,h.row]) (mul_nonneg h.nj h.nn)]
  linarith only [t (1/2),d,congrArg (·*n) h.size,mul_le_mul_of_nonneg_right sz h.nn,
    sq_nonneg (1.35*z-q-6*n),sq_nonneg z,sq_nonneg q,mul_nonneg h.nq (sub_nonneg.mpr h.row)]
def speed (d z q : ℝ) := (2-(2.5-0.44*d)*q)*q+(1-0.16*d)*(z^2-q^2)
structure Offer (D : Arcs V W) (G : Web V) (Y : Finset V) (w l : V → ℝ)
    (δ z T d : ℝ) : Prop where
  valid : D.Valid G Y w δ
  kind : d = 0 ∨ d = 1
  small : D.total ≤ z
  gain : speed d z D.total ≤ 2*D.total-4*D.total^2+
    (z^2+D.returned G Y+gone G Y (w-D.pay))
  cost : z ≤ D.total+ask δ z T*D.defect Y w l+d*loss δ z T (ask δ z T)
lemma cheap [Fintype V] (v : D.Pattern G Y C w δ) (q : D.total ≤ z)
    (paid : z ≤ D.total+ask δ z T*D.defect Y w l) : Offer D G Y w l δ z T 0 := by
  refine ⟨v.toValid,Or.inl rfl,q,?_,by simpa using paid⟩
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  unfold speed
  linarith only [a,Savings.half v]
def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.625*lengthCost X w l ≤ 1
lemma from_system (h : System G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ld : 0.00625 ≤ δ) (ud : δ ≤ 0.025) (ba : 2 ≤ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X, w i) ≤ (a:ℝ)+2*δ)
    (range : Safe G X w l a) (pz : 0 < z) :
    Zone δ (energy G X w a) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z := by
  have e : (∑ i ∈ X,w i*surplus G X w z i) = sq G X w-(∑ i ∈ X,w i)*(1+z) := by
    unfold sq surplus
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, rect_load]
  refine ⟨ld,ud,(show (2 : ℝ) ≤ a by exact_mod_cast ba).trans ge,
    len_nonneg h.pos.nn h.len,h.energy_nn (by omega),range,pz,?_,?_,?_⟩
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · unfold energy
    linarith only [up,e]
  · linarith only [e,h.test]
end Coast
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace March
open Bits
variable {δ z A T H m q d h k s x y f A' T' Δ : ℝ}
def spend (δ z T : ℝ) := (0.32*z+1.16*δ)*z+0.017*δ+0.429*Fold.ask δ z T*T
def den (δ z : ℝ) := (1-δ)*(1-0.4*z)
def askN (z T : ℝ) := (2+T)*(1+z)
def spentN (δ z T : ℝ) :=
  den δ z*((0.32*z+1.16*δ)*z+0.017*δ)+0.429*δ*askN z T*T
end March
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace March
open Bits
variable {δ z A T H m q d h k s x y f A' T' Δ : ℝ}
open Fold
section
variable (r : Coast.Zone δ A H m T z)
include r
def speed (d q : ℝ) := 2-(2.5-0.44*d)*q
end
lemma rate (b : d=0 ∨ d=1) (nq : 0 ≤ q) (uq : q ≤ z) (uz : z ≤ 0.15) :
    1.625 ≤ speed d q ∧ speed d q ≤ 2 ∧ speed d q*q ≤ Coast.speed d z q := by
  have w := pow_le_pow_left₀ nq uq 2
  unfold speed Coast.speed
  rcases b with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;> linarith only [nq,uq,uz,w]
end March
end
end Packet617
end Bounty

namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay
open Strong Sample Infer Boost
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
def quote (δ z k e T γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*γ*T - M*H₀
def test (δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f)
def mark (δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  (a+m)*γ-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)
def slope (δ z T γ s b m Y x y : ℝ) :=
  (m+Y)*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)
def primary (δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote δ z k e T γ R H₀ L s b m M Y w v j+test δ z k e s b w v x y i f+
      mark δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)
def secondary (δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope δ z T γ s b m Y x y+al p o a t k f*γ
def third (z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k
def fourth (z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + ν*a-i)-share p a k * ν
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
structure Pass (δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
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
  first : 0 ≤ primary δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth z k ν s b M Y w j p t i f
structure Table (δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f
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
def award (δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote δ z k e T γ R H₀ L s b m M Y w v 0 + test δ z k e s b w v x y 0 f +
      mark δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope δ z T γ s b m Y x y*u +
    k*(amount M s b w z + ν*Y-charge s b x y*v)*h +
    (amount M s b w z + ν*(1+2*Y))*J
lemma net {δ z k e T γ ν R H₀ L s b m M Y w v j x y i f E P J h u r : ℝ}
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote δ z k e T γ R H₀ L s b m M Y w v j + test δ z k e s b w v x y i f +
        mark δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope δ z T γ s b m Y x y*u+
      (k*(amount M s b w z + ν*Y-charge s b x y*v)-i*f)*h+
      (amount M s b w z + ν*(1+2*Y+j)-i)*J) :
    k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]
lemma Stage.proceed (d : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (r₀ : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f) :
    k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  have g : Mix p t o (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,r₀.zero,r₀.full.trans d.uc⟩
  have v := g.cash r₀ d.np d.nv
    (add_nonneg (mul_nonneg d.pg.le d.nE) (mul_nonneg d.nv d.nJ)) d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  apply net common p₀.ni p₀.nj d.price
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le v g.clip
    (between d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four
def menu (z k e γ s b m M Y w v : ℝ) : Rates :=
  { S := s, B := b/2, L := m*γ, H := amount M s b w z, Y := Y,
    Q := extraPay (w*z) v (1-k+e), O := extraPay (w*z) v (1-k+e) }
lemma settle (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M) (nv : 0 ≤ v)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u) :
    let q := pick (w*z) v (c-z+e-f-h)
    let m₀ := menu z k e γ s b m M Y w v
    k*(r-tariff ν 0 z m₀ δ γ c k T E u h f x y q q)+
      capCost ((w*z)^2) ((w*z)^2) n m₀ δ z γ c k T E P (γ*E+ν*J) J F H ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have e₁ : 1-k+e-f-h = c-z+e-f-h := by linarith only [g.edge]
  have r₁ : w*z+v*(1-k+e-f-h) ≤ q := by
    rw [e₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ..) nv)
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ charge s b x y by unfold charge; positivity))
  have w₁ := mul_le_mul_of_nonneg_left g.bound
    (mul_nonneg (mul_nonneg (show 0 ≤ overall s b by unfold overall; positivity) (sq_nonneg w)) g.nz)
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,slope,amount,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,boxFee,amount,overall,zero_mul,add_zero,sub_zero]
  unfold overall at w₁
  unfold charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,w₁,v₀]
theorem Stage.deliver (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tab : Table δ z k e T γ ν R H₀ L s b m M Y w v) :
    Suffices ((w*z)^2) ((w*z)^2) n (menu z k e γ s b m M Y w v)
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
    settle g tab.ns tab.nb tab.nM tab.nv d.nx d.ny (g.proceed r₀ tab.nY d)⟩
end Bay
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay.Reef
open Bits
def height (T : ℝ) := 1.044-1.625*T
def lever (T : ℝ) := 7.44-6.39*T-2.7*T*T-6.5*T*T*T
def short (z T : ℝ) := height T-z*lever T
def fee (δ z T : ℝ) := δ*(1.78+12*z+0.81*T)
def factor (δ z : ℝ) := 2.12*δ+1.18*z*z
def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0 s b m M Y w v
def tilt (B : Block 1) : Bool :=
  let b := 119
  let a0 := Pack.const 46
  let a1 := Pack.const 261
  let a2 := Pack.const 13
  let a3 := Pack.aff b 1 (B 0).1 (B 0).2
  let a4 := a2.times a3
  let a5 := a1.times (Pack.const 3200)
  let a6 := a5.times (Pack.aff b 1 1 1)
  let a7 := a6.minus a4
  let a8 := a0.times a7
  let a9 := Pack.const 186
  let a10 := Pack.const 639
  let a11 := a10.times a3
  let a12 := a9.times (Pack.const 400000)
  let a13 := a12.times (Pack.aff b 1 1 1)
  let a14 := a13.minus a11
  let a15 := Pack.const 27
  let a16 := a15.times a3
  let a17 := a16.times a3
  let a18 := a14.times (Pack.const 10000)
  let a19 := a18.times (Pack.aff b 1 1 1)
  let a20 := a19.minus a17
  let a21 := Pack.const 13
  let a22 := a21.times a3
  let a23 := a22.times a3
  let a24 := a23.times a3
  let a25 := a20.times (Pack.const 20000)
  let a26 := a25.times (Pack.aff b 1 1 1)
  let a27 := a26.minus a24
  let a28 := a8.times (Pack.const 2500000000)
  let a29 := a28.times (Pack.aff b 1 1 1)
  let a30 := a29.times (Pack.aff b 1 1 1)
  let a31 := a30.plus a27
  let a32 := a3.times (Pack.const 20000000000)
  let a33 := a32.times (Pack.aff b 1 1 1)
  let a34 := a33.times (Pack.aff b 1 1 1)
  let a35 := a27.plus a34
  let a36 := a35.times a35
  let a37 := a31.times (Pack.const 2000000000000000)
  let a38 := a37.times (Pack.aff b 1 1 1)
  let a39 := a38.times (Pack.aff b 1 1 1)
  let a40 := a39.times (Pack.aff b 1 1 1)
  let a41 := a40.minus a36
  Pack.pass b 7 a41
def tilt_ok : Proves 1 100000 tilt (fun u => 0 ≤ 46*(height (u 0))+lever (u 0)-(lever (u 0)+u 0)*(lever (u 0)+u 0)) := by
  intro u B hx hc
  let s : Fin 1 → ℕ := ![1]
  let b := 119
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 46 1 46 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 261 250 1.044 (by norm_num)
  have p2 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p3 := hr 0
  have p4 := p2.mul p3
  have p5 := p1.scale 3200
  have p6 := p5.lift 0
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := p0.mul p7
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 186 25 7.44 (by norm_num)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) 639 100 6.39 (by norm_num)
  have p11 := p10.mul p3
  have p12 := p9.scale 400000
  have p13 := p12.lift 0
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 27 10 2.7 (by norm_num)
  have p16 := p15.mul p3
  have p17 := p16.mul p3
  have p18 := p14.scale 10000
  have p19 := p18.lift 0
  have p20 := p19.sub p17 (by decide +kernel)
  have p21 := Cert.atom (x:=t) (s:=s) (b:=b) 13 2 6.5 (by norm_num)
  have p22 := p21.mul p3
  have p23 := p22.mul p3
  have p24 := p23.mul p3
  have p25 := p20.scale 20000
  have p26 := p25.lift 0
  have p27 := p26.sub p24 (by decide +kernel)
  have p28 := p8.scale 2500000000
  have p29 := p28.lift 0
  have p30 := p29.lift 0
  have p31 := p30.add p27 (by decide +kernel)
  have p32 := p3.scale 20000000000
  have p33 := p32.lift 0
  have p34 := p33.lift 0
  have p35 := p27.add p34 (by decide +kernel)
  have p36 := p35.mul p35
  have p37 := p31.scale 2000000000000000
  have p38 := p37.lift 0
  have p39 := p38.lift 0
  have p40 := p39.lift 0
  have p41 := p40.sub p36 (by decide +kernel)
  refine p41.yes (m:=7) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def angles : Tree 1 := (.leaf 0)
def tilt_good : angles.run (fun B _ => tilt B) ![(0,62000)] = true := by decide +kernel
lemma lever_good {T : ℝ} (nt : 0 ≤ T) (ut : T ≤ 0.62) :
    0 ≤ 46*(height T)+lever T-(lever T+T)*(lever T+T) := by
  have h : Inside 100000 ![(0,62000)] ![T] := by
    intro i
    fin_cases i
    norm_num
    constructor <;> linarith
  exact Tree.good (P:=fun u => 0 ≤ 46*(height (u 0))+lever (u 0)-(lever (u 0)+u 0)*(lever (u 0)+u 0))
    (fun u B _ => tilt_ok u B) angles h tilt_good
variable {A H m T z a : ℝ}
lemma range (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) : z ≤ 0.144 := by
  have u : 0 ≤ (1.625-2.31*z)*T :=
    mul_nonneg (by linarith only [h.range]) h.nt
  by_contra! x
  linarith only [h.weak,mul_le_mul_of_nonneg_left (by linarith only [u,x,d] :
    1+2*δ-z-(1.625-2.31*z)*T ≤ 0.9) h.nd.le, d,
    mul_lt_mul_of_pos_left x h.pz,x]
lemma high (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) :
    H+m*z ≤ height T := by
  unfold height
  linarith only [h.av,d,h.safe]
lemma low (h : Coast.Zone δ A H m T z) (d : 46*δ ≤ 1) :
    H ≤ short z T := by
  unfold short
  rcases le_total (lever T) m with l|l
  · linarith only [high h d,mul_le_mul_of_nonneg_right l h.pz.le]
  have p : 0 ≤ (m+T)^2-m := nonneg_of_mul_nonneg_right
    ((add_nonneg h.nh (mul_nonneg h.pm.le h.pz.le)).trans h.pal) h.nd
  have k : 0 ≤ m-1+2.31*T := by linarith only [h.bm,h.nt]
  have b : 46*z ≤ m+lever T+2*T-1 := by
    linarith only [h.small,mul_le_mul_of_nonneg_right d k,l,h.bm,h.ut]
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr l),
    lever_good h.nt h.ut,mul_le_mul_of_nonneg_right d p,h.pal]
end Bay.Reef
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Bay.Lagoon
def height (T : ℝ) := 1.044-1.625*T
def lever (T : ℝ) := 7.44-6.39*T-2.7*T*T-6.5*T*T*T
def short (z T : ℝ) := height T-z*lever T
def fee (δ z T : ℝ) := δ*(2+T+2.8*z)
def factor (δ z : ℝ) := 2.12*δ+1.18*z*z
def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0 s b m M Y w v
end Bay.Lagoon
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay
open Strong Sample Infer Boost
variable {γ γ' ν z c k e T E P B J F H s u h f q r n R : ℝ}
lemma cheaper (pt : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (le : γ' ≤ γ) (ne : 0 ≤ E) :
    Point δ z γ' ν 0 c k e (P+(γ-γ')*E) (γ'*E+ν*J) F J u h f r := by
  have a := mul_le_mul_of_nonneg_right le pt.length
  refine ⟨pt.zero,pt.full,pt.length,pt.extra,pt.common,by linarith only [a,pt.cap],
    by linarith only [a,pt.large],?_⟩
  intro j w pj jw cw fw
  have pw := pj.trans_le jw
  have nw : 0 ≤ 1-f/w := sub_nonneg.mpr ((div_le_one pw).mpr (pt.full.trans cw))
  have jd : j ≤ denom w j f := by
    unfold denom
    apply le_of_mul_le_mul_left _ pw
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right jw pt.zero]
  have v : (γ-γ')*E ≤ denom w j f * ((γ-γ')*E/j) := by
    rw [← mul_div_assoc,le_div_iff₀ pj]
    linarith only [mul_le_mul_of_nonneg_right jd (mul_nonneg (sub_nonneg.mpr le) ne)]
  rw [add_div]
  linarith only [pt.test _ _ pj jw cw fw,v,mul_le_mul_of_nonneg_left a (mul_nonneg pj.le nw)]
lemma raise_cost {a : Rates} (le : γ' ≤ γ) (ne : 0 ≤ E) (nk : 0 ≤ k)
    (lb : Suffices s s n a δ z γ' ν 0 c k e T E (P+(γ-γ')*E) (γ'*E+ν*J) J F H R) :
    Suffices s s n a δ z γ ν 0 c k e T E P (γ*E+ν*J) J F H R := by
  refine ⟨lb.1,lb.2.1,lb.2.2.1,?_⟩
  intro u h f r pt
  obtain ⟨x,y,p,q,nx,ux,ny,uy,pp,pq,g⟩ := lb.2.2.2 u h f r (cheaper pt le ne)
  refine ⟨x,y,p,q,nx,ux,ny,uy,pp,pq,?_⟩
  have ny' : 0 ≤ a.Y := lb.1.2.2.2.2.2.2.1
  unfold tariff capCost at g ⊢
  linarith only [g,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le pt.length) (mul_nonneg nk ny')]
open Coast Fold
variable {A m d : ℝ}
structure Span (δ : ℝ) : Prop where
  large : 0.01428 ≤ δ
  small : 46*δ ≤ 1
lemma Span.top (s : Span δ) : δ ≤ 0.02174 := by linarith only [s.small]
lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.large]
lemma Span.sd (s : Span δ) : δ < 1 := by linarith only [s.top]
end Bay
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {δ : ℝ}
namespace Fold
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}
open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}
open Strong Sample
variable {H W : ℝ}
namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g
theorem almost (s : Bay.Span δ) (aa : 1.35 ≤ a) (uz : z ≤ 0.054) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  have h : 1 ≤ a := by linarith only [aa]
  rcases le_total a 1.6 with a0|a0
  · exact ⟨_,g.claim_high (tidewaxGives aa a0 uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.12 with a1|a1
  · exact ⟨_,g.claim_high (tiderindGives a0 a1 uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.56 with a2|a2
  · exact ⟨_,g.claim_high (tidetwigGives a1 a2 uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 3 with a3|a3
  · exact ⟨_,g.claim_high (tidebarkGives a2 a3 uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  exact ⟨_,g.claim_high (tidefernGives a3 g.ua uz s.large s.top)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
end Frame
end Fold
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Bay
open Strong Sample Infer Boost Coast Fold
variable {γ γ' ν z c k e T E P B J F H s u h f q r n R A m d : ℝ}
lemma ask_pos (v : Zone δ A H m T z) (s : Span δ) : 0 < ask δ z T := by
  have d := v.nd
  have x : 0 < 1-δ := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [v.range]
  have t := v.nt
  have p := v.pz
  unfold ask
  positivity
lemma below (v : Zone δ A H m T z) (s : Span δ) : Lagoon.fee δ z T ≤ ask δ z T := by
  have x : 0 < 1-δ := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [v.range]
  unfold Lagoon.fee ask
  rw [le_div_iff₀ (mul_pos x y)]
  have n : 0 ≤ 2+T+2.8*z := by linarith only [v.pz,v.nt]
  linarith only [mul_le_mul_of_nonneg_left (show (2+T+2.8*z)*(1-0.4*z) ≤ (2+T)*(1+z) by
    linarith only [sq_nonneg z,mul_nonneg v.nt v.pz.le]) s.pd.le,
    mul_nonneg (mul_nonneg (sq_nonneg δ) n) y.le]
lemma above (v : Zone δ A H m T z) (s : Span δ) (lz : 0.08 ≤ z) :
    ask δ z T ≤ Reef.fee δ z T := by
  have x : 0.978 ≤ 1-δ := by linarith only [s.top]
  have y : 0.94 ≤ 1-0.4*z := by linarith only [v.range]
  have r := mul_le_mul x y (by norm_num) (by linarith only [x] : 0 ≤ 1-δ)
  unfold Reef.fee ask
  rw [div_le_iff₀ (by linarith only [r] : 0 < (1-δ)*(1-0.4*z))]
  have n : 0 ≤ 1.78+12*z+0.81*T := by linarith only [v.pz,v.nt]
  have w : (2+T)*(1+z) ≤ (1.78+12*z+0.81*T)*(0.978*0.94) := by
    linarith only [mul_le_mul_of_nonneg_right v.ut v.pz.le,lz,v.ut]
  linarith only [mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left r n)) s.pd.le]
def knob (a : ℝ) := max 0 (min 1 (10*(a-1.35)))
def upper (δ z T : ℝ) :=
  if z ≤ 0.0805 then ask δ z T else Reef.fee δ z T
def priceAt (δ z T a : ℝ) :=
  ask δ z T + knob a*(upper δ z T-ask δ z T)
lemma factor_nn (s : Span δ) (z : ℝ) : 0 ≤ Reef.factor δ z := by
  unfold Reef.factor
  linarith only [s.pd,sq_nonneg z]
lemma costs (v : Zone δ A H m T z) (s : Span δ) (a : ℝ) :
    ask δ z T ≤ priceAt δ z T a ∧ priceAt δ z T a ≤ upper δ z T ∧
    (a ≤ 1.35 ∨ z ≤ 0.05 → priceAt δ z T a = ask δ z T) ∧
    (1.5 ≤ a → 0.0805 < z → priceAt δ z T a = Reef.fee δ z T) := by
  have h : ask δ z T ≤ upper δ z T := by
    unfold upper
    split
    · exact le_rfl
    exact above v s (by linarith)
  have n : 0 ≤ knob a := le_max_left ..
  have u : knob a ≤ 1 := max_le zero_le_one (min_le_left ..)
  unfold priceAt
  refine ⟨le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr h)),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)]
  · rintro (a₁|a₂)
    · have k : knob a = 0 :=
        max_eq_left ((min_le_right ..).trans (by linarith))
      rw [k,zero_mul,add_zero]
    rw [upper,if_pos (by linarith : z ≤ 0.0805),sub_self,mul_zero,add_zero]
  intro a₁ a₂
  rw [upper,if_neg (not_le.mpr a₂),knob,min_eq_left (by linarith : 1 ≤ 10*(a-1.35)),
    max_eq_right zero_le_one]
  ring
open Soft Track Arcs
def active (Y : Finset V) (w t : V → ℝ) := ∑ i ∈ Y, rem w t i
lemma active_eq (ct : Cut Y t) :
    active Y w t = ∑ i ∈ tail Y t,rem w t i := by
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  have e : t i = 1 := (ct.ub i).antisymm (le_of_not_gt fun lt => hn (mem_filter.mpr ⟨hi,lt⟩))
  simp [rem,e]
def schedule (G : Web V) (X Y : Finset V) (w l : V → ℝ) (δ z T : ℝ) (t : V → ℝ) :=
  Track.price G X Y w l z (priceAt δ z T (active Y w t/z)) (Reef.factor δ z) 0 t
lemma schedule_cont (G : Web V) (X Y : Finset V) (w l : V → ℝ) (δ z T : ℝ) :
    Continuous (schedule G X Y w l δ z T) := by
  unfold schedule Track.price
  simp only [zero_mul,add_zero,priceAt,knob,active,rem]
  fun_prop
def Route (δ z T : ℝ) :=
  ∀ a, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → Reef.Ready δ a z T
lemma ask_for {b : ℕ}
    (hLagoon : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 → (a ≤ 1.5 ∨ z ≤ 0.0805) → Lagoon.Ready δ a z T)
    (v : Zone δ A H m T z) (s : Span δ) (h : Route δ z T)
    (cp : Cap G X b) (am : (b:ℝ) ≤ m)
    (r : Plan G X Y w l t g δ z γ ν 0 c k 0 T E P J H D)
    (var : variance Y w t ≤ δ) (eq : γ = priceAt δ z T (k/z)) (fn : ν = Reef.factor δ z) :
    k ≤ 1.35*z ∧ z ≤ D.total+ask δ z T*D.defect Y w l +
      ν*D.margin Y w (surplus G X w z)+loss δ z T (ask δ z T) := by
  obtain ⟨eg,_,at0,at1⟩ := costs v s (k/z)
  rw [← eq] at eg at0 at1
  have pk := r.powerful ((ask_high v.nd.le s.sd v.nt v.pz.le v.range).trans
    (mul_le_mul_of_nonneg_left eg (sub_nonneg.mpr s.sd.le))) s.sd
  have nk := mul_nonneg r.nν r.nJ
  have f : Frame δ z (ask δ z T) c k (k/z) T E P (variance Y w t) :=
    ⟨v.pd,v.ud,v.pz,v.range,r.edge,pk,div_mul_cancel₀ _ v.pz.ne',v.nt,v.ut,rfl,
      r.nE,r.et,r.nP,v.room,by linarith only [var],
      by linarith only [r.budget,r.nP,nk,mul_le_mul_of_nonneg_right eg r.nE]⟩
  rcases le_total (k/z) 1.35 with lo|hi
  · rw [at0 (.inl lo)] at r
    obtain ⟨a',x⟩ := f.low (e:=0) (H:=H) lo r.nν (le_refl 0) r.nJ
    have j := r.apply_claim pk x
    rw [paid_eq] at j
    exact ⟨(div_le_iff₀ v.pz).mp lo,by simpa [add_assoc] using j⟩
  exfalso
  rcases le_total z 0.05 with small|big
  · rw [at0 (.inr small)] at r
    obtain ⟨a',x⟩ := f.almost (e:=0) (H:=H) s hi (small.trans (by norm_num)) r.nν (le_refl 0) r.nJ
    linarith only [r.bad,r.apply_claim pk x]
  have uc : c ≤ 1 := by linarith only [r.edge,(le_div_iff₀ v.pz).mp hi,v.pz]
  have st : Stage δ z k 0 T γ ν (Reef.height T) (Reef.short z T)
      c E J P (variance Y w t) H m :=
    ⟨s.pd,s.sd,v.pz.le,pk,by linarith only [f.uk],le_rfl,(ask_pos v s).trans_le eg,r.nν,r.nc,
      uc,r.edge,r.nE,r.et,r.nJ,r.nP,r.budget.le,f.deal,Reef.high v s.small,Reef.low v s.small⟩
  have zz : z*(k/z)=k := mul_div_cancel₀ _ v.pz.ne'
  by_cases close : k/z ≤ 1.5 ∨ z ≤ 0.0805
  · obtain ⟨ss,b',m',M,Y',w',v',tab⟩ := hLagoon hi f.ua big
      (Reef.range v s.small) v.nt v.ut close
    rw [zz,show Lagoon.factor δ z = ν from fn.symm] at tab
    have le := (below v s).trans eg
    have st' : Stage δ z k 0 T (Lagoon.fee δ z T) ν (Reef.height T) (Reef.short z T)
        c E J (P+(γ-Lagoon.fee δ z T)*E) (variance Y w t) H m :=
      ⟨s.pd,s.sd,v.pz.le,pk,st.uk,le_rfl,by
        unfold Lagoon.fee
        exact mul_pos s.pd (by linarith only [v.nt,v.pz]),
        r.nν,r.nc,uc,r.edge,r.nE,r.et,r.nJ,add_nonneg r.nP (mul_nonneg (sub_nonneg.mpr le) r.nE),
        by linarith only [r.budget],f.deal,st.bound,st.small⟩
    have y := raise_cost le r.nE pk.le (st'.deliver tab)
    linarith only [r.bad,Boost.apply_charge r cp am pk y]
  push Not at close
  obtain ⟨ss,b',m',M,Y',w',v',tab⟩ := h _ hi f.ua big
  rw [zz,← fn,← at1 close.1.le close.2] at tab
  linarith only [r.bad,Boost.apply_charge r cp am pk (st.deliver tab)]
def limit (δ z T d : ℝ) :=
  if d = 1 then ask δ z T else upper δ z T
structure Deal (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ)
    (δ z T d : ℝ) : Prop where
  valid : D.Valid G Y w δ
  kind : d = 0 ∨ d = 1
  small : D.total ≤ z
  gain : speed d z D.total ≤ 2*D.total-4*D.total^2+
    (z^2+D.returned G Y+gone G Y (w-D.pay))
  cost : z ≤ D.total+limit δ z T d*D.defect Y w l+
    Reef.factor δ z*D.margin Y w (surplus G X w z)+d*loss δ z T (ask δ z T)
lemma free [Fintype V] (r : D.Pattern G Y C w δ) (sm : D.total ≤ z)
    (cost : z ≤ D.total+upper δ z T*D.defect Y w l+
      Reef.factor δ z*D.margin Y w (surplus G X w z)) :
    Deal D G X Y w l δ z T 0 := by
  refine ⟨r.toValid,Or.inl rfl,sm,?_,by simpa [limit] using cost⟩
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ r.residual)
  unfold speed
  linarith only [a,Savings.half r]
lemma offer [Fintype V] {b : ℕ}
    (hLagoon : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 → (a ≤ 1.5 ∨ z ≤ 0.0805) → Lagoon.Ready δ a z T)
    (h : System G X w l δ b) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+0))
    (v : Zone δ A (∑ i ∈ X,w i*surplus G X w z i) m T z)
    (s : Span δ) (ht : Route δ z T) (am : (b:ℝ) ≤ m)
    (r : Chart G Y w (schedule G X Y w l δ z T t) t g δ 0.49998 P D)
    (j : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Deal D' G X Y w l δ z T d := by
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  let γ := priceAt δ z T (k/z)
  let ν := Reef.factor δ z
  have ng : 0 ≤ γ := (ask_pos v s).le.trans (costs v s _).1
  have ug : γ ≤ upper δ z T := (costs v s _).2.1
  have nv : 0 ≤ ν := factor_nn s _
  have pw := h.pos.mono sub
  have nn : Nonneg Y (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  unfold schedule at r
  rw [active_eq r.cut] at r
  rcases le_total z D.total with u|u
  · obtain ⟨E,p,q,_⟩ := r.pat.thin s.sd.le v.pz u
    exact ⟨E,0,free p q.le (by
      linarith only [q,mul_nonneg (ng.trans ug) (p.defect_nn fun i hi => h.len _ (sub hi)),
        mul_nonneg nv (p.margin_nn nn)])⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ ν 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,free r.pat u (by
      linarith only [ok,mul_le_mul_of_nonneg_right ug (r.pat.defect_nn fun i hi => h.len _ (sub hi))])⟩
  have y : Survey G X Y w l t δ c k (1+0) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,s.pd.le,s.sd.le⟩
  have pr : Plan G X Y w l t g δ z γ ν 0 c k 0 T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,j,v.pz.le,ng,nv,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  obtain ⟨sm,paid⟩ := ask_for hLagoon v s ht h.cap am pr var rfl rfl
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,u,?_,by simpa [limit] using paid⟩
  have e := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat j (by linarith only [s.top] : δ ≤ 0.06) u
    (by linarith only [v.range] : z ≤ 0.224) (by linarith only [e,v.pz])
  have en := tight sav (by linarith only [e])
  unfold speed
  linarith only [en,sq_nonneg D.total]
section
open Multiply
variable [Fintype V] {n : ℕ} [NeZero n]
lemma obtain_offer
    (hLagoon : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 → (a ≤ 1.5 ∨ z ≤ 0.0805) → Lagoon.Ready δ a z T)
    (hs : System (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ b)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+0))
    (v : Zone δ A (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z)
    (s : Span δ) (ht : Route δ z T) (am : (b:ℝ) ≤ m) (big : 200 ≤ n) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Deal D (extend G n) (Multiply.copies X n) (Multiply.copies Y n) (divide w n) (same l n) δ z T d := by
  have sd : δ < 1 := by linarith only [v.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let L := schedule (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) δ z T
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    have c := sub_nonneg.mpr (hs.len _ (sub' hi))
    have u := sub_nonneg.mpr (mi _ (sub' hi))
    unfold L schedule Track.price
    rw [zero_mul,add_zero]
    exact add_nonneg (mul_nonneg ((ask_pos v s).le.trans (costs v s _).1) c)
      (mul_nonneg (factor_nn s _) u)
  obtain ⟨t,g,P,D,r,j,c⟩ := Multiply.acquire G pw n L (schedule_cont ..) pl
    (fun t => uniform_price w l z _ _ 0 t) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact offer hLagoon hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide v s ht am r j
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,v.pd,v.range,mul_le_mul_of_nonneg_left u v.nd.le]))
end
theorem arrange [Fintype W] (h : System G X w l δ (a+1)) (sub : Y ⊆ X)
    (mass : (∑ i ∈ Y,w i) = 1+z)  
    (v : Deal D G X Y w l δ z T d) :
    ∃ R, Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        speed d z D.total + 2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  obtain ⟨R,e,s⟩ := v.valid.save_order
  refine ⟨R,e,?_⟩
  linarith only [v.valid.ordered_drop sub h.pos.nn a mass (R:=R) s,v.gain]
lemma route_of
    (hReef : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 → Reef.Ready δ a z T)
    (v : Zone δ A H m T z) (s : Span δ) : Route δ z T :=
  fun _ h1 h2 h3 => hReef h1 h2 h3 (Reef.range v s.small) v.nt v.ut
end Bay
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Tide
open Coast Bay
open Arcs Track Soft Infer Strong Fold Cascade
variable {z γ c d e T J H P K Q k A m : ℝ}
theorem quote (v : Zone δ A H m T z) (d : Span δ) (sz : z ≤ 0.054) (r : Plan G X Y w l t g δ z γ 0 0 c k 0 T K P J H D)
    (var : variance Y w t ≤ δ) (req : γ = ask δ z T) :
    k ≤ 1.35*z ∧ z ≤ D.total+γ*D.defect Y w l+loss δ z T γ := by
  have sd : δ < 1 := by linarith only [v.ud]
  have pk := r.powerful (req.symm ▸ ask_high v.nd.le sd v.nt v.pz.le v.range) sd
  have frame : Frame δ z γ c k (k/z) T K P (variance Y w t) :=
    ⟨v.pd,v.ud,v.pz,v.range,r.edge,pk,div_mul_cancel₀ _ v.pz.ne',v.nt,v.ut,req,
      r.nE,r.et,r.nP,req.symm ▸ v.room,by linarith only [var],
      by linarith only [r.budget,r.nP]⟩
  rcases le_total (k/z) 1.35 with lo|hi
  · obtain ⟨a',x⟩ := frame.low (e:=0) (H:=H) lo (le_refl 0) (le_refl 0) r.nJ
    have j := r.apply_claim pk x
    rw [paid_eq] at j
    exact ⟨(div_le_iff₀ v.pz).mp lo,by simpa using j⟩
  exfalso
  obtain ⟨a',x⟩ := frame.almost (e:=0) (H:=H) d hi sz (le_refl 0) (le_refl 0) r.nJ
  linarith only [r.bad,r.apply_claim pk x]
lemma finish [Fintype V] (h : System G X w l δ a) (box : Box G X w l δ)
    (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (len : lengthCost X w l = T) (wide : Wide G X w (1+0))
    (v : Zone δ A (∑ i ∈ X,w i*surplus G X w z i) m T z) (bound : Span δ) (sz : z ≤ 0.054)
    (r : Chart G Y w (price G X Y w l z (ask δ z T) 0 0 t) t g δ 0.49998 P D)
    (s : Savings.SpreadBound D Y (part Y t) w δ) (var : variance Y w t ≤ δ) :
    ∃ (D' : Arcs V W) (d : ℝ), Offer D' G Y w l δ z T d := by
  have sd : δ < 1 := by linarith only [v.ud]
  have nd := v.nd.le
  have pz := v.pz
  have uz := v.range
  let γ := ask δ z T
  have ng : 0 ≤ γ := nonneg_of_mul_nonneg_right
    ((show 0 ≤ δ*(2+T) by have := v.nt; positivity).trans
      (ask_high nd sd v.nt pz.le uz)) (sub_pos.mpr sd)
  have pw := h.pos.mono sub
  rcases le_total z D.total with m|m
  · obtain ⟨E,b,q,_⟩ := r.pat.thin sd.le pz m
    exact ⟨E,0,cheap b q.le (q.symm.le.trans (le_add_of_nonneg_right
      (mul_nonneg ng (b.defect_nn fun i hi => h.len _ (sub hi)))))⟩
  rcases le_or_gt z (D.total+D.margin Y w (price G X Y w l z γ 0 0 t)) with ok|bad
  · rw [paid_eq] at ok
    exact ⟨D,0,cheap r.pat m (by simpa using ok)⟩
  let c := ∑ i ∈ part Y t,main w t i
  let k := ∑ i ∈ tail Y t,rem w t i
  have y : Survey G X Y w l t δ c k (1+0) T :=
    ⟨h.pos,h.len,sub,r.cut,r.cl,rfl,rfl,(len_mono h.pos.nn h.len sub).trans_eq len,
      h.pal,box,wide,nd,sd.le⟩
  have pr : Plan G X Y w l t g δ z γ 0 0 c k 0 T (lengthCost (part Y t) (main w t) l) P
      (∑ i ∈ part Y t, main w t i * surplus G X w z i)
      (∑ i ∈ X,w i * surplus G X w z i) D :=
    ⟨y,r,s,pz.le,ng,le_rfl,le_rfl,(r.cut.total w).trans mass,mi,le_rfl,rfl,rfl,bad⟩
  obtain ⟨sm,paid⟩ := Tide.quote v bound sz pr var rfl
  refine ⟨D,1,r.pat.toValid,Or.inr rfl,m,?_,by simpa only [one_mul] using paid⟩
  have u := (Climb.rest_le r.cut pw).trans sm
  have sav := Savings.gain r.pat s (by linarith only [v.ud] : δ ≤ 0.06) m (by linarith : z ≤ 0.224)
    (by linarith only [u,pz])
  have en := tight sav (by linarith only [u])
  unfold speed
  linarith only [en,sq_nonneg D.total]
section
open Multiply
variable [Fintype V] {n : ℕ} [NeZero n]
lemma obtain_offer (hs : System (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ a)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+0))
    (v : Zone δ A (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z)
    (bound : Span δ) (sz : z ≤ 0.054) (big : 200 ≤ n) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Offer D (extend G n) (Multiply.copies Y n) (divide w n) (same l n) δ z T d := by
  have sd : δ < 1 := by linarith only [v.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let γ := ask δ z T
  have ng : 0 ≤ γ := nonneg_of_mul_nonneg_right
    ((show 0 ≤ δ*(2+T) by have := v.nt; have := v.nd; positivity).trans
      (ask_high v.nd.le sd v.nt v.pz.le v.range)) (sub_pos.mpr sd)
  let L := price (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) z γ 0 0
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    simpa only [L,price,zero_mul,add_zero] using mul_nonneg ng (sub_nonneg.mpr (hs.len _ (sub' hi)))
  obtain ⟨t,g,P,D,r,s,c⟩ := Multiply.acquire G pw n L (continuous_price ..) pl
    (uniform_price w l z γ 0 0) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact Tide.finish hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide v bound sz r s
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,v.pd,v.range,mul_le_mul_of_nonneg_left u v.nd.le]))
end
end Tide
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Mast
open Coast
open Bay (Span)
open Fold (ask loss)
variable {δ z T Q X Y U V : ℝ}
def quad (δ : ℝ) := 0.515+8.2*δ
def tilt (δ : ℝ) := 1.52+11.53*δ
def phi (δ Q T : ℝ) := Q*(1.08+quad δ*Q)+T*(2.023+tilt δ*Q+T)
def psi (T : ℝ) := T*(2.023+T)
def floor (δ z T : ℝ) := z*z+δ*(1-2.31*T)*z
structure Basin (δ z T Q : ℝ) : Prop where
  span : Span δ
  nz : 0 < z
  uz : z ≤ 0.144
  nt : 0 ≤ T
  ut : T ≤ 0.62
  small : Q+1.625*T ≤ 1+2*δ
  big : floor δ z T ≤ δ*Q
  mass : 3*z ≤ Q
structure Band (δ z T : ℝ) : Prop where
  s : Span δ
  pz : 0 < z
  uz : z ≤ 0.144
  nt : 0 ≤ T
  ut : T ≤ 0.62
  room : ask δ z T*T+1.9*z*z < 1.96*δ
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
open SpanPrice
lemma phi_diff (δ X Y U V : ℝ) :
    phi δ Y V-phi δ X U =
      (Y-X)*(1.08+quad δ*(X+Y)+tilt δ*V)+(V-U)*(2.023+tilt δ*X+U+V) := by
  unfold phi; ring
lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.05 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]
end Mast
end
end Packet617

namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Mast
open Arcs Coast SpanPrice
open Bay (Span)
variable {z d T : ℝ}
def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2*δ ∧ M ≤ δ*phi δ (A+M) T
def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))
section
variable {A M A' T' M' Q q : ℝ}
lemma cap (p : Span δ) (n : 0 ≤ Q) (nt : 0 ≤ T) (u : Q+1.625*T ≤ 1+2*δ) :
    phi δ Q T ≤ 1.99 := by
  have x : Q+1.625*T ≤ 1.044 := by linarith only [u,p.top]
  have b : phi δ Q T ≤ 1.08*Q+2.023*T+
      (0.70*Q+0.67*T)*(Q+1.625*T) := by
    unfold phi
    linarith only [mul_le_mul_of_nonneg_right (uw p) (sq_nonneg Q),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) (mul_nonneg n nt),
      mul_nonneg n nt,sq_nonneg T]
  linarith only [b,x,n,nt,mul_le_mul_of_nonneg_left x
    (show 0 ≤ 0.70*Q+0.67*T by positivity)]
lemma negative (p : Span δ) (na : 0 ≤ A) (nt : 0 ≤ T) (s : A+1.625*T ≤ 1)
    (m : M ≤ 0) : Limit δ A T M := by
  have k : δ*(1.08+tilt δ*T) ≤ 1 := by
    have t : tilt δ*T ≤ 1.2 := by
      linarith only [na,s,mul_le_mul_of_nonneg_right (SpanPrice.ut p) nt]
    linarith only [p.top,mul_le_mul_of_nonneg_left t p.pd.le]
  refine ⟨by linarith only [p.pd,m],?_⟩
  have h : M*(1.08+tilt δ*T) ≤ phi δ (A+M) T := by
    unfold phi
    linarith only [na,nt,sq_nonneg T,mul_nonneg (pw p).le (sq_nonneg (A+M)),
      mul_nonneg (pt p).le (mul_nonneg na nt)]
  linarith only [mul_le_mul_of_nonneg_left h p.pd.le,mul_le_mul_of_nonpos_right k m]
lemma rises (p : Span δ) (na : 0 ≤ A') (ua : A' ≤ A)
    (nt : 0 ≤ T') (lt : T' ≤ T) (s : A+1.625*T ≤ 1)
    (nm : 0 ≤ M) (lm : M ≤ M') (b : Limit δ A' T' M') : Limit δ A T M := by
  have n := na.trans ua
  have nn := nt.trans lt
  have ax := phi_rise p (add_nonneg na (nm.trans lm)) (add_le_add_left ua M')
    (by linarith only [nt] : -0.05 ≤ T')
  have ay : phi δ (A+M') T' ≤ phi δ (A+M') T := by
    linarith only [phi_diff δ (A+M') (A+M') T' T,mul_nonneg (sub_nonneg.mpr lt)
      (show 0 ≤ 2.023+tilt δ*(A+M')+T'+T by
        linarith only [nt,nn,mul_nonneg (pt p).le (add_nonneg n (nm.trans lm))])]
  have t : 1.08+quad δ*(A+M+(A+M'))+tilt δ*T ≤ 5 := by
    linarith only [s,n,nn,lm,b.1,p.top,mul_le_mul_of_nonneg_right (uw p)
      (add_nonneg (add_nonneg n nm) (add_nonneg n (nm.trans lm))),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) nn]
  have a : phi δ (A'+M') T' ≤ phi δ (A+M) T+5*(M'-M) := by
    linarith only [ax,ay,phi_diff δ (A+M) (A+M') T T,
      mul_le_mul_of_nonneg_left t (sub_nonneg.mpr lm)]
  refine ⟨lm.trans b.1, ?_⟩
  linarith only [b.2,mul_le_mul_of_nonneg_left a p.pd.le,
    mul_nonneg (sub_nonneg.mpr lm) (show 0 ≤ 1-5*δ by linarith only [p.top])]
end
lemma reduce (h : System G X w l δ a) (pa : 0 < a) (p : Span δ)
    (box : Box G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, System G X v l δ a → Box G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := p.pd
  have ud := p.sd.le
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact negative p (h.energy_nn pa) nn ok (sub_nonpos.mpr sm)
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2*δ) with sm|lg
  · exact bound _ h box ok big sm
  obtain ⟨v,d,b,e,y,t⟩ := Strong.cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    linarith only [ok,y,t]
  have z := bound _ d b s (by rw [e]; linarith) e.le
  have nv := d.energy_nn pa
  have c := cap p (add_nonneg nv (show 0 ≤ (∑ i ∈ X,v i)-(a:ℝ) by linarith only [e,pd]))
    (len_nonneg d.pos.nn d.len) (by unfold Safe at s; linarith only [s,e])
  linarith only [e,z.2,pd,mul_le_mul_of_nonneg_left c pd.le]
lemma first (h : System G X w l δ 1) (gap : Sharp.Gap X l) (p : Span δ)
    (s : Safe G X w l 1) : Target G X w l δ 1 := by
  have pd := p.pd
  have ud := p.top
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  rcases le_total (∑ i ∈ X, w i) ((1:ℕ):ℝ) with c|c
  · exact negative p n nt s (sub_nonpos.mpr c)
  have a := phi_rise p (show (0:ℝ) ≤ 0 from le_rfl) (add_nonneg n (sub_nonneg.mpr c))
    (show -0.05 ≤ lengthCost X w l by linarith only [nt])
  unfold Target Limit
  unfold Safe at s
  simp only [Nat.cast_one,phi,zero_mul,zero_add,mul_zero,add_zero] at a
  have k : (2+1.04*δ+lengthCost X w l)*lengthCost X w l ≤ 2 := by
    have m : lengthCost X w l ≤ 0.62 := by linarith only [n,s]
    linarith only [mul_le_mul_of_nonneg_right ud nt,mul_le_mul_of_nonneg_right m nt,m]
  rw [Nat.cast_one]
  exact ⟨by linarith only [j,mul_le_mul_of_nonneg_left k pd.le],
    by
      apply le_trans (by linarith only [j] :
        _ ≤ δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l))
      apply mul_le_mul_of_nonneg_left _ pd.le
      apply le_trans _ a
      linarith only [nt,mul_le_mul_of_nonneg_right ud nt]⟩
def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    System G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))
lemma band {A H m : ℝ} (p : Span δ) (v : Zone δ A H m T z) : Band δ z T :=
  ⟨p,v.pz,Bay.Reef.range v p.small,v.nt,v.ut,v.room⟩
lemma excess (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) (z : ℝ) :
    (∑ i ∈ X,w i*surplus G X w z i) + (∑ i ∈ X,w i)*z =
      energy G X w a+((∑ i ∈ X,w i)-(a:ℝ)) := by
  have e : (∑ i ∈ X,w i*surplus G X w z i) = sq G X w-(∑ i ∈ X,w i)*(1+z) := by
    unfold sq surplus
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, rect_load]
  unfold energy
  linarith only [e]
lemma bill (v : D.Valid G Y w δ) (sub : Y ⊆ X) (pos : Positive X w) (nf : Nonneg X f) :
    D.margin Y w f ≤ ∑ i ∈ X,w i*f i := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg (pos.nn i hi) (nf _ hi)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (sub_le_self _ (v.pay_nn i)) (nf _ (sub hi))
lemma basin {A H m Q : ℝ} (p : Span δ) (v : Zone δ A H m T z) (g : 3 ≤ m)
    (e : H+m*z=Q) (u : Q ≤ A+2*δ) : Basin δ z T Q := by
  refine ⟨p,v.pz,Bay.Reef.range v p.small,v.nt,v.ut,?_,?_,?_⟩
  · linarith only [v.safe,u]
  · unfold floor
    linarith only [mul_le_mul_of_nonneg_left v.small v.pz.le,
      mul_le_mul_of_nonneg_left (show m*z ≤ Q by linarith only [v.nh,e]) p.pd.le]
  · linarith only [v.nh,e,mul_le_mul_of_nonneg_right g v.pz.le]
lemma two {A H m : ℝ} (p : Span δ) (v : Zone δ A H m T z) (u : m ≤ 2+2*δ) :
    z ≤ 2.48*δ ∧ z ≤ 0.054 := by
  have k : m-1+2.31*T ≤ 2.48 := by linarith only [u,p.top,v.ut]
  constructor <;> linarith only [v.small,mul_le_mul_of_nonneg_left k p.pd.le,p.top]
lemma go [Fintype V] [Fintype W] (hMove : ∀ {z T Q h q E d X : ℝ}, Basin δ z T Q → Band δ z T → 0 ≤ h → h+3*z ≤ Q → 2*h ≤ Q → 0 ≤ q → q ≤ z → 0 ≤ E → E ≤ T → (d=0 ∨ d=1) → -z+q ≤ X → X+speed d z q+2*h ≤ Q+q-z → z ≤ q+Bay.limit δ z T d*E+Bay.Reef.factor δ z*h+d*Fold.loss δ z T (Fold.ask δ z T) → z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E))) (h : System G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (p : Span δ) (u : Zone δ (energy G X w (a+1)) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2*δ)
    (big : 3 ≤ ∑ i ∈ X,w i)
    (v : Bay.Deal D G X (row G X x) w l δ z (lengthCost X w l) d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := Bay.arrange h sub n v
  have t := v.valid.ordered_step h hx er
  have r := March.rate v.kind v.valid.total_nn v.small u.range
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have nf : Nonneg X (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi i hi)
  have nn := v.valid.margin_nn (fun i hi => nf i (sub hi))
  have eu := excess G X w (a+1) z
  have b := basin p u big eu (by linarith only [up])
  have k := bill v.valid sub h.pos nf
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,?_,?_⟩
  · unfold Safe
    linarith only [u.safe,e,nd,s,r.2.2,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn,nn]
  intro tail
  unfold Target Limit at *
  rw [new_total D sub,n,e] at tail
  refine ⟨by linarith only [up],?_⟩
  have m := hMove b (band p u) nn
    (by linarith only [eu,k,mul_le_mul_of_nonneg_right big u.pz.le])
    (by linarith only [s,ge,t.energy_nn pa,r.2.2,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn,
      v.valid.total_nn]) v.valid.total_nn v.small nd (Climb.def_le h sub v.valid) v.kind
    (X:=energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      ((∑ i ∈ X,w i)-(1+z)+D.total-(a:ℝ)))
    (by push_cast at ge; linarith only [ge,t.energy_nn pa])
    (by push_cast; linarith only [s]) v.cost
  push_cast at m ⊢
  linarith only [m,tail.2]
lemma endgame [Fintype V] [Fintype W] (hHalf : ∀ {z T Q q E d : ℝ}, Band δ z T → z ≤ 2.48*δ → 2*z ≤ Q → 0 ≤ E → E ≤ T → q ≤ z → (d=0 ∨ d=1) → z ≤ q+Fold.ask δ z T*E+d*Fold.loss δ z T (Fold.ask δ z T) → z-q ≤ δ*(phi δ Q T-psi (T+q-E))) (h : System G X w l δ (1+1))
    (gap : Sharp.Gap X l) (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (p : Span δ) (u : Zone δ (energy G X w (1+1)) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z)
    (up : (∑ i ∈ X,w i) ≤ ((1+1:ℕ):ℝ)+2*δ)
    (v : Offer D G (row G X x) w l δ z (lengthCost X w l) d) : Target G X w l δ (1+1) := by
  have sub := row_sub G X x
  obtain ⟨R,er,_⟩ := v.valid.save_order
  have t := v.valid.ordered_step h hx er
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have eu := excess G X w (1+1) z
  have l : 2*z ≤ energy G X w (1+1) + ((∑ i ∈ X,w i)-((1+1:ℕ):ℝ)) := by
    linarith only [eu,u.nh,mul_le_mul_of_nonneg_right u.bm u.pz.le]
  have m := hHalf (band p u) (two p u (by push_cast at up; linarith)).1 l nd
    (Climb.def_le h sub v.valid) v.small v.kind v.cost
  have n' := len_nonneg t.pos.nn t.len
  have f := Sharp.last t (gap.update v.valid.toReady sub) p.pd.le
    (by linarith only [p.top] : δ ≤ 0.06) e
  rw [e] at n'
  rw [new_total D sub,n] at f
  refine ⟨by linarith only [up],?_⟩
  unfold psi at m
  have q := mul_le_mul_of_nonneg_right (show 2+1.04*δ ≤ 2.023 by linarith only [p.top]) n'
  push_cast at m ⊢
  linarith only [m,f,mul_le_mul_of_nonneg_left q p.pd.le]
lemma skip [Fintype V] (h : System G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (safe : Safe G X w l (a+1)) (pa : 0 < a) (p : Span δ)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Next G X w l a δ := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))
  refine ⟨_,inferInstance,_,_,_,_,t,v.box box sub R,gap.update v.toReady sub,?_,?_⟩
  · unfold Safe at *
    linarith only [safe,s,sq_nonneg z,e,nd]
  intro tail
  unfold Target at *
  rw [new_total (Arcs.empty V) sub,n,empty_total] at tail
  exact rises p (t.energy_nn pa)
    (by linarith only [s,sq_nonneg z]) (len_nonneg t.pos.nn t.len)
    (by linarith only [e,nd]) safe (sub_nonneg.mpr ge) (by push_cast; linarith only [nz]) tail
def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → 0 < b → Safe N Y v t b → Target N Y v t δ b
lemma solved (j : Holds δ a) (pa : 0 < a) (s : Next G X w l a δ) : Target G X w l δ (a+1) := by
  obtain ⟨_,_,_,_,_,_,t,b,g,u,back⟩ := s
  exact back (j t b g pa u)
lemma wide [Fintype V] (p : Span δ)
    (ih : ∀ b, b < a → Holds δ b)
    (h : System G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l a)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : 0 ≤ z) (uz : z ≤ 1)
    (total : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (bad : ¬ Target G X w l δ a) : Strong.Wide G X w (1+0) := by
  apply Strong.make_wide h box mi nz uz p.pd (p:=0) le_rfl le_rfl (by simp) (by simpa)
  intro b pb ba U sub t d e
  have len := len_mono h.pos.nn h.len sub
  have s : Safe G U w l b := by
    unfold Safe at *
    linarith only [safe,e,len]
  have v := ih b ba t d (gap.mono sub) pb s
  by_contra! g
  apply bad
  apply rises p (t.energy_nn pb) e (len_nonneg t.pos.nn t.len) len safe
    (sub_nonneg.mpr total) _ v
  linarith only [g]
open Multiply
lemma positive [Fintype V] (hReef : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 → Bay.Reef.Ready δ a z T) (hLagoon : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 → (a ≤ 1.5 ∨ z ≤ 0.0805) → Bay.Lagoon.Ready δ a z T) (hMove : ∀ {z T Q h q E d X : ℝ}, Basin δ z T Q → Band δ z T → 0 ≤ h → h+3*z ≤ Q → 2*h ≤ Q → 0 ≤ q → q ≤ z → 0 ≤ E → E ≤ T → (d=0 ∨ d=1) → -z+q ≤ X → X+speed d z q+2*h ≤ Q+q-z → z ≤ q+Bay.limit δ z T d*E+Bay.Reef.factor δ z*h+d*Fold.loss δ z T (Fold.ask δ z T) → z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E))) (hHalf : ∀ {z T Q q E d : ℝ}, Band δ z T → z ≤ 2.48*δ → 2*z ≤ Q → 0 ≤ E → E ≤ T → q ≤ z → (d=0 ∨ d=1) → z ≤ q+Fold.ask δ z T*E+d*Fold.loss δ z T (Fold.ask δ z T) → z-q ≤ δ*(phi δ Q T-psi (T+q-E))) (p : Span δ)
    (ih : ∀ b, b < a+1 → Holds δ b) (pa : 0 < a)
    (h : System G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l (a+1))
    (gt : ((a+1:ℕ):ℝ) < ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2*δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (pz : 0 < z) :
    Target G X w l δ (a+1) := by
  let N := 200
  have : NeZero N := ⟨by decide⟩
  suffices Target (extend G N) (copies X N) (divide w N) (same l N) δ (a+1) by
    simpa only [Target,Multiply.total,energy_eq,length_eq] using this
  have g := system h p.sd.le N
  have b := Multiply.box box N
  have t := Multiply.gap gap N
  have s : Safe (extend G N) (copies X N) (divide w N) (same l N) (a+1) := by
    simpa only [Safe,energy_eq,length_eq] using safe
  have l₁ : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ copies X N,divide w N i := by
    simpa only [Multiply.total] using gt.le
  have l₂ : (∑ i ∈ copies X N,divide w N i) ≤ ((a+1:ℕ):ℝ)+2*δ := by
    simpa only [Multiply.total] using up
  have mi' : ∀ i ∈ copies X N, 1+z ≤ load (extend G N) (copies X N) (divide w N) i := by
    intro i hi
    rw [fold_load, fold_divide]
    exact mi _ (member.mp hi)
  have v := from_system g mi' (by linarith only [p.large]) (by linarith only [p.top]) (by omega) l₁ l₂ s pz
  by_contra bad
  have full := wide p ih g b t s mi' pz.le (by linarith only [v.range]) l₁ bad
  let y : Copies V N := (x,0)
  have sub : y ∈ copies X N := member.mpr hx
  have mass : (∑ i ∈ row (extend G N) (copies X N) y,divide w N i)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  have key : copies (row G X x) N = row (extend G N) (copies X N) y := (row_eq G X y).symm
  by_cases ea : a = 1
  · subst a
    have sz := (two p v (by push_cast at l₂; linarith only [l₂])).2
    obtain ⟨D,d,r⟩ := Tide.obtain_offer g b (h.pos.mono (row_sub G X x))
      (row_sub G X x) n mi' rfl full v p sz le_rfl
    rw [key] at r
    exact bad (endgame hHalf g t sub mass p v l₂ r)
  have big : 3 ≤ ∑ i ∈ copies X N,divide w N i :=
    le_trans (by exact_mod_cast (show 3 ≤ a+1 by omega)) l₁
  obtain ⟨D,d,r⟩ := Bay.obtain_offer hLagoon g b (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' rfl full v p (Bay.route_of hReef v p) l₁ le_rfl
  rw [key] at r
  exact bad (solved (ih a (by omega)) pa (go hMove g b t pa sub mass mi' p v l₁ l₂ big r))
theorem holds (hReef : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 → Bay.Reef.Ready δ a z T) (hLagoon : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 → (a ≤ 1.5 ∨ z ≤ 0.0805) → Bay.Lagoon.Ready δ a z T) (hMove : ∀ {z T Q h q E d X : ℝ}, Basin δ z T Q → Band δ z T → 0 ≤ h → h+3*z ≤ Q → 2*h ≤ Q → 0 ≤ q → q ≤ z → 0 ≤ E → E ≤ T → (d=0 ∨ d=1) → -z+q ≤ X → X+speed d z q+2*h ≤ Q+q-z → z ≤ q+Bay.limit δ z T d*E+Bay.Reef.factor δ z*h+d*Fold.loss δ z T (Fold.ask δ z T) → z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E))) (hHalf : ∀ {z T Q q E d : ℝ}, Band δ z T → z ≤ 2.48*δ → 2*z ≤ Q → 0 ≤ E → E ≤ T → q ≤ z → (d=0 ∨ d=1) → z ≤ q+Fold.ask δ z T*E+d*Fold.loss δ z T (Fold.ask δ z T) → z-q ≤ δ*(phi δ Q T-psi (T+q-E))) (p : Span δ) (a : ℕ) : Holds δ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro V _ G X w l h box gap pa ok
    cases a with
    | zero => omega
    | succ a =>
      by_cases e : a = 0
      · subst a
        exact first h gap p ok
      have u : 0 < a := by omega
      apply reduce h pa p box ok
      intro v t b safe gt up
      have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
      obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
      rcases le_or_gt z 0 with small|pz
      · exact solved (ih a (by omega)) u (skip t b gap safe u p gt.le hx n mi small)
      exact positive hReef hLagoon hMove hHalf p ih u t b gap safe gt up hx n mi pz
end Mast
end
end Packet617

end Bounty

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H3_R1_H3_R1.H3 := by
  classical
  intro δ ld ud
  dsimp only
  intro hTab hMv b pb U _ adj _ Y v t hdiag hsym hpos hlen hcap hpal hbox hgap hsf
  have hReef : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 →
      Bounty.Packet617.Bay.Reef.Ready δ a z T := by
    intro a z T la ua lz uz nt ut
    have h0 := hTab false a z T la ua lz uz nt ut (fun h => by cases h)
    obtain ⟨s, b', m, M, Y', w, q, ns, nb, nm, nM, nY, nw, nq, hget⟩ := h0
    refine ⟨s, b', m, M, Y', w, q, ns, nb, nm, nM, nY, nw, nq, fun f nf uf => ?_⟩
    obtain ⟨j, p, o, t', x, y, i, nj, np, pt, nt', ut', no, uo, nx, ux, ny, uy, ni, c1, c2, c3, c4, c5⟩ :=
      hget f nf uf
    simp only [Bool.false_eq_true, ite_false] at c1 c2 c3 c4 c5
    refine ⟨j, p, o, t', x, y, i, nj, np, pt, nt', ut', no, uo, nx, ux, ny, uy, ni, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [Bounty.Packet617.Bay.primary, Bounty.Packet617.Bay.secondary,
      Bounty.Packet617.Bay.third, Bounty.Packet617.Bay.fourth, Bounty.Packet617.Bay.quote,
      Bounty.Packet617.Bay.test, Bounty.Packet617.Bay.mark, Bounty.Packet617.Bay.slope,
      Bounty.Packet617.Bay.total, Bounty.Packet617.Bay.share, Bounty.Packet617.Bay.den,
      Bounty.Packet617.Bay.hit, Bounty.Packet617.Bay.base, Bounty.Packet617.Bay.off,
      Bounty.Packet617.Bay.al, Bounty.Packet617.Bay.extraPay, Bounty.Packet617.Bay.overall,
      Bounty.Packet617.Bay.charge, Bounty.Packet617.Bay.amount, Bounty.Packet617.Bay.Reef.fee,
      Bounty.Packet617.Bay.Reef.factor, Bounty.Packet617.Bay.Reef.height,
      Bounty.Packet617.Bay.Reef.short, Bounty.Packet617.Bay.Reef.lever]
    · exact c1.trans_eq (by ring)
    · exact c2.trans_eq (by ring)
    · exact c3.trans_eq (by ring)
    · exact c4.trans_eq (by ring)
    · exact c5.trans_eq (by ring)
  have hLagoon : ∀ {a z T : ℝ}, 1.35 ≤ a → a ≤ 4.001 → 0.05 ≤ z → z ≤ 0.144 → 0 ≤ T → T ≤ 0.62 →
      (a ≤ 1.5 ∨ z ≤ 0.0805) → Bounty.Packet617.Bay.Lagoon.Ready δ a z T := by
    intro a z T la ua lz uz nt ut hcl
    have h0 := hTab true a z T la ua lz uz nt ut (fun _ => hcl)
    obtain ⟨s, b', m, M, Y', w, q, ns, nb, nm, nM, nY, nw, nq, hget⟩ := h0
    refine ⟨s, b', m, M, Y', w, q, ns, nb, nm, nM, nY, nw, nq, fun f nf uf => ?_⟩
    obtain ⟨j, p, o, t', x, y, i, nj, np, pt, nt', ut', no, uo, nx, ux, ny, uy, ni, c1, c2, c3, c4, c5⟩ :=
      hget f nf uf
    simp only [ite_true] at c1 c2 c3 c4 c5
    refine ⟨j, p, o, t', x, y, i, nj, np, pt, nt', ut', no, uo, nx, ux, ny, uy, ni, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [Bounty.Packet617.Bay.primary, Bounty.Packet617.Bay.secondary,
      Bounty.Packet617.Bay.third, Bounty.Packet617.Bay.fourth, Bounty.Packet617.Bay.quote,
      Bounty.Packet617.Bay.test, Bounty.Packet617.Bay.mark, Bounty.Packet617.Bay.slope,
      Bounty.Packet617.Bay.total, Bounty.Packet617.Bay.share, Bounty.Packet617.Bay.den,
      Bounty.Packet617.Bay.hit, Bounty.Packet617.Bay.base, Bounty.Packet617.Bay.off,
      Bounty.Packet617.Bay.al, Bounty.Packet617.Bay.extraPay, Bounty.Packet617.Bay.overall,
      Bounty.Packet617.Bay.charge, Bounty.Packet617.Bay.amount, Bounty.Packet617.Bay.Lagoon.fee,
      Bounty.Packet617.Bay.Lagoon.factor, Bounty.Packet617.Bay.Lagoon.height,
      Bounty.Packet617.Bay.Lagoon.short, Bounty.Packet617.Bay.Lagoon.lever]
    · exact c1.trans_eq (by ring)
    · exact c2.trans_eq (by ring)
    · exact c3.trans_eq (by ring)
    · exact c4.trans_eq (by ring)
    · exact c5.trans_eq (by ring)
  have hMove : ∀ {z T Q h q E d X : ℝ}, Bounty.Packet617.Mast.Basin δ z T Q → Bounty.Packet617.Mast.Band δ z T → 0 ≤ h → h+3*z ≤ Q → 2*h ≤ Q → 0 ≤ q → q ≤ z → 0 ≤ E → E ≤ T → (d=0 ∨ d=1) → -z+q ≤ X → X+Bounty.Packet617.Coast.speed d z q+2*h ≤ Q+q-z → z ≤ q+Bounty.Packet617.Bay.limit δ z T d*E+Bounty.Packet617.Bay.Reef.factor δ z*h+d*Bounty.Packet617.Fold.loss δ z T (Bounty.Packet617.Fold.ask δ z T) → z-q ≤ δ*(Bounty.Packet617.Mast.phi δ Q T-Bounty.Packet617.Mast.phi δ X (T+q-E)) := by
    intro z T Q h q E d X bs bd nh ph sh nq uq ne et hd lx ux hprice
    have hprice' : z ≤ q + (if d = 1 ∨ z ≤ 0.0805 then Bounty.Packet617.Fold.ask δ z T else δ * (1.78 + 12 * z + 0.81 * T)) * E +
        (2.12 * δ + 1.18 * z * z) * h + d * z * ((0.32 * z + 1.16 * δ) * z + 0.017 * δ + 0.429 * Bounty.Packet617.Fold.ask δ z T * T) := by
      by_cases h1 : d = 1 <;> by_cases h2 : z ≤ 0.0805 <;>
        simp only [Bounty.Packet617.Bay.limit, Bounty.Packet617.Bay.upper, Bounty.Packet617.Bay.Reef.fee,
          Bounty.Packet617.Bay.Reef.factor, Bounty.Packet617.Fold.loss, Bounty.Packet617.Fold.ask,
          h1, h2, or_true, or_false, ite_true, ite_false, mul_assoc] at hprice ⊢ <;>
        exact hprice
    exact (hMv z T Q q E d bd.pz bd.uz bd.nt bd.ut bd.room ne et uq hd).2 h X
      bs.small bs.big bs.mass nh ph sh nq lx (by simpa only [Bounty.Packet617.Coast.speed, add_assoc] using ux) hprice'
  have hHalf : ∀ {z T Q q E d : ℝ}, Bounty.Packet617.Mast.Band δ z T → z ≤ 2.48*δ → 2*z ≤ Q → 0 ≤ E → E ≤ T → q ≤ z → (d=0 ∨ d=1) → z ≤ q+Bounty.Packet617.Fold.ask δ z T*E+d*Bounty.Packet617.Fold.loss δ z T (Bounty.Packet617.Fold.ask δ z T) → z-q ≤ δ*(Bounty.Packet617.Mast.phi δ Q T-Bounty.Packet617.Mast.psi (T+q-E)) := by
    intro z T Q q E d bd hz hq ne et uq hd hcash
    exact (hMv z T Q q E d bd.pz bd.uz bd.nt bd.ut bd.room ne et uq hd).1 hz hq
      (by simpa only [Bounty.Packet617.Fold.loss, Bounty.Packet617.Fold.ask, mul_assoc] using hcash)
  let G : Bounty.Packet617.Web U := ⟨adj, hdiag, fun h => hsym _ _ h⟩
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if adj i j then 1 else 0 := by
    intro f
    simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit, G]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have hsys : Bounty.Packet617.System G Y v t δ b :=
    ⟨hpos, hlen, hcap, fun f hf => by simpa only [hsq, Bounty.Packet617.normCost] using hpal f hf⟩
  have hbx : Bounty.Packet617.Box G Y v t δ :=
    fun f hf hle => by simpa only [hsq] using hbox f hf hle
  have hsafe : Bounty.Packet617.Coast.Safe G Y v t b := by
    simpa only [Bounty.Packet617.Coast.Safe, Bounty.Packet617.energy, Bounty.Packet617.lengthCost, hsq] using hsf
  have res := Bounty.Packet617.Mast.holds hReef hLagoon hMove hHalf ⟨ld, ud⟩ b hsys hbx hgap pb hsafe
  have hEq : Bounty.Packet617.energy G Y v b + ((∑ i ∈ Y, v i) - (b : ℝ)) =
      (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if adj i j then 1 else 0) - (∑ i ∈ Y, v i) := by
    simp only [Bounty.Packet617.energy, hsq]; ring
  refine ⟨res.1, ?_⟩
  simpa only [Bounty.Packet617.Mast.Target, Bounty.Packet617.Mast.Limit, Bounty.Packet617.Mast.phi,
    Bounty.Packet617.Mast.quad, Bounty.Packet617.Mast.tilt, Bounty.Packet617.lengthCost, hEq] using res.2
