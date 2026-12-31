import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

section Mod_PTShim


section
class CohenPTToolkit : Prop where
  tk : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
namespace PT
open ComplexityTheory BitstringEncoding
variable [CohenPTToolkit] {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
theorem id' : IsPolyTime (fun a : α => a) := (CohenPTToolkit.tk.1 (A := α) (B := α) (C := α)).1
theorem const (c : β) : IsPolyTime (fun _ : α => c) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := β)).2.1 c
theorem fst : IsPolyTime (Prod.fst : α × β → α) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := β)).2.2.1
theorem snd : IsPolyTime (Prod.snd : α × β → β) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := β)).2.2.2.1
theorem comp {g : β → γ} {f : α → β} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun a => g (f a)) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := γ)).2.2.2.2.1 hg hf
theorem pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => (f a, g a)) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := γ)).2.2.2.2.2.1 hf hg
theorem ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => if c a then f a else g a) := (CohenPTToolkit.tk.1 (A := α) (B := β) (C := β)).2.2.2.2.2.2.1 hc hf hg
end PT
namespace Erdos78Arith1
open ComplexityTheory BitstringEncoding
theorem size_pt [CohenPTToolkit] : IsPolyTime (fun n : ℕ => Nat.size n) := by
  have h0 : IsPolyTime (fun p : ℕ × ℕ => (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)) := CohenPTToolkit.tk.2
  have h1 := PT.comp PT.snd h0
  have h2 := PT.comp PT.snd h1
  have h3 := PT.comp PT.snd h2
  have h4 := PT.comp PT.snd h3
  have h5 := PT.comp PT.snd h4
  have hs := PT.comp PT.fst h5
  have hfin := PT.comp hs (PT.pair (PT.id' (α := ℕ)) (PT.const (α := ℕ) (0 : ℕ)))
  exact hfin
end Erdos78Arith1
namespace Erdos78Arith
open ComplexityTheory BitstringEncoding
structure ArithFacts where
  add : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
  sub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
  mul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
  div : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
  mod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
  lt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
  eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
  testBit : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
theorem arithFacts [CohenPTToolkit] : ArithFacts := by
  have h0 : IsPolyTime (fun p : ℕ × ℕ => (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)) := CohenPTToolkit.tk.2
  have h1 := PT.comp PT.snd h0
  have h2 := PT.comp PT.snd h1
  have h3 := PT.comp PT.snd h2
  have h4 := PT.comp PT.snd h3
  have h5 := PT.comp PT.snd h4
  have h6 := PT.comp PT.snd h5
  have h7 := PT.comp PT.snd h6
  have ha := PT.comp PT.fst h0
  have hb := PT.comp PT.fst h1
  have hc := PT.comp PT.fst h2
  have hd := PT.comp PT.fst h3
  have he := PT.comp PT.fst h4
  have hf := PT.comp PT.fst h6
  have hg := PT.comp PT.fst h7
  have hh := PT.comp PT.snd h7
  exact ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
end Erdos78Arith
namespace CohenPT
open Finset ComplexityTheory BitstringEncoding Computability Erdos78Arith1 Erdos78Arith
private lemma encodePosNum_eq_bits (p : PosNum) : encodePosNum p = Nat.bits (p : ℕ) := by
  induction p with
  | one => simp [encodePosNum]
  | bit1 p ih => rw [encodePosNum, ih, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
  | bit0 p ih => rw [encodePosNum, ih, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ (PosNum.to_nat_pos p).ne']
private lemma encodeNat_eq_bits (n : ℕ) : encodeNat n = Nat.bits n := by
  rw [encodeNat, ← Num.to_of_nat n]
  cases h : (n : Num) with
  | zero => simp [encodeNum]
  | pos p => simpa [encodeNum] using encodePosNum_eq_bits p
def len {α : Type} [BitstringEncoding α] (a : α) : ℕ := (bitEncode a).length
theorem len_nat (n : ℕ) : len n = Nat.size n := by
  show (Computability.encodeNat n).length = _
  rw [encodeNat_eq_bits, Nat.size_eq_bits_len]
theorem len_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    len (a, b) = 2 * len a + 1 + len b := by
  show (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [len, length_delimit]
variable {X A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
def Runs (e : X → A) (f : X → B) : Prop := ∃ g : A → B, IsPolyTime g ∧ ∀ x, g (e x) = f x
abbrev State (A : Type) := A × ℕ × ℕ
def bound (l : ℕ) := (l + 1) ^ 2 + 2
def step (F : State A → ℕ) (s : State A) : State A := (s.1, s.2.1 + 1, F s % 2 ^ bound (len s.1))
abbrev Domain (N : X → ℕ) := Σ x, Fin (N x)
def extend (e : X → A) (N : X → ℕ) (f : X → ℕ → ℕ) (t : Domain N) : State A := (e t.1, t.2.val, f t.1 t.2.val)
def index (e : X → A) (N : X → ℕ) (t : Domain N) := (e t.1, t.2.val)
lemma extlen (e : X → A) (N : X → ℕ) (F : X → ℕ → ℕ) (t : Domain N) : len (e t.1) ≤ len (extend e N F t) := by
  simp only [extend, len_pair]; omega
lemma indlen (e : X → A) (N : X → ℕ) (t : Domain N) : len (e t.1) ≤ len (index e N t) := by
  simp only [index, len_pair]; omega
lemma bound_large (n : ℕ) : n ^ 2 + 2 * n + 2 ≤ bound n := by unfold bound; nlinarith
lemma bound_two (n : ℕ) : 2 ^ (2 * n) < 2 ^ bound n :=
  Nat.pow_lt_pow_right (by decide) (by have := bound_large n; omega)
lemma bound_self (n : ℕ) : n < 2 ^ bound n :=
  (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by decide) (by have := bound_large n; omega))
section RunsTK
variable [CohenPTToolkit] {e : X → A}
theorem bool2 {α : Type} [BitstringEncoding α] (g : Bool → Bool → Bool) {x y : α → Bool} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun a => g (x a) (y a)) := by
  have h := PT.ite hx (PT.ite hy (PT.const (g true true)) (PT.const (g true false))) (PT.ite hy (PT.const (g false true)) (PT.const (g false false)))
  convert h using 1; funext a; cases x a <;> cases y a <;> rfl
namespace Runs
theorem self (e : X → A) : Runs e e := ⟨_, PT.id', fun _ => rfl⟩
theorem const (c : B) : Runs e (fun _ => c) := ⟨_, PT.const c, fun _ => rfl⟩
theorem comp {f : X → B} (h : Runs e f) {g : B → C} (hg : IsPolyTime g) : Runs e (fun x => g (f x)) := by
  obtain ⟨p, hp, he⟩ := h; exact ⟨_, PT.comp hg hp, fun x => congrArg g (he x)⟩
theorem pair {f : X → B} {g : X → C} (h : Runs e f) (k : Runs e g) : Runs e (fun x => (f x, g x)) := by
  obtain ⟨p, hp, he⟩ := h; obtain ⟨q, hq, hf⟩ := k; exact ⟨_, PT.pair hp hq, fun x => Prod.ext (he x) (hf x)⟩
theorem eqv {f g : X → B} (h : Runs e f) (hg : ∀ x, f x = g x) : Runs e g := by rw [← funext hg]; exact h
theorem branch {b : X → Bool} {f g : X → B} (hb : Runs e b) (hf : Runs e f) (hg : Runs e g) :
    Runs e (fun x => if b x then f x else g x) := by
  obtain ⟨p, hp, h₁⟩ := hb; obtain ⟨q, hq, h₂⟩ := hf; obtain ⟨r, hr, h₃⟩ := hg
  exact ⟨_, PT.ite hp hq hr, fun x => by simp only [h₁, h₂, h₃]⟩
variable {f g : X → ℕ}
theorem add (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x + g x) := (hf.pair hg).comp arithFacts.add
theorem sub (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x - g x) := (hf.pair hg).comp arithFacts.sub
theorem mul (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x * g x) := (hf.pair hg).comp arithFacts.mul
theorem div (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x / g x) := (hf.pair hg).comp arithFacts.div
theorem mod (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x % g x) := (hf.pair hg).comp arithFacts.mod
theorem lt (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x < g x)) := (hf.pair hg).comp arithFacts.lt
theorem eq (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x = g x)) := (hf.pair hg).comp arithFacts.eq
theorem bit (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => (f x).testBit (g x)) := (hf.pair hg).comp arithFacts.testBit
theorem size (hf : Runs e f) : Runs e (fun x => (f x).size) := hf.comp size_pt
theorem bin (g : Bool → Bool → Bool) {u v : X → Bool} (h : Runs e u) (k : Runs e v) : Runs e (fun x => g (u x) (v x)) :=
  (h.pair k).comp (bool2 g PT.fst PT.snd)
theorem num {b : X → Bool} (h : Runs e b) : Runs e (fun x => (b x).toNat) :=
  (h.branch (const 1) (const 0)).eqv (fun x => by cases b x <;> rfl)
end Runs
lemma iter_pt (L : A → ℕ) (hL : IsPolyTime L) (F : State A → ℕ) (hf : IsPolyTime F) :
    IsPolyTime (fun s : State A => (step F)^[min (L s.1) (len s.1) - s.2.1] s) :=
  (CohenPTToolkit.tk.1 (A := A) (B := A) (C := A)).2.2.2.2.2.2.2 L F hL hf
variable {N : X → ℕ} {F : X → ℕ → ℕ}
lemma Runs.up {f : X → B} (h : Runs e f) (N : X → ℕ) (F : X → ℕ → ℕ) : Runs (extend e N F) (fun t => f t.1) := by
  obtain ⟨p, hp, he⟩ := h; exact ⟨_, PT.comp hp PT.fst, fun t => he _⟩
lemma axis : Runs (extend e N F) (fun t => t.2.val) := ⟨_, PT.comp PT.fst PT.snd, fun _ => rfl⟩
lemma acc : Runs (extend e N F) (fun t => F t.1 t.2.val) := ⟨_, PT.comp PT.snd PT.snd, fun _ => rfl⟩
lemma Runs.loop {f : X → ℕ → ℕ} (hN : Runs e N) (h : ∀ x, N x ≤ len (e x))
    (h0 : Runs e (fun x => f x 0)) (hs : Runs (extend e N f) (fun t => f t.1 (t.2.val + 1)))
    (hb : ∀ x i, i < N x → f x (i + 1) < 2 ^ bound (len (e x))) : Runs e (fun x => f x (N x)) := by
  obtain ⟨l, hl, hL⟩ := hN; obtain ⟨a, ha, hh⟩ := h0; obtain ⟨p, hp, he⟩ := hs
  refine ⟨_, PT.comp PT.snd (PT.comp PT.snd (PT.comp (iter_pt l hl p hp) (PT.pair PT.id' (PT.pair (PT.const 0) ha)))), ?_⟩
  intro x
  have key (i : ℕ) (hi : i ≤ N x) : (step p)^[i] (e x, 0, a (e x)) = (e x, i, f x i) := by
    induction i with
    | zero => simp [hh]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have eq : p (e x, i, f x i) = f x (i + 1) := he ⟨x, i, hi⟩
      simp only [step, eq, Nat.mod_eq_of_lt (hb x i hi)]
  change ((step p)^[min (l (e x)) (len (e x)) - 0] (e x, 0, a (e x))).2.2 = f x (N x)
  rw [hL, min_eq_left (h x), Nat.sub_zero, key _ le_rfl]
lemma Runs.weaken {f : X → B} (h : Runs e f) (N : X → ℕ) : Runs (index e N) (fun t => f t.1) := by
  obtain ⟨p, hp, he⟩ := h; exact ⟨_, PT.comp hp PT.fst, fun t => he _⟩
lemma ix : Runs (index e N) (fun t => t.2.val) := ⟨_, PT.snd, fun _ => rfl⟩
lemma Runs.extendIndex {f : Domain N → B} (h : Runs (index e N) f) (F : X → ℕ → ℕ) : Runs (extend e N F) f := by
  obtain ⟨p, hp, he⟩ := h; exact ⟨_, PT.comp hp (PT.pair PT.fst (PT.comp PT.fst PT.snd)), fun t => he _⟩
lemma Runs.pow {a : X → ℕ} (ha : Runs e a) (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) (h' : ∀ x, a x ≤ 2 ^ len (e x)) :
    Runs e (fun x => a x ^ N x) := by
  apply Runs.loop (f := fun x i => a x ^ i) hn h
  · simp only [pow_zero]; exact const _
  · simp only [pow_succ]; exact (acc (F := fun x i => a x ^ i)).mul (ha.up _ _)
  · intro x i hi
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (h' x) (i + 1))
    rw [← pow_mul]; apply Nat.pow_lt_pow_right (by decide)
    have he := Nat.mul_le_mul_left (len (e x)) (show i + 1 ≤ len (e x) by have := h x; omega)
    have := bound_large (len (e x)); rw [sq] at this; omega
lemma Runs.two (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) (hp : ∀ x, 0 < len (e x)) : Runs e (fun x => 2 ^ N x) :=
  (Runs.const 2).pow hn h (fun x => Nat.pow_le_pow_right (by decide : 0 < 2) (hp x))
lemma Runs.sum (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) {g : X → ℕ → ℕ} (hg : Runs (index e N) (fun t => g t.1 t.2.val))
    (hb : ∀ x i, i < N x → g x i ≤ 2 ^ len (e x)) : Runs e (fun x => ∑ i ∈ range (N x), g x i) := by
  let f (x : X) (j : ℕ) := ∑ i ∈ range j, g x i
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0 : ℕ)
  · exact ((acc (F := f)).add (hg.extendIndex f)).eqv (fun t => (sum_range_succ _ _).symm)
  · intro x i hi
    have h' := h x
    calc _ ≤ ∑ _j ∈ range (i + 1), 2 ^ len (e x) := sum_le_sum (fun j hj => hb x j (by have := mem_range.mp hj; omega))
      _ = (i + 1) * 2 ^ len (e x) := by simp
      _ ≤ 2 ^ len (e x) * 2 ^ len (e x) := Nat.mul_le_mul_right _ (by have := Nat.lt_two_pow_self (n := len (e x)); omega)
      _ < _ := by rw [← pow_add, ← two_mul]; exact bound_two _
lemma Runs.find (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) {v : X → ℕ} (hv : ∀ x, v x ≤ N x) {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val))) (hmin : ∀ x i, i < N x → i ≤ v x → (g x i ↔ v x = i)) : Runs e v := by
  let f (x : X) (j : ℕ) := min (v x) j
  suffices Runs e (fun x => f x (N x)) from this.eqv (fun x => min_eq_left (hv x))
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0 : ℕ)
  · have a := acc (e := e) (N := N) (F := f); have b := axis (e := e) (N := N) (F := f)
    refine ((a.lt b).branch a ((hg.extendIndex f).branch a (b.add (const 1)))).eqv ?_
    rintro ⟨x, i⟩; simp only [f, decide_eq_true_eq]
    by_cases hi : i.val ≤ v x
    · simp only [hmin _ _ i.isLt hi]; split_ifs <;> omega
    · split_ifs <;> omega
  · intro x i hi; exact lt_of_le_of_lt ((min_le_left _ _).trans ((hv x).trans (h x))) (bound_self _)
end RunsTK
end CohenPT

end

end Mod_PTShim

section Mod_BinField

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x : α, prob x = 1

namespace FinDist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma prob_le_one (μ : FinDist α) (x : α) : μ.prob x ≤ 1 := by
  have h1 : μ.prob x ≤ ∑ y : α, μ.prob y :=
    Finset.single_le_sum (fun y _ => μ.nonneg y) (Finset.mem_univ x)
  linarith [μ.sum_eq_one]

noncomputable def uniform [DecidableEq α] (S : Finset α) (hS : S.Nonempty) : FinDist α where
  prob x := if x ∈ S then (1 : ℝ) / S.card else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    field_simp [hpos]

noncomputable def univUniform [Nonempty α] : FinDist α where
  prob _ := (1 : ℝ) / Fintype.card α
  nonneg _ := by positivity
  sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]

noncomputable def map [DecidableEq β] (μ : FinDist α) (f : α → β) : FinDist β where
  prob y := ∑ x : α with f x = y, μ.prob x
  nonneg y := Finset.sum_nonneg (fun x _ => μ.nonneg x)
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (f := μ.prob)
    rw [h, μ.sum_eq_one]

noncomputable def prod (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * ν.prob p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

noncomputable def expect (μ : FinDist α) (g : α → ℝ) : ℝ :=
  ∑ x : α, μ.prob x * g x

noncomputable def event (μ : FinDist α) (E : α → Prop) [DecidablePred E] : ℝ :=
  ∑ x : α with E x, μ.prob x

lemma event_eq_expect (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    μ.event E = μ.expect (fun x => if E x then (1 : ℝ) else 0) := by
  unfold event expect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : E x <;> simp [h]

lemma event_nonneg (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    0 ≤ μ.event E :=
  Finset.sum_nonneg (fun x _ => μ.nonneg x)

lemma event_le_one (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    μ.event E ≤ 1 := by
  calc
    μ.event E ≤ ∑ x : α, μ.prob x :=
      Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.sum_eq_one

lemma event_mono (μ : FinDist α) {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ x, E x → F x) : μ.event E ≤ μ.event F := by
  unfold event
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  · intro x _ _; exact μ.nonneg x

lemma event_map [DecidableEq β] (μ : FinDist α) (f : α → β)
    (E : β → Prop) [DecidablePred E] :
    (μ.map f).event E = μ.event (fun x => E (f x)) := by
  unfold event map
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  have h1 : ∑ y : β, (if E y then ∑ x : α, if f x = y then μ.prob x else 0 else 0) =
      ∑ y : β, ∑ x : α, if E y ∧ f x = y then μ.prob x else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with hEy
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [hEy]
    · simp [hEy]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hEx : E (f x)
  · rw [Finset.sum_eq_single (f x)]
    · simp [hEx]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hEx, ↓reduceIte]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    split_ifs with h
    · exact absurd (h.2 ▸ h.1) hEx
    · rfl

lemma expect_mono (μ : FinDist α) {g h : α → ℝ} (hle : ∀ x, g x ≤ h x) :
    μ.expect g ≤ μ.expect h := by
  unfold expect
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hle x) (μ.nonneg x))

lemma expect_add (μ : FinDist α) (g h : α → ℝ) :
    μ.expect (fun x => g x + h x) = μ.expect g + μ.expect h := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sum {ι : Type*} (μ : FinDist α) (s : Finset ι) (g : ι → α → ℝ) :
    μ.expect (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, μ.expect (g i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma event_exists_le {ι : Type*} (μ : FinDist α) (s : Finset ι)
    (E : ι → α → Prop) [∀ i, DecidablePred (E i)] :
    μ.event (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, μ.event (E i) := by
  rw [event_eq_expect]
  have hpt : ∀ x, (if ∃ i ∈ s, E i x then (1 : ℝ) else 0) ≤
      ∑ i ∈ s, if E i x then (1 : ℝ) else 0 := by
    intro x
    split_ifs with h
    · obtain ⟨i, his, hi⟩ := h
      calc
        (1 : ℝ) = (if E i x then (1 : ℝ) else 0) := by simp [hi]
        _ ≤ ∑ j ∈ s, if E j x then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun j => if E j x then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) his
    · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  calc
    μ.expect (fun x => if ∃ i ∈ s, E i x then (1 : ℝ) else 0)
      ≤ μ.expect (fun x => ∑ i ∈ s, if E i x then (1 : ℝ) else 0) := μ.expect_mono hpt
    _ = ∑ i ∈ s, μ.expect (fun x => if E i x then (1 : ℝ) else 0) := μ.expect_sum s _
    _ = ∑ i ∈ s, μ.event (E i) := Finset.sum_congr rfl (fun i _ => (μ.event_eq_expect (E i)).symm)

noncomputable def tvd (μ ν : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |μ.prob x - ν.prob x|

lemma tvd_nonneg (μ ν : FinDist α) : 0 ≤ tvd μ ν := by
  unfold tvd
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => abs_nonneg _))

lemma tvd_symm (μ ν : FinDist α) : tvd μ ν = tvd ν μ := by
  unfold tvd
  congr 1
  exact Finset.sum_congr rfl (fun x _ => abs_sub_comm _ _)

lemma tvd_triangle (μ ν ρ : FinDist α) : tvd μ ρ ≤ tvd μ ν + tvd ν ρ := by
  unfold tvd
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun x _ => abs_sub_le (μ.prob x) (ν.prob x) (ρ.prob x))

lemma abs_event_sub_le_tvd (μ ν : FinDist α) (E : α → Prop) [DecidablePred E] :
    |μ.event E - ν.event E| ≤ tvd μ ν := by
  classical
  unfold event tvd
  have hsum0 : ∑ x : α, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  set S : Finset α := Finset.univ.filter E
  have hsplit : ∑ x ∈ S, (μ.prob x - ν.prob x) + ∑ x ∈ Sᶜ, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_add_sum_compl, hsum0]
  have h1 : |∑ x ∈ S, (μ.prob x - ν.prob x)| ≤ ∑ x ∈ S, |μ.prob x - ν.prob x| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ S, (μ.prob x - ν.prob x)| ≤ ∑ x ∈ Sᶜ, |μ.prob x - ν.prob x| := by
    have heq : ∑ x ∈ S, (μ.prob x - ν.prob x) = -(∑ x ∈ Sᶜ, (μ.prob x - ν.prob x)) := by
      linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ x ∈ S, |μ.prob x - ν.prob x| + ∑ x ∈ Sᶜ, |μ.prob x - ν.prob x| =
      ∑ x : α, |μ.prob x - ν.prob x| := Finset.sum_add_sum_compl S _
  rw [← Finset.sum_sub_distrib]
  linarith

lemma tvd_map_le [DecidableEq β] (μ ν : FinDist α) (f : α → β) :
    tvd (μ.map f) (ν.map f) ≤ tvd μ ν := by
  unfold tvd map
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : β, |(∑ x : α with f x = y, μ.prob x) - (∑ x : α with f x = y, ν.prob x)|
      = ∑ y : β, |∑ x : α with f x = y, (μ.prob x - ν.prob x)| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x : α with f x = y, |μ.prob x - ν.prob x| :=
          Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ x : α, |μ.prob x - ν.prob x| :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := f) (fun _ _ => Finset.mem_univ _) (f := fun x => |μ.prob x - ν.prob x|)

lemma tvd_prod_le (μ₁ μ₂ : FinDist α) (ν₁ ν₂ : FinDist β) :
    tvd (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvd μ₁ μ₂ + tvd ν₁ ν₂ := by
  unfold tvd prod
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fintype.sum_prod_type]
  calc
    ∑ x : α, ∑ y : β, |μ₁.prob x * ν₁.prob y - μ₂.prob x * ν₂.prob y|
      ≤ ∑ x : α, ∑ y : β,
          (|μ₁.prob x - μ₂.prob x| * ν₁.prob y + μ₂.prob x * |ν₁.prob y - ν₂.prob y|) := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
        have hdecomp : μ₁.prob x * ν₁.prob y - μ₂.prob x * ν₂.prob y =
            (μ₁.prob x - μ₂.prob x) * ν₁.prob y + μ₂.prob x * (ν₁.prob y - ν₂.prob y) := by ring
        rw [hdecomp]
        calc
          |(μ₁.prob x - μ₂.prob x) * ν₁.prob y + μ₂.prob x * (ν₁.prob y - ν₂.prob y)|
            ≤ |(μ₁.prob x - μ₂.prob x) * ν₁.prob y| + |μ₂.prob x * (ν₁.prob y - ν₂.prob y)| :=
              abs_add_le _ _
          _ = |μ₁.prob x - μ₂.prob x| * ν₁.prob y + μ₂.prob x * |ν₁.prob y - ν₂.prob y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (ν₁.nonneg y), abs_of_nonneg (μ₂.nonneg x)]
    _ = (∑ x : α, |μ₁.prob x - μ₂.prob x|) * (∑ y : β, ν₁.prob y) +
        (∑ x : α, μ₂.prob x) * (∑ y : β, |ν₁.prob y - ν₂.prob y|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ x : α, |μ₁.prob x - μ₂.prob x| + ∑ y : β, |ν₁.prob y - ν₂.prob y| := by
        rw [ν₁.sum_eq_one, μ₂.sum_eq_one, mul_one, one_mul]

def HasMinEntropy (μ : FinDist α) (k : ℝ) : Prop :=
  ∀ x : α, μ.prob x ≤ (2 : ℝ) ^ (-k)

lemma uniform_hasMinEntropy [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (k : ℝ)
    (hcard : (2 : ℝ) ^ k ≤ S.card) :
    (FinDist.uniform S hS).HasMinEntropy k := by
  intro x
  unfold uniform
  dsimp only
  split_ifs
  · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) k) hcard
  · exact Real.rpow_nonneg (by norm_num) _

end FinDist
end Erdos78CZ16
end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section LeftoverHash

variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]

def IsUniversalHash (h : Seed → α → β) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ)

lemma sum_sq_prob_le_of_minEntropy (μ : FinDist α) (k : ℝ) (hk : μ.HasMinEntropy k) :
    ∑ x : α, (μ.prob x) ^ 2 ≤ (2 : ℝ) ^ (-k) := by
  calc
    ∑ x : α, (μ.prob x) ^ 2
      = ∑ x : α, μ.prob x * μ.prob x := by
          refine Finset.sum_congr rfl (fun x _ => sq (μ.prob x))
    _ ≤ ∑ x : α, μ.prob x * (2 : ℝ) ^ (-k) := by
          refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hk x) (μ.nonneg x))
    _ = (∑ x : α, μ.prob x) * (2 : ℝ) ^ (-k) := by rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ (-k) := by rw [μ.sum_eq_one, one_mul]

noncomputable def strongExtDist (μ : FinDist α) (h : Seed → α → β) : FinDist (Seed × β) :=
  (FinDist.univUniform (α := Seed)).prod μ |>.map (fun p => (p.1, h p.1 p.2))

omit [Nonempty β] in
lemma strongExtDist_prob (μ : FinDist α) (h : Seed → α → β) (s : Seed) (y : β) :
    (strongExtDist μ h).prob (s, y) =
      ((1 : ℝ) / Fintype.card Seed) * ∑ x : α with h s x = y, μ.prob x := by
  unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hxy : h s x = y <;> simp [hxy]
  · intro s' _ hs'
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp [hs']
  · intro hmem; exact absurd (Finset.mem_univ s) hmem

lemma l2_dist_strongExt_le (μ : FinDist α) (h : Seed → α → β) (k : ℝ)
    (huniv : IsUniversalHash h) (hk : μ.HasMinEntropy k) :
    ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 ≤
      ((1 : ℝ) / Fintype.card Seed) * (2 : ℝ) ^ (-k) := by
  classical
  set S_card : ℝ := (Fintype.card Seed : ℝ)
  set B_card : ℝ := (Fintype.card β : ℝ)
  have hS_pos : 0 < S_card := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_card := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_val : ∀ p : Seed × β,
      (FinDist.univUniform (α := Seed × β)).prob p = (1 : ℝ) / (S_card * B_card) := by
    intro p
    unfold FinDist.univUniform
    dsimp only
    rw [Fintype.card_prod, Nat.cast_mul]
  have hexpand : ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
      (∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2) - (1 : ℝ) / (S_card * B_card) := by
    have h1 : ∀ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
        ((strongExtDist μ h).prob p) ^ 2 -
          2 * ((1 : ℝ) / (S_card * B_card)) * (strongExtDist μ h).prob p +
          ((1 : ℝ) / (S_card * B_card)) ^ 2 := by
      intro p; rw [hunif_val p]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (strongExtDist μ h).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    have hSB : S_card * B_card ≠ 0 := (mul_pos hS_pos hB_pos).ne'
    field_simp [hSB]
    ring
  rw [hexpand]
  have hsq : ∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2 =
      (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s : Seed,
        ∑ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = h s x₂ then μ.prob x₁ * μ.prob x₂ else 0 := by
      intro s
      have hr1 : ∀ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = y ∧ h s x₂ = y then μ.prob x₁ * μ.prob x₂ else 0 := by
        intro y
        rw [strongExtDist_prob μ h s y, mul_pow, one_div_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        by_cases h1 : h s x₁ = y
        · simp only [h1, ↓reduceIte, true_and]
        · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [hr1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      by_cases h12 : h s x₁ = h s x₂
      · rw [if_pos h12, Finset.sum_eq_single (h s x₁)]
        · simp [h12]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h12]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        split_ifs with hcond
        · exact absurd (hcond.1.trans hcond.2.symm) h12
        · rfl
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsq]
  have hbound : ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
      S_card * (2 : ℝ) ^ (-k) + (S_card / B_card) := by
    have hpt : ∀ x₁ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
        (if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
          (S_card / B_card) * (μ.prob x₁ * μ.prob x₂) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        have hnn : 0 ≤ (S_card / B_card) * (μ.prob x₁ * μ.prob x₁) :=
          mul_nonneg (div_nonneg hS_pos.le hB_pos.le) (mul_nonneg (μ.nonneg x₁) (μ.nonneg x₁))
        rw [sq]
        change μ.prob x₁ * μ.prob x₁ * S_card ≤ S_card * (μ.prob x₁ * μ.prob x₁) + S_card / B_card * (μ.prob x₁ * μ.prob x₁)
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hu := huniv x₁ x₂ heq
        have hle : ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
            S_card / B_card := by
          have h1 := (div_le_div_iff₀ hS_pos hB_pos).mp hu
          rw [le_div_iff₀ hB_pos]
          linarith
        have hnn : 0 ≤ μ.prob x₁ * μ.prob x₂ := mul_nonneg (μ.nonneg x₁) (μ.nonneg x₂)
        nlinarith
    calc
      ∑ x₁ : α, ∑ x₂ : α,
          μ.prob x₁ * μ.prob x₂ *
            ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ)
        ≤ ∑ x₁ : α, ∑ x₂ : α,
            ((if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
              (S_card / B_card) * (μ.prob x₁ * μ.prob x₂)) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hpt x₁ x₂))
      _ = (∑ x₁ : α, S_card * (μ.prob x₁) ^ 2) +
          (S_card / B_card) * (∑ x₁ : α, μ.prob x₁) * (∑ x₂ : α, μ.prob x₂) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ = S_card * (∑ x₁ : α, (μ.prob x₁) ^ 2) + S_card / B_card := by
          rw [← Finset.mul_sum, μ.sum_eq_one, mul_one, mul_one]
      _ ≤ S_card * (2 : ℝ) ^ (-k) + S_card / B_card := by
          have := sum_sq_prob_le_of_minEntropy μ k hk
          nlinarith
  have hS_sq_pos : 0 < S_card ^ 2 := sq_pos_of_pos hS_pos
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hS_sq_pos.le)
  have hsimp : (1 / S_card ^ 2) * (S_card * (2 : ℝ) ^ (-k) + S_card / B_card) -
      1 / (S_card * B_card) = (1 / S_card) * (2 : ℝ) ^ (-k) := by
    have hSne : S_card ≠ 0 := hS_pos.ne'
    have hBne : B_card ≠ 0 := hB_pos.ne'
    field_simp [hSne, hBne]
    ring
  linarith

theorem leftover_hash_lemma (μ : FinDist α) (h : Seed → α → β) (k : ℝ)
    (huniv : IsUniversalHash h) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ h) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * (2 : ℝ) ^ (-k)) := by
  unfold FinDist.tvd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcs : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card (Seed × β) : ℝ) * ∑ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := by
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × β))
      (fun _ => (1 : ℝ))
      (fun p => |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hsq_cs
    exact hsq_cs
  have hl2 := l2_dist_strongExt_le μ h k huniv hk
  have hprod : (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * (2 : ℝ) ^ (-k)) =
      (Fintype.card β : ℝ) * (2 : ℝ) ^ (-k) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hSne : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hSne]
  have hsq_le : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card β : ℝ) * (2 : ℝ) ^ (-k) := by
    calc
      _ ≤ (Fintype.card (Seed × β) : ℝ) *
            ∑ p : Seed × β, ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := hcs
      _ ≤ (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * (2 : ℝ) ^ (-k)) :=
            mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = (Fintype.card β : ℝ) * (2 : ℝ) ^ (-k) := hprod
  exact Real.le_sqrt_of_sq_le hsq_le

def IsStrongSeededExt (Ext : Seed → α → β) (k ε : ℝ) : Prop :=
  ∀ μ : FinDist α, μ.HasMinEntropy k →
    FinDist.tvd (strongExtDist μ Ext) FinDist.univUniform ≤ ε

lemma isStrongSeededExt_of_universal (h : Seed → α → β) (k ε : ℝ)
    (huniv : IsUniversalHash h)
    (hε : (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * (2 : ℝ) ^ (-k)) ≤ ε) :
    IsStrongSeededExt h k ε := fun μ hk =>
  (leftover_hash_lemma μ h k huniv hk).trans hε

end LeftoverHash

end Erdos78CZ16
end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section AlmostUniversalLHL

variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]

def IsAlmostUniversalHash (h : Seed → α → β) (δ : ℝ) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ) + δ

lemma l2_dist_almostUniversal_le (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ)
    (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 ≤
      ((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ) := by
  classical
  set S_card : ℝ := (Fintype.card Seed : ℝ)
  set B_card : ℝ := (Fintype.card β : ℝ)
  have hS_pos : 0 < S_card := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_card := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_val : ∀ p : Seed × β,
      (FinDist.univUniform (α := Seed × β)).prob p = (1 : ℝ) / (S_card * B_card) := by
    intro p
    unfold FinDist.univUniform
    dsimp only
    rw [Fintype.card_prod, Nat.cast_mul]
  have hexpand : ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
      (∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2) - (1 : ℝ) / (S_card * B_card) := by
    have h1 : ∀ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
        ((strongExtDist μ h).prob p) ^ 2 -
          2 * ((1 : ℝ) / (S_card * B_card)) * (strongExtDist μ h).prob p +
          ((1 : ℝ) / (S_card * B_card)) ^ 2 := by
      intro p; rw [hunif_val p]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (strongExtDist μ h).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    have hSB : S_card * B_card ≠ 0 := (mul_pos hS_pos hB_pos).ne'
    field_simp [hSB]
    ring
  rw [hexpand]
  have hsq : ∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2 =
      (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s : Seed,
        ∑ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = h s x₂ then μ.prob x₁ * μ.prob x₂ else 0 := by
      intro s
      have hr1 : ∀ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = y ∧ h s x₂ = y then μ.prob x₁ * μ.prob x₂ else 0 := by
        intro y
        rw [strongExtDist_prob μ h s y, mul_pow, one_div_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        by_cases h1 : h s x₁ = y
        · simp only [h1, ↓reduceIte, true_and]
        · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [hr1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      by_cases h12 : h s x₁ = h s x₂
      · rw [if_pos h12, Finset.sum_eq_single (h s x₁)]
        · simp [h12]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h12]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        split_ifs with hcond
        · exact absurd (hcond.1.trans hcond.2.symm) h12
        · rfl
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsq]
  have hbound : ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
      S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
    have hpt : ∀ x₁ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
        (if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
          (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        have hnn : 0 ≤ (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁) :=
          mul_nonneg (add_nonneg (div_nonneg hS_pos.le hB_pos.le) (mul_nonneg hS_pos.le hδ))
            (mul_nonneg (μ.nonneg x₁) (μ.nonneg x₁))
        rw [sq]
        change μ.prob x₁ * μ.prob x₁ * S_card ≤
          S_card * (μ.prob x₁ * μ.prob x₁) + (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁)
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hu := huniv x₁ x₂ heq
        have hle : ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
            S_card / B_card + S_card * δ := by
          have h1 := (div_le_iff₀ hS_pos).mp hu
          have h2 : (1 / B_card + δ) * S_card = S_card / B_card + S_card * δ := by ring
          linarith
        have hnn : 0 ≤ μ.prob x₁ * μ.prob x₂ := mul_nonneg (μ.nonneg x₁) (μ.nonneg x₂)
        nlinarith
    calc
      ∑ x₁ : α, ∑ x₂ : α,
          μ.prob x₁ * μ.prob x₂ *
            ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ)
        ≤ ∑ x₁ : α, ∑ x₂ : α,
            ((if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
              (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂)) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hpt x₁ x₂))
      _ = (∑ x₁ : α, S_card * (μ.prob x₁) ^ 2) +
          (S_card / B_card + S_card * δ) * (∑ x₁ : α, μ.prob x₁) * (∑ x₂ : α, μ.prob x₂) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ = S_card * (∑ x₁ : α, (μ.prob x₁) ^ 2) + (S_card / B_card + S_card * δ) := by
          rw [← Finset.mul_sum, μ.sum_eq_one, mul_one, mul_one]
      _ ≤ S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
          have := sum_sq_prob_le_of_minEntropy μ k hk
          nlinarith
  have hS_sq_pos : 0 < S_card ^ 2 := sq_pos_of_pos hS_pos
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hS_sq_pos.le)
  have hsimp : (1 / S_card ^ 2) * (S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ)) -
      1 / (S_card * B_card) = (1 / S_card) * ((2 : ℝ) ^ (-k) + δ) := by
    have hSne : S_card ≠ 0 := hS_pos.ne'
    have hBne : B_card ≠ 0 := hB_pos.ne'
    field_simp [hSne, hBne]
    ring
  linarith

theorem almost_universal_lhl (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ) (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ h) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ)) := by
  unfold FinDist.tvd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcs : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card (Seed × β) : ℝ) * ∑ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := by
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × β))
      (fun _ => (1 : ℝ))
      (fun p => |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hsq_cs
    exact hsq_cs
  have hl2 := l2_dist_almostUniversal_le μ h k δ hδ huniv hk
  have hprod : (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) =
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hSne : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hSne]
  have hsq_le : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    calc
      _ ≤ (Fintype.card (Seed × β) : ℝ) *
            ∑ p : Seed × β, ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := hcs
      _ ≤ (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) :=
            mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := hprod
  exact Real.le_sqrt_of_sq_le hsq_le

end AlmostUniversalLHL

end Erdos78CZ16
end

section

open Polynomial

namespace Erdos78CZ16

section LiftingTheExponentThree

lemma lte_three_step (a : ℕ) (h1 : a % 3 = 1) (h9 : a % 9 ≠ 1) :
    ∀ k : ℕ, ∃ u : ℕ, u % 3 ≠ 0 ∧ a ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  intro k
  induction k with
  | zero =>
    refine ⟨a / 3, ?_, ?_⟩
    · omega
    · simp only [pow_zero, pow_one]; omega
  | succ m ih =>
    obtain ⟨u, hu3, hpow⟩ := ih
    have hexp : a ^ (3 ^ (m + 1)) = (a ^ (3 ^ m)) ^ 3 := by
      rw [pow_succ, pow_mul]
    rw [hexp, hpow]
    set B : ℕ := 3 ^ (m + 1)
    have hcalc : (1 + B * u) ^ 3 = 1 + (3 * B) * (u + B * u ^ 2 + B ^ 2 * u ^ 3 / 3) := by
      have hB3 : 3 ∣ B := ⟨3 ^ m, by simp only [B, pow_succ']⟩
      obtain ⟨b, hb⟩ := hB3
      have hdiv : B ^ 2 * u ^ 3 / 3 = 3 * b ^ 2 * u ^ 3 := by
        rw [hb]
        have : (3 * b) ^ 2 * u ^ 3 = 3 * (3 * b ^ 2 * u ^ 3) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv, hb]
      ring
    refine ⟨u + B * u ^ 2 + B ^ 2 * u ^ 3 / 3, ?_, ?_⟩
    · have hB3 : 3 ∣ B := ⟨3 ^ m, by simp only [B, pow_succ']⟩
      obtain ⟨b, hb⟩ := hB3
      have hdiv : B ^ 2 * u ^ 3 / 3 = 3 * b ^ 2 * u ^ 3 := by
        rw [hb]
        have : (3 * b) ^ 2 * u ^ 3 = 3 * (3 * b ^ 2 * u ^ 3) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv, hb]
      have h3m : u + 3 * b * u ^ 2 + 3 * b ^ 2 * u ^ 3 = u + 3 * (b * u ^ 2 + b ^ 2 * u ^ 3) := by ring
      rw [h3m, Nat.add_mul_mod_self_left]
      exact hu3
    · rw [hcalc]
      congr 1
      have : 3 * B = 3 ^ (m + 1 + 1) := by simp only [B, pow_succ']
      rw [this]

lemma two_mul_three_pow_dvd_of_dvd_pow_sub_one (p : ℕ) (hp : p % 9 = 2 ∨ p % 9 = 5)
    (k d : ℕ) (hd : 0 < d) (hdvd : 3 ^ (k + 1) ∣ (p ^ d - 1)) :
    2 * 3 ^ k ∣ d := by
  have hp_pos : 1 ≤ p := by omega
  have hp_mod3 : p % 3 = 2 := by omega
  have hp2_mod3 : p ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod, hp_mod3]
  have hp2_mod9 : p ^ 2 % 9 ≠ 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hp with h | h <;> simp [h]
  have h2dvd : 2 ∣ d := by
    have h3 : 3 ∣ p ^ d - 1 := (pow_dvd_pow 3 (Nat.succ_pos k)).trans hdvd
    have hmod1 : p ^ d % 3 = 1 := by
      have hge1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp_pos
      omega
    have hpow_mod : p ^ d % 3 = (2 ^ d) % 3 := by
      have hcon : p ≡ 2 [MOD 3] := hp_mod3
      exact hcon.pow d
    rw [hpow_mod] at hmod1
    by_contra hodd
    have hd_mod2 : d % 2 = 1 := by omega
    have h2pow : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
      intro m
      induction m with
      | zero => rfl
      | succ n ihn =>
        have : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
        rw [this, Nat.mul_mod, ihn]
    have hd_eq : d = 2 * (d / 2) + 1 := by omega
    rw [hd_eq, h2pow] at hmod1
    omega
  obtain ⟨m, rfl⟩ := h2dvd
  have hm_pos : 0 < m := by omega
  suffices h3k : 3 ^ k ∣ m by
    obtain ⟨q, rfl⟩ := h3k
    exact ⟨q, by ring⟩
  have hv_bound : ∀ v r : ℕ, r % 3 ≠ 0 → 3 ^ (k + 1) ∣ ((p ^ 2) ^ (3 ^ v * r) - 1) → k ≤ v := by
    intro v r hr3 hdiv
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu3, hpow⟩ := lte_three_step (p ^ 2) hp2_mod3 hp2_mod9 v
    have hmod : ∀ n : ℕ, (1 + 3 ^ (v + 1) * u) ^ n % 3 ^ (v + 2) =
        (1 + 3 ^ (v + 1) * (u * n)) % 3 ^ (v + 2) := by
      intro n
      induction n with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, Nat.mul_mod, ihj, ← Nat.mul_mod]
        have hstep : (1 + 3 ^ (v + 1) * (u * j)) * (1 + 3 ^ (v + 1) * u) =
            (1 + 3 ^ (v + 1) * (u * (j + 1))) + 3 ^ (v + 2) * (3 ^ v * u ^ 2 * j) := by
          have : 3 ^ (v + 1) * 3 ^ (v + 1) = 3 ^ (v + 2) * 3 ^ v := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc
            (1 + 3 ^ (v + 1) * (u * j)) * (1 + 3 ^ (v + 1) * u)
              = 1 + 3 ^ (v + 1) * (u * (j + 1)) + (3 ^ (v + 1) * 3 ^ (v + 1)) * (u ^ 2 * j) := by ring
            _ = 1 + 3 ^ (v + 1) * (u * (j + 1)) + (3 ^ (v + 2) * 3 ^ v) * (u ^ 2 * j) := by rw [this]
            _ = (1 + 3 ^ (v + 1) * (u * (j + 1))) + 3 ^ (v + 2) * (3 ^ v * u ^ 2 * j) := by ring
        rw [hstep, Nat.add_mul_mod_self_left]
    have hdiv2 : 3 ^ (v + 2) ∣ ((p ^ 2) ^ (3 ^ v * r) - 1) :=
      (pow_dvd_pow 3 (by omega : v + 2 ≤ k + 1)).trans hdiv
    have hge1 : 1 ≤ (p ^ 2) ^ (3 ^ v * r) := Nat.one_le_pow _ _ (by positivity)
    have hrem1 : (p ^ 2) ^ (3 ^ v * r) % 3 ^ (v + 2) = 1 := by
      have hgt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ^ 1 ≤ 3 ^ (v + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      obtain ⟨q, hq⟩ := hdiv2
      have h1 : (p ^ 2) ^ (3 ^ v * r) = 3 ^ (v + 2) * q + 1 := by omega
      rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hgt1]
    rw [pow_mul, hpow, hmod r] at hrem1
    have h3dvd : 3 ^ (v + 2) ∣ 3 ^ (v + 1) * (u * r) := by
      have hgt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ^ 1 ≤ 3 ^ (v + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hgt1] at hrem1
      have hlt2 : 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) < 3 ^ (v + 2) := Nat.mod_lt _ (by positivity)
      by_cases h0 : 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) = 0
      · exact h0
      · have hle : 1 + 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) ≤ 3 ^ (v + 2) := by omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hrem1; omega
        · rw [heq, Nat.mod_self] at hrem1; omega
    have h3_ur : 3 ∣ u * r := by
      have hpow_eq : 3 ^ (v + 2) = 3 ^ (v + 1) * 3 := by rw [pow_succ]
      rw [hpow_eq] at h3dvd
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ (v + 1))).mp h3dvd
    have hmod_ur : (u * r) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3_ur
    rw [Nat.mul_mod] at hmod_ur
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases ‹u % 3 = 1 ∨ u % 3 = 2› with hu | hu <;>
    rcases ‹r % 3 = 1 ∨ r % 3 = 2› with hr | hr <;>
    simp [hu, hr] at hmod_ur
  have hfactor : ∀ n : ℕ, 0 < n → ∃ v r : ℕ, r % 3 ≠ 0 ∧ n = 3 ^ v * r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h3 : n % 3 = 0
      · have hlt : n / 3 < n := Nat.div_lt_self hn (by norm_num)
        have hpos : 0 < n / 3 := by omega
        obtain ⟨v, r, hr3, hEq⟩ := ih (n / 3) hlt hpos
        refine ⟨v + 1, r, hr3, ?_⟩
        rw [pow_succ', mul_assoc, ← hEq]
        omega
      · exact ⟨0, n, h3, by simp⟩
  obtain ⟨v, r, hr3, rfl⟩ := hfactor m hm_pos
  have hdiv' : 3 ^ (k + 1) ∣ (p ^ 2) ^ (3 ^ v * r) - 1 := by
    rw [← pow_mul]
    exact hdvd
  have hkv : k ≤ v := hv_bound v r hr3 hdiv'
  exact (pow_dvd_pow 3 hkv).trans (dvd_mul_right (3 ^ v) r)

end LiftingTheExponentThree

section ExplicitIrreducible

noncomputable def explicitIrredPoly (p k : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ (2 * 3 ^ k) + Polynomial.X ^ (3 ^ k) + 1

lemma explicitIrredPoly_natDegree (p k : ℕ) [Fact p.Prime] :
    (explicitIrredPoly p k).natDegree = 2 * 3 ^ k := by
  unfold explicitIrredPoly
  have h1 : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree < 2 * 3 ^ k := by
    have hle : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree ≤ 3 ^ k := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hpos : 0 < 3 ^ k := by positivity
    omega
  have h2 : (Polynomial.X ^ (2 * 3 ^ k) : Polynomial (ZMod p)).natDegree = 2 * 3 ^ k := by simp
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h2]; exact h1), h2]

lemma explicitIrredPoly_monic (p k : ℕ) [Fact p.Prime] :
    (explicitIrredPoly p k).Monic := by
  unfold explicitIrredPoly
  have h1 : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree <
      (Polynomial.X ^ (2 * 3 ^ k) : Polynomial (ZMod p)).natDegree := by
    have hle : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree ≤ 3 ^ k := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hpos : 0 < 3 ^ k := by positivity
    simp only [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc]
  exact (Polynomial.monic_X_pow (2 * 3 ^ k)).add_of_left (Polynomial.degree_lt_degree h1)

theorem explicitIrredPoly_irreducible (p k : ℕ) [Fact p.Prime] (hp : p % 9 = 2 ∨ p % 9 = 5) :
    Irreducible (explicitIrredPoly p k) := by
  classical
  set E := explicitIrredPoly p k
  have hE_monic : E.Monic := explicitIrredPoly_monic p k
  have hE_deg : E.natDegree = 2 * 3 ^ k := explicitIrredPoly_natDegree p k
  have hE_ne0 : E ≠ 0 := hE_monic.ne_zero
  have hE_not_unit : ¬ IsUnit E := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < 2 * 3 ^ k := by positivity
    omega
  obtain ⟨q, hq_irred, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hE_not_unit hE_ne0
  have hq_ne0 : q ≠ 0 := hq_irred.ne_zero
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hq_unit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hcoeff_ne : q.coeff 0 ≠ 0 := by
        intro hc
        apply hq_ne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]
      exact (IsUnit.mk0 _ hcoeff_ne).map Polynomial.C
    exact hq_irred.not_isUnit hq_unit
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span {q}
  have hI_max : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irred
  let _instFieldK : Field (Polynomial (ZMod p) ⧸ I) := Ideal.Quotient.field I
  let mk : Polynomial (ZMod p) →+* (Polynomial (ZMod p) ⧸ I) := Ideal.Quotient.mk I
  let α : Polynomial (ZMod p) ⧸ I := mk Polynomial.X
  have hmkq : mk q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton q))
  have hmkE : mk E = 0 := by
    obtain ⟨g, hg⟩ := hq_dvd
    rw [hg, map_mul, hmkq, zero_mul]
  have hE_rel : α ^ (2 * 3 ^ k) + α ^ (3 ^ k) + 1 = 0 := by
    have h := hmkE
    simp only [E, explicitIrredPoly, map_add, map_pow, map_one] at h
    exact h
  have hα_pow : α ^ (3 ^ (k + 1)) = 1 := by
    have hmul : (α ^ (3 ^ k) - 1) * (α ^ (2 * 3 ^ k) + α ^ (3 ^ k) + 1) =
        α ^ (3 ^ (k + 1)) - 1 := by
      have h2 : α ^ (2 * 3 ^ k) = (α ^ (3 ^ k)) ^ 2 := by rw [← pow_mul, mul_comm]
      have h3 : α ^ (3 ^ (k + 1)) = (α ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
      rw [h2, h3]; ring
    rw [hE_rel, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hα_ne1 : α ^ (3 ^ k) ≠ 1 := by
    intro h1
    have h2 : α ^ (2 * 3 ^ k) = 1 := by rw [mul_comm, pow_mul, h1, one_pow]
    rw [h2, h1] at hE_rel
    have h3zero : (3 : Polynomial (ZMod p) ⧸ I) = 0 := by
      have : (1 : Polynomial (ZMod p) ⧸ I) + 1 + 1 = 3 := by norm_num
      rw [← this]; exact hE_rel
    have h3zmod : mk (Polynomial.C (3 : ZMod p)) = 0 := by
      simpa only [map_ofNat] using h3zero
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0)
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
      have hprime : p.Prime := Fact.out
      have h2le : 2 ≤ p := hprime.two_le
      have hp_eq : p = 2 ∨ p = 3 := by omega
      rcases hp_eq with rfl | rfl
      · exact absurd hdvd3 (by decide)
      · rcases hp with h | h <;> norm_num at h
    have hu : IsUnit (Polynomial.C (3 : ZMod p)) := (IsUnit.mk0 _ h3ne).map Polynomial.C
    have huK : IsUnit (mk (Polynomial.C (3 : ZMod p))) := hu.map mk
    rw [h3zmod] at huK
    exact not_isUnit_zero huK
  have hα_ne0 : α ≠ 0 := by
    intro h0
    have h1 : (0 : Polynomial (ZMod p) ⧸ I) ^ (3 ^ (k + 1)) = 0 := zero_pow (by positivity)
    rw [← h0, hα_pow] at h1
    exact one_ne_zero (h1.trans h0)
  have hord : orderOf α = 3 ^ (k + 1) := by
    have hdvd_ord : orderOf α ∣ 3 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hα_pow
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd_ord
    by_cases hjk : j ≤ k
    · exfalso
      apply hα_ne1
      have hdj : orderOf α ∣ 3 ^ k := by rw [hjeq]; exact pow_dvd_pow 3 hjk
      exact orderOf_dvd_iff_pow_eq_one.mp hdj
    · have : j = k + 1 := by omega
      rw [hjeq, this]
  have hq_monic_unit : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne0
  let qm : Polynomial (ZMod p) := Polynomial.C (q.leadingCoeff⁻¹) * q
  have hqm_monic : qm.Monic := by
    unfold qm
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hq_monic_unit]
  have hqm_deg : qm.natDegree = q.natDegree := by
    unfold qm
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hq_monic_unit)]
  have hI_eq : I = Ideal.span {qm} := by
    ext x
    simp only [I, Ideal.mem_span_singleton, qm]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨Polynomial.C q.leadingCoeff * g, ?_⟩
      calc
        q * g = 1 * (q * g) := (one_mul _).symm
        _ = Polynomial.C (q.leadingCoeff⁻¹ * q.leadingCoeff) * (q * g) := by
            rw [inv_mul_cancel₀ hq_monic_unit, map_one]
        _ = Polynomial.C q.leadingCoeff⁻¹ * q * (Polynomial.C q.leadingCoeff * g) := by
            rw [map_mul]; ring
    · rintro ⟨g, rfl⟩
      exact ⟨Polynomial.C q.leadingCoeff⁻¹ * g, by ring⟩
  let toQ : (Fin q.natDegree → ZMod p) → (Polynomial (ZMod p) ⧸ I) :=
    fun c => mk (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val)
  have htoQ_bij : Function.Bijective toQ := by
    constructor
    · intro c₁ c₂ heq
      let p₁ : Polynomial (ZMod p) := ∑ j : Fin q.natDegree, Polynomial.C (c₁ j) * Polynomial.X ^ j.val
      let p₂ : Polynomial (ZMod p) := ∑ j : Fin q.natDegree, Polynomial.C (c₂ j) * Polynomial.X ^ j.val
      have hsub0 : mk (p₁ - p₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      have hmem : p₁ - p₂ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hsub0
      rw [Ideal.mem_span_singleton] at hmem
      have hdeg_lt : ∀ c : Fin q.natDegree → ZMod p,
          (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree < q.natDegree := by
        intro c
        have hle : (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree ≤
            q.natDegree - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
          calc
            (Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree
              ≤ (Polynomial.C (c j)).natDegree + (Polynomial.X ^ j.val).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 0 + j.val := by simp
            _ ≤ q.natDegree - 1 := by omega
        omega
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hmem (sub_ne_zero.mpr hne)
        have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le p₁ p₂)
          (max_lt (hdeg_lt c₁) (hdeg_lt c₂))
        omega
      funext j
      have hc1 : p₁.coeff j.val = c₁ j := by
        unfold p₁
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hi
          have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hc2 : p₂.coeff j.val = c₂ j := by
        unfold p₂
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hi
          have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [← hc1, ← hc2, hp_eq]
    · intro z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      let r := f %ₘ qm
      have hr_deg : r.natDegree < q.natDegree := by
        rw [← hqm_deg]
        exact Polynomial.natDegree_modByMonic_lt f hqm_monic
          (fun h1 => by rw [h1, Polynomial.natDegree_one] at hqm_deg; omega)
      refine ⟨fun j => r.coeff j.val, ?_⟩
      have hr_eq : ∑ j : Fin q.natDegree, Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val = r := by
        ext n
        rw [Polynomial.finsetSum_coeff]
        by_cases hn : n < q.natDegree
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro j _ hj
            have hne : n ≠ j.val := fun h => hj (Fin.ext h.symm)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · intro j _
            have hne : n ≠ j.val := by omega
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      dsimp only [toQ]
      rw [hr_eq]
      have hdiff : f - r ∈ I := by
        rw [hI_eq, Ideal.mem_span_singleton]
        have hdiv := Polynomial.modByMonic_add_div f qm
        refine ⟨f /ₘ qm, ?_⟩
        calc
          f - r = (r + qm * (f /ₘ qm)) - r := by rw [hdiv]
          _ = qm * (f /ₘ qm) := by ring
      have hsub0 : mk (f - r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
      rw [map_sub] at hsub0
      exact (sub_eq_zero.mp hsub0).symm
  let _instFintypeK : Fintype (Polynomial (ZMod p) ⧸ I) := Fintype.ofBijective toQ htoQ_bij
  have hcardK : Fintype.card (Polynomial (ZMod p) ⧸ I) = p ^ q.natDegree := by
    rw [← Fintype.card_of_bijective htoQ_bij]
    simp [ZMod.card]
  have hflt : α ^ (p ^ q.natDegree - 1) = 1 := by
    let u : (Polynomial (ZMod p) ⧸ I)ˣ := Units.mk0 α hα_ne0
    have hu_pow : u ^ (Fintype.card (Polynomial (ZMod p) ⧸ I)ˣ) = 1 := pow_card_eq_one
    have hcard_units : Fintype.card (Polynomial (ZMod p) ⧸ I)ˣ = p ^ q.natDegree - 1 := by
      rw [Fintype.card_units, hcardK]
    rw [hcard_units] at hu_pow
    exact congrArg Units.val hu_pow
  have hdvd_flt : 3 ^ (k + 1) ∣ p ^ q.natDegree - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have h23dvd : 2 * 3 ^ k ∣ q.natDegree :=
    two_mul_three_pow_dvd_of_dvd_pow_sub_one p hp k q.natDegree hq_deg_pos hdvd_flt
  have hq_ge : E.natDegree ≤ q.natDegree := by
    rw [hE_deg]
    exact Nat.le_of_dvd hq_deg_pos h23dvd
  obtain ⟨g, hg⟩ := hq_dvd
  have hg_ne0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact hE_ne0 hg
  have hdeg_add : E.natDegree = q.natDegree + g.natDegree := by
    rw [hg, Polynomial.natDegree_mul hq_ne0 hg_ne0]
  have hg_deg0 : g.natDegree = 0 := by omega
  have hg_unit : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
    have hcoeff_ne : g.coeff 0 ≠ 0 := by
      intro hc; apply hg_ne0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, hc, map_zero]
    exact (IsUnit.mk0 _ hcoeff_ne).map Polynomial.C
  exact (Associated.irreducible ⟨hg_unit.unit, by simp [← hg]⟩ hq_irred)

end ExplicitIrreducible

end Erdos78CZ16
end

section

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section FieldTruncPolyAffine

variable {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Y] [Nonempty Y] [DecidableEq Y]

def fieldPolyEval {d : ℕ} (x : Fin (d + 1) → F) (r : F) : F :=
  ∑ i : Fin (d + 1), x i * r ^ i.val

noncomputable def fieldCoeffPoly {d : ℕ} (x : Fin (d + 1) → F) : Polynomial F :=
  ∑ i : Fin (d + 1), Polynomial.C (x i) * Polynomial.X ^ i.val

lemma fieldCoeffPoly_eval {d : ℕ} (x : Fin (d + 1) → F) (r : F) :
    (fieldCoeffPoly x).eval r = fieldPolyEval x r := by
  unfold fieldCoeffPoly fieldPolyEval
  simp [Polynomial.eval_finsetSum]

lemma fieldCoeffPoly_natDegree_le {d : ℕ} (x : Fin (d + 1) → F) :
    (fieldCoeffPoly x).natDegree ≤ d := by
  unfold fieldCoeffPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun i _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

lemma fieldCoeffPoly_coeff {d : ℕ} (x : Fin (d + 1) → F) (i : Fin (d + 1)) :
    (fieldCoeffPoly x).coeff i.val = x i := by
  unfold fieldCoeffPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm

theorem fieldPolyEval_collision_card_le {d : ℕ} (x y : Fin (d + 1) → F) (hxy : x ≠ y) :
    (Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r)).card ≤ d := by
  let P : Polynomial F := fieldCoeffPoly x - fieldCoeffPoly y
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hxy; funext i
    have hc := congrArg (fun q : Polynomial F => q.coeff i.val) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_zero, fieldCoeffPoly_coeff] at hc
    exact sub_eq_zero.mp hc
  have hP_deg : P.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (fieldCoeffPoly_natDegree_le x) (fieldCoeffPoly_natDegree_le y))
  have hsub : Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r) ⊆ P.roots.toFinset := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, fieldCoeffPoly_eval, hr.2, sub_self]
  calc
    (Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d := hP_deg

theorem fieldAffineTrunc_isUniversal (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsUniversalHash (fun (ab : F × F) (u : F) => proj (ab.1 * u + ab.2)) := by
  intro u₁ u₂ hne
  have hF_card : Fintype.card F = Fintype.card Y * m := by
    have h1 : Fintype.card F = ∑ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    simp_rw [hfib]
    simp [Finset.sum_const, nsmul_eq_mul]
  let e : F × F ≃ F × F :=
    { toFun := fun ⟨a, b⟩ => (a * u₁ + b, a * u₂ + b)
      invFun := fun ⟨z₁, z₂⟩ => ((z₁ - z₂) * (u₁ - u₂)⁻¹, z₁ - (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₁)
      left_inv := fun ⟨a, b⟩ => by
        have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
        ext <;> dsimp only
        · rw [show a * u₁ + b - (a * u₂ + b) = a * (u₁ - u₂) by ring, mul_assoc,
            mul_inv_cancel₀ hsub, mul_one]
        · rw [show a * u₁ + b - (a * u₂ + b) = a * (u₁ - u₂) by ring,
            show a * (u₁ - u₂) * (u₁ - u₂)⁻¹ * u₁ = a * ((u₁ - u₂) * (u₁ - u₂)⁻¹) * u₁ by ring,
            mul_inv_cancel₀ hsub, mul_one]
          ring
      right_inv := fun ⟨z₁, z₂⟩ => by
        have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
        ext <;> dsimp only
        · ring
        · have h1 : (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₂ + (z₁ - (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₁) =
              z₁ - (z₁ - z₂) * ((u₁ - u₂)⁻¹ * (u₁ - u₂)) := by ring
          rw [h1, inv_mul_cancel₀ hsub, mul_one]; ring }
  have hcoll_card : (Finset.univ.filter (fun ab : F × F =>
      proj (ab.1 * u₁ + ab.2) = proj (ab.1 * u₂ + ab.2))).card = Fintype.card Y * (m * m) := by
    have hbij : (Finset.univ.filter (fun ab : F × F =>
        proj (ab.1 * u₁ + ab.2) = proj (ab.1 * u₂ + ab.2))).card =
        (Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2)).card := by
      refine Finset.card_bij (fun ab _ => e ab) ?_ ?_ ?_
      · intro ab hab
        rw [Finset.mem_filter] at hab ⊢
        exact ⟨Finset.mem_univ _, hab.2⟩
      · intro ab₁ _ ab₂ _ heq; exact e.injective heq
      · intro zz hzz
        rw [Finset.mem_filter] at hzz
        refine ⟨e.symm zz, ?_, e.apply_symm_apply zz⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := congrArg Prod.fst (e.apply_symm_apply zz)
        have h2 := congrArg Prod.snd (e.apply_symm_apply zz)
        dsimp only [e, Equiv.coe_fn_mk] at h1 h2
        rw [h1, h2]; exact hzz.2
    rw [hbij]
    have hpart : (Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2)).card =
        ∑ y : Y, (Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun zz : F × F => proj zz.1)
        (s := Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2))
        (t := (Finset.univ : Finset Y)) (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      congr 1; ext zz; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h12, h1y⟩; exact ⟨h1y, h12.symm.trans h1y⟩
      · rintro ⟨h1y, h2y⟩; exact ⟨h1y.trans h2y.symm, h1y⟩
    rw [hpart]
    have hprod_card : ∀ y : Y,
        (Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y)).card = m * m := by
      intro y
      have heq : Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y) =
          (Finset.univ.filter (fun z : F => proj z = y)) ×ˢ
          (Finset.univ.filter (fun z : F => proj z = y)) := by
        ext ⟨z₁, z₂⟩; simp
      rw [heq, Finset.card_product, hfib y]
    simp_rw [hprod_card]
    simp [Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw [hcoll_card, Fintype.card_prod, hF_card]
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := by
    intro hm0
    have hm0_nat : m = 0 := Nat.cast_eq_zero.mp hm0
    rw [hm0_nat, mul_zero] at hF_card
    exact Fintype.card_ne_zero hF_card
  push_cast
  field_simp [hY_ne, hm_ne]
  exact le_rfl

def fieldTruncPolyAffineExt {d : ℕ} (proj : F → Y)
    (s : F × (F × F)) (x : Fin (d + 1) → F) : Y :=
  proj (s.2.1 * fieldPolyEval x s.1 + s.2.2)

theorem fieldTruncPolyAffineExt_isAlmostUniversal {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsAlmostUniversalHash (fieldTruncPolyAffineExt (d := d) proj)
      ((d : ℝ) / (Fintype.card F : ℝ)) := by
  have huniv := fieldAffineTrunc_isUniversal proj m hfib
  intro x₁ x₂ hne
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < (Fintype.card (F × F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlhs_eq :
      ((Finset.univ.filter (fun s : F × (F × F) =>
          fieldTruncPolyAffineExt proj s x₁ = fieldTruncPolyAffineExt proj s x₂)).card : ℝ) /
        (Fintype.card (F × (F × F)) : ℝ) =
      ∑ r : F, ∑ ab : F × F,
        if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
        then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0 := by
    rw [← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  rw [hlhs_eq]
  have hsplit : ∀ r : F,
      (∑ ab : F × F, if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
        then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0) ≤
      (if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ)
        else (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
    intro r
    have hcard_prod : (Fintype.card (F × (F × F)) : ℝ) =
        (Fintype.card F : ℝ) * (Fintype.card (F × F) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    by_cases hcol : fieldPolyEval x₁ r = fieldPolyEval x₂ r
    · simp only [hcol, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]
      field_simp [hF_pos.ne', hS_pos.ne']
      exact le_rfl
    · simp only [hcol, ↓reduceIte]
      have h2 := huniv (fieldPolyEval x₁ r) (fieldPolyEval x₂ r) hcol
      have h2_sum : (∑ ab : F × F,
          if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
          then (1 : ℝ) / (Fintype.card (F × F) : ℝ) else 0) ≤ (1 : ℝ) / (Fintype.card Y : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact h2
      have hfactor : (∑ ab : F × F,
          if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
          then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0) =
          (1 : ℝ) / (Fintype.card F : ℝ) *
          (∑ ab : F × F,
            if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
            then (1 : ℝ) / (Fintype.card (F × F) : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ab _ => ?_)
        split_ifs
        · rw [hcard_prod]; ring
        · ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left h2_sum (by positivity)
  calc
    ∑ r : F, ∑ ab : F × F,
        (if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
         then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0)
      ≤ ∑ r : F, (if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ)
          else (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) :=
        Finset.sum_le_sum (fun r _ => hsplit r)
    _ ≤ ∑ r : F, ((if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ) else 0) +
          (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ)) := by positivity
        split_ifs <;> linarith
    _ = ((Finset.univ.filter (fun r : F => fieldPolyEval x₁ r = fieldPolyEval x₂ r)).card : ℝ) /
          (Fintype.card F : ℝ) + (1 : ℝ) / (Fintype.card Y : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h1 : (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) =
            (1 : ℝ) / (Fintype.card Y : ℝ) := by
          field_simp [hF_pos.ne']
        rw [h1, mul_one_div]
    _ ≤ (1 : ℝ) / (Fintype.card Y : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) := by
        have hdeg : ((Finset.univ.filter (fun r : F => fieldPolyEval x₁ r = fieldPolyEval x₂ r)).card : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast fieldPolyEval_collision_card_le x₁ x₂ hne
        have hdiv := div_le_div_of_nonneg_right hdeg hF_pos.le
        linarith

theorem fieldTruncPolyAffineExt_strongExt {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m)
    (μ : FinDist (Fin (d + 1) → F)) (k : ℝ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ (fieldTruncPolyAffineExt (d := d) proj)) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * ((2 : ℝ) ^ (-k) + (d : ℝ) / (Fintype.card F : ℝ))) :=
  almost_universal_lhl μ (fieldTruncPolyAffineExt proj) k ((d : ℝ) / (Fintype.card F : ℝ))
    (by positivity) (fieldTruncPolyAffineExt_isAlmostUniversal proj m hfib) hk

end FieldTruncPolyAffine

end Erdos78CZ16
end

section

open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section ExplicitBinField

abbrev BinField (k : ℕ) :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({explicitIrredPoly 2 k} : Set (Polynomial (ZMod 2)))

lemma explicitIrredPoly_two_irred (k : ℕ) : Irreducible (explicitIrredPoly 2 k) :=
  explicitIrredPoly_irreducible 2 k (Or.inl rfl)

lemma explicitIrredPoly_two_monic (k : ℕ) : (explicitIrredPoly 2 k).Monic :=
  explicitIrredPoly_monic 2 k

lemma explicitIrredPoly_two_natDegree (k : ℕ) : (explicitIrredPoly 2 k).natDegree = 2 * 3 ^ k :=
  explicitIrredPoly_natDegree 2 k

instance binField_isMaximal (k : ℕ) :
    (Ideal.span ({explicitIrredPoly 2 k} : Set (Polynomial (ZMod 2)))).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (explicitIrredPoly_two_irred k)

noncomputable instance binField_field (k : ℕ) : Field (BinField k) :=
  Ideal.Quotient.field _

noncomputable def bitsToPoly (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin (2 * 3 ^ k), Polynomial.C (v i) * Polynomial.X ^ i.val

lemma bitsToPoly_coeff (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) (i : Fin (2 * 3 ^ k)) :
    (bitsToPoly k v).coeff i.val = v i := by
  unfold bitsToPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma bitsToPoly_degree_lt (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) :
    (bitsToPoly k v).degree < (explicitIrredPoly 2 k).degree := by
  have hdegE : (explicitIrredPoly 2 k).degree = ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (explicitIrredPoly_two_monic k).ne_zero,
      explicitIrredPoly_two_natDegree k]
  rw [hdegE]
  unfold bitsToPoly
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * 3 ^ k))]
  intro i _
  have h1 : (Polynomial.C (v i) * Polynomial.X ^ i.val).degree ≤ (i.val : WithBot ℕ) := by
    calc
      (Polynomial.C (v i) * Polynomial.X ^ i.val).degree
        ≤ (Polynomial.C (v i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (i.val : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]
          exact add_le_add (Polynomial.degree_C_le (a := v i)) le_rfl
      _ = (i.val : WithBot ℕ) := zero_add _
  exact h1.trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

noncomputable def bitsToBinFieldEquiv (k : ℕ) :
    (Fin (2 * 3 ^ k) → ZMod 2) ≃ BinField k := by
  classical
  let E := explicitIrredPoly 2 k
  have hE_monic : E.Monic := explicitIrredPoly_two_monic k
  have hE_deg : E.natDegree = 2 * 3 ^ k := explicitIrredPoly_two_natDegree k
  refine
    { toFun := fun v => Ideal.Quotient.mk _ (bitsToPoly k v)
      invFun := fun z =>
        let r := (Quotient.out z) %ₘ E
        fun i => r.coeff i.val
      left_inv := fun v => by
        funext i
        dsimp only
        have hmk : Ideal.Quotient.mk (Ideal.span {E}) (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v))) =
            Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v) := Quotient.out_eq _
        have hdvd : E ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v := by
          have hmem : Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v ∈
              Ideal.span ({E} : Set (Polynomial (ZMod 2))) :=
            Ideal.Quotient.eq.mp hmk
          exact Ideal.mem_span_singleton.mp hmem
        have hmod_eq : (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v))) %ₘ E =
            bitsToPoly k v := by
          have hsub : Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) =
              bitsToPoly k v + (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v) := by
            ring
          obtain ⟨q, hq⟩ := hdvd
          rw [hsub, hq, Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_self_iff hE_monic).mpr (bitsToPoly_degree_lt k v)]
          have hmul : (E * q) %ₘ E = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr (dvd_mul_right E q)
          rw [hmul, add_zero]
        rw [hmod_eq, bitsToPoly_coeff]
      right_inv := fun z => by
        dsimp only
        let r := (Quotient.out z) %ₘ E
        have hr_deg : r.degree < E.degree := Polynomial.degree_modByMonic_lt _ hE_monic
        have hr_eq : bitsToPoly k (fun i => r.coeff i.val) = r := by
          ext n
          by_cases hn : n < 2 * 3 ^ k
          · exact bitsToPoly_coeff k (fun i => r.coeff i.val) ⟨n, hn⟩
          · push Not at hn
            have hL : (bitsToPoly k (fun i => r.coeff i.val)).coeff n = 0 := by
              unfold bitsToPoly
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero (fun i _ => ?_)
              have hne : n ≠ i.val := by omega
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            have hR : r.coeff n = 0 := by
              apply Polynomial.coeff_eq_zero_of_degree_lt
              have hdegE : E.degree = ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by
                rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
              rw [hdegE] at hr_deg
              exact hr_deg.trans_le (WithBot.coe_le_coe.mpr hn)
            rw [hL, hR]
        rw [hr_eq]
        have hdvd : E ∣ (r - Quotient.out z) := by
          have hdiv := Polynomial.modByMonic_add_div (Quotient.out z) E
          refine ⟨-(Quotient.out z /ₘ E), ?_⟩
          linear_combination hdiv
        have hquot_eq : Ideal.Quotient.mk (Ideal.span {E}) r =
            Ideal.Quotient.mk (Ideal.span {E}) (Quotient.out z) :=
          Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd)
        rw [hquot_eq]
        exact Quotient.out_eq z }

noncomputable instance binField_fintype (k : ℕ) : Fintype (BinField k) :=
  Fintype.ofEquiv _ (bitsToBinFieldEquiv k)

noncomputable instance binField_decEq (k : ℕ) : DecidableEq (BinField k) :=
  Classical.decEq _

lemma binField_card (k : ℕ) : Fintype.card (BinField k) = 2 ^ (2 * 3 ^ k) := by
  have h := Fintype.card_congr (bitsToBinFieldEquiv k)
  simpa [Fintype.card_fun, ZMod.card] using h.symm

noncomputable def binFieldTrunc (k b : ℕ) (hb : b ≤ 2 * 3 ^ k) (z : BinField k) : Fin b → ZMod 2 :=
  fun i => (bitsToBinFieldEquiv k).symm z ⟨i.val, lt_of_lt_of_le i.isLt hb⟩

theorem binFieldTrunc_fiber_card (k b : ℕ) (hb : b ≤ 2 * 3 ^ k) (y : Fin b → ZMod 2) :
    (Finset.univ.filter (fun z : BinField k => binFieldTrunc k b hb z = y)).card =
      2 ^ (2 * 3 ^ k - b) := by
  classical
  let e := bitsToBinFieldEquiv k
  have hbij : (Finset.univ.filter (fun z : BinField k => binFieldTrunc k b hb z = y)).card =
      (Finset.univ : Finset (Fin (2 * 3 ^ k - b) → ZMod 2)).card := by
    refine Finset.card_bij
      (fun z _ => fun j : Fin (2 * 3 ^ k - b) => e.symm z ⟨b + j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ heq
      apply e.symm.injective
      funext m
      by_cases hm : m.val < b
      · have h1 := congrFun (Finset.mem_filter.mp hz₁).2 ⟨m.val, hm⟩
        have h2 := congrFun (Finset.mem_filter.mp hz₂).2 ⟨m.val, hm⟩
        exact h1.trans h2.symm
      · have h3 := congrFun heq ⟨m.val - b, by omega⟩
        dsimp only at h3
        have hm_eq : (⟨b + (m.val - b), by omega⟩ : Fin (2 * 3 ^ k)) = m := Fin.ext (by dsimp only; omega)
        rwa [hm_eq] at h3
    · intro tail _
      let v : Fin (2 * 3 ^ k) → ZMod 2 := fun m =>
        if hm : m.val < b then y ⟨m.val, hm⟩ else tail ⟨m.val - b, by omega⟩
      refine ⟨e v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        unfold binFieldTrunc
        simp only [e, Equiv.symm_apply_apply, v, dif_pos i.isLt]
      · funext j
        simp only [e, Equiv.symm_apply_apply, v]
        have hnot : ¬ (b + j.val < b) := by omega
        simp only [dif_neg hnot]
        congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem binFieldTruncExt_strongExt (k b d : ℕ) (hb : b ≤ 2 * 3 ^ k)
    (μ : FinDist (Fin (d + 1) → BinField k)) (k_ent : ℝ) (hk : μ.HasMinEntropy k_ent) :
    FinDist.tvd
      (strongExtDist μ (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k b hb)))
      FinDist.univUniform ≤
    (1 / 2 : ℝ) * Real.sqrt
      ((2 : ℝ) ^ b * ((2 : ℝ) ^ (-k_ent) + (d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k))) := by
  classical
  have h := fieldTruncPolyAffineExt_strongExt (d := d) (binFieldTrunc k b hb)
    (2 ^ (2 * 3 ^ k - b)) (binFieldTrunc_fiber_card k b hb) μ k_ent hk
  have hY : (Fintype.card (Fin b → ZMod 2) : ℝ) = (2 : ℝ) ^ b := by
    simp [Fintype.card_fun, ZMod.card]
  have hF : (Fintype.card (BinField k) : ℝ) = (2 : ℝ) ^ (2 * 3 ^ k) := by
    rw [binField_card k]; push_cast; rfl
  rw [hY, hF] at h
  exact h

end ExplicitBinField

end Erdos78CZ16
end

section

open scoped BigOperators
open Finset Polynomial Erdos78CZ16

namespace LeafA

abbrev bfWidth (k : ℕ) : ℕ := 2 * 3 ^ k

lemma bfWidth_pos (k : ℕ) : 0 < bfWidth k := by
  dsimp [bfWidth]; positivity

lemma bfHalf_lt_bfWidth (k : ℕ) : 3 ^ k < bfWidth k := by
  have h : 0 < 3 ^ k := by positivity
  dsimp [bfWidth]
  omega

noncomputable def binFieldOfNat (k u : ℕ) : BinField k :=
  bitsToBinFieldEquiv k (fun i => if u.testBit i.val then 1 else 0)

def natOfBits {b : ℕ} (v : Fin b → ZMod 2) : ℕ :=
  ∑ i : Fin b, (v i).val * 2 ^ i.val

noncomputable def natOfBinField (k : ℕ) (z : BinField k) : ℕ :=
  natOfBits ((bitsToBinFieldEquiv k).symm z)

lemma natOfBits_lt {b : ℕ} (v : Fin b → ZMod 2) : natOfBits v < 2 ^ b := by
  induction b with
  | zero => simp [natOfBits]
  | succ b ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) < 2 ^ b := by
      simpa [natOfBits] using ih (fun i : Fin b => v i.castSucc)
    have h2 : (v (Fin.last b)).val ≤ 1 := by
      have := (v (Fin.last b)).val_lt
      omega
    have h3 : (v (Fin.last b)).val * 2 ^ b ≤ 2 ^ b := by
      simpa using Nat.mul_le_mul_right (2 ^ b) h2
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ']
    omega

lemma natOfBits_testBit {b : ℕ} (v : Fin b → ZMod 2) (j : ℕ) :
    (natOfBits v).testBit j = if h : j < b then decide ((v ⟨j, h⟩).val = 1) else false := by
  induction b generalizing j with
  | zero => simp [natOfBits]
  | succ b ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) < 2 ^ b :=
      natOfBits_lt (fun x : Fin b => v x.castSucc)
    have hbit_eq :
        (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b).testBit j =
        if j < b then (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val).testBit j
        else if j = b then decide ((v (Fin.last b)).val = 1) else false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hjb : j < b
      · rw [if_pos hjb]
        have hdvd : 2 ^ (j + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 hjb
        obtain ⟨q, hq⟩ := hdvd
        have hdiv :
            (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b) / 2 ^ j =
            (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j +
              (v (Fin.last b)).val * (2 * q) := by
          have : (v (Fin.last b)).val * 2 ^ b = ((v (Fin.last b)).val * (2 * q)) * 2 ^ j := by
            rw [hq, pow_succ]; ring
          rw [this, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
        have hmod : ((∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j +
            (v (Fin.last b)).val * (2 * q)) % 2 =
            ((∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j) % 2 := by
          have : (v (Fin.last b)).val * (2 * q) = 2 * ((v (Fin.last b)).val * q) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        rw [hmod]
      · rw [if_neg hjb]
        by_cases hjeq : j = b
        · rw [if_pos hjeq, hjeq]
          have hdiv :
              (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b) / 2 ^ b =
              (v (Fin.last b)).val := by
            rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
          rw [hdiv]
          have hvlt : (v (Fin.last b)).val < 2 := (v (Fin.last b)).val_lt
          interval_cases ((v (Fin.last b)).val) <;> rfl
        · rw [if_neg hjeq]
          have hgt : b + 1 ≤ j := by omega
          have hsum_lt : ∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b < 2 ^ j := by
            have hv1 : (v (Fin.last b)).val ≤ 1 := by have := (v (Fin.last b)).val_lt; omega
            have h1 : ∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b < 2 ^ (b + 1) := by
              rw [pow_succ']
              have : (v (Fin.last b)).val * 2 ^ b ≤ 2 ^ b := by simpa using Nat.mul_le_mul_right (2 ^ b) hv1
              omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hgt)
          rw [Nat.div_eq_of_lt hsum_lt]
          rfl
    rw [hbit_eq]
    by_cases hjb : j < b
    · rw [if_pos hjb, dif_pos (Nat.lt_succ_of_lt hjb)]
      have hih := ih (fun x : Fin b => v x.castSucc) j
      unfold natOfBits at hih
      rw [hih, dif_pos hjb]
      rfl
    · rw [if_neg hjb]
      by_cases hjeq : j = b
      · subst hjeq
        rw [if_pos rfl, dif_pos (Nat.lt_succ_self j)]
        rfl
      · rw [if_neg hjeq, dif_neg (by omega)]

lemma natOfBinField_lt (k : ℕ) (z : BinField k) : natOfBinField k z < 2 ^ bfWidth k :=
  natOfBits_lt _

lemma natOfBinField_testBit (k : ℕ) (z : BinField k) (j : ℕ) :
    (natOfBinField k z).testBit j =
      if h : j < bfWidth k then decide (((bitsToBinFieldEquiv k).symm z ⟨j, h⟩).val = 1) else false :=
  natOfBits_testBit _ j

lemma binFieldOfNat_natOfBinField (k : ℕ) (z : BinField k) :
    binFieldOfNat k (natOfBinField k z) = z := by
  unfold binFieldOfNat
  have hfun : (fun i : Fin (2 * 3 ^ k) => if (natOfBinField k z).testBit i.val then (1 : ZMod 2) else 0) =
      (bitsToBinFieldEquiv k).symm z := by
    funext i
    rw [natOfBinField_testBit k z i.val, dif_pos i.isLt]
    generalize (bitsToBinFieldEquiv k).symm z i = b
    fin_cases b <;> rfl
  rw [hfun, Equiv.apply_symm_apply]

lemma natOfBinField_binFieldOfNat (k u : ℕ) :
    natOfBinField k (binFieldOfNat k u) = u % 2 ^ bfWidth k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [natOfBinField_testBit, Nat.testBit_mod_two_pow]
  by_cases hj : j < bfWidth k
  · rw [dif_pos hj, decide_eq_true hj, Bool.true_and]
    unfold binFieldOfNat
    simp only [Equiv.symm_apply_apply]
    cases u.testBit j <;> rfl
  · rw [dif_neg hj, decide_eq_false hj, Bool.false_and]

lemma binFieldOfNat_mod (k u : ℕ) : binFieldOfNat k (u % 2 ^ bfWidth k) = binFieldOfNat k u := by
  unfold binFieldOfNat
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]

lemma binFieldOfNat_zero (k : ℕ) : binFieldOfNat k 0 = 0 := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp [bitsToPoly]

lemma binFieldOfNat_one (k : ℕ) : binFieldOfNat k 1 = 1 := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp only [Equiv.coe_fn_mk]
  have hpoly : bitsToPoly k (fun i : Fin (2 * 3 ^ k) => if (1 : ℕ).testBit i.val then (1 : ZMod 2) else 0) = 1 := by
    unfold bitsToPoly
    rw [Finset.sum_eq_single (⟨0, bfWidth_pos k⟩ : Fin (2 * 3 ^ k))]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have htb : (1 : ℕ).testBit i.val = false := by
        cases hval : i.val with
        | zero => exact absurd hval hne
        | succ m => simp [Nat.testBit_succ]
      simp [htb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hpoly]
  exact map_one _

def gf2Add (L u v : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, if u.testBit i ≠ v.testBit i then 2 ^ i else 0

lemma gf2Add_eq_natOfBits (L u v : ℕ) :
    gf2Add L u v =
      natOfBits (fun i : Fin L =>
        (if u.testBit i.val then (1 : ZMod 2) else 0) +
        (if v.testBit i.val then (1 : ZMod 2) else 0)) := by
  unfold gf2Add natOfBits
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  cases u.testBit i.val <;> cases v.testBit i.val <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

lemma gf2Add_lt (L u v : ℕ) : gf2Add L u v < 2 ^ L := by
  rw [gf2Add_eq_natOfBits]; exact natOfBits_lt _

lemma gf2Add_testBit (L u v j : ℕ) :
    (gf2Add L u v).testBit j = if j < L then xor (u.testBit j) (v.testBit j) else false := by
  rw [gf2Add_eq_natOfBits, natOfBits_testBit]
  by_cases hj : j < L
  · rw [dif_pos hj, if_pos hj]
    cases u.testBit j <;> cases v.testBit j <;> decide
  · rw [dif_neg hj, if_neg hj]

lemma binFieldOfNat_gf2Add (k u v : ℕ) :
    binFieldOfNat k (gf2Add (bfWidth k) u v) = binFieldOfNat k u + binFieldOfNat k v := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp only [Equiv.coe_fn_mk, ← map_add]
  congr 1
  unfold bitsToPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [gf2Add_testBit, if_pos i.isLt]
  cases u.testBit i.val <;> cases v.testBit i.val
  · simp
  · simp
  · simp
  · rw [← add_mul, ← map_add]
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

def gf2MulX (k u : ℕ) : ℕ :=
  let L := bfWidth k
  let M := 3 ^ k
  let s := (2 * (u % 2 ^ L)) % 2 ^ L
  if u.testBit (L - 1) then gf2Add L s (2 ^ M + 1) else s

lemma gf2MulX_lt (k u : ℕ) : gf2MulX k u < 2 ^ bfWidth k := by
  unfold gf2MulX
  dsimp only
  split_ifs
  · exact gf2Add_lt _ _ _
  · exact Nat.mod_lt _ (by positivity)

lemma binFieldOfNat_gf2MulX (k u : ℕ) :
    binFieldOfNat k (gf2MulX k u) =
      binFieldOfNat k u * Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X := by
  set L := bfWidth k
  set M := 3 ^ k
  have hL_pos : 0 < L := bfWidth_pos k
  have hML : M < L := bfHalf_lt_bfWidth k
  have hM_pos : 0 < M := by positivity
  let pU : Polynomial (ZMod 2) :=
    bitsToPoly k (fun i : Fin L => if u.testBit i.val then 1 else 0)
  let cTop : ZMod 2 := if u.testBit (L - 1) then 1 else 0
  let pRes : Polynomial (ZMod 2) :=
    bitsToPoly k (fun i : Fin L => if (gf2MulX k u).testBit i.val then 1 else 0)
  have hpoly_eq : pRes = pU * Polynomial.X - Polynomial.C cTop * explicitIrredPoly 2 k := by
    ext j
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hpUX_c : (pU * Polynomial.X).coeff j = if j = 0 then 0 else pU.coeff (j - 1) := by
      cases j with
      | zero => simp
      | succ m => simp [Polynomial.coeff_mul_X]
    rw [hpUX_c]
    have hpU_c : ∀ n, pU.coeff n = if h : n < L then (if u.testBit n then 1 else 0) else 0 := by
      intro n
      by_cases hn : n < L
      · rw [dif_pos hn]; exact bitsToPoly_coeff k _ ⟨n, hn⟩
      · rw [dif_neg hn]
        unfold pU bitsToPoly
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hi : i.val < L := i.isLt
        have hne : n ≠ i.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    have hpRes_c : ∀ n, pRes.coeff n = if n < L then (if (gf2MulX k u).testBit n then 1 else 0) else 0 := by
      intro n
      by_cases hn : n < L
      · rw [if_pos hn]; exact bitsToPoly_coeff k _ ⟨n, hn⟩
      · rw [if_neg hn]
        unfold pRes bitsToPoly
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hi : i.val < L := i.isLt
        have hne : n ≠ i.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    have hE_c : ∀ n, (explicitIrredPoly 2 k).coeff n =
        (if n = L then (1 : ZMod 2) else 0) + (if n = M then 1 else 0) + (if n = 0 then 1 else 0) := by
      intro n
      unfold explicitIrredPoly
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, L, bfWidth, M]
    have hs_tb : ∀ n, ((2 * (u % 2 ^ L)) % 2 ^ L).testBit n =
        if n < L then (if n = 0 then false else u.testBit (n - 1)) else false := by
      intro n
      rw [Nat.testBit_mod_two_pow]
      by_cases hn : n < L
      · rw [decide_eq_true hn, Bool.true_and, if_pos hn]
        cases n with
        | zero => simp [Nat.testBit_zero]
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 * (u % 2 ^ L)) / 2 ^ (m + 1) = (u % 2 ^ L) / 2 ^ m := by
            rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide)]
          rw [hdiv]
          have hm : m < L := by omega
          have htb : (u % 2 ^ L).testBit m = u.testBit m := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and]
          simpa [Nat.testBit_eq_decide_div_mod_eq] using htb
      · rw [decide_eq_false hn, Bool.false_and, if_neg hn]
    have h2M1_tb : ∀ n, (2 ^ M + 1).testBit n = (decide (n = M) || decide (n = 0)) := by
      intro n
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases n with
      | zero =>
        simp only [pow_zero, Nat.div_one, decide_true, Bool.or_true]
        have heven : 2 ∣ 2 ^ M := dvd_pow_self 2 (Nat.ne_of_gt hM_pos)
        obtain ⟨q, hq⟩ := heven
        rw [hq]; simp
      | succ m =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.or_false]
        by_cases hlt : m + 1 < M
        · have hne : m + 1 ≠ M := by omega
          rw [decide_eq_false hne]
          have hdvd : 2 ^ (m + 2) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hlt
          obtain ⟨q, hq⟩ := hdvd
          have hdiv : (2 ^ M + 1) / 2 ^ (m + 1) = 2 * q := by
            have h1 : 2 ^ M + 1 = 1 + (2 * q) * 2 ^ (m + 1) := by rw [hq, pow_succ]; ring
            rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
            have hlt1 : 1 < 2 ^ (m + 1) := by
              have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
              omega
            rw [Nat.div_eq_of_lt hlt1, zero_add]
          rw [hdiv]; simp
        · by_cases heq : m + 1 = M
          · rw [heq]; simp only [decide_true]
            have h1 : 2 ^ M + 1 = 1 + 1 * 2 ^ M := by ring
            rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
            have hlt1 : 1 < 2 ^ M := by
              have : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.ne_of_gt hM_pos) 2
              omega
            rw [Nat.div_eq_of_lt hlt1, zero_add]; decide
          · rw [decide_eq_false heq]
            have hgt : M + 1 ≤ m + 1 := by omega
            have hlt2 : 2 ^ M + 1 < 2 ^ (m + 1) := by
              have h2M : 2 ^ M + 1 < 2 ^ (M + 1) := by
                rw [pow_succ']
                have : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.ne_of_gt hM_pos) 2
                omega
              exact lt_of_lt_of_le h2M (Nat.pow_le_pow_right (by decide) hgt)
            rw [Nat.div_eq_of_lt hlt2]; decide
    rw [hpRes_c, hE_c]
    by_cases hjL : j < L
    · rw [if_pos hjL]
      have hj_ne_L : j ≠ L := by omega
      rw [if_neg hj_ne_L, zero_add]
      unfold gf2MulX
      change (if (if u.testBit (L - 1) then gf2Add L ((2 * (u % 2 ^ L)) % 2 ^ L) (2 ^ M + 1)
          else (2 * (u % 2 ^ L)) % 2 ^ L).testBit j then (1 : ZMod 2) else 0) = _
      cases ht : u.testBit (L - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, hs_tb, hjL, cTop, ht, zero_mul, sub_zero]
        cases j with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hpU_c]
          have hm : m < L := by omega
          rw [dif_pos hm]
      · simp only [↓reduceIte, gf2Add_testBit, hjL, hs_tb, h2M1_tb, cTop, ht, one_mul]
        cases j with
        | zero =>
          have h0neM : (0 : ℕ) ≠ M := by omega
          simp [h0neM]
        | succ m =>
          have hm : m < L := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, decide_false, Bool.or_false,
            hpU_c, dif_pos hm]
          by_cases hmM : m + 1 = M
          · simp [hmM]
            cases u.testBit m <;> decide
          · simp [hmM]
    · rw [if_neg hjL]
      by_cases hj_eq : j = L
      · subst hj_eq
        have hj0 : L ≠ 0 := by omega
        have hjM : L ≠ M := by omega
        have hprev : L - 1 < L := by omega
        simp only [hj0, hjM, ↓reduceIte, add_zero, hpU_c, dif_pos hprev, cTop]
        cases u.testBit (L - 1) <;> decide
      · have hjgt : L < j := by omega
        have hj0 : j ≠ 0 := by omega
        have hjM : j ≠ M := by omega
        have hprev_ge : ¬ (j - 1 < L) := by omega
        simp [hpU_c, hprev_ge, hj_eq, hjM, hj0]
  change Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) pRes =
    Ideal.Quotient.mk _ pU * Ideal.Quotient.mk _ Polynomial.X
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-Polynomial.C cTop, ?_⟩
  rw [hpoly_eq]
  ring

def gf2MulStep (k v : ℕ) (i state : ℕ) : ℕ :=
  let L := bfWidth k
  let acc := state % 2 ^ L
  let cur := state / 2 ^ L
  let acc' := if v.testBit i then gf2Add L acc cur else acc
  let cur' := gf2MulX k cur
  acc' + 2 ^ L * cur'

def gf2MulLoop (k u v : ℕ) : ℕ → ℕ
  | 0 => 0 + 2 ^ bfWidth k * (u % 2 ^ bfWidth k)
  | i + 1 => gf2MulStep k v i (gf2MulLoop k u v i)

def gf2Mul (k u v : ℕ) : ℕ :=
  (gf2MulLoop k u v (bfWidth k)) % 2 ^ bfWidth k

lemma gf2Mul_lt (k u v : ℕ) : gf2Mul k u v < 2 ^ bfWidth k :=
  Nat.mod_lt _ (by positivity)

lemma gf2MulLoop_spec (k u v : ℕ) :
    ∀ n ≤ bfWidth k,
      let st := gf2MulLoop k u v n
      let acc := st % 2 ^ bfWidth k
      let cur := st / 2 ^ bfWidth k
      cur < 2 ^ bfWidth k ∧
      binFieldOfNat k cur =
        binFieldOfNat k u * (Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X) ^ n ∧
      binFieldOfNat k acc =
        binFieldOfNat k u *
          Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _))
            (∑ i ∈ Finset.range n, Polynomial.C (if v.testBit i then (1 : ZMod 2) else 0) * Polynomial.X ^ i) := by
  intro n hn
  set L := bfWidth k
  set Xbar : BinField k := Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X
  induction n with
  | zero =>
    dsimp only [gf2MulLoop]
    rw [zero_add, Nat.mul_mod_right, Nat.mul_div_right _ (by positivity)]
    refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [pow_zero, mul_one, binFieldOfNat_mod]
    · simp [binFieldOfNat_zero]
  | succ n ih =>
    obtain ⟨hcur_lt, hcur_eq, hacc_eq⟩ := ih (Nat.le_of_succ_le hn)
    dsimp only [gf2MulLoop, gf2MulStep]
    set st := gf2MulLoop k u v n
    set acc := st % 2 ^ L
    set cur := st / 2 ^ L
    set acc' := if v.testBit n then gf2Add L acc cur else acc
    set cur' := gf2MulX k cur
    have hacc'_lt : acc' < 2 ^ L := by
      dsimp only [acc']
      split_ifs
      · exact gf2Add_lt _ _ _
      · exact Nat.mod_lt _ (by positivity)
    have hmod : (acc' + 2 ^ L * cur') % 2 ^ L = acc' := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hacc'_lt]
    have hdiv : (acc' + 2 ^ L * cur') / 2 ^ L = cur' := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hacc'_lt, zero_add]
    rw [hmod, hdiv]
    refine ⟨gf2MulX_lt k cur, ?_, ?_⟩
    · rw [binFieldOfNat_gf2MulX, hcur_eq, pow_succ, mul_assoc]
    · rw [Finset.sum_range_succ, map_add, mul_add, ← hacc_eq]
      dsimp only [acc']
      cases ht : v.testBit n
      · simp
      · simp only [↓reduceIte, map_one, one_mul, map_pow]
        rw [binFieldOfNat_gf2Add, hcur_eq]

lemma binFieldOfNat_gf2Mul (k u v : ℕ) :
    binFieldOfNat k (gf2Mul k u v) = binFieldOfNat k u * binFieldOfNat k v := by
  have ⟨_, _, hacc⟩ := gf2MulLoop_spec k u v (bfWidth k) le_rfl
  unfold gf2Mul
  rw [hacc]
  congr 1
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (bitsToPoly k _)
  congr 1
  unfold bitsToPoly
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (if v.testBit i then (1 : ZMod 2) else 0) * Polynomial.X ^ i)]

def gf2PolyEvalLoop (k d x r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let L := bfWidth k
    let acc := gf2PolyEvalLoop k d x r j
    let coeff := (x / 2 ^ ((d - j) * L)) % 2 ^ L
    gf2Add L (gf2Mul k acc r) coeff

def gf2PolyEval (k d x r : ℕ) : ℕ :=
  gf2PolyEvalLoop k d x r (d + 1)

lemma gf2PolyEval_lt (k d x r : ℕ) : gf2PolyEval k d x r < 2 ^ bfWidth k :=
  gf2Add_lt _ _ _

lemma binFieldOfNat_gf2PolyEval (k d x r : ℕ) :
    binFieldOfNat k (gf2PolyEval k d x r) =
      fieldPolyEval (fun i : Fin (d + 1) => binFieldOfNat k ((x / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))
        (binFieldOfNat k r) := by
  set L := bfWidth k
  set c : ℕ → BinField k := fun i => binFieldOfNat k ((x / 2 ^ (i * L)) % 2 ^ L)
  set R : BinField k := binFieldOfNat k r
  have hloop : ∀ j ≤ d + 1,
      binFieldOfNat k (gf2PolyEvalLoop k d x r j) =
        ∑ t ∈ Finset.range j, c (d + 1 - j + t) * R ^ t := by
    intro j hj
    induction j with
    | zero => simp [gf2PolyEvalLoop, binFieldOfNat_zero]
    | succ j ih =>
      dsimp only [gf2PolyEvalLoop]
      rw [binFieldOfNat_gf2Add, binFieldOfNat_gf2Mul, ih (Nat.le_of_succ_le hj)]
      rw [Finset.sum_mul, Finset.sum_range_succ']
      have h0 : d + 1 - (j + 1) + 0 = d - j := by omega
      rw [h0, pow_zero, mul_one]
      refine congrArg (· + c (d - j)) (Finset.sum_congr rfl (fun t _ => ?_))
      have ht : d + 1 - j + t = d + 1 - (j + 1) + (t + 1) := by omega
      rw [ht, pow_succ, mul_assoc]
  unfold gf2PolyEval fieldPolyEval
  rw [hloop (d + 1) le_rfl]
  simp only [Nat.sub_self, zero_add]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => c i * R ^ i) (d + 1)).symm

def gf2TruncExt (k d m_out r a b y : ℕ) : ℕ :=
  (gf2Add (bfWidth k) (gf2Mul k a (gf2PolyEval k d y r)) b) % 2 ^ m_out

lemma gf2TruncExt_lt (k d m_out r a b y : ℕ) : gf2TruncExt k d m_out r a b y < 2 ^ m_out :=
  Nat.mod_lt _ (by positivity)

lemma gf2TruncExt_eq_natOfBits (k d m_out : ℕ) (hm : m_out ≤ bfWidth k) (r a b y : ℕ) :
    gf2TruncExt k d m_out r a b y =
      natOfBits (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k m_out hm)
        (binFieldOfNat k r, (binFieldOfNat k a, binFieldOfNat k b))
        (fun i => binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))) := by
  unfold gf2TruncExt fieldTruncPolyAffineExt binFieldTrunc
  set z := gf2Add (bfWidth k) (gf2Mul k a (gf2PolyEval k d y r)) b
  have hz_eq : binFieldOfNat k a *
      fieldPolyEval (fun i : Fin (d + 1) => binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))
        (binFieldOfNat k r) + binFieldOfNat k b = binFieldOfNat k z := by
    rw [← binFieldOfNat_gf2PolyEval, ← binFieldOfNat_gf2Mul, ← binFieldOfNat_gf2Add]
  rw [hz_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, natOfBits_testBit]
  by_cases hj : j < m_out
  · rw [decide_eq_true hj, Bool.true_and, dif_pos hj]
    unfold binFieldOfNat
    simp only [Equiv.symm_apply_apply]
    cases z.testBit j <;> rfl
  · rw [decide_eq_false hj, Bool.false_and, dif_neg hj]

end LeafA
end

section

open scoped BigOperators
open Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16

namespace LeafA

section GenericRuns

variable [CohenPTToolkit] {X A : Type} [BitstringEncoding A] {e : X → A}

lemma runs_pow3 {k : X → ℕ} (hk : Runs e k)
    (hle : ∀ x, k x ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => 3 ^ k x) :=
  (Runs.const 3).pow hk hle (fun x => by
    have h1 : 2 ^ 2 ≤ 2 ^ len (e x) := Nat.pow_le_pow_right (by decide) (hlen2 x)
    omega)

lemma runs_bfWidth {k : X → ℕ} (hk : Runs e k)
    (hle : ∀ x, k x ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => bfWidth (k x)) :=
  (Runs.const 2).mul (runs_pow3 hk hle hlen2)

lemma runs_natLog3 {m : X → ℕ} (hm : Runs e m)
    (hle : ∀ x, m x + 1 ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => Nat.log 3 (m x)) := by
  let N : X → ℕ := fun x => m x + 1
  have hN : Runs e N := hm.add (Runs.const 1)
  have hv : ∀ x, Nat.log 3 (m x) ≤ N x := by
    intro x
    have h1 : Nat.log 3 (m x) ≤ m x := Nat.log_le_self 3 (m x)
    dsimp only [N]; omega
  have hpow : Runs (index e N) (fun t => 3 ^ (t.2.val + 1)) := by
    refine runs_pow3 (ix.add (Runs.const 1)) ?_ ?_
    · intro t
      have h1 : t.2.val < m t.1 + 1 := t.2.isLt
      have h2 := hle t.1
      have h3 := indlen e N t
      omega
    · intro t
      exact (hlen2 t.1).trans (indlen e N t)
  have hg : Runs (index e N) (fun t => decide (m t.1 < 3 ^ (t.2.val + 1))) :=
    (hm.weaken N).lt hpow
  refine Runs.find (g := fun x i => m x < 3 ^ (i + 1)) hN hle hv hg ?_
  intro x i _ hi
  constructor
  · intro hlt
    by_contra hne
    have hlt' : i + 1 ≤ Nat.log 3 (m x) := by omega
    have hm_pos : m x ≠ 0 := by
      intro hz; rw [hz, Nat.log_zero_right] at hlt'; omega
    have h1 : 3 ^ (i + 1) ≤ 3 ^ Nat.log 3 (m x) := Nat.pow_le_pow_right (by decide) hlt'
    have h2 : 3 ^ Nat.log 3 (m x) ≤ m x := Nat.pow_log_le_self 3 hm_pos
    omega
  · intro heq
    rw [← heq]
    by_cases hm0 : m x = 0
    · rw [hm0, Nat.log_zero_right]; decide
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) (m x)

lemma runs_gf2Add {L u v : X → ℕ}
    (hL : Runs e L) (hu : Runs e u) (hv : Runs e v)
    (hL_le : ∀ x, L x ≤ len (e x)) (hlen1 : ∀ x, 0 < len (e x)) :
    Runs e (fun x => gf2Add (L x) (u x) (v x)) := by
  unfold gf2Add
  have hbitU : Runs (index e L) (fun t => (u t.1).testBit t.2.val) := (hu.weaken L).bit ix
  have hbitV : Runs (index e L) (fun t => (v t.1).testBit t.2.val) := (hv.weaken L).bit ix
  have hneq : Runs (index e L) (fun t => decide ((u t.1).testBit t.2.val ≠ (v t.1).testBit t.2.val)) :=
    (hbitU.bin (fun a b => xor a b) hbitV).eqv (fun t => by
      cases (u t.1).testBit t.2.val <;> cases (v t.1).testBit t.2.val <;> decide)
  have hpow2 : Runs (index e L) (fun t => 2 ^ t.2.val) :=
    Runs.two ix
      (fun t => le_trans (le_of_lt t.2.isLt) ((hL_le t.1).trans (indlen e L t)))
      (fun t => lt_of_lt_of_le (hlen1 t.1) (indlen e L t))
  have hterm : Runs (index e L) (fun t => if (u t.1).testBit t.2.val ≠ (v t.1).testBit t.2.val then 2 ^ t.2.val else 0) :=
    (hneq.branch hpow2 (Runs.const 0)).eqv (fun t => by simp only [decide_eq_true_eq])
  refine Runs.sum hL hL_le hterm ?_
  intro x i hi
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (le_trans (le_of_lt hi) (hL_le x))
  · exact Nat.zero_le _

lemma runs_gf2MulX {k u : X → ℕ}
    (hk : Runs e k) (hu : Runs e u)
    (hL_le : ∀ x, bfWidth (k x) ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => gf2MulX (k x) (u x)) := by
  have hk_le : ∀ x, k x ≤ len (e x) := fun x => by
    have h1 : k x < 3 ^ k x := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k x < bfWidth (k x) := bfHalf_lt_bfWidth (k x)
    have h3 := hL_le x
    omega
  have hM_le : ∀ x, 3 ^ k x ≤ len (e x) := fun x =>
    le_trans (le_of_lt (bfHalf_lt_bfWidth (k x))) (hL_le x)
  have hlen1 : ∀ x, 0 < len (e x) := fun x => by have := hlen2 x; omega
  have hL : Runs e (fun x => bfWidth (k x)) := runs_bfWidth hk hk_le hlen2
  have hM : Runs e (fun x => 3 ^ k x) := runs_pow3 hk hk_le hlen2
  have h2L : Runs e (fun x => 2 ^ bfWidth (k x)) := Runs.two hL hL_le hlen1
  have h2M : Runs e (fun x => 2 ^ (3 ^ k x)) := Runs.two hM hM_le hlen1
  have hs : Runs e (fun x => (2 * (u x % 2 ^ bfWidth (k x))) % 2 ^ bfWidth (k x)) :=
    ((Runs.const 2).mul (hu.mod h2L)).mod h2L
  have hcond : Runs e (fun x => (u x).testBit (bfWidth (k x) - 1)) :=
    hu.bit (hL.sub (Runs.const 1))
  have hadd : Runs e (fun x => gf2Add (bfWidth (k x)) ((2 * (u x % 2 ^ bfWidth (k x))) % 2 ^ bfWidth (k x)) (2 ^ (3 ^ k x) + 1)) :=
    runs_gf2Add hL hs (h2M.add (Runs.const 1)) hL_le hlen1
  exact (hcond.branch hadd hs).eqv (fun x => by rfl)

lemma runs_gf2Mul {k u v : X → ℕ}
    (hk : Runs e k) (hu : Runs e u) (hv : Runs e v)
    (hL_le : ∀ x, bfWidth (k x) ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => gf2Mul (k x) (u x) (v x)) := by
  have hk_le : ∀ x, k x ≤ len (e x) := fun x => by
    have h1 : k x < 3 ^ k x := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k x < bfWidth (k x) := bfHalf_lt_bfWidth (k x)
    have h3 := hL_le x
    omega
  have hlen1 : ∀ x, 0 < len (e x) := fun x => by have := hlen2 x; omega
  have hL : Runs e (fun x => bfWidth (k x)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun x => 2 ^ bfWidth (k x)) := Runs.two hL hL_le hlen1
  let Lfn : X → ℕ := fun x => bfWidth (k x)
  let f : X → ℕ → ℕ := fun x i => gf2MulLoop (k x) (u x) (v x) i
  have hloop : Runs e (fun x => f x (Lfn x)) := by
    refine Runs.loop (f := f) hL hL_le ?_ ?_ ?_
    · exact ((Runs.const 0).add (h2L.mul (hu.mod h2L))).eqv (fun x => by rfl)
    · have hkU : Runs (extend e Lfn f) (fun t => k t.1) := hk.up Lfn f
      have hvU : Runs (extend e Lfn f) (fun t => v t.1) := hv.up Lfn f
      have hLU : Runs (extend e Lfn f) (fun t => bfWidth (k t.1)) := hL.up Lfn f
      have h2LU : Runs (extend e Lfn f) (fun t => 2 ^ bfWidth (k t.1)) := h2L.up Lfn f
      have hL_leU : ∀ t : Domain Lfn, bfWidth (k t.1) ≤ len (extend e Lfn f t) :=
        fun t => (hL_le t.1).trans (extlen e Lfn f t)
      have hlen1U : ∀ t : Domain Lfn, 0 < len (extend e Lfn f t) :=
        fun t => lt_of_lt_of_le (hlen1 t.1) (extlen e Lfn f t)
      have hlen2U : ∀ t : Domain Lfn, 2 ≤ len (extend e Lfn f t) :=
        fun t => (hlen2 t.1).trans (extlen e Lfn f t)
      have hst : Runs (extend e Lfn f) (fun t => f t.1 t.2.val) := acc
      have hacc : Runs (extend e Lfn f) (fun t => f t.1 t.2.val % 2 ^ bfWidth (k t.1)) := hst.mod h2LU
      have hcur : Runs (extend e Lfn f) (fun t => f t.1 t.2.val / 2 ^ bfWidth (k t.1)) := hst.div h2LU
      have hbit : Runs (extend e Lfn f) (fun t => (v t.1).testBit t.2.val) := hvU.bit axis
      have hacc' : Runs (extend e Lfn f) (fun t =>
          if (v t.1).testBit t.2.val then gf2Add (bfWidth (k t.1)) (f t.1 t.2.val % 2 ^ bfWidth (k t.1))
            (f t.1 t.2.val / 2 ^ bfWidth (k t.1))
          else f t.1 t.2.val % 2 ^ bfWidth (k t.1)) :=
        hbit.branch (runs_gf2Add hLU hacc hcur hL_leU hlen1U) hacc
      have hcur' : Runs (extend e Lfn f) (fun t => gf2MulX (k t.1) (f t.1 t.2.val / 2 ^ bfWidth (k t.1))) :=
        runs_gf2MulX hkU hcur hL_leU hlen2U
      exact (hacc'.add (h2LU.mul hcur')).eqv (fun t => by rfl)
    · intro x i hi
      dsimp only [f, gf2MulLoop, gf2MulStep]
      set L := bfWidth (k x)
      set st := gf2MulLoop (k x) (u x) (v x) i
      set acc' := if (v x).testBit i then gf2Add L (st % 2 ^ L) (st / 2 ^ L) else st % 2 ^ L
      set cur' := gf2MulX (k x) (st / 2 ^ L)
      have hacc'_lt : acc' < 2 ^ L := by
        dsimp only [acc']
        split_ifs
        · exact gf2Add_lt _ _ _
        · exact Nat.mod_lt _ (by positivity)
      have hcur'_lt : cur' < 2 ^ L := gf2MulX_lt (k x) _
      have h1 : acc' + 2 ^ L * cur' < 2 ^ (2 * L) := by
        have hmul : 2 ^ L * (cur' + 1) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_left _ hcur'_lt
        rw [mul_add, mul_one, ← pow_add, ← two_mul] at hmul
        omega
      have h2 : 2 ^ (2 * L) ≤ 2 ^ (2 * len (e x)) :=
        Nat.pow_le_pow_right (by decide) (by have := hL_le x; omega)
      exact lt_of_lt_of_le h1 (h2.trans_lt (bound_two (len (e x))) |>.le)
  exact (hloop.mod h2L).eqv (fun x => by rfl)

lemma runs_gf2PolyEval {k d x r : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hx : Runs e x) (hr : Runs e r)
    (hd_le : ∀ s, d s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d s * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2PolyEval (k s) (d s) (x s) (r s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun s => 2 ^ bfWidth (k s)) := Runs.two hL hL_le hlen1
  let N : X → ℕ := fun s => d s + 1
  let f : X → ℕ → ℕ := fun s j => gf2PolyEvalLoop (k s) (d s) (x s) (r s) j
  have hN : Runs e N := hd.add (Runs.const 1)
  refine (Runs.loop (f := f) hN hd_le ?_ ?_ ?_).eqv (fun s => by rfl)
  · exact (Runs.const 0).eqv (fun s => by rfl)
  · have hkU : Runs (extend e N f) (fun t => k t.1) := hk.up N f
    have hdU : Runs (extend e N f) (fun t => d t.1) := hd.up N f
    have hxU : Runs (extend e N f) (fun t => x t.1) := hx.up N f
    have hrU : Runs (extend e N f) (fun t => r t.1) := hr.up N f
    have hLU : Runs (extend e N f) (fun t => bfWidth (k t.1)) := hL.up N f
    have h2LU : Runs (extend e N f) (fun t => 2 ^ bfWidth (k t.1)) := h2L.up N f
    have hL_leU : ∀ t : Domain N, bfWidth (k t.1) ≤ len (extend e N f t) :=
      fun t => (hL_le t.1).trans (extlen e N f t)
    have hlen1U : ∀ t : Domain N, 0 < len (extend e N f t) :=
      fun t => lt_of_lt_of_le (hlen1 t.1) (extlen e N f t)
    have hlen2U : ∀ t : Domain N, 2 ≤ len (extend e N f t) :=
      fun t => (hlen2 t.1).trans (extlen e N f t)
    have hexp : Runs (extend e N f) (fun t => (d t.1 - t.2.val) * bfWidth (k t.1)) :=
      (hdU.sub axis).mul hLU
    have hexp_le : ∀ t : Domain N, (d t.1 - t.2.val) * bfWidth (k t.1) ≤ len (extend e N f t) := by
      intro t
      have h1 : (d t.1 - t.2.val) * bfWidth (k t.1) ≤ d t.1 * bfWidth (k t.1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact (h1.trans (hdL_le t.1)).trans (extlen e N f t)
    have h2exp : Runs (extend e N f) (fun t => 2 ^ ((d t.1 - t.2.val) * bfWidth (k t.1))) :=
      Runs.two hexp hexp_le hlen1U
    have hcoeff : Runs (extend e N f) (fun t => (x t.1 / 2 ^ ((d t.1 - t.2.val) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)) :=
      (hxU.div h2exp).mod h2LU
    have hmul : Runs (extend e N f) (fun t => gf2Mul (k t.1) (f t.1 t.2.val) (r t.1)) :=
      runs_gf2Mul hkU acc hrU hL_leU hlen2U
    exact (runs_gf2Add hLU hmul hcoeff hL_leU hlen1U).eqv (fun t => by rfl)
  · intro s j _
    have h1 : f s (j + 1) < 2 ^ bfWidth (k s) := gf2Add_lt _ _ _
    have h2 : 2 ^ bfWidth (k s) ≤ 2 ^ (2 * len (e s)) :=
      Nat.pow_le_pow_right (by decide) (by have := hL_le s; omega)
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 (bound_two (len (e s)))))

lemma runs_gf2TruncExt {k d m r a b y : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hm : Runs e m)
    (hr : Runs e r) (ha : Runs e a) (hb : Runs e b) (hy : Runs e y)
    (hd_le : ∀ s, d s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d s * bfWidth (k s) ≤ len (e s))
    (hm_le : ∀ s, m s ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2TruncExt (k s) (d s) (m s) (r s) (a s) (b s) (y s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have hpe := runs_gf2PolyEval hk hd hy hr hd_le hL_le hdL_le hlen2
  have hmul := runs_gf2Mul hk ha hpe hL_le hlen2
  have hadd := runs_gf2Add hL hmul hb hL_le hlen1
  have h2m : Runs e (fun s => 2 ^ m s) := Runs.two hm hm_le hlen1
  exact (hadd.mod h2m).eqv (fun s => by rfl)

end GenericRuns

end LeafA
end

end Mod_BinField

section Mod_CGLCore

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section ConditionalMinEntropy

variable {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]

noncomputable def marginalProb (μ : FinDist α) (g : α → γ) (w : γ) : ℝ :=
  ∑ x : α with g x = w, μ.prob x

omit [Fintype γ] in
lemma marginalProb_nonneg (μ : FinDist α) (g : α → γ) (w : γ) :
    0 ≤ marginalProb μ g w :=
  Finset.sum_nonneg (fun x _ => μ.nonneg x)

lemma sum_marginalProb (μ : FinDist α) (g : α → γ) :
    ∑ w : γ, marginalProb μ g w = 1 := by
  unfold marginalProb
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _) (f := μ.prob), μ.sum_eq_one]

noncomputable def condDist (μ : FinDist α) (g : α → γ) (w : γ)
    (hw : 0 < marginalProb μ g w) : FinDist α where
  prob x := if g x = w then μ.prob x / marginalProb μ g w else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (μ.nonneg x) hw.le
    · exact le_rfl
  sum_eq_one := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hw.ne'

lemma law_of_total_prob (μ : FinDist α) (g : α → γ) (E : α → Prop) [DecidablePred E] :
    μ.event E = ∑ w : γ,
      if hw : 0 < marginalProb μ g w then
        marginalProb μ g w * (condDist μ g w hw).event E
      else 0 := by
  have hterm : ∀ w : γ,
      (if hw : 0 < marginalProb μ g w then
        marginalProb μ g w * (condDist μ g w hw).event E
      else 0) = ∑ x : α with g x = w, if E x then μ.prob x else 0 := by
    intro w
    split_ifs with hw
    · unfold FinDist.event condDist
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hgx : g x = w <;> by_cases hEx : E x <;> simp [hgx, hEx]
      exact mul_div_cancel₀ (μ.prob x) hw.ne'
    · have hzero : marginalProb μ g w = 0 :=
        le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
      have hall : ∀ x ∈ Finset.univ.filter (fun x : α => g x = w), μ.prob x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μ.nonneg x)).mp hzero
      symm
      refine Finset.sum_eq_zero (fun x hx => ?_)
      by_cases hEx : E x <;> simp [hEx, hall x hx]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _) (f := fun x => if E x then μ.prob x else 0)]
  unfold FinDist.event
  rw [Finset.sum_filter]

theorem minEntropy_chain_rule (μ : FinDist α) (g : α → γ) (k δ : ℝ)
    (hk : μ.HasMinEntropy k) (hδ : 0 < δ) :
    (∑ w : γ with marginalProb μ g w < δ, marginalProb μ g w ≤ (Fintype.card γ : ℝ) * δ) ∧
    (∀ (w : γ) (hw : δ ≤ marginalProb μ g w),
      ∀ x : α, (condDist μ g w (lt_of_lt_of_le hδ hw)).prob x ≤ (2 : ℝ) ^ (-k) / δ) := by
  constructor
  · calc
      ∑ w : γ with marginalProb μ g w < δ, marginalProb μ g w
        ≤ ∑ w : γ with marginalProb μ g w < δ, δ :=
          Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2.le)
      _ = ((Finset.univ.filter (fun w : γ => marginalProb μ g w < δ)).card : ℝ) * δ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card γ : ℝ) * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ.le
          exact_mod_cast Finset.card_le_univ _
  · intro w hw x
    unfold condDist
    dsimp only
    split_ifs
    · calc
        μ.prob x / marginalProb μ g w
          ≤ (2 : ℝ) ^ (-k) / marginalProb μ g w :=
            div_le_div_of_nonneg_right (hk x) (lt_of_lt_of_le hδ hw).le
        _ ≤ (2 : ℝ) ^ (-k) / δ :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) hδ hw
    · exact div_nonneg (Real.rpow_nonneg (by norm_num) _) hδ.le

end ConditionalMinEntropy

end Erdos78CZ16
namespace Erdos78CZ16

section CondStrongExtraction

variable {Seed α β γ : Type*} [Fintype Seed] [Fintype α] [Fintype β] [Fintype γ]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β] [DecidableEq γ]

lemma tvd_le_one {τ : Type*} [Fintype τ] (μ ν : FinDist τ) :
    FinDist.tvd μ ν ≤ 1 := by
  unfold FinDist.tvd
  have hpt : ∀ x : τ, |μ.prob x - ν.prob x| ≤ μ.prob x + ν.prob x := by
    intro x
    have h1 := μ.nonneg x
    have h2 := ν.nonneg x
    rw [abs_le]
    constructor <;> linarith
  calc
    (1 / 2 : ℝ) * ∑ x : τ, |μ.prob x - ν.prob x|
      ≤ (1 / 2 : ℝ) * ∑ x : τ, (μ.prob x + ν.prob x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt x)) (by norm_num)
    _ = (1 / 2 : ℝ) * (∑ x : τ, μ.prob x + ∑ x : τ, ν.prob x) := by
        rw [Finset.sum_add_distrib]
    _ = 1 := by rw [μ.sum_eq_one, ν.sum_eq_one]; norm_num

noncomputable def leakedExtDist (μ : FinDist α) (g : α → γ) (Ext : Seed → α → β) :
    FinDist (γ × Seed × β) :=
  ((FinDist.univUniform (α := Seed)).prod μ).map (fun p => (g p.2, p.1, Ext p.1 p.2))

noncomputable def leakedIdealDist (μ : FinDist α) (g : α → γ) :
    FinDist (γ × Seed × β) :=
  (μ.map g).prod (FinDist.univUniform (α := Seed × β))

omit [Nonempty β] in
lemma leakedExtDist_prob (μ : FinDist α) (g : α → γ) (Ext : Seed → α → β)
    (w : γ) (s : Seed) (y : β) :
    (leakedExtDist μ g Ext).prob (w, s, y) =
      if hw : 0 < marginalProb μ g w then
        marginalProb μ g w * (strongExtDist (condDist μ g w hw) Ext).prob (s, y)
      else 0 := by
  have hlhs : (leakedExtDist μ g Ext).prob (w, s, y) =
      ((1 : ℝ) / Fintype.card Seed) * ∑ x : α with g x = w ∧ Ext s x = y, μ.prob x := by
    unfold leakedExtDist FinDist.map FinDist.prod FinDist.univUniform
    dsimp only
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h1 : g x = w <;> by_cases h2 : Ext s x = y <;> simp [h1, h2]
    · intro s' _ hs'
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [hs']
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  rw [hlhs]
  split_ifs with hw
  · rw [strongExtDist_prob]
    unfold condDist
    dsimp only
    rw [Finset.sum_filter, Finset.sum_filter]
    have hmul : marginalProb μ g w * (((1 : ℝ) / Fintype.card Seed) *
        ∑ x : α, if Ext s x = y then if g x = w then μ.prob x / marginalProb μ g w else 0 else 0) =
        ((1 : ℝ) / Fintype.card Seed) *
        ∑ x : α, marginalProb μ g w *
          (if Ext s x = y then if g x = w then μ.prob x / marginalProb μ g w else 0 else 0) := by
      rw [← mul_assoc, mul_comm (marginalProb μ g w), mul_assoc, Finset.mul_sum]
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h1 : g x = w <;> by_cases h2 : Ext s x = y <;> simp [h1, h2]
    exact (mul_div_cancel₀ (μ.prob x) hw.ne').symm
  · have hzero : marginalProb μ g w = 0 :=
      le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
    have hall : ∀ x ∈ Finset.univ.filter (fun x : α => g x = w), μ.prob x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μ.nonneg x)).mp hzero
    have hsum0 : ∑ x : α with g x = w ∧ Ext s x = y, μ.prob x = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      exact hall x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩)
    rw [hsum0, mul_zero]

omit [DecidableEq Seed] [DecidableEq β] in
lemma leakedIdealDist_prob (μ : FinDist α) (g : α → γ) (w : γ) (s : Seed) (y : β) :
    (leakedIdealDist μ g).prob (w, s, y) =
      marginalProb μ g w * (FinDist.univUniform (α := Seed × β)).prob (s, y) := by
  unfold leakedIdealDist FinDist.prod FinDist.map marginalProb
  rfl

theorem cond_strongExt_tvd (μ : FinDist α) (g : α → γ) (Ext : Seed → α → β)
    (k k' δ ε : ℝ)
    (hk : μ.HasMinEntropy k)
    (hδ : 0 < δ)
    (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-k) / δ ≤ (2 : ℝ) ^ (-k'))
    (hExt : IsStrongSeededExt Ext k' ε) :
    FinDist.tvd (leakedExtDist μ g Ext) (leakedIdealDist μ g) ≤
      (Fintype.card γ : ℝ) * δ + ε := by
  have hfiber : FinDist.tvd (leakedExtDist μ g Ext) (leakedIdealDist μ g) =
      ∑ w : γ,
        if hw : 0 < marginalProb μ g w then
          marginalProb μ g w *
            FinDist.tvd (strongExtDist (condDist μ g w hw) Ext) FinDist.univUniform
        else 0 := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs with hw
    · rw [← mul_assoc, mul_comm (marginalProb μ g w), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rcases p with ⟨s, y⟩
      rw [leakedExtDist_prob, dif_pos hw, leakedIdealDist_prob, ← mul_sub, abs_mul,
        abs_of_nonneg hw.le]
    · have hzero : marginalProb μ g w = 0 :=
        le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
      have hrow0 : ∑ p : Seed × β,
          |(leakedExtDist μ g Ext).prob (w, p) - (leakedIdealDist μ g).prob (w, p)| = 0 := by
        refine Finset.sum_eq_zero (fun ⟨s, y⟩ _ => ?_)
        rw [leakedExtDist_prob, dif_neg hw, leakedIdealDist_prob, hzero, zero_mul, sub_self, abs_zero]
      rw [hrow0, mul_zero]
  rw [hfiber]
  obtain ⟨hbad_mass, hgood_ent⟩ := minEntropy_chain_rule μ g k δ hk hδ
  have hpt : ∀ w : γ,
      (if hw : 0 < marginalProb μ g w then
          marginalProb μ g w *
            FinDist.tvd (strongExtDist (condDist μ g w hw) Ext) FinDist.univUniform
        else 0) ≤
      (if marginalProb μ g w < δ then marginalProb μ g w else 0) +
      marginalProb μ g w * ε := by
    intro w
    split_ifs with hw hlt
    · have h1 := tvd_le_one (strongExtDist (condDist μ g w hw) Ext) FinDist.univUniform
      have h2 : 0 ≤ marginalProb μ g w * ε := mul_nonneg hw.le hε
      nlinarith
    · have hge : δ ≤ marginalProb μ g w := not_lt.mp hlt
      have hent : (condDist μ g w hw).HasMinEntropy k' := by
        intro x
        exact (hgood_ent w hge x).trans hdrop
      have hext_b := hExt (condDist μ g w hw) hent
      have hmul := mul_le_mul_of_nonneg_left hext_b hw.le
      linarith
    · have h0 : marginalProb μ g w = 0 := le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
      simp [h0]
    · have h0 : marginalProb μ g w = 0 := le_antisymm (not_lt.mp hw) (marginalProb_nonneg μ g w)
      simp [h0]
  calc
    ∑ w : γ, (if hw : 0 < marginalProb μ g w then
          marginalProb μ g w *
            FinDist.tvd (strongExtDist (condDist μ g w hw) Ext) FinDist.univUniform
        else 0)
      ≤ ∑ w : γ, ((if marginalProb μ g w < δ then marginalProb μ g w else 0) +
            marginalProb μ g w * ε) :=
          Finset.sum_le_sum (fun w _ => hpt w)
    _ = (∑ w : γ with marginalProb μ g w < δ, marginalProb μ g w) +
          (∑ w : γ, marginalProb μ g w) * ε := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
    _ = (∑ w : γ with marginalProb μ g w < δ, marginalProb μ g w) + ε := by
          rw [sum_marginalProb, one_mul]
    _ ≤ (Fintype.card γ : ℝ) * δ + ε := by linarith [hbad_mass]

end CondStrongExtraction

end Erdos78CZ16

end

section
section CGLHelpers
open scoped BigOperators
open Finset
namespace Erdos78CZ16

lemma map_prod_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (μ : FinDist α) (ν : FinDist β) (f : α → γ) :
    (μ.prod ν).map (fun p => (f p.1, p.2)) = (μ.map f).prod ν := by
  have hprob : ((μ.prod ν).map (fun p => (f p.1, p.2))).prob = ((μ.map f).prod ν).prob := by
    funext ⟨c, b⟩
    unfold FinDist.map FinDist.prod
    dsimp only
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single b]
    · by_cases hfa : f a = c <;> simp [hfa]
    · intro b' _ hb'
      simp [hb']
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  have hfin : ∀ {a b : FinDist (γ × β)}, a.prob = b.prob → a = b := by
    intro a b hab; cases a; cases b; congr
  exact hfin hprob

def finSuccSplit {β : Type*} (n : ℕ) : (Fin (n + 1) → β) ≃ (Fin n → β) × β where
  toFun z := (Fin.init z, z (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv z := Fin.snoc_init_self z
  right_inv p := by
    rcases p with ⟨f, b⟩
    apply Prod.ext
    · funext i; simp [Fin.init, Fin.snoc]
    · simp [Fin.snoc]

lemma tvd_map_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (μ ν : FinDist α) :
    FinDist.tvd (μ.map e) (ν.map e) = FinDist.tvd μ ν := by
  apply le_antisymm
  · exact FinDist.tvd_map_le μ ν e
  · have hinv : ∀ ρ : FinDist α, (ρ.map e).map e.symm = ρ := by
      intro ρ
      have hprob : ((ρ.map e).map e.symm).prob = ρ.prob := by
        funext a
        unfold FinDist.map
        dsimp only
        rw [Finset.sum_filter]
        rw [Finset.sum_eq_single (e a)]
        · simp only [Equiv.symm_apply_apply, ↓reduceIte]
          rw [Finset.sum_filter, Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [e.injective.ne ha']
          · intro hm; exact absurd (Finset.mem_univ a) hm
        · intro b _ hb
          have hne : e.symm b ≠ a := fun h => hb (by rw [← h, Equiv.apply_symm_apply])
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ (e a)) hm
      have hfin : ∀ {x y : FinDist α}, x.prob = y.prob → x = y := by
        intro x y h; cases x; cases y; congr
      exact hfin hprob
    calc
      FinDist.tvd μ ν = FinDist.tvd ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
        rw [hinv μ, hinv ν]
      _ ≤ FinDist.tvd (μ.map e) (ν.map e) := FinDist.tvd_map_le _ _ e.symm

lemma map_univUniform_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableEq β]
    (e : α ≃ β) :
    (FinDist.univUniform (α := α)).map e = FinDist.univUniform := by
  have hprob : ((FinDist.univUniform (α := α)).map e).prob =
      (FinDist.univUniform (α := β)).prob := by
    funext b
    unfold FinDist.map FinDist.univUniform
    dsimp only
    rw [Finset.sum_filter, Finset.sum_eq_single (e.symm b)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Fintype.card_congr e]
    · intro a _ ha
      have hne : e a ≠ b := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin : ∀ {x y : FinDist β}, x.prob = y.prob → x = y := by
    intro x y h; cases x; cases y; congr
  exact hfin hprob

theorem tvd_joint_cond_le {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (μ : FinDist (A × B)) (f : A → B → C) (ν : FinDist C)
    (Good : A → Prop) [DecidablePred Good] (δ ε : ℝ)
    (hε : 0 ≤ ε)
    (hbad : μ.event (fun p => ¬ Good p.1) ≤ δ)
    (hgood : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ Prod.fst a),
      FinDist.tvd ((condDist μ Prod.fst a ha).map (fun p => f a p.2)) ν ≤ ε) :
    FinDist.tvd (μ.map (fun p => (p.1, f p.1 p.2))) ((μ.map Prod.fst).prod ν) ≤ δ + ε := by
  let ρ := μ.map (fun p => (p.1, f p.1 p.2))
  let π := (μ.map Prod.fst).prod ν
  have hmarg_eq : ∀ a : A, (μ.map Prod.fst).prob a = marginalProb μ Prod.fst a := fun _ => rfl
  have htvd_split : FinDist.tvd ρ π =
      ∑ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Finset.mul_sum]
  rw [htvd_split]
  have hfiber : ∀ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| ≤
      marginalProb μ Prod.fst a * (if Good a then ε else 1) := by
    intro a
    by_cases ha : 0 < marginalProb μ Prod.fst a
    ·
      have hρ_eq : ∀ c : C, ρ.prob (a, c) =
          marginalProb μ Prod.fst a * ((condDist μ Prod.fst a ha).map (fun p => f a p.2)).prob c := by
        intro c
        unfold ρ FinDist.map condDist
        dsimp only
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun ⟨a', b'⟩ _ => ?_)
        by_cases h1 : a' = a
        · subst h1
          by_cases h2 : f a' b' = c
          · simp [h2, mul_div_cancel₀ _ ha.ne']
          · simp [h2]
        · have hne : (a', f a' b') ≠ (a, c) := fun h => h1 (congrArg Prod.fst h)
          simp [h1, hne]
      have hπ_eq : ∀ c : C, π.prob (a, c) = marginalProb μ Prod.fst a * ν.prob c := by
        intro c; unfold π FinDist.prod; rfl
      have hterm : (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)| =
          marginalProb μ Prod.fst a *
            FinDist.tvd ((condDist μ Prod.fst a ha).map (fun p => f a p.2)) ν := by
        unfold FinDist.tvd
        simp_rw [hρ_eq, hπ_eq, ← mul_sub, abs_mul, abs_of_pos ha, ← Finset.mul_sum]
        ring
      rw [hterm]
      apply mul_le_mul_of_nonneg_left _ ha.le
      by_cases hG : Good a
      · simp only [hG, ↓reduceIte]
        exact hgood a hG ha
      · simp only [hG, ↓reduceIte]
        exact tvd_le_one _ _
    ·
      have hm0 : marginalProb μ Prod.fst a = 0 := by
        have hnn : 0 ≤ marginalProb μ Prod.fst a :=
          Finset.sum_nonneg (fun x _ => μ.nonneg x)
        linarith
      have hρ0 : ∀ c : C, ρ.prob (a, c) = 0 := by
        intro c
        unfold ρ FinDist.map
        dsimp only
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hxa : x.1 = a := congrArg Prod.fst (Finset.mem_filter.mp hx).2
        have hle : μ.prob x ≤ marginalProb μ Prod.fst a := by
          unfold marginalProb
          exact Finset.single_le_sum (fun y _ => μ.nonneg y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxa⟩)
        linarith [μ.nonneg x]
      have hπ0 : ∀ c : C, π.prob (a, c) = 0 := by
        intro c; unfold π FinDist.prod; dsimp only; rw [hmarg_eq, hm0, zero_mul]
      simp [hρ0, hπ0, hm0]
  have hsum_good : ∑ a : A, marginalProb μ Prod.fst a = 1 := by
    have := (μ.map Prod.fst).sum_eq_one
    exact this
  have hsum_bad : ∑ a : A, (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a) =
      μ.event (fun p => ¬ Good p.1) := by
    unfold FinDist.event
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hG : Good a
    · simp [hG]
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      unfold marginalProb
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
  calc
    ∑ a : A, (1 / 2 : ℝ) * ∑ c : C, |ρ.prob (a, c) - π.prob (a, c)|
      ≤ ∑ a : A, marginalProb μ Prod.fst a * (if Good a then ε else 1) :=
        Finset.sum_le_sum (fun a _ => hfiber a)
    _ ≤ ∑ a : A, (marginalProb μ Prod.fst a * ε +
          (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a)) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hnn : 0 ≤ marginalProb μ Prod.fst a := Finset.sum_nonneg (fun x _ => μ.nonneg x)
        by_cases hG : Good a
        · simp [hG]
        · simp only [hG, ↓reduceIte, mul_one]
          nlinarith
    _ = (∑ a : A, marginalProb μ Prod.fst a) * ε +
        ∑ a : A, (if Good a then (0 : ℝ) else marginalProb μ Prod.fst a) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = 1 * ε + μ.event (fun p => ¬ Good p.1) := by rw [hsum_good, hsum_bad]
    _ ≤ δ + ε := by linarith

lemma finDist_map_comp {X Y Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z']
    [DecidableEq Y] [DecidableEq Z'] (ρ : FinDist X) (g₁ : X → Y) (g₂ : Y → Z') :
    (ρ.map g₁).map g₂ = ρ.map (g₂ ∘ g₁) := by
  have hp : ((ρ.map g₁).map g₂).prob = (ρ.map (g₂ ∘ g₁)).prob := by
    funext z'
    unfold FinDist.map
    dsimp only
    simp_rw [Finset.sum_filter]
    have hite : ∀ y : Y, (if g₂ y = z' then ∑ x : X, if g₁ x = y then ρ.prob x else 0 else 0) =
        ∑ x : X, if g₁ x = y ∧ g₂ y = z' then ρ.prob x else 0 := by
      intro y; by_cases hy : g₂ y = z' <;> simp [hy]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (g₁ x)]
    · simp [Function.comp]
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin : ∀ {a b : FinDist Z'}, a.prob = b.prob → a = b := by
    intro a b hab; cases a; cases b; congr
  exact hfin hp

end Erdos78CZ16
end CGLHelpers

end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section MultiBlockSeedReuse

theorem seed_reuse_step_tvd
    {A B S Z_A Z_B : Type*}
    [Fintype A] [Fintype B] [Fintype S] [Fintype Z_A] [Fintype Z_B]
    [Nonempty S] [Nonempty Z_A] [Nonempty Z_B]
    [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq Z_A] [DecidableEq Z_B]
    (μ : FinDist (A × B))
    (extA : S → A → Z_A) (extB : S → B → Z_B)
    (Good : A → Prop) [DecidablePred Good] (δ ε_A ε_B : ℝ)
    (hεB : 0 ≤ ε_B)
    (hbad : μ.event (fun p => ¬ Good p.1) ≤ δ)
    (hB : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ Prod.fst a),
      FinDist.tvd (strongExtDist ((condDist μ Prod.fst a ha).map Prod.snd) extB)
        FinDist.univUniform ≤ ε_B)
    (hA : FinDist.tvd (strongExtDist (μ.map Prod.fst) extA) FinDist.univUniform ≤ ε_A) :
    FinDist.tvd (strongExtDist μ (fun s p => (extA s p.1, extB s p.2)))
      FinDist.univUniform ≤ δ + ε_B + ε_A := by
  let eSW : S × (A × B) ≃ A × (S × B) :=
    { toFun := fun ⟨s, a, b⟩ => (a, s, b)
      invFun := fun ⟨a, s, b⟩ => (s, a, b)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let μ' : FinDist (A × (S × B)) := ((FinDist.univUniform (α := S)).prod μ).map eSW
  have hμ'_marg : ∀ a : A, marginalProb μ' Prod.fst a = marginalProb μ Prod.fst a := by
    intro a
    unfold marginalProb μ' FinDist.map FinDist.prod FinDist.univUniform
    dsimp only [eSW, Equiv.coe_fn_mk]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hRHS : ∑ x ∈ Finset.univ.filter (fun x : A × B => x.1 = a), μ.prob x =
        ∑ b : B, μ.prob (a, b) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hRHS, Finset.sum_eq_single a]
    · simp only [↓reduceIte, Fintype.sum_prod_type]
      have hpt : ∀ (s : S) (b : B),
          (∑ x ∈ Finset.univ.filter (fun x : S × A × B => (x.2.1, x.1, x.2.2) = (a, s, b)),
            (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob x.2) =
          (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob (a, b) := by
        intro s b
        rw [Finset.sum_filter, Finset.sum_eq_single (s, a, b)]
        · simp
        · intro ⟨s', a', b'⟩ _ hne
          have : (a', s', b') ≠ (a, s, b) := by
            intro h; apply hne
            have h1 := congrArg Prod.fst h
            have h2 := congrArg (fun p => p.2.1) h
            have h3 := congrArg (fun p => p.2.2) h
            dsimp only at h1 h2 h3; rw [h1, h2, h3]
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hS : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hS]
    · intro a' _ ha'
      refine Finset.sum_eq_zero (fun _ _ => by simp [ha'])
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hμ'_bad : μ'.event (fun p => ¬ Good p.1) ≤ δ := by
    have heq : μ'.event (fun p => ¬ Good p.1) = μ.event (fun p => ¬ Good p.1) := by
      unfold FinDist.event
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hG : Good a
      · simp [hG]
      · simp only [hG, not_false_eq_true, ↓reduceIte]
        have hL : ∑ p : S × B, μ'.prob (a, p) = marginalProb μ' Prod.fst a := by
          unfold marginalProb; symm
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hR : ∑ b : B, μ.prob (a, b) = marginalProb μ Prod.fst a := by
          unfold marginalProb
          rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL, hR, hμ'_marg a]
    rw [heq]; exact hbad
  have hμ'_good : ∀ (a : A), Good a → ∀ (ha : 0 < marginalProb μ' Prod.fst a),
      FinDist.tvd ((condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2)))
        FinDist.univUniform ≤ ε_B := by
    intro a hG ha
    have ha' : 0 < marginalProb μ Prod.fst a := by rwa [← hμ'_marg a]
    have hdist_eq : (condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2)) =
        strongExtDist ((condDist μ Prod.fst a ha').map Prod.snd) extB := by
      have hprob : ((condDist μ' Prod.fst a ha).map (fun p => (p.2.1, extB p.2.1 p.2.2))).prob =
          (strongExtDist ((condDist μ Prod.fst a ha').map Prod.snd) extB).prob := by
        funext ⟨s, zb⟩
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform condDist
        dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
          · simp only [↓reduceIte, Prod.mk.injEq, true_and]
            rw [Finset.sum_eq_single s]
            · simp only [hμ'_marg a]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              by_cases hExt : extB s b = zb
              · simp only [hExt, ↓reduceIte]
                have hμ'_pt : μ'.prob (a, s, b) = (1 : ℝ) / (Fintype.card S : ℝ) * μ.prob (a, b) := by
                  unfold μ' FinDist.map FinDist.prod FinDist.univUniform
                  dsimp only [eSW, Equiv.coe_fn_mk]
                  rw [Finset.sum_filter, Finset.sum_eq_single (s, a, b)]
                  · simp
                  · intro ⟨s', a', b'⟩ _ hne
                    have : (a', s', b') ≠ (a, s, b) := by
                      intro h; apply hne
                      have h1 := congrArg Prod.fst h
                      have h2 := congrArg (fun p => p.2.1) h
                      have h3 := congrArg (fun p => p.2.2) h
                      dsimp only at h1 h2 h3; rw [h1, h2, h3]
                    simp [this]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                have hR_pt : (∑ x ∈ Finset.univ.filter (fun x : A × B => x.2 = b),
                    if x.1 = a then μ.prob x / marginalProb μ Prod.fst a else 0) =
                    μ.prob (a, b) / marginalProb μ Prod.fst a := by
                  rw [Finset.sum_filter, Finset.sum_eq_single (a, b)]
                  · simp
                  · intro ⟨a', b'⟩ _ hne
                    by_cases hb : b' = b
                    · subst hb; have ha : a' ≠ a := fun h => hne (by rw [h]); simp [ha]
                    · simp [hb]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hμ'_pt, hR_pt]; simp only [and_self, ↓reduceIte]; ring
              · simp [hExt]
            · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a' _ ha'; refine Finset.sum_eq_zero (fun _ _ => by simp [ha'])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hfin : ∀ {x y : FinDist (S × Z_B)}, x.prob = y.prob → x = y := by
        intro x y h; cases x; cases y; congr
      exact hfin hprob
    rw [hdist_eq]; exact hB a hG ha'
  have hstep1 := tvd_joint_cond_le μ' (fun _ p => (p.1, extB p.1 p.2))
    (FinDist.univUniform (α := S × Z_B)) Good δ ε_B hεB hμ'_bad hμ'_good
  let post : A × (S × Z_B) → S × (Z_A × Z_B) := fun ⟨a, s, zb⟩ => (s, extA s a, zb)
  have hLHS_eq : (μ'.map (fun p => (p.1, p.2.1, extB p.2.1 p.2.2))).map post =
      strongExtDist μ (fun s p => (extA s p.1, extB s p.2)) := by
    unfold μ' strongExtDist
    rw [finDist_map_comp, finDist_map_comp]; rfl
  have h1 : FinDist.tvd (strongExtDist μ (fun s p => (extA s p.1, extB s p.2)))
      (((μ'.map Prod.fst).prod FinDist.univUniform).map post) ≤ δ + ε_B := by
    rw [← hLHS_eq]; exact (FinDist.tvd_map_le _ _ post).trans hstep1
  let reassoc : (S × Z_A) × Z_B ≃ S × (Z_A × Z_B) :=
    { toFun := fun ⟨⟨s, za⟩, zb⟩ => (s, za, zb)
      invFun := fun ⟨s, za, zb⟩ => ((s, za), zb)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hmid_eq : ((μ'.map Prod.fst).prod (FinDist.univUniform (α := S × Z_B))).map post =
      ((strongExtDist (μ.map Prod.fst) extA).prod (FinDist.univUniform (α := Z_B))).map reassoc := by
    have hmarg_dist : μ'.map Prod.fst = μ.map Prod.fst := by
      have hp : (μ'.map Prod.fst).prob = (μ.map Prod.fst).prob := funext hμ'_marg
      have hfin : ∀ {x y : FinDist A}, x.prob = y.prob → x = y := by intro x y h; cases x; cases y; congr
      exact hfin hp
    rw [hmarg_dist]
    have hprob : (((μ.map Prod.fst).prod (FinDist.univUniform (α := S × Z_B))).map post).prob =
        (((strongExtDist (μ.map Prod.fst) extA).prod (FinDist.univUniform (α := Z_B))).map reassoc).prob := by
      funext ⟨s, za, zb⟩
      unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
      dsimp only [post, reassoc, Equiv.coe_fn_mk]
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single za]
        · rw [Finset.sum_eq_single zb]
          · simp only [↓reduceIte]
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single s]
            · rw [Finset.sum_comm]
              rw [Finset.sum_eq_single zb]
              · rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  by_cases hza : extA s a = za
                  · simp only [hza, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
                    have hS : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                    have hZB : (Fintype.card Z_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                    field_simp [hS, hZB]
                  · simp [hza]
                · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro zb' _ hzb'; refine Finset.sum_eq_zero (fun _ _ => by simp [hzb'])
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hs']))
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro zb' _ hzb'; simp [hzb']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro za' _ hza'; refine Finset.sum_eq_zero (fun _ _ => by simp [hza'])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hs']))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hfin : ∀ {x y : FinDist (S × Z_A × Z_B)}, x.prob = y.prob → x = y := by
      intro x y h; cases x; cases y; congr
    exact hfin hprob
  have huniv_eq : ((FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B))).map reassoc =
      FinDist.univUniform := by
    have hprod : (FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B)) =
        FinDist.univUniform := by
      have hp : ((FinDist.univUniform (α := S × Z_A)).prod (FinDist.univUniform (α := Z_B))).prob =
          (FinDist.univUniform (α := (S × Z_A) × Z_B)).prob := by
        funext ⟨⟨s, za⟩, zb⟩
        unfold FinDist.prod FinDist.univUniform; dsimp only
        have hcard : (Fintype.card ((S × Z_A) × Z_B) : ℝ) =
            (Fintype.card (S × Z_A) : ℝ) * (Fintype.card Z_B : ℝ) := by
          rw [Fintype.card_prod, Nat.cast_mul]
        rw [hcard]
        have h1 : (Fintype.card (S × Z_A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have h2 : (Fintype.card Z_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [h1, h2]
      have hfin : ∀ {x y : FinDist ((S × Z_A) × Z_B)}, x.prob = y.prob → x = y := by
        intro x y h; cases x; cases y; congr
      exact hfin hp
    rw [hprod]
    exact map_univUniform_equiv reassoc
  have h2 : FinDist.tvd (((μ'.map Prod.fst).prod FinDist.univUniform).map post) FinDist.univUniform ≤ ε_A := by
    rw [hmid_eq, ← huniv_eq]
    calc
      FinDist.tvd (((strongExtDist (μ.map Prod.fst) extA).prod FinDist.univUniform).map reassoc)
          ((FinDist.univUniform.prod FinDist.univUniform).map reassoc)
        ≤ FinDist.tvd ((strongExtDist (μ.map Prod.fst) extA).prod FinDist.univUniform)
            (FinDist.univUniform.prod FinDist.univUniform) := FinDist.tvd_map_le _ _ reassoc
      _ ≤ FinDist.tvd (strongExtDist (μ.map Prod.fst) extA) FinDist.univUniform +
          FinDist.tvd (FinDist.univUniform (α := Z_B)) FinDist.univUniform :=
          FinDist.tvd_prod_le _ _ _ _
      _ ≤ ε_A + 0 := by
          have h0 : FinDist.tvd (FinDist.univUniform (α := Z_B)) FinDist.univUniform = 0 := by
            unfold FinDist.tvd; simp
          linarith [hA, h0]
      _ = ε_A := add_zero _
  exact (FinDist.tvd_triangle _ _ _).trans (add_le_add h1 h2)

end MultiBlockSeedReuse

end Erdos78CZ16

end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section RectangleMapProtocol

def IsRectMap {α β γ : Type*} (T : α × β → γ) : Prop :=
  ∃ (A : γ → α → Prop) (B : γ → β → Prop), ∀ x y τ, T (x, y) = τ ↔ A τ x ∧ B τ y

lemma isRectMap_unit {α β : Type*} : IsRectMap (fun _ : α × β => ()) :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => by simp⟩

lemma isRectMap_alice {α β γ δ : Type*} {T : α × β → γ} (hT : IsRectMap T) (f : γ → α → δ) :
    IsRectMap (fun p : α × β => (T p, f (T p) p.1)) := by
  obtain ⟨A, B, hAB⟩ := hT
  refine ⟨fun ⟨τ, d⟩ x => A τ x ∧ f τ x = d, fun ⟨τ, _⟩ y => B τ y, ?_⟩
  intro x y ⟨τ, d⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have ⟨hA, hB⟩ := (hAB x y τ).mp h1
    exact ⟨⟨hA, h1 ▸ h2⟩, hB⟩
  · rintro ⟨⟨hA, hf⟩, hB⟩
    have h1 : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB⟩
    exact ⟨h1, h1.symm ▸ hf⟩

lemma isRectMap_bob {α β γ δ : Type*} {T : α × β → γ} (hT : IsRectMap T) (g : γ → β → δ) :
    IsRectMap (fun p : α × β => (T p, g (T p) p.2)) := by
  obtain ⟨A, B, hAB⟩ := hT
  refine ⟨fun ⟨τ, _⟩ x => A τ x, fun ⟨τ, d⟩ y => B τ y ∧ g τ y = d, ?_⟩
  intro x y ⟨τ, d⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have ⟨hA, hB⟩ := (hAB x y τ).mp h1
    exact ⟨hA, ⟨hB, h1 ▸ h2⟩⟩
  · rintro ⟨hA, ⟨hB, hg⟩⟩
    have h1 : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB⟩
    exact ⟨h1, h1.symm ▸ hg⟩

noncomputable def condPredDist {α : Type*} [Fintype α] (μ : FinDist α)
    (P : α → Prop) [DecidablePred P] (hP : 0 < μ.event P) : FinDist α where
  prob x := if P x then μ.prob x / μ.event P else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (μ.nonneg x) hP.le
    · exact le_rfl
  sum_eq_one := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hP.ne'

lemma condPredDist_minEntropy {α : Type*} [Fintype α] (μ : FinDist α)
    (P : α → Prop) [DecidablePred P] (hP : 0 < μ.event P)
    (k k' δ : ℝ) (hk : μ.HasMinEntropy k) (hδ : δ ≤ μ.event P) (hδ_pos : 0 < δ)
    (hdrop : (2 : ℝ) ^ (-k) / δ ≤ (2 : ℝ) ^ (-k')) :
    (condPredDist μ P hP).HasMinEntropy k' := by
  intro x
  unfold condPredDist
  dsimp only
  split_ifs
  · calc
      μ.prob x / μ.event P ≤ (2 : ℝ) ^ (-k) / μ.event P :=
        div_le_div_of_nonneg_right (hk x) hP.le
      _ ≤ (2 : ℝ) ^ (-k) / δ :=
        div_le_div_of_nonneg_left (by positivity) hδ_pos hδ
      _ ≤ (2 : ℝ) ^ (-k') := hdrop
  · positivity

lemma marginalProb_rectMap {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (μX : FinDist α) (μY : FinDist β) (T : α × β → γ)
    (A : γ → α → Prop) (B : γ → β → Prop)
    [∀ τ, DecidablePred (A τ)] [∀ τ, DecidablePred (B τ)]
    (hAB : ∀ x y τ, T (x, y) = τ ↔ A τ x ∧ B τ y) (τ : γ) :
    marginalProb (μX.prod μY) T τ = μX.event (A τ) * μY.event (B τ) := by
  unfold marginalProb FinDist.prod FinDist.event
  dsimp only
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hA : A τ x
  · simp only [hA, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hB : B τ y
    · have hT : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB⟩
      simp [hT, hB]
    · have hT : T (x, y) ≠ τ := fun h => hB ((hAB x y τ).mp h).2
      simp [hT, hB]
  · simp only [hA, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    have hT : T (x, y) ≠ τ := fun h => hA ((hAB x y τ).mp h).1
    simp [hT]

lemma condDist_rectMap_prod {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (μX : FinDist α) (μY : FinDist β) (T : α × β → γ)
    (A : γ → α → Prop) (B : γ → β → Prop)
    [∀ τ, DecidablePred (A τ)] [∀ τ, DecidablePred (B τ)]
    (hAB : ∀ x y τ, T (x, y) = τ ↔ A τ x ∧ B τ y)
    (τ : γ) (hτ : 0 < marginalProb (μX.prod μY) T τ) :
    have hm := marginalProb_rectMap μX μY T A B hAB τ
    have hA_pos : 0 < μX.event (A τ) := by
      have hB_nn : 0 ≤ μY.event (B τ) := Finset.sum_nonneg (fun _ _ => μY.nonneg _)
      have hA_nn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun _ _ => μX.nonneg _)
      by_contra hle; push Not at hle
      have h0 : μX.event (A τ) = 0 := le_antisymm hle hA_nn
      rw [hm, h0, zero_mul] at hτ; exact lt_irrefl 0 hτ
    have hB_pos : 0 < μY.event (B τ) := by
      have hB_nn : 0 ≤ μY.event (B τ) := Finset.sum_nonneg (fun _ _ => μY.nonneg _)
      by_contra hle; push Not at hle
      have h0 : μY.event (B τ) = 0 := le_antisymm hle hB_nn
      rw [hm, h0, mul_zero] at hτ; exact lt_irrefl 0 hτ
    condDist (μX.prod μY) T τ hτ =
      (condPredDist μX (A τ) hA_pos).prod (condPredDist μY (B τ) hB_pos) := by
  intro hm hA_pos hB_pos
  have hprob : (condDist (μX.prod μY) T τ hτ).prob =
      ((condPredDist μX (A τ) hA_pos).prod (condPredDist μY (B τ) hB_pos)).prob := by
    funext ⟨x, y⟩
    unfold condDist condPredDist
    dsimp only
    rw [hm]
    unfold FinDist.prod
    dsimp only
    by_cases hA : A τ x <;> by_cases hB : B τ y
    · have hT : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB⟩
      simp only [hT, hA, hB, ↓reduceIte]
      ring
    · have hT : T (x, y) ≠ τ := fun h => hB ((hAB x y τ).mp h).2
      simp [hT, hA, hB]
    · have hT : T (x, y) ≠ τ := fun h => hA ((hAB x y τ).mp h).1
      simp [hT, hA, hB]
    · have hT : T (x, y) ≠ τ := fun h => hA ((hAB x y τ).mp h).1
      simp [hT, hA, hB]
  have hfin : ∀ {u v : FinDist (α × β)}, u.prob = v.prob → u = v := by
    intro u v h; cases u; cases v; congr
  exact hfin hprob

theorem interactive_alice_ext_step
    {α β Hist Seed Leak Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Seed] [Fintype Leak] [Fintype Out]
    [Nonempty Seed] [Nonempty Out]
    [DecidableEq Hist] [DecidableEq Seed] [DecidableEq Leak] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sBob : Hist → β → Seed) (gAlice : Hist → α → Leak)
    (Ext : Seed → α → Out)
    (kX kX' δ_T δ_L ε η : ℝ)
    (hkX : μX.HasMinEntropy kX)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hExt : IsStrongSeededExt Ext kX' ε)
    (hS : FinDist.tvd ((μX.prod μY).map (fun p => (T p, sBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let T_new : α × β → (Hist × Seed) × Leak :=
      fun p => ((T p, sBob (T p) p.2), gAlice (T p) p.1)
    FinDist.tvd
      ((μX.prod μY).map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1)))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤
    η + (Fintype.card Hist : ℝ) * δ_T + (Fintype.card Leak : ℝ) * δ_L + ε := by
  classical
  intro T_new
  obtain ⟨A, B, hAB⟩ := hT
  let μXY := μX.prod μY
  have hη_decomp :
      (∑ τ : Hist, if hτ : 0 < marginalProb μXY T τ then
          marginalProb μXY T τ *
            FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
        else 0) ≤ η := by
    have heq : FinDist.tvd (μXY.map (fun p => (T p, sBob (T p) p.2)))
        ((μXY.map T).prod FinDist.univUniform) =
        ∑ τ : Hist, if hτ : 0 < marginalProb μXY T τ then
          marginalProb μXY T τ *
            FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
        else 0 := by
      unfold FinDist.tvd
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      have hpt : ∀ s : Seed,
          (μXY.map (fun p => (T p, sBob (T p) p.2))).prob (τ, s) =
          if hτ : 0 < marginalProb μXY T τ then
            marginalProb μXY T τ * ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)).prob s
          else 0 := by
        intro s
        split_ifs with hτ
        · unfold FinDist.map condDist
          dsimp only
          rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          by_cases hTp : T p = τ
          · by_cases hs : sBob τ p.2 = s
            · simp only [hTp, hs, ↓reduceIte]
              exact (mul_div_cancel₀ _ hτ.ne').symm
            · simp [hTp, hs]
          · simp [hTp]
        · have h0 : marginalProb μXY T τ = 0 :=
            le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
          unfold FinDist.map
          dsimp only
          refine Finset.sum_eq_zero (fun p hp => ?_)
          have hTp : T p = τ := congrArg Prod.fst (Finset.mem_filter.mp hp).2
          have hle : μXY.prob p ≤ marginalProb μXY T τ := by
            unfold marginalProb
            exact Finset.single_le_sum (f := μXY.prob) (fun _ _ => μXY.nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hTp⟩)
          linarith [μXY.nonneg p]
      split_ifs with hτ
      · rw [← mul_assoc, mul_comm (marginalProb μXY T τ), mul_assoc]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hpt s, dif_pos hτ]
        have hR : ((μXY.map T).prod (FinDist.univUniform (α := Seed))).prob (τ, s) =
            marginalProb μXY T τ * (FinDist.univUniform (α := Seed)).prob s := rfl
        rw [hR, ← mul_sub, abs_mul, abs_of_nonneg hτ.le]
      · have h0 : marginalProb μXY T τ = 0 :=
          le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
        have hrow : ∑ s : Seed, |(μXY.map (fun p => (T p, sBob (T p) p.2))).prob (τ, s) -
            ((μXY.map T).prod (FinDist.univUniform (α := Seed))).prob (τ, s)| = 0 := by
          refine Finset.sum_eq_zero (fun s _ => ?_)
          rw [hpt s, dif_neg hτ]
          have hR : ((μXY.map T).prod (FinDist.univUniform (α := Seed))).prob (τ, s) =
              marginalProb μXY T τ * (FinDist.univUniform (α := Seed)).prob s := rfl
          rw [hR, h0, zero_mul, sub_self, abs_zero]
        rw [hrow, mul_zero]
    rw [← heq]; exact hS
  have hfiber_tvd :
      FinDist.tvd
        (μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1)))
        ((μXY.map T_new).prod FinDist.univUniform) =
      ∑ τ : Hist, if hτ : 0 < marginalProb μXY T τ then
        marginalProb μXY T τ *
          FinDist.tvd
            ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
            (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform)
      else 0 := by
    unfold FinDist.tvd
    have hreidx : ∀ f : ((Hist × Seed) × Leak) × Out → ℝ,
        ∑ z : ((Hist × Seed) × Leak) × Out, f z =
        ∑ τ : Hist, ∑ slo : (Seed × Leak) × Out, f (((τ, slo.1.1), slo.1.2), slo.2) := by
      intro f
      let e : ((Hist × Seed) × Leak) × Out ≃ Hist × ((Seed × Leak) × Out) :=
        { toFun := fun ⟨⟨⟨τ, s⟩, l⟩, o⟩ => (τ, ((s, l), o))
          invFun := fun ⟨τ, ⟨⟨s, l⟩, o⟩⟩ => (((τ, s), l), o)
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
      exact (Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl)).trans
        (Fintype.sum_prod_type _)
    rw [hreidx, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have hptR : ∀ (s : Seed) (l : Leak) (o : Out),
        (μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1))).prob (((τ, s), l), o) =
        if hτ : 0 < marginalProb μXY T τ then
          marginalProb μXY T τ *
            ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1))).prob ((s, l), o)
        else 0 := by
      intro s l o
      split_ifs with hτ
      · unfold T_new FinDist.map condDist
        dsimp only
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hTp : T p = τ
        · by_cases h1 : sBob τ p.2 = s <;> by_cases h2 : gAlice τ p.1 = l <;>
            by_cases h3 : Ext s p.1 = o
          · simp only [hTp, h1, h2, h3, ↓reduceIte]
            exact (mul_div_cancel₀ _ hτ.ne').symm
          · simp [hTp, h1, h2, h3]
          · simp [hTp, h1, h2]
          · simp [hTp, h1, h2]
          · simp [hTp, h1]
          · simp [hTp, h1]
          · simp [hTp, h1]
          · simp [hTp, h1]
        · simp [hTp]
      · have h0 : marginalProb μXY T τ = 0 :=
          le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
        unfold T_new FinDist.map; dsimp only
        refine Finset.sum_eq_zero (fun p hp => ?_)
        have hTp : T p = τ := congrArg (fun q => q.1.1.1) (Finset.mem_filter.mp hp).2
        have hle : μXY.prob p ≤ marginalProb μXY T τ := by
          unfold marginalProb
          exact Finset.single_le_sum (f := μXY.prob) (fun _ _ => μXY.nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hTp⟩)
        linarith [μXY.nonneg p]
    have hptI : ∀ (s : Seed) (l : Leak) (o : Out),
        ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob (((τ, s), l), o) =
        if hτ : 0 < marginalProb μXY T τ then
          marginalProb μXY T τ *
            (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform).prob ((s, l), o)
        else 0 := by
      intro s l o
      split_ifs with hτ
      · unfold T_new FinDist.prod FinDist.map condDist
        dsimp only
        rw [← mul_assoc]; congr 1
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hTp : T p = τ
        · by_cases h1 : sBob τ p.2 = s <;> by_cases h2 : gAlice τ p.1 = l
          · simp only [hTp, h1, h2, ↓reduceIte]
            exact (mul_div_cancel₀ _ hτ.ne').symm
          · simp [hTp, h1, h2]
          · simp [hTp, h1, h2]
          · simp [hTp, h1, h2]
        · simp [hTp]
      · have h0 : marginalProb μXY T τ = 0 :=
          le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
        unfold T_new FinDist.prod FinDist.map; dsimp only
        have hzero : ∑ p ∈ Finset.univ.filter (fun p => ((T p, sBob (T p) p.2), gAlice (T p) p.1) = ((τ, s), l)),
            μXY.prob p = 0 := by
          refine Finset.sum_eq_zero (fun p hp => ?_)
          have hTp : T p = τ := congrArg (fun q => q.1.1) (Finset.mem_filter.mp hp).2
          have hle : μXY.prob p ≤ marginalProb μXY T τ := by
            unfold marginalProb
            exact Finset.single_le_sum (f := μXY.prob) (fun _ _ => μXY.nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hTp⟩)
          linarith [μXY.nonneg p]
        rw [hzero, zero_mul]
    split_ifs with hτ
    · rw [← mul_assoc, mul_comm (marginalProb μXY T τ), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ⟨⟨s, l⟩, o⟩ _ => ?_)
      rw [hptR s l o, hptI s l o, dif_pos hτ, dif_pos hτ, ← mul_sub, abs_mul, abs_of_nonneg hτ.le]
    · have hrow : ∑ slo : (Seed × Leak) × Out,
          |(μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1))).prob (((τ, slo.1.1), slo.1.2), slo.2) -
           ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob (((τ, slo.1.1), slo.1.2), slo.2)| = 0 := by
        refine Finset.sum_eq_zero (fun ⟨⟨s, l⟩, o⟩ _ => ?_)
        rw [hptR s l o, hptI s l o, dif_neg hτ, dif_neg hτ, sub_self, abs_zero]
      rw [hrow, mul_zero]
  rw [hfiber_tvd]
  have hfiber_bound : ∀ τ : Hist,
      (if hτ : 0 < marginalProb μXY T τ then
        marginalProb μXY T τ *
          FinDist.tvd
            ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
            (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform)
      else 0) ≤
      (if hτ : 0 < marginalProb μXY T τ then
        marginalProb μXY T τ *
          FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
      else 0) +
      (if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0) +
      marginalProb μXY T τ * ((Fintype.card Leak : ℝ) * δ_L + ε) := by
    intro τ
    by_cases hτ : 0 < marginalProb μXY T τ
    · simp only [hτ, ↓reduceDIte]
      have hm := marginalProb_rectMap μX μY T A B hAB τ
      have hA_pos : 0 < μX.event (A τ) := by
        have hA_nn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun _ _ => μX.nonneg _)
        by_contra hle; push Not at hle
        rw [hm, le_antisymm hle hA_nn, zero_mul] at hτ; exact lt_irrefl 0 hτ
      have hB_pos : 0 < μY.event (B τ) := by
        have hB_nn : 0 ≤ μY.event (B τ) := Finset.sum_nonneg (fun _ _ => μY.nonneg _)
        by_contra hle; push Not at hle
        rw [hm, le_antisymm hle hB_nn, mul_zero] at hτ; exact lt_irrefl 0 hτ
      by_cases hsmall : μX.event (A τ) < δ_T
      · simp only [hsmall, ↓reduceIte]
        have htvd1 := tvd_le_one
          ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
          (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform)
        have hnn1 : 0 ≤ marginalProb μXY T τ *
            FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform :=
          mul_nonneg hτ.le (FinDist.tvd_nonneg _ _)
        have hnn2 : 0 ≤ marginalProb μXY T τ * ((Fintype.card Leak : ℝ) * δ_L + ε) :=
          mul_nonneg hτ.le (by positivity)
        nlinarith
      · simp only [hsmall, ↓reduceIte, add_zero]
        have hAge : δ_T ≤ μX.event (A τ) := not_lt.mp hsmall
        have hprod_eq := condDist_rectMap_prod μX μY T A B hAB τ hτ
        set μXτ := condPredDist μX (A τ) hA_pos
        set μYτ := condPredDist μY (B τ) hB_pos
        set ντ := μYτ.map (sBob τ)
        have hν_eq : (condDist μXY T τ hτ).map (fun p => sBob τ p.2) = ντ := by
          rw [hprod_eq]
          have hp : ((μXτ.prod μYτ).map (fun p => sBob τ p.2)).prob = ντ.prob := by
            funext s; unfold ντ FinDist.map FinDist.prod; dsimp only
            rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hs : sBob τ y = s
            · simp only [hs, ↓reduceIte, ← Finset.sum_mul, μXτ.sum_eq_one, one_mul]
            · simp [hs]
          have hfin : ∀ {u v : FinDist Seed}, u.prob = v.prob → u = v := by intro u v h; cases u; cases v; congr
          exact hfin hp
        have hX_fiber :
            FinDist.tvd
              ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
              (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform) =
            ∑ s : Seed, ντ.prob s *
              FinDist.tvd
                (μXτ.map (fun x => (gAlice τ x, Ext s x)))
                ((μXτ.map (gAlice τ)).prod FinDist.univUniform) := by
          rw [hprod_eq]
          unfold FinDist.tvd
          have hreidx2 : ∀ f : (Seed × Leak) × Out → ℝ,
              ∑ z : (Seed × Leak) × Out, f z = ∑ s : Seed, ∑ lo : Leak × Out, f ((s, lo.1), lo.2) := by
            intro f
            let e : (Seed × Leak) × Out ≃ Seed × (Leak × Out) :=
              { toFun := fun ⟨⟨s, l⟩, o⟩ => (s, (l, o))
                invFun := fun ⟨s, ⟨l, o⟩⟩ => ((s, l), o)
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
            exact (Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun ⟨⟨_, _⟩, _⟩ => rfl)).trans
              (Fintype.sum_prod_type _)
          rw [hreidx2, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← mul_assoc, mul_comm (ντ.prob s), mul_assoc]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ⟨l, o⟩ _ => ?_)
          have hL : ((μXτ.prod μYτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1))).prob ((s, l), o) =
              ντ.prob s * (μXτ.map (fun x => (gAlice τ x, Ext s x))).prob (l, o) := by
            unfold ντ FinDist.map FinDist.prod; dsimp only
            rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
              Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hs : sBob τ y = s
            · simp only [hs, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases h1 : gAlice τ x = l <;> by_cases h2 : Ext s x = o
              · simp only [h1, h2, ↓reduceIte]; ring
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            · simp only [hs, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero (fun x _ => by simp [hs])
          have hR : (((μXτ.prod μYτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform).prob ((s, l), o) =
              ντ.prob s * ((μXτ.map (gAlice τ)).prod FinDist.univUniform).prob (l, o) := by
            unfold ντ FinDist.prod FinDist.map; dsimp only
            rw [← mul_assoc]; congr 1
            rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
              Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hs : sBob τ y = s
            · simp only [hs, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hl : gAlice τ x = l
              · simp only [hl, ↓reduceIte]; ring
              · simp [hl]
            · simp only [hs, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero (fun x _ => by simp [hs])
          rw [hL, hR, ← mul_sub, abs_mul, abs_of_nonneg (ντ.nonneg s)]
        let f_s : Seed → ℝ := fun s =>
          FinDist.tvd (μXτ.map (fun x => (gAlice τ x, Ext s x)))
            ((μXτ.map (gAlice τ)).prod FinDist.univUniform)
        have hf_nn : ∀ s, 0 ≤ f_s s := fun s => FinDist.tvd_nonneg _ _
        have hf_le1 : ∀ s, f_s s ≤ 1 := fun s => tvd_le_one _ _
        have hstep_nu :
            ∑ s : Seed, ντ.prob s * f_s s ≤
              FinDist.tvd ντ FinDist.univUniform +
              ∑ s : Seed, ((1 : ℝ) / (Fintype.card Seed : ℝ)) * f_s s := by
          have hpos_part : ∑ s : Seed, max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 =
              FinDist.tvd ντ FinDist.univUniform := by
            have hsum_diff : ∑ s : Seed, (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) = 0 := by
              rw [Finset.sum_sub_distrib, ντ.sum_eq_one, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]
              have hS : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              field_simp [hS]; ring
            have hpt_max : ∀ s : Seed,
                max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 =
                (1 / 2 : ℝ) * (|ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)| +
                  (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ))) := by
              intro s
              by_cases h : 0 ≤ ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)
              · rw [max_eq_left h, abs_of_nonneg h]; ring
              · rw [max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h)]; ring
            simp_rw [hpt_max, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_diff, add_zero]
            rfl
          rw [← hpos_part, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun s _ => ?_)
          have h1 : ντ.prob s ≤ (1 : ℝ) / (Fintype.card Seed : ℝ) +
              max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 := by
            linarith [le_max_left (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0]
          have h2 : max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 * f_s s ≤
              max (ντ.prob s - (1 : ℝ) / (Fintype.card Seed : ℝ)) 0 :=
            mul_le_of_le_one_right (le_max_right _ _) (hf_le1 s)
          nlinarith [hf_nn s]
        have hunif_eq : ∑ s : Seed, ((1 : ℝ) / (Fintype.card Seed : ℝ)) * f_s s =
            FinDist.tvd (leakedExtDist μXτ (gAlice τ) Ext) (leakedIdealDist μXτ (gAlice τ)) := by
          unfold f_s FinDist.tvd
          have hreidx3 : ∀ f : Leak × Seed × Out → ℝ,
              ∑ z : Leak × Seed × Out, f z = ∑ s : Seed, ∑ lo : Leak × Out, f (lo.1, s, lo.2) := by
            intro f
            let e : Leak × Seed × Out ≃ Seed × (Leak × Out) :=
              { toFun := fun ⟨l, s, o⟩ => (s, (l, o))
                invFun := fun ⟨s, l, o⟩ => (l, s, o)
                left_inv := fun ⟨_, _, _⟩ => rfl
                right_inv := fun ⟨_, _, _⟩ => rfl }
            exact (Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun ⟨_, _, _⟩ => rfl)).trans
              (Fintype.sum_prod_type _)
          rw [hreidx3, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← mul_assoc, mul_comm ((1 : ℝ) / (Fintype.card Seed : ℝ)), mul_assoc]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ⟨l, o⟩ _ => ?_)
          have hL : (leakedExtDist μXτ (gAlice τ) Ext).prob (l, s, o) =
              ((1 : ℝ) / (Fintype.card Seed : ℝ)) * (μXτ.map (fun x => (gAlice τ x, Ext s x))).prob (l, o) := by
            unfold leakedExtDist FinDist.map FinDist.prod FinDist.univUniform; dsimp only
            rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases h1 : gAlice τ x = l <;> by_cases h2 : Ext s x = o
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            · intro s' _ hs'
              refine Finset.sum_eq_zero (fun x _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ s) hm
          have hR : (leakedIdealDist μXτ (gAlice τ)).prob (l, s, o) =
              ((1 : ℝ) / (Fintype.card Seed : ℝ)) * ((μXτ.map (gAlice τ)).prod FinDist.univUniform).prob (l, o) := by
            rw [leakedIdealDist_prob]
            unfold FinDist.prod FinDist.univUniform marginalProb FinDist.map; dsimp only
            rw [Fintype.card_prod, Nat.cast_mul]; ring
          rw [hL, hR, ← mul_sub, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ (1 : ℝ) / (Fintype.card Seed : ℝ) by positivity)]
        have hμXτ_ent : μXτ.HasMinEntropy (kX - Real.logb 2 (1 / δ_T)) := by
          have hdropT : (2 : ℝ) ^ (-kX) / δ_T ≤ (2 : ℝ) ^ (-(kX - Real.logb 2 (1 / δ_T))) := by
            have hpow : (2 : ℝ) ^ (Real.logb 2 (1 / δ_T)) = 1 / δ_T :=
              Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
            rw [show -(kX - Real.logb 2 (1 / δ_T)) = -kX + Real.logb 2 (1 / δ_T) by ring,
              Real.rpow_add (by norm_num), hpow, div_eq_mul_one_div]
          exact condPredDist_minEntropy μX (A τ) hA_pos kX (kX - Real.logb 2 (1 / δ_T)) δ_T
            hkX hAge hδT hdropT
        have hdropL : (2 : ℝ) ^ (-(kX - Real.logb 2 (1 / δ_T))) / δ_L ≤ (2 : ℝ) ^ (-kX') := by
          have hpow : (2 : ℝ) ^ (Real.logb 2 (1 / δ_T)) = 1 / δ_T :=
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
          rw [show -(kX - Real.logb 2 (1 / δ_T)) = -kX + Real.logb 2 (1 / δ_T) by ring,
            Real.rpow_add (by norm_num), hpow]
          have heq : (2 : ℝ) ^ (-kX) * (1 / δ_T) / δ_L = (2 : ℝ) ^ (-kX) / (δ_T * δ_L) := by ring
          rw [heq]; exact hdrop
        have hcond_ext := cond_strongExt_tvd μXτ (gAlice τ) Ext
          (kX - Real.logb 2 (1 / δ_T)) kX' δ_L ε hμXτ_ent hδL hε hdropL hExt
        rw [hX_fiber, hν_eq]
        have hcomb : ∑ s : Seed, ντ.prob s * f_s s ≤
            FinDist.tvd ντ FinDist.univUniform + ((Fintype.card Leak : ℝ) * δ_L + ε) := by
          linarith [hstep_nu, hunif_eq, hcond_ext]
        have hmul := mul_le_mul_of_nonneg_left hcomb hτ.le
        change marginalProb μXY T τ * (∑ s : Seed, ντ.prob s * f_s s) ≤ _
        linarith
    · simp only [hτ, ↓reduceDIte]
      have h0 : marginalProb μXY T τ = 0 :=
        le_antisymm (not_lt.mp hτ) (marginalProb_nonneg μXY T τ)
      simp [h0]
  have hbad_T : (∑ τ : Hist, if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0) ≤
      (Fintype.card Hist : ℝ) * δ_T := by
    calc
      ∑ τ : Hist, (if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0)
        ≤ ∑ _τ : Hist, δ_T := by
            refine Finset.sum_le_sum (fun τ _ => ?_)
            split_ifs with hlt
            · rw [marginalProb_rectMap μX μY T A B hAB τ]
              have hB1 : μY.event (B τ) ≤ 1 := by
                unfold FinDist.event
                rw [← μY.sum_eq_one]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => μY.nonneg _)
              have hAnn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun _ _ => μX.nonneg _)
              nlinarith
            · exact hδT.le
      _ = (Fintype.card Hist : ℝ) * δ_T := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_marg : ∑ τ : Hist, marginalProb μXY T τ = 1 := sum_marginalProb μXY T
  calc
    ∑ τ : Hist, (if hτ : 0 < marginalProb μXY T τ then
        marginalProb μXY T τ *
          FinDist.tvd
            ((condDist μXY T τ hτ).map (fun p => ((sBob τ p.2, gAlice τ p.1), Ext (sBob τ p.2) p.1)))
            (((condDist μXY T τ hτ).map (fun p => (sBob τ p.2, gAlice τ p.1))).prod FinDist.univUniform)
      else 0)
      ≤ ∑ τ : Hist, ((if hτ : 0 < marginalProb μXY T τ then
            marginalProb μXY T τ *
              FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
          else 0) +
          (if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0) +
          marginalProb μXY T τ * ((Fintype.card Leak : ℝ) * δ_L + ε)) :=
        Finset.sum_le_sum (fun τ _ => hfiber_bound τ)
    _ = (∑ τ : Hist, if hτ : 0 < marginalProb μXY T τ then
            marginalProb μXY T τ *
              FinDist.tvd ((condDist μXY T τ hτ).map (fun p => sBob τ p.2)) FinDist.univUniform
          else 0) +
        (∑ τ : Hist, if μX.event (A τ) < δ_T then marginalProb μXY T τ else 0) +
        (∑ τ : Hist, marginalProb μXY T τ) * ((Fintype.card Leak : ℝ) * δ_L + ε) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ η + (Fintype.card Hist : ℝ) * δ_T + 1 * ((Fintype.card Leak : ℝ) * δ_L + ε) := by
        rw [hsum_marg]; linarith [hη_decomp, hbad_T]
    _ = η + (Fintype.card Hist : ℝ) * δ_T + (Fintype.card Leak : ℝ) * δ_L + ε := by ring

end RectangleMapProtocol

end Erdos78CZ16

end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

section SymmetricBobStep

lemma isRectMap_swap {α β γ : Type*} {T : α × β → γ} (hT : IsRectMap T) :
    IsRectMap (fun p : β × α => T p.swap) := by
  obtain ⟨A, B, hAB⟩ := hT
  exact ⟨B, A, fun y x τ => by dsimp only; rw [Prod.swap_prod_mk, hAB x y τ, and_comm]⟩

lemma prod_map_swap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μX : FinDist α) (μY : FinDist β) :
    (μX.prod μY).map Prod.swap = μY.prod μX := by
  have hp : ((μX.prod μY).map Prod.swap).prob = (μY.prod μX).prob := by
    funext ⟨y, x⟩
    unfold FinDist.map FinDist.prod; dsimp only
    rw [Finset.sum_filter, Finset.sum_eq_single (x, y)]
    · simp [mul_comm]
    · intro ⟨x', y'⟩ _ hne
      have : (y', x') ≠ (y, x) := fun h => hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin : ∀ {u v : FinDist (β × α)}, u.prob = v.prob → u = v := by intro u v h; cases u; cases v; congr
  exact hfin hp

theorem interactive_bob_ext_step
    {α β Hist Seed Leak Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Seed] [Fintype Leak] [Fintype Out]
    [Nonempty Seed] [Nonempty Out]
    [DecidableEq α] [DecidableEq β] [DecidableEq Hist] [DecidableEq Seed] [DecidableEq Leak] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sAlice : Hist → α → Seed) (gBob : Hist → β → Leak)
    (ExtY : Seed → β → Out)
    (kY kY' δ_T δ_L ε η : ℝ)
    (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hExt : IsStrongSeededExt ExtY kY' ε)
    (hS : FinDist.tvd ((μX.prod μY).map (fun p => (T p, sAlice (T p) p.1)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let T_new : α × β → (Hist × Seed) × Leak :=
      fun p => ((T p, sAlice (T p) p.1), gBob (T p) p.2)
    FinDist.tvd
      ((μX.prod μY).map (fun p => (T_new p, ExtY (sAlice (T p) p.1) p.2)))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤
    η + (Fintype.card Hist : ℝ) * δ_T + (Fintype.card Leak : ℝ) * δ_L + ε := by
  intro T_new
  let T' : β × α → Hist := fun p => T p.swap
  have hT' : IsRectMap T' := isRectMap_swap hT
  have hS' : FinDist.tvd ((μY.prod μX).map (fun p => (T' p, sAlice (T' p) p.2)))
      (((μY.prod μX).map T').prod FinDist.univUniform) ≤ η := by
    rw [← prod_map_swap μX μY, finDist_map_comp, finDist_map_comp]
    exact hS
  have hres := interactive_alice_ext_step μY μX T' hT' sAlice gBob ExtY
    kY kY' δ_T δ_L ε η hkY hδT hδL hε hdrop hExt hS'
  dsimp only at hres
  rw [← prod_map_swap μX μY, finDist_map_comp, finDist_map_comp] at hres
  exact hres

theorem tvd_append_bob_to_alice_uniform
    {α β Hist Extra Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Extra] [Fintype Out]
    [Nonempty Out]
    [DecidableEq Hist] [DecidableEq Extra] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sAlice : Hist → α → Out) (gBob : Hist → β → Extra) (η : ℝ)
    (hS : FinDist.tvd ((μX.prod μY).map (fun p => (T p, sAlice (T p) p.1)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let T_new : α × β → Hist × Extra := fun p => (T p, gBob (T p) p.2)
    FinDist.tvd ((μX.prod μY).map (fun p => (T_new p, sAlice (T p) p.1)))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤ η := by
  classical
  intro T_new
  obtain ⟨A, B, hAB⟩ := hT
  let μXY := μX.prod μY
  have heq : FinDist.tvd (μXY.map (fun p => (T_new p, sAlice (T p) p.1)))
      ((μXY.map T_new).prod FinDist.univUniform) =
      FinDist.tvd (μXY.map (fun p => (T p, sAlice (T p) p.1)))
        ((μXY.map T).prod FinDist.univUniform) := by
    unfold FinDist.tvd
    let eR : (Hist × Extra) × Out ≃ Hist × (Extra × Out) :=
      { toFun := fun ⟨⟨τ, e⟩, o⟩ => (τ, (e, o))
        invFun := fun ⟨τ, ⟨e, o⟩⟩ => ((τ, e), o)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have hreidx : ∀ f : (Hist × Extra) × Out → ℝ,
        ∑ z, f z = ∑ τ : Hist, ∑ eo : Extra × Out, f ((τ, eo.1), eo.2) := fun f =>
      (Fintype.sum_equiv eR f (fun p => f (eR.symm p)) (fun ⟨⟨_, _⟩, _⟩ => rfl)).trans
        (Fintype.sum_prod_type _)
    rw [hreidx, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    have hpt_L : ∀ e : Extra,
        (μXY.map (fun p => (T_new p, sAlice (T p) p.1))).prob ((τ, e), o) =
        μX.event (fun x => A τ x ∧ sAlice τ x = o) * μY.event (fun y => B τ y ∧ gBob τ y = e) := by
      intro e
      unfold μXY T_new FinDist.map FinDist.prod FinDist.event; dsimp only
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hA : A τ x ∧ sAlice τ x = o
      · simp only [hA, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hB : B τ y ∧ gBob τ y = e
        · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hA.1, hB.1⟩
          simp [hTxy, hA.2, hB.2, hB]
        · have hne : ((T (x, y), gBob (T (x, y)) y), sAlice (T (x, y)) x) ≠ ((τ, e), o) := by
            intro h; apply hB
            have hTxy : T (x, y) = τ := congrArg (fun q => q.1.1) h
            have hg : gBob (T (x, y)) y = e := congrArg (fun q => q.1.2) h
            exact ⟨((hAB x y τ).mp hTxy).2, hTxy ▸ hg⟩
          simp [hB, hne]
      · simp only [hA, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        have hne : ((T (x, y), gBob (T (x, y)) y), sAlice (T (x, y)) x) ≠ ((τ, e), o) := by
          intro h; apply hA
          have hTxy : T (x, y) = τ := congrArg (fun q => q.1.1) h
          have hs : sAlice (T (x, y)) x = o := congrArg Prod.snd h
          exact ⟨((hAB x y τ).mp hTxy).1, hTxy ▸ hs⟩
        simp [hne]
    have hpt_R : ∀ e : Extra,
        ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob ((τ, e), o) =
        (μX.event (A τ) * (1 : ℝ) / (Fintype.card Out : ℝ)) * μY.event (fun y => B τ y ∧ gBob τ y = e) := by
      intro e
      unfold μXY T_new FinDist.prod FinDist.map FinDist.univUniform FinDist.event; dsimp only
      have h1 : (∑ p ∈ Finset.univ.filter (fun p : α × β => (T p, gBob (T p) p.2) = (τ, e)),
          μX.prob p.1 * μY.prob p.2) =
          (∑ x ∈ Finset.univ.filter (A τ), μX.prob x) *
          (∑ y ∈ Finset.univ.filter (fun y => B τ y ∧ gBob τ y = e), μY.prob y) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hA : A τ x
        · simp only [hA, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hB : B τ y ∧ gBob τ y = e
          · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hA, hB.1⟩
            simp [hTxy, hB.2, hB]
          · have hne : (T (x, y), gBob (T (x, y)) y) ≠ (τ, e) := by
              intro h; apply hB
              have hTxy : T (x, y) = τ := congrArg Prod.fst h
              have hg : gBob (T (x, y)) y = e := congrArg Prod.snd h
              exact ⟨((hAB x y τ).mp hTxy).2, hTxy ▸ hg⟩
            simp [hB, hne]
        · simp only [hA, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero (fun y _ => ?_)
          have hne : (T (x, y), gBob (T (x, y)) y) ≠ (τ, e) := fun h =>
            hA ((hAB x y τ).mp (congrArg Prod.fst h)).1
          simp [hne]
      rw [h1]; ring
    have hsum_Y : ∑ e : Extra, μY.event (fun y => B τ y ∧ gBob τ y = e) = μY.event (B τ) := by
      unfold FinDist.event
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hB : B τ y
      · simp only [hB, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (gBob τ y)]
        · simp
        · intro e' _ he'; simp [Ne.symm he']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hB]
    have hpt_main_L : (μXY.map (fun p => (T p, sAlice (T p) p.1))).prob (τ, o) =
        μX.event (fun x => A τ x ∧ sAlice τ x = o) * μY.event (B τ) := by
      unfold μXY FinDist.map FinDist.prod FinDist.event; dsimp only
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hA : A τ x ∧ sAlice τ x = o
      · simp only [hA, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hB : B τ y
        · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hA.1, hB⟩
          simp [hTxy, hA.2, hB]
        · have hne : (T (x, y), sAlice (T (x, y)) x) ≠ (τ, o) := fun h =>
            hB ((hAB x y τ).mp (congrArg Prod.fst h)).2
          simp [hB, hne]
      · simp only [hA, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        have hne : (T (x, y), sAlice (T (x, y)) x) ≠ (τ, o) := by
          intro h; apply hA
          have hTxy : T (x, y) = τ := congrArg Prod.fst h
          have hs : sAlice (T (x, y)) x = o := congrArg Prod.snd h
          exact ⟨((hAB x y τ).mp hTxy).1, hTxy ▸ hs⟩
        simp [hne]
    have hpt_main_R : ((μXY.map T).prod (FinDist.univUniform (α := Out))).prob (τ, o) =
        (μX.event (A τ) * (1 : ℝ) / (Fintype.card Out : ℝ)) * μY.event (B τ) := by
      have hm := marginalProb_rectMap μX μY T A B hAB τ
      unfold μXY FinDist.prod FinDist.univUniform; dsimp only
      change marginalProb (μX.prod μY) T τ * ((1 : ℝ) / (Fintype.card Out : ℝ)) = _
      rw [hm]; ring
    have hterm : ∀ e : Extra,
        |(μXY.map (fun p => (T_new p, sAlice (T p) p.1))).prob ((τ, e), o) -
         ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob ((τ, e), o)| =
        |μX.event (fun x => A τ x ∧ sAlice τ x = o) - μX.event (A τ) * (1 : ℝ) / (Fintype.card Out : ℝ)| *
          μY.event (fun y => B τ y ∧ gBob τ y = e) := by
      intro e
      rw [hpt_L e, hpt_R e, ← sub_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ μY.event (fun y => B τ y ∧ gBob τ y = e) from
          Finset.sum_nonneg (fun _ _ => μY.nonneg _))]
    simp_rw [hterm, ← Finset.mul_sum, hsum_Y]
    rw [hpt_main_L, hpt_main_R, ← sub_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ μY.event (B τ) from
        Finset.sum_nonneg (fun _ _ => μY.nonneg _))]
  rw [heq]; exact hS

end SymmetricBobStep

section MultiBlockSeedReuseIter

def multiBlockExt {S B Z : Type*} (Ext : S → B → Z) (L : ℕ) (s : S) (w : Fin L → B) : Fin L → Z :=
  fun i => Ext s (w i)

theorem multiBlockExt_tvd {S B Z : Type*}
    [Fintype S] [Fintype B] [Fintype Z] [Nonempty S] [Nonempty Z]
    [DecidableEq S] [DecidableEq B] [DecidableEq Z]
    (Ext : S → B → Z) (δ ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (L : ℕ) (μ : FinDist (Fin L → B)),
      (∀ (i : ℕ) (hi : i < L),
        ∃ (Good : (Fin i → B) → Prop) (_ : DecidablePred Good),
          let proj : (Fin L → B) → (Fin i → B) × B :=
            fun w => (fun j => w ⟨j.val, lt_trans j.isLt hi⟩, w ⟨i, hi⟩)
          (μ.map proj).event (fun p => ¬ Good p.1) ≤ δ ∧
          ∀ (a : Fin i → B), Good a → ∀ (ha : 0 < marginalProb (μ.map proj) Prod.fst a),
            FinDist.tvd (strongExtDist ((condDist (μ.map proj) Prod.fst a ha).map Prod.snd) Ext)
              FinDist.univUniform ≤ ε) →
      FinDist.tvd (strongExtDist μ (multiBlockExt Ext L)) FinDist.univUniform ≤
        (L : ℝ) * (δ + ε)
  | 0, μ, _ => by
      have hsub : Subsingleton (Fin 0 → Z) := inferInstance
      have hcard : Fintype.card (Fin 0 → Z) = 1 := Fintype.card_unique
      have hp : (strongExtDist μ (multiBlockExt Ext 0)).prob =
          (FinDist.univUniform (α := S × (Fin 0 → Z))).prob := by
        funext ⟨s, z⟩
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform; dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · have hsub_eq : ∀ w : Fin 0 → B, multiBlockExt Ext 0 s w = z := fun _ => Subsingleton.elim _ _
          simp only [hsub_eq, and_self, ↓reduceIte, ← Finset.mul_sum, μ.sum_eq_one, mul_one,
            Fintype.card_prod, hcard, mul_one]
        · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
        · intro hm; exact absurd (Finset.mem_univ s) hm
      have h0 : FinDist.tvd (strongExtDist μ (multiBlockExt Ext 0)) FinDist.univUniform = 0 := by
        unfold FinDist.tvd; rw [hp]; simp
      simp [h0]
  | L + 1, μ, hblocks => by
      classical
      let μ_split : FinDist ((Fin L → B) × B) := μ.map (finSuccSplit L)
      obtain ⟨GoodL, decGoodL, hbadL, hgoodL⟩ := hblocks L (Nat.lt_succ_self L)
      have hproj_eq : (fun w : Fin (L + 1) → B =>
          (fun j : Fin L => w ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self L)⟩, w ⟨L, Nat.lt_succ_self L⟩)) =
          (finSuccSplit L : (Fin (L + 1) → B) → (Fin L → B) × B) := by
        funext w; apply Prod.ext
        · funext j; rfl
        · rfl
      rw [hproj_eq] at hbadL hgoodL
      have hIH : FinDist.tvd (strongExtDist (μ_split.map Prod.fst) (multiBlockExt Ext L))
          FinDist.univUniform ≤ (L : ℝ) * (δ + ε) := by
        apply multiBlockExt_tvd Ext δ ε hε L (μ_split.map Prod.fst)
        intro i hi
        obtain ⟨Gi, decGi, hb, hg⟩ := hblocks i (Nat.lt_succ_of_lt hi)
        refine ⟨Gi, decGi, ?_, ?_⟩
        · have hmap_eq : (μ_split.map Prod.fst).map (fun w : Fin L → B =>
              (fun j : Fin i => w ⟨j.val, lt_trans j.isLt hi⟩, w ⟨i, hi⟩)) =
              μ.map (fun w : Fin (L + 1) → B =>
                (fun j : Fin i => w ⟨j.val, lt_trans j.isLt (Nat.lt_succ_of_lt hi)⟩, w ⟨i, Nat.lt_succ_of_lt hi⟩)) := by
            unfold μ_split; rw [finDist_map_comp, finDist_map_comp]; rfl
          rw [hmap_eq]; exact hb
        · have hmap_eq : (μ_split.map Prod.fst).map (fun w : Fin L → B =>
              (fun j : Fin i => w ⟨j.val, lt_trans j.isLt hi⟩, w ⟨i, hi⟩)) =
              μ.map (fun w : Fin (L + 1) → B =>
                (fun j : Fin i => w ⟨j.val, lt_trans j.isLt (Nat.lt_succ_of_lt hi)⟩, w ⟨i, Nat.lt_succ_of_lt hi⟩)) := by
            unfold μ_split; rw [finDist_map_comp, finDist_map_comp]; rfl
          rw [hmap_eq]; exact hg
      have hstep := seed_reuse_step_tvd μ_split (multiBlockExt Ext L) Ext GoodL
        δ ((L : ℝ) * (δ + ε)) ε hε hbadL hgoodL hIH
      let eOut : S × ((Fin L → Z) × Z) ≃ S × (Fin (L + 1) → Z) :=
        Equiv.prodCongr (Equiv.refl S) (finSuccSplit L).symm
      have hLHS_eq : (strongExtDist μ_split (fun s p => (multiBlockExt Ext L s p.1, Ext s p.2))).map eOut =
          strongExtDist μ (multiBlockExt Ext (L + 1)) := by
        unfold strongExtDist μ_split
        have h1 : ((FinDist.univUniform (α := S)).prod (μ.map (finSuccSplit L))) =
            ((FinDist.univUniform (α := S)).prod μ).map (fun p => (p.1, finSuccSplit L p.2)) := by
          have hp : ((FinDist.univUniform (α := S)).prod (μ.map (finSuccSplit L))).prob =
              (((FinDist.univUniform (α := S)).prod μ).map (fun p => (p.1, finSuccSplit L p.2))).prob := by
            funext ⟨s, ab⟩; unfold FinDist.prod FinDist.map; dsimp only
            rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
              Finset.sum_eq_single s]
            · refine Finset.sum_congr rfl (fun w _ => by by_cases h : finSuccSplit L w = ab <;> simp [h])
            · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
            · intro hm; exact absurd (Finset.mem_univ s) hm
          have hfin : ∀ {u v : FinDist (S × ((Fin L → B) × B))}, u.prob = v.prob → u = v := by
            intro u v h; cases u; cases v; congr
          exact hfin hp
        rw [h1, finDist_map_comp, finDist_map_comp]
        congr 1; funext ⟨s, w⟩
        simp only [Function.comp, eOut, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
        congr 1; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [finSuccSplit, multiBlockExt]
        · intro j; simp [finSuccSplit, multiBlockExt, Fin.init]
      rw [← hLHS_eq, ← map_univUniform_equiv eOut, tvd_map_equiv eOut]
      push_cast; linarith

end MultiBlockSeedReuseIter

section CGL16FlipFlop

def cglFlipFlopStep {SrcX SrcY QState SeedS SeedR : Type*}
    (sliceQ : QState → SeedS)
    (ExtW : SeedS → SrcX → SeedR)
    (ExtQ : SeedR → QState → SeedS)
    (ExtY : SeedR → SrcY → QState)
    (x : SrcX) (y : SrcY) (b : Bool) (q : QState) : QState :=
  let s1 := sliceQ q
  let r1 := ExtW s1 x
  let s2 := ExtQ r1 q
  let r2 := ExtW s2 x
  let q_bar := ExtY (if b then r2 else r1) y
  let s1_bar := sliceQ q_bar
  let r1_bar := ExtW s1_bar x
  let s2_bar := ExtQ r1_bar q_bar
  let r2_bar := ExtW s2_bar x
  ExtY (if b then r1_bar else r2_bar) y

def cglFlipFlopIter {SrcX SrcY QState SeedS SeedR : Type*}
    (sliceQ : QState → SeedS)
    (ExtW : SeedS → SrcX → SeedR)
    (ExtQ : SeedR → QState → SeedS)
    (ExtY : SeedR → SrcY → QState)
    (x : SrcX) (y : SrcY) : ∀ {a : ℕ}, (Fin a → Bool) → QState → QState
  | 0, _, q => q
  | _ + 1, adv, q =>
      cglFlipFlopIter sliceQ ExtW ExtQ ExtY x y (Fin.tail adv)
        (cglFlipFlopStep sliceQ ExtW ExtQ ExtY x y (adv 0) q)

end CGL16FlipFlop

end Erdos78CZ16

end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

theorem tvd_append_alice_to_bob_uniform
    {α β Hist Out Extra : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Out] [Fintype Extra]
    [Nonempty Out]
    [DecidableEq α] [DecidableEq β] [DecidableEq Hist] [DecidableEq Out] [DecidableEq Extra]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (qBob : Hist → β → Out) (gAlice : Hist → α → Extra) (η : ℝ)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    FinDist.tvd
      ((μX.prod μY).map (fun p => ((T p, gAlice (T p) p.1), qBob (T p) p.2)))
      (((μX.prod μY).map (fun p => (T p, gAlice (T p) p.1))).prod FinDist.univUniform) ≤ η := by
  let T' : β × α → Hist := fun p => T p.swap
  have hT' : IsRectMap T' := isRectMap_swap hT
  have hQ' : FinDist.tvd ((μY.prod μX).map (fun p => (T' p, qBob (T' p) p.1)))
      (((μY.prod μX).map T').prod FinDist.univUniform) ≤ η := by
    rw [← prod_map_swap μX μY, finDist_map_comp, finDist_map_comp]
    exact hQ
  have hres := tvd_append_bob_to_alice_uniform μY μX T' hT' qBob gAlice η hQ'
  dsimp only at hres
  rw [← prod_map_swap μX μY, finDist_map_comp, finDist_map_comp] at hres
  exact hres

lemma tvd_eq_sum_max_zero_sub {α : Type*} [Fintype α] (μ ν : FinDist α) :
    FinDist.tvd μ ν = ∑ a : α, max 0 (μ.prob a - ν.prob a) := by
  have hsum0 : ∑ a : α, (μ.prob a - ν.prob a) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  have hpt : ∀ a : α, 2 * max 0 (μ.prob a - ν.prob a) = |μ.prob a - ν.prob a| + (μ.prob a - ν.prob a) := by
    intro a
    by_cases h : 0 ≤ μ.prob a - ν.prob a
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · push Not at h; rw [max_eq_left h.le, abs_of_neg h]; ring
  have h2 : 2 * ∑ a : α, max 0 (μ.prob a - ν.prob a) = ∑ a : α, |μ.prob a - ν.prob a| := by
    rw [Finset.mul_sum]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, hsum0, add_zero]
  unfold FinDist.tvd
  linarith

lemma sum_mul_le_uniform_add_max_pos {ι : Type*} [Fintype ι]
    (a f : ι → ℝ) (u : ℝ)
    (ha : ∀ l, 0 ≤ a l) (hu : 0 ≤ u) (hf0 : ∀ l, 0 ≤ f l) (hf1 : ∀ l, f l ≤ 1) :
    ∑ l : ι, a l * f l ≤ u * (∑ l : ι, f l) + max 0 ((∑ l : ι, a l) - u) := by
  classical
  have hsplit : ∀ l : ι, a l * f l ≤ u * f l + max 0 (a l - u) := by
    intro l
    by_cases h : a l ≤ u
    · rw [max_eq_left (sub_nonpos.mpr h), add_zero]
      exact mul_le_mul_of_nonneg_right h (hf0 l)
    · push Not at h
      rw [max_eq_right (sub_nonneg.mpr h.le)]
      have h1 : (a l - u) * f l ≤ (a l - u) * 1 :=
        mul_le_mul_of_nonneg_left (hf1 l) (sub_nonneg.mpr h.le)
      linarith
  have hsum1 : ∑ l : ι, a l * f l ≤ u * (∑ l : ι, f l) + ∑ l : ι, max 0 (a l - u) := by
    calc ∑ l : ι, a l * f l
        ≤ ∑ l : ι, (u * f l + max 0 (a l - u)) := Finset.sum_le_sum (fun l _ => hsplit l)
      _ = u * (∑ l : ι, f l) + ∑ l : ι, max 0 (a l - u) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpos_sum : ∑ l : ι, max 0 (a l - u) ≤ max 0 ((∑ l : ι, a l) - u) := by
    let I := Finset.univ.filter (fun l : ι => u < a l)
    have hI : ∑ l : ι, max 0 (a l - u) = ∑ l ∈ I, (a l - u) := by
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl (fun l hl => ?_)
        have hlt : u < a l := (Finset.mem_filter.mp hl).2
        exact max_eq_right (sub_nonneg.mpr hlt.le)
      · intro l _ hl
        have hle : a l ≤ u := by
          by_contra hlt; push Not at hlt
          exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
        exact max_eq_left (sub_nonpos.mpr hle)
    rw [hI]
    by_cases hne : I.Nonempty
    · have hcard : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hne.card_pos
      have hsub : ∑ l ∈ I, a l ≤ ∑ l : ι, a l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun l _ _ => ha l)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hu_le : u ≤ (I.card : ℝ) * u := by nlinarith
      exact (by linarith : ∑ l ∈ I, a l - (I.card : ℝ) * u ≤ (∑ l : ι, a l) - u).trans (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact le_max_left _ _
  linarith

theorem interactive_alice_ext_step_corr_bob
    {α β Hist Seed BobLeak AliceLeak Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Seed]
    [Fintype BobLeak] [Fintype AliceLeak] [Fintype Out]
    [Nonempty Seed] [Nonempty Out]
    [DecidableEq Hist] [DecidableEq Seed] [DecidableEq BobLeak]
    [DecidableEq AliceLeak] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sBob : Hist → β → Seed) (lBob : Hist → β → BobLeak)
    (gAlice : Hist → BobLeak → α → AliceLeak)
    (Ext : Seed → α → Out)
    (kX kX' δ_T δ_L ε η : ℝ)
    (hkX : μX.HasMinEntropy kX)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hExt : IsStrongSeededExt Ext kX' ε)
    (hS : FinDist.tvd ((μX.prod μY).map (fun p => (T p, sBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let T_new : α × β → (Hist × (Seed × BobLeak)) × AliceLeak :=
      fun p => ((T p, (sBob (T p) p.2, lBob (T p) p.2)), gAlice (T p) (lBob (T p) p.2) p.1)
    FinDist.tvd
      ((μX.prod μY).map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1)))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤
    η + (Fintype.card Hist : ℝ) * δ_T +
      (Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε) := by
  classical
  intro T_new
  let μXY := μX.prod μY
  let pT : Hist → ℝ := fun τ => (μXY.map T).prob τ
  obtain ⟨A, B, hAB⟩ := hT
  have hOut_pos : (0 : ℝ) < (Fintype.card Out : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSeed_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_event : ∀ τ, (μX.event (A τ)) * (μY.event (B τ)) = pT τ := by
    intro τ
    exact (marginalProb_rectMap μX μY T A B hAB τ).symm
  have hLHS_eq : FinDist.tvd (μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1)))
        ((μXY.map T_new).prod (FinDist.univUniform (α := Out))) =
      ∑ τ : Hist, ∑ s : Seed, ∑ l : BobLeak,
        μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
          ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
            |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
              μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|) := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hP : ∀ v o, (μXY.map (fun p => (T_new p, Ext (sBob (T p) p.2) p.1))).prob
          ((((τ, (s, l)), v), o)) =
        μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) *
          μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := by
      intro v o
      unfold FinDist.map FinDist.event μXY FinDist.prod T_new
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hiff : ((((T (x, y), (sBob (T (x, y)) y, lBob (T (x, y)) y)),
            gAlice (T (x, y)) (lBob (T (x, y)) y) x), Ext (sBob (T (x, y)) y) x) =
            (((τ, (s, l)), v), o)) ↔
          ((A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) ∧ (B τ y ∧ sBob τ y = s ∧ lBob τ y = l)) := by
        constructor
        · intro h
          have h1 : T (x, y) = τ := by simpa using congrArg (fun z => z.1.1.1) h
          have h2 : sBob (T (x, y)) y = s := by simpa using congrArg (fun z => z.1.1.2.1) h
          have h3 : lBob (T (x, y)) y = l := by simpa using congrArg (fun z => z.1.1.2.2) h
          have h4 : gAlice (T (x, y)) (lBob (T (x, y)) y) x = v := by
            simpa using congrArg (fun z => z.1.2) h
          have h5 : Ext (sBob (T (x, y)) y) x = o := by simpa using congrArg Prod.snd h
          rw [h1] at h2 h3 h4 h5
          rw [h3] at h4; rw [h2] at h5
          exact ⟨⟨((hAB x y τ).mp h1).1, h4, h5⟩, ⟨((hAB x y τ).mp h1).2, h2, h3⟩⟩
        · rintro ⟨⟨hAx, hv, ho⟩, ⟨hBy, hs, hl⟩⟩
          have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
          simp [hTxy, hs, hl, hv, ho]
      by_cases hc : (A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) ∧ (B τ y ∧ sBob τ y = s ∧ lBob τ y = l)
      · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
      · rw [if_neg (mt hiff.mp hc)]
        by_cases hc1 : A τ x ∧ gAlice τ l x = v ∧ Ext s x = o
        · have hc2 : ¬(B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := fun h2 => hc ⟨hc1, h2⟩
          simp [hc1, hc2]
        · simp [hc1]
    have hQ : ∀ v o, ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob
          ((((τ, (s, l)), v), o)) =
        (μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)) *
          μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := by
      intro v o
      unfold FinDist.prod FinDist.univUniform FinDist.map FinDist.event μXY T_new
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          Fintype.sum_prod_type]
      have hsum_eq : (∑ x : α, ∑ y : β,
          if ((T (x, y), (sBob (T (x, y)) y, lBob (T (x, y)) y)),
              gAlice (T (x, y)) (lBob (T (x, y)) y) x) = ((τ, (s, l)), v)
          then μX.prob x * μY.prob y else 0) =
          (∑ x : α, if A τ x ∧ gAlice τ l x = v then μX.prob x else 0) *
            (∑ y : β, if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hiff : (((T (x, y), (sBob (T (x, y)) y, lBob (T (x, y)) y)),
              gAlice (T (x, y)) (lBob (T (x, y)) y) x) = ((τ, (s, l)), v)) ↔
            ((A τ x ∧ gAlice τ l x = v) ∧ (B τ y ∧ sBob τ y = s ∧ lBob τ y = l)) := by
          constructor
          · intro h
            have h1 : T (x, y) = τ := by simpa using congrArg (fun z => z.1.1) h
            have h2 : sBob (T (x, y)) y = s := by simpa using congrArg (fun z => z.1.2.1) h
            have h3 : lBob (T (x, y)) y = l := by simpa using congrArg (fun z => z.1.2.2) h
            have h4 : gAlice (T (x, y)) (lBob (T (x, y)) y) x = v := by
              simpa using congrArg Prod.snd h
            rw [h1] at h2 h3 h4; rw [h3] at h4
            exact ⟨⟨((hAB x y τ).mp h1).1, h4⟩, ⟨((hAB x y τ).mp h1).2, h2, h3⟩⟩
          · rintro ⟨⟨hAx, hv⟩, ⟨hBy, hs, hl⟩⟩
            have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
            simp [hTxy, hs, hl, hv]
        by_cases hc : (A τ x ∧ gAlice τ l x = v) ∧ (B τ y ∧ sBob τ y = s ∧ lBob τ y = l)
        · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
        · rw [if_neg (mt hiff.mp hc)]
          by_cases hc1 : A τ x ∧ gAlice τ l x = v
          · have hc2 : ¬(B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := fun h2 => hc ⟨hc1, h2⟩
            simp [hc1, hc2]
          · simp [hc1]
      dsimp only [FinDist.prod]
      rw [hsum_eq]; ring
    simp_rw [hP, hQ, ← sub_mul, abs_mul]
    have hYnn : 0 ≤ μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) :=
      Finset.sum_nonneg (fun y _ => μY.nonneg y)
    rw [abs_of_nonneg hYnn]
    simp_rw [← Finset.sum_mul]
    ring
  rw [hLHS_eq]
  have hS_pos : ∑ τ : Hist, ∑ s : Seed,
      max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
        pT τ / (Fintype.card Seed : ℝ)) ≤ η := by
    have heq : FinDist.tvd ((μXY.map (fun p => (T p, sBob (T p) p.2))))
        ((μXY.map T).prod (FinDist.univUniform (α := Seed))) =
        ∑ τ : Hist, ∑ s : Seed,
          max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
            pT τ / (Fintype.card Seed : ℝ)) := by
      rw [tvd_eq_sum_max_zero_sub, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun τ _ => Finset.sum_congr rfl (fun s _ => ?_))
      have h1 : (μXY.map (fun p => (T p, sBob (T p) p.2))).prob (τ, s) =
          μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) := by
        unfold FinDist.map FinDist.event μXY FinDist.prod; dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
            Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hiff : ((T (x, y), sBob (T (x, y)) y) = (τ, s)) ↔ (A τ x ∧ (B τ y ∧ sBob τ y = s)) := by
          constructor
          · intro h
            have h1 : T (x, y) = τ := congrArg Prod.fst h
            have h2 : sBob (T (x, y)) y = s := congrArg Prod.snd h
            rw [h1] at h2
            exact ⟨((hAB x y τ).mp h1).1, ((hAB x y τ).mp h1).2, h2⟩
          · rintro ⟨hAx, hBy, hs⟩
            have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
            simp [hTxy, hs]
        by_cases hc : A τ x ∧ (B τ y ∧ sBob τ y = s)
        · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
        · rw [if_neg (mt hiff.mp hc)]
          by_cases hc1 : A τ x
          · have hc2 : ¬(B τ y ∧ sBob τ y = s) := fun h2 => hc ⟨hc1, h2⟩
            simp [hc1, hc2]
          · simp [hc1]
      have h2 : ((μXY.map T).prod (FinDist.univUniform (α := Seed))).prob (τ, s) =
          pT τ / (Fintype.card Seed : ℝ) := by
        unfold FinDist.prod FinDist.univUniform pT; ring
      rw [h1, h2]
    rw [← heq]; exact hS
  have htau_bound : ∀ τ : Hist,
      (∑ s : Seed, ∑ l : BobLeak,
        μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
          ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
            |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
              μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|)) ≤
      (∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
          pT τ / (Fintype.card Seed : ℝ))) +
        (if pT τ < δ_T then δ_T else 0) +
        pT τ * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε)) := by
    intro τ
    have hinner_le : ∀ (s : Seed) (l : BobLeak),
        (1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
          |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)| ≤
        μX.event (A τ) := by
      intro s l
      have htri : ∀ v o,
          |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)| ≤
          μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) +
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ) := by
        intro v o
        have h1 : 0 ≤ μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) :=
          Finset.sum_nonneg (fun x _ => μX.nonneg x)
        have h2 : 0 ≤ μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ) :=
          div_nonneg (Finset.sum_nonneg (fun x _ => μX.nonneg x)) hOut_pos.le
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
      have hsum_o : ∀ v, ∑ o : Out, μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) =
          μX.event (fun x => A τ x ∧ gAlice τ l x = v) := by
        intro v; unfold FinDist.event
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : A τ x ∧ gAlice τ l x = v
        · rw [Finset.sum_eq_single (Ext s x)]
          · simp [hx]
          · intro o _ ho; simp [Ne.symm ho]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [if_neg hx]; refine Finset.sum_eq_zero (fun o _ => by
            have hn : ¬(A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) := fun ⟨h1, h2, _⟩ => hx ⟨h1, h2⟩
            simp [hn])
      have hsum_v : ∑ v : AliceLeak, μX.event (fun x => A τ x ∧ gAlice τ l x = v) = μX.event (A τ) := by
        unfold FinDist.event
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : A τ x
        · rw [Finset.sum_eq_single (gAlice τ l x)]
          · simp [hx]
          · intro v _ hv; simp [Ne.symm hv]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hx]
      have hsum_bound : ∑ v : AliceLeak, ∑ o : Out,
          |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)| ≤
          2 * μX.event (A τ) := by
        calc ∑ v, ∑ o, |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|
            ≤ ∑ v, ∑ o, (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) +
                μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)) :=
              Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun o _ => htri v o))
          _ = ∑ v, (μX.event (fun x => A τ x ∧ gAlice τ l x = v) +
                μX.event (fun x => A τ x ∧ gAlice τ l x = v)) := by
              refine Finset.sum_congr rfl (fun v _ => ?_)
              rw [Finset.sum_add_distrib, hsum_o v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              congr 1; field_simp [hOut_pos.ne']
          _ = 2 * μX.event (A τ) := by
              rw [Finset.sum_add_distrib, hsum_v]; ring
      linarith
    have hYsum_sl : ∑ s : Seed, ∑ l : BobLeak,
        μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) = μY.event (B τ) := by
      unfold FinDist.event
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      calc ∑ l : BobLeak, ∑ s : Seed, ∑ y : β, (if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0)
          = ∑ y : β, ∑ l : BobLeak, ∑ s : Seed, (if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0) := by
            have h1 : ∀ l : BobLeak, (∑ s : Seed, ∑ y : β, if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0) =
                ∑ y : β, ∑ s : Seed, if B τ y ∧ sBob τ y = s ∧ lBob τ y = l then μY.prob y else 0 := fun _ => Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
        _ = ∑ y : β, if B τ y then μY.prob y else 0 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hy : B τ y
            · rw [Finset.sum_eq_single (lBob τ y)]
              · rw [Finset.sum_eq_single (sBob τ y)]
                · simp [hy]
                · intro s _ hs; simp [Ne.symm hs]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro l _ hl; refine Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hl])
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp [hy]
    by_cases hsmall : pT τ < δ_T
    ·
      rw [if_pos hsmall]
      have h1 : (∑ s : Seed, ∑ l : BobLeak,
          μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
            ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
              |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|)) ≤
          pT τ := by
        calc _ ≤ ∑ s : Seed, ∑ l : BobLeak,
                μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) * μX.event (A τ) :=
              Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun l _ =>
                mul_le_mul_of_nonneg_left (hinner_le s l)
                  (Finset.sum_nonneg (fun y _ => μY.nonneg y))))
          _ = μY.event (B τ) * μX.event (A τ) := by
              simp_rw [← Finset.sum_mul]; rw [hYsum_sl]
          _ = pT τ := by rw [mul_comm, hA_event τ]
      have h2 : 0 ≤ ∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
          pT τ / (Fintype.card Seed : ℝ)) :=
        Finset.sum_nonneg (fun _ _ => le_max_left _ _)
      have h3 : 0 ≤ pT τ * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε)) :=
        mul_nonneg ((μXY.map T).nonneg τ) (by positivity)
      linarith
    ·
      rw [if_neg hsmall, add_zero]
      push Not at hsmall
      have hpT_pos : 0 < pT τ := lt_of_lt_of_le hδT hsmall
      have hX_pos : 0 < μX.event (A τ) := by
        have hY_le : μY.event (B τ) ≤ 1 := by
          calc μY.event (B τ) ≤ ∑ y : β, μY.prob y :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ => μY.nonneg y)
            _ = 1 := μY.sum_eq_one
        have hX_nn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun x _ => μX.nonneg x)
        nlinarith [hA_event τ]
      have hX_ge : δ_T ≤ μX.event (A τ) := by
        have hY_le : μY.event (B τ) ≤ 1 := by
          calc μY.event (B τ) ≤ ∑ y : β, μY.prob y :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ => μY.nonneg y)
            _ = 1 := μY.sum_eq_one
        have hX_nn : 0 ≤ μX.event (A τ) := Finset.sum_nonneg (fun x _ => μX.nonneg x)
        nlinarith [hA_event τ]
      let f : Seed → BobLeak → ℝ := fun s l =>
        ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
          |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
            μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|) / μX.event (A τ)
      have hf0 : ∀ s l, 0 ≤ f s l := fun s l =>
        div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)))) hX_pos.le
      have hf1 : ∀ s l, f s l ≤ 1 := fun s l =>
        (div_le_one hX_pos).mpr (hinner_le s l)
      have hmin_max : ∀ s : Seed,
          (∑ l : BobLeak,
            μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
              ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
                |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                  μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|)) ≤
          (pT τ / (Fintype.card Seed : ℝ)) * (∑ l : BobLeak, f s l) +
            max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
              pT τ / (Fintype.card Seed : ℝ)) := by
        intro s
        let a : BobLeak → ℝ := fun l =>
          μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l)
        have ha_nn : ∀ l, 0 ≤ a l := fun l =>
          mul_nonneg hX_pos.le (Finset.sum_nonneg (fun y _ => μY.nonneg y))
        have hLHS_s : (∑ l : BobLeak,
            μY.event (fun y => B τ y ∧ sBob τ y = s ∧ lBob τ y = l) *
              ((1 / 2 : ℝ) * ∑ v : AliceLeak, ∑ o : Out,
                |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                  μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|)) =
            ∑ l : BobLeak, a l * f s l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          dsimp only [a, f]
          rw [mul_comm (μX.event (A τ)), mul_assoc, mul_div_cancel₀ _ hX_pos.ne']
        have hsum_a : ∑ l : BobLeak, a l =
            μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) := by
          dsimp only [a]; rw [← Finset.mul_sum]; congr 1
          unfold FinDist.event
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hy : B τ y ∧ sBob τ y = s
          · rw [Finset.sum_eq_single (lBob τ y)]
            · simp [hy]
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l _ => by
              have hn : ¬(B τ y ∧ sBob τ y = s ∧ lBob τ y = l) := fun ⟨h1, h2, _⟩ => hy ⟨h1, h2⟩
              simp [hn])
        rw [hLHS_s, ← hsum_a]
        exact sum_mul_le_uniform_add_max_pos a (f s) (pT τ / (Fintype.card Seed : ℝ))
          ha_nn (div_nonneg hpT_pos.le hSeed_pos.le) (hf0 s) (hf1 s)
      have hl_bound : ∀ l : BobLeak,
          (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed, f s l ≤
            (Fintype.card AliceLeak : ℝ) * δ_L + ε := by
        intro l
        have hswap : (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed, f s l =
            ∑ v : AliceLeak,
              (1 / μX.event (A τ)) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|) := by
          dsimp only [f]
          simp_rw [Finset.mul_sum, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun o _ => ?_))
          ring
        rw [hswap]
        have hv_bound : ∀ v : AliceLeak,
            (1 / μX.event (A τ)) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
              (1 / 2 : ℝ) * ∑ o : Out,
                |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                  μX.event (fun x => A τ x ∧ gAlice τ l x = v) / (Fintype.card Out : ℝ)|) ≤
            (if μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ) < δ_L then δ_L else 0) +
              (μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ)) * ε := by
          intro v
          set p_v := μX.event (fun x => A τ x ∧ gAlice τ l x = v)
          by_cases hvs : p_v / μX.event (A τ) < δ_L
          · rw [if_pos hvs]
            have hEach : ∀ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)| ≤ p_v := by
              intro s
              have hso : ∑ o : Out, μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) = p_v := by
                dsimp only [p_v]; unfold FinDist.event
                simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                by_cases hx : A τ x ∧ gAlice τ l x = v
                · rw [Finset.sum_eq_single (Ext s x)]
                  · simp [hx]
                  · intro o _ ho; simp [Ne.symm ho]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · rw [if_neg hx]; refine Finset.sum_eq_zero (fun o _ => by
                    have hn : ¬(A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) := fun ⟨h1, h2, _⟩ => hx ⟨h1, h2⟩
                    simp [hn])
              have hsum2 : ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)| ≤ 2 * p_v := by
                calc _ ≤ ∑ o : Out, (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) +
                          p_v / (Fintype.card Out : ℝ)) :=
                      Finset.sum_le_sum (fun o _ => by
                        have h1 : 0 ≤ μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) :=
                          Finset.sum_nonneg (fun x _ => μX.nonneg x)
                        have h2 : 0 ≤ p_v / (Fintype.card Out : ℝ) :=
                          div_nonneg (Finset.sum_nonneg (fun x _ => μX.nonneg x)) hOut_pos.le
                        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2]))
                  _ = 2 * p_v := by
                      rw [Finset.sum_add_distrib, hso, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                      field_simp [hOut_pos.ne']; ring
              linarith
            have havg : (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)| ≤ p_v := by
              calc _ ≤ (1 / (Fintype.card Seed : ℝ)) * ∑ _s : Seed, p_v :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hEach s)) (by positivity)
                _ = p_v := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hSeed_pos.ne']
            have hterm1 : (1 / μX.event (A τ)) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)|) ≤ p_v / μX.event (A τ) := by
              have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 1 / μX.event (A τ))
              linarith [show (1 / μX.event (A τ)) * p_v = p_v / μX.event (A τ) by ring]
            have hterm2 : 0 ≤ (p_v / μX.event (A τ)) * ε :=
              mul_nonneg (div_nonneg (Finset.sum_nonneg (fun x _ => μX.nonneg x)) hX_pos.le) hε
            linarith
          ·
            rw [if_neg hvs, zero_add]
            push Not at hvs
            have hpv_ge : δ_T * δ_L ≤ p_v := by
              have h1 : δ_L * μX.event (A τ) ≤ p_v := (le_div_iff₀ hX_pos).mp hvs
              nlinarith
            have hpv_pos : 0 < p_v := lt_of_lt_of_le (mul_pos hδT hδL) hpv_ge
            let μXv := condPredDist μX (fun x => A τ x ∧ gAlice τ l x = v) hpv_pos
            have hμXv_ent : μXv.HasMinEntropy kX' := by
              intro x
              unfold μXv condPredDist; dsimp only
              by_cases hx : A τ x ∧ gAlice τ l x = v
              · rw [if_pos hx]
                calc μX.prob x / p_v ≤ (2 : ℝ) ^ (-kX) / p_v := div_le_div_of_nonneg_right (hkX x) hpv_pos.le
                  _ ≤ (2 : ℝ) ^ (-kX) / (δ_T * δ_L) :=
                      div_le_div_of_nonneg_left (by positivity) (mul_pos hδT hδL) hpv_ge
                  _ ≤ (2 : ℝ) ^ (-kX') := hdrop
              · rw [if_neg hx]; positivity
            have hExt_v := hExt μXv hμXv_ent
            have htvd_eq : FinDist.tvd (strongExtDist μXv Ext) FinDist.univUniform =
                (1 / p_v) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                      p_v / (Fintype.card Out : ℝ)|) := by
              unfold FinDist.tvd strongExtDist
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              have hprob_so : ∀ s o,
                  ((FinDist.univUniform (α := Seed)).prod μXv |>.map (fun p => (p.1, Ext p.1 p.2))).prob (s, o) =
                  (1 / (Fintype.card Seed : ℝ)) *
                    (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) / p_v) := by
                intro s o
                unfold FinDist.map FinDist.prod FinDist.univUniform μXv condPredDist FinDist.event
                dsimp only
                rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
                · rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun x _ => ?_)
                  by_cases h1 : A τ x ∧ gAlice τ l x = v
                  · by_cases h2 : Ext s x = o
                    · simp [h1, h2, p_v, FinDist.event, Finset.sum_filter]
                    · simp [h1, h2]
                  · have hn : ¬(A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) := fun ⟨ha, hb, _⟩ => h1 ⟨ha, hb⟩
                    simp [h1, hn]
                · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
                · intro hm; exact absurd (Finset.mem_univ s) hm
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun s _ => ?_)
              have hcard_so : (Fintype.card (Seed × Out) : ℝ) =
                  (Fintype.card Seed : ℝ) * (Fintype.card Out : ℝ) := by
                rw [Fintype.card_prod, Nat.cast_mul]
              have hinner : ∑ o : Out,
                  |((FinDist.univUniform (α := Seed)).prod μXv |>.map (fun p => (p.1, Ext p.1 p.2))).prob (s, o) -
                    (FinDist.univUniform (α := Seed × Out)).prob (s, o)| =
                  (1 / p_v) * (1 / (Fintype.card Seed : ℝ)) * ∑ o : Out,
                    |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                      p_v / (Fintype.card Out : ℝ)| := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun o _ => ?_)
                rw [hprob_so s o]; unfold FinDist.univUniform; dsimp only; rw [hcard_so]
                have hfac : (1 / (Fintype.card Seed : ℝ)) *
                      (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) / p_v) -
                      1 / ((Fintype.card Seed : ℝ) * (Fintype.card Out : ℝ)) =
                    (1 / p_v) * (1 / (Fintype.card Seed : ℝ)) *
                      (μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                        p_v / (Fintype.card Out : ℝ)) := by
                  field_simp [hpv_pos.ne', hSeed_pos.ne', hOut_pos.ne']
                rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
              rw [hinner]; ring
            rw [htvd_eq] at hExt_v
            have hmul := mul_le_mul_of_nonneg_left hExt_v (div_nonneg hpv_pos.le hX_pos.le)
            have hlhs : (p_v / μX.event (A τ)) * ((1 / p_v) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                (1 / 2 : ℝ) * ∑ o : Out,
                  |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                    p_v / (Fintype.card Out : ℝ)|)) =
                (1 / μX.event (A τ)) * ((1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μX.event (fun x => A τ x ∧ gAlice τ l x = v ∧ Ext s x = o) -
                      p_v / (Fintype.card Out : ℝ)|) := by
              rw [← mul_assoc]; congr 1; field_simp [hpv_pos.ne', hX_pos.ne']
            linarith
        have hsum_v : ∑ v : AliceLeak, μX.event (fun x => A τ x ∧ gAlice τ l x = v) = μX.event (A τ) := by
          unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : A τ x
          · rw [Finset.sum_eq_single (gAlice τ l x)]
            · simp [hx]
            · intro v _ hv; simp [Ne.symm hv]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [hx]
        calc ∑ v : AliceLeak, _
            ≤ ∑ v : AliceLeak,
                ((if μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ) < δ_L then δ_L else 0) +
                  (μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ)) * ε) :=
              Finset.sum_le_sum (fun v _ => hv_bound v)
          _ = (∑ v : AliceLeak, if μX.event (fun x => A τ x ∧ gAlice τ l x = v) / μX.event (A τ) < δ_L then δ_L else 0) +
                (∑ v : AliceLeak, μX.event (fun x => A τ x ∧ gAlice τ l x = v)) / μX.event (A τ) * ε := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
          _ ≤ (∑ _v : AliceLeak, δ_L) + ε := by
              rw [hsum_v, div_self hX_pos.ne', one_mul]
              gcongr with v
              split_ifs <;> linarith
          _ = (Fintype.card AliceLeak : ℝ) * δ_L + ε := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc ∑ s : Seed, ∑ l : BobLeak, _
          ≤ ∑ s : Seed, ((pT τ / (Fintype.card Seed : ℝ)) * (∑ l : BobLeak, f s l) +
              max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
                pT τ / (Fintype.card Seed : ℝ))) :=
            Finset.sum_le_sum (fun s _ => hmin_max s)
        _ = (∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
              pT τ / (Fintype.card Seed : ℝ))) +
              pT τ * (∑ l : BobLeak, (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed, f s l) := by
            rw [Finset.sum_add_distrib, add_comm]
            congr 1
            rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => ?_); ring
        _ ≤ (∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
              pT τ / (Fintype.card Seed : ℝ))) +
              pT τ * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε)) := by
            have hsum_l : ∑ l : BobLeak, (1 / (Fintype.card Seed : ℝ)) * ∑ s : Seed, f s l ≤
                (Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε) := by
              calc _ ≤ ∑ _l : BobLeak, ((Fintype.card AliceLeak : ℝ) * δ_L + ε) :=
                    Finset.sum_le_sum (fun l _ => hl_bound l)
                _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            gcongr
  calc ∑ τ : Hist, _
      ≤ ∑ τ : Hist, ((∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
            pT τ / (Fintype.card Seed : ℝ))) +
          (if pT τ < δ_T then δ_T else 0) +
          pT τ * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε))) :=
        Finset.sum_le_sum (fun τ _ => htau_bound τ)
    _ = (∑ τ : Hist, ∑ s : Seed, max 0 (μX.event (A τ) * μY.event (fun y => B τ y ∧ sBob τ y = s) -
          pT τ / (Fintype.card Seed : ℝ))) +
        (∑ τ : Hist, if pT τ < δ_T then δ_T else 0) +
        (∑ τ : Hist, pT τ) * ((Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ η + (Fintype.card Hist : ℝ) * δ_T +
          (Fintype.card BobLeak : ℝ) * ((Fintype.card AliceLeak : ℝ) * δ_L + ε) := by
        have hsum_pT : ∑ τ : Hist, pT τ = 1 := (μXY.map T).sum_eq_one
        have hsmall_le : ∑ τ : Hist, (if pT τ < δ_T then δ_T else 0) ≤ (Fintype.card Hist : ℝ) * δ_T := by
          calc _ ≤ ∑ _τ : Hist, δ_T := Finset.sum_le_sum (fun τ _ => by split_ifs <;> linarith)
            _ = (Fintype.card Hist : ℝ) * δ_T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsum_pT, one_mul]
        linarith

end Erdos78CZ16

end

section

open scoped BigOperators
open Finset

namespace Erdos78CZ16

theorem interactive_q_ext_step
    {α β Hist₀ QState BobLeak1 AliceLeak1 SeedR BobLeak2 Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist₀] [Fintype QState]
    [Fintype BobLeak1] [Fintype AliceLeak1] [Fintype SeedR] [Fintype BobLeak2] [Fintype Out]
    [Nonempty QState] [Nonempty SeedR] [Nonempty Out]
    [DecidableEq Hist₀] [DecidableEq QState] [DecidableEq BobLeak1]
    [DecidableEq AliceLeak1] [DecidableEq SeedR] [DecidableEq BobLeak2] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T₀ : α × β → Hist₀) (hT₀ : IsRectMap T₀)
    (qBob : Hist₀ → β → QState)
    (lBob1 : Hist₀ → β → BobLeak1)
    (gAlice1 : Hist₀ → BobLeak1 → α → AliceLeak1)
    (rAlice : ((Hist₀ × BobLeak1) × AliceLeak1) → α → SeedR)
    (lBob2 : ((Hist₀ × BobLeak1) × AliceLeak1) → β → BobLeak2)
    (ExtQ : SeedR → QState → Out)
    (kQ' δ_L εQ ηQ ηR : ℝ)
    (hδL : 0 < δ_L) (hεQ : 0 ≤ εQ)
    (hdropQ : (2 : ℝ) / ((Fintype.card QState : ℝ) * δ_L) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T₀ p, qBob (T₀ p) p.2)))
            (((μX.prod μY).map T₀).prod FinDist.univUniform) ≤ ηQ)
    (hR : let T₁ : α × β → (Hist₀ × BobLeak1) × AliceLeak1 :=
            fun p => ((T₀ p, lBob1 (T₀ p) p.2), gAlice1 (T₀ p) (lBob1 (T₀ p) p.2) p.1)
          FinDist.tvd ((μX.prod μY).map (fun p => (T₁ p, rAlice (T₁ p) p.1)))
            (((μX.prod μY).map T₁).prod FinDist.univUniform) ≤ ηR) :
    let T₁ : α × β → (Hist₀ × BobLeak1) × AliceLeak1 :=
      fun p => ((T₀ p, lBob1 (T₀ p) p.2), gAlice1 (T₀ p) (lBob1 (T₀ p) p.2) p.1)
    let T_new : α × β → (((Hist₀ × BobLeak1) × AliceLeak1) × SeedR) × BobLeak2 :=
      fun p => ((T₁ p, rAlice (T₁ p) p.1), lBob2 (T₁ p) p.2)
    FinDist.tvd
      ((μX.prod μY).map (fun p => (T_new p, ExtQ (rAlice (T₁ p) p.1) (qBob (T₀ p) p.2))))
      (((μX.prod μY).map T_new).prod FinDist.univUniform) ≤
    ηR + 2 * ηQ + (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L + εQ := by
  classical
  intro T₁ T_new
  let μXY := μX.prod μY
  obtain ⟨A, B, hAB⟩ := hT₀
  have hQ_pos : (0 : ℝ) < (Fintype.card QState : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < (Fintype.card SeedR : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hO_pos : (0 : ℝ) < (Fintype.card Out : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hR_sum : (1 / 2 : ℝ) * ∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1, ∑ r : SeedR,
      μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
        |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)| ≤ ηR := by
    have heq : FinDist.tvd (μXY.map (fun p => (T₁ p, rAlice (T₁ p) p.1)))
        ((μXY.map T₁).prod (FinDist.univUniform (α := SeedR))) =
        (1 / 2 : ℝ) * ∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1, ∑ r : SeedR,
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
            |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)| := by
      unfold FinDist.tvd
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl (fun τ₀ _ => Finset.sum_congr rfl (fun l1 _ =>
        Finset.sum_congr rfl (fun g1 _ => Finset.sum_congr rfl (fun r _ => ?_))))
      have hP : (μXY.map (fun p => (T₁ p, rAlice (T₁ p) p.1))).prob (((τ₀, l1), g1), r) =
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
        unfold FinDist.map FinDist.event μXY FinDist.prod T₁; dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
        have hiff : (((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x),
              rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x) =
              (((τ₀, l1), g1), r) ↔
            ((A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
              (B τ₀ y ∧ lBob1 τ₀ y = l1)) := by
          constructor
          · intro h
            have h1 : T₀ (x, y) = τ₀ := by simpa using congrArg (fun z => z.1.1.1) h
            have h2 : lBob1 (T₀ (x, y)) y = l1 := by simpa using congrArg (fun z => z.1.1.2) h
            have h3 : gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x = g1 := by
              simpa using congrArg (fun z => z.1.2) h
            have h4 : rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
                gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x = r := by
              simpa using congrArg Prod.snd h
            rw [h1] at h2 h3 h4; rw [h2] at h3 h4; rw [h3] at h4
            exact ⟨⟨((hAB x y τ₀).mp h1).1, h3, h4⟩, ⟨((hAB x y τ₀).mp h1).2, h2⟩⟩
          · rintro ⟨⟨hAx, hg1, hr⟩, ⟨hBy, hl1⟩⟩
            have hT : T₀ (x, y) = τ₀ := (hAB x y τ₀).mpr ⟨hAx, hBy⟩
            simp [hT, hl1, hg1, hr]
        by_cases hc : (A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
            (B τ₀ y ∧ lBob1 τ₀ y = l1)
        · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
        · rw [if_neg (mt hiff.mp hc)]
          by_cases hc1 : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r
          · have hc2 : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1) := fun h2 => hc ⟨hc1, h2⟩
            simp [hc1, hc2]
          · simp [hc1]
      have hQ1 : ((μXY.map T₁).prod (FinDist.univUniform (α := SeedR))).prob (((τ₀, l1), g1), r) =
          (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)) *
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
        unfold FinDist.prod FinDist.univUniform FinDist.map FinDist.event μXY T₁; dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
        have hs : (∑ x : α, ∑ y : β,
            if ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) = ((τ₀, l1), g1)
            then μX.prob x * μY.prob y else 0) =
            (∑ x : α, if A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 then μX.prob x else 0) *
              (∑ y : β, if B τ₀ y ∧ lBob1 τ₀ y = l1 then μY.prob y else 0) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
          have hiff : ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) = ((τ₀, l1), g1) ↔
              ((A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) ∧ (B τ₀ y ∧ lBob1 τ₀ y = l1)) := by
            constructor
            · intro h
              have h1 : T₀ (x, y) = τ₀ := by simpa using congrArg (fun z => z.1.1) h
              have h2 : lBob1 (T₀ (x, y)) y = l1 := by simpa using congrArg (fun z => z.1.2) h
              have h3 : gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x = g1 := by
                simpa using congrArg Prod.snd h
              rw [h1] at h2 h3; rw [h2] at h3
              exact ⟨⟨((hAB x y τ₀).mp h1).1, h3⟩, ⟨((hAB x y τ₀).mp h1).2, h2⟩⟩
            · rintro ⟨⟨hAx, hg1⟩, ⟨hBy, hl1⟩⟩
              have hT : T₀ (x, y) = τ₀ := (hAB x y τ₀).mpr ⟨hAx, hBy⟩
              simp [hT, hl1, hg1]
          by_cases hc : (A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) ∧ (B τ₀ y ∧ lBob1 τ₀ y = l1)
          · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
          · rw [if_neg (mt hiff.mp hc)]
            by_cases hc1 : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1
            · have hc2 : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1) := fun h2 => hc ⟨hc1, h2⟩
              simp [hc1, hc2]
            · simp [hc1]
        dsimp only [FinDist.prod]; rw [hs]; ring
      have hYnn : 0 ≤ μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) :=
        Finset.sum_nonneg (fun y _ => μY.nonneg y)
      rw [hP, hQ1, ← sub_mul, abs_mul, abs_of_nonneg hYnn, mul_comm]
    rw [← heq]; exact hR
  let BadQ (τ₀ : Hist₀) (q : QState) : Prop :=
    2 * μY.event (B τ₀) / (Fintype.card QState : ℝ) < μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q)
  have hBadQ_bound : ∑ τ₀ : Hist₀,
      μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) ≤ 2 * ηQ := by
    have hQ_pos_sum : ∑ τ₀ : Hist₀, ∑ q : QState,
        max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
          (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) ≤ ηQ := by
      have heq : FinDist.tvd (μXY.map (fun p => (T₀ p, qBob (T₀ p) p.2)))
          ((μXY.map T₀).prod (FinDist.univUniform (α := QState))) =
          ∑ τ₀ : Hist₀, ∑ q : QState,
            max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) := by
        rw [tvd_eq_sum_max_zero_sub, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun τ₀ _ => Finset.sum_congr rfl (fun q _ => ?_))
        have h1 : (μXY.map (fun p => (T₀ p, qBob (T₀ p) p.2))).prob (τ₀, q) =
            μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) := by
          unfold FinDist.map FinDist.event μXY FinDist.prod; dsimp only
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
          have hiff : ((T₀ (x, y), qBob (T₀ (x, y)) y) = (τ₀, q)) ↔ (A τ₀ x ∧ (B τ₀ y ∧ qBob τ₀ y = q)) := by
            constructor
            · intro h
              have h1 : T₀ (x, y) = τ₀ := congrArg Prod.fst h
              have h2 : qBob (T₀ (x, y)) y = q := congrArg Prod.snd h
              rw [h1] at h2; exact ⟨((hAB x y τ₀).mp h1).1, ((hAB x y τ₀).mp h1).2, h2⟩
            · rintro ⟨hAx, hBy, hq⟩; simp [(hAB x y τ₀).mpr ⟨hAx, hBy⟩, hq]
          by_cases hc : A τ₀ x ∧ (B τ₀ y ∧ qBob τ₀ y = q)
          · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
          · rw [if_neg (mt hiff.mp hc)]
            by_cases hc1 : A τ₀ x
            · have hc2 : ¬(B τ₀ y ∧ qBob τ₀ y = q) := fun h2 => hc ⟨hc1, h2⟩
              simp [hc1, hc2]
            · simp [hc1]
        have h2 : ((μXY.map T₀).prod (FinDist.univUniform (α := QState))).prob (τ₀, q) =
            (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ) := by
          unfold FinDist.prod FinDist.univUniform; dsimp only
          have hmarg : (μXY.map T₀).prob τ₀ = μX.event (A τ₀) * μY.event (B τ₀) :=
            marginalProb_rectMap μX μY T₀ A B hAB τ₀
          rw [hmarg]; ring
        rw [h1, h2]
      rw [← heq]; exact hQ
    have hpt : ∀ τ₀ : Hist₀,
        μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) ≤
        2 * ∑ q : QState, max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
          (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) := by
      intro τ₀
      have hdecomp : μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) =
          ∑ q : QState, if BadQ τ₀ q then μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) else 0 := by
        unfold FinDist.event
        have hmove : ∀ q : QState,
            (if BadQ τ₀ q then ∑ y ∈ Finset.univ.filter (fun y => B τ₀ y ∧ qBob τ₀ y = q), μY.prob y else 0) =
            ∑ y : β, if BadQ τ₀ q ∧ B τ₀ y ∧ qBob τ₀ y = q then μY.prob y else 0 := by
          intro q; rw [Finset.sum_filter]
          by_cases hbq : BadQ τ₀ q
          · simp [hbq]
          · simp [hbq]
        simp_rw [hmove]; rw [Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hy : B τ₀ y
        · rw [Finset.sum_eq_single (qBob τ₀ y)]
          · by_cases hb : BadQ τ₀ (qBob τ₀ y) <;> simp [hy, hb]
          · intro q _ hq; simp [Ne.symm hq]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hy]
      rw [hdecomp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun q _ => ?_)
      have hXnn : 0 ≤ μX.event (A τ₀) := Finset.sum_nonneg (fun x _ => μX.nonneg x)
      by_cases hbq : BadQ τ₀ q
      · rw [if_pos hbq]
        have hlt : 2 * μY.event (B τ₀) / (Fintype.card QState : ℝ) <
            μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) := hbq
        have h1 : μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) ≤
            2 * (μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              μY.event (B τ₀) / (Fintype.card QState : ℝ)) := by
          linarith [show 2 * (μY.event (B τ₀) / (Fintype.card QState : ℝ)) =
            2 * μY.event (B τ₀) / (Fintype.card QState : ℝ) by ring]
        have h2 := mul_le_mul_of_nonneg_left h1 hXnn
        have h3 : μX.event (A τ₀) * (2 * (μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
            μY.event (B τ₀) / (Fintype.card QState : ℝ))) =
            2 * (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) := by ring
        have h4 : μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
            (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ) ≤
            max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) := le_max_right _ _
        linarith
      · rw [if_neg hbq, mul_zero]
        exact mul_nonneg (by norm_num) (le_max_left _ _)
    calc ∑ τ₀ : Hist₀, _
        ≤ ∑ τ₀ : Hist₀, 2 * ∑ q : QState,
            max 0 (μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) -
              (μX.event (A τ₀) * μY.event (B τ₀)) / (Fintype.card QState : ℝ)) :=
          Finset.sum_le_sum (fun τ₀ _ => hpt τ₀)
      _ = 2 * ∑ τ₀ : Hist₀, ∑ q : QState, _ := by rw [← Finset.mul_sum]
      _ ≤ 2 * ηQ := by linarith
  have hLHS_eq : FinDist.tvd
        (μXY.map (fun p => (T_new p, ExtQ (rAlice (T₁ p) p.1) (qBob (T₀ p) p.2))))
        ((μXY.map T_new).prod (FinDist.univUniform (α := Out))) =
      ∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1, ∑ r : SeedR,
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
          ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) := by
    unfold FinDist.tvd
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ₀ _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l1 _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun g1 _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
    have hP : ∀ l2 o, (μXY.map (fun p => (T_new p, ExtQ (rAlice (T₁ p) p.1) (qBob (T₀ p) p.2)))).prob
          (((((τ₀, l1), g1), r), l2), o) =
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) := by
      intro l2 o
      unfold FinDist.map FinDist.event μXY FinDist.prod T_new T₁; dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
      have hiff : ((((((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x),
              rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x),
              lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y),
              ExtQ (rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x)
                (qBob (T₀ (x, y)) y)) = (((((τ₀, l1), g1), r), l2), o)) ↔
          ((A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
            (B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o)) := by
        constructor
        · intro h
          have h1 : T₀ (x, y) = τ₀ := by simpa using congrArg (fun z => z.1.1.1.1.1) h
          have h2 : lBob1 (T₀ (x, y)) y = l1 := by simpa using congrArg (fun z => z.1.1.1.1.2) h
          have h3 : gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x = g1 := by
            simpa using congrArg (fun z => z.1.1.1.2) h
          have h4 : rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
              gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x = r := by
            simpa using congrArg (fun z => z.1.1.2) h
          have h5 : lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
              gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y = l2 := by
            simpa using congrArg (fun z => z.1.2) h
          have h6 : ExtQ (rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
              gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x) (qBob (T₀ (x, y)) y) = o := by
            simpa using congrArg Prod.snd h
          rw [h1] at h2 h3 h4 h5 h6; rw [h2] at h3 h4 h5 h6; rw [h3] at h4 h5 h6; rw [h4] at h6
          exact ⟨⟨((hAB x y τ₀).mp h1).1, h3, h4⟩, ⟨((hAB x y τ₀).mp h1).2, h2, h5, h6⟩⟩
        · rintro ⟨⟨hAx, hg1, hr⟩, ⟨hBy, hl1, hl2, ho⟩⟩
          have hT : T₀ (x, y) = τ₀ := (hAB x y τ₀).mpr ⟨hAx, hBy⟩
          simp [hT, hl1, hg1, hr, hl2, ho]
      by_cases hc : (A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
          (B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o)
      · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
      · rw [if_neg (mt hiff.mp hc)]
        by_cases hc1 : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r
        · have hc2 : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) :=
            fun h2 => hc ⟨hc1, h2⟩
          simp [hc1, hc2]
        · simp [hc1]
    have hQ1 : ∀ l2 o, ((μXY.map T_new).prod (FinDist.univUniform (α := Out))).prob
          (((((τ₀, l1), g1), r), l2), o) =
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
          (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)) := by
      intro l2 o
      unfold FinDist.prod FinDist.univUniform FinDist.map FinDist.event μXY T_new T₁; dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      have hs : (∑ x : α, ∑ y : β,
          if ((((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x),
              rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x),
              lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y) =
              ((((τ₀, l1), g1), r), l2)
          then μX.prob x * μY.prob y else 0) =
          (∑ x : α, if A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r then μX.prob x else 0) *
            (∑ y : β, if B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 then μY.prob y else 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
        have hiff : (((((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x),
                rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x),
                lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y), gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y) =
                ((((τ₀, l1), g1), r), l2)) ↔
            ((A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
              (B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2)) := by
          constructor
          · intro h
            have h1 : T₀ (x, y) = τ₀ := by simpa using congrArg (fun z => z.1.1.1.1) h
            have h2 : lBob1 (T₀ (x, y)) y = l1 := by simpa using congrArg (fun z => z.1.1.1.2) h
            have h3 : gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x = g1 := by
              simpa using congrArg (fun z => z.1.1.2) h
            have h4 : rAlice ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
                gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) x = r := by
              simpa using congrArg (fun z => z.1.2) h
            have h5 : lBob2 ((T₀ (x, y), lBob1 (T₀ (x, y)) y),
                gAlice1 (T₀ (x, y)) (lBob1 (T₀ (x, y)) y) x) y = l2 := by
              simpa using congrArg Prod.snd h
            rw [h1] at h2 h3 h4 h5; rw [h2] at h3 h4 h5; rw [h3] at h4 h5
            exact ⟨⟨((hAB x y τ₀).mp h1).1, h3, h4⟩, ⟨((hAB x y τ₀).mp h1).2, h2, h5⟩⟩
          · rintro ⟨⟨hAx, hg1, hr⟩, ⟨hBy, hl1, hl2⟩⟩
            have hT : T₀ (x, y) = τ₀ := (hAB x y τ₀).mpr ⟨hAx, hBy⟩
            simp [hT, hl1, hg1, hr, hl2]
        by_cases hc : (A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) ∧
            (B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2)
        · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2]
        · rw [if_neg (mt hiff.mp hc)]
          by_cases hc1 : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r
          · have hc2 : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := fun h2 => hc ⟨hc1, h2⟩
            simp [hc1, hc2]
          · simp [hc1]
      dsimp only [FinDist.prod]; rw [hs]; ring
    have hXnn : 0 ≤ μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) :=
      Finset.sum_nonneg (fun x _ => μX.nonneg x)
    simp_rw [hP, hQ1, ← mul_sub, abs_mul, abs_of_nonneg hXnn, ← Finset.mul_sum]
    ring
  rw [hLHS_eq]
  have hY_inner_le : ∀ τ₀ l1 g1 r,
      (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
        |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
      μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
    intro τ₀ l1 g1 r
    have hsum_o : ∀ l2, ∑ o : Out,
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) =
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := by
      intro l2; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2
      · rw [Finset.sum_eq_single (ExtQ r (qBob τ₀ y))]
        · simp [hy]
        · intro o _ ho; simp [Ne.symm ho]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun o _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) :=
            fun ⟨h1, h2, h3, _⟩ => hy ⟨h1, h2, h3⟩
          simp [hn])
    have hsum_l2 : ∑ l2 : BobLeak2,
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) =
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
      unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1
      · rw [Finset.sum_eq_single (lBob2 ((τ₀, l1), g1) y)]
        · simp [hy]
        · intro l2 _ hl2; simp [Ne.symm hl2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l2 _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) :=
            fun ⟨h1, h2, _⟩ => hy ⟨h1, h2⟩
          simp [hn])
    have h2 : ∑ l2 : BobLeak2, ∑ o : Out,
        |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
        2 * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
      calc _ ≤ ∑ l2 : BobLeak2, ∑ o : Out,
              (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) +
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)) :=
            Finset.sum_le_sum (fun l2 _ => Finset.sum_le_sum (fun o _ => by
              have h1 : 0 ≤ μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) :=
                Finset.sum_nonneg (fun y _ => μY.nonneg y)
              have h2 : 0 ≤ μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ) :=
                div_nonneg (Finset.sum_nonneg (fun y _ => μY.nonneg y)) hO_pos.le
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])))
        _ = ∑ l2 : BobLeak2, (2 * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2)) := by
            refine Finset.sum_congr rfl (fun l2 _ => ?_)
            rw [Finset.sum_add_distrib, hsum_o l2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hO_pos.ne']; ring
        _ = 2 * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
            rw [← Finset.mul_sum, hsum_l2]
    linarith
  have hreplace_R :
      (∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1, ∑ r : SeedR,
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
          ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|)) ≤
      ηR + ∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1,
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) *
          ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
            (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) := by
    have hpt : ∀ τ₀ l1 g1,
        (∑ r : SeedR,
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
            ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|)) ≤
        ((1 / 2 : ℝ) * ∑ r : SeedR,
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
            |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)|) +
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) *
          ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
            (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) := by
      intro τ₀ l1 g1
      set pXg := μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1)
      set pYl := μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1)
      have hsum_r : ∑ r : SeedR,
          (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
            pXg / (Fintype.card SeedR : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsr : ∑ r : SeedR,
            μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) = pXg := by
          dsimp only [pXg]; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : A τ₀ x ∧ gAlice1 τ₀ l1 x = g1
          · rw [Finset.sum_eq_single (rAlice ((τ₀, l1), g1) x)]
            · simp [hx]
            · intro r _ hr; simp [Ne.symm hr]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg hx]; refine Finset.sum_eq_zero (fun r _ => by
              have hn : ¬(A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) :=
                fun ⟨h1, h2, _⟩ => hx ⟨h1, h2⟩
              simp [hn])
        rw [hsr]; field_simp [hR_pos.ne']; ring
      have hmax_eq : ∑ r : SeedR,
          max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
            pXg / (Fintype.card SeedR : ℝ)) =
          (1 / 2 : ℝ) * ∑ r : SeedR,
            |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)| := by
        have h2 : 2 * ∑ r : SeedR,
            max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)) =
            ∑ r : SeedR, |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)| := by
          rw [Finset.mul_sum]
          have hpt2 : ∀ r : SeedR,
              2 * max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)) =
              |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)| +
              (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)) := by
            intro r
            set d := μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)
            by_cases hd : 0 ≤ d
            · rw [max_eq_right hd, abs_of_nonneg hd]; ring
            · push Not at hd; rw [max_eq_left hd.le, abs_of_neg hd]; ring
          simp_rw [hpt2]
          rw [Finset.sum_add_distrib, hsum_r, add_zero]
        linarith
      have hterm : ∀ r : SeedR,
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
            ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) ≤
          pYl * max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
              pXg / (Fintype.card SeedR : ℝ)) +
          (pXg / (Fintype.card SeedR : ℝ)) *
            ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|) := by
        intro r
        set a := μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r)
        set b := pXg / (Fintype.card SeedR : ℝ)
        set c := (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
          |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|
        have hc0 : 0 ≤ c := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        have hc1 : c ≤ pYl := hY_inner_le τ₀ l1 g1 r
        have h1 : a - b ≤ max 0 (a - b) := le_max_right _ _
        have h2 : (a - b) * c ≤ max 0 (a - b) * pYl := by
          calc (a - b) * c ≤ max 0 (a - b) * c := mul_le_mul_of_nonneg_right h1 hc0
            _ ≤ max 0 (a - b) * pYl := mul_le_mul_of_nonneg_left hc1 (le_max_left _ _)
        linarith
      let I (r : SeedR) : ℝ := (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
        |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|
      calc ∑ r : SeedR, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) * I r
          ≤ ∑ r : SeedR, (pYl * max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)) +
              (pXg / (Fintype.card SeedR : ℝ)) * I r) := Finset.sum_le_sum (fun r _ => hterm r)
        _ = pYl * (∑ r : SeedR, max 0 (μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ))) +
            pXg * ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR, I r) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ = ((1 / 2 : ℝ) * ∑ r : SeedR,
              pYl * |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                pXg / (Fintype.card SeedR : ℝ)|) +
            pXg * ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR, I r) := by
            rw [hmax_eq]; congr 1
            rw [← mul_assoc, mul_comm pYl (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    let J (τ₀ : Hist₀) (l1 : BobLeak1) (g1 : AliceLeak1) : ℝ :=
      (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
        (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
          |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|
    calc ∑ τ₀, ∑ l1, ∑ g1, ∑ r,
          μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) *
            ((1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|)
        ≤ ∑ τ₀, ∑ l1, ∑ g1, (((1 / 2 : ℝ) * ∑ r,
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
                |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                  μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)|) +
            μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) * J τ₀ l1 g1) :=
          Finset.sum_le_sum (fun τ₀ _ => Finset.sum_le_sum (fun l1 _ => Finset.sum_le_sum (fun g1 _ => hpt τ₀ l1 g1)))
      _ = ((1 / 2 : ℝ) * ∑ τ₀, ∑ l1, ∑ g1, ∑ r,
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) *
                |μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1 ∧ rAlice ((τ₀, l1), g1) x = r) -
                  μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) / (Fintype.card SeedR : ℝ)|) +
          ∑ τ₀, ∑ l1, ∑ g1, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) * J τ₀ l1 g1 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ηR + ∑ τ₀, ∑ l1, ∑ g1, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) * J τ₀ l1 g1 := by
          linarith
  have hunif_bound : ∀ τ₀ l1 g1,
      (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
        (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
          |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
      μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
        (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
        εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
    intro τ₀ l1 g1
    have hswap : (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
        (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
          |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
            μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| =
        ∑ l2 : BobLeak2, (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
          (1 / 2 : ℝ) * ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hswap]
    have hl2_bound : ∀ l2 : BobLeak2,
        (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
          (1 / 2 : ℝ) * ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) +
          δ_L * μY.event (B τ₀) +
          εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := by
      intro l2
      let P_good (y : β) : Prop :=
        B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ¬BadQ τ₀ (qBob τ₀ y)
      let P_bad (y : β) : Prop :=
        B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)
      have hsplit_all : μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) =
          μY.event P_good + μY.event P_bad := by
        have h1 : ∀ (P : β → Prop) [DecidablePred P], μY.event P = ∑ y : β, if P y then μY.prob y else 0 :=
          fun P _ => Finset.sum_filter _ _
        rw [h1 (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2),
            h1 P_good, h1 P_bad, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2
        · by_cases hb : BadQ τ₀ (qBob τ₀ y)
          · have hp : ¬P_good y := fun h => h.2.2.2 hb
            have hq : P_bad y := ⟨hy.1, hy.2.1, hy.2.2, hb⟩
            simp [hy, hp, hq]
          · have hp : P_good y := ⟨hy.1, hy.2.1, hy.2.2, hb⟩
            have hq : ¬P_bad y := fun h => hb h.2.2.2
            simp [hy, hp, hq]
        · have hn1 : ¬P_good y := fun h => hy ⟨h.1, h.2.1, h.2.2.1⟩
          have hn2 : ¬P_bad y := fun h => hy ⟨h.1, h.2.1, h.2.2.1⟩
          simp [hy, hn1, hn2]
      have hsplit_o : ∀ r o,
          μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) =
          μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) +
            μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) := by
        intro r o; unfold FinDist.event P_good P_bad; simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases h1 : B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o
        · by_cases h2 : BadQ τ₀ (qBob τ₀ y) <;> simp [h1, h2]
        · have hn1 : ¬((B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ¬BadQ τ₀ (qBob τ₀ y)) ∧
              ExtQ r (qBob τ₀ y) = o) := fun ⟨⟨ha, hb, hc, _⟩, hd⟩ => h1 ⟨ha, hb, hc, hd⟩
          have hn2 : ¬((B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) ∧
              ExtQ r (qBob τ₀ y) = o) := fun ⟨⟨ha, hb, hc, _⟩, hd⟩ => h1 ⟨ha, hb, hc, hd⟩
          simp [h1, hn1, hn2]
      have htri_r : ∀ r : SeedR,
          (1 / 2 : ℝ) * ∑ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
          μY.event P_bad +
            (1 / 2 : ℝ) * ∑ o : Out,
              |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event P_good / (Fintype.card Out : ℝ)| := by
        intro r
        have hbad_o : ∑ o : Out, μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) = μY.event P_bad := by
          unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hy : P_bad y
          · rw [Finset.sum_eq_single (ExtQ r (qBob τ₀ y))]
            · simp [hy]
            · intro o _ ho; simp [Ne.symm ho]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [hy]
        have hpt_o : ∀ o : Out,
            |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)| ≤
            |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_good / (Fintype.card Out : ℝ)| +
              μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) +
              μY.event P_bad / (Fintype.card Out : ℝ) := by
          intro o
          rw [hsplit_o r o, hsplit_all, add_div]
          have h1 : 0 ≤ μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) :=
            Finset.sum_nonneg (fun y _ => μY.nonneg y)
          have h2 : 0 ≤ μY.event P_bad / (Fintype.card Out : ℝ) :=
            div_nonneg (Finset.sum_nonneg (fun y _ => μY.nonneg y)) hO_pos.le
          have hrew : (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) +
                μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o)) -
              (μY.event P_good / (Fintype.card Out : ℝ) + μY.event P_bad / (Fintype.card Out : ℝ)) =
              (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_good / (Fintype.card Out : ℝ)) +
              (μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_bad / (Fintype.card Out : ℝ)) := by ring
          rw [hrew]
          have h3 := abs_add_le
            (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_good / (Fintype.card Out : ℝ))
            (μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_bad / (Fintype.card Out : ℝ))
          have h4 : |μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) - μY.event P_bad / (Fintype.card Out : ℝ)| ≤
              μY.event (fun y => P_bad y ∧ ExtQ r (qBob τ₀ y) = o) + μY.event P_bad / (Fintype.card Out : ℝ) :=
            (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
          linarith
        have hsum_tri := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => hpt_o o)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbad_o,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_tri
        have hcancel : (Fintype.card Out : ℝ) * (μY.event P_bad / (Fintype.card Out : ℝ)) = μY.event P_bad := by
          field_simp [hO_pos.ne']
        rw [hcancel] at hsum_tri
        linarith
      have hgood_avg : (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
          (1 / 2 : ℝ) * ∑ o : Out,
            |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
              μY.event P_good / (Fintype.card Out : ℝ)| ≤
          δ_L * μY.event (B τ₀) + εQ * μY.event P_good := by
        by_cases hsmall : μY.event P_good < δ_L * μY.event (B τ₀)
        · have hEach : ∀ r : SeedR,
              (1 / 2 : ℝ) * ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)| ≤ μY.event P_good := by
            intro r
            have hso : ∑ o : Out, μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) = μY.event P_good := by
              unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              by_cases hy : P_good y
              · rw [Finset.sum_eq_single (ExtQ r (qBob τ₀ y))]
                · simp [hy]
                · intro o _ ho; simp [Ne.symm ho]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · simp [hy]
            have h2 : ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)| ≤ 2 * μY.event P_good := by
              calc _ ≤ ∑ o : Out, (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) +
                        μY.event P_good / (Fintype.card Out : ℝ)) :=
                    Finset.sum_le_sum (fun o _ => by
                      have h1 : 0 ≤ μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) :=
                        Finset.sum_nonneg (fun y _ => μY.nonneg y)
                      have h2 : 0 ≤ μY.event P_good / (Fintype.card Out : ℝ) :=
                        div_nonneg (Finset.sum_nonneg (fun y _ => μY.nonneg y)) hO_pos.le
                      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2]))
                _ = 2 * μY.event P_good := by
                    rw [Finset.sum_add_distrib, hso, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    field_simp [hO_pos.ne']; ring
            linarith
          have havg : (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
              (1 / 2 : ℝ) * ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)| ≤ μY.event P_good := by
            calc _ ≤ (1 / (Fintype.card SeedR : ℝ)) * ∑ _r : SeedR, μY.event P_good :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => hEach r)) (by positivity)
              _ = μY.event P_good := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hR_pos.ne']
          have hnn : 0 ≤ εQ * μY.event P_good :=
            mul_nonneg hεQ (Finset.sum_nonneg (fun y _ => μY.nonneg y))
          linarith
        · push Not at hsmall
          by_cases hB0 : μY.event (B τ₀) = 0
          ·
            have hPg0 : μY.event P_good = 0 := by
              have hle : μY.event P_good ≤ μY.event (B τ₀) := by
                unfold FinDist.event P_good
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩)
                  (fun y _ _ => μY.nonneg y)
              have hnn : 0 ≤ μY.event P_good := Finset.sum_nonneg (fun y _ => μY.nonneg y)
              linarith
            have hEach0 : ∀ r o, μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) = 0 := by
              intro r o
              have hle : μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) ≤ μY.event P_good := by
                unfold FinDist.event
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩)
                  (fun y _ _ => μY.nonneg y)
              have hnn : 0 ≤ μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) :=
                Finset.sum_nonneg (fun y _ => μY.nonneg y)
              linarith
            simp [hEach0, hPg0, hB0]
          · have hBpos : 0 < μY.event (B τ₀) :=
              lt_of_le_of_ne (Finset.sum_nonneg (fun y _ => μY.nonneg y)) (Ne.symm hB0)
            have hPg_pos : 0 < μY.event P_good := lt_of_lt_of_le (mul_pos hδL hBpos) hsmall
            let μQ : FinDist QState := (condPredDist μY P_good hPg_pos).map (qBob τ₀)
            have hμQ_ent : μQ.HasMinEntropy kQ' := by
              intro q
              by_cases hbq : BadQ τ₀ q
              ·
                have h0 : μQ.prob q = 0 := by
                  unfold μQ FinDist.map condPredDist
                  refine Finset.sum_eq_zero (fun y hy => ?_)
                  have hqeq : qBob τ₀ y = q := (Finset.mem_filter.mp hy).2
                  have hnp : ¬P_good y := fun hp => hp.2.2.2 (hqeq.symm ▸ hbq)
                  simp [hnp]
                rw [h0]; positivity
              ·
                have hnot : μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) ≤
                    2 * μY.event (B τ₀) / (Fintype.card QState : ℝ) := by
                  simpa only [BadQ, not_lt] using hbq
                have hprob_le : μQ.prob q ≤ μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) / μY.event P_good := by
                  unfold μQ FinDist.map condPredDist FinDist.event
                  rw [Finset.sum_div]
                  simp_rw [Finset.sum_filter]
                  refine Finset.sum_le_sum (fun y _ => ?_)
                  by_cases hqeq : qBob τ₀ y = q
                  · by_cases hpg : P_good y
                    · simp only [hqeq, hpg, hpg.1, and_self, ↓reduceIte, le_refl]
                    · simp only [hqeq, hpg, ↓reduceIte, and_true]
                      split_ifs
                      · exact div_nonneg (μY.nonneg y) (Finset.sum_nonneg (fun a _ => by split_ifs; exact μY.nonneg a; exact le_refl 0))
                      · exact le_refl 0
                  · simp [hqeq]
                calc μQ.prob q
                    ≤ μY.event (fun y => B τ₀ y ∧ qBob τ₀ y = q) / μY.event P_good := hprob_le
                  _ ≤ (2 * μY.event (B τ₀) / (Fintype.card QState : ℝ)) / (δ_L * μY.event (B τ₀)) := by
                      exact div_le_div₀ (by positivity) hnot (mul_pos hδL hBpos) hsmall
                  _ = 2 / ((Fintype.card QState : ℝ) * δ_L) := by
                      field_simp [hBpos.ne', hQ_pos.ne', hδL.ne']
                  _ ≤ (2 : ℝ) ^ (-kQ') := hdropQ
            have hExt_res := hExtQ μQ hμQ_ent
            have htvd_eq : FinDist.tvd (strongExtDist μQ ExtQ) FinDist.univUniform =
                (1 / μY.event P_good) * ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                      μY.event P_good / (Fintype.card Out : ℝ)|) := by
              unfold FinDist.tvd strongExtDist
              rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              have hprob_ro : ∀ r o,
                  (((FinDist.univUniform (α := SeedR)).prod μQ).map (fun p => (p.1, ExtQ p.1 p.2))).prob (r, o) =
                  (1 / (Fintype.card SeedR : ℝ)) *
                    (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) / μY.event P_good) := by
                intro r o
                have hL1 : (((FinDist.univUniform (α := SeedR)).prod μQ).map (fun p => (p.1, ExtQ p.1 p.2))).prob (r, o) =
                    ∑ q : QState, if ExtQ r q = o then (1 / (Fintype.card SeedR : ℝ)) * μQ.prob q else 0 := by
                  unfold FinDist.map FinDist.prod FinDist.univUniform; dsimp only
                  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single r]
                  · refine Finset.sum_congr rfl (fun q _ => by simp)
                  · intro r' _ hr'; refine Finset.sum_eq_zero (fun _ _ => by simp [hr'])
                  · intro hm; exact absurd (Finset.mem_univ r) hm
                have hQ_prob : ∀ q : QState, μQ.prob q =
                    ∑ y : β, if qBob τ₀ y = q ∧ P_good y then μY.prob y / μY.event P_good else 0 := by
                  intro q; unfold μQ FinDist.map condPredDist; dsimp only
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  by_cases hq : qBob τ₀ y = q <;> by_cases hp : P_good y <;> simp [hq, hp]
                rw [hL1]
                simp_rw [hQ_prob, Finset.mul_sum]
                have hmove : ∀ q : QState,
                    (if ExtQ r q = o then
                      ∑ y : β, 1 / (Fintype.card SeedR : ℝ) *
                        (if qBob τ₀ y = q ∧ P_good y then μY.prob y / μY.event P_good else 0)
                    else 0) =
                    ∑ y : β, if ExtQ r q = o ∧ qBob τ₀ y = q ∧ P_good y then
                      1 / (Fintype.card SeedR : ℝ) * (μY.prob y / μY.event P_good) else 0 := by
                  intro q
                  by_cases ho : ExtQ r q = o
                  · rw [if_pos ho]; refine Finset.sum_congr rfl (fun y _ => ?_)
                    by_cases hqp : qBob τ₀ y = q ∧ P_good y <;> simp [ho, hqp]
                  · rw [if_neg ho]; symm; refine Finset.sum_eq_zero (fun y _ => by simp [ho])
                simp_rw [hmove]
                rw [Finset.sum_comm]
                have hR1 : (1 / (Fintype.card SeedR : ℝ)) *
                    (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) / μY.event P_good) =
                    ∑ y : β, if P_good y ∧ ExtQ r (qBob τ₀ y) = o then
                      1 / (Fintype.card SeedR : ℝ) * (μY.prob y / μY.event P_good) else 0 := by
                  unfold FinDist.event
                  rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  split_ifs <;> ring
                rw [hR1]
                refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [Finset.sum_eq_single (qBob τ₀ y)]
                · by_cases hp : P_good y <;> by_cases ho : ExtQ r (qBob τ₀ y) = o <;> simp [hp, ho]
                · intro q _ hq; simp [Ne.symm hq]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              refine Finset.sum_congr rfl (fun r _ => ?_)
              have hcard_ro : (Fintype.card (SeedR × Out) : ℝ) =
                  (Fintype.card SeedR : ℝ) * (Fintype.card Out : ℝ) := by
                rw [Fintype.card_prod, Nat.cast_mul]
              have hinner : ∑ o : Out,
                  |(((FinDist.univUniform (α := SeedR)).prod μQ).map (fun p => (p.1, ExtQ p.1 p.2))).prob (r, o) -
                    (FinDist.univUniform (α := SeedR × Out)).prob (r, o)| =
                  (1 / μY.event P_good) * (1 / (Fintype.card SeedR : ℝ)) * ∑ o : Out,
                    |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                      μY.event P_good / (Fintype.card Out : ℝ)| := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun o _ => ?_)
                rw [hprob_ro r o]; unfold FinDist.univUniform; dsimp only; rw [hcard_ro]
                have hfac : (1 / (Fintype.card SeedR : ℝ)) *
                      (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) / μY.event P_good) -
                      1 / ((Fintype.card SeedR : ℝ) * (Fintype.card Out : ℝ)) =
                    (1 / μY.event P_good) * (1 / (Fintype.card SeedR : ℝ)) *
                      (μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                        μY.event P_good / (Fintype.card Out : ℝ)) := by
                  field_simp [hPg_pos.ne', hR_pos.ne', hO_pos.ne']
                rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
              rw [hinner]; ring
            rw [htvd_eq] at hExt_res
            have hmul := mul_le_mul_of_nonneg_left hExt_res hPg_pos.le
            have hlhs : μY.event P_good * ((1 / μY.event P_good) *
                ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                      μY.event P_good / (Fintype.card Out : ℝ)|)) =
                (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
                  (1 / 2 : ℝ) * ∑ o : Out,
                    |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                      μY.event P_good / (Fintype.card Out : ℝ)| := by
              rw [← mul_assoc, mul_one_div_cancel hPg_pos.ne', one_mul]
            have hnn : 0 ≤ δ_L * μY.event (B τ₀) := mul_nonneg hδL.le hBpos.le
            linarith
      have hPg_le : μY.event P_good ≤ μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := by
        have hPbad_nn : 0 ≤ μY.event P_bad := Finset.sum_nonneg (fun y _ => μY.nonneg y)
        rw [hsplit_all]; linarith
      calc (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR, _
          ≤ (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
              (μY.event P_bad + (1 / 2 : ℝ) * ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => htri_r r)) (by positivity)
        _ = μY.event P_bad + (1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
              (1 / 2 : ℝ) * ∑ o : Out,
                |μY.event (fun y => P_good y ∧ ExtQ r (qBob τ₀ y) = o) -
                  μY.event P_good / (Fintype.card Out : ℝ)| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
            congr 1; field_simp [hR_pos.ne']
        _ ≤ μY.event P_bad + (δ_L * μY.event (B τ₀) + εQ * μY.event P_good) := by linarith
        _ ≤ μY.event P_bad + δ_L * μY.event (B τ₀) +
              εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) := by
            have := mul_le_mul_of_nonneg_left hPg_le hεQ; linarith
    have hsum_bad : ∑ l2 : BobLeak2,
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) =
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) := by
      unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)
      · rw [Finset.sum_eq_single (lBob2 ((τ₀, l1), g1) y)]
        · simp [hy]
        · intro l2 _ hl2; simp [Ne.symm hl2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l2 _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) :=
            fun ⟨h1, h2, _, h4⟩ => hy ⟨h1, h2, h4⟩
          simp [hn])
    have hsum_l2 : ∑ l2 : BobLeak2,
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) =
        μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
      unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ lBob1 τ₀ y = l1
      · rw [Finset.sum_eq_single (lBob2 ((τ₀, l1), g1) y)]
        · simp [hy]
        · intro l2 _ hl2; simp [Ne.symm hl2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l2 _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) :=
            fun ⟨h1, h2, _⟩ => hy ⟨h1, h2⟩
          simp [hn])
    calc ∑ l2 : BobLeak2, _
        ≤ ∑ l2 : BobLeak2,
            (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ BadQ τ₀ (qBob τ₀ y)) +
              δ_L * μY.event (B τ₀) +
              εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2)) :=
          Finset.sum_le_sum (fun l2 _ => hl2_bound l2)
      _ = μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
            (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
            εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_bad,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum_l2]; ring
  have hsum_final :
      (∑ τ₀ : Hist₀, ∑ l1 : BobLeak1, ∑ g1 : AliceLeak1,
        μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) *
          ((1 / (Fintype.card SeedR : ℝ)) * ∑ r : SeedR,
            (1 / 2 : ℝ) * ∑ l2 : BobLeak2, ∑ o : Out,
              |μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2 ∧ ExtQ r (qBob τ₀ y) = o) -
                μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ lBob2 ((τ₀, l1), g1) y = l2) / (Fintype.card Out : ℝ)|)) ≤
      2 * ηQ + (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L + εQ := by
    have hsum_g1 : ∀ τ₀ l1, ∑ g1 : AliceLeak1, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) =
        μX.event (A τ₀) := by
      intro τ₀ l1; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : A τ₀ x
      · rw [Finset.sum_eq_single (gAlice1 τ₀ l1 x)]
        · simp [hx]
        · intro g1 _ hg1; simp [Ne.symm hg1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hx]
    have hsum_l1_bad : ∀ τ₀, ∑ l1 : BobLeak1, μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) =
        μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) := by
      intro τ₀; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)
      · rw [Finset.sum_eq_single (lBob1 τ₀ y)]
        · simp [hy]
        · intro l1 _ hl1; simp [Ne.symm hl1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hy]; refine Finset.sum_eq_zero (fun l1 _ => by
          have hn : ¬(B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) :=
            fun ⟨h1, _, h3⟩ => hy ⟨h1, h3⟩
          simp [hn])
    have hsum_l1 : ∀ τ₀, ∑ l1 : BobLeak1, μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1) = μY.event (B τ₀) := by
      intro τ₀; unfold FinDist.event; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : B τ₀ y
      · rw [Finset.sum_eq_single (lBob1 τ₀ y)]
        · simp [hy]
        · intro l1 _ hl1; simp [Ne.symm hl1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hy]
    have hsum_pT0 : ∑ τ₀ : Hist₀, μX.event (A τ₀) * μY.event (B τ₀) = 1 := by
      have h1 : ∀ τ₀, μX.event (A τ₀) * μY.event (B τ₀) = (μXY.map T₀).prob τ₀ :=
        fun τ₀ => (marginalProb_rectMap μX μY T₀ A B hAB τ₀).symm
      simp_rw [h1]; exact (μXY.map T₀).sum_eq_one
    calc ∑ τ₀, ∑ l1, ∑ g1, _
        ≤ ∑ τ₀, ∑ l1, ∑ g1, μX.event (fun x => A τ₀ x ∧ gAlice1 τ₀ l1 x = g1) *
            (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
              (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
              εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1)) :=
          Finset.sum_le_sum (fun τ₀ _ => Finset.sum_le_sum (fun l1 _ => Finset.sum_le_sum (fun g1 _ =>
            mul_le_mul_of_nonneg_left (hunif_bound τ₀ l1 g1)
              (Finset.sum_nonneg (fun x _ => μX.nonneg x)))))
      _ = ∑ τ₀, ∑ l1, μX.event (A τ₀) *
            (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
              (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
              εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1)) := by
          refine Finset.sum_congr rfl (fun τ₀ _ => Finset.sum_congr rfl (fun l1 _ => ?_))
          rw [← Finset.sum_mul, hsum_g1 τ₀ l1]
      _ = (∑ τ₀, μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y))) +
            (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L *
              (∑ τ₀, μX.event (A τ₀) * μY.event (B τ₀)) +
            εQ * (∑ τ₀, μX.event (A τ₀) * μY.event (B τ₀)) := by
          have hinner : ∀ τ₀,
              ∑ l1 : BobLeak1, μX.event (A τ₀) *
                (μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1 ∧ BadQ τ₀ (qBob τ₀ y)) +
                  (Fintype.card BobLeak2 : ℝ) * δ_L * μY.event (B τ₀) +
                  εQ * μY.event (fun y => B τ₀ y ∧ lBob1 τ₀ y = l1)) =
              μX.event (A τ₀) * μY.event (fun y => B τ₀ y ∧ BadQ τ₀ (qBob τ₀ y)) +
                (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L *
                  (μX.event (A τ₀) * μY.event (B τ₀)) +
                εQ * (μX.event (A τ₀) * μY.event (B τ₀)) := by
            intro τ₀
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
                hsum_l1_bad τ₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum, hsum_l1 τ₀]
            ring
          simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * ηQ + (Fintype.card BobLeak1 : ℝ) * (Fintype.card BobLeak2 : ℝ) * δ_L + εQ := by
          rw [hsum_pT0, mul_one, mul_one]; linarith
  linarith

end Erdos78CZ16

end

section

open scoped BigOperators
open Finset



namespace Erdos78CZ16

def cglHalfStep2 {SrcX SrcY SeedS1 QRest SeedS2 SeedR : Type*}
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (x : SrcX) (y : SrcY) (b : Bool) (q : SeedS1 × QRest) : SeedS1 × QRest :=
  let r1 := ExtW1 q.1 x
  let r2 := ExtW2 (ExtQ r1 q) x
  ExtY (if b then r2 else r1) y

def cglFullStep2 {SrcX SrcY SeedS1 QRest SeedS2 SeedR : Type*}
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (x : SrcX) (y : SrcY) (b : Bool) (q : SeedS1 × QRest) : SeedS1 × QRest :=
  cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY x y (!b)
    (cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY x y b q)

def cglIter2 {SrcX SrcY SeedS1 QRest SeedS2 SeedR : Type*}
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (x : SrcX) (y : SrcY) : ∀ {a : ℕ}, (Fin a → Bool) → (SeedS1 × QRest) → (SeedS1 × QRest)
  | 0, _, q => q
  | a + 1, adv, q =>
    cglFullStep2 ExtW1 ExtQ ExtW2 ExtY x y (adv ⟨a, Nat.lt_succ_self a⟩)
      (cglIter2 ExtW1 ExtQ ExtW2 ExtY x y (fun i => adv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) q)

lemma tvd_proj_fst_uniform
    {α β Hist SeedS1 QRest : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype SeedS1] [Fintype QRest]
    [Nonempty SeedS1] [Nonempty QRest]
    [DecidableEq Hist] [DecidableEq SeedS1] [DecidableEq QRest]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (qBob : Hist → β → SeedS1 × QRest) (η : ℝ)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    FinDist.tvd ((μX.prod μY).map (fun p => (T p, (qBob (T p) p.2).1)))
      (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η := by
  classical
  let proj : Hist × (SeedS1 × QRest) → Hist × SeedS1 := fun p => (p.1, p.2.1)
  have hL : ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2))).map proj =
      (μX.prod μY).map (fun p => (T p, (qBob (T p) p.2).1)) := by
    rw [finDist_map_comp]; rfl
  have hR : (((μX.prod μY).map T).prod (FinDist.univUniform (α := SeedS1 × QRest))).map proj =
      ((μX.prod μY).map T).prod (FinDist.univUniform (α := SeedS1)) := by
    have hp : ((((μX.prod μY).map T).prod (FinDist.univUniform (α := SeedS1 × QRest))).map proj).prob =
        (((μX.prod μY).map T).prod (FinDist.univUniform (α := SeedS1))).prob := by
      funext ⟨τ, s⟩; unfold FinDist.map FinDist.prod FinDist.univUniform proj; dsimp only
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
        · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_prod, Nat.cast_mul]
          have hQ_ne : (Fintype.card QRest : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hS_ne : (Fintype.card SeedS1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hQ_ne, hS_ne]
        · intro s' _ hs'; refine Finset.sum_eq_zero (fun _ _ => by simp [hs'])
        · intro hm; exact absurd (Finset.mem_univ s) hm
      · intro τ' _ hτ'; refine Finset.sum_eq_zero (fun _ _ => by simp [hτ'])
      · intro hm; exact absurd (Finset.mem_univ τ) hm
    have hfin : ∀ {u v : FinDist (Hist × SeedS1)}, u.prob = v.prob → u = v := by
      intro u v h; cases u; cases v; congr
    exact hfin hp
  rw [← hL, ← hR]
  exact (FinDist.tvd_map_le _ _ proj).trans hQ

def cglRoundHistFactor (S1 QRest S2 R t : ℕ) : ℕ :=
  (S1 * QRest * S2 * R) ^ (10 * (t + 1))

noncomputable def cglRoundDelta (S1 QRest S2 R t H_max : ℕ)
    (δ_T δ_L δ_Q εW1 εQ εW2 εY : ℝ) : ℝ :=
  let M := cglRoundHistFactor S1 QRest S2 R t
  let Qtot := S1 * QRest
  10 * ((H_max * M : ℕ) : ℝ) * δ_T +
  10 * ((S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) + (Qtot : ℝ) ^ t * ((S1 : ℝ) ^ t + (S2 : ℝ) ^ t)) * δ_L +
  (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t * δ_Q +
  (3 + (S2 : ℝ) ^ t) * εW1 + εQ + εW2 + 4 * εY

private lemma nat_pow_le_factor (S1 QRest S2 R t a b c d : ℕ)
    (hS1 : 1 ≤ S1) (hQ : 1 ≤ QRest) (hS2 : 1 ≤ S2) (hR : 1 ≤ R)
    (ha : a ≤ 10 * (t + 1)) (hb : b ≤ 10 * (t + 1))
    (hc : c ≤ 10 * (t + 1)) (hd : d ≤ 10 * (t + 1)) :
    S1 ^ a * QRest ^ b * S2 ^ c * R ^ d ≤ cglRoundHistFactor S1 QRest S2 R t := by
  unfold cglRoundHistFactor
  have h1 : S1 ^ a ≤ S1 ^ (10 * (t + 1)) := Nat.pow_le_pow_right hS1 ha
  have h2 : QRest ^ b ≤ QRest ^ (10 * (t + 1)) := Nat.pow_le_pow_right hQ hb
  have h3 : S2 ^ c ≤ S2 ^ (10 * (t + 1)) := Nat.pow_le_pow_right hS2 hc
  have h4 : R ^ d ≤ R ^ (10 * (t + 1)) := Nat.pow_le_pow_right hR hd
  calc S1 ^ a * QRest ^ b * S2 ^ c * R ^ d
      ≤ S1 ^ (10 * (t + 1)) * QRest ^ (10 * (t + 1)) * S2 ^ (10 * (t + 1)) * R ^ (10 * (t + 1)) := by
        gcongr
    _ = (S1 * QRest * S2 * R) ^ (10 * (t + 1)) := by
        rw [mul_pow, mul_pow, mul_pow]

private abbrev TrueH1 (Hist SeedS1 SeedR : Type) (t : ℕ) :=
  (Hist × SeedS1) × (Fin t → SeedR)
private abbrev TrueH2 (Hist SeedS1 SeedR : Type) (t : ℕ) :=
  (TrueH1 Hist SeedS1 SeedR t × SeedR) × (Fin t → SeedS1)
private abbrev TrueH3 (Hist SeedS1 SeedS2 SeedR : Type) (t : ℕ) :=
  (TrueH2 Hist SeedS1 SeedR t × SeedS2) × (Fin t → SeedR)
private abbrev TrueH4 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (TrueH3 Hist SeedS1 SeedS2 SeedR t × SeedR) × ((Fin t → SeedS1 × QRest) × (Fin t → SeedS2))
private abbrev TrueH5 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  TrueH4 Hist SeedS1 QRest SeedS2 SeedR t × (Fin t → SeedR)
private abbrev TrueH6 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (TrueH5 Hist SeedS1 QRest SeedS2 SeedR t × SeedS1) × (Fin t → SeedR)
private abbrev TrueH7 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (TrueH6 Hist SeedS1 QRest SeedS2 SeedR t × SeedR) × ((Fin t → SeedS1 × QRest) × (Fin t → SeedS1))
private abbrev TrueH8 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  TrueH7 Hist SeedS1 QRest SeedS2 SeedR t × (Fin t → SeedR)

private abbrev FalseH1 (Hist SeedS1 SeedR : Type) (t : ℕ) :=
  (Hist × SeedS1) × (Fin t → SeedR)
private abbrev FalseH2 (Hist SeedS1 QRest SeedR : Type) (t : ℕ) :=
  (FalseH1 Hist SeedS1 SeedR t × SeedR) × ((Fin t → SeedS1 × QRest) × (Fin t → SeedS1))
private abbrev FalseH3 (Hist SeedS1 QRest SeedR : Type) (t : ℕ) :=
  FalseH2 Hist SeedS1 QRest SeedR t × (Fin t → SeedR)
private abbrev FalseH4 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (FalseH3 Hist SeedS1 QRest SeedR t × (SeedS1 × (Fin t → SeedS2))) × ((Fin t → SeedR) × (Fin t → SeedR))
private abbrev FalseH5 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (FalseH4 Hist SeedS1 QRest SeedS2 SeedR t × SeedR) × (Fin t → SeedS1)
private abbrev FalseH6 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (FalseH5 Hist SeedS1 QRest SeedS2 SeedR t × SeedS2) × (Fin t → SeedR)
private abbrev FalseH7 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  (FalseH6 Hist SeedS1 QRest SeedS2 SeedR t × SeedR) × ((Fin t → SeedS1 × QRest) × (Fin t → SeedS2))
private abbrev FalseH8 (Hist SeedS1 QRest SeedS2 SeedR : Type) (t : ℕ) :=
  FalseH7 Hist SeedS1 QRest SeedS2 SeedR t × (Fin t → SeedR)

set_option synthInstance.maxSize 262144 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem cgl_fullRound_true_tvd
    {SrcX SrcY SeedS1 QRest SeedS2 SeedR Hist : Type} {t : ℕ}
    [Fintype SrcX] [Fintype SrcY] [Fintype SeedS1] [Fintype QRest]
    [Fintype SeedS2] [Fintype SeedR] [Fintype Hist]
    [Nonempty SeedS1] [Nonempty QRest] [Nonempty SeedS2] [Nonempty SeedR]
    [DecidableEq SrcX] [DecidableEq SrcY] [DecidableEq SeedS1] [DecidableEq QRest]
    [DecidableEq SeedS2] [DecidableEq SeedR] [DecidableEq Hist]
    (μX : FinDist SrcX) (μY : FinDist SrcY)
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (g : Fin t → SrcX → SrcX) (f : Fin t → SrcY → SrcY) (b : Fin t → Bool) (Done : Fin t → Bool)
    (T : SrcX × SrcY → Hist) (hT : IsRectMap T)
    (qBob : Hist → SrcY → SeedS1 × QRest)
    (qTampBob : Hist → SrcY → Fin t → SeedS1 × QRest)
    (qDone : Hist → Fin t → SeedS1 × QRest)
    (hDone_eq : ∀ p j, Done j = true → qTampBob (T p) p.2 j = qDone (T p) j)
    (H_max : ℕ) (hH : Fintype.card Hist ≤ H_max)
    (kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η : ℝ)
    (hkX : μX.HasMinEntropy kX) (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hδQ : 0 < δ_Q)
    (hεW1 : 0 ≤ εW1) (hεQ : 0 ≤ εQ) (hεW2 : 0 ≤ εW2) (hεY : 0 ≤ εY) (hη : 0 ≤ η)
    (hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtW1 : IsStrongSeededExt ExtW1 kX' εW1)
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hExtW2 : IsStrongSeededExt ExtW2 kX' εW2)
    (hExtY : IsStrongSeededExt ExtY kY' εY)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let S1 := Fintype.card SeedS1
    let Q := Fintype.card QRest
    let S2 := Fintype.card SeedS2
    let R := Fintype.card SeedR
    ∃ (Hist' : Type) (_ : Fintype Hist') (_ : DecidableEq Hist')
      (T' : SrcX × SrcY → Hist') (qBob' : Hist' → SrcY → SeedS1 × QRest)
      (qTampBob' : Hist' → SrcY → Fin t → SeedS1 × QRest)
      (qDone' : Hist' → Fin t → SeedS1 × QRest),
      IsRectMap T' ∧
      Fintype.card Hist' ≤ Fintype.card Hist * cglRoundHistFactor S1 Q S2 R t ∧
      (∀ p, qBob' (T' p) p.2 =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 true (qBob (T p) p.2)) ∧
      (∀ p j, qTampBob' (T' p) p.2 j =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY (g j p.1) (f j p.2) (b j) (qTampBob (T p) p.2 j)) ∧
      (∀ p j, (Done j || !b j) = true → qTampBob' (T' p) p.2 j = qDone' (T' p) j) ∧
      FinDist.tvd ((μX.prod μY).map (fun p => (T' p, qBob' (T' p) p.2)))
        (((μX.prod μY).map T').prod FinDist.univUniform) ≤
        3 * η + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY := by
  intro S1 Q S2 R
  have s1Def : SeedS1 := Classical.arbitrary SeedS1
  have s2Def : SeedS2 := Classical.arbitrary SeedS2
  have rDef : SeedR := Classical.arbitrary SeedR
  have qDef : SeedS1 × QRest := (s1Def, Classical.arbitrary QRest)
  have hS1_pos : 1 ≤ S1 := Fintype.card_pos
  have hQ_pos : 1 ≤ Q := Fintype.card_pos
  have hS2_pos : 1 ≤ S2 := Fintype.card_pos
  have hR_pos : 1 ≤ R := Fintype.card_pos
  let rSelOf (q : SeedS1 × QRest) (bj : Bool) (x : SrcX) : SeedR :=
    let r1 := ExtW1 q.1 x
    if bj then ExtW2 (ExtQ r1 q) x else r1
  have hS1 := tvd_proj_fst_uniform μX μY T qBob η hQ
  let gA1 : Hist → SrcX → (Fin t → SeedR) :=
    fun τ x j => if Done j then rSelOf (qDone τ j) (b j) (g j x) else rDef
  have hStep1 := interactive_alice_ext_step μX μY T hT (fun τ y => (qBob τ y).1) gA1 ExtW1
    kX kX' δ_T δ_L εW1 η hkX hδT hδL hεW1 hdropX hExtW1 hS1
  dsimp only at hStep1
  let T1 : SrcX × SrcY → TrueH1 Hist SeedS1 SeedR t :=
    fun p => ((T p, (qBob (T p) p.2).1), gA1 (T p) p.1)
  have hT1 : IsRectMap T1 :=
    isRectMap_alice (isRectMap_bob hT (fun τ y => (qBob τ y).1)) (fun hs x => gA1 hs.1 x)
  let lB2 : TrueH1 Hist SeedS1 SeedR t → SrcY → (Fin t → SeedS1) :=
    fun τ1 y j => if Done j then s1Def else (qTampBob τ1.1.1 y j).1
  have hStep2 := interactive_q_ext_step μX μY T hT qBob (fun τ y => (qBob τ y).1)
    (fun τ _ x => gA1 τ x) (fun τ1 x => ExtW1 τ1.1.2 x) lB2 ExtQ
    kQ' δ_Q εQ η (η + (Fintype.card Hist : ℝ) * δ_T + (Fintype.card (Fin t → SeedR) : ℝ) * δ_L + εW1)
    hδQ hεQ hdropQ hExtQ hQ hStep1
  let T2 : SrcX × SrcY → TrueH2 Hist SeedS1 SeedR t :=
    fun p => ((T1 p, ExtW1 (T1 p).1.2 p.1), lB2 (T1 p) p.2)
  have hT2 : IsRectMap T2 :=
    isRectMap_bob (isRectMap_alice hT1 (fun τ1 x => ExtW1 τ1.1.2 x)) (fun τ1r y => lB2 τ1r.1 y)
  let gA3 : TrueH2 Hist SeedS1 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ2 x j => if Done j then rDef else ExtW1 (τ2.2 j) (g j x)
  have hStep3 := interactive_alice_ext_step μX μY T2 hT2
    (fun τ2 y => ExtQ τ2.1.2 (qBob τ2.1.1.1.1 y)) gA3 ExtW2
    kX kX' δ_T δ_L εW2 _ hkX hδT hδL hεW2 hdropX hExtW2 hStep2
  dsimp only at hStep3
  let T3 : SrcX × SrcY → TrueH3 Hist SeedS1 SeedS2 SeedR t :=
    fun p => ((T2 p, ExtQ (T2 p).1.2 (qBob (T p) p.2)), gA3 (T2 p) p.1)
  have hT3 : IsRectMap T3 :=
    isRectMap_alice (isRectMap_bob hT2 (fun τ2 y => ExtQ τ2.1.2 (qBob τ2.1.1.1.1 y)))
      (fun τ2s x => gA3 τ2s.1 x)
  let DoneMid : Fin t → Bool := fun j => Done j || !b j
  let gB4 : TrueH3 Hist SeedS1 SeedS2 SeedR t → SrcY → (Fin t → SeedS1 × QRest) × (Fin t → SeedS2) :=
    fun τ3 y =>
      (fun j =>
        if Done j then ExtY (τ3.1.1.1.1.2 j) (f j y)
        else if !b j then ExtY (τ3.2 j) (f j y)
        else qDef,
       fun j =>
        if !Done j && b j then ExtQ (τ3.2 j) (qTampBob τ3.1.1.1.1.1.1 y j) else s2Def)
  have hStep4 := interactive_bob_ext_step μX μY T3 hT3
    (fun τ3 x => ExtW2 τ3.1.2 x) gB4 ExtY
    kY kY' δ_T δ_L εY _ hkY hδT hδL hεY hdropY hExtY hStep3
  dsimp only at hStep4
  let T4 : SrcX × SrcY → TrueH4 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T3 p, ExtW2 (T3 p).1.2 p.1), gB4 (T3 p) p.2)
  have hT4 : IsRectMap T4 :=
    isRectMap_bob (isRectMap_alice hT3 (fun τ3 x => ExtW2 τ3.1.2 x)) (fun τ3r y => gB4 τ3r.1 y)
  let gA5 : TrueH4 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ4 x j => if !Done j && b j then ExtW2 (τ4.2.2 j) (g j x) else rDef
  have hStep5 := tvd_append_alice_to_bob_uniform μX μY T4 hT4
    (fun τ4 y => ExtY τ4.1.2 y) gA5 _ hStep4
  let T5 : SrcX × SrcY → TrueH5 Hist SeedS1 QRest SeedS2 SeedR t := fun p => (T4 p, gA5 (T4 p) p.1)
  have hT5 : IsRectMap T5 := isRectMap_alice hT4 gA5
  let qBarBob : TrueH5 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → SeedS1 × QRest := fun τ5 y => ExtY τ5.1.1.2 y
  let qBarDone : TrueH5 Hist SeedS1 QRest SeedS2 SeedR t → Fin t → SeedS1 × QRest := fun τ5 j => τ5.1.2.1 j
  let qBarTampBob : TrueH5 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → Fin t → SeedS1 × QRest :=
    fun τ5 y j => if DoneMid j then qBarDone τ5 j else ExtY (τ5.2 j) (f j y)
  have hBar_hon : ∀ p, qBarBob (T5 p) p.2 =
      cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 true (qBob (T p) p.2) := fun _ => rfl
  have hBar_tamp : ∀ p j, qBarTampBob (T5 p) p.2 j =
      cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY (g j p.1) (f j p.2) (b j) (qTampBob (T p) p.2 j) := by
    intro p j
    unfold qBarTampBob qBarDone DoneMid cglHalfStep2
    by_cases hd : Done j = true
    · simp only [hd, Bool.true_or, ↓reduceIte, T5, T4, gB4, T3, T2, T1, gA1, rSelOf]
      rw [hDone_eq p j hd]
    · have hdf : Done j = false := Bool.eq_false_iff.mpr hd
      cases hbj : b j
      · simp only [hdf, hbj, Bool.not_false, Bool.false_or, ↓reduceIte,
          T5, T4, gB4, T3, gA3, T2, lB2, T1, Bool.false_eq_true]
      · simp only [hdf, hbj, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          T5, gA5, Bool.not_false, Bool.true_and, T4, gB4, T3, gA3, T2, lB2, T1]
  have hS1_bar := tvd_proj_fst_uniform μX μY T5 qBarBob _ hStep5
  let gA6 : TrueH5 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ5 x j => if DoneMid j then rSelOf (qBarDone τ5 j) (!b j) (g j x) else rDef
  have hStep6 := interactive_alice_ext_step μX μY T5 hT5 (fun τ5 y => (qBarBob τ5 y).1) gA6 ExtW1
    kX kX' δ_T δ_L εW1 _ hkX hδT hδL hεW1 hdropX hExtW1 hS1_bar
  dsimp only at hStep6
  let T6 : SrcX × SrcY → TrueH6 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T5 p, (qBarBob (T5 p) p.2).1), gA6 (T5 p) p.1)
  have hT6 : IsRectMap T6 :=
    isRectMap_alice (isRectMap_bob hT5 (fun τ5 y => (qBarBob τ5 y).1)) (fun hs x => gA6 hs.1 x)
  let gB7 : TrueH6 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → (Fin t → SeedS1 × QRest) × (Fin t → SeedS1) :=
    fun τ6 y =>
      (fun j => if DoneMid j then ExtY (τ6.2 j) (f j y) else qDef,
       fun j => if DoneMid j then s1Def else (qBarTampBob τ6.1.1 y j).1)
  have hStep7 := interactive_bob_ext_step μX μY T6 hT6
    (fun τ6 x => ExtW1 τ6.1.2 x) gB7 ExtY
    kY kY' δ_T δ_L εY _ hkY hδT hδL hεY hdropY hExtY hStep6
  dsimp only at hStep7
  let T7 : SrcX × SrcY → TrueH7 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T6 p, ExtW1 (T6 p).1.2 p.1), gB7 (T6 p) p.2)
  have hT7 : IsRectMap T7 :=
    isRectMap_bob (isRectMap_alice hT6 (fun τ6 x => ExtW1 τ6.1.2 x)) (fun τ6r y => gB7 τ6r.1 y)
  let gA8 : TrueH7 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ7 x j => if DoneMid j then rDef else ExtW1 (τ7.2.2 j) (g j x)
  have hStep8 := tvd_append_alice_to_bob_uniform μX μY T7 hT7
    (fun τ7 y => ExtY τ7.1.2 y) gA8 _ hStep7
  let T8 : SrcX × SrcY → TrueH8 Hist SeedS1 QRest SeedS2 SeedR t := fun p => (T7 p, gA8 (T7 p) p.1)
  have hT8 : IsRectMap T8 := isRectMap_alice hT7 gA8
  refine ⟨TrueH8 Hist SeedS1 QRest SeedS2 SeedR t, inferInstance, inferInstance, T8,
    fun τ8 y => ExtY τ8.1.1.2 y,
    fun τ8 y j => if DoneMid j then τ8.1.2.1 j else ExtY (τ8.2 j) (f j y),
    fun τ8 j => τ8.1.2.1 j,
    hT8, ?_, ?_, ?_, ?_, ?_⟩
  ·
    simp only [TrueH8, TrueH7, TrueH6, TrueH5, TrueH4, TrueH3, TrueH2, TrueH1,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (Fintype.card Hist)
      (nat_pow_le_factor S1 Q S2 R t (4 * t + 2) (2 * t) (t + 1) (5 * t + 3)
        hS1_pos hQ_pos hS2_pos hR_pos (by omega) (by omega) (by omega) (by omega)))
    rw [mul_pow]; ring
  · intro p; rfl
  · intro p j
    dsimp only
    unfold cglFullStep2
    rw [← hBar_tamp p j]
    unfold cglHalfStep2
    by_cases hdm : DoneMid j = true
    · have hqeq : qBarTampBob (T5 p) p.2 j = qBarDone (T5 p) j := by
        unfold qBarTampBob; simp [hdm]
      rw [hqeq]
      simp only [hdm, ↓reduceIte, T8, T7, gB7, T6, gA6, rSelOf]
    · have hdmf : DoneMid j = false := Bool.eq_false_iff.mpr hdm
      have hbj : b j = true := by
        unfold DoneMid at hdmf
        cases h : b j <;> simp [h] at hdmf ⊢
      simp only [hdmf, hbj, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        T8, gA8, T7, gB7, T6]
  · intro p j hj; simp [DoneMid, hj]
  ·
    have hcard_le : ∀ (a b c d : ℕ), a ≤ 10 * (t + 1) → b ≤ 10 * (t + 1) →
        c ≤ 10 * (t + 1) → d ≤ 10 * (t + 1) →
        ((Fintype.card Hist * (S1 ^ a * Q ^ b * S2 ^ c * R ^ d) : ℕ) : ℝ) ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      intro a b c d ha hb hc hd
      exact_mod_cast Nat.mul_le_mul hH (nat_pow_le_factor S1 Q S2 R t a b c d hS1_pos hQ_pos hS2_pos hR_pos ha hb hc hd)
    have hM1 : (Fintype.card Hist : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have := hcard_le 0 0 0 0 (by omega) (by omega) (by omega) (by omega)
      simpa using this
    have hM2 : (Fintype.card (TrueH2 Hist SeedS1 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (TrueH2 Hist SeedS1 SeedR t) = Fintype.card Hist * (S1 ^ (t + 1) * Q ^ 0 * S2 ^ 0 * R ^ (t + 1)) := by
        simp only [TrueH2, TrueH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM3 : (Fintype.card (TrueH3 Hist SeedS1 SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (TrueH3 Hist SeedS1 SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (t + 1) * Q ^ 0 * S2 ^ 1 * R ^ (2 * t + 1)) := by
        simp only [TrueH3, TrueH2, TrueH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM5 : (Fintype.card (TrueH5 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (TrueH5 Hist SeedS1 QRest SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (2 * t + 1) * Q ^ t * S2 ^ (t + 1) * R ^ (3 * t + 2)) := by
        simp only [TrueH5, TrueH4, TrueH3, TrueH2, TrueH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM6 : (Fintype.card (TrueH6 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (TrueH6 Hist SeedS1 QRest SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (2 * t + 2) * Q ^ t * S2 ^ (t + 1) * R ^ (4 * t + 2)) := by
        simp only [TrueH6, TrueH5, TrueH4, TrueH3, TrueH2, TrueH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hS1_ge1 : (1 : ℝ) ≤ (S1 : ℝ) := by exact_mod_cast hS1_pos
    have hS2_ge1 : (1 : ℝ) ≤ (S2 : ℝ) := by exact_mod_cast hS2_pos
    have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
    have hS2t : (1 : ℝ) ≤ (S2 : ℝ) ^ t := one_le_pow₀ hS2_ge1
    have hRt : (R : ℝ) ^ t ≤ (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) := by
      have h1 : (R : ℝ) ^ t ≤ (R : ℝ) ^ (2 * t) :=
        pow_le_pow_right₀ hR_ge1 (by omega)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (R : ℝ) by positivity) (2 * t)]
    have hS1t1 : (S1 : ℝ) * (S1 : ℝ) ^ t ≤ (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t := by
      rw [← pow_succ']
      exact le_mul_of_one_le_right (by positivity) hS2t
    have hM2' : (Fintype.card (TrueH2 Hist SeedS1 SeedR t) : ℝ) * δ_T ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := mul_le_mul_of_nonneg_right hM2 hδT.le
    have hM3' : (Fintype.card (TrueH3 Hist SeedS1 SeedS2 SeedR t) : ℝ) * δ_T ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := mul_le_mul_of_nonneg_right hM3 hδT.le
    have hM5' : (Fintype.card (TrueH5 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) * δ_T ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := mul_le_mul_of_nonneg_right hM5 hδT.le
    have hM6' : (Fintype.card (TrueH6 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) * δ_T ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := mul_le_mul_of_nonneg_right hM6 hδT.le
    have hM1' := mul_le_mul_of_nonneg_right hM1 hδT.le
    have hRt' := mul_le_mul_of_nonneg_right hRt hδL.le
    have hS1t1' := mul_le_mul_of_nonneg_right hS1t1 hδQ.le
    have hS2t' := mul_le_mul_of_nonneg_right hS2t hεW1
    have hHM_nn : (0 : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := by positivity
    have hL1_nn : (0 : ℝ) ≤ ((S1 : ℝ) * (Q : ℝ)) ^ t * (S1 : ℝ) ^ t * δ_L := by positivity
    have hL2_nn : (0 : ℝ) ≤ ((S1 : ℝ) * (Q : ℝ)) ^ t * (S2 : ℝ) ^ t * δ_L := by positivity
    have hL3_nn : (0 : ℝ) ≤ (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) * δ_L := by positivity
    have hC1 : (Fintype.card (Fin t → SeedR) : ℝ) = (R : ℝ) ^ t := by simp [R]
    have hC2 : (Fintype.card (Fin t → SeedS1) : ℝ) = (S1 : ℝ) ^ t := by simp [S1]
    have hC3 : (Fintype.card ((Fin t → SeedS1 × QRest) × (Fin t → SeedS2)) : ℝ) =
        ((S1 : ℝ) * (Q : ℝ)) ^ t * (S2 : ℝ) ^ t := by simp [S1, Q, S2]
    have hC4 : (Fintype.card ((Fin t → SeedS1 × QRest) × (Fin t → SeedS1)) : ℝ) =
        ((S1 : ℝ) * (Q : ℝ)) ^ t * (S1 : ℝ) ^ t := by simp [S1, Q]
    simp only [cglRoundDelta]
    rw [hC1, hC2, hC3, hC4] at hStep8
    have hQtot : ((S1 * Q : ℕ) : ℝ) = (S1 : ℝ) * (Q : ℝ) := Nat.cast_mul S1 Q
    rw [hQtot]
    have hS1_eq : (Fintype.card SeedS1 : ℝ) = (S1 : ℝ) := rfl
    rw [hS1_eq] at hStep8
    refine le_trans hStep8 ?_
    linarith only [hM1', hM2', hM3', hM5', hM6', hRt', hS1t1', hS2t',
      hHM_nn, hL1_nn, hL2_nn, hL3_nn, hη, hεW1, hεQ, hεW2, hεY]

set_option synthInstance.maxSize 262144 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem cgl_fullRound_false_tvd
    {SrcX SrcY SeedS1 QRest SeedS2 SeedR Hist : Type} {t : ℕ}
    [Fintype SrcX] [Fintype SrcY] [Fintype SeedS1] [Fintype QRest]
    [Fintype SeedS2] [Fintype SeedR] [Fintype Hist]
    [Nonempty SeedS1] [Nonempty QRest] [Nonempty SeedS2] [Nonempty SeedR]
    [DecidableEq SrcX] [DecidableEq SrcY] [DecidableEq SeedS1] [DecidableEq QRest]
    [DecidableEq SeedS2] [DecidableEq SeedR] [DecidableEq Hist]
    (μX : FinDist SrcX) (μY : FinDist SrcY)
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (g : Fin t → SrcX → SrcX) (f : Fin t → SrcY → SrcY) (b : Fin t → Bool) (Done : Fin t → Bool)
    (T : SrcX × SrcY → Hist) (hT : IsRectMap T)
    (qBob : Hist → SrcY → SeedS1 × QRest)
    (qTampBob : Hist → SrcY → Fin t → SeedS1 × QRest)
    (qDone : Hist → Fin t → SeedS1 × QRest)
    (hDone_eq : ∀ p j, Done j = true → qTampBob (T p) p.2 j = qDone (T p) j)
    (H_max : ℕ) (hH : Fintype.card Hist ≤ H_max)
    (kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η : ℝ)
    (hkX : μX.HasMinEntropy kX) (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hδQ : 0 < δ_Q)
    (hεW1 : 0 ≤ εW1) (hεQ : 0 ≤ εQ) (hεW2 : 0 ≤ εW2) (hεY : 0 ≤ εY) (hη : 0 ≤ η)
    (hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtW1 : IsStrongSeededExt ExtW1 kX' εW1)
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hExtW2 : IsStrongSeededExt ExtW2 kX' εW2)
    (hExtY : IsStrongSeededExt ExtY kY' εY)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let S1 := Fintype.card SeedS1
    let Q := Fintype.card QRest
    let S2 := Fintype.card SeedS2
    let R := Fintype.card SeedR
    ∃ (Hist' : Type) (_ : Fintype Hist') (_ : DecidableEq Hist')
      (T' : SrcX × SrcY → Hist') (qBob' : Hist' → SrcY → SeedS1 × QRest)
      (qTampBob' : Hist' → SrcY → Fin t → SeedS1 × QRest)
      (qDone' : Hist' → Fin t → SeedS1 × QRest),
      IsRectMap T' ∧
      Fintype.card Hist' ≤ Fintype.card Hist * cglRoundHistFactor S1 Q S2 R t ∧
      (∀ p, qBob' (T' p) p.2 =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 false (qBob (T p) p.2)) ∧
      (∀ p j, qTampBob' (T' p) p.2 j =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY (g j p.1) (f j p.2) (b j) (qTampBob (T p) p.2 j)) ∧
      (∀ p j, (Done j || b j) = true → qTampBob' (T' p) p.2 j = qDone' (T' p) j) ∧
      FinDist.tvd ((μX.prod μY).map (fun p => (T' p, qBob' (T' p) p.2)))
        (((μX.prod μY).map T').prod FinDist.univUniform) ≤
        3 * η + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY := by
  intro S1 Q S2 R
  have s1Def : SeedS1 := Classical.arbitrary SeedS1
  have s2Def : SeedS2 := Classical.arbitrary SeedS2
  have rDef : SeedR := Classical.arbitrary SeedR
  have qDef : SeedS1 × QRest := (s1Def, Classical.arbitrary QRest)
  have hS1_pos : 1 ≤ S1 := Fintype.card_pos
  have hQ_pos : 1 ≤ Q := Fintype.card_pos
  have hS2_pos : 1 ≤ S2 := Fintype.card_pos
  have hR_pos : 1 ≤ R := Fintype.card_pos
  let rSelOf (q : SeedS1 × QRest) (bj : Bool) (x : SrcX) : SeedR :=
    let r1 := ExtW1 q.1 x
    if bj then ExtW2 (ExtQ r1 q) x else r1
  have hS1 := tvd_proj_fst_uniform μX μY T qBob η hQ
  let gA1 : Hist → SrcX → (Fin t → SeedR) :=
    fun τ x j => if Done j then rSelOf (qDone τ j) (b j) (g j x) else rDef
  have hStep1 := interactive_alice_ext_step μX μY T hT (fun τ y => (qBob τ y).1) gA1 ExtW1
    kX kX' δ_T δ_L εW1 η hkX hδT hδL hεW1 hdropX hExtW1 hS1
  dsimp only at hStep1
  let T1 : SrcX × SrcY → FalseH1 Hist SeedS1 SeedR t :=
    fun p => ((T p, (qBob (T p) p.2).1), gA1 (T p) p.1)
  have hT1 : IsRectMap T1 :=
    isRectMap_alice (isRectMap_bob hT (fun τ y => (qBob τ y).1)) (fun hs x => gA1 hs.1 x)
  let gB2 : FalseH1 Hist SeedS1 SeedR t → SrcY → (Fin t → SeedS1 × QRest) × (Fin t → SeedS1) :=
    fun τ1 y =>
      (fun j => if Done j then ExtY (τ1.2 j) (f j y) else qDef,
       fun j => if Done j then s1Def else (qTampBob τ1.1.1 y j).1)
  have hStep2 := interactive_bob_ext_step μX μY T1 hT1
    (fun τ1 x => ExtW1 τ1.1.2 x) gB2 ExtY
    kY kY' δ_T δ_L εY _ hkY hδT hδL hεY hdropY hExtY hStep1
  dsimp only at hStep2
  let T2 : SrcX × SrcY → FalseH2 Hist SeedS1 QRest SeedR t :=
    fun p => ((T1 p, ExtW1 (T1 p).1.2 p.1), gB2 (T1 p) p.2)
  have hT2 : IsRectMap T2 :=
    isRectMap_bob (isRectMap_alice hT1 (fun τ1 x => ExtW1 τ1.1.2 x)) (fun τ1r y => gB2 τ1r.1 y)
  let gA3 : FalseH2 Hist SeedS1 QRest SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ2 x j => if Done j then rDef else ExtW1 (τ2.2.2 j) (g j x)
  have hStep3 := tvd_append_alice_to_bob_uniform μX μY T2 hT2
    (fun τ2 y => ExtY τ2.1.2 y) gA3 _ hStep2
  let T3 : SrcX × SrcY → FalseH3 Hist SeedS1 QRest SeedR t := fun p => (T2 p, gA3 (T2 p) p.1)
  have hT3 : IsRectMap T3 := isRectMap_alice hT2 gA3
  let qBarBob : FalseH3 Hist SeedS1 QRest SeedR t → SrcY → SeedS1 × QRest := fun τ3 y => ExtY τ3.1.1.2 y
  let qBarDone : FalseH3 Hist SeedS1 QRest SeedR t → Fin t → SeedS1 × QRest := fun τ3 j => τ3.1.2.1 j
  have hS1_bar := tvd_proj_fst_uniform μX μY T3 qBarBob _ hStep3
  let lB4 : FalseH3 Hist SeedS1 QRest SeedR t → SrcY → (Fin t → SeedS2) :=
    fun τ3 y j => if !Done j && b j then ExtQ (τ3.2 j) (qTampBob τ3.1.1.1.1.1 y j) else s2Def
  let gA4 : FalseH3 Hist SeedS1 QRest SeedR t → (Fin t → SeedS2) → SrcX → (Fin t → SeedR) × (Fin t → SeedR) :=
    fun τ3 l4 x =>
      (fun j => if Done j then rSelOf (qBarDone τ3 j) (!b j) (g j x) else rDef,
       fun j => if !Done j && b j then ExtW2 (l4 j) (g j x) else rDef)
  have hStep4 := interactive_alice_ext_step_corr_bob μX μY T3 hT3
    (fun τ3 y => (qBarBob τ3 y).1) lB4 gA4 ExtW1
    kX kX' δ_T δ_L εW1 _ hkX hδT hδL hεW1 hdropX hExtW1 hS1_bar
  dsimp only at hStep4
  let T4 : SrcX × SrcY → FalseH4 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T3 p, ((qBarBob (T3 p) p.2).1, lB4 (T3 p) p.2)), gA4 (T3 p) (lB4 (T3 p) p.2) p.1)
  have hT4 : IsRectMap T4 :=
    isRectMap_alice (isRectMap_bob hT3 (fun τ3 y => ((qBarBob τ3 y).1, lB4 τ3 y)))
      (fun τ3b x => gA4 τ3b.1 τ3b.2.2 x)
  let qBarTampBob : FalseH4 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → Fin t → SeedS1 × QRest :=
    fun τ4 y j =>
      if Done j then qBarDone τ4.1.1 j
      else if b j then ExtY (τ4.2.2 j) (f j y)
      else ExtY (τ4.1.1.2 j) (f j y)
  have hBar_tamp : ∀ p j, qBarTampBob (T4 p) p.2 j =
      cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY (g j p.1) (f j p.2) (b j) (qTampBob (T p) p.2 j) := by
    intro p j
    unfold qBarTampBob qBarDone cglHalfStep2
    by_cases hd : Done j = true
    · simp only [hd, ↓reduceIte, T4, T3, T2, gB2, T1, gA1, rSelOf]
      rw [hDone_eq p j hd]
    · have hdf : Done j = false := Bool.eq_false_iff.mpr hd
      cases hbj : b j
      · simp only [hdf, Bool.false_eq_true, ↓reduceIte, T4, T3, gA3, T2, gB2, T1]
      · simp only [hdf, hbj, Bool.false_eq_true, ↓reduceIte,
          T4, gA4, Bool.not_false, Bool.true_and, lB4, T3, gA3, T2, gB2, T1]
  let lB5 : FalseH4 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → (Fin t → SeedS1) :=
    fun τ4 y j => if Done j then s1Def else (qBarTampBob τ4 y j).1
  have hStep5 := interactive_q_ext_step μX μY T3 hT3 qBarBob
    (fun τ3 y => ((qBarBob τ3 y).1, lB4 τ3 y))
    (fun τ3 lb x => gA4 τ3 lb.2 x)
    (fun τ4 x => ExtW1 τ4.1.2.1 x) lB5 ExtQ
    kQ' δ_Q εQ _ _ hδQ hεQ hdropQ hExtQ hStep3 hStep4
  dsimp only at hStep5
  let T5 : SrcX × SrcY → FalseH5 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T4 p, ExtW1 (T4 p).1.2.1 p.1), lB5 (T4 p) p.2)
  have hT5 : IsRectMap T5 :=
    isRectMap_bob (isRectMap_alice hT4 (fun τ4 x => ExtW1 τ4.1.2.1 x)) (fun τ4r y => lB5 τ4r.1 y)
  let gA6 : FalseH5 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ5 x j => if Done j then rDef else ExtW1 (τ5.2 j) (g j x)
  have hStep6 := interactive_alice_ext_step μX μY T5 hT5
    (fun τ5 y => ExtQ τ5.1.2 (qBarBob τ5.1.1.1.1 y)) gA6 ExtW2
    kX kX' δ_T δ_L εW2 _ hkX hδT hδL hεW2 hdropX hExtW2 hStep5
  dsimp only at hStep6
  let T6 : SrcX × SrcY → FalseH6 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T5 p, ExtQ (T5 p).1.2 (qBarBob (T3 p) p.2)), gA6 (T5 p) p.1)
  have hT6 : IsRectMap T6 :=
    isRectMap_alice (isRectMap_bob hT5 (fun τ5 y => ExtQ τ5.1.2 (qBarBob τ5.1.1.1.1 y)))
      (fun τ5s x => gA6 τ5s.1 x)
  let DoneNext : Fin t → Bool := fun j => Done j || b j
  let gB7 : FalseH6 Hist SeedS1 QRest SeedS2 SeedR t → SrcY → (Fin t → SeedS1 × QRest) × (Fin t → SeedS2) :=
    fun τ6 y =>
      (fun j =>
        if Done j then ExtY (τ6.1.1.1.1.2.1 j) (f j y)
        else if b j then ExtY (τ6.2 j) (f j y)
        else qDef,
       fun j =>
        if !Done j && !b j then ExtQ (τ6.2 j) (qBarTampBob τ6.1.1.1.1 y j) else s2Def)
  have hStep7 := interactive_bob_ext_step μX μY T6 hT6
    (fun τ6 x => ExtW2 τ6.1.2 x) gB7 ExtY
    kY kY' δ_T δ_L εY _ hkY hδT hδL hεY hdropY hExtY hStep6
  dsimp only at hStep7
  let T7 : SrcX × SrcY → FalseH7 Hist SeedS1 QRest SeedS2 SeedR t :=
    fun p => ((T6 p, ExtW2 (T6 p).1.2 p.1), gB7 (T6 p) p.2)
  have hT7 : IsRectMap T7 :=
    isRectMap_bob (isRectMap_alice hT6 (fun τ6 x => ExtW2 τ6.1.2 x)) (fun τ6r y => gB7 τ6r.1 y)
  let gA8 : FalseH7 Hist SeedS1 QRest SeedS2 SeedR t → SrcX → (Fin t → SeedR) :=
    fun τ7 x j => if !Done j && !b j then ExtW2 (τ7.2.2 j) (g j x) else rDef
  have hStep8 := tvd_append_alice_to_bob_uniform μX μY T7 hT7
    (fun τ7 y => ExtY τ7.1.2 y) gA8 _ hStep7
  let T8 : SrcX × SrcY → FalseH8 Hist SeedS1 QRest SeedS2 SeedR t := fun p => (T7 p, gA8 (T7 p) p.1)
  have hT8 : IsRectMap T8 := isRectMap_alice hT7 gA8
  refine ⟨FalseH8 Hist SeedS1 QRest SeedS2 SeedR t, inferInstance, inferInstance, T8,
    fun τ8 y => ExtY τ8.1.1.2 y,
    fun τ8 y j => if DoneNext j then τ8.1.2.1 j else ExtY (τ8.2 j) (f j y),
    fun τ8 j => τ8.1.2.1 j,
    hT8, ?_, ?_, ?_, ?_, ?_⟩
  ·
    simp only [FalseH8, FalseH7, FalseH6, FalseH5, FalseH4, FalseH3, FalseH2, FalseH1,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (Fintype.card Hist)
      (nat_pow_le_factor S1 Q S2 R t (4 * t + 2) (2 * t) (2 * t + 1) (6 * t + 3)
        hS1_pos hQ_pos hS2_pos hR_pos (by omega) (by omega) (by omega) (by omega)))
    rw [mul_pow]; ring
  · intro p; rfl
  · intro p j
    dsimp only
    unfold cglFullStep2
    rw [← hBar_tamp p j]
    unfold cglHalfStep2 DoneNext
    by_cases hd : Done j = true
    · have hqeq : qBarTampBob (T4 p) p.2 j = qBarDone (T3 p) j := by
        unfold qBarTampBob; simp [hd]; rfl
      rw [hqeq]
      simp only [hd, Bool.true_or, ↓reduceIte, T8, T7, gB7, T6, T5, T4, gA4, rSelOf]
    · have hdf : Done j = false := Bool.eq_false_iff.mpr hd
      cases hbj : b j
      · simp only [hdf, hbj, Bool.false_or, Bool.false_eq_true, Bool.not_false, Bool.true_and,
          ↓reduceIte, T8, gA8, T7, gB7, T6, gA6, T5, lB5]
      · simp only [hdf, hbj, Bool.false_or, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, T8, T7, gB7, T6, gA6, T5, lB5]
  · intro p j hj; simp [DoneNext, hj]
  ·
    have hcard_le : ∀ (a b c d : ℕ), a ≤ 10 * (t + 1) → b ≤ 10 * (t + 1) →
        c ≤ 10 * (t + 1) → d ≤ 10 * (t + 1) →
        ((Fintype.card Hist * (S1 ^ a * Q ^ b * S2 ^ c * R ^ d) : ℕ) : ℝ) ≤
        ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      intro a b c d ha hb hc hd
      exact_mod_cast Nat.mul_le_mul hH (nat_pow_le_factor S1 Q S2 R t a b c d hS1_pos hQ_pos hS2_pos hR_pos ha hb hc hd)
    have hM0 : (Fintype.card Hist : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have := hcard_le 0 0 0 0 (by omega) (by omega) (by omega) (by omega); simpa using this
    have hM1 : (Fintype.card (FalseH1 Hist SeedS1 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (FalseH1 Hist SeedS1 SeedR t) = Fintype.card Hist * (S1 ^ 1 * Q ^ 0 * S2 ^ 0 * R ^ t) := by
        simp only [FalseH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM3 : (Fintype.card (FalseH3 Hist SeedS1 QRest SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (FalseH3 Hist SeedS1 QRest SeedR t) = Fintype.card Hist * (S1 ^ (2 * t + 1) * Q ^ t * S2 ^ 0 * R ^ (2 * t + 1)) := by
        simp only [FalseH3, FalseH2, FalseH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM5 : (Fintype.card (FalseH5 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (FalseH5 Hist SeedS1 QRest SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (3 * t + 2) * Q ^ t * S2 ^ t * R ^ (4 * t + 2)) := by
        simp only [FalseH5, FalseH4, FalseH3, FalseH2, FalseH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hM6 : (Fintype.card (FalseH6 Hist SeedS1 QRest SeedS2 SeedR t) : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) := by
      have h1 : Fintype.card (FalseH6 Hist SeedS1 QRest SeedS2 SeedR t) = Fintype.card Hist * (S1 ^ (3 * t + 2) * Q ^ t * S2 ^ (t + 1) * R ^ (5 * t + 2)) := by
        simp only [FalseH6, FalseH5, FalseH4, FalseH3, FalseH2, FalseH1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [mul_pow]; ring
      rw [h1]; exact hcard_le _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    have hS2_ge1 : (1 : ℝ) ≤ (S2 : ℝ) := by exact_mod_cast hS2_pos
    have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
    have hS2t : (1 : ℝ) ≤ (S2 : ℝ) ^ t := one_le_pow₀ hS2_ge1
    have hRt : (R : ℝ) ^ t ≤ (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) := by
      have h1 : (R : ℝ) ^ t ≤ (R : ℝ) ^ (2 * t) := pow_le_pow_right₀ hR_ge1 (by omega)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (R : ℝ) by positivity) (2 * t)]
    have hR2t : (R : ℝ) ^ t * (R : ℝ) ^ t = (R : ℝ) ^ (2 * t) := by rw [← pow_add, two_mul]
    have hS1t1 : (S1 : ℝ) * (S2 : ℝ) ^ t * (S1 : ℝ) ^ t = (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t := by
      rw [pow_succ']; ring
    have hM0' := mul_le_mul_of_nonneg_right hM0 hδT.le
    have hM1' := mul_le_mul_of_nonneg_right hM1 hδT.le
    have hM3' := mul_le_mul_of_nonneg_right hM3 hδT.le
    have hM5' := mul_le_mul_of_nonneg_right hM5 hδT.le
    have hM6' := mul_le_mul_of_nonneg_right hM6 hδT.le
    have hRt' := mul_le_mul_of_nonneg_right hRt hδL.le
    have hR2t' : (S2 : ℝ) ^ t * ((R : ℝ) ^ t * (R : ℝ) ^ t * δ_L) =
        (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) * δ_L := by rw [hR2t]; ring
    have hS1t1' : (S1 : ℝ) * (S2 : ℝ) ^ t * (S1 : ℝ) ^ t * δ_Q =
        (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t * δ_Q := by rw [hS1t1]
    have hHM_nn : (0 : ℝ) ≤ ((H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) : ℝ) * δ_T := by positivity
    have hL1_nn : (0 : ℝ) ≤ ((S1 : ℝ) * (Q : ℝ)) ^ t * (S1 : ℝ) ^ t * δ_L := by positivity
    have hL2_nn : (0 : ℝ) ≤ ((S1 : ℝ) * (Q : ℝ)) ^ t * (S2 : ℝ) ^ t * δ_L := by positivity
    have hL3_nn : (0 : ℝ) ≤ (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) * δ_L := by positivity
    have hC1 : (Fintype.card (Fin t → SeedR) : ℝ) = (R : ℝ) ^ t := by simp [R]
    have hC2 : (Fintype.card (Fin t → SeedS1) : ℝ) = (S1 : ℝ) ^ t := by simp [S1]
    have hC3 : (Fintype.card (Fin t → SeedS2) : ℝ) = (S2 : ℝ) ^ t := by simp [S2]
    have hC4 : (Fintype.card ((Fin t → SeedS1 × QRest) × (Fin t → SeedS1)) : ℝ) =
        ((S1 : ℝ) * (Q : ℝ)) ^ t * (S1 : ℝ) ^ t := by simp [S1, Q]
    have hC5 : (Fintype.card ((Fin t → SeedS1 × QRest) × (Fin t → SeedS2)) : ℝ) =
        ((S1 : ℝ) * (Q : ℝ)) ^ t * (S2 : ℝ) ^ t := by simp [S1, Q, S2]
    have hC6 : (Fintype.card ((Fin t → SeedR) × (Fin t → SeedR)) : ℝ) =
        (R : ℝ) ^ t * (R : ℝ) ^ t := by simp [R]
    have hC7 : (Fintype.card (SeedS1 × (Fin t → SeedS2)) : ℝ) =
        (S1 : ℝ) * (S2 : ℝ) ^ t := by simp [S1, S2]
    simp only [cglRoundDelta]
    rw [hC1, hC2, hC3, hC4, hC5, hC6, hC7] at hStep8
    have hQtot : ((S1 * Q : ℕ) : ℝ) = (S1 : ℝ) * (Q : ℝ) := Nat.cast_mul S1 Q
    rw [hQtot]
    refine le_trans hStep8 ?_
    linarith only [hM0', hM1', hM3', hM5', hM6', hRt', hR2t', hS1t1',
      hHM_nn, hL1_nn, hL2_nn, hL3_nn, hη, hεW1, hεQ, hεW2, hεY]

set_option synthInstance.maxSize 262144 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem cgl_fullRound_tvd
    {SrcX SrcY SeedS1 QRest SeedS2 SeedR Hist : Type} {t : ℕ}
    [Fintype SrcX] [Fintype SrcY] [Fintype SeedS1] [Fintype QRest]
    [Fintype SeedS2] [Fintype SeedR] [Fintype Hist]
    [Nonempty SeedS1] [Nonempty QRest] [Nonempty SeedS2] [Nonempty SeedR]
    [DecidableEq SrcX] [DecidableEq SrcY] [DecidableEq SeedS1] [DecidableEq QRest]
    [DecidableEq SeedS2] [DecidableEq SeedR] [DecidableEq Hist]
    (μX : FinDist SrcX) (μY : FinDist SrcY)
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (g : Fin t → SrcX → SrcX) (f : Fin t → SrcY → SrcY) (b₀ : Bool) (b : Fin t → Bool) (Done : Fin t → Bool)
    (T : SrcX × SrcY → Hist) (hT : IsRectMap T)
    (qBob : Hist → SrcY → SeedS1 × QRest)
    (qTampBob : Hist → SrcY → Fin t → SeedS1 × QRest)
    (qDone : Hist → Fin t → SeedS1 × QRest)
    (hDone_eq : ∀ p j, Done j = true → qTampBob (T p) p.2 j = qDone (T p) j)
    (H_max : ℕ) (hH : Fintype.card Hist ≤ H_max)
    (kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η : ℝ)
    (hkX : μX.HasMinEntropy kX) (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hδQ : 0 < δ_Q)
    (hεW1 : 0 ≤ εW1) (hεQ : 0 ≤ εQ) (hεW2 : 0 ≤ εW2) (hεY : 0 ≤ εY) (hη : 0 ≤ η)
    (hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtW1 : IsStrongSeededExt ExtW1 kX' εW1)
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hExtW2 : IsStrongSeededExt ExtW2 kX' εW2)
    (hExtY : IsStrongSeededExt ExtY kY' εY)
    (hQ : FinDist.tvd ((μX.prod μY).map (fun p => (T p, qBob (T p) p.2)))
            (((μX.prod μY).map T).prod FinDist.univUniform) ≤ η) :
    let S1 := Fintype.card SeedS1
    let Q := Fintype.card QRest
    let S2 := Fintype.card SeedS2
    let R := Fintype.card SeedR
    ∃ (Hist' : Type) (_ : Fintype Hist') (_ : DecidableEq Hist')
      (T' : SrcX × SrcY → Hist') (qBob' : Hist' → SrcY → SeedS1 × QRest)
      (qTampBob' : Hist' → SrcY → Fin t → SeedS1 × QRest)
      (qDone' : Hist' → Fin t → SeedS1 × QRest),
      IsRectMap T' ∧
      Fintype.card Hist' ≤ Fintype.card Hist * cglRoundHistFactor S1 Q S2 R t ∧
      (∀ p, qBob' (T' p) p.2 =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 b₀ (qBob (T p) p.2)) ∧
      (∀ p j, qTampBob' (T' p) p.2 j =
        cglFullStep2 ExtW1 ExtQ ExtW2 ExtY (g j p.1) (f j p.2) (b j) (qTampBob (T p) p.2 j)) ∧
      (∀ p j, (Done j || (b j != b₀)) = true → qTampBob' (T' p) p.2 j = qDone' (T' p) j) ∧
      FinDist.tvd ((μX.prod μY).map (fun p => (T' p, qBob' (T' p) p.2)))
        (((μX.prod μY).map T').prod FinDist.univUniform) ≤
        3 * η + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY := by
  cases b₀
  · simpa using cgl_fullRound_false_tvd μX μY ExtW1 ExtQ ExtW2 ExtY g f b Done T hT
      qBob qTampBob qDone hDone_eq H_max hH kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η
      hkX hkY hδT hδL hδQ hεW1 hεQ hεW2 hεY hη hdropX hdropY hdropQ hExtW1 hExtQ hExtW2 hExtY hQ
  · simpa using cgl_fullRound_true_tvd μX μY ExtW1 ExtQ ExtW2 ExtY g f b Done T hT
      qBob qTampBob qDone hDone_eq H_max hH kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY η
      hkX hkY hδT hδL hδQ hεW1 hεQ hεW2 hεY hη hdropX hdropY hdropQ hExtW1 hExtQ hExtW2 hExtY hQ

end Erdos78CZ16

end


end Mod_CGLCore

section Mod_CGLConcrete


open scoped BigOperators Classical
open Finset Filter ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT
open Erdos78CZ16 LeafA

namespace LeafDCGLConcrete

section ProbPrimitives

private lemma finDist_ext {α : Type*} [Fintype α] {μ ν : FinDist α} (h : μ.prob = ν.prob) : μ = ν := by
  cases μ; cases ν; congr

private lemma natOfBinField_binFieldOfNat_lt (k u : ℕ) (hu : u < 2 ^ bfWidth k) :
    natOfBinField k (binFieldOfNat k u) = u := by
  unfold natOfBinField binFieldOfNat
  simp only [Equiv.symm_apply_apply]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [natOfBits_testBit]
  by_cases hj : j < bfWidth k
  · rw [dif_pos hj]; cases u.testBit j <;> rfl
  · rw [dif_neg hj]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem tvd_alice_ext_strong_in_bob
    {α β Hist Seed Leak Out : Type*}
    [Fintype α] [Fintype β] [Fintype Hist] [Fintype Seed] [Fintype Leak] [Fintype Out]
    [Nonempty Seed] [Nonempty Out]
    [DecidableEq β] [DecidableEq Hist] [DecidableEq Seed] [DecidableEq Leak] [DecidableEq Out]
    (μX : FinDist α) (μY : FinDist β)
    (T : α × β → Hist) (hT : IsRectMap T)
    (sBob : Hist → β → Seed) (gAlice : Hist → α → Leak)
    (Ext : Seed → α → Out) :
    FinDist.tvd
      ((μX.prod μY).map (fun p => ((T p, p.2, gAlice (T p) p.1), Ext (sBob (T p) p.2) p.1)))
      (((μX.prod μY).map (fun p => (T p, p.2, gAlice (T p) p.1))).prod FinDist.univUniform) =
    FinDist.tvd
      ((μX.prod μY).map (fun p => (((T p, sBob (T p) p.2), gAlice (T p) p.1), Ext (sBob (T p) p.2) p.1)))
      (((μX.prod μY).map (fun p => ((T p, sBob (T p) p.2), gAlice (T p) p.1))).prod FinDist.univUniform) := by
  classical
  obtain ⟨A, B, hAB⟩ := hT
  let mA (τ : Hist) (s : Seed) (ℓ : Leak) (z : Out) : ℝ :=
    ∑ x : α, if A τ x ∧ gAlice τ x = ℓ ∧ Ext s x = z then μX.prob x else 0
  let mA_tot (τ : Hist) (ℓ : Leak) : ℝ :=
    ∑ x : α, if A τ x ∧ gAlice τ x = ℓ then μX.prob x else 0
  let diffA (τ : Hist) (s : Seed) : ℝ :=
    ∑ ℓ : Leak, ∑ z : Out, |mA τ s ℓ z - mA_tot τ ℓ * (1 / (Fintype.card Out : ℝ))|
  have hL_eval :
      FinDist.tvd
        ((μX.prod μY).map (fun p => ((T p, p.2, gAlice (T p) p.1), Ext (sBob (T p) p.2) p.1)))
        (((μX.prod μY).map (fun p => (T p, p.2, gAlice (T p) p.1))).prod FinDist.univUniform) =
      (1 / 2 : ℝ) * ∑ τ : Hist, ∑ y : β, (if B τ y then μY.prob y else 0) * diffA τ (sBob τ y) := by
    unfold FinDist.tvd
    congr 1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun τ _ => Finset.sum_congr rfl (fun y _ => ?_))
    dsimp only [diffA]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have h1 : ((μX.prod μY).map (fun p => ((T p, p.2, gAlice (T p) p.1), Ext (sBob (T p) p.2) p.1))).prob
        ((τ, y, ℓ), z) = (if B τ y then μY.prob y else 0) * mA τ (sBob τ y) ℓ z := by
      unfold FinDist.map FinDist.prod
      dsimp only [mA]
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_eq_single y]
      · by_cases hBy : B τ y
        · by_cases hAx : A τ x
          · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
            simp [hBy, hAx, hTxy, mul_comm]
          · have hTne : T (x, y) ≠ τ := fun h => hAx ((hAB x y τ).mp h).1
            simp [hBy, hAx, hTne]
        · have hTne : T (x, y) ≠ τ := fun h => hBy ((hAB x y τ).mp h).2
          simp [hBy, hTne]
      · intro y' _ hy'
        have hne : ((T (x, y'), y', gAlice (T (x, y')) x), Ext (sBob (T (x, y')) y') x) ≠ ((τ, y, ℓ), z) := by
          intro h; exact hy' (congrArg (fun u => u.1.2.1) h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ y) hm
    have h2 : (((μX.prod μY).map (fun p => (T p, p.2, gAlice (T p) p.1))).prod
        (FinDist.univUniform (α := Out))).prob ((τ, y, ℓ), z) =
        (if B τ y then μY.prob y else 0) * (mA_tot τ ℓ * (1 / (Fintype.card Out : ℝ))) := by
      unfold FinDist.prod FinDist.map FinDist.univUniform
      dsimp only [mA_tot]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hm_eq : (∑ x : α, ∑ y' : β, if (T (x, y'), y', gAlice (T (x, y')) x) = (τ, y, ℓ) then
          μX.prob x * μY.prob y' else 0) =
          (if B τ y then μY.prob y else 0) * ∑ x : α, if A τ x ∧ gAlice τ x = ℓ then μX.prob x else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single y]
        · by_cases hBy : B τ y
          · by_cases hAx : A τ x
            · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
              simp [hBy, hAx, hTxy, mul_comm]
            · have hTne : T (x, y) ≠ τ := fun h => hAx ((hAB x y τ).mp h).1
              simp [hBy, hAx, hTne]
          · have hTne : T (x, y) ≠ τ := fun h => hBy ((hAB x y τ).mp h).2
            simp [hBy, hTne]
        · intro y' _ hy'
          have hne : (T (x, y'), y', gAlice (T (x, y')) x) ≠ (τ, y, ℓ) := by
            intro h; exact hy' (congrArg (fun u => u.2.1) h)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ y) hm
      rw [hm_eq, mul_assoc]
    rw [h1, h2, ← mul_sub, abs_mul]
    have hnn : 0 ≤ (if B τ y then μY.prob y else 0) := by
      split_ifs
      · exact μY.nonneg y
      · exact le_rfl
    rw [abs_of_nonneg hnn]
  have hR_eval :
      FinDist.tvd
        ((μX.prod μY).map (fun p => (((T p, sBob (T p) p.2), gAlice (T p) p.1), Ext (sBob (T p) p.2) p.1)))
        (((μX.prod μY).map (fun p => ((T p, sBob (T p) p.2), gAlice (T p) p.1))).prod FinDist.univUniform) =
      (1 / 2 : ℝ) * ∑ τ : Hist, ∑ s : Seed,
        (∑ y : β, if B τ y ∧ sBob τ y = s then μY.prob y else 0) * diffA τ s := by
    unfold FinDist.tvd
    congr 1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun τ _ => Finset.sum_congr rfl (fun s _ => ?_))
    dsimp only [diffA]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have h1 : ((μX.prod μY).map (fun p => (((T p, sBob (T p) p.2), gAlice (T p) p.1), Ext (sBob (T p) p.2) p.1))).prob
        (((τ, s), ℓ), z) =
        (∑ y : β, if B τ y ∧ sBob τ y = s then μY.prob y else 0) * mA τ s ℓ z := by
      unfold FinDist.map FinDist.prod
      dsimp only [mA]
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hBy : B τ y
      · by_cases hAx : A τ x
        · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
          by_cases hs : sBob τ y = s
          · simp [hBy, hAx, hTxy, hs, mul_comm]
          · simp [hBy, hAx, hTxy, hs]
        · have hTne : T (x, y) ≠ τ := fun h => hAx ((hAB x y τ).mp h).1
          simp [hBy, hAx, hTne]
      · have hTne : T (x, y) ≠ τ := fun h => hBy ((hAB x y τ).mp h).2
        simp [hBy, hTne]
    have h2 : (((μX.prod μY).map (fun p => ((T p, sBob (T p) p.2), gAlice (T p) p.1))).prod
        (FinDist.univUniform (α := Out))).prob (((τ, s), ℓ), z) =
        (∑ y : β, if B τ y ∧ sBob τ y = s then μY.prob y else 0) * (mA_tot τ ℓ * (1 / (Fintype.card Out : ℝ))) := by
      unfold FinDist.prod FinDist.map FinDist.univUniform
      dsimp only [mA_tot]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hm_eq : (∑ x : α, ∑ y : β, if ((T (x, y), sBob (T (x, y)) y), gAlice (T (x, y)) x) = ((τ, s), ℓ) then
          μX.prob x * μY.prob y else 0) =
          (∑ y : β, if B τ y ∧ sBob τ y = s then μY.prob y else 0) *
          ∑ x : α, if A τ x ∧ gAlice τ x = ℓ then μX.prob x else 0 := by
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hBy : B τ y
        · by_cases hAx : A τ x
          · have hTxy : T (x, y) = τ := (hAB x y τ).mpr ⟨hAx, hBy⟩
            by_cases hs : sBob τ y = s
            · simp [hBy, hAx, hTxy, hs, mul_comm]
            · simp [hBy, hAx, hTxy, hs]
          · have hTne : T (x, y) ≠ τ := fun h => hAx ((hAB x y τ).mp h).1
            simp [hBy, hAx, hTne]
        · have hTne : T (x, y) ≠ τ := fun h => hBy ((hAB x y τ).mp h).2
          simp [hBy, hTne]
      rw [hm_eq, mul_assoc]
    rw [h1, h2, ← mul_sub, abs_mul]
    have hnn : 0 ≤ ∑ y : β, if B τ y ∧ sBob τ y = s then μY.prob y else 0 :=
      Finset.sum_nonneg (fun y _ => by split_ifs; exact μY.nonneg y; exact le_rfl)
    rw [abs_of_nonneg hnn]
  rw [hL_eval, hR_eval]
  congr 1
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  have hpart :
      (∑ s : Seed, (∑ y : β, if B τ y ∧ sBob τ y = s then μY.prob y else 0) * diffA τ s) =
      ∑ y : β, (if B τ y then μY.prob y else 0) * diffA τ (sBob τ y) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_eq_single (sBob τ y)]
    · by_cases hBy : B τ y <;> simp [hBy]
    · intro s _ hs; simp [Ne.symm hs]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hpart.symm

theorem cgl_iter_strong_tvd
    {SrcX SrcY SeedS1 QRest SeedS2 SeedR Out Hist₀ : Type} {t a : ℕ}
    [Fintype SrcX] [Fintype SrcY] [Fintype SeedS1] [Fintype QRest]
    [Fintype SeedS2] [Fintype SeedR] [Fintype Out] [Fintype Hist₀]
    [Nonempty SeedS1] [Nonempty QRest] [Nonempty SeedS2] [Nonempty SeedR] [Nonempty Out]
    [DecidableEq SrcX] [DecidableEq SrcY] [DecidableEq SeedS1] [DecidableEq QRest]
    [DecidableEq SeedS2] [DecidableEq SeedR] [DecidableEq Out] [DecidableEq Hist₀]
    (μX : FinDist SrcX) (μY : FinDist SrcY)
    (ExtW1 : SeedS1 → SrcX → SeedR)
    (ExtQ : SeedR → (SeedS1 × QRest) → SeedS2)
    (ExtW2 : SeedS2 → SrcX → SeedR)
    (ExtY : SeedR → SrcY → (SeedS1 × QRest))
    (ExtFinal : SeedS1 → SrcX → Out)
    (g : Fin t → SrcX → SrcX) (f : Fin t → SrcY → SrcY)
    (adv₀ : Fin a → Bool) (adv : Fin t → Fin a → Bool)
    (hadv : ∀ j : Fin t, adv j ≠ adv₀)
    (T₀ : SrcX × SrcY → Hist₀) (hT₀ : IsRectMap T₀)
    (q₀ : Hist₀ → SrcY → SeedS1 × QRest)
    (qTamp₀ : Hist₀ → SrcY → Fin t → SeedS1 × QRest)
    (kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY εF η₀ : ℝ)
    (hkX : μX.HasMinEntropy kX) (hkY : μY.HasMinEntropy kY)
    (hδT : 0 < δ_T) (hδL : 0 < δ_L) (hδQ : 0 < δ_Q)
    (hεW1 : 0 ≤ εW1) (hεQ : 0 ≤ εQ) (hεW2 : 0 ≤ εW2) (hεY : 0 ≤ εY) (hεF : 0 ≤ εF) (hη₀ : 0 ≤ η₀)
    (hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX'))
    (hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY'))
    (hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ'))
    (hExtW1 : IsStrongSeededExt ExtW1 kX' εW1)
    (hExtQ : IsStrongSeededExt ExtQ kQ' εQ)
    (hExtW2 : IsStrongSeededExt ExtW2 kX' εW2)
    (hExtY : IsStrongSeededExt ExtY kY' εY)
    (hExtF : IsStrongSeededExt ExtFinal kX' εF)
    (hQ₀ : FinDist.tvd ((μX.prod μY).map (fun p => (T₀ p, q₀ (T₀ p) p.2)))
             (((μX.prod μY).map T₀).prod FinDist.univUniform) ≤ η₀) :
    let S1 := Fintype.card SeedS1
    let Q := Fintype.card QRest
    let S2 := Fintype.card SeedS2
    let R := Fintype.card SeedR
    let H_max := Fintype.card Hist₀ * cglRoundHistFactor S1 Q S2 R t ^ a
    let Δ := cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY
    let zHon (p : SrcX × SrcY) : Out :=
      ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 adv₀ (q₀ (T₀ p) p.2)).1 p.1
    let zTamp (p : SrcX × SrcY) : Fin t → Out :=
      fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (g j p.1) (f j p.2) (adv j) (qTamp₀ (T₀ p) p.2 j)).1 (g j p.1)
    FinDist.tvd
      ((μX.prod μY).map (fun p => ((p.2, zTamp p), zHon p)))
      (((μX.prod μY).map (fun p => (p.2, zTamp p))).prod FinDist.univUniform) ≤
    (3 : ℝ) ^ a * (η₀ + Δ) + (H_max : ℝ) * δ_T + (Fintype.card Out : ℝ) ^ t * δ_L + εF := by
  classical
  intro S1 Q S2 R H_max Δ zHon zTamp
  have hM_pos : 1 ≤ cglRoundHistFactor S1 Q S2 R t := by
    unfold cglRoundHistFactor
    have h1 : 0 < S1 := Fintype.card_pos
    have h2 : 0 < Q := Fintype.card_pos
    have h3 : 0 < S2 := Fintype.card_pos
    have h4 : 0 < R := Fintype.card_pos
    exact Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4)
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ, cglRoundDelta]
    have h1 : 0 ≤ (H_max * cglRoundHistFactor S1 Q S2 R t : ℕ) := Nat.zero_le _
    positivity
  have hInd : ∀ (r : ℕ) (hr : r ≤ a),
      let adv₀r : Fin r → Bool := fun i => adv₀ ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
      let advr : Fin t → Fin r → Bool := fun j i => adv j ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
      let Done_r : Fin t → Bool := fun j => decide (∃ i : Fin r, advr j i ≠ adv₀r i)
      ∃ (Hist_r : Type) (_ : Fintype Hist_r) (_ : DecidableEq Hist_r)
        (T_r : SrcX × SrcY → Hist_r) (qBob_r : Hist_r → SrcY → SeedS1 × QRest)
        (qTampBob_r : Hist_r → SrcY → Fin t → SeedS1 × QRest)
        (qDone_r : Hist_r → Fin t → SeedS1 × QRest),
        IsRectMap T_r ∧
        Fintype.card Hist_r ≤ Fintype.card Hist₀ * cglRoundHistFactor S1 Q S2 R t ^ r ∧
        (∀ p, qBob_r (T_r p) p.2 =
          cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 adv₀r (q₀ (T₀ p) p.2)) ∧
        (∀ p j, qTampBob_r (T_r p) p.2 j =
          cglIter2 ExtW1 ExtQ ExtW2 ExtY (g j p.1) (f j p.2) (advr j) (qTamp₀ (T₀ p) p.2 j)) ∧
        (∀ p j, Done_r j = true → qTampBob_r (T_r p) p.2 j = qDone_r (T_r p) j) ∧
        FinDist.tvd ((μX.prod μY).map (fun p => (T_r p, qBob_r (T_r p) p.2)))
          (((μX.prod μY).map T_r).prod FinDist.univUniform) ≤
          (3 : ℝ) ^ r * η₀ + (((3 : ℝ) ^ r - 1) / 2) * Δ := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨Hist₀, inferInstance, inferInstance, T₀, q₀, qTamp₀,
        fun _ _ => (Classical.arbitrary SeedS1, Classical.arbitrary QRest),
        hT₀, by simp, fun _ => rfl, fun _ _ => rfl, ?_, by simpa using hQ₀⟩
      intro p j hj
      simp only [decide_eq_true_eq] at hj
      obtain ⟨i, _⟩ := hj
      exact Fin.elim0 i
    | succ r ih =>
      intro hr
      obtain ⟨Hist_r, _, _, T_r, qBob_r, qTampBob_r, qDone_r,
        hTr, hcard_r, hhon_r, htamp_r, hdone_r, htvd_r⟩ := ih (Nat.le_of_succ_le hr)
      have hH_le : Fintype.card Hist_r ≤ H_max :=
        hcard_r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM_pos (Nat.le_of_succ_le hr)))
      have hη_r_nn : 0 ≤ (3 : ℝ) ^ r * η₀ + (((3 : ℝ) ^ r - 1) / 2) * Δ := by
        have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        nlinarith
      obtain ⟨Hist', _, _, T', qBob', qTampBob', qDone',
        hT', hcard', hhon', htamp', hdone', htvd'⟩ :=
        cgl_fullRound_tvd μX μY ExtW1 ExtQ ExtW2 ExtY g f
          (adv₀ ⟨r, hr⟩) (fun j => adv j ⟨r, hr⟩)
          (fun j => decide (∃ i : Fin r, adv j ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hr)⟩ ≠
            adv₀ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hr)⟩))
          T_r hTr qBob_r qTampBob_r qDone_r hdone_r H_max hH_le
          kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY
          ((3 : ℝ) ^ r * η₀ + (((3 : ℝ) ^ r - 1) / 2) * Δ)
          hkX hkY hδT hδL hδQ hεW1 hεQ hεW2 hεY hη_r_nn
          hdropX hdropY hdropQ hExtW1 hExtQ hExtW2 hExtY htvd_r
      refine ⟨Hist', inferInstance, inferInstance, T', qBob', qTampBob', qDone',
        hT', ?_, ?_, ?_, ?_, ?_⟩
      · calc Fintype.card Hist' ≤ Fintype.card Hist_r * cglRoundHistFactor S1 Q S2 R t := hcard'
          _ ≤ (Fintype.card Hist₀ * cglRoundHistFactor S1 Q S2 R t ^ r) * cglRoundHistFactor S1 Q S2 R t :=
              Nat.mul_le_mul_right _ hcard_r
          _ = Fintype.card Hist₀ * cglRoundHistFactor S1 Q S2 R t ^ (r + 1) := by
              rw [pow_succ, mul_assoc]
      · intro p; rw [hhon' p, hhon_r p]; rfl
      · intro p j; rw [htamp' p j, htamp_r p j]; rfl
      · intro p j hj
        apply hdone' p j
        simp only [decide_eq_true_eq] at hj
        obtain ⟨i, hi⟩ := hj
        by_cases hilt : i.val < r
        · have h1 : decide (∃ i' : Fin r, adv j ⟨i'.val, lt_of_lt_of_le i'.isLt (Nat.le_of_succ_le hr)⟩ ≠
              adv₀ ⟨i'.val, lt_of_lt_of_le i'.isLt (Nat.le_of_succ_le hr)⟩) = true :=
            decide_eq_true ⟨⟨i.val, hilt⟩, hi⟩
          simp [h1]
        · have hieq : i.val = r := by omega
          have hfin : (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin a) = ⟨r, hr⟩ := Fin.ext hieq
          rw [hfin] at hi
          have hne : (adv j ⟨r, hr⟩ != adv₀ ⟨r, hr⟩) = true := bne_iff_ne.mpr hi
          simp [hne]
      · calc FinDist.tvd ((μX.prod μY).map (fun p => (T' p, qBob' (T' p) p.2)))
              (((μX.prod μY).map T').prod FinDist.univUniform)
            ≤ 3 * ((3 : ℝ) ^ r * η₀ + (((3 : ℝ) ^ r - 1) / 2) * Δ) + Δ := htvd'
          _ = (3 : ℝ) ^ (r + 1) * η₀ + (((3 : ℝ) ^ (r + 1) - 1) / 2) * Δ := by
              rw [pow_succ]; ring
  obtain ⟨Hist_a, _, _, T_a, qBob_a, qTampBob_a, qDone_a,
    hT_a, hcard_a, hhon_a, htamp_a, hdone_a, htvd_a⟩ := hInd a le_rfl
  have hall_done : ∀ p j,
      cglIter2 ExtW1 ExtQ ExtW2 ExtY (g j p.1) (f j p.2) (adv j) (qTamp₀ (T₀ p) p.2 j) =
      qDone_a (T_a p) j := by
    intro p j
    have hex : ∃ i : Fin a, adv j i ≠ adv₀ i := by
      by_contra hall; push_neg at hall; exact hadv j (funext hall)
    have h1 := hdone_a p j (decide_eq_true hex)
    have h2 := htamp_a p j
    exact h2.symm.trans h1
  have hη_bound : (3 : ℝ) ^ a * η₀ + (((3 : ℝ) ^ a - 1) / 2) * Δ ≤ (3 : ℝ) ^ a * (η₀ + Δ) := by
    have h1 : (((3 : ℝ) ^ a - 1) / 2) ≤ (3 : ℝ) ^ a := by
      have : (0 : ℝ) ≤ (3 : ℝ) ^ a := by positivity
      linarith
    nlinarith
  have hS1_a : FinDist.tvd ((μX.prod μY).map (fun p => (T_a p, (qBob_a (T_a p) p.2).1)))
      (((μX.prod μY).map T_a).prod FinDist.univUniform) ≤ (3 : ℝ) ^ a * (η₀ + Δ) :=
    (tvd_proj_fst_uniform μX μY T_a qBob_a _ htvd_a).trans hη_bound
  let gA_final : Hist_a → SrcX → (Fin t → Out) :=
    fun τ x j => ExtFinal (qDone_a τ j).1 (g j x)
  have hStepF := interactive_alice_ext_step μX μY T_a hT_a
    (fun τ y => (qBob_a τ y).1) gA_final ExtFinal
    kX kX' δ_T δ_L εF ((3 : ℝ) ^ a * (η₀ + Δ))
    hkX hδT hδL hεF hdropX hExtF hS1_a
  have hStrongEq := tvd_alice_ext_strong_in_bob μX μY T_a hT_a
    (fun τ y => (qBob_a τ y).1) gA_final ExtFinal
  have hStrong :
      FinDist.tvd
        ((μX.prod μY).map (fun p => ((T_a p, p.2, gA_final (T_a p) p.1), ExtFinal (qBob_a (T_a p) p.2).1 p.1)))
        (((μX.prod μY).map (fun p => (T_a p, p.2, gA_final (T_a p) p.1))).prod FinDist.univUniform) ≤
      (3 : ℝ) ^ a * (η₀ + Δ) + (H_max : ℝ) * δ_T + (Fintype.card Out : ℝ) ^ t * δ_L + εF := by
    rw [hStrongEq]
    refine hStepF.trans ?_
    have hc1 : (Fintype.card Hist_a : ℝ) ≤ (H_max : ℝ) := by exact_mod_cast hcard_a
    have hc2 : (Fintype.card (Fin t → Out) : ℝ) = (Fintype.card Out : ℝ) ^ t := by
      simp [Fintype.card_fun]
    rw [hc2]
    nlinarith
  let proj : (Hist_a × SrcY × (Fin t → Out)) × Out → (SrcY × (Fin t → Out)) × Out :=
    fun u => ((u.1.2.1, u.1.2.2), u.2)
  have hL :
      ((μX.prod μY).map (fun p => ((T_a p, p.2, gA_final (T_a p) p.1), ExtFinal (qBob_a (T_a p) p.2).1 p.1))).map proj =
      (μX.prod μY).map (fun p => ((p.2, zTamp p), zHon p)) := by
    rw [finDist_map_comp]
    congr 1; funext p
    dsimp only [Function.comp, proj, zTamp, zHon, gA_final]
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext j; dsimp only; rw [hall_done p j]
    · dsimp only; rw [hhon_a p]
  have hR :
      (((μX.prod μY).map (fun p => (T_a p, p.2, gA_final (T_a p) p.1))).prod
        (FinDist.univUniform (α := Out))).map proj =
      ((μX.prod μY).map (fun p => (p.2, zTamp p))).prod (FinDist.univUniform (α := Out)) := by
    rw [map_prod_fst _ _ (fun u : Hist_a × SrcY × (Fin t → Out) => (u.2.1, u.2.2))]
    congr 1
    rw [finDist_map_comp]
    congr 1; funext p
    dsimp only [Function.comp, zTamp, gA_final]
    refine Prod.ext rfl ?_
    funext j; dsimp only; rw [hall_done p j]
  rw [← hL, ← hR]
  exact (FinDist.tvd_map_le _ _ proj).trans hStrong

theorem multiBlockExt_hasMinEntropy_strongExt
    {S B Z : Type*}
    [Fintype S] [Fintype B] [Fintype Z] [Nonempty S] [Nonempty B] [Nonempty Z]
    [DecidableEq S] [DecidableEq B] [DecidableEq Z]
    (Ext : S → B → Z) (L : ℕ) (k k_blk δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hdrop : (2 : ℝ) ^ (-k) * ((Fintype.card B : ℝ) ^ (L - 1)) / δ ≤ (2 : ℝ) ^ (-k_blk))
    (hExt : IsStrongSeededExt Ext k_blk ε) :
    IsStrongSeededExt (multiBlockExt Ext L) k ((L : ℝ) * (δ + ε)) := by
  classical
  intro μ hμ
  refine multiBlockExt_tvd Ext δ ε hε L μ ?_
  intro i hi
  let proj : (Fin L → B) → (Fin i → B) × B :=
    fun w => (fun j => w ⟨j.val, lt_trans j.isLt hi⟩, w ⟨i, hi⟩)
  let Good : (Fin i → B) → Prop :=
    fun a => δ / (Fintype.card (Fin i → B) : ℝ) ≤ marginalProb (μ.map proj) Prod.fst a
  refine ⟨Good, inferInstance, ?_, ?_⟩
  ·
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin i → B) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Fin i → B))
    have hev : (μ.map proj).event (fun p => ¬ Good p.1) =
        ∑ a ∈ Finset.univ.filter (fun a => ¬ Good a), marginalProb (μ.map proj) Prod.fst a := by
      unfold FinDist.event marginalProb FinDist.map
      rw [Finset.sum_filter, Finset.sum_filter]
      simp_rw [Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hg : Good a
      · simp [hg]
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl (fun b _ => by simp)
        · intro a' _ ha'; refine Finset.sum_eq_zero (fun b _ => by simp [ha'])
        · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [hev]
    calc ∑ a ∈ Finset.univ.filter (fun a => ¬ Good a), marginalProb (μ.map proj) Prod.fst a
        ≤ ∑ _a ∈ Finset.univ.filter (fun a => ¬ Good a), (δ / (Fintype.card (Fin i → B) : ℝ)) := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          have hng : ¬ Good a := (Finset.mem_filter.mp ha).2
          dsimp only [Good] at hng
          exact le_of_not_ge hng
      _ = ((Finset.univ.filter (fun a => ¬ Good a)).card : ℝ) * (δ / (Fintype.card (Fin i → B) : ℝ)) := by
          simp [Finset.sum_const]
      _ ≤ (Fintype.card (Fin i → B) : ℝ) * (δ / (Fintype.card (Fin i → B) : ℝ)) := by
          gcongr
          exact_mod_cast (Finset.card_le_univ _)
      _ = δ := mul_div_cancel₀ δ hcard_pos.ne'
  ·
    intro a hga ha
    apply hExt
    intro b
    have hfiber_card :
        (Finset.univ.filter (fun w : Fin L → B => proj w = (a, b))).card ≤
        (Fintype.card B) ^ (L - 1 - i) := by
      let rest : (Fin L → B) → (Fin (L - 1 - i) → B) :=
        fun w r => w ⟨i + 1 + r.val, by have := r.isLt; omega⟩
      have hinj : Set.InjOn rest (Finset.univ.filter (fun w : Fin L → B => proj w = (a, b)) : Set (Fin L → B)) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have h1 : proj w₁ = (a, b) := (Finset.mem_filter.mp hw₁).2
        have h2 : proj w₂ = (a, b) := (Finset.mem_filter.mp hw₂).2
        funext idx
        by_cases hlt : idx.val < i
        · have hpre := congrFun (congrArg Prod.fst (h1.trans h2.symm)) ⟨idx.val, hlt⟩
          exact hpre
        · by_cases heqi : idx.val = i
          · have hbi := congrArg Prod.snd (h1.trans h2.symm)
            have hidx : idx = ⟨i, hi⟩ := Fin.ext heqi
            rw [hidx]; exact hbi
          · have hgt : idx.val - (i + 1) < L - 1 - i := by omega
            have hri := congrFun heq ⟨idx.val - (i + 1), hgt⟩
            dsimp only [rest] at hri
            have hidx : (⟨i + 1 + (idx.val - (i + 1)), by omega⟩ : Fin L) = idx := Fin.ext (by dsimp only; omega)
            rwa [hidx] at hri
      calc (Finset.univ.filter (fun w : Fin L → B => proj w = (a, b))).card
          = ((Finset.univ.filter (fun w : Fin L → B => proj w = (a, b))).image rest).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin (L - 1 - i) → B) := Finset.card_le_univ _
        _ = (Fintype.card B) ^ (L - 1 - i) := by simp [Fintype.card_fun]
    have hjoint_le : (μ.map proj).prob (a, b) ≤ ((Fintype.card B : ℝ) ^ (L - 1 - i)) * (2 : ℝ) ^ (-k) := by
      unfold FinDist.map; dsimp only
      calc ∑ w ∈ Finset.univ.filter (fun w => proj w = (a, b)), μ.prob w
          ≤ ∑ _w ∈ Finset.univ.filter (fun w => proj w = (a, b)), (2 : ℝ) ^ (-k) :=
            Finset.sum_le_sum (fun w _ => hμ w)
        _ = ((Finset.univ.filter (fun w => proj w = (a, b))).card : ℝ) * (2 : ℝ) ^ (-k) := by
            simp [Finset.sum_const]
        _ ≤ ((Fintype.card B : ℝ) ^ (L - 1 - i)) * (2 : ℝ) ^ (-k) := by
            gcongr
            exact_mod_cast hfiber_card
    have hcond_eq : ((condDist (μ.map proj) Prod.fst a ha).map Prod.snd).prob b =
        (μ.map proj).prob (a, b) / marginalProb (μ.map proj) Prod.fst a := by
      change (∑ p ∈ Finset.univ.filter (fun p : (Fin i → B) × B => p.2 = b),
        if p.1 = a then (μ.map proj).prob p / marginalProb (μ.map proj) Prod.fst a else 0) = _
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro hm; exact absurd (Finset.mem_univ b) hm
      · intro a' _ ha'; refine Finset.sum_eq_zero (fun b' _ => by simp [ha'])
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [hcond_eq]
    have hcard_i : (Fintype.card (Fin i → B) : ℝ) = (Fintype.card B : ℝ) ^ i := by
      simp [Fintype.card_fun]
    have hga' : δ / (Fintype.card B : ℝ) ^ i ≤ marginalProb (μ.map proj) Prod.fst a := by
      dsimp only [Good] at hga
      rwa [hcard_i] at hga
    have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast (Fintype.card_pos (α := B))
    have hpow_pos : (0 : ℝ) < (Fintype.card B : ℝ) ^ i := pow_pos hB_pos i
    have hdiv_pos : (0 : ℝ) < δ / (Fintype.card B : ℝ) ^ i := div_pos hδ hpow_pos
    calc (μ.map proj).prob (a, b) / marginalProb (μ.map proj) Prod.fst a
        ≤ (((Fintype.card B : ℝ) ^ (L - 1 - i)) * (2 : ℝ) ^ (-k)) / (δ / (Fintype.card B : ℝ) ^ i) := by
          exact div_le_div₀ (by positivity) hjoint_le hdiv_pos hga'
      _ = (2 : ℝ) ^ (-k) * ((Fintype.card B : ℝ) ^ (L - 1 - i) * (Fintype.card B : ℝ) ^ i) / δ := by
          field_simp [hδ.ne', hpow_pos.ne']
      _ = (2 : ℝ) ^ (-k) * ((Fintype.card B : ℝ) ^ (L - 1)) / δ := by
          rw [← pow_add, show L - 1 - i + i = L - 1 by omega]
      _ ≤ (2 : ℝ) ^ (-k_blk) := hdrop

lemma isStrongSeededExt_proj_seed
    {S S' X Z : Type*}
    [Fintype S] [Fintype S'] [Fintype X] [Fintype Z]
    [Nonempty S] [Nonempty S'] [Nonempty Z]
    [DecidableEq S] [DecidableEq S'] [DecidableEq Z]
    (proj : S' → S) (Ext : S → X → Z) (k ε : ℝ)
    (hfib : ∀ s : S, (Finset.univ.filter (fun s' : S' => proj s' = s)).card * Fintype.card S = Fintype.card S')
    (hExt : IsStrongSeededExt Ext k ε) :
    IsStrongSeededExt (fun s' x => Ext (proj s') x) k ε := by
  classical
  intro μ hμ
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast (Fintype.card_pos (α := S))
  have hS'_pos : (0 : ℝ) < (Fintype.card S' : ℝ) := by exact_mod_cast (Fintype.card_pos (α := S'))
  have htvd_eq :
      FinDist.tvd (strongExtDist μ (fun s' x => Ext (proj s') x)) FinDist.univUniform =
      FinDist.tvd (strongExtDist μ Ext) FinDist.univUniform := by
    unfold FinDist.tvd
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hterm : ∀ (s' : S') (z : Z),
        |(strongExtDist μ (fun s' x => Ext (proj s') x)).prob (s', z) -
          (FinDist.univUniform (α := S' × Z)).prob (s', z)| =
        ((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) *
        |(strongExtDist μ Ext).prob (proj s', z) -
          (FinDist.univUniform (α := S × Z)).prob (proj s', z)| := by
      intro s' z
      have h1 : (strongExtDist μ (fun s' x => Ext (proj s') x)).prob (s', z) =
          ((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) * (strongExtDist μ Ext).prob (proj s', z) := by
        unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
        dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single s', Finset.sum_eq_single (proj s')]
        · simp only [true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hz : Ext (proj s') x = z
          · simp only [hz, ↓reduceIte]; field_simp [hS_pos.ne', hS'_pos.ne']
          · simp [hz]
        · intro s₁ _ hs₁; refine Finset.sum_eq_zero (fun x _ => by simp [hs₁])
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro s₁' _ hs₁'; refine Finset.sum_eq_zero (fun x _ => by simp [hs₁'])
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2 : (FinDist.univUniform (α := S' × Z)).prob (s', z) =
          ((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) * (FinDist.univUniform (α := S × Z)).prob (proj s', z) := by
        unfold FinDist.univUniform
        simp only [Fintype.card_prod, Nat.cast_mul]
        field_simp [hS_pos.ne', hS'_pos.ne']
      rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos (div_pos hS_pos hS'_pos)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum :
        (∑ s' : S', ((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) *
          ∑ z : Z, |(strongExtDist μ Ext).prob (proj s', z) - (FinDist.univUniform (α := S × Z)).prob (proj s', z)|) =
        ∑ s : S, ∑ z : Z, |(strongExtDist μ Ext).prob (s, z) - (FinDist.univUniform (α := S × Z)).prob (s, z)| := by
      have hsplit := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := proj) (fun _ _ => Finset.mem_univ _)
        (f := fun s' : S' => ((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) *
          ∑ z : Z, |(strongExtDist μ Ext).prob (proj s', z) - (FinDist.univUniform (α := S × Z)).prob (proj s', z)|)
      rw [← hsplit]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have hconst :
          (∑ s' ∈ Finset.univ.filter (fun s' => proj s' = s),
            ((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) *
              ∑ z : Z, |(strongExtDist μ Ext).prob (proj s', z) - (FinDist.univUniform (α := S × Z)).prob (proj s', z)|) =
          ((Finset.univ.filter (fun s' => proj s' = s)).card : ℝ) *
            (((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) *
              ∑ z : Z, |(strongExtDist μ Ext).prob (s, z) - (FinDist.univUniform (α := S × Z)).prob (s, z)|) := by
        have hstep :
            (∑ s' ∈ Finset.univ.filter (fun s' => proj s' = s),
              ((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) *
                ∑ z : Z, |(strongExtDist μ Ext).prob (proj s', z) - (FinDist.univUniform (α := S × Z)).prob (proj s', z)|) =
            ∑ _s' ∈ Finset.univ.filter (fun s' => proj s' = s),
              (((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) *
                ∑ z : Z, |(strongExtDist μ Ext).prob (s, z) - (FinDist.univUniform (α := S × Z)).prob (s, z)|) :=
          Finset.sum_congr rfl (fun s' hs' => by rw [(Finset.mem_filter.mp hs').2])
        rw [hstep, Finset.sum_const, nsmul_eq_mul]
      rw [hconst, ← mul_assoc]
      have hrat : ((Finset.univ.filter (fun s' => proj s' = s)).card : ℝ) *
          ((Fintype.card S : ℝ) / (Fintype.card S' : ℝ)) = 1 := by
        have hf : ((Finset.univ.filter (fun s' => proj s' = s)).card : ℝ) * (Fintype.card S : ℝ) =
            (Fintype.card S' : ℝ) := by exact_mod_cast hfib s
        rw [mul_div_assoc', hf, div_self hS'_pos.ne']
      rw [hrat, one_mul]
    rw [Finset.mul_sum]
    exact hsum
  rw [htvd_eq]
  exact hExt μ hμ

lemma isStrongSeededExt_embed_src
    {S X X' Z : Type*}
    [Fintype S] [Fintype X] [Fintype X'] [Fintype Z]
    [Nonempty S] [Nonempty Z]
    [DecidableEq S] [DecidableEq X'] [DecidableEq Z]
    (emb : X → X') (hemb : Function.Injective emb)
    (Ext : S → X' → Z) (k ε : ℝ)
    (hExt : IsStrongSeededExt Ext k ε) :
    IsStrongSeededExt (fun s x => Ext s (emb x)) k ε := by
  classical
  intro μ hμ
  have hμ' : (μ.map emb).HasMinEntropy k := by
    intro x'
    unfold FinDist.map; dsimp only
    by_cases hex : ∃ x : X, emb x = x'
    · obtain ⟨x, rfl⟩ := hex
      rw [Finset.sum_filter, Finset.sum_eq_single x]
      · simp only [↓reduceIte]; exact hμ x
      · intro x₁ _ hx₁; simp [hemb.ne hx₁]
      · intro hm; exact absurd (Finset.mem_univ x) hm
    · push_neg at hex
      rw [Finset.sum_filter]
      have hz : (∑ x : X, if emb x = x' then μ.prob x else 0) = 0 :=
        Finset.sum_eq_zero (fun x _ => by simp [hex x])
      rw [hz]; positivity
  have heq : strongExtDist μ (fun s x => Ext s (emb x)) = strongExtDist (μ.map emb) Ext := by
    unfold strongExtDist
    have h1 : (FinDist.univUniform (α := S)).prod (μ.map emb) =
        ((FinDist.univUniform (α := S)).prod μ).map (fun p => (p.1, emb p.2)) := by
      apply finDist_ext
      funext ⟨s, x'⟩
      unfold FinDist.map FinDist.prod
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl (fun x _ => by by_cases hx : emb x = x' <;> simp [hx])
      · intro s₁ _ hs₁; refine Finset.sum_eq_zero (fun x _ => by simp [hs₁])
      · intro hm; exact absurd (Finset.mem_univ s) hm
    rw [h1, finDist_map_comp]
    rfl
  rw [heq]
  exact hExt (μ.map emb) hμ'

lemma isStrongSeededExt_equiv_out
    {S X Z Z' : Type*}
    [Fintype S] [Fintype X] [Fintype Z] [Fintype Z']
    [Nonempty S] [Nonempty Z] [Nonempty Z']
    [DecidableEq S] [DecidableEq Z] [DecidableEq Z']
    (e : Z ≃ Z') (Ext : S → X → Z) (k ε : ℝ)
    (hExt : IsStrongSeededExt Ext k ε) :
    IsStrongSeededExt (fun s x => e (Ext s x)) k ε := by
  classical
  intro μ hμ
  let eSZ : S × Z ≃ S × Z' := Equiv.prodCongr (Equiv.refl S) e
  have h1 : strongExtDist μ (fun s x => e (Ext s x)) = (strongExtDist μ Ext).map eSZ := by
    unfold strongExtDist
    rw [finDist_map_comp]
    rfl
  have h2 : (FinDist.univUniform (α := S × Z')) = (FinDist.univUniform (α := S × Z)).map eSZ :=
    (map_univUniform_equiv eSZ).symm
  rw [h1, h2, tvd_map_equiv]
  exact hExt μ hμ

end ProbPrimitives

section MultiBlockConcrete

def gf2MultiBlockExt (k d_poly b_out blkBits numBlocks seed src : ℕ) : ℕ :=
  let L := bfWidth k
  let r := seed % 2 ^ L
  let a := (seed / 2 ^ L) % 2 ^ L
  let b := (seed / 2 ^ (2 * L)) % 2 ^ L
  ∑ i ∈ range numBlocks,
    gf2TruncExt k d_poly b_out r a b ((src / 2 ^ (i * blkBits)) % 2 ^ blkBits) * 2 ^ (i * b_out)

lemma sum_base_pow_lt {b_out : ℕ} {f : ℕ → ℕ} : ∀ n : ℕ,
    (∀ i < n, f i < 2 ^ b_out) →
    ∑ i ∈ range n, f i * 2 ^ (i * b_out) < 2 ^ (n * b_out)
  | 0, _ => by simp
  | n + 1, hf => by
    rw [Finset.sum_range_succ]
    have ih := sum_base_pow_lt n (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hlast := hf n (Nat.lt_succ_self n)
    have hmul : (n + 1) * b_out = n * b_out + b_out := by ring
    rw [hmul, pow_add]
    have h1 : f n + 1 ≤ 2 ^ b_out := hlast
    have h2 : (f n + 1) * 2 ^ (n * b_out) ≤ 2 ^ b_out * 2 ^ (n * b_out) :=
      Nat.mul_le_mul_right _ h1
    nlinarith

lemma gf2MultiBlockExt_lt (k d_poly b_out blkBits numBlocks seed src : ℕ) :
    gf2MultiBlockExt k d_poly b_out blkBits numBlocks seed src < 2 ^ (numBlocks * b_out) :=
  sum_base_pow_lt numBlocks (fun _ _ => gf2TruncExt_lt _ _ _ _ _ _ _)

def bitsEquivFin (m : ℕ) : (Fin m → ZMod 2) ≃ Fin (2 ^ m) where
  toFun v := ⟨natOfBits v, natOfBits_lt v⟩
  invFun u := fun i => if u.val.testBit i.val then 1 else 0
  left_inv v := by
    funext i
    dsimp only
    rw [natOfBits_testBit, dif_pos i.isLt]
    have h01 : v i = 0 ∨ v i = 1 := by
      match h : (v i).val with
      | 0 => left; exact (ZMod.val_eq_zero (v i)).mp h
      | 1 => right; rw [← ZMod.natCast_zmod_val (v i), h]; rfl
      | n + 2 => exfalso; have := ZMod.val_lt (v i); omega
    rcases h01 with h0 | h1
    · simp [h0]
    · rw [h1]; decide
  right_inv u := by
    apply Fin.ext
    dsimp only
    apply Nat.eq_of_testBit_eq
    intro j
    rw [natOfBits_testBit]
    by_cases hj : j < m
    · rw [dif_pos hj]
      cases u.val.testBit j <;> rfl
    · rw [dif_neg hj]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private lemma sum_base_pow_testBit {b : ℕ} : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ i < m, f i < 2 ^ b) →
    ∀ (q r : ℕ), r < b →
    (∑ i ∈ range m, f i * 2 ^ (i * b)).testBit (q * b + r) =
      if q < m then (f q).testBit r else false
  | 0, _, _, _, _, _ => by simp
  | m + 1, f, hf, q, r, hr => by
    rw [Finset.sum_range_succ]
    set lo := ∑ i ∈ range m, f i * 2 ^ (i * b)
    have hlo_lt : lo < 2 ^ (m * b) := sum_base_pow_lt m (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hbit_add : ∀ k : ℕ, (lo + f m * 2 ^ (m * b)).testBit k =
        if k < m * b then lo.testBit k else (f m).testBit (k - m * b) := by
      intro k
      by_cases hk : k < m * b
      · rw [if_pos hk]
        have hmod : (lo + f m * 2 ^ (m * b)) % 2 ^ (m * b) = lo := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
        have h1 := Nat.testBit_mod_two_pow (lo + f m * 2 ^ (m * b)) (m * b) k
        rw [hmod, decide_eq_true hk, Bool.true_and] at h1
        exact h1.symm
      · rw [if_neg hk]
        have hdiv : (lo + f m * 2 ^ (m * b)) / 2 ^ (m * b) = f m := by
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
        have htb : ((lo + f m * 2 ^ (m * b)) / 2 ^ (m * b)).testBit (k - m * b) =
            (lo + f m * 2 ^ (m * b)).testBit (k - m * b + m * b) :=
          Nat.testBit_div_two_pow (lo + f m * 2 ^ (m * b)) (k - m * b)
        rw [hdiv, show k - m * b + m * b = k by omega] at htb
        exact htb.symm
    rw [hbit_add (q * b + r)]
    by_cases hqm : q < m
    · have hlt : q * b + r < m * b := by
        have h1 : (q + 1) * b ≤ m * b := Nat.mul_le_mul_right b hqm
        rw [add_mul, one_mul] at h1; omega
      rw [if_pos hlt, sum_base_pow_testBit m f (fun i hi => hf i (Nat.lt_succ_of_lt hi)) q r hr,
          if_pos hqm, if_pos (Nat.lt_succ_of_lt hqm)]
    · by_cases hqeq : q = m
      · subst hqeq
        rw [if_neg (by omega : ¬ (q * b + r < q * b)), Nat.add_sub_cancel_left,
            if_pos (Nat.lt_succ_self q)]
      · have hge : ¬ (q * b + r < m * b) := by
          have h1 : (m + 1) * b ≤ q * b := Nat.mul_le_mul_right b (by omega)
          rw [add_mul, one_mul] at h1; omega
        have hbig : b ≤ q * b + r - m * b := by
          have h1 : (m + 1) * b ≤ q * b := Nat.mul_le_mul_right b (by omega)
          rw [add_mul, one_mul] at h1; omega
        rw [if_neg hge, if_neg (by omega : ¬ q < m + 1)]
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hf m (Nat.lt_succ_self m))
          (Nat.pow_le_pow_right (by decide) hbig))

def blocksEquivFin (n b : ℕ) : (Fin n → Fin (2 ^ b)) ≃ Fin (2 ^ (n * b)) where
  toFun v := ⟨∑ i ∈ range n, (if h : i < n then (v ⟨i, h⟩).val else 0) * 2 ^ (i * b),
    sum_base_pow_lt n (fun i hi => by simp only [dif_pos hi]; exact (v ⟨i, hi⟩).isLt)⟩
  invFun u := fun i => ⟨(u.val / 2 ^ (i.val * b)) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
  left_inv v := by
    funext j
    apply Fin.ext
    dsimp only
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hr : r < b
    · rw [decide_eq_true hr, Bool.true_and, add_comm]
      have hres := sum_base_pow_testBit n (fun i => if h : i < n then (v ⟨i, h⟩).val else 0)
        (fun i hi => by simp only [dif_pos hi]; exact (v ⟨i, hi⟩).isLt) j.val r hr
      rw [hres, if_pos j.isLt, dif_pos j.isLt]
    · rw [decide_eq_false hr, Bool.false_and]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (v j).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  right_inv u := by
    apply Fin.ext
    dsimp only
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n * b
    · have hb_pos : 0 < b := by
        by_contra h0; push_neg at h0; rw [Nat.le_zero.mp h0, mul_zero] at hk; omega
      have hq_lt : k / b < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr_lt : k % b < b := Nat.mod_lt k hb_pos
      have hk_eq : k = (k / b) * b + (k % b) := by
        have := Nat.div_add_mod k b; linarith [mul_comm b (k / b)]
      conv_lhs => rw [hk_eq]
      have hres := sum_base_pow_testBit n (fun i => if h : i < n then (u.val / 2 ^ (i * b)) % 2 ^ b else 0)
        (fun i hi => by simp only [dif_pos hi]; exact Nat.mod_lt _ (by positivity))
        (k / b) (k % b) hr_lt
      rw [hres, if_pos hq_lt, dif_pos hq_lt, Nat.testBit_mod_two_pow,
          decide_eq_true hr_lt, Bool.true_and, Nat.testBit_div_two_pow, add_comm, ← hk_eq]
    · have hsum_lt : (∑ i ∈ range n, (if h : i < n then (u.val / 2 ^ (i * b)) % 2 ^ b else 0) * 2 ^ (i * b)) < 2 ^ (n * b) :=
        sum_base_pow_lt n (fun i hi => by simp only [dif_pos hi]; exact Nat.mod_lt _ (by positivity))
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hsum_lt (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]

noncomputable def seedProj (k seedBits : ℕ) (s : Fin (2 ^ seedBits)) :
    BinField k × (BinField k × BinField k) :=
  let L := bfWidth k
  (binFieldOfNat k (s.val % 2 ^ L),
   (binFieldOfNat k ((s.val / 2 ^ L) % 2 ^ L),
    binFieldOfNat k ((s.val / 2 ^ (2 * L)) % 2 ^ L)))

lemma seedProj_fiber_card (k seedBits : ℕ) (hs : 3 * bfWidth k ≤ seedBits)
    (t : BinField k × (BinField k × BinField k)) :
    (Finset.univ.filter (fun s : Fin (2 ^ seedBits) => seedProj k seedBits s = t)).card *
      Fintype.card (BinField k × (BinField k × BinField k)) =
    Fintype.card (Fin (2 ^ seedBits)) := by
  classical
  set L := bfWidth k
  have hcard_t : Fintype.card (BinField k × (BinField k × BinField k)) = 2 ^ (3 * L) := by
    simp only [Fintype.card_prod, binField_card k, L, bfWidth]
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [hcard_t, Fintype.card_fin]
  let r0 := natOfBinField k t.1
  let a0 := natOfBinField k t.2.1
  let b0 := natOfBinField k t.2.2
  have hr0 : r0 < 2 ^ L := natOfBits_lt _
  have ha0 : a0 < 2 ^ L := natOfBits_lt _
  have hb0 : b0 < 2 ^ L := natOfBits_lt _
  let base := r0 + a0 * 2 ^ L + b0 * 2 ^ (2 * L)
  have hbase_lt : base < 2 ^ (3 * L) := by
    have h1 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← pow_add, two_mul]
    have h2 : 2 ^ (3 * L) = 2 ^ L * 2 ^ (2 * L) := by rw [← pow_add]; congr 1; ring
    have h3 : (b0 + 1) * 2 ^ (2 * L) ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ hb0
    have h4 : (a0 + 1) * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ ha0
    dsimp only [base]; nlinarith
  have hfib_eq : (Finset.univ.filter (fun s : Fin (2 ^ seedBits) => seedProj k seedBits s = t)).card =
      2 ^ (seedBits - 3 * L) := by
    symm
    rw [← Fintype.card_fin (2 ^ (seedBits - 3 * L)), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (hi : Fin (2 ^ (seedBits - 3 * L))) _ =>
        (⟨base + hi.val * 2 ^ (3 * L), by
          have hpow : 2 ^ seedBits = 2 ^ (seedBits - 3 * L) * 2 ^ (3 * L) := by
            rw [← pow_add, Nat.sub_add_cancel hs]
          rw [hpow]
          have h1 : (hi.val + 1) * 2 ^ (3 * L) ≤ 2 ^ (seedBits - 3 * L) * 2 ^ (3 * L) :=
            Nat.mul_le_mul_right _ hi.isLt
          nlinarith⟩ : Fin (2 ^ seedBits)))
      ?_ ?_ ?_
    · intro hi _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hp2 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← pow_add, two_mul]
      have hp3 : 2 ^ (3 * L) = 2 ^ (2 * L) * 2 ^ L := by rw [← pow_add]; congr 1; ring
      have hmod0 : (base + hi.val * 2 ^ (3 * L)) % 2 ^ L = r0 := by
        have hrew : base + hi.val * 2 ^ (3 * L) =
            r0 + (a0 + b0 * 2 ^ L + hi.val * 2 ^ (2 * L)) * 2 ^ L := by
          dsimp only [base]; rw [hp3, hp2]; ring
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0]
      have hmod1 : ((base + hi.val * 2 ^ (3 * L)) / 2 ^ L) % 2 ^ L = a0 := by
        have hrew : base + hi.val * 2 ^ (3 * L) =
            r0 + (a0 + (b0 + hi.val * 2 ^ L) * 2 ^ L) * 2 ^ L := by
          dsimp only [base]; rw [hp3, hp2]; ring
        rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr0, zero_add,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha0]
      have hmod2 : ((base + hi.val * 2 ^ (3 * L)) / 2 ^ (2 * L)) % 2 ^ L = b0 := by
        have hrew : base + hi.val * 2 ^ (3 * L) =
            (r0 + a0 * 2 ^ L) + (b0 + hi.val * 2 ^ L) * 2 ^ (2 * L) := by
          dsimp only [base]; rw [hp3]; ring
        have hlo : r0 + a0 * 2 ^ L < 2 ^ (2 * L) := by
          have : (a0 + 1) * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ ha0
          rw [hp2]; nlinarith
        rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb0]
      dsimp only [seedProj, L]
      rw [hmod0, hmod1, hmod2]
      refine Prod.ext (binFieldOfNat_natOfBinField k t.1)
        (Prod.ext (binFieldOfNat_natOfBinField k t.2.1) (binFieldOfNat_natOfBinField k t.2.2))
    · intro hi₁ _ hi₂ _ h
      have hv : base + hi₁.val * 2 ^ (3 * L) = base + hi₂.val * 2 ^ (3 * L) := congrArg Fin.val h
      have hpos : 0 < 2 ^ (3 * L) := by positivity
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel hv))
    · intro s hs_mem
      have hsp := (Finset.mem_filter.mp hs_mem).2
      have hr_eq : s.val % 2 ^ L = r0 := by
        have := congrArg (fun z => natOfBinField k z) (congrArg Prod.fst hsp)
        dsimp only [seedProj, L] at this
        rwa [natOfBinField_binFieldOfNat_lt k _ (Nat.mod_lt _ (by positivity))] at this
      have ha_eq : (s.val / 2 ^ L) % 2 ^ L = a0 := by
        have := congrArg (fun z => natOfBinField k z) (congrArg (fun p => p.2.1) hsp)
        dsimp only [seedProj, L] at this
        rwa [natOfBinField_binFieldOfNat_lt k _ (Nat.mod_lt _ (by positivity))] at this
      have hb_eq : (s.val / 2 ^ (2 * L)) % 2 ^ L = b0 := by
        have := congrArg (fun z => natOfBinField k z) (congrArg (fun p => p.2.2) hsp)
        dsimp only [seedProj, L] at this
        rwa [natOfBinField_binFieldOfNat_lt k _ (Nat.mod_lt _ (by positivity))] at this
      have hq_lt : s.val / 2 ^ (3 * L) < 2 ^ (seedBits - 3 * L) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, Nat.add_sub_of_le hs]
        exact s.isLt
      refine ⟨⟨s.val / 2 ^ (3 * L), hq_lt⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp only [base]
      have hd1 : s.val = s.val % 2 ^ L + (s.val / 2 ^ L) * 2 ^ L := by
        have := Nat.div_add_mod s.val (2 ^ L); linarith [mul_comm (2 ^ L) (s.val / 2 ^ L)]
      have hd2 : s.val / 2 ^ L = (s.val / 2 ^ L) % 2 ^ L + ((s.val / 2 ^ L) / 2 ^ L) * 2 ^ L := by
        have := Nat.div_add_mod (s.val / 2 ^ L) (2 ^ L); linarith [mul_comm (2 ^ L) ((s.val / 2 ^ L) / 2 ^ L)]
      have hd3 : (s.val / 2 ^ (2 * L)) = (s.val / 2 ^ (2 * L)) % 2 ^ L + ((s.val / 2 ^ (2 * L)) / 2 ^ L) * 2 ^ L := by
        have := Nat.div_add_mod (s.val / 2 ^ (2 * L)) (2 ^ L); linarith [mul_comm (2 ^ L) ((s.val / 2 ^ (2 * L)) / 2 ^ L)]
      have hdiv2 : (s.val / 2 ^ L) / 2 ^ L = s.val / 2 ^ (2 * L) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
      have hdiv3 : (s.val / 2 ^ (2 * L)) / 2 ^ L = s.val / 2 ^ (3 * L) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 1; ring
      have hp2 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← pow_add, two_mul]
      have hp3 : 2 ^ (3 * L) = 2 ^ (2 * L) * 2 ^ L := by rw [← pow_add]; congr 1; ring
      rw [hr_eq] at hd1; rw [ha_eq, hdiv2] at hd2; rw [hb_eq, hdiv3] at hd3
      conv_rhs => rw [hd1, hd2, hd3, hp3, hp2]
      ring
  rw [hfib_eq, ← pow_add, Nat.sub_add_cancel hs]

theorem gf2SingleExt_strong (k d_poly b_out seedBits srcBits : ℕ)
    (hs : 3 * bfWidth k ≤ seedBits)
    (hb : b_out ≤ bfWidth k)
    (hsrc : srcBits ≤ (d_poly + 1) * bfWidth k)
    (k_ent : ℝ) :
    IsStrongSeededExt
      (fun (s : Fin (2 ^ seedBits)) (x : Fin (2 ^ srcBits)) =>
        (⟨gf2TruncExt k d_poly b_out
            (s.val % 2 ^ bfWidth k)
            ((s.val / 2 ^ bfWidth k) % 2 ^ bfWidth k)
            ((s.val / 2 ^ (2 * bfWidth k)) % 2 ^ bfWidth k)
            x.val,
          gf2TruncExt_lt _ _ _ _ _ _ _⟩ : Fin (2 ^ b_out)))
      k_ent
      ((1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ b_out * ((2 : ℝ) ^ (-k_ent) + (d_poly : ℝ) / (2 : ℝ) ^ (bfWidth k)))) := by
  classical
  have hbase : IsStrongSeededExt
      (fieldTruncPolyAffineExt (d := d_poly) (binFieldTrunc k b_out hb))
      k_ent
      ((1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ b_out * ((2 : ℝ) ^ (-k_ent) + (d_poly : ℝ) / (2 : ℝ) ^ (bfWidth k)))) :=
    fun μ hμ => binFieldTruncExt_strongExt k b_out d_poly hb μ k_ent hμ
  let emb : Fin (2 ^ srcBits) → (Fin (d_poly + 1) → BinField k) :=
    fun x i => binFieldOfNat k ((x.val / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k)
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < srcBits
    · have hL_pos : 0 < bfWidth k := bfWidth_pos k
      have hq_lt : j / bfWidth k < d_poly + 1 :=
        Nat.div_lt_of_lt_mul (by
          have : srcBits ≤ bfWidth k * (d_poly + 1) := by linarith [mul_comm (d_poly + 1) (bfWidth k)]
          omega)
      have hr_lt : j % bfWidth k < bfWidth k := Nat.mod_lt j hL_pos
      have hfi := congrArg (fun z => natOfBinField k z) (congrFun h ⟨j / bfWidth k, hq_lt⟩)
      dsimp only [emb] at hfi
      rw [natOfBinField_binFieldOfNat_lt k _ (Nat.mod_lt _ (by positivity)),
          natOfBinField_binFieldOfNat_lt k _ (Nat.mod_lt _ (by positivity))] at hfi
      have htb := congrArg (fun n => n.testBit (j % bfWidth k)) hfi
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
          decide_eq_true hr_lt, Bool.true_and, Bool.true_and,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at htb
      have hj_eq : j % bfWidth k + j / bfWidth k * bfWidth k = j := by
        have := Nat.div_add_mod j (bfWidth k); linarith [mul_comm (bfWidth k) (j / bfWidth k)]
      rwa [hj_eq] at htb
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x₁.isLt (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x₂.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have h2 := isStrongSeededExt_embed_src emb hemb_inj _ _ _ hbase
  have h3 := isStrongSeededExt_equiv_out (bitsEquivFin b_out) _ _ _ h2
  have h4 := isStrongSeededExt_proj_seed (seedProj k seedBits) _ _ _ (seedProj_fiber_card k seedBits hs) h3
  have heq : (fun (s : Fin (2 ^ seedBits)) (x : Fin (2 ^ srcBits)) =>
        (⟨gf2TruncExt k d_poly b_out
            (s.val % 2 ^ bfWidth k)
            ((s.val / 2 ^ bfWidth k) % 2 ^ bfWidth k)
            ((s.val / 2 ^ (2 * bfWidth k)) % 2 ^ bfWidth k)
            x.val,
          gf2TruncExt_lt _ _ _ _ _ _ _⟩ : Fin (2 ^ b_out))) =
      (fun s x => bitsEquivFin b_out (fieldTruncPolyAffineExt (d := d_poly) (binFieldTrunc k b_out hb)
        (seedProj k seedBits s) (emb x))) := by
    funext s x
    apply Fin.ext
    exact gf2TruncExt_eq_natOfBits k d_poly b_out hb _ _ _ _
  rwa [heq]

theorem gf2MultiBlockExt_strong (k d_poly b_out blkBits numBlocks seedBits srcBits : ℕ)
    (hs : 3 * bfWidth k ≤ seedBits)
    (hb : b_out ≤ bfWidth k)
    (hblk : blkBits ≤ (d_poly + 1) * bfWidth k)
    (hsrc : srcBits ≤ numBlocks * blkBits)
    (k_ent k_blk δ_blk : ℝ)
    (hδ : 0 < δ_blk)
    (hdrop : (2 : ℝ) ^ (-k_ent) * ((2 : ℝ) ^ blkBits) ^ (numBlocks - 1) / δ_blk ≤ (2 : ℝ) ^ (-k_blk)) :
    IsStrongSeededExt
      (fun (s : Fin (2 ^ seedBits)) (x : Fin (2 ^ srcBits)) =>
        (⟨gf2MultiBlockExt k d_poly b_out blkBits numBlocks s.val x.val,
          gf2MultiBlockExt_lt _ _ _ _ _ _ _⟩ : Fin (2 ^ (numBlocks * b_out))))
      k_ent
      ((numBlocks : ℝ) * (δ_blk + (1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ b_out * ((2 : ℝ) ^ (-k_blk) + (d_poly : ℝ) / (2 : ℝ) ^ (bfWidth k))))) := by
  classical
  let singleExt : Fin (2 ^ seedBits) → Fin (2 ^ blkBits) → Fin (2 ^ b_out) :=
    fun s u =>
      ⟨gf2TruncExt k d_poly b_out
        (s.val % 2 ^ bfWidth k)
        ((s.val / 2 ^ bfWidth k) % 2 ^ bfWidth k)
        ((s.val / 2 ^ (2 * bfWidth k)) % 2 ^ bfWidth k)
        u.val, gf2TruncExt_lt _ _ _ _ _ _ _⟩
  have hsingle := gf2SingleExt_strong k d_poly b_out seedBits blkBits hs hb hblk k_blk
  have hdrop' : (2 : ℝ) ^ (-k_ent) * ((Fintype.card (Fin (2 ^ blkBits)) : ℝ) ^ (numBlocks - 1)) / δ_blk ≤
      (2 : ℝ) ^ (-k_blk) := by
    simpa [Fintype.card_fin] using hdrop
  have hmb := multiBlockExt_hasMinEntropy_strongExt singleExt numBlocks k_ent k_blk δ_blk _
    hδ (by positivity) hdrop' hsingle
  let embSrc : Fin (2 ^ srcBits) → (Fin numBlocks → Fin (2 ^ blkBits)) :=
    fun x i => ⟨(x.val / 2 ^ (i.val * blkBits)) % 2 ^ blkBits, Nat.mod_lt _ (by positivity)⟩
  have hemb_inj : Function.Injective embSrc := by
    intro x₁ x₂ h
    let y₁ : Fin (2 ^ (numBlocks * blkBits)) := ⟨x₁.val, lt_of_lt_of_le x₁.isLt (Nat.pow_le_pow_right (by decide) hsrc)⟩
    let y₂ : Fin (2 ^ (numBlocks * blkBits)) := ⟨x₂.val, lt_of_lt_of_le x₂.isLt (Nat.pow_le_pow_right (by decide) hsrc)⟩
    have h1 : (blocksEquivFin numBlocks blkBits).symm y₁ = (blocksEquivFin numBlocks blkBits).symm y₂ := h
    have h2 : y₁ = y₂ := (blocksEquivFin numBlocks blkBits).symm.injective h1
    exact Fin.ext (congrArg (Fin.val : Fin (2 ^ (numBlocks * blkBits)) → ℕ) h2)
  have hmb2 := isStrongSeededExt_embed_src embSrc hemb_inj _ _ _ hmb
  have hmb3 := isStrongSeededExt_equiv_out (blocksEquivFin numBlocks b_out) _ _ _ hmb2
  have heq : (fun (s : Fin (2 ^ seedBits)) (x : Fin (2 ^ srcBits)) =>
        (⟨gf2MultiBlockExt k d_poly b_out blkBits numBlocks s.val x.val,
          gf2MultiBlockExt_lt _ _ _ _ _ _ _⟩ : Fin (2 ^ (numBlocks * b_out)))) =
      (fun s x => blocksEquivFin numBlocks b_out (multiBlockExt singleExt numBlocks s (embSrc x))) := by
    funext s x
    apply Fin.ext
    change gf2MultiBlockExt k d_poly b_out blkBits numBlocks s.val x.val =
      ∑ i ∈ range numBlocks, (if h : i < numBlocks then (singleExt s (embSrc x ⟨i, h⟩)).val else 0) * 2 ^ (i * b_out)
    unfold gf2MultiBlockExt
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [dif_pos (Finset.mem_range.mp hi), singleExt, embSrc]
  rwa [heq]

lemma runs_gf2MultiBlockExt [CohenPTToolkit] {X A : Type} [BitstringEncoding A] {e : X → A}
    {k d_poly b_out blkBits numBlocks seed src : X → ℕ}
    (hk : Runs e k) (hd : Runs e d_poly) (hb : Runs e b_out)
    (hblk : Runs e blkBits) (hN : Runs e numBlocks) (hseed : Runs e seed) (hsrc : Runs e src)
    (hN_le : ∀ s, numBlocks s ≤ len (e s))
    (hd_le : ∀ s, d_poly s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (h2L_le : ∀ s, 2 * bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d_poly s * bfWidth (k s) ≤ len (e s))
    (hb_le : ∀ s, b_out s ≤ len (e s))
    (hNb_le : ∀ s, numBlocks s * b_out s ≤ len (e s))
    (hNblk_le : ∀ s, numBlocks s * blkBits s ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2MultiBlockExt (k s) (d_poly s) (b_out s) (blkBits s) (numBlocks s) (seed s) (src s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s; omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun s => 2 ^ bfWidth (k s)) := Runs.two hL hL_le hlen1
  have h2_2L : Runs e (fun s => 2 ^ (2 * bfWidth (k s))) := Runs.two ((Runs.const 2).mul hL) h2L_le hlen1
  have hr : Runs e (fun s => seed s % 2 ^ bfWidth (k s)) := hseed.mod h2L
  have ha : Runs e (fun s => (seed s / 2 ^ bfWidth (k s)) % 2 ^ bfWidth (k s)) := (hseed.div h2L).mod h2L
  have hbb : Runs e (fun s => (seed s / 2 ^ (2 * bfWidth (k s))) % 2 ^ bfWidth (k s)) := (hseed.div h2_2L).mod h2L
  let g (s : X) (i : ℕ) : ℕ :=
    gf2TruncExt (k s) (d_poly s) (b_out s)
      (seed s % 2 ^ bfWidth (k s))
      ((seed s / 2 ^ bfWidth (k s)) % 2 ^ bfWidth (k s))
      ((seed s / 2 ^ (2 * bfWidth (k s))) % 2 ^ bfWidth (k s))
      ((src s / 2 ^ (i * blkBits s)) % 2 ^ blkBits s) * 2 ^ (i * b_out s)
  have hg : Runs (index e numBlocks) (fun t => g t.1 t.2.val) := by
    have hlen2I : ∀ t : Domain numBlocks, 2 ≤ len (index e numBlocks t) := fun t =>
      (hlen2 t.1).trans (indlen e numBlocks t)
    have hlen1I : ∀ t : Domain numBlocks, 0 < len (index e numBlocks t) := fun t => by
      have := hlen2I t; omega
    have hblk_leI : ∀ t : Domain numBlocks, blkBits t.1 ≤ len (index e numBlocks t) := fun t => by
      have hpos : 1 ≤ numBlocks t.1 := by have := t.2.isLt; omega
      have h1 : blkBits t.1 ≤ numBlocks t.1 * blkBits t.1 := Nat.le_mul_of_pos_left _ hpos
      exact h1.trans ((hNblk_le t.1).trans (indlen e numBlocks t))
    have hiblk_leI : ∀ t : Domain numBlocks, t.2.val * blkBits t.1 ≤ len (index e numBlocks t) := fun t => by
      have h1 : t.2.val * blkBits t.1 ≤ numBlocks t.1 * blkBits t.1 :=
        Nat.mul_le_mul_right _ (le_of_lt t.2.isLt)
      exact h1.trans ((hNblk_le t.1).trans (indlen e numBlocks t))
    have hib_leI : ∀ t : Domain numBlocks, t.2.val * b_out t.1 ≤ len (index e numBlocks t) := fun t => by
      have h1 : t.2.val * b_out t.1 ≤ numBlocks t.1 * b_out t.1 :=
        Nat.mul_le_mul_right _ (le_of_lt t.2.isLt)
      exact h1.trans ((hNb_le t.1).trans (indlen e numBlocks t))
    have h2blk : Runs (index e numBlocks) (fun t => 2 ^ blkBits t.1) :=
      Runs.two (hblk.weaken numBlocks) hblk_leI hlen1I
    have h2iblk : Runs (index e numBlocks) (fun t => 2 ^ (t.2.val * blkBits t.1)) :=
      Runs.two (ix.mul (hblk.weaken numBlocks)) hiblk_leI hlen1I
    have h2ib : Runs (index e numBlocks) (fun t => 2 ^ (t.2.val * b_out t.1)) :=
      Runs.two (ix.mul (hb.weaken numBlocks)) hib_leI hlen1I
    have hsrcBlk := ((hsrc.weaken numBlocks).div h2iblk).mod h2blk
    have htr := runs_gf2TruncExt
      (hk.weaken numBlocks) (hd.weaken numBlocks) (hb.weaken numBlocks)
      (hr.weaken numBlocks) (ha.weaken numBlocks) (hbb.weaken numBlocks) hsrcBlk
      (fun t => (hd_le t.1).trans (indlen e numBlocks t))
      (fun t => (hL_le t.1).trans (indlen e numBlocks t))
      (fun t => (hdL_le t.1).trans (indlen e numBlocks t))
      (fun t => (hb_le t.1).trans (indlen e numBlocks t))
      hlen2I
    exact (htr.mul h2ib).eqv (fun _ => rfl)
  have hgb : ∀ s i, i < numBlocks s → g s i ≤ 2 ^ len (e s) := by
    intro s i hi
    have h1 : gf2TruncExt (k s) (d_poly s) (b_out s)
        (seed s % 2 ^ bfWidth (k s))
        ((seed s / 2 ^ bfWidth (k s)) % 2 ^ bfWidth (k s))
        ((seed s / 2 ^ (2 * bfWidth (k s))) % 2 ^ bfWidth (k s))
        ((src s / 2 ^ (i * blkBits s)) % 2 ^ blkBits s) < 2 ^ b_out s :=
      gf2TruncExt_lt _ _ _ _ _ _ _
    have h2 : g s i ≤ 2 ^ b_out s * 2 ^ (i * b_out s) := Nat.mul_le_mul_right _ (le_of_lt h1)
    have h3 : 2 ^ b_out s * 2 ^ (i * b_out s) = 2 ^ ((i + 1) * b_out s) := by
      rw [← pow_add]; congr 1; ring
    have h4 : (i + 1) * b_out s ≤ numBlocks s * b_out s := Nat.mul_le_mul_right _ hi
    exact h2.trans (h3 ▸ Nat.pow_le_pow_right (by decide) (h4.trans (hNb_le s)))
  exact (Runs.sum hN hN_le hg hgb).eqv (fun _ => rfl)

end MultiBlockConcrete

section ConcreteCGL

def cglKGap (t : ℕ) : ℕ := Nat.clog 3 (40 * (t + 1))
def cglG (t : ℕ) : ℕ := 3 ^ cglKGap t
def cglBQ (t : ℕ) : ℕ := 32 * (t + 2) * cglG t
def cglCM (t : ℕ) : ℕ := 10 * (t + 1) * (cglBQ t + 8)
def cglCT (t a : ℕ) : ℕ := (a + 1) * cglCM t + 1
def cglCL (t : ℕ) : ℕ := (cglBQ t + 4 * cglG t + 8) * t + 1
def cglCDrop (t a : ℕ) : ℕ := cglCT t a + cglCL t
def cglCScale (t a c_y : ℕ) : ℕ :=
  4 * cglBQ t * (cglCDrop t a + 10) * c_y + 100 * (cglCDrop t a + cglG t + 10)
def cglCOut (t a c_y : ℕ) : ℕ := 7 * cglCScale t a c_y
def cglCErr (t a c_y : ℕ) : ℕ := 100 * cglCScale t a c_y
def cglK2 (t a c_y d : ℕ) : ℕ := Nat.log 3 (d / (2 * cglCScale t a c_y))

lemma cglG_ge (t : ℕ) : 40 * (t + 1) ≤ cglG t :=
  Nat.le_pow_clog (by decide : 1 < 3) _

lemma cglG_pos (t : ℕ) : 1 ≤ cglG t := by
  have := cglG_ge t; omega

lemma cglBQ_ge (t : ℕ) : 64 * cglG t ≤ cglBQ t := by
  dsimp only [cglBQ]; nlinarith [cglG_pos t]

lemma cglCScale_pos (t a c_y : ℕ) : 1 ≤ cglCScale t a c_y := by
  dsimp only [cglCScale]; omega

lemma cglCOut_pos (t a c_y : ℕ) : 1 ≤ cglCOut t a c_y := by
  dsimp only [cglCOut]; have := cglCScale_pos t a c_y; omega

lemma cglCErr_pos (t a c_y : ℕ) : 1 ≤ cglCErr t a c_y := by
  dsimp only [cglCErr]; have := cglCScale_pos t a c_y; omega

def cglExtW1Nat (k1 d b2 s1 x : ℕ) : ℕ :=
  let L1 := bfWidth k1
  gf2TruncExt k1 (d / L1) (4 * b2)
    (s1 % 2 ^ L1) ((s1 / 2 ^ L1) % 2 ^ L1) ((s1 / 2 ^ (2 * L1)) % 2 ^ L1) x

def cglExtQNat (t k2 b2 r q : ℕ) : ℕ :=
  let L2 := bfWidth k2
  let blkQ := 8 * (t + 2) * cglG t * b2
  gf2MultiBlockExt k2 (blkQ / L2) b2 blkQ 4 r q

def cglExtW2Nat (k2 d b2 s2 x : ℕ) : ℕ :=
  let L2 := bfWidth k2
  let blkX := (d + 3) / 4
  gf2MultiBlockExt k2 (blkX / L2) b2 blkX 4 s2 x

def cglExtYNat (t c_y k2 d b2 r y : ℕ) : ℕ :=
  let L2 := bfWidth k2
  let BQ := cglBQ t
  let my := d / c_y
  let blkY := (my + BQ - 1) / BQ
  gf2MultiBlockExt k2 (blkY / L2) b2 blkY BQ r y

def cglExtFinalNat (k2 d m_out s1 x : ℕ) : ℕ :=
  let L2 := bfWidth k2
  gf2TruncExt k2 (d / L2) m_out
    (s1 % 2 ^ L2) ((s1 / 2 ^ L2) % 2 ^ L2) ((s1 / 2 ^ (2 * L2)) % 2 ^ L2) x

def cglHalfStepNat (t c_y k1 k2 d b2 x y : ℕ) (b : Bool) (q : ℕ) : ℕ :=
  let s1 := q % 2 ^ (4 * cglG t * b2)
  let r1 := cglExtW1Nat k1 d b2 s1 x
  let s2 := cglExtQNat t k2 b2 r1 q
  let r2 := cglExtW2Nat k2 d b2 s2 x
  cglExtYNat t c_y k2 d b2 (if b then r2 else r1) y

def cglFullStepNat (t c_y k1 k2 d b2 x y : ℕ) (b : Bool) (q : ℕ) : ℕ :=
  cglHalfStepNat t c_y k1 k2 d b2 x y (!b)
    (cglHalfStepNat t c_y k1 k2 d b2 x y b q)

def cglIterNat (t c_y k1 k2 d b2 x y adv : ℕ) : ℕ → ℕ → ℕ
  | 0, q => q
  | r + 1, q =>
    cglFullStepNat t c_y k1 k2 d b2 x y (adv.testBit r)
      (cglIterNat t c_y k1 k2 d b2 x y adv r q)

def cglCBFn (t a c_y : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let d := p.1.size - 1
  if d < 100 * cglCScale t a c_y then 0
  else
    let k2 := cglK2 t a c_y d
    let k1 := k2 + cglKGap t
    let L2 := bfWidth k2
    let b2 := 3 * L2 / 4 + 1
    let x := p.2.1
    let y := p.2.2.1
    let adv := p.2.2.2
    let q0 := y % 2 ^ (cglBQ t * b2)
    let qa := cglIterNat t c_y k1 k2 d b2 x y adv a q0
    let s1a := qa % 2 ^ (4 * cglG t * b2)
    cglExtFinalNat k2 d (d / cglCOut t a c_y) s1a x

lemma cglCBFn_lt (t a c_y : ℕ) (p : ℕ × ℕ × ℕ × ℕ) :
    cglCBFn t a c_y p < 2 ^ ((p.1.size - 1) / cglCOut t a c_y) := by
  unfold cglCBFn
  dsimp only
  split_ifs
  · positivity
  · unfold cglExtFinalNat; exact gf2TruncExt_lt _ _ _ _ _ _ _

theorem cglCBFn_isPolyTime [CohenPTToolkit] (t a c_y : ℕ) (hcy : 1 ≤ c_y) :
    IsPolyTime (cglCBFn t a c_y) := by
  let D0 := 100 * cglCScale t a c_y
  let pad : ℕ := 2 ^ (cglBQ t + 10)
  let e : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × ℕ := fun p => (p, pad)
  suffices hruns : Runs e (cglCBFn t a c_y) by
    obtain ⟨g, hg, hEq⟩ := hruns
    have hcomp : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => g (p, pad)) :=
      PT.comp hg (PT.pair PT.id' (PT.const pad))
    exact (funext hEq) ▸ hcomp
  have hlen_ge : ∀ p : ℕ × ℕ × ℕ × ℕ, 2 * (p.1.size - 1) + cglBQ t + 10 ≤ len (e p) := by
    intro ⟨p1, p2, p3, p4⟩
    simp only [e, pad, len_pair, len_nat, Nat.size_pow]
    omega
  have hlen2 : ∀ p, 2 ≤ len (e p) := fun p => by have := hlen_ge p; omega
  have hlen1 : ∀ p, 0 < len (e p) := fun p => by have := hlen_ge p; omega
  have hp_runs : Runs e (fun p => p) := (Runs.self e).comp PT.fst
  have hd_runs : Runs e (fun p => p.1.size - 1) := (hp_runs.comp PT.fst).size.sub (Runs.const 1)
  have hx_runs : Runs e (fun p => p.2.1) := (hp_runs.comp PT.snd).comp PT.fst
  have hy_runs : Runs e (fun p => p.2.2.1) := ((hp_runs.comp PT.snd).comp PT.snd).comp PT.fst
  have hadv_runs : Runs e (fun p => p.2.2.2) := ((hp_runs.comp PT.snd).comp PT.snd).comp PT.snd
  have hcond : Runs e (fun p => decide (p.1.size - 1 < D0)) := hd_runs.lt (Runs.const D0)
  let dS (p : ℕ × ℕ × ℕ × ℕ) : ℕ := if p.1.size - 1 < D0 then 0 else p.1.size - 1
  let k2S (p : ℕ × ℕ × ℕ × ℕ) : ℕ := if p.1.size - 1 < D0 then 0 else cglK2 t a c_y (p.1.size - 1)
  let k1S (p : ℕ × ℕ × ℕ × ℕ) : ℕ := if p.1.size - 1 < D0 then 0 else cglK2 t a c_y (p.1.size - 1) + cglKGap t
  let b2S (p : ℕ × ℕ × ℕ × ℕ) : ℕ := if p.1.size - 1 < D0 then 0 else 3 * bfWidth (k2S p) / 4 + 1
  have hL2_ub : ∀ p : ℕ × ℕ × ℕ × ℕ, D0 ≤ p.1.size - 1 →
      bfWidth (cglK2 t a c_y (p.1.size - 1)) ≤ (p.1.size - 1) / cglCScale t a c_y := by
    intro p hp
    have hc := cglCScale_pos t a c_y
    have hpos : 0 < (p.1.size - 1) / (2 * cglCScale t a c_y) :=
      Nat.div_pos (by dsimp only [D0] at hp; omega) (by omega)
    have h1 : 3 ^ cglK2 t a c_y (p.1.size - 1) ≤ (p.1.size - 1) / (2 * cglCScale t a c_y) :=
      Nat.pow_log_le_self 3 hpos.ne'
    dsimp only [bfWidth]
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hle := Nat.mul_div_le (p.1.size - 1) (2 * cglCScale t a c_y)
    nlinarith
  have hL1_ub : ∀ p : ℕ × ℕ × ℕ × ℕ, D0 ≤ p.1.size - 1 →
      bfWidth (cglK2 t a c_y (p.1.size - 1) + cglKGap t) ≤ (p.1.size - 1) / 100 := by
    intro p hp
    have h1 : bfWidth (cglK2 t a c_y (p.1.size - 1) + cglKGap t) =
        cglG t * bfWidth (cglK2 t a c_y (p.1.size - 1)) := by
      dsimp only [bfWidth, cglG]; rw [pow_add]; ring
    rw [h1]
    have h2 := hL2_ub p hp
    have hsc : 100 * cglG t ≤ cglCScale t a c_y := by dsimp only [cglCScale]; omega
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]
    have h3 : cglG t * ((p.1.size - 1) / cglCScale t a c_y) * 100 ≤
        cglCScale t a c_y * ((p.1.size - 1) / cglCScale t a c_y) := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (by linarith [hsc])
    exact (Nat.mul_le_mul_right 100 (Nat.mul_le_mul_left (cglG t) h2)).trans
      (h3.trans (Nat.mul_div_le _ _))
  have hL2_ge4 : ∀ p : ℕ × ℕ × ℕ × ℕ, D0 ≤ p.1.size - 1 → 4 ≤ bfWidth (cglK2 t a c_y (p.1.size - 1)) := by
    intro p hp
    have hsc := cglCScale_pos t a c_y
    have hge3 : 3 ≤ (p.1.size - 1) / (2 * cglCScale t a c_y) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; dsimp only [D0] at hp; omega
    have hlog : 1 ≤ cglK2 t a c_y (p.1.size - 1) := by
      dsimp only [cglK2]
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega)).mpr (by simpa using hge3)
    have hpow : 3 ^ 1 ≤ 3 ^ cglK2 t a c_y (p.1.size - 1) := Nat.pow_le_pow_right (by decide) hlog
    dsimp only [bfWidth]; omega
  have hb2_le_L2 : ∀ p : ℕ × ℕ × ℕ × ℕ, b2S p ≤ bfWidth (k2S p) := by
    intro p; dsimp only [b2S]; split_ifs with h
    · omega
    · push_neg at h; dsimp only [k2S]; rw [if_neg (not_lt.mpr h)]
      have := hL2_ge4 p h; omega
  have hdS_runs : Runs e dS :=
    (hcond.branch (Runs.const 0) hd_runs).eqv (fun p => by simp only [dS, decide_eq_true_eq])
  have hk2S_runs : Runs e k2S := by
    have harg : Runs e (fun p => dS p / (2 * cglCScale t a c_y)) :=
      hdS_runs.div (Runs.const (2 * cglCScale t a c_y))
    have hlog := runs_natLog3 harg
      (fun p => by
        have h1 : dS p / (2 * cglCScale t a c_y) ≤ dS p := Nat.div_le_self _ _
        have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
        have h3 := hlen_ge p; omega)
      hlen2
    exact (hcond.branch (Runs.const 0) hlog).eqv (fun p => by
      simp only [k2S, dS, cglK2, decide_eq_true_eq]; split_ifs <;> rfl)
  have hk1S_runs : Runs e k1S :=
    (hcond.branch (Runs.const 0) (hk2S_runs.add (Runs.const (cglKGap t)))).eqv (fun p => by
      simp only [k1S, k2S, decide_eq_true_eq]; split_ifs <;> rfl)
  have hL2_le : ∀ p, bfWidth (k2S p) ≤ len (e p) := fun p => by
    have hge := hlen_ge p; dsimp only [k2S]; split_ifs with h
    · dsimp only [bfWidth]; omega
    · push_neg at h
      have h1 := (hL2_ub p h).trans (Nat.div_le_self _ _)
      omega
  have h2L2_le : ∀ p, 2 * bfWidth (k2S p) ≤ len (e p) := fun p => by
    have hge := hlen_ge p; dsimp only [k2S]; split_ifs with h
    · dsimp only [bfWidth]; omega
    · push_neg at h
      have h1 := (hL2_ub p h).trans (Nat.div_le_self _ _)
      omega
  have hL1_le : ∀ p, bfWidth (k1S p) ≤ len (e p) := fun p => by
    have hge := hlen_ge p; dsimp only [k1S]; split_ifs with h
    · dsimp only [bfWidth]; omega
    · push_neg at h
      have h1 := (hL1_ub p h).trans (Nat.div_le_self _ _)
      omega
  have h2L1_le : ∀ p, 2 * bfWidth (k1S p) ≤ len (e p) := fun p => by
    have hge := hlen_ge p; dsimp only [k1S]; split_ifs with h
    · dsimp only [bfWidth]; omega
    · push_neg at h
      have h1 := (hL1_ub p h).trans (Nat.div_le_self _ _)
      omega
  have hk2_le : ∀ p, k2S p ≤ len (e p) := fun p => by
    have h1 : k2S p < 3 ^ k2S p := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k2S p < bfWidth (k2S p) := bfHalf_lt_bfWidth (k2S p)
    have h3 := hL2_le p; omega
  have hk1_le : ∀ p, k1S p ≤ len (e p) := fun p => by
    have h1 : k1S p < 3 ^ k1S p := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k1S p < bfWidth (k1S p) := bfHalf_lt_bfWidth (k1S p)
    have h3 := hL1_le p; omega
  have hL2_runs : Runs e (fun p => bfWidth (k2S p)) := runs_bfWidth hk2S_runs hk2_le hlen2
  have hL1_runs : Runs e (fun p => bfWidth (k1S p)) := runs_bfWidth hk1S_runs hk1_le hlen2
  have hb2S_runs : Runs e b2S :=
    (hcond.branch (Runs.const 0) ((((Runs.const 3).mul hL2_runs).div (Runs.const 4)).add (Runs.const 1))).eqv
      (fun p => by simp only [b2S, decide_eq_true_eq])
  have hBQb2_le : ∀ p, cglBQ t * b2S p ≤ len (e p) := by
    intro p; have hge := hlen_ge p; dsimp only [b2S]; split_ifs with h
    · omega
    · push_neg at h
      have hb : 3 * bfWidth (k2S p) / 4 + 1 ≤ bfWidth (k2S p) := by
        dsimp only [k2S]; rw [if_neg (not_lt.mpr h)]; have := hL2_ge4 p h; omega
      have hL : bfWidth (k2S p) ≤ (p.1.size - 1) / cglCScale t a c_y := by
        dsimp only [k2S]; rw [if_neg (not_lt.mpr h)]; exact hL2_ub p h
      have hsc : cglBQ t ≤ cglCScale t a c_y := by
        dsimp only [cglCScale]
        have : 1 ≤ (cglCDrop t a + 10) * c_y := by nlinarith
        nlinarith
      have hmul : cglBQ t * ((p.1.size - 1) / cglCScale t a c_y) ≤ p.1.size - 1 :=
        (Nat.mul_le_mul_right _ hsc).trans (Nat.mul_div_le _ _)
      have h1 : cglBQ t * (3 * bfWidth (k2S p) / 4 + 1) ≤ cglBQ t * ((p.1.size - 1) / cglCScale t a c_y) :=
        Nat.mul_le_mul_left _ (hb.trans hL)
      omega
  have h4Gb2_le : ∀ p, 4 * cglG t * b2S p ≤ len (e p) := fun p => by
    have h1 : 4 * cglG t ≤ cglBQ t := by have := cglBQ_ge t; omega
    exact (Nat.mul_le_mul_right _ h1).trans (hBQb2_le p)
  have h4b2_le : ∀ p, 4 * b2S p ≤ len (e p) := fun p => by
    have h1 : 4 ≤ cglBQ t := by have := cglBQ_ge t; have := cglG_pos t; omega
    exact (Nat.mul_le_mul_right _ h1).trans (hBQb2_le p)
  have runs_W1 : ∀ {s1 : (ℕ × ℕ × ℕ × ℕ) → ℕ}, Runs e s1 →
      Runs e (fun p => cglExtW1Nat (k1S p) (dS p) (b2S p) (s1 p) p.2.1) := by
    intro s1 hs1
    have h2L1 := Runs.two hL1_runs hL1_le hlen1
    have h2_2L1 := Runs.two ((Runs.const 2).mul hL1_runs) h2L1_le hlen1
    refine runs_gf2TruncExt hk1S_runs (hdS_runs.div hL1_runs) ((Runs.const 4).mul hb2S_runs)
      (hs1.mod h2L1) ((hs1.div h2L1).mod h2L1) ((hs1.div h2_2L1).mod h2L1) hx_runs ?_ hL1_le ?_ h4b2_le hlen2
    · intro p
      have h1 : dS p / bfWidth (k1S p) ≤ dS p := Nat.div_le_self _ _
      have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
      have h3 := hlen_ge p; omega
    · intro p
      have h1 : dS p / bfWidth (k1S p) * bfWidth (k1S p) ≤ dS p := Nat.div_mul_le_self _ _
      have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
      have h3 := hlen_ge p; omega
  have runs_Q : ∀ {r q : (ℕ × ℕ × ℕ × ℕ) → ℕ}, Runs e r → Runs e q →
      Runs e (fun p => cglExtQNat t (k2S p) (b2S p) (r p) (q p)) := by
    intro r q hr hq
    let blkQ (p : ℕ × ℕ × ℕ × ℕ) : ℕ := 8 * (t + 2) * cglG t * b2S p
    have hblkQ : Runs e blkQ := (Runs.const (8 * (t + 2) * cglG t)).mul hb2S_runs
    have h4blkQ_eq : ∀ p, 4 * blkQ p = cglBQ t * b2S p := fun p => by
      dsimp only [blkQ, cglBQ]; ring
    refine runs_gf2MultiBlockExt hk2S_runs (hblkQ.div hL2_runs) hb2S_runs hblkQ (Runs.const 4) hr hq
      (fun p => by have := hlen_ge p; omega)
      (fun p => by
        change blkQ p / bfWidth (k2S p) + 1 ≤ len (e p)
        have h1 : blkQ p / bfWidth (k2S p) ≤ blkQ p := Nat.div_le_self _ _
        have h2 : blkQ p ≤ 4 * blkQ p := by omega
        have h3 := hBQb2_le p; rw [← h4blkQ_eq p] at h3
        have h4 := hlen_ge p
        omega)
      hL2_le h2L2_le
      (fun p => by
        change blkQ p / bfWidth (k2S p) * bfWidth (k2S p) ≤ len (e p)
        have h1 : blkQ p / bfWidth (k2S p) * bfWidth (k2S p) ≤ blkQ p := Nat.div_mul_le_self _ _
        have h2 : blkQ p ≤ 4 * blkQ p := by omega
        have h3 := hBQb2_le p; rw [← h4blkQ_eq p] at h3; omega)
      (fun p => (hb2_le_L2 p).trans (hL2_le p))
      h4b2_le
      (fun p => by change 4 * blkQ p ≤ len (e p); rw [h4blkQ_eq p]; exact hBQb2_le p)
      hlen2
  have runs_W2 : ∀ {s2 : (ℕ × ℕ × ℕ × ℕ) → ℕ}, Runs e s2 →
      Runs e (fun p => cglExtW2Nat (k2S p) (dS p) (b2S p) (s2 p) p.2.1) := by
    intro s2 hs2
    let blkX (p : ℕ × ℕ × ℕ × ℕ) : ℕ := (dS p + 3) / 4
    have hblkX : Runs e blkX := (hdS_runs.add (Runs.const 3)).div (Runs.const 4)
    refine runs_gf2MultiBlockExt hk2S_runs (hblkX.div hL2_runs) hb2S_runs hblkX (Runs.const 4) hs2 hx_runs
      (fun p => by have := hlen_ge p; omega)
      (fun p => by
        change blkX p / bfWidth (k2S p) + 1 ≤ len (e p)
        have h1 : blkX p / bfWidth (k2S p) ≤ blkX p := Nat.div_le_self _ _
        have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
        have h3 := hlen_ge p
        have h4 : blkX p ≤ dS p + 1 := by dsimp only [blkX]; omega
        omega)
      hL2_le h2L2_le
      (fun p => by
        change blkX p / bfWidth (k2S p) * bfWidth (k2S p) ≤ len (e p)
        have h1 : blkX p / bfWidth (k2S p) * bfWidth (k2S p) ≤ blkX p := Nat.div_mul_le_self _ _
        have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
        have h3 := hlen_ge p
        have h4 : blkX p ≤ dS p + 1 := by dsimp only [blkX]; omega
        omega)
      (fun p => (hb2_le_L2 p).trans (hL2_le p))
      h4b2_le
      (fun p => by
        have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
        have h3 := hlen_ge p; omega)
      hlen2
  have runs_Y : ∀ {r : (ℕ × ℕ × ℕ × ℕ) → ℕ}, Runs e r →
      Runs e (fun p => cglExtYNat t c_y (k2S p) (dS p) (b2S p) (r p) p.2.2.1) := by
    intro r hr
    let BQ := cglBQ t
    let blkY (p : ℕ × ℕ × ℕ × ℕ) : ℕ := (dS p / c_y + BQ - 1) / BQ
    have hblkY : Runs e blkY :=
      (((hdS_runs.div (Runs.const c_y)).add (Runs.const BQ)).sub (Runs.const 1)).div (Runs.const BQ)
    have hBQ_pos : 0 < BQ := by dsimp only [BQ]; have := cglBQ_ge t; have := cglG_pos t; omega
    have hBQ_blkY_le : ∀ p, BQ * blkY p ≤ len (e p) := fun p => by
      have h1 : BQ * blkY p ≤ dS p / c_y + BQ - 1 := Nat.mul_div_le _ _
      have h2 : dS p / c_y ≤ dS p := Nat.div_le_self _ _
      have h3 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
      have h4 := hlen_ge p
      dsimp only [BQ] at h1 ⊢; omega
    refine runs_gf2MultiBlockExt hk2S_runs (hblkY.div hL2_runs) hb2S_runs hblkY (Runs.const BQ) hr hy_runs
      (fun p => by have := hlen_ge p; omega)
      (fun p => by
        change blkY p / bfWidth (k2S p) + 1 ≤ len (e p)
        have h1 : blkY p / bfWidth (k2S p) ≤ blkY p := Nat.div_le_self _ _
        have h4 := hlen_ge p
        have h5 : dS p / c_y ≤ p.1.size - 1 :=
          (Nat.div_le_self _ _).trans (by dsimp only [dS]; split_ifs <;> omega)
        have h6 : blkY p ≤ dS p / c_y + 1 := by
          dsimp only [blkY]
          rw [Nat.div_le_iff_le_mul_add_pred hBQ_pos]
          have hmul : 1 * (dS p / c_y + 1) ≤ BQ * (dS p / c_y + 1) := Nat.mul_le_mul_right _ hBQ_pos
          omega
        omega)
      hL2_le h2L2_le
      (fun p => by
        change blkY p / bfWidth (k2S p) * bfWidth (k2S p) ≤ len (e p)
        have h1 : blkY p / bfWidth (k2S p) * bfWidth (k2S p) ≤ blkY p := Nat.div_mul_le_self _ _
        have h2 : blkY p ≤ BQ * blkY p := Nat.le_mul_of_pos_left _ hBQ_pos
        exact h1.trans (h2.trans (hBQ_blkY_le p)))
      (fun p => (hb2_le_L2 p).trans (hL2_le p))
      hBQb2_le
      hBQ_blkY_le
      hlen2
  have runs_half : ∀ {b : (ℕ × ℕ × ℕ × ℕ) → Bool} {q : (ℕ × ℕ × ℕ × ℕ) → ℕ},
      Runs e b → Runs e q →
      Runs e (fun p => cglHalfStepNat t c_y (k1S p) (k2S p) (dS p) (b2S p) p.2.1 p.2.2.1 (b p) (q p)) := by
    intro b q hb hq
    have h2_4Gb2 := Runs.two ((Runs.const (4 * cglG t)).mul hb2S_runs) h4Gb2_le hlen1
    have hs1 := hq.mod h2_4Gb2
    have hr1 := runs_W1 hs1
    have hs2 := runs_Q hr1 hq
    have hr2 := runs_W2 hs2
    exact runs_Y (hb.branch hr2 hr1)
  have runs_full : ∀ {b : (ℕ × ℕ × ℕ × ℕ) → Bool} {q : (ℕ × ℕ × ℕ × ℕ) → ℕ},
      Runs e b → Runs e q →
      Runs e (fun p => cglFullStepNat t c_y (k1S p) (k2S p) (dS p) (b2S p) p.2.1 p.2.2.1 (b p) (q p)) := by
    intro b q hb hq
    have hnot : Runs e (fun p => !b p) :=
      (hb.branch (Runs.const false) (Runs.const true)).eqv (fun p => by cases b p <;> rfl)
    exact runs_half hnot (runs_half hb hq)
  have runs_iter : ∀ (r : ℕ) {q : (ℕ × ℕ × ℕ × ℕ) → ℕ}, Runs e q →
      Runs e (fun p => cglIterNat t c_y (k1S p) (k2S p) (dS p) (b2S p) p.2.1 p.2.2.1 p.2.2.2 r (q p)) := by
    intro r
    induction r with
    | zero => intro q hq; exact hq
    | succ r ih =>
      intro q hq
      exact runs_full (hadv_runs.bit (Runs.const r)) (ih hq)
  have h2_BQb2 := Runs.two ((Runs.const (cglBQ t)).mul hb2S_runs) hBQb2_le hlen1
  have hq0 := hy_runs.mod h2_BQb2
  have hqa := runs_iter a hq0
  have h2_4Gb2 := Runs.two ((Runs.const (4 * cglG t)).mul hb2S_runs) h4Gb2_le hlen1
  have hs1a := hqa.mod h2_4Gb2
  have h2L2 := Runs.two hL2_runs hL2_le hlen1
  have h2_2L2 := Runs.two ((Runs.const 2).mul hL2_runs) h2L2_le hlen1
  have hfinal := runs_gf2TruncExt hk2S_runs (hdS_runs.div hL2_runs) (hdS_runs.div (Runs.const (cglCOut t a c_y)))
    (hs1a.mod h2L2) ((hs1a.div h2L2).mod h2L2) ((hs1a.div h2_2L2).mod h2L2) hx_runs
    (fun p => by
      have h1 : dS p / bfWidth (k2S p) ≤ dS p := Nat.div_le_self _ _
      have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
      have h3 := hlen_ge p; omega)
    hL2_le
    (fun p => by
      have h1 : dS p / bfWidth (k2S p) * bfWidth (k2S p) ≤ dS p := Nat.div_mul_le_self _ _
      have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
      have h3 := hlen_ge p; omega)
    (fun p => by
      have h1 : dS p / cglCOut t a c_y ≤ dS p := Nat.div_le_self _ _
      have h2 : dS p ≤ p.1.size - 1 := by dsimp only [dS]; split_ifs <;> omega
      have h3 := hlen_ge p; omega)
    hlen2
  refine (hcond.branch (Runs.const 0) hfinal).eqv ?_
  intro p
  unfold cglCBFn cglExtFinalNat
  dsimp only [D0, dS, k2S, k1S, b2S]
  by_cases h : p.1.size - 1 < 100 * cglCScale t a c_y
  · simp [h]
  · simp [h]

end ConcreteCGL

section ConcreteSecurity

def finSplitPow2Eq (a b c : ℕ) (h : a + b = c) : Fin (2 ^ c) ≃ Fin (2 ^ a) × Fin (2 ^ b) where
  toFun x := (⟨x.val % 2 ^ a, Nat.mod_lt _ (by positivity)⟩,
              ⟨x.val / 2 ^ a, Nat.div_lt_of_lt_mul (by rw [← pow_add, h]; exact x.isLt)⟩)
  invFun p := ⟨p.1.val + p.2.val * 2 ^ a, by
    rw [← h, pow_add]
    have h1 : (p.2.val + 1) * 2 ^ a ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ p.2.isLt
    have h2 : 2 ^ b * 2 ^ a = 2 ^ a * 2 ^ b := mul_comm _ _
    nlinarith [p.1.isLt]⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    have := Nat.div_add_mod x.val (2 ^ a)
    linarith [mul_comm (2 ^ a) (x.val / 2 ^ a)]
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt p.1.isLt, zero_add]

lemma finDist_univUniform_mod_pow2 (m n : ℕ) (hmn : m ≤ n) :
    (FinDist.univUniform (α := Fin (2 ^ n))).map
      (fun y : Fin (2 ^ n) => (⟨y.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m))) =
    FinDist.univUniform := by
  apply finDist_ext
  funext u
  unfold FinDist.map FinDist.univUniform
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, Fintype.card_fin]
  have hcard : (Finset.univ.filter (fun y : Fin (2 ^ n) =>
      (⟨y.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = u)).card = 2 ^ (n - m) := by
    symm
    rw [← Fintype.card_fin (2 ^ (n - m)), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (q : Fin (2 ^ (n - m))) _ =>
        (⟨u.val + q.val * 2 ^ m, by
          have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
          rw [hpow]
          have h1 : (q.val + 1) * 2 ^ m ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_right _ q.isLt
          nlinarith [u.isLt]⟩ : Fin (2 ^ n)))
      ?_ ?_ ?_
    · intro q _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    · intro q₁ _ q₂ _ h
      have hv : u.val + q₁.val * 2 ^ m = u.val + q₂.val * 2 ^ m := congrArg Fin.val h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_left_cancel hv))
    · intro y hy
      have hmod : y.val % 2 ^ m = u.val := congrArg Fin.val (Finset.mem_filter.mp hy).2
      have hq : y.val / 2 ^ m < 2 ^ (n - m) := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, Nat.add_sub_of_le hmn]; exact y.isLt
      refine ⟨⟨y.val / 2 ^ m, hq⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      have := Nat.div_add_mod y.val (2 ^ m)
      linarith [mul_comm (2 ^ m) (y.val / 2 ^ m)]
  rw [hcard]
  have hpow : ((2 ^ n : ℕ) : ℝ) = ((2 ^ (n - m) : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hmn] : 2 ^ n = 2 ^ (n - m) * 2 ^ m)
  rw [hpow]
  have h1 : ((2 ^ (n - m) : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]

lemma rpow_two_drop_le (a b c d : ℝ) (h : d ≤ a - b - c) :
    (2 : ℝ) ^ (-a) / ((2 : ℝ) ^ (-b) * (2 : ℝ) ^ (-c)) ≤ (2 : ℝ) ^ (-d) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma le_div_add_one_mul (a b : ℕ) (hb : 0 < b) : a ≤ (a / b + 1) * b := by
  have hdm := Nat.div_add_mod a b
  have hm := Nat.mod_lt a hb
  nlinarith only [hdm, hm, mul_comm b (a / b)]

lemma two_div_rpow_le (a b c : ℝ) (h : c ≤ a - b - 1) :
    (2 : ℝ) / ((2 : ℝ) ^ a * (2 : ℝ) ^ (-b)) ≤ (2 : ℝ) ^ (-c) := by
  have h1 : (2 : ℝ) / ((2 : ℝ) ^ a * (2 : ℝ) ^ (-b)) = (2 : ℝ) ^ (1 - (a + -b)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one]
  rw [h1]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma const_mul_rpow_le_rpow {C L : ℝ} (hC : 0 ≤ C) (hbound : C ≤ (2 : ℝ) ^ (L / 20)) :
    C * (2 : ℝ) ^ (-(L / 10)) ≤ (2 : ℝ) ^ (-(L / 20)) := by
  calc C * (2 : ℝ) ^ (-(L / 10))
      ≤ (2 : ℝ) ^ (L / 20) * (2 : ℝ) ^ (-(L / 10)) := by gcongr
    _ = (2 : ℝ) ^ (L / 20 + -(L / 10)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ (-(L / 20)) := by congr 1; ring

lemma half_sqrt_le_mul_rpow {x C e : ℝ} (hC : 0 ≤ C) (hx : x ≤ C ^ 2 * (2 : ℝ) ^ (-2 * e)) :
    (1 / 2 : ℝ) * Real.sqrt x ≤ C * (2 : ℝ) ^ (-e) := by
  have h1 : Real.sqrt x ≤ Real.sqrt (C ^ 2 * (2 : ℝ) ^ (-2 * e)) := Real.sqrt_le_sqrt hx
  have h2 : Real.sqrt (C ^ 2 * (2 : ℝ) ^ (-2 * e)) = C * (2 : ℝ) ^ (-e) := by
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
    have hpow : (2 : ℝ) ^ (-2 * e) = ((2 : ℝ) ^ (-e)) ^ 2 := by
      rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hpow, Real.sqrt_sq (by positivity)]
  linarith [Real.sqrt_nonneg x]

private lemma cglCB_rhs_le (t a c_y d L2 b2 m : ℕ)
    (hL2_pos : 0 < L2)
    (hb2_le_L2 : b2 ≤ L2)
    (hm_le_L2 : m ≤ L2)
    (hd_lt_3CSL2 : d < 3 * cglCScale t a c_y * L2)
    (hd_big : 60 * cglCScale t a c_y *
      (Nat.clog 2 (3 ^ a * (100 + 20 * cglBQ t * (3 * cglCScale t a c_y + 2)) +
        100 * (3 * cglCScale t a c_y + 2) + 2) + 20) ≤ d) :
    let CS := cglCScale t a c_y
    let G := cglG t
    let BQ := cglBQ t
    let CM := cglCM t
    let CT := cglCT t a
    let CL := cglCL t
    let c_e := cglCErr t a c_y
    let S1 := 2 ^ (4 * G * b2)
    let Q := 2 ^ ((BQ - 4 * G) * b2)
    let S2 := 2 ^ (4 * b2)
    let R := 2 ^ (4 * b2)
    let H_max := 1 * cglRoundHistFactor S1 Q S2 R t ^ a
    let δ_T : ℝ := (2 : ℝ) ^ (-((CT * L2 : ℕ) : ℝ))
    let δ_L : ℝ := (2 : ℝ) ^ (-((CL * L2 : ℕ) : ℝ))
    let δ_Q : ℝ := (2 : ℝ) ^ (-(((5 * (t + 1) * G + 1) * L2 : ℕ) : ℝ))
    let C_err : ℝ := (3 * CS + 2 : ℕ)
    let η_unit : ℝ := (2 : ℝ) ^ (-((L2 : ℝ) / 10))
    let εW1 : ℝ := C_err * (2 : ℝ) ^ (-(((16 * t + 18) * L2 : ℕ) : ℝ))
    let εQ : ℝ := 4 * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
    let εW2 : ℝ := 4 * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
    let εY : ℝ := (BQ : ℝ) * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
    let εF : ℝ := C_err * η_unit
    (3 : ℝ) ^ a * (0 + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY) +
      (H_max : ℝ) * δ_T + ((2 ^ m : ℕ) : ℝ) ^ t * δ_L + εF ≤
    (1 : ℝ) / (2 : ℝ) ^ (d / c_e) := by
  dsimp only
  set CS := cglCScale t a c_y
  set G := cglG t
  set BQ := cglBQ t
  set CM := cglCM t
  set CT := cglCT t a
  set CL := cglCL t
  set c_e := cglCErr t a c_y
  set S1 := 2 ^ (4 * G * b2)
  set Q := 2 ^ ((BQ - 4 * G) * b2)
  set S2 := 2 ^ (4 * b2)
  set R := 2 ^ (4 * b2)
  set M := cglRoundHistFactor S1 Q S2 R t
  set H_max := 1 * M ^ a
  set δ_T : ℝ := (2 : ℝ) ^ (-((CT * L2 : ℕ) : ℝ))
  set δ_L : ℝ := (2 : ℝ) ^ (-((CL * L2 : ℕ) : ℝ))
  set δ_Q : ℝ := (2 : ℝ) ^ (-(((5 * (t + 1) * G + 1) * L2 : ℕ) : ℝ))
  set C_err : ℝ := ((3 * CS + 2 : ℕ) : ℝ)
  set η_unit : ℝ := (2 : ℝ) ^ (-((L2 : ℝ) / 10))
  set εW1 : ℝ := C_err * (2 : ℝ) ^ (-(((16 * t + 18) * L2 : ℕ) : ℝ))
  set εQ : ℝ := 4 * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
  set εW2 : ℝ := 4 * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
  set εY : ℝ := (BQ : ℝ) * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
  set εF : ℝ := C_err * η_unit
  let K_pref : ℕ := 3 ^ a * (100 + 20 * BQ * (3 * CS + 2)) + 100 * (3 * CS + 2)
  have hCS_pos : 1 ≤ CS := cglCScale_pos t a c_y
  have hG_ge : 40 * (t + 1) ≤ G := cglG_ge t
  have hG_pos : 1 ≤ G := cglG_pos t
  have hBQ_ge : 64 * G ≤ BQ := cglBQ_ge t
  have hBQ_pos : 1 ≤ BQ := by omega
  have hCerr_nn : 0 ≤ C_err := Nat.cast_nonneg _
  have hδT_pos : 0 < δ_T := Real.rpow_pos_of_pos (by norm_num) _
  have hδL_pos : 0 < δ_L := Real.rpow_pos_of_pos (by norm_num) _
  have hδQ_pos : 0 < δ_Q := Real.rpow_pos_of_pos (by norm_num) _
  have hη_nn : 0 ≤ η_unit := Real.rpow_nonneg (by norm_num) _
  have hεW1_nn : 0 ≤ εW1 := mul_nonneg hCerr_nn (Real.rpow_nonneg (by norm_num) _)
  have hδL2_le_unit : (2 : ℝ) ^ (-(L2 : ℝ)) ≤ η_unit :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hBQ_split : 4 * G * b2 + (BQ - 4 * G) * b2 = BQ * b2 := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : 4 * G ≤ BQ)]
  have hQtot_eq : S1 * Q = 2 ^ (BQ * b2) := by
    dsimp only [S1, Q]; rw [← pow_add, hBQ_split]
  have hM_le : M ≤ 2 ^ (CM * L2) := by
    dsimp only [M, cglRoundHistFactor]
    have hbase : S1 * Q * S2 * R ≤ 2 ^ ((BQ + 8) * L2) := by
      rw [hQtot_eq]; dsimp only [S2, R]; rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have : BQ * b2 + 4 * b2 + 4 * b2 = (BQ + 8) * b2 := by ring
      rw [this]; exact Nat.mul_le_mul_left _ hb2_le_L2
    calc (S1 * Q * S2 * R) ^ (10 * (t + 1))
        ≤ (2 ^ ((BQ + 8) * L2)) ^ (10 * (t + 1)) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ (CM * L2) := by
          rw [← pow_mul]
          exact congrArg (2 ^ ·) (by dsimp only [CM, cglCM, BQ]; ring)
  have hHM_le : H_max * M ≤ 2 ^ ((a + 1) * CM * L2) := by
    dsimp only [H_max]; rw [one_mul, ← pow_succ]
    calc M ^ (a + 1) ≤ (2 ^ (CM * L2)) ^ (a + 1) := Nat.pow_le_pow_left hM_le _
      _ = 2 ^ ((a + 1) * CM * L2) := by
          rw [← pow_mul]
          exact congrArg (2 ^ ·) (by ring)
  have hM_pos : 0 < M := by
    dsimp only [M, cglRoundHistFactor, S1, Q, S2, R]
    exact Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by positivity)) (by positivity))
  have hT_term : ((H_max * M : ℕ) : ℝ) * δ_T ≤ η_unit := by
    have h1 : ((H_max * M : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((a + 1) * CM * L2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hHM_le
    calc ((H_max * M : ℕ) : ℝ) * δ_T
        ≤ (2 : ℝ) ^ (((a + 1) * CM * L2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((CT * L2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hδT_pos)
      _ = (2 : ℝ) ^ ((((a + 1) * CM * L2 : ℕ) : ℝ) + -((CT * L2 : ℕ) : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ (-(L2 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hct : (a + 1) * CM * L2 + L2 = CT * L2 := by dsimp only [CT, cglCT, CM]; ring
          have hr : (((a + 1) * CM * L2 : ℕ) : ℝ) + (L2 : ℝ) = ((CT * L2 : ℕ) : ℝ) := by exact_mod_cast hct
          linarith
      _ ≤ η_unit := hδL2_le_unit
  have hH_term : (H_max : ℝ) * δ_T ≤ η_unit := by
    have h1 : (H_max : ℝ) ≤ ((H_max * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right H_max hM_pos
    exact (mul_le_mul_of_nonneg_right h1 (le_of_lt hδT_pos)).trans hT_term
  have hL_term : ((S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) + ((S1 * Q : ℕ) : ℝ) ^ t * ((S1 : ℝ) ^ t + (S2 : ℝ) ^ t)) * δ_L ≤
      3 * η_unit := by
    have hL_exp : ∀ n : ℕ, n ≤ (BQ + 4 * G + 8) * t * L2 → (2 : ℝ) ^ (n : ℝ) * δ_L ≤ η_unit := by
      intro n hn
      dsimp only [δ_L]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hδL2_le_unit
      have hcl : (BQ + 4 * G + 8) * t * L2 + L2 = CL * L2 := by dsimp only [CL, cglCL, BQ, G]; ring
      have h1 : n + L2 ≤ CL * L2 := by omega
      have hr : (n : ℝ) + (L2 : ℝ) ≤ ((CL * L2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hb1 : (S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (((12 * t * L2 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
      have : S2 ^ t * R ^ (2 * t) ≤ 2 ^ (12 * t * L2) := by
        dsimp only [S2, R]; rw [← pow_mul, ← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        rw [show 4 * b2 * t + 4 * b2 * (2 * t) = 12 * t * b2 by ring]
        exact Nat.mul_le_mul_left _ hb2_le_L2
      exact_mod_cast this
    have hb2 : ((S1 * Q : ℕ) : ℝ) ^ t * (S1 : ℝ) ^ t ≤ (2 : ℝ) ^ ((((BQ + 4 * G) * t * L2 : ℕ) : ℝ)) := by
      rw [hQtot_eq, Real.rpow_natCast]
      have : (2 ^ (BQ * b2)) ^ t * S1 ^ t ≤ 2 ^ ((BQ + 4 * G) * t * L2) := by
        dsimp only [S1]; rw [← pow_mul, ← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        rw [show BQ * b2 * t + 4 * G * b2 * t = (BQ + 4 * G) * t * b2 by ring]
        exact Nat.mul_le_mul_left _ hb2_le_L2
      exact_mod_cast this
    have hb3 : ((S1 * Q : ℕ) : ℝ) ^ t * (S2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((((BQ + 4) * t * L2 : ℕ) : ℝ)) := by
      rw [hQtot_eq, Real.rpow_natCast]
      have : (2 ^ (BQ * b2)) ^ t * S2 ^ t ≤ 2 ^ ((BQ + 4) * t * L2) := by
        dsimp only [S2]; rw [← pow_mul, ← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        rw [show BQ * b2 * t + 4 * b2 * t = (BQ + 4) * t * b2 by ring]
        exact Nat.mul_le_mul_left _ hb2_le_L2
      exact_mod_cast this
    have hp1 := (mul_le_mul_of_nonneg_right hb1 (le_of_lt hδL_pos)).trans
      (hL_exp _ (Nat.mul_le_mul_right L2 (Nat.mul_le_mul_right t (by omega))))
    have hp2 := (mul_le_mul_of_nonneg_right hb2 (le_of_lt hδL_pos)).trans
      (hL_exp _ (Nat.mul_le_mul_right L2 (Nat.mul_le_mul_right t (by omega))))
    have hp3 := (mul_le_mul_of_nonneg_right hb3 (le_of_lt hδL_pos)).trans
      (hL_exp _ (Nat.mul_le_mul_right L2 (Nat.mul_le_mul_right t (by omega))))
    linarith
  have hOutL_term : ((2 ^ m : ℕ) : ℝ) ^ t * δ_L ≤ η_unit := by
    have h1 : ((2 ^ m : ℕ) : ℝ) ^ t ≤ (2 : ℝ) ^ (((t * L2 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
      have : (2 ^ m) ^ t ≤ 2 ^ (t * L2) := by
        rw [← pow_mul, mul_comm m t]; apply Nat.pow_le_pow_right (by decide)
        exact Nat.mul_le_mul_left t hm_le_L2
      exact_mod_cast this
    calc ((2 ^ m : ℕ) : ℝ) ^ t * δ_L
        ≤ (2 : ℝ) ^ (((t * L2 : ℕ) : ℝ)) * δ_L := mul_le_mul_of_nonneg_right h1 (le_of_lt hδL_pos)
      _ = (2 : ℝ) ^ ((((t * L2 : ℕ) : ℝ)) + -((CL * L2 : ℕ) : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ (-(L2 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hcl : t + 1 ≤ CL := by
            dsimp only [CL, cglCL]
            have : 1 * t ≤ (cglBQ t + 4 * cglG t + 8) * t := Nat.mul_le_mul_right t (by omega)
            omega
          have hnat : t * L2 + L2 ≤ CL * L2 := by
            rw [show t * L2 + L2 = (t + 1) * L2 by ring]
            exact Nat.mul_le_mul_right L2 hcl
          have hr : ((t * L2 : ℕ) : ℝ) + (L2 : ℝ) ≤ ((CL * L2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
      _ ≤ η_unit := hδL2_le_unit
  have hQ_term : (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t * δ_Q ≤ η_unit := by
    have h1 : (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t ≤ (2 : ℝ) ^ (((5 * (t + 1) * G * L2 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
      have : S1 ^ (t + 1) * S2 ^ t ≤ 2 ^ (5 * (t + 1) * G * L2) := by
        dsimp only [S1, S2]; rw [← pow_mul, ← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have h1' : 4 * G * b2 * (t + 1) + 4 * b2 * t = (4 * G * (t + 1) + 4 * t) * b2 := by ring
        have h2' : 4 * G * (t + 1) + 4 * t ≤ 5 * (t + 1) * G := by
          have : 4 * t ≤ G * (t + 1) := by
            have : 4 * t ≤ 40 * (t + 1) := by omega
            exact this.trans (hG_ge.trans (Nat.le_mul_of_pos_right G (by omega)))
          have : 4 * G * (t + 1) + G * (t + 1) = 5 * (t + 1) * G := by ring
          omega
        rw [h1']
        exact (Nat.mul_le_mul_left _ hb2_le_L2).trans (Nat.mul_le_mul_right L2 h2')
      exact_mod_cast this
    calc (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t * δ_Q
        ≤ (2 : ℝ) ^ (((5 * (t + 1) * G * L2 : ℕ) : ℝ)) * δ_Q := mul_le_mul_of_nonneg_right h1 (le_of_lt hδQ_pos)
      _ = (2 : ℝ) ^ ((((5 * (t + 1) * G * L2 : ℕ) : ℝ)) + -(((5 * (t + 1) * G + 1) * L2 : ℕ) : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ (-(L2 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : 5 * (t + 1) * G * L2 + L2 = (5 * (t + 1) * G + 1) * L2 := by ring
          have hr : ((5 * (t + 1) * G * L2 : ℕ) : ℝ) + (L2 : ℝ) = (((5 * (t + 1) * G + 1) * L2 : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
      _ ≤ η_unit := hδL2_le_unit
  have hW1_term : (3 + (S2 : ℝ) ^ t) * εW1 ≤ 4 * C_err * η_unit := by
    have hS2t : (S2 : ℝ) ^ t ≤ (2 : ℝ) ^ (((4 * t * L2 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
      have : S2 ^ t ≤ 2 ^ (4 * t * L2) := by
        dsimp only [S2]; rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide)
        rw [show 4 * b2 * t = 4 * t * b2 by ring]
        exact Nat.mul_le_mul_left _ hb2_le_L2
      exact_mod_cast this
    have h3le : (3 : ℝ) + (S2 : ℝ) ^ t ≤ 4 * (2 : ℝ) ^ (((4 * t * L2 : ℕ) : ℝ)) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (((4 * t * L2 : ℕ) : ℝ)) :=
        Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
      linarith
    calc (3 + (S2 : ℝ) ^ t) * εW1
        ≤ (4 * (2 : ℝ) ^ (((4 * t * L2 : ℕ) : ℝ))) * (C_err * (2 : ℝ) ^ (-(((16 * t + 18) * L2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right h3le hεW1_nn
      _ = 4 * C_err * ((2 : ℝ) ^ (((4 * t * L2 : ℕ) : ℝ) + -(((16 * t + 18) * L2 : ℕ) : ℝ))) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 4 * C_err * (2 : ℝ) ^ (-(L2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hCerr_nn)
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hnat : 4 * t * L2 + L2 ≤ (16 * t + 18) * L2 := by
            rw [show 4 * t * L2 + L2 = (4 * t + 1) * L2 by ring]
            exact Nat.mul_le_mul_right L2 (by omega)
          have hr : ((4 * t * L2 : ℕ) : ℝ) + (L2 : ℝ) ≤ (((16 * t + 18) * L2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
      _ ≤ 4 * C_err * η_unit := mul_le_mul_of_nonneg_left hδL2_le_unit (mul_nonneg (by norm_num) hCerr_nn)
  have hΔ_le : cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY ≤
      ((100 + 20 * BQ * (3 * CS + 2) : ℕ) : ℝ) * η_unit := by
    unfold cglRoundDelta
    dsimp only [εQ, εW2, εY]
    have hcomb :
        10 * ((H_max * M : ℕ) : ℝ) * δ_T +
        10 * ((S2 : ℝ) ^ t * (R : ℝ) ^ (2 * t) + ((S1 * Q : ℕ) : ℝ) ^ t * ((S1 : ℝ) ^ t + (S2 : ℝ) ^ t)) * δ_L +
        (S1 : ℝ) ^ (t + 1) * (S2 : ℝ) ^ t * δ_Q +
        (3 + (S2 : ℝ) ^ t) * εW1 +
        4 * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit) +
        4 * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit) +
        4 * ((BQ : ℝ) * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)) ≤
        (50 + 4 * (BQ : ℝ) + (12 + 4 * (BQ : ℝ)) * C_err) * η_unit := by
      have h1 : 4 * (BQ : ℝ) * (2 : ℝ) ^ (-(L2 : ℝ)) ≤ 4 * (BQ : ℝ) * η_unit :=
        mul_le_mul_of_nonneg_left hδL2_le_unit (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      linarith [hT_term, hL_term, hQ_term, hW1_term, hδL2_le_unit, h1]
    refine hcomb.trans ?_
    have hcoeff : 50 + 4 * (BQ : ℝ) + (12 + 4 * (BQ : ℝ)) * C_err ≤
        ((100 + 20 * BQ * (3 * CS + 2) : ℕ) : ℝ) := by
      dsimp only [C_err]
      push_cast
      have hBQ1 : (1 : ℝ) ≤ (BQ : ℝ) := by exact_mod_cast hBQ_pos
      have hCS1 : (1 : ℝ) ≤ (CS : ℝ) := by exact_mod_cast hCS_pos
      nlinarith only [hBQ1, hCS1]
    exact mul_le_mul_of_nonneg_right hcoeff hη_nn
  have htot_le : (3 : ℝ) ^ a * (0 + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY) +
      (H_max : ℝ) * δ_T + ((2 ^ m : ℕ) : ℝ) ^ t * δ_L + εF ≤ (K_pref : ℝ) * η_unit := by
    dsimp only [K_pref, εF]
    have h1 : (3 : ℝ) ^ a * (0 + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY) ≤
        (3 : ℝ) ^ a * (((100 + 20 * BQ * (3 * CS + 2) : ℕ) : ℝ) * η_unit) := by
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left hΔ_le (pow_nonneg (by norm_num) _)
    have h2 : (H_max : ℝ) * δ_T + ((2 ^ m : ℕ) : ℝ) ^ t * δ_L + C_err * η_unit ≤
        ((100 * (3 * CS + 2) : ℕ) : ℝ) * η_unit := by
      have hc : 2 + C_err ≤ ((100 * (3 * CS + 2) : ℕ) : ℝ) := by
        dsimp only [C_err]; exact_mod_cast (by omega : 2 + (3 * CS + 2) ≤ 100 * (3 * CS + 2))
      have h3 : (2 + C_err) * η_unit ≤ ((100 * (3 * CS + 2) : ℕ) : ℝ) * η_unit :=
        mul_le_mul_of_nonneg_right hc hη_nn
      linarith [hH_term, hOutL_term, h3]
    push_cast at h1 h2 ⊢
    linarith [h1, h2]
  have hK_le : (K_pref : ℝ) ≤ (2 : ℝ) ^ ((L2 : ℝ) / 20) := by
    have h2 : 20 * Nat.clog 2 (K_pref + 2) ≤ L2 := by
      nlinarith only [hd_big, hd_lt_3CSL2, hCS_pos]
    have h3 : K_pref ≤ 2 ^ Nat.clog 2 (K_pref + 2) :=
      (by omega : K_pref ≤ K_pref + 2).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
    have h4 : (K_pref : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 (K_pref + 2) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast h3
    refine h4.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hr : 20 * ((Nat.clog 2 (K_pref + 2) : ℕ) : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast h2
    linarith
  have hce_le : ((d / c_e : ℕ) : ℝ) ≤ (L2 : ℝ) / 20 := by
    have h1 : 100 * CS * (d / c_e) ≤ d := Nat.mul_div_le d (100 * CS)
    have h2 : 20 * (d / c_e) ≤ L2 := by nlinarith only [h1, hd_lt_3CSL2, hCS_pos]
    have hr : 20 * ((d / c_e : ℕ) : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast h2
    linarith
  calc (3 : ℝ) ^ a * (0 + cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY) +
        (H_max : ℝ) * δ_T + ((2 ^ m : ℕ) : ℝ) ^ t * δ_L + εF
      ≤ (K_pref : ℝ) * η_unit := htot_le
    _ ≤ (2 : ℝ) ^ (-((L2 : ℝ) / 20)) := const_mul_rpow_le_rpow (Nat.cast_nonneg _) hK_le
    _ ≤ (2 : ℝ) ^ (-((d / c_e : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (1 : ℝ) / (2 : ℝ) ^ (d / c_e) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

set_option maxHeartbeats 800000 in
theorem cglCB_exists [CohenPTToolkit] (t a c_y : ℕ) (ha : 1 ≤ a) (hcy : 1 ≤ c_y) :
    ∃ c_out c_e : ℕ, 1 ≤ c_out ∧ 1 ≤ c_e ∧
      ∃ cb : ℕ × ℕ × ℕ × ℕ → ℕ, IsPolyTime cb ∧
        ∀ᶠ d : ℕ in atTop,
          let m := d / c_out
          let m_y := d / c_y
          (∀ x < 2 ^ d, ∀ y < 2 ^ m_y, ∀ adv < 2 ^ a, cb (2 ^ d, x, y, adv) < 2 ^ m) ∧
          ∀ (μ : ℕ → ℝ),
            (∀ x < 2 ^ d, 0 ≤ μ x ∧ (2 : ℝ) ^ (82 * d / 100) * μ x ≤ 1) →
            ∑ x ∈ range (2 ^ d), μ x = 1 →
            ∀ (adv₀ : ℕ) (adv : Fin t → ℕ), adv₀ < 2 ^ a → (∀ j, adv j < 2 ^ a ∧ adv j ≠ adv₀) →
            ∀ (g : Fin t → ℕ → ℕ) (f : Fin t → ℕ → ℕ),
              (∀ j x, x < 2 ^ d → g j x < 2 ^ d) →
              (∀ j y, y < 2 ^ m_y → f j y < 2 ^ m_y) →
              ∑ y ∈ range (2 ^ m_y), ∑ zT : Fin t → Fin (2 ^ m), ∑ z ∈ range (2 ^ m),
                |(∑ x ∈ (range (2 ^ d)).filter (fun x =>
                    cb (2 ^ d, x, y, adv₀) = z ∧ ∀ j, cb (2 ^ d, g j x, f j y, adv j) = (zT j).val), μ x) -
                 (∑ x ∈ (range (2 ^ d)).filter (fun x =>
                    ∀ j, cb (2 ^ d, g j x, f j y, adv j) = (zT j).val), μ x) / (2 : ℝ) ^ m|
              ≤ 2 * (2 : ℝ) ^ m_y / (2 : ℝ) ^ (d / c_e) := by
  classical
  let CS := cglCScale t a c_y
  let c_out := cglCOut t a c_y
  let c_e := cglCErr t a c_y
  refine ⟨c_out, c_e, cglCOut_pos t a c_y, cglCErr_pos t a c_y,
    cglCBFn t a c_y, cglCBFn_isPolyTime t a c_y hcy, ?_⟩
  let G := cglG t
  let BQ := cglBQ t
  let CM := cglCM t
  let CT := cglCT t a
  let CL := cglCL t
  let CD := cglCDrop t a
  let K_pref : ℕ := 3 ^ a * (100 + 20 * BQ * (3 * CS + 2)) + 100 * (3 * CS + 2)
  let D_thr : ℕ := max (1000 * CS) (60 * CS * (Nat.clog 2 (K_pref + 2) + 20))
  filter_upwards [Filter.eventually_ge_atTop D_thr] with d hd_big
  have hCS_pos : 1 ≤ CS := cglCScale_pos t a c_y
  have hG_ge : 40 * (t + 1) ≤ G := cglG_ge t
  have hG_pos : 1 ≤ G := cglG_pos t
  have hBQ_ge : 64 * G ≤ BQ := cglBQ_ge t
  have hBQ_pos : 1 ≤ BQ := by omega
  have hd_ge_1000 : 1000 * CS ≤ d := le_trans (le_max_left _ _) hd_big
  have hd_ge_D0 : 100 * CS ≤ d := by omega
  set m := d / c_out
  set m_y := d / c_y
  refine ⟨?_, ?_⟩
  · intro x _ y _ adv _
    have hlt := cglCBFn_lt t a c_y (2 ^ d, x, y, adv)
    simpa [Nat.size_pow] using hlt
  · intro μ hμ_bd hμ_sum adv₀ adv hadv₀ hadv g f hg hf
    set k2 := cglK2 t a c_y d
    set k1 := k2 + cglKGap t
    set L2 := bfWidth k2
    set L1 := bfWidth k1
    set b2 := 3 * L2 / 4 + 1
    have hL1_eq : L1 = G * L2 := by
      dsimp only [L1, L2, k1, bfWidth, G, cglG]; rw [pow_add]; ring
    have hL2_ub : L2 ≤ d / CS := by
      have hpos : 0 < d / (2 * CS) := Nat.div_pos (by omega) (by omega)
      have h1 : 3 ^ k2 ≤ d / (2 * CS) := Nat.pow_log_le_self 3 hpos.ne'
      dsimp only [L2, bfWidth]
      rw [Nat.le_div_iff_mul_le hCS_pos]
      have hle := Nat.mul_div_le d (2 * CS)
      nlinarith only [h1, hle]
    have hd_lt_3CSL2 : d < 3 * CS * L2 := by
      have h1 : d / (2 * CS) < 3 ^ (k2 + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
      rw [pow_succ] at h1
      have h2 : d < (d / (2 * CS) + 1) * (2 * CS) := by
        have hdm := Nat.div_add_mod d (2 * CS)
        have hm := Nat.mod_lt d (by omega : 0 < 2 * CS)
        nlinarith only [hdm, hm]
      have h3 : d / (2 * CS) + 1 ≤ 3 ^ k2 * 3 := by omega
      have h4 : (d / (2 * CS) + 1) * (2 * CS) ≤ (3 ^ k2 * 3) * (2 * CS) :=
        Nat.mul_le_mul_right _ h3
      have h5 : (3 ^ k2 * 3) * (2 * CS) = 3 * CS * L2 := by dsimp only [L2, bfWidth]; ring
      omega
    have hL2_ge300 : 300 ≤ L2 := by nlinarith only [hd_ge_1000, hd_lt_3CSL2, hCS_pos]
    have hL2_pos : 0 < L2 := by omega
    have hL1_pos : 0 < L1 := by rw [hL1_eq]; exact Nat.mul_pos hG_pos hL2_pos
    have hb2_le_L2 : b2 ≤ L2 := by dsimp only [b2]; omega
    have h3L2_le_4b2 : 3 * L2 ≤ 4 * b2 := by dsimp only [b2]; omega
    have h4b2_le_4L2 : 4 * b2 ≤ 4 * L2 := by dsimp only [b2]; omega
    have h4b2_le_L1 : 4 * b2 ≤ L1 := by
      rw [hL1_eq]
      exact h4b2_le_4L2.trans (Nat.mul_le_mul_right L2 (by omega : 4 ≤ G))
    have h3L1_le_4Gb2 : 3 * L1 ≤ 4 * G * b2 := by
      rw [hL1_eq, show 3 * (G * L2) = G * (3 * L2) by ring, show 4 * G * b2 = G * (4 * b2) by ring]
      exact Nat.mul_le_mul_left G h3L2_le_4b2
    have hm_le_half : 2 * m ≤ L2 := by
      have h1 : 7 * CS * m ≤ d := Nat.mul_div_le d (7 * CS)
      nlinarith only [h1, hd_lt_3CSL2, hCS_pos]
    have hm_le_L2 : m ≤ L2 := by omega
    have hBQ_L2_le_my : BQ * L2 ≤ m_y := by
      have hsc_raw : 4 * BQ * (CD + 10) * c_y ≤ CS := by
        dsimp only [CS, cglCScale, BQ, CD]; omega
      have hBQcy_le : BQ * c_y ≤ CS := by
        have h1 : BQ * 1 ≤ BQ * (4 * (CD + 10)) := Nat.mul_le_mul_left BQ (by omega)
        have h2 : BQ * (4 * (CD + 10)) = 4 * BQ * (CD + 10) := by ring
        exact (Nat.mul_le_mul_right c_y (by omega : BQ ≤ 4 * BQ * (CD + 10))).trans hsc_raw
      have h1 : BQ * L2 * c_y ≤ CS * L2 := by
        rw [mul_right_comm]; exact Nat.mul_le_mul_right L2 hBQcy_le
      have h2 : CS * L2 ≤ d := (Nat.mul_le_mul_left CS hL2_ub).trans (Nat.mul_div_le d CS)
      rw [Nat.le_div_iff_mul_le hcy]; exact h1.trans h2
    have hBQb2_le_my : BQ * b2 ≤ m_y := (Nat.mul_le_mul_left BQ hb2_le_L2).trans hBQ_L2_le_my
    let SrcX := Fin (2 ^ d)
    let SrcY := Fin (2 ^ m_y)
    let SeedS1 := Fin (2 ^ (4 * G * b2))
    let QRest := Fin (2 ^ ((BQ - 4 * G) * b2))
    let SeedS2 := Fin (2 ^ (4 * b2))
    let SeedR := Fin (2 ^ (4 * b2))
    let Out := Fin (2 ^ m)
    have hBQ_split : 4 * G * b2 + (BQ - 4 * G) * b2 = BQ * b2 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : 4 * G ≤ BQ)]
    let qEquiv : Fin (2 ^ (BQ * b2)) ≃ SeedS1 × QRest :=
      finSplitPow2Eq (4 * G * b2) ((BQ - 4 * G) * b2) (BQ * b2) hBQ_split
    have hqEquiv_symm_val : ∀ p : SeedS1 × QRest,
        (qEquiv.symm p).val = p.1.val + p.2.val * 2 ^ (4 * G * b2) := fun _ => rfl
    have hqEquiv_symm_mod : ∀ p : SeedS1 × QRest, (qEquiv.symm p).val % 2 ^ (4 * G * b2) = p.1.val := by
      intro p; rw [hqEquiv_symm_val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    let μX : FinDist SrcX :=
      { prob := fun x => μ x.val
        nonneg := fun x => (hμ_bd x.val x.isLt).1
        sum_eq_one := by
          rw [Fin.sum_univ_eq_sum_range (fun i => μ i) (2 ^ d)]
          exact hμ_sum }
    let μY : FinDist SrcY := FinDist.univUniform
    let ExtW1 : SeedS1 → SrcX → SeedR := fun s1 x =>
      ⟨cglExtW1Nat k1 d b2 s1.val x.val, by unfold cglExtW1Nat; exact gf2TruncExt_lt _ _ _ _ _ _ _⟩
    let ExtQ : SeedR → (SeedS1 × QRest) → SeedS2 := fun r q =>
      ⟨cglExtQNat t k2 b2 r.val (qEquiv.symm q).val, by unfold cglExtQNat; exact gf2MultiBlockExt_lt _ _ _ _ _ _ _⟩
    let ExtW2 : SeedS2 → SrcX → SeedR := fun s2 x =>
      ⟨cglExtW2Nat k2 d b2 s2.val x.val, by unfold cglExtW2Nat; exact gf2MultiBlockExt_lt _ _ _ _ _ _ _⟩
    let ExtY : SeedR → SrcY → (SeedS1 × QRest) := fun r y =>
      qEquiv ⟨cglExtYNat t c_y k2 d b2 r.val y.val, by unfold cglExtYNat; exact gf2MultiBlockExt_lt _ _ _ _ _ _ _⟩
    let ExtFinal : SeedS1 → SrcX → Out := fun s1 x =>
      ⟨cglExtFinalNat k2 d m s1.val x.val, by unfold cglExtFinalNat; exact gf2TruncExt_lt _ _ _ _ _ _ _⟩
    let gFin : Fin t → SrcX → SrcX := fun j x => ⟨g j x.val, hg j x.val x.isLt⟩
    let fFin : Fin t → SrcY → SrcY := fun j y => ⟨f j y.val, hf j y.val y.isLt⟩
    let adv₀B : Fin a → Bool := fun i => adv₀.testBit i.val
    let advB : Fin t → Fin a → Bool := fun j i => (adv j).testBit i.val
    have hadvB : ∀ j : Fin t, advB j ≠ adv₀B := by
      intro j heq
      apply (hadv j).2
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < a
      · exact congrFun heq ⟨i, hi⟩
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hadv j).1 (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hadv₀ (Nat.pow_le_pow_right (by decide) (by omega)))]
    let T₀ : SrcX × SrcY → Unit := fun _ => ()
    have hT₀ : IsRectMap T₀ := ⟨fun _ _ => True, fun _ _ => True, fun _ _ u => by cases u; simp [T₀]⟩
    let sliceQ (y : SrcY) : SeedS1 × QRest :=
      qEquiv ⟨y.val % 2 ^ (BQ * b2), Nat.mod_lt _ (by positivity)⟩
    let q₀ : Unit → SrcY → SeedS1 × QRest := fun _ y => sliceQ y
    let qTamp₀ : Unit → SrcY → Fin t → SeedS1 × QRest := fun _ y j => sliceQ (fFin j y)
    have hQ₀ : FinDist.tvd ((μX.prod μY).map (fun p => (T₀ p, q₀ (T₀ p) p.2)))
        (((μX.prod μY).map T₀).prod FinDist.univUniform) ≤ 0 := by
      have hmap : (μX.prod μY).map (fun p => (T₀ p, q₀ (T₀ p) p.2)) =
          ((μX.prod μY).map T₀).prod (FinDist.univUniform (α := SeedS1 × QRest)) := by
        have hslice : μY.map sliceQ = FinDist.univUniform := by
          have h1 : μY.map (fun y : SrcY => (⟨y.val % 2 ^ (BQ * b2), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (BQ * b2)))) =
              FinDist.univUniform := finDist_univUniform_mod_pow2 (BQ * b2) m_y hBQb2_le_my
          have h2 : μY.map sliceQ =
              (μY.map (fun y : SrcY => (⟨y.val % 2 ^ (BQ * b2), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (BQ * b2))))).map qEquiv := by
            rw [finDist_map_comp]; rfl
          rw [h2, h1, map_univUniform_equiv]
        apply finDist_ext
        funext ⟨u, q⟩
        cases u
        have h1 : ((μX.prod μY).map (fun p => (T₀ p, q₀ (T₀ p) p.2))).prob ((), q) = (μY.map sliceQ).prob q := by
          unfold FinDist.map FinDist.prod
          dsimp only [T₀, q₀]
          rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
          have hswap : (∑ x : SrcX, ∑ y : SrcY, if sliceQ y = q then μX.prob x * μY.prob y else 0) =
              (∑ x : SrcX, μX.prob x) * (∑ y : SrcY, if sliceQ y = q then μY.prob y else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
          simpa [μX.sum_eq_one] using hswap
        have h2 : (((μX.prod μY).map T₀).prod (FinDist.univUniform (α := SeedS1 × QRest))).prob ((), q) =
            (FinDist.univUniform (α := SeedS1 × QRest)).prob q := by
          unfold FinDist.prod FinDist.map
          dsimp only [T₀]
          have hsum1 : (∑ p : SrcX × SrcY, μX.prob p.1 * μY.prob p.2) = 1 := (μX.prod μY).sum_eq_one
          simp [hsum1]
        rw [h1, h2, hslice]
      rw [hmap]; unfold FinDist.tvd; simp
    let kX : ℝ := (82 * d / 100 : ℕ)
    let kY : ℝ := (m_y : ℝ)
    let δ_T : ℝ := (2 : ℝ) ^ (-((CT * L2 : ℕ) : ℝ))
    let δ_L : ℝ := (2 : ℝ) ^ (-((CL * L2 : ℕ) : ℝ))
    let δ_Q : ℝ := (2 : ℝ) ^ (-(((5 * (t + 1) * G + 1) * L2 : ℕ) : ℝ))
    let kX' : ℝ := kX - ((CD * L2 : ℕ) : ℝ)
    let kY' : ℝ := kY - ((CD * L2 : ℕ) : ℝ)
    let kQ' : ℝ := ((BQ * b2 : ℕ) : ℝ) - (((5 * (t + 1) * G + 1) * L2 + 1 : ℕ) : ℝ)
    have hkX : μX.HasMinEntropy kX := by
      intro x
      have h1 := (hμ_bd x.val x.isLt).2
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (82 * d / 100) := by positivity
      have h2 : μ x.val ≤ 1 / (2 : ℝ) ^ (82 * d / 100) := (le_div_iff₀' hpos).mpr h1
      have h3 : (1 : ℝ) / (2 : ℝ) ^ (82 * d / 100) = (2 : ℝ) ^ (-kX) := by
        dsimp only [kX]; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      rwa [← h3]
    have hkY : μY.HasMinEntropy kY := by
      intro y
      unfold μY FinDist.univUniform
      dsimp only [kY]
      rw [Fintype.card_fin, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      push_cast; exact le_rfl
    have hdropX : (2 : ℝ) ^ (-kX) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kX') :=
      rpow_two_drop_le kX _ _ kX' (by dsimp only [kX', CD, cglCDrop]; push_cast; linarith)
    have hdropY : (2 : ℝ) ^ (-kY) / (δ_T * δ_L) ≤ (2 : ℝ) ^ (-kY') :=
      rpow_two_drop_le kY _ _ kY' (by dsimp only [kY', CD, cglCDrop]; push_cast; linarith)
    have hdropQ : (2 : ℝ) / ((Fintype.card (SeedS1 × QRest) : ℝ) * δ_Q) ≤ (2 : ℝ) ^ (-kQ') := by
      have hcardQ_nat : Fintype.card (SeedS1 × QRest) = 2 ^ (BQ * b2) := by
        dsimp only [SeedS1, QRest]
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add, hBQ_split]
      have hcardQ : (Fintype.card (SeedS1 × QRest) : ℝ) = (2 : ℝ) ^ ((BQ * b2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hcardQ_nat
      rw [hcardQ]
      exact two_div_rpow_le _ _ _ (by dsimp only [kQ']; push_cast; linarith)
    let C_err : ℝ := (3 * CS + 2 : ℕ)
    have hCerr_ge1 : (1 : ℝ) ≤ C_err := by
      dsimp only [C_err]; exact_mod_cast (by omega : 1 ≤ 3 * CS + 2)
    have hCerr_nn : 0 ≤ C_err := by linarith
    have hCDL2_le_d100 : CD * L2 ≤ d / 100 := by
      have hsc : 100 * CD ≤ CS := by dsimp only [CS, cglCScale, CD]; omega
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]
      have h1 : CD * L2 * 100 ≤ CS * L2 := by rw [mul_right_comm]; exact Nat.mul_le_mul_right L2 (by omega)
      exact h1.trans ((Nat.mul_le_mul_left CS hL2_ub).trans (Nat.mul_div_le d CS))
    have hL2_le_d100 : L2 ≤ d / 100 := by
      have hsc : 100 ≤ CS := by dsimp only [CS, cglCScale]; omega
      exact hL2_ub.trans (Nat.div_le_div_left hsc (by decide))
    let εW1 : ℝ := C_err * (2 : ℝ) ^ (-(((16 * t + 18) * L2 : ℕ) : ℝ))
    have hExtW1 : IsStrongSeededExt ExtW1 kX' εW1 := by
      have hraw := gf2SingleExt_strong k1 (d / L1) (4 * b2) (4 * G * b2) d
        h3L1_le_4Gb2 h4b2_le_L1 (le_div_add_one_mul d L1 hL1_pos) kX'
      intro μ0 hμ0
      refine (hraw μ0 hμ0).trans ?_
      apply half_sqrt_le_mul_rpow hCerr_nn
      have hL1_ge : (40 * (t + 1) * L2 : ℕ) ≤ L1 := by rw [hL1_eq]; exact Nat.mul_le_mul_right L2 hG_ge
      have hL1_le : L1 ≤ d / 100 := by
        have hsc : 100 * G ≤ CS := by dsimp only [CS, cglCScale, G]; omega
        rw [hL1_eq, Nat.le_div_iff_mul_le (by decide : 0 < 100)]
        have h1 : G * L2 * 100 ≤ CS * L2 := by rw [mul_right_comm]; exact Nat.mul_le_mul_right L2 (by omega)
        exact h1.trans ((Nat.mul_le_mul_left CS hL2_ub).trans (Nat.mul_div_le d CS))
      have hkX'_ge_L1 : (L1 : ℝ) ≤ kX' := by
        dsimp only [kX', kX]
        have h1 : L1 + CD * L2 ≤ 82 * d / 100 := by omega
        have h2 : (L1 : ℝ) + ((CD * L2 : ℕ) : ℝ) ≤ (82 * d / 100 : ℕ) := by exact_mod_cast h1
        linarith
      have hd1_le : ((d / L1 : ℕ) : ℝ) ≤ ((3 * CS : ℕ) : ℝ) := by
        have h1 : d / L1 ≤ 3 * CS := by
          rw [Nat.div_le_iff_le_mul_add_pred hL1_pos]
          have hL2_le_L1 : L2 ≤ L1 := by rw [hL1_eq]; exact Nat.le_mul_of_pos_left L2 hG_pos
          have hmul : 3 * CS * L2 ≤ 3 * CS * L1 := Nat.mul_le_mul_left _ hL2_le_L1
          have hcomm : 3 * CS * L1 = L1 * (3 * CS) := mul_comm _ _
          omega
        exact_mod_cast h1
      have hterm1 : (2 : ℝ) ^ (-kX') ≤ (2 : ℝ) ^ (-(L1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hterm2 : ((d / L1 : ℕ) : ℝ) / (2 : ℝ) ^ L1 ≤ (3 * CS : ℕ) * (2 : ℝ) ^ (-(L1 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        gcongr
      have hsum : (2 : ℝ) ^ (-kX') + ((d / L1 : ℕ) : ℝ) / (2 : ℝ) ^ L1 ≤ C_err * (2 : ℝ) ^ (-(L1 : ℝ)) := by
        have hc : (1 : ℝ) + (3 * CS : ℕ) ≤ C_err := by
          dsimp only [C_err]; exact_mod_cast (by omega : 1 + 3 * CS ≤ 3 * CS + 2)
        have hpos : 0 < (2 : ℝ) ^ (-(L1 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
        nlinarith only [hterm1, hterm2, hc, hpos]
      have hpow_le : (2 : ℝ) ^ (4 * b2) * (2 : ℝ) ^ (-(L1 : ℝ)) ≤
          (2 : ℝ) ^ (-2 * (((16 * t + 18) * L2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hnat : 4 * b2 + 2 * ((16 * t + 18) * L2) ≤ L1 := by
          have : 4 * L2 + 2 * ((16 * t + 18) * L2) = (32 * t + 40) * L2 := by ring
          have : (32 * t + 40) * L2 ≤ 40 * (t + 1) * L2 := Nat.mul_le_mul_right L2 (by omega)
          omega
        have hreal : ((4 * b2 : ℕ) : ℝ) + 2 * (((16 * t + 18) * L2 : ℕ) : ℝ) ≤ (L1 : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc (2 : ℝ) ^ (4 * b2) * ((2 : ℝ) ^ (-kX') + ((d / L1 : ℕ) : ℝ) / (2 : ℝ) ^ L1)
          ≤ (2 : ℝ) ^ (4 * b2) * (C_err * (2 : ℝ) ^ (-(L1 : ℝ))) := by gcongr
        _ = C_err * ((2 : ℝ) ^ (4 * b2) * (2 : ℝ) ^ (-(L1 : ℝ))) := by ring
        _ ≤ C_err ^ 2 * (2 : ℝ) ^ (-2 * (((16 * t + 18) * L2 : ℕ) : ℝ)) := by
            have hCsq : C_err ≤ C_err ^ 2 := by nlinarith only [hCerr_ge1]
            calc C_err * ((2 : ℝ) ^ (4 * b2) * (2 : ℝ) ^ (-(L1 : ℝ)))
                ≤ C_err * (2 : ℝ) ^ (-2 * (((16 * t + 18) * L2 : ℕ) : ℝ)) := by gcongr
              _ ≤ C_err ^ 2 * (2 : ℝ) ^ (-2 * (((16 * t + 18) * L2 : ℕ) : ℝ)) := by gcongr
    let η_unit : ℝ := (2 : ℝ) ^ (-((L2 : ℝ) / 10))
    have hδL2_le_unit : (2 : ℝ) ^ (-(L2 : ℝ)) ≤ η_unit :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hblk_err : ∀ (d_poly : ℕ) (k_blk : ℝ),
        d_poly ≤ 3 * CS → (L2 : ℝ) ≤ k_blk →
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ b2 * ((2 : ℝ) ^ (-k_blk) + (d_poly : ℝ) / (2 : ℝ) ^ L2)) ≤
        C_err * η_unit := by
      intro d_poly k_blk hdp hkblk
      apply half_sqrt_le_mul_rpow hCerr_nn
      have h1 : (2 : ℝ) ^ (-k_blk) ≤ (2 : ℝ) ^ (-(L2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (d_poly : ℝ) / (2 : ℝ) ^ L2 ≤ (3 * CS : ℕ) * (2 : ℝ) ^ (-(L2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        have : (d_poly : ℝ) ≤ (3 * CS : ℕ) := by exact_mod_cast hdp
        gcongr
      have hsum : (2 : ℝ) ^ (-k_blk) + (d_poly : ℝ) / (2 : ℝ) ^ L2 ≤ C_err * (2 : ℝ) ^ (-(L2 : ℝ)) := by
        have hc : (1 : ℝ) + (3 * CS : ℕ) ≤ C_err := by
          dsimp only [C_err]; exact_mod_cast (by omega : 1 + 3 * CS ≤ 3 * CS + 2)
        have hpos : 0 < (2 : ℝ) ^ (-(L2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
        nlinarith only [h1, h2, hc, hpos]
      have hpow_le : (2 : ℝ) ^ b2 * (2 : ℝ) ^ (-(L2 : ℝ)) ≤ (2 : ℝ) ^ (-2 * ((L2 : ℝ) / 10)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hnat : 5 * b2 ≤ 4 * L2 := by dsimp only [b2]; omega
        have hreal : 5 * (b2 : ℝ) ≤ 4 * (L2 : ℝ) := by exact_mod_cast hnat
        linarith
      calc (2 : ℝ) ^ b2 * ((2 : ℝ) ^ (-k_blk) + (d_poly : ℝ) / (2 : ℝ) ^ L2)
          ≤ (2 : ℝ) ^ b2 * (C_err * (2 : ℝ) ^ (-(L2 : ℝ))) := by gcongr
        _ = C_err * ((2 : ℝ) ^ b2 * (2 : ℝ) ^ (-(L2 : ℝ))) := by ring
        _ ≤ C_err ^ 2 * (2 : ℝ) ^ (-2 * ((L2 : ℝ) / 10)) := by
            have hCsq : C_err ≤ C_err ^ 2 := by nlinarith only [hCerr_ge1]
            calc C_err * ((2 : ℝ) ^ b2 * (2 : ℝ) ^ (-(L2 : ℝ)))
                ≤ C_err * (2 : ℝ) ^ (-2 * ((L2 : ℝ) / 10)) := by gcongr
              _ ≤ C_err ^ 2 * (2 : ℝ) ^ (-2 * ((L2 : ℝ) / 10)) := by gcongr
    let εQ : ℝ := 4 * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
    have hExtQ : IsStrongSeededExt ExtQ kQ' εQ := by
      set blkQ := 8 * (t + 2) * G * b2
      have h4blkQ : 4 * blkQ = BQ * b2 := by dsimp only [blkQ, BQ, cglBQ]; ring
      have hdrop_Qblk : (2 : ℝ) ^ (-kQ') * ((2 : ℝ) ^ blkQ) ^ (4 - 1) / (2 : ℝ) ^ (-(L2 : ℝ)) ≤
          (2 : ℝ) ^ (-(L2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hnat : (5 * (t + 1) * G + 1) * L2 + 1 + 2 * L2 ≤ blkQ := by
          have h1 : 4 * blkQ = 32 * (t + 2) * G * b2 := by dsimp only [blkQ]; ring
          have h3 : 24 * (t + 2) * G * L2 ≤ 4 * blkQ := by
            have : 24 * (t + 2) * G * L2 = 8 * (t + 2) * G * (3 * L2) := by ring
            rw [this, h1]
            have : 32 * (t + 2) * G * b2 = 8 * (t + 2) * G * (4 * b2) := by ring
            rw [this]; exact Nat.mul_le_mul_left _ h3L2_le_4b2
          have h4 : 6 * (t + 2) * G * L2 ≤ blkQ := by
            have h4eq : 24 * (t + 2) * G * L2 = 4 * (6 * (t + 2) * G * L2) := by ring
            omega
          have h5 : (5 * (t + 1) * G + 4) * L2 ≤ 6 * (t + 2) * G * L2 := by
            apply Nat.mul_le_mul_right L2
            have h4G : 4 ≤ 4 * G := Nat.le_mul_of_pos_right 4 hG_pos
            have h5G : 5 * (t + 1) * G + 4 * G ≤ 6 * (t + 2) * G := by
              have : 5 * (t + 1) + 4 ≤ 6 * (t + 2) := by omega
              have hmul := Nat.mul_le_mul_right G this
              linarith [add_mul (5 * (t + 1)) 4 G]
            omega
          have h6 : (5 * (t + 1) * G + 1) * L2 + 1 + 2 * L2 ≤ (5 * (t + 1) * G + 4) * L2 := by
            have heq : (5 * (t + 1) * G + 4) * L2 = (5 * (t + 1) * G + 1) * L2 + 3 * L2 := by ring
            omega
          omega
        have hreal : (((5 * (t + 1) * G + 1) * L2 + 1 : ℕ) : ℝ) + 2 * (L2 : ℝ) ≤ (blkQ : ℝ) := by
          exact_mod_cast hnat
        have h4b : ((BQ * b2 : ℕ) : ℝ) = 4 * (blkQ : ℝ) := by exact_mod_cast h4blkQ.symm
        dsimp only [kQ']
        rw [show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num]
        linarith
      have hmb := gf2MultiBlockExt_strong k2 (blkQ / L2) b2 blkQ 4 (4 * b2) (BQ * b2)
        h3L2_le_4b2 hb2_le_L2 (le_div_add_one_mul blkQ L2 hL2_pos)
        (by omega) kQ' (L2 : ℝ) ((2 : ℝ) ^ (-(L2 : ℝ))) (by positivity) hdrop_Qblk
      have hemb := isStrongSeededExt_embed_src (fun q : SeedS1 × QRest => qEquiv.symm q)
        qEquiv.symm.injective _ kQ' _ hmb
      intro μ0 hμ0
      refine (hemb μ0 hμ0).trans ?_
      have hdp : blkQ / L2 ≤ 3 * CS := by
        have h1 : blkQ ≤ BQ * L2 := by
          have : blkQ ≤ 4 * blkQ := by omega
          have : BQ * b2 ≤ BQ * L2 := Nat.mul_le_mul_left BQ hb2_le_L2
          omega
        have h2 : blkQ / L2 ≤ BQ := (Nat.div_le_div_right h1).trans (by rw [Nat.mul_div_cancel _ hL2_pos])
        have h3 : BQ ≤ CS := by
          have h1' : BQ ≤ 4 * BQ * (CD + 10) * c_y := by
            have ha1 : 1 ≤ 4 * (CD + 10) * c_y := Nat.mul_pos (by omega) hcy
            have hmul := Nat.mul_le_mul_left BQ ha1
            linarith [mul_assoc BQ (4 * (CD + 10)) c_y, mul_comm BQ 4]
          dsimp only [CS, cglCScale]; exact h1'.trans (Nat.le_add_right _ _)
        omega
      have hle := hblk_err (blkQ / L2) (L2 : ℝ) hdp le_rfl
      dsimp only [εQ]
      simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (by norm_num : (0 : ℝ) ≤ 4)
    let εW2 : ℝ := 4 * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
    have hExtW2 : IsStrongSeededExt ExtW2 kX' εW2 := by
      set blkX := (d + 3) / 4
      have hdrop_Xblk : (2 : ℝ) ^ (-kX') * ((2 : ℝ) ^ blkX) ^ (4 - 1) / (2 : ℝ) ^ (-(L2 : ℝ)) ≤
          (2 : ℝ) ^ (-(L2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hnat : 3 * blkX + CD * L2 + 2 * L2 ≤ 82 * d / 100 := by dsimp only [blkX]; omega
        have hreal : 3 * (blkX : ℝ) + ((CD * L2 : ℕ) : ℝ) + 2 * (L2 : ℝ) ≤ (82 * d / 100 : ℕ) := by
          exact_mod_cast hnat
        dsimp only [kX', kX]
        rw [show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num]
        linarith
      have hmb := gf2MultiBlockExt_strong k2 (blkX / L2) b2 blkX 4 (4 * b2) d
        h3L2_le_4b2 hb2_le_L2 (le_div_add_one_mul blkX L2 hL2_pos)
        (by dsimp only [blkX]; omega) kX' (L2 : ℝ) ((2 : ℝ) ^ (-(L2 : ℝ))) (by positivity) hdrop_Xblk
      intro μ0 hμ0
      refine (hmb μ0 hμ0).trans ?_
      have hdp : blkX / L2 ≤ 3 * CS := by
        have h1 : blkX ≤ d := by dsimp only [blkX]; omega
        have h2 : blkX / L2 ≤ d / L2 := Nat.div_le_div_right h1
        have h3 : d / L2 ≤ 3 * CS := by
          rw [Nat.div_le_iff_le_mul_add_pred hL2_pos]
          have : 3 * CS * L2 = L2 * (3 * CS) := mul_comm _ _
          omega
        omega
      have hle := hblk_err (blkX / L2) (L2 : ℝ) hdp le_rfl
      dsimp only [εW2]
      simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (by norm_num : (0 : ℝ) ≤ 4)
    let εY : ℝ := (BQ : ℝ) * ((2 : ℝ) ^ (-(L2 : ℝ)) + C_err * η_unit)
    have hExtY : IsStrongSeededExt ExtY kY' εY := by
      set blkY := (m_y + BQ - 1) / BQ
      have hdrop_Yblk : (2 : ℝ) ^ (-kY') * ((2 : ℝ) ^ blkY) ^ (BQ - 1) / (2 : ℝ) ^ (-(L2 : ℝ)) ≤
          (2 : ℝ) ^ (-(L2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hsc : 4 * BQ * (CD + 10) * c_y ≤ CS := by dsimp only [CS, cglCScale, BQ, CD]; omega
        have hmul_my : 4 * BQ * (CD + 10) * L2 ≤ m_y := by
          rw [Nat.le_div_iff_mul_le hcy]
          have h1 : 4 * BQ * (CD + 10) * L2 * c_y ≤ CS * L2 := by
            rw [mul_right_comm]; exact Nat.mul_le_mul_right L2 hsc
          exact h1.trans ((Nat.mul_le_mul_left CS hL2_ub).trans (Nat.mul_div_le d CS))
        have hblkY_le : BQ * blkY ≤ m_y + BQ - 1 := Nat.mul_div_le (m_y + BQ - 1) BQ
        have hblkY_ge : 4 * (CD + 10) * L2 ≤ blkY := by
          dsimp only [blkY]
          rw [Nat.le_div_iff_mul_le hBQ_pos]
          have heq : 4 * (CD + 10) * L2 * BQ = 4 * BQ * (CD + 10) * L2 := by ring
          omega
        have hnat : (BQ - 1) * blkY + CD * L2 + 2 * L2 ≤ m_y := by
          have h1 : BQ * blkY = (BQ - 1) * blkY + blkY := by
            have : BQ = (BQ - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          have hBQ_le_CD : BQ ≤ CD := by
            have h1' : BQ ≤ (BQ + 8) * (10 * (t + 1)) := by
              have hpos1 : 1 ≤ 10 * (t + 1) := by omega
              exact (by omega : BQ ≤ BQ + 8).trans (Nat.le_mul_of_pos_right _ hpos1)
            have h2' : (BQ + 8) * (10 * (t + 1)) = CM := by dsimp only [CM, cglCM, BQ]; ring
            have h3' : CM ≤ (a + 1) * CM := Nat.le_mul_of_pos_left CM (by omega)
            dsimp only [CM] at h2' h3'
            dsimp only [CD, cglCDrop, cglCT]; omega
          have hgap : BQ + CD * L2 + 2 * L2 ≤ 4 * (CD + 10) * L2 := by
            have hBQ_L2 : BQ ≤ CD * L2 := hBQ_le_CD.trans (Nat.le_mul_of_pos_right CD hL2_pos)
            have heq : 4 * (CD + 10) * L2 = 4 * (CD * L2) + 40 * L2 := by ring
            omega
          omega
        have hreal : ((BQ - 1 : ℕ) : ℝ) * (blkY : ℝ) + ((CD * L2 : ℕ) : ℝ) + 2 * (L2 : ℝ) ≤ (m_y : ℝ) := by
          exact_mod_cast hnat
        dsimp only [kY', kY]; linarith
      have hmb := gf2MultiBlockExt_strong k2 (blkY / L2) b2 blkY BQ (4 * b2) m_y
        h3L2_le_4b2 hb2_le_L2 (le_div_add_one_mul blkY L2 hL2_pos)
        (by
          have hdm := Nat.div_add_mod (m_y + BQ - 1) BQ
          have hm := Nat.mod_lt (m_y + BQ - 1) hBQ_pos
          dsimp only [blkY]; omega)
        kY' (L2 : ℝ) ((2 : ℝ) ^ (-(L2 : ℝ))) (by positivity) hdrop_Yblk
      have heq := isStrongSeededExt_equiv_out qEquiv _ kY' _ hmb
      intro μ0 hμ0
      refine (heq μ0 hμ0).trans ?_
      have hdp : blkY / L2 ≤ 3 * CS := by
        have h1 : blkY ≤ m_y + 1 := by
          dsimp only [blkY]
          rw [Nat.div_le_iff_le_mul_add_pred hBQ_pos]
          have hmul : 1 * (m_y + 1) ≤ BQ * (m_y + 1) := Nat.mul_le_mul_right _ hBQ_pos
          omega
        have h2 : m_y ≤ d := Nat.div_le_self d c_y
        have h3 : (d + 1) / L2 ≤ 3 * CS := by
          rw [Nat.div_le_iff_le_mul_add_pred hL2_pos]
          have : 3 * CS * L2 = L2 * (3 * CS) := mul_comm _ _
          omega
        exact (Nat.div_le_div_right (by omega : blkY ≤ d + 1)).trans h3
      have hle := hblk_err (blkY / L2) (L2 : ℝ) hdp le_rfl
      dsimp only [εY]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (by positivity)
    let εF : ℝ := C_err * η_unit
    have hExtF : IsStrongSeededExt ExtFinal kX' εF := by
      have hraw := gf2SingleExt_strong k2 (d / L2) m (4 * G * b2) d
        (h3L2_le_4b2.trans (by
          rw [show 4 * G * b2 = G * (4 * b2) by ring]
          exact Nat.le_mul_of_pos_left _ hG_pos))
        hm_le_L2 (le_div_add_one_mul d L2 hL2_pos) kX'
      intro μ0 hμ0
      refine (hraw μ0 hμ0).trans ?_
      have hdp : d / L2 ≤ 3 * CS := by
        rw [Nat.div_le_iff_le_mul_add_pred hL2_pos]
        have : 3 * CS * L2 = L2 * (3 * CS) := mul_comm _ _
        omega
      have hkX'_ge_L2 : (L2 : ℝ) ≤ kX' := by
        have hnat : L2 + CD * L2 ≤ 82 * d / 100 := by omega
        have hreal : (L2 : ℝ) + ((CD * L2 : ℕ) : ℝ) ≤ (82 * d / 100 : ℕ) := by exact_mod_cast hnat
        dsimp only [kX', kX]; linarith
      have hm_le_b2 : m ≤ b2 := by dsimp only [b2]; omega
      calc (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ m * ((2 : ℝ) ^ (-kX') + ((d / L2 : ℕ) : ℝ) / (2 : ℝ) ^ L2))
          ≤ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ b2 * ((2 : ℝ) ^ (-kX') + ((d / L2 : ℕ) : ℝ) / (2 : ℝ) ^ L2)) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_le_b2)
                (add_nonneg (Real.rpow_nonneg (by norm_num) _)
                  (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)))))
              (by norm_num)
        _ ≤ C_err * η_unit := hblk_err (d / L2) kX' hdp hkX'_ge_L2
    have hδT_pos : 0 < δ_T := Real.rpow_pos_of_pos (by norm_num) _
    have hδL_pos : 0 < δ_L := Real.rpow_pos_of_pos (by norm_num) _
    have hδQ_pos : 0 < δ_Q := Real.rpow_pos_of_pos (by norm_num) _
    have hη_nn : 0 ≤ η_unit := Real.rpow_nonneg (by norm_num) _
    have hεW1_nn : 0 ≤ εW1 := mul_nonneg hCerr_nn (Real.rpow_nonneg (by norm_num) _)
    have hεQ_nn : 0 ≤ εQ := mul_nonneg (by norm_num) (add_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg hCerr_nn hη_nn))
    have hεW2_nn : 0 ≤ εW2 := hεQ_nn
    have hεY_nn : 0 ≤ εY := mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg hCerr_nn hη_nn))
    have hεF_nn : 0 ≤ εF := mul_nonneg hCerr_nn hη_nn
    have hCGL := cgl_iter_strong_tvd μX μY ExtW1 ExtQ ExtW2 ExtY ExtFinal gFin fFin adv₀B advB hadvB
      T₀ hT₀ q₀ qTamp₀ kX kX' kY kY' kQ' δ_T δ_L δ_Q εW1 εQ εW2 εY εF 0
      hkX hkY hδT_pos hδL_pos hδQ_pos
      hεW1_nn hεQ_nn hεW2_nn hεY_nn hεF_nn le_rfl
      hdropX hdropY hdropQ hExtW1 hExtQ hExtW2 hExtY hExtF hQ₀
    have hiter_eq : ∀ (x : SrcX) (y : SrcY) (advN : ℕ) (q : SeedS1 × QRest) (r : ℕ),
        (qEquiv.symm (cglIter2 ExtW1 ExtQ ExtW2 ExtY x y (fun i : Fin r => advN.testBit i.val) q)).val =
        cglIterNat t c_y k1 k2 d b2 x.val y.val advN r (qEquiv.symm q).val := by
      intro x y advN q r
      induction r with
      | zero => rfl
      | succ r ih =>
        dsimp only [cglIter2, cglIterNat, cglFullStep2, cglFullStepNat]
        have hhalf : ∀ (b : Bool) (u : SeedS1 × QRest),
            (qEquiv.symm (cglHalfStep2 ExtW1 ExtQ ExtW2 ExtY x y b u)).val =
            cglHalfStepNat t c_y k1 k2 d b2 x.val y.val b (qEquiv.symm u).val := by
          intro b u
          dsimp only [cglHalfStep2, cglHalfStepNat, ExtY, ExtW2, ExtQ, ExtW1]
          rw [Equiv.symm_apply_apply]
          have hs1_eq : (qEquiv.symm u).val % 2 ^ (4 * cglG t * b2) = u.1.val := hqEquiv_symm_mod u
          rw [hs1_eq]
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
        rw [hhalf, hhalf, ih]
    have hcb_eq : ∀ (x : SrcX) (y : SrcY) (advN : ℕ),
        (ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY x y (fun i : Fin a => advN.testBit i.val) (sliceQ y)).1 x).val =
        cglCBFn t a c_y (2 ^ d, x.val, y.val, advN) := by
      intro x y advN
      unfold cglCBFn
      have hsz : (2 ^ d).size - 1 = d := by simp [Nat.size_pow]
      have hnot : ¬ (d < 100 * cglCScale t a c_y) := not_lt.mpr hd_ge_D0
      simp only [hsz, hnot, ↓reduceIte]
      dsimp only [ExtFinal]
      have hmod_a :
          (qEquiv.symm (cglIter2 ExtW1 ExtQ ExtW2 ExtY x y (fun i : Fin a => advN.testBit i.val) (sliceQ y))).val %
            2 ^ (4 * cglG t * b2) =
          (cglIter2 ExtW1 ExtQ ExtW2 ExtY x y (fun i : Fin a => advN.testBit i.val) (sliceQ y)).1.val :=
        hqEquiv_symm_mod _
      rw [← hmod_a, hiter_eq]
      dsimp only [sliceQ]
      rw [Equiv.symm_apply_apply]
    have hRHS_le :
        let S1 := Fintype.card SeedS1
        let Q := Fintype.card QRest
        let S2 := Fintype.card SeedS2
        let R := Fintype.card SeedR
        let H_max := Fintype.card Unit * cglRoundHistFactor S1 Q S2 R t ^ a
        let Δ := cglRoundDelta S1 Q S2 R t H_max δ_T δ_L δ_Q εW1 εQ εW2 εY
        (3 : ℝ) ^ a * (0 + Δ) + (H_max : ℝ) * δ_T + (Fintype.card Out : ℝ) ^ t * δ_L + εF ≤
        (1 : ℝ) / (2 : ℝ) ^ (d / c_e) := by
      dsimp only
      simp only [SeedS1, QRest, SeedS2, SeedR, Out, Fintype.card_fin, Fintype.card_unit]
      exact cglCB_rhs_le t a c_y d L2 b2 m hL2_pos hb2_le_L2 hm_le_L2 hd_lt_3CSL2
        (le_trans (le_max_right _ _) hd_big)
    have hTVD :
        let zHon (p : SrcX × SrcY) : Out :=
          ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 adv₀B (q₀ (T₀ p) p.2)).1 p.1
        let zTamp (p : SrcX × SrcY) : Fin t → Out :=
          fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j p.1) (fFin j p.2) (advB j) (qTamp₀ (T₀ p) p.2 j)).1 (gFin j p.1)
        FinDist.tvd
          ((μX.prod μY).map (fun p => ((p.2, zTamp p), zHon p)))
          (((μX.prod μY).map (fun p => (p.2, zTamp p))).prod FinDist.univUniform) ≤
        (1 : ℝ) / (2 : ℝ) ^ (d / c_e) :=
      hCGL.trans hRHS_le
    dsimp only at hTVD
    unfold FinDist.tvd at hTVD
    rw [Fintype.sum_prod_type] at hTVD
    simp_rw [Fintype.sum_prod_type] at hTVD
    have h2my_pos : (0 : ℝ) < (2 : ℝ) ^ m_y := pow_pos (by norm_num) _
    have hsum_eq :
        (∑ y : SrcY, ∑ zT : Fin t → Out, ∑ z : Out,
          |((μX.prod μY).map (fun p =>
              ((p.2, fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j p.1) (fFin j p.2) (advB j) (qTamp₀ (T₀ p) p.2 j)).1 (gFin j p.1)),
               ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 adv₀B (q₀ (T₀ p) p.2)).1 p.1))).prob ((y, zT), z) -
           (((μX.prod μY).map (fun p =>
              (p.2, fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j p.1) (fFin j p.2) (advB j) (qTamp₀ (T₀ p) p.2 j)).1 (gFin j p.1)))).prod
             (FinDist.univUniform (α := Out))).prob ((y, zT), z)|) =
        ((1 : ℝ) / (2 : ℝ) ^ m_y) *
        ∑ y ∈ range (2 ^ m_y), ∑ zT : Fin t → Fin (2 ^ m), ∑ z ∈ range (2 ^ m),
          |(∑ x ∈ (range (2 ^ d)).filter (fun x =>
              cglCBFn t a c_y (2 ^ d, x, y, adv₀) = z ∧
              ∀ j, cglCBFn t a c_y (2 ^ d, g j x, f j y, adv j) = (zT j).val), μ x) -
           (∑ x ∈ (range (2 ^ d)).filter (fun x =>
              ∀ j, cglCBFn t a c_y (2 ^ d, g j x, f j y, adv j) = (zT j).val), μ x) / (2 : ℝ) ^ m| := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun zT _ => ?_)
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      have hp1 : ((μX.prod μY).map (fun p =>
          ((p.2, fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j p.1) (fFin j p.2) (advB j) (qTamp₀ (T₀ p) p.2 j)).1 (gFin j p.1)),
           ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY p.1 p.2 adv₀B (q₀ (T₀ p) p.2)).1 p.1))).prob ((y, zT), z) =
          ((1 : ℝ) / (2 : ℝ) ^ m_y) *
          ∑ x ∈ (range (2 ^ d)).filter (fun x =>
            cglCBFn t a c_y (2 ^ d, x, y.val, adv₀) = z.val ∧
            ∀ j, cglCBFn t a c_y (2 ^ d, g j x, f j y.val, adv j) = (zT j).val), μ x := by
        unfold FinDist.map FinDist.prod μY FinDist.univUniform; dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range,
            Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single y]
        · have hcond_iff :
              (((y, fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j x) (fFin j y) (advB j) (qTamp₀ (T₀ (x, y)) y j)).1 (gFin j x)),
                ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY x y adv₀B (q₀ (T₀ (x, y)) y)).1 x) = ((y, zT), z)) ↔
              (cglCBFn t a c_y (2 ^ d, x.val, y.val, adv₀) = z.val ∧
               ∀ j, cglCBFn t a c_y (2 ^ d, g j x.val, f j y.val, adv j) = (zT j).val) := by
            constructor
            · intro h
              have hhon : ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY x y adv₀B (q₀ (T₀ (x, y)) y)).1 x = z :=
                congrArg Prod.snd h
              have htamp : (fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j x) (fFin j y) (advB j) (qTamp₀ (T₀ (x, y)) y j)).1 (gFin j x)) = zT :=
                congrArg (fun u => u.1.2) h
              refine ⟨?_, ?_⟩
              · rw [← hcb_eq x y adv₀, congrArg Fin.val hhon]
              · intro j
                have hj := congrFun htamp j
                rw [← hcb_eq (gFin j x) (fFin j y) (adv j), congrArg Fin.val hj]
            · rintro ⟨hhon, htamp⟩
              refine Prod.ext (Prod.ext rfl ?_) ?_
              · funext j; apply Fin.ext
                rw [hcb_eq (gFin j x) (fFin j y) (adv j)]; exact htamp j
              · apply Fin.ext
                rw [hcb_eq x y adv₀]; exact hhon
          simp only [SrcY, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          by_cases hc : cglCBFn t a c_y (2 ^ d, x.val, y.val, adv₀) = z.val ∧
              ∀ j, cglCBFn t a c_y (2 ^ d, g j x.val, f j y.val, adv j) = (zT j).val
          · rw [if_pos (hcond_iff.mpr hc), if_pos hc]; dsimp only [μX]; ring
          · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc, mul_zero]
        · intro y' _ hy'
          exact if_neg (fun h => hy' (congrArg (fun u => u.1.1) h))
        · intro hm; exact absurd (Finset.mem_univ y) hm
      have hp2 : (((μX.prod μY).map (fun p =>
          (p.2, fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j p.1) (fFin j p.2) (advB j) (qTamp₀ (T₀ p) p.2 j)).1 (gFin j p.1)))).prod
          (FinDist.univUniform (α := Out))).prob ((y, zT), z) =
          ((1 : ℝ) / (2 : ℝ) ^ m_y) *
          ((∑ x ∈ (range (2 ^ d)).filter (fun x =>
            ∀ j, cglCBFn t a c_y (2 ^ d, g j x, f j y.val, adv j) = (zT j).val), μ x) / (2 : ℝ) ^ m) := by
        unfold FinDist.prod FinDist.map μY FinDist.univUniform; dsimp only
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
        have hinner :
            (∑ x : SrcX, ∑ y' : SrcY,
              if (y', fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j x) (fFin j y') (advB j) (qTamp₀ (T₀ (x, y')) y' j)).1 (gFin j x)) = (y, zT)
              then μX.prob x * (1 / (Fintype.card SrcY : ℝ)) else 0) =
            ((1 : ℝ) / (2 : ℝ) ^ m_y) *
            ∑ x : SrcX, if ∀ j, cglCBFn t a c_y (2 ^ d, g j x.val, f j y.val, adv j) = (zT j).val then μ x.val else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single y]
          · have hcond_iff :
                ((y, fun j => ExtFinal (cglIter2 ExtW1 ExtQ ExtW2 ExtY (gFin j x) (fFin j y) (advB j) (qTamp₀ (T₀ (x, y)) y j)).1 (gFin j x)) = (y, zT)) ↔
                (∀ j, cglCBFn t a c_y (2 ^ d, g j x.val, f j y.val, adv j) = (zT j).val) := by
              constructor
              · intro h j
                have hj := congrFun (congrArg Prod.snd h) j
                rw [← hcb_eq (gFin j x) (fFin j y) (adv j), congrArg Fin.val hj]
              · intro htamp
                refine Prod.ext rfl ?_
                funext j; apply Fin.ext
                rw [hcb_eq (gFin j x) (fFin j y) (adv j)]; exact htamp j
            simp only [SrcY, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
            by_cases hc : ∀ j, cglCBFn t a c_y (2 ^ d, g j x.val, f j y.val, adv j) = (zT j).val
            · rw [if_pos (hcond_iff.mpr hc), if_pos hc]; dsimp only [μX]; ring
            · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc, mul_zero]
          · intro y' _ hy'
            exact if_neg (fun h => hy' (congrArg Prod.fst h))
          · intro hm; exact absurd (Finset.mem_univ y) hm
        rw [hinner]
        simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        ring
      rw [hp1, hp2, ← mul_sub, abs_mul, abs_of_pos (div_pos one_pos h2my_pos)]
    rw [hsum_eq] at hTVD
    have hmul := mul_le_mul_of_nonneg_left hTVD (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt h2my_pos))
    have hcancel : ∀ S : ℝ, 2 * (2 : ℝ) ^ m_y * ((1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ m_y * S)) = S := by
      intro S
      rw [show 2 * (2 : ℝ) ^ m_y * ((1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ m_y * S)) =
            ((2 : ℝ) ^ m_y * ((1 : ℝ) / (2 : ℝ) ^ m_y)) * S by ring,
          mul_one_div_cancel h2my_pos.ne', one_mul]
    rw [hcancel] at hmul
    exact hmul.trans (by rw [mul_one_div])

end ConcreteSecurity

end LeafDCGLConcrete


end Mod_CGLConcrete

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  fun htk => by
    haveI : CohenPTToolkit := ⟨htk⟩
    exact LeafDCGLConcrete.cglCB_exists
