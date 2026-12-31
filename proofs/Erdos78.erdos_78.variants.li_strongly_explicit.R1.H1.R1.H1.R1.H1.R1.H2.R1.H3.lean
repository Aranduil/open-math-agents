import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Leaf C `H3`: `nmExt → snmExt` Given Toolkit & PV Condenser
-/

section
class CohenPTToolkit : Prop where
  tk : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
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
def gf2IP4 (k x y : ℕ) : ℕ :=
  let L := bfWidth k
  let t0 := gf2Mul k (x % 2 ^ L) (y % 2 ^ L)
  let t1 := gf2Mul k ((x / 2 ^ L) % 2 ^ L) ((y / 2 ^ L) % 2 ^ L)
  let t2 := gf2Mul k ((x / 2 ^ (2 * L)) % 2 ^ L) ((y / 2 ^ (2 * L)) % 2 ^ L)
  let t3 := gf2Mul k ((x / 2 ^ (3 * L)) % 2 ^ L) ((y / 2 ^ (3 * L)) % 2 ^ L)
  gf2Add L (gf2Add L t0 t1) (gf2Add L t2 t3)
lemma gf2IP4_lt (k x y : ℕ) : gf2IP4 k x y < 2 ^ bfWidth k :=
  gf2Add_lt _ _ _
lemma binFieldOfNat_gf2IP4 (k x y : ℕ) :
    binFieldOfNat k (gf2IP4 k x y) =
      ∑ i : Fin 4,
        binFieldOfNat k ((x / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) *
        binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) := by
  unfold gf2IP4
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    zero_mul, one_mul, pow_zero, Nat.div_one]
  simp only [binFieldOfNat_gf2Add, binFieldOfNat_gf2Mul]
  ring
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
lemma binField_add_self (k : ℕ) (z : BinField k) : z + z = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_add]
  have hp : p + p = 0 := by
    ext i
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    generalize p.coeff i = c
    fin_cases c <;> decide
  rw [hp, map_zero]
noncomputable def bfChar (k : ℕ) (z : BinField k) : ℝ :=
  if (bitsToBinFieldEquiv k).symm z ⟨0, bfWidth_pos k⟩ = 0 then 1 else -1

end LeafA
end

section
open scoped BigOperators
open Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16
namespace LeafA
variable [CohenPTToolkit]
section GenericRuns
variable {X A : Type} [BitstringEncoding A] {e : X → A}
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
lemma runs_gf2IP4 {k x y : X → ℕ}
    (hk : Runs e k) (hx : Runs e x) (hy : Runs e y)
    (h3L_le : ∀ s, 3 * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2IP4 (k s) (x s) (y s)) := by
  have hL_le : ∀ s, bfWidth (k s) ≤ len (e s) := fun s => by have := h3L_le s; omega
  have h2L_le : ∀ s, 2 * bfWidth (k s) ≤ len (e s) := fun s => by have := h3L_le s; omega
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun s => 2 ^ bfWidth (k s)) := Runs.two hL hL_le hlen1
  have h2_2L : Runs e (fun s => 2 ^ (2 * bfWidth (k s))) := Runs.two ((Runs.const 2).mul hL) h2L_le hlen1
  have h2_3L : Runs e (fun s => 2 ^ (3 * bfWidth (k s))) := Runs.two ((Runs.const 3).mul hL) h3L_le hlen1
  have ht0 := runs_gf2Mul hk (hx.mod h2L) (hy.mod h2L) hL_le hlen2
  have ht1 := runs_gf2Mul hk ((hx.div h2L).mod h2L) ((hy.div h2L).mod h2L) hL_le hlen2
  have ht2 := runs_gf2Mul hk ((hx.div h2_2L).mod h2L) ((hy.div h2_2L).mod h2L) hL_le hlen2
  have ht3 := runs_gf2Mul hk ((hx.div h2_3L).mod h2L) ((hy.div h2_3L).mod h2L) hL_le hlen2
  have ha01 := runs_gf2Add hL ht0 ht1 hL_le hlen1
  have ha23 := runs_gf2Add hL ht2 ht3 hL_le hlen1
  exact (runs_gf2Add hL ha01 ha23 hL_le hlen1).eqv (fun s => by rfl)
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

section
class PVOracle where
  pv : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ → ℕ
  pv_pt : ComplexityTheory.IsPolyTime pv
  pv_lt : ∀ k r b m x s u, pv ((k, r, b), (m, x, s), u) < 2 ^ (m * (2 * 3 ^ k))
  pv_flat : ∀ k r b m w u, let W := 2 * 3 ^ k; let q := 3 ^ r
    1 ≤ m → b ≤ W → W ≤ m * b → w ≤ q * W → q * W + m * W + 2 * W ≤ u.size →
    ∀ A : Finset ℕ, (∀ a ∈ A, a < 2 ^ w) → 1 ≤ A.card →
      let M := 2 ^ (m * b - W)
      ∑ s ∈ Finset.range (2 ^ W), ∑ z ∈ Finset.range (2 ^ (m * W)),
        (M * (A.filter fun x => pv ((k, r, b), (m, x, s), u) = z).card - A.card)
      ≤ 2 * (2 ^ (m * b) * 2 ^ W + (1 + m * (2 ^ b - 1) * q) * A.card) * M
namespace LeafC
open scoped BigOperators
open Finset LeafA Erdos78CZ16 ComplexityTheory BitstringEncoding CohenPT
def pvEvalNat [PVOracle] (k r b m x s : ℕ) : ℕ :=
  PVOracle.pv ((k, r, b), (m, x, s), 2 ^ (3 ^ r * bfWidth k + m * bfWidth k + 2 * bfWidth k))
lemma pvEvalNat_lt [PVOracle] (k r b m x s : ℕ) :
    pvEvalNat k r b m x s < 2 ^ (m * bfWidth k) :=
  PVOracle.pv_lt k r b m x s _
lemma runs_pvEvalNat [CohenPTToolkit] [PVOracle] {X A : Type} [BitstringEncoding A] {e : X → A}
    {k r b m x s : X → ℕ}
    (hk : Runs e k) (hr : Runs e r) (hb : Runs e b) (hm : Runs e m) (hx : Runs e x) (hs : Runs e s)
    (hL_le : ∀ u, bfWidth (k u) ≤ len (e u))
    (hn0_le : ∀ u, 3 ^ r u ≤ len (e u))
    (hn0L_le : ∀ u, 3 ^ r u * bfWidth (k u) ≤ len (e u))
    (_hb_le : ∀ u, b u ≤ len (e u))
    (_hm_le : ∀ u, m u ≤ len (e u))
    (hmL_le : ∀ u, m u * bfWidth (k u) ≤ len (e u))
    (hlen2 : ∀ u, 2 ≤ len (e u)) :
    Runs e (fun u => pvEvalNat (k u) (r u) (b u) (m u) (x u) (s u)) := by
  have hk_le : ∀ u, k u ≤ len (e u) := fun u => by
    have h1 : k u < 3 ^ k u := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k u < bfWidth (k u) := bfHalf_lt_bfWidth (k u)
    have h3 := hL_le u; omega
  have hr_le : ∀ u, r u ≤ len (e u) := fun u => by
    have h1 : r u < 3 ^ r u := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 := hn0_le u; omega
  have hlen1 : ∀ u, 0 < len (e u) := fun u => by have := hlen2 u; omega
  have hL := runs_bfWidth hk hk_le hlen2
  have hn0 := runs_pow3 hr hr_le hlen2
  have h2_n0L := Runs.two (hn0.mul hL) hn0L_le hlen1
  have h2_mL := Runs.two (hm.mul hL) hmL_le hlen1
  have h2_L := Runs.two hL hL_le hlen1
  have hu : Runs e (fun u => 2 ^ (3 ^ r u * bfWidth (k u) + m u * bfWidth (k u) + 2 * bfWidth (k u))) := by
    refine (((h2_n0L.mul h2_mL).mul h2_L).mul h2_L).eqv ?_
    intro u
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  exact (((hk.pair (hr.pair hb)).pair ((hm.pair (hx.pair hs)).pair hu)).comp PVOracle.pv_pt).eqv (fun _ => rfl)
end LeafC
end

section
open scoped BigOperators
open Finset Erdos78CZ16
namespace LeafC
theorem flat_decomp {α : Type*} [Fintype α] [DecidableEq α]
    (μ : FinDist α) (M : ℕ) (hM_pos : 1 ≤ M)
    (hμ : ∀ x, μ.prob x ≤ 1 / (M : ℝ)) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (A : Fin k → Finset α),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, (A i).card = M) ∧
      (∀ x, μ.prob x = ∑ i, w i * (if x ∈ A i then (1 : ℝ) / (M : ℝ) else 0)) := by
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hinv_pos : (0 : ℝ) < 1 / (M : ℝ) := div_pos one_pos hM_posR
  suffices ∀ (r : ℕ) (ν : FinDist α),
      (∀ x, ν.prob x ≤ 1 / (M : ℝ)) →
      (Finset.univ.filter fun x : α => 0 < ν.prob x ∧ ν.prob x < 1 / (M : ℝ)).card ≤ r →
      ∃ (k : ℕ) (w : Fin k → ℝ) (A : Fin k → Finset α),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, (A i).card = M) ∧
        (∀ x, ν.prob x = ∑ i, w i * (if x ∈ A i then (1 : ℝ) / (M : ℝ) else 0)) from
    this _ μ hμ le_rfl
  intro r
  induction r with
  | zero =>
    intro ν hν hcard0
    have hS_empty : (Finset.univ.filter fun x : α => 0 < ν.prob x ∧ ν.prob x < 1 / (M : ℝ)) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
    let T := Finset.univ.filter fun x : α => ν.prob x = 1 / (M : ℝ)
    have hval : ∀ x, ν.prob x = if x ∈ T then 1 / (M : ℝ) else 0 := by
      intro x
      by_cases hx : ν.prob x = 1 / (M : ℝ)
      · have hmem : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        rw [if_pos hmem, hx]
      · have hnot : x ∉ T := fun hm => hx (Finset.mem_filter.mp hm).2
        rw [if_neg hnot]
        have hlt : ν.prob x < 1 / (M : ℝ) := lt_of_le_of_ne (hν x) hx
        have hnn := ν.nonneg x
        by_contra hne
        have hpos : 0 < ν.prob x := lt_of_le_of_ne hnn (Ne.symm hne)
        have hmem : x ∈ Finset.univ.filter (fun x : α => 0 < ν.prob x ∧ ν.prob x < 1 / (M : ℝ)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt⟩
        rw [hS_empty] at hmem
        exact Finset.notMem_empty x hmem
    have hsum : (T.card : ℝ) * (1 / (M : ℝ)) = 1 := by
      calc (T.card : ℝ) * (1 / (M : ℝ))
          = ∑ x ∈ T, (1 / (M : ℝ)) := by simp
        _ = ∑ x : α, (if x ∈ T then 1 / (M : ℝ) else 0) := by
            rw [← Finset.sum_filter]; congr 1; ext x; simp
        _ = ∑ x : α, ν.prob x := Finset.sum_congr rfl (fun x _ => (hval x).symm)
        _ = 1 := ν.sum_eq_one
    have hT_card : T.card = M := by
      have hR : (T.card : ℝ) = (M : ℝ) := by
        have := congrArg (· * (M : ℝ)) hsum
        have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_posR
        field_simp [hne] at this
        linarith
      exact_mod_cast hR
    refine ⟨1, fun _ => 1, fun _ => T, fun _ => zero_le_one, by simp, fun _ => hT_card, ?_⟩
    intro x; simp [hval x]
  | succ r ih =>
    intro ν hν hcard_le
    let T := Finset.univ.filter fun x : α => ν.prob x = 1 / (M : ℝ)
    let S := Finset.univ.filter fun x : α => 0 < ν.prob x ∧ ν.prob x < 1 / (M : ℝ)
    have hdisj : Disjoint T S := by
      rw [Finset.disjoint_left]; intro x hxT hxS
      have h1 := (Finset.mem_filter.mp hxT).2
      have h2 := (Finset.mem_filter.mp hxS).2.2
      linarith
    have hsum_split : (T.card : ℝ) / (M : ℝ) + ∑ x ∈ S, ν.prob x = 1 := by
      have h1 : ∑ x : α, ν.prob x = ∑ x ∈ T ∪ S, ν.prob x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hxTS => ?_)
        have hnn := ν.nonneg x
        have hle := hν x
        by_contra hne
        have hpos : 0 < ν.prob x := lt_of_le_of_ne hnn (Ne.symm hne)
        by_cases heq : ν.prob x = 1 / (M : ℝ)
        · exact hxTS (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
        · exact hxTS (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, lt_of_le_of_ne hle heq⟩))
      rw [Finset.sum_union hdisj] at h1
      have hTsum : ∑ x ∈ T, ν.prob x = (T.card : ℝ) / (M : ℝ) := by
        have : ∑ x ∈ T, ν.prob x = ∑ _x ∈ T, (1 / (M : ℝ)) :=
          Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      linarith [ν.sum_eq_one]
    by_cases hS_empty : S = ∅
    · exact ih ν hν (by change S.card ≤ r; rw [hS_empty, Finset.card_empty]; exact Nat.zero_le _)
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hS_pos : 0 < ∑ x ∈ S, ν.prob x :=
        Finset.sum_pos (fun x hx => (Finset.mem_filter.mp hx).2.1) hS_ne
      have hT_lt : T.card < M := by
        have hltR : (T.card : ℝ) / (M : ℝ) < 1 := by linarith
        have hltR' : (T.card : ℝ) < (M : ℝ) := (div_lt_one hM_posR).mp hltR
        exact_mod_cast hltR'
      have hS_gt : M - T.card < S.card := by
        have hsum_lt : ∑ x ∈ S, ν.prob x < (S.card : ℝ) / (M : ℝ) := by
          calc ∑ x ∈ S, ν.prob x
              < ∑ _x ∈ S, (1 / (M : ℝ)) :=
                Finset.sum_lt_sum_of_nonempty hS_ne (fun x hx => (Finset.mem_filter.mp hx).2.2)
            _ = (S.card : ℝ) / (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hM_lt : ((M - T.card : ℕ) : ℝ) / (M : ℝ) < (S.card : ℝ) / (M : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hT_lt), sub_div, div_self (ne_of_gt hM_posR)]
          linarith
        have hM_lt' : ((M - T.card : ℕ) : ℝ) < (S.card : ℝ) :=
          (div_lt_div_iff_of_pos_right hM_posR).mp hM_lt
        exact_mod_cast hM_lt'
      obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (le_of_lt hS_gt)
      have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
      let S₁ := S \ S₀
      have hS₁_ne : S₁.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : S ⊆ S₀ := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      let A₀ := T ∪ S₀
      have hdisj_TS₀ : Disjoint T S₀ := Disjoint.mono_right hS₀_sub hdisj
      have hA₀_card : A₀.card = M := by
        rw [Finset.card_union_of_disjoint hdisj_TS₀, hS₀_card]; omega
      let δ₁ : ℝ := (S₀.image ν.prob).min' (hS₀_ne.image _)
      let δ₂ : ℝ := (S₁.image fun x => 1 / (M : ℝ) - ν.prob x).min' (hS₁_ne.image _)
      let δ : ℝ := min δ₁ δ₂
      have hδ₁_le : ∀ x ∈ S₀, δ₁ ≤ ν.prob x := fun x hx =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
      have hδ₂_le : ∀ x ∈ S₁, δ₂ ≤ 1 / (M : ℝ) - ν.prob x := fun x hx =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
      obtain ⟨x₁, hx₁S₀, hx₁_eq⟩ : ∃ x₁ ∈ S₀, ν.prob x₁ = δ₁ := by
        have hmem := Finset.min'_mem (S₀.image ν.prob) (hS₀_ne.image _)
        obtain ⟨x₁, hx₁, heq⟩ := Finset.mem_image.mp hmem
        exact ⟨x₁, hx₁, heq⟩
      obtain ⟨x₂, hx₂S₁, hx₂_eq⟩ : ∃ x₂ ∈ S₁, 1 / (M : ℝ) - ν.prob x₂ = δ₂ := by
        have hmem := Finset.min'_mem (S₁.image fun x => 1 / (M : ℝ) - ν.prob x) (hS₁_ne.image _)
        obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hmem
        exact ⟨x₂, hx₂, heq⟩
      have hδ₁_pos : 0 < δ₁ := by
        rw [← hx₁_eq]; exact (Finset.mem_filter.mp (hS₀_sub hx₁S₀)).2.1
      have hδ₁_lt : δ₁ < 1 / (M : ℝ) := by
        rw [← hx₁_eq]; exact (Finset.mem_filter.mp (hS₀_sub hx₁S₀)).2.2
      have hδ₂_pos : 0 < δ₂ := by
        rw [← hx₂_eq]; linarith [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂S₁).1).2.2]
      have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
      have hδ_lt : δ < 1 / (M : ℝ) := lt_of_le_of_lt (min_le_left _ _) hδ₁_lt
      let lam : ℝ := (M : ℝ) * δ
      have hlam_pos : 0 < lam := mul_pos hM_posR hδ_pos
      have hlam_lt1 : lam < 1 := by
        have : (M : ℝ) * δ < (M : ℝ) * (1 / (M : ℝ)) := mul_lt_mul_of_pos_left hδ_lt hM_posR
        rwa [mul_one_div_cancel (ne_of_gt hM_posR)] at this
      have h1mlam_pos : 0 < 1 - lam := by linarith
      let prob' (x : α) : ℝ := (ν.prob x - if x ∈ A₀ then δ else 0) / (1 - lam)
      have hprob'_nn : ∀ x, 0 ≤ prob' x := by
        intro x; dsimp only [prob']
        refine div_nonneg ?_ (le_of_lt h1mlam_pos)
        by_cases hxA : x ∈ A₀
        · rw [if_pos hxA]
          rcases Finset.mem_union.mp hxA with hxT | hxS₀
          · have h1 := (Finset.mem_filter.mp hxT).2; linarith
          · have h1 := hδ₁_le x hxS₀; have h2 : δ ≤ δ₁ := min_le_left _ _; linarith
        · rw [if_neg hxA, sub_zero]; exact ν.nonneg x
      have hprob'_le : ∀ x, prob' x ≤ 1 / (M : ℝ) := by
        intro x; dsimp only [prob']
        rw [div_le_iff₀ h1mlam_pos]
        have hmul_eq : 1 / (M : ℝ) * (1 - lam) = 1 / (M : ℝ) - δ := by
          dsimp only [lam]; field_simp [ne_of_gt hM_posR]
        rw [hmul_eq]
        by_cases hxA : x ∈ A₀
        · rw [if_pos hxA]; linarith [hν x]
        · rw [if_neg hxA, sub_zero]
          by_cases hxS : x ∈ S
          · have hxS₁ : x ∈ S₁ := Finset.mem_sdiff.mpr ⟨hxS, fun h => hxA (Finset.mem_union_right _ h)⟩
            have h1 := hδ₂_le x hxS₁; have h2 : δ ≤ δ₂ := min_le_right _ _; linarith
          · by_cases hxT : x ∈ T
            · exact absurd (Finset.mem_union_left _ hxT) hxA
            · have h0 : ν.prob x = 0 := by
                have hnn := ν.nonneg x; have hle := hν x
                by_contra hne
                have hpos : 0 < ν.prob x := lt_of_le_of_ne hnn (Ne.symm hne)
                have hlt : ν.prob x < 1 / (M : ℝ) :=
                  lt_of_le_of_ne hle (fun heq => hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
                exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt⟩)
              linarith
      have hprob'_sum : ∑ x : α, prob' x = 1 := by
        dsimp only [prob']
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ν.sum_eq_one]
        have hsumA : ∑ x : α, (if x ∈ A₀ then δ else 0) = lam := by
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (· ∈ A₀) = A₀ := by ext x; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul, hA₀_card]
        rw [hsumA, div_self (ne_of_gt h1mlam_pos)]
      let ν' : FinDist α := ⟨prob', hprob'_nn, hprob'_sum⟩
      let S' := Finset.univ.filter fun x : α => 0 < ν'.prob x ∧ ν'.prob x < 1 / (M : ℝ)
      have hS'_sub : S' ⊆ S := by
        intro x hx
        obtain ⟨hpos, hlt⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · by_contra hle
          have h0 : ν.prob x = 0 := le_antisymm (not_lt.mp hle) (ν.nonneg x)
          have hnotA : x ∉ A₀ := by
            intro hm; rcases Finset.mem_union.mp hm with hT | hS₀
            · linarith [(Finset.mem_filter.mp hT).2]
            · linarith [(Finset.mem_filter.mp (hS₀_sub hS₀)).2.1]
          have hp0 : ν'.prob x = 0 := by
            change prob' x = 0; dsimp only [prob']; rw [h0, if_neg hnotA]; ring
          linarith
        · by_contra hge
          have heq : ν.prob x = 1 / (M : ℝ) := le_antisymm (hν x) (not_lt.mp hge)
          have hmemA : x ∈ A₀ := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          have hp1 : ν'.prob x = 1 / (M : ℝ) := by
            change prob' x = 1 / (M : ℝ); dsimp only [prob']
            rw [heq, if_pos hmemA]; dsimp only [lam]
            have hne1 : 1 - (M : ℝ) * δ ≠ 0 := ne_of_gt h1mlam_pos
            have hneM : (M : ℝ) ≠ 0 := ne_of_gt hM_posR
            field_simp [hne1, hneM]
          linarith
      have hS'_ssub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, ?_⟩
        intro heq_set
        by_cases hmin : δ₁ ≤ δ₂
        · have hδ_eq : δ = δ₁ := min_eq_left hmin
          have hx1_in : x₁ ∈ S' := by rw [heq_set]; exact hS₀_sub hx₁S₀
          have hx1_pos : 0 < ν'.prob x₁ := (Finset.mem_filter.mp hx1_in).2.1
          have hx1_zero : ν'.prob x₁ = 0 := by
            change prob' x₁ = 0; dsimp only [prob']
            rw [if_pos (Finset.mem_union_right _ hx₁S₀), hx₁_eq, hδ_eq, sub_self, zero_div]
          linarith
        · have hδ_eq : δ = δ₂ := min_eq_right (le_of_not_ge hmin)
          have hx2_in : x₂ ∈ S' := by rw [heq_set]; exact (Finset.mem_sdiff.mp hx₂S₁).1
          have hx2_lt : ν'.prob x₂ < 1 / (M : ℝ) := (Finset.mem_filter.mp hx2_in).2.2
          have hx2_notA : x₂ ∉ A₀ := by
            intro hm; rcases Finset.mem_union.mp hm with hT | hS₀
            · exact Finset.disjoint_left.mp hdisj hT (Finset.mem_sdiff.mp hx₂S₁).1
            · exact (Finset.mem_sdiff.mp hx₂S₁).2 hS₀
          have hx2_top : ν'.prob x₂ = 1 / (M : ℝ) := by
            change prob' x₂ = 1 / (M : ℝ); dsimp only [prob']
            rw [if_neg hx2_notA, sub_zero]
            have hν2 : ν.prob x₂ = 1 / (M : ℝ) - δ := by linarith [hx₂_eq, hδ_eq]
            rw [hν2]; dsimp only [lam]
            have hne1 : 1 - (M : ℝ) * δ ≠ 0 := ne_of_gt h1mlam_pos
            have hneM : (M : ℝ) ≠ 0 := ne_of_gt hM_posR
            field_simp [hne1, hneM]
          linarith
      have hS'_card : S'.card ≤ r := by
        have hlt := Finset.card_lt_card hS'_ssub
        have hcard_le' : S.card ≤ r + 1 := hcard_le
        omega
      obtain ⟨k', w', A', hw'_nn, hw'_sum, hA'_card, hν'_eq⟩ := ih ν' hprob'_le hS'_card
      let w : Fin (k' + 1) → ℝ := Fin.cases lam (fun i => (1 - lam) * w' i)
      let A : Fin (k' + 1) → Finset α := Fin.cases A₀ A'
      refine ⟨k' + 1, w, A, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases (le_of_lt hlam_pos) (fun j => mul_nonneg (le_of_lt h1mlam_pos) (hw'_nn j)) i
      · rw [Fin.sum_univ_succ]; dsimp only [w]
        simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, hw'_sum, mul_one]; ring
      · intro i; refine Fin.cases hA₀_card hA'_card i
      · intro x
        rw [Fin.sum_univ_succ]; dsimp only [w, A]
        simp only [Fin.cases_zero, Fin.cases_succ]
        have htail : ∑ i : Fin k', (1 - lam) * w' i * (if x ∈ A' i then 1 / (M : ℝ) else 0) =
            (1 - lam) * ν'.prob x := by
          rw [hν'_eq x, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        change ν.prob x = lam * (if x ∈ A₀ then 1 / (M : ℝ) else 0) +
          ∑ i : Fin k', (1 - lam) * w' i * (if x ∈ A' i then 1 / (M : ℝ) else 0)
        rw [htail]
        change ν.prob x = lam * (if x ∈ A₀ then 1 / (M : ℝ) else 0) + (1 - lam) * prob' x
        dsimp only [prob']
        rw [mul_div_cancel₀ _ (ne_of_gt h1mlam_pos)]
        by_cases hxA : x ∈ A₀
        · rw [if_pos hxA, if_pos hxA]; dsimp only [lam]
          have hneM : (M : ℝ) ≠ 0 := ne_of_gt hM_posR
          field_simp [hneM]; ring
        · rw [if_neg hxA, if_neg hxA]; ring
noncomputable def prodFunDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (q : α → FinDist β) : FinDist (α → β) where
  prob g := ∏ y : α, (q y).prob (g y)
  nonneg g := Finset.prod_nonneg (fun y _ => (q y).nonneg (g y))
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun y b => (q y).prob b)]
    exact Finset.prod_eq_one (fun y _ => (q y).sum_eq_one)
lemma prodFunDist_marginal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (q : α → FinDist β) (y₀ : α) (b₀ : β) :
    ∑ g : α → β, (if g y₀ = b₀ then (prodFunDist q).prob g else 0) = (q y₀).prob b₀ := by
  have h1 : ∑ g : α → β, (if g y₀ = b₀ then ∏ y : α, (q y).prob (g y) else 0) =
      ∑ g : α → β, ∏ y : α, (if y = y₀ then (if g y = b₀ then (q y).prob (g y) else 0) else (q y).prob (g y)) := by
    refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases hg : g y₀ = b₀
    · rw [if_pos hg]
      refine Finset.prod_congr rfl (fun y _ => ?_)
      by_cases hy : y = y₀
      · subst hy; rw [if_pos rfl, if_pos hg]
      · rw [if_neg hy]
    · rw [if_neg hg]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ y₀) ?_
      rw [if_pos rfl, if_neg hg]
  rw [show (∑ g : α → β, if g y₀ = b₀ then (prodFunDist q).prob g else 0) = _ from h1]
  rw [← Fintype.prod_sum (fun y b => if y = y₀ then (if b = b₀ then (q y).prob b else 0) else (q y).prob b)]
  rw [Finset.prod_eq_single y₀]
  · simp
  · intro y _ hy
    simp [if_neg hy, (q y).sum_eq_one]
  · intro h; exact absurd (Finset.mem_univ y₀) h
set_option maxHeartbeats 400000 in
theorem nmExt_of_minEntropy_joint_strongPair {n m M : ℕ} (hn1 : 1 ≤ n) (hM_pos : 1 ≤ M) (hM_le : M ≤ 2 ^ n)
    (nmExt : ℕ × ℕ × ℕ → ℕ) (ε : ℝ) (hε_nn : 0 ≤ ε)
    (hnm_lt : ∀ x < 2 ^ n, ∀ y < 2 ^ n, nmExt (2 ^ n, x, y) < 2 ^ m)
    (hnm : ∀ (A B : Finset ℕ),
      (∀ a ∈ A, a < 2 ^ n) → (∀ b ∈ B, b < 2 ^ n) →
      M ≤ A.card → M ≤ B.card →
      ∀ (f g : ℕ → ℕ),
        (∀ x < 2 ^ n, f x < 2 ^ n) → (∀ y < 2 ^ n, g y < 2 ^ n) →
        ((∀ x < 2 ^ n, f x ≠ x) ∨ (∀ y < 2 ^ n, g y ≠ y)) →
        (∑ x ∈ A, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          |(2 ^ m : ℝ) * ((B.filter fun y =>
              nmExt (2 ^ n, x, y) = w ∧ nmExt (2 ^ n, f x, g y) = w').card : ℝ) -
            ((B.filter fun y => nmExt (2 ^ n, f x, g y) = w').card : ℝ)|)
        ≤ 2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m : ℝ) * ε)
    (μX μY : FinDist (Fin (2 ^ n) × Fin (2 ^ n)))
    (hX_ent : ∀ x : Fin (2 ^ n), (μX.map Prod.fst).prob x ≤ (1 : ℝ) / (M : ℝ))
    (hY_ent : ∀ y : Fin (2 ^ n), (μY.map Prod.fst).prob y ≤ (1 : ℝ) / (M : ℝ))
    (hdiff : (∀ p : Fin (2 ^ n) × Fin (2 ^ n), 0 < μX.prob p → p.2 ≠ p.1) ∨
             (∀ q : Fin (2 ^ n) × Fin (2 ^ n), 0 < μY.prob q → q.2 ≠ q.1)) :
    ∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
      |(2 ^ m : ℝ) * (μX.prod μY).event (fun pq =>
          pq.1 = (x, x') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
          nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
        (μX.prod μY).event (fun pq =>
          pq.1 = (x, x') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')|
      ≤ 2 * (2 ^ m : ℝ) * ε := by
  classical
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : 0 < 2 ^ n := by positivity
  have h1_lt_2n : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨kX, wX, AX, hwX_nn, hwX_sum, hAX_card, hμX1⟩ :=
    flat_decomp (μX.map Prod.fst) M hM_pos hX_ent
  obtain ⟨kY, wY, BY, hwY_nn, hwY_sum, hBY_card, hμY1⟩ :=
    flat_decomp (μY.map Prod.fst) M hM_pos hY_ent
  let dfltX : Fin (2 ^ n) → Fin (2 ^ n) := fun x => ⟨(x.val + 1) % 2 ^ n, Nat.mod_lt _ h2n_pos⟩
  have hdflt_ne : ∀ x : Fin (2 ^ n), dfltX x ≠ x := by
    intro x heq
    have hv := congrArg Fin.val heq
    dsimp [dfltX] at hv
    have hx := x.isLt
    by_cases hlt : x.val + 1 < 2 ^ n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hxlast : x.val + 1 = 2 ^ n := by omega
      rw [hxlast, Nat.mod_self] at hv; omega
  let pointDist : Fin (2 ^ n) → FinDist (Fin (2 ^ n)) := fun z =>
    { prob := fun w => if w = z then 1 else 0
      nonneg := fun w => by split_ifs <;> norm_num
      sum_eq_one := by simp }
  let condX : Fin (2 ^ n) → FinDist (Fin (2 ^ n)) := fun x =>
    if hx : 0 < (μX.map Prod.fst).prob x then
      { prob := fun x' => μX.prob (x, x') / (μX.map Prod.fst).prob x
        nonneg := fun x' => div_nonneg (μX.nonneg (x, x')) hx.le
        sum_eq_one := by
          rw [← Finset.sum_div]
          have hsum : (μX.map Prod.fst).prob x = ∑ x' : Fin (2 ^ n), μX.prob (x, x') := by
            simp only [FinDist.map, Finset.sum_filter]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · simp
            · intro a _ ha
              refine Finset.sum_eq_zero (fun b _ => if_neg ha)
            · intro hm; exact absurd (Finset.mem_univ x) hm
          rw [← hsum, div_self hx.ne'] }
    else pointDist (dfltX x)
  let condY : Fin (2 ^ n) → FinDist (Fin (2 ^ n)) := fun y =>
    if hy : 0 < (μY.map Prod.fst).prob y then
      { prob := fun y' => μY.prob (y, y') / (μY.map Prod.fst).prob y
        nonneg := fun y' => div_nonneg (μY.nonneg (y, y')) hy.le
        sum_eq_one := by
          rw [← Finset.sum_div]
          have hsum : (μY.map Prod.fst).prob y = ∑ y' : Fin (2 ^ n), μY.prob (y, y') := by
            simp only [FinDist.map, Finset.sum_filter]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
            · simp
            · intro a _ ha
              refine Finset.sum_eq_zero (fun b _ => if_neg ha)
            · intro hm; exact absurd (Finset.mem_univ y) hm
          rw [← hsum, div_self hy.ne'] }
    else pointDist (dfltX y)
  have hμX_fact : ∀ x x' : Fin (2 ^ n), μX.prob (x, x') = (μX.map Prod.fst).prob x * (condX x).prob x' := by
    intro x x'
    by_cases hx : 0 < (μX.map Prod.fst).prob x
    · simp only [condX, dif_pos hx]
      exact (mul_div_cancel₀ _ hx.ne').symm
    · have h0 : (μX.map Prod.fst).prob x = 0 := le_antisymm (not_lt.mp hx) ((μX.map Prod.fst).nonneg x)
      have hp0 : μX.prob (x, x') = 0 := by
        have hle : μX.prob (x, x') ≤ (μX.map Prod.fst).prob x := by
          simp only [FinDist.map]
          exact Finset.single_le_sum (f := fun p => μX.prob p) (fun p _ => μX.nonneg p)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        exact le_antisymm (hle.trans h0.le) (μX.nonneg _)
      rw [h0, zero_mul, hp0]
  have hμY_fact : ∀ y y' : Fin (2 ^ n), μY.prob (y, y') = (μY.map Prod.fst).prob y * (condY y).prob y' := by
    intro y y'
    by_cases hy : 0 < (μY.map Prod.fst).prob y
    · simp only [condY, dif_pos hy]
      exact (mul_div_cancel₀ _ hy.ne').symm
    · have h0 : (μY.map Prod.fst).prob y = 0 := le_antisymm (not_lt.mp hy) ((μY.map Prod.fst).nonneg y)
      have hp0 : μY.prob (y, y') = 0 := by
        have hle : μY.prob (y, y') ≤ (μY.map Prod.fst).prob y := by
          simp only [FinDist.map]
          exact Finset.single_le_sum (f := fun q => μY.prob q) (fun q _ => μY.nonneg q)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        exact le_antisymm (hle.trans h0.le) (μY.nonneg _)
      rw [h0, zero_mul, hp0]
  let νF : FinDist (Fin (2 ^ n) → Fin (2 ^ n)) := prodFunDist condX
  let νG : FinDist (Fin (2 ^ n) → Fin (2 ^ n)) := prodFunDist condY
  have hνF_marg : ∀ x x' : Fin (2 ^ n),
      (∑ f : Fin (2 ^ n) → Fin (2 ^ n), if f x = x' then νF.prob f else 0) = (condX x).prob x' :=
    fun x x' => by
      have := prodFunDist_marginal condX x x'
      simpa [Finset.sum_filter] using this
  have hνG_marg : ∀ y y' : Fin (2 ^ n),
      (∑ g : Fin (2 ^ n) → Fin (2 ^ n), if g y = y' then νG.prob g else 0) = (condY y).prob y' :=
    fun y y' => by
      have := prodFunDist_marginal condY y y'
      simpa [Finset.sum_filter] using this
  have hsupp_ne : ∀ (f g : Fin (2 ^ n) → Fin (2 ^ n)),
      0 < νF.prob f * νG.prob g →
      (∀ x : Fin (2 ^ n), f x ≠ x) ∨ (∀ y : Fin (2 ^ n), g y ≠ y) := by
    intro f g hpos
    have hf_pos : 0 < νF.prob f := by
      by_contra h; exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (νG.nonneg g)) hpos
    have hg_pos : 0 < νG.prob g := by
      by_contra h; exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (νF.nonneg f) (not_lt.mp h)) hpos
    rcases hdiff with hdiffX | hdiffY
    · left
      intro x
      have hcx : 0 < (condX x).prob (f x) := by
        by_contra h0
        have hcz : (condX x).prob (f x) = 0 := le_antisymm (not_lt.mp h0) ((condX x).nonneg _)
        have hfp : νF.prob f = 0 := Finset.prod_eq_zero (Finset.mem_univ x) hcz
        linarith
      by_cases hx : 0 < (μX.map Prod.fst).prob x
      · simp only [condX, dif_pos hx] at hcx
        exact hdiffX (x, f x) (by nlinarith [div_mul_cancel₀ (μX.prob (x, f x)) hx.ne'])
      · simp only [condX, dif_neg hx, pointDist] at hcx
        have hfeq : f x = dfltX x := by by_contra hne; simp [hne] at hcx
        rw [hfeq]; exact hdflt_ne x
    · right
      intro y
      have hcy : 0 < (condY y).prob (g y) := by
        by_contra h0
        have hcz : (condY y).prob (g y) = 0 := le_antisymm (not_lt.mp h0) ((condY y).nonneg _)
        have hgp : νG.prob g = 0 := Finset.prod_eq_zero (Finset.mem_univ y) hcz
        linarith
      by_cases hy : 0 < (μY.map Prod.fst).prob y
      · simp only [condY, dif_pos hy] at hcy
        exact hdiffY (y, g y) (by nlinarith [div_mul_cancel₀ (μY.prob (y, g y)) hy.ne'])
      · simp only [condY, dif_neg hy, pointDist] at hcy
        have hgeq : g y = dfltX y := by by_contra hne; simp [hne] at hcy
        rw [hgeq]; exact hdflt_ne y
  have hsingle : ∀ (i : Fin kX) (j : Fin kY) (f g : Fin (2 ^ n) → Fin (2 ^ n)),
      0 < νF.prob f * νG.prob g →
      (∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
        |(if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) *
          ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
              (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)) -
            (∑ y : Fin (2 ^ n),
              (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                (if nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)))|)
      ≤ 2 * (2 ^ m : ℝ) * ε := by
    intro i j f g hfg
    have hcollapse :
        (∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          |(if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) *
            ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                  (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)) -
              (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                  (if nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)))|) =
        (∑ x : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          |(if x ∈ AX i then (1 : ℝ) / (M : ℝ) else 0) *
            ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                  (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, (f x).val, (g y).val) = w' then 1 else 0)) -
              (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                  (if nmExt (2 ^ n, (f x).val, (g y).val) = w' then 1 else 0)))|) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_eq_single (f x)]
      · simp
      · intro x' _ hx'
        refine Finset.sum_eq_zero (fun w' _ => Finset.sum_eq_zero (fun w _ => ?_))
        have hne : ¬ (x ∈ AX i ∧ f x = x') := fun h => hx' h.2.symm
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ (f x)) hm
    rw [hcollapse]
    let A : Finset ℕ := (AX i).image Fin.val
    let B : Finset ℕ := (BY j).image Fin.val
    have hA_card : A.card = M := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, hAX_card i]
    have hB_card : B.card = M := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, hBY_card j]
    have hA_lt : ∀ a ∈ A, a < 2 ^ n := by
      intro a ha; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.isLt
    have hB_lt : ∀ b ∈ B, b < 2 ^ n := by
      intro b hb; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb; exact y.isLt
    let fN : ℕ → ℕ := fun x => if hx : x < 2 ^ n then (f ⟨x, hx⟩).val else 0
    let gN : ℕ → ℕ := fun y => if hy : y < 2 ^ n then (g ⟨y, hy⟩).val else 0
    have hfN_lt : ∀ x < 2 ^ n, fN x < 2 ^ n := fun x hx => by simp [fN, hx]
    have hgN_lt : ∀ y < 2 ^ n, gN y < 2 ^ n := fun y hy => by simp [gN, hy]
    have hfgN_ne : (∀ x < 2 ^ n, fN x ≠ x) ∨ (∀ y < 2 ^ n, gN y ≠ y) := by
      rcases hsupp_ne f g hfg with hf | hg
      · left; intro x hx; simp only [fN, dif_pos hx]
        intro heq; exact hf ⟨x, hx⟩ (Fin.ext heq)
      · right; intro y hy; simp only [gN, dif_pos hy]
        intro heq; exact hg ⟨y, hy⟩ (Fin.ext heq)
    have hbound := hnm A B hA_lt hB_lt (by omega) (by omega) fN gN hfN_lt hgN_lt hfgN_ne
    have hM2_pos : (0 : ℝ) < (M : ℝ) * (M : ℝ) := mul_pos hM_real_pos hM_real_pos
    have hlhs :
        (∑ x : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          |(if x ∈ AX i then (1 : ℝ) / (M : ℝ) else 0) *
            ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                  (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, (f x).val, (g y).val) = w' then 1 else 0)) -
              (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                  (if nmExt (2 ^ n, (f x).val, (g y).val) = w' then 1 else 0)))|) =
        ((1 : ℝ) / ((M : ℝ) * (M : ℝ))) *
          (∑ a ∈ A, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
            |(2 ^ m : ℝ) * ((B.filter fun b =>
                nmExt (2 ^ n, a, b) = w ∧ nmExt (2 ^ n, fN a, gN b) = w').card : ℝ) -
              ((B.filter fun b => nmExt (2 ^ n, fN a, gN b) = w').card : ℝ)|) := by
      have hRestrict :
          (∑ x : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
            |(if x ∈ AX i then (1 : ℝ) / (M : ℝ) else 0) *
              ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                  (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                    (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, (f x).val, (g y).val) = w' then 1 else 0)) -
                (∑ y : Fin (2 ^ n),
                  (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                    (if nmExt (2 ^ n, (f x).val, (g y).val) = w' then 1 else 0)))|) =
          ∑ x ∈ AX i, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
            ((1 : ℝ) / ((M : ℝ) * (M : ℝ))) *
              |(2 ^ m : ℝ) * ((B.filter fun b =>
                  nmExt (2 ^ n, x.val, b) = w ∧ nmExt (2 ^ n, fN x.val, gN b) = w').card : ℝ) -
                ((B.filter fun b => nmExt (2 ^ n, fN x.val, gN b) = w').card : ℝ)| := by
        rw [← Finset.sum_subset (Finset.subset_univ (AX i))]
        · refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun w' _ => Finset.sum_congr rfl (fun w _ => ?_)))
          rw [if_pos hx]
          have hfx : fN x.val = (f x).val := by simp [fN, x.isLt]
          have hsum1 : (∑ y : Fin (2 ^ n), (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
              (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, (f x).val, (g y).val) = w' then 1 else 0)) =
              ((1 : ℝ) / (M : ℝ)) * ((B.filter fun b =>
                nmExt (2 ^ n, x.val, b) = w ∧ nmExt (2 ^ n, fN x.val, gN b) = w').card : ℝ) := by
            rw [← Finset.sum_subset (Finset.subset_univ (BY j))]
            · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
              rw [Finset.sum_filter]
              rw [show B = (BY j).image Fin.val from rfl, Finset.sum_image (fun a _ b _ h => Fin.val_injective h)]
              refine Finset.sum_congr rfl (fun y hy => ?_)
              have hgy : gN y.val = (g y).val := by simp [gN, y.isLt]
              rw [if_pos hy, hfx, hgy]
              split_ifs <;> simp
            · intro y _ hy; rw [if_neg hy, zero_mul]
          have hsum2 : (∑ y : Fin (2 ^ n), (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
              (if nmExt (2 ^ n, (f x).val, (g y).val) = w' then 1 else 0)) =
              ((1 : ℝ) / (M : ℝ)) * ((B.filter fun b => nmExt (2 ^ n, fN x.val, gN b) = w').card : ℝ) := by
            rw [← Finset.sum_subset (Finset.subset_univ (BY j))]
            · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
              rw [Finset.sum_filter]
              rw [show B = (BY j).image Fin.val from rfl, Finset.sum_image (fun a _ b _ h => Fin.val_injective h)]
              refine Finset.sum_congr rfl (fun y hy => ?_)
              have hgy : gN y.val = (g y).val := by simp [gN, y.isLt]
              rw [if_pos hy, hfx, hgy]
              split_ifs <;> simp
            · intro y _ hy; rw [if_neg hy, zero_mul]
          rw [hsum1, hsum2]
          have hfact : ((1 : ℝ) / (M : ℝ)) *
              ((2 ^ m : ℝ) * (((1 : ℝ) / (M : ℝ)) * ((B.filter fun b =>
                  nmExt (2 ^ n, x.val, b) = w ∧ nmExt (2 ^ n, fN x.val, gN b) = w').card : ℝ)) -
                ((1 : ℝ) / (M : ℝ)) * ((B.filter fun b => nmExt (2 ^ n, fN x.val, gN b) = w').card : ℝ)) =
              ((1 : ℝ) / ((M : ℝ) * (M : ℝ))) *
                ((2 ^ m : ℝ) * ((B.filter fun b =>
                    nmExt (2 ^ n, x.val, b) = w ∧ nmExt (2 ^ n, fN x.val, gN b) = w').card : ℝ) -
                  ((B.filter fun b => nmExt (2 ^ n, fN x.val, gN b) = w').card : ℝ)) := by ring
          rw [hfact, abs_mul, abs_of_pos (one_div_pos.mpr hM2_pos)]
        · intro x _ hx
          refine Finset.sum_eq_zero (fun w' _ => Finset.sum_eq_zero (fun w _ => ?_))
          rw [if_neg hx, zero_mul, abs_zero]
      rw [hRestrict]
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [show A = (AX i).image Fin.val from rfl, Finset.sum_image (fun a _ b _ h => Fin.val_injective h)]
    rw [hlhs]
    rw [hA_card, hB_card] at hbound
    calc
      ((1 : ℝ) / ((M : ℝ) * (M : ℝ))) * _
        ≤ ((1 : ℝ) / ((M : ℝ) * (M : ℝ))) * (2 * (M : ℝ) * (M : ℝ) * (2 ^ m : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr hM2_pos.le)
      _ = 2 * (2 ^ m : ℝ) * ε := by field_simp [hM_real_pos.ne']
  have hpoint : ∀ (x x' : Fin (2 ^ n)) (w' w : ℕ),
      (2 ^ m : ℝ) * (μX.prod μY).event (fun pq =>
          pq.1 = (x, x') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
          nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
        (μX.prod μY).event (fun pq =>
          pq.1 = (x, x') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') =
      ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
        (wX i * wY j * νF.prob f * νG.prob g) *
          ((if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) *
            ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                  (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)) -
              (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                  (if nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)))) := by
    intro x x' w' w
    have hev : ∀ (P : Fin (2 ^ n) → Fin (2 ^ n) → Prop) [DecidablePred (fun q : Fin (2 ^ n) × Fin (2 ^ n) => P q.1 q.2)],
        (μX.prod μY).event (fun pq => pq.1 = (x, x') ∧ P pq.2.1 pq.2.2) =
        ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
          (wX i * wY j * νF.prob f * νG.prob g) *
            ((if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) *
              (∑ y : Fin (2 ^ n),
                (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) * (if P y (g y) then 1 else 0))) := by
      intro P _
      have hL : (μX.prod μY).event (fun pq => pq.1 = (x, x') ∧ P pq.2.1 pq.2.2) =
          μX.prob (x, x') * (∑ y : Fin (2 ^ n), ∑ y' : Fin (2 ^ n), μY.prob (y, y') * (if P y y' then 1 else 0)) := by
        simp only [FinDist.event, FinDist.prod, Finset.sum_filter]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (x, x')]
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          dsimp only
          by_cases hP : P y y' <;> simp [hP]
        · intro p _ hp
          refine Finset.sum_eq_zero (fun q _ => if_neg (fun h => hp h.1))
        · intro hm; exact absurd (Finset.mem_univ (x, x')) hm
      rw [hL]
      have hX_exp : μX.prob (x, x') =
          ∑ i : Fin kX, ∑ f : Fin (2 ^ n) → Fin (2 ^ n),
            (wX i * νF.prob f) * (if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) := by
        rw [hμX_fact x x', hμX1 x, ← hνF_marg x x']
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        by_cases hxA : x ∈ AX i <;> by_cases hfx : f x = x' <;> simp [hxA, hfx] <;> ring
      have hY_exp : (∑ y : Fin (2 ^ n), ∑ y' : Fin (2 ^ n), μY.prob (y, y') * (if P y y' then 1 else 0)) =
          ∑ j : Fin kY, ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
            (wY j * νG.prob g) * (∑ y : Fin (2 ^ n),
              (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) * (if P y (g y) then 1 else 0)) := by
        have hstep1 : ∀ y : Fin (2 ^ n),
            (∑ y' : Fin (2 ^ n), μY.prob (y, y') * (if P y y' then 1 else 0)) =
            (μY.map Prod.fst).prob y * (∑ g : Fin (2 ^ n) → Fin (2 ^ n), νG.prob g * (if P y (g y) then 1 else 0)) := by
          intro y
          have hinner : (∑ y' : Fin (2 ^ n), (condY y).prob y' * (if P y y' then 1 else 0)) =
              ∑ g : Fin (2 ^ n) → Fin (2 ^ n), νG.prob g * (if P y (g y) then 1 else 0) := by
            trans (∑ y' : Fin (2 ^ n), (∑ g : Fin (2 ^ n) → Fin (2 ^ n), if g y = y' then νG.prob g else 0) *
                (if P y y' then 1 else 0))
            · refine Finset.sum_congr rfl (fun y' _ => by rw [hνG_marg y y'])
            · simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun g _ => ?_)
              rw [Finset.sum_eq_single (g y)]
              · simp
              · intro y' _ hne; simp [Ne.symm hne]
              · intro hm; exact absurd (Finset.mem_univ (g y)) hm
          calc
            ∑ y' : Fin (2 ^ n), μY.prob (y, y') * (if P y y' then 1 else 0)
              = ∑ y' : Fin (2 ^ n), (μY.map Prod.fst).prob y * ((condY y).prob y' * (if P y y' then 1 else 0)) := by
                refine Finset.sum_congr rfl (fun y' _ => by rw [hμY_fact y y', mul_assoc])
            _ = (μY.map Prod.fst).prob y * ∑ y' : Fin (2 ^ n), (condY y).prob y' * (if P y y' then 1 else 0) := by
                rw [← Finset.mul_sum]
            _ = _ := by rw [hinner]
        simp_rw [hstep1, hμY1]
        trans (∑ y : Fin (2 ^ n), ∑ j : Fin kY, ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
            (wY j * νG.prob g) * ((if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) * (if P y (g y) then 1 else 0)))
        · refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g _ => by ring)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [← Finset.mul_sum]
      rw [hX_exp, hY_exp]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun f _ =>
        Finset.sum_congr rfl (fun g _ => by ring)))
    have h1 := hev (fun y y' => nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, x'.val, y'.val) = w')
    have h2 := hev (fun _ y' => nmExt (2 ^ n, x'.val, y'.val) = w')
    have h1' : (μX.prod μY).event (fun pq =>
        pq.1 = (x, x') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
        nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') =
        (μX.prod μY).event (fun pq =>
          pq.1 = (x, x') ∧ nmExt (2 ^ n, x.val, pq.2.1.val) = w ∧
          nmExt (2 ^ n, x'.val, pq.2.2.val) = w') := by
      simp only [FinDist.event]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ⟨p, q⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl, hA, hB⟩; exact ⟨rfl, hA, hB⟩
      · rintro ⟨rfl, hA, hB⟩; exact ⟨rfl, hA, hB⟩
    have h2' : (μX.prod μY).event (fun pq =>
        pq.1 = (x, x') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') =
        (μX.prod μY).event (fun pq =>
          pq.1 = (x, x') ∧ nmExt (2 ^ n, x'.val, pq.2.2.val) = w') := by
      simp only [FinDist.event]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ⟨p, q⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl, hB⟩; exact ⟨rfl, hB⟩
      · rintro ⟨rfl, hB⟩; exact ⟨rfl, hB⟩
    rw [h1', h2', h1, h2]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun g _ => by ring)
  calc
    ∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
        |(2 ^ m : ℝ) * (μX.prod μY).event (fun pq =>
            pq.1 = (x, x') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
            nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
          (μX.prod μY).event (fun pq =>
            pq.1 = (x, x') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')|
      ≤ ∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
            (wX i * wY j * νF.prob f * νG.prob g) *
              |(if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) *
                ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                    (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                      (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)) -
                  (∑ y : Fin (2 ^ n),
                    (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                      (if nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)))| := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun x' _ =>
          Finset.sum_le_sum (fun w' _ => Finset.sum_le_sum (fun w _ => ?_))))
        rw [hpoint x x' w' w]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_))))
        rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hwX_nn i) (hwY_nn j)) (νF.nonneg f)) (νG.nonneg g))]
    _ = ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
          (wX i * wY j * νF.prob f * νG.prob g) *
            ∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
              |(if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) *
                ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                    (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                      (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)) -
                  (∑ y : Fin (2 ^ n),
                    (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                      (if nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)))| := by
        let G : Fin kX → Fin kY → (Fin (2 ^ n) → Fin (2 ^ n)) → (Fin (2 ^ n) → Fin (2 ^ n)) →
            Fin (2 ^ n) → Fin (2 ^ n) → ℕ → ℕ → ℝ := fun i j f g x x' w' w =>
          (wX i * wY j * νF.prob f * νG.prob g) *
            |(if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) *
              ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                  (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                    (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)) -
                (∑ y : Fin (2 ^ n),
                  (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                    (if nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)))|
        have hpushR :
            (∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
              (wX i * wY j * νF.prob f * νG.prob g) *
                ∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
                  |(if x ∈ AX i ∧ f x = x' then (1 : ℝ) / (M : ℝ) else 0) *
                    ((2 ^ m : ℝ) * (∑ y : Fin (2 ^ n),
                        (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                          (if nmExt (2 ^ n, x.val, y.val) = w ∧ nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)) -
                      (∑ y : Fin (2 ^ n),
                        (if y ∈ BY j then (1 : ℝ) / (M : ℝ) else 0) *
                          (if nmExt (2 ^ n, x'.val, (g y).val) = w' then 1 else 0)))|) =
            ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
              ∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
                G i j f g x x' w' w := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => ?_))))
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x' _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w' _ => ?_)
          rw [Finset.mul_sum]
        rw [hpushR]
        change ∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
            ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
              G i j f g x x' w' w = _
        have swap4 {α₁ α₂ α₃ α₄ β₁ : Type} (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
            (s₄ : Finset α₄) (t : Finset β₁) (F : α₁ → α₂ → α₃ → α₄ → β₁ → ℝ) :
            ∑ b ∈ t, ∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ a₃ ∈ s₃, ∑ a₄ ∈ s₄, F a₁ a₂ a₃ a₄ b =
            ∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ a₃ ∈ s₃, ∑ a₄ ∈ s₄, ∑ b ∈ t, F a₁ a₂ a₃ a₄ b := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        trans (∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
            ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
              ∑ w ∈ Finset.range (2 ^ m), G i j f g x x' w' w)
        · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => swap4 _ _ _ _ _ _)))
        trans (∑ x : Fin (2 ^ n), ∑ x' : Fin (2 ^ n),
            ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
              ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m), G i j f g x x' w' w)
        · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => swap4 _ _ _ _ _ _))
        trans (∑ x : Fin (2 ^ n),
            ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
              ∑ x' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m), G i j f g x x' w' w)
        · refine Finset.sum_congr rfl (fun _ _ => swap4 _ _ _ _ _ _)
        exact swap4 _ _ _ _ _ _
    _ ≤ ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
          (wX i * wY j * νF.prob f * νG.prob g) * (2 * (2 ^ m : ℝ) * ε) := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun g _ => ?_))))
        by_cases hfg : 0 < νF.prob f * νG.prob g
        · exact mul_le_mul_of_nonneg_left (hsingle i j f g hfg)
            (mul_nonneg (mul_nonneg (mul_nonneg (hwX_nn i) (hwY_nn j)) (νF.nonneg f)) (νG.nonneg g))
        · have h0 : νF.prob f * νG.prob g = 0 :=
            le_antisymm (not_lt.mp hfg) (mul_nonneg (νF.nonneg f) (νG.nonneg g))
          have hcoef0 : wX i * wY j * νF.prob f * νG.prob g = 0 := by
            calc wX i * wY j * νF.prob f * νG.prob g
                = (wX i * wY j) * (νF.prob f * νG.prob g) := by ring
              _ = 0 := by rw [h0, mul_zero]
          rw [hcoef0, zero_mul, zero_mul]
    _ = 2 * (2 ^ m : ℝ) * ε := by
        have hsum1 : ∑ i : Fin kX, ∑ j : Fin kY, ∑ f : Fin (2 ^ n) → Fin (2 ^ n), ∑ g : Fin (2 ^ n) → Fin (2 ^ n),
            wX i * wY j * νF.prob f * νG.prob g = 1 := by
          simp_rw [← Finset.mul_sum, νG.sum_eq_one, mul_one]
          simp_rw [← Finset.mul_sum, νF.sum_eq_one, mul_one]
          simp_rw [← Finset.mul_sum, hwY_sum, mul_one]
          exact hwX_sum
        simp_rw [← Finset.sum_mul]
        rw [hsum1, one_mul]
end LeafC
end

section
namespace LeafC
variable [PVOracle]
open Erdos78CZ16 LeafA
noncomputable def excess {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (M : ℕ) : ℝ :=
  ∑ z : Ω, max 0 (μ.prob z - (1 : ℝ) / (M : ℝ))
lemma excess_nonneg {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (M : ℕ) :
    0 ≤ excess μ M :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)
lemma excess_le_one {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (M : ℕ) :
    excess μ M ≤ 1 := by
  calc
    excess μ M ≤ ∑ z : Ω, μ.prob z := by
      refine Finset.sum_le_sum (fun z _ => max_le (μ.nonneg z) ?_)
      have hM : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
      linarith
    _ = 1 := μ.sum_eq_one
lemma excess_convex {Ω : Type*} [Fintype Ω] {k : ℕ}
    (μ : FinDist Ω) (w : Fin k → ℝ) (ν : Fin k → FinDist Ω) (M : ℕ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin k, w i = 1)
    (hμ : ∀ z, μ.prob z = ∑ i : Fin k, w i * (ν i).prob z) :
    excess μ M ≤ ∑ i : Fin k, w i * excess (ν i) M := by
  unfold excess
  have hpt : ∀ z : Ω, max 0 (μ.prob z - (1 : ℝ) / (M : ℝ)) ≤
      ∑ i : Fin k, w i * max 0 ((ν i).prob z - (1 : ℝ) / (M : ℝ)) := by
    intro z
    rw [hμ z]
    refine max_le (Finset.sum_nonneg (fun i _ => mul_nonneg (hw_nn i) (le_max_left _ _))) ?_
    calc
      (∑ i : Fin k, w i * (ν i).prob z) - (1 : ℝ) / (M : ℝ)
        = (∑ i : Fin k, w i * (ν i).prob z) - (∑ i : Fin k, w i) * ((1 : ℝ) / (M : ℝ)) := by
          rw [hw_sum, one_mul]
      _ = ∑ i : Fin k, w i * ((ν i).prob z - (1 : ℝ) / (M : ℝ)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ i : Fin k, w i * max 0 ((ν i).prob z - (1 : ℝ) / (M : ℝ)) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw_nn i))
  calc
    ∑ z : Ω, max 0 (μ.prob z - (1 : ℝ) / (M : ℝ))
      ≤ ∑ z : Ω, ∑ i : Fin k, w i * max 0 ((ν i).prob z - (1 : ℝ) / (M : ℝ)) :=
        Finset.sum_le_sum (fun z _ => hpt z)
    _ = ∑ i : Fin k, ∑ z : Ω, w i * max 0 ((ν i).prob z - (1 : ℝ) / (M : ℝ)) := Finset.sum_comm
    _ = ∑ i : Fin k, w i * ∑ z : Ω, max 0 ((ν i).prob z - (1 : ℝ) / (M : ℝ)) := by
        refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
theorem exists_minEntropy_of_excess {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (M : ℕ) (hM_pos : 1 ≤ M) (hM_le : M ≤ Fintype.card Ω) :
    ∃ ν : FinDist Ω,
      (∀ z : Ω, ν.prob z ≤ (1 : ℝ) / (M : ℝ)) ∧
      FinDist.tvd μ ν ≤ excess μ M := by
  set τ : ℝ := (1 : ℝ) / (M : ℝ)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hτ_pos : 0 < τ := one_div_pos.mpr hM_posR
  let c : Ω → ℝ := fun z => min (μ.prob z) τ
  let δ : ℝ := excess μ M
  let H : ℝ := ∑ z : Ω, (τ - c z)
  have hc_add : ∀ z : Ω, c z + max 0 (μ.prob z - τ) = μ.prob z := by
    intro z
    by_cases h : μ.prob z ≤ τ
    · simp only [c, min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
    · push_neg at h
      simp only [c, min_eq_right h.le, max_eq_right (sub_nonneg.mpr h.le)]
      ring
  have hsum_c : ∑ z : Ω, c z = 1 - δ := by
    have h1 : (∑ z : Ω, c z) + δ = 1 := by
      unfold δ excess
      rw [← Finset.sum_add_distrib]
      have heq : ∑ z : Ω, (c z + max 0 (μ.prob z - τ)) = ∑ z : Ω, μ.prob z :=
        Finset.sum_congr rfl (fun z _ => hc_add z)
      rw [heq, μ.sum_eq_one]
    linarith
  have hH_ge : δ ≤ H := by
    have hcard_ge : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) * τ := by
      have hMleR : (M : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hM_le
      have : (1 : ℝ) = (M : ℝ) * τ := by simp [τ, hM_posR.ne']
      nlinarith
    have hH_eq : H = (Fintype.card Ω : ℝ) * τ - (1 - δ) := by
      unfold H
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_c]
    linarith
  have hδ_nn : 0 ≤ δ := excess_nonneg μ M
  by_cases hH : H = 0
  · have hδ0 : δ = 0 := le_antisymm (hH_ge.trans hH.le) hδ_nn
    refine ⟨μ, fun z => ?_, ?_⟩
    · have hz0 : max 0 (μ.prob z - τ) = 0 := by
        have hle : max 0 (μ.prob z - τ) ≤ δ :=
          Finset.single_le_sum (f := fun w => max 0 (μ.prob w - τ))
            (fun _ _ => le_max_left _ _) (Finset.mem_univ z)
        exact le_antisymm (hle.trans hδ0.le) (le_max_left _ _)
      have : μ.prob z - τ ≤ 0 := (le_max_right _ _).trans hz0.le
      linarith
    · unfold FinDist.tvd; simp; exact hδ_nn
  · have hH_pos : 0 < H := lt_of_le_of_ne (hδ_nn.trans hH_ge) (Ne.symm hH)
    have hrat_le : δ / H ≤ 1 := (div_le_one hH_pos).mpr hH_ge
    have hrat_nn : 0 ≤ δ / H := div_nonneg hδ_nn hH_pos.le
    let ν : FinDist Ω :=
      { prob := fun z => c z + (δ / H) * (τ - c z)
        nonneg := fun z => by
          have hc_nn : 0 ≤ c z := le_min (μ.nonneg z) hτ_pos.le
          have hrem_nn : 0 ≤ τ - c z := sub_nonneg.mpr (min_le_right _ _)
          exact add_nonneg hc_nn (mul_nonneg hrat_nn hrem_nn)
        sum_eq_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c]
          show (1 - δ) + (δ / H) * H = 1
          rw [div_mul_cancel₀ _ hH_pos.ne']
          ring }
    refine ⟨ν, fun z => ?_, ?_⟩
    · dsimp [ν]
      have hrem_nn : 0 ≤ τ - c z := sub_nonneg.mpr (min_le_right _ _)
      nlinarith
    · unfold FinDist.tvd
      have hterm : ∀ z : Ω, |μ.prob z - ν.prob z| =
          max 0 (μ.prob z - τ) + (δ / H) * (τ - c z) := by
        intro z
        dsimp [ν]
        by_cases h : μ.prob z ≤ τ
        · have hcz : c z = μ.prob z := min_eq_left h
          have hm : max 0 (μ.prob z - τ) = 0 := max_eq_left (sub_nonpos.mpr h)
          rw [hcz, hm, zero_add]
          have hnn : 0 ≤ (δ / H) * (τ - μ.prob z) := mul_nonneg hrat_nn (sub_nonneg.mpr h)
          have heq : μ.prob z - (μ.prob z + (δ / H) * (τ - μ.prob z)) = -((δ / H) * (τ - μ.prob z)) := by ring
          rw [heq, abs_neg, abs_of_nonneg hnn]
        · push_neg at h
          have hcz : c z = τ := min_eq_right h.le
          have hm : max 0 (μ.prob z - τ) = μ.prob z - τ := max_eq_right (sub_nonneg.mpr h.le)
          rw [hcz, hm, sub_self, mul_zero, add_zero, add_zero]
          exact abs_of_nonneg (sub_nonneg.mpr h.le)
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      show (1 / 2 : ℝ) * (δ + (δ / H) * H) ≤ δ
      rw [div_mul_cancel₀ _ hH_pos.ne']
      linarith
theorem exists_joint_minEntropy_of_excess {n M : ℕ} (hn1 : 1 ≤ n)
    (hM_pos : 1 ≤ M) (hM_le : M ≤ 2 ^ n)
    (μ : FinDist (Fin (2 ^ n) × Fin (2 ^ n))) :
    ∃ ν : FinDist (Fin (2 ^ n) × Fin (2 ^ n)),
      (∀ x : Fin (2 ^ n), (ν.map Prod.fst).prob x ≤ (1 : ℝ) / (M : ℝ)) ∧
      FinDist.tvd μ ν ≤ excess (μ.map Prod.fst) M ∧
      ((∀ p, 0 < μ.prob p → p.2 ≠ p.1) → (∀ p, 0 < ν.prob p → p.2 ≠ p.1)) := by
  classical
  have h2n_pos : 0 < 2 ^ n := by positivity
  have h1_lt_2n : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨ν₁, hν₁_ent, hν₁_tvd⟩ :=
    exists_minEntropy_of_excess (μ.map Prod.fst) M hM_pos (by simpa [Fintype.card_fin] using hM_le)
  let shift1 : Fin (2 ^ n) → Fin (2 ^ n) := fun x => ⟨(x.val + 1) % 2 ^ n, Nat.mod_lt _ h2n_pos⟩
  have hshift_ne : ∀ x : Fin (2 ^ n), shift1 x ≠ x := by
    intro x heq
    have hv := congrArg Fin.val heq
    dsimp [shift1] at hv
    have hx := x.isLt
    by_cases hlt : x.val + 1 < 2 ^ n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : x.val + 1 = 2 ^ n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hmarg_eq : ∀ x : Fin (2 ^ n), (μ.map Prod.fst).prob x = ∑ x' : Fin (2 ^ n), μ.prob (x, x') := by
    intro x
    simp only [FinDist.map, Finset.sum_filter]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp
    · intro a _ ha; exact Finset.sum_eq_zero (fun b _ => if_neg ha)
    · intro hm; exact absurd (Finset.mem_univ x) hm
  let ν : FinDist (Fin (2 ^ n) × Fin (2 ^ n)) :=
    { prob := fun p =>
        if 0 < (μ.map Prod.fst).prob p.1 then
          ν₁.prob p.1 * (μ.prob p / (μ.map Prod.fst).prob p.1)
        else
          if p.2 = shift1 p.1 then ν₁.prob p.1 else 0
      nonneg := fun p => by
        split_ifs with h1 h2
        · exact mul_nonneg (ν₁.nonneg p.1) (div_nonneg (μ.nonneg p) h1.le)
        · exact ν₁.nonneg p.1
        · exact le_rfl
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ x : Fin (2 ^ n),
            ∑ x' : Fin (2 ^ n),
              (if 0 < (μ.map Prod.fst).prob x then
                ν₁.prob x * (μ.prob (x, x') / (μ.map Prod.fst).prob x)
              else if x' = shift1 x then ν₁.prob x else 0) = ν₁.prob x := by
          intro x
          by_cases hx : 0 < (μ.map Prod.fst).prob x
          · simp only [if_pos hx]
            rw [← Finset.mul_sum, ← Finset.sum_div, ← hmarg_eq x, div_self hx.ne', mul_one]
          · simp only [if_neg hx]
            rw [Finset.sum_eq_single (shift1 x)]
            · simp
            · intro b _ hb; exact if_neg hb
            · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hinner]
        exact ν₁.sum_eq_one }
  have hν_marg : ∀ x : Fin (2 ^ n), (ν.map Prod.fst).prob x = ν₁.prob x := by
    intro x
    simp only [FinDist.map, Finset.sum_filter]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [if_true]
      by_cases hx : 0 < (μ.map Prod.fst).prob x
      · simp only [ν, if_pos hx]
        rw [← Finset.mul_sum, ← Finset.sum_div, ← hmarg_eq x, div_self hx.ne', mul_one]
      · simp only [ν, if_neg hx]
        rw [Finset.sum_eq_single (shift1 x)]
        · simp
        · intro b _ hb; exact if_neg hb
        · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha; exact Finset.sum_eq_zero (fun b _ => if_neg ha)
    · intro hm; exact absurd (Finset.mem_univ x) hm
  refine ⟨ν, fun x => by rw [hν_marg x]; exact hν₁_ent x, ?_, ?_⟩
  ·
    have htvd_eq : FinDist.tvd μ ν = FinDist.tvd (μ.map Prod.fst) ν₁ := by
      unfold FinDist.tvd
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : 0 < (μ.map Prod.fst).prob x
      · have hpt : ∀ x' : Fin (2 ^ n), |μ.prob (x, x') - ν.prob (x, x')| =
            |(μ.map Prod.fst).prob x - ν₁.prob x| * (μ.prob (x, x') / (μ.map Prod.fst).prob x) := by
          intro x'
          dsimp [ν]
          rw [if_pos hx]
          have heq : μ.prob (x, x') - ν₁.prob x * (μ.prob (x, x') / (μ.map Prod.fst).prob x) =
              ((μ.map Prod.fst).prob x - ν₁.prob x) * (μ.prob (x, x') / (μ.map Prod.fst).prob x) := by
            field_simp [hx.ne']
          rw [heq, abs_mul, abs_of_nonneg (div_nonneg (μ.nonneg _) hx.le)]
        simp_rw [hpt]
        rw [← Finset.mul_sum, ← Finset.sum_div, ← hmarg_eq x, div_self hx.ne', mul_one]
      · have hx0 : (μ.map Prod.fst).prob x = 0 :=
          le_antisymm (not_lt.mp hx) ((μ.map Prod.fst).nonneg x)
        have hμ0 : ∀ x' : Fin (2 ^ n), μ.prob (x, x') = 0 := by
          intro x'
          have hle : μ.prob (x, x') ≤ (μ.map Prod.fst).prob x := by
            rw [hmarg_eq x]
            exact Finset.single_le_sum (f := fun b => μ.prob (x, b))
              (fun b _ => μ.nonneg (x, b)) (Finset.mem_univ x')
          exact le_antisymm (hle.trans hx0.le) (μ.nonneg _)
        rw [hx0, zero_sub, abs_neg, abs_of_nonneg (ν₁.nonneg x)]
        trans (∑ x' : Fin (2 ^ n), if x' = shift1 x then ν₁.prob x else 0)
        · refine Finset.sum_congr rfl (fun x' _ => ?_)
          dsimp [ν]
          rw [hμ0 x', if_neg hx, zero_sub, abs_neg]
          split_ifs
          · exact abs_of_nonneg (ν₁.nonneg x)
          · simp
        · rw [Finset.sum_eq_single (shift1 x)]
          · simp
          · intro b _ hb; exact if_neg hb
          · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [htvd_eq]
    exact hν₁_tvd
  · intro hnofix p hp
    dsimp [ν] at hp
    by_cases hx : 0 < (μ.map Prod.fst).prob p.1
    · rw [if_pos hx] at hp
      have hμp : 0 < μ.prob p := by
        by_contra h0
        have hμ0 : μ.prob p = 0 := le_antisymm (not_lt.mp h0) (μ.nonneg p)
        rw [hμ0, zero_div, mul_zero] at hp
        exact lt_irrefl 0 hp
      exact hnofix p hμp
    · rw [if_neg hx] at hp
      have hp2 : p.2 = shift1 p.1 := by
        by_contra hne; rw [if_neg hne] at hp; exact lt_irrefl 0 hp
      rw [hp2]; exact hshift_ne p.1
noncomputable def condOnFun {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω] [DecidableEq Γ]
    (μ : FinDist Ω) (g : Ω → Γ) (γ : Γ) : FinDist Ω :=
  if hγ : 0 < (μ.map g).prob γ then
    { prob := fun x => if g x = γ then μ.prob x / (μ.map g).prob γ else 0
      nonneg := fun x => by
        split_ifs
        · exact div_nonneg (μ.nonneg x) hγ.le
        · exact le_rfl
      sum_eq_one := by
        have hsum : (∑ x : Ω, if g x = γ then μ.prob x / (μ.map g).prob γ else 0) =
            (∑ x : Ω, if g x = γ then μ.prob x else 0) / (μ.map g).prob γ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          split_ifs <;> simp
        rw [hsum]
        have hnum : (∑ x : Ω, if g x = γ then μ.prob x else 0) = (μ.map g).prob γ := by
          simp [FinDist.map, Finset.sum_filter]
        rw [hnum, div_self hγ.ne'] }
  else FinDist.univUniform
lemma condOnFun_mul {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω] [DecidableEq Γ]
    (μ : FinDist Ω) (g : Ω → Γ) (γ : Γ) (x : Ω) :
    (μ.map g).prob γ * (condOnFun μ g γ).prob x = if g x = γ then μ.prob x else 0 := by
  by_cases hγ : 0 < (μ.map g).prob γ
  · simp only [condOnFun, dif_pos hγ]
    by_cases hgx : g x = γ
    · rw [if_pos hgx, if_pos hgx, mul_div_cancel₀ _ hγ.ne']
    · rw [if_neg hgx, if_neg hgx, mul_zero]
  · have h0 : (μ.map g).prob γ = 0 := le_antisymm (not_lt.mp hγ) ((μ.map g).nonneg γ)
    rw [h0, zero_mul]
    by_cases hgx : g x = γ
    · rw [if_pos hgx]
      have hle : μ.prob x ≤ (μ.map g).prob γ := by
        simp only [FinDist.map]
        exact Finset.single_le_sum (f := fun z => μ.prob z) (fun z _ => μ.nonneg z)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx⟩)
      exact (le_antisymm (hle.trans h0.le) (μ.nonneg x)).symm
    · rw [if_neg hgx]
lemma condOnFun_support {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω] [DecidableEq Γ]
    (μ : FinDist Ω) (g : Ω → Γ) (γ : Γ) (x : Ω)
    (hγ : 0 < (μ.map g).prob γ) (hx : 0 < (condOnFun μ g γ).prob x) :
    g x = γ ∧ 0 < μ.prob x := by
  simp only [condOnFun, dif_pos hγ] at hx
  have hgx : g x = γ := by
    by_contra hne; rw [if_neg hne] at hx; exact lt_irrefl 0 hx
  rw [if_pos hgx] at hx
  refine ⟨hgx, ?_⟩
  by_contra h0
  have hμ0 : μ.prob x = 0 := le_antisymm (not_lt.mp h0) (μ.nonneg x)
  rw [hμ0, zero_div] at hx
  exact lt_irrefl 0 hx
lemma sum_condOnFun_mul {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω] [DecidableEq Γ]
    (μ : FinDist Ω) (g : Ω → Γ) (F : Ω → ℝ) :
    ∑ x : Ω, μ.prob x * F x =
      ∑ γ : Γ, (μ.map g).prob γ * ∑ x : Ω, (condOnFun μ g γ).prob x * F x := by
  symm
  calc
    ∑ γ : Γ, (μ.map g).prob γ * ∑ x : Ω, (condOnFun μ g γ).prob x * F x
      = ∑ γ : Γ, ∑ x : Ω, ((μ.map g).prob γ * (condOnFun μ g γ).prob x) * F x := by
        refine Finset.sum_congr rfl (fun γ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ x : Ω, ∑ γ : Γ, (if g x = γ then μ.prob x else 0) * F x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun γ _ => by
          rw [condOnFun_mul]))
    _ = ∑ x : Ω, μ.prob x * F x := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single (g x)]
        · simp
        · intro γ _ hne; rw [if_neg (Ne.symm hne), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ (g x)) hm
lemma event_eq_sum_condOnFun {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω] [DecidableEq Γ]
    (μ : FinDist Ω) (g : Ω → Γ) (P : Ω → Prop) [DecidablePred P] :
    μ.event P = ∑ γ : Γ, (μ.map g).prob γ * (condOnFun μ g γ).event P := by
  have h1 : ∀ ν : FinDist Ω, ν.event P = ∑ x : Ω, ν.prob x * (if P x then 1 else 0) := by
    intro ν
    simp only [FinDist.event, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
  rw [h1 μ]
  simp_rw [h1 (condOnFun μ g _)]
  exact sum_condOnFun_mul μ g (fun x => if P x then 1 else 0)
lemma sum_max_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (c e : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hsum : ∑ i ∈ s, a i ≤ c + e) :
    ∑ i ∈ s, max 0 (a i - c) ≤ e := by
  classical
  let S := s.filter (fun i => c < a i)
  have hEq : ∑ i ∈ s, max 0 (a i - c) = ∑ i ∈ S, (a i - c) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i => c < a i) s)]
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hgt : c < a i := (Finset.mem_filter.mp hi).2
      exact max_eq_right (sub_nonneg.mpr hgt.le)
    · intro i hi hnot
      have hle : a i ≤ c := not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩))
      exact max_eq_left (sub_nonpos.mpr hle)
  rw [hEq]
  by_cases hS : S.Nonempty
  · have hScard : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hsumS : ∑ i ∈ S, a i ≤ ∑ i ∈ s, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun i => c < a i) s) (fun i hi _ => ha i hi)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact he
theorem chain_rule_excess {Ω Α Γ : Type*} [Fintype Ω] [Fintype Α] [Fintype Γ]
    [Nonempty Ω] [DecidableEq Α] [DecidableEq Γ]
    (μ : FinDist Ω) (f : Ω → Α) (g : Ω → Γ)
    (C_def η : ℝ) (M s_bits : ℕ)
    (hC_nn : 0 ≤ C_def) (hη_nn : 0 ≤ η) (hM_pos : 1 ≤ M)
    (hclose : ∃ ν : FinDist Α, (∀ a : Α, ν.prob a ≤ C_def / (Fintype.card Α : ℝ)) ∧
      FinDist.tvd (μ.map f) ν ≤ η)
    (hcard : (M : ℝ) * ((2 ^ s_bits : ℕ) : ℝ) * (Fintype.card Γ : ℝ) * C_def ≤ (Fintype.card Α : ℝ)) :
    ∑ γ : Γ, (μ.map g).prob γ * excess ((condOnFun μ g γ).map f) M ≤
      (1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ) + 2 * η := by
  classical
  obtain ⟨ν, hν_le, hν_tvd⟩ := hclose
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h2s_posR : (0 : ℝ) < ((2 ^ s_bits : ℕ) : ℝ) := by positivity
  by_cases hΓ : Fintype.card Γ = 0
  · haveI : IsEmpty Γ := Fintype.card_eq_zero_iff.mp hΓ
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  have hΓ_posR : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΓ)
  have hΑ_posR : (0 : ℝ) < (Fintype.card Α : ℝ) := by
    by_contra h0
    have hΑ0 : Fintype.card Α = 0 := by
      have : (Fintype.card Α : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      exact_mod_cast this
    haveI : IsEmpty Α := Fintype.card_eq_zero_iff.mp hΑ0
    exact IsEmpty.false (f (Classical.arbitrary Ω))
  let thresh : ℝ := (1 : ℝ) / (((2 ^ s_bits : ℕ) : ℝ) * (Fintype.card Γ : ℝ))
  let Good : Finset Γ := Finset.univ.filter (fun γ => thresh ≤ (μ.map g).prob γ)
  let Bad : Finset Γ := Finset.univ.filter (fun γ => ¬ (thresh ≤ (μ.map g).prob γ))
  have hsplit : ∑ γ : Γ, (μ.map g).prob γ * excess ((condOnFun μ g γ).map f) M =
      (∑ γ ∈ Bad, (μ.map g).prob γ * excess ((condOnFun μ g γ).map f) M) +
      (∑ γ ∈ Good, (μ.map g).prob γ * excess ((condOnFun μ g γ).map f) M) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  rw [hsplit]
  have hBad : ∑ γ ∈ Bad, (μ.map g).prob γ * excess ((condOnFun μ g γ).map f) M ≤
      (1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ) := by
    calc
      ∑ γ ∈ Bad, (μ.map g).prob γ * excess ((condOnFun μ g γ).map f) M
        ≤ ∑ γ ∈ Bad, (μ.map g).prob γ * 1 :=
          Finset.sum_le_sum (fun γ _ =>
            mul_le_mul_of_nonneg_left (excess_le_one _ M) ((μ.map g).nonneg γ))
      _ ≤ ∑ _γ ∈ Bad, thresh := by
          refine Finset.sum_le_sum (fun γ hγ => ?_)
          rw [mul_one]
          exact le_of_lt (not_le.mp (Finset.mem_filter.mp hγ).2)
      _ = (Bad.card : ℝ) * thresh := by simp
      _ ≤ (Fintype.card Γ : ℝ) * thresh := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_univ Bad)
      _ = (1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ) := by
          dsimp [thresh]
          field_simp [h2s_posR.ne', hΓ_posR.ne']
  have hGood : ∑ γ ∈ Good, (μ.map g).prob γ * excess ((condOnFun μ g γ).map f) M ≤ 2 * η := by
    have hjoint_prob : ∀ (γ : Γ) (a : Α),
        (μ.map g).prob γ * ((condOnFun μ g γ).map f).prob a =
          μ.event (fun x => f x = a ∧ g x = γ) := by
      intro γ a
      have hmap_eq : ((condOnFun μ g γ).map f).prob a =
          ∑ x : Ω, if f x = a then (condOnFun μ g γ).prob x else 0 := by
        simp [FinDist.map, Finset.sum_filter]
      rw [hmap_eq, Finset.mul_sum]
      simp only [FinDist.event, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hfx : f x = a
      · rw [if_pos hfx, condOnFun_mul]
        by_cases hgx : g x = γ <;> simp [hfx, hgx]
      · rw [if_neg hfx, mul_zero]
        have : ¬ (f x = a ∧ g x = γ) := fun h => hfx h.1
        rw [if_neg this]
    have hGood_eq : ∑ γ ∈ Good, (μ.map g).prob γ * excess ((condOnFun μ g γ).map f) M =
        ∑ a : Α, ∑ γ ∈ Good, max 0 (μ.event (fun x => f x = a ∧ g x = γ) - (μ.map g).prob γ / (M : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      unfold excess
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [mul_max_of_nonneg _ _ ((μ.map g).nonneg γ), mul_zero, mul_sub, hjoint_prob γ a]
      congr 2; ring
    rw [hGood_eq]
    have hthresh_div : ∀ γ ∈ Good, C_def / (Fintype.card Α : ℝ) ≤ (μ.map g).prob γ / (M : ℝ) := by
      intro γ hγ
      have hge : thresh ≤ (μ.map g).prob γ := (Finset.mem_filter.mp hγ).2
      rw [div_le_div_iff₀ hΑ_posR hM_posR]
      have h1 : C_def * (M : ℝ) ≤ (Fintype.card Α : ℝ) * thresh := by
        dsimp [thresh]
        rw [mul_one_div, le_div_iff₀ (mul_pos h2s_posR hΓ_posR)]
        linarith
      nlinarith
    calc
      ∑ a : Α, ∑ γ ∈ Good, max 0 (μ.event (fun x => f x = a ∧ g x = γ) - (μ.map g).prob γ / (M : ℝ))
        ≤ ∑ a : Α, ∑ γ ∈ Good, max 0 (μ.event (fun x => f x = a ∧ g x = γ) - C_def / (Fintype.card Α : ℝ)) := by
          refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun γ hγ => ?_))
          exact max_le_max_left 0 (sub_le_sub_left (hthresh_div γ hγ) _)
      _ ≤ ∑ a : Α, max 0 ((μ.map f).prob a - C_def / (Fintype.card Α : ℝ)) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          refine sum_max_sub_le Good (fun γ => μ.event (fun x => f x = a ∧ g x = γ))
            (C_def / (Fintype.card Α : ℝ))
            (max 0 ((μ.map f).prob a - C_def / (Fintype.card Α : ℝ)))
            (fun γ _ => Finset.sum_nonneg (fun x _ => μ.nonneg x))
            (div_nonneg hC_nn hΑ_posR.le) (le_max_left _ _) ?_
          have hsum_le : ∑ γ ∈ Good, μ.event (fun x => f x = a ∧ g x = γ) ≤ (μ.map f).prob a := by
            calc
              ∑ γ ∈ Good, μ.event (fun x => f x = a ∧ g x = γ)
                ≤ ∑ γ : Γ, μ.event (fun x => f x = a ∧ g x = γ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ => Finset.sum_nonneg (fun x _ => μ.nonneg x))
              _ = (μ.map f).prob a := by
                  simp only [FinDist.event, FinDist.map, Finset.sum_filter]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun x _ => ?_)
                  rw [Finset.sum_eq_single (g x)]
                  · by_cases hfx : f x = a <;> simp [hfx]
                  · intro γ _ hne; have : ¬ (f x = a ∧ g x = γ) := fun h => hne h.2.symm; simp [this]
                  · intro hm; exact absurd (Finset.mem_univ (g x)) hm
          have h2 : (μ.map f).prob a ≤ C_def / (Fintype.card Α : ℝ) +
              max 0 ((μ.map f).prob a - C_def / (Fintype.card Α : ℝ)) := by
            linarith [le_max_right (0 : ℝ) ((μ.map f).prob a - C_def / (Fintype.card Α : ℝ))]
          linarith
      _ ≤ ∑ a : Α, |(μ.map f).prob a - ν.prob a| := by
          refine Finset.sum_le_sum (fun a _ => max_le (abs_nonneg _) ?_)
          have := hν_le a
          have := le_abs_self ((μ.map f).prob a - ν.prob a)
          linarith
      _ = 2 * FinDist.tvd (μ.map f) ν := by unfold FinDist.tvd; ring
      _ ≤ 2 * η := by linarith
  linarith
theorem chain_rule_minEntropy {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω] [DecidableEq Γ]
    (μ : FinDist Ω) (g : Ω → Γ) (K δ : ℝ) (hK_pos : 0 < K) (hδ_pos : 0 < δ)
    (hμ : ∀ x : Ω, μ.prob x ≤ 1 / K) :
    (∑ γ ∈ Finset.univ.filter (fun γ : Γ =>
      ¬ ∀ x : Ω, (condOnFun μ g γ).prob x ≤ (Fintype.card Γ : ℝ) / (δ * K)),
      (μ.map g).prob γ) ≤ δ := by
  by_cases hΓ : Fintype.card Γ = 0
  · haveI : IsEmpty Γ := Fintype.card_eq_zero_iff.mp hΓ
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]
    exact hδ_pos.le
  have hΓ_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΓ)
  let Bad := Finset.univ.filter (fun γ : Γ =>
    ¬ ∀ x : Ω, (condOnFun μ g γ).prob x ≤ (Fintype.card Γ : ℝ) / (δ * K))
  have hBad_lt : ∀ γ ∈ Bad, (μ.map g).prob γ ≤ δ / (Fintype.card Γ : ℝ) := by
    intro γ hγ
    by_contra hgt
    push_neg at hgt
    have hγ_pos : 0 < (μ.map g).prob γ := lt_trans (div_pos hδ_pos hΓ_pos) hgt
    have hgood : ∀ x : Ω, (condOnFun μ g γ).prob x ≤ (Fintype.card Γ : ℝ) / (δ * K) := by
      intro x
      simp only [condOnFun, dif_pos hγ_pos]
      by_cases hgx : g x = γ
      · rw [if_pos hgx]
        calc
          μ.prob x / (μ.map g).prob γ
            ≤ (1 / K) / (δ / (Fintype.card Γ : ℝ)) := by
              have h1 : μ.prob x / (μ.map g).prob γ ≤ (1 / K) / (μ.map g).prob γ :=
                div_le_div_of_nonneg_right (hμ x) hγ_pos.le
              have h2 : (1 / K) / (μ.map g).prob γ ≤ (1 / K) / (δ / (Fintype.card Γ : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (div_pos hδ_pos hΓ_pos) hgt.le
              exact h1.trans h2
          _ = (Fintype.card Γ : ℝ) / (δ * K) := by field_simp [hK_pos.ne', hδ_pos.ne', hΓ_pos.ne']
      · rw [if_neg hgx]; positivity
    exact (Finset.mem_filter.mp hγ).2 hgood
  calc
    ∑ γ ∈ Bad, (μ.map g).prob γ
      ≤ ∑ _γ ∈ Bad, δ / (Fintype.card Γ : ℝ) := Finset.sum_le_sum hBad_lt
    _ = (Bad.card : ℝ) * (δ / (Fintype.card Γ : ℝ)) := by simp
    _ ≤ (Fintype.card Γ : ℝ) * (δ / (Fintype.card Γ : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ Bad)
    _ = δ := mul_div_cancel₀ δ hΓ_pos.ne'

lemma pv_strong_flat_excess (k r b m w : ℕ)
    (hm_pos : 1 ≤ m) (hb_le : b ≤ bfWidth k) (hmb_ge : bfWidth k ≤ m * b)
    (hw_le : w ≤ 3 ^ r * bfWidth k)
    (A : Finset (Fin (2 ^ w))) (hA : A.Nonempty) :
    let L := bfWidth k
    let n₀ := 3 ^ r
    let t_hit := 1 + m * (2 ^ b - 1) * n₀
    let M := 2 ^ (m * b - L)
    ((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
      ∑ s : Fin (2 ^ L),
        excess ((FinDist.uniform A hA).map
          (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * L))))) M
      ≤ 2 * (((2 ^ (m * b) : ℕ) : ℝ) / (A.card : ℝ) + (t_hit : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
  classical
  intro L n₀ t_hit M
  let u := 2 ^ (3 ^ r * bfWidth k + m * bfWidth k + 2 * bfWidth k)
  have hu : 3 ^ r * (2 * 3 ^ k) + m * (2 * 3 ^ k) + 2 * (2 * 3 ^ k) ≤ u.size := by
    dsimp only [u, bfWidth]; rw [Nat.size_pow]; omega
  let ANat : Finset ℕ := A.image Fin.val
  have hANat_card : ANat.card = A.card := Finset.card_image_of_injective A Fin.val_injective
  have hANat_lt : ∀ a ∈ ANat, a < 2 ^ w := by
    intro a ha; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.isLt
  have hANat_pos : 1 ≤ ANat.card := by rw [hANat_card]; exact Finset.card_pos.mpr hA
  have hbound := PVOracle.pv_flat k r b m w u hm_pos hb_le hmb_ge hw_le hu ANat hANat_lt hANat_pos
  dsimp only at hbound
  rw [hANat_card] at hbound
  have h2L_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hA_posR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
  have hscale : ((2 ^ L : ℕ) : ℝ) * (A.card : ℝ) * (M : ℝ) *
      (((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
        ∑ s : Fin (2 ^ L), excess ((FinDist.uniform A hA).map
          (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * L))))) M) =
      (((∑ s ∈ Finset.range (2 ^ L), ∑ z ∈ Finset.range (2 ^ (m * L)),
        (M * (ANat.filter fun x => PVOracle.pv ((k, r, b), (m, x, s), u) = z).card - A.card) : ℕ) : ℝ)) := by
    have hmul : ((2 ^ L : ℕ) : ℝ) * (A.card : ℝ) * (M : ℝ) *
        (((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
          ∑ s : Fin (2 ^ L), excess ((FinDist.uniform A hA).map
            (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * L))))) M) =
        ∑ s : Fin (2 ^ L), (A.card : ℝ) * (M : ℝ) * excess ((FinDist.uniform A hA).map
          (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * L))))) M := by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl (fun s _ => ?_); field_simp [h2L_pos.ne']
    rw [hmul]; simp only [Nat.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun s => ∑ z ∈ Finset.range (2 ^ (m * L)),
      ((M * (ANat.filter fun x => PVOracle.pv ((k, r, b), (m, x, s), u) = z).card - A.card : ℕ) : ℝ))]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    unfold excess
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun z =>
      ((M * (ANat.filter fun x => PVOracle.pv ((k, r, b), (m, x, s.val), u) = z).card - A.card : ℕ) : ℝ))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hcard_eq : (ANat.filter fun x => PVOracle.pv ((k, r, b), (m, x, s.val), u) = z.val).card =
        (Finset.univ.filter fun x : Fin (2 ^ w) =>
          (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * L))) = z ∧ x ∈ A).card := by
      refine Finset.card_bij (fun a ha => ⟨a, hANat_lt a (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haAN, haeq⟩ := Finset.mem_filter.mp ha
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp haAN
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext haeq, hxA⟩
      · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
      · intro x hx
        obtain ⟨_, hxeq, hxA⟩ := Finset.mem_filter.mp hx
        exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxA, rfl⟩, congrArg Fin.val hxeq⟩, Fin.ext rfl⟩
    have hprob : ((FinDist.uniform A hA).map
        (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * L))))).prob z =
        ((ANat.filter fun x => PVOracle.pv ((k, r, b), (m, x, s.val), u) = z.val).card : ℝ) / (A.card : ℝ) := by
      simp only [FinDist.map, FinDist.uniform]
      rw [hcard_eq, Finset.sum_filter]
      trans (∑ x : Fin (2 ^ w), if (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * L))) = z ∧ x ∈ A then (1 : ℝ) / (A.card : ℝ) else 0)
      · refine Finset.sum_congr rfl (fun x _ => ?_); split_ifs <;> simp_all
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hprob]
    set c := (ANat.filter fun x => PVOracle.pv ((k, r, b), (m, x, s.val), u) = z.val).card
    by_cases hle : A.card ≤ M * c
    · rw [Nat.cast_sub hle, Nat.cast_mul]
      have hnonneg : (0 : ℝ) ≤ (c : ℝ) / (A.card : ℝ) - 1 / (M : ℝ) := by
        rw [sub_nonneg, div_le_div_iff₀ hM_posR hA_posR]
        have hleR : (A.card : ℝ) ≤ (M : ℝ) * (c : ℝ) := by exact_mod_cast hle
        linarith
      rw [max_eq_right hnonneg]; field_simp [hA_posR.ne', hM_posR.ne']
    · push_neg at hle
      rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero]
      have hle0 : (c : ℝ) / (A.card : ℝ) - 1 / (M : ℝ) ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ hA_posR hM_posR]
        have hleR : (M : ℝ) * (c : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hle.le
        linarith
      rw [max_eq_left hle0, mul_zero]
  have hboundR : ((((∑ s ∈ Finset.range (2 ^ L), ∑ z ∈ Finset.range (2 ^ (m * L)),
      (M * (ANat.filter fun x => PVOracle.pv ((k, r, b), (m, x, s), u) = z).card - A.card)) : ℕ) : ℝ)) ≤
      ((2 * (2 ^ (m * b) * 2 ^ L + t_hit * A.card) * M : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hprod_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) * (A.card : ℝ) * (M : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hprod_pos
  rw [hscale]
  refine hboundR.trans (le_of_eq ?_)
  push_cast; field_simp [h2L_pos.ne', hA_posR.ne']; try ring

theorem pv_strong_deficient_excess (k r b m w K_X : ℕ)
    (hm_pos : 1 ≤ m) (hb_le : b ≤ bfWidth k) (hmb_ge : bfWidth k ≤ m * b)
    (hw_le : w ≤ 3 ^ r * bfWidth k) (hKX_pos : 1 ≤ K_X)
    (μX : FinDist (Fin (2 ^ w))) (hX_ent : ∀ x, μX.prob x ≤ (1 : ℝ) / (K_X : ℝ))
    (μS : FinDist (Fin (2 ^ bfWidth k))) (C_def : ℝ) (hC_nn : 0 ≤ C_def)
    (hS_def : ∀ s, μS.prob s ≤ C_def / ((2 ^ bfWidth k : ℕ) : ℝ)) :
    let L := bfWidth k
    let n₀ := 3 ^ r
    let t_hit := 1 + m * (2 ^ b - 1) * n₀
    let M := 2 ^ (m * b - L)
    ∑ s : Fin (2 ^ L),
      μS.prob s *
        excess (μX.map (fun x : Fin (2 ^ w) =>
          (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * L))))) M
      ≤ 2 * C_def * (((2 ^ (m * b) : ℕ) : ℝ) / (K_X : ℝ) + (t_hit : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
  classical
  intro L n₀ t_hit M
  obtain ⟨kX, wX, AX, hwX_nn, hwX_sum, hAX_card, hμX_eq⟩ := flat_decomp μX K_X hKX_pos hX_ent
  let pvFin : Fin (2 ^ w) → Fin (2 ^ L) → Fin (2 ^ (m * L)) :=
    fun x s => ⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩
  have hAX_ne : ∀ i : Fin kX, (AX i).Nonempty := fun i =>
    Finset.card_pos.mp (by rw [hAX_card i]; omega)
  have hmap_conv : ∀ (s : Fin (2 ^ L)) (z : Fin (2 ^ (m * L))),
      (μX.map (fun x => pvFin x s)).prob z =
        ∑ i : Fin kX, wX i * ((FinDist.uniform (AX i) (hAX_ne i)).map (fun x => pvFin x s)).prob z := by
    intro s z
    simp only [FinDist.map, FinDist.uniform, Finset.sum_filter]
    have hcard : ∀ i : Fin kX, ((AX i).card : ℝ) = (K_X : ℝ) := fun i => by exact_mod_cast hAX_card i
    simp_rw [hcard, hμX_eq]
    trans (∑ x : Fin (2 ^ w), ∑ i : Fin kX,
        wX i * (if pvFin x s = z then (if x ∈ AX i then (1 : ℝ) / (K_X : ℝ) else 0) else 0))
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hz : pvFin x s = z
      · simp [hz]
      · simp [hz]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  calc
    ∑ s : Fin (2 ^ L), μS.prob s * excess (μX.map (fun x => pvFin x s)) M
      ≤ ∑ s : Fin (2 ^ L), (C_def / ((2 ^ L : ℕ) : ℝ)) * excess (μX.map (fun x => pvFin x s)) M :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right (hS_def s) (excess_nonneg _ M))
    _ = C_def * (((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
          ∑ s : Fin (2 ^ L), excess (μX.map (fun x => pvFin x s)) M) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => by ring)
    _ ≤ C_def * (((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
          ∑ s : Fin (2 ^ L), ∑ i : Fin kX,
            wX i * excess ((FinDist.uniform (AX i) (hAX_ne i)).map (fun x => pvFin x s)) M) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC_nn
        exact Finset.sum_le_sum (fun s _ =>
          excess_convex (μX.map (fun x => pvFin x s)) wX
            (fun i => (FinDist.uniform (AX i) (hAX_ne i)).map (fun x => pvFin x s)) M
            hwX_nn hwX_sum (hmap_conv s))
    _ = C_def * ∑ i : Fin kX, wX i * (((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
          ∑ s : Fin (2 ^ L), excess ((FinDist.uniform (AX i) (hAX_ne i)).map (fun x => pvFin x s)) M) := by
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.mul_sum]; ring
    _ ≤ C_def * ∑ i : Fin kX, wX i *
          (2 * (((2 ^ (m * b) : ℕ) : ℝ) / (K_X : ℝ) + (t_hit : ℝ) / ((2 ^ L : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) hC_nn
        have hfl := pv_strong_flat_excess k r b m w hm_pos hb_le hmb_ge hw_le (AX i) (hAX_ne i)
        rw [hAX_card i] at hfl
        exact mul_le_mul_of_nonneg_left hfl (hwX_nn i)
    _ = 2 * C_def * (((2 ^ (m * b) : ℕ) : ℝ) / (K_X : ℝ) + (t_hit : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
        rw [← Finset.sum_mul, hwX_sum, one_mul]; ring
noncomputable def snmDistError {w d t : ℕ}
    (μX : FinDist (Fin (2 ^ w))) (μY : FinDist (Fin (2 ^ d)))
    (F : Fin (2 ^ w) → Fin (2 ^ d) → Bool)
    (G : Fin t → Fin (2 ^ w) → Fin (2 ^ d) → Bool) : ℝ :=
  ∑ y : Fin (2 ^ d), μY.prob y *
    ∑ v : Fin t → Bool,
      |μX.event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
       μX.event (fun x => F x y = false ∧ ∀ j, G j x y = v j)|
lemma snmDistError_le_one {w d t : ℕ}
    (μX : FinDist (Fin (2 ^ w))) (μY : FinDist (Fin (2 ^ d)))
    (F : Fin (2 ^ w) → Fin (2 ^ d) → Bool)
    (G : Fin t → Fin (2 ^ w) → Fin (2 ^ d) → Bool) :
    snmDistError μX μY F G ≤ 1 := by
  have hinner : ∀ y : Fin (2 ^ d),
      ∑ v : Fin t → Bool,
        |μX.event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
         μX.event (fun x => F x y = false ∧ ∀ j, G j x y = v j)| ≤ 1 := by
    intro y
    calc
      ∑ v : Fin t → Bool,
          |μX.event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
           μX.event (fun x => F x y = false ∧ ∀ j, G j x y = v j)|
        ≤ ∑ v : Fin t → Bool,
            (μX.event (fun x => F x y = true ∧ ∀ j, G j x y = v j) +
             μX.event (fun x => F x y = false ∧ ∀ j, G j x y = v j)) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          have h1 : 0 ≤ μX.event (fun x => F x y = true ∧ ∀ j, G j x y = v j) :=
            Finset.sum_nonneg (fun x _ => μX.nonneg x)
          have h2 : 0 ≤ μX.event (fun x => F x y = false ∧ ∀ j, G j x y = v j) :=
            Finset.sum_nonneg (fun x _ => μX.nonneg x)
          rw [abs_le]; constructor <;> linarith
      _ = ∑ x : Fin (2 ^ w), μX.prob x := by
          simp only [FinDist.event, Finset.sum_filter, ← Finset.sum_add_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single (fun j => G j x y)]
          · cases hFx : F x y <;> simp
          · intro v _ hv
            have hne : ¬ (∀ j, G j x y = v j) := fun h => hv (funext (fun j => (h j).symm))
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = 1 := μX.sum_eq_one
  calc
    snmDistError μX μY F G
      ≤ ∑ y : Fin (2 ^ d), μY.prob y * 1 :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hinner y) (μY.nonneg y))
    _ = 1 := by simp [μY.sum_eq_one]
lemma snmDistError_condY {w d t : ℕ} {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (μX : FinDist (Fin (2 ^ w))) (μY : FinDist (Fin (2 ^ d)))
    (F : Fin (2 ^ w) → Fin (2 ^ d) → Bool)
    (G : Fin t → Fin (2 ^ w) → Fin (2 ^ d) → Bool)
    (g : Fin (2 ^ d) → Γ) :
    snmDistError μX μY F G =
      ∑ γ : Γ, (μY.map g).prob γ * snmDistError μX (condOnFun μY g γ) F G :=
  sum_condOnFun_mul μY g (fun y =>
    ∑ v : Fin t → Bool,
      |μX.event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
       μX.event (fun x => F x y = false ∧ ∀ j, G j x y = v j)|)
lemma snmDistError_condX {w d t : ℕ} {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
    (μX : FinDist (Fin (2 ^ w))) (μY : FinDist (Fin (2 ^ d)))
    (F : Fin (2 ^ w) → Fin (2 ^ d) → Bool)
    (G : Fin t → Fin (2 ^ w) → Fin (2 ^ d) → Bool)
    (h : Fin (2 ^ w) → Δ) :
    snmDistError μX μY F G ≤
      ∑ δ : Δ, (μX.map h).prob δ * snmDistError (condOnFun μX h δ) μY F G := by
  unfold snmDistError
  have hterm : ∀ (y : Fin (2 ^ d)) (v : Fin t → Bool),
      |μX.event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
       μX.event (fun x => F x y = false ∧ ∀ j, G j x y = v j)| ≤
      ∑ δ : Δ, (μX.map h).prob δ *
        |(condOnFun μX h δ).event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
         (condOnFun μX h δ).event (fun x => F x y = false ∧ ∀ j, G j x y = v j)| := by
    intro y v
    rw [event_eq_sum_condOnFun μX h (fun x => F x y = true ∧ ∀ j, G j x y = v j),
        event_eq_sum_condOnFun μX h (fun x => F x y = false ∧ ∀ j, G j x y = v j),
        ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun δ _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg ((μX.map h).nonneg δ)]
  calc
    ∑ y : Fin (2 ^ d), μY.prob y * ∑ v : Fin t → Bool,
        |μX.event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
         μX.event (fun x => F x y = false ∧ ∀ j, G j x y = v j)|
      ≤ ∑ y : Fin (2 ^ d), μY.prob y * ∑ v : Fin t → Bool, ∑ δ : Δ, (μX.map h).prob δ *
          |(condOnFun μX h δ).event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
           (condOnFun μX h δ).event (fun x => F x y = false ∧ ∀ j, G j x y = v j)| :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun v _ => hterm y v)) (μY.nonneg y))
    _ = ∑ δ : Δ, (μX.map h).prob δ * ∑ y : Fin (2 ^ d), μY.prob y * ∑ v : Fin t → Bool,
          |(condOnFun μX h δ).event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
           (condOnFun μX h δ).event (fun x => F x y = false ∧ ∀ j, G j x y = v j)| := by
        simp_rw [Finset.mul_sum]
        trans (∑ y : Fin (2 ^ d), ∑ δ : Δ, ∑ v : Fin t → Bool,
            μY.prob y * ((μX.map h).prob δ *
              |(condOnFun μX h δ).event (fun x => F x y = true ∧ ∀ j, G j x y = v j) -
               (condOnFun μX h δ).event (fun x => F x y = false ∧ ∀ j, G j x y = v j)|))
        · refine Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun δ _ => Finset.sum_congr rfl (fun y _ =>
            Finset.sum_congr rfl (fun v _ => by ring)))
lemma snmDistError_congr_on_supp {w d t : ℕ}
    (μX : FinDist (Fin (2 ^ w))) (μY : FinDist (Fin (2 ^ d)))
    (F₁ F₂ : Fin (2 ^ w) → Fin (2 ^ d) → Bool)
    (G₁ G₂ : Fin t → Fin (2 ^ w) → Fin (2 ^ d) → Bool)
    (hF : ∀ x y, 0 < μX.prob x → 0 < μY.prob y → F₁ x y = F₂ x y)
    (hG : ∀ j x y, 0 < μX.prob x → 0 < μY.prob y → G₁ j x y = G₂ j x y) :
    snmDistError μX μY F₁ G₁ = snmDistError μX μY F₂ G₂ := by
  unfold snmDistError
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : 0 < μY.prob y
  · congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hev : ∀ b : Bool,
        μX.event (fun x => F₁ x y = b ∧ ∀ j, G₁ j x y = v j) =
        μX.event (fun x => F₂ x y = b ∧ ∀ j, G₂ j x y = v j) := by
      intro b
      simp only [FinDist.event, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : 0 < μX.prob x
      · rw [hF x y hx hy]
        have hGe : (∀ j, G₁ j x y = v j) ↔ (∀ j, G₂ j x y = v j) :=
          forall_congr' (fun j => by rw [hG j x y hx hy])
        simp [hGe]
      · have hx0 : μX.prob x = 0 := le_antisymm (not_lt.mp hx) (μX.nonneg x)
        simp [hx0]
    rw [hev true, hev false]
  · have hy0 : μY.prob y = 0 := le_antisymm (not_lt.mp hy) (μY.nonneg y)
    rw [hy0, zero_mul, zero_mul]
set_option maxHeartbeats 600000 in
theorem nmExt_round_tvd {w d n m M : ℕ} {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
    (hn1 : 1 ≤ n) (hM_pos : 1 ≤ M) (hM_le : M ≤ 2 ^ n)
    (nmExt : ℕ × ℕ × ℕ → ℕ) (ε : ℝ) (hε_nn : 0 ≤ ε)
    (hnm_lt : ∀ x < 2 ^ n, ∀ y < 2 ^ n, nmExt (2 ^ n, x, y) < 2 ^ m)
    (hnm : ∀ (A B : Finset ℕ),
      (∀ a ∈ A, a < 2 ^ n) → (∀ b ∈ B, b < 2 ^ n) →
      M ≤ A.card → M ≤ B.card →
      ∀ (f g : ℕ → ℕ),
        (∀ x < 2 ^ n, f x < 2 ^ n) → (∀ y < 2 ^ n, g y < 2 ^ n) →
        ((∀ x < 2 ^ n, f x ≠ x) ∨ (∀ y < 2 ^ n, g y ≠ y)) →
        (∑ x ∈ A, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          |(2 ^ m : ℝ) * ((B.filter fun y =>
              nmExt (2 ^ n, x, y) = w ∧ nmExt (2 ^ n, f x, g y) = w').card : ℝ) -
            ((B.filter fun y => nmExt (2 ^ n, f x, g y) = w').card : ℝ)|)
        ≤ 2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m : ℝ) * ε)
    (μX : FinDist (Fin (2 ^ w))) (μY : FinDist (Fin (2 ^ d)))
    (u u' : Fin (2 ^ w) → Fin (2 ^ n)) (v v' : Fin (2 ^ d) → Fin (2 ^ n))
    (extraX : Fin (2 ^ w) → Δ)
    (hv_diff : ∀ y : Fin (2 ^ d), 0 < μY.prob y → v' y ≠ v y) :
    let nmFin : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ m) :=
      fun a b => ⟨nmExt (2 ^ n, a.val, b.val), hnm_lt a.val a.isLt b.val b.isLt⟩
    let hX : Fin (2 ^ w) → (Fin (2 ^ n) × Fin (2 ^ n)) × Δ :=
      fun x => ((u x, u' x), extraX x)
    ∑ δ : (Fin (2 ^ n) × Fin (2 ^ n)) × Δ, (μX.map hX).prob δ *
      ∑ r' : Fin (2 ^ m),
        (μY.map (fun y => nmFin δ.1.2 (v' y))).prob r' *
          FinDist.tvd
            ((condOnFun μY (fun y => nmFin δ.1.2 (v' y)) r').map (fun y => nmFin δ.1.1 (v y)))
            FinDist.univUniform
      ≤ ε + 2 * excess (μX.map u) M + 2 * excess (μY.map v) M := by
  classical
  intro nmFin hX
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  let μXj : FinDist (Fin (2 ^ n) × Fin (2 ^ n)) := μX.map (fun x => (u x, u' x))
  let μYj : FinDist (Fin (2 ^ n) × Fin (2 ^ n)) := μY.map (fun y => (v y, v' y))
  have hlhs_collapse :
      (∑ δ : (Fin (2 ^ n) × Fin (2 ^ n)) × Δ, (μX.map hX).prob δ *
        ∑ r' : Fin (2 ^ m),
          (μY.map (fun y => nmFin δ.1.2 (v' y))).prob r' *
            FinDist.tvd
              ((condOnFun μY (fun y => nmFin δ.1.2 (v' y)) r').map (fun y => nmFin δ.1.1 (v y)))
              FinDist.univUniform) =
      (1 / (2 * (2 ^ m : ℝ))) *
        ∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          |(2 ^ m : ℝ) * (μXj.prod μYj).event (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
              nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
            (μXj.prod μYj).event (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')| := by
    have hsumΔ : ∀ p : Fin (2 ^ n) × Fin (2 ^ n),
        ∑ d₀ : Δ, (μX.map hX).prob (p, d₀) = μXj.prob p := by
      intro p
      simp only [FinDist.map, hX, μXj, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_eq_single (extraX x)]
      · simp
      · intro d₀ _ hd₀
        have : ¬ (((u x, u' x), extraX x) = (p, d₀)) := fun h => hd₀ (Prod.mk.inj h).2.symm
        rw [if_neg this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Fintype.sum_prod_type]
    have hstep1 :
        ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ d₀ : Δ, (μX.map hX).prob (p, d₀) *
          ∑ r' : Fin (2 ^ m),
            (μY.map (fun y => nmFin p.2 (v' y))).prob r' *
              FinDist.tvd
                ((condOnFun μY (fun y => nmFin p.2 (v' y)) r').map (fun y => nmFin p.1 (v y)))
                FinDist.univUniform =
        ∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), μXj.prob (a, a') *
          ∑ r' : Fin (2 ^ m),
            (μY.map (fun y => nmFin a' (v' y))).prob r' *
              FinDist.tvd
                ((condOnFun μY (fun y => nmFin a' (v' y)) r').map (fun y => nmFin a (v y)))
                FinDist.univUniform := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
      rw [← Finset.sum_mul, hsumΔ (a, a')]
    rw [hstep1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    have hrange : ∀ (F : ℕ → ℝ),
        ∑ r : Fin (2 ^ m), F r.val = ∑ w ∈ Finset.range (2 ^ m), F w := by
      intro F
      rw [Fin.sum_univ_eq_sum_range]
    rw [← hrange, Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r' _ => ?_)
    rw [← hrange, Finset.mul_sum]
    unfold FinDist.tvd
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have h1 : (μXj.prod μYj).event (fun pq =>
        pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = r.val ∧
        nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = r'.val) =
        μXj.prob (a, a') *
          ((μY.map (fun y => nmFin a' (v' y))).prob r' *
            ((condOnFun μY (fun y => nmFin a' (v' y)) r').map (fun y => nmFin a (v y))).prob r) := by
      have hcond : (μY.map (fun y => nmFin a' (v' y))).prob r' *
          ((condOnFun μY (fun y => nmFin a' (v' y)) r').map (fun y => nmFin a (v y))).prob r =
          μY.event (fun y => nmFin a (v y) = r ∧ nmFin a' (v' y) = r') := by
        have hmap_eq : ((condOnFun μY (fun y => nmFin a' (v' y)) r').map (fun y => nmFin a (v y))).prob r =
            ∑ y : Fin (2 ^ d), if nmFin a (v y) = r then (condOnFun μY (fun y => nmFin a' (v' y)) r').prob y else 0 := by
          simp [FinDist.map, Finset.sum_filter]
        rw [hmap_eq, Finset.mul_sum]
        simp only [FinDist.event, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases h1 : nmFin a (v y) = r
        · rw [if_pos h1, condOnFun_mul]
          by_cases h2 : nmFin a' (v' y) = r' <;> simp [h1, h2]
        · rw [if_neg h1, mul_zero, if_neg (fun h => h1 h.1)]
      rw [hcond]
      simp only [FinDist.event, FinDist.prod, Finset.sum_filter]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (a, a')]
      · have hpull : (∑ q : Fin (2 ^ n) × Fin (2 ^ n),
            if ((a, a'), q).1 = (a, a') ∧ nmExt (2 ^ n, ((a, a'), q).1.1.val, ((a, a'), q).2.1.val) = r.val ∧
              nmExt (2 ^ n, ((a, a'), q).1.2.val, ((a, a'), q).2.2.val) = r'.val
            then μXj.prob ((a, a'), q).1 * μYj.prob ((a, a'), q).2 else 0) =
            μXj.prob (a, a') * ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
              if nmExt (2 ^ n, a.val, q.1.val) = r.val ∧ nmExt (2 ^ n, a'.val, q.2.val) = r'.val
              then μYj.prob q else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          dsimp only
          by_cases hq : nmExt (2 ^ n, a.val, q.1.val) = r.val ∧ nmExt (2 ^ n, a'.val, q.2.val) = r'.val <;>
            simp [hq]
        rw [hpull]
        congr 1
        simp only [μYj, FinDist.map, Finset.sum_filter]
        trans (∑ y : Fin (2 ^ d), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
            if (v y, v' y) = q then
              (if nmExt (2 ^ n, a.val, q.1.val) = r.val ∧ nmExt (2 ^ n, a'.val, q.2.val) = r'.val then μY.prob y else 0)
            else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          by_cases hq : nmExt (2 ^ n, a.val, q.1.val) = r.val ∧ nmExt (2 ^ n, a'.val, q.2.val) = r'.val
          · simp only [if_pos hq]
          · simp only [if_neg hq, Finset.sum_const_zero, ite_self]
        · refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single (v y, v' y)]
          · simp only [if_true]
            have heq1 : (nmExt (2 ^ n, a.val, (v y).val) = r.val ∧
                nmExt (2 ^ n, a'.val, (v' y).val) = r'.val) ↔
                (nmFin a (v y) = r ∧ nmFin a' (v' y) = r') := by
              constructor
              · rintro ⟨hA, hB⟩; exact ⟨Fin.ext hA, Fin.ext hB⟩
              · rintro ⟨hA, hB⟩; exact ⟨congrArg Fin.val hA, congrArg Fin.val hB⟩
            by_cases hP : nmFin a (v y) = r ∧ nmFin a' (v' y) = r'
            · rw [if_pos (heq1.mpr hP), if_pos hP]
            · rw [if_neg (fun h => hP (heq1.mp h)), if_neg hP]
          · intro q _ hq; exact if_neg (Ne.symm hq)
          · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hp; exact Finset.sum_eq_zero (fun q _ => if_neg (fun h => hp h.1))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : (μXj.prod μYj).event (fun pq =>
        pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = r'.val) =
        μXj.prob (a, a') * (μY.map (fun y => nmFin a' (v' y))).prob r' := by
      simp only [FinDist.event, FinDist.prod, Finset.sum_filter]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (a, a')]
      · have hpull : (∑ q : Fin (2 ^ n) × Fin (2 ^ n),
            if ((a, a'), q).1 = (a, a') ∧ nmExt (2 ^ n, ((a, a'), q).1.2.val, ((a, a'), q).2.2.val) = r'.val
            then μXj.prob ((a, a'), q).1 * μYj.prob ((a, a'), q).2 else 0) =
            μXj.prob (a, a') * ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
              if nmExt (2 ^ n, a'.val, q.2.val) = r'.val then μYj.prob q else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          dsimp only
          by_cases hq : nmExt (2 ^ n, a'.val, q.2.val) = r'.val <;> simp [hq]
        rw [hpull]
        congr 1
        simp only [μYj, FinDist.map, Finset.sum_filter]
        trans (∑ y : Fin (2 ^ d), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
            if (v y, v' y) = q then
              (if nmExt (2 ^ n, a'.val, q.2.val) = r'.val then μY.prob y else 0)
            else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          by_cases hq : nmExt (2 ^ n, a'.val, q.2.val) = r'.val
          · simp only [if_pos hq]
          · simp only [if_neg hq, Finset.sum_const_zero, ite_self]
        · refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single (v y, v' y)]
          · simp only [if_true]
            have heq1 : nmExt (2 ^ n, a'.val, (v' y).val) = r'.val ↔ nmFin a' (v' y) = r' :=
              ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            by_cases hP : nmFin a' (v' y) = r'
            · rw [if_pos (heq1.mpr hP), if_pos hP]
            · rw [if_neg (fun h => hP (heq1.mp h)), if_neg hP]
          · intro q _ hq; exact if_neg (Ne.symm hq)
          · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hp; exact Finset.sum_eq_zero (fun q _ => if_neg (fun h => hp h.1))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2]
    have hunif : (FinDist.univUniform (α := Fin (2 ^ m))).prob r = 1 / (2 ^ m : ℝ) := by
      simp [FinDist.univUniform]
    rw [hunif]
    have hnn1 : 0 ≤ μXj.prob (a, a') := μXj.nonneg _
    have hnn2 : 0 ≤ (μY.map (fun y => nmFin a' (v' y))).prob r' := (μY.map _).nonneg _
    have hfact :
        (2 ^ m : ℝ) * (μXj.prob (a, a') * ((μY.map (fun y => nmFin a' (v' y))).prob r' *
          ((condOnFun μY (fun y => nmFin a' (v' y)) r').map (fun y => nmFin a (v y))).prob r)) -
        μXj.prob (a, a') * (μY.map (fun y => nmFin a' (v' y))).prob r' =
        ((2 ^ m : ℝ) * μXj.prob (a, a') * (μY.map (fun y => nmFin a' (v' y))).prob r') *
          (((condOnFun μY (fun y => nmFin a' (v' y)) r').map (fun y => nmFin a (v y))).prob r -
            1 / (2 ^ m : ℝ)) := by
      field_simp [h2m_pos.ne']
    rw [hfact, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h2m_pos.le hnn1) hnn2)]
    field_simp [h2m_pos.ne']
  rw [hlhs_collapse]
  have hμXj_fst : ∀ x : Fin (2 ^ n), (μXj.map Prod.fst).prob x = (μX.map u).prob x := by
    intro x
    simp only [μXj, FinDist.map, Finset.sum_filter]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [if_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_eq_single (u' y)]
      · by_cases hu : u y = x
        · simp [hu]
        · have hne : (u y, u' y) ≠ (x, u' y) := fun h => hu (Prod.mk.inj h).1
          rw [if_neg hne, if_neg hu]
      · intro a' _ ha'
        exact if_neg (fun h => ha' (Prod.mk.inj h).2.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      exact Finset.sum_eq_zero (fun a' _ => if_neg ha)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hμYj_fst : ∀ y : Fin (2 ^ n), (μYj.map Prod.fst).prob y = (μY.map v).prob y := by
    intro y
    simp only [μYj, FinDist.map, Finset.sum_filter]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [if_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.sum_eq_single (v' z)]
      · by_cases hv : v z = y
        · simp [hv]
        · have hne : (v z, v' z) ≠ (y, v' z) := fun h => hv (Prod.mk.inj h).1
          rw [if_neg hne, if_neg hv]
      · intro b' _ hb'
        exact if_neg (fun h => hb' (Prod.mk.inj h).2.symm)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb
      exact Finset.sum_eq_zero (fun b' _ => if_neg hb)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  obtain ⟨νX, hνX_ent, hνX_tvd, _⟩ := exists_joint_minEntropy_of_excess hn1 hM_pos hM_le μXj
  obtain ⟨νY, hνY_ent, hνY_tvd, hνY_nofix⟩ := exists_joint_minEntropy_of_excess hn1 hM_pos hM_le μYj
  have hexX_eq : excess (μXj.map Prod.fst) M = excess (μX.map u) M :=
    Finset.sum_congr rfl (fun x _ => by rw [hμXj_fst x])
  have hexY_eq : excess (μYj.map Prod.fst) M = excess (μY.map v) M :=
    Finset.sum_congr rfl (fun y _ => by rw [hμYj_fst y])
  rw [hexX_eq] at hνX_tvd
  rw [hexY_eq] at hνY_tvd
  have hμYj_nofix : ∀ q : Fin (2 ^ n) × Fin (2 ^ n), 0 < μYj.prob q → q.2 ≠ q.1 := by
    intro q hq
    simp only [μYj, FinDist.map, Finset.sum_filter] at hq
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq.ne'
    have hyq : (v y, v' y) = q := by by_contra hne; rw [if_neg hne] at hy; exact hy rfl
    rw [if_pos hyq] at hy
    have hy_pos : 0 < μY.prob y := lt_of_le_of_ne (μY.nonneg y) (Ne.symm hy)
    rw [← hyq]
    exact hv_diff y hy_pos
  have hν_nm := nmExt_of_minEntropy_joint_strongPair hn1 hM_pos hM_le nmExt ε hε_nn hnm_lt hnm
    νX νY hνX_ent hνY_ent (Or.inr (hνY_nofix hμYj_nofix))
  have hprod_tvd : FinDist.tvd (μXj.prod μYj) (νX.prod νY) ≤
      FinDist.tvd μXj νX + FinDist.tvd μYj νY := by
    unfold FinDist.tvd
    have hsum : ∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
        |(μXj.prod μYj).prob pq - (νX.prod νY).prob pq| ≤
        (∑ p, |μXj.prob p - νX.prob p|) + (∑ q, |μYj.prob q - νY.prob q|) := by
      rw [Fintype.sum_prod_type]
      calc
        ∑ p, ∑ q, |μXj.prob p * μYj.prob q - νX.prob p * νY.prob q|
          ≤ ∑ p, ∑ q, (|μXj.prob p - νX.prob p| * μYj.prob q +
              νX.prob p * |μYj.prob q - νY.prob q|) := by
            refine Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => ?_))
            have heq : μXj.prob p * μYj.prob q - νX.prob p * νY.prob q =
                (μXj.prob p - νX.prob p) * μYj.prob q + νX.prob p * (μYj.prob q - νY.prob q) := by ring
            rw [heq]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg (μYj.nonneg q), abs_mul, abs_of_nonneg (νX.nonneg p)]
        _ = (∑ p, |μXj.prob p - νX.prob p| * ∑ q, μYj.prob q) +
            (∑ p, νX.prob p) * (∑ q, |μYj.prob q - νY.prob q|) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ p, |μXj.prob p - νX.prob p|) + (∑ q, |μYj.prob q - νY.prob q|) := by
            simp [μYj.sum_eq_one, νX.sum_eq_one]
    linarith
  let P₁ := μXj.prod μYj
  let P₂ := νX.prod νY
  have hpert :
      (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
        |(2 ^ m : ℝ) * P₁.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
            nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
          P₁.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')|) -
      (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
        |(2 ^ m : ℝ) * P₂.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
            nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
          P₂.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')|)
      ≤ 4 * (2 ^ m : ℝ) * FinDist.tvd P₁ P₂ := by
    have hdiff_le : ∀ (a a' : Fin (2 ^ n)) (w' w : ℕ),
        |(2 ^ m : ℝ) * P₁.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
            nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
          P₁.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')| -
        |(2 ^ m : ℝ) * P₂.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
            nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
          P₂.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')|
        ≤ (2 ^ m : ℝ) *
            (∑ pq ∈ Finset.univ.filter (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
              nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'), |P₁.prob pq - P₂.prob pq|) +
          (∑ pq ∈ Finset.univ.filter (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'), |P₁.prob pq - P₂.prob pq|) := by
      intro a a' w' w
      have h1 : ∀ (x y : ℝ), |x| - |y| ≤ |x - y| := fun x y => by
        have := abs_sub_abs_le_abs_sub x y; linarith
      refine (h1 _ _).trans ?_
      let E₁ : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)) → Prop := fun pq =>
        pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
        nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
      let E₂ : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)) → Prop := fun pq =>
        pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
      have hrew : ((2 ^ m : ℝ) * P₁.event E₁ - P₁.event E₂) -
          ((2 ^ m : ℝ) * P₂.event E₁ - P₂.event E₂) =
          (2 ^ m : ℝ) * (P₁.event E₁ - P₂.event E₁) - (P₁.event E₂ - P₂.event E₂) := by ring
      rw [hrew]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos h2m_pos]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ h2m_pos.le) ?_
      · simp only [FinDist.event, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      · simp only [FinDist.event, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    have hsum_sub :
        (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          |(2 ^ m : ℝ) * P₁.event (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
              nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
            P₁.event (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')|) -
        (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
          |(2 ^ m : ℝ) * P₂.event (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
              nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
            P₂.event (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')|) ≤
        (2 ^ m : ℝ) * (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
          ∑ w ∈ Finset.range (2 ^ m),
            ∑ pq ∈ Finset.univ.filter (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
              nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'), |P₁.prob pq - P₂.prob pq|) +
        (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
          ∑ _w ∈ Finset.range (2 ^ m),
            ∑ pq ∈ Finset.univ.filter (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'), |P₁.prob pq - P₂.prob pq|) := by
      simp_rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
            ((2 ^ m : ℝ) *
              (∑ pq ∈ Finset.univ.filter (fun pq =>
                pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
                nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'), |P₁.prob pq - P₂.prob pq|) +
            (∑ pq ∈ Finset.univ.filter (fun pq =>
              pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'), |P₁.prob pq - P₂.prob pq|)) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun a' _ =>
            Finset.sum_le_sum (fun w' _ => Finset.sum_le_sum (fun w _ => hdiff_le a a' w' w))))
        _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpart1 : (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
        ∑ w ∈ Finset.range (2 ^ m),
          ∑ pq ∈ Finset.univ.filter (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
            nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'), |P₁.prob pq - P₂.prob pq|) =
        2 * FinDist.tvd P₁ P₂ := by
      unfold FinDist.tvd
      have htot : (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
          ∑ w ∈ Finset.range (2 ^ m),
            ∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
              if pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
                nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
              then |P₁.prob pq - P₂.prob pq| else 0) =
          ∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)), |P₁.prob pq - P₂.prob pq| := by
        trans (∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
            ∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
              ∑ w ∈ Finset.range (2 ^ m),
                if pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
                  nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
                then |P₁.prob pq - P₂.prob pq| else 0)
        · have swap4 {α₁ α₂ α₃ α₄ β : Type} (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
              (s₄ : Finset α₄) (t : Finset β) (F : α₁ → α₂ → α₃ → α₄ → β → ℝ) :
              ∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ a₃ ∈ s₃, ∑ a₄ ∈ s₄, ∑ b ∈ t, F a₁ a₂ a₃ a₄ b =
              ∑ b ∈ t, ∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ a₃ ∈ s₃, ∑ a₄ ∈ s₄, F a₁ a₂ a₃ a₄ b := by
            trans (∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ a₃ ∈ s₃, ∑ b ∈ t, ∑ a₄ ∈ s₄, F a₁ a₂ a₃ a₄ b)
            · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
            trans (∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, ∑ b ∈ t, ∑ a₃ ∈ s₃, ∑ a₄ ∈ s₄, F a₁ a₂ a₃ a₄ b)
            · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
            trans (∑ a₁ ∈ s₁, ∑ b ∈ t, ∑ a₂ ∈ s₂, ∑ a₃ ∈ s₃, ∑ a₄ ∈ s₄, F a₁ a₂ a₃ a₄ b)
            · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            exact Finset.sum_comm
          exact swap4 _ _ _ _ _ _
        · refine Finset.sum_congr rfl (fun pq _ => ?_)
          rw [Finset.sum_eq_single pq.1.1]
          · rw [Finset.sum_eq_single pq.1.2]
            · rw [Finset.sum_eq_single (nmExt (2 ^ n, pq.1.2.val, pq.2.2.val))]
              · rw [Finset.sum_eq_single (nmExt (2 ^ n, pq.1.1.val, pq.2.1.val))]
                · simp
                · intro w _ hw; rw [if_neg (fun h => hw h.2.1.symm)]
                · intro hm; exact absurd (Finset.mem_range.mpr (hnm_lt _ pq.1.1.isLt _ pq.2.1.isLt)) hm
              · intro w' _ hw'
                exact Finset.sum_eq_zero (fun w _ => if_neg (fun h => hw' h.2.2.symm))
              · intro hm; exact absurd (Finset.mem_range.mpr (hnm_lt _ pq.1.2.isLt _ pq.2.2.isLt)) hm
            · intro a' _ ha'
              exact Finset.sum_eq_zero (fun w' _ => Finset.sum_eq_zero (fun w _ =>
                if_neg (fun h => ha' (congrArg Prod.snd h.1).symm)))
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro a _ ha
            exact Finset.sum_eq_zero (fun a' _ => Finset.sum_eq_zero (fun w' _ =>
              Finset.sum_eq_zero (fun w _ => if_neg (fun h => ha (congrArg Prod.fst h.1).symm))))
          · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [Finset.sum_filter]
      rw [htot]; ring
    have hpart2 : (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
        ∑ _w ∈ Finset.range (2 ^ m),
          ∑ pq ∈ Finset.univ.filter (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'), |P₁.prob pq - P₂.prob pq|) =
        2 * (2 ^ m : ℝ) * FinDist.tvd P₁ P₂ := by
      simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum]
      have htot : (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
          ∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
            if pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
            then |P₁.prob pq - P₂.prob pq| else 0) =
          2 * FinDist.tvd P₁ P₂ := by
        unfold FinDist.tvd
        trans (∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
            ∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
              if pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
              then |P₁.prob pq - P₂.prob pq| else 0)
        · trans (∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n),
              ∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
                ∑ w' ∈ Finset.range (2 ^ m),
                  if pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
                  then |P₁.prob pq - P₂.prob pq| else 0)
          · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          trans (∑ a : Fin (2 ^ n),
              ∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
                ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
                  if pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
                  then |P₁.prob pq - P₂.prob pq| else 0)
          · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          exact Finset.sum_comm
        · have heq : (∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)),
              ∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m),
                if pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w'
                then |P₁.prob pq - P₂.prob pq| else 0) =
              ∑ pq : (Fin (2 ^ n) × Fin (2 ^ n)) × (Fin (2 ^ n) × Fin (2 ^ n)), |P₁.prob pq - P₂.prob pq| := by
            refine Finset.sum_congr rfl (fun pq _ => ?_)
            rw [Finset.sum_eq_single pq.1.1]
            · rw [Finset.sum_eq_single pq.1.2]
              · rw [Finset.sum_eq_single (nmExt (2 ^ n, pq.1.2.val, pq.2.2.val))]
                · simp
                · intro w' _ hw'; rw [if_neg (fun h => hw' h.2.symm)]
                · intro hm; exact absurd (Finset.mem_range.mpr (hnm_lt _ pq.1.2.isLt _ pq.2.2.isLt)) hm
              · intro a' _ ha'
                exact Finset.sum_eq_zero (fun w' _ => if_neg (fun h => ha' (congrArg Prod.snd h.1).symm))
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro a _ ha
              exact Finset.sum_eq_zero (fun a' _ => Finset.sum_eq_zero (fun w' _ =>
                if_neg (fun h => ha (congrArg Prod.fst h.1).symm)))
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [heq]; ring
      simp_rw [Finset.sum_filter]
      rw [htot]; ring
    rw [hpart1, hpart2] at hsum_sub
    linarith
  have htot :
      ∑ a : Fin (2 ^ n), ∑ a' : Fin (2 ^ n), ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
        |(2 ^ m : ℝ) * P₁.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.1.val, pq.2.1.val) = w ∧
            nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w') -
          P₁.event (fun pq =>
            pq.1 = (a, a') ∧ nmExt (2 ^ n, pq.1.2.val, pq.2.2.val) = w')|
      ≤ 2 * (2 ^ m : ℝ) * (ε + 2 * excess (μX.map u) M + 2 * excess (μY.map v) M) := by
    have h1 : FinDist.tvd P₁ P₂ ≤ excess (μX.map u) M + excess (μY.map v) M :=
      hprod_tvd.trans (add_le_add hνX_tvd hνY_tvd)
    nlinarith
  calc
    (1 / (2 * (2 ^ m : ℝ))) * _
      ≤ (1 / (2 * (2 ^ m : ℝ))) *
          (2 * (2 ^ m : ℝ) * (ε + 2 * excess (μX.map u) M + 2 * excess (μY.map v) M)) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = ε + 2 * excess (μX.map u) M + 2 * excess (μY.map v) M := by field_simp [h2m_pos.ne']
end LeafC
end

section
namespace LeafC
variable [PVOracle]
open Erdos78CZ16 LeafA
lemma tvd_map_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ ν : FinDist α) (f : α → β) :
    FinDist.tvd (μ.map f) (ν.map f) ≤ FinDist.tvd μ ν := by
  unfold FinDist.tvd
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ∑ b : β, |(μ.map f).prob b - (ν.map f).prob b|
      = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun a => f a = b), (μ.prob a - ν.prob a)| := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        simp only [FinDist.map, Finset.sum_sub_distrib]
    _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), |μ.prob a - ν.prob a| :=
        Finset.sum_le_sum (fun b _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ a : α, |μ.prob a - ν.prob a| := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_eq_single (f a)]
        · simp
        · intro b _ hb; exact if_neg (Ne.symm hb)
        · intro hm; exact absurd (Finset.mem_univ _) hm
lemma tvd_map_le_of_prob_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ ν : FinDist α) (ρ : FinDist β) (f : α → β)
    (hρ : ∀ b : β, (ν.map f).prob b = ρ.prob b) :
    FinDist.tvd (μ.map f) ρ ≤ FinDist.tvd μ ν := by
  have heq : FinDist.tvd (μ.map f) ρ = FinDist.tvd (μ.map f) (ν.map f) := by
    unfold FinDist.tvd
    congr 1
    exact Finset.sum_congr rfl (fun b _ => by rw [hρ b])
  rw [heq]
  exact tvd_map_le μ ν f
lemma mod_fiber_card {n m : ℕ} (hm : m ≤ n) (b : Fin (2 ^ m)) :
    (Finset.univ.filter (fun a : Fin (2 ^ n) => a.val % 2 ^ m = b.val)).card = 2 ^ (n - m) := by
  have hpow : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hm]
  let g : Fin (2 ^ (n - m)) → Fin (2 ^ n) := fun q =>
    ⟨b.val + q.val * 2 ^ m, by
      have h1 : b.val < 2 ^ m := b.isLt
      have h2 : q.val + 1 ≤ 2 ^ (n - m) := q.isLt
      have h3 : (q.val + 1) * 2 ^ m ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_right _ h2
      rw [hpow]; linarith⟩
  have hginj : Function.Injective g := by
    intro q₁ q₂ h
    have hv := congrArg Fin.val h
    dsimp [g] at hv
    have hmul : q₁.val * 2 ^ m = q₂.val * 2 ^ m := by omega
    have h2m : 0 < 2 ^ m := by positivity
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right h2m hmul)
  have hEq : Finset.univ.filter (fun a : Fin (2 ^ n) => a.val % 2 ^ m = b.val) =
      Finset.univ.image g := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha
      have hq_lt : a.val / 2 ^ m < 2 ^ (n - m) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hm]
        exact a.isLt
      refine ⟨⟨a.val / 2 ^ m, hq_lt⟩, Fin.ext ?_⟩
      dsimp [g]
      have hdm := Nat.div_add_mod a.val (2 ^ m)
      rw [ha] at hdm
      linarith
    · rintro ⟨q, rfl⟩
      dsimp [g]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  rw [hEq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
lemma div_fiber_card {n m : ℕ} (hm : m ≤ n) (b : Fin (2 ^ m)) :
    (Finset.univ.filter (fun a : Fin (2 ^ n) => a.val / 2 ^ (n - m) = b.val)).card = 2 ^ (n - m) := by
  have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  let g : Fin (2 ^ (n - m)) → Fin (2 ^ n) := fun r =>
    ⟨r.val + b.val * 2 ^ (n - m), by
      have h1 : r.val < 2 ^ (n - m) := r.isLt
      have h2 : b.val + 1 ≤ 2 ^ m := b.isLt
      have h3 : (b.val + 1) * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_right _ h2
      rw [hpow]; linarith⟩
  have hginj : Function.Injective g := by
    intro r₁ r₂ h
    have hv := congrArg Fin.val h
    dsimp [g] at hv
    exact Fin.ext (by omega)
  have hEq : Finset.univ.filter (fun a : Fin (2 ^ n) => a.val / 2 ^ (n - m) = b.val) =
      Finset.univ.image g := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha
      refine ⟨⟨a.val % 2 ^ (n - m), Nat.mod_lt _ (by positivity)⟩, Fin.ext ?_⟩
      dsimp [g]
      have hdm := Nat.div_add_mod a.val (2 ^ (n - m))
      rw [ha] at hdm
      linarith
    · rintro ⟨r, rfl⟩
      dsimp [g]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt r.isLt, zero_add]
  rw [hEq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
lemma map_mod_prob_le {n m : ℕ} (hm : m ≤ n) (ν : FinDist (Fin (2 ^ n))) (C : ℝ) (hC : 0 ≤ C)
    (hν : ∀ a : Fin (2 ^ n), ν.prob a ≤ C / ((2 ^ n : ℕ) : ℝ)) (b : Fin (2 ^ m)) :
    (ν.map (fun a : Fin (2 ^ n) => (⟨a.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)))).prob b ≤
      C / ((2 ^ m : ℕ) : ℝ) := by
  simp only [FinDist.map]
  have hfilt : (Finset.univ.filter (fun a : Fin (2 ^ n) =>
      (⟨a.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = b)) =
      Finset.univ.filter (fun a : Fin (2 ^ n) => a.val % 2 ^ m = b.val) := by
    ext a; simp [Fin.ext_iff]
  rw [hfilt]
  calc
    ∑ a ∈ Finset.univ.filter (fun a : Fin (2 ^ n) => a.val % 2 ^ m = b.val), ν.prob a
      ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin (2 ^ n) => a.val % 2 ^ m = b.val), C / ((2 ^ n : ℕ) : ℝ) :=
        Finset.sum_le_sum (fun a _ => hν a)
    _ = ((2 ^ (n - m) : ℕ) : ℝ) * (C / ((2 ^ n : ℕ) : ℝ)) := by
        rw [Finset.sum_const, mod_fiber_card hm b, nsmul_eq_mul]
    _ = C / ((2 ^ m : ℕ) : ℝ) := by
        have hpow : ((2 ^ n : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((2 ^ (n - m) : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ n = 2 ^ m * 2 ^ (n - m) by rw [← pow_add, Nat.add_sub_cancel' hm])
        have h2m : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
        have h2nm : ((2 ^ (n - m) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hpow]; field_simp [h2m, h2nm]
lemma map_div_prob_le {n m : ℕ} (hm : m ≤ n) (ν : FinDist (Fin (2 ^ n))) (C : ℝ) (hC : 0 ≤ C)
    (hν : ∀ a : Fin (2 ^ n), ν.prob a ≤ C / ((2 ^ n : ℕ) : ℝ)) (b : Fin (2 ^ m)) :
    (ν.map (fun a : Fin (2 ^ n) =>
      (⟨a.val / 2 ^ (n - m), by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hm]; exact a.isLt⟩ : Fin (2 ^ m)))).prob b ≤
      C / ((2 ^ m : ℕ) : ℝ) := by
  simp only [FinDist.map]
  have hfilt : (Finset.univ.filter (fun a : Fin (2 ^ n) =>
      (⟨a.val / 2 ^ (n - m), by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hm]; exact a.isLt⟩ : Fin (2 ^ m)) = b)) =
      Finset.univ.filter (fun a : Fin (2 ^ n) => a.val / 2 ^ (n - m) = b.val) := by
    ext a; simp [Fin.ext_iff]
  rw [hfilt]
  calc
    ∑ a ∈ Finset.univ.filter (fun a : Fin (2 ^ n) => a.val / 2 ^ (n - m) = b.val), ν.prob a
      ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin (2 ^ n) => a.val / 2 ^ (n - m) = b.val), C / ((2 ^ n : ℕ) : ℝ) :=
        Finset.sum_le_sum (fun a _ => hν a)
    _ = ((2 ^ (n - m) : ℕ) : ℝ) * (C / ((2 ^ n : ℕ) : ℝ)) := by
        rw [Finset.sum_const, div_fiber_card hm b, nsmul_eq_mul]
    _ = C / ((2 ^ m : ℕ) : ℝ) := by
        have hpow : ((2 ^ n : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((2 ^ (n - m) : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ n = 2 ^ m * 2 ^ (n - m) by rw [← pow_add, Nat.add_sub_cancel' hm])
        have h2m : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
        have h2nm : ((2 ^ (n - m) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hpow]; field_simp [h2m, h2nm]
lemma univUniform_mod_prob {n m : ℕ} (hm : m ≤ n) (b : Fin (2 ^ m)) :
    ((FinDist.univUniform (α := Fin (2 ^ n))).map
      (fun a : Fin (2 ^ n) => (⟨a.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)))).prob b =
      (FinDist.univUniform (α := Fin (2 ^ m))).prob b := by
  simp only [FinDist.map, FinDist.univUniform, Fintype.card_fin]
  have hfilt : (Finset.univ.filter (fun a : Fin (2 ^ n) =>
      (⟨a.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = b)) =
      Finset.univ.filter (fun a : Fin (2 ^ n) => a.val % 2 ^ m = b.val) := by
    ext a; simp [Fin.ext_iff]
  rw [hfilt, Finset.sum_const, mod_fiber_card hm b, nsmul_eq_mul]
  have hpow : ((2 ^ n : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((2 ^ (n - m) : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ^ n = 2 ^ m * 2 ^ (n - m) by rw [← pow_add, Nat.add_sub_cancel' hm])
  have h2m : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  have h2nm : ((2 ^ (n - m) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hpow]; field_simp [h2m, h2nm]
def unpack3 (L s : ℕ) : ℕ × ℕ × ℕ :=
  (s % 2 ^ L, (s / 2 ^ L) % 2 ^ L, (s / 2 ^ (2 * L)) % 2 ^ L)
def gf2TruncExtPacked (k d m_out s x : ℕ) : ℕ :=
  let L := bfWidth k
  let (r, a, b) := unpack3 L s
  gf2TruncExt k d m_out r a b x
lemma gf2TruncExtPacked_lt (k d m_out s x : ℕ) :
    gf2TruncExtPacked k d m_out s x < 2 ^ m_out :=
  gf2TruncExt_lt k d m_out _ _ _ x
theorem gf2TruncExtPacked_strongExt (k d m_out w : ℕ)
    (hm_le : m_out ≤ bfWidth k) (hw_le : w ≤ (d + 1) * bfWidth k)
    (μX : FinDist (Fin (2 ^ w))) (K_X : ℝ) (hKX_pos : 0 < K_X)
    (hX_ent : ∀ x : Fin (2 ^ w), μX.prob x ≤ 1 / K_X) :
    let L := bfWidth k
    let ExtFin : Fin (2 ^ (3 * L)) → Fin (2 ^ w) → Fin (2 ^ m_out) :=
      fun s x => ⟨gf2TruncExtPacked k d m_out s.val x.val, gf2TruncExtPacked_lt k d m_out s.val x.val⟩
    FinDist.tvd (strongExtDist μX ExtFin) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt
        ((2 : ℝ) ^ m_out * (1 / K_X + (d : ℝ) / (2 : ℝ) ^ L)) := by
  classical
  intro L ExtFin
  let F := BinField k
  have hF_card : Fintype.card F = 2 ^ L := by simpa [F, L, bfWidth] using binField_card k
  have hbf_inj : Function.Injective (fun u : Fin (2 ^ L) => binFieldOfNat k u.val) := by
    intro u₁ u₂ h
    have hn := congrArg (natOfBinField k) h
    rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
        Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at hn
    exact Fin.ext hn
  let toSeed : Fin (2 ^ (3 * L)) → F × (F × F) := fun s =>
    let p := unpack3 L s.val
    (binFieldOfNat k p.1, (binFieldOfNat k p.2.1, binFieldOfNat k p.2.2))
  have htoSeed_inj : Function.Injective toSeed := by
    intro s₁ s₂ h
    have h1 := congrArg (fun q => natOfBinField k q.1) h
    have h2 := congrArg (fun q => natOfBinField k q.2.1) h
    have h3 := congrArg (fun q => natOfBinField k q.2.2) h
    dsimp [toSeed, unpack3] at h1 h2 h3
    rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))] at h1 h2 h3
    have hrecon : ∀ s : Fin (2 ^ (3 * L)),
        s.val = s.val % 2 ^ L + ((s.val / 2 ^ L) % 2 ^ L) * 2 ^ L +
          ((s.val / 2 ^ (2 * L)) % 2 ^ L) * 2 ^ (2 * L) := by
      intro s
      have hlt2 : s.val / 2 ^ (2 * L) < 2 ^ L := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show L + 2 * L = 3 * L by ring]
        exact s.isLt
      have hmod2 : (s.val / 2 ^ (2 * L)) % 2 ^ L = s.val / 2 ^ (2 * L) := Nat.mod_eq_of_lt hlt2
      have hdiv2 : s.val / 2 ^ (2 * L) = (s.val / 2 ^ L) / 2 ^ L := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show L + L = 2 * L by ring]
      have hstep1 := Nat.div_add_mod s.val (2 ^ L)
      have hstep2 := Nat.div_add_mod (s.val / 2 ^ L) (2 ^ L)
      have hpow2 : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← pow_add, show L + L = 2 * L by ring]
      rw [hmod2, hdiv2, hpow2]; nlinarith
    exact Fin.ext (by rw [hrecon s₁, hrecon s₂, h1, h2, h3])
  let eS : Fin (2 ^ (3 * L)) ≃ F × (F × F) :=
    Equiv.ofBijective toSeed
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoSeed_inj, by
        rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, hF_card, ← pow_add, ← pow_add]
        congr 1; ring⟩)
  let toBits : Fin (2 ^ m_out) → (Fin m_out → ZMod 2) := fun z j =>
    if z.val.testBit j.val then 1 else 0
  have htoBits_inj : Function.Injective toBits := by
    intro z₁ z₂ h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < m_out
    · have hfj := congrFun h ⟨j, hj⟩
      dsimp [toBits] at hfj
      cases hb1 : z₁.val.testBit j <;> cases hb2 : z₂.val.testBit j <;> simp_all
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le z₁.isLt (Nat.pow_le_pow_right (by decide) (not_lt.mp hj))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le z₂.isLt (Nat.pow_le_pow_right (by decide) (not_lt.mp hj)))]
  let eOut : Fin (2 ^ m_out) ≃ (Fin m_out → ZMod 2) :=
    Equiv.ofBijective toBits
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoBits_inj, by
        rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card]⟩)
  have hnatOfBits_inv : ∀ v : Fin m_out → ZMod 2,
      toBits ⟨natOfBits v, natOfBits_lt v⟩ = v := by
    intro v
    funext j
    dsimp [toBits]
    rw [natOfBits_testBit, dif_pos j.isLt]
    have hc0 : (0 : ZMod 2).val = 0 := rfl
    have hc1 : (1 : ZMod 2).val = 1 := rfl
    generalize hv : v j = c
    fin_cases c
    · change (if (0 : ZMod 2).val = 1 then (1 : ZMod 2) else 0) = 0
      rw [hc0]; simp
    · change (if (1 : ZMod 2).val = 1 then (1 : ZMod 2) else 0) = 1
      rw [hc1]; simp
  let embedX : Fin (2 ^ w) → (Fin (d + 1) → F) := fun x i =>
    binFieldOfNat k ((x.val / 2 ^ (i.val * L)) % 2 ^ L)
  have hembed_inj : Function.Injective embedX := by
    intro x₁ x₂ h
    have hx₁ : x₁.val < 2 ^ ((d + 1) * L) := lt_of_lt_of_le x₁.isLt (Nat.pow_le_pow_right (by decide) hw_le)
    have hx₂ : x₂.val < 2 ^ ((d + 1) * L) := lt_of_lt_of_le x₂.isLt (Nat.pow_le_pow_right (by decide) hw_le)
    have hrec : ∀ (u t : ℕ), u < 2 ^ (t * L) →
        u = ∑ i ∈ Finset.range t, ((u / 2 ^ (i * L)) % 2 ^ L) * 2 ^ (i * L) := by
      intro u t
      induction t generalizing u with
      | zero => intro hu; simp at hu; simp [hu]
      | succ t ih =>
        intro hu
        rw [Finset.sum_range_succ]
        have hdiv_lt : u / 2 ^ (t * L) < 2 ^ L := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show L + t * L = (t + 1) * L by ring]
          exact hu
        have hmod_eq : (u / 2 ^ (t * L)) % 2 ^ L = u / 2 ^ (t * L) := Nat.mod_eq_of_lt hdiv_lt
        have hlow : ∀ i ∈ Finset.range t,
            ((u % 2 ^ (t * L)) / 2 ^ (i * L)) % 2 ^ L = (u / 2 ^ (i * L)) % 2 ^ L := by
          intro i hi
          have hilt : i < t := Finset.mem_range.mp hi
          have hpow : 2 ^ (t * L) = 2 ^ (i * L) * 2 ^ ((t - i) * L) := by
            rw [← pow_add]; congr 1; zify [hilt.le]; ring
          rw [hpow, Nat.mod_mul_right_div_self]
          exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by
            have : 1 ≤ t - i := by omega
            calc L = 1 * L := by ring
              _ ≤ (t - i) * L := Nat.mul_le_mul_right L this))
        have hih := (ih (u % 2 ^ (t * L)) (Nat.mod_lt _ (by positivity))).trans
          (Finset.sum_congr rfl (fun i hi => by rw [hlow i hi]))
        rw [hmod_eq, ← hih, mul_comm (u / 2 ^ (t * L)), add_comm]
        exact (Nat.div_add_mod u (2 ^ (t * L))).symm
    apply Fin.ext
    rw [hrec x₁.val (d + 1) hx₁, hrec x₂.val (d + 1) hx₂]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hfi := congrFun h ⟨i, Finset.mem_range.mp hi⟩
    dsimp [embedX] at hfi
    have hn := congrArg (natOfBinField k) hfi
    rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))] at hn
    rw [hn]
  let μF : FinDist (Fin (d + 1) → F) := μX.map embedX
  have hμF_le : ∀ v : Fin (d + 1) → F, μF.prob v ≤ 1 / K_X := by
    intro v
    simp only [μF, FinDist.map, Finset.sum_filter]
    by_cases hv : ∃ x : Fin (2 ^ w), embedX x = v
    · obtain ⟨x₀, hx₀⟩ := hv
      rw [Finset.sum_eq_single x₀]
      · rw [if_pos hx₀]; exact hX_ent x₀
      · intro x _ hx; exact if_neg (fun h => hx (hembed_inj (h.trans hx₀.symm)))
      · intro hm; exact absurd (Finset.mem_univ x₀) hm
    · push Not at hv
      rw [Finset.sum_eq_zero (fun x _ => if_neg (hv x))]
      positivity
  have h2pow : (2 : ℝ) ^ (-(Real.log K_X / Real.log 2)) = 1 / K_X := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    congr 1
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [mul_div_cancel₀ _ hlog2, Real.exp_log hKX_pos]
  have hμF_ent : μF.HasMinEntropy (Real.log K_X / Real.log 2) := fun v => by
    rw [h2pow]; exact hμF_le v
  let ExtAlg := fieldTruncPolyAffineExt (d := d) (binFieldTrunc k m_out hm_le)
  have hcomm : ∀ (s : Fin (2 ^ (3 * L))) (x : Fin (2 ^ w)),
      eOut (ExtFin s x) = ExtAlg (eS s) (embedX x) := by
    intro s x
    have hnat := gf2TruncExt_eq_natOfBits k d m_out hm_le
      (unpack3 L s.val).1 (unpack3 L s.val).2.1 (unpack3 L s.val).2.2 x.val
    have hfin : ExtFin s x = ⟨natOfBits (ExtAlg (eS s) (embedX x)), natOfBits_lt _⟩ :=
      Fin.ext hnat
    rw [hfin]
    exact hnatOfBits_inv _
  have htvd_eq : FinDist.tvd (strongExtDist μX ExtFin) FinDist.univUniform =
      FinDist.tvd (strongExtDist μF ExtAlg) FinDist.univUniform := by
    unfold FinDist.tvd
    congr 1
    have hprob_eq : ∀ p : Fin (2 ^ (3 * L)) × Fin (2 ^ m_out),
        (strongExtDist μX ExtFin).prob p = (strongExtDist μF ExtAlg).prob (eS p.1, eOut p.2) := by
      intro ⟨s, z⟩
      have hcardS : (Fintype.card (F × (F × F)) : ℝ) = (Fintype.card (Fin (2 ^ (3 * L))) : ℝ) :=
        by exact_mod_cast (Fintype.card_congr eS.symm)
      simp only [strongExtDist, FinDist.map, FinDist.prod, FinDist.univUniform, hcardS,
        Finset.sum_filter]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s, Finset.sum_eq_single (eS s)]
      · simp only [μF, FinDist.map, Finset.sum_filter]
        trans (∑ x : Fin (2 ^ w), ∑ v : Fin (d + 1) → F,
            if embedX x = v then
              (if (eS s, ExtAlg (eS s) v) = (eS s, eOut z) then
                (1 / ↑(Fintype.card (Fin (2 ^ (3 * L))))) * μX.prob x else 0)
            else 0)
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single (embedX x)]
          · rw [if_pos rfl, ← hcomm s x]
            by_cases hz : ExtFin s x = z
            · rw [if_pos (by rw [hz]), if_pos (by rw [hz])]
            · have h1 : (s, ExtFin s x) ≠ (s, z) := fun h => hz (Prod.mk.inj h).2
              have h2 : (eS s, eOut (ExtFin s x)) ≠ (eS s, eOut z) :=
                fun h => hz (eOut.injective (Prod.mk.inj h).2)
              rw [if_neg h1, if_neg h2]
          · intro v _ hv; exact if_neg (Ne.symm hv)
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases hv : (eS s, ExtAlg (eS s) v) = (eS s, eOut z)
          · rw [if_pos hv, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            change (if embedX x = v then if (eS s, ExtAlg (eS s) v) = (eS s, eOut z) then
                1 / ↑(Fintype.card (Fin (2 ^ (3 * L)))) * μX.prob x else 0 else 0) =
              1 / ↑(Fintype.card (F × F × F)) * if embedX x = v then μX.prob x else 0
            rw [hcardS]
            by_cases hx : embedX x = v
            · rw [if_pos hx, if_pos hv, if_pos hx]
            · rw [if_neg hx, if_neg hx, mul_zero]
          · rw [if_neg hv]
            exact Finset.sum_eq_zero (fun x _ => by split_ifs <;> simp)
      · intro s' _ hs'
        exact Finset.sum_eq_zero (fun v _ => if_neg (fun h => hs' (Prod.mk.inj h).1))
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s' _ hs'
        exact Finset.sum_eq_zero (fun x _ => if_neg (fun h => hs' (Prod.mk.inj h).1))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hunif_eq : ∀ p : Fin (2 ^ (3 * L)) × Fin (2 ^ m_out),
        (FinDist.univUniform (α := Fin (2 ^ (3 * L)) × Fin (2 ^ m_out))).prob p =
        (FinDist.univUniform (α := (F × (F × F)) × (Fin m_out → ZMod 2))).prob (eS p.1, eOut p.2) := by
      intro _
      simp only [FinDist.univUniform]
      congr 2
      exact_mod_cast (Fintype.card_congr (Equiv.prodCongr eS eOut))
    refine Fintype.sum_equiv (Equiv.prodCongr eS eOut) _ _ (fun p => ?_)
    dsimp [Equiv.prodCongr, Prod.map]
    rw [hprob_eq p, hunif_eq p]
  rw [htvd_eq]
  have hmain := binFieldTruncExt_strongExt k m_out d hm_le μF (Real.log K_X / Real.log 2) hμF_ent
  rw [h2pow] at hmain
  simpa [L, bfWidth] using hmain
def snmFinalBit (k d_fin x r_t : ℕ) : Bool :=
  decide (gf2TruncExtPacked k d_fin 1 (r_t % 2 ^ (3 * bfWidth k)) x = 1)
theorem snm_base_step {w d t n_t : ℕ} (k d_fin : ℕ)
    (h1_le : 1 ≤ bfWidth k) (h3L_le : 3 * bfWidth k ≤ n_t)
    (hw_le : w ≤ (d_fin + 1) * bfWidth k)
    (μX : FinDist (Fin (2 ^ w))) (μY : FinDist (Fin (2 ^ d)))
    (K_X δ η : ℝ) (hKX_pos : 0 < K_X) (hδ_pos : 0 < δ) (hη_nn : 0 ≤ η)
    (hX_ent : ∀ x : Fin (2 ^ w), μX.prob x ≤ 1 / K_X)
    (r_real : Fin (2 ^ d) → Fin (2 ^ n_t))
    (r_tamp : Fin t → Fin (2 ^ d) → Fin (2 ^ n_t))
    (c_tamp : Fin t → Fin (2 ^ n_t))
    (htamp_const : ∀ j y, 0 < μY.prob y → r_tamp j y = c_tamp j)
    (hY_unif : FinDist.tvd (μY.map r_real) FinDist.univUniform ≤ η) :
    snmDistError μX μY
      (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
      (fun j x y => snmFinalBit k d_fin x.val (r_tamp j y).val)
      ≤ 2 * η + δ +
        Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * K_X)) + (d_fin : ℝ) / (2 : ℝ) ^ (bfWidth k))) := by
  classical
  set L := bfWidth k
  rw [snmDistError_congr_on_supp μX μY
    (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
    (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
    (fun j x y => snmFinalBit k d_fin x.val (r_tamp j y).val)
    (fun j x _ => snmFinalBit k d_fin x.val (c_tamp j).val)
    (fun _ _ _ _ => rfl)
    (fun j x y _ hy => by rw [htamp_const j y hy])]
  let hX : Fin (2 ^ w) → (Fin t → Bool) := fun x j => snmFinalBit k d_fin x.val (c_tamp j).val
  have hcondX := snmDistError_condX μX μY
    (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
    (fun j x _ => hX x j) hX
  let K_rem : ℝ := (δ * K_X) / ((2 ^ t : ℕ) : ℝ)
  have hKrem_pos : 0 < K_rem := by positivity
  have hcard_t : (Fintype.card (Fin t → Bool) : ℝ) = ((2 ^ t : ℕ) : ℝ) := by
    simp [Fintype.card_fun, Fintype.card_bool]
  let Good := Finset.univ.filter (fun v : Fin t → Bool =>
    ∀ x : Fin (2 ^ w), (condOnFun μX hX v).prob x ≤ 1 / K_rem)
  let Bad := Finset.univ.filter (fun v : Fin t → Bool =>
    ¬ ∀ x : Fin (2 ^ w), (condOnFun μX hX v).prob x ≤ 1 / K_rem)
  have hBad_mass : ∑ v ∈ Bad, (μX.map hX).prob v ≤ δ := by
    have hch := chain_rule_minEntropy μX hX K_X δ hKX_pos hδ_pos hX_ent
    have hdiv_eq : (Fintype.card (Fin t → Bool) : ℝ) / (δ * K_X) = 1 / K_rem := by
      rw [hcard_t]; dsimp [K_rem]; field_simp
    simpa only [Bad, hdiv_eq] using hch
  let seedOf : Fin (2 ^ n_t) → Fin (2 ^ (3 * L)) :=
    fun r => ⟨r.val % 2 ^ (3 * L), Nat.mod_lt _ (by positivity)⟩
  let μS : FinDist (Fin (2 ^ (3 * L))) := (μY.map r_real).map seedOf
  have hμS_tvd : FinDist.tvd μS FinDist.univUniform ≤ η :=
    (tvd_map_le_of_prob_eq (μY.map r_real) FinDist.univUniform FinDist.univUniform seedOf
      (univUniform_mod_prob h3L_le)).trans hY_unif
  let ExtFin : Fin (2 ^ (3 * L)) → Fin (2 ^ w) → Fin (2 ^ 1) :=
    fun s x => ⟨gf2TruncExtPacked k d_fin 1 s.val x.val, gf2TruncExtPacked_lt k d_fin 1 s.val x.val⟩
  have hGood_each : ∀ v₀ ∈ Good, 0 < (μX.map hX).prob v₀ →
      snmDistError (condOnFun μX hX v₀) μY
        (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
        (fun j x _ => hX x j) ≤
      2 * η + Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * K_X)) + (d_fin : ℝ) / (2 : ℝ) ^ L)) := by
    intro v₀ hv₀ hv₀_pos
    let μX' := condOnFun μX hX v₀
    have hμX'_ent : ∀ x : Fin (2 ^ w), μX'.prob x ≤ 1 / K_rem := (Finset.mem_filter.mp hv₀).2
    have hcoll : snmDistError μX' μY
        (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
        (fun j x _ => hX x j) =
        ∑ s : Fin (2 ^ (3 * L)), μS.prob s *
          |μX'.event (fun x => ExtFin s x = ⟨1, by decide⟩) -
           μX'.event (fun x => ExtFin s x = ⟨0, by decide⟩)| := by
      have hy_simp : ∀ y : Fin (2 ^ d),
          (∑ v : Fin t → Bool,
            |μX'.event (fun x => snmFinalBit k d_fin x.val (r_real y).val = true ∧ ∀ j, hX x j = v j) -
             μX'.event (fun x => snmFinalBit k d_fin x.val (r_real y).val = false ∧ ∀ j, hX x j = v j)|) =
          |μX'.event (fun x => ExtFin (seedOf (r_real y)) x = ⟨1, by decide⟩) -
           μX'.event (fun x => ExtFin (seedOf (r_real y)) x = ⟨0, by decide⟩)| := by
        intro y
        rw [Finset.sum_eq_single v₀]
        · have hev1 : μX'.event (fun x => snmFinalBit k d_fin x.val (r_real y).val = true ∧ ∀ j, hX x j = v₀ j) =
              μX'.event (fun x => ExtFin (seedOf (r_real y)) x = ⟨1, by decide⟩) := by
            simp only [FinDist.event, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hx : 0 < μX'.prob x
            · have hhx : hX x = v₀ := (condOnFun_support μX hX v₀ x hv₀_pos hx).1
              have hiff : (snmFinalBit k d_fin x.val (r_real y).val = true ∧ ∀ j, hX x j = v₀ j) ↔
                  ExtFin (seedOf (r_real y)) x = ⟨1, by decide⟩ := by
                simp only [snmFinalBit, ExtFin, seedOf, Fin.ext_iff, decide_eq_true_eq, hhx,
                  implies_true, and_true]
                dsimp only [L]
                rfl
              by_cases hP : ExtFin (seedOf (r_real y)) x = ⟨1, by decide⟩
              · rw [if_pos (hiff.mpr hP), if_pos hP]
              · rw [if_neg (fun h => hP (hiff.mp h)), if_neg hP]
            · have hx0 : μX'.prob x = 0 := le_antisymm (not_lt.mp hx) (μX'.nonneg x)
              simp [hx0]
          have hev0 : μX'.event (fun x => snmFinalBit k d_fin x.val (r_real y).val = false ∧ ∀ j, hX x j = v₀ j) =
              μX'.event (fun x => ExtFin (seedOf (r_real y)) x = ⟨0, by decide⟩) := by
            simp only [FinDist.event, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hx : 0 < μX'.prob x
            · have hhx : hX x = v₀ := (condOnFun_support μX hX v₀ x hv₀_pos hx).1
              have hlt2 : gf2TruncExtPacked k d_fin 1 ((r_real y).val % 2 ^ (3 * bfWidth k)) x.val < 2 := by
                simpa using gf2TruncExtPacked_lt k d_fin 1 ((r_real y).val % 2 ^ (3 * bfWidth k)) x.val
              have hiff : (snmFinalBit k d_fin x.val (r_real y).val = false ∧ ∀ j, hX x j = v₀ j) ↔
                  ExtFin (seedOf (r_real y)) x = ⟨0, by decide⟩ := by
                simp only [snmFinalBit, ExtFin, seedOf, Fin.ext_iff, decide_eq_false_iff_not, hhx,
                  implies_true, and_true]
                dsimp only [L]
                omega
              by_cases hP : ExtFin (seedOf (r_real y)) x = ⟨0, by decide⟩
              · rw [if_pos (hiff.mpr hP), if_pos hP]
              · rw [if_neg (fun h => hP (hiff.mp h)), if_neg hP]
            · have hx0 : μX'.prob x = 0 := le_antisymm (not_lt.mp hx) (μX'.nonneg x)
              simp [hx0]
          rw [hev1, hev0]
        · intro v _ hv
          have h0 : ∀ b : Bool,
              μX'.event (fun x => snmFinalBit k d_fin x.val (r_real y).val = b ∧ ∀ j, hX x j = v j) = 0 := by
            intro b
            simp only [FinDist.event, Finset.sum_filter]
            refine Finset.sum_eq_zero (fun x _ => ?_)
            by_cases hx : 0 < μX'.prob x
            · have hhx : hX x = v₀ := (condOnFun_support μX hX v₀ x hv₀_pos hx).1
              have hne : ¬ (∀ j, hX x j = v j) := fun h => hv (funext (fun j => (h j).symm.trans (congrFun hhx j)))
              simp [hne]
            · have hx0 : μX'.prob x = 0 := le_antisymm (not_lt.mp hx) (μX'.nonneg x)
              simp [hx0]
          rw [h0 true, h0 false, sub_self, abs_zero]
        · intro hm; exact absurd (Finset.mem_univ v₀) hm
      unfold snmDistError
      simp_rw [hy_simp]
      have hμS_prob : ∀ s : Fin (2 ^ (3 * L)), μS.prob s =
          ∑ y : Fin (2 ^ d), if seedOf (r_real y) = s then μY.prob y else 0 := by
        intro s
        simp only [μS, FinDist.map, Finset.sum_filter]
        trans (∑ y : Fin (2 ^ d), ∑ r : Fin (2 ^ n_t),
            if r_real y = r then (if seedOf r = s then μY.prob y else 0) else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          by_cases hr : seedOf r = s
          · simp [hr]
          · simp [hr]
        · refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single (r_real y)]
          · simp
          · intro r _ hr; exact if_neg (Ne.symm hr)
          · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hμS_prob, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_eq_single (seedOf (r_real y))]
      · simp
      · intro s _ hs; rw [if_neg (Ne.symm hs), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcoll]
    let b0 : Fin (2 ^ 1) := ⟨0, by decide⟩
    let b1 : Fin (2 ^ 1) := ⟨1, by decide⟩
    let bias : Fin (2 ^ (3 * L)) → ℝ := fun s =>
      |μX'.event (fun x => ExtFin s x = b1) - μX'.event (fun x => ExtFin s x = b0)|
    have hbias_le : ∀ s, bias s ≤ 1 := by
      intro s
      have h1 : 0 ≤ μX'.event (fun x => ExtFin s x = b1) :=
        Finset.sum_nonneg (fun _ _ => μX'.nonneg _)
      have h0 : 0 ≤ μX'.event (fun x => ExtFin s x = b0) :=
        Finset.sum_nonneg (fun _ _ => μX'.nonneg _)
      have hsum : μX'.event (fun x => ExtFin s x = b1) + μX'.event (fun x => ExtFin s x = b0) = 1 := by
        simp only [FinDist.event, Finset.sum_filter, ← Finset.sum_add_distrib]
        have heq : ∑ x : Fin (2 ^ w),
            ((if ExtFin s x = b1 then μX'.prob x else 0) +
             (if ExtFin s x = b0 then μX'.prob x else 0)) = ∑ x, μX'.prob x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          generalize hc : ExtFin s x = c
          fin_cases c <;> simp [b0, b1]
        rw [heq, μX'.sum_eq_one]
      dsimp [bias]; rw [abs_le]; constructor <;> linarith
    have hstep_seed : ∑ s : Fin (2 ^ (3 * L)), μS.prob s * bias s ≤
        2 * FinDist.tvd μS FinDist.univUniform +
        ∑ s : Fin (2 ^ (3 * L)), (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s * bias s := by
      have hdiff : ∑ s, μS.prob s * bias s - ∑ s, (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s * bias s ≤
          2 * FinDist.tvd μS FinDist.univUniform := by
        rw [← Finset.sum_sub_distrib]
        unfold FinDist.tvd
        have h1 : ∑ s : Fin (2 ^ (3 * L)), (μS.prob s * bias s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s * bias s) ≤
            ∑ s, |μS.prob s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s| := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          have hnn : 0 ≤ bias s := abs_nonneg _
          have habs : μS.prob s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s ≤
              |μS.prob s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s| := le_abs_self _
          have hle1 : bias s ≤ 1 := hbias_le s
          have : (μS.prob s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s) * bias s ≤
              |μS.prob s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s| * 1 := by
            calc
              (μS.prob s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s) * bias s
                ≤ |μS.prob s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s| * bias s :=
                  mul_le_mul_of_nonneg_right habs hnn
              _ ≤ |μS.prob s - (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s| * 1 :=
                  mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
          linarith
        linarith
      linarith
    have hunif_bias : ∑ s : Fin (2 ^ (3 * L)), (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s * bias s =
        2 * FinDist.tvd (strongExtDist μX' ExtFin) FinDist.univUniform := by
      unfold FinDist.tvd
      have h2eq : (∑ p : Fin (2 ^ (3 * L)) × Fin (2 ^ 1),
          |(strongExtDist μX' ExtFin).prob p - FinDist.univUniform.prob p|) =
          ∑ s : Fin (2 ^ (3 * L)), (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s * bias s := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have huniv2 : (Finset.univ : Finset (Fin (2 ^ 1))) = {b0, b1} := by decide
        have hb01 : b0 ≠ b1 := by decide
        have hsum2 : ∑ b : Fin (2 ^ 1),
            |(strongExtDist μX' ExtFin).prob (s, b) - FinDist.univUniform.prob (s, b)| =
            |(strongExtDist μX' ExtFin).prob (s, b0) - FinDist.univUniform.prob (s, b0)| +
            |(strongExtDist μX' ExtFin).prob (s, b1) - FinDist.univUniform.prob (s, b1)| := by
          rw [huniv2, Finset.sum_pair hb01]
        rw [hsum2]
        have hprob_b : ∀ b : Fin (2 ^ 1),
            (strongExtDist μX' ExtFin).prob (s, b) =
              (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s * μX'.event (fun x => ExtFin s x = b) := by
          intro b
          simp only [strongExtDist, FinDist.map, FinDist.prod, FinDist.event, FinDist.univUniform,
            Finset.sum_filter]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hbx : ExtFin s x = b
            · rw [if_pos (by rw [hbx]), if_pos hbx]
            · rw [if_neg (fun h => hbx (Prod.mk.inj h).2), if_neg hbx, mul_zero]
          · intro s' _ hs'; exact Finset.sum_eq_zero (fun x _ => if_neg (fun h => hs' (Prod.mk.inj h).1))
          · intro hm; exact absurd (Finset.mem_univ s) hm
        have hunif_b : ∀ b : Fin (2 ^ 1),
            (FinDist.univUniform (α := Fin (2 ^ (3 * L)) × Fin (2 ^ 1))).prob (s, b) =
              (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s * (1 / 2 : ℝ) := by
          intro b
          simp only [FinDist.univUniform, Fintype.card_prod, Fintype.card_fin]
          push_cast; ring
        have hsum1 : μX'.event (fun x => ExtFin s x = b1) + μX'.event (fun x => ExtFin s x = b0) = 1 := by
          simp only [FinDist.event, Finset.sum_filter, ← Finset.sum_add_distrib]
          have heq : ∑ x : Fin (2 ^ w),
              ((if ExtFin s x = b1 then μX'.prob x else 0) +
               (if ExtFin s x = b0 then μX'.prob x else 0)) = ∑ x, μX'.prob x := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            generalize hc : ExtFin s x = c
            fin_cases c <;> simp [b0, b1]
          rw [heq, μX'.sum_eq_one]
        rw [hprob_b b0, hprob_b b1, hunif_b b0, hunif_b b1]
        set pU := (FinDist.univUniform (α := Fin (2 ^ (3 * L)))).prob s
        set p1 := μX'.event (fun x => ExtFin s x = b1)
        set p0 := μX'.event (fun x => ExtFin s x = b0)
        have hpU_nn : 0 ≤ pU := FinDist.univUniform.nonneg s
        have h0eq : pU * p0 - pU * (1 / 2) = -(pU * ((p1 - p0) / 2)) := by
          have hsub : p0 - 1 / 2 = -((p1 - p0) / 2) := by linarith [hsum1]
          calc pU * p0 - pU * (1 / 2) = pU * (p0 - 1 / 2) := by ring
            _ = pU * (-((p1 - p0) / 2)) := by rw [hsub]
            _ = -(pU * ((p1 - p0) / 2)) := by ring
        have h1eq : pU * p1 - pU * (1 / 2) = pU * ((p1 - p0) / 2) := by
          have hsub : p1 - 1 / 2 = (p1 - p0) / 2 := by linarith [hsum1]
          calc pU * p1 - pU * (1 / 2) = pU * (p1 - 1 / 2) := by ring
            _ = pU * ((p1 - p0) / 2) := by rw [hsub]
        rw [h0eq, h1eq, abs_neg, abs_mul, abs_of_nonneg hpU_nn, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [bias]; ring
      rw [h2eq]; ring
    have hstr := gf2TruncExtPacked_strongExt k d_fin 1 w h1_le hw_le μX' K_rem hKrem_pos hμX'_ent
    have h1divK : 1 / K_rem = ((2 ^ t : ℕ) : ℝ) / (δ * K_X) := by
      dsimp [K_rem]; field_simp
    rw [h1divK] at hstr
    have hpow1 : (2 : ℝ) ^ (1 : ℕ) = 2 := by norm_num
    rw [hpow1] at hstr
    linarith
  calc
    snmDistError μX μY
        (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
        (fun j x _ => hX x j)
      ≤ ∑ v : Fin t → Bool, (μX.map hX).prob v *
          snmDistError (condOnFun μX hX v) μY
            (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
            (fun j x _ => hX x j) := hcondX
    _ = (∑ v ∈ Bad, (μX.map hX).prob v *
          snmDistError (condOnFun μX hX v) μY
            (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
            (fun j x _ => hX x j)) +
        (∑ v ∈ Good, (μX.map hX).prob v *
          snmDistError (condOnFun μX hX v) μY
            (fun x y => snmFinalBit k d_fin x.val (r_real y).val)
            (fun j x _ => hX x j)) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    _ ≤ (∑ v ∈ Bad, (μX.map hX).prob v * 1) +
        (∑ v ∈ Good, (μX.map hX).prob v *
          (2 * η + Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * K_X)) + (d_fin : ℝ) / (2 : ℝ) ^ L)))) := by
        refine add_le_add (Finset.sum_le_sum (fun v _ =>
          mul_le_mul_of_nonneg_left (snmDistError_le_one _ _ _ _) ((μX.map hX).nonneg v)))
          (Finset.sum_le_sum (fun v hv => ?_))
        by_cases hv_pos : 0 < (μX.map hX).prob v
        · exact mul_le_mul_of_nonneg_left (hGood_each v hv hv_pos) hv_pos.le
        · have hv0 : (μX.map hX).prob v = 0 := le_antisymm (not_lt.mp hv_pos) ((μX.map hX).nonneg v)
          rw [hv0, zero_mul, zero_mul]
    _ ≤ δ + 1 * (2 * η + Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * K_X)) + (d_fin : ℝ) / (2 : ℝ) ^ L))) := by
        refine add_le_add (by simpa only [mul_one] using hBad_mass) ?_
        rw [← Finset.sum_mul]
        have hGood_le1 : ∑ v ∈ Good, (μX.map hX).prob v ≤ 1 := by
          calc
            ∑ v ∈ Good, (μX.map hX).prob v ≤ ∑ v : Fin t → Bool, (μX.map hX).prob v :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => (μX.map hX).nonneg v)
            _ = 1 := (μX.map hX).sum_eq_one
        exact mul_le_mul_of_nonneg_right hGood_le1 (by positivity)
    _ = 2 * η + δ + Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * K_X)) + (d_fin : ℝ) / (2 : ℝ) ^ L)) := by ring
def roundMult (c_m mBase : ℕ) : ℕ → ℕ
  | 0 => mBase
  | rem + 1 => c_m * roundMult c_m mBase rem + 1
lemma roundMult_mono (c_m mBase : ℕ) (hcm : 1 ≤ c_m) :
    ∀ {a b : ℕ}, a ≤ b → roundMult c_m mBase a ≤ roundMult c_m mBase b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _
    have hstep : roundMult c_m mBase k ≤ c_m * roundMult c_m mBase k + 1 := by
      have : 1 * roundMult c_m mBase k ≤ c_m * roundMult c_m mBase k :=
        Nat.mul_le_mul_right _ hcm
      omega
    exact ih.trans hstep
lemma mBase_le_roundMult (c_m mBase : ℕ) (hcm : 1 ≤ c_m) (rem : ℕ) :
    mBase ≤ roundMult c_m mBase rem :=
  roundMult_mono c_m mBase hcm (Nat.zero_le rem)
def snmIter (nmExt : ℕ × ℕ × ℕ → ℕ) (c_m mBase k_pv r_pv b_pv L_α x α : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | rem + 1, r =>
    let L_pv := bfWidth k_pv
    let m_cur := c_m * roundMult c_m mBase rem
    let n_cur := m_cur * L_pv
    let s_cur := r / 2 ^ n_cur
    let v_low := r % 2 ^ n_cur
    let v_cur := (v_low / 2 ^ L_α) * 2 ^ L_α + α
    let u_cur := pvEvalNat k_pv r_pv b_pv m_cur x s_cur
    snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x α rem (nmExt (2 ^ n_cur, u_cur, v_cur))
set_option maxHeartbeats 800000 in
theorem snm_rounds_induction
    (t c_g c_m w d : ℕ) (hcg : 1 ≤ c_g) (hcm : 1 ≤ c_m)
    (k_pv r_pv b_pv L_α d_fin s_bits : ℕ)
    (mBase : ℕ) (hmBase : 8 * (t + 4) * c_g ≤ mBase)
    (hb_le : b_pv ≤ bfWidth k_pv)
    (hLα_le : L_α ≤ bfWidth k_pv)
    (hw_pv : w ≤ 3 ^ r_pv * bfWidth k_pv)
    (hw_fin : w ≤ (d_fin + 1) * bfWidth k_pv)
    (hbpv_rate : 2 * c_g * (bfWidth k_pv - b_pv) ≤ bfWidth k_pv)
    (nmExt : ℕ × ℕ × ℕ → ℕ) (ε_nm : ℝ) (hε_nm_nn : 0 ≤ ε_nm)
    (hnm_all : ∀ rem < t,
      let n_cur := (c_m * roundMult c_m mBase rem) * bfWidth k_pv
      let m_out := n_cur / c_m
      let M_cur := 2 ^ (n_cur - n_cur / c_g)
      (∀ x < 2 ^ n_cur, ∀ y < 2 ^ n_cur, nmExt (2 ^ n_cur, x, y) < 2 ^ m_out) ∧
      ∀ (A B : Finset ℕ),
        (∀ a ∈ A, a < 2 ^ n_cur) → (∀ b ∈ B, b < 2 ^ n_cur) →
        M_cur ≤ A.card → M_cur ≤ B.card →
        ∀ (f g : ℕ → ℕ),
          (∀ x < 2 ^ n_cur, f x < 2 ^ n_cur) → (∀ y < 2 ^ n_cur, g y < 2 ^ n_cur) →
          ((∀ x < 2 ^ n_cur, f x ≠ x) ∨ (∀ y < 2 ^ n_cur, g y ≠ y)) →
          (∑ x ∈ A, ∑ w' ∈ Finset.range (2 ^ m_out), ∑ w ∈ Finset.range (2 ^ m_out),
            |(2 ^ m_out : ℝ) * ((B.filter fun y =>
                nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ) -
              ((B.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ)|)
          ≤ 2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m_out : ℝ) * ε_nm)
    (α_real : Fin (2 ^ L_α)) (α_tamp : Fin t → Fin (2 ^ L_α))
    (hα_diff : ∀ j : Fin t, α_tamp j ≠ α_real)
    (K_min : ℕ) (hKmin_pos : 1 ≤ K_min)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (C_top : ℝ) (hCtop_ge1 : 1 ≤ C_top)
    (hchain_top : ((2 ^ s_bits : ℕ) : ℝ) * C_top ≤ ((2 ^ (bfWidth k_pv) : ℕ) : ℝ)) :
    let L_pv := bfWidth k_pv
    let stepFactor : ℝ := (((2 ^ (c_m * roundMult c_m mBase t * L_pv) : ℕ) : ℝ) ^ (t + 2)) / δ
    let ε_pv_max : ℝ :=
      (((2 ^ (c_m * roundMult c_m mBase t * b_pv) : ℕ) : ℝ) / (K_min : ℝ)) +
      (((1 + (c_m * roundMult c_m mBase t) * (2 ^ b_pv - 1) * 3 ^ r_pv : ℕ) : ℝ) / ((2 ^ L_pv : ℕ) : ℝ))
    let errBase : ℝ :=
      δ + Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * (K_min : ℝ))) + (d_fin : ℝ) / (2 : ℝ) ^ L_pv))
    ∀ (rem : ℕ), rem ≤ t →
      let n_rem := roundMult c_m mBase rem * L_pv
      ∀ (μX : FinDist (Fin (2 ^ w))) (μY : FinDist (Fin (2 ^ d)))
        (K_X C_def η : ℝ),
        (K_min : ℝ) * stepFactor ^ rem ≤ K_X →
        1 ≤ C_def → C_def ≤ C_top → (rem = 0 → C_def = 1) → 0 ≤ η →
        (∀ x : Fin (2 ^ w), μX.prob x ≤ 1 / K_X) →
        ∀ (r_real : Fin (2 ^ d) → Fin (2 ^ n_rem))
          (r_tamp : Fin t → Fin (2 ^ d) → Fin (2 ^ n_rem))
          (c_tamp : Fin t → Fin (2 ^ n_rem)),
          (∀ j : Fin t, j.val < t - rem → ∀ y : Fin (2 ^ d), 0 < μY.prob y → r_tamp j y = c_tamp j) →
          (∃ ν : FinDist (Fin (2 ^ n_rem)),
            (∀ z : Fin (2 ^ n_rem), ν.prob z ≤ C_def / ((2 ^ n_rem : ℕ) : ℝ)) ∧
            FinDist.tvd (μY.map r_real) ν ≤ η) →
          snmDistError μX μY
            (fun x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val rem (r_real y).val))
            (fun j x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val rem (r_tamp j y).val))
          ≤ 2 * (8 : ℝ) ^ rem * η + errBase +
              (rem : ℝ) * (δ + 2 * (8 : ℝ) ^ rem * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ))) := by
  classical
  intro L_pv stepFactor ε_pv_max errBase rem
  have hLpv_ge2 : 2 ≤ L_pv := by
    have : 1 ≤ 3 ^ k_pv := Nat.one_le_pow k_pv 3 (by decide)
    dsimp [L_pv, bfWidth]; omega
  have hKminR_pos : (0 : ℝ) < (K_min : ℝ) := by exact_mod_cast (show 0 < K_min by omega)
  have hstep_ge1 : 1 ≤ stepFactor := by
    dsimp [stepFactor]
    rw [one_le_div hδ_pos]
    have hpow_ge1 : (1 : ℝ) ≤ (((2 ^ (c_m * roundMult c_m mBase t * L_pv) : ℕ) : ℝ) ^ (t + 2)) :=
      one_le_pow₀ (by exact_mod_cast (Nat.one_le_pow _ 2 (by decide)))
    linarith
  have hεpv_nn : 0 ≤ ε_pv_max := by dsimp [ε_pv_max]; positivity
  induction rem with
  | zero =>
    intro _ n_0 μX μY K_X C_def η hKX hC1 _ hC0 hη hX_ent r_real r_tamp c_tamp htamp_c hclose
    have hCeq1 : C_def = 1 := hC0 rfl
    obtain ⟨ν, hν_le, hν_tvd⟩ := hclose
    rw [hCeq1] at hν_le
    have hν_unif : ∀ z : Fin (2 ^ n_0), ν.prob z = (FinDist.univUniform (α := Fin (2 ^ n_0))).prob z := by
      intro z
      have hU : ∀ w : Fin (2 ^ n_0), (FinDist.univUniform (α := Fin (2 ^ n_0))).prob w =
          1 / ((2 ^ n_0 : ℕ) : ℝ) := by intro w; simp [FinDist.univUniform]
      rw [hU z]
      by_contra hne
      have hlt : ν.prob z < 1 / ((2 ^ n_0 : ℕ) : ℝ) := lt_of_le_of_ne (hν_le z) hne
      have hsum_lt : ∑ w : Fin (2 ^ n_0), ν.prob w < ∑ _w : Fin (2 ^ n_0), (1 / ((2 ^ n_0 : ℕ) : ℝ)) :=
        Finset.sum_lt_sum (fun w _ => hν_le w) ⟨z, Finset.mem_univ z, hlt⟩
      have hsum_U : ∑ _w : Fin (2 ^ n_0), (1 / ((2 ^ n_0 : ℕ) : ℝ)) = 1 := by
        simp [Finset.sum_const, mul_one_div_cancel (show ((2 ^ n_0 : ℕ) : ℝ) ≠ 0 by positivity)]
      linarith [ν.sum_eq_one]
    have hY_unif : FinDist.tvd (μY.map r_real) FinDist.univUniform ≤ η := by
      have heq : FinDist.tvd (μY.map r_real) FinDist.univUniform = FinDist.tvd (μY.map r_real) ν := by
        unfold FinDist.tvd; congr 1
        exact Finset.sum_congr rfl (fun z _ => by rw [hν_unif z])
      rw [heq]; exact hν_tvd
    have hKX_ge : (K_min : ℝ) ≤ K_X := by simpa using hKX
    have hX_ent_min : ∀ x : Fin (2 ^ w), μX.prob x ≤ 1 / (K_min : ℝ) := fun x =>
      (hX_ent x).trans (one_div_le_one_div_of_le hKminR_pos hKX_ge)
    have h3L_le : 3 * L_pv ≤ n_0 := by
      dsimp [n_0, roundMult]
      have : 3 ≤ mBase := by nlinarith
      exact Nat.mul_le_mul_right L_pv this
    have htamp_all : ∀ j : Fin t, ∀ y : Fin (2 ^ d), 0 < μY.prob y → r_tamp j y = c_tamp j :=
      fun j y hy => htamp_c j (by omega) y hy
    have hbase := snm_base_step k_pv d_fin (by omega) h3L_le hw_fin μX μY
      (K_min : ℝ) δ η hKminR_pos hδ_pos hη hX_ent_min r_real r_tamp c_tamp htamp_all hY_unif
    change snmDistError μX μY
      (fun x y => snmFinalBit k_pv d_fin x.val (r_real y).val)
      (fun j x y => snmFinalBit k_pv d_fin x.val (r_tamp j y).val) ≤ _
    have hrhs : 2 * (8 : ℝ) ^ 0 * η + errBase +
        ((0 : ℕ) : ℝ) * (δ + 2 * (8 : ℝ) ^ 0 * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ))) =
        2 * η + errBase := by simp
    rw [hrhs]
    dsimp [errBase]
    linarith [hbase]
  | succ rem ih =>
    intro hrem_le n_rem1 μX μY K_X C_def η hKX hC1 hCtop _ hη hX_ent r_real r_tamp c_tamp htamp_c hclose
    have hrem_lt : rem < t := by omega
    have hrem_le' : rem ≤ t := hrem_lt.le
    set m_cur : ℕ := c_m * roundMult c_m mBase rem
    set n_cur : ℕ := m_cur * L_pv
    set n_next : ℕ := roundMult c_m mBase rem * L_pv
    have hn_rem1_eq : n_rem1 = n_cur + L_pv := by
      dsimp [n_rem1, roundMult, n_cur, m_cur]; ring
    have hn_cur_div : n_cur / c_m = n_next := by
      dsimp [n_cur, m_cur, n_next]
      rw [mul_assoc, Nat.mul_div_right _ (by omega)]
    have hm_cur_ge : 8 * (t + 4) * c_g ≤ m_cur := by
      have h1 : mBase ≤ roundMult c_m mBase rem := mBase_le_roundMult c_m mBase hcm rem
      have h2 : roundMult c_m mBase rem ≤ c_m * roundMult c_m mBase rem :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hm_cur_le : m_cur ≤ c_m * roundMult c_m mBase t :=
      Nat.mul_le_mul_left c_m (roundMult_mono c_m mBase hcm hrem_le')
    have hn_cur_ge1 : 1 ≤ n_cur := by
      have h1 : 1 ≤ m_cur := by nlinarith
      exact Nat.mul_pos h1 (by omega)
    set M_cur : ℕ := 2 ^ (n_cur - n_cur / c_g)
    have hM_cur_pos : 1 ≤ M_cur := Nat.one_le_pow _ 2 (by decide)
    have hM_cur_le : M_cur ≤ 2 ^ n_cur := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    obtain ⟨hnm_lt_raw, hnm_sec_raw⟩ := hnm_all rem hrem_lt
    have hnm_lt : ∀ x < 2 ^ n_cur, ∀ y < 2 ^ n_cur, nmExt (2 ^ n_cur, x, y) < 2 ^ n_next := by
      rw [show (c_m * roundMult c_m mBase rem) * bfWidth k_pv / c_m = n_next from hn_cur_div] at hnm_lt_raw
      exact hnm_lt_raw
    have hnm_sec : ∀ (A B : Finset ℕ),
        (∀ a ∈ A, a < 2 ^ n_cur) → (∀ b ∈ B, b < 2 ^ n_cur) →
        M_cur ≤ A.card → M_cur ≤ B.card →
        ∀ (f g : ℕ → ℕ),
          (∀ x < 2 ^ n_cur, f x < 2 ^ n_cur) → (∀ y < 2 ^ n_cur, g y < 2 ^ n_cur) →
          ((∀ x < 2 ^ n_cur, f x ≠ x) ∨ (∀ y < 2 ^ n_cur, g y ≠ y)) →
          (∑ x ∈ A, ∑ w' ∈ Finset.range (2 ^ n_next), ∑ w ∈ Finset.range (2 ^ n_next),
            |(2 ^ n_next : ℝ) * ((B.filter fun y =>
                nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ) -
              ((B.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ)|)
          ≤ 2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ n_next : ℝ) * ε_nm := by
      rw [show (c_m * roundMult c_m mBase rem) * bfWidth k_pv / c_m = n_next from hn_cur_div] at hnm_sec_raw
      exact hnm_sec_raw
    let j₀ : Fin t := ⟨t - (rem + 1), by omega⟩
    let sOf : Fin (2 ^ n_rem1) → Fin (2 ^ L_pv) := fun r =>
      ⟨r.val / 2 ^ n_cur, by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show L_pv + n_cur = n_rem1 by omega]
        exact r.isLt⟩
    let vLowOf : Fin (2 ^ n_rem1) → Fin (2 ^ n_cur) := fun r =>
      ⟨r.val % 2 ^ n_cur, Nat.mod_lt _ (by positivity)⟩
    let vCurOf (α : Fin (2 ^ L_α)) : Fin (2 ^ n_rem1) → Fin (2 ^ n_cur) := fun r =>
      ⟨((r.val % 2 ^ n_cur) / 2 ^ L_α) * 2 ^ L_α + α.val, by
        have hLα_le_ncur : L_α ≤ n_cur := le_trans hLα_le (Nat.le_mul_of_pos_left L_pv (by nlinarith))
        have hq_lt : (r.val % 2 ^ n_cur) / 2 ^ L_α < 2 ^ (n_cur - L_α) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hLα_le_ncur]
          exact Nat.mod_lt _ (by positivity)
        have h1 : ((r.val % 2 ^ n_cur) / 2 ^ L_α + 1) * 2 ^ L_α ≤ 2 ^ (n_cur - L_α) * 2 ^ L_α :=
          Nat.mul_le_mul_right _ hq_lt
        have hpow : 2 ^ (n_cur - L_α) * 2 ^ L_α = 2 ^ n_cur := by
          rw [← pow_add, Nat.sub_add_cancel hLα_le_ncur]
        have hαlt : α.val < 2 ^ L_α := α.isLt
        linarith⟩
    let pvOf : Fin (2 ^ w) → Fin (2 ^ L_pv) → Fin (2 ^ n_cur) := fun x s =>
      ⟨pvEvalNat k_pv r_pv b_pv m_cur x.val s.val, pvEvalNat_lt k_pv r_pv b_pv m_cur x.val s.val⟩
    let nmFin : Fin (2 ^ n_cur) → Fin (2 ^ n_cur) → Fin (2 ^ n_next) := fun a b =>
      ⟨nmExt (2 ^ n_cur, a.val, b.val), hnm_lt a.val a.isLt b.val b.isLt⟩
    let gY : Fin (2 ^ d) → Fin (2 ^ L_pv) × (Fin t → Fin (2 ^ L_pv)) := fun y =>
      (sOf (r_real y), fun j => sOf (r_tamp j y))
    have hcondY := snmDistError_condY μX μY
      (fun x y => snmFinalBit k_pv d_fin x.val
        (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val (rem + 1) (r_real y).val))
      (fun j x y => snmFinalBit k_pv d_fin x.val
        (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val (rem + 1) (r_tamp j y).val))
      gY
    obtain ⟨ν, hν_le, hν_tvd⟩ := hclose
    have hv_excess_avg :
        ∑ γ : Fin (2 ^ L_pv) × (Fin t → Fin (2 ^ L_pv)),
          (μY.map gY).prob γ *
            excess ((condOnFun μY gY γ).map (fun y => vCurOf α_real (r_real y))) M_cur
        ≤ (1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ) + 2 * η := by
      have hLα_le_ncur : L_α ≤ n_cur := le_trans hLα_le (Nat.le_mul_of_pos_left L_pv (by nlinarith))
      let hiOf : Fin (2 ^ n_rem1) → Fin (2 ^ (n_cur - L_α)) := fun r =>
        ⟨(r.val % 2 ^ n_cur) / 2 ^ L_α, by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hLα_le_ncur]
          exact Nat.mod_lt _ (by positivity)⟩
      let liftHi : Fin (2 ^ (n_cur - L_α)) → Fin (2 ^ n_cur) := fun q =>
        ⟨q.val * 2 ^ L_α + α_real.val, by
          have h1 : (q.val + 1) * 2 ^ L_α ≤ 2 ^ (n_cur - L_α) * 2 ^ L_α :=
            Nat.mul_le_mul_right _ q.isLt
          have hpow : 2 ^ (n_cur - L_α) * 2 ^ L_α = 2 ^ n_cur := by
            rw [← pow_add, Nat.sub_add_cancel hLα_le_ncur]
          have hαlt : α_real.val < 2 ^ L_α := α_real.isLt
          linarith⟩
      have hlift_inj : Function.Injective liftHi := by
        intro q₁ q₂ h
        have hv := congrArg Fin.val h
        dsimp [liftHi] at hv
        have hmul : q₁.val * 2 ^ L_α = q₂.val * 2 ^ L_α := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) hmul)
      have hex_eq : ∀ γ, excess ((condOnFun μY gY γ).map (fun y => vCurOf α_real (r_real y))) M_cur =
          excess ((condOnFun μY gY γ).map (fun y => hiOf (r_real y))) M_cur := by
        intro γ
        let μ' := condOnFun μY gY γ
        unfold excess
        have hprob_v : ∀ z : Fin (2 ^ n_cur),
            (μ'.map (fun y => vCurOf α_real (r_real y))).prob z =
              if hz : ∃ q : Fin (2 ^ (n_cur - L_α)), liftHi q = z then
                (μ'.map (fun y => hiOf (r_real y))).prob hz.choose
              else 0 := by
          intro z
          by_cases hz : ∃ q : Fin (2 ^ (n_cur - L_α)), liftHi q = z
          · rw [dif_pos hz]
            simp only [FinDist.map, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have heq_y : vCurOf α_real (r_real y) = liftHi (hiOf (r_real y)) := rfl
            have hzq : liftHi hz.choose = z := hz.choose_spec
            conv_lhs => rw [heq_y, ← hzq]
            by_cases hq : hiOf (r_real y) = hz.choose
            · rw [if_pos (by rw [hq]), if_pos hq]
            · rw [if_neg (fun h => hq (hlift_inj h)), if_neg hq]
          · rw [dif_neg hz]
            simp only [FinDist.map, Finset.sum_filter]
            refine Finset.sum_eq_zero (fun y _ => if_neg (fun h => hz ⟨hiOf (r_real y), h⟩))
        have hsub : (∑ z : Fin (2 ^ n_cur),
            max 0 ((μ'.map (fun y => vCurOf α_real (r_real y))).prob z - 1 / (M_cur : ℝ))) =
            ∑ z ∈ Finset.univ.image liftHi,
              max 0 ((μ'.map (fun y => vCurOf α_real (r_real y))).prob z - 1 / (M_cur : ℝ)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hnot => ?_)
          have hno : ¬ ∃ q, liftHi q = z := fun ⟨q, hq⟩ => hnot (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
          rw [hprob_v z, dif_neg hno]
          have hMnn : (0 : ℝ) ≤ 1 / (M_cur : ℝ) := by positivity
          exact max_eq_left (by linarith)
        rw [hsub, Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        have hexq : ∃ q', liftHi q' = liftHi q := ⟨q, rfl⟩
        rw [hprob_v (liftHi q), dif_pos hexq, hlift_inj hexq.choose_spec]
      simp_rw [hex_eq]
      have hν_hi_le : ∀ q : Fin (2 ^ (n_cur - L_α)),
          (ν.map hiOf).prob q ≤ C_def / ((2 ^ (n_cur - L_α) : ℕ) : ℝ) := by
        intro q
        let divHi : Fin (2 ^ n_cur) → Fin (2 ^ (n_cur - L_α)) := fun v =>
          ⟨v.val / 2 ^ L_α, by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hLα_le_ncur]
            exact v.isLt⟩
        have hprob_eq : (ν.map hiOf).prob q = ((ν.map vLowOf).map divHi).prob q := by
          simp only [FinDist.map, Finset.sum_filter]
          trans (∑ r : Fin (2 ^ n_rem1), ∑ v : Fin (2 ^ n_cur),
              if vLowOf r = v then (if divHi v = q then ν.prob r else 0) else 0)
          · refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.sum_eq_single (vLowOf r)]
            · simp [hiOf, divHi, vLowOf]
            · intro v _ hv; exact if_neg (Ne.symm hv)
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            by_cases hv : divHi v = q <;> simp [hv]
        rw [hprob_eq]
        have hmod_le : ∀ v : Fin (2 ^ n_cur), (ν.map vLowOf).prob v ≤ C_def / ((2 ^ n_cur : ℕ) : ℝ) :=
          map_mod_prob_le (by omega) ν C_def (by linarith) hν_le
        have hsub : n_cur - (n_cur - L_α) = L_α := Nat.sub_sub_self hLα_le_ncur
        have hdiv_le := map_div_prob_le (n := n_cur) (m := n_cur - L_α) (Nat.sub_le _ _)
          (ν.map vLowOf) C_def (by linarith) hmod_le q
        have hfun_eq : ((ν.map vLowOf).map divHi).prob q =
            ((ν.map vLowOf).map (fun a : Fin (2 ^ n_cur) =>
              (⟨a.val / 2 ^ (n_cur - (n_cur - L_α)), by
                rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' (Nat.sub_le _ _)]
                exact a.isLt⟩ : Fin (2 ^ (n_cur - L_α))))).prob q := by
          simp only [FinDist.map, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have heq : divHi a = (⟨a.val / 2 ^ (n_cur - (n_cur - L_α)), by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' (Nat.sub_le _ _)]
              exact a.isLt⟩ : Fin (2 ^ (n_cur - L_α))) := by
            apply Fin.ext; dsimp [divHi]; rw [hsub]
          rw [heq]
        rw [hfun_eq]; exact hdiv_le
      have hhi_tvd : FinDist.tvd (μY.map (fun y => hiOf (r_real y))) (ν.map hiOf) ≤ η := by
        have hprob_y : ∀ q, (μY.map (fun y => hiOf (r_real y))).prob q = ((μY.map r_real).map hiOf).prob q := by
          intro q
          simp only [FinDist.map, Finset.sum_filter]
          trans (∑ y : Fin (2 ^ d), ∑ r : Fin (2 ^ n_rem1),
              if r_real y = r then (if hiOf r = q then μY.prob y else 0) else 0)
          · refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.sum_eq_single (r_real y)]
            · simp
            · intro r _ hr; exact if_neg (Ne.symm hr)
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            by_cases hr : hiOf r = q <;> simp [hr]
        have htvd_eq : FinDist.tvd (μY.map (fun y => hiOf (r_real y))) (ν.map hiOf) =
            FinDist.tvd ((μY.map r_real).map hiOf) (ν.map hiOf) := by
          unfold FinDist.tvd; congr 1
          exact Finset.sum_congr rfl (fun q _ => by rw [hprob_y q])
        rw [htvd_eq]
        exact (tvd_map_le (μY.map r_real) ν hiOf).trans hν_tvd
      have hcard_cond : (M_cur : ℝ) * ((2 ^ s_bits : ℕ) : ℝ) *
          (Fintype.card (Fin (2 ^ L_pv) × (Fin t → Fin (2 ^ L_pv))) : ℝ) * C_def ≤
          (Fintype.card (Fin (2 ^ (n_cur - L_α))) : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
            Nat.cast_mul, Nat.cast_pow (2 ^ L_pv) t]
        have hpow_g : ((2 ^ L_pv : ℕ) : ℝ) * (((2 ^ L_pv : ℕ) : ℝ) ^ t) =
            ((2 ^ ((t + 1) * L_pv) : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ L_pv * (2 ^ L_pv) ^ t = 2 ^ ((t + 1) * L_pv) by
            rw [← pow_mul, ← pow_add]; congr 1; ring)
        have hC_step : ((2 ^ s_bits : ℕ) : ℝ) * C_def ≤ ((2 ^ L_pv : ℕ) : ℝ) := by
          have : ((2 ^ s_bits : ℕ) : ℝ) * C_def ≤ ((2 ^ s_bits : ℕ) : ℝ) * C_top :=
            mul_le_mul_of_nonneg_left hCtop (by positivity)
          exact this.trans hchain_top
        have hexp_le : (n_cur - n_cur / c_g) + L_pv + (t + 1) * L_pv ≤ n_cur - L_α := by
          have hdiv_ge : (t + 3) * L_pv ≤ n_cur / c_g := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have h1 : (t + 3) * c_g ≤ m_cur := by nlinarith
            calc
              (t + 3) * L_pv * c_g = ((t + 3) * c_g) * L_pv := by ring
              _ ≤ m_cur * L_pv := Nat.mul_le_mul_right L_pv h1
          have hLα' : L_α ≤ L_pv := hLα_le
          have hsum_le : L_pv + (t + 1) * L_pv + L_α ≤ (t + 3) * L_pv := by nlinarith
          have hdiv_le : n_cur / c_g ≤ n_cur := Nat.div_le_self _ _
          omega
        calc
          (M_cur : ℝ) * ((2 ^ s_bits : ℕ) : ℝ) * (((2 ^ L_pv : ℕ) : ℝ) * ((2 ^ L_pv : ℕ) : ℝ) ^ t) * C_def
            = (M_cur : ℝ) * (((2 ^ s_bits : ℕ) : ℝ) * C_def) * ((2 ^ ((t + 1) * L_pv) : ℕ) : ℝ) := by
              rw [← hpow_g]; ring
          _ ≤ (M_cur : ℝ) * ((2 ^ L_pv : ℕ) : ℝ) * ((2 ^ ((t + 1) * L_pv) : ℕ) : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_step (by positivity)) (by positivity)
          _ = ((2 ^ ((n_cur - n_cur / c_g) + L_pv + (t + 1) * L_pv) : ℕ) : ℝ) := by
              exact_mod_cast (show M_cur * 2 ^ L_pv * 2 ^ ((t + 1) * L_pv) =
                2 ^ ((n_cur - n_cur / c_g) + L_pv + (t + 1) * L_pv) by
                dsimp [M_cur]; rw [pow_add, pow_add])
          _ ≤ ((2 ^ (n_cur - L_α) : ℕ) : ℝ) := by
              exact_mod_cast (Nat.pow_le_pow_right (by decide) hexp_le)
      exact chain_rule_excess μY (fun y => hiOf (r_real y)) gY C_def η M_cur s_bits
        (by linarith) hη hM_cur_pos ⟨ν.map hiOf, fun q => by simpa [Fintype.card_fin] using hν_hi_le q, hhi_tvd⟩
        hcard_cond
    have hu_excess_avg :
        ∑ γ : Fin (2 ^ L_pv) × (Fin t → Fin (2 ^ L_pv)),
          (μY.map gY).prob γ * excess (μX.map (fun x => pvOf x γ.1)) M_cur
        ≤ 2 * η + 2 * C_top * ε_pv_max := by
      let μS_cur : FinDist (Fin (2 ^ L_pv)) := (μY.map r_real).map sOf
      have hcoll_s :
          (∑ γ : Fin (2 ^ L_pv) × (Fin t → Fin (2 ^ L_pv)),
            (μY.map gY).prob γ * excess (μX.map (fun x => pvOf x γ.1)) M_cur) =
          ∑ s : Fin (2 ^ L_pv), μS_cur.prob s * excess (μX.map (fun x => pvOf x s)) M_cur := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        dsimp only
        rw [← Finset.sum_mul]
        congr 1
        simp only [μS_cur, gY, FinDist.map, Finset.sum_filter]
        trans (∑ y : Fin (2 ^ d), ∑ r : Fin (2 ^ n_rem1),
            if r_real y = r then (if sOf r = s then μY.prob y else 0) else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single (fun j => sOf (r_tamp j y))]
          · rw [Finset.sum_eq_single (r_real y)]
            · by_cases hs : sOf (r_real y) = s <;> simp [hs]
            · intro r _ hr; exact if_neg (Ne.symm hr)
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro f _ hf
            exact if_neg (fun h => hf (Prod.mk.inj h).2.symm)
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          by_cases hr : sOf r = s <;> simp [hr]
      rw [hcoll_s]
      let νS : FinDist (Fin (2 ^ L_pv)) := ν.map sOf
      have hνS_tvd : FinDist.tvd μS_cur νS ≤ η := (tvd_map_le (μY.map r_real) ν sOf).trans hν_tvd
      have hνS_le : ∀ s : Fin (2 ^ L_pv), νS.prob s ≤ C_def / ((2 ^ L_pv : ℕ) : ℝ) := by
        intro s
        have hsub : n_rem1 - L_pv = n_cur := by omega
        have hdiv := map_div_prob_le (n := n_rem1) (m := L_pv) (by omega) ν C_def (by linarith) hν_le s
        have hfeq : νS.prob s = (ν.map (fun a : Fin (2 ^ n_rem1) =>
            (⟨a.val / 2 ^ (n_rem1 - L_pv), by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' (by omega)]
              exact a.isLt⟩ : Fin (2 ^ L_pv)))).prob s := by
          simp only [νS, FinDist.map, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have heq : sOf a = (⟨a.val / 2 ^ (n_rem1 - L_pv), by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' (by omega)]
              exact a.isLt⟩ : Fin (2 ^ L_pv)) := by
            apply Fin.ext; dsimp [sOf]; rw [hsub]
          rw [heq]
        rw [hfeq]; exact hdiv
      have hpert_s :
          ∑ s : Fin (2 ^ L_pv), μS_cur.prob s * excess (μX.map (fun x => pvOf x s)) M_cur ≤
          2 * η + ∑ s : Fin (2 ^ L_pv), νS.prob s * excess (μX.map (fun x => pvOf x s)) M_cur := by
        have hdiff : ∑ s, μS_cur.prob s * excess (μX.map (fun x => pvOf x s)) M_cur -
            ∑ s, νS.prob s * excess (μX.map (fun x => pvOf x s)) M_cur ≤ 2 * FinDist.tvd μS_cur νS := by
          rw [← Finset.sum_sub_distrib]
          unfold FinDist.tvd
          have hle : ∑ s : Fin (2 ^ L_pv),
              (μS_cur.prob s * excess (μX.map (fun x => pvOf x s)) M_cur -
               νS.prob s * excess (μX.map (fun x => pvOf x s)) M_cur) ≤
              ∑ s, |μS_cur.prob s - νS.prob s| := by
            refine Finset.sum_le_sum (fun s _ => ?_)
            have hnn := excess_nonneg (μX.map (fun x => pvOf x s)) M_cur
            have hle1 := excess_le_one (μX.map (fun x => pvOf x s)) M_cur
            have habs := le_abs_self (μS_cur.prob s - νS.prob s)
            have : (μS_cur.prob s - νS.prob s) * excess (μX.map (fun x => pvOf x s)) M_cur ≤
                |μS_cur.prob s - νS.prob s| * 1 := by
              calc
                (μS_cur.prob s - νS.prob s) * excess (μX.map (fun x => pvOf x s)) M_cur
                  ≤ |μS_cur.prob s - νS.prob s| * excess (μX.map (fun x => pvOf x s)) M_cur :=
                    mul_le_mul_of_nonneg_right habs hnn
                _ ≤ |μS_cur.prob s - νS.prob s| * 1 :=
                    mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
            linarith
          linarith
        linarith
      have hmb_ge : L_pv ≤ m_cur * b_pv := by
        have hbpv_ge : L_pv ≤ 2 * b_pv := by
          have h1 : 2 * (L_pv - b_pv) ≤ 2 * c_g * (L_pv - b_pv) :=
            Nat.mul_le_mul_right _ (by nlinarith)
          have h2 : 2 * (L_pv - b_pv) ≤ L_pv := h1.trans hbpv_rate
          omega
        have hm2 : 2 ≤ m_cur := by nlinarith
        calc L_pv ≤ 2 * b_pv := hbpv_ge
          _ ≤ m_cur * b_pv := Nat.mul_le_mul_right b_pv hm2
      have hM_le_Mpv : M_cur ≤ 2 ^ (m_cur * b_pv - L_pv) := by
        dsimp [M_cur]
        refine Nat.pow_le_pow_right (by decide) ?_
        have hloss1 : 2 * c_g * (m_cur * (L_pv - b_pv)) ≤ m_cur * L_pv := by
          calc
            2 * c_g * (m_cur * (L_pv - b_pv)) = m_cur * (2 * c_g * (L_pv - b_pv)) := by ring
            _ ≤ m_cur * L_pv := Nat.mul_le_mul_left m_cur hbpv_rate
        have hloss2 : 2 * c_g * L_pv ≤ m_cur * L_pv :=
          Nat.mul_le_mul_right L_pv (by nlinarith)
        have htot_loss : c_g * (m_cur * (L_pv - b_pv) + L_pv) ≤ n_cur := by
          dsimp [n_cur]; linarith
        have hdiv_ge : m_cur * (L_pv - b_pv) + L_pv ≤ n_cur / c_g :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hmul_sub : m_cur * (L_pv - b_pv) = m_cur * L_pv - m_cur * b_pv := Nat.mul_sub_left_distrib _ _ _
        dsimp [n_cur] at hdiv_ge ⊢
        omega
      have hex_mono : ∀ s : Fin (2 ^ L_pv),
          excess (μX.map (fun x => pvOf x s)) M_cur ≤
          excess (μX.map (fun x => pvOf x s)) (2 ^ (m_cur * b_pv - L_pv)) := by
        intro s
        unfold excess
        refine Finset.sum_le_sum (fun z _ => max_le_max_left 0 (sub_le_sub_left ?_ _))
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM_le_Mpv)
      have hX_ent_Kmin : ∀ x : Fin (2 ^ w), μX.prob x ≤ 1 / (K_min : ℝ) := fun x => by
        have hKge : (K_min : ℝ) ≤ K_X := by
          have : (K_min : ℝ) * 1 ≤ (K_min : ℝ) * stepFactor ^ (rem + 1) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hstep_ge1) hKminR_pos.le
          linarith
        exact (hX_ent x).trans (one_div_le_one_div_of_le hKminR_pos hKge)
      have hpv := pv_strong_deficient_excess k_pv r_pv b_pv m_cur w K_min
        (by nlinarith) hb_le hmb_ge hw_pv hKmin_pos μX hX_ent_Kmin νS C_def (by linarith) hνS_le
      have hε_le :
          (((2 ^ (m_cur * b_pv) : ℕ) : ℝ) / (K_min : ℝ) +
           ((1 + m_cur * (2 ^ b_pv - 1) * 3 ^ r_pv : ℕ) : ℝ) / ((2 ^ L_pv : ℕ) : ℝ)) ≤ ε_pv_max := by
        dsimp [ε_pv_max]
        refine add_le_add (div_le_div_of_nonneg_right ?_ hKminR_pos.le)
          (div_le_div_of_nonneg_right ?_ (by positivity))
        · exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b_pv hm_cur_le))
        · exact_mod_cast (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_cur_le)) 1)
      have hsum_pv : ∑ s : Fin (2 ^ L_pv), νS.prob s * excess (μX.map (fun x => pvOf x s)) M_cur ≤
          2 * C_top * ε_pv_max := by
        calc
          ∑ s : Fin (2 ^ L_pv), νS.prob s * excess (μX.map (fun x => pvOf x s)) M_cur
            ≤ ∑ s : Fin (2 ^ L_pv), νS.prob s * excess (μX.map (fun x => pvOf x s)) (2 ^ (m_cur * b_pv - L_pv)) :=
              Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hex_mono s) (νS.nonneg s))
          _ ≤ 2 * C_def * (((2 ^ (m_cur * b_pv) : ℕ) : ℝ) / (K_min : ℝ) +
              ((1 + m_cur * (2 ^ b_pv - 1) * 3 ^ r_pv : ℕ) : ℝ) / ((2 ^ L_pv : ℕ) : ℝ)) := hpv
          _ ≤ 2 * C_top * ε_pv_max := by
              have h1 : 2 * C_def ≤ 2 * C_top := by linarith
              exact mul_le_mul h1 hε_le (by positivity) (by linarith)
      linarith
    let B_rem : ℝ := errBase + (rem : ℝ) * (δ + 2 * (8 : ℝ) ^ rem * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ)))
    have hB_rem_nn : 0 ≤ B_rem := by dsimp [B_rem, errBase]; positivity
    have hEach_γ : ∀ γ : Fin (2 ^ L_pv) × (Fin t → Fin (2 ^ L_pv)), 0 < (μY.map gY).prob γ →
        snmDistError μX (condOnFun μY gY γ)
          (fun x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val (rem + 1) (r_real y).val))
          (fun j x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val (rem + 1) (r_tamp j y).val))
        ≤ δ + B_rem + 2 * (8 : ℝ) ^ rem *
            (ε_nm + 2 * excess (μX.map (fun x => pvOf x γ.1)) M_cur +
              2 * excess ((condOnFun μY gY γ).map (fun y => vCurOf α_real (r_real y))) M_cur) := by
      intro γ hγ_pos
      let μYγ := condOnFun μY gY γ
      have hcongr_γ : snmDistError μX μYγ
          (fun x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val (rem + 1) (r_real y).val))
          (fun j x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val (rem + 1) (r_tamp j y).val)) =
          snmDistError μX μYγ
            (fun x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val rem
                (nmFin (pvOf x γ.1) (vCurOf α_real (r_real y))).val))
            (fun j x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val rem
                (nmFin (pvOf x (γ.2 j)) (vCurOf (α_tamp j) (r_tamp j y))).val)) := by
        refine snmDistError_congr_on_supp μX μYγ _ _ _ _ (fun x y _ hy => ?_) (fun j x y _ hy => ?_)
        · have hg := (condOnFun_support μY gY γ y hγ_pos hy).1
          have hs0 : (r_real y).val / 2 ^ n_cur = γ.1.val := congrArg (fun p => p.1.val) hg
          dsimp only [snmIter, nmFin, pvOf, vCurOf]
          rw [show (r_real y).val / 2 ^ (c_m * roundMult c_m mBase rem * bfWidth k_pv) = γ.1.val from hs0]
        · have hg := (condOnFun_support μY gY γ y hγ_pos hy).1
          have hsj : (r_tamp j y).val / 2 ^ n_cur = (γ.2 j).val := congrArg (fun p => (p.2 j).val) hg
          dsimp only [snmIter, nmFin, pvOf, vCurOf]
          rw [show (r_tamp j y).val / 2 ^ (c_m * roundMult c_m mBase rem * bfWidth k_pv) = (γ.2 j).val from hsj]
      rw [hcongr_γ]
      let extraX : Fin (2 ^ w) → (Fin t → Fin (2 ^ n_cur)) := fun x j => pvOf x (γ.2 j)
      let hX : Fin (2 ^ w) → (Fin (2 ^ n_cur) × Fin (2 ^ n_cur)) × (Fin t → Fin (2 ^ n_cur)) :=
        fun x => ((pvOf x γ.1, pvOf x (γ.2 j₀)), extraX x)
      have hcondX := snmDistError_condX μX μYγ
        (fun x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val rem
            (nmFin (pvOf x γ.1) (vCurOf α_real (r_real y))).val))
        (fun j x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val rem
            (nmFin (pvOf x (γ.2 j)) (vCurOf (α_tamp j) (r_tamp j y))).val))
        hX
      let K_next : ℝ := (K_min : ℝ) * stepFactor ^ rem
      have hKnext_pos : 0 < K_next := mul_pos hKminR_pos (pow_pos (by linarith) rem)
      have hKX_pos : 0 < K_X := lt_of_lt_of_le (mul_pos hKminR_pos (pow_pos (by linarith) (rem + 1))) hKX
      have hcard_hX_le : (Fintype.card ((Fin (2 ^ n_cur) × Fin (2 ^ n_cur)) × (Fin t → Fin (2 ^ n_cur))) : ℝ) /
          (δ * K_X) ≤ 1 / K_next := by
        have hcard_eq : (Fintype.card ((Fin (2 ^ n_cur) × Fin (2 ^ n_cur)) × (Fin t → Fin (2 ^ n_cur))) : ℝ) =
            ((2 ^ n_cur : ℕ) : ℝ) ^ (t + 2) := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
          push_cast; ring
        have hpow_le : ((2 ^ n_cur : ℕ) : ℝ) ^ (t + 2) ≤
            ((2 ^ (c_m * roundMult c_m mBase t * L_pv) : ℕ) : ℝ) ^ (t + 2) := by
          refine pow_le_pow_left₀ (by positivity) ?_ (t + 2)
          exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L_pv hm_cur_le))
        rw [hcard_eq, div_le_div_iff₀ (mul_pos hδ_pos hKX_pos) hKnext_pos, one_mul]
        have h1 : ((2 ^ n_cur : ℕ) : ℝ) ^ (t + 2) / δ ≤ stepFactor :=
          div_le_div_of_nonneg_right hpow_le hδ_pos.le
        have h2 : K_next * stepFactor = (K_min : ℝ) * stepFactor ^ (rem + 1) := by
          dsimp [K_next]; rw [pow_succ]; ring
        have h3 : K_next * (((2 ^ n_cur : ℕ) : ℝ) ^ (t + 2) / δ) ≤ K_X :=
          (mul_le_mul_of_nonneg_left h1 hKnext_pos.le).trans (by rw [h2]; exact hKX)
        have h4 : K_next * ((2 ^ n_cur : ℕ) : ℝ) ^ (t + 2) ≤ δ * K_X := by
          have := mul_le_mul_of_nonneg_left h3 hδ_pos.le
          have hcancel : δ * (K_next * (((2 ^ n_cur : ℕ) : ℝ) ^ (t + 2) / δ)) =
              K_next * ((2 ^ n_cur : ℕ) : ℝ) ^ (t + 2) := by field_simp [hδ_pos.ne']
          linarith
        linarith
      let GoodX := Finset.univ.filter (fun δx =>
        ∀ x : Fin (2 ^ w), (condOnFun μX hX δx).prob x ≤ 1 / K_next)
      let BadX := Finset.univ.filter (fun δx =>
        ¬ ∀ x : Fin (2 ^ w), (condOnFun μX hX δx).prob x ≤ 1 / K_next)
      have hBadX_mass : ∑ δx ∈ BadX, (μX.map hX).prob δx ≤ δ := by
        have hch := chain_rule_minEntropy μX hX K_X δ hKX_pos hδ_pos hX_ent
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (μX.map hX).nonneg _)).trans hch
        intro δx hδx
        simp only [BadX, Finset.mem_filter, Finset.mem_univ, true_and] at hδx ⊢
        intro hall
        exact hδx (fun x => (hall x).trans hcard_hX_le)
      have hGoodX_each : ∀ δx ∈ GoodX, 0 < (μX.map hX).prob δx →
          snmDistError (condOnFun μX hX δx) μYγ
            (fun x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val rem
                (nmFin (pvOf x γ.1) (vCurOf α_real (r_real y))).val))
            (fun j x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val rem
                (nmFin (pvOf x (γ.2 j)) (vCurOf (α_tamp j) (r_tamp j y))).val))
          ≤ B_rem + 2 * (8 : ℝ) ^ rem *
              ∑ r' : Fin (2 ^ n_next),
                (μYγ.map (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y)))).prob r' *
                  FinDist.tvd
                    ((condOnFun μYγ (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y))) r').map
                      (fun y => nmFin δx.1.1 (vCurOf α_real (r_real y))))
                    FinDist.univUniform := by
        intro δx hδx hδx_pos
        let μX' := condOnFun μX hX δx
        have hμX'_ent : ∀ x : Fin (2 ^ w), μX'.prob x ≤ 1 / K_next := (Finset.mem_filter.mp hδx).2
        let r_real_next : Fin (2 ^ d) → Fin (2 ^ n_next) :=
          fun y => nmFin δx.1.1 (vCurOf α_real (r_real y))
        let r_tamp_next : Fin t → Fin (2 ^ d) → Fin (2 ^ n_next) :=
          fun j y => nmFin (δx.2 j) (vCurOf (α_tamp j) (r_tamp j y))
        have hcongr_δx : snmDistError μX' μYγ
            (fun x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val rem
                (nmFin (pvOf x γ.1) (vCurOf α_real (r_real y))).val))
            (fun j x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val rem
                (nmFin (pvOf x (γ.2 j)) (vCurOf (α_tamp j) (r_tamp j y))).val)) =
            snmDistError μX' μYγ
              (fun x y => snmFinalBit k_pv d_fin x.val
                (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val rem (r_real_next y).val))
              (fun j x y => snmFinalBit k_pv d_fin x.val
                (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val rem (r_tamp_next j y).val)) := by
          refine snmDistError_congr_on_supp μX' μYγ _ _ _ _ (fun x y hx _ => ?_) (fun j x y hx _ => ?_)
          · have hxeq := (condOnFun_support μX hX δx x hδx_pos hx).1
            have hu0 : pvOf x γ.1 = δx.1.1 := congrArg (fun p => p.1.1) hxeq
            simp only [r_real_next, hu0]
          · have hxeq := (condOnFun_support μX hX δx x hδx_pos hx).1
            have huj : pvOf x (γ.2 j) = δx.2 j := congrArg (fun p => p.2 j) hxeq
            simp only [r_tamp_next, huj]
        rw [hcongr_δx]
        let gNext : Fin (2 ^ d) → Fin (2 ^ n_next) :=
          fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y))
        rw [snmDistError_condY μX' μYγ _ _ gNext]
        have hδx_j0 : δx.1.2 = δx.2 j₀ := by
          simp only [FinDist.map, Finset.sum_filter] at hδx_pos
          obtain ⟨x₀, _, hx₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδx_pos.ne'
          have hxeq : hX x₀ = δx := by by_contra hne; rw [if_neg hne] at hx₀; exact hx₀ rfl
          have h1 : δx.1.2 = pvOf x₀ (γ.2 j₀) := (congrArg (fun p => p.1.2) hxeq).symm
          have h2 : δx.2 j₀ = pvOf x₀ (γ.2 j₀) := (congrArg (fun p => p.2 j₀) hxeq).symm
          rw [h1, h2]
        have hEach_r' : ∀ r' : Fin (2 ^ n_next), 0 < (μYγ.map gNext).prob r' →
            snmDistError μX' (condOnFun μYγ gNext r')
              (fun x y => snmFinalBit k_pv d_fin x.val
                (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val rem (r_real_next y).val))
              (fun j x y => snmFinalBit k_pv d_fin x.val
                (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val rem (r_tamp_next j y).val))
            ≤ 2 * (8 : ℝ) ^ rem * FinDist.tvd ((condOnFun μYγ gNext r').map r_real_next) FinDist.univUniform + B_rem := by
          intro r' hr'_pos
          let c_next : Fin t → Fin (2 ^ n_next) := fun j =>
            if j = j₀ then r' else nmFin (δx.2 j) (vCurOf (α_tamp j) (c_tamp j))
          have htamp_next_const : ∀ j : Fin t, j.val < t - rem → ∀ y : Fin (2 ^ d),
              0 < (condOnFun μYγ gNext r').prob y → r_tamp_next j y = c_next j := by
            intro j hj y hy
            obtain ⟨hy_g, hy_γ⟩ := condOnFun_support μYγ gNext r' y hr'_pos hy
            have hy_orig : 0 < μY.prob y := (condOnFun_support μY gY γ y hγ_pos hy_γ).2
            by_cases hjj : j = j₀
            · subst hjj
              simp only [c_next, if_pos rfl, r_tamp_next, ← hδx_j0]
              exact hy_g
            · simp only [c_next, if_neg hjj, r_tamp_next]
              have hlt_prev : j.val < t - (rem + 1) := by
                have hne : j.val ≠ t - (rem + 1) := fun h => hjj (Fin.ext h)
                omega
              rw [htamp_c j hlt_prev y hy_orig]
          have hclose_next : ∃ ν' : FinDist (Fin (2 ^ n_next)),
              (∀ z : Fin (2 ^ n_next), ν'.prob z ≤ 1 / ((2 ^ n_next : ℕ) : ℝ)) ∧
              FinDist.tvd ((condOnFun μYγ gNext r').map r_real_next) ν' ≤
                FinDist.tvd ((condOnFun μYγ gNext r').map r_real_next) FinDist.univUniform :=
            ⟨FinDist.univUniform, fun z => by simp [FinDist.univUniform], le_rfl⟩
          have hih := ih hrem_le' μX' (condOnFun μYγ gNext r') K_next 1
            (FinDist.tvd ((condOnFun μYγ gNext r').map r_real_next) FinDist.univUniform)
            le_rfl le_rfl hCtop_ge1 (fun _ => rfl)
            (by unfold FinDist.tvd; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
            hμX'_ent r_real_next r_tamp_next c_next htamp_next_const hclose_next
          dsimp [B_rem]
          linarith
        calc
          ∑ r' : Fin (2 ^ n_next), (μYγ.map gNext).prob r' *
              snmDistError μX' (condOnFun μYγ gNext r')
                (fun x y => snmFinalBit k_pv d_fin x.val
                  (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val rem (r_real_next y).val))
                (fun j x y => snmFinalBit k_pv d_fin x.val
                  (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val rem (r_tamp_next j y).val))
            ≤ ∑ r' : Fin (2 ^ n_next), (μYγ.map gNext).prob r' *
                (2 * (8 : ℝ) ^ rem * FinDist.tvd ((condOnFun μYγ gNext r').map r_real_next) FinDist.univUniform + B_rem) := by
              refine Finset.sum_le_sum (fun r' _ => ?_)
              by_cases hr' : 0 < (μYγ.map gNext).prob r'
              · exact mul_le_mul_of_nonneg_left (hEach_r' r' hr') hr'.le
              · have h0 : (μYγ.map gNext).prob r' = 0 := le_antisymm (not_lt.mp hr') ((μYγ.map gNext).nonneg r')
                rw [h0, zero_mul, zero_mul]
          _ = B_rem + 2 * (8 : ℝ) ^ rem *
                ∑ r' : Fin (2 ^ n_next), (μYγ.map gNext).prob r' *
                  FinDist.tvd ((condOnFun μYγ gNext r').map r_real_next) FinDist.univUniform := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (μYγ.map gNext).sum_eq_one, one_mul]
              rw [add_comm]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun r' _ => by ring)
      have hv_diff_γ : ∀ y : Fin (2 ^ d), 0 < μYγ.prob y →
          vCurOf (α_tamp j₀) (r_tamp j₀ y) ≠ vCurOf α_real (r_real y) := by
        intro y _ heq
        have hv := congrArg (fun z : Fin (2 ^ n_cur) => z.val % 2 ^ L_α) heq
        dsimp [vCurOf] at hv
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (α_tamp j₀).isLt, Nat.mod_eq_of_lt α_real.isLt] at hv
        exact hα_diff j₀ (Fin.ext hv)
      have hround_tvd := nmExt_round_tvd hn_cur_ge1 hM_cur_pos hM_cur_le nmExt ε_nm hε_nm_nn
        hnm_lt hnm_sec μX μYγ (fun x => pvOf x γ.1) (fun x => pvOf x (γ.2 j₀))
        (fun y => vCurOf α_real (r_real y)) (fun y => vCurOf (α_tamp j₀) (r_tamp j₀ y))
        extraX hv_diff_γ
      calc
        snmDistError μX μYγ _ _
          ≤ ∑ δx, (μX.map hX).prob δx * snmDistError (condOnFun μX hX δx) μYγ _ _ := hcondX
        _ = (∑ δx ∈ BadX, (μX.map hX).prob δx * snmDistError (condOnFun μX hX δx) μYγ _ _) +
            (∑ δx ∈ GoodX, (μX.map hX).prob δx * snmDistError (condOnFun μX hX δx) μYγ _ _) := by
            rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
        _ ≤ (∑ δx ∈ BadX, (μX.map hX).prob δx * 1) +
            (∑ δx ∈ GoodX, (μX.map hX).prob δx *
              (B_rem + 2 * (8 : ℝ) ^ rem *
                ∑ r' : Fin (2 ^ n_next),
                  (μYγ.map (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y)))).prob r' *
                    FinDist.tvd
                      ((condOnFun μYγ (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y))) r').map
                        (fun y => nmFin δx.1.1 (vCurOf α_real (r_real y))))
                      FinDist.univUniform)) := by
            refine add_le_add (Finset.sum_le_sum (fun δx _ =>
              mul_le_mul_of_nonneg_left (snmDistError_le_one _ _ _ _) ((μX.map hX).nonneg δx)))
              (Finset.sum_le_sum (fun δx hδx => ?_))
            by_cases hp : 0 < (μX.map hX).prob δx
            · exact mul_le_mul_of_nonneg_left (hGoodX_each δx hδx hp) hp.le
            · have h0 : (μX.map hX).prob δx = 0 := le_antisymm (not_lt.mp hp) ((μX.map hX).nonneg δx)
              rw [h0, zero_mul, zero_mul]
        _ ≤ δ + (B_rem + 2 * (8 : ℝ) ^ rem *
              ∑ δx, (μX.map hX).prob δx *
                ∑ r' : Fin (2 ^ n_next),
                  (μYγ.map (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y)))).prob r' *
                    FinDist.tvd
                      ((condOnFun μYγ (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y))) r').map
                        (fun y => nmFin δx.1.1 (vCurOf α_real (r_real y))))
                      FinDist.univUniform) := by
            refine add_le_add (by simpa only [mul_one] using hBadX_mass) ?_
            have htvd_nn : ∀ (μ₁ μ₂ : FinDist (Fin (2 ^ n_next))), 0 ≤ FinDist.tvd μ₁ μ₂ := fun μ₁ μ₂ => by
              unfold FinDist.tvd
              exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
            have hle_all : ∑ δx ∈ GoodX, (μX.map hX).prob δx *
                (B_rem + 2 * (8 : ℝ) ^ rem *
                  ∑ r' : Fin (2 ^ n_next),
                    (μYγ.map (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y)))).prob r' *
                      FinDist.tvd
                        ((condOnFun μYγ (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y))) r').map
                          (fun y => nmFin δx.1.1 (vCurOf α_real (r_real y))))
                        FinDist.univUniform) ≤
                ∑ δx, (μX.map hX).prob δx *
                  (B_rem + 2 * (8 : ℝ) ^ rem *
                    ∑ r' : Fin (2 ^ n_next),
                      (μYγ.map (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y)))).prob r' *
                        FinDist.tvd
                          ((condOnFun μYγ (fun y => nmFin δx.1.2 (vCurOf (α_tamp j₀) (r_tamp j₀ y))) r').map
                            (fun y => nmFin δx.1.1 (vCurOf α_real (r_real y))))
                          FinDist.univUniform) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun δx _ _ =>
                mul_nonneg ((μX.map hX).nonneg δx) (add_nonneg hB_rem_nn (mul_nonneg (by positivity)
                  (Finset.sum_nonneg (fun r' _ => mul_nonneg ((μYγ.map _).nonneg r') (htvd_nn _ _))))))
            refine hle_all.trans (le_of_eq ?_)
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (μX.map hX).sum_eq_one, one_mul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun δx _ => by ring)
        _ ≤ δ + B_rem + 2 * (8 : ℝ) ^ rem *
              (ε_nm + 2 * excess (μX.map (fun x => pvOf x γ.1)) M_cur +
                2 * excess (μYγ.map (fun y => vCurOf α_real (r_real y))) M_cur) := by
            have h8pos : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ rem := by positivity
            have := mul_le_mul_of_nonneg_left hround_tvd h8pos
            linarith
    have havg : snmDistError μX μY
        (fun x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val α_real.val (rem + 1) (r_real y).val))
        (fun j x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv L_α x.val (α_tamp j).val (rem + 1) (r_tamp j y).val))
        ≤ δ + B_rem + 2 * (8 : ℝ) ^ rem *
            (ε_nm + 2 * (2 * η + 2 * C_top * ε_pv_max) +
              2 * ((1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ) + 2 * η)) := by
      rw [hcondY]
      calc
        ∑ γ, (μY.map gY).prob γ * snmDistError μX (condOnFun μY gY γ) _ _
          ≤ ∑ γ, (μY.map gY).prob γ *
              (δ + B_rem + 2 * (8 : ℝ) ^ rem *
                (ε_nm + 2 * excess (μX.map (fun x => pvOf x γ.1)) M_cur +
                  2 * excess ((condOnFun μY gY γ).map (fun y => vCurOf α_real (r_real y))) M_cur)) := by
            refine Finset.sum_le_sum (fun γ _ => ?_)
            by_cases hγ : 0 < (μY.map gY).prob γ
            · exact mul_le_mul_of_nonneg_left (hEach_γ γ hγ) hγ.le
            · have h0 : (μY.map gY).prob γ = 0 := le_antisymm (not_lt.mp hγ) ((μY.map gY).nonneg γ)
              rw [h0, zero_mul, zero_mul]
        _ = (δ + B_rem + 2 * (8 : ℝ) ^ rem * ε_nm) +
            4 * (8 : ℝ) ^ rem * (∑ γ, (μY.map gY).prob γ * excess (μX.map (fun x => pvOf x γ.1)) M_cur) +
            4 * (8 : ℝ) ^ rem * (∑ γ, (μY.map gY).prob γ *
              excess ((condOnFun μY gY γ).map (fun y => vCurOf α_real (r_real y))) M_cur) := by
            have hterm : ∀ γ, (μY.map gY).prob γ *
                (δ + B_rem + 2 * (8 : ℝ) ^ rem *
                  (ε_nm + 2 * excess (μX.map (fun x => pvOf x γ.1)) M_cur +
                    2 * excess ((condOnFun μY gY γ).map (fun y => vCurOf α_real (r_real y))) M_cur)) =
                (μY.map gY).prob γ * (δ + B_rem + 2 * (8 : ℝ) ^ rem * ε_nm) +
                (4 * (8 : ℝ) ^ rem) * ((μY.map gY).prob γ * excess (μX.map (fun x => pvOf x γ.1)) M_cur) +
                (4 * (8 : ℝ) ^ rem) * ((μY.map gY).prob γ *
                  excess ((condOnFun μY gY γ).map (fun y => vCurOf α_real (r_real y))) M_cur) := fun γ => by ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              (μY.map gY).sum_eq_one, one_mul]
        _ ≤ _ := by
            have h4pos : (0 : ℝ) ≤ 4 * (8 : ℝ) ^ rem := by positivity
            have h1 := mul_le_mul_of_nonneg_left hu_excess_avg h4pos
            have h2 := mul_le_mul_of_nonneg_left hv_excess_avg h4pos
            linarith
    have h8nn : (0 : ℝ) ≤ (8 : ℝ) ^ rem := by positivity
    have h8_le : (8 : ℝ) ^ rem ≤ (8 : ℝ) ^ (rem + 1) := by
      rw [pow_succ]; linarith
    have hstep_nn : 0 ≤ ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ) := by positivity
    have hpow_succ : (8 : ℝ) ^ (rem + 1) = (8 : ℝ) ^ rem * 8 := pow_succ 8 rem
    have hcast_succ : ((rem + 1 : ℕ) : ℝ) = (rem : ℝ) + 1 := Nat.cast_succ rem
    have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
    dsimp [B_rem] at havg
    rw [hcast_succ]
    have h3 : (rem : ℝ) * (2 * (8 : ℝ) ^ rem * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ))) ≤
        (rem : ℝ) * (2 * (8 : ℝ) ^ (rem + 1) * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hstep_nn) hrem_nn
    have h4 : 2 * (8 : ℝ) ^ rem * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ)) ≤
        2 * (8 : ℝ) ^ (rem + 1) * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hstep_nn
    have h5 : 2 * (8 : ℝ) ^ rem * (ε_nm + 2 * (2 * η + 2 * C_top * ε_pv_max) + 2 * (1 / ((2 ^ s_bits : ℕ) : ℝ) + 2 * η)) =
        2 * (8 : ℝ) ^ (rem + 1) * η + 2 * (8 : ℝ) ^ rem * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ s_bits : ℕ) : ℝ)) := by
      rw [hpow_succ]; ring
    linarith [havg, h3, h4, h5]
theorem snm_advice_collision {w d t : ℕ} (k_tag d_x d_y : ℕ)
    (hw_le : w ≤ (d_x + 1) * bfWidth (k_tag + 1))
    (hd_le : d ≤ (d_y + 1) * bfWidth k_tag)
    (h3La_le : 3 * bfWidth (k_tag + 1) ≤ d)
    (μX : FinDist (Fin (2 ^ w))) (K_X : ℝ) (hKX_pos : 0 < K_X)
    (hX_ent : ∀ x : Fin (2 ^ w), μX.prob x ≤ 1 / K_X)
    (tamper : Fin t → Fin (2 ^ d) → Fin (2 ^ d))
    (htamper : ∀ j y, tamper j y ≠ y) :
    let k_a := k_tag + 1
    let L_a := bfWidth k_a
    let L_tag := bfWidth k_tag
    let Y0Of : Fin (2 ^ d) → Fin (2 ^ (3 * L_a)) := fun y =>
      ⟨y.val % 2 ^ (3 * L_a), Nat.mod_lt _ (by positivity)⟩
    let ZaOf : Fin (2 ^ w) → Fin (2 ^ (3 * L_a)) → Fin (2 ^ L_tag) := fun x y0 =>
      ⟨gf2TruncExtPacked k_a d_x L_tag y0.val x.val, gf2TruncExtPacked_lt k_a d_x L_tag y0.val x.val⟩
    let tagOf : Fin (2 ^ d) → Fin (2 ^ L_tag) → Fin (2 ^ L_tag) := fun y z =>
      ⟨gf2PolyEval k_tag d_y y.val z.val, gf2PolyEval_lt k_tag d_y y.val z.val⟩
    let αOf : Fin (2 ^ w) → Fin (2 ^ d) → Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag) := fun x y =>
      (Y0Of y, tagOf y (ZaOf x (Y0Of y)))
    (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
      (fun xy => ∃ j : Fin t, αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2)
    ≤ (t : ℝ) * (Real.sqrt ((2 : ℝ) ^ L_tag * (1 / K_X + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
        (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) := by
  classical
  intro k_a L_a L_tag Y0Of ZaOf tagOf αOf
  have hLtag_le_La : L_tag ≤ L_a := by
    dsimp [L_tag, L_a, k_a, bfWidth]
    rw [pow_succ]; omega
  have hunion : (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
      (fun xy => ∃ j : Fin t, αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2) ≤
      ∑ j : Fin t, (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
        (fun xy => αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2) := by
    simp only [FinDist.event, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun xy _ => ?_)
    by_cases h : ∃ j : Fin t, αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2
    · rw [if_pos h]
      obtain ⟨j₀, hj₀⟩ := h
      calc
        (μX.prod FinDist.univUniform).prob xy
          = (if αOf xy.1 (tamper j₀ xy.2) = αOf xy.1 xy.2 then (μX.prod FinDist.univUniform).prob xy else 0) :=
            (if_pos hj₀).symm
        _ ≤ ∑ j : Fin t, if αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2 then (μX.prod FinDist.univUniform).prob xy else 0 :=
            Finset.single_le_sum (f := fun j : Fin t =>
              if αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2 then (μX.prod FinDist.univUniform).prob xy else 0)
              (fun j _ => by split_ifs <;> [exact (μX.prod _).nonneg xy; exact le_rfl])
              (Finset.mem_univ j₀)
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact (μX.prod _).nonneg xy; exact le_rfl])
  have heach_j : ∀ j : Fin t,
      (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
        (fun xy => αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2) ≤
      Real.sqrt ((2 : ℝ) ^ L_tag * (1 / K_X + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
        (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
    intro j
    have hsub : (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
        (fun xy => αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2) ≤
        (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
          (fun xy => tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of xy.2)) = tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2))) := by
      simp only [FinDist.event, Finset.sum_filter]
      refine Finset.sum_le_sum (fun xy _ => ?_)
      by_cases h : αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2
      · have h1 : Y0Of (tamper j xy.2) = Y0Of xy.2 := (Prod.mk.inj h).1
        have h2 : tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2))) =
            tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)) := (Prod.mk.inj h).2
        rw [h1] at h2
        rw [if_pos h, if_pos h2]
      · rw [if_neg h]; split_ifs <;> [exact (μX.prod _).nonneg xy; exact le_rfl]
    have hcoll_y : ∀ y : Fin (2 ^ d),
        ((Finset.univ.filter (fun z : Fin (2 ^ L_tag) => tagOf (tamper j y) z = tagOf y z)).card : ℝ) ≤
          (d_y : ℝ) := by
      intro y
      let F := BinField k_tag
      let embedY : Fin (2 ^ d) → (Fin (d_y + 1) → F) := fun u i =>
        binFieldOfNat k_tag ((u.val / 2 ^ (i.val * L_tag)) % 2 ^ L_tag)
      have hembedY_ne : embedY (tamper j y) ≠ embedY y := by
        intro heq
        apply htamper j y
        have hrec : ∀ (u t : ℕ), u < 2 ^ (t * L_tag) →
            u = ∑ i ∈ Finset.range t, ((u / 2 ^ (i * L_tag)) % 2 ^ L_tag) * 2 ^ (i * L_tag) := by
          intro u t
          induction t generalizing u with
          | zero => intro hu; simp at hu; simp [hu]
          | succ t ih =>
            intro hu
            rw [Finset.sum_range_succ]
            have hdiv_lt : u / 2 ^ (t * L_tag) < 2 ^ L_tag := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show L_tag + t * L_tag = (t + 1) * L_tag by ring]
              exact hu
            have hmod_eq : (u / 2 ^ (t * L_tag)) % 2 ^ L_tag = u / 2 ^ (t * L_tag) := Nat.mod_eq_of_lt hdiv_lt
            have hlow : ∀ i ∈ Finset.range t,
                ((u % 2 ^ (t * L_tag)) / 2 ^ (i * L_tag)) % 2 ^ L_tag = (u / 2 ^ (i * L_tag)) % 2 ^ L_tag := by
              intro i hi
              have hilt : i < t := Finset.mem_range.mp hi
              have hpow : 2 ^ (t * L_tag) = 2 ^ (i * L_tag) * 2 ^ ((t - i) * L_tag) := by
                rw [← pow_add]; congr 1; zify [hilt.le]; ring
              rw [hpow, Nat.mod_mul_right_div_self]
              exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by
                have : 1 ≤ t - i := by omega
                calc L_tag = 1 * L_tag := by ring
                  _ ≤ (t - i) * L_tag := Nat.mul_le_mul_right L_tag this))
            have hih := (ih (u % 2 ^ (t * L_tag)) (Nat.mod_lt _ (by positivity))).trans
              (Finset.sum_congr rfl (fun i hi => by rw [hlow i hi]))
            rw [hmod_eq, ← hih, mul_comm (u / 2 ^ (t * L_tag)), add_comm]
            exact (Nat.div_add_mod u (2 ^ (t * L_tag))).symm
        apply Fin.ext
        rw [hrec (tamper j y).val (d_y + 1) (lt_of_lt_of_le (tamper j y).isLt (Nat.pow_le_pow_right (by decide) hd_le)),
            hrec y.val (d_y + 1) (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) hd_le))]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hfi := congrFun heq ⟨i, Finset.mem_range.mp hi⟩
        dsimp [embedY] at hfi
        have hn := congrArg (natOfBinField k_tag) hfi
        rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))] at hn
        rw [hn]
      have hbf_inj : Function.Injective (fun z : Fin (2 ^ L_tag) => binFieldOfNat k_tag z.val) := by
        intro z₁ z₂ h
        have hn := congrArg (natOfBinField k_tag) h
        rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
            Nat.mod_eq_of_lt z₁.isLt, Nat.mod_eq_of_lt z₂.isLt] at hn
        exact Fin.ext hn
      have hsub_roots : (Finset.univ.filter (fun z : Fin (2 ^ L_tag) => tagOf (tamper j y) z = tagOf y z)).image
          (fun z => binFieldOfNat k_tag z.val) ⊆
          Finset.univ.filter (fun r : F => fieldPolyEval (embedY (tamper j y)) r = fieldPolyEval (embedY y) r) := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
        have hteq : tagOf (tamper j y) z = tagOf y z := (Finset.mem_filter.mp hz).2
        have hnat : gf2PolyEval k_tag d_y (tamper j y).val z.val = gf2PolyEval k_tag d_y y.val z.val :=
          congrArg Fin.val hteq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← binFieldOfNat_gf2PolyEval, ← binFieldOfNat_gf2PolyEval, hnat]
      have hcard_le : (Finset.univ.filter (fun z : Fin (2 ^ L_tag) => tagOf (tamper j y) z = tagOf y z)).card ≤ d_y := by
        calc
          (Finset.univ.filter (fun z : Fin (2 ^ L_tag) => tagOf (tamper j y) z = tagOf y z)).card
            = ((Finset.univ.filter (fun z : Fin (2 ^ L_tag) => tagOf (tamper j y) z = tagOf y z)).image
                (fun z => binFieldOfNat k_tag z.val)).card :=
              (Finset.card_image_of_injective _ hbf_inj).symm
          _ ≤ (Finset.univ.filter (fun r : F =>
                fieldPolyEval (embedY (tamper j y)) r = fieldPolyEval (embedY y) r)).card :=
              Finset.card_le_card hsub_roots
          _ ≤ d_y := fieldPolyEval_collision_card_le (embedY (tamper j y)) (embedY y) hembedY_ne
      exact_mod_cast hcard_le
    let ExtFin : Fin (2 ^ (3 * L_a)) → Fin (2 ^ w) → Fin (2 ^ L_tag) := fun y0 x => ZaOf x y0
    have hev_eq : (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
        (fun xy => tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of xy.2)) = tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2))) =
        ∑ y0 : Fin (2 ^ (3 * L_a)), ∑ z : Fin (2 ^ L_tag),
          (strongExtDist μX ExtFin).prob (y0, z) *
            ((Finset.univ.filter (fun y : Fin (2 ^ d) =>
              Y0Of y = y0 ∧ tagOf (tamper j y) z = tagOf y z)).card : ℝ) / ((2 ^ (d - 3 * L_a) : ℕ) : ℝ) := by
      have hstr_prob : ∀ (y0 : Fin (2 ^ (3 * L_a))) (z : Fin (2 ^ L_tag)),
          (strongExtDist μX ExtFin).prob (y0, z) =
            (1 / ((2 ^ (3 * L_a) : ℕ) : ℝ)) * μX.event (fun x => ZaOf x y0 = z) := by
        intro y0 z
        simp only [strongExtDist, FinDist.map, FinDist.prod, FinDist.univUniform, FinDist.event,
          Fintype.card_fin, Finset.sum_filter]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y0]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hz : ZaOf x y0 = z
          · rw [if_pos (by simp [ExtFin, hz]), if_pos hz]
          · rw [if_neg (fun h => hz (Prod.mk.inj h).2), if_neg hz, mul_zero]
        · intro y' _ hy'; exact Finset.sum_eq_zero (fun x _ => if_neg (fun h => hy' (Prod.mk.inj h).1))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hpow : ((2 ^ d : ℕ) : ℝ) = ((2 ^ (3 * L_a) : ℕ) : ℝ) * ((2 ^ (d - 3 * L_a) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ d = 2 ^ (3 * L_a) * 2 ^ (d - 3 * L_a) by
          rw [← pow_add, Nat.add_sub_cancel' h3La_le])
      simp_rw [hstr_prob]
      simp only [FinDist.event, FinDist.prod, FinDist.univUniform, Fintype.card_fin, Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      symm
      calc
        ∑ y0 : Fin (2 ^ (3 * L_a)), ∑ z : Fin (2 ^ L_tag),
            ((1 / ((2 ^ (3 * L_a) : ℕ) : ℝ)) * (∑ x : Fin (2 ^ w), if ZaOf x y0 = z then μX.prob x else 0)) *
              ((Finset.univ.filter (fun y : Fin (2 ^ d) =>
                Y0Of y = y0 ∧ tagOf (tamper j y) z = tagOf y z)).card : ℝ) / ((2 ^ (d - 3 * L_a) : ℕ) : ℝ)
          = ∑ y0 : Fin (2 ^ (3 * L_a)), ∑ z : Fin (2 ^ L_tag), ∑ x : Fin (2 ^ w), ∑ y : Fin (2 ^ d),
              if Y0Of y = y0 ∧ ZaOf x y0 = z ∧ tagOf (tamper j y) z = tagOf y z then
                μX.prob x * (1 / ((2 ^ d : ℕ) : ℝ)) else 0 := by
            refine Finset.sum_congr rfl (fun y0 _ => Finset.sum_congr rfl (fun z _ => ?_))
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            rw [show ((1 / ((2 ^ (3 * L_a) : ℕ) : ℝ)) * (∑ x : Fin (2 ^ w), if ZaOf x y0 = z then μX.prob x else 0)) =
                ∑ x : Fin (2 ^ w), (1 / ((2 ^ (3 * L_a) : ℕ) : ℝ)) * (if ZaOf x y0 = z then μX.prob x else 0) from
                Finset.mul_sum _ _ _]
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases h1 : ZaOf x y0 = z <;> by_cases h2 : Y0Of y = y0 ∧ tagOf (tamper j y) z = tagOf y z
            · rw [if_pos h1, if_pos h2, if_pos ⟨h2.1, h1, h2.2⟩, Nat.cast_one, hpow]
              have hA : ((2 ^ (3 * L_a) : ℕ) : ℝ) ≠ 0 := by positivity
              have hB : ((2 ^ (d - 3 * L_a) : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hA, hB]
            · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ⟨h.1, h.2.2⟩)]; simp
            · rw [if_neg h1, if_neg (fun h : Y0Of y = y0 ∧ ZaOf x y0 = z ∧ tagOf (tamper j y) z = tagOf y z => h1 h.2.1)]
              simp
            · rw [if_neg h1, if_neg (fun h : Y0Of y = y0 ∧ ZaOf x y0 = z ∧ tagOf (tamper j y) z = tagOf y z => h1 h.2.1)]
              simp
        _ = ∑ x : Fin (2 ^ w), ∑ y : Fin (2 ^ d),
              ∑ y0 : Fin (2 ^ (3 * L_a)), ∑ z : Fin (2 ^ L_tag),
                if Y0Of y = y0 ∧ ZaOf x y0 = z ∧ tagOf (tamper j y) z = tagOf y z then
                  μX.prob x * (1 / ((2 ^ d : ℕ) : ℝ)) else 0 := by
            trans (∑ y0, ∑ x, ∑ z, ∑ y,
                if Y0Of y = y0 ∧ ZaOf x y0 = z ∧ tagOf (tamper j y) z = tagOf y z then
                  μX.prob x * (1 / ((2 ^ d : ℕ) : ℝ)) else 0)
            · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            trans (∑ x, ∑ y0, ∑ z, ∑ y,
                if Y0Of y = y0 ∧ ZaOf x y0 = z ∧ tagOf (tamper j y) z = tagOf y z then
                  μX.prob x * (1 / ((2 ^ d : ℕ) : ℝ)) else 0)
            · exact Finset.sum_comm
            refine Finset.sum_congr rfl (fun x _ => ?_)
            trans (∑ y0, ∑ y, ∑ z,
                if Y0Of y = y0 ∧ ZaOf x y0 = z ∧ tagOf (tamper j y) z = tagOf y z then
                  μX.prob x * (1 / ((2 ^ d : ℕ) : ℝ)) else 0)
            · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            exact Finset.sum_comm
        _ = ∑ x : Fin (2 ^ w), ∑ y : Fin (2 ^ d),
              if tagOf (tamper j y) (ZaOf x (Y0Of y)) = tagOf y (ZaOf x (Y0Of y)) then
                μX.prob x * (1 / ((2 ^ d : ℕ) : ℝ)) else 0 := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            rw [Finset.sum_eq_single (Y0Of y)]
            · rw [Finset.sum_eq_single (ZaOf x (Y0Of y))]
              · simp only [true_and]
              · intro z _ hz; exact if_neg (fun h => hz h.2.1.symm)
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y0 _ hy0; exact Finset.sum_eq_zero (fun z _ => if_neg (fun h => hy0 h.1.symm))
            · intro hm; exact absurd (Finset.mem_univ _) hm
    let fY : Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag) → ℝ := fun p =>
      ((Finset.univ.filter (fun y : Fin (2 ^ d) =>
        Y0Of y = p.1 ∧ tagOf (tamper j y) p.2 = tagOf y p.2)).card : ℝ) / ((2 ^ (d - 3 * L_a) : ℕ) : ℝ)
    have hfY_le1 : ∀ p, fY p ≤ 1 := by
      intro p
      dsimp [fY]
      rw [div_le_one (by positivity)]
      have hsub_fib : Finset.univ.filter (fun y : Fin (2 ^ d) => Y0Of y = p.1 ∧ tagOf (tamper j y) p.2 = tagOf y p.2) ⊆
          Finset.univ.filter (fun y : Fin (2 ^ d) => y.val % 2 ^ (3 * L_a) = p.1.val) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_univ y, congrArg Fin.val hy.2.1⟩
      have hcard := (Finset.card_le_card hsub_fib).trans_eq (mod_fiber_card h3La_le p.1)
      exact_mod_cast hcard
    have hfY_nn : ∀ p, 0 ≤ fY p := fun p => by dsimp [fY]; positivity
    have hunif_sum : ∑ p : Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag),
        (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p * fY p ≤
        (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
      have hpow : ((2 ^ d : ℕ) : ℝ) = ((2 ^ (3 * L_a) : ℕ) : ℝ) * ((2 ^ (d - 3 * L_a) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ d = 2 ^ (3 * L_a) * 2 ^ (d - 3 * L_a) by
          rw [← pow_add, Nat.add_sub_cancel' h3La_le])
      have hrew : ∑ p : Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag),
          (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p * fY p =
          (1 / (((2 ^ d : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ))) *
            ∑ y : Fin (2 ^ d),
              ((Finset.univ.filter (fun z : Fin (2 ^ L_tag) => tagOf (tamper j y) z = tagOf y z)).card : ℝ) := by
        simp only [FinDist.univUniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, fY]
        rw [Fintype.sum_prod_type]
        have hconst : ∀ y0 z,
            (1 / (((2 ^ (3 * L_a) : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ))) *
              (((Finset.univ.filter (fun y : Fin (2 ^ d) => Y0Of y = y0 ∧ tagOf (tamper j y) z = tagOf y z)).card : ℝ) /
                ((2 ^ (d - 3 * L_a) : ℕ) : ℝ)) =
            (1 / (((2 ^ d : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ))) *
              ((Finset.univ.filter (fun y : Fin (2 ^ d) => Y0Of y = y0 ∧ tagOf (tamper j y) z = tagOf y z)).card : ℝ) := by
          intro y0 z
          rw [hpow]
          have h1 : ((2 ^ (3 * L_a) : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((2 ^ (d - 3 * L_a) : ℕ) : ℝ) ≠ 0 := by positivity
          have h3 : ((2 ^ L_tag : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2, h3]
        simp_rw [hconst, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_one]
        trans (∑ y : Fin (2 ^ d), ∑ y0 : Fin (2 ^ (3 * L_a)), ∑ z : Fin (2 ^ L_tag),
            if Y0Of y = y0 ∧ tagOf (tamper j y) z = tagOf y z then (1 : ℝ) else 0)
        · trans (∑ y0, ∑ y, ∑ z, if Y0Of y = y0 ∧ tagOf (tamper j y) z = tagOf y z then (1 : ℝ) else 0)
          · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single (Y0Of y)]
          · simp only [true_and]
          · intro y0 _ hy0; exact Finset.sum_eq_zero (fun z _ => if_neg (fun h => hy0 h.1.symm))
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hrew]
      calc
        (1 / (((2 ^ d : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ))) *
            ∑ y : Fin (2 ^ d),
              ((Finset.univ.filter (fun z : Fin (2 ^ L_tag) => tagOf (tamper j y) z = tagOf y z)).card : ℝ)
          ≤ (1 / (((2 ^ d : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ))) * ∑ _y : Fin (2 ^ d), (d_y : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hcoll_y y)) (by positivity)
        _ = (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have h2d : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
            have h2t : ((2 ^ L_tag : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [h2d, h2t]
    have hpert : ∑ p : Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag), (strongExtDist μX ExtFin).prob p * fY p ≤
        2 * FinDist.tvd (strongExtDist μX ExtFin) FinDist.univUniform +
        ∑ p : Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag),
          (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p * fY p := by
      have hdiff : ∑ p, (strongExtDist μX ExtFin).prob p * fY p -
          ∑ p, (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p * fY p ≤
          2 * FinDist.tvd (strongExtDist μX ExtFin) FinDist.univUniform := by
        rw [← Finset.sum_sub_distrib]
        unfold FinDist.tvd
        have hle : ∑ p : Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag),
            ((strongExtDist μX ExtFin).prob p * fY p -
             (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p * fY p) ≤
            ∑ p, |(strongExtDist μX ExtFin).prob p -
              (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p| := by
          refine Finset.sum_le_sum (fun p _ => ?_)
          have habs := le_abs_self ((strongExtDist μX ExtFin).prob p -
            (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p)
          have h1 : ((strongExtDist μX ExtFin).prob p -
              (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p) * fY p ≤
              |(strongExtDist μX ExtFin).prob p -
                (FinDist.univUniform (α := Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag))).prob p| * 1 :=
            (mul_le_mul_of_nonneg_right habs (hfY_nn p)).trans
              (mul_le_mul_of_nonneg_left (hfY_le1 p) (abs_nonneg _))
          linarith
        linarith
      linarith
    have hstr := gf2TruncExtPacked_strongExt k_a d_x L_tag w hLtag_le_La hw_le μX K_X hKX_pos hX_ent
    have hev_prod : ∑ p : Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag), (strongExtDist μX ExtFin).prob p * fY p =
        (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
          (fun xy => tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of xy.2)) = tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2))) := by
      rw [hev_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun y0 _ => Finset.sum_congr rfl (fun z _ => by dsimp [fY]; ring))
    linarith
  calc
    (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
        (fun xy => ∃ j : Fin t, αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2)
      ≤ ∑ j : Fin t, (μX.prod (FinDist.univUniform (α := Fin (2 ^ d)))).event
          (fun xy => αOf xy.1 (tamper j xy.2) = αOf xy.1 xy.2) := hunion
    _ ≤ ∑ _j : Fin t, (Real.sqrt ((2 : ℝ) ^ L_tag * (1 / K_X + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
          (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) := Finset.sum_le_sum (fun j _ => heach_j j)
    _ = (t : ℝ) * (Real.sqrt ((2 : ℝ) ^ L_tag * (1 / K_X + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
          (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end LeafC
end

section
namespace LeafC
variable [CohenPTToolkit] [PVOracle]
open Erdos78CZ16 LeafA ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Filter
def snmKtag (c L₀ : ℕ) : ℕ :=
  Nat.log 3 (8 * (c + 2) * L₀ + 2) + 1
def snmKpvOff (t c_g c_e : ℕ) : ℕ :=
  Nat.log 3 (40 * (t + 4) * c_g * c_e + 4) + 2
def snmKpv (t c c_g c_e L₀ : ℕ) : ℕ :=
  snmKtag c L₀ + snmKpvOff t c_g c_e
def snmRpv (t c c_g c_e w : ℕ) : ℕ :=
  Nat.log 3 (w / bfWidth (snmKpv t c c_g c_e (w - 1).size) + 1) + 1
def snmBpv (t c c_g c_e L₀ : ℕ) : ℕ :=
  bfWidth (snmKpv t c c_g c_e L₀) - (10 * t + 13) * bfWidth (snmKtag c L₀)
def snmMBase (t c_g : ℕ) : ℕ :=
  8 * (t + 4) * c_g
def snmKpvConst (t c c_g c_e : ℕ) : ℕ :=
  24000 * (t + 4) * c_g * c_e * (c + 2)
def snmC (t c c_g c_m c_e : ℕ) : ℕ :=
  2 * ((t + 2) * (t + 2) * (c_m * roundMult c_m (snmMBase t c_g) t) + 2) * snmKpvConst t c c_g c_e
def snmBad1 (t c c_g c_e w : ℕ) : Bool :=
  let L₀ := (w - 1).size
  let K_pre := 6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) * L₀ + 2)
  decide (w < 16) || decide (4 * w < K_pre + 8 * (c + 2) * L₀ + 2)
def snmBad2 (t c c_g c_m c_e w : ℕ) : Bool :=
  let L₀ := (w - 1).size
  let k_pv := snmKpv t c c_g c_e L₀
  let L_pv := bfWidth k_pv
  let r_pv := snmRpv t c c_g c_e w
  let M_max := c_m * roundMult c_m (snmMBase t c_g) t
  let C := snmC t c c_g c_m c_e
  decide (4 * w < M_max * L_pv + 3 ^ r_pv * L_pv + 4 * L_pv + C * L₀)
def snmExtFn (t c c_g c_m c_e : ℕ) (nmExt : ℕ × ℕ × ℕ → ℕ) (p : ℕ × ℕ × ℕ) : Bool :=
  let N := p.1
  let x := p.2.1
  let y := p.2.2
  let w := N.size - 1
  if snmBad1 t c c_g c_e w then false
  else if snmBad2 t c c_g c_m c_e w then false
  else
    let L₀ := (w - 1).size
    let k_tag := snmKtag c L₀
    let L_tag := bfWidth k_tag
    let k_a := k_tag + 1
    let L_a := bfWidth k_a
    let k_pv := snmKpv t c c_g c_e L₀
    let L_pv := bfWidth k_pv
    let r_pv := snmRpv t c c_g c_e w
    let b_pv := snmBpv t c c_g c_e L₀
    let mBase := snmMBase t c_g
    let M_0 := roundMult c_m mBase t
    let n_0 := M_0 * L_pv
    let C := snmC t c c_g c_m c_e
    let d_x := w / L_a
    let d_y := (C * L₀) / L_tag
    let d_fin := w / L_pv
    let y0 := y % 2 ^ (3 * L_a)
    let r0 := (y / 2 ^ (3 * L_a)) % 2 ^ n_0
    let z_a := gf2TruncExtPacked k_a d_x L_tag y0 x
    let tag := gf2PolyEval k_tag d_y y z_a
    let α := y0 + tag * 2 ^ (3 * L_a)
    let r_t := snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x α t r0
    snmFinalBit k_pv d_fin x r_t
lemma pow3_natLog3_le (m : ℕ) (hm : 1 ≤ m) : 3 ^ Nat.log 3 m ≤ m :=
  Nat.pow_log_le_self 3 (by omega)
lemma lt_pow3_natLog3_succ (m : ℕ) (_hm : 1 ≤ m) : m < 3 ^ (Nat.log 3 m + 1) :=
  Nat.lt_pow_succ_log_self (by decide) m
lemma bfWidth_snmKtag_bounds (c L₀ : ℕ) :
    2 * (8 * (c + 2) * L₀ + 2) < bfWidth (snmKtag c L₀) ∧
    bfWidth (snmKtag c L₀) ≤ 6 * (8 * (c + 2) * L₀ + 2) := by
  unfold bfWidth snmKtag
  have h1 := pow3_natLog3_le (8 * (c + 2) * L₀ + 2) (by omega)
  have h2 := lt_pow3_natLog3_succ (8 * (c + 2) * L₀ + 2) (by omega)
  rw [pow_succ] at h2 ⊢
  omega
lemma bfWidth_snmKpv_eq (t c c_g c_e L₀ : ℕ) :
    bfWidth (snmKpv t c c_g c_e L₀) = bfWidth (snmKtag c L₀) * 3 ^ snmKpvOff t c_g c_e := by
  unfold bfWidth snmKpv
  rw [pow_add, mul_assoc]
lemma pow3_snmKpvOff_bounds (t c_g c_e : ℕ) :
    3 * (40 * (t + 4) * c_g * c_e + 4) < 3 ^ snmKpvOff t c_g c_e ∧
    3 ^ snmKpvOff t c_g c_e ≤ 9 * (40 * (t + 4) * c_g * c_e + 4) := by
  unfold snmKpvOff
  set M := 40 * (t + 4) * c_g * c_e + 4
  have h1 := pow3_natLog3_le M (by omega)
  have h2 := lt_pow3_natLog3_succ M (by omega)
  have heq : 3 ^ (Nat.log 3 M + 2) = 3 * 3 ^ (Nat.log 3 M + 1) := by rw [pow_succ]; ring
  have heq2 : 3 ^ (Nat.log 3 M + 2) = 9 * 3 ^ Nat.log 3 M := by rw [pow_add]; ring
  omega
lemma bfWidth_snmKpv_le_const (t c c_g c_e L₀ : ℕ) (hL0 : 1 ≤ L₀) (hcg : 1 ≤ c_g) (hce : 1 ≤ c_e) :
    bfWidth (snmKpv t c c_g c_e L₀) ≤ snmKpvConst t c c_g c_e * L₀ := by
  rw [bfWidth_snmKpv_eq]
  have htag := (bfWidth_snmKtag_bounds c L₀).2
  have hoff := (pow3_snmKpvOff_bounds t c_g c_e).2
  have htag' : bfWidth (snmKtag c L₀) ≤ 60 * (c + 2) * L₀ := by
    have : 2 ≤ 2 * (c + 2) * L₀ := by nlinarith
    nlinarith
  have hoff' : 3 ^ snmKpvOff t c_g c_e ≤ 400 * (t + 4) * c_g * c_e := by
    have h1 : 1 ≤ (t + 4) * c_g * c_e := Nat.mul_pos (Nat.mul_pos (by omega) hcg) hce
    linarith
  have hmul := Nat.mul_le_mul htag' hoff'
  calc
    bfWidth (snmKtag c L₀) * 3 ^ snmKpvOff t c_g c_e
      ≤ (60 * (c + 2) * L₀) * (400 * (t + 4) * c_g * c_e) := hmul
    _ = snmKpvConst t c c_g c_e * L₀ := by unfold snmKpvConst; ring
lemma size_sub_one_eq_clog2 (w : ℕ) (hw : 1 ≤ w) : (w - 1).size = Nat.clog 2 w := by
  have h1 : w ≤ 2 ^ (w - 1).size := by
    have := Nat.lt_size_self (w - 1)
    omega
  have hge : Nat.clog 2 w ≤ (w - 1).size := Nat.clog_le_of_le_pow h1
  have hle : (w - 1).size ≤ Nat.clog 2 w := by
    rw [Nat.size_le]
    have hpow : w ≤ 2 ^ Nat.clog 2 w := Nat.le_pow_clog (by decide) w
    omega
  omega
lemma sq_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have : k = 3 := by omega
      subst this; decide
    · have ihk := ih (by omega)
      rw [pow_succ]
      nlinarith
lemma linear_size_eventually_le (K : ℕ) : ∀ᶠ w : ℕ in atTop, K * (w - 1).size ≤ w := by
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (4 * K + 8), fun w hw => ?_⟩
  set L := (w - 1).size
  by_cases hL : L < 4 * K + 5
  · have hpow : 4 * K + 8 ≤ 2 ^ (4 * K + 8) := le_of_lt (Nat.lt_two_pow_self)
    have hsq : (4 * K + 8) * (4 * K + 8) ≤ 2 ^ (4 * K + 8) := sq_le_two_pow (4 * K + 8) (by omega)
    nlinarith
  · have hLge : 4 * K + 5 ≤ L := by omega
    have hL1 : 4 ≤ L - 1 := by omega
    have h2pow_lt : 2 ^ (L - 1) ≤ w - 1 := by
      have hne : w - 1 ≠ 0 := by
        have : 1 < 2 ^ (4 * K + 8) := Nat.one_lt_pow (by omega) (by decide)
        omega
      have hbit := Nat.size_pos.mpr (Nat.pos_of_ne_zero hne)
      have hlt := Nat.lt_size.mp (show L - 1 < (w - 1).size by omega)
      exact hlt
    have hsq := sq_le_two_pow (L - 1) hL1
    have hKL : K * L ≤ (L - 1) * (L - 1) := by
      have h2K : 2 * K ≤ L - 1 := by omega
      have hL2 : L ≤ 2 * (L - 1) := by omega
      calc
        K * L ≤ K * (2 * (L - 1)) := Nat.mul_le_mul_left K hL2
        _ = (2 * K) * (L - 1) := by ring
        _ ≤ (L - 1) * (L - 1) := Nat.mul_le_mul_right (L - 1) h2K
    omega
lemma natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc]
    rw [abs_neg, abs_of_nonneg (by positivity)]
lemma condOnFun_prob_of_pos {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω] [DecidableEq Γ]
    (μ : FinDist Ω) (g : Ω → Γ) (γ : Γ) (hpos : 0 < (μ.map g).prob γ) (x : Ω) :
    (condOnFun μ g γ).prob x = if g x = γ then μ.prob x / (μ.map g).prob γ else 0 := by
  unfold condOnFun; rw [dif_pos hpos]
lemma le_div_add_one_mul (a b : ℕ) (hb : 0 < b) : a ≤ (a / b + 1) * b := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  nlinarith only [h1, h2]
section SnmRuns
lemma runs_gf2TruncExtPacked {X A : Type} [BitstringEncoding A] {e : X → A}
    {k d m_out s x : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hm : Runs e m_out) (hs : Runs e s) (hx : Runs e x)
    (hd_le : ∀ z, d z + 1 ≤ len (e z))
    (h2L_le : ∀ z, 2 * bfWidth (k z) ≤ len (e z))
    (hdL_le : ∀ z, d z * bfWidth (k z) ≤ len (e z))
    (hm_le : ∀ z, m_out z ≤ len (e z))
    (hlen2 : ∀ z, 2 ≤ len (e z)) :
    Runs e (fun z => gf2TruncExtPacked (k z) (d z) (m_out z) (s z) (x z)) := by
  have hL_le : ∀ z, bfWidth (k z) ≤ len (e z) := fun z => by have := h2L_le z; omega
  have hk_le : ∀ z, k z ≤ len (e z) := fun z => by
    have h1 : k z < 3 ^ k z := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k z < bfWidth (k z) := bfHalf_lt_bfWidth (k z)
    have h3 := hL_le z; omega
  have hlen1 : ∀ z, 0 < len (e z) := fun z => by have := hlen2 z; omega
  have hL : Runs e (fun z => bfWidth (k z)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun z => 2 ^ bfWidth (k z)) := Runs.two hL hL_le hlen1
  have h2_2L : Runs e (fun z => 2 ^ (2 * bfWidth (k z))) :=
    Runs.two ((Runs.const 2).mul hL) h2L_le hlen1
  have hr : Runs e (fun z => s z % 2 ^ bfWidth (k z)) := hs.mod h2L
  have ha : Runs e (fun z => (s z / 2 ^ bfWidth (k z)) % 2 ^ bfWidth (k z)) := (hs.div h2L).mod h2L
  have hb : Runs e (fun z => (s z / 2 ^ (2 * bfWidth (k z))) % 2 ^ bfWidth (k z)) := (hs.div h2_2L).mod h2L
  exact (runs_gf2TruncExt hk hd hm hr ha hb hx hd_le hL_le hdL_le hm_le hlen2).eqv (fun z => rfl)
lemma runs_snmIter {X A : Type} [BitstringEncoding A] {e : X → A}
    (nmExt : ℕ × ℕ × ℕ → ℕ) (hnm : IsPolyTime nmExt)
    (c_m mBase : ℕ) (hcm : 1 ≤ c_m)
    {k_pv r_pv b_pv L_α x α : X → ℕ}
    (hk : Runs e k_pv) (hr : Runs e r_pv) (hb : Runs e b_pv)
    (hLα : Runs e L_α) (hx : Runs e x) (hα : Runs e α)
    (hL_le : ∀ z, bfWidth (k_pv z) ≤ len (e z))
    (hb_le : ∀ z, b_pv z ≤ len (e z))
    (hLα_le : ∀ z, L_α z ≤ len (e z))
    (h3rL_le : ∀ z, 3 ^ r_pv z * bfWidth (k_pv z) ≤ len (e z))
    (hlen2 : ∀ z, 2 ≤ len (e z))
    (rem : ℕ)
    (hM_le : ∀ z, (c_m * roundMult c_m mBase rem) * bfWidth (k_pv z) ≤ len (e z)) :
    ∀ {r_in : X → ℕ}, Runs e r_in →
      Runs e (fun z => snmIter nmExt c_m mBase (k_pv z) (r_pv z) (b_pv z) (L_α z) (x z) (α z) rem (r_in z)) := by
  have hk_le : ∀ z, k_pv z ≤ len (e z) := fun z => by
    have h1 : k_pv z < 3 ^ k_pv z := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k_pv z < bfWidth (k_pv z) := bfHalf_lt_bfWidth (k_pv z)
    have h3 := hL_le z; omega
  have hlen1 : ∀ z, 0 < len (e z) := fun z => by have := hlen2 z; omega
  have h3r_le : ∀ z, 3 ^ r_pv z ≤ len (e z) := fun z => by
    have hL1 : 1 ≤ bfWidth (k_pv z) := bfWidth_pos (k_pv z)
    have h1 : 3 ^ r_pv z * 1 ≤ 3 ^ r_pv z * bfWidth (k_pv z) := Nat.mul_le_mul_left _ hL1
    have h2 := h3rL_le z; omega
  have hL : Runs e (fun z => bfWidth (k_pv z)) := runs_bfWidth hk hk_le hlen2
  have h2Lα : Runs e (fun z => 2 ^ L_α z) := Runs.two hLα hLα_le hlen1
  induction rem with
  | zero =>
    intro r_in hr_in
    exact hr_in.eqv (fun z => rfl)
  | succ rem ih =>
    intro r_in hr_in
    have hM_prev : ∀ z, (c_m * roundMult c_m mBase rem) * bfWidth (k_pv z) ≤ len (e z) := by
      intro z
      have h1 : roundMult c_m mBase rem ≤ roundMult c_m mBase (rem + 1) :=
        roundMult_mono c_m mBase hcm (Nat.le_succ rem)
      have h2 : (c_m * roundMult c_m mBase rem) * bfWidth (k_pv z) ≤
          (c_m * roundMult c_m mBase (rem + 1)) * bfWidth (k_pv z) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c_m h1)
      exact h2.trans (hM_le z)
    let m_cur : ℕ := c_m * roundMult c_m mBase rem
    have hn_cur : Runs e (fun z => m_cur * bfWidth (k_pv z)) := (Runs.const m_cur).mul hL
    have h2n_cur : Runs e (fun z => 2 ^ (m_cur * bfWidth (k_pv z))) :=
      Runs.two hn_cur hM_prev hlen1
    have hs_cur : Runs e (fun z => r_in z / 2 ^ (m_cur * bfWidth (k_pv z))) := hr_in.div h2n_cur
    have hv_low : Runs e (fun z => r_in z % 2 ^ (m_cur * bfWidth (k_pv z))) := hr_in.mod h2n_cur
    have hv_cur : Runs e (fun z => ((r_in z % 2 ^ (m_cur * bfWidth (k_pv z))) / 2 ^ L_α z) * 2 ^ L_α z + α z) :=
      ((hv_low.div h2Lα).mul h2Lα).add hα
    have hm_le_pv : ∀ z, m_cur * bfWidth (k_pv z) ≤ len (e z) := hM_prev
    have hm_le_len : ∀ z, m_cur ≤ len (e z) := fun z => by
      have hL1 : 1 ≤ bfWidth (k_pv z) := bfWidth_pos (k_pv z)
      have h1 : m_cur * 1 ≤ m_cur * bfWidth (k_pv z) := Nat.mul_le_mul_left m_cur hL1
      have h2 := hm_le_pv z; omega
    have hu_cur : Runs e (fun z => pvEvalNat (k_pv z) (r_pv z) (b_pv z) m_cur (x z) (r_in z / 2 ^ (m_cur * bfWidth (k_pv z)))) :=
      runs_pvEvalNat hk hr hb (Runs.const m_cur) hx hs_cur hL_le h3r_le h3rL_le hb_le hm_le_len hm_le_pv hlen2
    have hnext : Runs e (fun z => nmExt (2 ^ (m_cur * bfWidth (k_pv z)),
        pvEvalNat (k_pv z) (r_pv z) (b_pv z) m_cur (x z) (r_in z / 2 ^ (m_cur * bfWidth (k_pv z))),
        ((r_in z % 2 ^ (m_cur * bfWidth (k_pv z))) / 2 ^ L_α z) * 2 ^ L_α z + α z)) :=
      (h2n_cur.pair (hu_cur.pair hv_cur)).comp hnm
    exact (ih hM_prev hnext).eqv (fun z => rfl)
lemma isPolyTime_of_guard {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {g : A → Bool} {f : A → B} {dflt : B}
    (hg : IsPolyTime g)
    (hsub : ∃ h : A → B, IsPolyTime h ∧ ∀ a, g a = false → h a = f a) :
    IsPolyTime (fun a => if g a then dflt else f a) := by
  obtain ⟨h, hh_pt, hh_eq⟩ := hsub
  have h1 : Runs (id : A → A) (fun a => if g a then dflt else h a) :=
    Runs.branch ((Runs.self id).comp hg) (Runs.const dflt) ((Runs.self id).comp hh_pt)
  obtain ⟨φ, hφ_pt, hφ_eq⟩ := h1
  have hfun : φ = (fun a => if g a then dflt else f a) := by
    funext a
    have h := hφ_eq a
    dsimp only [id_eq] at h
    rw [h]
    cases hg_val : g a
    · simp [hh_eq a hg_val]
    · simp
  rwa [← hfun]
set_option maxHeartbeats 600000 in
theorem snmExtFn_isPolyTime (t c c_g c_m c_e : ℕ) (_hcg : 1 ≤ c_g) (hcm : 1 ≤ c_m) (_hce : 1 ≤ c_e)
    (nmExt : ℕ × ℕ × ℕ → ℕ) (hnm : IsPolyTime nmExt) :
    IsPolyTime (snmExtFn t c c_g c_m c_e nmExt) := by
  let e_pad : (ℕ × ℕ × ℕ) → ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    fun p => ((p, p), (p, p))
  have he_pad_pt : IsPolyTime e_pad :=
    PT.pair (PT.pair PT.id' PT.id') (PT.pair PT.id' PT.id')
  have hlen_ge : ∀ p : ℕ × ℕ × ℕ, 8 * (p.1.size - 1) + 8 ≤ len (e_pad p) := by
    intro ⟨N, x, y⟩
    change 8 * (N.size - 1) + 8 ≤ len (((N, x, y), (N, x, y)), ((N, x, y), (N, x, y)))
    simp only [len_pair, len_nat]
    omega
  have hbad1_pt : IsPolyTime (fun p : ℕ × ℕ × ℕ => snmBad1 t c c_g c_e (p.1.size - 1)) := by
    have hN : Runs (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (fun p => p.1) := (Runs.self id).comp PT.fst
    have hw : Runs (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (fun p => p.1.size - 1) := hN.size.sub (Runs.const 1)
    have hL0 : Runs (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (fun p => (p.1.size - 1 - 1).size) := (hw.sub (Runs.const 1)).size
    have harg : Runs (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (fun p => 8 * (c + 2) * (p.1.size - 1 - 1).size + 2) :=
      ((Runs.const (8 * (c + 2))).mul hL0).add (Runs.const 2)
    have hKpre : Runs (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
        (fun p => 6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) * (p.1.size - 1 - 1).size + 2)) :=
      (Runs.const (6 * 3 ^ snmKpvOff t c_g c_e)).mul harg
    have hb := Runs.bin (· || ·) (hw.lt (Runs.const 16))
      (((Runs.const 4).mul hw).lt (hKpre.add harg))
    obtain ⟨φ, hφ_pt, hφ_eq⟩ := hb
    have hfun : φ = (fun p : ℕ × ℕ × ℕ => snmBad1 t c c_g c_e (p.1.size - 1)) := by
      funext p
      have h := hφ_eq p
      dsimp only [id_eq] at h
      rw [h]; rfl
    rwa [← hfun]
  let X1 := { p : ℕ × ℕ × ℕ // snmBad1 t c c_g c_e (p.1.size - 1) = false }
  let e1 : X1 → ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := fun s => e_pad s.1
  have hlen1_ge : ∀ s : X1, 8 * (s.1.1.size - 1) + 8 ≤ len (e1 s) := fun s => hlen_ge s.1
  have hlen1_2 : ∀ s : X1, 2 ≤ len (e1 s) := fun s => by have := hlen1_ge s; omega
  have hlen1_1 : ∀ s : X1, 0 < len (e1 s) := fun s => by have := hlen1_ge s; omega
  have hbad1_false : ∀ s : X1,
      16 ≤ s.1.1.size - 1 ∧
      6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) * (s.1.1.size - 1 - 1).size + 2) +
        (8 * (c + 2) * (s.1.1.size - 1 - 1).size + 2) ≤ 4 * (s.1.1.size - 1) := by
    intro s
    have h := s.2
    unfold snmBad1 at h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
    exact h
  have hp1 : Runs e1 (fun s => s.1) := (Runs.self e1).comp (PT.comp PT.fst PT.fst)
  have hN1 : Runs e1 (fun s => s.1.1) := hp1.comp PT.fst
  have hw1 : Runs e1 (fun s => s.1.1.size - 1) := hN1.size.sub (Runs.const 1)
  have hL01 : Runs e1 (fun s => (s.1.1.size - 1 - 1).size) := (hw1.sub (Runs.const 1)).size
  have hktag1 : Runs e1 (fun s => snmKtag c (s.1.1.size - 1 - 1).size) := by
    have harg := ((Runs.const (8 * (c + 2))).mul hL01).add (Runs.const 2)
    have harg_le : ∀ s : X1, 8 * (c + 2) * (s.1.1.size - 1 - 1).size + 2 + 1 ≤ len (e1 s) := fun s => by
      have h1 := (hbad1_false s).2; have h2 := hlen1_ge s; omega
    exact (runs_natLog3 harg harg_le hlen1_2).add (Runs.const 1)
  have hkpv1 : Runs e1 (fun s => snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) :=
    hktag1.add (Runs.const (snmKpvOff t c_g c_e))
  have hLpv1_le : ∀ s : X1, bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) ≤ 4 * (s.1.1.size - 1) := by
    intro s
    rw [bfWidth_snmKpv_eq]
    have h1 := (bfWidth_snmKtag_bounds c (s.1.1.size - 1 - 1).size).2
    have h2 := (hbad1_false s).2
    have hmul : bfWidth (snmKtag c (s.1.1.size - 1 - 1).size) * 3 ^ snmKpvOff t c_g c_e ≤
        6 * (8 * (c + 2) * (s.1.1.size - 1 - 1).size + 2) * 3 ^ snmKpvOff t c_g c_e :=
      Nat.mul_le_mul_right _ h1
    have hcomm : 6 * (8 * (c + 2) * (s.1.1.size - 1 - 1).size + 2) * 3 ^ snmKpvOff t c_g c_e =
        6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) * (s.1.1.size - 1 - 1).size + 2) := by ring
    omega
  have hkpv1_le : ∀ s : X1, snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size ≤ len (e1 s) := fun s => by
    have h1 : snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size < 3 ^ snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size :=
      Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size < bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) :=
      bfHalf_lt_bfWidth _
    have h3 := hLpv1_le s; have h4 := hlen1_ge s; omega
  have hLpv1 : Runs e1 (fun s => bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size)) :=
    runs_bfWidth hkpv1 hkpv1_le hlen1_2
  have hrpv1 : Runs e1 (fun s => snmRpv t c c_g c_e (s.1.1.size - 1)) := by
    have harg := (hw1.div hLpv1).add (Runs.const 1)
    have harg_le : ∀ s : X1, (s.1.1.size - 1) / bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) + 1 + 1 ≤ len (e1 s) := by
      intro s
      have hdiv : (s.1.1.size - 1) / bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) ≤ s.1.1.size - 1 :=
        Nat.div_le_self _ _
      have hlen := hlen1_ge s; omega
    exact (runs_natLog3 harg harg_le hlen1_2).add (Runs.const 1)
  have h3rpv1_le : ∀ s : X1, 3 ^ snmRpv t c c_g c_e (s.1.1.size - 1) ≤ len (e1 s) := by
    intro s
    unfold snmRpv
    rw [pow_succ]
    have h1 := pow3_natLog3_le ((s.1.1.size - 1) / bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) + 1) (Nat.succ_pos _)
    have hdiv : (s.1.1.size - 1) / bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) ≤ s.1.1.size - 1 :=
      Nat.div_le_self _ _
    have hlen := hlen1_ge s; omega
  have hrpv1_le : ∀ s : X1, snmRpv t c c_g c_e (s.1.1.size - 1) ≤ len (e1 s) := fun s => by
    have h1 : snmRpv t c c_g c_e (s.1.1.size - 1) < 3 ^ snmRpv t c c_g c_e (s.1.1.size - 1) :=
      Nat.lt_pow_self (by decide : 1 < 3)
    have h2 := h3rpv1_le s; omega
  have h3rpv1 : Runs e1 (fun s => 3 ^ snmRpv t c c_g c_e (s.1.1.size - 1)) :=
    runs_pow3 hrpv1 hrpv1_le hlen1_2
  have hbad2_runs : Runs e1 (fun s => snmBad2 t c c_g c_m c_e (s.1.1.size - 1)) := by
    let M_max := c_m * roundMult c_m (snmMBase t c_g) t
    let C := snmC t c c_g c_m c_e
    have hrhs := ((((Runs.const M_max).mul hLpv1).add (h3rpv1.mul hLpv1)).add ((Runs.const 4).mul hLpv1)).add
      ((Runs.const C).mul hL01)
    exact (((Runs.const 4).mul hw1).lt hrhs).eqv (fun s => rfl)
  let X2 := { p : ℕ × ℕ × ℕ // snmBad1 t c c_g c_e (p.1.size - 1) = false ∧
      snmBad2 t c c_g c_m c_e (p.1.size - 1) = false }
  let e2 : X2 → ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := fun s => e_pad s.1
  have hlift : ∀ {B : Type} [BitstringEncoding B] {f : X1 → B},
      Runs e1 f → Runs e2 (fun s => f ⟨s.1, s.2.1⟩) := by
    intro B _ f ⟨φ, hφ_pt, hφ_eq⟩
    exact ⟨φ, hφ_pt, fun s => hφ_eq ⟨s.1, s.2.1⟩⟩
  have hlen2_ge : ∀ s : X2, 8 * (s.1.1.size - 1) + 8 ≤ len (e2 s) := fun s => hlen_ge s.1
  have hlen2_2 : ∀ s : X2, 2 ≤ len (e2 s) := fun s => by have := hlen2_ge s; omega
  have hlen2_1 : ∀ s : X2, 0 < len (e2 s) := fun s => by have := hlen2_ge s; omega
  have hbad2_false : ∀ s : X2,
      (c_m * roundMult c_m (snmMBase t c_g) t) * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) +
      3 ^ snmRpv t c c_g c_e (s.1.1.size - 1) * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) +
      4 * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) +
      snmC t c c_g c_m c_e * (s.1.1.size - 1 - 1).size ≤ 4 * (s.1.1.size - 1) := by
    intro s
    have h := s.2.2
    unfold snmBad2 at h
    simpa only [decide_eq_false_iff_not, not_lt] using h
  have hp2 : Runs e2 (fun s => s.1) := hlift hp1
  have hx2 : Runs e2 (fun s => s.1.2.1) := hp2.comp (PT.comp PT.fst PT.snd)
  have hy2 : Runs e2 (fun s => s.1.2.2) := hp2.comp (PT.comp PT.snd PT.snd)
  have hw2 : Runs e2 (fun s => s.1.1.size - 1) := hlift hw1
  have hL02 : Runs e2 (fun s => (s.1.1.size - 1 - 1).size) := hlift hL01
  have hktag2 : Runs e2 (fun s => snmKtag c (s.1.1.size - 1 - 1).size) := hlift hktag1
  have hka2 : Runs e2 (fun s => snmKtag c (s.1.1.size - 1 - 1).size + 1) := hktag2.add (Runs.const 1)
  have hkpv2 : Runs e2 (fun s => snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) := hlift hkpv1
  have hLpv2 : Runs e2 (fun s => bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size)) := hlift hLpv1
  have hrpv2 : Runs e2 (fun s => snmRpv t c c_g c_e (s.1.1.size - 1)) := hlift hrpv1
  have hLtag_le_Lpv : ∀ s : X2,
      10 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size) ≤
        bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) := by
    intro s
    rw [bfWidth_snmKpv_eq]
    have hoff := (pow3_snmKpvOff_bounds t c_g c_e).1
    have h10 : 10 ≤ 3 ^ snmKpvOff t c_g c_e := by
      have : 4 ≤ 40 * (t + 4) * c_g * c_e + 4 := by omega
      omega
    calc
      10 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size)
        = bfWidth (snmKtag c (s.1.1.size - 1 - 1).size) * 10 := by ring
      _ ≤ bfWidth (snmKtag c (s.1.1.size - 1 - 1).size) * 3 ^ snmKpvOff t c_g c_e :=
          Nat.mul_le_mul_left _ h10
  have hLa_eq : ∀ k, bfWidth (k + 1) = 3 * bfWidth k := fun k => by
    unfold bfWidth; rw [pow_succ]; ring
  have hktag2_le : ∀ s : X2, snmKtag c (s.1.1.size - 1 - 1).size ≤ len (e2 s) := fun s => by
    have h1 : snmKtag c (s.1.1.size - 1 - 1).size < 3 ^ snmKtag c (s.1.1.size - 1 - 1).size :=
      Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ snmKtag c (s.1.1.size - 1 - 1).size < bfWidth (snmKtag c (s.1.1.size - 1 - 1).size) :=
      bfHalf_lt_bfWidth _
    have h3 := hLtag_le_Lpv s; have h4 := hbad2_false s; have h5 := hlen2_ge s; omega
  have hLtag2 : Runs e2 (fun s => bfWidth (snmKtag c (s.1.1.size - 1 - 1).size)) :=
    runs_bfWidth hktag2 hktag2_le hlen2_2
  have hLa2 : Runs e2 (fun s => bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1)) :=
    ((Runs.const 3).mul hLtag2).eqv (fun s => (hLa_eq _).symm)
  have hbpv2 : Runs e2 (fun s => snmBpv t c c_g c_e (s.1.1.size - 1 - 1).size) :=
    (hLpv2.sub ((Runs.const (10 * t + 13)).mul hLtag2)).eqv (fun _ => rfl)
  let mBase := snmMBase t c_g
  let M_0 := roundMult c_m mBase t
  let C := snmC t c c_g c_m c_e
  have h3La_le : ∀ s : X2, 3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1) ≤ len (e2 s) := fun s => by
    rw [hLa_eq]; have h1 := hLtag_le_Lpv s; have h2 := hbad2_false s; have h3 := hlen2_ge s; omega
  have hn0_le : ∀ s : X2, M_0 * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) ≤ len (e2 s) := fun s => by
    have h1 : M_0 ≤ c_m * M_0 := Nat.le_mul_of_pos_left M_0 (by omega)
    have h2 : M_0 * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) ≤
        (c_m * M_0) * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) :=
      Nat.mul_le_mul_right _ h1
    have h3 := hbad2_false s; have h4 := hlen2_ge s
    dsimp only [M_0, mBase] at h2 ⊢; omega
  have h2_3La : Runs e2 (fun s => 2 ^ (3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))) :=
    Runs.two ((Runs.const 3).mul hLa2) h3La_le hlen2_1
  have h2_n0 : Runs e2 (fun s => 2 ^ (M_0 * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size))) :=
    Runs.two ((Runs.const M_0).mul hLpv2) hn0_le hlen2_1
  have hy02 : Runs e2 (fun s => s.1.2.2 % 2 ^ (3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))) :=
    hy2.mod h2_3La
  have hr02 : Runs e2 (fun s => (s.1.2.2 / 2 ^ (3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))) %
      2 ^ (M_0 * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size))) :=
    (hy2.div h2_3La).mod h2_n0
  have hdx2 : Runs e2 (fun s => (s.1.1.size - 1) / bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1)) :=
    hw2.div hLa2
  have hdy2 : Runs e2 (fun s => (C * (s.1.1.size - 1 - 1).size) / bfWidth (snmKtag c (s.1.1.size - 1 - 1).size)) :=
    ((Runs.const C).mul hL02).div hLtag2
  have hdfin2 : Runs e2 (fun s => (s.1.1.size - 1) / bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size)) :=
    hw2.div hLpv2
  have hza2 : Runs e2 (fun s => gf2TruncExtPacked (snmKtag c (s.1.1.size - 1 - 1).size + 1)
      ((s.1.1.size - 1) / bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))
      (bfWidth (snmKtag c (s.1.1.size - 1 - 1).size))
      (s.1.2.2 % 2 ^ (3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))) s.1.2.1) := by
    refine runs_gf2TruncExtPacked hka2 hdx2 hLtag2 hy02 hx2 ?_ ?_ ?_ ?_ hlen2_2
    · intro s; have := Nat.div_le_self (s.1.1.size - 1) (bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))
      have := hlen2_ge s; omega
    · intro s; rw [hLa_eq]; have := hLtag_le_Lpv s; have := hbad2_false s; have := hlen2_ge s; omega
    · intro s; have := Nat.div_mul_le_self (s.1.1.size - 1) (bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))
      have := hlen2_ge s; omega
    · intro s; have := hLtag_le_Lpv s; have := hbad2_false s; have := hlen2_ge s; omega
  have htag2 : Runs e2 (fun s => gf2PolyEval (snmKtag c (s.1.1.size - 1 - 1).size)
      ((C * (s.1.1.size - 1 - 1).size) / bfWidth (snmKtag c (s.1.1.size - 1 - 1).size)) s.1.2.2
      (gf2TruncExtPacked (snmKtag c (s.1.1.size - 1 - 1).size + 1)
        ((s.1.1.size - 1) / bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))
        (bfWidth (snmKtag c (s.1.1.size - 1 - 1).size))
        (s.1.2.2 % 2 ^ (3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))) s.1.2.1)) := by
    refine runs_gf2PolyEval hktag2 hdy2 hy2 hza2 ?_ ?_ ?_ hlen2_2
    · intro s
      have hdiv := Nat.div_le_self (C * (s.1.1.size - 1 - 1).size) (bfWidth (snmKtag c (s.1.1.size - 1 - 1).size))
      have hb2 := hbad2_false s; have hl := hlen2_ge s
      dsimp only [C] at hdiv ⊢; omega
    · intro s; have := hLtag_le_Lpv s; have := hbad2_false s; have := hlen2_ge s; omega
    · intro s
      have hmul := Nat.div_mul_le_self (C * (s.1.1.size - 1 - 1).size) (bfWidth (snmKtag c (s.1.1.size - 1 - 1).size))
      have hb2 := hbad2_false s; have hl := hlen2_ge s
      dsimp only [C] at hmul ⊢; omega
  have hα2 : Runs e2 (fun s =>
      s.1.2.2 % 2 ^ (3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1)) +
      gf2PolyEval (snmKtag c (s.1.1.size - 1 - 1).size)
        ((C * (s.1.1.size - 1 - 1).size) / bfWidth (snmKtag c (s.1.1.size - 1 - 1).size)) s.1.2.2
        (gf2TruncExtPacked (snmKtag c (s.1.1.size - 1 - 1).size + 1)
          ((s.1.1.size - 1) / bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))
          (bfWidth (snmKtag c (s.1.1.size - 1 - 1).size))
          (s.1.2.2 % 2 ^ (3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))) s.1.2.1) *
        2 ^ (3 * bfWidth (snmKtag c (s.1.1.size - 1 - 1).size + 1))) :=
    hy02.add (htag2.mul h2_3La)
  have hrt2 := runs_snmIter nmExt hnm c_m mBase hcm hkpv2 hrpv2 hbpv2
    ((Runs.const 10).mul hLtag2) hx2 hα2
    (fun s => by have := hbad2_false s; have := hlen2_ge s; omega)
    (fun s => (Nat.sub_le _ _).trans (by have := hbad2_false s; have := hlen2_ge s; omega))
    (fun s => by have := hLtag_le_Lpv s; have := hbad2_false s; have := hlen2_ge s; omega)
    (fun s => by have := hbad2_false s; have := hlen2_ge s; omega)
    hlen2_2 t
    (fun s => by have := hbad2_false s; have := hlen2_ge s; dsimp only [mBase]; omega)
    hr02
  have h3Lpv_le : ∀ s : X2, 3 * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size) ≤ len (e2 s) := fun s => by
    have := hbad2_false s; have := hlen2_ge s; omega
  have h2_3Lpv : Runs e2 (fun s => 2 ^ (3 * bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size))) :=
    Runs.two ((Runs.const 3).mul hLpv2) h3Lpv_le hlen2_1
  have hfin_nat := runs_gf2TruncExtPacked hkpv2 hdfin2 (Runs.const 1) (hrt2.mod h2_3Lpv) hx2
    (fun s => by
      have := Nat.div_le_self (s.1.1.size - 1) (bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size))
      have := hlen2_ge s; omega)
    (fun s => by have := hbad2_false s; have := hlen2_ge s; omega)
    (fun s => by
      have := Nat.div_mul_le_self (s.1.1.size - 1) (bfWidth (snmKpv t c c_g c_e (s.1.1.size - 1 - 1).size))
      have := hlen2_ge s; omega)
    (fun s => by have := hlen2_ge s; omega)
    hlen2_2
  have hbody2_runs : Runs e2 (fun s => snmExtFn t c c_g c_m c_e nmExt s.1) := by
    refine (hfin_nat.eq (Runs.const 1)).eqv (fun s => ?_)
    unfold snmExtFn snmFinalBit
    rw [if_neg (by simp [s.2.1]), if_neg (by simp [s.2.2])]
  obtain ⟨gBad2, hgBad2_pt, hgBad2_eq⟩ := hbad2_runs
  obtain ⟨gBody2, hgBody2_pt, hgBody2_eq⟩ := hbody2_runs
  have hmid : IsPolyTime (fun p : ℕ × ℕ × ℕ =>
      if snmBad1 t c c_g c_e (p.1.size - 1) then false
      else if gBad2 (e_pad p) then false else gBody2 (e_pad p)) := by
    refine isPolyTime_of_guard hbad1_pt ?_
    refine ⟨fun p => if gBad2 (e_pad p) then false else gBody2 (e_pad p), ?_, fun _ _ => rfl⟩
    exact isPolyTime_of_guard (PT.comp hgBad2_pt he_pad_pt)
      ⟨fun p => gBody2 (e_pad p), PT.comp hgBody2_pt he_pad_pt, fun _ _ => rfl⟩
  have hfun_eq : (fun p : ℕ × ℕ × ℕ =>
      if snmBad1 t c c_g c_e (p.1.size - 1) then false
      else if gBad2 (e_pad p) then false else gBody2 (e_pad p)) =
      snmExtFn t c c_g c_m c_e nmExt := by
    funext p
    unfold snmExtFn
    cases h1 : snmBad1 t c c_g c_e (p.1.size - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h2eq : gBad2 (e_pad p) = snmBad2 t c c_g c_m c_e (p.1.size - 1) := hgBad2_eq ⟨p, h1⟩
      rw [h2eq]
      cases h2 : snmBad2 t c c_g c_m c_e (p.1.size - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hbeq := hgBody2_eq ⟨p, h1, h2⟩
        unfold snmExtFn at hbeq
        simpa [h1, h2] using hbeq
      · simp
    · simp [h1]
  rwa [← hfun_eq]
end SnmRuns
lemma double_cond_excess_le
    {ΩX ΩY Α₀ Α₁ ΩR : Type*} [Fintype ΩX] [Fintype ΩY] [Fintype Α₀] [Fintype Α₁] [Fintype ΩR]
    [Nonempty ΩY] [DecidableEq Α₀] [DecidableEq Α₁] [DecidableEq ΩR] {t : ℕ}
    (μX : FinDist ΩX) (μY : FinDist ΩY)
    (Y0Of : ΩY → Α₀) (ZaOf : ΩX → Α₀ → Α₁) (tagOf : ΩY → Α₁ → Α₁)
    (tamper : Fin t → ΩY → ΩY) (R0Of : ΩY → ΩR)
    (M s_bits : ℕ) (hM : 1 ≤ M)
    (hR0 : ∀ r : ΩR, (μY.map R0Of).prob r ≤ 1 / (Fintype.card ΩR : ℝ))
    (hcard : (M : ℝ) * ((2 ^ s_bits : ℕ) : ℝ) *
      (Fintype.card ((Α₀ × (Fin t → Α₀)) × (Α₁ × (Fin t → Α₁))) : ℝ) * 1 ≤
      (Fintype.card ΩR : ℝ)) :
    let gY0 : ΩY → Α₀ × (Fin t → Α₀) := fun y => (Y0Of y, fun j => Y0Of (tamper j y))
    ∑ γ0 : Α₀ × (Fin t → Α₀),
      (μY.map gY0).prob γ0 *
        ∑ z_all : Α₁ × (Fin t → Α₁),
          (μX.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all *
            ∑ τ_all : Α₁ × (Fin t → Α₁),
              ((condOnFun μY gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                excess ((condOnFun (condOnFun μY gY0 γ0)
                  (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of) M
    ≤ (1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ) := by
  classical
  intro gY0
  let Γ_all := (Α₀ × (Fin t → Α₀)) × (Α₁ × (Fin t → Α₁))
  let gAll (x : ΩX) : ΩY → Γ_all := fun y =>
    (gY0 y, (tagOf y (ZaOf x (Y0Of y)), fun j => tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y)))))
  have hdouble : ∀ (x : ΩX) (γ0 : Α₀ × (Fin t → Α₀)) (τ_all : Α₁ × (Fin t → Α₁)),
      (μY.map gY0).prob γ0 *
        (((condOnFun μY gY0 γ0).map (fun y => (tagOf y (ZaOf x γ0.1), fun j => tagOf (tamper j y) (ZaOf x (γ0.2 j))))).prob τ_all *
          excess ((condOnFun (condOnFun μY gY0 γ0)
            (fun y => (tagOf y (ZaOf x γ0.1), fun j => tagOf (tamper j y) (ZaOf x (γ0.2 j)))) τ_all).map R0Of) M) =
      (μY.map (gAll x)).prob (γ0, τ_all) *
        excess ((condOnFun μY (gAll x) (γ0, τ_all)).map R0Of) M := by
    intro x γ0 τ_all
    let gT : ΩY → Α₁ × (Fin t → Α₁) :=
      fun y => (tagOf y (ZaOf x γ0.1), fun j => tagOf (tamper j y) (ZaOf x (γ0.2 j)))
    have hiff : ∀ y : ΩY, gAll x y = (γ0, τ_all) ↔ gY0 y = γ0 ∧ gT y = τ_all := by
      intro y
      constructor
      · intro h
        have hgy : gY0 y = γ0 := (Prod.mk.inj h).1
        have h1' : Y0Of y = γ0.1 := congrArg Prod.fst hgy
        have h2' : ∀ j, Y0Of (tamper j y) = γ0.2 j := fun j => congrFun (congrArg Prod.snd hgy) j
        have ht' : (tagOf y (ZaOf x (Y0Of y)), fun j => tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y)))) = τ_all :=
          (Prod.mk.inj h).2
        refine ⟨hgy, Prod.ext ?_ (funext fun j => ?_)⟩
        · dsimp only [gT]; rw [← h1']; exact congrArg Prod.fst ht'
        · dsimp only [gT]; rw [← h2' j]; exact congrFun (congrArg Prod.snd ht') j
      · rintro ⟨hgy, hgt⟩
        have h1' : Y0Of y = γ0.1 := congrArg Prod.fst hgy
        have h2' : ∀ j, Y0Of (tamper j y) = γ0.2 j := fun j => congrFun (congrArg Prod.snd hgy) j
        refine Prod.ext hgy (Prod.ext ?_ (funext fun j => ?_))
        · dsimp only [gAll]; rw [h1']; exact congrArg Prod.fst hgt
        · dsimp only [gAll]; rw [h2' j]; exact congrFun (congrArg Prod.snd hgt) j
    have hprob_prod : (μY.map gY0).prob γ0 * ((condOnFun μY gY0 γ0).map gT).prob τ_all =
        (μY.map (gAll x)).prob (γ0, τ_all) := by
      have h1 : ((condOnFun μY gY0 γ0).map gT).prob τ_all =
          ∑ y : ΩY, if gT y = τ_all then (condOnFun μY gY0 γ0).prob y else 0 := by
        simp [FinDist.map, Finset.sum_filter]
      have h2 : (μY.map (gAll x)).prob (γ0, τ_all) =
          ∑ y : ΩY, if gAll x y = (γ0, τ_all) then μY.prob y else 0 := by
        simp [FinDist.map, Finset.sum_filter]
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hgt : gT y = τ_all
      · rw [if_pos hgt, condOnFun_mul]
        by_cases hgy : gY0 y = γ0
        · rw [if_pos hgy, if_pos ((hiff y).mpr ⟨hgy, hgt⟩)]
        · rw [if_neg hgy, if_neg (fun h => hgy ((hiff y).mp h).1)]
      · rw [if_neg hgt, mul_zero, if_neg (fun h => hgt ((hiff y).mp h).2)]
    rw [← mul_assoc, hprob_prod]
    by_cases hpos : 0 < (μY.map (gAll x)).prob (γ0, τ_all)
    · have hγ0_p : 0 < (μY.map gY0).prob γ0 := by
        by_contra h0
        have hz : (μY.map gY0).prob γ0 = 0 := le_antisymm (not_lt.mp h0) ((μY.map gY0).nonneg γ0)
        rw [hz, zero_mul] at hprob_prod; linarith
      have hτ_p : 0 < ((condOnFun μY gY0 γ0).map gT).prob τ_all := by
        by_contra h0
        have hz : ((condOnFun μY gY0 γ0).map gT).prob τ_all = 0 :=
          le_antisymm (not_lt.mp h0) (((condOnFun μY gY0 γ0).map gT).nonneg τ_all)
        rw [hz, mul_zero] at hprob_prod; linarith
      have hcond_eq : ∀ y : ΩY,
          (condOnFun (condOnFun μY gY0 γ0) gT τ_all).prob y =
          (condOnFun μY (gAll x) (γ0, τ_all)).prob y := by
        intro y
        rw [condOnFun_prob_of_pos (condOnFun μY gY0 γ0) gT τ_all hτ_p,
            condOnFun_prob_of_pos μY gY0 γ0 hγ0_p,
            condOnFun_prob_of_pos μY (gAll x) (γ0, τ_all) hpos]
        by_cases hga : gAll x y = (γ0, τ_all)
        · obtain ⟨hgy, hgt⟩ := (hiff y).mp hga
          rw [if_pos hgt, if_pos hgy, if_pos hga, div_div, hprob_prod]
        · rw [if_neg hga]
          by_cases hgt : gT y = τ_all
          · have hngy : gY0 y ≠ γ0 := fun hgy => hga ((hiff y).mpr ⟨hgy, hgt⟩)
            rw [if_pos hgt, if_neg hngy, zero_div]
          · rw [if_neg hgt]
      have hex_eq : excess ((condOnFun (condOnFun μY gY0 γ0) gT τ_all).map R0Of) M =
          excess ((condOnFun μY (gAll x) (γ0, τ_all)).map R0Of) M := by
        unfold excess
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hm_eq : ((condOnFun (condOnFun μY gY0 γ0) gT τ_all).map R0Of).prob r =
            ((condOnFun μY (gAll x) (γ0, τ_all)).map R0Of).prob r := by
          simp only [FinDist.map]
          exact Finset.sum_congr rfl (fun y _ => hcond_eq y)
        rw [hm_eq]
      rw [hex_eq]
    · have h0 : (μY.map (gAll x)).prob (γ0, τ_all) = 0 :=
        le_antisymm (not_lt.mp hpos) ((μY.map (gAll x)).nonneg _)
      rw [h0, zero_mul, zero_mul]
  have hrewrite :
      (∑ γ0, (μY.map gY0).prob γ0 *
        ∑ z_all, (μX.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all *
          ∑ τ_all, ((condOnFun μY gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
            excess ((condOnFun (condOnFun μY gY0 γ0)
              (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of) M) =
      ∑ x : ΩX, μX.prob x *
        ∑ p : Γ_all, (μY.map (gAll x)).prob p *
          excess ((condOnFun μY (gAll x) p).map R0Of) M := by
    trans (∑ γ0, ∑ x : ΩX, μX.prob x *
        ∑ τ_all, (μY.map (gAll x)).prob (γ0, τ_all) *
          excess ((condOnFun μY (gAll x) (γ0, τ_all)).map R0Of) M)
    · refine Finset.sum_congr rfl (fun γ0 _ => ?_)
      rw [Finset.mul_sum]
      trans (∑ z_all, ∑ x : ΩX,
          if (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)) = z_all then
            μX.prob x * ∑ τ_all, (μY.map gY0).prob γ0 *
              (((condOnFun μY gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                excess ((condOnFun (condOnFun μY gY0 γ0)
                  (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of) M)
          else 0)
      · refine Finset.sum_congr rfl (fun z_all _ => ?_)
        have hmap : (μX.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all =
            ∑ x : ΩX, if (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)) = z_all then μX.prob x else 0 := by
          simp [FinDist.map, Finset.sum_filter]
        rw [hmap, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hz : (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)) = z_all
        · rw [if_pos hz, if_pos hz, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun τ_all _ => by ring)
        · rw [if_neg hz, if_neg hz, zero_mul, mul_zero]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j))]
        · rw [if_pos rfl]
          congr 1
          exact Finset.sum_congr rfl (fun τ_all _ => hdouble x γ0 τ_all)
        · intro z_all _ hz; exact if_neg (Ne.symm hz)
        · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      exact (Fintype.sum_prod_type (fun p : Γ_all => (μY.map (gAll x)).prob p *
        excess ((condOnFun μY (gAll x) p).map R0Of) M)).symm
  rw [hrewrite]
  have hEach_x : ∀ x : ΩX,
      ∑ p : Γ_all, (μY.map (gAll x)).prob p *
        excess ((condOnFun μY (gAll x) p).map R0Of) M ≤ (1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ) := by
    intro x
    have hch := chain_rule_excess μY R0Of (gAll x) 1 0 M s_bits
      (by norm_num) le_rfl hM
      ⟨μY.map R0Of, hR0, by unfold FinDist.tvd; simp⟩
      hcard
    linarith
  calc
    ∑ x : ΩX, μX.prob x *
        ∑ p : Γ_all, (μY.map (gAll x)).prob p *
          excess ((condOnFun μY (gAll x) p).map R0Of) M
      ≤ ∑ x : ΩX, μX.prob x * ((1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ)) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hEach_x x) (μX.nonneg x))
    _ = (1 : ℝ) / ((2 ^ s_bits : ℕ) : ℝ) := by rw [← Finset.sum_mul, μX.sum_eq_one, one_mul]
set_option maxHeartbeats 2800000 in
theorem snmExt_of_nmExt
    (hnm_ex : ∃ c_g c_m c_e : ℕ, 1 ≤ c_g ∧ 1 ≤ c_m ∧ 1 ≤ c_e ∧
      ∃ nmExt : ℕ × ℕ × ℕ → ℕ, IsPolyTime nmExt ∧
        ∀ᶠ n : ℕ in atTop,
          let m := n / c_m
          (∀ x < 2 ^ n, ∀ y < 2 ^ n, nmExt (2 ^ n, x, y) < 2 ^ m) ∧
          ∀ (A B : Finset ℕ),
            (∀ a ∈ A, a < 2 ^ n) → (∀ b ∈ B, b < 2 ^ n) →
            2 ^ (n - n / c_g) ≤ A.card → 2 ^ (n - n / c_g) ≤ B.card →
            ∀ (f g : ℕ → ℕ),
              (∀ x < 2 ^ n, f x < 2 ^ n) → (∀ y < 2 ^ n, g y < 2 ^ n) →
              ((∀ x < 2 ^ n, f x ≠ x) ∨ (∀ y < 2 ^ n, g y ≠ y)) →
              2 ^ (n / c_e) * ∑ x ∈ A, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
                Int.natAbs
                  (((2 ^ m : ℤ) * ((B.filter fun y =>
                      nmExt (2 ^ n, x, y) = w ∧ nmExt (2 ^ n, f x, g y) = w').card : ℤ)) -
                   ((B.filter fun y => nmExt (2 ^ n, f x, g y) = w').card : ℤ))
                ≤ 2 * A.card * B.card * 2 ^ m) :
    ∀ t c : ℕ, 1 ≤ t → 1 ≤ c →
      ∃ C : ℕ, 1 ≤ C ∧ ∃ snm : ℕ × ℕ × ℕ → Bool, IsPolyTime snm ∧
        ∀ᶠ w : ℕ in atTop,
          let d := C * Nat.clog 2 w
          ∀ (A : Finset ℕ), (∀ a ∈ A, a < 2 ^ w) → w ^ C ≤ A.card →
            ∀ (tamper : Fin t → Fin (2 ^ d) → Fin (2 ^ d)),
              (∀ i y, tamper i y ≠ y) →
              w ^ c * ∑ y : Fin (2 ^ d), ∑ v : Fin t → Bool,
                Int.natAbs
                  (((A.filter fun x =>
                      (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧
                      snm (2 ^ w, x, y.val) = true).card : ℤ) -
                   ((A.filter fun x =>
                      (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧
                      snm (2 ^ w, x, y.val) = false).card : ℤ))
                ≤ 2 * A.card * 2 ^ d := by
  classical
  obtain ⟨c_g, c_m, c_e, hcg, hcm, hce, nmExt, hnm_pt, hnm_ev⟩ := hnm_ex
  obtain ⟨N_nm, hnm_ge⟩ := Filter.eventually_atTop.mp hnm_ev
  intro t c ht hc
  let mBase : ℕ := snmMBase t c_g
  let M_0 : ℕ := roundMult c_m mBase t
  let M_max : ℕ := c_m * M_0
  let C : ℕ := snmC t c c_g c_m c_e
  have hC_pos : 1 ≤ C := by
    have h1 : 1 ≤ snmKpvConst t c c_g c_e := by
      unfold snmKpvConst
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hcg) hce) (by omega)
    have h2 : 1 ≤ (t + 2) * (t + 2) * M_max + 2 := by omega
    unfold C snmC
    exact Nat.mul_pos (Nat.mul_pos (by omega) h2) h1
  refine ⟨C, hC_pos, snmExtFn t c c_g c_m c_e nmExt,
    snmExtFn_isPolyTime t c c_g c_m c_e hcg hcm hce nmExt hnm_pt, ?_⟩
  let K_big : ℕ :=
    6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) + 2) + (8 * (c + 2) + 2) +
    (M_max + 7) * snmKpvConst t c c_g c_e + C + 16
  have hev_lin := linear_size_eventually_le (4 * K_big)
  obtain ⟨W_lin, hW_lin⟩ := Filter.eventually_atTop.mp hev_lin
  let ErrConst : ℕ := 16 * (t + 1) * (8 ^ t) * (4 * M_max + 16) + 32
  let W_big : ℕ := max (max W_lin (2 ^ (N_nm + 16))) (max (ErrConst + 16) (C + 16))
  rw [Filter.eventually_atTop]
  refine ⟨W_big, fun w hw => ?_⟩
  have hw_lin : 4 * K_big * (w - 1).size ≤ w := hW_lin w (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw)
  have hw_nm : 2 ^ (N_nm + 16) ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
  have hw_err : ErrConst + 16 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hw_C : C + 16 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
  have hw16 : 16 ≤ w := by omega
  set L₀ : ℕ := Nat.clog 2 w
  have hL0_eq : (w - 1).size = L₀ := size_sub_one_eq_clog2 w (by omega)
  have hL0_ge4 : 4 ≤ L₀ := by
    have : 2 ^ 3 < w := by omega
    have hlt : 3 < Nat.clog 2 w := (Nat.lt_clog_iff_pow_lt (by decide)).mpr this
    omega
  have hL0_nm : N_nm + 16 ≤ L₀ := by
    have h1 : 2 ^ (N_nm + 16) ≤ 2 ^ L₀ := hw_nm.trans (Nat.le_pow_clog (by decide) w)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  set d : ℕ := C * L₀
  set k_tag := snmKtag c L₀
  set L_tag := bfWidth k_tag
  set k_a := k_tag + 1
  set L_a := bfWidth k_a
  set k_pv := snmKpv t c c_g c_e L₀
  set L_pv := bfWidth k_pv
  set r_pv := snmRpv t c c_g c_e w
  set b_pv := snmBpv t c c_g c_e L₀
  set n_0 := M_0 * L_pv
  set d_x := w / L_a
  set d_y := d / L_tag
  set d_fin := w / L_pv
  have hLa_eq : L_a = 3 * L_tag := by unfold L_a k_a L_tag bfWidth; rw [pow_succ]; ring
  have hLtag_lo : 16 * (c + 2) * L₀ + 4 < L_tag := by
    have h := (bfWidth_snmKtag_bounds c L₀).1
    dsimp only [L_tag, k_tag]
    have hmul : 2 * (8 * (c + 2) * L₀ + 2) = 16 * (c + 2) * L₀ + 4 := by ring
    omega
  have hLtag_hi : L_tag ≤ 6 * (8 * (c + 2) * L₀ + 2) := (bfWidth_snmKtag_bounds c L₀).2
  have hLpv_eq : L_pv = L_tag * 3 ^ snmKpvOff t c_g c_e := bfWidth_snmKpv_eq t c c_g c_e L₀
  have hLpv_lo : 120 * (t + 4) * c_g * c_e * L_tag ≤ L_pv := by
    rw [hLpv_eq]
    have h1 := (pow3_snmKpvOff_bounds t c_g c_e).1
    have h2 : 120 * (t + 4) * c_g * c_e ≤ 3 ^ snmKpvOff t c_g c_e := by nlinarith
    calc
      120 * (t + 4) * c_g * c_e * L_tag = L_tag * (120 * (t + 4) * c_g * c_e) := by ring
      _ ≤ L_tag * 3 ^ snmKpvOff t c_g c_e := Nat.mul_le_mul_left L_tag h2
  have hLpv_hi : L_pv ≤ snmKpvConst t c c_g c_e * L₀ :=
    bfWidth_snmKpv_le_const t c c_g c_e L₀ (by omega) hcg hce
  have hbad1_f : snmBad1 t c c_g c_e w = false := by
    unfold snmBad1
    rw [hL0_eq]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    refine ⟨hw16, ?_⟩
    have h1 : 8 * (c + 2) * L₀ + 2 ≤ (8 * (c + 2) + 2) * L₀ := by nlinarith
    have h2 : 6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) * L₀ + 2) + (8 * (c + 2) * L₀ + 2) ≤
        K_big * L₀ := by
      have h3 : 6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) * L₀ + 2) ≤
          6 * 3 ^ snmKpvOff t c_g c_e * ((8 * (c + 2) + 2) * L₀) :=
        Nat.mul_le_mul_left _ h1
      have hcoef : 6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) + 2) + (8 * (c + 2) + 2) ≤ K_big := by
        dsimp only [K_big]; omega
      calc
        6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) * L₀ + 2) + (8 * (c + 2) * L₀ + 2)
          ≤ 6 * 3 ^ snmKpvOff t c_g c_e * ((8 * (c + 2) + 2) * L₀) + (8 * (c + 2) + 2) * L₀ :=
            Nat.add_le_add h3 h1
        _ = (6 * 3 ^ snmKpvOff t c_g c_e * (8 * (c + 2) + 2) + (8 * (c + 2) + 2)) * L₀ := by ring
        _ ≤ K_big * L₀ := Nat.mul_le_mul_right L₀ hcoef
    rw [hL0_eq, mul_assoc] at hw_lin
    omega
  have h3rpv_le : 3 ^ r_pv * L_pv ≤ 3 * w + 3 * L_pv := by
    unfold r_pv snmRpv
    rw [hL0_eq, pow_succ]
    have h1 := pow3_natLog3_le (w / L_pv + 1) (Nat.succ_pos _)
    have h2 : 3 ^ Nat.log 3 (w / L_pv + 1) * 3 * L_pv ≤ (w / L_pv + 1) * 3 * L_pv :=
      Nat.mul_le_mul_right L_pv (Nat.mul_le_mul_right 3 h1)
    have h3 : (w / L_pv) * L_pv ≤ w := Nat.div_mul_le_self w L_pv
    nlinarith
  have hbad2_f : snmBad2 t c c_g c_m c_e w = false := by
    unfold snmBad2
    rw [hL0_eq]
    simp only [decide_eq_false_iff_not, not_lt]
    have h1 : (M_max + 7) * L_pv + C * L₀ ≤ K_big * L₀ := by
      have hmul : (M_max + 7) * L_pv ≤ (M_max + 7) * (snmKpvConst t c c_g c_e * L₀) :=
        Nat.mul_le_mul_left _ hLpv_hi
      have hcoef : (M_max + 7) * snmKpvConst t c c_g c_e + C ≤ K_big := by
        dsimp only [K_big]; omega
      calc
        (M_max + 7) * L_pv + C * L₀
          ≤ (M_max + 7) * (snmKpvConst t c c_g c_e * L₀) + C * L₀ := Nat.add_le_add_right hmul _
        _ = ((M_max + 7) * snmKpvConst t c c_g c_e + C) * L₀ := by ring
        _ ≤ K_big * L₀ := Nat.mul_le_mul_right L₀ hcoef
    rw [hL0_eq, mul_assoc] at hw_lin
    have h2 : M_max * L_pv + 3 ^ r_pv * L_pv + 4 * L_pv + C * L₀ ≤ 3 * w + (M_max + 7) * L_pv + C * L₀ := by
      linarith [h3rpv_le]
    have h3 : K_big * L₀ ≤ w := by omega
    have h4 : M_max * L_pv + 3 ^ r_pv * L_pv + 4 * L_pv + C * L₀ ≤ 4 * w := by linarith
    dsimp only [M_max, M_0, mBase, L_pv, k_pv, r_pv, C] at h4
    exact h4
  have h2w_size : (2 ^ w).size - 1 = w := by
    have h1 : (2 ^ w).size = w + 1 := Nat.size_pow
    omega
  dsimp only
  intro A hA_lt hA_card tamper htamper
  have hA_ne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos (by omega) C) hA_card)
  let AFin : Finset (Fin (2 ^ w)) := Finset.univ.filter (fun x : Fin (2 ^ w) => x.val ∈ A)
  have hAFin_card : AFin.card = A.card := by
    have himg : AFin.image Fin.val = A := by
      ext a
      simp only [Finset.mem_image, AFin, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro ha; exact ⟨⟨a, hA_lt a ha⟩, ha, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]
  have hAFin_ne : AFin.Nonempty := Finset.card_pos.mp (by rw [hAFin_card]; exact hA_ne.card_pos)
  let μX0 : FinDist (Fin (2 ^ w)) := FinDist.uniform AFin hAFin_ne
  let μY0 : FinDist (Fin (2 ^ d)) := FinDist.univUniform
  let snm := snmExtFn t c c_g c_m c_e nmExt
  have htarget_eq :
      (∑ y : Fin (2 ^ d), ∑ v : Fin t → Bool,
        (Int.natAbs
          (((A.filter fun x =>
              (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧
              snm (2 ^ w, x, y.val) = true).card : ℤ) -
           ((A.filter fun x =>
              (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧
              snm (2 ^ w, x, y.val) = false).card : ℤ)) : ℝ)) =
      (A.card : ℝ) * ((2 ^ d : ℕ) : ℝ) *
        snmDistError μX0 μY0
          (fun x y => snm (2 ^ w, x.val, y.val))
          (fun j x y => snm (2 ^ w, x.val, (tamper j y).val)) := by
    have hA_posR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
    have h2d_posR : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
    have hev_card : ∀ (y : Fin (2 ^ d)) (v : Fin t → Bool) (b : Bool),
        μX0.event (fun x => snm (2 ^ w, x.val, y.val) = b ∧ ∀ i, snm (2 ^ w, x.val, (tamper i y).val) = v i) =
        ((A.filter fun x =>
            (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧
            snm (2 ^ w, x, y.val) = b).card : ℝ) / (A.card : ℝ) := by
      intro y v b
      simp only [μX0, FinDist.event, FinDist.uniform, hAFin_card, Finset.sum_filter]
      have hfilt : (A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = b) =
          (Finset.univ.filter (fun x : Fin (2 ^ w) =>
            (snm (2 ^ w, x.val, y.val) = b ∧ ∀ i, snm (2 ^ w, x.val, (tamper i y).val) = v i) ∧ x ∈ AFin)).image Fin.val := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, AFin]
        constructor
        · rintro ⟨ha, h1, h2⟩; exact ⟨⟨a, hA_lt a ha⟩, ⟨⟨h2, h1⟩, ha⟩, rfl⟩
        · rintro ⟨x, ⟨⟨h2, h1⟩, hx⟩, rfl⟩; exact ⟨hx, h1, h2⟩
      rw [hfilt, Finset.card_image_of_injective _ Fin.val_injective]
      rw [Finset.card_eq_sum_ones (s := Finset.univ.filter (fun x : Fin (2 ^ w) =>
            (snm (2 ^ w, x.val, y.val) = b ∧ ∀ i, snm (2 ^ w, x.val, (tamper i y).val) = v i) ∧ x ∈ AFin)),
          Nat.cast_sum, Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hP : snm (2 ^ w, x.val, y.val) = b ∧ ∀ i, snm (2 ^ w, x.val, (tamper i y).val) = v i <;>
        by_cases hx : x ∈ AFin <;> simp [hP, hx]
    unfold snmDistError
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [μY0, FinDist.univUniform, Fintype.card_fin]
    rw [hev_card y v true, hev_card y v false, ← sub_div, abs_div, abs_of_pos hA_posR]
    have hnatAbs : ((Int.natAbs
        (((A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = true).card : ℤ) -
         ((A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = false).card : ℤ)) : ℕ) : ℝ) =
        |((A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = true).card : ℝ) -
         ((A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = false).card : ℝ)| := by
      rw [natAbs_cast_real]
      push_cast; rfl
    rw [hnatAbs]
    field_simp [hA_posR.ne', h2d_posR.ne']
  suffices hmain_err :
      snmDistError μX0 μY0
        (fun x y => snm (2 ^ w, x.val, y.val))
        (fun j x y => snm (2 ^ w, x.val, (tamper j y).val)) ≤ (2 : ℝ) / ((w ^ c : ℕ) : ℝ) by
    have hcast :
        ((w ^ c * ∑ y : Fin (2 ^ d), ∑ v : Fin t → Bool,
          Int.natAbs
            (((A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = true).card : ℤ) -
             ((A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = false).card : ℤ)) : ℕ) : ℝ) ≤
        ((2 * A.card * 2 ^ d : ℕ) : ℝ) := by
      push_cast
      have hrew : ((w ^ c : ℕ) : ℝ) *
          ∑ y : Fin (2 ^ d), ∑ v : Fin t → Bool,
            ((Int.natAbs
              (((A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = true).card : ℤ) -
               ((A.filter fun x => (∀ i, snm (2 ^ w, x, (tamper i y).val) = v i) ∧ snm (2 ^ w, x, y.val) = false).card : ℤ)) : ℕ) : ℝ) ≤
          2 * (A.card : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
        rw [htarget_eq]
        have hwc_pos : (0 : ℝ) < ((w ^ c : ℕ) : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hmain_err (show (0 : ℝ) ≤ ((w ^ c : ℕ) : ℝ) * ((A.card : ℝ) * ((2 ^ d : ℕ) : ℝ)) by positivity)
        have h2 : ((w ^ c : ℕ) : ℝ) * ((A.card : ℝ) * ((2 ^ d : ℕ) : ℝ)) * ((2 : ℝ) / ((w ^ c : ℕ) : ℝ)) =
            2 * (A.card : ℝ) * ((2 ^ d : ℕ) : ℝ) := by field_simp [hwc_pos.ne']
        linarith
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hrew
    exact_mod_cast hcast
  have hLpv_lo_t : 120 * (t + 4) * L_tag ≤ L_pv := by
    have h1 : 1 ≤ c_g * c_e := Nat.mul_pos hcg hce
    have h2 : 120 * (t + 4) * L_tag * 1 ≤ 120 * (t + 4) * L_tag * (c_g * c_e) := Nat.mul_le_mul_left _ h1
    have h3 : 120 * (t + 4) * L_tag * (c_g * c_e) = 120 * (t + 4) * c_g * c_e * L_tag := by ring
    omega
  have hLpv_lo_ce : 120 * c_e * L_tag ≤ L_pv := by
    have h1 : 1 ≤ (t + 4) * c_g := Nat.mul_pos (by omega) hcg
    have h2 : 120 * c_e * L_tag * 1 ≤ 120 * c_e * L_tag * ((t + 4) * c_g) := Nat.mul_le_mul_left _ h1
    have h3 : 120 * c_e * L_tag * ((t + 4) * c_g) = 120 * (t + 4) * c_g * c_e * L_tag := by ring
    omega
  have hLpv_lo_120 : 120 * L_tag ≤ L_pv := by
    have h1 : 120 * L_tag ≤ 120 * (t + 4) * L_tag := by
      have : 120 ≤ 120 * (t + 4) := by omega
      exact Nat.mul_le_mul_right L_tag this
    omega
  have hmBase_pos : 1 ≤ mBase := by
    dsimp only [mBase, snmMBase]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hcg
  have h3La_n0_le_d : 3 * L_a + n_0 ≤ d := by
    have h1 : 3 * L_a ≤ L_pv := by rw [hLa_eq]; omega
    have h2 : n_0 = M_0 * L_pv := rfl
    have h3 : (M_0 + 1) * L_pv ≤ (M_0 + 1) * (snmKpvConst t c c_g c_e * L₀) :=
      Nat.mul_le_mul_left _ hLpv_hi
    have h4 : M_0 + 1 ≤ 2 * ((t + 2) * (t + 2) * M_max + 2) := by
      have hM : M_0 ≤ M_max := Nat.le_mul_of_pos_left M_0 (by omega)
      have ht2 : 1 ≤ (t + 2) * (t + 2) := Nat.mul_pos (by omega) (by omega)
      have hM2 : M_max ≤ (t + 2) * (t + 2) * M_max := Nat.le_mul_of_pos_left M_max ht2
      omega
    have h5 : (M_0 + 1) * (snmKpvConst t c c_g c_e * L₀) ≤ C * L₀ := by
      dsimp only [C, snmC]
      calc
        (M_0 + 1) * (snmKpvConst t c c_g c_e * L₀) = (M_0 + 1) * snmKpvConst t c c_g c_e * L₀ := by ring
        _ ≤ (2 * ((t + 2) * (t + 2) * M_max + 2)) * snmKpvConst t c c_g c_e * L₀ :=
            Nat.mul_le_mul_right L₀ (Nat.mul_le_mul_right _ h4)
    have h6 : 3 * L_a + n_0 ≤ (M_0 + 1) * L_pv := by
      have : (M_0 + 1) * L_pv = M_0 * L_pv + L_pv := by ring
      omega
    dsimp only [d]; omega
  have h3La_le_d : 3 * L_a ≤ d := by omega
  have hw_dx : w ≤ (d_x + 1) * L_a := le_div_add_one_mul w L_a (bfWidth_pos k_a)
  have hd_dy : d ≤ (d_y + 1) * L_tag := le_div_add_one_mul d L_tag (bfWidth_pos k_tag)
  have hw_fin : w ≤ (d_fin + 1) * L_pv := le_div_add_one_mul w L_pv (bfWidth_pos k_pv)
  have hw_pv : w ≤ 3 ^ r_pv * L_pv := by
    have h1 := lt_pow3_natLog3_succ (w / L_pv + 1) (Nat.succ_pos _)
    have hle := le_div_add_one_mul w L_pv (bfWidth_pos k_pv)
    have h2 : (w / L_pv + 1) * L_pv ≤ 3 ^ r_pv * L_pv := by
      dsimp only [r_pv, snmRpv]
      rw [hL0_eq]
      exact Nat.mul_le_mul_right L_pv h1.le
    exact hle.trans h2
  let Y0Of : Fin (2 ^ d) → Fin (2 ^ (3 * L_a)) := fun y => ⟨y.val % 2 ^ (3 * L_a), Nat.mod_lt _ (by positivity)⟩
  let R0Of : Fin (2 ^ d) → Fin (2 ^ n_0) := fun y => ⟨(y.val / 2 ^ (3 * L_a)) % 2 ^ n_0, Nat.mod_lt _ (by positivity)⟩
  let ZaOf : Fin (2 ^ w) → Fin (2 ^ (3 * L_a)) → Fin (2 ^ L_tag) := fun x y0 =>
    ⟨gf2TruncExtPacked k_a d_x L_tag y0.val x.val, gf2TruncExtPacked_lt k_a d_x L_tag y0.val x.val⟩
  let tagOf : Fin (2 ^ d) → Fin (2 ^ L_tag) → Fin (2 ^ L_tag) := fun y z =>
    ⟨gf2PolyEval k_tag d_y y.val z.val, gf2PolyEval_lt k_tag d_y y.val z.val⟩
  let αPack : Fin (2 ^ (3 * L_a)) × Fin (2 ^ L_tag) → Fin (2 ^ (10 * L_tag)) := fun p =>
    ⟨p.1.val + p.2.val * 2 ^ (3 * L_a), by
      have h1 : p.1.val < 2 ^ (3 * L_a) := p.1.isLt
      have h2 : (p.2.val + 1) * 2 ^ (3 * L_a) ≤ 2 ^ L_tag * 2 ^ (3 * L_a) := Nat.mul_le_mul_right _ p.2.isLt
      have hpow : 2 ^ L_tag * 2 ^ (3 * L_a) = 2 ^ (10 * L_tag) := by
        rw [← pow_add, hLa_eq]; congr 1; ring
      linarith⟩
  have hαPack_inj : Function.Injective αPack := by
    intro p₁ p₂ h
    have hv := congrArg Fin.val h
    dsimp [αPack] at hv
    have hmod : p₁.1.val = p₂.1.val := by
      have h1 := congrArg (· % 2 ^ (3 * L_a)) hv
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt p₁.1.isLt, Nat.mod_eq_of_lt p₂.1.isLt] at h1
      exact h1
    have hdiv : p₁.2.val = p₂.2.val := by
      have h2 : p₁.2.val * 2 ^ (3 * L_a) = p₂.2.val * 2 ^ (3 * L_a) := by omega
      exact Nat.eq_of_mul_eq_mul_right (by positivity) h2
    exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
  have hsnm_eval : ∀ (x : Fin (2 ^ w)) (y : Fin (2 ^ d)),
      snm (2 ^ w, x.val, y.val) =
        snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
            (αPack (Y0Of y, tagOf y (ZaOf x (Y0Of y)))).val t (R0Of y).val) := by
    intro x y
    dsimp only [snm, snmExtFn]
    rw [h2w_size, hbad1_f, hbad2_f]
    simp only [Bool.false_eq_true, ↓reduceIte, hL0_eq]
    rfl
  set δ : ℝ := (1 : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]; rw [div_le_one (by positivity)]; exact_mod_cast (Nat.one_le_pow L_tag 2 (by decide))
  set Δ_0 : ℕ := (10 * t + 11) * L_tag
  set C_top : ℝ := ((2 ^ Δ_0 : ℕ) : ℝ)
  have hCtop_ge1 : 1 ≤ C_top := by dsimp only [C_top]; exact_mod_cast (Nat.one_le_pow Δ_0 2 (by decide))
  have hchain_top : ((2 ^ L_tag : ℕ) : ℝ) * C_top ≤ ((2 ^ L_pv : ℕ) : ℝ) := by
    have hexp : L_tag + Δ_0 ≤ L_pv := by
      have h1 : L_tag + Δ_0 = (10 * t + 12) * L_tag := by dsimp only [Δ_0]; ring
      have h2 : 10 * t + 12 ≤ 120 * (t + 4) := by omega
      rw [h1]; exact (Nat.mul_le_mul_right L_tag h2).trans hLpv_lo_t
    dsimp only [C_top]
    exact_mod_cast (show 2 ^ L_tag * 2 ^ Δ_0 ≤ 2 ^ L_pv by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp)
  set K_min : ℕ := 2 ^ (M_max * L_pv + Δ_0 + 2 * L_tag)
  have hKmin_pos : 1 ≤ K_min := Nat.one_le_pow _ 2 (by decide)
  set stepFactor : ℝ := (((2 ^ (M_max * L_pv) : ℕ) : ℝ) ^ (t + 2)) / δ
  have hK_init_le_A :
      ((2 ^ ((t + 2) * L_tag) : ℕ) : ℝ) * ((K_min : ℝ) * stepFactor ^ t) ≤ (A.card : ℝ) := by
    have hstep_eq : stepFactor = ((2 ^ ((t + 2) * M_max * L_pv + L_tag) : ℕ) : ℝ) := by
      dsimp only [stepFactor, δ]
      rw [one_div, div_inv_eq_mul]
      exact_mod_cast (show (2 ^ (M_max * L_pv)) ^ (t + 2) * 2 ^ L_tag = 2 ^ ((t + 2) * M_max * L_pv + L_tag) by
        rw [← pow_mul, ← pow_add]; congr 1; ring)
    rw [hstep_eq]
    have hlhs_pow : ((2 ^ ((t + 2) * L_tag) : ℕ) : ℝ) * ((K_min : ℝ) * ((2 ^ ((t + 2) * M_max * L_pv + L_tag) : ℕ) : ℝ) ^ t) =
        ((2 ^ ((t + 2) * L_tag + (M_max * L_pv + Δ_0 + 2 * L_tag) + t * ((t + 2) * M_max * L_pv + L_tag)) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ^ ((t + 2) * L_tag) * (K_min * (2 ^ ((t + 2) * M_max * L_pv + L_tag)) ^ t) =
        2 ^ ((t + 2) * L_tag + (M_max * L_pv + Δ_0 + 2 * L_tag) + t * ((t + 2) * M_max * L_pv + L_tag)) by
        dsimp [K_min]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring)
    rw [hlhs_pow]
    have hexp_le : (t + 2) * L_tag + (M_max * L_pv + Δ_0 + 2 * L_tag) + t * ((t + 2) * M_max * L_pv + L_tag) ≤
        C * (L₀ - 1) := by
      have h1 : (t + 2) * L_tag + Δ_0 + 2 * L_tag + t * L_tag ≤ 2 * L_pv := by
        have ha : (t + 2) * L_tag + Δ_0 + 2 * L_tag + t * L_tag = (12 * t + 15) * L_tag := by dsimp only [Δ_0]; ring
        have hb : 12 * t + 15 ≤ 120 * (t + 4) := by omega
        have hc' := (Nat.mul_le_mul_right L_tag hb).trans hLpv_lo_t
        omega
      have h2 : M_max * L_pv + t * ((t + 2) * M_max * L_pv) ≤ (t + 2) * (t + 2) * M_max * L_pv := by
        have : 1 + t * (t + 2) ≤ (t + 2) * (t + 2) := by nlinarith only
        calc
          M_max * L_pv + t * ((t + 2) * M_max * L_pv) = (1 + t * (t + 2)) * (M_max * L_pv) := by ring
          _ ≤ ((t + 2) * (t + 2)) * (M_max * L_pv) := Nat.mul_le_mul_right _ this
          _ = (t + 2) * (t + 2) * M_max * L_pv := by ring
      have h3 : ((t + 2) * (t + 2) * M_max + 2) * L_pv ≤ ((t + 2) * (t + 2) * M_max + 2) * (snmKpvConst t c c_g c_e * L₀) :=
        Nat.mul_le_mul_left _ hLpv_hi
      have h4 : L₀ ≤ 2 * (L₀ - 1) := by omega
      have h5 : ((t + 2) * (t + 2) * M_max + 2) * (snmKpvConst t c c_g c_e * L₀) ≤ C * (L₀ - 1) := by
        dsimp only [C, snmC]
        calc
          ((t + 2) * (t + 2) * M_max + 2) * (snmKpvConst t c c_g c_e * L₀)
            ≤ ((t + 2) * (t + 2) * M_max + 2) * (snmKpvConst t c c_g c_e * (2 * (L₀ - 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
          _ = 2 * ((t + 2) * (t + 2) * M_max + 2) * snmKpvConst t c c_g c_e * (L₀ - 1) := by ring
      have hsplit : (t + 2) * L_tag + (M_max * L_pv + Δ_0 + 2 * L_tag) + t * ((t + 2) * M_max * L_pv + L_tag) =
          ((t + 2) * L_tag + Δ_0 + 2 * L_tag + t * L_tag) + (M_max * L_pv + t * ((t + 2) * M_max * L_pv)) := by ring
      have hsplit2 : ((t + 2) * (t + 2) * M_max + 2) * L_pv =
          2 * L_pv + (t + 2) * (t + 2) * M_max * L_pv := by ring
      omega
    have h2pow_w : 2 ^ (L₀ - 1) ≤ w := by
      have hlt : 2 ^ (L₀ - 1) < w := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : L₀ - 1 < Nat.clog 2 w)
      exact hlt.le
    have hpow_A : 2 ^ (C * (L₀ - 1)) ≤ A.card := by
      calc
        2 ^ (C * (L₀ - 1)) = (2 ^ (L₀ - 1)) ^ C := by rw [← pow_mul, mul_comm]
        _ ≤ w ^ C := Nat.pow_le_pow_left h2pow_w C
        _ ≤ A.card := hA_card
    exact_mod_cast ((Nat.pow_le_pow_right (by decide) hexp_le).trans hpow_A)
  set ε_nm : ℝ := (1 : ℝ) / ((2 ^ (8 * L_tag) : ℕ) : ℝ)
  have hnm_all : ∀ rem < t,
      let n_cur := (c_m * roundMult c_m mBase rem) * L_pv
      let m_out := n_cur / c_m
      let M_cur := 2 ^ (n_cur - n_cur / c_g)
      (∀ x < 2 ^ n_cur, ∀ y < 2 ^ n_cur, nmExt (2 ^ n_cur, x, y) < 2 ^ m_out) ∧
      ∀ (A₁ B₁ : Finset ℕ),
        (∀ a ∈ A₁, a < 2 ^ n_cur) → (∀ b ∈ B₁, b < 2 ^ n_cur) →
        M_cur ≤ A₁.card → M_cur ≤ B₁.card →
        ∀ (f g : ℕ → ℕ),
          (∀ x < 2 ^ n_cur, f x < 2 ^ n_cur) → (∀ y < 2 ^ n_cur, g y < 2 ^ n_cur) →
          ((∀ x < 2 ^ n_cur, f x ≠ x) ∨ (∀ y < 2 ^ n_cur, g y ≠ y)) →
          (∑ x ∈ A₁, ∑ w' ∈ Finset.range (2 ^ m_out), ∑ w ∈ Finset.range (2 ^ m_out),
            |(2 ^ m_out : ℝ) * ((B₁.filter fun y =>
                nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ) -
              ((B₁.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ)|)
          ≤ 2 * (A₁.card : ℝ) * (B₁.card : ℝ) * (2 ^ m_out : ℝ) * ε_nm := by
    intro rem _ n_cur m_out M_cur
    have hm_ge : mBase ≤ c_m * roundMult c_m mBase rem := by
      have h1 := mBase_le_roundMult c_m mBase hcm rem
      have h2 : roundMult c_m mBase rem ≤ c_m * roundMult c_m mBase rem := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hn_ge_N : N_nm ≤ n_cur := by
      have h1 : N_nm ≤ L₀ := by omega
      have h2 : L₀ ≤ L_tag := by
        have : L₀ ≤ 16 * (c + 2) * L₀ := Nat.le_mul_of_pos_left L₀ (by omega)
        omega
      have h3 : L_tag ≤ L_pv := by omega
      have h4 : L_pv ≤ n_cur := Nat.le_mul_of_pos_left L_pv (by omega)
      omega
    obtain ⟨hlt, hsec⟩ := hnm_ge n_cur hn_ge_N
    refine ⟨hlt, fun A₁ B₁ hA₁ hB₁ hAc hBc f g hf hg hfg => ?_⟩
    have hnat := hsec A₁ B₁ hA₁ hB₁ hAc hBc f g hf hg hfg
    have hreal : ((2 ^ (n_cur / c_e) : ℕ) : ℝ) *
        ∑ x ∈ A₁, ∑ w' ∈ Finset.range (2 ^ m_out), ∑ w ∈ Finset.range (2 ^ m_out),
          |(2 ^ m_out : ℝ) * ((B₁.filter fun y =>
              nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ) -
            ((B₁.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ)|
        ≤ 2 * (A₁.card : ℝ) * (B₁.card : ℝ) * (2 ^ m_out : ℝ) := by
      have hcast : ((2 ^ (n_cur / c_e) * ∑ x ∈ A₁, ∑ w' ∈ Finset.range (2 ^ m_out), ∑ w ∈ Finset.range (2 ^ m_out),
          Int.natAbs (((2 ^ m_out : ℤ) * ((B₁.filter fun y =>
              nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℤ)) -
            ((B₁.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℤ)) : ℕ) : ℝ) ≤
          ((2 * A₁.card * B₁.card * 2 ^ m_out : ℕ) : ℝ) := by exact_mod_cast hnat
      have hterm : ∀ (x w' w : ℕ),
          ((Int.natAbs (((2 ^ m_out : ℤ) * ((B₁.filter fun y =>
              nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℤ)) -
            ((B₁.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℤ)) : ℕ) : ℝ) =
          |(2 ^ m_out : ℝ) * ((B₁.filter fun y =>
              nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ) -
            ((B₁.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ)| := by
        intro x w' w
        rw [natAbs_cast_real]; push_cast; rfl
      push_cast at hcast
      simpa only [Nat.cast_pow, Nat.cast_ofNat, hterm] using hcast
    have hdiv_ce : 8 * L_tag ≤ n_cur / c_e := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : 8 * L_tag * c_e ≤ L_pv := by
        have ha : 8 * L_tag * c_e = 8 * c_e * L_tag := by ring
        have hb : 8 * c_e ≤ 120 * c_e := by omega
        rw [ha]; exact (Nat.mul_le_mul_right L_tag hb).trans hLpv_lo_ce
      have h2 : L_pv ≤ n_cur := Nat.le_mul_of_pos_left L_pv (by omega)
      omega
    have hpow_ce : ((2 ^ (8 * L_tag) : ℕ) : ℝ) ≤ ((2 ^ (n_cur / c_e) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide) hdiv_ce)
    have h2e_pos : (0 : ℝ) < ((2 ^ (8 * L_tag) : ℕ) : ℝ) := by positivity
    have hsum_nn : 0 ≤ ∑ x ∈ A₁, ∑ w' ∈ Finset.range (2 ^ m_out), ∑ w ∈ Finset.range (2 ^ m_out),
        |(2 ^ m_out : ℝ) * ((B₁.filter fun y =>
            nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ) -
          ((B₁.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    have hmul_le : ((2 ^ (8 * L_tag) : ℕ) : ℝ) *
        ∑ x ∈ A₁, ∑ w' ∈ Finset.range (2 ^ m_out), ∑ w ∈ Finset.range (2 ^ m_out),
          |(2 ^ m_out : ℝ) * ((B₁.filter fun y =>
              nmExt (2 ^ n_cur, x, y) = w ∧ nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ) -
            ((B₁.filter fun y => nmExt (2 ^ n_cur, f x, g y) = w').card : ℝ)|
        ≤ 2 * (A₁.card : ℝ) * (B₁.card : ℝ) * (2 ^ m_out : ℝ) :=
      (mul_le_mul_of_nonneg_right hpow_ce hsum_nn).trans hreal
    dsimp [ε_nm]
    rw [mul_one_div, le_div_iff₀ h2e_pos, mul_comm]
    exact hmul_le
  have hbpv_le : b_pv ≤ L_pv := Nat.sub_le _ _
  have h10Ltag_le : 10 * L_tag ≤ L_pv := by omega
  have hbpv_rate : 2 * c_g * (L_pv - b_pv) ≤ L_pv := by
    have hsub : L_pv - b_pv ≤ (10 * t + 13) * L_tag := by dsimp only [b_pv, snmBpv, L_pv, k_pv, L_tag, k_tag]; omega
    have h1 : 2 * c_g * (L_pv - b_pv) ≤ 2 * c_g * ((10 * t + 13) * L_tag) :=
      Nat.mul_le_mul_left _ hsub
    have h2 : 2 * c_g * ((10 * t + 13) * L_tag) ≤ 120 * (t + 4) * c_g * c_e * L_tag := by
      have hle : 2 * (10 * t + 13) ≤ 120 * (t + 4) * c_e := by
        have hce1 : 120 * (t + 4) ≤ 120 * (t + 4) * c_e := Nat.le_mul_of_pos_right _ hce
        omega
      calc
        2 * c_g * ((10 * t + 13) * L_tag) = (2 * (10 * t + 13)) * (c_g * L_tag) := by ring
        _ ≤ (120 * (t + 4) * c_e) * (c_g * L_tag) := Nat.mul_le_mul_right _ hle
        _ = 120 * (t + 4) * c_g * c_e * L_tag := by ring
    exact h1.trans (h2.trans hLpv_lo)
  let gY0 : Fin (2 ^ d) → Fin (2 ^ (3 * L_a)) × (Fin t → Fin (2 ^ (3 * L_a))) :=
    fun y => (Y0Of y, fun j => Y0Of (tamper j y))
  have hcongr_init : snmDistError μX0 μY0
      (fun x y => snm (2 ^ w, x.val, y.val))
      (fun j x y => snm (2 ^ w, x.val, (tamper j y).val)) =
      snmDistError μX0 μY0
        (fun x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
            (αPack (Y0Of y, tagOf y (ZaOf x (Y0Of y)))).val t (R0Of y).val))
        (fun j x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
            (αPack (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y))))).val t
            (R0Of (tamper j y)).val)) :=
    snmDistError_congr_on_supp μX0 μY0 _ _ _ _ (fun x y _ _ => hsnm_eval x y)
      (fun j x y _ _ => hsnm_eval x (tamper j y))
  rw [hcongr_init]
  let ε_pv_max : ℝ :=
    (((2 ^ (M_max * b_pv) : ℕ) : ℝ) / (K_min : ℝ)) +
    (((1 + M_max * (2 ^ b_pv - 1) * 3 ^ r_pv : ℕ) : ℝ) / ((2 ^ L_pv : ℕ) : ℝ))
  let errBase : ℝ :=
    δ + Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * (K_min : ℝ))) + (d_fin : ℝ) / (2 : ℝ) ^ L_pv))
  let errRound : ℝ :=
    errBase + (t : ℝ) * (δ + 2 * (8 : ℝ) ^ t * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ L_tag : ℕ) : ℝ)))
  have herrRound_nn : 0 ≤ errRound := by
    have hεpv_nn : 0 ≤ ε_pv_max := add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hbase_nn : 0 ≤ errBase := add_nonneg hδ_pos.le (Real.sqrt_nonneg _)
    have hC_nn : 0 ≤ C_top := by linarith [hCtop_ge1]
    have hεnm_nn : 0 ≤ ε_nm := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hinner_nn : 0 ≤ ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ L_tag : ℕ) : ℝ) :=
      add_nonneg (add_nonneg hεnm_nn (mul_nonneg (mul_nonneg (by norm_num) hC_nn) hεpv_nn))
        (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    exact add_nonneg hbase_nn (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hδ_pos.le
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) t)) hinner_nn)))
  have hEach_γ0 : ∀ γ0 : Fin (2 ^ (3 * L_a)) × (Fin t → Fin (2 ^ (3 * L_a))), 0 < (μY0.map gY0).prob γ0 →
      snmDistError μX0 (condOnFun μY0 gY0 γ0)
        (fun x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
            (αPack (Y0Of y, tagOf y (ZaOf x (Y0Of y)))).val t (R0Of y).val))
        (fun j x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
            (αPack (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y))))).val t
            (R0Of (tamper j y)).val))
      ≤ δ + errRound +
        (μX0.prod (condOnFun μY0 gY0 γ0)).event (fun xy =>
          ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
            (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))) +
        2 * (8 : ℝ) ^ t *
          ∑ z_all : Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)),
            (μX0.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all *
              ∑ τ_all : Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)),
                ((condOnFun μY0 gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                  excess ((condOnFun (condOnFun μY0 gY0 γ0)
                    (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                    (2 ^ (n_0 - Δ_0)) := by
    intro γ0 hγ0_pos
    let μY1 := condOnFun μY0 gY0 γ0
    let hZa : Fin (2 ^ w) → Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)) :=
      fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j))
    have hcongr1 :
        snmDistError μX0 μY1
          (fun x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
              (αPack (Y0Of y, tagOf y (ZaOf x (Y0Of y)))).val t (R0Of y).val))
          (fun j x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
              (αPack (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y))))).val t
              (R0Of (tamper j y)).val)) =
        snmDistError μX0 μY1
          (fun x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
              (αPack (γ0.1, tagOf y (hZa x).1)).val t (R0Of y).val))
          (fun j x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
              (αPack (γ0.2 j, tagOf (tamper j y) ((hZa x).2 j))).val t (R0Of (tamper j y)).val)) := by
      refine snmDistError_congr_on_supp μX0 μY1 _ _ _ _ (fun x y _ hy => ?_) (fun j x y _ hy => ?_)
      · have hg := (condOnFun_support μY0 gY0 γ0 y hγ0_pos hy).1
        have h1 : Y0Of y = γ0.1 := congrArg Prod.fst hg
        simp only [hZa, h1]
      · have hg := (condOnFun_support μY0 gY0 γ0 y hγ0_pos hy).1
        have h2 : Y0Of (tamper j y) = γ0.2 j := congrFun (congrArg Prod.snd hg) j
        simp only [hZa, h2]
    rw [hcongr1]
    have hcondX := snmDistError_condX μX0 μY1
      (fun x y => snmFinalBit k_pv d_fin x.val
        (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
          (αPack (γ0.1, tagOf y (hZa x).1)).val t (R0Of y).val))
      (fun j x y => snmFinalBit k_pv d_fin x.val
        (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
          (αPack (γ0.2 j, tagOf (tamper j y) ((hZa x).2 j))).val t (R0Of (tamper j y)).val))
      hZa
    let K_start : ℝ := (K_min : ℝ) * stepFactor ^ t
    have hKstart_pos : 0 < K_start := by
      have hstep_pos : 0 < stepFactor := by dsimp [stepFactor]; positivity
      have hKm_pos : (0 : ℝ) < (K_min : ℝ) := by positivity
      exact mul_pos hKm_pos (pow_pos hstep_pos t)
    have hμX0_ent : ∀ x : Fin (2 ^ w), μX0.prob x ≤ 1 / (A.card : ℝ) := by
      intro x; simp only [μX0, FinDist.uniform, hAFin_card]; split_ifs
      · exact le_rfl
      · positivity
    have hA_posR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
    have hcard_Za : (Fintype.card (Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag))) : ℝ) / (δ * (A.card : ℝ)) ≤
        1 / K_start := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          div_le_div_iff₀ (mul_pos hδ_pos hA_posR) hKstart_pos, one_mul]
      have hpow_z : ((2 ^ L_tag : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ) ^ t / δ = ((2 ^ ((t + 2) * L_tag) : ℕ) : ℝ) := by
        dsimp only [δ]; rw [one_div, div_inv_eq_mul]
        exact_mod_cast (show 2 ^ L_tag * (2 ^ L_tag) ^ t * 2 ^ L_tag = 2 ^ ((t + 2) * L_tag) by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring)
      have h1 : (((2 ^ L_tag : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ) ^ t) * K_start ≤ δ * (A.card : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hK_init_le_A hδ_pos.le
        rw [← hpow_z] at h2
        have h3 : δ * (((2 ^ L_tag : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ) ^ t / δ * K_start) =
            ((2 ^ L_tag : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ) ^ t * K_start := by field_simp [hδ_pos.ne']
        linarith
      simpa only [Nat.cast_mul, Nat.cast_pow] using h1
    let GoodZ := Finset.univ.filter (fun z_all => ∀ x : Fin (2 ^ w), (condOnFun μX0 hZa z_all).prob x ≤ 1 / K_start)
    let BadZ := Finset.univ.filter (fun z_all => ¬ ∀ x : Fin (2 ^ w), (condOnFun μX0 hZa z_all).prob x ≤ 1 / K_start)
    have hBadZ_mass : ∑ z_all ∈ BadZ, (μX0.map hZa).prob z_all ≤ δ := by
      have hch := chain_rule_minEntropy μX0 hZa (A.card : ℝ) δ hA_posR hδ_pos hμX0_ent
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (μX0.map hZa).nonneg _)).trans hch
      intro z hz
      simp only [BadZ, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro hall; exact hz (fun x => (hall x).trans hcard_Za)
    have hGoodZ_each : ∀ z_all ∈ GoodZ, 0 < (μX0.map hZa).prob z_all →
        snmDistError (condOnFun μX0 hZa z_all) μY1
          (fun x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
              (αPack (γ0.1, tagOf y (hZa x).1)).val t (R0Of y).val))
          (fun j x y => snmFinalBit k_pv d_fin x.val
            (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
              (αPack (γ0.2 j, tagOf (tamper j y) ((hZa x).2 j))).val t (R0Of (tamper j y)).val))
        ≤ errRound +
          μY1.event (fun y => ∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) (z_all.2 j)) = (γ0.1, tagOf y z_all.1)) +
          2 * (8 : ℝ) ^ t *
            ∑ τ_all : Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)),
              (μY1.map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                excess ((condOnFun μY1 (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                  (2 ^ (n_0 - Δ_0)) := by
      intro z_all hz_all hz_pos
      let μX1 := condOnFun μX0 hZa z_all
      have hμX1_ent : ∀ x : Fin (2 ^ w), μX1.prob x ≤ 1 / K_start := (Finset.mem_filter.mp hz_all).2
      let gTag : Fin (2 ^ d) → Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)) :=
        fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))
      have hcongr2 :
          snmDistError μX1 μY1
            (fun x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                (αPack (γ0.1, tagOf y (hZa x).1)).val t (R0Of y).val))
            (fun j x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                (αPack (γ0.2 j, tagOf (tamper j y) ((hZa x).2 j))).val t (R0Of (tamper j y)).val)) =
          snmDistError μX1 μY1
            (fun x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                (αPack (γ0.1, (gTag y).1)).val t (R0Of y).val))
            (fun j x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                (αPack (γ0.2 j, (gTag y).2 j)).val t (R0Of (tamper j y)).val)) := by
        refine snmDistError_congr_on_supp μX1 μY1 _ _ _ _ (fun x y hx _ => ?_) (fun j x y hx _ => ?_)
        · have hxeq := (condOnFun_support μX0 hZa z_all x hz_pos hx).1
          simp only [gTag, hxeq]
        · have hxeq := (condOnFun_support μX0 hZa z_all x hz_pos hx).1
          simp only [gTag, hxeq]
      rw [hcongr2, snmDistError_condY μX1 μY1 _ _ gTag]
      have hEach_τ : ∀ τ_all : Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)), 0 < (μY1.map gTag).prob τ_all →
          snmDistError μX1 (condOnFun μY1 gTag τ_all)
            (fun x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                (αPack (γ0.1, (gTag y).1)).val t (R0Of y).val))
            (fun j x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                (αPack (γ0.2 j, (gTag y).2 j)).val t (R0Of (tamper j y)).val))
          ≤ (if ∃ j : Fin t, (γ0.2 j, τ_all.2 j) = (γ0.1, τ_all.1) then (1 : ℝ) else 0) +
            errRound +
            2 * (8 : ℝ) ^ t * excess ((condOnFun μY1 gTag τ_all).map R0Of) (2 ^ (n_0 - Δ_0)) := by
        intro τ_all hτ_pos
        by_cases hcoll : ∃ j : Fin t, (γ0.2 j, τ_all.2 j) = (γ0.1, τ_all.1)
        · rw [if_pos hcoll]
          have h1 := snmDistError_le_one μX1 (condOnFun μY1 gTag τ_all)
            (fun x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                (αPack (γ0.1, (gTag y).1)).val t (R0Of y).val))
            (fun j x y => snmFinalBit k_pv d_fin x.val
              (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                (αPack (γ0.2 j, (gTag y).2 j)).val t (R0Of (tamper j y)).val))
          have h2 : 0 ≤ 2 * (8 : ℝ) ^ t * excess ((condOnFun μY1 gTag τ_all).map R0Of) (2 ^ (n_0 - Δ_0)) :=
            mul_nonneg (by positivity) (excess_nonneg _ _)
          linarith
        · rw [if_neg hcoll, zero_add]
          push Not at hcoll
          let α_real := αPack (γ0.1, τ_all.1)
          let α_tamp : Fin t → Fin (2 ^ (10 * L_tag)) := fun j => αPack (γ0.2 j, τ_all.2 j)
          have hα_diff : ∀ j : Fin t, α_tamp j ≠ α_real := fun j h => hcoll j (hαPack_inj h)
          let μY2 := condOnFun μY1 gTag τ_all
          have hcongr3 :
              snmDistError μX1 μY2
                (fun x y => snmFinalBit k_pv d_fin x.val
                  (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                    (αPack (γ0.1, (gTag y).1)).val t (R0Of y).val))
                (fun j x y => snmFinalBit k_pv d_fin x.val
                  (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
                    (αPack (γ0.2 j, (gTag y).2 j)).val t (R0Of (tamper j y)).val)) =
              snmDistError μX1 μY2
                (fun x y => snmFinalBit k_pv d_fin x.val
                  (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val α_real.val t (R0Of y).val))
                (fun j x y => snmFinalBit k_pv d_fin x.val
                  (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val (α_tamp j).val t (R0Of (tamper j y)).val)) := by
            refine snmDistError_congr_on_supp μX1 μY2 _ _ _ _ (fun x y _ hy => ?_) (fun j x y _ hy => ?_)
            · have hyeq := (condOnFun_support μY1 gTag τ_all y hτ_pos hy).1
              simp only [α_real, hyeq]
            · have hyeq := (condOnFun_support μY1 gTag τ_all y hτ_pos hy).1
              simp only [α_tamp, hyeq]
          rw [hcongr3]
          have hΔ0_le_n0 : Δ_0 ≤ n_0 := by
            have h1 : Δ_0 ≤ L_pv := by
              have ha : 10 * t + 11 ≤ 120 * (t + 4) := by omega
              dsimp only [Δ_0]; exact (Nat.mul_le_mul_right L_tag ha).trans hLpv_lo_t
            have h2 : L_pv ≤ n_0 := Nat.le_mul_of_pos_left L_pv (by
              have := mBase_le_roundMult c_m mBase hcm t; omega)
            omega
          obtain ⟨ν, hν_ent, hν_tvd⟩ := exists_minEntropy_of_excess (μY2.map R0Of) (2 ^ (n_0 - Δ_0))
            (Nat.one_le_pow _ 2 (by decide))
            (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
          have hν_Ctop : ∀ z : Fin (2 ^ n_0), ν.prob z ≤ C_top / ((2 ^ n_0 : ℕ) : ℝ) := by
            intro z
            refine (hν_ent z).trans (le_of_eq ?_)
            have hpow : ((2 ^ n_0 : ℕ) : ℝ) = ((2 ^ (n_0 - Δ_0) : ℕ) : ℝ) * C_top := by
              dsimp only [C_top]
              exact_mod_cast (show 2 ^ n_0 = 2 ^ (n_0 - Δ_0) * 2 ^ Δ_0 by
                rw [← pow_add, Nat.sub_add_cancel hΔ0_le_n0])
            have h1 : ((2 ^ (n_0 - Δ_0) : ℕ) : ℝ) ≠ 0 := by positivity
            have h2 : C_top ≠ 0 := by positivity
            rw [hpow]; field_simp [h1, h2]
          have hind := snm_rounds_induction t c_g c_m w d hcg hcm k_pv r_pv b_pv (10 * L_tag) d_fin L_tag
            mBase le_rfl hbpv_le h10Ltag_le hw_pv hw_fin hbpv_rate nmExt ε_nm (by positivity)
            hnm_all α_real α_tamp hα_diff K_min hKmin_pos δ hδ_pos hδ_le1 C_top hCtop_ge1 hchain_top
            t le_rfl μX1 μY2 K_start C_top (excess (μY2.map R0Of) (2 ^ (n_0 - Δ_0)))
            le_rfl hCtop_ge1 le_rfl (fun h0 => absurd h0 (by omega)) (excess_nonneg _ _)
            hμX1_ent R0Of (fun j y => R0Of (tamper j y)) (fun _ => ⟨0, by positivity⟩)
            (fun j hj => by omega) ⟨ν, hν_Ctop, hν_tvd⟩
          dsimp [errRound, errBase, ε_pv_max] at hind ⊢
          linarith
      calc
        ∑ τ_all, (μY1.map gTag).prob τ_all * snmDistError μX1 (condOnFun μY1 gTag τ_all) _ _
          ≤ ∑ τ_all, (μY1.map gTag).prob τ_all *
              ((if ∃ j : Fin t, (γ0.2 j, τ_all.2 j) = (γ0.1, τ_all.1) then (1 : ℝ) else 0) +
                errRound +
                2 * (8 : ℝ) ^ t * excess ((condOnFun μY1 gTag τ_all).map R0Of) (2 ^ (n_0 - Δ_0))) := by
            refine Finset.sum_le_sum (fun τ_all _ => ?_)
            by_cases hp : 0 < (μY1.map gTag).prob τ_all
            · exact mul_le_mul_of_nonneg_left (hEach_τ τ_all hp) hp.le
            · have h0 : (μY1.map gTag).prob τ_all = 0 := le_antisymm (not_lt.mp hp) ((μY1.map gTag).nonneg τ_all)
              rw [h0, zero_mul, zero_mul]
        _ = (∑ τ_all, (μY1.map gTag).prob τ_all *
              (if ∃ j : Fin t, (γ0.2 j, τ_all.2 j) = (γ0.1, τ_all.1) then (1 : ℝ) else 0)) +
            errRound +
            2 * (8 : ℝ) ^ t *
              ∑ τ_all, (μY1.map gTag).prob τ_all *
                excess ((condOnFun μY1 gTag τ_all).map R0Of) (2 ^ (n_0 - Δ_0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (μY1.map gTag).sum_eq_one, one_mul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun τ_all _ => by ring)
        _ = errRound +
            μY1.event (fun y => ∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) (z_all.2 j)) = (γ0.1, tagOf y z_all.1)) +
            2 * (8 : ℝ) ^ t *
              ∑ τ_all, (μY1.map gTag).prob τ_all *
                excess ((condOnFun μY1 gTag τ_all).map R0Of) (2 ^ (n_0 - Δ_0)) := by
            have hev_τ : (∑ τ_all, (μY1.map gTag).prob τ_all *
                (if ∃ j : Fin t, (γ0.2 j, τ_all.2 j) = (γ0.1, τ_all.1) then (1 : ℝ) else 0)) =
                μY1.event (fun y => ∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) (z_all.2 j)) = (γ0.1, tagOf y z_all.1)) := by
              simp only [FinDist.map, FinDist.event, Finset.sum_filter]
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [Finset.sum_eq_single (gTag y)]
              · rw [if_pos rfl]; dsimp only [gTag]; split_ifs <;> simp
              · intro τ_all _ hτ; rw [if_neg (Ne.symm hτ), zero_mul]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hev_τ]; ring
    have hcoll_sum : ∑ z_all, (μX0.map hZa).prob z_all *
        μY1.event (fun y => ∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) (z_all.2 j)) = (γ0.1, tagOf y z_all.1)) =
        (μX0.prod μY1).event (fun xy =>
          ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
            (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))) := by
      simp only [FinDist.map, FinDist.event, FinDist.prod, Finset.sum_filter]
      conv_rhs => rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_eq_single (hZa x)]
      · simp only [if_true]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hy : 0 < μY1.prob y
        · have hyeq := (condOnFun_support μY0 gY0 γ0 y hγ0_pos hy).1
          have h1 : Y0Of y = γ0.1 := congrArg Prod.fst hyeq
          have h2 : ∀ j, Y0Of (tamper j y) = γ0.2 j := fun j => congrFun (congrArg Prod.snd hyeq) j
          have hiff : (∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) ((hZa x).2 j)) = (γ0.1, tagOf y (hZa x).1)) ↔
              (∃ j : Fin t, (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y)))) =
                (Y0Of y, tagOf y (ZaOf x (Y0Of y)))) := by
            simp only [hZa, h1, h2]
          by_cases hP : ∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) ((hZa x).2 j)) = (γ0.1, tagOf y (hZa x).1)
          · rw [if_pos hP, if_pos (hiff.mp hP)]
          · rw [if_neg hP, if_neg (fun h => hP (hiff.mpr h)), mul_zero]
        · have hy0 : μY1.prob y = 0 := le_antisymm (not_lt.mp hy) (μY1.nonneg y)
          simp [hy0]
      · intro z_all _ hz; exact Finset.sum_eq_zero (fun y _ => by rw [if_neg (Ne.symm hz), zero_mul])
      · intro hm; exact absurd (Finset.mem_univ _) hm
    calc
      snmDistError μX0 μY1 _ _
        ≤ ∑ z_all, (μX0.map hZa).prob z_all * snmDistError (condOnFun μX0 hZa z_all) μY1 _ _ := hcondX
      _ = (∑ z_all ∈ BadZ, (μX0.map hZa).prob z_all * snmDistError (condOnFun μX0 hZa z_all) μY1 _ _) +
          (∑ z_all ∈ GoodZ, (μX0.map hZa).prob z_all * snmDistError (condOnFun μX0 hZa z_all) μY1 _ _) := by
          rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
      _ ≤ (∑ z_all ∈ BadZ, (μX0.map hZa).prob z_all * 1) +
          (∑ z_all ∈ GoodZ, (μX0.map hZa).prob z_all *
            (errRound +
              μY1.event (fun y => ∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) (z_all.2 j)) = (γ0.1, tagOf y z_all.1)) +
              2 * (8 : ℝ) ^ t *
                ∑ τ_all, (μY1.map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                  excess ((condOnFun μY1 (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                    (2 ^ (n_0 - Δ_0)))) := by
          refine add_le_add (Finset.sum_le_sum (fun z _ =>
            mul_le_mul_of_nonneg_left (snmDistError_le_one _ _ _ _) ((μX0.map hZa).nonneg z)))
            (Finset.sum_le_sum (fun z hz => ?_))
          by_cases hp : 0 < (μX0.map hZa).prob z
          · exact mul_le_mul_of_nonneg_left (hGoodZ_each z hz hp) hp.le
          · have h0 : (μX0.map hZa).prob z = 0 := le_antisymm (not_lt.mp hp) ((μX0.map hZa).nonneg z)
            rw [h0, zero_mul, zero_mul]
      _ ≤ δ + (errRound +
            (μX0.prod μY1).event (fun xy =>
              ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
                (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))) +
            2 * (8 : ℝ) ^ t *
              ∑ z_all, (μX0.map hZa).prob z_all *
                ∑ τ_all, (μY1.map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                  excess ((condOnFun μY1 (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                    (2 ^ (n_0 - Δ_0))) := by
          refine add_le_add (by simpa only [mul_one] using hBadZ_mass) ?_
          have hsub_all : ∑ z_all ∈ GoodZ, (μX0.map hZa).prob z_all *
              (errRound +
                μY1.event (fun y => ∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) (z_all.2 j)) = (γ0.1, tagOf y z_all.1)) +
                2 * (8 : ℝ) ^ t *
                  ∑ τ_all, (μY1.map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                    excess ((condOnFun μY1 (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                      (2 ^ (n_0 - Δ_0))) ≤
              ∑ z_all, (μX0.map hZa).prob z_all *
                (errRound +
                  μY1.event (fun y => ∃ j : Fin t, (γ0.2 j, tagOf (tamper j y) (z_all.2 j)) = (γ0.1, tagOf y z_all.1)) +
                  2 * (8 : ℝ) ^ t *
                    ∑ τ_all, (μY1.map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                      excess ((condOnFun μY1 (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                        (2 ^ (n_0 - Δ_0))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ =>
              mul_nonneg ((μX0.map hZa).nonneg z) (add_nonneg (add_nonneg herrRound_nn
                (Finset.sum_nonneg (fun _ _ => μY1.nonneg _)))
                (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => mul_nonneg ((μY1.map _).nonneg _) (excess_nonneg _ _))))))
          refine hsub_all.trans (le_of_eq ?_)
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (μX0.map hZa).sum_eq_one, one_mul, hcoll_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z_all _ => by ring)
      _ = _ := by ring
  have hR0_unif : ∀ r : Fin (2 ^ n_0), (μY0.map R0Of).prob r ≤ 1 / ((2 ^ n_0 : ℕ) : ℝ) := by
    intro r
    let topY : Fin (2 ^ d) → Fin (2 ^ (d - 3 * L_a)) := fun y =>
      ⟨y.val / 2 ^ (3 * L_a), by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel h3La_le_d]; exact y.isLt⟩
    let lowN0 : Fin (2 ^ (d - 3 * L_a)) → Fin (2 ^ n_0) := fun u =>
      ⟨u.val % 2 ^ n_0, Nat.mod_lt _ (by positivity)⟩
    have hprob_eq : (μY0.map R0Of).prob r = ((μY0.map topY).map lowN0).prob r := by
      simp only [FinDist.map, Finset.sum_filter]
      trans (∑ y : Fin (2 ^ d), ∑ u : Fin (2 ^ (d - 3 * L_a)),
          if topY y = u then (if lowN0 u = r then μY0.prob y else 0) else 0)
      · refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_eq_single (topY y)]
        · simp [R0Of, topY, lowN0]
        · intro u _ hu; exact if_neg (Ne.symm hu)
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hu : lowN0 u = r <;> simp [hu]
    rw [hprob_eq]
    have htop_le : ∀ u : Fin (2 ^ (d - 3 * L_a)), (μY0.map topY).prob u ≤ 1 / ((2 ^ (d - 3 * L_a) : ℕ) : ℝ) := by
      intro u
      have hsub : d - (d - 3 * L_a) = 3 * L_a := Nat.sub_sub_self h3La_le_d
      have hdiv := map_div_prob_le (n := d) (m := d - 3 * L_a) (Nat.sub_le _ _) μY0 1 (by norm_num)
        (fun a => by simp [μY0, FinDist.univUniform]) u
      have hfeq : (μY0.map topY).prob u = (μY0.map (fun a : Fin (2 ^ d) =>
          (⟨a.val / 2 ^ (d - (d - 3 * L_a)), by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' (Nat.sub_le _ _)]
            exact a.isLt⟩ : Fin (2 ^ (d - 3 * L_a))))).prob u := by
        simp only [FinDist.map, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have heq : topY a = (⟨a.val / 2 ^ (d - (d - 3 * L_a)), by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' (Nat.sub_le _ _)]
            exact a.isLt⟩ : Fin (2 ^ (d - 3 * L_a))) := by
          apply Fin.ext; dsimp [topY]; rw [hsub]
        rw [heq]
      rw [hfeq]; exact hdiv
    exact map_mod_prob_le (by omega) (μY0.map topY) 1 (by norm_num) htop_le r
  have hY_excess_bound :
      ∑ γ0 : Fin (2 ^ (3 * L_a)) × (Fin t → Fin (2 ^ (3 * L_a))),
        (μY0.map gY0).prob γ0 *
          ∑ z_all : Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)),
            (μX0.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all *
              ∑ τ_all : Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)),
                ((condOnFun μY0 gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                  excess ((condOnFun (condOnFun μY0 gY0 γ0)
                    (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                    (2 ^ (n_0 - Δ_0))
      ≤ δ := by
    have hcard_Γ : ((2 ^ (n_0 - Δ_0) : ℕ) : ℝ) * ((2 ^ L_tag : ℕ) : ℝ) *
        (Fintype.card ((Fin (2 ^ (3 * L_a)) × (Fin t → Fin (2 ^ (3 * L_a)))) ×
          (Fin (2 ^ L_tag) × (Fin t → Fin (2 ^ L_tag)))) : ℝ) * 1 ≤
        (Fintype.card (Fin (2 ^ n_0)) : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      have hΔ0_le_n0 : Δ_0 ≤ n_0 := by
        have h1 : Δ_0 ≤ L_pv := by
          have ha : 10 * t + 11 ≤ 120 * (t + 4) := by omega
          dsimp only [Δ_0]; exact (Nat.mul_le_mul_right L_tag ha).trans hLpv_lo_t
        have h2 : L_pv ≤ n_0 := Nat.le_mul_of_pos_left L_pv (by
          have := mBase_le_roundMult c_m mBase hcm t; omega)
        omega
      have hnat : 2 ^ (n_0 - Δ_0) * 2 ^ L_tag * ((2 ^ (3 * L_a) * (2 ^ (3 * L_a)) ^ t) * (2 ^ L_tag * (2 ^ L_tag) ^ t)) =
          2 ^ n_0 := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        have h3La : 3 * L_a = 9 * L_tag := by rw [hLa_eq]; ring
        have heq : L_tag + (3 * L_a + 3 * L_a * t + (L_tag + L_tag * t)) = Δ_0 := by
          rw [h3La]; dsimp [Δ_0]; ring
        omega
      have hcast : ((2 ^ (n_0 - Δ_0) * 2 ^ L_tag * ((2 ^ (3 * L_a) * (2 ^ (3 * L_a)) ^ t) * (2 ^ L_tag * (2 ^ L_tag) ^ t)) : ℕ) : ℝ) ≤
          ((2 ^ n_0 : ℕ) : ℝ) := by exact_mod_cast hnat.le
      simpa only [Nat.cast_mul, mul_one] using hcast
    exact double_cond_excess_le μX0 μY0 Y0Of ZaOf tagOf tamper R0Of (2 ^ (n_0 - Δ_0)) L_tag
      (Nat.one_le_pow _ 2 (by decide))
      (fun r => by simpa [Fintype.card_fin] using hR0_unif r)
      hcard_Γ
  have hcoll_avg :
      ∑ γ0 : Fin (2 ^ (3 * L_a)) × (Fin t → Fin (2 ^ (3 * L_a))),
        (μY0.map gY0).prob γ0 *
          (μX0.prod (condOnFun μY0 gY0 γ0)).event (fun xy =>
            ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
              (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))) ≤
      (t : ℝ) * (Real.sqrt ((2 : ℝ) ^ L_tag * (1 / (A.card : ℝ) + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
        (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) := by
    have hsum_eq :
        (∑ γ0, (μY0.map gY0).prob γ0 *
          (μX0.prod (condOnFun μY0 gY0 γ0)).event (fun xy =>
            ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
              (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2))))) =
        (μX0.prod μY0).event (fun xy =>
          ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
            (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))) := by
      simp only [FinDist.event, FinDist.prod, Finset.sum_filter]
      have hrew : ∀ γ0, (μY0.map gY0).prob γ0 *
          ∑ x : Fin (2 ^ w), ∑ y : Fin (2 ^ d),
            (if ∃ j : Fin t, (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y)))) =
                (Y0Of y, tagOf y (ZaOf x (Y0Of y)))
            then μX0.prob x * (condOnFun μY0 gY0 γ0).prob y else 0) =
          ∑ x : Fin (2 ^ w), ∑ y : Fin (2 ^ d),
            if gY0 y = γ0 then
              (if ∃ j : Fin t, (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y)))) =
                  (Y0Of y, tagOf y (ZaOf x (Y0Of y)))
              then μX0.prob x * μY0.prob y else 0)
            else 0 := by
        intro γ0
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hP : ∃ j : Fin t, (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y)))) =
            (Y0Of y, tagOf y (ZaOf x (Y0Of y)))
        · rw [if_pos hP, show (μY0.map gY0).prob γ0 * (μX0.prob x * (condOnFun μY0 gY0 γ0).prob y) =
              μX0.prob x * ((μY0.map gY0).prob γ0 * (condOnFun μY0 gY0 γ0).prob y) by ring, condOnFun_mul]
          by_cases hg : gY0 y = γ0
          · rw [if_pos hg, if_pos hg, if_pos hP]
          · rw [if_neg hg, if_neg hg, mul_zero]
        · rw [if_neg hP, mul_zero]; split_ifs <;> rfl
      have hlhs : (∑ γ0, (μY0.map gY0).prob γ0 *
          ∑ xy : Fin (2 ^ w) × Fin (2 ^ d),
            if ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
                (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))
            then μX0.prob xy.1 * (condOnFun μY0 gY0 γ0).prob xy.2 else 0) =
          ∑ γ0, ∑ x : Fin (2 ^ w), ∑ y : Fin (2 ^ d),
            if gY0 y = γ0 then
              (if ∃ j : Fin t, (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y)))) =
                  (Y0Of y, tagOf y (ZaOf x (Y0Of y)))
              then μX0.prob x * μY0.prob y else 0)
            else 0 := by
        refine Finset.sum_congr rfl (fun γ0 _ => ?_)
        rw [Fintype.sum_prod_type]
        exact hrew γ0
      rw [hlhs]
      conv_rhs => rw [Fintype.sum_prod_type]
      trans (∑ x, ∑ γ0, ∑ y,
          if gY0 y = γ0 then
            (if ∃ j : Fin t, (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y)))) =
                (Y0Of y, tagOf y (ZaOf x (Y0Of y)))
            then μX0.prob x * μY0.prob y else 0)
          else 0)
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_eq_single (gY0 y)]
        · simp
        · intro γ0 _ hγ; exact if_neg (Ne.symm hγ)
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_eq]
    have hμX0_ent : ∀ x : Fin (2 ^ w), μX0.prob x ≤ 1 / (A.card : ℝ) := by
      intro x; simp only [μX0, FinDist.uniform, hAFin_card]; split_ifs
      · exact le_rfl
      · positivity
    exact snm_advice_collision k_tag d_x d_y hw_dx hd_dy h3La_le_d μX0 (A.card : ℝ)
      (Nat.cast_pos.mpr hA_ne.card_pos) hμX0_ent tamper htamper
  have htot_err :
      snmDistError μX0 μY0
        (fun x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
            (αPack (Y0Of y, tagOf y (ZaOf x (Y0Of y)))).val t (R0Of y).val))
        (fun j x y => snmFinalBit k_pv d_fin x.val
          (snmIter nmExt c_m mBase k_pv r_pv b_pv (10 * L_tag) x.val
            (αPack (Y0Of (tamper j y), tagOf (tamper j y) (ZaOf x (Y0Of (tamper j y))))).val t
            (R0Of (tamper j y)).val))
      ≤ δ + errRound +
        (t : ℝ) * (Real.sqrt ((2 : ℝ) ^ L_tag * (1 / (A.card : ℝ) + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
          (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) +
        2 * (8 : ℝ) ^ t * δ := by
    rw [snmDistError_condY μX0 μY0 _ _ gY0]
    calc
      ∑ γ0, (μY0.map gY0).prob γ0 * snmDistError μX0 (condOnFun μY0 gY0 γ0) _ _
        ≤ ∑ γ0, (μY0.map gY0).prob γ0 *
            (δ + errRound +
              (μX0.prod (condOnFun μY0 gY0 γ0)).event (fun xy =>
                ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
                  (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))) +
              2 * (8 : ℝ) ^ t *
                ∑ z_all, (μX0.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all *
                  ∑ τ_all, ((condOnFun μY0 gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                    excess ((condOnFun (condOnFun μY0 gY0 γ0)
                      (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                      (2 ^ (n_0 - Δ_0))) := by
          refine Finset.sum_le_sum (fun γ0 _ => ?_)
          by_cases hγ0 : 0 < (μY0.map gY0).prob γ0
          · exact mul_le_mul_of_nonneg_left (hEach_γ0 γ0 hγ0) hγ0.le
          · have h0 : (μY0.map gY0).prob γ0 = 0 := le_antisymm (not_lt.mp hγ0) ((μY0.map gY0).nonneg γ0)
            rw [h0, zero_mul, zero_mul]
      _ = (δ + errRound) +
          (∑ γ0, (μY0.map gY0).prob γ0 *
            (μX0.prod (condOnFun μY0 gY0 γ0)).event (fun xy =>
              ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
                (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2))))) +
          2 * (8 : ℝ) ^ t *
            (∑ γ0, (μY0.map gY0).prob γ0 *
              ∑ z_all, (μX0.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all *
                ∑ τ_all, ((condOnFun μY0 gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                  excess ((condOnFun (condOnFun μY0 gY0 γ0)
                    (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                    (2 ^ (n_0 - Δ_0))) := by
          have hterm : ∀ γ0, (μY0.map gY0).prob γ0 *
              (δ + errRound +
                (μX0.prod (condOnFun μY0 gY0 γ0)).event (fun xy =>
                  ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
                    (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))) +
                2 * (8 : ℝ) ^ t *
                  ∑ z_all, (μX0.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all *
                    ∑ τ_all, ((condOnFun μY0 gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                      excess ((condOnFun (condOnFun μY0 gY0 γ0)
                        (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                        (2 ^ (n_0 - Δ_0))) =
              (μY0.map gY0).prob γ0 * (δ + errRound) +
              (μY0.map gY0).prob γ0 *
                (μX0.prod (condOnFun μY0 gY0 γ0)).event (fun xy =>
                  ∃ j : Fin t, (Y0Of (tamper j xy.2), tagOf (tamper j xy.2) (ZaOf xy.1 (Y0Of (tamper j xy.2)))) =
                    (Y0Of xy.2, tagOf xy.2 (ZaOf xy.1 (Y0Of xy.2)))) +
              (2 * (8 : ℝ) ^ t) * ((μY0.map gY0).prob γ0 *
                ∑ z_all, (μX0.map (fun x => (ZaOf x γ0.1, fun j => ZaOf x (γ0.2 j)))).prob z_all *
                  ∑ τ_all, ((condOnFun μY0 gY0 γ0).map (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j)))).prob τ_all *
                    excess ((condOnFun (condOnFun μY0 gY0 γ0)
                      (fun y => (tagOf y z_all.1, fun j => tagOf (tamper j y) (z_all.2 j))) τ_all).map R0Of)
                      (2 ^ (n_0 - Δ_0))) := fun γ0 => by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            (μY0.map gY0).sum_eq_one, one_mul]
      _ ≤ _ := by
          have h28 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ t := by positivity
          have h1 := mul_le_mul_of_nonneg_left hY_excess_bound h28
          linarith
  have h2Ltag_ge : ((w ^ (c + 2) : ℕ) : ℝ) ≤ ((2 ^ L_tag : ℕ) : ℝ) := by
    have hw_le_2L0 : w ≤ 2 ^ L₀ := Nat.le_pow_clog (by decide) w
    have hnat : w ^ (c + 2) ≤ 2 ^ L_tag := by
      calc
        w ^ (c + 2) ≤ (2 ^ L₀) ^ (c + 2) := Nat.pow_le_pow_left hw_le_2L0 (c + 2)
        _ = 2 ^ (L₀ * (c + 2)) := (pow_mul 2 L₀ (c + 2)).symm
        _ ≤ 2 ^ L_tag := Nat.pow_le_pow_right (by decide) (by
          have : L₀ * (c + 2) ≤ 16 * (c + 2) * L₀ := by
            have ha : L₀ * (c + 2) = 1 * (c + 2) * L₀ := by ring
            rw [ha]; exact Nat.mul_le_mul_right L₀ (Nat.mul_le_mul_right (c + 2) (by omega))
          omega)
    exact_mod_cast hnat
  have h2Ltag_pos : (0 : ℝ) < ((2 ^ L_tag : ℕ) : ℝ) := by positivity
  have h1_nm : ε_nm ≤ (1 : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
    dsimp [ε_nm]
    exact one_div_le_one_div_of_le h2Ltag_pos
      (by exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega : L_tag ≤ 8 * L_tag)))
  have h2_Cpv : C_top * ε_pv_max ≤ ((4 * M_max + 2 : ℕ) : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
    dsimp [C_top, ε_pv_max]
    rw [mul_add]
    have hp1 : ((2 ^ Δ_0 : ℕ) : ℝ) * (((2 ^ (M_max * b_pv) : ℕ) : ℝ) / (K_min : ℝ)) ≤
        (1 : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h2Ltag_pos, one_mul]
      have hexp : Δ_0 + M_max * b_pv + L_tag ≤ M_max * L_pv + Δ_0 + 2 * L_tag := by
        have : M_max * b_pv ≤ M_max * L_pv := Nat.mul_le_mul_left M_max hbpv_le
        omega
      exact_mod_cast (show 2 ^ Δ_0 * 2 ^ (M_max * b_pv) * 2 ^ L_tag ≤ K_min by
        dsimp [K_min]; rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp)
    have hp2 : ((2 ^ Δ_0 : ℕ) : ℝ) * (((1 + M_max * (2 ^ b_pv - 1) * 3 ^ r_pv : ℕ) : ℝ) / ((2 ^ L_pv : ℕ) : ℝ)) ≤
        ((4 * M_max + 1 : ℕ) : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h2Ltag_pos]
      have h3r_le_4w : 3 ^ r_pv ≤ 4 * w := by
        have hL1 : 1 ≤ L_pv := bfWidth_pos k_pv
        have h1 : 3 ^ r_pv * 1 ≤ 3 ^ r_pv * L_pv := Nat.mul_le_mul_left _ hL1
        have hbad := hbad2_f
        unfold snmBad2 at hbad
        simp only [decide_eq_false_iff_not, not_lt, hL0_eq] at hbad
        dsimp only [r_pv, L_pv, k_pv] at h1 ⊢
        omega
      have h1 : 1 + M_max * (2 ^ b_pv - 1) * 3 ^ r_pv ≤ (4 * M_max + 1) * w * 2 ^ b_pv := by
        have h2b : 1 ≤ 2 ^ b_pv := Nat.one_le_pow b_pv 2 (by decide)
        have hsub : 2 ^ b_pv - 1 ≤ 2 ^ b_pv := Nat.sub_le _ _
        have hm1 : M_max * (2 ^ b_pv - 1) * 3 ^ r_pv ≤ M_max * 2 ^ b_pv * (4 * w) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left M_max hsub) h3r_le_4w
        have hm2 : 1 ≤ 1 * w * 2 ^ b_pv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h2b
        have hrew : (4 * M_max + 1) * w * 2 ^ b_pv = M_max * 2 ^ b_pv * (4 * w) + 1 * w * 2 ^ b_pv := by ring
        omega
      have hpow_le : 2 ^ Δ_0 * 2 ^ b_pv * 2 ^ L_tag ≤ 2 ^ L_pv := by
        rw [← pow_add, ← pow_add]
        refine Nat.pow_le_pow_right (by decide) ?_
        have hle_Lpv : (10 * t + 13) * L_tag ≤ L_pv := by
          have ha : 10 * t + 13 ≤ 120 * (t + 4) := by omega
          exact (Nat.mul_le_mul_right L_tag ha).trans hLpv_lo_t
        have hlin : (10 * t + 11) * L_tag + L_tag ≤ (10 * t + 13) * L_tag := by
          have h1 : 10 * t + 11 + 1 ≤ 10 * t + 13 := by omega
          calc
            (10 * t + 11) * L_tag + L_tag = (10 * t + 11 + 1) * L_tag := by ring
            _ ≤ (10 * t + 13) * L_tag := Nat.mul_le_mul_right L_tag h1
        dsimp only [b_pv, snmBpv, Δ_0, L_pv, k_pv, L_tag, k_tag] at hle_Lpv hlin ⊢
        omega
      have hnat : 2 ^ Δ_0 * (1 + M_max * (2 ^ b_pv - 1) * 3 ^ r_pv) * 2 ^ L_tag ≤
          (4 * M_max + 1) * w * 2 ^ L_pv := by
        calc
          2 ^ Δ_0 * (1 + M_max * (2 ^ b_pv - 1) * 3 ^ r_pv) * 2 ^ L_tag
            ≤ 2 ^ Δ_0 * ((4 * M_max + 1) * w * 2 ^ b_pv) * 2 ^ L_tag :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
          _ = (4 * M_max + 1) * w * (2 ^ Δ_0 * 2 ^ b_pv * 2 ^ L_tag) := by ring
          _ ≤ (4 * M_max + 1) * w * 2 ^ L_pv := Nat.mul_le_mul_left _ hpow_le
      exact_mod_cast hnat
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
    have hsum : (1 : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) + ((4 * M_max + 1 : ℕ) : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) ≤
        ((4 * M_max + 2 : ℕ) : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ h2Ltag_pos.le
      push_cast; nlinarith only [hw1]
    linarith
  have h3_base : errBase ≤ (3 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
    dsimp [errBase]
    have hsqrt_le : Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * (K_min : ℝ))) + (d_fin : ℝ) / (2 : ℝ) ^ L_pv)) ≤
        (2 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hterm1 : ((2 ^ t : ℕ) : ℝ) / (δ * (K_min : ℝ)) ≤ (1 : ℝ) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by
        dsimp [δ]
        rw [one_div_mul_eq_div, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hexp : t + L_tag + 2 * L_tag ≤ M_max * L_pv + Δ_0 + 2 * L_tag := by
          have ht_le_Δ : t ≤ Δ_0 := by
            have hL1 : 1 ≤ L_tag := bfWidth_pos k_tag
            have h1 : t ≤ 10 * t + 11 := by omega
            have h2 : (10 * t + 11) * 1 ≤ (10 * t + 11) * L_tag := Nat.mul_le_mul_left _ hL1
            dsimp only [Δ_0]; omega
          have h1 : L_tag ≤ L_pv := by omega
          have h2 : L_pv ≤ M_max * L_pv := Nat.le_mul_of_pos_left L_pv (by
            have := mBase_le_roundMult c_m mBase hcm t
            have hM : roundMult c_m mBase t ≤ c_m * roundMult c_m mBase t := Nat.le_mul_of_pos_left _ (by omega)
            dsimp only [M_max, M_0]; omega)
          omega
        exact_mod_cast (show 2 ^ t * 2 ^ L_tag * 2 ^ (2 * L_tag) ≤ K_min by
          dsimp [K_min]; rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp)
      have hterm2 : (d_fin : ℝ) / (2 : ℝ) ^ L_pv ≤ (w : ℝ) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by
        have hd_le_w : (d_fin : ℝ) ≤ (w : ℝ) := by exact_mod_cast (Nat.div_le_self w L_pv)
        have hpow : ((2 ^ (2 * L_tag) : ℕ) : ℝ) ≤ (2 : ℝ) ^ L_pv := by
          have h1 : 2 ^ (2 * L_tag) ≤ 2 ^ L_pv := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : ((2 ^ (2 * L_tag) : ℕ) : ℝ) ≤ ((2 ^ L_pv : ℕ) : ℝ) := by exact_mod_cast h1
          simpa using h2
        calc
          (d_fin : ℝ) / (2 : ℝ) ^ L_pv ≤ (w : ℝ) / (2 : ℝ) ^ L_pv := div_le_div_of_nonneg_right hd_le_w (by positivity)
          _ ≤ (w : ℝ) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      have hsq : ((2 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) ^ 2 =
          (4 * (w : ℝ) * (w : ℝ)) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by
        rw [div_pow]
        have hpow2 : (((2 ^ L_tag : ℕ) : ℝ) ^ 2) = ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by
          exact_mod_cast (show (2 ^ L_tag) ^ 2 = 2 ^ (2 * L_tag) by rw [← pow_mul, mul_comm])
        rw [hpow2]; ring
      rw [hsq]
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
      have hnum : 2 * ((1 : ℝ) + (w : ℝ)) ≤ 4 * (w : ℝ) * (w : ℝ) := by nlinarith only [hw1]
      calc
        2 * ((((2 ^ t : ℕ) : ℝ) / (δ * (K_min : ℝ))) + (d_fin : ℝ) / (2 : ℝ) ^ L_pv)
          ≤ 2 * ((1 : ℝ) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) + (w : ℝ) / ((2 ^ (2 * L_tag) : ℕ) : ℝ)) := by linarith
        _ = (2 * (1 + (w : ℝ))) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by ring
        _ ≤ (4 * (w : ℝ) * (w : ℝ)) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
    have hδ_le : δ ≤ (1 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
      dsimp only [δ]; exact div_le_div_of_nonneg_right (by linarith) h2Ltag_pos.le
    calc
      δ + Real.sqrt (2 * ((((2 ^ t : ℕ) : ℝ) / (δ * (K_min : ℝ))) + (d_fin : ℝ) / (2 : ℝ) ^ L_pv))
        ≤ (1 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) + (2 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) :=
          add_le_add hδ_le hsqrt_le
      _ = (3 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by ring
  have h4_adv :
      Real.sqrt ((2 : ℝ) ^ L_tag * (1 / (A.card : ℝ) + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
        (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) ≤
      (6 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ L_tag * (1 / (A.card : ℝ) + (d_x : ℝ) / (2 : ℝ) ^ L_a)) ≤
        (2 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hA_ge : ((2 ^ (3 * L_tag) : ℕ) : ℝ) ≤ (A.card : ℝ) := by
        have h1 : 2 ^ (3 * L_tag) ≤ K_min := by
          dsimp only [K_min]
          refine Nat.pow_le_pow_right (by decide) ?_
          have : L_tag ≤ Δ_0 := by
            have : 1 ≤ 10 * t + 11 := by omega
            dsimp only [Δ_0]; exact Nat.le_mul_of_pos_left L_tag this
          omega
        have h2 : (K_min : ℝ) ≤ (A.card : ℝ) := by
          have hstep1 : 1 ≤ stepFactor := by
            dsimp only [stepFactor, δ]; rw [one_div, div_inv_eq_mul]
            exact_mod_cast (Nat.mul_pos (Nat.pow_pos (Nat.one_le_pow _ 2 (by decide))) (Nat.one_le_pow _ 2 (by decide)))
          have h2a : (1 : ℝ) ≤ ((2 ^ ((t + 2) * L_tag) : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow _ 2 (by decide))
          have h2b : (1 : ℝ) ≤ stepFactor ^ t := one_le_pow₀ hstep1
          have hKm_nn : (0 : ℝ) ≤ (K_min : ℝ) := by positivity
          calc
            (K_min : ℝ) = 1 * ((K_min : ℝ) * 1) := by ring
            _ ≤ ((2 ^ ((t + 2) * L_tag) : ℕ) : ℝ) * ((K_min : ℝ) * stepFactor ^ t) :=
                mul_le_mul h2a (mul_le_mul_of_nonneg_left h2b hKm_nn) (by positivity) (by positivity)
            _ ≤ (A.card : ℝ) := hK_init_le_A
        exact le_trans (by exact_mod_cast h1) h2
      have h1 : 1 / (A.card : ℝ) ≤ (1 : ℝ) / ((2 ^ (3 * L_tag) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hA_ge
      have h2 : (d_x : ℝ) / (2 : ℝ) ^ L_a ≤ (w : ℝ) / ((2 ^ (3 * L_tag) : ℕ) : ℝ) := by
        rw [hLa_eq]
        have hdx_le : (d_x : ℝ) ≤ (w : ℝ) := by exact_mod_cast (Nat.div_le_self w L_a)
        have heq : (2 : ℝ) ^ (3 * L_tag) = ((2 ^ (3 * L_tag) : ℕ) : ℝ) := by push_cast; rfl
        rw [heq]; exact div_le_div_of_nonneg_right hdx_le (by positivity)
      have hsq : ((2 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) ^ 2 =
          (4 * (w : ℝ) * (w : ℝ)) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by
        rw [div_pow]
        have hpow2 : (((2 ^ L_tag : ℕ) : ℝ) ^ 2) = ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by
          exact_mod_cast (show (2 ^ L_tag) ^ 2 = 2 ^ (2 * L_tag) by rw [← pow_mul, mul_comm])
        rw [hpow2]; ring
      rw [hsq]
      have hpow3 : ((2 ^ (3 * L_tag) : ℕ) : ℝ) = ((2 ^ L_tag : ℕ) : ℝ) * ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ (3 * L_tag) = 2 ^ L_tag * 2 ^ (2 * L_tag) by rw [← pow_add]; congr 1; ring)
      have h2Lt : (2 : ℝ) ^ L_tag = ((2 ^ L_tag : ℕ) : ℝ) := by push_cast; rfl
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
      calc
        (2 : ℝ) ^ L_tag * (1 / (A.card : ℝ) + (d_x : ℝ) / (2 : ℝ) ^ L_a)
          ≤ ((2 ^ L_tag : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (3 * L_tag) : ℕ) : ℝ) + (w : ℝ) / ((2 ^ (3 * L_tag) : ℕ) : ℝ)) := by
            rw [h2Lt]; exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) h2Ltag_pos.le
        _ = (1 + (w : ℝ)) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) := by
            rw [hpow3]
            have hA : ((2 ^ L_tag : ℕ) : ℝ) ≠ 0 := by positivity
            have hB : ((2 ^ (2 * L_tag) : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hA, hB]
        _ ≤ (4 * (w : ℝ) * (w : ℝ)) / ((2 ^ (2 * L_tag) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith only [hw1]) (by positivity)
    have hdy_le_4w : (d_y : ℝ) ≤ 4 * (w : ℝ) := by
      have h1 : d_y ≤ d := Nat.div_le_self d L_tag
      have h2 : d ≤ 4 * w := by
        have hbad := hbad2_f; unfold snmBad2 at hbad
        simp only [decide_eq_false_iff_not, not_lt, hL0_eq] at hbad; dsimp only [d, C]; omega
      exact_mod_cast (h1.trans h2)
    have hdy_div : (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) ≤ 4 * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hdy_le_4w h2Ltag_pos.le
    calc
      Real.sqrt ((2 : ℝ) ^ L_tag * (1 / (A.card : ℝ) + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
          (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)
        ≤ (2 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) + 4 * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) :=
          add_le_add hsqrt_le hdy_div
      _ = (6 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by ring
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hδ_le_w : δ ≤ (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) := by
    dsimp [δ]; exact div_le_div_of_nonneg_right hw1 h2Ltag_pos.le
  have h1_nm_w : ε_nm ≤ (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) :=
    h1_nm.trans (div_le_div_of_nonneg_right hw1 h2Ltag_pos.le)
  have h2_2L : 2 / ((2 ^ L_tag : ℕ) : ℝ) ≤ 2 * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) h2Ltag_pos.le
  have herrRound_le : errRound ≤
      (3 + (t : ℝ) * (1 + 2 * (8 : ℝ) ^ t * (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ)))) *
        ((w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) := by
    dsimp only [errRound]
    set F : ℝ := (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)
    have h2_2L' : 2 / ((2 ^ L_tag : ℕ) : ℝ) ≤ 2 * F := by
      have : 2 * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) = 2 * F := by dsimp only [F]; ring
      linarith
    have h2_Cpv' : C_top * ε_pv_max ≤ ((4 * M_max + 2 : ℕ) : ℝ) * F := by
      have : ((4 * M_max + 2 : ℕ) : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) = ((4 * M_max + 2 : ℕ) : ℝ) * F := by
        dsimp only [F]; ring
      linarith
    have h3_base' : errBase ≤ 3 * F := by
      have : (3 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) = 3 * F := by dsimp only [F]; ring
      linarith
    have hinner : ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ L_tag : ℕ) : ℝ) ≤
        (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ)) * F := by
      have hC := mul_le_mul_of_nonneg_left h2_Cpv' (by norm_num : (0 : ℝ) ≤ 4)
      have hrew : (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ)) * F = F + 4 * (((4 * M_max + 2 : ℕ) : ℝ) * F) + 2 * F := by ring
      linarith
    have hstep := mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ 2 * (8 : ℝ) ^ t by positivity)
    have ht_inner : δ + 2 * (8 : ℝ) ^ t * (ε_nm + 4 * C_top * ε_pv_max + 2 / ((2 ^ L_tag : ℕ) : ℝ)) ≤
        (1 + 2 * (8 : ℝ) ^ t * (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ))) * F := by
      have hrew : (1 + 2 * (8 : ℝ) ^ t * (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ))) * F =
          F + 2 * (8 : ℝ) ^ t * ((3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ)) * F) := by ring
      linarith
    have ht_mul := mul_le_mul_of_nonneg_left ht_inner (Nat.cast_nonneg t)
    have hrew2 : (3 + (t : ℝ) * (1 + 2 * (8 : ℝ) ^ t * (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ)))) * F =
        3 * F + (t : ℝ) * ((1 + 2 * (8 : ℝ) ^ t * (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ))) * F) := by ring
    linarith
  have hsum_ErrConst :
      δ + errRound +
        (t : ℝ) * (Real.sqrt ((2 : ℝ) ^ L_tag * (1 / (A.card : ℝ) + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
          (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) +
        2 * (8 : ℝ) ^ t * δ ≤
      (ErrConst : ℝ) * ((w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) := by
    set F : ℝ := (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)
    have h4_adv' : Real.sqrt ((2 : ℝ) ^ L_tag * (1 / (A.card : ℝ) + (d_x : ℝ) / (2 : ℝ) ^ L_a)) +
        (d_y : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) ≤ 6 * F := by
      have : (6 : ℝ) * (w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ) = 6 * F := by dsimp only [F]; ring
      linarith
    have hadv_t := mul_le_mul_of_nonneg_left h4_adv' (Nat.cast_nonneg t)
    have h28_δ := mul_le_mul_of_nonneg_left hδ_le_w (show (0 : ℝ) ≤ 2 * (8 : ℝ) ^ t by positivity)
    have hcoef_le : (1 + (3 + (t : ℝ) * (1 + 2 * (8 : ℝ) ^ t * (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ)))) +
        6 * (t : ℝ) + 2 * (8 : ℝ) ^ t) ≤ (ErrConst : ℝ) := by
      dsimp only [ErrConst]
      push_cast
      have h8ge : (1 : ℝ) ≤ (8 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      have hMnn : (0 : ℝ) ≤ (M_max : ℝ) := by positivity
      have htnn : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have h8nn : (0 : ℝ) ≤ (8 : ℝ) ^ t := by positivity
      have ha : 7 * (t : ℝ) ≤ 7 * (t : ℝ) * (8 : ℝ) ^ t := by
        have := mul_le_mul_of_nonneg_left h8ge (show (0 : ℝ) ≤ 7 * (t : ℝ) by positivity)
        linarith
      have hb : 2 * (t : ℝ) * (8 : ℝ) ^ t * (11 + 16 * (M_max : ℝ)) ≤
          8 * (t : ℝ) * (8 : ℝ) ^ t * (4 * (M_max : ℝ) + 16) := by
        have h1 : (11 + 16 * (M_max : ℝ)) ≤ 4 * (4 * (M_max : ℝ) + 16) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (t : ℝ) * (8 : ℝ) ^ t by positivity)
        linarith
      have hc1 : 7 * (t : ℝ) * (8 : ℝ) ^ t ≤ 8 * (t : ℝ) * (8 : ℝ) ^ t * (4 * (M_max : ℝ) + 16) := by
        have h1 : (7 : ℝ) ≤ 8 * (4 * (M_max : ℝ) + 16) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (t : ℝ) * (8 : ℝ) ^ t by positivity)
        linarith
      have hc2 : 2 * (8 : ℝ) ^ t ≤ 16 * (8 : ℝ) ^ t * (4 * (M_max : ℝ) + 16) := by
        have h1 : (2 : ℝ) ≤ 16 * (4 * (M_max : ℝ) + 16) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 h8nn
        linarith
      have hlhs : 1 + (3 + (t : ℝ) * (1 + 2 * (8 : ℝ) ^ t * (3 + 4 * (4 * (M_max : ℝ) + 2)))) +
          6 * (t : ℝ) + 2 * (8 : ℝ) ^ t =
          4 + 7 * (t : ℝ) + 2 * (8 : ℝ) ^ t + 2 * (t : ℝ) * (8 : ℝ) ^ t * (11 + 16 * (M_max : ℝ)) := by ring
      have hrhs : 16 * ((t : ℝ) + 1) * (8 : ℝ) ^ t * (4 * (M_max : ℝ) + 16) + 32 =
          8 * (t : ℝ) * (8 : ℝ) ^ t * (4 * (M_max : ℝ) + 16) +
          8 * (t : ℝ) * (8 : ℝ) ^ t * (4 * (M_max : ℝ) + 16) +
          16 * (8 : ℝ) ^ t * (4 * (M_max : ℝ) + 16) + 32 := by ring
      linarith
    have hfrac_nn : 0 ≤ F := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcoef_le hfrac_nn
    have hrew : (1 + (3 + (t : ℝ) * (1 + 2 * (8 : ℝ) ^ t * (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ)))) +
        6 * (t : ℝ) + 2 * (8 : ℝ) ^ t) * F =
        F + (3 + (t : ℝ) * (1 + 2 * (8 : ℝ) ^ t * (3 + 4 * ((4 * M_max + 2 : ℕ) : ℝ)))) * F +
        (t : ℝ) * (6 * F) + 2 * (8 : ℝ) ^ t * F := by ring
    linarith
  have hfinal_le : (ErrConst : ℝ) * ((w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) ≤ (2 : ℝ) / ((w ^ c : ℕ) : ℝ) := by
    have h1 : (ErrConst : ℝ) * ((w : ℝ) / ((2 ^ L_tag : ℕ) : ℝ)) ≤
        (ErrConst : ℝ) * ((w : ℝ) / ((w ^ (c + 2) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) h2Ltag_ge) (by positivity)
    have h2 : (ErrConst : ℝ) * ((w : ℝ) / ((w ^ (c + 2) : ℕ) : ℝ)) ≤ (2 : ℝ) / ((w ^ c : ℕ) : ℝ) := by
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
      have hwc_pos : (0 : ℝ) < ((w ^ c : ℕ) : ℝ) := by positivity
      have hpow : ((w ^ (c + 2) : ℕ) : ℝ) = ((w ^ c : ℕ) : ℝ) * (w : ℝ) * (w : ℝ) := by
        exact_mod_cast (show w ^ (c + 2) = w ^ c * w * w by rw [pow_add, pow_two]; ring)
      rw [hpow, mul_div_assoc', div_le_div_iff₀ (by positivity) hwc_pos]
      have hEw : (ErrConst : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show ErrConst ≤ w by omega)
      calc
        (ErrConst : ℝ) * (w : ℝ) * ((w ^ c : ℕ) : ℝ)
          ≤ (w : ℝ) * (w : ℝ) * ((w ^ c : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEw hw_pos.le) hwc_pos.le
        _ ≤ 2 * (((w ^ c : ℕ) : ℝ) * (w : ℝ) * (w : ℝ)) := by
            have hnn : (0 : ℝ) ≤ ((w ^ c : ℕ) : ℝ) * (w : ℝ) * (w : ℝ) := by positivity
            linarith
    exact h1.trans h2
  exact htot_err.trans (hsum_ErrConst.trans hfinal_le)
end LeafC
end

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro htk hpv hnm
  haveI : CohenPTToolkit := ⟨htk⟩
  obtain ⟨pv, hpv_pt, hpv_lt, hpv_flat⟩ := hpv
  letI : PVOracle := ⟨pv, hpv_pt, hpv_lt, hpv_flat⟩
  exact LeafC.snmExt_of_nmExt hnm
