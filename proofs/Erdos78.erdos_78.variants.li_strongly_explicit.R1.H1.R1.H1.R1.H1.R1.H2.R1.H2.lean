import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Leaf C `H2`: Explicit Polynomial-Time Strong Parvaresh–Vardy Condenser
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
open scoped BigOperators
open Polynomial
namespace Erdos78CZ16
lemma three_dvd_sq_add_add_one (a : ℕ) (ha : 1 ≤ a) (h3 : 3 ∣ a - 1) :
    3 ∣ (a ^ 2 + a + 1) ∧ ¬ (9 ∣ (a ^ 2 + a + 1)) := by
  obtain ⟨m, hm⟩ := h3
  have ha_eq : a = 3 * m + 1 := by omega
  subst ha_eq
  constructor
  · exact ⟨3 * m ^ 2 + 3 * m + 1, by ring⟩
  · intro ⟨t, ht⟩
    have : 3 * (3 * m ^ 2 + 3 * m + 1) = 3 * (3 * t) := by linarith
    have : 3 * m ^ 2 + 3 * m + 1 = 3 * t := by omega
    omega
lemma not_three_dvd_geom_sum (a u : ℕ) (ha : 1 ≤ a) (h3 : 3 ∣ a - 1) (hu : ¬ (3 ∣ u)) :
    ¬ (3 ∣ ∑ i ∈ Finset.range u, a ^ i) := by
  have hmod : (∑ i ∈ Finset.range u, a ^ i) % 3 = u % 3 := by
    have h1 : ∀ i, a ^ i % 3 = 1 := by
      intro i
      have ha1 : a % 3 = 1 := by obtain ⟨m, hm⟩ := h3; omega
      rw [Nat.pow_mod, ha1, one_pow]; norm_num
    have hmod_all : ∀ m : ℕ, (∑ i ∈ Finset.range m, a ^ i) % 3 = m % 3 := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, h1 n]; omega
    exact hmod_all u
  intro hdvd
  have h0 : (∑ i ∈ Finset.range u, a ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod] at h0
  exact hu (Nat.dvd_of_mod_eq_zero h0)
theorem lte_three_dvd_exp (q d e s : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (h3 : 3 ∣ q - 1) (hs : ¬ (3 ^ (s + 1) ∣ q - 1))
    (he : 3 ^ e ∣ q ^ d - 1) :
    3 ^ (e - s) ∣ d := by
  induction d using Nat.strong_induction_on generalizing e with
  | h d ih =>
    by_cases hle : e ≤ s
    · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd d
    · have hgt : s < e := Nat.lt_of_not_ge hle
      by_cases h3d : 3 ∣ d
      · obtain ⟨d', rfl⟩ := h3d
        have hd'_pos : 1 ≤ d' := by omega
        have hlt : d' < 3 * d' := by omega
        have hqd1 : 1 ≤ q ^ d' := Nat.one_le_pow _ _ hq
        have h3_qd : 3 ∣ q ^ d' - 1 := by
          have hqmod : q % 3 = 1 := by obtain ⟨m, hm⟩ := h3; omega
          have hpow : q ^ d' % 3 = 1 := by rw [Nat.pow_mod, hqmod, one_pow]; norm_num
          omega
        have hfac : q ^ (3 * d') - 1 = (q ^ d' - 1) * ((q ^ d') ^ 2 + q ^ d' + 1) := by
          have h1 : q ^ (3 * d') = (q ^ d') ^ 3 := by rw [mul_comm, pow_mul]
          rw [h1]
          zify [hqd1, Nat.one_le_pow 3 (q ^ d') hqd1]
          ring
        obtain ⟨h3_tri, h9_tri⟩ := three_dvd_sq_add_add_one (q ^ d') hqd1 h3_qd
        obtain ⟨c, hc⟩ := h3_tri
        have h3_not_c : ¬ (3 ∣ c) := by
          intro ⟨t, ht⟩; exact h9_tri ⟨t, by rw [hc, ht]; ring⟩
        rw [hfac, hc] at he
        have he1 : 3 ^ (e - 1) ∣ (q ^ d' - 1) * c := by
          have hpow : 3 ^ e = 3 * 3 ^ (e - 1) := by
            cases e with
            | zero => omega
            | succ e' => rw [pow_succ', Nat.add_sub_cancel]
          rw [hpow] at he
          have he' : 3 * 3 ^ (e - 1) ∣ 3 * ((q ^ d' - 1) * c) := by
            convert he using 1; ring
          exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp he'
        have hcop : Nat.Coprime (3 ^ (e - 1)) c :=
          Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_not_c)
        have hdvd' : 3 ^ (e - 1) ∣ q ^ d' - 1 := hcop.dvd_of_dvd_mul_right he1
        have hih := ih d' hlt (e - 1) hd'_pos hdvd'
        have hsub : e - s = (e - 1 - s) + 1 := by omega
        rw [hsub, pow_succ']
        exact Nat.mul_dvd_mul_left 3 hih
      ·
        have hgeom : q ^ d - 1 = (q - 1) * ∑ i ∈ Finset.range d, q ^ i := by
          have h1 := geom_sum_mul_neg (R := ℤ) (q : ℤ) d
          have h2 : (q : ℤ) ^ d - 1 = ((q : ℤ) - 1) * ∑ i ∈ Finset.range d, (q : ℤ) ^ i := by
            linarith
          have h3' : ((q ^ d - 1 : ℕ) : ℤ) = (((q - 1) * ∑ i ∈ Finset.range d, q ^ i : ℕ) : ℤ) := by
            push_cast [hq, Nat.one_le_pow d q hq]; exact h2
          exact_mod_cast h3'
        rw [hgeom] at he
        have hnot3 := not_three_dvd_geom_sum q d hq h3 h3d
        have hcop : Nat.Coprime (3 ^ e) (∑ i ∈ Finset.range d, q ^ i) :=
          Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3)
        have hdvd_q : 3 ^ e ∣ q - 1 := hcop.dvd_of_dvd_mul_right he
        have hpow_le : 3 ^ (s + 1) ∣ 3 ^ e := Nat.pow_dvd_pow 3 (by omega)
        exact absurd (hpow_le.trans hdvd_q) hs
lemma three_val_four_pow_three_pow (k : ℕ) :
    3 ^ (k + 1) ∣ 4 ^ (3 ^ k) - 1 ∧ ¬ (3 ^ (k + 2) ∣ 4 ^ (3 ^ k) - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hdvd, hndvd⟩ := ih
    have h4ge : 1 ≤ 4 ^ (3 ^ k) := Nat.one_le_pow _ _ (by norm_num)
    have h3_4 : 3 ∣ 4 ^ (3 ^ k) - 1 := (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k + 1)).trans hdvd
    have hfac : 4 ^ (3 ^ (k + 1)) - 1 =
        (4 ^ (3 ^ k) - 1) * ((4 ^ (3 ^ k)) ^ 2 + 4 ^ (3 ^ k) + 1) := by
      have h1 : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by
        rw [pow_succ, pow_mul]
      rw [h1]
      zify [h4ge, Nat.one_le_pow 3 (4 ^ (3 ^ k)) h4ge]
      ring
    obtain ⟨h3_tri, h9_tri⟩ := three_dvd_sq_add_add_one (4 ^ (3 ^ k)) h4ge h3_4
    obtain ⟨c, hc⟩ := h3_tri
    have h3_not_c : ¬ (3 ∣ c) := fun ⟨t, ht⟩ => h9_tri ⟨t, by rw [hc, ht]; ring⟩
    rw [hfac, hc]
    constructor
    · rw [pow_succ]
      exact (Nat.mul_dvd_mul hdvd (dvd_mul_right 3 c))
    · intro hbad
      have hpow : 3 ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      rw [hpow] at hbad
      have hbad' : 3 * 3 ^ (k + 2) ∣ 3 * ((4 ^ (3 ^ k) - 1) * c) := by
        convert hbad using 1; ring
      have h1 : 3 ^ (k + 2) ∣ (4 ^ (3 ^ k) - 1) * c :=
        (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hbad'
      have hcop : Nat.Coprime (3 ^ (k + 2)) c :=
        Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_not_c)
      exact hndvd (hcop.dvd_of_dvd_mul_right h1)
noncomputable def binFieldGen (k : ℕ) : BinField k :=
  Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) Polynomial.X
lemma binFieldGen_pow_three_pow_ne_one (k : ℕ) :
    (binFieldGen k) ^ (3 ^ k) ≠ 1 := by
  intro heq
  have hmk : Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (Polynomial.X ^ (3 ^ k) - 1) = 0 := by
    rw [map_sub, map_pow, map_one]
    exact sub_eq_zero.mpr heq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
  obtain ⟨q, hq⟩ := hmk
  have hne : (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0
    have h0' : (Polynomial.X ^ (3 ^ k) : Polynomial (ZMod 2)).coeff (3 ^ k) =
        (1 : Polynomial (ZMod 2)).coeff (3 ^ k) := congrArg (fun P => P.coeff (3 ^ k)) (sub_eq_zero.mp h0)
    rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_one] at h0'
    simp at h0'
  have hdeg_le : (explicitIrredPoly 2 k).natDegree ≤ (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)).natDegree :=
    Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ hne
  have hdeg_P : (explicitIrredPoly 2 k).natDegree = 2 * 3 ^ k := explicitIrredPoly_natDegree 2 k
  have hdeg_rhs : (Polynomial.X ^ (3 ^ k) - 1 : Polynomial (ZMod 2)).natDegree ≤ 3 ^ k :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le (3 ^ k)) (by simp))
  have hpos : 0 < 3 ^ k := by positivity
  omega
lemma binFieldGen_pow_three_pow_succ (k : ℕ) :
    (binFieldGen k) ^ (3 ^ (k + 1)) = 1 := by
  apply sub_eq_zero.mp
  have hmk : (binFieldGen k) ^ (3 ^ (k + 1)) - 1 =
      Ideal.Quotient.mk (Ideal.span {explicitIrredPoly 2 k}) (Polynomial.X ^ (3 ^ (k + 1)) - 1) := by
    rw [map_sub, map_pow, map_one]; rfl
  rw [hmk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨Polynomial.X ^ (3 ^ k) - 1, ?_⟩
  unfold explicitIrredPoly
  have h3 : (3 ^ (k + 1) : ℕ) = 3 * 3 ^ k := by rw [pow_succ']
  have h2 : (2 * 3 ^ k : ℕ) = 3 ^ k + 3 ^ k := by ring
  rw [h3, show (3 * 3 ^ k : ℕ) = 2 * 3 ^ k + 3 ^ k by omega, pow_add, h2, pow_add]
  ring
noncomputable def binFieldBinomial (k r : ℕ) : Polynomial (BinField k) :=
  Polynomial.X ^ (3 ^ r) - Polynomial.C (binFieldGen k)
lemma binFieldBinomial_monic (k r : ℕ) : (binFieldBinomial k r).Monic :=
  Polynomial.monic_X_pow_sub_C (binFieldGen k) (by positivity)
lemma binFieldBinomial_natDegree (k r : ℕ) : (binFieldBinomial k r).natDegree = 3 ^ r :=
  Polynomial.natDegree_X_pow_sub_C
theorem binFieldBinomial_irreducible (k r : ℕ) : Irreducible (binFieldBinomial k r) := by
  classical
  set F := BinField k
  set P := binFieldBinomial k r
  have hP_monic : P.Monic := binFieldBinomial_monic k r
  have hP_deg : P.natDegree = 3 ^ r := binFieldBinomial_natDegree k r
  have hP_ne0 : P ≠ 0 := hP_monic.ne_zero
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < 3 ^ r := by positivity
    omega
  have hfac_deg : ∀ Q : Polynomial F, Irreducible Q → Q ∣ P → Q.natDegree = 3 ^ r := by
    intro Q hQ_irr hQ_dvd
    have hQ_ne0 : Q ≠ 0 := hQ_irr.ne_zero
    have hQ_deg_pos : 0 < Q.natDegree := by
      by_contra h0
      have h0' : Q.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hne : Q.coeff 0 ≠ 0 := fun hc => hQ_ne0 (by rw [hC, hc, map_zero])
      exact hQ_irr.not_isUnit (by rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
    have hQ_deg_le : Q.natDegree ≤ 3 ^ r := by
      rw [← hP_deg]; exact Polynomial.natDegree_le_of_dvd hQ_dvd hP_ne0
    letI : Fact (Irreducible Q) := ⟨hQ_irr⟩
    let L := AdjoinRoot Q
    let β : L := AdjoinRoot.root Q
    have hβ_pow : β ^ (3 ^ r) = AdjoinRoot.of Q (binFieldGen k) := by
      have hroot : Polynomial.aeval β P = 0 := by
        obtain ⟨R, hR⟩ := hQ_dvd
        rw [hR, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      have hsub : β ^ (3 ^ r) - AdjoinRoot.of Q (binFieldGen k) = 0 := by
        change β ^ (3 ^ r) - algebraMap F L (binFieldGen k) = 0
        simpa only [P, binFieldBinomial, map_sub, map_pow, aeval_X, aeval_C] using hroot
      exact sub_eq_zero.mp hsub
    have hβ_one : β ^ (3 ^ (r + k + 1)) = 1 := by
      rw [show r + k + 1 = r + (k + 1) by omega, pow_add, pow_mul, hβ_pow, ← map_pow,
          binFieldGen_pow_three_pow_succ k, map_one]
    have hβ_ne : β ^ (3 ^ (r + k)) ≠ 1 := by
      rw [pow_add, pow_mul, hβ_pow, ← map_pow]
      intro heq
      have h1 : (binFieldGen k) ^ (3 ^ k) = 1 :=
        (AdjoinRoot.of Q).injective (by simpa [map_one] using heq)
      exact binFieldGen_pow_three_pow_ne_one k h1
    have hβ_ne0 : β ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity)] at hβ_one
      exact zero_ne_one hβ_one
    have hL_dim : Module.finrank F L = Q.natDegree := by
      rw [(AdjoinRoot.powerBasis hQ_ne0).finrank]; exact AdjoinRoot.powerBasis_dim hQ_ne0
    haveI : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
    haveI : Finite L := Module.finite_of_finite F
    letI : Fintype L := Fintype.ofFinite L
    have hL_card : Fintype.card L = (Fintype.card F) ^ Q.natDegree := by
      have h1 := Module.card_eq_pow_finrank (K := F) (V := L)
      rw [hL_dim] at h1
      exact h1
    let u : Lˣ := Units.mk0 β hβ_ne0
    have hu_one : u ^ (3 ^ (r + k + 1)) = 1 := Units.ext (by simpa [u] using hβ_one)
    have hu_ne : u ^ (3 ^ (r + k)) ≠ 1 := fun h => hβ_ne (by simpa [u] using congrArg Units.val h)
    have hord_dvd : orderOf u ∣ 3 ^ (r + k + 1) := orderOf_dvd_of_pow_eq_one hu_one
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hord_dvd
    have hj_full : j = r + k + 1 := by
      by_contra hne
      have hj_le' : j ≤ r + k := by omega
      have h1 : u ^ (3 ^ (r + k)) = 1 := by
        rw [show 3 ^ (r + k) = 3 ^ j * 3 ^ (r + k - j) by rw [← pow_add, Nat.add_sub_cancel' hj_le'],
            pow_mul, ← hj_eq, pow_orderOf_eq_one, one_pow]
      exact hu_ne h1
    have hord_eq : orderOf u = 3 ^ (r + k + 1) := by rw [hj_eq, hj_full]
    have hlag : 3 ^ (r + k + 1) ∣ Fintype.card L - 1 := by
      rw [← hord_eq]
      have hcard_u : Fintype.card Lˣ = Fintype.card L - 1 := Fintype.card_units L
      rw [← hcard_u]
      exact orderOf_dvd_card
    have hq_eq : Fintype.card F = 4 ^ (3 ^ k) := by
      rw [binField_card k, show 2 * 3 ^ k = 2 * 3 ^ k from rfl, pow_mul]
      norm_num
    rw [hL_card, hq_eq] at hlag
    obtain ⟨h3_q, hnot_q⟩ := three_val_four_pow_three_pow k
    have h3_q1 : 3 ∣ 4 ^ (3 ^ k) - 1 := (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k + 1)).trans h3_q
    have hdvd_d : 3 ^ ((r + k + 1) - (k + 1)) ∣ Q.natDegree :=
      lte_three_dvd_exp (4 ^ (3 ^ k)) Q.natDegree (r + k + 1) (k + 1)
        (Nat.one_le_pow _ _ (by norm_num)) hQ_deg_pos h3_q1 hnot_q hlag
    rw [show r + k + 1 - (k + 1) = r by omega] at hdvd_d
    have hle_d : 3 ^ r ≤ Q.natDegree := Nat.le_of_dvd hQ_deg_pos hdvd_d
    omega
  refine ⟨hP_not_unit, fun a b hab => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨ha, hb⟩ := hboth
  have ha0 : a ≠ 0 := fun h => hP_ne0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hP_ne0 (by rw [hab, h, mul_zero])
  obtain ⟨Q, hQ_irr, hQ_dvd_a⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
  have hQ_deg : Q.natDegree = 3 ^ r := hfac_deg Q hQ_irr (hQ_dvd_a.trans ⟨b, hab⟩)
  have ha_ge : 3 ^ r ≤ a.natDegree := by
    rw [← hQ_deg]; exact Polynomial.natDegree_le_of_dvd hQ_dvd_a ha0
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have h0' : b.natDegree = 0 := by omega
    have hC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0'
    have hne : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hC, hc, map_zero])
    exact hb (by rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
  have hdeg_add : P.natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  omega
end Erdos78CZ16
end

section
open scoped BigOperators
open Finset Polynomial
namespace Erdos78CZ16
section BaseHEncoding
def baseH {m : ℕ} (h : ℕ) (e : Fin m → Fin h) : ℕ :=
  ∑ i : Fin m, (e i).val * h ^ i.val
lemma baseH_lt {m h : ℕ} (e : Fin m → Fin h) : baseH h e < h ^ m := by
  induction m with
  | zero =>
    simp [baseH]
  | succ k ih =>
    unfold baseH
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin k, (e i.castSucc).val * h ^ i.val < h ^ k :=
      ih (fun i => e i.castSucc)
    have hlast : (e (Fin.last k)).val + 1 ≤ h := (e (Fin.last k)).isLt
    have hstep : (∑ i : Fin k, (e i.castSucc).val * h ^ i.val) +
        (e (Fin.last k)).val * h ^ k < ((e (Fin.last k)).val + 1) * h ^ k := by
      have : ((e (Fin.last k)).val + 1) * h ^ k = h ^ k + (e (Fin.last k)).val * h ^ k := by ring
      omega
    have hle : ((e (Fin.last k)).val + 1) * h ^ k ≤ h ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (h ^ k) hlast
    exact lt_of_lt_of_le hstep hle
lemma baseH_injective {m h : ℕ} : Function.Injective (baseH (m := m) h) := by
  induction m with
  | zero =>
    intro e₁ e₂ _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro e₁ e₂ heq
    unfold baseH at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    have h1 : ∑ i : Fin k, (e₁ i.castSucc).val * h ^ i.val < h ^ k :=
      baseH_lt (fun i => e₁ i.castSucc)
    have h2 : ∑ i : Fin k, (e₂ i.castSucc).val * h ^ i.val < h ^ k :=
      baseH_lt (fun i => e₂ i.castSucc)
    have hdiv : ∀ (a b q₁ q₂ M : ℕ), a < M → b < M → a + q₁ * M = b + q₂ * M → a = b ∧ q₁ = q₂ := by
      intro a b q₁ q₂ M ha hb h
      have hq : q₁ = q₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (q₁ + 1) * M ≤ q₂ * M := Nat.mul_le_mul_right M hlt
          have : q₁ * M + M ≤ q₂ * M := by linarith
          omega
        · have : (q₂ + 1) * M ≤ q₁ * M := Nat.mul_le_mul_right M hgt
          have : q₂ * M + M ≤ q₁ * M := by linarith
          omega
      subst hq
      exact ⟨by omega, rfl⟩
    obtain ⟨hinit_eq, hlast_eq⟩ := hdiv _ _ _ _ (h ^ k) h1 h2 heq
    have hinit : (fun i : Fin k => e₁ i.castSucc) = (fun i : Fin k => e₂ i.castSucc) :=
      ih hinit_eq
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact Fin.ext hlast_eq
    · intro j
      exact congrFun hinit j
end BaseHEncoding
section ParvareshVardyCondenser
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def pvPoly (E : Polynomial F) (h : ℕ) (f : Polynomial F) (i : ℕ) : Polynomial F :=
  (f ^ (h ^ i)) %ₘ E
noncomputable def pvEval (E : Polynomial F) (h m : ℕ) (f : Polynomial F) (r : F) :
    F × (Fin m → F) :=
  (r, fun i => (pvPoly E h f i.val).eval r)
def evalInterpPoly {D m h : ℕ} (c : Fin D × (Fin m → Fin h) → F) (pt : F × (Fin m → F)) : F :=
  ∑ e : Fin m → Fin h, (∑ d : Fin D, c (d, e) * pt.1 ^ d.val) * ∏ i : Fin m, (pt.2 i) ^ (e i).val
theorem pv_exists_interpolating_poly {D m h : ℕ} (S : Finset (F × (Fin m → F)))
    (hS : S.card < D * h ^ m) :
    ∃ c : Fin D × (Fin m → Fin h) → F, c ≠ 0 ∧ ∀ pt ∈ S, evalInterpPoly c pt = 0 := by
  let evalMap : (Fin D × (Fin m → Fin h) → F) → (S → F) :=
    fun c pt => evalInterpPoly c pt.1
  have hcard_lt : Fintype.card (S → F) < Fintype.card (Fin D × (Fin m → Fin h) → F) := by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (Fintype.one_lt_card) hS
  obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt evalMap hcard_lt
  refine ⟨fun x => c₁ x - c₂ x, ?_, ?_⟩
  · intro h0
    apply hne
    funext x
    have hx := congrFun h0 x
    exact sub_eq_zero.mp hx
  · intro pt hpt
    have hpt_eq : evalInterpPoly c₁ pt = evalInterpPoly c₂ pt := congrFun heq ⟨pt, hpt⟩
    have hsub : evalInterpPoly (fun x => c₁ x - c₂ x) pt =
        evalInterpPoly c₁ pt - evalInterpPoly c₂ pt := by
      unfold evalInterpPoly
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← sub_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun d _ => ?_)
      ring
    rw [hsub, hpt_eq, sub_self]
noncomputable def pvComposedPoly {D m h : ℕ} (E : Polynomial F)
    (c : Fin D × (Fin m → Fin h) → F) (f : Polynomial F) : Polynomial F :=
  ∑ e : Fin m → Fin h,
    (∑ d : Fin D, Polynomial.C (c (d, e)) * Polynomial.X ^ d.val) *
    ∏ i : Fin m, (pvPoly E h f i.val) ^ (e i).val
omit [Fintype F] [DecidableEq F] in
lemma pvComposedPoly_eval {D m h : ℕ} (E : Polynomial F)
    (c : Fin D × (Fin m → Fin h) → F) (f : Polynomial F) (r : F) :
    (pvComposedPoly E c f).eval r = evalInterpPoly c (pvEval E h m f r) := by
  unfold pvComposedPoly evalInterpPoly pvEval
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  congr 1
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    simp
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp
theorem pv_list_size_bound {n₀ D m h t_hit : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (S : Finset (F × (Fin m → F))) (hS : S.card < D * h ^ m) :
    (Finset.univ.filter (fun coeff : Fin n₀ → F =>
      let f : Polynomial F := ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
      t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m f r ∈ S)).card)).card ≤ h ^ m := by
  classical
  obtain ⟨c, hc_ne, hc_vanish⟩ := pv_exists_interpolating_poly S hS
  let I : Ideal (Polynomial F) := Ideal.span {E}
  have hI_max : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hE_irred
  let _instFieldK : Field (Polynomial F ⧸ I) := Ideal.Quotient.field I
  let mk : Polynomial F →+* (Polynomial F ⧸ I) := Ideal.Quotient.mk I
  let A : (Fin m → Fin h) → Polynomial F :=
    fun e => ∑ d : Fin D, Polynomial.C (c (d, e)) * Polynomial.X ^ d.val
  let Qtilde : Polynomial (Polynomial F ⧸ I) :=
    ∑ e : Fin m → Fin h, Polynomial.C (mk (A e)) * Polynomial.X ^ (baseH h e)
  have hQ_ne : Qtilde ≠ 0 := by
    have hex : ∃ p : Fin D × (Fin m → Fin h), c p ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hc_ne
      funext p
      exact hall p
    obtain ⟨⟨d₀, e₀⟩, hc0⟩ := hex
    have hAe0_ne : A e₀ ≠ 0 := by
      intro h0
      have hcoeff : (A e₀).coeff d₀.val = 0 := by rw [h0]; simp
      have hcalc : (A e₀).coeff d₀.val = c (d₀, e₀) := by
        unfold A
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single d₀]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro d _ hd
          have hne : d₀.val ≠ d.val := fun h => hd (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ d₀) hm
      exact hc0 (hcalc.symm.trans hcoeff)
    have hAe0_deg : (A e₀).natDegree < E.natDegree := by
      rw [hE_deg]
      have hle : (A e₀).natDegree ≤ D - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun d _ => ?_)
        calc
          (Polynomial.C (c (d, e₀)) * Polynomial.X ^ d.val).natDegree
            ≤ (Polynomial.C (c (d, e₀))).natDegree + (Polynomial.X ^ d.val).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + d.val := by simp
          _ ≤ D - 1 := by omega
      omega
    have hmk_ne : mk (A e₀) ≠ 0 := by
      intro h0
      have hmem : A e₀ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [Ideal.mem_span_singleton] at hmem
      have hle := Polynomial.natDegree_le_of_dvd hmem hAe0_ne
      omega
    intro hQ0
    have hcoeff0 : Qtilde.coeff (baseH h e₀) = 0 := by rw [hQ0]; simp
    have hcoeff_calc : Qtilde.coeff (baseH h e₀) = mk (A e₀) := by
      unfold Qtilde
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single e₀]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro e _ he
        have hne : baseH h e₀ ≠ baseH h e := fun h => he (baseH_injective h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hm; exact absurd (Finset.mem_univ e₀) hm
    exact hmk_ne (hcoeff_calc.symm.trans hcoeff0)
  have hQ_deg : Qtilde.natDegree ≤ h ^ m := by
    unfold Qtilde
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e _ => ?_)
    calc
      (Polynomial.C (mk (A e)) * Polynomial.X ^ (baseH h e)).natDegree
        ≤ (Polynomial.C (mk (A e))).natDegree + (Polynomial.X ^ (baseH h e)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ baseH h e := by simp
      _ ≤ h ^ m := (baseH_lt e).le
  let toPoly : (Fin n₀ → F) → Polynomial F :=
    fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
  have htoPoly_deg : ∀ coeff, (toPoly coeff).natDegree < n₀ := by
    intro coeff
    have hle : (toPoly coeff).natDegree ≤ n₀ - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
      calc
        (Polynomial.C (coeff j) * Polynomial.X ^ j.val).natDegree
          ≤ (Polynomial.C (coeff j)).natDegree + (Polynomial.X ^ j.val).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + j.val := by simp
        _ ≤ n₀ - 1 := by omega
    omega
  have htoPoly_inj : Function.Injective (fun coeff => mk (toPoly coeff)) := by
    intro c₁ c₂ heq
    have hsub0 : mk (toPoly c₁ - toPoly c₂) = 0 := by
      dsimp only at heq
      rw [map_sub, heq, sub_self]
    have hmem : toPoly c₁ - toPoly c₂ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hsub0
    rw [Ideal.mem_span_singleton] at hmem
    have hpoly_eq : toPoly c₁ = toPoly c₂ := by
      by_contra hne
      have hsub_ne : toPoly c₁ - toPoly c₂ ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_le := Polynomial.natDegree_le_of_dvd hmem hsub_ne
      have hdeg_lt : (toPoly c₁ - toPoly c₂).natDegree < n₀ :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
          (max_lt (htoPoly_deg c₁) (htoPoly_deg c₂))
      omega
    funext j
    have hc1 : (toPoly c₁).coeff j.val = c₁ j := by
      unfold toPoly
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hi
        have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hc2 : (toPoly c₂).coeff j.val = c₂ j := by
      unfold toPoly
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hi
        have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [← hc1, ← hc2, hpoly_eq]
  let GoodCoeff := Finset.univ.filter (fun coeff : Fin n₀ → F =>
    t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card)
  have hmap_sub : GoodCoeff.image (fun coeff => mk (toPoly coeff)) ⊆ Qtilde.roots.toFinset := by
    intro z hz
    obtain ⟨coeff, hcoeff, rfl⟩ := Finset.mem_image.mp hz
    have hhit : t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card :=
      (Finset.mem_filter.mp hcoeff).2
    have hR0 : pvComposedPoly E c (toPoly coeff) = 0 := by
      by_contra hRne
      have hroots_sub : Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S) ⊆
          (pvComposedPoly E c (toPoly coeff)).roots.toFinset := by
        intro r hr
        have hrS : pvEval E h m (toPoly coeff) r ∈ S := (Finset.mem_filter.mp hr).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne, Polynomial.IsRoot,
          pvComposedPoly_eval]
        exact hc_vanish _ hrS
      have hcard_le : (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card ≤
          (pvComposedPoly E c (toPoly coeff)).natDegree :=
        (Finset.card_le_card hroots_sub).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
      have hdeg_lt : (pvComposedPoly E c (toPoly coeff)).natDegree < D + m * (h - 1) * n₀ := by
        rw [← hE_deg]
        have hle_tot : (pvComposedPoly E c (toPoly coeff)).natDegree ≤ (D - 1) + m * (h - 1) * E.natDegree := by
          unfold pvComposedPoly
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e _ => ?_)
          have hA_deg : (A e).natDegree ≤ D - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun d _ => ?_)
            calc
              (Polynomial.C (c (d, e)) * Polynomial.X ^ d.val).natDegree
                ≤ (Polynomial.C (c (d, e))).natDegree + (Polynomial.X ^ d.val).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 0 + d.val := by simp
              _ ≤ D - 1 := by omega
          have hP_deg : (∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree ≤
              m * (h - 1) * E.natDegree := by
            calc
              (∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree
                ≤ ∑ i : Fin m, ((pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree :=
                  Polynomial.natDegree_prod_le _ _
              _ ≤ ∑ i : Fin m, (e i).val * (pvPoly E h (toPoly coeff) i.val).natDegree :=
                  Finset.sum_le_sum (fun i _ => Polynomial.natDegree_pow_le)
              _ ≤ ∑ _i : Fin m, (h - 1) * E.natDegree := by
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  have hei : (e i).val ≤ h - 1 := by omega
                  have hmod : (pvPoly E h (toPoly coeff) i.val).natDegree ≤ E.natDegree := by
                    unfold pvPoly
                    by_cases hEdeg : E.natDegree = 0
                    · have hE1 : E = 1 := Polynomial.eq_one_of_monic_natDegree_zero hE_monic hEdeg
                      rw [hE1, Polynomial.modByMonic_one]; simp
                    · exact (Polynomial.natDegree_modByMonic_lt _ hE_monic
                      (fun h1 => hEdeg (by rw [h1, Polynomial.natDegree_one]))).le
                  exact Nat.mul_le_mul hei hmod
              _ = m * ((h - 1) * E.natDegree) := by simp
              _ = m * (h - 1) * E.natDegree := by ring
          calc
            (A e * ∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree
              ≤ (A e).natDegree + (∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ (D - 1) + m * (h - 1) * E.natDegree := Nat.add_le_add hA_deg hP_deg
        omega
      omega
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
    have hmod_eq : ∀ i : Fin m, mk (pvPoly E h (toPoly coeff) i.val) = (mk (toPoly coeff)) ^ (h ^ i.val) := by
      intro i
      unfold pvPoly
      have hdiv := Polynomial.modByMonic_add_div (toPoly coeff ^ (h ^ i.val)) E
      have hmkE : mk E = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton E))
      have h1 : mk ((toPoly coeff ^ (h ^ i.val)) %ₘ E + E * ((toPoly coeff ^ (h ^ i.val)) /ₘ E)) =
          mk (toPoly coeff ^ (h ^ i.val)) := congrArg mk hdiv
      rw [map_add, map_mul, hmkE, zero_mul, add_zero, map_pow] at h1
      exact h1
    have hQeval : Qtilde.eval (mk (toPoly coeff)) = mk (pvComposedPoly E c (toPoly coeff)) := by
      rw [show Qtilde.eval (mk (toPoly coeff)) =
            ∑ e : Fin m → Fin h, (Polynomial.C (mk (A e)) * Polynomial.X ^ (baseH h e)).eval (mk (toPoly coeff)) from
            Polynomial.eval_finsetSum _ _ _]
      rw [show mk (pvComposedPoly E c (toPoly coeff)) =
            ∑ e : Fin m → Fin h, mk (A e * ∏ i : Fin m, (pvPoly E h (toPoly coeff) i.val) ^ (e i).val) from
            map_sum mk _ _]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_mul, map_prod]
      congr 1
      have hprod : ∏ i : Fin m, mk ((pvPoly E h (toPoly coeff) i.val) ^ (e i).val) =
          (mk (toPoly coeff)) ^ (baseH h e) := by
        unfold baseH
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [map_pow, hmod_eq i, ← pow_mul, mul_comm (h ^ i.val)]
      exact hprod.symm
    rw [hQeval, hR0, map_zero]
  calc
    GoodCoeff.card = (GoodCoeff.image (fun coeff => mk (toPoly coeff))).card :=
      (Finset.card_image_of_injective GoodCoeff htoPoly_inj).symm
    _ ≤ Qtilde.roots.toFinset.card := Finset.card_le_card hmap_sub
    _ ≤ Qtilde.roots.card := Multiset.toFinset_card_le _
    _ ≤ Qtilde.natDegree := Polynomial.card_roots' Qtilde
    _ ≤ h ^ m := hQ_deg
end ParvareshVardyCondenser
end Erdos78CZ16
end

section
open scoped BigOperators
open Finset Polynomial
namespace Erdos78CZ16
section HeavySetMinEntropy
theorem exists_minEntropy_close_of_heavy_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ρ : FinDist Ω) (K : ℕ) (ε : ℝ)
    (hK1 : 1 ≤ K) (hK_card : K ≤ Fintype.card Ω)
    (hsmall : ∀ S : Finset Ω, S.card < K → ρ.event (fun ω => ω ∈ S) ≤ ε) :
    ∃ ρ' : FinDist Ω,
      (∀ ω, ρ'.prob ω ≤ (1 : ℝ) / (K : ℝ)) ∧
      FinDist.tvd ρ ρ' ≤ ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let cap : ℝ := (1 : ℝ) / (K : ℝ)
  have hcap_pos : 0 < cap := div_pos one_pos hK_pos
  let Heavy : Finset Ω := Finset.univ.filter (fun ω => cap < ρ.prob ω)
  let Light : Finset Ω := Finset.univ.filter (fun ω => ρ.prob ω ≤ cap)
  have hdisj : Disjoint Heavy Light := by
    rw [Finset.disjoint_left]; intro ω h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    linarith
  have hunion : Heavy ∪ Light = Finset.univ := by
    ext ω; simp only [Heavy, Light, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (lt_or_ge cap (ρ.prob ω))
  have hHeavy_lt : Heavy.card < K := by
    by_contra hge
    push Not at hge
    have hsum_gt : (1 : ℝ) < ∑ ω ∈ Heavy, ρ.prob ω := by
      have hne : Heavy.Nonempty := Finset.card_pos.mp (by omega)
      have hstrict : ∑ _ω ∈ Heavy, cap < ∑ ω ∈ Heavy, ρ.prob ω :=
        Finset.sum_lt_sum_of_nonempty hne (fun ω hω => (Finset.mem_filter.mp hω).2)
      have hconst : ∑ _ω ∈ Heavy, cap = (Heavy.card : ℝ) / (K : ℝ) := by
        simp [cap, nsmul_eq_mul, div_eq_mul_inv]
      have h1le : (1 : ℝ) ≤ (Heavy.card : ℝ) / (K : ℝ) := by
        rw [one_le_div hK_pos]; exact_mod_cast hge
      linarith
    have hsum_le : ∑ ω ∈ Heavy, ρ.prob ω ≤ 1 := by
      rw [← ρ.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => ρ.nonneg ω)
    linarith
  let Δ : ℝ := ∑ ω ∈ Heavy, (ρ.prob ω - cap)
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg (fun ω hω => by linarith [(Finset.mem_filter.mp hω).2])
  have hΔ_le_heavy : Δ ≤ ρ.event (fun ω => ω ∈ Heavy) := by
    unfold Δ FinDist.event
    have hfilt : Finset.univ.filter (fun ω => ω ∈ Heavy) = Heavy := by ext ω; simp
    rw [hfilt]
    refine Finset.sum_le_sum (fun ω _ => by linarith)
  have hΔ_le_eps : Δ ≤ ε := hΔ_le_heavy.trans (hsmall Heavy hHeavy_lt)
  let Slack : ℝ := ∑ ω ∈ Light, (cap - ρ.prob ω)
  have hSlack_ge : Δ ≤ Slack := by
    have hdiff : Slack - Δ = (Fintype.card Ω : ℝ) * cap - 1 := by
      unfold Slack Δ
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have hcard_add : (Heavy.card : ℝ) + (Light.card : ℝ) = (Fintype.card Ω : ℝ) := by
        have hnat : Heavy.card + Light.card = Fintype.card Ω := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        exact_mod_cast hnat
      have hprob_add : (∑ ω ∈ Heavy, ρ.prob ω) + (∑ ω ∈ Light, ρ.prob ω) = 1 := by
        rw [← Finset.sum_union hdisj, hunion, ρ.sum_eq_one]
      nlinarith
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) * cap := by
      unfold cap
      rw [mul_one_div, one_le_div hK_pos]
      exact_mod_cast hK_card
    linarith
  by_cases hΔ0 : Δ = 0
  ·
    have hprob_le : ∀ ω, ρ.prob ω ≤ cap := by
      intro ω
      by_contra hgt
      push Not at hgt
      have hmem : ω ∈ Heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hgt⟩
      have hle : ρ.prob ω - cap ≤ Δ :=
        Finset.single_le_sum (f := fun x => ρ.prob x - cap)
          (fun x hx => by linarith [(Finset.mem_filter.mp hx).2]) hmem
      linarith
    refine ⟨ρ, hprob_le, ?_⟩
    have h0 : FinDist.tvd ρ ρ = 0 := by unfold FinDist.tvd; simp
    rw [h0]
    exact hΔ_nn.trans hΔ_le_eps
  ·
    have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
    have hSlack_pos : 0 < Slack := lt_of_lt_of_le hΔ_pos hSlack_ge
    let t : ℝ := Δ / Slack
    have ht_nn : 0 ≤ t := div_nonneg hΔ_pos.le hSlack_pos.le
    have ht_le1 : t ≤ 1 := (div_le_one hSlack_pos).mpr hSlack_ge
    let p' : Ω → ℝ := fun ω =>
      if cap < ρ.prob ω then cap else ρ.prob ω + t * (cap - ρ.prob ω)
    have hp'_nn : ∀ ω, 0 ≤ p' ω := by
      intro ω; unfold p'
      by_cases h : cap < ρ.prob ω
      · simp [h, hcap_pos.le]
      · simp only [h, ↓reduceIte]
        have hle : ρ.prob ω ≤ cap := not_lt.mp h
        have h1 : 0 ≤ t * (cap - ρ.prob ω) := mul_nonneg ht_nn (by linarith)
        linarith [ρ.nonneg ω]
    have hp'_le : ∀ ω, p' ω ≤ cap := by
      intro ω; unfold p'
      by_cases h : cap < ρ.prob ω
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hle : ρ.prob ω ≤ cap := not_lt.mp h
        have h1 : t * (cap - ρ.prob ω) ≤ 1 * (cap - ρ.prob ω) :=
          mul_le_mul_of_nonneg_right ht_le1 (by linarith)
        linarith
    have hp'_sum : ∑ ω : Ω, p' ω = 1 := by
      rw [← hunion, Finset.sum_union hdisj]
      have hH : ∑ ω ∈ Heavy, p' ω = (∑ ω ∈ Heavy, ρ.prob ω) - Δ := by
        have hpt : ∀ ω ∈ Heavy, p' ω = cap := fun ω hω => if_pos (Finset.mem_filter.mp hω).2
        rw [Finset.sum_congr rfl hpt]
        unfold Δ; rw [Finset.sum_sub_distrib]; ring
      have hL : ∑ ω ∈ Light, p' ω = (∑ ω ∈ Light, ρ.prob ω) + Δ := by
        have hpt : ∀ ω ∈ Light, p' ω = ρ.prob ω + t * (cap - ρ.prob ω) := fun ω hω =>
          if_neg (not_lt.mpr (Finset.mem_filter.mp hω).2)
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have htS : t * Slack = Δ := div_mul_cancel₀ Δ hSlack_pos.ne'
        change (∑ ω ∈ Light, ρ.prob ω) + t * Slack = (∑ ω ∈ Light, ρ.prob ω) + Δ
        rw [htS]
      rw [hH, hL]
      have htot : (∑ ω ∈ Heavy, ρ.prob ω) + (∑ ω ∈ Light, ρ.prob ω) = 1 := by
        rw [← Finset.sum_union hdisj, hunion, ρ.sum_eq_one]
      linarith
    let ρ' : FinDist Ω := ⟨p', hp'_nn, hp'_sum⟩
    refine ⟨ρ', hp'_le, ?_⟩
    have htvd : FinDist.tvd ρ ρ' = Δ := by
      unfold FinDist.tvd
      rw [← hunion, Finset.sum_union hdisj]
      have hH : ∑ ω ∈ Heavy, |ρ.prob ω - p' ω| = Δ := by
        unfold Δ
        refine Finset.sum_congr rfl (fun ω hω => ?_)
        have hgt := (Finset.mem_filter.mp hω).2
        have hp' : p' ω = cap := if_pos hgt
        rw [hp', abs_of_pos (by linarith)]
      have hL : ∑ ω ∈ Light, |ρ.prob ω - p' ω| = Δ := by
        have hpt : ∀ ω ∈ Light, |ρ.prob ω - p' ω| = t * (cap - ρ.prob ω) := by
          intro ω hω
          have hle := (Finset.mem_filter.mp hω).2
          have hp' : p' ω = ρ.prob ω + t * (cap - ρ.prob ω) := if_neg (not_lt.mpr hle)
          rw [hp', show ρ.prob ω - (ρ.prob ω + t * (cap - ρ.prob ω)) = -(t * (cap - ρ.prob ω)) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg ht_nn (by linarith))]
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
        exact div_mul_cancel₀ Δ hSlack_pos.ne'
      change (1 / 2 : ℝ) * ((∑ ω ∈ Heavy, |ρ.prob ω - p' ω|) + (∑ ω ∈ Light, |ρ.prob ω - p' ω|)) = Δ
      rw [hH, hL]; ring
    rw [htvd]
    exact hΔ_le_eps
end HeavySetMinEntropy
section PVLosslessCondenser
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem pv_small_set_event_le {n₀ D m h t_hit : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (B : Finset (Fin n₀ → F)) (hB : B.Nonempty)
    (S : Finset (F × (Fin m → F))) (hS : S.card < D * h ^ m) :
    let toPoly : (Fin n₀ → F) → Polynomial F :=
      fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
    let ρ : FinDist (F × (Fin m → F)) :=
      ((FinDist.univUniform (α := F)).prod (FinDist.uniform B hB)).map
        (fun p => pvEval E h m (toPoly p.2) p.1)
    ρ.event (fun pt => pt ∈ S) ≤
      ((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
  intro toPoly ρ
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hev_eq : ρ.event (fun pt => pt ∈ S) =
      ((1 : ℝ) / (B.card : ℝ)) *
        ∑ y ∈ B, ((Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card : ℝ) /
          (Fintype.card F : ℝ) := by
    unfold ρ
    rw [FinDist.event_map]
    unfold FinDist.event FinDist.prod FinDist.univUniform FinDist.uniform
    dsimp only
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.mul_sum]
    have hzero : ∀ y : Fin n₀ → F, y ∉ B →
        (∑ r : F, if pvEval E h m (toPoly y) r ∈ S then
          (1 : ℝ) / (Fintype.card F : ℝ) * (if y ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) else 0) = 0 := by
      intro y hy; refine Finset.sum_eq_zero (fun r _ => by simp [hy])
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun y _ hy => hzero y hy)]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hpt : ∀ r : F,
        (if pvEval E h m (toPoly y) r ∈ S then
          (1 : ℝ) / (Fintype.card F : ℝ) * (if y ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) else 0) =
        ((1 : ℝ) / (B.card : ℝ)) * ((1 : ℝ) / (Fintype.card F : ℝ)) *
          (if pvEval E h m (toPoly y) r ∈ S then (1 : ℝ) else 0) := by
      intro r; by_cases hmem : pvEval E h m (toPoly y) r ∈ S <;> simp [hy, hmem]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_boole]
    ring
  rw [hev_eq]
  let BadY := Finset.univ.filter (fun coeff : Fin n₀ → F =>
    t_hit ≤ (Finset.univ.filter (fun r : F => pvEval E h m (toPoly coeff) r ∈ S)).card)
  have hBad_card : BadY.card ≤ h ^ m :=
    pv_list_size_bound E hE_monic hE_irred hE_deg hD hDn hh ht S hS
  have hterm_le : ∀ y ∈ B,
      ((Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card : ℝ) / (Fintype.card F : ℝ) ≤
      (if y ∈ BadY then (1 : ℝ) else (0 : ℝ)) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
    intro y _
    by_cases hbad : y ∈ BadY
    · simp only [hbad, ↓reduceIte]
      have h1 : ((Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
        rw [div_le_one hF_pos]
        exact_mod_cast (Finset.card_le_univ _)
      have hnn : 0 ≤ (t_hit : ℝ) / (Fintype.card F : ℝ) := by positivity
      linarith
    · simp only [hbad, ↓reduceIte, zero_add]
      have hlt : (Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card < t_hit := by
        simp only [BadY, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hbad
        exact hbad
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hF_pos.le
  calc
    ((1 : ℝ) / (B.card : ℝ)) *
        ∑ y ∈ B, ((Finset.univ.filter (fun r : F => pvEval E h m (toPoly y) r ∈ S)).card : ℝ) / (Fintype.card F : ℝ)
      ≤ ((1 : ℝ) / (B.card : ℝ)) *
          ∑ y ∈ B, ((if y ∈ BadY then (1 : ℝ) else (0 : ℝ)) + (t_hit : ℝ) / (Fintype.card F : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = ((1 : ℝ) / (B.card : ℝ)) *
          (((B.filter (fun y => y ∈ BadY)).card : ℝ) + (B.card : ℝ) * ((t_hit : ℝ) / (Fintype.card F : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((1 : ℝ) / (B.card : ℝ)) *
          (((h ^ m : ℕ) : ℝ) + (B.card : ℝ) * ((t_hit : ℝ) / (Fintype.card F : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle : (B.filter (fun y => y ∈ BadY)).card ≤ h ^ m :=
          (Finset.card_le_card (fun y hy => (Finset.mem_filter.mp hy).2)).trans hBad_card
        linarith [show ((B.filter (fun y => y ∈ BadY)).card : ℝ) ≤ ((h ^ m : ℕ) : ℝ) by exact_mod_cast hle]
    _ = ((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
        field_simp [hB_pos.ne']
theorem pv_lossless_condenser_tvd {n₀ D m h t_hit : ℕ}
    (E : Polynomial F) (hE_monic : E.Monic) (hE_irred : Irreducible E)
    (hE_deg : E.natDegree = n₀)
    (hD : 0 < D) (hDn : D ≤ n₀) (hh : 0 < h)
    (ht : D + m * (h - 1) * n₀ ≤ t_hit)
    (hK_card : D * h ^ m ≤ Fintype.card (F × (Fin m → F)))
    (B : Finset (Fin n₀ → F)) (hB : B.Nonempty) :
    let toPoly : (Fin n₀ → F) → Polynomial F :=
      fun coeff => ∑ j : Fin n₀, Polynomial.C (coeff j) * Polynomial.X ^ j.val
    let ρ : FinDist (F × (Fin m → F)) :=
      ((FinDist.univUniform (α := F)).prod (FinDist.uniform B hB)).map
        (fun p => pvEval E h m (toPoly p.2) p.1)
    ∃ ρ' : FinDist (F × (Fin m → F)),
      (∀ pt, ρ'.prob pt ≤ (1 : ℝ) / ((D * h ^ m : ℕ) : ℝ)) ∧
      FinDist.tvd ρ ρ' ≤
        ((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ) := by
  intro toPoly ρ
  have hK1 : 1 ≤ D * h ^ m := Nat.mul_pos hD (Nat.pow_pos hh)
  exact exists_minEntropy_close_of_heavy_bound ρ (D * h ^ m)
    (((h ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ))
    hK1 hK_card
    (fun S hS => pv_small_set_event_le E hE_monic hE_irred hE_deg hD hDn hh ht B hB S hS)
end PVLosslessCondenser
end Erdos78CZ16
end

section
open scoped BigOperators
open Finset Polynomial ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16 LeafA
namespace LeafC
noncomputable def polyOfNat (k n₀ p : ℕ) : Polynomial (BinField k) :=
  ∑ j : Fin n₀,
    Polynomial.C (binFieldOfNat k ((p / 2 ^ (j.val * bfWidth k)) % 2 ^ bfWidth k)) *
      Polynomial.X ^ j.val
lemma polyOfNat_coeff (k n₀ p j : ℕ) :
    (polyOfNat k n₀ p).coeff j =
      if j < n₀ then binFieldOfNat k ((p / 2 ^ (j * bfWidth k)) % 2 ^ bfWidth k) else 0 := by
  unfold polyOfNat
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < n₀
  · rw [if_pos hj]
    rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n₀)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro i _ hi
      have hne : j ≠ i.val := fun h => hi (Fin.ext h.symm)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hne : j ≠ i.val := by have := i.isLt; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
lemma polyOfNat_natDegree_lt (k n₀ p : ℕ) (hn₀ : 0 < n₀) :
    (polyOfNat k n₀ p).natDegree < n₀ := by
  by_cases h0 : polyOfNat k n₀ p = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hn₀
  · by_contra hge
    have hne := Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [Polynomial.leadingCoeff, polyOfNat_coeff, if_neg hge] at hne
    exact hne rfl
lemma polyOfNat_eval_eq_gf2PolyEval (k d p s : ℕ) :
    (polyOfNat k (d + 1) p).eval (binFieldOfNat k s) =
      binFieldOfNat k (gf2PolyEval k d p s) := by
  rw [binFieldOfNat_gf2PolyEval]
  unfold polyOfNat fieldPolyEval
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
lemma packVec_lt (L : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < 2 ^ L) →
    ∑ j ∈ Finset.range n, f j * 2 ^ (j * L) < 2 ^ (n * L)
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Finset.sum_range_succ]
    have hlow := packVec_lt L n f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have htop : f n + 1 ≤ 2 ^ L := hf n (Nat.lt_succ_self n)
    have hmul : (f n + 1) * 2 ^ (n * L) ≤ 2 ^ L * 2 ^ (n * L) := Nat.mul_le_mul_right _ htop
    rw [add_mul, one_mul, ← pow_add] at hmul
    have hexp : L + n * L = (n + 1) * L := by ring
    rw [hexp] at hmul
    omega
lemma packVec_div_mod (L n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2 ^ L) {i : ℕ} (hi : i < n) :
    ((∑ j ∈ Finset.range n, f j * 2 ^ (j * L)) / 2 ^ (i * L)) % 2 ^ L = f i := by
  have hsplit1 : ∑ j ∈ Finset.range n, f j * 2 ^ (j * L) =
      (∑ j ∈ Finset.range i, f j * 2 ^ (j * L)) +
      (f i * 2 ^ (i * L) + ∑ j ∈ Finset.Ico (i + 1) n, f j * 2 ^ (j * L)) := by
    have h1 : Finset.range n = Finset.range (i + 1) ∪ Finset.Ico (i + 1) n := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range (i + 1)) (Finset.Ico (i + 1) n) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [h1, Finset.sum_union hd, Finset.sum_range_succ, add_assoc]
  have hlow_lt : ∑ j ∈ Finset.range i, f j * 2 ^ (j * L) < 2 ^ (i * L) :=
    packVec_lt L i f (fun j hj => hf j (lt_trans hj hi))
  have hhi_dvd : 2 ^ ((i + 1) * L) ∣ ∑ j ∈ Finset.Ico (i + 1) n, f j * 2 ^ (j * L) := by
    refine Finset.dvd_sum (fun j hj => ?_)
    have hj_ge : i + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right L hj_ge)) _
  obtain ⟨Q, hQ⟩ := hhi_dvd
  have hQ' : ∑ j ∈ Finset.Ico (i + 1) n, f j * 2 ^ (j * L) = (Q * 2 ^ L) * 2 ^ (i * L) := by
    rw [hQ, show (i + 1) * L = L + i * L by ring, pow_add]; ring
  rw [hsplit1, hQ']
  have hcomb : (∑ j ∈ Finset.range i, f j * 2 ^ (j * L)) +
      (f i * 2 ^ (i * L) + Q * 2 ^ L * 2 ^ (i * L)) =
      (∑ j ∈ Finset.range i, f j * 2 ^ (j * L)) + (f i + Q * 2 ^ L) * 2 ^ (i * L) := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow_lt, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf i hi)]
def pvSquareMod (k r p : ℕ) : ℕ :=
  let L := bfWidth k
  let n₀ := 3 ^ r
  ∑ j ∈ Finset.range n₀,
    (if j % 2 = 0 then
      let c := (p / 2 ^ ((j / 2) * L)) % 2 ^ L
      gf2Mul k c c
    else
      let c := (p / 2 ^ (((j + n₀) / 2) * L)) % 2 ^ L
      gf2MulX k (gf2Mul k c c)) * 2 ^ (j * L)
lemma pvSquareMod_lt (k r p : ℕ) : pvSquareMod k r p < 2 ^ (3 ^ r * bfWidth k) := by
  unfold pvSquareMod
  refine packVec_lt (bfWidth k) (3 ^ r) _ (fun j _ => ?_)
  split_ifs
  · exact gf2Mul_lt k _ _
  · exact gf2MulX_lt k _
lemma three_pow_odd (r : ℕ) : 3 ^ r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega
lemma binField_sq_add (k : ℕ) (a b : BinField k) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : a * b + a * b = 0 := by
    simpa [two_mul] using binField_add_self k (a * b)
  calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, add_zero]
lemma binField_poly_sq_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → Polynomial (BinField k)) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have h2 : ∀ p : Polynomial (BinField k), p + p = 0 := by
      intro p; ext n; rw [Polynomial.coeff_add, Polynomial.coeff_zero]; exact binField_add_self k _
    calc (f a + ∑ x ∈ s, f x) ^ 2
        = (f a) ^ 2 + (f a * ∑ x ∈ s, f x + f a * ∑ x ∈ s, f x) + (∑ x ∈ s, f x) ^ 2 := by ring
      _ = (f a) ^ 2 + (∑ x ∈ s, f x) ^ 2 := by rw [h2, add_zero]
lemma binField_neg_eq (k : ℕ) (a : BinField k) : -a = a :=
  (eq_neg_of_add_eq_zero_left (binField_add_self k a)).symm
lemma polyOfNat_pvSquareMod (k r p : ℕ) :
    polyOfNat k (3 ^ r) (pvSquareMod k r p) =
      (polyOfNat k (3 ^ r) p) ^ 2 %ₘ binFieldBinomial k r := by
  set L := bfWidth k
  set n₀ := 3 ^ r
  set E := binFieldBinomial k r
  set α := binFieldGen k
  have hn₀_pos : 0 < n₀ := by positivity
  have hodd : n₀ % 2 = 1 := three_pow_odd r
  have hE_monic : E.Monic := binFieldBinomial_monic k r
  have hE_deg : E.natDegree = n₀ := binFieldBinomial_natDegree k r
  let c (i : ℕ) : BinField k := binFieldOfNat k ((p / 2 ^ (i * L)) % 2 ^ L)
  have hsq : (polyOfNat k n₀ p) ^ 2 =
      ∑ i : Fin n₀, Polynomial.C ((c i.val) ^ 2) * Polynomial.X ^ (2 * i.val) := by
    unfold polyOfNat
    rw [binField_poly_sq_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm i.val 2]
  let Q : Polynomial (BinField k) :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => n₀ ≤ 2 * i.val),
      Polynomial.C ((c i.val) ^ 2) * Polynomial.X ^ (2 * i.val - n₀)
  have hdiv_eq : (polyOfNat k n₀ p) ^ 2 = Q * E + polyOfNat k n₀ (pvSquareMod k r p) := by
    have hcoeff_pv : ∀ j < n₀,
        (polyOfNat k n₀ (pvSquareMod k r p)).coeff j =
          if j % 2 = 0 then (c (j / 2)) ^ 2 else (c ((j + n₀) / 2)) ^ 2 * α := by
      intro j hj
      rw [polyOfNat_coeff, if_pos hj]
      have hdm := packVec_div_mod L n₀ (fun j =>
        if j % 2 = 0 then gf2Mul k ((p / 2 ^ ((j / 2) * L)) % 2 ^ L) ((p / 2 ^ ((j / 2) * L)) % 2 ^ L)
        else gf2MulX k (gf2Mul k ((p / 2 ^ (((j + n₀) / 2) * L)) % 2 ^ L) ((p / 2 ^ (((j + n₀) / 2) * L)) % 2 ^ L)))
        (fun j _ => by split_ifs <;> [exact gf2Mul_lt k _ _; exact gf2MulX_lt k _]) hj
      change binFieldOfNat k (((pvSquareMod k r p) / 2 ^ (j * L)) % 2 ^ L) = _
      rw [show ((pvSquareMod k r p) / 2 ^ (j * L)) % 2 ^ L = _ from hdm]
      split_ifs
      · rw [binFieldOfNat_gf2Mul, sq]
      · rw [binFieldOfNat_gf2MulX, binFieldOfNat_gf2Mul, sq]; rfl
    have hQE : Q * E =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => n₀ ≤ 2 * i.val),
          Polynomial.C ((c i.val) ^ 2) * Polynomial.X ^ (2 * i.val)) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => n₀ ≤ 2 * i.val),
          Polynomial.C ((c i.val) ^ 2 * α) * Polynomial.X ^ (2 * i.val - n₀)) := by
      dsimp only [Q, E, binFieldBinomial]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hge : n₀ ≤ 2 * i.val := (Finset.mem_filter.mp hi).2
      rw [mul_sub, mul_assoc, ← pow_add, Nat.sub_add_cancel hge, Polynomial.C_mul]
      ring
    have hrem_eq : polyOfNat k n₀ (pvSquareMod k r p) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => 2 * i.val < n₀),
          Polynomial.C ((c i.val) ^ 2) * Polynomial.X ^ (2 * i.val)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => n₀ ≤ 2 * i.val),
          Polynomial.C ((c i.val) ^ 2 * α) * Polynomial.X ^ (2 * i.val - n₀)) := by
      ext j
      rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      by_cases hj : j < n₀
      · rw [hcoeff_pv j hj]
        by_cases hev : j % 2 = 0
        · rw [if_pos hev]
          have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => 2 * i.val < n₀),
              (Polynomial.C ((c i.val) ^ 2) * Polynomial.X ^ (2 * i.val)).coeff j) = (c (j / 2)) ^ 2 := by
            rw [Finset.sum_eq_single (⟨j / 2, by omega⟩ : Fin n₀)]
            · dsimp only
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos (by omega), mul_one]
            · intro i _ hne
              have hi_ne : i.val ≠ j / 2 := fun h => hne (Fin.ext h)
              have hne' : j ≠ 2 * i.val := by omega
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne', mul_zero]
            · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) hnot
          have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => n₀ ≤ 2 * i.val),
              (Polynomial.C ((c i.val) ^ 2 * α) * Polynomial.X ^ (2 * i.val - n₀)).coeff j) = 0 := by
            refine Finset.sum_eq_zero (fun i hi => ?_)
            have hge := (Finset.mem_filter.mp hi).2
            have hne : j ≠ 2 * i.val - n₀ := by omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
          rw [h1, h2, add_zero]
        · rw [if_neg hev]
          have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => 2 * i.val < n₀),
              (Polynomial.C ((c i.val) ^ 2) * Polynomial.X ^ (2 * i.val)).coeff j) = 0 := by
            refine Finset.sum_eq_zero (fun i _ => ?_)
            have hne : j ≠ 2 * i.val := by omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
          have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => n₀ ≤ 2 * i.val),
              (Polynomial.C ((c i.val) ^ 2 * α) * Polynomial.X ^ (2 * i.val - n₀)).coeff j) = (c ((j + n₀) / 2)) ^ 2 * α := by
            rw [Finset.sum_eq_single (⟨(j + n₀) / 2, by omega⟩ : Fin n₀)]
            · dsimp only
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos (by omega), mul_one]
            · intro i hi hne
              have hge := (Finset.mem_filter.mp hi).2
              have hi_ne : i.val ≠ (j + n₀) / 2 := fun h => hne (Fin.ext h)
              have hne' : j ≠ 2 * i.val - n₀ := by omega
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne', mul_zero]
            · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) hnot
          rw [h1, h2, zero_add]
      · rw [polyOfNat_coeff, if_neg hj]
        have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => 2 * i.val < n₀),
            (Polynomial.C ((c i.val) ^ 2) * Polynomial.X ^ (2 * i.val)).coeff j) = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have hlt := (Finset.mem_filter.mp hi).2
          have hne : j ≠ 2 * i.val := by omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
        have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n₀ => n₀ ≤ 2 * i.val),
            (Polynomial.C ((c i.val) ^ 2 * α) * Polynomial.X ^ (2 * i.val - n₀)).coeff j) = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have hlt := i.isLt
          have hne : j ≠ 2 * i.val - n₀ := by omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
        rw [h1, h2, add_zero]
    rw [hQE, hrem_eq, hsq]
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n₀ => 2 * i.val < n₀)
      (fun i : Fin n₀ => Polynomial.C ((c i.val) ^ 2) * Polynomial.X ^ (2 * i.val))).symm
    have hnot : Finset.univ.filter (fun i : Fin n₀ => ¬ 2 * i.val < n₀) =
        Finset.univ.filter (fun i : Fin n₀ => n₀ ≤ 2 * i.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hnot] at hpart
    rw [hpart]; abel
  have hdeg : (polyOfNat k n₀ (pvSquareMod k r p)).degree < E.degree := by
    rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
    by_cases h0 : polyOfNat k n₀ (pvSquareMod k r p) = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n₀
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (polyOfNat_natDegree_lt k n₀ _ hn₀_pos)
  have hQE_zero : (Q * E) %ₘ E = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr ⟨Q, mul_comm _ _⟩
  rw [hdiv_eq, Polynomial.add_modByMonic, hQE_zero,
    zero_add, (Polynomial.modByMonic_eq_self_iff hE_monic).mpr hdeg]
def pvFrobPow (k r : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p % 2 ^ (3 ^ r * bfWidth k)
  | b + 1, p => pvSquareMod k r (pvFrobPow k r b p)
lemma pvFrobPow_lt (k r b p : ℕ) : pvFrobPow k r b p < 2 ^ (3 ^ r * bfWidth k) := by
  cases b with
  | zero => exact Nat.mod_lt _ (by positivity)
  | succ b => exact pvSquareMod_lt k r _
lemma polyOfNat_mod_total (k n₀ p : ℕ) :
    polyOfNat k n₀ (p % 2 ^ (n₀ * bfWidth k)) = polyOfNat k n₀ p := by
  unfold polyOfNat
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 2
  have hle : j.val * bfWidth k + bfWidth k ≤ n₀ * bfWidth k := by
    have : j.val + 1 ≤ n₀ := j.isLt
    have := Nat.mul_le_mul_right (bfWidth k) this
    linarith
  have hdvd : 2 ^ (j.val * bfWidth k + bfWidth k) ∣ 2 ^ (n₀ * bfWidth k) := Nat.pow_dvd_pow 2 hle
  obtain ⟨q, hq⟩ := hdvd
  have hmod : (p % 2 ^ (n₀ * bfWidth k)) / 2 ^ (j.val * bfWidth k) % 2 ^ bfWidth k =
      (p / 2 ^ (j.val * bfWidth k)) % 2 ^ bfWidth k := by
    have hsplit : p = p % 2 ^ (n₀ * bfWidth k) + 2 ^ (n₀ * bfWidth k) * (p / 2 ^ (n₀ * bfWidth k)) := by
      have := Nat.div_add_mod p (2 ^ (n₀ * bfWidth k)); omega
    have hmul_eq : 2 ^ (n₀ * bfWidth k) * (p / 2 ^ (n₀ * bfWidth k)) =
        (q * (p / 2 ^ (n₀ * bfWidth k)) * 2 ^ bfWidth k) * 2 ^ (j.val * bfWidth k) := by
      rw [hq, pow_add]; ring
    conv_rhs => rw [hsplit, hmul_eq]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
  rw [hmod]
lemma polyOfNat_pvFrobPow (k r b p : ℕ) :
    polyOfNat k (3 ^ r) (pvFrobPow k r b p) =
      (polyOfNat k (3 ^ r) p) ^ (2 ^ b) %ₘ binFieldBinomial k r := by
  set E := binFieldBinomial k r
  have hE_monic : E.Monic := binFieldBinomial_monic k r
  have hE_deg : E.natDegree = 3 ^ r := binFieldBinomial_natDegree k r
  induction b with
  | zero =>
    dsimp only [pvFrobPow]
    rw [pow_zero, pow_one, polyOfNat_mod_total]
    symm
    refine (Polynomial.modByMonic_eq_self_iff hE_monic).mpr ?_
    rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
    by_cases h0 : polyOfNat k (3 ^ r) p = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (polyOfNat_natDegree_lt k (3 ^ r) p (by positivity))
  | succ b ih =>
    dsimp only [pvFrobPow]
    rw [polyOfNat_pvSquareMod, ih]
    have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := by rw [pow_succ]
    rw [hpow, pow_mul]
    have hmod_sq (a : Polynomial (BinField k)) : (a %ₘ E) ^ 2 %ₘ E = a ^ 2 %ₘ E := by
      have hdiv := Polynomial.modByMonic_add_div a E
      have ha : a = a %ₘ E + E * (a /ₘ E) := hdiv.symm
      conv_rhs => rw [ha]
      have hsq_exp : (a %ₘ E + E * (a /ₘ E)) ^ 2 =
          (a %ₘ E) ^ 2 + (2 * (a %ₘ E) * (a /ₘ E) + E * (a /ₘ E) ^ 2) * E := by ring
      have hzero : ((2 * (a %ₘ E) * (a /ₘ E) + E * (a /ₘ E) ^ 2) * E) %ₘ E = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr ⟨_, mul_comm _ _⟩
      rw [hsq_exp, Polynomial.add_modByMonic, hzero, add_zero]
    exact hmod_sq _
def pvPolyIter (k r b x : ℕ) : ℕ → ℕ
  | 0 => x % 2 ^ (3 ^ r * bfWidth k)
  | i + 1 => pvFrobPow k r b (pvPolyIter k r b x i)
lemma pvPolyIter_lt (k r b x i : ℕ) : pvPolyIter k r b x i < 2 ^ (3 ^ r * bfWidth k) := by
  cases i with
  | zero => exact Nat.mod_lt _ (by positivity)
  | succ i => exact pvFrobPow_lt k r b _
lemma polyOfNat_pvPolyIter (k r b x i : ℕ) :
    polyOfNat k (3 ^ r) (pvPolyIter k r b x i) =
      pvPoly (binFieldBinomial k r) (2 ^ b) (polyOfNat k (3 ^ r) x) i := by
  set E := binFieldBinomial k r
  have hE_monic : E.Monic := binFieldBinomial_monic k r
  have hE_deg : E.natDegree = 3 ^ r := binFieldBinomial_natDegree k r
  unfold pvPoly
  induction i with
  | zero =>
    dsimp only [pvPolyIter]
    rw [pow_zero, pow_one, polyOfNat_mod_total]
    symm
    refine (Polynomial.modByMonic_eq_self_iff hE_monic).mpr ?_
    rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
    by_cases h0 : polyOfNat k (3 ^ r) x = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (polyOfNat_natDegree_lt k (3 ^ r) x (by positivity))
  | succ i ih =>
    dsimp only [pvPolyIter]
    rw [polyOfNat_pvFrobPow, ih, pow_succ, pow_mul]
    have hmod_pow : ∀ (q : ℕ) (a : Polynomial (BinField k)), (a %ₘ E) ^ q %ₘ E = a ^ q %ₘ E := by
      intro q a
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [pow_succ, pow_succ]
        have hmul (u v : Polynomial (BinField k)) : (u * v) %ₘ E = ((u %ₘ E) * (v %ₘ E)) %ₘ E := by
          have hu : u = u %ₘ E + E * (u /ₘ E) := (Polynomial.modByMonic_add_div u E).symm
          have hv : v = v %ₘ E + E * (v /ₘ E) := (Polynomial.modByMonic_add_div v E).symm
          conv_lhs => rw [hu, hv]
          have hexp : (u %ₘ E + E * (u /ₘ E)) * (v %ₘ E + E * (v /ₘ E)) =
              (u %ₘ E) * (v %ₘ E) + ((u %ₘ E) * (v /ₘ E) + (u /ₘ E) * (v %ₘ E) + E * (u /ₘ E) * (v /ₘ E)) * E := by ring
          have hzero : (((u %ₘ E) * (v /ₘ E) + (u /ₘ E) * (v %ₘ E) + E * (u /ₘ E) * (v /ₘ E)) * E) %ₘ E = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr ⟨_, mul_comm _ _⟩
          rw [hexp, Polynomial.add_modByMonic, hzero, add_zero]
        have hmod_idem (a : Polynomial (BinField k)) : (a %ₘ E) %ₘ E = a %ₘ E :=
          (Polynomial.modByMonic_eq_self_iff hE_monic).mpr (Polynomial.degree_modByMonic_lt a hE_monic)
        rw [hmul, ihq, hmod_idem, ← hmul]
    exact hmod_pow (2 ^ b) _
def pvEvalNat (k r b m x s : ℕ) : ℕ :=
  let L := bfWidth k
  ∑ i ∈ Finset.range m,
    gf2PolyEval k (3 ^ r - 1) (pvPolyIter k r b x i) s * 2 ^ (i * L)
lemma pvEvalNat_lt (k r b m x s : ℕ) : pvEvalNat k r b m x s < 2 ^ (m * bfWidth k) :=
  packVec_lt (bfWidth k) m _ (fun _ _ => gf2PolyEval_lt _ _ _ _)
lemma pvEvalNat_coord_eq (k r b m x s : ℕ) (i : Fin m) :
    binFieldOfNat k ((pvEvalNat k r b m x s / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) =
      (pvEval (binFieldBinomial k r) (2 ^ b) m (polyOfNat k (3 ^ r) x) (binFieldOfNat k s)).2 i := by
  unfold pvEvalNat pvEval
  dsimp only
  rw [packVec_div_mod (bfWidth k) m _ (fun _ _ => gf2PolyEval_lt _ _ _ _) i.isLt]
  rw [← polyOfNat_eval_eq_gf2PolyEval]
  have hn₀ : 3 ^ r - 1 + 1 = 3 ^ r := Nat.sub_add_cancel (Nat.one_le_pow r 3 (by decide))
  rw [hn₀, polyOfNat_pvPolyIter]
section PVRuns
variable [CohenPTToolkit]
variable {X A : Type} [BitstringEncoding A] {e : X → A}
lemma runs_pvSquareMod {k r p : X → ℕ}
    (hk : Runs e k) (hr : Runs e r) (hp : Runs e p)
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hn0_le : ∀ s, 3 ^ r s ≤ len (e s))
    (hn0L_le : ∀ s, 3 ^ r s * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => pvSquareMod (k s) (r s) (p s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s; omega
  have hr_le : ∀ s, r s ≤ len (e s) := fun s => by
    have h1 : r s < 3 ^ r s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 := hn0_le s; omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL := runs_bfWidth hk hk_le hlen2
  have hn0 := runs_pow3 hr hr_le hlen2
  have h2L := Runs.two hL hL_le hlen1
  unfold pvSquareMod
  let N : X → ℕ := fun s => 3 ^ r s
  have hkW := hk.weaken N
  have hpW := hp.weaken N
  have hLW := hL.weaken N
  have hn0W := hn0.weaken N
  have h2LW := h2L.weaken N
  have hL_leW : ∀ t : Domain N, bfWidth (k t.1) ≤ len (index e N t) :=
    fun t => (hL_le t.1).trans (indlen e N t)
  have hlen1W : ∀ t : Domain N, 0 < len (index e N t) :=
    fun t => lt_of_lt_of_le (hlen1 t.1) (indlen e N t)
  have hlen2W : ∀ t : Domain N, 2 ≤ len (index e N t) :=
    fun t => (hlen2 t.1).trans (indlen e N t)
  have heven : Runs (index e N) (fun t => decide (t.2.val % 2 = 0)) :=
    (ix.mod (Runs.const 2)).eq (Runs.const 0)
  have hexpEven : Runs (index e N) (fun t => (t.2.val / 2) * bfWidth (k t.1)) :=
    (ix.div (Runs.const 2)).mul hLW
  have hexpEven_le : ∀ t : Domain N, (t.2.val / 2) * bfWidth (k t.1) ≤ len (index e N t) := by
    intro t
    have h1 : t.2.val / 2 ≤ 3 ^ r t.1 := le_trans (Nat.div_le_self _ _) (le_of_lt t.2.isLt)
    exact ((Nat.mul_le_mul_right _ h1).trans (hn0L_le t.1)).trans (indlen e N t)
  have hcEven : Runs (index e N) (fun t => (p t.1 / 2 ^ ((t.2.val / 2) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)) :=
    (hpW.div (Runs.two hexpEven hexpEven_le hlen1W)).mod h2LW
  have hmEven := runs_gf2Mul hkW hcEven hcEven hL_leW hlen2W
  have hexpOdd : Runs (index e N) (fun t => ((t.2.val + 3 ^ r t.1) / 2) * bfWidth (k t.1)) :=
    ((ix.add hn0W).div (Runs.const 2)).mul hLW
  have hexpOdd_le : ∀ t : Domain N, ((t.2.val + 3 ^ r t.1) / 2) * bfWidth (k t.1) ≤ len (index e N t) := by
    intro t
    have hlt : t.2.val < 3 ^ r t.1 := t.2.isLt
    have h1 : (t.2.val + 3 ^ r t.1) / 2 ≤ 3 ^ r t.1 := by omega
    exact ((Nat.mul_le_mul_right _ h1).trans (hn0L_le t.1)).trans (indlen e N t)
  have hcOdd : Runs (index e N) (fun t => (p t.1 / 2 ^ (((t.2.val + 3 ^ r t.1) / 2) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)) :=
    (hpW.div (Runs.two hexpOdd hexpOdd_le hlen1W)).mod h2LW
  have hmOdd := runs_gf2MulX hkW (runs_gf2Mul hkW hcOdd hcOdd hL_leW hlen2W) hL_leW hlen2W
  have hshift : Runs (index e N) (fun t => t.2.val * bfWidth (k t.1)) := ix.mul hLW
  have hshift_le : ∀ t : Domain N, t.2.val * bfWidth (k t.1) ≤ len (index e N t) := by
    intro t
    exact ((Nat.mul_le_mul_right _ (le_of_lt t.2.isLt)).trans (hn0L_le t.1)).trans (indlen e N t)
  have h2shift := Runs.two hshift hshift_le hlen1W
  have hterm : Runs (index e N) (fun t =>
      (if t.2.val % 2 = 0 then
        gf2Mul (k t.1) ((p t.1 / 2 ^ ((t.2.val / 2) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1))
          ((p t.1 / 2 ^ ((t.2.val / 2) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1))
      else
        gf2MulX (k t.1) (gf2Mul (k t.1) ((p t.1 / 2 ^ (((t.2.val + 3 ^ r t.1) / 2) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1))
          ((p t.1 / 2 ^ (((t.2.val + 3 ^ r t.1) / 2) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)))) *
        2 ^ (t.2.val * bfWidth (k t.1))) :=
    ((heven.branch hmEven hmOdd).mul h2shift).eqv (fun t => by simp only [decide_eq_true_eq])
  refine Runs.sum hn0 hn0_le hterm ?_
  intro s j hj
  have hcoeff_lt : (if j % 2 = 0 then gf2Mul (k s) ((p s / 2 ^ ((j / 2) * bfWidth (k s))) % 2 ^ bfWidth (k s))
      ((p s / 2 ^ ((j / 2) * bfWidth (k s))) % 2 ^ bfWidth (k s))
    else gf2MulX (k s) (gf2Mul (k s) ((p s / 2 ^ (((j + 3 ^ r s) / 2) * bfWidth (k s))) % 2 ^ bfWidth (k s))
      ((p s / 2 ^ (((j + 3 ^ r s) / 2) * bfWidth (k s))) % 2 ^ bfWidth (k s)))) < 2 ^ bfWidth (k s) := by
    split_ifs <;> [exact gf2Mul_lt _ _ _; exact gf2MulX_lt _ _]
  have hmul : _ * 2 ^ (j * bfWidth (k s)) ≤ 2 ^ bfWidth (k s) * 2 ^ (j * bfWidth (k s)) :=
    Nat.mul_le_mul_right _ (le_of_lt hcoeff_lt)
  rw [← pow_add] at hmul
  have hexp : bfWidth (k s) + j * bfWidth (k s) ≤ len (e s) := by
    have h1 : (j + 1) * bfWidth (k s) ≤ 3 ^ r s * bfWidth (k s) := Nat.mul_le_mul_right _ hj
    have h2 := hn0L_le s
    linarith
  exact hmul.trans (Nat.pow_le_pow_right (by decide) hexp)
lemma runs_pvFrobPow {k r b p : X → ℕ}
    (hk : Runs e k) (hr : Runs e r) (hb : Runs e b) (hp : Runs e p)
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hn0_le : ∀ s, 3 ^ r s ≤ len (e s))
    (hn0L_le : ∀ s, 3 ^ r s * bfWidth (k s) ≤ len (e s))
    (hb_le : ∀ s, b s ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => pvFrobPow (k s) (r s) (b s) (p s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s; omega
  have hr_le : ∀ s, r s ≤ len (e s) := fun s => by
    have h1 : r s < 3 ^ r s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 := hn0_le s; omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL := runs_bfWidth hk hk_le hlen2
  have hn0 := runs_pow3 hr hr_le hlen2
  have h2n0L := Runs.two (hn0.mul hL) hn0L_le hlen1
  let f : X → ℕ → ℕ := fun s i => pvFrobPow (k s) (r s) i (p s)
  refine (Runs.loop (f := f) hb hb_le ?_ ?_ ?_).eqv (fun _ => rfl)
  · exact (hp.mod h2n0L).eqv (fun _ => rfl)
  · exact (runs_pvSquareMod (hk.up b f) (hr.up b f) acc
      (fun t => (hL_le t.1).trans (extlen e b f t))
      (fun t => (hn0_le t.1).trans (extlen e b f t))
      (fun t => (hn0L_le t.1).trans (extlen e b f t))
      (fun t => (hlen2 t.1).trans (extlen e b f t))).eqv (fun _ => rfl)
  · intro s i _
    have h1 : f s (i + 1) < 2 ^ (3 ^ r s * bfWidth (k s)) := pvSquareMod_lt _ _ _
    have h2 : 2 ^ (3 ^ r s * bfWidth (k s)) ≤ 2 ^ (2 * len (e s)) :=
      Nat.pow_le_pow_right (by decide) (by have := hn0L_le s; omega)
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 (bound_two (len (e s)))))
lemma runs_pvPolyIter {k r b x i : X → ℕ}
    (hk : Runs e k) (hr : Runs e r) (hb : Runs e b) (hx : Runs e x) (hi : Runs e i)
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hn0_le : ∀ s, 3 ^ r s ≤ len (e s))
    (hn0L_le : ∀ s, 3 ^ r s * bfWidth (k s) ≤ len (e s))
    (hb_le : ∀ s, b s ≤ len (e s))
    (hi_le : ∀ s, i s ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => pvPolyIter (k s) (r s) (b s) (x s) (i s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s; omega
  have hr_le : ∀ s, r s ≤ len (e s) := fun s => by
    have h1 : r s < 3 ^ r s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 := hn0_le s; omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL := runs_bfWidth hk hk_le hlen2
  have hn0 := runs_pow3 hr hr_le hlen2
  have h2n0L := Runs.two (hn0.mul hL) hn0L_le hlen1
  let f : X → ℕ → ℕ := fun s j => pvPolyIter (k s) (r s) (b s) (x s) j
  refine (Runs.loop (f := f) hi hi_le ?_ ?_ ?_).eqv (fun _ => rfl)
  · exact (hx.mod h2n0L).eqv (fun _ => rfl)
  · exact (runs_pvFrobPow (hk.up i f) (hr.up i f) (hb.up i f) acc
      (fun t => (hL_le t.1).trans (extlen e i f t))
      (fun t => (hn0_le t.1).trans (extlen e i f t))
      (fun t => (hn0L_le t.1).trans (extlen e i f t))
      (fun t => (hb_le t.1).trans (extlen e i f t))
      (fun t => (hlen2 t.1).trans (extlen e i f t))).eqv (fun _ => rfl)
  · intro s j _
    have h1 : f s (j + 1) < 2 ^ (3 ^ r s * bfWidth (k s)) := pvFrobPow_lt _ _ _ _
    have h2 : 2 ^ (3 ^ r s * bfWidth (k s)) ≤ 2 ^ (2 * len (e s)) :=
      Nat.pow_le_pow_right (by decide) (by have := hn0L_le s; omega)
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 (bound_two (len (e s)))))
lemma runs_pvEvalNat {k r b m x s : X → ℕ}
    (hk : Runs e k) (hr : Runs e r) (hb : Runs e b) (hm : Runs e m) (hx : Runs e x) (hs : Runs e s)
    (hL_le : ∀ u, bfWidth (k u) ≤ len (e u))
    (hn0_le : ∀ u, 3 ^ r u ≤ len (e u))
    (hn0L_le : ∀ u, 3 ^ r u * bfWidth (k u) ≤ len (e u))
    (hb_le : ∀ u, b u ≤ len (e u))
    (hm_le : ∀ u, m u ≤ len (e u))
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
  unfold pvEvalNat
  have hkW := hk.weaken m
  have hrW := hr.weaken m
  have hbW := hb.weaken m
  have hxW := hx.weaken m
  have hsW := hs.weaken m
  have hLW := hL.weaken m
  have hn0W := hn0.weaken m
  have hL_leW : ∀ t : Domain m, bfWidth (k t.1) ≤ len (index e m t) :=
    fun t => (hL_le t.1).trans (indlen e m t)
  have hn0_leW : ∀ t : Domain m, 3 ^ r t.1 ≤ len (index e m t) :=
    fun t => (hn0_le t.1).trans (indlen e m t)
  have hn0L_leW : ∀ t : Domain m, 3 ^ r t.1 * bfWidth (k t.1) ≤ len (index e m t) :=
    fun t => (hn0L_le t.1).trans (indlen e m t)
  have hb_leW : ∀ t : Domain m, b t.1 ≤ len (index e m t) :=
    fun t => (hb_le t.1).trans (indlen e m t)
  have hlen1W : ∀ t : Domain m, 0 < len (index e m t) :=
    fun t => lt_of_lt_of_le (hlen1 t.1) (indlen e m t)
  have hlen2W : ∀ t : Domain m, 2 ≤ len (index e m t) :=
    fun t => (hlen2 t.1).trans (indlen e m t)
  have hiter := runs_pvPolyIter hkW hrW hbW hxW ix hL_leW hn0_leW hn0L_leW hb_leW
    (fun t => le_trans (le_of_lt t.2.isLt) ((hm_le t.1).trans (indlen e m t))) hlen2W
  have heval := runs_gf2PolyEval hkW (hn0W.sub (Runs.const 1)) hiter hsW
    (fun t => by
      have hpos : 0 < 3 ^ r t.1 := by positivity
      have h1 := hn0_leW t; omega)
    hL_leW
    (fun t => le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (hn0L_leW t))
    hlen2W
  have hshift := ix.mul hLW
  have hshift_le : ∀ t : Domain m, t.2.val * bfWidth (k t.1) ≤ len (index e m t) := fun t =>
    ((Nat.mul_le_mul_right _ (le_of_lt t.2.isLt)).trans (hmL_le t.1)).trans (indlen e m t)
  have h2shift := Runs.two hshift hshift_le hlen1W
  refine Runs.sum hm hm_le (heval.mul h2shift) ?_
  intro u i hi
  have hmul : gf2PolyEval (k u) (3 ^ r u - 1) (pvPolyIter (k u) (r u) (b u) (x u) i) (s u) *
      2 ^ (i * bfWidth (k u)) ≤ 2 ^ bfWidth (k u) * 2 ^ (i * bfWidth (k u)) :=
    Nat.mul_le_mul_right _ (le_of_lt (gf2PolyEval_lt _ _ _ _))
  rw [← pow_add] at hmul
  have hexp : bfWidth (k u) + i * bfWidth (k u) ≤ len (e u) := by
    have h1 : (i + 1) * bfWidth (k u) ≤ m u * bfWidth (k u) := Nat.mul_le_mul_right _ hi
    have h2 := hmL_le u
    linarith
  exact hmul.trans (Nat.pow_le_pow_right (by decide) hexp)
end PVRuns
end LeafC
end

section
namespace LeafC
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
theorem pv_strong_flat_excess (k r b m w : ℕ)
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
  let F := BinField k
  let E := binFieldBinomial k r
  have hE_monic : E.Monic := binFieldBinomial_monic k r
  have hE_irred : Irreducible E := binFieldBinomial_irreducible k r
  have hE_deg : E.natDegree = n₀ := binFieldBinomial_natDegree k r
  have hn₀_pos : 0 < n₀ := by positivity
  have hF_card : Fintype.card F = 2 ^ L := by
    simpa [F, L, bfWidth] using binField_card k
  have h2L_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hbf_inj : Function.Injective (fun s : Fin (2 ^ L) => binFieldOfNat k s.val) := by
    intro s₁ s₂ h
    have hnat := congrArg (natOfBinField k) h
    rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
        Nat.mod_eq_of_lt s₁.isLt, Nat.mod_eq_of_lt s₂.isLt] at hnat
    exact Fin.ext hnat
  let eF : Fin (2 ^ L) ≃ F :=
    Equiv.ofBijective (fun s : Fin (2 ^ L) => binFieldOfNat k s.val)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hbf_inj, by rw [Fintype.card_fin, hF_card]⟩)
  let unpackM : Fin (2 ^ (m * L)) → (Fin m → F) := fun z i =>
    binFieldOfNat k ((z.val / 2 ^ (i.val * L)) % 2 ^ L)
  have hunpack_inj : Function.Injective unpackM := by
    intro z₁ z₂ h
    apply Fin.ext
    have hchunks : ∀ i < m, (z₁.val / 2 ^ (i * L)) % 2 ^ L = (z₂.val / 2 ^ (i * L)) % 2 ^ L := by
      intro i hi
      have hfi := congrFun h ⟨i, hi⟩
      dsimp [unpackM] at hfi
      have hnat := congrArg (natOfBinField k) hfi
      rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))] at hnat
      exact hnat
    have hrec : ∀ (u : ℕ) (t : ℕ), u < 2 ^ (t * L) →
        u = ∑ i ∈ Finset.range t, ((u / 2 ^ (i * L)) % 2 ^ L) * 2 ^ (i * L) := by
      intro u t
      induction t generalizing u with
      | zero => intro hu; simp at hu; simp [hu]
      | succ t ih =>
        intro hu
        rw [Finset.sum_range_succ]
        have hdiv_lt : u / 2 ^ (t * L) < 2 ^ L := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          have : L + t * L = (t + 1) * L := by ring
          rwa [this]
        have hmod_eq : (u / 2 ^ (t * L)) % 2 ^ L = u / 2 ^ (t * L) := Nat.mod_eq_of_lt hdiv_lt
        have hlow : ∀ i ∈ Finset.range t,
            ((u % 2 ^ (t * L)) / 2 ^ (i * L)) % 2 ^ L = (u / 2 ^ (i * L)) % 2 ^ L := by
          intro i hi
          have hilt : i < t := Finset.mem_range.mp hi
          have hdiv_mod : (u % 2 ^ (t * L)) / 2 ^ (i * L) = (u / 2 ^ (i * L)) % 2 ^ ((t - i) * L) := by
            have hpow : 2 ^ (t * L) = 2 ^ (i * L) * 2 ^ ((t - i) * L) := by
              rw [← pow_add]; congr 1; zify [hilt.le]; ring
            rw [hpow, Nat.mod_mul_right_div_self]
          rw [hdiv_mod]
          have hdvd : 2 ^ L ∣ 2 ^ ((t - i) * L) := Nat.pow_dvd_pow 2 (by
            have : 1 ≤ t - i := by omega
            calc L = 1 * L := by ring
              _ ≤ (t - i) * L := Nat.mul_le_mul_right L this)
          exact Nat.mod_mod_of_dvd _ hdvd
        have hih := ih (u % 2 ^ (t * L)) (Nat.mod_lt _ (by positivity))
        have hih' : u % 2 ^ (t * L) =
            ∑ i ∈ Finset.range t, ((u / 2 ^ (i * L)) % 2 ^ L) * 2 ^ (i * L) :=
          hih.trans (Finset.sum_congr rfl (fun i hi => by rw [hlow i hi]))
        rw [hmod_eq, ← hih', mul_comm (u / 2 ^ (t * L)), add_comm]
        exact (Nat.div_add_mod u (2 ^ (t * L))).symm
    rw [hrec z₁.val m z₁.isLt, hrec z₂.val m z₂.isLt]
    exact Finset.sum_congr rfl (fun i hi => by rw [hchunks i (Finset.mem_range.mp hi)])
  let eM : Fin (2 ^ (m * L)) ≃ (Fin m → F) :=
    Equiv.ofBijective unpackM
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hunpack_inj, by
        rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hF_card, ← pow_mul, mul_comm]⟩)
  let embedX : Fin (2 ^ w) → (Fin n₀ → F) := fun x j =>
    binFieldOfNat k ((x.val / 2 ^ (j.val * L)) % 2 ^ L)
  have hembed_inj : Function.Injective embedX := by
    intro x₁ x₂ h
    have hx₁ : x₁.val < 2 ^ (n₀ * L) := lt_of_lt_of_le x₁.isLt (Nat.pow_le_pow_right (by decide) hw_le)
    have hx₂ : x₂.val < 2 ^ (n₀ * L) := lt_of_lt_of_le x₂.isLt (Nat.pow_le_pow_right (by decide) hw_le)
    have hrec : ∀ (u : ℕ) (t : ℕ), u < 2 ^ (t * L) →
        u = ∑ i ∈ Finset.range t, ((u / 2 ^ (i * L)) % 2 ^ L) * 2 ^ (i * L) := by
      intro u t
      induction t generalizing u with
      | zero => intro hu; simp at hu; simp [hu]
      | succ t ih =>
        intro hu
        rw [Finset.sum_range_succ]
        have hdiv_lt : u / 2 ^ (t * L) < 2 ^ L := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          have : L + t * L = (t + 1) * L := by ring
          rwa [this]
        have hmod_eq : (u / 2 ^ (t * L)) % 2 ^ L = u / 2 ^ (t * L) := Nat.mod_eq_of_lt hdiv_lt
        have hlow : ∀ i ∈ Finset.range t,
            ((u % 2 ^ (t * L)) / 2 ^ (i * L)) % 2 ^ L = (u / 2 ^ (i * L)) % 2 ^ L := by
          intro i hi
          have hilt : i < t := Finset.mem_range.mp hi
          have hdiv_mod : (u % 2 ^ (t * L)) / 2 ^ (i * L) = (u / 2 ^ (i * L)) % 2 ^ ((t - i) * L) := by
            have hpow : 2 ^ (t * L) = 2 ^ (i * L) * 2 ^ ((t - i) * L) := by
              rw [← pow_add]; congr 1; zify [hilt.le]; ring
            rw [hpow, Nat.mod_mul_right_div_self]
          rw [hdiv_mod]
          exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by
            have : 1 ≤ t - i := by omega
            calc L = 1 * L := by ring
              _ ≤ (t - i) * L := Nat.mul_le_mul_right L this))
        have hih := ih (u % 2 ^ (t * L)) (Nat.mod_lt _ (by positivity))
        have hih' : u % 2 ^ (t * L) =
            ∑ i ∈ Finset.range t, ((u / 2 ^ (i * L)) % 2 ^ L) * 2 ^ (i * L) :=
          hih.trans (Finset.sum_congr rfl (fun i hi => by rw [hlow i hi]))
        rw [hmod_eq, ← hih', mul_comm (u / 2 ^ (t * L)), add_comm]
        exact (Nat.div_add_mod u (2 ^ (t * L))).symm
    apply Fin.ext
    rw [hrec x₁.val n₀ hx₁, hrec x₂.val n₀ hx₂]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hfi := congrFun h ⟨i, Finset.mem_range.mp hi⟩
    dsimp [embedX] at hfi
    have hnat := congrArg (natOfBinField k) hfi
    rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))] at hnat
    rw [hnat]
  let B : Finset (Fin n₀ → F) := A.image embedX
  have hB : B.Nonempty := hA.image embedX
  have hB_card : B.card = A.card := Finset.card_image_of_injective A hembed_inj
  have hK_card : 1 * (2 ^ b) ^ m ≤ Fintype.card (F × (Fin m → F)) := by
    rw [one_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hF_card, ← pow_mul, ← pow_mul]
    calc
      2 ^ (b * m) ≤ 2 ^ (L * m) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m hb_le)
      _ ≤ 2 ^ L * 2 ^ (L * m) := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ρ', hρ'_le, hρ'_tvd⟩ :=
    pv_lossless_condenser_tvd E hE_monic hE_irred hE_deg
      (D := 1) (m := m) (h := 2 ^ b) (t_hit := t_hit)
      (by decide) (by omega) (by positivity) (le_refl _) hK_card B hB
  have htoPoly : ∀ x : Fin (2 ^ w),
      (∑ j : Fin n₀, Polynomial.C (embedX x j) * Polynomial.X ^ j.val) = polyOfNat k n₀ x.val := by
    intro x; rfl
  have hpv_comm : ∀ (x : Fin (2 ^ w)) (s : Fin (2 ^ L)),
      pvEval E (2 ^ b) m (polyOfNat k n₀ x.val) (eF s) =
        (eF s, eM ⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩) := by
    intro x s
    ext
    · rfl
    · rename_i i
      exact (pvEvalNat_coord_eq k r b m x.val s.val i).symm
  let pvFin : Fin (2 ^ w) → Fin (2 ^ L) → Fin (2 ^ (m * L)) :=
    fun x s => ⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩
  let ρ : FinDist (F × (Fin m → F)) :=
    ((FinDist.univUniform (α := F)).prod (FinDist.uniform B hB)).map
      (fun p => pvEval E (2 ^ b) m (∑ j : Fin n₀, Polynomial.C (p.2 j) * Polynomial.X ^ j.val) p.1)
  have hρ_prob : ∀ (s : Fin (2 ^ L)) (z : Fin (2 ^ (m * L))),
      ρ.prob (eF s, eM z) =
        ((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) * ((FinDist.uniform A hA).map (fun x => pvFin x s)).prob z := by
    intro s z
    have hcardB : (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hB_card
    simp only [ρ, FinDist.map, FinDist.prod, FinDist.univUniform, FinDist.uniform,
      hF_card, hcardB, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (eF s)]
    · rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · rw [show B = A.image embedX from rfl,
            Finset.sum_image (fun a _ b _ h => hembed_inj h)]
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [if_pos (Finset.mem_image_of_mem embedX hx), if_pos hx, htoPoly x, hpv_comm x s]
          by_cases hz : pvFin x s = z
          · have hpair : (eF s, eM (pvFin x s)) = (eF s, eM z) := by rw [hz]
            rw [if_pos hpair, if_pos hz]
          · have hpair : (eF s, eM (pvFin x s)) ≠ (eF s, eM z) := by
              intro h; exact hz (eM.injective (Prod.mk.inj h).2)
            rw [if_neg hpair, if_neg hz, mul_zero]
        · intro x _ hx; rw [if_neg hx]; split_ifs <;> simp
      · intro y _ hy; rw [if_neg hy]; split_ifs <;> simp
    · intro r' _ hr'
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have hne : pvEval E (2 ^ b) m (∑ j : Fin n₀, Polynomial.C (y j) * Polynomial.X ^ j.val) r' ≠ (eF s, eM z) := by
        intro heq; exact hr' (congrArg Prod.fst heq)
      rw [if_neg hne]
    · intro hm; exact absurd (Finset.mem_univ (eF s)) hm
  have hM_mul : ((M : ℝ) * ((2 ^ L : ℕ) : ℝ)) = (((2 ^ b) ^ m : ℕ) : ℝ) := by
    have hnat : M * 2 ^ L = (2 ^ b) ^ m := by
      dsimp [M]
      rw [← pow_add, Nat.sub_add_cancel hmb_ge, ← pow_mul, mul_comm b m]
    exact_mod_cast hnat
  have hbound_pt : ∀ (s : Fin (2 ^ L)) (z : Fin (2 ^ (m * L))),
      ((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
        max 0 (((FinDist.uniform A hA).map (fun x => pvFin x s)).prob z - (1 : ℝ) / (M : ℝ)) ≤
      |ρ.prob (eF s, eM z) - ρ'.prob (eF s, eM z)| := by
    intro s z
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub, ← hρ_prob s z]
    have hthr : ρ'.prob (eF s, eM z) ≤ ((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) * ((1 : ℝ) / (M : ℝ)) := by
      have h1 := hρ'_le (eF s, eM z)
      rw [one_mul] at h1
      have heq : ((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) * ((1 : ℝ) / (M : ℝ)) =
          (1 : ℝ) / (((2 ^ b) ^ m : ℕ) : ℝ) := by
        rw [← hM_mul]; field_simp
      linarith
    refine max_le (abs_nonneg _) ?_
    have habs : ρ.prob (eF s, eM z) - ρ'.prob (eF s, eM z) ≤
        |ρ.prob (eF s, eM z) - ρ'.prob (eF s, eM z)| := le_abs_self _
    linarith
  have hsum_eq : ∑ s : Fin (2 ^ L), ∑ z : Fin (2 ^ (m * L)),
      |ρ.prob (eF s, eM z) - ρ'.prob (eF s, eM z)| = 2 * FinDist.tvd ρ ρ' := by
    unfold FinDist.tvd
    have heq : (∑ s : Fin (2 ^ L), ∑ z : Fin (2 ^ (m * L)), |ρ.prob (eF s, eM z) - ρ'.prob (eF s, eM z)|) =
        ∑ pt : F × (Fin m → F), |ρ.prob pt - ρ'.prob pt| := by
      have h1 : (∑ sz : Fin (2 ^ L) × Fin (2 ^ (m * L)),
          |ρ.prob (eF sz.1, eM sz.2) - ρ'.prob (eF sz.1, eM sz.2)|) =
          ∑ pt : F × (Fin m → F), |ρ.prob pt - ρ'.prob pt| :=
        Fintype.sum_equiv (Equiv.prodCongr eF eM) _ _ (fun _ => rfl)
      rw [← h1, Fintype.sum_prod_type]
    rw [heq]; ring
  calc
    ((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
        ∑ s : Fin (2 ^ L), excess ((FinDist.uniform A hA).map (fun x => pvFin x s)) M
      = ∑ s : Fin (2 ^ L), ∑ z : Fin (2 ^ (m * L)),
          ((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) *
            max 0 (((FinDist.uniform A hA).map (fun x => pvFin x s)).prob z - (1 : ℝ) / (M : ℝ)) := by
        unfold excess
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ s : Fin (2 ^ L), ∑ z : Fin (2 ^ (m * L)), |ρ.prob (eF s, eM z) - ρ'.prob (eF s, eM z)| :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun z _ => hbound_pt s z))
    _ = 2 * FinDist.tvd ρ ρ' := hsum_eq
    _ ≤ 2 * ((((2 ^ b) ^ m : ℕ) : ℝ) / (B.card : ℝ) + (t_hit : ℝ) / (Fintype.card F : ℝ)) := by
        linarith
    _ = 2 * (((2 ^ (m * b) : ℕ) : ℝ) / (A.card : ℝ) + (t_hit : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
        rw [hB_card, hF_card, ← pow_mul, mul_comm b m]

end LeafC
end

namespace LeafCPVBridge
open scoped BigOperators
open Finset LeafA LeafC Erdos78CZ16 ComplexityTheory BitstringEncoding CohenPT

abbrev PVIn := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ

def pvCond (p : PVIn) : Bool :=
  let k := p.1.1; let r := p.1.2.1; let b := p.1.2.2
  let m := p.2.1.1; let u := p.2.2
  let B := u.size
  let k' := if decide (k < B + 1) then k else 0
  let r' := if decide (r < B + 1) then r else 0
  let W := 2 * 3 ^ k'
  let q := 3 ^ r'
  decide (k < B + 1) && decide (r < B + 1) && decide (0 < m) &&
    decide (b < W + 1) && decide (q * W + m * W + 2 * W < B + 1)

def pvGuarded (p : PVIn) : ℕ :=
  if pvCond p then
    pvEvalNat p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2
  else 0

lemma len_pvin_ge (p : PVIn) : p.2.2.size + 2 ≤ len p := by
  have h1 : len p = 2 * len p.1 + 1 + len p.2 := len_pair p.1 p.2
  have h2 : len p.2 = 2 * len p.2.1 + 1 + len p.2.2 := len_pair p.2.1 p.2.2
  have h3 : len p.2.2 = p.2.2.size := len_nat p.2.2
  omega

lemma pvGuarded_isPolyTime [CohenPTToolkit] : IsPolyTime pvGuarded := by
  let e : PVIn → PVIn := id
  have hself : Runs e e := Runs.self e
  have hp1 : Runs e (fun p : PVIn => p.1) := hself.comp PT.fst
  have hp2 : Runs e (fun p : PVIn => p.2) := hself.comp PT.snd
  have hk : Runs e (fun p : PVIn => p.1.1) := hp1.comp PT.fst
  have hr : Runs e (fun p : PVIn => p.1.2.1) := (hp1.comp PT.snd).comp PT.fst
  have hb : Runs e (fun p : PVIn => p.1.2.2) := (hp1.comp PT.snd).comp PT.snd
  have hp21 : Runs e (fun p : PVIn => p.2.1) := hp2.comp PT.fst
  have hm : Runs e (fun p : PVIn => p.2.1.1) := hp21.comp PT.fst
  have hx : Runs e (fun p : PVIn => p.2.1.2.1) := (hp21.comp PT.snd).comp PT.fst
  have hs : Runs e (fun p : PVIn => p.2.1.2.2) := (hp21.comp PT.snd).comp PT.snd
  have hu : Runs e (fun p : PVIn => p.2.2) := hp2.comp PT.snd
  have hB : Runs e (fun p : PVIn => p.2.2.size) := hu.size
  have hB1 : Runs e (fun p : PVIn => p.2.2.size + 1) := hB.add (Runs.const 1)
  have hlen2 : ∀ p : PVIn, 2 ≤ len (e p) := fun p => by dsimp only [e, id_eq]; have := len_pvin_ge p; omega
  have hc1 : Runs e (fun p : PVIn => decide (p.1.1 < p.2.2.size + 1)) := hk.lt hB1
  have hc2 : Runs e (fun p : PVIn => decide (p.1.2.1 < p.2.2.size + 1)) := hr.lt hB1
  have hk' : Runs e (fun p : PVIn => if decide (p.1.1 < p.2.2.size + 1) then p.1.1 else 0) :=
    hc1.branch hk (Runs.const 0)
  have hr' : Runs e (fun p : PVIn => if decide (p.1.2.1 < p.2.2.size + 1) then p.1.2.1 else 0) :=
    hc2.branch hr (Runs.const 0)
  have hk'_le : ∀ p : PVIn, (if decide (p.1.1 < p.2.2.size + 1) then p.1.1 else 0) ≤ len (e p) := fun p => by
    dsimp only [e, id_eq]; have := len_pvin_ge p; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  have hr'_le : ∀ p : PVIn, (if decide (p.1.2.1 < p.2.2.size + 1) then p.1.2.1 else 0) ≤ len (e p) := fun p => by
    dsimp only [e, id_eq]; have := len_pvin_ge p; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  have hW : Runs e (fun p : PVIn => 2 * 3 ^ (if decide (p.1.1 < p.2.2.size + 1) then p.1.1 else 0)) :=
    runs_bfWidth hk' hk'_le hlen2
  have hq : Runs e (fun p : PVIn => 3 ^ (if decide (p.1.2.1 < p.2.2.size + 1) then p.1.2.1 else 0)) :=
    runs_pow3 hr' hr'_le hlen2
  have hc3 : Runs e (fun p : PVIn => decide (0 < p.2.1.1)) := (Runs.const 0).lt hm
  have hc4 : Runs e (fun p : PVIn => decide (p.1.2.2 < 2 * 3 ^ (if decide (p.1.1 < p.2.2.size + 1) then p.1.1 else 0) + 1)) :=
    hb.lt (hW.add (Runs.const 1))
  have hc5 : Runs e (fun p : PVIn => decide (
      3 ^ (if decide (p.1.2.1 < p.2.2.size + 1) then p.1.2.1 else 0) * (2 * 3 ^ (if decide (p.1.1 < p.2.2.size + 1) then p.1.1 else 0)) +
      p.2.1.1 * (2 * 3 ^ (if decide (p.1.1 < p.2.2.size + 1) then p.1.1 else 0)) +
      2 * (2 * 3 ^ (if decide (p.1.1 < p.2.2.size + 1) then p.1.1 else 0)) < p.2.2.size + 1)) :=
    (((hq.mul hW).add (hm.mul hW)).add ((Runs.const 2).mul hW)).lt hB1
  have hcond : Runs e pvCond := by
    refine (((hc1.bin and hc2).bin and hc3).bin and (hc4.bin and hc5)).eqv ?_
    intro p; unfold pvCond; dsimp only; cases decide (p.1.1 < p.2.2.size + 1) <;> cases decide (p.1.2.1 < p.2.2.size + 1) <;> cases decide (0 < p.2.1.1) <;> cases decide (p.1.2.2 < _ + 1) <;> cases decide (_ < p.2.2.size + 1) <;> rfl
  let k2 (p : PVIn) := if pvCond p then p.1.1 else 0
  let r2 (p : PVIn) := if pvCond p then p.1.2.1 else 0
  let b2 (p : PVIn) := if pvCond p then p.1.2.2 else 0
  let m2 (p : PVIn) := if pvCond p then p.2.1.1 else 0
  have hcond_props : ∀ p : PVIn, pvCond p = true →
      p.1.1 ≤ p.2.2.size ∧ p.1.2.1 ≤ p.2.2.size ∧ 1 ≤ p.2.1.1 ∧
      p.1.2.2 ≤ bfWidth p.1.1 ∧
      3 ^ p.1.2.1 * bfWidth p.1.1 + p.2.1.1 * bfWidth p.1.1 + 2 * bfWidth p.1.1 ≤ p.2.2.size := by
    intro p hc
    unfold pvCond at hc; dsimp only at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    simp only [h1, h2, ↓reduceIte] at h4 h5
    exact ⟨by omega, by omega, by omega, by unfold bfWidth; omega, by unfold bfWidth; omega⟩
  have hrun_pv : Runs e (fun p : PVIn => pvEvalNat (k2 p) (r2 p) (b2 p) (m2 p) p.2.1.2.1 p.2.1.2.2) := by
    refine runs_pvEvalNat (hcond.branch hk (Runs.const 0)) (hcond.branch hr (Runs.const 0))
      (hcond.branch hb (Runs.const 0)) (hcond.branch hm (Runs.const 0)) hx hs ?_ ?_ ?_ ?_ ?_ ?_ hlen2
    · intro p; dsimp only [e, id_eq, k2]; have hl := len_pvin_ge p
      by_cases hc : pvCond p = true
      · simp only [hc, ↓reduceIte]; have := hcond_props p hc; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bfWidth]; omega
    · intro p; dsimp only [e, id_eq, r2]; have hl := len_pvin_ge p
      by_cases hc : pvCond p = true
      · simp only [hc, ↓reduceIte]
        have hpr := hcond_props p hc
        have hWpos : 1 ≤ bfWidth p.1.1 := bfWidth_pos p.1.1
        have hmul : 3 ^ p.1.2.1 * 1 ≤ 3 ^ p.1.2.1 * bfWidth p.1.1 := Nat.mul_le_mul_left _ hWpos
        omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
    · intro p; dsimp only [e, id_eq, k2, r2]; have hl := len_pvin_ge p
      by_cases hc : pvCond p = true
      · simp only [hc, ↓reduceIte]; have := hcond_props p hc; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bfWidth]; omega
    · intro p; dsimp only [e, id_eq, b2]; have hl := len_pvin_ge p
      by_cases hc : pvCond p = true
      · simp only [hc, ↓reduceIte]; have := hcond_props p hc; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
    · intro p; dsimp only [e, id_eq, m2]; have hl := len_pvin_ge p
      by_cases hc : pvCond p = true
      · simp only [hc, ↓reduceIte]
        have hpr := hcond_props p hc
        have hWpos : 1 ≤ bfWidth p.1.1 := bfWidth_pos p.1.1
        have hmul : p.2.1.1 * 1 ≤ p.2.1.1 * bfWidth p.1.1 := Nat.mul_le_mul_left _ hWpos
        omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
    · intro p; dsimp only [e, id_eq, k2, m2]; have hl := len_pvin_ge p
      by_cases hc : pvCond p = true
      · simp only [hc, ↓reduceIte]; have := hcond_props p hc; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bfWidth]; omega
  have hfin : Runs e pvGuarded := by
    refine (hcond.branch hrun_pv (Runs.const 0)).eqv ?_
    intro p; unfold pvGuarded; dsimp only [k2, r2, b2, m2]
    cases hc : pvCond p <;> simp
  obtain ⟨g, hg_pt, hg_eq⟩ := hfin
  convert hg_pt using 1; funext p; exact (hg_eq p).symm

lemma pvGuarded_lt (k r b m x s u : ℕ) : pvGuarded ((k, r, b), (m, x, s), u) < 2 ^ (m * (2 * 3 ^ k)) := by
  unfold pvGuarded
  split_ifs
  · exact pvEvalNat_lt k r b m x s
  · positivity

lemma pvGuarded_eq_of_valid {k r b m x s u : ℕ}
    (hm : 1 ≤ m) (hb : b ≤ 2 * 3 ^ k) (hu : 3 ^ r * (2 * 3 ^ k) + m * (2 * 3 ^ k) + 2 * (2 * 3 ^ k) ≤ u.size) :
    pvGuarded ((k, r, b), (m, x, s), u) = pvEvalNat k r b m x s := by
  have hk_lt : k < 2 * 3 ^ k := by
    have : k < 3 ^ k := Nat.lt_pow_self (by decide : 1 < 3); omega
  have hr_lt : r < 3 ^ r := Nat.lt_pow_self (by decide : 1 < 3)
  have hW_pos : 1 ≤ 2 * 3 ^ k := bfWidth_pos k
  have hq_le : 3 ^ r ≤ 3 ^ r * (2 * 3 ^ k) := Nat.le_mul_of_pos_right _ hW_pos
  have hc : pvCond ((k, r, b), (m, x, s), u) = true := by
    unfold pvCond; dsimp only
    have h1 : decide (k < u.size + 1) = true := decide_eq_true (by omega)
    have h2 : decide (r < u.size + 1) = true := decide_eq_true (by omega)
    simp only [h1, h2, ↓reduceIte, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  unfold pvGuarded; rw [if_pos hc]

lemma pvGuarded_flat_bound (k r b m w u : ℕ)
    (hm : 1 ≤ m) (hb : b ≤ 2 * 3 ^ k) (hmb : 2 * 3 ^ k ≤ m * b) (hw : w ≤ 3 ^ r * (2 * 3 ^ k))
    (hu : 3 ^ r * (2 * 3 ^ k) + m * (2 * 3 ^ k) + 2 * (2 * 3 ^ k) ≤ u.size)
    (A : Finset ℕ) (hA_lt : ∀ a ∈ A, a < 2 ^ w) (hA_pos : 1 ≤ A.card) :
    let W := 2 * 3 ^ k
    let q := 3 ^ r
    let M := 2 ^ (m * b - W)
    ∑ s ∈ range (2 ^ W), ∑ z ∈ range (2 ^ (m * W)),
      (M * (A.filter fun x => pvGuarded ((k, r, b), (m, x, s), u) = z).card - A.card)
    ≤ 2 * (2 ^ (m * b) * 2 ^ W + (1 + m * (2 ^ b - 1) * q) * A.card) * M := by
  classical
  intro W q M
  let AFin : Finset (Fin (2 ^ w)) := Finset.univ.filter (fun x : Fin (2 ^ w) => x.val ∈ A)
  have hAFin_card : AFin.card = A.card := by
    refine Finset.card_bij (fun (x : Fin (2 ^ w)) _ => x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Fin.ext h
    · intro a ha; exact ⟨⟨a, hA_lt a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hAFin_ne : AFin.Nonempty := Finset.card_pos.mp (by omega)
  have hfl := pv_strong_flat_excess k r b m w hm hb hmb hw AFin hAFin_ne
  dsimp only [bfWidth] at hfl
  rw [hAFin_card] at hfl
  have h2W_pos : (0 : ℝ) < ((2 ^ W : ℕ) : ℝ) := by positivity
  have hA_posR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
  have hscale : ((((∑ s ∈ range (2 ^ W), ∑ z ∈ range (2 ^ (m * W)),
      (M * (A.filter fun x => pvGuarded ((k, r, b), (m, x, s), u) = z).card - A.card)) : ℕ) : ℝ))
      = ((2 ^ W : ℕ) : ℝ) * (A.card : ℝ) * (M : ℝ) *
        (((1 : ℝ) / ((2 ^ W : ℕ) : ℝ)) *
          ∑ s : Fin (2 ^ W), excess ((FinDist.uniform AFin hAFin_ne).map
            (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * W))))) M) := by
    have hmul_cancel : ((2 ^ W : ℕ) : ℝ) * (A.card : ℝ) * (M : ℝ) * (((1 : ℝ) / ((2 ^ W : ℕ) : ℝ)) *
        ∑ s : Fin (2 ^ W), excess ((FinDist.uniform AFin hAFin_ne).map
          (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * W))))) M) =
        ∑ s : Fin (2 ^ W), (A.card : ℝ) * (M : ℝ) * excess ((FinDist.uniform AFin hAFin_ne).map
          (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * W))))) M := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      field_simp [h2W_pos.ne']
    rw [hmul_cancel]
    simp only [Nat.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun s => ∑ z ∈ range (2 ^ (m * W)),
      ((M * (A.filter fun x => pvGuarded ((k, r, b), (m, x, s), u) = z).card - A.card : ℕ) : ℝ))]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    unfold excess
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun z =>
      ((M * (A.filter fun x => pvGuarded ((k, r, b), (m, x, s.val), u) = z).card - A.card : ℕ) : ℝ))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hcard_eq : (A.filter fun x => pvGuarded ((k, r, b), (m, x, s.val), u) = z.val).card =
        (Finset.univ.filter fun x : Fin (2 ^ w) =>
          (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * W))) = z ∧ x ∈ AFin).card := by
      refine Finset.card_bij (fun a ha => ⟨a, hA_lt a (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haA, haeq⟩ := Finset.mem_filter.mp ha
        rw [pvGuarded_eq_of_valid hm hb hu] at haeq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext haeq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haA⟩⟩
      · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
      · intro x hx
        obtain ⟨_, hxeq, hxA⟩ := Finset.mem_filter.mp hx
        have hxA' : x.val ∈ A := (Finset.mem_filter.mp hxA).2
        refine ⟨x.val, Finset.mem_filter.mpr ⟨hxA', ?_⟩, Fin.ext rfl⟩
        rw [pvGuarded_eq_of_valid hm hb hu]
        exact congrArg Fin.val hxeq
    have hprob : ((FinDist.uniform AFin hAFin_ne).map
        (fun x : Fin (2 ^ w) => (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * W))))).prob z =
        ((A.filter fun x => pvGuarded ((k, r, b), (m, x, s.val), u) = z.val).card : ℝ) / (A.card : ℝ) := by
      simp only [FinDist.map, FinDist.uniform, hAFin_card]
      rw [hcard_eq, Finset.sum_filter]
      trans (∑ x : Fin (2 ^ w), if (⟨pvEvalNat k r b m x.val s.val, pvEvalNat_lt k r b m x.val s.val⟩ : Fin (2 ^ (m * W))) = z ∧ x ∈ AFin then (1 : ℝ) / (A.card : ℝ) else 0)
      · refine Finset.sum_congr rfl (fun x _ => ?_); split_ifs <;> simp_all
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hprob]
    set c := (A.filter fun x => pvGuarded ((k, r, b), (m, x, s.val), u) = z.val).card
    by_cases hle : A.card ≤ M * c
    · rw [Nat.cast_sub hle, Nat.cast_mul]
      have hnonneg : (0 : ℝ) ≤ (c : ℝ) / (A.card : ℝ) - 1 / (M : ℝ) := by
        rw [sub_nonneg, div_le_div_iff₀ hM_posR hA_posR]
        have hleR : (A.card : ℝ) ≤ (M : ℝ) * (c : ℝ) := by exact_mod_cast hle
        linarith
      rw [max_eq_right hnonneg]
      field_simp [hA_posR.ne', hM_posR.ne']
    · push_neg at hle
      rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero]
      have hle0 : (c : ℝ) / (A.card : ℝ) - 1 / (M : ℝ) ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ hA_posR hM_posR]
        have hleR : (M : ℝ) * (c : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hle.le
        linarith
      rw [max_eq_left hle0, mul_zero]
  have hrhs : ((2 ^ W : ℕ) : ℝ) * (A.card : ℝ) * (M : ℝ) *
      (2 * (((2 ^ (m * b) : ℕ) : ℝ) / (A.card : ℝ) + ((1 + m * (2 ^ b - 1) * q : ℕ) : ℝ) / ((2 ^ W : ℕ) : ℝ))) =
      ((2 * (2 ^ (m * b) * 2 ^ W + (1 + m * (2 ^ b - 1) * q) * A.card) * M : ℕ) : ℝ) := by
    push_cast
    field_simp [h2W_pos.ne', hA_posR.ne']
    try ring
  have hineqR : ((((∑ s ∈ range (2 ^ W), ∑ z ∈ range (2 ^ (m * W)),
      (M * (A.filter fun x => pvGuarded ((k, r, b), (m, x, s), u) = z).card - A.card)) : ℕ) : ℝ)) ≤
      ((2 * (2 ^ (m * b) * 2 ^ W + (1 + m * (2 ^ b - 1) * q) * A.card) * M : ℕ) : ℝ) := by
    rw [hscale, ← hrhs]
    exact mul_le_mul_of_nonneg_left hfl (by positivity)
  exact_mod_cast hineqR

end LeafCPVBridge

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro htk
  have : CohenPTToolkit := ⟨htk⟩
  refine ⟨LeafCPVBridge.pvGuarded, LeafCPVBridge.pvGuarded_isPolyTime, LeafCPVBridge.pvGuarded_lt, ?_⟩
  intro k r b m w u W q hm hb hmb hw hu A hA_lt hA_pos
  exact LeafCPVBridge.pvGuarded_flat_bound k r b m w u hm hb hmb hw hu A hA_lt hA_pos
