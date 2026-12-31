import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

section Mod_LeafD_PTShim

section
class CohenPTToolkit : Prop where
  tk : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1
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

end Mod_LeafD_PTShim

section Mod_LeafD_Experiment

open scoped BigOperators Pointwise
open Polynomial Finset

namespace LeafDExp

/-- `X ^ p - X - 1` over `ZMod p` is monic of degree `p`. -/
lemma artinSchreier_monic (p : ℕ) [Fact p.Prime] :
    (X ^ p - X - 1 : (ZMod p)[X]).Monic := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : (X + 1 : (ZMod p)[X]).degree < (X ^ p : (ZMod p)[X]).degree := by
    rw [degree_X_pow]
    have hX1 : (X + 1 : (ZMod p)[X]).degree ≤ 1 := by
      calc (X + 1 : (ZMod p)[X]).degree
          ≤ max (X : (ZMod p)[X]).degree (1 : (ZMod p)[X]).degree := degree_add_le _ _
        _ ≤ 1 := by simp [degree_X]
    exact lt_of_le_of_lt hX1 (by exact_mod_cast hp)
  have heq : (X ^ p - X - 1 : (ZMod p)[X]) = X ^ p - (X + 1) := by ring
  rw [heq]
  exact (monic_X_pow p).sub_of_left h1

lemma artinSchreier_natDegree (p : ℕ) [Fact p.Prime] :
    (X ^ p - X - 1 : (ZMod p)[X]).natDegree = p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have heq : (X ^ p - X - 1 : (ZMod p)[X]) = X ^ p - (X + 1) := by ring
  rw [heq, natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow p
  · rw [natDegree_X_pow]
    have hX1 : (X + 1 : (ZMod p)[X]).natDegree ≤ 1 := by
      calc (X + 1 : (ZMod p)[X]).natDegree
          ≤ max (X : (ZMod p)[X]).natDegree (1 : (ZMod p)[X]).natDegree := natDegree_add_le _ _
        _ ≤ 1 := by simp
    exact lt_of_le_of_lt hX1 hp

/-- `X ^ p - X - 1` is irreducible over `ZMod p` for every prime `p`. -/
theorem artinSchreier_irreducible (p : ℕ) [Fact p.Prime] :
    Irreducible (X ^ p - X - 1 : (ZMod p)[X]) := by
  set f : (ZMod p)[X] := X ^ p - X - 1
  have hp : p.Prime := Fact.out
  have hmon : f.Monic := artinSchreier_monic p
  have hdeg : f.natDegree = p := artinSchreier_natDegree p
  have hne0 : f ≠ 0 := hmon.ne_zero
  have hnu : ¬ IsUnit f := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    have hp1 : 1 < p := hp.one_lt
    omega
  obtain ⟨g, hgirr, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne0
  let _ : Fact (Irreducible g) := ⟨hgirr⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hα_f : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := hgdvd
    rw [hq, map_mul]
    have h0 : aeval α g = 0 := by
      rw [aeval_def, ← AdjoinRoot.eval₂_root g]; rfl
    simp [h0]
  have hα_pow : α ^ p = α + 1 := by
    have h1 : α ^ p - α - 1 = 0 := by
      simpa [f] using hα_f
    exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h1)
  have hα_iter : ∀ k : ℕ, α ^ (p ^ k) = α + (k : K) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, hα_pow]
      have hchar : ((k : K) ^ p) = (k : K) := by
        have : ((k : ZMod p) ^ p) = (k : ZMod p) := ZMod.pow_card (k : ZMod p)
        have hmap := congrArg (algebraMap (ZMod p) K) this
        simpa only [map_pow, map_natCast] using hmap
      rw [hchar]
      push_cast
      ring
  have hfd : FiniteDimensional (ZMod p) K := (AdjoinRoot.powerBasis hgirr.ne_zero).finite
  have hfin : Finite K := Module.finite_of_finite (ZMod p)
  let _ : Fintype K := Fintype.ofFinite K
  set d := g.natDegree
  have hd_pos : 0 < d := hgirr.natDegree_pos
  have hd_le : d ≤ p := by
    rw [← hdeg]
    exact natDegree_le_of_dvd hgdvd hne0
  have hcard : Fintype.card K = p ^ d := by
    let hpb := AdjoinRoot.powerBasis hgirr.ne_zero
    have hfr : Module.finrank (ZMod p) K = d := by
      rw [Module.finrank_eq_card_basis hpb.basis, Fintype.card_fin]
      exact AdjoinRoot.powerBasis_dim hgirr.ne_zero
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card, hfr]
  have hpow_card : α ^ (p ^ d) = α := by
    rw [← hcard]
    exact FiniteField.pow_card α
  have hd_zero : (d : K) = 0 := by
    have := hα_iter d
    rw [hpow_card] at this
    have h1 : α + (d : K) = α + 0 := by simpa using this.symm
    exact add_left_cancel h1
  have hd_zmod : (d : ZMod p) = 0 := by
    apply (algebraMap (ZMod p) K).injective
    simpa using hd_zero
  have hpdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hd_zmod
  have hdp : d = p := Nat.le_antisymm hd_le (Nat.le_of_dvd hd_pos hpdvd)
  have hassoc : Associated g f := by
    obtain ⟨q, hq⟩ := hgdvd
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hne0 hq
    have hqdeg : q.natDegree = 0 := by
      have := congrArg natDegree hq
      rw [natDegree_mul hgirr.ne_zero hq0, hdeg] at this
      omega
    have hqu : IsUnit q := by
      rw [eq_C_of_natDegree_eq_zero hqdeg]
      exact isUnit_C.mpr (Ne.isUnit (by intro h; apply hq0; rw [eq_C_of_natDegree_eq_zero hqdeg, h, map_zero]))
    exact ⟨hqu.unit, hq.symm⟩
  exact hassoc.irreducible hgirr

instance instFactArtinSchreier (p : ℕ) [Fact p.Prime] :
    Fact (Irreducible (X ^ p - X - 1 : (ZMod p)[X])) := ⟨artinSchreier_irreducible p⟩

/-- Any proper subfield of `F = AdjoinRoot (X^p - X - 1)` has cardinality `p`. -/
theorem artinSchreier_proper_subfield_card (p : ℕ) [Fact p.Prime]
    (S : Subfield (AdjoinRoot (X ^ p - X - 1 : (ZMod p)[X]))) (hS : S ≠ ⊤) :
    Nat.card S = p := by
  set F := AdjoinRoot (X ^ p - X - 1 : (ZMod p)[X])
  have hp : p.Prime := Fact.out
  have hfd : FiniteDimensional (ZMod p) F := (AdjoinRoot.powerBasis (artinSchreier_monic p).ne_zero).finite
  have hfinF : Finite F := Module.finite_of_finite (ZMod p)
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ p := by
    let hpb := AdjoinRoot.powerBasis (artinSchreier_monic p).ne_zero
    have hfrF : Module.finrank (ZMod p) F = p := by
      rw [Module.finrank_eq_card_basis hpb.basis, Fintype.card_fin]
      exact (AdjoinRoot.powerBasis_dim (artinSchreier_monic p).ne_zero).trans (artinSchreier_natDegree p)
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card, hfrF]
  have hcharF : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hcharS : CharP S p := by
    rw [charP_iff]
    intro n
    rw [← S.subtype.injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff F p]
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨d, hd_pos, hcardS⟩ := FiniteField.card S p
  have hcardF_S : Fintype.card F = Fintype.card S ^ Module.finrank S F :=
    Module.card_eq_pow_finrank (K := S) (V := F)
  rw [hcardF, hcardS, ← pow_mul] at hcardF_S
  have hmul : p = d * Module.finrank S F := Nat.pow_right_injective hp.two_le hcardF_S
  rcases (Nat.dvd_prime hp).mp ⟨Module.finrank S F, hmul⟩ with hd1 | hdp
  · rw [Nat.card_eq_fintype_card, hcardS, hd1, pow_one]
  · exfalso
    apply hS
    have hcard_eq : Fintype.card S = Fintype.card F := by
      rw [hcardF, hcardS, hdp]
    have hsurj : Function.Surjective S.subtype :=
      (Fintype.bijective_iff_injective_and_card S.subtype).mpr ⟨Subtype.val_injective, hcard_eq⟩ |>.2
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨y, hy⟩, rfl⟩ := hsurj x
    exact hy

private lemma char_zero_and_neg {F : Type*} [Field F] (χ : F → ℂ)
    (hχ_add : ∀ x y, χ (x + y) = χ x * χ y) (hχ_norm : ∀ x, ‖χ x‖ = 1) :
    χ 0 = 1 ∧ ∀ x, χ (-x) = starRingEnd ℂ (χ x) := by
  have hχ0 : χ 0 = 1 := by
    have h1 := hχ_add 0 0
    simp only [add_zero] at h1
    have hne : χ 0 ≠ 0 := by intro h; have := hχ_norm 0; simp [h] at this
    exact mul_left_cancel₀ hne (by simpa using h1.symm)
  refine ⟨hχ0, fun x => ?_⟩
  have h1 : χ x * χ (-x) = 1 := by rw [← hχ_add, add_neg_cancel, hχ0]
  have h2 : χ x * starRingEnd ℂ (χ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ_norm]; norm_num
  have hne : χ x ≠ 0 := by intro h; have := hχ_norm x; simp [h] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma hadamard_E_both {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : F → ℂ)
    (hχ_add : ∀ x y, χ (x + y) = χ x * χ y)
    (hχ_neg : ∀ x, χ (-x) = starRingEnd ℂ (χ x))
    (hχ_orth : ∀ a : F, ∑ x : F, χ (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0)
    (B : Finset (F × F)) (r s : F) (hr : r ≠ 0) (hs : s ≠ 0) :
    ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ≤
      (Fintype.card F : ℝ) * B.card := by
  set q := Fintype.card F
  have hsq : ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 ≤
      (q : ℝ) ^ 2 * (B.card : ℝ) ^ 2 := by
    have hcs : ‖∑ p ∈ B, (∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2)))‖ ^ 2
        ≤ (B.card : ℝ) * ∑ p ∈ B, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 := by
      calc ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2
          ≤ (∑ p ∈ B, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (B.card : ℝ) * ∑ p ∈ B, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := B)
              (f := fun p => ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖)
    have huniv :
        (∑ p : F × F, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 : ℝ) =
        (q : ℝ) ^ 2 * (B.card : ℝ) := by
      have hC : (∑ p : F × F, (‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 : ℂ)) =
          (q : ℂ) ^ 2 * (B.card : ℂ) := by
        have hns : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
          intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have hexp : ∀ x : F × F, (‖∑ p' ∈ B, χ (r * (x.1 * p'.1) + s * (x.2 * p'.2))‖ ^ 2 : ℂ) =
            ∑ p' ∈ B, ∑ p'' ∈ B, χ (r * (p'.1 - p''.1) * x.1) * χ (s * (p'.2 - p''.2) * x.2) := by
          intro x
          rw [hns, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p'' _ => ?_
          rw [← hχ_neg, ← hχ_add, ← hχ_add]; congr 1; ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have h1 : ∀ p' ∈ B, ∑ x : F × F, ∑ p'' ∈ B,
            χ (r * (p'.1 - p''.1) * x.1) * χ (s * (p'.2 - p''.2) * x.2) = (q : ℂ) ^ 2 := by
          intro p' hp'
          rw [Finset.sum_comm]
          have h2 : ∀ p'' ∈ B, ∑ x : F × F,
              χ (r * (p'.1 - p''.1) * x.1) * χ (s * (p'.2 - p''.2) * x.2) =
              if p'' = p' then (q : ℂ) ^ 2 else 0 := by
            intro p'' _
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hχ_orth]
            by_cases h : p'' = p'
            · subst h; simp [sq]
            · by_cases h1' : p'.1 = p''.1
              · have h2' : p'.2 ≠ p''.2 := fun h2' => h (Prod.ext h1'.symm h2'.symm)
                have hne : s * (p'.2 - p''.2) ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr h2')
                simp [h, hne]
              · have hne : r * (p'.1 - p''.1) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr h1')
                simp [h, hne]
          rw [Finset.sum_congr rfl h2]
          simp [hp']
        rw [Finset.sum_congr rfl h1]
        simp [mul_comm]
      exact_mod_cast hC
    calc ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2
        ≤ (B.card : ℝ) * ∑ p ∈ B, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 := hcs
      _ ≤ (B.card : ℝ) * ∑ p : F × F, ‖∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ = (q : ℝ) ^ 2 * (B.card : ℝ) ^ 2 := by rw [huniv]; ring
  nlinarith [norm_nonneg (∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1) + s * (p.2 * p'.2))),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) B.card)]

private lemma hadamard_E_axis {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : F → ℂ)
    (hχ_add : ∀ x y, χ (x + y) = χ x * χ y)
    (hχ_neg : ∀ x, χ (-x) = starRingEnd ℂ (χ x))
    (hχ_orth : ∀ a : F, ∑ x : F, χ (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0)
    (B : Finset (F × F)) (proj : F × F → F) (r : F) (hr : r ≠ 0)
    (hproj_le : ∀ a : F, (B.filter fun p => proj p = a).card ≤ Fintype.card F) :
    ‖∑ p ∈ B, ∑ p' ∈ B, χ (r * (proj p * proj p'))‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
  set q := Fintype.card F
  let w : F → ℕ := fun a => (B.filter fun p => proj p = a).card
  have hw_sum : ∑ a : F, w a = B.card := by
    simp_rw [w, Finset.card_filter]; rw [Finset.sum_comm]; simp
  have hw_sq : ∑ a : F, ((w a : ℝ) ^ 2) ≤ (q : ℝ) * (B.card : ℝ) := by
    calc ∑ a : F, ((w a : ℝ) ^ 2)
        ≤ ∑ a : F, (q : ℝ) * (w a : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hle : (w a : ℝ) ≤ q := by exact_mod_cast hproj_le a
          have hnn : (0 : ℝ) ≤ (w a : ℝ) := Nat.cast_nonneg (w a)
          nlinarith
      _ = (q : ℝ) * (B.card : ℝ) := by
          rw [← Finset.mul_sum]; norm_cast; rw [hw_sum]
  have hE_rw : ∑ p ∈ B, ∑ p' ∈ B, χ (r * (proj p * proj p')) =
      ∑ a : F, (w a : ℂ) * ∑ b : F, (w b : ℂ) * χ (r * (a * b)) := by
    have hgroup : ∀ f : F → ℂ, ∑ p ∈ B, f (proj p) = ∑ a : F, (w a : ℂ) * f a := by
      intro f
      trans ∑ a : F, ∑ p ∈ B.filter (fun p => proj p = a), f (proj p)
      · rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hgroup (fun a => ∑ p' ∈ B, χ (r * (a * proj p')))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hgroup (fun b => χ (r * (a * b)))]
  rw [hE_rw]
  have hcs :
      ‖∑ a : F, (w a : ℂ) * ∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2
      ≤ (∑ a : F, (w a : ℝ) ^ 2) * ∑ a : F, ‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 := by
    calc ‖∑ a : F, (w a : ℂ) * ∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2
        ≤ (∑ a : F, (w a : ℝ) * ‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ (∑ a : F, (w a : ℝ) ^ 2) * ∑ a : F, ‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hparseval :
      (∑ a : F, ‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 : ℝ) = (q : ℝ) * ∑ b : F, (w b : ℝ) ^ 2 := by
    have hC : (∑ a : F, (‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 : ℂ)) =
        (q : ℂ) * ∑ b : F, (w b : ℂ) ^ 2 := by
      have hns : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
        intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hexp : ∀ a : F, (‖∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2 : ℂ) =
          ∑ b : F, ∑ b' : F, ((w b : ℂ) * (w b' : ℂ)) * χ (r * (b - b') * a) := by
        intro a
        rw [hns, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [map_mul, Complex.conj_natCast, ← hχ_neg]
        calc ((w b : ℂ) * χ (r * (a * b))) * ((w b' : ℂ) * χ (-(r * (a * b'))))
            = ((w b : ℂ) * (w b' : ℂ)) * (χ (r * (a * b)) * χ (-(r * (a * b')))) := by ring
          _ = ((w b : ℂ) * (w b' : ℂ)) * χ (r * (b - b') * a) := by
              rw [← hχ_add]; congr 2; ring
      simp_rw [hexp]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ b' : F, ∑ a : F, ((w b : ℂ) * (w b' : ℂ)) * χ (r * (b - b') * a) =
          if b' = b then (q : ℂ) * (w b : ℂ) ^ 2 else 0 := by
        intro b'
        rw [← Finset.mul_sum, hχ_orth]
        by_cases h : b' = b
        · subst h; simp [sq, mul_comm]
        · have hne : r * (b - b') ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr (Ne.symm h))
          simp [h, hne]
      rw [Finset.sum_congr rfl fun b' _ => hinner b', Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_univ b)]
    exact_mod_cast hC
  calc ‖∑ a : F, (w a : ℂ) * ∑ b : F, (w b : ℂ) * χ (r * (a * b))‖ ^ 2
      ≤ (∑ a : F, (w a : ℝ) ^ 2) * ((q : ℝ) * ∑ b : F, (w b : ℝ) ^ 2) := by
        rw [← hparseval]; exact hcs
    _ = (q : ℝ) * (∑ a : F, (w a : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (q : ℝ) * ((q : ℝ) * (B.card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw_sq 2)
          (Nat.cast_nonneg (α := ℝ) q)
    _ = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by ring

/-- 6-line Cauchy-Schwarz character bound: for ANY finite field `F` of cardinality `q`
and any `B : Finset (F × F)` with `3^2 * q^11 < B.card^6`, every `(u, v) : F × F`
lies in `3 (B ⊙ B)`. -/
theorem three_hadamard_sq_eq_univ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : F → ℂ)
    (hχ_add : ∀ x y, χ (x + y) = χ x * χ y)
    (hχ_norm : ∀ x, ‖χ x‖ = 1)
    (hχ_orth : ∀ a : F, ∑ x : F, χ (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0)
    (B : Finset (F × F))
    (hB : 3 ^ 2 * (Fintype.card F) ^ 11 < B.card ^ 6)
    (u v : F) :
    ∃ p₁ ∈ B, ∃ q₁ ∈ B, ∃ p₂ ∈ B, ∃ q₂ ∈ B, ∃ p₃ ∈ B, ∃ q₃ ∈ B,
      p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 = u ∧
      p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 = v := by
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  obtain ⟨hχ0, hχ_neg⟩ := char_zero_and_neg χ hχ_add hχ_norm
  let E : F × F → ℂ := fun rs =>
    ∑ p ∈ B, ∑ p' ∈ B, χ (rs.1 * (p.1 * p'.1) + rs.2 * (p.2 * p'.2))
  let cnt : ℕ :=
    ∑ p₁ ∈ B, ∑ q₁ ∈ B, ∑ p₂ ∈ B, ∑ q₂ ∈ B, ∑ p₃ ∈ B, ∑ q₃ ∈ B,
      if p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 = u ∧
         p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 = v then 1 else 0
  have hcount :
      ∑ rs : F × F, E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v)) = (q : ℂ) ^ 2 * (cnt : ℂ) := by
    have hE3 : ∀ rs : F × F, E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v)) =
        ∑ p₁ ∈ B, ∑ q₁ ∈ B, ∑ p₂ ∈ B, ∑ q₂ ∈ B, ∑ p₃ ∈ B, ∑ q₃ ∈ B,
          χ (rs.1 * (p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 - u)) *
          χ (rs.2 * (p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 - v)) := by
      intro ⟨r, s⟩
      simp only [E, pow_three, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
        Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ =>
        Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun q₃ _ => ?_
      simp only [← hχ_add]
      congr 1; ring
    have hinner :
        ∑ rs : F × F, E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v)) =
        ∑ p₁ ∈ B, ∑ q₁ ∈ B, ∑ p₂ ∈ B, ∑ q₂ ∈ B, ∑ p₃ ∈ B, ∑ q₃ ∈ B,
          (if p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 = u then (q : ℂ) else 0) *
          (if p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 = v then (q : ℂ) else 0) := by
      simp_rw [hE3]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₃ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₃ _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have horth' : ∀ a : F, ∑ r : F, χ (r * a) = if a = 0 then (q : ℂ) else 0 :=
        fun a => by simpa [mul_comm] using hχ_orth a
      simp only [horth', sub_eq_zero]
    rw [hinner]
    simp only [cnt, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
      Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ =>
      Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun q₃ _ => ?_
    by_cases h1 : p₁.1 * q₁.1 + p₂.1 * q₂.1 + p₃.1 * q₃.1 = u <;>
      by_cases h2 : p₁.2 * q₁.2 + p₂.2 * q₂.2 + p₃.2 * q₃.2 = v <;>
      simp [h1, h2, sq]
  have hE_fst : ∀ r : F, r ≠ 0 → ‖E (r, 0)‖ ^ 2 ≤ (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
    intro r hr
    have hle : ∀ a : F, (B.filter fun p => p.1 = a).card ≤ q := fun a =>
      (Finset.card_le_card (s := B.filter fun p => p.1 = a)
        (t := Finset.univ.image fun b : F => (a, b))
        (fun p hp => Finset.mem_image.mpr
          ⟨p.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩)).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ]))
    have heq : E (r, 0) = ∑ p ∈ B, ∑ p' ∈ B, χ (r * (p.1 * p'.1)) := by
      simp only [E, zero_mul, add_zero]
    rw [heq]; exact hadamard_E_axis χ hχ_add hχ_neg hχ_orth B Prod.fst r hr hle
  have hE_snd : ∀ s : F, s ≠ 0 → ‖E (0, s)‖ ^ 2 ≤ (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
    intro s hs
    have hle : ∀ a : F, (B.filter fun p => p.2 = a).card ≤ q := fun a =>
      (Finset.card_le_card (s := B.filter fun p => p.2 = a)
        (t := Finset.univ.image fun b : F => (b, a))
        (fun p hp => Finset.mem_image.mpr
          ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2.symm⟩)).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ]))
    have heq : E (0, s) = ∑ p ∈ B, ∑ p' ∈ B, χ (s * (p.2 * p'.2)) := by
      simp only [E, zero_mul, zero_add]
    rw [heq]; exact hadamard_E_axis χ hχ_add hχ_neg hχ_orth B Prod.snd s hs hle
  have hE00 : E (0, 0) = (B.card : ℂ) ^ 2 := by simp [E, hχ0, sq]
  have hmain : E (0, 0) ^ 3 * χ (-(0 * u) + -(0 * v)) = (B.card : ℂ) ^ 6 := by
    rw [hE00]; simp [hχ0]; ring
  have herr :
      ‖∑ rs ∈ Finset.univ.erase (0, 0), E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v))‖
      < (B.card : ℝ) ^ 6 := by
    have h1 : ‖∑ rs ∈ Finset.univ.erase (0, 0), E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v))‖
        ≤ ∑ rs ∈ Finset.univ.erase (0, 0), ‖E rs‖ ^ 3 := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun rs _ => ?_
      rw [norm_mul, norm_pow, hχ_norm, mul_one]
    have h2 : ∑ rs ∈ Finset.univ.erase (0, 0), ‖E rs‖ ^ 3
        ≤ 3 * Real.sqrt (q : ℝ) ^ 11 * (B.card : ℝ) ^ 3 := by
      have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hBR : (0 : ℝ) ≤ B.card := Nat.cast_nonneg B.card
      have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hqR
      have hbound_each : ∀ rs : F × F,
          (if ¬(rs.1 = 0 ∧ rs.2 = 0) then ‖E rs‖ ^ 3 else (0 : ℝ)) ≤
          (if rs.1 ≠ 0 ∧ rs.2 = 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0) +
          (if rs.1 = 0 ∧ rs.2 ≠ 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0) +
          (if rs.1 ≠ 0 ∧ rs.2 ≠ 0 then (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 else 0) := by
        intro ⟨r, s⟩
        by_cases hr : r = 0 <;> by_cases hs : s = 0
        · simp [hr, hs]
        · subst hr
          simp only [ne_eq, not_true_eq_false, false_and, ite_false, true_and, hs, not_false_eq_true,
            ite_true, zero_add, add_zero]
          have hle := hE_snd s hs
          have hle1 : ‖E (0, s)‖ ≤ Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ) := by
            have hsq2 : (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 2 = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
              calc (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 2
                  = (Real.sqrt (q : ℝ) ^ 2) ^ 3 * (B.card : ℝ) ^ 2 := by ring
                _ = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by rw [hsq_q]
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq2.symm ▸ hle)
          calc ‖E (0, s)‖ ^ 3 ≤ (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 3 := by gcongr
            _ = Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 := by ring
        · subst hs
          simp only [ne_eq, hr, not_false_eq_true, and_true, and_false, not_true_eq_false,
            ite_true, ite_false, add_zero]
          have hle := hE_fst r hr
          have hle1 : ‖E (r, 0)‖ ≤ Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ) := by
            have hsq2 : (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 2 = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
              calc (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 2
                  = (Real.sqrt (q : ℝ) ^ 2) ^ 3 * (B.card : ℝ) ^ 2 := by ring
                _ = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by rw [hsq_q]
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq2.symm ▸ hle)
          calc ‖E (r, 0)‖ ^ 3 ≤ (Real.sqrt (q : ℝ) ^ 3 * (B.card : ℝ)) ^ 3 := by gcongr
            _ = Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 := by ring
        · simp only [ne_eq, hr, hs, not_false_eq_true, and_self, and_false, false_and,
            ite_true, ite_false, zero_add]
          have hle := hadamard_E_both χ hχ_add hχ_neg hχ_orth B r s hr hs
          calc ‖E (r, s)‖ ^ 3 ≤ ((q : ℝ) * (B.card : ℝ)) ^ 3 := by gcongr
            _ = (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 := by ring
      have hsum_er : ∑ rs ∈ Finset.univ.erase (0, 0), ‖E rs‖ ^ 3 =
          ∑ rs : F × F, (if ¬(rs.1 = 0 ∧ rs.2 = 0) then ‖E rs‖ ^ 3 else (0 : ℝ)) := by
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun rs : F × F => ¬(rs.1 = 0 ∧ rs.2 = 0)) = Finset.univ.erase (0, 0) := by
          ext ⟨r, s⟩; simp [Prod.ext_iff]
        rw [this]
      rw [hsum_er]
      calc ∑ rs : F × F, (if ¬(rs.1 = 0 ∧ rs.2 = 0) then ‖E rs‖ ^ 3 else (0 : ℝ))
          ≤ ∑ rs : F × F, ((if rs.1 ≠ 0 ∧ rs.2 = 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0) +
              (if rs.1 = 0 ∧ rs.2 ≠ 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0) +
              (if rs.1 ≠ 0 ∧ rs.2 ≠ 0 then (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 else 0)) :=
            Finset.sum_le_sum fun rs _ => hbound_each rs
        _ ≤ (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) +
            (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) +
            (q : ℝ) ^ 2 * ((q : ℝ) ^ 3 * (B.card : ℝ) ^ 3) := by
            simp only [Finset.sum_add_distrib]
            have hA : ∑ rs : F × F, (if rs.1 ≠ 0 ∧ rs.2 = 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0)
                ≤ (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) := by
              rw [Fintype.sum_prod_type]
              calc ∑ r : F, ∑ s : F, (if r ≠ 0 ∧ s = 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0)
                  ≤ ∑ _r : F, Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 := by
                    refine Finset.sum_le_sum fun r _ => ?_
                    by_cases hr : r = 0
                    · simp [hr]; positivity
                    · simp [hr]
                _ = (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) := by simp [q]
            have hB' : ∑ rs : F × F, (if rs.1 = 0 ∧ rs.2 ≠ 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0)
                ≤ (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) := by
              rw [Fintype.sum_prod_type]
              calc ∑ r : F, ∑ s : F, (if r = 0 ∧ s ≠ 0 then Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 else 0)
                  ≤ ∑ _s : F, Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3 := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_le_sum fun s _ => ?_
                    by_cases hs : s = 0
                    · simp [hs]; positivity
                    · simp [hs]
                _ = (q : ℝ) * (Real.sqrt (q : ℝ) ^ 9 * (B.card : ℝ) ^ 3) := by simp [q]
            have hC' : ∑ rs : F × F, (if rs.1 ≠ 0 ∧ rs.2 ≠ 0 then (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 else 0)
                ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 3 * (B.card : ℝ) ^ 3) := by
              calc ∑ rs : F × F, (if rs.1 ≠ 0 ∧ rs.2 ≠ 0 then (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 else 0)
                  ≤ ∑ _rs : F × F, (q : ℝ) ^ 3 * (B.card : ℝ) ^ 3 := by
                    refine Finset.sum_le_sum fun rs _ => ?_
                    split_ifs
                    · exact le_rfl
                    · positivity
                _ = (q : ℝ) ^ 2 * ((q : ℝ) ^ 3 * (B.card : ℝ) ^ 3) := by simp [q, sq]
            linarith
        _ ≤ 3 * Real.sqrt (q : ℝ) ^ 11 * (B.card : ℝ) ^ 3 := by
            have h11 : (q : ℝ) * Real.sqrt (q : ℝ) ^ 9 = Real.sqrt (q : ℝ) ^ 11 := by
              calc (q : ℝ) * Real.sqrt (q : ℝ) ^ 9
                  = Real.sqrt (q : ℝ) ^ 2 * Real.sqrt (q : ℝ) ^ 9 := by rw [hsq_q]
                _ = Real.sqrt (q : ℝ) ^ 11 := by ring
            have h10 : (q : ℝ) ^ 2 * (q : ℝ) ^ 3 ≤ Real.sqrt (q : ℝ) ^ 11 := by
              have hq1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
                rw [Real.one_le_sqrt]; exact_mod_cast hq_pos
              calc (q : ℝ) ^ 2 * (q : ℝ) ^ 3
                  = (Real.sqrt (q : ℝ) ^ 2) ^ 5 := by rw [hsq_q]; ring
                _ = Real.sqrt (q : ℝ) ^ 10 * 1 := by ring
                _ ≤ Real.sqrt (q : ℝ) ^ 10 * Real.sqrt (q : ℝ) := by gcongr
                _ = Real.sqrt (q : ℝ) ^ 11 := by ring
            nlinarith [pow_nonneg hBR 3]
    have hstrict : 3 * Real.sqrt (q : ℝ) ^ 11 * (B.card : ℝ) ^ 3 < (B.card : ℝ) ^ 6 := by
      have hB_pos : 0 < (B.card : ℝ) := by
        have hpos : 0 < B.card ^ 6 := lt_of_le_of_lt (Nat.zero_le _) hB
        exact_mod_cast (Nat.pos_of_ne_zero (by intro h; simp [h] at hpos))
      have hB_lt : (3 * Real.sqrt (q : ℝ) ^ 11) ^ 2 < ((B.card : ℝ) ^ 3) ^ 2 := by
        have hsq11 : (3 * Real.sqrt (q : ℝ) ^ 11) ^ 2 = (3 ^ 2 : ℝ) * (q : ℝ) ^ 11 := by
          calc (3 * Real.sqrt (q : ℝ) ^ 11) ^ 2
              = 3 ^ 2 * (Real.sqrt (q : ℝ) ^ 2) ^ 11 := by ring
            _ = 3 ^ 2 * (q : ℝ) ^ 11 := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]
        rw [hsq11]
        have hBr : ((3 ^ 2 * q ^ 11 : ℕ) : ℝ) < ((B.card ^ 6 : ℕ) : ℝ) := by exact_mod_cast hB
        push_cast at hBr
        linarith [show ((B.card : ℝ) ^ 3) ^ 2 = (B.card : ℝ) ^ 6 by ring]
      have h3lt : 3 * Real.sqrt (q : ℝ) ^ 11 < (B.card : ℝ) ^ 3 := by
        nlinarith [pow_nonneg (Real.sqrt_nonneg (q : ℝ)) 11, pow_pos hB_pos 3]
      nlinarith [pow_pos hB_pos 3]
    exact lt_of_le_of_lt (h1.trans h2) hstrict
  have hne0 : cnt ≠ 0 := by
    intro hzero
    rw [hzero, Nat.cast_zero, mul_zero] at hcount
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun rs : F × F => E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v))) (Finset.mem_univ (0, 0))
    rw [hmain, hcount] at hsplit
    have heq : (B.card : ℂ) ^ 6 = -(∑ rs ∈ Finset.univ.erase (0, 0), E rs ^ 3 * χ (-(rs.1 * u) + -(rs.2 * v))) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hnorm := congrArg norm heq
    rw [norm_neg, norm_pow, Complex.norm_natCast] at hnorm
    linarith
  obtain ⟨p₁, hp₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  obtain ⟨q₁, hq₁, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨p₂, hp₂, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨q₂, hq₂, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  obtain ⟨p₃, hp₃, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
  obtain ⟨q₃, hq₃, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
  by_contra hnone
  push Not at hnone
  exact h6 (if_neg fun ⟨ha, hb⟩ => hnone p₁ hp₁ q₁ hq₁ p₂ hp₂ q₂ hq₂ p₃ hp₃ q₃ hq₃ ha hb)

end LeafDExp


end Mod_LeafD_Experiment

section Mod_LeafD_BSG

open scoped BigOperators Pointwise
open Finset

namespace LeafDBSG

/-! ### Part 1: Elementary Bipartite 3-Path Lemma (Sudakov–Szemerédi–Vu / Lovett) -/

/-- Given a bipartite graph `E ⊆ A ×ˢ B` with `#E ≥ δ * #A * #B` (`0 < δ ≤ 1`),
there exist `A' ⊆ A` and `B' ⊆ B` with `#A' ≥ (δ / 8) * #A`, `#B' ≥ (δ / 4) * #B`,
such that EVERY `(a, b) ∈ A' ×ˢ B'` has at least `(δ ^ 5 / 4096) * #A * #B`
3-paths `(a, b₁), (a₁, b₁), (a₁, b) ∈ E`. -/
theorem bipartite_three_paths {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (hEsub : E ⊆ A ×ˢ B) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hEcard : δ * (#A : ℝ) * (#B : ℝ) ≤ (#E : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (δ / 8) * (#A : ℝ) ≤ (#A' : ℝ) ∧
      (δ / 4) * (#B : ℝ) ≤ (#B' : ℝ) ∧
      (∀ a ∈ A', (δ / 2) * (#B : ℝ) ≤ ((B.filter fun b => (a, b) ∈ E).card : ℝ)) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (δ ^ 5 / 4096) * (#A : ℝ) * (#B : ℝ) ≤
          ((((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E).card : ℕ) : ℝ) := by
  by_cases hAB0 : #A = 0 ∨ #B = 0
  · rcases hAB0 with hA0 | hB0
    · refine ⟨∅, empty_subset _, B, Subset.rfl, ?_, ?_, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
      · simp [hA0]
      · nlinarith [Nat.cast_nonneg (α := ℝ) #B]
    · refine ⟨A, Subset.rfl, ∅, empty_subset _, ?_, ?_, fun a _ => by simp [Finset.card_eq_zero.mp hB0], fun _ _ _ h => (notMem_empty _ h).elim⟩
      · nlinarith [Nat.cast_nonneg (α := ℝ) #A]
      · simp [hB0]
  push Not at hAB0
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB0.1)
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB0.2)
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hAB0.2)
  let degA : α → ℕ := fun a => (B.filter fun b => (a, b) ∈ E).card
  let A₁ : Finset α := A.filter fun a => (δ / 2) * (#B : ℝ) ≤ (degA a : ℝ)
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ _
  have hE_eq_sum : (#E : ℝ) = ∑ a ∈ A, (degA a : ℝ) := by
    have hnat : #E = ∑ a ∈ A, degA a := by
      have h1 : E = (A ×ˢ B).filter (· ∈ E) := by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun hp => ⟨hEsub hp, hp⟩, fun ⟨_, hp⟩ => hp⟩
      rw [h1, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [degA, Finset.card_filter]
    exact_mod_cast hnat
  let N : β → Finset α := fun b => A₁.filter fun a => (a, b) ∈ E
  have hsum_N : (δ / 2) * (#A : ℝ) * (#B : ℝ) ≤ ∑ b ∈ B, (#(N b) : ℝ) := by
    have hswap : ∑ b ∈ B, #(N b) = ∑ a ∈ A₁, degA a := by
      simp only [N, degA, Finset.card_filter]
      rw [Finset.sum_comm]
    have hswapR : ∑ b ∈ B, (#(N b) : ℝ) = ∑ a ∈ A₁, (degA a : ℝ) := by exact_mod_cast hswap
    rw [hswapR]
    have hsplit : ∑ a ∈ A, (degA a : ℝ) = ∑ a ∈ A₁, (degA a : ℝ) + ∑ a ∈ A \ A₁, (degA a : ℝ) := by
      rw [← Finset.sum_sdiff hA₁_sub, add_comm]
    have hrest : ∑ a ∈ A \ A₁, (degA a : ℝ) ≤ (#A : ℝ) * ((δ / 2) * (#B : ℝ)) := by
      calc ∑ a ∈ A \ A₁, (degA a : ℝ)
          ≤ ∑ _a ∈ A \ A₁, ((δ / 2) * (#B : ℝ)) := Finset.sum_le_sum fun a ha => by
            have hnot : ¬ ((δ / 2) * (#B : ℝ) ≤ (degA a : ℝ)) := fun hge =>
              (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hge⟩)
            linarith
        _ = (#(A \ A₁) : ℝ) * ((δ / 2) * (#B : ℝ)) := by simp
        _ ≤ (#A : ℝ) * ((δ / 2) * (#B : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
              (mul_nonneg (by linarith) hBpos.le)
    linarith
  let common : α → α → ℕ := fun a a' => (B.filter fun b => (a, b) ∈ E ∧ (a', b) ∈ E).card
  let Bad : Finset (α × α) := (A₁ ×ˢ A₁).filter fun p => (common p.1 p.2 : ℝ) < (δ ^ 3 / 128) * (#B : ℝ)
  let Y : β → ℕ := fun b => ((N b ×ˢ N b).filter fun p => p ∈ Bad).card
  have hsum_Nsq : (δ ^ 2 / 4) * (#A : ℝ) ^ 2 * (#B : ℝ) ≤ ∑ b ∈ B, (#(N b) : ℝ) ^ 2 := by
    have hcs : (∑ b ∈ B, (#(N b) : ℝ)) ^ 2 ≤ (#B : ℝ) * ∑ b ∈ B, (#(N b) : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsq : ((δ / 2) * (#A : ℝ) * (#B : ℝ)) ^ 2 ≤ (#B : ℝ) * ∑ b ∈ B, (#(N b) : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) hApos.le) hBpos.le) hsum_N 2).trans hcs
    have hmul : (#B : ℝ) * ((δ ^ 2 / 4) * (#A : ℝ) ^ 2 * (#B : ℝ)) ≤ (#B : ℝ) * ∑ b ∈ B, (#(N b) : ℝ) ^ 2 := by
      linarith [show ((δ / 2) * (#A : ℝ) * (#B : ℝ)) ^ 2 = (#B : ℝ) * ((δ ^ 2 / 4) * (#A : ℝ) ^ 2 * (#B : ℝ)) by ring]
    exact le_of_mul_le_mul_left hmul hBpos
  have hsum_Y : ∑ b ∈ B, (Y b : ℝ) ≤ (δ ^ 3 / 128) * (#A : ℝ) ^ 2 * (#B : ℝ) := by
    have hY_eq : ∑ b ∈ B, Y b = ∑ p ∈ Bad, common p.1 p.2 := by
      have h1 : ∀ b ∈ B, Y b = ∑ p ∈ Bad, if p.1 ∈ N b ∧ p.2 ∈ N b then 1 else 0 := by
        intro b _
        simp only [Y, Finset.card_filter]
        have hsub : Bad ⊆ A₁ ×ˢ A₁ := Finset.filter_subset _ _
        have hNb_sub : N b ×ˢ N b ⊆ A₁ ×ˢ A₁ :=
          Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsum1 : ∑ x ∈ N b ×ˢ N b, (if x ∈ Bad then 1 else 0) =
            ((A₁ ×ˢ A₁).filter fun x => x ∈ Bad ∧ x ∈ N b ×ˢ N b).card := by
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨hNb_sub h1, h2, h1⟩, fun ⟨_, h2, h1⟩ => ⟨h1, h2⟩⟩
        have hsum2 : ∑ p ∈ Bad, (if p.1 ∈ N b ∧ p.2 ∈ N b then 1 else 0) =
            ((A₁ ×ˢ A₁).filter fun x => x ∈ Bad ∧ x ∈ N b ×ˢ N b).card := by
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨fun ⟨h1, h2⟩ => ⟨Finset.mem_product.mp (hsub h1), h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
        exact hsum1.trans hsum2.symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpA : p.1 ∈ A₁ ∧ p.2 ∈ A₁ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      simp only [common, Finset.card_filter, N, Finset.mem_filter, hpA.1, hpA.2, true_and]
    have hY_eqR : ∑ b ∈ B, (Y b : ℝ) = ∑ p ∈ Bad, (common p.1 p.2 : ℝ) := by exact_mod_cast hY_eq
    rw [hY_eqR]
    calc ∑ p ∈ Bad, (common p.1 p.2 : ℝ)
        ≤ ∑ _p ∈ Bad, ((δ ^ 3 / 128) * (#B : ℝ)) := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ = (#Bad : ℝ) * ((δ ^ 3 / 128) * (#B : ℝ)) := by simp
      _ ≤ (#A : ℝ) ^ 2 * ((δ ^ 3 / 128) * (#B : ℝ)) := by
          have hcard : #Bad ≤ #A ^ 2 := by
            calc #Bad ≤ #(A₁ ×ˢ A₁) := Finset.card_le_card (Finset.filter_subset _ _)
              _ = #A₁ * #A₁ := Finset.card_product _ _
              _ ≤ #A * #A := Nat.mul_le_mul (Finset.card_le_card hA₁_sub) (Finset.card_le_card hA₁_sub)
              _ = #A ^ 2 := (sq _).symm
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (div_nonneg (pow_nonneg hδ0.le 3) (by norm_num)) hBpos.le)
      _ = (δ ^ 3 / 128) * (#A : ℝ) ^ 2 * (#B : ℝ) := by ring
  let score : β → ℝ := fun b => (#(N b) : ℝ) ^ 2 - (16 / δ) * (Y b : ℝ)
  have hsum_score : (δ ^ 2 / 8) * (#A : ℝ) ^ 2 * (#B : ℝ) ≤ ∑ b ∈ B, score b := by
    simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h16Y : (16 / δ) * ∑ b ∈ B, (Y b : ℝ) ≤ (δ ^ 2 / 8) * (#A : ℝ) ^ 2 * (#B : ℝ) := by
      calc (16 / δ) * ∑ b ∈ B, (Y b : ℝ)
          ≤ (16 / δ) * ((δ ^ 3 / 128) * (#A : ℝ) ^ 2 * (#B : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_Y (div_nonneg (by norm_num) hδ0.le)
        _ = (δ ^ 2 / 8) * (#A : ℝ) ^ 2 * (#B : ℝ) := by field_simp [hδ0.ne']; ring
    linarith
  obtain ⟨b₀, hb₀, hb₀max⟩ := Finset.exists_max_image B score hBne
  have hscore_b₀ : (δ ^ 2 / 8) * (#A : ℝ) ^ 2 ≤ score b₀ := by
    have hle : ∑ b ∈ B, score b ≤ (#B : ℝ) * score b₀ := by
      calc ∑ b ∈ B, score b ≤ ∑ _b ∈ B, score b₀ := Finset.sum_le_sum fun b hb => hb₀max b hb
        _ = (#B : ℝ) * score b₀ := by simp
    have hmul : (#B : ℝ) * ((δ ^ 2 / 8) * (#A : ℝ) ^ 2) ≤ (#B : ℝ) * score b₀ := by linarith
    exact le_of_mul_le_mul_left hmul hBpos
  set N₀ := N b₀
  have hN₀_sub : N₀ ⊆ A₁ := Finset.filter_subset _ _
  have hN₀_card : (δ / 4) * (#A : ℝ) ≤ (#N₀ : ℝ) := by
    have hsq : ((δ / 4) * (#A : ℝ)) ^ 2 ≤ (#N₀ : ℝ) ^ 2 := by
      have hYnn : (0 : ℝ) ≤ (16 / δ) * (Y b₀ : ℝ) := mul_nonneg (div_nonneg (by norm_num) hδ0.le) (Nat.cast_nonneg _)
      have h1 : (δ ^ 2 / 8) * (#A : ℝ) ^ 2 ≤ (#N₀ : ℝ) ^ 2 - (16 / δ) * (Y b₀ : ℝ) := hscore_b₀
      have h2 : (0 : ℝ) ≤ (δ ^ 2 / 16) * (#A : ℝ) ^ 2 := mul_nonneg (div_nonneg (pow_nonneg hδ0.le 2) (by norm_num)) (pow_nonneg hApos.le 2)
      linarith [show ((δ / 4) * (#A : ℝ)) ^ 2 = (δ ^ 2 / 16) * (#A : ℝ) ^ 2 by ring]
    exact (sq_le_sq₀ (mul_nonneg (by linarith) hApos.le) (Nat.cast_nonneg _)).mp hsq
  have hN₀_pos : (0 : ℝ) < (#N₀ : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hApos) hN₀_card
  have hY₀_le : (16 / δ) * (Y b₀ : ℝ) ≤ (#N₀ : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) ≤ (δ ^ 2 / 8) * (#A : ℝ) ^ 2 := mul_nonneg (div_nonneg (pow_nonneg hδ0.le 2) (by norm_num)) (pow_nonneg hApos.le 2)
    have h2 : (δ ^ 2 / 8) * (#A : ℝ) ^ 2 ≤ (#N₀ : ℝ) ^ 2 - (16 / δ) * (Y b₀ : ℝ) := hscore_b₀
    linarith
  let badDeg : α → ℕ := fun a => (N₀.filter fun a' => (a, a') ∈ Bad).card
  let A' : Finset α := N₀.filter fun a => (badDeg a : ℝ) ≤ (δ / 8) * (#N₀ : ℝ)
  let B' : Finset β := B.filter fun b => (δ / 4) * (#N₀ : ℝ) ≤ (#(N b ∩ N₀) : ℝ)
  have hA'_sub : A' ⊆ A := (Finset.filter_subset _ _).trans (hN₀_sub.trans hA₁_sub)
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
  have hA'_card : (δ / 8) * (#A : ℝ) ≤ (#A' : ℝ) := by
    have hbad_sum : ∑ a ∈ N₀, badDeg a = Y b₀ := by
      simp only [badDeg, Y, Finset.card_filter, Finset.sum_product]; rfl
    have hbad_sumR : ∑ a ∈ N₀, (badDeg a : ℝ) = (Y b₀ : ℝ) := by exact_mod_cast hbad_sum
    have hmarkov : (#(N₀ \ A') : ℝ) * ((δ / 8) * (#N₀ : ℝ)) ≤ (Y b₀ : ℝ) := by
      calc (#(N₀ \ A') : ℝ) * ((δ / 8) * (#N₀ : ℝ))
          = ∑ _a ∈ N₀ \ A', ((δ / 8) * (#N₀ : ℝ)) := by simp
        _ ≤ ∑ a ∈ N₀ \ A', (badDeg a : ℝ) := Finset.sum_le_sum fun a ha => by
            have hnot : ¬ ((badDeg a : ℝ) ≤ (δ / 8) * (#N₀ : ℝ)) := fun hle =>
              (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hle⟩)
            linarith
        _ ≤ ∑ a ∈ N₀, (badDeg a : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        _ = (Y b₀ : ℝ) := hbad_sumR
    have hY_half : (Y b₀ : ℝ) ≤ (δ / 16) * (#N₀ : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hY₀_le (show (0 : ℝ) ≤ δ / 16 by linarith)
      have hcancel : (δ / 16) * ((16 / δ) * (Y b₀ : ℝ)) = (Y b₀ : ℝ) := by field_simp [hδ0.ne']
      linarith
    have hdiff_le : (#(N₀ \ A') : ℝ) ≤ (1 / 2) * (#N₀ : ℝ) := by
      have h1 : (#(N₀ \ A') : ℝ) * ((δ / 8) * (#N₀ : ℝ)) ≤ ((1 / 2) * (#N₀ : ℝ)) * ((δ / 8) * (#N₀ : ℝ)) := by
        linarith [show ((1 / 2) * (#N₀ : ℝ)) * ((δ / 8) * (#N₀ : ℝ)) = (δ / 16) * (#N₀ : ℝ) ^ 2 by ring]
      exact le_of_mul_le_mul_right h1 (mul_pos (by linarith) hN₀_pos)
    have hcard_sdiff : (#(N₀ \ A') : ℝ) + (#A' : ℝ) = (#N₀ : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ N₀)
    linarith
  have hB'_card : (δ / 4) * (#B : ℝ) ≤ (#B' : ℝ) := by
    have hsum_inter : ∑ b ∈ B, #(N b ∩ N₀) = ∑ a ∈ N₀, degA a := by
      have h1 : ∀ b ∈ B, #(N b ∩ N₀) = ∑ a ∈ N₀, if (a, b) ∈ E then 1 else 0 := by
        intro b _
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext a; simp only [Finset.mem_inter, Finset.mem_filter, N]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨hN₀_sub h3, h2⟩, h3⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [degA, Finset.card_filter]
    have hsum_low : (δ / 2) * (#N₀ : ℝ) * (#B : ℝ) ≤ ∑ b ∈ B, (#(N b ∩ N₀) : ℝ) := by
      have heq : ∑ b ∈ B, (#(N b ∩ N₀) : ℝ) = ∑ a ∈ N₀, (degA a : ℝ) := by exact_mod_cast hsum_inter
      rw [heq]
      calc (δ / 2) * (#N₀ : ℝ) * (#B : ℝ)
          = ∑ _a ∈ N₀, ((δ / 2) * (#B : ℝ)) := by simp; ring
        _ ≤ ∑ a ∈ N₀, (degA a : ℝ) := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (hN₀_sub ha)).2
    have hsplit : ∑ b ∈ B, (#(N b ∩ N₀) : ℝ) ≤ (#B' : ℝ) * (#N₀ : ℝ) + (#B : ℝ) * ((δ / 4) * (#N₀ : ℝ)) := by
      have h1 : ∑ b ∈ B, (#(N b ∩ N₀) : ℝ) =
          ∑ b ∈ B', (#(N b ∩ N₀) : ℝ) + ∑ b ∈ B \ B', (#(N b ∩ N₀) : ℝ) := by
        rw [← Finset.sum_sdiff hB'_sub, add_comm]
      rw [h1]
      have hl : ∑ b ∈ B', (#(N b ∩ N₀) : ℝ) ≤ (#B' : ℝ) * (#N₀ : ℝ) := by
        calc ∑ b ∈ B', (#(N b ∩ N₀) : ℝ)
            ≤ ∑ _b ∈ B', (#N₀ : ℝ) := Finset.sum_le_sum fun b _ => Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
          _ = (#B' : ℝ) * (#N₀ : ℝ) := by simp
      have hr : ∑ b ∈ B \ B', (#(N b ∩ N₀) : ℝ) ≤ (#B : ℝ) * ((δ / 4) * (#N₀ : ℝ)) := by
        calc ∑ b ∈ B \ B', (#(N b ∩ N₀) : ℝ)
            ≤ ∑ _b ∈ B \ B', ((δ / 4) * (#N₀ : ℝ)) := Finset.sum_le_sum fun b hb => by
              have hnot : ¬ ((δ / 4) * (#N₀ : ℝ) ≤ (#(N b ∩ N₀) : ℝ)) := fun hge =>
                (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hge⟩)
              linarith
          _ = (#(B \ B') : ℝ) * ((δ / 4) * (#N₀ : ℝ)) := by simp
          _ ≤ (#B : ℝ) * ((δ / 4) * (#N₀ : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
                (mul_nonneg (by linarith) hN₀_pos.le)
      linarith
    have hmul : ((δ / 4) * (#B : ℝ)) * (#N₀ : ℝ) ≤ (#B' : ℝ) * (#N₀ : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hN₀_pos
  -- Step 5: Every (a, b) ∈ A' × B' has ≥ (δ^5 / 4096) * #A * #B 3-paths!
  refine ⟨A', hA'_sub, B', hB'_sub, hA'_card, hB'_card,
    fun a ha => (Finset.mem_filter.mp (hN₀_sub (Finset.mem_filter.mp ha).1)).2,
    fun a ha b hb => ?_⟩
  have haN₀ : a ∈ N₀ := (Finset.mem_filter.mp ha).1
  have haBad : (badDeg a : ℝ) ≤ (δ / 8) * (#N₀ : ℝ) := (Finset.mem_filter.mp ha).2
  have hbInter : (δ / 4) * (#N₀ : ℝ) ≤ (#(N b ∩ N₀) : ℝ) := (Finset.mem_filter.mp hb).2
  let Good : Finset α := (N b ∩ N₀).filter fun a' => (a, a') ∉ Bad
  have hGood_card : (δ / 8) * (#N₀ : ℝ) ≤ (#Good : ℝ) := by
    have hbad_sub : (N b ∩ N₀) \ Good ⊆ N₀.filter fun a' => (a, a') ∈ Bad := by
      intro a' ha'
      have h1 := (Finset.mem_sdiff.mp ha').1
      have h2 := (Finset.mem_sdiff.mp ha').2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).2, ?_⟩
      by_contra hnot
      exact h2 (Finset.mem_filter.mpr ⟨h1, hnot⟩)
    have hbad_le : (#((N b ∩ N₀) \ Good) : ℝ) ≤ (badDeg a : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hbad_sub)
    have hsdiff : (#((N b ∩ N₀) \ Good) : ℝ) + (#Good : ℝ) = (#(N b ∩ N₀) : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    linarith
  have hGood_A : Good ⊆ A := (Finset.filter_subset _ _).trans (Finset.inter_subset_right.trans (hN₀_sub.trans hA₁_sub))
  have hpaths_ge :
      ∑ a' ∈ Good, (common a a' : ℝ) ≤
      ((((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E).card : ℕ) : ℝ) := by
    have hnat : ∑ a' ∈ Good, common a a' ≤
        ((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E).card := by
      rw [Finset.card_filter, Finset.sum_product]
      calc ∑ a' ∈ Good, common a a'
          = ∑ a' ∈ Good, ∑ b' ∈ B, if (a, b') ∈ E ∧ (a', b') ∈ E ∧ (a', b) ∈ E then 1 else 0 := by
            refine Finset.sum_congr rfl fun a' ha' => ?_
            have ha'Nb : a' ∈ N b := (Finset.mem_inter.mp (Finset.mem_filter.mp ha').1).1
            have ha'bE : (a', b) ∈ E := (Finset.mem_filter.mp ha'Nb).2
            simp only [common, Finset.card_filter, ha'bE, and_true]
        _ ≤ ∑ a' ∈ A, ∑ b' ∈ B, if (a, b') ∈ E ∧ (a', b') ∈ E ∧ (a', b) ∈ E then 1 else 0 :=
            Finset.sum_le_sum_of_subset hGood_A
    exact_mod_cast hnat
  have hGood_common : ∀ a' ∈ Good, (δ ^ 3 / 128) * (#B : ℝ) ≤ (common a a' : ℝ) := by
    intro a' ha'
    have hnotBad : (a, a') ∉ Bad := (Finset.mem_filter.mp ha').2
    have ha'A₁ : a' ∈ A₁ := hN₀_sub (Finset.mem_inter.mp (Finset.mem_filter.mp ha').1).2
    have hpair : (a, a') ∈ A₁ ×ˢ A₁ := Finset.mem_product.mpr ⟨hN₀_sub haN₀, ha'A₁⟩
    by_contra hlt
    push Not at hlt
    exact hnotBad (Finset.mem_filter.mpr ⟨hpair, hlt⟩)
  calc (δ ^ 5 / 4096) * (#A : ℝ) * (#B : ℝ)
      = ((δ / 8) * ((δ / 4) * (#A : ℝ))) * ((δ ^ 3 / 128) * (#B : ℝ)) := by ring
    _ ≤ ((δ / 8) * (#N₀ : ℝ)) * ((δ ^ 3 / 128) * (#B : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀_card (by linarith))
          (mul_nonneg (div_nonneg (pow_nonneg hδ0.le 3) (by norm_num)) hBpos.le)
    _ ≤ (#Good : ℝ) * ((δ ^ 3 / 128) * (#B : ℝ)) :=
        mul_le_mul_of_nonneg_right hGood_card
          (mul_nonneg (div_nonneg (pow_nonneg hδ0.le 3) (by norm_num)) hBpos.le)
    _ = ∑ _a' ∈ Good, ((δ ^ 3 / 128) * (#B : ℝ)) := by simp
    _ ≤ ∑ a' ∈ Good, (common a a' : ℝ) := Finset.sum_le_sum hGood_common
    _ ≤ _ := hpaths_ge

/-! ### Part 2: Balog–Szemerédi–Gowers (Both Multiplicative & Additive via `@[to_additive]`) -/

/-- **Balog–Szemerédi–Gowers (multiplicative 3-path & product-set version)** in any `CommGroup G`:
If `Eₘ[A, B] ≥ (#A)^2 * (#B) / K` (with `K ≥ 1`, `#A, #B ≥ 1`), then there exist subsets
`A' ⊆ A`, `B' ⊆ B` such that:
1. `#A' ≥ #A / (16 * K)`, `#B' ≥ #B / (8 * K)`;
2. Every `(a, b) ∈ A' ×ˢ B'` has at least `(#A * #B) / (2^17 * K^5)` 3-paths in the popular-product
   graph `P = {z ∈ A * B : r(z) ≥ #A / (2 K)}` (with `#P ≤ 2 * K * #B`);
3. `#(A' * B') ≤ 2^20 * K^8 * (#B)^2 / #A` (when `#A = #B`, `#(A' * B') ≤ 2^20 * K^8 * #A`!). -/
theorem bsg_mul {G : Type*} [CommGroup G] [DecidableEq G]
    (A B : Finset G) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (K : ℝ) (hK : 1 ≤ K)
    (hE : (#A : ℝ) ^ 2 * (#B : ℝ) / K ≤
      ((∑ z ∈ A * B, (((A ×ˢ B).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A : ℝ) / (16 * K) ≤ (#A' : ℝ) ∧
      (#B : ℝ) / (8 * K) ≤ (#B' : ℝ) ∧
      (#(A' * B') : ℝ) * (#A : ℝ) ≤ 2 ^ 20 * K ^ 8 * (#B : ℝ) ^ 2 ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5) ≤
          ((((A ×ˢ B).filter fun p =>
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 * q.2 = a * p.2).card : ℝ) ∧
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 * q.2 = p.1 * p.2).card : ℝ) ∧
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 * q.2 = p.1 * b).card : ℝ)).card : ℕ) : ℝ) := by
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hKpos : 0 < K := by linarith
  let r : G → ℕ := fun z => ((A ×ˢ B).filter fun p => p.1 * p.2 = z).card
  let P : Finset G := (A * B).filter fun z => (#A : ℝ) / (2 * K) ≤ (r z : ℝ)
  let E : Finset (G × G) := (A ×ˢ B).filter fun p => p.1 * p.2 ∈ P
  have hr_sum : ∑ z ∈ A * B, r z = #A * #B := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ B) (A * B) (fun p => p.1 * p.2)
    have hfilt : (A ×ˢ B).filter (fun p => p.1 * p.2 ∈ A * B) = A ×ˢ B :=
      Finset.filter_true_of_mem fun ⟨a, b⟩ hp =>
        Finset.mul_mem_mul (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
    rw [hfilt, Finset.card_product] at hfib
    exact hfib
  have hP_card : (#P : ℝ) ≤ 2 * K * (#B : ℝ) := by
    have h1 : (#P : ℝ) * ((#A : ℝ) / (2 * K)) ≤ (#A : ℝ) * (#B : ℝ) := by
      calc (#P : ℝ) * ((#A : ℝ) / (2 * K))
          = ∑ _z ∈ P, ((#A : ℝ) / (2 * K)) := by simp
        _ ≤ ∑ z ∈ P, (r z : ℝ) := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
        _ ≤ ∑ z ∈ A * B, (r z : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ = (#A : ℝ) * (#B : ℝ) := by exact_mod_cast hr_sum
    have hmul : (#A : ℝ) * (#P : ℝ) ≤ (#A : ℝ) * (2 * K * (#B : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * K by linarith)
      have hcancel : (#P : ℝ) * ((#A : ℝ) / (2 * K)) * (2 * K) = (#A : ℝ) * (#P : ℝ) := by
        field_simp [hKpos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hApos
  have hr_le_A : ∀ z : G, r z ≤ #A := by
    intro z
    calc r z ≤ (A.image fun a => (a, a⁻¹ * z)).card := by
          apply Finset.card_le_card
          intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact Finset.mem_image.mpr ⟨a, hp.1.1, Prod.ext rfl (by rw [← hp.2]; group)⟩
      _ ≤ #A := Finset.card_image_le
  have hE_card : (1 / (2 * K)) * (#A : ℝ) * (#B : ℝ) ≤ (#E : ℝ) := by
    have hE_eq : #E = ∑ z ∈ P, r z := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ B) P (fun p => p.1 * p.2)
      exact hfib.symm
    have hE_eqR : (#E : ℝ) = ∑ z ∈ P, (r z : ℝ) := by exact_mod_cast hE_eq
    have hsplit : ∑ z ∈ A * B, (r z : ℝ) ^ 2 = ∑ z ∈ P, (r z : ℝ) ^ 2 + ∑ z ∈ (A * B) \ P, (r z : ℝ) ^ 2 := by
      have hPsub : P ⊆ A * B := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hPsub, add_comm]
    have hP_sq : ∑ z ∈ P, (r z : ℝ) ^ 2 ≤ (#A : ℝ) * (#E : ℝ) := by
      rw [hE_eqR, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hle : (r z : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hr_le_A z
      nlinarith [Nat.cast_nonneg (α := ℝ) (r z)]
    have hrest_sq : ∑ z ∈ (A * B) \ P, (r z : ℝ) ^ 2 ≤ ((#A : ℝ) / (2 * K)) * ((#A : ℝ) * (#B : ℝ)) := by
      calc ∑ z ∈ (A * B) \ P, (r z : ℝ) ^ 2
          ≤ ∑ z ∈ (A * B) \ P, ((#A : ℝ) / (2 * K)) * (r z : ℝ) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hnot : ¬ ((#A : ℝ) / (2 * K) ≤ (r z : ℝ)) := fun hge =>
              (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, hge⟩)
            nlinarith [Nat.cast_nonneg (α := ℝ) (r z)]
        _ = ((#A : ℝ) / (2 * K)) * ∑ z ∈ (A * B) \ P, (r z : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((#A : ℝ) / (2 * K)) * ∑ z ∈ A * B, (r z : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _))
              (div_nonneg hApos.le (by linarith))
        _ = ((#A : ℝ) / (2 * K)) * ((#A : ℝ) * (#B : ℝ)) := by rw [show ∑ z ∈ A * B, (r z : ℝ) = (#A : ℝ) * (#B : ℝ) by exact_mod_cast hr_sum]
    have hER : (#A : ℝ) ^ 2 * (#B : ℝ) / K ≤ ∑ z ∈ A * B, (r z : ℝ) ^ 2 := by
      simpa only [Nat.cast_sum, Nat.cast_pow] using hE
    have hmul : (#A : ℝ) * ((1 / (2 * K)) * (#A : ℝ) * (#B : ℝ)) ≤ (#A : ℝ) * (#E : ℝ) := by
      have hid1 : (#A : ℝ) ^ 2 * (#B : ℝ) / K - ((#A : ℝ) / (2 * K)) * ((#A : ℝ) * (#B : ℝ)) =
          (#A : ℝ) * ((1 / (2 * K)) * (#A : ℝ) * (#B : ℝ)) := by field_simp [hKpos.ne']; ring
      linarith
    exact le_of_mul_le_mul_left hmul hApos
  -- Apply bipartite_three_paths with δ = 1 / (2 * K)!
  have hδ0 : 0 < 1 / (2 * K) := by positivity
  have hδ1 : 1 / (2 * K) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  obtain ⟨A', hA'sub, B', hB'sub, hA'card, hB'card, _, hpaths⟩ :=
    bipartite_three_paths A B E (Finset.filter_subset _ _) (1 / (2 * K)) hδ0 hδ1 hE_card
  have hA'c : (#A : ℝ) / (16 * K) ≤ (#A' : ℝ) := by
    have : 1 / (2 * K) / 8 * (#A : ℝ) = (#A : ℝ) / (16 * K) := by field_simp [hKpos.ne']; ring
    linarith
  have hB'c : (#B : ℝ) / (8 * K) ≤ (#B' : ℝ) := by
    have : 1 / (2 * K) / 4 * (#B : ℝ) = (#B : ℝ) / (8 * K) := by field_simp [hKpos.ne']; ring
    linarith
  have hpaths' : ∀ a ∈ A', ∀ b ∈ B',
      (#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5) ≤
        ((((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E).card : ℕ) : ℝ) := by
    intro a ha b hb
    have h1 := hpaths a ha b hb
    have heq : (1 / (2 * K)) ^ 5 / 4096 * (#A : ℝ) * (#B : ℝ) = (#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5) := by
      field_simp [hKpos.ne']; ring
    linarith
  -- Deduce #(A' * B') * #A ≤ 2^20 * K^8 * #B^2 from 3-paths into P^3!
  have hprod_le : (#(A' * B') : ℝ) * (#A : ℝ) ≤ 2 ^ 20 * K ^ 8 * (#B : ℝ) ^ 2 := by
    -- Pick a witness (a_z, b_z) ∈ A' × B' for each z ∈ A' * B'
    have hwit : ∀ z ∈ A' * B', ∃ ab : G × G, ab.1 ∈ A' ∧ ab.2 ∈ B' ∧ ab.1 * ab.2 = z := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hz
      exact ⟨(a, b), ha, hb, rfl⟩
    choose wit hwit_a hwit_b hwit_mul using hwit
    -- Each z ∈ A' * B' and 3-path (a₁, b₁) maps injectively to (a_z * b₁, a₁ * b₁, a₁ * b_z) ∈ P ×ˢ P ×ˢ P!
    let S := (A' * B').sigma fun z =>
      (A ×ˢ B).filter fun p =>
        (if hz : z ∈ A' * B' then ((wit z hz).1, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, (wit z hz).2) ∈ E else False)
    have hS_inj : Set.InjOn
        (fun x : Σ z : G, G × G =>
          if hz : x.1 ∈ A' * B' then ((wit x.1 hz).1 * x.2.2, x.2.1 * x.2.2, x.2.1 * (wit x.1 hz).2) else (1, 1, 1))
        (S : Set (Σ z : G, G × G)) := by
      intro ⟨z₁, ⟨a₁, b₁⟩⟩ h1 ⟨z₂, ⟨a₂, b₂⟩⟩ h2 heq
      simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_filter] at h1 h2
      have hz1 : z₁ ∈ A' * B' := h1.1
      have hz2 : z₂ ∈ A' * B' := h2.1
      simp only [hz1, hz2, dif_pos, Prod.mk.injEq] at heq
      have hz_eq : z₁ = z₂ := by
        calc z₁ = (wit z₁ hz1).1 * (wit z₁ hz1).2 := (hwit_mul z₁ hz1).symm
          _ = ((wit z₁ hz1).1 * b₁) * (a₁ * b₁)⁻¹ * (a₁ * (wit z₁ hz1).2) := by group
          _ = ((wit z₂ hz2).1 * b₂) * (a₂ * b₂)⁻¹ * (a₂ * (wit z₂ hz2).2) := by rw [heq.1, heq.2.1, heq.2.2]
          _ = (wit z₂ hz2).1 * (wit z₂ hz2).2 := by group
          _ = z₂ := hwit_mul z₂ hz2
      subst hz_eq
      have hb_eq : b₁ = b₂ := mul_left_cancel heq.1
      subst hb_eq
      have ha_eq : a₁ = a₂ := mul_right_cancel heq.2.1
      subst ha_eq
      rfl
    have hS_maps : Set.MapsTo
        (fun x : Σ z : G, G × G =>
          if hz : x.1 ∈ A' * B' then ((wit x.1 hz).1 * x.2.2, x.2.1 * x.2.2, x.2.1 * (wit x.1 hz).2) else (1, 1, 1))
        (S : Set (Σ z : G, G × G)) ((P ×ˢ P ×ˢ P : Finset (G × G × G)) : Set (G × G × G)) := by
      intro ⟨z, ⟨a₁, b₁⟩⟩ h1
      simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_filter] at h1
      have hz : z ∈ A' * B' := h1.1
      have hcond := h1.2.2
      simp only [hz, dif_pos] at hcond ⊢
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hcond.1).2,
        Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hcond.2.1).2, (Finset.mem_filter.mp hcond.2.2).2⟩⟩
    have hS_le : #S ≤ #P ^ 3 := by
      have h1 := Finset.card_le_card_of_injOn _ hS_maps hS_inj
      simpa [Finset.card_product, pow_three] using h1
    have hS_ge : (#(A' * B') : ℝ) * ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5)) ≤ (#S : ℝ) := by
      have hcard_eq : #S = ∑ z ∈ A' * B',
          ((A ×ˢ B).filter fun p =>
            if hz : z ∈ A' * B' then ((wit z hz).1, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, (wit z hz).2) ∈ E else False).card :=
        Finset.card_sigma _ _
      have hcardR : (#S : ℝ) = ∑ z ∈ A' * B',
          ((((A ×ˢ B).filter fun p =>
            if hz : z ∈ A' * B' then ((wit z hz).1, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, (wit z hz).2) ∈ E else False).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_eq
      rw [hcardR]
      calc (#(A' * B') : ℝ) * ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5))
          = ∑ _z ∈ A' * B', ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun z hz => by
            simpa only [hz, dif_pos] using hpaths' (wit z hz).1 (hwit_a z hz) (wit z hz).2 (hwit_b z hz)
    have hP3 : (#P : ℝ) ^ 3 ≤ (2 * K * (#B : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card 3
    have hSR : (#S : ℝ) ≤ (#P : ℝ) ^ 3 := by exact_mod_cast hS_le
    have hcomb : (#(A' * B') : ℝ) * ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5)) ≤ 8 * K ^ 3 * (#B : ℝ) ^ 3 := by
      linarith [show (2 * K * (#B : ℝ)) ^ 3 = 8 * K ^ 3 * (#B : ℝ) ^ 3 by ring]
    have hmul := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ) ≤ 2 ^ 17 * K ^ 5 by positivity)
    have hcancel : (#(A' * B') : ℝ) * ((#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5)) * (2 ^ 17 * K ^ 5) =
        (#B : ℝ) * ((#(A' * B') : ℝ) * (#A : ℝ)) := by field_simp [hKpos.ne']
    have hrhs : 8 * K ^ 3 * (#B : ℝ) ^ 3 * (2 ^ 17 * K ^ 5) = (#B : ℝ) * (2 ^ 20 * K ^ 8 * (#B : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left (by linarith) hBpos
  refine ⟨A', hA'sub, B', hB'sub, hA'c, hB'c, hprod_le, fun a ha b hb => ?_⟩
  have h1 := hpaths' a ha b hb
  refine h1.trans ?_
  have hsub : ((A ×ˢ B).filter fun p => (a, p.2) ∈ E ∧ (p.1, p.2) ∈ E ∧ (p.1, b) ∈ E) ⊆
      ((A ×ˢ B).filter fun p =>
        (#A : ℝ) / (2 * K) ≤ (r (a * p.2) : ℝ) ∧
        (#A : ℝ) / (2 * K) ≤ (r (p.1 * p.2) : ℝ) ∧
        (#A : ℝ) / (2 * K) ≤ (r (p.1 * b) : ℝ)) := by
    intro p hp
    simp only [Finset.mem_filter, E, P] at hp ⊢
    exact ⟨hp.1, hp.2.1.2.2, hp.2.2.1.2.2, hp.2.2.2.2.2⟩
  exact Nat.cast_le.mpr (Finset.card_le_card hsub)

theorem bsg_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (K : ℝ) (hK : 1 ≤ K)
    (hE : (#A : ℝ) ^ 2 * (#B : ℝ) / K ≤
      ((∑ z ∈ A + B, (((A ×ˢ B).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A : ℝ) / (16 * K) ≤ (#A' : ℝ) ∧
      (#B : ℝ) / (8 * K) ≤ (#B' : ℝ) ∧
      (#(A' + B') : ℝ) * (#A : ℝ) ≤ 2 ^ 20 * K ^ 8 * (#B : ℝ) ^ 2 ∧
      ∀ a ∈ A', ∀ b ∈ B',
        (#A : ℝ) * (#B : ℝ) / (2 ^ 17 * K ^ 5) ≤
          ((((A ×ˢ B).filter fun p =>
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = a + p.2).card : ℝ) ∧
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2).card : ℝ) ∧
            (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + b).card : ℝ)).card : ℕ) : ℝ) := by
  let e : G ≃ Multiplicative G := Multiplicative.ofAdd
  let Am : Finset (Multiplicative G) := A.map e.toEmbedding
  let Bm : Finset (Multiplicative G) := B.map e.toEmbedding
  have hAm_card : #Am = #A := Finset.card_map _
  have hBm_card : #Bm = #B := Finset.card_map _
  have hmul_eq : ∀ S T : Finset G, (S.map e.toEmbedding) * (T.map e.toEmbedding) = (S + T).map e.toEmbedding := by
    intro S T; ext z; simp only [Finset.mem_mul, Finset.mem_map, Finset.mem_add, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, rfl⟩
  have hrep : ∀ z : G, ((Am ×ˢ Bm).filter fun p => p.1 * p.2 = e z).card =
      ((A ×ˢ B).filter fun p => p.1 + p.2 = z).card := by
    intro z
    refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Am, Bm, Finset.mem_map, Equiv.toEmbedding_apply] at hp ⊢
      rcases hp with ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, hmul⟩
      refine ⟨⟨by simpa [← hae] using ha, by simpa [← hbe] using hb⟩, ?_⟩
      apply e.injective
      rw [show e (e.symm p.1 + e.symm p.2) = e (e.symm p.1) * e (e.symm p.2) from ofAdd_add _ _]
      simpa [← hae, ← hbe] using hmul
    · intro p₁ _ p₂ _ h
      exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) (e.symm.injective (congrArg Prod.snd h))
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h
      refine ⟨(e a, e b), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Am, Bm, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨⟨⟨a, h.1.1, rfl⟩, ⟨b, h.1.2, rfl⟩⟩, (ofAdd_add a b).symm.trans (congrArg e h.2)⟩
  have hEm : (#Am : ℝ) ^ 2 * (#Bm : ℝ) / K ≤
      ((∑ z ∈ Am * Bm, (((Am ×ˢ Bm).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) := by
    rw [hAm_card, hBm_card, hmul_eq, Finset.sum_map]
    simpa [Equiv.toEmbedding_apply, hrep] using hE
  obtain ⟨Am', hAm'sub, Bm', hBm'sub, hA'c, hB'c, hprod, hpaths⟩ :=
    bsg_mul Am Bm hAne.map hBne.map K hK hEm
  let A' : Finset G := Am'.map e.symm.toEmbedding
  let B' : Finset G := Bm'.map e.symm.toEmbedding
  have hA'm : A'.map e.toEmbedding = Am' := by ext x; simp [A']
  have hB'm : B'.map e.toEmbedding = Bm' := by ext x; simp [B']
  refine ⟨A', ?_, B', ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨a', ha', hae⟩ := Finset.mem_map.mp (hAm'sub hx)
    simpa [← hae] using ha'
  · intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨b', hb', hbe⟩ := Finset.mem_map.mp (hBm'sub hy)
    simpa [← hbe] using hb'
  · simpa [A', hAm_card] using hA'c
  · simpa [B', hBm_card] using hB'c
  · have hc : #(Am' * Bm') = #(A' + B') := by rw [← hA'm, ← hB'm, hmul_eq, Finset.card_map]
    simpa [hc, hAm_card, hBm_card] using hprod
  · intro a ha b hb
    have hea : e a ∈ Am' := by rw [← hA'm]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
    have heb : e b ∈ Bm' := by rw [← hB'm]; exact Finset.mem_map.mpr ⟨b, hb, rfl⟩
    have hp := hpaths (e a) hea (e b) heb
    rw [hAm_card, hBm_card] at hp
    have hcard_eq :
        ((Am ×ˢ Bm).filter fun p =>
          (#A : ℝ) / (2 * K) ≤ (((Am ×ˢ Bm).filter fun q => q.1 * q.2 = e a * p.2).card : ℝ) ∧
          (#A : ℝ) / (2 * K) ≤ (((Am ×ˢ Bm).filter fun q => q.1 * q.2 = p.1 * p.2).card : ℝ) ∧
          (#A : ℝ) / (2 * K) ≤ (((Am ×ˢ Bm).filter fun q => q.1 * q.2 = p.1 * e b).card : ℝ)).card =
        ((A ×ˢ B).filter fun p =>
          (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = a + p.2).card : ℝ) ∧
          (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2).card : ℝ) ∧
          (#A : ℝ) / (2 * K) ≤ (((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + b).card : ℝ)).card := by
      refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
      · rintro ⟨p1, p2⟩ hp'
        simp only [Finset.mem_filter, Finset.mem_product] at hp' ⊢
        obtain ⟨⟨hp1, hp2⟩, h1, h2, h3⟩ := hp'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp1
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hp2
        simp only [Equiv.toEmbedding_apply] at h1 h2 h3 ⊢
        have hr1 := hrep (a + y); rw [show e (a + y) = e a * e y from ofAdd_add a y] at hr1
        have hr2 := hrep (x + y); rw [show e (x + y) = e x * e y from ofAdd_add x y] at hr2
        have hr3 := hrep (x + b); rw [show e (x + b) = e x * e b from ofAdd_add x b] at hr3
        refine ⟨⟨by simpa using hx, by simpa using hy⟩, ?_, ?_, ?_⟩
        · simpa [hr1] using h1
        · simpa [hr2] using h2
        · simpa [hr3] using h3
      · intro p₁ _ p₂ _ h
        exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) (e.symm.injective (congrArg Prod.snd h))
      · rintro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter, Finset.mem_product] at hxy
        refine ⟨(e x, e y), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        have hr1 := hrep (a + y); rw [show e (a + y) = e a * e y from ofAdd_add a y] at hr1
        have hr2 := hrep (x + y); rw [show e (x + y) = e x * e y from ofAdd_add x y] at hr2
        have hr3 := hrep (x + b); rw [show e (x + b) = e x * e b from ofAdd_add x b] at hr3
        exact ⟨⟨Finset.mem_map.mpr ⟨x, hxy.1.1, rfl⟩, Finset.mem_map.mpr ⟨y, hxy.1.2, rfl⟩⟩,
          by simpa [hr1] using hxy.2.1,
          by simpa [hr2] using hxy.2.2.1,
          by simpa [hr3] using hxy.2.2.2⟩
    simpa [hcard_eq] using hp

end LeafDBSG

end Mod_LeafD_BSG

section Mod_LeafD_ArtinSchreierPT

open scoped BigOperators
open Polynomial Finset

namespace LeafDAS

/- ## Section 1: Base-`p` Digit Representation -/

def asDigit (p a i : ℕ) : ℕ := (a / p ^ i) % p

lemma asDigit_lt {p : ℕ} (hp : 0 < p) (a i : ℕ) : asDigit p a i < p :=
  Nat.mod_lt _ hp

lemma sum_digits_lt_pow {p : ℕ} (hp : 0 < p) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ i < k, d i < p) →
      ∑ i ∈ range k, d i * p ^ i < p ^ k
  | 0, _, _ => by simp
  | k + 1, d, hd => by
    rw [Finset.sum_range_succ, pow_succ]
    have hprev : ∑ i ∈ range k, d i * p ^ i < p ^ k :=
      sum_digits_lt_pow hp k d (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have hlast : d k ≤ p - 1 := Nat.le_sub_one_of_lt (hd k (Nat.lt_succ_self k))
    have hmul : d k * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ hlast
    have hsub : (p - 1) * p ^ k + p ^ k = p ^ k * p := by
      cases p with
      | zero => omega
      | succ m => simp [Nat.succ_mul, Nat.mul_comm, Nat.add_comm]
    omega

lemma sum_asDigit_eq {p : ℕ} (hp : 0 < p) :
    ∀ (k a : ℕ), a < p ^ k →
      ∑ i ∈ range k, asDigit p a i * p ^ i = a
  | 0, a, ha => by
    simp only [pow_zero] at ha
    have : a = 0 := by omega
    subst this; simp
  | k + 1, a, ha => by
    rw [Finset.sum_range_succ']
    simp only [asDigit, pow_zero, Nat.div_one, mul_one, pow_succ']
    have hquot : a / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [pow_succ] using ha
    have hih := sum_asDigit_eq hp k (a / p) hquot
    have hshift : ∑ i ∈ range k, (a / (p * p ^ i) % p) * (p * p ^ i) =
        p * ∑ i ∈ range k, asDigit p (a / p) i * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [asDigit, Nat.div_div_eq_div_mul]
      ring
    rw [hshift, hih, add_comm]
    exact Nat.mod_add_div a p

lemma asDigit_sum_digits {p : ℕ} (hp : 0 < p) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ i < k, d i < p) →
      ∀ j < k, asDigit p (∑ i ∈ range k, d i * p ^ i) j = d j
  | 0, _, _, _, hj => by omega
  | k + 1, d, hd, j, hj => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ']
    have hmul : ∑ i ∈ range k, d (i + 1) * (p * p ^ i) =
        p * ∑ i ∈ range k, d (i + 1) * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]
    set S := ∑ i ∈ range k, d (i + 1) * p ^ i
    have hd0 : d 0 < p := hd 0 (Nat.zero_lt_succ k)
    cases j with
    | zero =>
      simp only [asDigit, pow_zero, Nat.div_one]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd0]
    | succ j' =>
      simp only [asDigit, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      have hdiv : (p * S + d 0) / p = S := by
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hd0, add_zero]
      rw [hdiv]
      exact asDigit_sum_digits hp k (fun i => d (i + 1))
        (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi)) j' (Nat.lt_of_succ_lt_succ hj)

/- ## Section 2: `ASField p` and Bijection with `Fin (p ^ p)` -/

abbrev ASField (p : ℕ) [Fact p.Prime] :=
  AdjoinRoot (X ^ p - X - 1 : (ZMod p)[X])

noncomputable def asTheta (p : ℕ) [Fact p.Prime] : ASField p :=
  AdjoinRoot.root (X ^ p - X - 1 : (ZMod p)[X])

noncomputable def asPowerBasis (p : ℕ) [Fact p.Prime] :
    PowerBasis (ZMod p) (ASField p) :=
  AdjoinRoot.powerBasis (LeafDExp.artinSchreier_monic p).ne_zero

lemma asPowerBasis_dim (p : ℕ) [Fact p.Prime] :
    (asPowerBasis p).dim = p := by
  rw [asPowerBasis, AdjoinRoot.powerBasis_dim, LeafDExp.artinSchreier_natDegree]

lemma asPowerBasis_gen (p : ℕ) [Fact p.Prime] :
    (asPowerBasis p).gen = asTheta p :=
  AdjoinRoot.powerBasis_gen (LeafDExp.artinSchreier_monic p).ne_zero

lemma asTheta_pow_p (p : ℕ) [Fact p.Prime] :
    (asTheta p) ^ p = asTheta p + 1 := by
  have h0 : aeval (asTheta p) (X ^ p - X - 1 : (ZMod p)[X]) = 0 := by
    rw [aeval_def, asTheta, ← AdjoinRoot.eval₂_root]
    rfl
  have h1 : (asTheta p) ^ p - asTheta p - 1 = 0 := by
    simpa [map_sub, map_pow, map_one, aeval_X] using h0
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h1)

noncomputable def asOfNat (p : ℕ) [Fact p.Prime] (a : ℕ) : ASField p :=
  ∑ i ∈ range p, algebraMap (ZMod p) (ASField p) (asDigit p a i : ZMod p) * (asTheta p) ^ i

noncomputable def asToNat (p : ℕ) [Fact p.Prime] (x : ASField p) : ℕ :=
  ∑ i ∈ range p,
    (if h : i < (asPowerBasis p).dim then
      ((asPowerBasis p).basis.repr x ⟨i, h⟩).val
    else 0) * p ^ i

lemma asToNat_lt (p : ℕ) [Fact p.Prime] (x : ASField p) :
    asToNat p x < p ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  apply sum_digits_lt_pow hp p
  intro i _
  split_ifs
  · exact ZMod.val_lt _
  · exact hp

lemma asOfNat_asToNat (p : ℕ) [Fact p.Prime] (x : ASField p) :
    asOfNat p (asToNat p x) = x := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdim : (asPowerBasis p).dim = p := asPowerBasis_dim p
  unfold asOfNat
  have hdig : ∀ i < p, asDigit p (asToNat p x) i =
      if h : i < (asPowerBasis p).dim then
        ((asPowerBasis p).basis.repr x ⟨i, h⟩).val
      else 0 := by
    intro i hi
    apply asDigit_sum_digits hp p _ (fun j _ => by split_ifs; exact ZMod.val_lt _; exact hp) i hi
  calc ∑ i ∈ range p, algebraMap (ZMod p) (ASField p) (asDigit p (asToNat p x) i : ZMod p) * (asTheta p) ^ i
      = ∑ i ∈ range p,
          (if h : i < (asPowerBasis p).dim then
            ((asPowerBasis p).basis.repr x ⟨i, h⟩) • (asPowerBasis p).basis ⟨i, h⟩
          else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < p := Finset.mem_range.mp hi
        have hid : i < (asPowerBasis p).dim := by rw [hdim]; exact hi'
        rw [hdig i hi', dif_pos hid, dif_pos hid, ZMod.natCast_zmod_val,
            Algebra.smul_def, PowerBasis.coe_basis, asPowerBasis_gen]
    _ = ∑ i : Fin (asPowerBasis p).dim,
          ((asPowerBasis p).basis.repr x i) • (asPowerBasis p).basis i := by
        have hrange : range p = range (asPowerBasis p).dim := congrArg range hdim.symm
        rw [hrange, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [i.isLt, ↓reduceDIte]
    _ = x := (asPowerBasis p).basis.sum_repr x

lemma asToNat_asOfNat (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : a < p ^ p) :
    asToNat p (asOfNat p a) = a := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdim : (asPowerBasis p).dim = p := asPowerBasis_dim p
  have hrepr : ∀ j : Fin (asPowerBasis p).dim,
      (asPowerBasis p).basis.repr (asOfNat p a) j = (asDigit p a j.val : ZMod p) := by
    intro j
    have hsum : asOfNat p a =
        ∑ i : Fin (asPowerBasis p).dim,
          (asDigit p a i.val : ZMod p) • (asPowerBasis p).basis i := by
      unfold asOfNat
      have hrange : range p = range (asPowerBasis p).dim := congrArg range hdim.symm
      rw [hrange, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, PowerBasis.coe_basis, asPowerBasis_gen]
    rw [hsum, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  unfold asToNat
  have hterm : ∀ i ∈ range p,
      (if h : i < (asPowerBasis p).dim then
        ((asPowerBasis p).basis.repr (asOfNat p a) ⟨i, h⟩).val
      else 0) * p ^ i = asDigit p a i * p ^ i := by
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hid : i < (asPowerBasis p).dim := by rw [hdim]; exact hi'
    rw [dif_pos hid, hrepr ⟨i, hid⟩, ZMod.val_natCast,
        Nat.mod_eq_of_lt (asDigit_lt hp a i)]
  rw [Finset.sum_congr rfl hterm]
  exact sum_asDigit_eq hp p a ha

noncomputable def asEquivFin (p : ℕ) [Fact p.Prime] : ASField p ≃ Fin (p ^ p) where
  toFun x := ⟨asToNat p x, asToNat_lt p x⟩
  invFun a := asOfNat p a.val
  left_inv x := asOfNat_asToNat p x
  right_inv a := Fin.ext (asToNat_asOfNat p a.isLt)

noncomputable instance instFintypeASField (p : ℕ) [Fact p.Prime] : Fintype (ASField p) :=
  Fintype.ofEquiv (Fin (p ^ p)) (asEquivFin p).symm

lemma card_asField (p : ℕ) [Fact p.Prime] : Fintype.card (ASField p) = p ^ p := by
  rw [Fintype.card_congr (asEquivFin p), Fintype.card_fin]

lemma asOfNat_zero (p : ℕ) [Fact p.Prime] : asOfNat p 0 = 0 := by
  simp [asOfNat, asDigit]

lemma asOfNat_one (p : ℕ) [Fact p.Prime] : asOfNat p 1 = 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  unfold asOfNat
  rw [Finset.sum_eq_single 0]
  · simp [asDigit, Nat.mod_eq_of_lt hp]
  · intro i _ hi0
    have hpow : 1 < p ^ i := by
      have : 1 ≤ i := Nat.pos_of_ne_zero hi0
      calc 1 < p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ i := Nat.pow_le_pow_right (by omega) this
    simp [asDigit, Nat.div_eq_of_lt hpow]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

lemma asOfNat_theta (p : ℕ) [Fact p.Prime] : asOfNat p p = asTheta p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  unfold asOfNat
  rw [Finset.sum_eq_single 1]
  · simp [asDigit, Nat.div_self (by omega : 0 < p), Nat.mod_eq_of_lt hp]
  · intro i _ hi1
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [asDigit]
    · have h2 : 2 ≤ i := by omega
      have hpow : p < p ^ i := by
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ i := Nat.pow_lt_pow_right hp (by omega)
      simp [asDigit, Nat.div_eq_of_lt hpow]
  · intro h; exfalso; exact h (Finset.mem_range.mpr hp)

/- ## Section 3: Explicit `ℕ` Field Arithmetic (`asAdd`, `asMul`, `asEnc2`) -/

def asAdd (p a b : ℕ) : ℕ :=
  ∑ i ∈ range p, ((asDigit p a i + asDigit p b i) % p) * p ^ i

lemma asAdd_lt {p : ℕ} (hp : 0 < p) (a b : ℕ) : asAdd p a b < p ^ p :=
  sum_digits_lt_pow hp p _ (fun _ _ => Nat.mod_lt _ hp)

lemma asOfNat_asAdd (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    asOfNat p (asAdd p a b) = asOfNat p a + asOfNat p b := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold asOfNat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < p := Finset.mem_range.mp hi
  have hd : asDigit p (asAdd p a b) i = (asDigit p a i + asDigit p b i) % p :=
    asDigit_sum_digits hp p _ (fun _ _ => Nat.mod_lt _ hp) i hi'
  rw [hd, ZMod.natCast_mod, Nat.cast_add, map_add, add_mul]

def asMulTerm (p a b j u : ℕ) : ℕ :=
  (if u ≤ j then asDigit p a u * asDigit p b (j - u) else 0) +
  (if j < u then asDigit p a u * asDigit p b (j + p - u) else 0) +
  (if 1 ≤ j ∧ j ≤ u then asDigit p a u * asDigit p b (j + p - 1 - u) else 0)

def asMulCoeff (p a b j : ℕ) : ℕ :=
  (∑ u ∈ range p, asMulTerm p a b j u) % p

def asMul (p a b : ℕ) : ℕ :=
  ∑ j ∈ range p, asMulCoeff p a b j * p ^ j

lemma asMul_lt {p : ℕ} (hp : 0 < p) (a b : ℕ) : asMul p a b < p ^ p :=
  sum_digits_lt_pow hp p _ (fun _ _ => Nat.mod_lt _ hp)

lemma asOfNat_asMul (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    asOfNat p (asMul p a b) = asOfNat p a * asOfNat p b := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set θ := asTheta p
  set φ := algebraMap (ZMod p) (ASField p)
  have hθp : θ ^ p = θ + 1 := asTheta_pow_p p
  -- Step 1: rewrite LHS via digit extraction
  have hlhs : asOfNat p (asMul p a b) =
      ∑ j ∈ range p, ∑ u ∈ range p, φ ((asMulTerm p a b j u : ℕ) : ZMod p) * θ ^ j := by
    unfold asOfNat
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < p := Finset.mem_range.mp hj
    have hd : asDigit p (asMul p a b) j = asMulCoeff p a b j :=
      asDigit_sum_digits hp p _ (fun _ _ => Nat.mod_lt _ hp) j hj'
    rw [hd, asMulCoeff, ZMod.natCast_mod, Nat.cast_sum, map_sum, Finset.sum_mul]
  -- Step 2: swap sums and collapse the inner `j` sum for each `u < p`
  rw [hlhs, Finset.sum_comm]
  unfold asOfNat
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < p := Finset.mem_range.mp hu
  rw [Finset.mul_sum]
  -- Split `asMulTerm` into 3 sums over `j ∈ range p`
  have hsplit : ∑ j ∈ range p, φ ((asMulTerm p a b j u : ℕ) : ZMod p) * θ ^ j =
      (∑ j ∈ range p, if u ≤ j then φ ((asDigit p a u * asDigit p b (j - u) : ℕ) : ZMod p) * θ ^ j else 0) +
      (∑ j ∈ range p, if j < u then φ ((asDigit p a u * asDigit p b (j + p - u) : ℕ) : ZMod p) * θ ^ j else 0) +
      (∑ j ∈ range p, if 1 ≤ j ∧ j ≤ u then φ ((asDigit p a u * asDigit p b (j + p - 1 - u) : ℕ) : ZMod p) * θ ^ j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold asMulTerm
    simp only [Nat.cast_add, map_add, add_mul]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs <;> simp
  rw [hsplit]
  -- Reindex each of the 3 sums into a sum over `v ∈ range p`!
  -- Term 1: `j = u + v` for `v < p - u`
  have ht1 : (∑ j ∈ range p, if u ≤ j then φ ((asDigit p a u * asDigit p b (j - u) : ℕ) : ZMod p) * θ ^ j else 0) =
      ∑ v ∈ range p, if u + v < p then φ (asDigit p a u : ZMod p) * θ ^ u * (φ (asDigit p b v : ZMod p) * θ ^ v) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j - u) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      refine ⟨u + v, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hjv : j = u + (j - u) := by omega
      rw [Nat.cast_mul, map_mul]
      calc φ (asDigit p a u : ZMod p) * φ (asDigit p b (j - u) : ZMod p) * θ ^ j
          = φ (asDigit p a u : ZMod p) * φ (asDigit p b (j - u) : ZMod p) * θ ^ (u + (j - u)) := by
            rw [← hjv]
        _ = φ (asDigit p a u : ZMod p) * θ ^ u * (φ (asDigit p b (j - u) : ZMod p) * θ ^ (j - u)) := by
            rw [pow_add]; ring
  -- Term 2: `j = u + v - p` for `p ≤ u + v`
  have ht2 : (∑ j ∈ range p, if j < u then φ ((asDigit p a u * asDigit p b (j + p - u) : ℕ) : ZMod p) * θ ^ j else 0) =
      ∑ v ∈ range p, if p ≤ u + v then φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v - p) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j + p - u) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      refine ⟨u + v - p, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hidx : u + (j + p - u) - p = j := by omega
      rw [hidx, Nat.cast_mul, map_mul]
  -- Term 3: `j = u + v - p + 1` for `p ≤ u + v`
  have ht3 : (∑ j ∈ range p, if 1 ≤ j ∧ j ≤ u then φ ((asDigit p a u * asDigit p b (j + p - 1 - u) : ℕ) : ZMod p) * θ ^ j else 0) =
      ∑ v ∈ range p, if p ≤ u + v then φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v - p + 1) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j + p - 1 - u) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      refine ⟨u + v - p + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hidx : u + (j + p - 1 - u) - p + 1 = j := by omega
      rw [hidx, Nat.cast_mul, map_mul]
  rw [ht1, ht2, ht3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u + v < p
  · have hnot : ¬ (p ≤ u + v) := by omega
    simp only [huv, hnot, ↓reduceIte, add_zero]
    rfl
  · have hge : p ≤ u + v := by omega
    simp only [huv, hge, ↓reduceIte, zero_add]
    have hpow : θ ^ (u + v) = θ ^ (u + v - p) + θ ^ (u + v - p + 1) := by
      have hdecomp : u + v = (u + v - p) + p := by omega
      calc θ ^ (u + v) = θ ^ ((u + v - p) + p) := congrArg (θ ^ ·) hdecomp
        _ = θ ^ (u + v - p) * θ ^ p := pow_add _ _ _
        _ = θ ^ (u + v - p) * (θ + 1) := by rw [hθp]
        _ = θ ^ (u + v - p) + θ ^ (u + v - p + 1) := by rw [pow_succ]; ring
    calc φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v - p) +
          φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v - p + 1)
        = φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * (θ ^ (u + v - p) + θ ^ (u + v - p + 1)) := by ring
      _ = φ (asDigit p a u : ZMod p) * φ (asDigit p b v : ZMod p) * θ ^ (u + v) := by rw [← hpow]
      _ = φ (asDigit p a u : ZMod p) * θ ^ u * (φ (asDigit p b v : ZMod p) * θ ^ v) := by rw [pow_add]; ring

def asSq (p a : ℕ) : ℕ := asMul p a a

def asEnc2 (p a : ℕ) : ℕ :=
  asAdd p (asAdd p (asSq p (asSq p a)) (asMul p p (asSq p a))) a

lemma asEnc2_lt {p : ℕ} (hp : 0 < p) (a : ℕ) : asEnc2 p a < p ^ p :=
  asAdd_lt hp _ _

lemma asOfNat_asEnc2 (p : ℕ) [Fact p.Prime] (a : ℕ) :
    asOfNat p (asEnc2 p a) =
      (asOfNat p a) ^ 4 + asTheta p * (asOfNat p a) ^ 2 + asOfNat p a := by
  unfold asEnc2 asSq
  simp only [asOfNat_asAdd, asOfNat_asMul, asOfNat_theta]
  ring

/- ## Section 4: Concrete Additive Character `asChar : ASField p → ℂ` -/

noncomputable def asCoord0 (p : ℕ) [Fact p.Prime] : ASField p →+ ZMod p where
  toFun x := (asPowerBasis p).basis.repr x ⟨0, by rw [asPowerBasis_dim]; exact (Fact.out : p.Prime).pos⟩
  map_zero' := by simp
  map_add' x y := by simp

lemma asCoord0_one (p : ℕ) [Fact p.Prime] : asCoord0 p 1 = 1 := by
  unfold asCoord0
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h1 : (1 : ASField p) = (asPowerBasis p).basis ⟨0, by rw [asPowerBasis_dim]; exact (Fact.out : p.Prime).pos⟩ := by
    simp [PowerBasis.coe_basis]
  conv_lhs => rw [h1]
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]

noncomputable def asChar (p : ℕ) [Fact p.Prime] (x : ASField p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((asCoord0 p x).val : ℕ) : ℂ) / (p : ℂ))

lemma asChar_add (p : ℕ) [Fact p.Prime] (x y : ASField p) :
    asChar p (x + y) = asChar p x * asChar p y := by
  unfold asChar
  rw [← Complex.exp_add, map_add]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmod : ((asCoord0 p x + asCoord0 p y).val : ℕ) =
      ((asCoord0 p x).val + (asCoord0 p y).val) % p := ZMod.val_add _ _
  have hdiv : ((asCoord0 p x).val + (asCoord0 p y).val : ℕ) =
      ((asCoord0 p x).val + (asCoord0 p y).val) % p +
      p * (((asCoord0 p x).val + (asCoord0 p y).val) / p) := (Nat.mod_add_div _ _).symm
  set q := ((asCoord0 p x).val + (asCoord0 p y).val) / p
  have hexp :
      2 * Real.pi * Complex.I * (((asCoord0 p x).val : ℕ) : ℂ) / (p : ℂ) +
      2 * Real.pi * Complex.I * (((asCoord0 p y).val : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (((asCoord0 p x + asCoord0 p y).val : ℕ) : ℂ) / (p : ℂ) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast : (((asCoord0 p x).val : ℕ) : ℂ) + (((asCoord0 p y).val : ℕ) : ℂ) =
        (((asCoord0 p x + asCoord0 p y).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) := by
      rw [hmod]
      exact_mod_cast hdiv
    field_simp [hp0]
    exact hcast
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma asChar_norm (p : ℕ) [Fact p.Prime] (x : ASField p) :
    ‖asChar p x‖ = 1 := by
  unfold asChar
  have heq : 2 * Real.pi * Complex.I * (((asCoord0 p x).val : ℕ) : ℂ) / (p : ℂ) =
      (((2 * Real.pi * ((asCoord0 p x).val : ℝ) / (p : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma asChar_one_ne_one (p : ℕ) [Fact p.Prime] : asChar p 1 ≠ 1 := by
  unfold asChar
  rw [asCoord0_one]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hval : ((1 : ZMod p).val : ℕ) = 1 := ZMod.val_one p
  rw [hval]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (1 : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc (2 * Real.pi * Complex.I) * ((1 : ℂ) / (p : ℂ))
        = 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (p : ℂ) := by push_cast; ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
  have h2 : (1 : ℂ) = (n : ℂ) * (p : ℂ) := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp0] at h1
    rw [h1]; ring
  have h3 : (1 : ℤ) = n * (p : ℤ) := by exact_mod_cast h2
  have hdvd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
  have hle : p ≤ 1 := by
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd
    omega
  omega

lemma asChar_orth (p : ℕ) [Fact p.Prime] (a : ASField p) (ha : a ≠ 0) :
    ∑ x : ASField p, asChar p (a * x) = 0 := by
  have hbij : ∑ x : ASField p, asChar p (a * x) = ∑ y : ASField p, asChar p y :=
    Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => rfl)
  rw [hbij]
  have hshift : ∑ y : ASField p, asChar p (y + 1) = ∑ y : ASField p, asChar p y :=
    Fintype.sum_equiv (Equiv.addRight (1 : ASField p)) _ _ (fun _ => rfl)
  have hmul : asChar p 1 * ∑ y : ASField p, asChar p y = ∑ y : ASField p, asChar p y := by
    rw [Finset.mul_sum]
    calc ∑ y : ASField p, asChar p 1 * asChar p y
        = ∑ y : ASField p, asChar p (y + 1) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [asChar_add, mul_comm]
      _ = ∑ y : ASField p, asChar p y := hshift
  have hsub : (asChar p 1 - 1) * ∑ y : ASField p, asChar p y = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (asChar_one_ne_one p))

/- ## Section 5: Explicit Bertrand Prime Selector `chooseASPrime` -/

def firstDiv (k : ℕ) : ℕ :=
  if h : ∃ d < k, 2 ≤ d ∧ k % d = 0 then Nat.find h else k

lemma firstDiv_le (k : ℕ) : firstDiv k ≤ k := by
  unfold firstDiv
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

lemma firstDiv_iff (k i : ℕ) (hik : i < k) (hi : i ≤ firstDiv k) :
    (2 ≤ i ∧ k % i = 0) ↔ firstDiv k = i := by
  unfold firstDiv at hi ⊢
  split_ifs at hi ⊢ with h
  · constructor
    · intro hcond
      have hle : Nat.find h ≤ i := Nat.find_min' h ⟨hik, hcond⟩
      omega
    · intro heq
      rw [← heq]
      exact (Nat.find_spec h).2
  · constructor
    · intro hcond
      exfalso; exact h ⟨i, hik, hcond⟩
    · intro heq; omega

def isPrimeNat (k : ℕ) : Bool :=
  decide (2 ≤ k) && decide (firstDiv k = k)

lemma isPrimeNat_eq_true_iff (k : ℕ) : isPrimeNat k = true ↔ k.Prime := by
  unfold isPrimeNat
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hk2, hfd⟩
    rw [Nat.prime_def_lt]
    refine ⟨hk2, fun m hm hdvd => ?_⟩
    by_cases hm2 : 2 ≤ m
    · exfalso
      have hmod : k % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hspec : firstDiv k = m :=
        (firstDiv_iff k m hm (by rw [hfd]; omega)).mp ⟨hm2, hmod⟩
      rw [hfd] at hspec
      omega
    · rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exfalso; exact absurd (zero_dvd_iff.mp hdvd) (by omega)
      · omega
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    unfold firstDiv
    split_ifs with h
    · exfalso
      obtain ⟨d, hdk, hd2, hmod⟩ := h
      have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    · rfl

def isGoodASPrime (L p : ℕ) : Bool :=
  isPrimeNat p && decide (5 ≤ p) && decide (2 ^ (L / 3) < p ^ p) && decide (p ^ p ≤ 2 ^ L)

lemma exists_goodASPrime {L : ℕ} (hL : 60 ≤ L) :
    ∃ p < L, isGoodASPrime L p = true := by
  -- Let `m` be the largest natural with `(2 * m) ^ (2 * m) ≤ 2 ^ L`
  have h5 : (2 * 5) ^ (2 * 5) ≤ 2 ^ L := by
    calc (2 * 5) ^ (2 * 5) = 10 ^ 10 := by norm_num
      _ ≤ 2 ^ 60 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  have hex_big : ∃ m, ¬ ((2 * m) ^ (2 * m) ≤ 2 ^ L) := by
    refine ⟨L + 1, ?_⟩
    push Not
    calc 2 ^ L < 2 ^ (2 * (L + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ (2 * (L + 1)) ^ (2 * (L + 1)) := Nat.pow_le_pow_left (by omega) _
  let m0 := Nat.find hex_big
  have hm0_gt : 2 ^ L < (2 * m0) ^ (2 * m0) := Nat.lt_of_not_ge (Nat.find_spec hex_big)
  have hm0_ge6 : 6 ≤ m0 := by
    by_contra hlt
    have hle5 : m0 ≤ 5 := by omega
    have : (2 * m0) ^ (2 * m0) ≤ (2 * 5) ^ (2 * 5) :=
      calc (2 * m0) ^ (2 * m0) ≤ (2 * 5) ^ (2 * m0) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 * 5) ^ (2 * 5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set m := m0 - 1
  have hm_ge5 : 5 ≤ m := by omega
  have hm_le : (2 * m) ^ (2 * m) ≤ 2 ^ L := by
    have := Nat.find_min hex_big (show m < m0 by omega)
    exact not_not.mp this
  have hm1_gt : 2 ^ L < (2 * (m + 1)) ^ (2 * (m + 1)) := by
    have : m + 1 = m0 := by omega
    rwa [this]
  obtain ⟨p, hp_prime, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp5 : 5 ≤ p := by omega
  have hpp_le : p ^ p ≤ 2 ^ L :=
    calc p ^ p ≤ (2 * m) ^ p := Nat.pow_le_pow_left hp2m p
      _ ≤ (2 * m) ^ (2 * m) := Nat.pow_le_pow_right (by omega) hp2m
      _ ≤ 2 ^ L := hm_le
  have h2p_gt : 2 ^ L < (2 * p) ^ (2 * p) := by
    have hle : 2 * (m + 1) ≤ 2 * p := by omega
    exact lt_of_lt_of_le hm1_gt
      (calc (2 * (m + 1)) ^ (2 * (m + 1)) ≤ (2 * p) ^ (2 * (m + 1)) := Nat.pow_le_pow_left hle _
        _ ≤ (2 * p) ^ (2 * p) := Nat.pow_le_pow_right (by omega) hle)
  have h2p_le_cube : (2 * p) ^ (2 * p) ≤ (p ^ p) ^ 3 := by
    calc (2 * p) ^ (2 * p) = ((2 * p) ^ 2) ^ p := by rw [← pow_mul]
      _ = (4 * p ^ 2) ^ p := by ring
      _ ≤ (p * p ^ 2) ^ p := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) p
      _ = (p ^ 3) ^ p := by ring
      _ = (p ^ p) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hpp_gt : 2 ^ (L / 3) < p ^ p := by
    by_contra hle
    have h1 : p ^ p ≤ 2 ^ (L / 3) := by omega
    have h2 : (p ^ p) ^ 3 ≤ (2 ^ (L / 3)) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (2 ^ (L / 3)) ^ 3 ≤ 2 ^ L := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp_lt_L : p < L := by
    have h2p : 2 ^ p < p ^ p := Nat.pow_lt_pow_left (by omega : 2 < p) (by omega : p ≠ 0)
    have h2L : 2 ^ p < 2 ^ L := lt_of_lt_of_le h2p hpp_le
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2L
  refine ⟨p, hp_lt_L, ?_⟩
  unfold isGoodASPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeNat_eq_true_iff]
  exact ⟨⟨⟨hp_prime, hp5⟩, hpp_gt⟩, hpp_le⟩

def chooseASPrime (L : ℕ) : ℕ :=
  if h : ∃ p < L, isGoodASPrime L p = true then Nat.find h else L

lemma chooseASPrime_le (L : ℕ) : chooseASPrime L ≤ L := by
  unfold chooseASPrime
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

lemma chooseASPrime_iff (L i : ℕ) (hiL : i < L) (hi : i ≤ chooseASPrime L) :
    isGoodASPrime L i = true ↔ chooseASPrime L = i := by
  unfold chooseASPrime at hi ⊢
  split_ifs at hi ⊢ with h
  · constructor
    · intro hcond
      have hle : Nat.find h ≤ i := Nat.find_min' h ⟨hiL, hcond⟩
      omega
    · intro heq
      rw [← heq]
      exact (Nat.find_spec h).2
  · constructor
    · intro hcond; exfalso; exact h ⟨i, hiL, hcond⟩
    · intro heq; omega

lemma chooseASPrime_spec {L : ℕ} (hL : 60 ≤ L) :
    let p := chooseASPrime L
    p.Prime ∧ 5 ≤ p ∧ p < L ∧ 2 ^ (L / 3) < p ^ p ∧ p ^ p ≤ 2 ^ L := by
  have hex := exists_goodASPrime hL
  have hspec : chooseASPrime L < L ∧ isGoodASPrime L (chooseASPrime L) = true := by
    unfold chooseASPrime
    rw [dif_pos hex]
    exact Nat.find_spec hex
  unfold isGoodASPrime at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeNat_eq_true_iff] at hspec
  exact ⟨hspec.2.1.1.1, hspec.2.1.1.2, hspec.1, hspec.2.1.2, hspec.2.2⟩

/- ## Section 6: `CohenPT.Runs` Polynomial-Time Proofs -/

section PolyTime

open ComplexityTheory BitstringEncoding CohenPT

variable [CohenPTToolkit] {X A : Type} [BitstringEncoding A] {e : X → A}

lemma runs_firstDiv {k : X → ℕ} (hk : Runs e k) (hkle : ∀ x, k x ≤ len (e x)) :
    Runs e (fun x => firstDiv (k x)) := by
  apply Runs.find hk hkle (fun x => firstDiv_le (k x))
    (g := fun x i => 2 ≤ i ∧ k x % i = 0)
  · have hkw := hk.weaken k
    have hi := ix (e := e) (N := k)
    have hge2 : Runs (index e k) (fun t => decide (1 < t.2.val)) := (Runs.const 1).lt hi
    have hmod0 : Runs (index e k) (fun t => decide (k t.1 % t.2.val = 0)) := (hkw.mod hi).eq (Runs.const 0)
    exact (Runs.bin and hge2 hmod0).eqv (fun t => by
      by_cases h1 : 2 ≤ t.2.val <;> by_cases h2 : k t.1 % t.2.val = 0 <;>
        simp [h1, h2, show (1 < t.2.val ↔ 2 ≤ t.2.val) by omega])
  · intro x i hi1 hi2
    exact firstDiv_iff (k x) i hi1 hi2

lemma runs_isPrimeNat {k : X → ℕ} (hk : Runs e k) (hkle : ∀ x, k x ≤ len (e x)) :
    Runs e (fun x => isPrimeNat (k x)) := by
  have hfd := runs_firstDiv hk hkle
  have h2 : Runs e (fun x => decide (1 < k x)) := (Runs.const 1).lt hk
  have heq : Runs e (fun x => decide (firstDiv (k x) = k x)) := hfd.eq hk
  exact (Runs.bin and h2 heq).eqv (fun x => by
    unfold isPrimeNat
    simp [show (1 < k x ↔ 2 ≤ k x) by omega])

lemma runs_chooseASPrime {L : X → ℕ} (hL : Runs e L)
    (hLle : ∀ x, L x ≤ len (e x)) (hpos : ∀ x, 0 < len (e x)) :
    Runs e (fun x => chooseASPrime (L x)) := by
  apply Runs.find hL hLle (fun x => chooseASPrime_le (L x))
    (g := fun x i => isGoodASPrime (L x) i = true)
  · have hLw := hL.weaken L
    have hi := ix (e := e) (N := L)
    have hilen : ∀ t : Domain L, t.2.val ≤ len (index e L t) :=
      fun t => le_trans (le_of_lt t.2.isLt) (le_trans (hLle t.1) (indlen e L t))
    have hLlen : ∀ t : Domain L, L t.1 ≤ len (index e L t) :=
      fun t => le_trans (hLle t.1) (indlen e L t)
    have hpos' : ∀ t : Domain L, 0 < len (index e L t) :=
      fun t => lt_of_lt_of_le (hpos t.1) (indlen e L t)
    have hprime := runs_isPrimeNat hi hilen
    have hge5 : Runs (index e L) (fun t => decide (4 < t.2.val)) := (Runs.const 4).lt hi
    have hipp : Runs (index e L) (fun t => t.2.val ^ t.2.val) :=
      hi.pow hi hilen (fun t => le_trans (hilen t) (le_of_lt (Nat.lt_two_pow_self)))
    have h2L : Runs (index e L) (fun t => 2 ^ L t.1) := Runs.two hLw hLlen hpos'
    have h2L3 : Runs (index e L) (fun t => 2 ^ (L t.1 / 3)) :=
      Runs.two (hLw.div (Runs.const 3))
        (fun t => le_trans (Nat.div_le_self _ _) (hLlen t)) hpos'
    have hgt : Runs (index e L) (fun t => decide (2 ^ (L t.1 / 3) < t.2.val ^ t.2.val)) :=
      h2L3.lt hipp
    have hle : Runs (index e L) (fun t => decide (t.2.val ^ t.2.val < 2 ^ L t.1 + 1)) :=
      hipp.lt (h2L.add (Runs.const 1))
    have hc1 := Runs.bin and hprime hge5
    have hc2 := Runs.bin and hc1 hgt
    exact (Runs.bin and hc2 hle).eqv (fun t => by
      unfold isGoodASPrime
      by_cases h1 : isPrimeNat t.2.val = true <;>
        by_cases h2 : 5 ≤ t.2.val <;>
        by_cases h3 : 2 ^ (L t.1 / 3) < t.2.val ^ t.2.val <;>
        by_cases h4 : t.2.val ^ t.2.val ≤ 2 ^ L t.1 <;>
        simp [h1, h2, h3, h4] <;> omega)
  · intro x i hi1 hi2
    exact chooseASPrime_iff (L x) i hi1 hi2

lemma runs_asDigit {p a i : X → ℕ}
    (hp : Runs e p) (ha : Runs e a) (hi : Runs e i)
    (hile : ∀ x, i x ≤ len (e x)) (hple : ∀ x, p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asDigit (p x) (a x) (i x)) :=
  (ha.div (hp.pow hi hile hple)).mod hp

lemma runs_asAdd {p a b : X → ℕ}
    (hp : Runs e p) (ha : Runs e a) (hb : Runs e b)
    (hple : ∀ x, p x ≤ len (e x)) (hpp : ∀ x, p x ^ p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asAdd (p x) (a x) (b x)) := by
  apply Runs.sum hp hple
  · have hpw := hp.weaken p
    have haw := ha.weaken p
    have hbw := hb.weaken p
    have hi := ix (e := e) (N := p)
    have hilen : ∀ t : Domain p, t.2.val ≤ len (index e p t) :=
      fun t => le_trans (le_of_lt t.2.isLt) (le_trans (hple t.1) (indlen e p t))
    have hplen : ∀ t : Domain p, p t.1 ≤ 2 ^ len (index e p t) :=
      fun t => le_trans (le_trans (hple t.1) (indlen e p t)) (le_of_lt Nat.lt_two_pow_self)
    have hda := runs_asDigit hpw haw hi hilen hplen
    have hdb := runs_asDigit hpw hbw hi hilen hplen
    exact ((hda.add hdb).mod hpw).mul (hpw.pow hi hilen hplen)
  · intro x i hi
    have h1 : (asDigit (p x) (a x) i + asDigit (p x) (b x) i) % p x < p x :=
      Nat.mod_lt _ (by omega)
    calc ((asDigit (p x) (a x) i + asDigit (p x) (b x) i) % p x) * p x ^ i
        ≤ p x * p x ^ i := Nat.mul_le_mul_right _ (le_of_lt h1)
      _ = p x ^ (i + 1) := by rw [pow_succ']
      _ ≤ p x ^ p x := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 ^ len (e x) := hpp x

omit [CohenPTToolkit] in
lemma three_mul_sq_le_two_pow (n : ℕ) : 3 * (n * n) ≤ 2 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [hpow]
    rcases k with _ | _ | k'
    · norm_num
    · norm_num
    · nlinarith

lemma runs_asMulCoeff {p a b j : X → ℕ}
    (hp : Runs e p) (ha : Runs e a) (hb : Runs e b) (hj : Runs e j)
    (hple : ∀ x, p x ≤ len (e x)) (hjle : ∀ x, j x ≤ p x)
    (h3p2 : ∀ x, 3 * (p x * p x) ≤ 2 ^ len (e x)) :
    Runs e (fun x => asMulCoeff (p x) (a x) (b x) (j x)) := by
  have hsum : Runs e (fun x => ∑ u ∈ range (p x), asMulTerm (p x) (a x) (b x) (j x) u) := by
    apply Runs.sum hp hple
    · have hpw := hp.weaken p
      have haw := ha.weaken p
      have hbw := hb.weaken p
      have hjw := hj.weaken p
      have hu := ix (e := e) (N := p)
      have hplen : ∀ t : Domain p, p t.1 ≤ 2 ^ len (index e p t) :=
        fun t => le_trans (le_trans (hple t.1) (indlen e p t)) (le_of_lt Nat.lt_two_pow_self)
      have hulen : ∀ t : Domain p, t.2.val ≤ len (index e p t) :=
        fun t => le_trans (le_of_lt t.2.isLt) (le_trans (hple t.1) (indlen e p t))
      have hda := runs_asDigit hpw haw hu hulen hplen
      have hdb1 := runs_asDigit hpw hbw (hjw.sub hu)
        (fun t => le_trans (Nat.sub_le _ _) (le_trans (hjle t.1) (le_trans (hple t.1) (indlen e p t)))) hplen
      have hdb2 := runs_asDigit hpw hbw ((hjw.add hpw).sub hu)
        (fun t => by
          have := hjle t.1; have := hple t.1
          have hpair : len (index e p t) = 2 * len (e t.1) + 1 + len t.2.val := len_pair _ _
          omega) hplen
      have hdb3 := runs_asDigit hpw hbw (((hjw.add hpw).sub (Runs.const 1)).sub hu)
        (fun t => by
          have := hjle t.1; have := hple t.1
          have hpair : len (index e p t) = 2 * len (e t.1) + 1 + len t.2.val := len_pair _ _
          omega) hplen
      have hc1 : Runs (index e p) (fun t => decide (t.2.val < j t.1 + 1)) := hu.lt (hjw.add (Runs.const 1))
      have hc2 : Runs (index e p) (fun t => decide (j t.1 < t.2.val)) := hjw.lt hu
      have hc3 : Runs (index e p) (fun t => decide (0 < j t.1) && decide (j t.1 < t.2.val + 1)) :=
        Runs.bin and ((Runs.const 0).lt hjw) (hjw.lt (hu.add (Runs.const 1)))
      have ht1 := hc1.branch (hda.mul hdb1) (Runs.const 0)
      have ht2 := hc2.branch (hda.mul hdb2) (Runs.const 0)
      have ht3 := hc3.branch (hda.mul hdb3) (Runs.const 0)
      exact ((ht1.add ht2).add ht3).eqv (fun t => by
        unfold asMulTerm
        congr 1; congr 1
        · by_cases h : t.2.val ≤ j t.1 <;> simp [h]
        · by_cases h : j t.1 < t.2.val <;> simp [h]
        · by_cases h1 : 1 ≤ j t.1 <;> by_cases h2 : j t.1 ≤ t.2.val <;>
            simp [h1, h2] <;> omega)
    · intro x u hu
      have hpx : 0 < p x := by omega
      have h1 : asDigit (p x) (a x) u * asDigit (p x) (b x) (j x - u) ≤ p x * p x :=
        Nat.mul_le_mul (le_of_lt (asDigit_lt hpx _ _)) (le_of_lt (asDigit_lt hpx _ _))
      have h2 : asDigit (p x) (a x) u * asDigit (p x) (b x) (j x + p x - u) ≤ p x * p x :=
        Nat.mul_le_mul (le_of_lt (asDigit_lt hpx _ _)) (le_of_lt (asDigit_lt hpx _ _))
      have h3 : asDigit (p x) (a x) u * asDigit (p x) (b x) (j x + p x - 1 - u) ≤ p x * p x :=
        Nat.mul_le_mul (le_of_lt (asDigit_lt hpx _ _)) (le_of_lt (asDigit_lt hpx _ _))
      have hterm : asMulTerm (p x) (a x) (b x) (j x) u ≤ 3 * (p x * p x) := by
        unfold asMulTerm
        split_ifs <;> omega
      exact le_trans hterm (h3p2 x)
  exact hsum.mod hp

lemma runs_asMul {p a b : X → ℕ}
    (hp : Runs e p) (ha : Runs e a) (hb : Runs e b)
    (hple : ∀ x, p x ≤ len (e x)) (hpp : ∀ x, p x ^ p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asMul (p x) (a x) (b x)) := by
  apply Runs.sum hp hple
  · have hpw := hp.weaken p
    have haw := ha.weaken p
    have hbw := hb.weaken p
    have hj := ix (e := e) (N := p)
    have hplen' : ∀ t : Domain p, p t.1 ≤ len (index e p t) :=
      fun t => le_trans (hple t.1) (indlen e p t)
    have hplen2 : ∀ t : Domain p, p t.1 ≤ 2 ^ len (index e p t) :=
      fun t => le_trans (hplen' t) (le_of_lt Nat.lt_two_pow_self)
    have hjlen : ∀ t : Domain p, t.2.val ≤ len (index e p t) :=
      fun t => le_trans (le_of_lt t.2.isLt) (hplen' t)
    have h3p2 : ∀ t : Domain p, 3 * (p t.1 * p t.1) ≤ 2 ^ len (index e p t) := by
      intro t
      have hpair : len (index e p t) = 2 * len (e t.1) + 1 + len t.2.val := len_pair _ _
      have hle : 2 * p t.1 + 1 ≤ len (index e p t) := by have := hple t.1; omega
      exact le_trans (three_mul_sq_le_two_pow (p t.1)) (Nat.pow_le_pow_right (by decide) hle)
    have hc := runs_asMulCoeff hpw haw hbw hj hplen' (fun t => le_of_lt t.2.isLt) h3p2
    exact hc.mul (hpw.pow hj hjlen hplen2)
  · intro x j hj
    have h1 : asMulCoeff (p x) (a x) (b x) j < p x := Nat.mod_lt _ (by omega)
    calc asMulCoeff (p x) (a x) (b x) j * p x ^ j
        ≤ p x * p x ^ j := Nat.mul_le_mul_right _ (le_of_lt h1)
      _ = p x ^ (j + 1) := by rw [pow_succ']
      _ ≤ p x ^ p x := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 ^ len (e x) := hpp x

lemma runs_asSq {p a : X → ℕ}
    (hp : Runs e p) (ha : Runs e a)
    (hple : ∀ x, p x ≤ len (e x)) (hpp : ∀ x, p x ^ p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asSq (p x) (a x)) :=
  runs_asMul hp ha ha hple hpp

lemma runs_asEnc2 {p a : X → ℕ}
    (hp : Runs e p) (ha : Runs e a)
    (hple : ∀ x, p x ≤ len (e x)) (hpp : ∀ x, p x ^ p x ≤ 2 ^ len (e x)) :
    Runs e (fun x => asEnc2 (p x) (a x)) := by
  have hsq := runs_asSq hp ha hple hpp
  have h4 := runs_asSq hp hsq hple hpp
  have hθ2 := runs_asMul hp hp hsq hple hpp
  exact runs_asAdd hp (runs_asAdd hp h4 hθ2 hple hpp) ha hple hpp

end PolyTime

end LeafDAS


end Mod_LeafD_ArtinSchreierPT

section Mod_LeafD_CZ14_KatzTao

open scoped BigOperators Pointwise
open Finset

namespace LeafDKatzTao

/-! ### Helper Lemmas: Plünnecke–Ruzsa Wrappers & Energy Bounds -/

private lemma card_nsmul_sub_nsmul_le_of_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (K : ℝ)
    (hAdd : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) (m n : ℕ) :
    (#(m • A - n • A) : ℝ) ≤ K ^ (m + n) * (#A : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A m n
  have hprR : (#(m • A - n • A) : ℝ) ≤ ((#(A + A) : ℝ) / (#A : ℝ)) ^ (m + n) * (#A : ℝ) := by
    have hq := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div] using hq
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : (#(A + A) : ℝ) / (#A : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hAdd
  exact hprR.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hApos.le) hdiv (m + n)) hApos.le)

private lemma card_nsmul_sub_nsmul_le_of_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (K : ℝ)
    (hSub : (#(A - A) : ℝ) ≤ K * (#A : ℝ)) (m n : ℕ) :
    (#(m • A - n • A) : ℝ) ≤ K ^ (m + n) * (#A : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A m n
  have hprR : (#(m • A - n • A) : ℝ) ≤ ((#(A - A) : ℝ) / (#A : ℝ)) ^ (m + n) * (#A : ℝ) := by
    have hq := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div] using hq
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : (#(A - A) : ℝ) / (#A : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hSub
  exact hprR.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hApos.le) hdiv (m + n)) hApos.le)

private lemma card_pow_div_pow_le_of_mul {G : Type*} [CommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (K : ℝ)
    (hMul : (#(A * A) : ℝ) ≤ K * (#A : ℝ)) (m n : ℕ) :
    (#(A ^ m / A ^ n) : ℝ) ≤ K ^ (m + n) * (#A : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_pow_div_pow_mul hA A m n
  have hprR : (#(A ^ m / A ^ n) : ℝ) ≤ ((#(A * A) : ℝ) / (#A : ℝ)) ^ (m + n) * (#A : ℝ) := by
    have hq := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div] using hq
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : (#(A * A) : ℝ) / (#A : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hMul
  exact hprR.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hApos.le) hdiv (m + n)) hApos.le)

private lemma energy_mul_ge {G : Type*} [CommGroup G] [DecidableEq G]
    (A B : Finset G) :
    (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 ≤
      (#(A * B) : ℝ) * ((∑ z ∈ A * B, (((A ×ˢ B).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) := by
  have hsum : ∑ z ∈ A * B, ((A ×ˢ B).filter fun p => p.1 * p.2 = z).card = #A * #B := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ B) (A * B) (fun p => p.1 * p.2)
    have hfilt : (A ×ˢ B).filter (fun p => p.1 * p.2 ∈ A * B) = A ×ˢ B :=
      Finset.filter_true_of_mem fun ⟨a, b⟩ hp =>
        Finset.mul_mem_mul (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
    rw [hfilt, Finset.card_product] at hfib
    exact hfib
  have hcs := sq_sum_le_card_mul_sum_sq (s := A * B)
    (f := fun z => (((A ×ˢ B).filter fun p => p.1 * p.2 = z).card : ℝ))
  have hsumR : ∑ z ∈ A * B, (((A ×ˢ B).filter fun p => p.1 * p.2 = z).card : ℝ) = (#A : ℝ) * (#B : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR, mul_pow] at hcs
  simpa only [Nat.cast_sum, Nat.cast_pow] using hcs

private lemma energy_add_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) :
    (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 ≤
      (#(A + B) : ℝ) * ((∑ z ∈ A + B, (((A ×ˢ B).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ) := by
  have hsum : ∑ z ∈ A + B, ((A ×ˢ B).filter fun p => p.1 + p.2 = z).card = #A * #B := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ B) (A + B) (fun p => p.1 + p.2)
    have hfilt : (A ×ˢ B).filter (fun p => p.1 + p.2 ∈ A + B) = A ×ˢ B :=
      Finset.filter_true_of_mem fun ⟨a, b⟩ hp =>
        Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
    rw [hfilt, Finset.card_product] at hfib
    exact hfib
  have hcs := sq_sum_le_card_mul_sum_sq (s := A + B)
    (f := fun z => (((A ×ˢ B).filter fun p => p.1 + p.2 = z).card : ℝ))
  have hsumR : ∑ z ∈ A + B, (((A ×ˢ B).filter fun p => p.1 + p.2 = z).card : ℝ) = (#A : ℝ) * (#B : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR, mul_pow] at hcs
  simpa only [Nat.cast_sum, Nat.cast_pow] using hcs

/-! ### Part 1: Katz–Tao Ring Lemma (`|A'·A' - A'·A'| ≤ 2^156 K^250 |A'|`) -/

/-- **Katz–Tao ring lemma** (BKT Lemma 2.5) for any `CommRing R` on a finite nonempty set of
units `A : Finset Rˣ` with small sumset and product set: yields `A' ⊆ A` with
`#A' ≥ #A / (2^20 * K^12)` and `#(A'_R * A'_R - A'_R * A'_R) ≤ 2^156 * K^250 * #A'`.
Every division occurs strictly inside `Rˣ`, so zero-divisors in `R` cause no obstruction. -/
theorem katz_tao_ring {R : Type*} [CommRing R] [DecidableEq R]
    (A : Finset Rˣ) (hA : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (hAdd : (#(A.image Units.val + A.image Units.val) : ℝ) ≤ K * (#A : ℝ))
    (hMul : (#(A * A) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ A' ⊆ A,
      (#A : ℝ) / (2 ^ 20 * K ^ 12) ≤ (#A' : ℝ) ∧
      (#((A'.image Units.val) * (A'.image Units.val) -
         (A'.image Units.val) * (A'.image Units.val)) : ℝ) ≤
        2 ^ 156 * K ^ 250 * (#A' : ℝ) := by
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  set A_R : Finset R := A.image Units.val
  have hAR_card : #A_R = #A := Finset.card_image_of_injective A (fun _ _ h => Units.ext h)
  have hAR_cardR : (#A_R : ℝ) = (#A : ℝ) := by exact_mod_cast hAR_card
  have hAR_ne : A_R.Nonempty := hA.image Units.val
  -- Step 1: Additive BSG on `(A_R, -A_R)` gives `C, D ⊆ A` where every `z ∈ C_R - D_R`
  -- has `≥ #A^5 / (2^20 * K^16)` 6-tuple representations `a₁ - a₂ - a₃ + a₄ + a₅ - a₆`.
  have hSub_le : (#(A_R + (-A_R)) : ℝ) ≤ K ^ 2 * (#A_R : ℝ) := by
    have h1 : A_R + (-A_R) = 1 • A_R - 1 • A_R := by simp [sub_eq_add_neg]
    rw [h1]
    have h2 := card_nsmul_sub_nsmul_le_of_add A_R hAR_ne K (by rwa [hAR_cardR]) 1 1
    simpa using h2
  have hEadd : (#A_R : ℝ) ^ 2 * (#(-A_R) : ℝ) / K ^ 2 ≤
      ((∑ z ∈ A_R + (-A_R), (((A_R ×ˢ (-A_R)).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ) := by
    have h1 := energy_add_ge A_R (-A_R)
    have hneg_card : (#(-A_R) : ℝ) = (#A_R : ℝ) := by exact_mod_cast Finset.card_neg A_R
    have hAR_pos : (0 : ℝ) < (#A_R : ℝ) := by rw [hAR_cardR]; exact hApos
    have hE_nn : (0 : ℝ) ≤ ((∑ z ∈ A_R + (-A_R),
        (((A_R ×ˢ (-A_R)).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (#A_R : ℝ) ^ 2 * (#(-A_R) : ℝ) ^ 2 ≤
        K ^ 2 * (#A_R : ℝ) * ((∑ z ∈ A_R + (-A_R),
          (((A_R ×ˢ (-A_R)).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hSub_le hE_nn)
    rw [div_le_iff₀ (pow_pos hKpos 2)]
    have h3 : (#A_R : ℝ) * ((#A_R : ℝ) ^ 2 * (#(-A_R) : ℝ)) ≤
        (#A_R : ℝ) * (((∑ z ∈ A_R + (-A_R),
          (((A_R ×ˢ (-A_R)).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ) * K ^ 2) := by
      have hl : (#A_R : ℝ) * ((#A_R : ℝ) ^ 2 * (#(-A_R) : ℝ)) = (#A_R : ℝ) ^ 2 * (#(-A_R) : ℝ) ^ 2 := by
        rw [hneg_card]; ring
      have hr : (#A_R : ℝ) * (((∑ z ∈ A_R + (-A_R),
          (((A_R ×ˢ (-A_R)).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ) * K ^ 2) =
          K ^ 2 * (#A_R : ℝ) * ((∑ z ∈ A_R + (-A_R),
          (((A_R ×ˢ (-A_R)).filter fun p => p.1 + p.2 = z).card) ^ 2 : ℕ) : ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_left h3 hAR_pos
  have hK2 : (1 : ℝ) ≤ K ^ 2 := by nlinarith
  obtain ⟨C_R, hCR_sub, D_neg, hDneg_sub, hCR_card, hDneg_card, _, hadd_paths⟩ :=
    LeafDBSG.bsg_add A_R (-A_R) hAR_ne hAR_ne.neg (K ^ 2) hK2 hEadd
  set D_R : Finset R := -D_neg
  have hDR_sub : D_R ⊆ A_R := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp hd
    obtain ⟨x, hx, hxy⟩ := Finset.mem_neg.mp (hDneg_sub hy)
    rw [← hxy, neg_neg]
    exact hx
  have hDR_card : (#A : ℝ) / (8 * K ^ 2) ≤ (#D_R : ℝ) := by
    have h1 : #D_R = #D_neg := Finset.card_neg D_neg
    have h2 : #(-A_R) = #A_R := Finset.card_neg A_R
    rw [show (#D_R : ℝ) = (#D_neg : ℝ) by exact_mod_cast h1]
    simpa [h2, hAR_cardR] using hDneg_card
  have hCR_card' : (#A : ℝ) / (16 * K ^ 2) ≤ (#C_R : ℝ) := by
    simpa [hAR_cardR] using hCR_card
  -- Every `z ∈ C_R - D_R` has `≥ #A^5 / (2^20 * K^16)` representations in `A^6`.
  have h6rep : ∀ z ∈ C_R - D_R,
      (#A : ℝ) ^ 5 / (2 ^ 20 * K ^ 16) ≤
        ((((A ×ˢ A ×ˢ A ×ˢ A ×ˢ A ×ˢ A).filter fun t =>
          t.1.val - t.2.1.val - t.2.2.1.val + t.2.2.2.1.val + t.2.2.2.2.1.val - t.2.2.2.2.2.val = z).card : ℕ) : ℝ) := by
    intro z hz
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_sub.mp hz
    have hneg_d : -d ∈ D_neg := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp hd
      simpa using hy
    let P_paths := (A_R ×ˢ (-A_R)).filter fun p =>
      (#A_R : ℝ) / (2 * K ^ 2) ≤ (((A_R ×ˢ (-A_R)).filter fun q => q.1 + q.2 = c + p.2).card : ℝ) ∧
      (#A_R : ℝ) / (2 * K ^ 2) ≤ (((A_R ×ˢ (-A_R)).filter fun q => q.1 + q.2 = p.1 + p.2).card : ℝ) ∧
      (#A_R : ℝ) / (2 * K ^ 2) ≤ (((A_R ×ˢ (-A_R)).filter fun q => q.1 + q.2 = p.1 + (-d)).card : ℝ)
    have hP_card : (#A : ℝ) ^ 2 / (2 ^ 17 * K ^ 10) ≤ (#P_paths : ℝ) := by
      have h1 := hadd_paths c hc (-d) hneg_d
      have hnegA : (#(-A_R) : ℝ) = (#A : ℝ) := by
        rw [show #(-A_R) = #A_R from Finset.card_neg A_R, hAR_cardR]
      have hlhs : (#A : ℝ) ^ 2 / (2 ^ 17 * K ^ 10) = (#A_R : ℝ) * (#(-A_R) : ℝ) / (2 ^ 17 * (K ^ 2) ^ 5) := by
        rw [hAR_cardR, hnegA]; ring
      rw [hlhs]
      exact h1
    let Fib (s : R) := (A_R ×ˢ (-A_R)).filter fun q => q.1 + q.2 = s
    let T := P_paths.sigma fun p => Fib (c + p.2) ×ˢ Fib (p.1 + p.2) ×ˢ Fib (p.1 + (-d))
    -- Lift `A_R` back to `A` via `Units.val` inverse on `A`.
    have hlift : ∀ x ∈ A_R, ∃ u ∈ A, u.val = x := fun x hx => Finset.mem_image.mp hx
    choose lift hlift_mem hlift_val using hlift
    -- Map `T` injectively into the 6-tuple filter over `A^6`.
    let F6 := (A ×ˢ A ×ˢ A ×ˢ A ×ˢ A ×ˢ A).filter fun t =>
      t.1.val - t.2.1.val - t.2.2.1.val + t.2.2.2.1.val + t.2.2.2.2.1.val - t.2.2.2.2.2.val = c - d
    have hneg_mem : ∀ y ∈ -A_R, -y ∈ A_R := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_neg.mp hy; simpa using hx
    let φ : (Σ _p : R × R, (R × R) × (R × R) × (R × R)) → Rˣ × Rˣ × Rˣ × Rˣ × Rˣ × Rˣ :=
      fun x =>
        if h : x.2.1.1 ∈ A_R ∧ -x.2.1.2 ∈ A_R ∧ x.2.2.1.1 ∈ A_R ∧ -x.2.2.1.2 ∈ A_R ∧
               x.2.2.2.1 ∈ A_R ∧ -x.2.2.2.2 ∈ A_R then
          (lift _ h.1, lift _ h.2.1, lift _ h.2.2.1, lift _ h.2.2.2.1, lift _ h.2.2.2.2.1, lift _ h.2.2.2.2.2)
        else (hA.choose, hA.choose, hA.choose, hA.choose, hA.choose, hA.choose)
    have hφ_maps : Set.MapsTo φ (T : Set _) (F6 : Set _) := by
      intro ⟨p, ⟨q₁, q₂, q₃⟩⟩ hx
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, Fib, Finset.mem_filter] at hx
      have hcond : q₁.1 ∈ A_R ∧ -q₁.2 ∈ A_R ∧ q₂.1 ∈ A_R ∧ -q₂.2 ∈ A_R ∧
          q₃.1 ∈ A_R ∧ -q₃.2 ∈ A_R :=
        ⟨hx.2.1.1.1, hneg_mem _ hx.2.1.1.2, hx.2.2.1.1.1, hneg_mem _ hx.2.2.1.1.2,
         hx.2.2.2.1.1, hneg_mem _ hx.2.2.2.1.2⟩
      simp only [Finset.mem_coe, F6, Finset.mem_filter, Finset.mem_product, φ, hcond, and_self, dif_pos]
      refine ⟨⟨hlift_mem _ _, hlift_mem _ _, hlift_mem _ _, hlift_mem _ _, hlift_mem _ _, hlift_mem _ _⟩, ?_⟩
      simp only [hlift_val]
      have eq1 : q₁.1 + q₁.2 = c + p.2 := hx.2.1.2
      have eq2 : q₂.1 + q₂.2 = p.1 + p.2 := hx.2.2.1.2
      have eq3 : q₃.1 + q₃.2 = p.1 + (-d) := hx.2.2.2.2
      calc q₁.1 - (-q₁.2) - q₂.1 + (-q₂.2) + q₃.1 - (-q₃.2)
          = (q₁.1 + q₁.2) - (q₂.1 + q₂.2) + (q₃.1 + q₃.2) := by ring
        _ = (c + p.2) - (p.1 + p.2) + (p.1 + (-d)) := by rw [eq1, eq2, eq3]
        _ = c - d := by ring
    have hφ_inj : Set.InjOn φ (T : Set _) := by
      intro ⟨p, ⟨q₁, q₂, q₃⟩⟩ hx ⟨p', ⟨q₁', q₂', q₃'⟩⟩ hy heq
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, Fib, Finset.mem_filter] at hx hy
      have hcx : q₁.1 ∈ A_R ∧ -q₁.2 ∈ A_R ∧ q₂.1 ∈ A_R ∧ -q₂.2 ∈ A_R ∧
          q₃.1 ∈ A_R ∧ -q₃.2 ∈ A_R :=
        ⟨hx.2.1.1.1, hneg_mem _ hx.2.1.1.2, hx.2.2.1.1.1, hneg_mem _ hx.2.2.1.1.2,
         hx.2.2.2.1.1, hneg_mem _ hx.2.2.2.1.2⟩
      have hcy : q₁'.1 ∈ A_R ∧ -q₁'.2 ∈ A_R ∧ q₂'.1 ∈ A_R ∧ -q₂'.2 ∈ A_R ∧
          q₃'.1 ∈ A_R ∧ -q₃'.2 ∈ A_R :=
        ⟨hy.2.1.1.1, hneg_mem _ hy.2.1.1.2, hy.2.2.1.1.1, hneg_mem _ hy.2.2.1.1.2,
         hy.2.2.2.1.1, hneg_mem _ hy.2.2.2.1.2⟩
      simp only [φ, hcx, hcy, and_self, dif_pos, Prod.mk.injEq] at heq
      have hq11 : q₁.1 = q₁'.1 := by
        rw [← hlift_val _ hcx.1, ← hlift_val _ hcy.1, heq.1]
      have hq12 : q₁.2 = q₁'.2 := neg_injective (by
        rw [← hlift_val _ hcx.2.1, ← hlift_val _ hcy.2.1, heq.2.1])
      have hq21 : q₂.1 = q₂'.1 := by
        rw [← hlift_val _ hcx.2.2.1, ← hlift_val _ hcy.2.2.1, heq.2.2.1]
      have hq22 : q₂.2 = q₂'.2 := neg_injective (by
        rw [← hlift_val _ hcx.2.2.2.1, ← hlift_val _ hcy.2.2.2.1, heq.2.2.2.1])
      have hq31 : q₃.1 = q₃'.1 := by
        rw [← hlift_val _ hcx.2.2.2.2.1, ← hlift_val _ hcy.2.2.2.2.1, heq.2.2.2.2.1]
      have hq32 : q₃.2 = q₃'.2 := neg_injective (by
        rw [← hlift_val _ hcx.2.2.2.2.2, ← hlift_val _ hcy.2.2.2.2.2, heq.2.2.2.2.2])
      have hp2 : p.2 = p'.2 := by
        have e1 : c + p.2 = c + p'.2 := by rw [← hx.2.1.2, ← hy.2.1.2, hq11, hq12]
        exact add_left_cancel e1
      have hp1 : p.1 = p'.1 := by
        have e3 : p.1 + (-d) = p'.1 + (-d) := by rw [← hx.2.2.2.2, ← hy.2.2.2.2, hq31, hq32]
        exact add_right_cancel e3
      have hp_eq : p = p' := Prod.ext hp1 hp2
      subst hp_eq
      have hq1 : q₁ = q₁' := Prod.ext hq11 hq12
      have hq2 : q₂ = q₂' := Prod.ext hq21 hq22
      have hq3 : q₃ = q₃' := Prod.ext hq31 hq32
      subst hq1; subst hq2; subst hq3; rfl
    have hT_le : (#T : ℝ) ≤ (#F6 : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card_of_injOn φ hφ_maps hφ_inj)
    have hT_ge : (#A : ℝ) ^ 5 / (2 ^ 20 * K ^ 16) ≤ (#T : ℝ) := by
      have hcard_T : (#T : ℝ) = ∑ p ∈ P_paths,
          (#(Fib (c + p.2)) : ℝ) * (#(Fib (p.1 + p.2)) : ℝ) * (#(Fib (p.1 + (-d))) : ℝ) := by
        have hnat : #T = ∑ p ∈ P_paths,
            #(Fib (c + p.2)) * (#(Fib (p.1 + p.2)) * #(Fib (p.1 + (-d)))) := by
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun p _ => by simp only [Finset.card_product]
        have hR : (#T : ℝ) = ∑ p ∈ P_paths,
            (#(Fib (c + p.2)) : ℝ) * ((#(Fib (p.1 + p.2)) : ℝ) * (#(Fib (p.1 + (-d))) : ℝ)) := by
          exact_mod_cast hnat
        rw [hR]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hcard_T]
      have hfib_nn : (0 : ℝ) ≤ (#A : ℝ) / (2 * K ^ 2) :=
        div_nonneg hApos.le (mul_nonneg (by norm_num) (pow_nonneg hKpos.le 2))
      have hsum_ge : (#P_paths : ℝ) * ((#A : ℝ) / (2 * K ^ 2)) ^ 3 ≤
          ∑ p ∈ P_paths, (#(Fib (c + p.2)) : ℝ) * (#(Fib (p.1 + p.2)) : ℝ) * (#(Fib (p.1 + (-d))) : ℝ) := by
        calc (#P_paths : ℝ) * ((#A : ℝ) / (2 * K ^ 2)) ^ 3
            = ∑ _p ∈ P_paths, ((#A : ℝ) / (2 * K ^ 2)) ^ 3 := by simp
          _ ≤ _ := Finset.sum_le_sum fun p hp => by
              have hp' := (Finset.mem_filter.mp hp).2
              rw [hAR_cardR] at hp'
              have h1 : (#A : ℝ) / (2 * K ^ 2) ≤ (#(Fib (c + p.2)) : ℝ) := hp'.1
              have h2 : (#A : ℝ) / (2 * K ^ 2) ≤ (#(Fib (p.1 + p.2)) : ℝ) := hp'.2.1
              have h3 : (#A : ℝ) / (2 * K ^ 2) ≤ (#(Fib (p.1 + (-d))) : ℝ) := hp'.2.2
              have hm12 := mul_le_mul h1 h2 hfib_nn (Nat.cast_nonneg _)
              have hm123 := mul_le_mul hm12 h3 hfib_nn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              simpa [pow_three, mul_assoc] using hm123
      calc (#A : ℝ) ^ 5 / (2 ^ 20 * K ^ 16)
          = ((#A : ℝ) ^ 2 / (2 ^ 17 * K ^ 10)) * ((#A : ℝ) / (2 * K ^ 2)) ^ 3 := by
            rw [div_pow, mul_pow, div_mul_div_comm]
            congr 1 <;> ring
        _ ≤ (#P_paths : ℝ) * ((#A : ℝ) / (2 * K ^ 2)) ^ 3 :=
            mul_le_mul_of_nonneg_right hP_card (pow_nonneg hfib_nn 3)
        _ ≤ _ := hsum_ge
    exact hT_ge.trans hT_le
  -- Step 2: Bound `#((C_R - D_R) * M_R) ≤ 2^20 * K^52 * #A` where `M = A^3 / A^2`, `Q = A^4 / A^2`.
  set M : Finset Rˣ := A ^ 3 / A ^ 2
  set Q : Finset Rˣ := A ^ 4 / A ^ 2
  set M_R : Finset R := M.image Units.val
  set S : Finset R := (C_R - D_R) * M_R
  have hQ_card : (#Q : ℝ) ≤ K ^ 6 * (#A : ℝ) := by
    simpa [Q] using card_pow_div_pow_le_of_mul A hA K hMul 4 2
  have hS_card : (#S : ℝ) ≤ 2 ^ 20 * K ^ 52 * (#A : ℝ) := by
    have hwit : ∀ w ∈ S, ∃ zm : R × Rˣ, zm.1 ∈ C_R - D_R ∧ zm.2 ∈ M ∧ zm.1 * zm.2.val = w := by
      intro w hw
      obtain ⟨z, hz, y, hy, rfl⟩ := Finset.mem_mul.mp hw
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(z, m), hz, hm, rfl⟩
    choose wit hwit_z hwit_m hwit_eq using hwit
    let Fib6 (z : R) := (A ×ˢ A ×ˢ A ×ˢ A ×ˢ A ×ˢ A).filter fun t =>
      t.1.val - t.2.1.val - t.2.2.1.val + t.2.2.2.1.val + t.2.2.2.2.1.val - t.2.2.2.2.2.val = z
    let Tot := S.sigma fun w => if hw : w ∈ S then Fib6 (wit w hw).1 else ∅
    let ψ : (Σ _w : R, Rˣ × Rˣ × Rˣ × Rˣ × Rˣ × Rˣ) → Rˣ × Rˣ × Rˣ × Rˣ × Rˣ × Rˣ :=
      fun x =>
        if hw : x.1 ∈ S then
          let m := (wit x.1 hw).2
          (m * x.2.1, m * x.2.2.1, m * x.2.2.2.1, m * x.2.2.2.2.1, m * x.2.2.2.2.2.1, m * x.2.2.2.2.2.2)
        else (hA.choose, hA.choose, hA.choose, hA.choose, hA.choose, hA.choose)
    have hMA_sub : ∀ m ∈ M, ∀ a ∈ A, m * a ∈ Q := by
      intro m hm a ha
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_div.mp hm
      rw [div_mul_eq_mul_div]
      refine Finset.mem_div.mpr ⟨u * a, ?_, v, hv, rfl⟩
      rw [pow_succ]
      exact Finset.mul_mem_mul hu ha
    have hψ_maps : Set.MapsTo ψ (Tot : Set _) ((Q ×ˢ Q ×ˢ Q ×ˢ Q ×ˢ Q ×ˢ Q : Finset _) : Set _) := by
      intro ⟨w, t⟩ hx
      simp only [Finset.mem_coe, Tot, Finset.mem_sigma] at hx
      have hw : w ∈ S := hx.1
      have ht := hx.2
      simp only [hw, dif_pos, Fib6, Finset.mem_filter, Finset.mem_product] at ht
      simp only [Finset.mem_coe, ψ, hw, dif_pos, Finset.mem_product]
      exact ⟨hMA_sub _ (hwit_m w hw) _ ht.1.1, hMA_sub _ (hwit_m w hw) _ ht.1.2.1,
             hMA_sub _ (hwit_m w hw) _ ht.1.2.2.1, hMA_sub _ (hwit_m w hw) _ ht.1.2.2.2.1,
             hMA_sub _ (hwit_m w hw) _ ht.1.2.2.2.2.1, hMA_sub _ (hwit_m w hw) _ ht.1.2.2.2.2.2⟩
    have hψ_inj : Set.InjOn ψ (Tot : Set _) := by
      intro ⟨w₁, t₁⟩ h1 ⟨w₂, t₂⟩ h2 heq
      simp only [Finset.mem_coe, Tot, Finset.mem_sigma] at h1 h2
      have hw1 : w₁ ∈ S := h1.1
      have hw2 : w₂ ∈ S := h2.1
      have ht1 := h1.2; have ht2 := h2.2
      simp only [hw1, hw2, dif_pos, Fib6, Finset.mem_filter] at ht1 ht2
      simp only [ψ, hw1, hw2, dif_pos, Prod.mk.injEq] at heq
      have hcomb : ∀ (m : Rˣ) (t : Rˣ × Rˣ × Rˣ × Rˣ × Rˣ × Rˣ),
          (m * t.1).val - (m * t.2.1).val - (m * t.2.2.1).val + (m * t.2.2.2.1).val +
            (m * t.2.2.2.2.1).val - (m * t.2.2.2.2.2).val =
          (t.1.val - t.2.1.val - t.2.2.1.val + t.2.2.2.1.val + t.2.2.2.2.1.val - t.2.2.2.2.2.val) * m.val := by
        intro m t; simp only [Units.val_mul]; ring
      have hw_eq : w₁ = w₂ := by
        calc w₁ = (wit w₁ hw1).1 * (wit w₁ hw1).2.val := (hwit_eq w₁ hw1).symm
          _ = (t₁.1.val - t₁.2.1.val - t₁.2.2.1.val + t₁.2.2.2.1.val + t₁.2.2.2.2.1.val - t₁.2.2.2.2.2.val) *
                (wit w₁ hw1).2.val := by rw [ht1.2]
          _ = ((wit w₁ hw1).2 * t₁.1).val - ((wit w₁ hw1).2 * t₁.2.1).val -
                ((wit w₁ hw1).2 * t₁.2.2.1).val + ((wit w₁ hw1).2 * t₁.2.2.2.1).val +
                ((wit w₁ hw1).2 * t₁.2.2.2.2.1).val - ((wit w₁ hw1).2 * t₁.2.2.2.2.2).val := (hcomb _ _).symm
          _ = ((wit w₂ hw2).2 * t₂.1).val - ((wit w₂ hw2).2 * t₂.2.1).val -
                ((wit w₂ hw2).2 * t₂.2.2.1).val + ((wit w₂ hw2).2 * t₂.2.2.2.1).val +
                ((wit w₂ hw2).2 * t₂.2.2.2.2.1).val - ((wit w₂ hw2).2 * t₂.2.2.2.2.2).val := by
                rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2]
          _ = (t₂.1.val - t₂.2.1.val - t₂.2.2.1.val + t₂.2.2.2.1.val + t₂.2.2.2.2.1.val - t₂.2.2.2.2.2.val) *
                (wit w₂ hw2).2.val := hcomb _ _
          _ = (wit w₂ hw2).1 * (wit w₂ hw2).2.val := by rw [ht2.2]
          _ = w₂ := hwit_eq w₂ hw2
      subst hw_eq
      have e1 := mul_left_cancel heq.1
      have e2 := mul_left_cancel heq.2.1
      have e3 := mul_left_cancel heq.2.2.1
      have e4 := mul_left_cancel heq.2.2.2.1
      have e5 := mul_left_cancel heq.2.2.2.2.1
      have e6 := mul_left_cancel heq.2.2.2.2.2
      have ht_eq : t₁ = t₂ := Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 (Prod.ext e5 e6))))
      subst ht_eq; rfl
    have hTot_le : (#Tot : ℝ) ≤ (#Q : ℝ) ^ 6 := by
      have h1 := Finset.card_le_card_of_injOn ψ hψ_maps hψ_inj
      have h2 : (#Tot : ℝ) ≤ (#(Q ×ˢ Q ×ˢ Q ×ˢ Q ×ˢ Q ×ˢ Q) : ℝ) := Nat.cast_le.mpr h1
      simpa [Finset.card_product, pow_succ, mul_assoc] using h2
    have hTot_ge : (#S : ℝ) * ((#A : ℝ) ^ 5 / (2 ^ 20 * K ^ 16)) ≤ (#Tot : ℝ) := by
      have hcard_Tot : (#Tot : ℝ) = ∑ w ∈ S, ((if hw : w ∈ S then Fib6 (wit w hw).1 else ∅).card : ℝ) := by
        exact_mod_cast Finset.card_sigma _ _
      rw [hcard_Tot]
      calc (#S : ℝ) * ((#A : ℝ) ^ 5 / (2 ^ 20 * K ^ 16))
          = ∑ _w ∈ S, ((#A : ℝ) ^ 5 / (2 ^ 20 * K ^ 16)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun w hw => by
            simpa only [hw, dif_pos] using h6rep (wit w hw).1 (hwit_z w hw)
    have hQ6 : (#Q : ℝ) ^ 6 ≤ (K ^ 6 * (#A : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_card 6
    have hcomb : (#S : ℝ) * ((#A : ℝ) ^ 5 / (2 ^ 20 * K ^ 16)) ≤ K ^ 36 * (#A : ℝ) ^ 6 :=
      (hTot_ge.trans hTot_le).trans (hQ6.trans_eq (by ring))
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 20) (pow_nonneg hKpos.le 16))
    have hden_ne : (2 ^ 20 * K ^ 16 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 16 hKpos.ne')
    have hlhs : (#S : ℝ) * ((#A : ℝ) ^ 5 / (2 ^ 20 * K ^ 16)) * (2 ^ 20 * K ^ 16) =
        (#A : ℝ) ^ 5 * (#S : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hden_ne, mul_comm]
    have hrhs : K ^ 36 * (#A : ℝ) ^ 6 * (2 ^ 20 * K ^ 16) = (#A : ℝ) ^ 5 * (2 ^ 20 * K ^ 52 * (#A : ℝ)) := by ring
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hApos 5)
  -- Step 3: Lift `C_R, D_R` to `C, D ⊆ A : Finset Rˣ` and apply multiplicative BSG (`bsg_mul`).
  set C : Finset Rˣ := A.filter fun u => u.val ∈ C_R
  set D : Finset Rˣ := A.filter fun u => u.val ∈ D_R
  have hC_sub : C ⊆ A := Finset.filter_subset _ _
  have hD_sub : D ⊆ A := Finset.filter_subset _ _
  have hC_img : C.image Units.val = C_R := by
    ext x; simp only [C, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨u, ⟨_, hu⟩, hux⟩ => hux ▸ hu, fun hx => by
      obtain ⟨u, huA, hux⟩ := Finset.mem_image.mp (hCR_sub hx)
      exact ⟨u, ⟨huA, hux.symm ▸ hx⟩, hux⟩⟩
  have hD_img : D.image Units.val = D_R := by
    ext x; simp only [D, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨u, ⟨_, hu⟩, hux⟩ => hux ▸ hu, fun hx => by
      obtain ⟨u, huA, hux⟩ := Finset.mem_image.mp (hDR_sub hx)
      exact ⟨u, ⟨huA, hux.symm ▸ hx⟩, hux⟩⟩
  have hC_card_eq : #C = #C_R := by rw [← hC_img, Finset.card_image_of_injective C (fun _ _ h => Units.ext h)]
  have hD_card_eq : #D = #D_R := by rw [← hD_img, Finset.card_image_of_injective D (fun _ _ h => Units.ext h)]
  have hC_card : (#A : ℝ) / (16 * K ^ 2) ≤ (#C : ℝ) := by
    rw [show (#C : ℝ) = (#C_R : ℝ) by exact_mod_cast hC_card_eq]; exact hCR_card'
  have hD_card : (#A : ℝ) / (8 * K ^ 2) ≤ (#D : ℝ) := by
    rw [show (#D : ℝ) = (#D_R : ℝ) by exact_mod_cast hD_card_eq]; exact hDR_card
  have hC_pos : (0 : ℝ) < (#C : ℝ) :=
    lt_of_lt_of_le (div_pos hApos (mul_pos (by norm_num) (pow_pos hKpos 2))) hC_card
  have hD_pos : (0 : ℝ) < (#D : ℝ) :=
    lt_of_lt_of_le (div_pos hApos (mul_pos (by norm_num) (pow_pos hKpos 2))) hD_card
  have hC_ne : C.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hC_pos)
  have hD_ne : D.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hD_pos)
  have hCD_le : (#(C * D) : ℝ) ≤ (8 * K ^ 3) * (#D : ℝ) := by
    have h1 : (#(C * D) : ℝ) ≤ (#(A * A) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.mul_subset_mul hC_sub hD_sub))
    have h2 : (#A : ℝ) ≤ 8 * K ^ 2 * (#D : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hD_card (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (pow_nonneg hKpos.le 2))
      rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hKpos.ne'))] at hm
      linarith
    calc (#(C * D) : ℝ) ≤ (#(A * A) : ℝ) := h1
      _ ≤ K * (#A : ℝ) := hMul
      _ ≤ K * (8 * K ^ 2 * (#D : ℝ)) := mul_le_mul_of_nonneg_left h2 hKpos.le
      _ = (8 * K ^ 3) * (#D : ℝ) := by ring
  set K₂ : ℝ := 8 * K ^ 3
  have hK2_ge1 : 1 ≤ K₂ := by
    have : (1 : ℝ) ≤ K ^ 3 := one_le_pow₀ hK
    linarith
  have hK2_pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one hK2_ge1
  have hEmul : (#C : ℝ) ^ 2 * (#D : ℝ) / K₂ ≤
      ((∑ z ∈ C * D, (((C ×ˢ D).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) := by
    have h1 := energy_mul_ge C D
    have hE_nn : (0 : ℝ) ≤ ((∑ z ∈ C * D,
        (((C ×ˢ D).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (#C : ℝ) ^ 2 * (#D : ℝ) ^ 2 ≤ K₂ * (#D : ℝ) * ((∑ z ∈ C * D,
        (((C ×ˢ D).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hCD_le hE_nn)
    rw [div_le_iff₀ hK2_pos]
    have h3 : (#D : ℝ) * ((#C : ℝ) ^ 2 * (#D : ℝ)) ≤
        (#D : ℝ) * (((∑ z ∈ C * D,
          (((C ×ˢ D).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) * K₂) := by
      linarith [show (#D : ℝ) * ((#C : ℝ) ^ 2 * (#D : ℝ)) = (#C : ℝ) ^ 2 * (#D : ℝ) ^ 2 by ring,
                show (#D : ℝ) * (((∑ z ∈ C * D,
                  (((C ×ˢ D).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) * K₂) =
                  K₂ * (#D : ℝ) * ((∑ z ∈ C * D,
                  (((C ×ˢ D).filter fun p => p.1 * p.2 = z).card) ^ 2 : ℕ) : ℝ) by ring]
    exact le_of_mul_le_mul_left h3 hD_pos
  obtain ⟨C', hC'sub, D', hD'sub, hC'card, hD'card, _, hmul_paths⟩ :=
    LeafDBSG.bsg_mul C D hC_ne hD_ne K₂ hK2_ge1 hEmul
  have hC'_ge : (#A : ℝ) / (2 ^ 11 * K ^ 5) ≤ (#C' : ℝ) := by
    calc (#A : ℝ) / (2 ^ 11 * K ^ 5)
        = ((#A : ℝ) / (16 * K ^ 2)) / (16 * K₂) := by
          rw [div_div]; congr 1; simp only [K₂]; ring
      _ ≤ (#C : ℝ) / (16 * K₂) :=
          div_le_div_of_nonneg_right hC_card (mul_nonneg (by norm_num) hK2_pos.le)
      _ ≤ (#C' : ℝ) := hC'card
  have hD'_ge : (#A : ℝ) / (2 ^ 9 * K ^ 5) ≤ (#D' : ℝ) := by
    calc (#A : ℝ) / (2 ^ 9 * K ^ 5)
        = ((#A : ℝ) / (8 * K ^ 2)) / (8 * K₂) := by
          rw [div_div]; congr 1; simp only [K₂]; ring
      _ ≤ (#D : ℝ) / (8 * K₂) :=
          div_le_div_of_nonneg_right hD_card (mul_nonneg (by norm_num) hK2_pos.le)
      _ ≤ (#D' : ℝ) := hD'card
  -- Step 4: Every `(c, d) ∈ C' × D'` has `(c₂, d₂) ∈ C × D` with `≥ #A^3 / (2^56 * K^30)`
  -- 4-tuples `(c₁, d₁, c₃, d₃) ∈ C × D × C × D` satisfying `c * d = c₁ * d₁ * c₃ * d₃ * (c₂ * d₂)⁻¹`.
  have h4rep : ∀ c ∈ C', ∀ d ∈ D', ∃ c₂ ∈ C, ∃ d₂ ∈ D,
      (#A : ℝ) ^ 3 / (2 ^ 56 * K ^ 30) ≤
        ((((C ×ˢ D ×ˢ C ×ˢ D).filter fun t =>
          t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * (c₂ * d₂)⁻¹ = c * d).card : ℕ) : ℝ) := by
    intro c hc d hd
    let P_paths := (C ×ˢ D).filter fun p =>
      (#C : ℝ) / (2 * K₂) ≤ (((C ×ˢ D).filter fun q => q.1 * q.2 = c * p.2).card : ℝ) ∧
      (#C : ℝ) / (2 * K₂) ≤ (((C ×ˢ D).filter fun q => q.1 * q.2 = p.1 * p.2).card : ℝ) ∧
      (#C : ℝ) / (2 * K₂) ≤ (((C ×ˢ D).filter fun q => q.1 * q.2 = p.1 * d).card : ℝ)
    let Fib (z : Rˣ) := (C ×ˢ D).filter fun q => q.1 * q.2 = z
    let T := P_paths.sigma fun p => Fib (c * p.2) ×ˢ Fib (p.1 * p.2) ×ˢ Fib (p.1 * d)
    let F6 := ((C ×ˢ D) ×ˢ (C ×ˢ D ×ˢ C ×ˢ D)).filter fun x =>
      x.2.1 * x.2.2.1 * x.2.2.2.1 * x.2.2.2.2 * (x.1.1 * x.1.2)⁻¹ = c * d
    let φ : (Σ _p : Rˣ × Rˣ, (Rˣ × Rˣ) × (Rˣ × Rˣ) × (Rˣ × Rˣ)) →
        (Rˣ × Rˣ) × (Rˣ × Rˣ × Rˣ × Rˣ) :=
      fun x => (x.2.2.1, (x.2.1.1, x.2.1.2, x.2.2.2.1, x.2.2.2.2))
    have hφ_maps : Set.MapsTo φ (T : Set _) (F6 : Set _) := by
      intro ⟨p, ⟨q₁, q₂, q₃⟩⟩ hx
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, Fib, Finset.mem_filter] at hx
      simp only [Finset.mem_coe, F6, φ, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hx.2.2.1.1, ⟨hx.2.1.1.1, hx.2.1.1.2, hx.2.2.2.1.1, hx.2.2.2.1.2⟩⟩, ?_⟩
      have eq1 : q₁.1 * q₁.2 = c * p.2 := hx.2.1.2
      have eq2 : q₂.1 * q₂.2 = p.1 * p.2 := hx.2.2.1.2
      have eq3 : q₃.1 * q₃.2 = p.1 * d := hx.2.2.2.2
      calc q₁.1 * q₁.2 * q₃.1 * q₃.2 * (q₂.1 * q₂.2)⁻¹
          = (q₁.1 * q₁.2) * (q₃.1 * q₃.2) * (q₂.1 * q₂.2)⁻¹ := by group
        _ = (c * p.2) * (p.1 * d) * (p.1 * p.2)⁻¹ := by rw [eq1, eq2, eq3]
        _ = c * d := by
            rw [mul_inv]
            calc c * p.2 * (p.1 * d) * (p.1⁻¹ * p.2⁻¹)
                = c * d * (p.2 * p.2⁻¹) * (p.1 * p.1⁻¹) := by ac_rfl
              _ = c * d := by simp
    have hφ_inj : Set.InjOn φ (T : Set _) := by
      intro ⟨p, ⟨q₁, q₂, q₃⟩⟩ hx ⟨p', ⟨q₁', q₂', q₃'⟩⟩ hy heq
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, Fib, Finset.mem_filter] at hx hy
      simp only [φ, Prod.mk.injEq] at heq
      have hq2 : q₂ = q₂' := heq.1
      have hq1 : q₁ = q₁' := Prod.ext heq.2.1 heq.2.2.1
      have hq3 : q₃ = q₃' := Prod.ext heq.2.2.2.1 heq.2.2.2.2
      have hp2 : p.2 = p'.2 := mul_left_cancel (by rw [← hx.2.1.2, ← hy.2.1.2, hq1])
      have hp1 : p.1 = p'.1 := mul_right_cancel (by rw [← hx.2.2.2.2, ← hy.2.2.2.2, hq3])
      have hp_eq : p = p' := Prod.ext hp1 hp2
      subst hp_eq; subst hq1; subst hq2; subst hq3; rfl
    have hT_le : (#T : ℝ) ≤ (#F6 : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card_of_injOn φ hφ_maps hφ_inj)
    have hT_ge : (#C : ℝ) ^ 4 * (#D : ℝ) / (2 ^ 20 * K₂ ^ 8) ≤ (#T : ℝ) := by
      have hP_ge : (#C : ℝ) * (#D : ℝ) / (2 ^ 17 * K₂ ^ 5) ≤ (#P_paths : ℝ) := hmul_paths c hc d hd
      have hcard_T : (#T : ℝ) = ∑ p ∈ P_paths,
          (#(Fib (c * p.2)) : ℝ) * (#(Fib (p.1 * p.2)) : ℝ) * (#(Fib (p.1 * d)) : ℝ) := by
        have hnat : #T = ∑ p ∈ P_paths,
            #(Fib (c * p.2)) * (#(Fib (p.1 * p.2)) * #(Fib (p.1 * d))) := by
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun p _ => by simp only [Finset.card_product]
        have hR : (#T : ℝ) = ∑ p ∈ P_paths,
            (#(Fib (c * p.2)) : ℝ) * ((#(Fib (p.1 * p.2)) : ℝ) * (#(Fib (p.1 * d)) : ℝ)) := by
          exact_mod_cast hnat
        rw [hR]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hcard_T]
      have hfib_nn : (0 : ℝ) ≤ (#C : ℝ) / (2 * K₂) := div_nonneg hC_pos.le (mul_nonneg (by norm_num) hK2_pos.le)
      have hsum_ge : (#P_paths : ℝ) * ((#C : ℝ) / (2 * K₂)) ^ 3 ≤
          ∑ p ∈ P_paths, (#(Fib (c * p.2)) : ℝ) * (#(Fib (p.1 * p.2)) : ℝ) * (#(Fib (p.1 * d)) : ℝ) := by
        calc (#P_paths : ℝ) * ((#C : ℝ) / (2 * K₂)) ^ 3
            = ∑ _p ∈ P_paths, ((#C : ℝ) / (2 * K₂)) ^ 3 := by simp
          _ ≤ _ := Finset.sum_le_sum fun p hp => by
              have hp' := (Finset.mem_filter.mp hp).2
              have hm12 := mul_le_mul hp'.1 hp'.2.1 hfib_nn (Nat.cast_nonneg _)
              have hm123 := mul_le_mul hm12 hp'.2.2 hfib_nn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              simpa [pow_three, mul_assoc] using hm123
      calc (#C : ℝ) ^ 4 * (#D : ℝ) / (2 ^ 20 * K₂ ^ 8)
          = ((#C : ℝ) * (#D : ℝ) / (2 ^ 17 * K₂ ^ 5)) * ((#C : ℝ) / (2 * K₂)) ^ 3 := by
            rw [div_pow, mul_pow, div_mul_div_comm]; congr 1 <;> ring
        _ ≤ (#P_paths : ℝ) * ((#C : ℝ) / (2 * K₂)) ^ 3 :=
            mul_le_mul_of_nonneg_right hP_ge (pow_nonneg hfib_nn 3)
        _ ≤ _ := hsum_ge
    -- Pigeonhole over `(c₂, d₂) ∈ C ×ˢ D`.
    let cnt : Rˣ × Rˣ → ℕ := fun cd₂ =>
      ((C ×ˢ D ×ˢ C ×ˢ D).filter fun t =>
        t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * (cd₂.1 * cd₂.2)⁻¹ = c * d).card
    have hF6_eq : #F6 = ∑ cd₂ ∈ C ×ˢ D, cnt cd₂ := by
      simp only [F6, cnt, Finset.card_filter, Finset.sum_product]
    obtain ⟨cd₂, hcd₂_mem, hcd₂_max⟩ := Finset.exists_max_image (C ×ˢ D) cnt (hC_ne.product hD_ne)
    have hsum_le : (#F6 : ℝ) ≤ (#C : ℝ) * (#D : ℝ) * (cnt cd₂ : ℝ) := by
      have h1 : #F6 ≤ #(C ×ˢ D) * cnt cd₂ := by
        rw [hF6_eq]
        calc ∑ p ∈ C ×ˢ D, cnt p ≤ ∑ _p ∈ C ×ˢ D, cnt cd₂ := Finset.sum_le_sum fun p hp => hcd₂_max p hp
          _ = #(C ×ˢ D) * cnt cd₂ := by simp
      have h2 : (#F6 : ℝ) ≤ (#(C ×ˢ D) : ℝ) * (cnt cd₂ : ℝ) := by exact_mod_cast h1
      simpa [Finset.card_product] using h2
    have hcnt_ge : (#C : ℝ) ^ 3 / (2 ^ 20 * K₂ ^ 8) ≤ (cnt cd₂ : ℝ) := by
      have h1 : (#C : ℝ) * (#D : ℝ) * ((#C : ℝ) ^ 3 / (2 ^ 20 * K₂ ^ 8)) ≤
          (#C : ℝ) * (#D : ℝ) * (cnt cd₂ : ℝ) := by
        have hl : (#C : ℝ) * (#D : ℝ) * ((#C : ℝ) ^ 3 / (2 ^ 20 * K₂ ^ 8)) =
            (#C : ℝ) ^ 4 * (#D : ℝ) / (2 ^ 20 * K₂ ^ 8) := by ring
        linarith [hT_ge.trans hT_le]
      exact le_of_mul_le_mul_left h1 (mul_pos hC_pos hD_pos)
    refine ⟨cd₂.1, (Finset.mem_product.mp hcd₂_mem).1, cd₂.2, (Finset.mem_product.mp hcd₂_mem).2, ?_⟩
    calc (#A : ℝ) ^ 3 / (2 ^ 56 * K ^ 30)
        = ((#A : ℝ) / (16 * K ^ 2)) ^ 3 / (2 ^ 20 * K₂ ^ 8) := by
          rw [div_pow, div_div]; congr 1; simp only [K₂]; ring
      _ ≤ (#C : ℝ) ^ 3 / (2 ^ 20 * K₂ ^ 8) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (div_nonneg hApos.le (mul_nonneg (by norm_num) (pow_nonneg hKpos.le 2))) hC_card 3)
            (mul_nonneg (by norm_num) (pow_nonneg hK2_pos.le 8))
      _ ≤ (cnt cd₂ : ℝ) := hcnt_ge
  -- Step 5: Katz–Tao 4-term identity bounds `#(C'_R * D'_R - C'_R * D'_R) ≤ 2^136 * K^238 * #A`.
  set C'_R : Finset R := C'.image Units.val
  set D'_R : Finset R := D'.image Units.val
  set W : Finset R := C'_R * D'_R - C'_R * D'_R
  have hW_card : (#W : ℝ) ≤ 2 ^ 136 * K ^ 238 * (#A : ℝ) := by
    have hwit : ∀ w ∈ W, ∃ q : Rˣ × Rˣ × Rˣ × Rˣ,
        q.1 ∈ C' ∧ q.2.1 ∈ D' ∧ q.2.2.1 ∈ C' ∧ q.2.2.2 ∈ D' ∧
        q.1.val * q.2.1.val - q.2.2.1.val * q.2.2.2.val = w := by
      intro w hw
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_sub.mp hw
      obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Finset.mem_mul.mp hp₁
      obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Finset.mem_mul.mp hp₂
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hx₂
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hy₂
      exact ⟨(c, d, c', d'), hc, hd, hc', hd', rfl⟩
    choose wit hw_c hw_d hw_c' hw_d' hw_eq using hwit
    have hcd2 : ∀ w (hw : w ∈ W), ∃ cd₂ : Rˣ × Rˣ, cd₂.1 ∈ C ∧ cd₂.2 ∈ D ∧
        (#A : ℝ) ^ 3 / (2 ^ 56 * K ^ 30) ≤
          ((((C ×ˢ D ×ˢ C ×ˢ D).filter fun t =>
            t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * (cd₂.1 * cd₂.2)⁻¹ = (wit w hw).1 * (wit w hw).2.1).card : ℕ) : ℝ) := by
      intro w hw
      obtain ⟨c₂, hc₂, d₂, hd₂, hge⟩ := h4rep (wit w hw).1 (hw_c w hw) (wit w hw).2.1 (hw_d w hw)
      exact ⟨(c₂, d₂), hc₂, hd₂, hge⟩
    choose cd2 hcd2_c hcd2_d hcd2_ge using hcd2
    let Fib4 (w : R) := if hw : w ∈ W then
        (C ×ˢ D ×ˢ C ×ˢ D).filter fun t =>
          t.1 * t.2.1 * t.2.2.1 * t.2.2.2 * ((cd2 w hw).1 * (cd2 w hw).2)⁻¹ = (wit w hw).1 * (wit w hw).2.1
      else ∅
    let Tot := W.sigma Fib4
    let κ : (Σ _w : R, Rˣ × Rˣ × Rˣ × Rˣ) → R × R × R × R := fun x =>
      if hw : x.1 ∈ W then
        let c' := (wit x.1 hw).2.2.1
        let d' := (wit x.1 hw).2.2.2
        let c₂ := (cd2 x.1 hw).1
        let d₂ := (cd2 x.1 hw).2
        let u := ((c₂ * d₂)⁻¹ : Rˣ).val
        let c₁ := x.2.1; let d₁ := x.2.2.1; let c₃ := x.2.2.2.1; let d₃ := x.2.2.2.2
        ((c₁.val - d'.val) * d₁.val * c₃.val * d₃.val * u,
         d'.val * (c'.val - d₁.val) * c₃.val * d₃.val * u,
         d'.val * c'.val * (c₃.val - d₂.val) * d₃.val * u,
         d'.val * c'.val * d₂.val * (c₂.val - d₃.val) * u)
      else (0, 0, 0, 0)
    have hmem_M : ∀ a₁ a₂ a₃ a₄ a₅ : Rˣ, a₁ ∈ A → a₂ ∈ A → a₃ ∈ A → a₄ ∈ A → a₅ ∈ A →
        (a₁ * a₂ * a₃ * (a₄ * a₅)⁻¹ : Rˣ).val ∈ M_R := by
      intro a₁ a₂ a₃ a₄ a₅ h1 h2 h3 h4 h5
      refine Finset.mem_image.mpr ⟨a₁ * a₂ * a₃ * (a₄ * a₅)⁻¹, ?_, rfl⟩
      rw [← div_eq_mul_inv]
      refine Finset.mem_div.mpr ⟨a₁ * a₂ * a₃, ?_, a₄ * a₅, ?_, rfl⟩
      · rw [pow_three, ← mul_assoc]
        exact Finset.mul_mem_mul (Finset.mul_mem_mul h1 h2) h3
      · rw [sq]
        exact Finset.mul_mem_mul h4 h5
    have hκ_maps : Set.MapsTo κ (Tot : Set _) ((S ×ˢ S ×ˢ S ×ˢ S : Finset _) : Set _) := by
      intro ⟨w, ⟨c₁, d₁, c₃, d₃⟩⟩ hx
      simp only [Finset.mem_coe, Tot, Finset.mem_sigma] at hx
      have hw : w ∈ W := hx.1
      have ht := hx.2
      simp only [Fib4, hw, dif_pos, Finset.mem_filter, Finset.mem_product] at ht
      simp only [Finset.mem_coe, κ, hw, dif_pos, Finset.mem_product]
      set c' := (wit w hw).2.2.1; set d' := (wit w hw).2.2.2
      set c₂ := (cd2 w hw).1; set d₂ := (cd2 w hw).2
      have hc'C : c' ∈ C := hC'sub (hw_c' w hw)
      have hd'D : d' ∈ D := hD'sub (hw_d' w hw)
      have hc2C : c₂ ∈ C := hcd2_c w hw
      have hd2D : d₂ ∈ D := hcd2_d w hw
      have hsub_mem : ∀ x ∈ C, ∀ y ∈ D, x.val - y.val ∈ C_R - D_R := fun x hx y hy =>
        Finset.sub_mem_sub (hC_img ▸ Finset.mem_image_of_mem Units.val hx)
          (hD_img ▸ Finset.mem_image_of_mem Units.val hy)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : (c₁.val - d'.val) * d₁.val * c₃.val * d₃.val * ((c₂ * d₂)⁻¹ : Rˣ).val =
            (c₁.val - d'.val) * (d₁ * c₃ * d₃ * (c₂ * d₂)⁻¹ : Rˣ).val := by
          simp only [Units.val_mul]; ring
        rw [h1]
        exact Finset.mul_mem_mul (hsub_mem _ ht.1.1 _ hd'D)
          (hmem_M _ _ _ _ _ (hD_sub ht.1.2.1) (hC_sub ht.1.2.2.1) (hD_sub ht.1.2.2.2) (hC_sub hc2C) (hD_sub hd2D))
      · have h2 : d'.val * (c'.val - d₁.val) * c₃.val * d₃.val * ((c₂ * d₂)⁻¹ : Rˣ).val =
            (c'.val - d₁.val) * (d' * c₃ * d₃ * (c₂ * d₂)⁻¹ : Rˣ).val := by
          simp only [Units.val_mul]; ring
        rw [h2]
        exact Finset.mul_mem_mul (hsub_mem _ hc'C _ ht.1.2.1)
          (hmem_M _ _ _ _ _ (hD_sub hd'D) (hC_sub ht.1.2.2.1) (hD_sub ht.1.2.2.2) (hC_sub hc2C) (hD_sub hd2D))
      · have h3 : d'.val * c'.val * (c₃.val - d₂.val) * d₃.val * ((c₂ * d₂)⁻¹ : Rˣ).val =
            (c₃.val - d₂.val) * (d' * c' * d₃ * (c₂ * d₂)⁻¹ : Rˣ).val := by
          simp only [Units.val_mul]; ring
        rw [h3]
        exact Finset.mul_mem_mul (hsub_mem _ ht.1.2.2.1 _ hd2D)
          (hmem_M _ _ _ _ _ (hD_sub hd'D) (hC_sub hc'C) (hD_sub ht.1.2.2.2) (hC_sub hc2C) (hD_sub hd2D))
      · have h4 : d'.val * c'.val * d₂.val * (c₂.val - d₃.val) * ((c₂ * d₂)⁻¹ : Rˣ).val =
            (c₂.val - d₃.val) * (d' * c' * d₂ * (c₂ * d₂)⁻¹ : Rˣ).val := by
          simp only [Units.val_mul]; ring
        rw [h4]
        exact Finset.mul_mem_mul (hsub_mem _ hc2C _ ht.1.2.2.2)
          (hmem_M _ _ _ _ _ (hD_sub hd'D) (hC_sub hc'C) (hD_sub hd2D) (hC_sub hc2C) (hD_sub hd2D))
    have hκ_inj : Set.InjOn κ (Tot : Set _) := by
      intro ⟨w₁, ⟨c₁, d₁, c₃, d₃⟩⟩ h1 ⟨w₂, ⟨c₁', d₁', c₃', d₃'⟩⟩ h2 heq
      simp only [Finset.mem_coe, Tot, Finset.mem_sigma] at h1 h2
      have hw1 : w₁ ∈ W := h1.1; have hw2 : w₂ ∈ W := h2.1
      have ht1 := h1.2; have ht2 := h2.2
      simp only [Fib4, hw1, hw2, dif_pos, Finset.mem_filter] at ht1 ht2
      simp only [κ, hw1, hw2, dif_pos, Prod.mk.injEq] at heq
      have hkt_id : ∀ (w : R) (hw : w ∈ W) (a₁ b₁ a₃ b₃ : Rˣ),
          a₁ * b₁ * a₃ * b₃ * ((cd2 w hw).1 * (cd2 w hw).2)⁻¹ = (wit w hw).1 * (wit w hw).2.1 →
          let c' := (wit w hw).2.2.1; let d' := (wit w hw).2.2.2
          let c₂ := (cd2 w hw).1; let d₂ := (cd2 w hw).2
          let u := ((c₂ * d₂)⁻¹ : Rˣ).val
          (a₁.val - d'.val) * b₁.val * a₃.val * b₃.val * u -
          d'.val * (c'.val - b₁.val) * a₃.val * b₃.val * u +
          d'.val * c'.val * (a₃.val - d₂.val) * b₃.val * u -
          d'.val * c'.val * d₂.val * (c₂.val - b₃.val) * u = w := by
        intro w hw a₁ b₁ a₃ b₃ hmul_eq
        dsimp only
        have hu1 : (cd2 w hw).1.val * (cd2 w hw).2.val * (((cd2 w hw).1 * (cd2 w hw).2)⁻¹ : Rˣ).val = 1 := by
          have := ((cd2 w hw).1 * (cd2 w hw).2).mul_inv
          simpa [Units.val_mul] using this
        have hu2 : a₁.val * b₁.val * a₃.val * b₃.val * (((cd2 w hw).1 * (cd2 w hw).2)⁻¹ : Rˣ).val =
            (wit w hw).1.val * (wit w hw).2.1.val := by
          simpa [Units.val_mul] using congrArg Units.val hmul_eq
        have hstep :
            (a₁.val - (wit w hw).2.2.2.val) * b₁.val * a₃.val * b₃.val * (((cd2 w hw).1 * (cd2 w hw).2)⁻¹ : Rˣ).val -
            (wit w hw).2.2.2.val * ((wit w hw).2.2.1.val - b₁.val) * a₃.val * b₃.val * (((cd2 w hw).1 * (cd2 w hw).2)⁻¹ : Rˣ).val +
            (wit w hw).2.2.2.val * (wit w hw).2.2.1.val * (a₃.val - (cd2 w hw).2.val) * b₃.val * (((cd2 w hw).1 * (cd2 w hw).2)⁻¹ : Rˣ).val -
            (wit w hw).2.2.2.val * (wit w hw).2.2.1.val * (cd2 w hw).2.val * ((cd2 w hw).1.val - b₃.val) * (((cd2 w hw).1 * (cd2 w hw).2)⁻¹ : Rˣ).val =
            a₁.val * b₁.val * a₃.val * b₃.val * (((cd2 w hw).1 * (cd2 w hw).2)⁻¹ : Rˣ).val -
            (wit w hw).2.2.1.val * (wit w hw).2.2.2.val * ((cd2 w hw).1.val * (cd2 w hw).2.val * (((cd2 w hw).1 * (cd2 w hw).2)⁻¹ : Rˣ).val) := by
          ring
        rw [hstep, hu1, hu2, mul_one]
        exact hw_eq w hw
      have hw_eq' : w₁ = w₂ := by
        rw [← hkt_id w₁ hw1 c₁ d₁ c₃ d₃ ht1.2, ← hkt_id w₂ hw2 c₁' d₁' c₃' d₃' ht2.2,
            heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
      subst hw_eq'
      set c' := (wit w₁ hw1).2.2.1; set d' := (wit w₁ hw1).2.2.2
      set c₂ := (cd2 w₁ hw1).1; set d₂ := (cd2 w₁ hw1).2
      set u : Rˣ := (c₂ * d₂)⁻¹
      have unit_cancel : ∀ (v : Rˣ) (a b : R), a * v.val = b * v.val → a = b := fun v a b h => by
        have := congrArg (· * (v⁻¹ : Rˣ).val) h
        simpa [mul_assoc, ← Units.val_mul] using this
      -- Recover `d₃ = d₃'` from eq 4, then `c₃ = c₃'` from eq 3, `d₁ = d₁'` from eq 2, `c₁ = c₁'` from eq 1!
      have hd3 : d₃ = d₃' := by
        have h4 : (c₂.val - d₃.val) * (d' * c' * d₂ * u : Rˣ).val =
            (c₂.val - d₃'.val) * (d' * c' * d₂ * u : Rˣ).val := by
          simp only [Units.val_mul]; linear_combination heq.2.2.2
        have h4' := unit_cancel _ _ _ h4
        exact Units.ext (by linear_combination -h4')
      subst hd3
      have hc3 : c₃ = c₃' := by
        have h3 : (c₃.val - d₂.val) * (d' * c' * d₃ * u : Rˣ).val =
            (c₃'.val - d₂.val) * (d' * c' * d₃ * u : Rˣ).val := by
          simp only [Units.val_mul]; linear_combination heq.2.2.1
        have h3' := unit_cancel _ _ _ h3
        exact Units.ext (by linear_combination h3')
      subst hc3
      have hd1 : d₁ = d₁' := by
        have h2 : (c'.val - d₁.val) * (d' * c₃ * d₃ * u : Rˣ).val =
            (c'.val - d₁'.val) * (d' * c₃ * d₃ * u : Rˣ).val := by
          simp only [Units.val_mul]; linear_combination heq.2.1
        have h2' := unit_cancel _ _ _ h2
        exact Units.ext (by linear_combination -h2')
      subst hd1
      have hc1 : c₁ = c₁' := by
        have h1' : (c₁.val - d'.val) * (d₁ * c₃ * d₃ * u : Rˣ).val =
            (c₁'.val - d'.val) * (d₁ * c₃ * d₃ * u : Rˣ).val := by
          simp only [Units.val_mul]; linear_combination heq.1
        have h1'' := unit_cancel _ _ _ h1'
        exact Units.ext (by linear_combination h1'')
      subst hc1; rfl
    have hTot_le : (#Tot : ℝ) ≤ (#S : ℝ) ^ 4 := by
      have h1 := Finset.card_le_card_of_injOn κ hκ_maps hκ_inj
      have h2 : (#Tot : ℝ) ≤ (#(S ×ˢ S ×ˢ S ×ˢ S) : ℝ) := Nat.cast_le.mpr h1
      simpa [Finset.card_product, pow_succ, mul_assoc] using h2
    have hTot_ge : (#W : ℝ) * ((#A : ℝ) ^ 3 / (2 ^ 56 * K ^ 30)) ≤ (#Tot : ℝ) := by
      have hcard_Tot : (#Tot : ℝ) = ∑ w ∈ W, (#(Fib4 w) : ℝ) := by exact_mod_cast Finset.card_sigma _ _
      rw [hcard_Tot]
      calc (#W : ℝ) * ((#A : ℝ) ^ 3 / (2 ^ 56 * K ^ 30))
          = ∑ _w ∈ W, ((#A : ℝ) ^ 3 / (2 ^ 56 * K ^ 30)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun w hw => by
            simpa only [Fib4, hw, dif_pos] using hcd2_ge w hw
    have hS4 : (#S : ℝ) ^ 4 ≤ (2 ^ 20 * K ^ 52 * (#A : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hS_card 4
    have hcomb : (#W : ℝ) * ((#A : ℝ) ^ 3 / (2 ^ 56 * K ^ 30)) ≤ 2 ^ 80 * K ^ 208 * (#A : ℝ) ^ 4 :=
      (hTot_ge.trans hTot_le).trans (hS4.trans_eq (by ring))
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 56) (pow_nonneg hKpos.le 30))
    have hden_ne : (2 ^ 56 * K ^ 30 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 30 hKpos.ne')
    have hlhs : (#W : ℝ) * ((#A : ℝ) ^ 3 / (2 ^ 56 * K ^ 30)) * (2 ^ 56 * K ^ 30) =
        (#A : ℝ) ^ 3 * (#W : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hden_ne, mul_comm]
    have hrhs : 2 ^ 80 * K ^ 208 * (#A : ℝ) ^ 4 * (2 ^ 56 * K ^ 30) =
        (#A : ℝ) ^ 3 * (2 ^ 136 * K ^ 238 * (#A : ℝ)) := by ring
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hApos 3)
  -- Step 6: Symmetrize `C', D'` via pigeonhole on `C' / D'`: `A' = C' ∩ (x • D')`.
  have hCD'_div_le : (#(C' / D') : ℝ) ≤ K ^ 2 * (#A : ℝ) := by
    have hsub : C' / D' ⊆ A ^ 1 / A ^ 1 := by
      simpa only [pow_one] using Finset.div_subset_div (hC'sub.trans hC_sub) (hD'sub.trans hD_sub)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (by simpa using card_pow_div_pow_le_of_mul A hA K hMul 1 1)
  have hC'_ne : C'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (div_pos hApos (mul_pos (by norm_num) (pow_pos hKpos 5))) hC'_ge))
  have hD'_ne : D'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (div_pos hApos (mul_pos (by norm_num) (pow_pos hKpos 5))) hD'_ge))
  let fib (x : Rˣ) : Finset Rˣ := C'.filter fun c => x⁻¹ * c ∈ D'
  have hsum_fib : ∑ x ∈ C' / D', #(fib x) = #C' * #D' := by
    have h1 : ∀ x ∈ C' / D', #(fib x) = ((C' ×ˢ D').filter fun p => p.1 / p.2 = x).card := by
      intro x _
      refine Finset.card_bij (fun c _ => (c, x⁻¹ * c)) ?_ ?_ ?_
      · intro c hc
        simp only [fib, Finset.mem_filter] at hc
        simp only [Finset.mem_filter, Finset.mem_product, hc.1, hc.2, true_and]
        rw [div_eq_mul_inv, mul_inv, inv_inv]
        calc c * (x * c⁻¹) = (c * c⁻¹) * x := by ac_rfl
          _ = x := by simp
      · intro c₁ _ c₂ _ h; exact (Prod.mk.inj h).1
      · intro ⟨c, d⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        have hxc : x⁻¹ * c = d := by
          rw [← hp.2, div_eq_mul_inv, mul_inv, inv_inv]
          calc c⁻¹ * d * c = (c⁻¹ * c) * d := by ac_rfl
            _ = d := by simp
        refine ⟨c, Finset.mem_filter.mpr ⟨hp.1.1, hxc ▸ hp.1.2⟩, Prod.ext rfl hxc⟩
    rw [Finset.sum_congr rfl h1]
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (C' ×ˢ D') (C' / D') (fun p => p.1 / p.2)
    have hfilt : (C' ×ˢ D').filter (fun p => p.1 / p.2 ∈ C' / D') = C' ×ˢ D' :=
      Finset.filter_true_of_mem fun ⟨c, d⟩ hp =>
        Finset.div_mem_div (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
    rw [hfilt, Finset.card_product] at hfib
    exact hfib
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image (C' / D') (fun x => #(fib x)) (hC'_ne.div hD'_ne)
  set A' : Finset Rˣ := fib x₀
  have hA'_sub : A' ⊆ A := (Finset.filter_subset _ _).trans (hC'sub.trans hC_sub)
  have hA'_ge : (#A : ℝ) / (2 ^ 20 * K ^ 12) ≤ (#A' : ℝ) := by
    have hsum_le : (#C' : ℝ) * (#D' : ℝ) ≤ (#(C' / D') : ℝ) * (#A' : ℝ) := by
      have h1 : #C' * #D' ≤ #(C' / D') * #A' := by
        rw [← hsum_fib]
        calc ∑ x ∈ C' / D', #(fib x) ≤ ∑ _x ∈ C' / D', #A' := Finset.sum_le_sum fun x hx => hx₀_max x hx
          _ = #(C' / D') * #A' := by simp
      exact_mod_cast h1
    have hprod_ge : (#A : ℝ) ^ 2 / (2 ^ 20 * K ^ 10) ≤ (#C' : ℝ) * (#D' : ℝ) := by
      calc (#A : ℝ) ^ 2 / (2 ^ 20 * K ^ 10)
          = ((#A : ℝ) / (2 ^ 11 * K ^ 5)) * ((#A : ℝ) / (2 ^ 9 * K ^ 5)) := by
            rw [div_mul_div_comm]; congr 1 <;> ring
        _ ≤ (#C' : ℝ) * (#D' : ℝ) :=
            mul_le_mul hC'_ge hD'_ge
              (div_nonneg hApos.le (mul_nonneg (by norm_num) (pow_nonneg hKpos.le 5)))
              (Nat.cast_nonneg _)
    have hle : (#A : ℝ) ^ 2 / (2 ^ 20 * K ^ 10) ≤ K ^ 2 * (#A : ℝ) * (#A' : ℝ) :=
      (hprod_ge.trans hsum_le).trans (mul_le_mul_of_nonneg_right hCD'_div_le (Nat.cast_nonneg _))
    have hmul : (K ^ 2 * (#A : ℝ)) * ((#A : ℝ) / (2 ^ 20 * K ^ 12)) ≤ (K ^ 2 * (#A : ℝ)) * (#A' : ℝ) := by
      have hl : (K ^ 2 * (#A : ℝ)) * ((#A : ℝ) / (2 ^ 20 * K ^ 12)) = (#A : ℝ) ^ 2 / (2 ^ 20 * K ^ 10) := by
        rw [mul_div_assoc', show K ^ 2 * (#A : ℝ) * (#A : ℝ) = K ^ 2 * (#A : ℝ) ^ 2 by ring,
            show (2 ^ 20 * K ^ 12 : ℝ) = K ^ 2 * (2 ^ 20 * K ^ 10) by ring,
            mul_div_mul_left _ _ (pow_ne_zero 2 hKpos.ne')]
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos (pow_pos hKpos 2) hApos)
  -- `A'_R * A'_R - A'_R * A'_R` maps injectively into `W` via multiplication by `x₀⁻¹`.
  have hA'_sq_le : (#((A'.image Units.val) * (A'.image Units.val) -
      (A'.image Units.val) * (A'.image Units.val)) : ℝ) ≤ (#W : ℝ) := by
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun z => (x₀⁻¹ : Rˣ).val * z) ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe] at hz ⊢
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_mul.mp hp₁
      obtain ⟨u₃, hu₃, u₄, hu₄, rfl⟩ := Finset.mem_mul.mp hp₂
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hu₂
      obtain ⟨a₃, ha₃, rfl⟩ := Finset.mem_image.mp hu₃
      obtain ⟨a₄, ha₄, rfl⟩ := Finset.mem_image.mp hu₄
      have ha1C : a₁ ∈ C' := (Finset.mem_filter.mp ha₁).1
      have ha2D : x₀⁻¹ * a₂ ∈ D' := (Finset.mem_filter.mp ha₂).2
      have ha3C : a₃ ∈ C' := (Finset.mem_filter.mp ha₃).1
      have ha4D : x₀⁻¹ * a₄ ∈ D' := (Finset.mem_filter.mp ha₄).2
      have heq : (x₀⁻¹ : Rˣ).val * (a₁.val * a₂.val - a₃.val * a₄.val) =
          a₁.val * (x₀⁻¹ * a₂ : Rˣ).val - a₃.val * (x₀⁻¹ * a₄ : Rˣ).val := by
        simp only [Units.val_mul]; ring
      rw [heq]
      exact Finset.sub_mem_sub
        (Finset.mul_mem_mul (Finset.mem_image_of_mem Units.val ha1C) (Finset.mem_image_of_mem Units.val ha2D))
        (Finset.mul_mem_mul (Finset.mem_image_of_mem Units.val ha3C) (Finset.mem_image_of_mem Units.val ha4D))
    · intro z₁ _ z₂ _ heq
      have h := congrArg (x₀.val * ·) heq
      simpa [← mul_assoc, ← Units.val_mul] using h
  refine ⟨A', hA'_sub, hA'_ge, ?_⟩
  have hA_le_A' : (#A : ℝ) ≤ 2 ^ 20 * K ^ 12 * (#A' : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hA'_ge
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 20) (pow_nonneg hKpos.le 12))
    rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 12 hKpos.ne'))] at hm
    linarith
  calc (#((A'.image Units.val) * (A'.image Units.val) -
          (A'.image Units.val) * (A'.image Units.val)) : ℝ)
      ≤ (#W : ℝ) := hA'_sq_le
    _ ≤ 2 ^ 136 * K ^ 238 * (#A : ℝ) := hW_card
    _ ≤ 2 ^ 136 * K ^ 238 * (2 ^ 20 * K ^ 12 * (#A' : ℝ)) :=
        mul_le_mul_of_nonneg_left hA_le_A' (mul_nonneg (by norm_num) (pow_nonneg hKpos.le 238))
    _ = 2 ^ 156 * K ^ 250 * (#A' : ℝ) := by ring

/-! ### Part 2: BKT Iterated Ring Covering & Polynomial Sumset Bound -/

private lemma card_smul_le {R : Type*} [CommRing R] [DecidableEq R] (a : R) (S : Finset R) :
    #(a • S) ≤ #S := Finset.card_image_le

private lemma smul_add_subset {R : Type*} [CommRing R] [DecidableEq R] (a : R) (X Y : Finset R) :
    a • (X + Y) ⊆ a • X + a • Y := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_smul_finset.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hu
  rw [smul_eq_mul, mul_add]
  exact Finset.add_mem_add (Finset.smul_mem_smul_finset hx) (Finset.smul_mem_smul_finset hy)

private lemma smul_sub_subset {R : Type*} [CommRing R] [DecidableEq R] (a : R) (X Y : Finset R) :
    a • (X - Y) ⊆ a • X - a • Y := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_smul_finset.mp hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hu
  rw [smul_eq_mul, mul_sub]
  exact Finset.sub_mem_sub (Finset.smul_mem_smul_finset hx) (Finset.smul_mem_smul_finset hy)

private lemma pow_subset_pow_of_one_mem {R : Type*} [CommRing R] [DecidableEq R]
    (B : Finset R) (h1 : (1 : R) ∈ B) {m n : ℕ} (hmn : m ≤ n) : B ^ m ⊆ B ^ n := by
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    intro x hx
    rw [pow_succ]
    simpa using Finset.mul_mem_mul (ih hx) h1

/-- **BKT Iterated Ring Covering Lemma** (in ANY `CommRing R`, zero-divisors allowed):
If `1 ∈ B` and `#(B * B - B * B) ≤ M * #B` (`M ≥ 1`), then for EVERY `k : ℕ`,
there is `Y ⊆ B ^ (k + 1)` with `#Y ≤ M ^ (4 * k ^ 2 + 12 * k)` and `B ^ (k + 1) ⊆ Y + (B - B)`. -/
theorem iterated_ring_pow_cover {R : Type*} [CommRing R] [DecidableEq R]
    (B : Finset R) (h1 : (1 : R) ∈ B) (M : ℝ) (hM : 1 ≤ M)
    (hB : (#(B * B - B * B) : ℝ) ≤ M * (#B : ℝ)) :
    ∀ k : ℕ, ∃ Y : Finset R, Y ⊆ B ^ (k + 1) ∧
      (#Y : ℝ) ≤ M ^ (4 * k ^ 2 + 12 * k) ∧
      B ^ (k + 1) ⊆ Y + (B - B) := by
  have hBne : B.Nonempty := ⟨1, h1⟩
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
  have hB_sub_BB : B ⊆ B * B := fun b hb => by simpa using Finset.mul_mem_mul hb h1
  have hSub_le : (#(B - B) : ℝ) ≤ M * (#B : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.sub_subset_sub hB_sub_BB hB_sub_BB))).trans hB
  -- Base covering `B * B ⊆ X₂ + (B - B)` with `#X₂ ≤ M`.
  have hBB_sub : (#(B * B + (-B)) : ℝ) ≤ M * (#(-B) : ℝ) := by
    have hneg : #(-B) = #B := Finset.card_neg B
    have heq : B * B + (-B) = B * B - B := (sub_eq_add_neg _ _).symm
    rw [heq, show (#(-B) : ℝ) = (#B : ℝ) by exact_mod_cast hneg]
    exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.sub_subset_sub Subset.rfl hB_sub_BB))).trans hB
  obtain ⟨X₂, _, hX₂_card, hX₂_cov'⟩ := Finset.ruzsa_covering_add hBne.neg hBB_sub
  have hX₂_cov : B * B ⊆ X₂ + (B - B) := by
    refine hX₂_cov'.trans ?_
    have : (-B) - (-B) = B - B := by
      ext z; simp only [Finset.mem_sub, Finset.mem_neg]
      constructor
      · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, h⟩
        exact ⟨v, hv, u, hu, by linear_combination h⟩
      · rintro ⟨a, ha, b, hb, h⟩
        exact ⟨-b, ⟨b, hb, rfl⟩, -a, ⟨a, ha, rfl⟩, by linear_combination h⟩
    rw [this]
  -- Covering `(B - B) + (B - B) ⊆ W₂ + (B - B)` (`#W₂ ≤ M^5`) and 3-fold `W₃` (`#W₃ ≤ M^7`).
  have h2BB_card : (#((B - B) + (B - B) + B) : ℝ) ≤ M ^ 5 * (#B : ℝ) := by
    have hsub : (B - B) + (B - B) + B ⊆ 3 • B - 2 • B := by
      intro z hz
      obtain ⟨u, hu, b₅, hb₅, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hu
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.mp hu₁
      obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := Finset.mem_sub.mp hu₂
      have h3 : 3 • B = B + B + B := by rw [add_nsmul B 2 1, two_nsmul, one_nsmul]
      have h2 : 2 • B = B + B := two_nsmul B
      rw [h3, h2]
      exact Finset.mem_sub.mpr ⟨b₁ + b₃ + b₅,
        Finset.add_mem_add (Finset.add_mem_add hb₁ hb₃) hb₅,
        b₂ + b₄, Finset.add_mem_add hb₂ hb₄, by ring⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (by simpa using card_nsmul_sub_nsmul_le_of_sub B hBne M hSub_le 3 2)
  obtain ⟨W₂, _, hW₂_card, hW₂_cov⟩ := Finset.ruzsa_covering_add hBne h2BB_card
  have h3BB_card : (#((B - B) + (B - B) + (B - B) + B) : ℝ) ≤ M ^ 7 * (#B : ℝ) := by
    have hsub : (B - B) + (B - B) + (B - B) + B ⊆ 4 • B - 3 • B := by
      intro z hz
      obtain ⟨u, hu, b₇, hb₇, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨v, hv, u₃, hu₃, rfl⟩ := Finset.mem_add.mp hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hv
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.mp hu₁
      obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := Finset.mem_sub.mp hu₂
      obtain ⟨b₅, hb₅, b₆, hb₆, rfl⟩ := Finset.mem_sub.mp hu₃
      have h4 : 4 • B = B + B + B + B := by
        rw [add_nsmul B 3 1, add_nsmul B 2 1, two_nsmul, one_nsmul]
      have h3 : 3 • B = B + B + B := by rw [add_nsmul B 2 1, two_nsmul, one_nsmul]
      rw [h4, h3]
      exact Finset.mem_sub.mpr ⟨b₁ + b₃ + b₅ + b₇,
        Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add hb₁ hb₃) hb₅) hb₇,
        b₂ + b₄ + b₆, Finset.add_mem_add (Finset.add_mem_add hb₂ hb₄) hb₆, by ring⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (by simpa using card_nsmul_sub_nsmul_le_of_sub B hBne M hSub_le 4 3)
  obtain ⟨W₃, _, hW₃_card, hW₃_cov⟩ := Finset.ruzsa_covering_add hBne h3BB_card
  -- Claim (H1 k): every `y ∈ B^(k+1)` satisfies `y • B ⊆ Z + (B - B)` with `#Z ≤ M^(7*k+1)`.
  have hH1 : ∀ k : ℕ, ∀ y ∈ B ^ (k + 1), ∃ Z : Finset R,
      (#Z : ℝ) ≤ M ^ (7 * k + 1) ∧ y • B ⊆ Z + (B - B) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [pow_one] at hy
      refine ⟨X₂, by simpa using hX₂_card, ?_⟩
      intro z hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hz
      exact hX₂_cov (Finset.mul_mem_mul hy hb)
    | succ k ih =>
      intro y hy
      rw [pow_succ] at hy
      obtain ⟨y', hy', a, ha, rfl⟩ := Finset.mem_mul.mp hy
      obtain ⟨Z', hZ'_card, hZ'_cov⟩ := ih y' hy'
      let Z := a • Z' + X₂ - X₂ + W₂
      refine ⟨Z, ?_, ?_⟩
      · have hcard : #Z ≤ #Z' * #X₂ * #X₂ * #W₂ := by
          calc #Z ≤ #(a • Z' + X₂ - X₂) * #W₂ := Finset.card_add_le
            _ ≤ (#(a • Z' + X₂) * #X₂) * #W₂ := Nat.mul_le_mul_right _ Finset.card_sub_le
            _ ≤ ((#(a • Z') * #X₂) * #X₂) * #W₂ :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Finset.card_add_le)
            _ ≤ ((#Z' * #X₂) * #X₂) * #W₂ :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_smul_le a Z')))
        have hcardR : (#Z : ℝ) ≤ (#Z' : ℝ) * (#X₂ : ℝ) * (#X₂ : ℝ) * (#W₂ : ℝ) := by exact_mod_cast hcard
        calc (#Z : ℝ) ≤ (#Z' : ℝ) * (#X₂ : ℝ) * (#X₂ : ℝ) * (#W₂ : ℝ) := hcardR
          _ ≤ M ^ (7 * k + 1) * M * M * M ^ 5 := by
              have h1 := mul_le_mul hZ'_card hX₂_card (Nat.cast_nonneg _) (pow_nonneg hMpos.le _)
              have h2 := mul_le_mul h1 hX₂_card (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hMpos.le _) hMpos.le)
              exact mul_le_mul h2 hW₂_card (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg hMpos.le _) hMpos.le) hMpos.le)
          _ = M ^ (7 * (k + 1) + 1) := by ring
      · intro z hz
        obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hz
        have hy'b : y' * b ∈ Z' + (B - B) := hZ'_cov (Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩)
        obtain ⟨z', hz', d, hd, hyeq⟩ := Finset.mem_add.mp hy'b
        obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.mp hd
        obtain ⟨x₁, hx₁, d₁, hd₁, hx1eq⟩ := Finset.mem_add.mp (hX₂_cov (Finset.mul_mem_mul ha hb₁))
        obtain ⟨x₂, hx₂, d₂, hd₂, hx2eq⟩ := Finset.mem_add.mp (hX₂_cov (Finset.mul_mem_mul ha hb₂))
        have hd2_neg : -d₂ ∈ B - B := by
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hd₂
          exact Finset.mem_sub.mpr ⟨v, hv, u, hu, by ring⟩
        have hdd : d₁ + (-d₂) ∈ W₂ + (B - B) := hW₂_cov (Finset.add_mem_add hd₁ hd2_neg)
        obtain ⟨w, hw, d₃, hd₃, hweq⟩ := Finset.mem_add.mp hdd
        have hval : (y' * a) • b = (a • z' + x₁ - x₂ + w) + d₃ := by
          simp only [smul_eq_mul]
          calc y' * a * b = a * (y' * b) := by ring
            _ = a * (z' + (b₁ - b₂)) := by rw [← hyeq]
            _ = a * z' + a * b₁ - a * b₂ := by ring
            _ = a * z' + (x₁ + d₁) - (x₂ + d₂) := by rw [← hx1eq, ← hx2eq]
            _ = (a * z' + x₁ - x₂) + (d₁ + (-d₂)) := by ring
            _ = (a * z' + x₁ - x₂) + (w + d₃) := by rw [← hweq]
            _ = (a * z' + x₁ - x₂ + w) + d₃ := by ring
        rw [hval]
        exact Finset.add_mem_add
          (Finset.add_mem_add (Finset.sub_mem_sub (Finset.add_mem_add (Finset.smul_mem_smul_finset hz') hx₁) hx₂) hw)
          hd₃
  -- Claim (H2 k): induction on `k` using `hH1` and `Finset.ruzsa_covering_add`.
  intro k
  induction k with
  | zero =>
    refine ⟨{1}, Finset.singleton_subset_iff.mpr (by simpa using h1), by simp, ?_⟩
    intro b hb
    rw [pow_one] at hb
    exact Finset.mem_add.mpr ⟨1, Finset.mem_singleton_self 1, b - 1, Finset.sub_mem_sub hb h1, by ring⟩
  | succ k ih =>
    obtain ⟨Y, hY_sub, hY_card, hY_cov⟩ := ih
    choose Z hZ_card hZ_cov using fun (y : R) (hy : y ∈ Y) => hH1 k y (hY_sub hy)
    let U₀ : Finset R := Y.biUnion fun y => if hy : y ∈ Y then Z y hy else ∅
    let U : Finset R := U₀ + X₂ - X₂ + W₃
    have hU₀_card : (#U₀ : ℝ) ≤ (#Y : ℝ) * M ^ (7 * k + 1) := by
      have h1 : #U₀ ≤ ∑ y ∈ Y, (if hy : y ∈ Y then Z y hy else ∅).card := Finset.card_biUnion_le
      have h1R : (#U₀ : ℝ) ≤ ∑ y ∈ Y, ((if hy : y ∈ Y then Z y hy else ∅).card : ℝ) := by exact_mod_cast h1
      calc (#U₀ : ℝ) ≤ ∑ y ∈ Y, ((if hy : y ∈ Y then Z y hy else ∅).card : ℝ) := h1R
        _ ≤ ∑ _y ∈ Y, M ^ (7 * k + 1) := Finset.sum_le_sum fun y hy => by
            simpa only [hy, dif_pos] using hZ_card y hy
        _ = (#Y : ℝ) * M ^ (7 * k + 1) := by simp
    have hU_card : (#U : ℝ) ≤ (#Y : ℝ) * M ^ (7 * k + 10) := by
      have hcard : #U ≤ #U₀ * #X₂ * #X₂ * #W₃ := by
        calc #U ≤ #(U₀ + X₂ - X₂) * #W₃ := Finset.card_add_le
          _ ≤ (#(U₀ + X₂) * #X₂) * #W₃ := Nat.mul_le_mul_right _ Finset.card_sub_le
          _ ≤ ((#U₀ * #X₂) * #X₂) * #W₃ :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Finset.card_add_le)
      have hcardR : (#U : ℝ) ≤ (#U₀ : ℝ) * (#X₂ : ℝ) * (#X₂ : ℝ) * (#W₃ : ℝ) := by exact_mod_cast hcard
      calc (#U : ℝ) ≤ (#U₀ : ℝ) * (#X₂ : ℝ) * (#X₂ : ℝ) * (#W₃ : ℝ) := hcardR
        _ ≤ ((#Y : ℝ) * M ^ (7 * k + 1)) * M * M * M ^ 7 := by
            have h1 := mul_le_mul hU₀_card hX₂_card (Nat.cast_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hMpos.le _))
            have h2 := mul_le_mul h1 hX₂_card (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hMpos.le _)) hMpos.le)
            exact mul_le_mul h2 hW₃_card (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hMpos.le _)) hMpos.le) hMpos.le)
        _ = (#Y : ℝ) * M ^ (7 * k + 10) := by ring
    have hcov_U : B ^ (k + 2) ⊆ U + (B - B) := by
      intro z hz
      rw [pow_succ] at hz
      obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨y, hy, d, hd, hueq⟩ := Finset.mem_add.mp (hY_cov hu)
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.mp hd
      obtain ⟨z₀, hz₀, d₀, hd₀, hzeq⟩ := Finset.mem_add.mp
        (hZ_cov y hy (Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩))
      rw [smul_eq_mul] at hzeq
      obtain ⟨x₁, hx₁, d₁, hd₁, hx1eq⟩ := Finset.mem_add.mp (hX₂_cov (Finset.mul_mem_mul hb₁ hb))
      obtain ⟨x₂, hx₂, d₂, hd₂, hx2eq⟩ := Finset.mem_add.mp (hX₂_cov (Finset.mul_mem_mul hb₂ hb))
      have hd2_neg : -d₂ ∈ B - B := by
        obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_sub.mp hd₂
        exact Finset.mem_sub.mpr ⟨q, hq, p, hp, by ring⟩
      have hddd : d₀ + d₁ + (-d₂) ∈ W₃ + (B - B) :=
        hW₃_cov (Finset.add_mem_add (Finset.add_mem_add hd₀ hd₁) hd2_neg)
      obtain ⟨w, hw, d₃, hd₃, hweq⟩ := Finset.mem_add.mp hddd
      have hz₀_mem : z₀ ∈ U₀ := Finset.mem_biUnion.mpr ⟨y, hy, by simpa only [hy, dif_pos] using hz₀⟩
      have hval : u * b = (z₀ + x₁ - x₂ + w) + d₃ := by
        calc u * b = (y + (b₁ - b₂)) * b := by rw [← hueq]
          _ = y * b + b₁ * b - b₂ * b := by ring
          _ = (z₀ + d₀) + (x₁ + d₁) - (x₂ + d₂) := by rw [← hzeq, ← hx1eq, ← hx2eq]
          _ = (z₀ + x₁ - x₂) + (d₀ + d₁ + (-d₂)) := by ring
          _ = (z₀ + x₁ - x₂) + (w + d₃) := by rw [← hweq]
          _ = (z₀ + x₁ - x₂ + w) + d₃ := by ring
      rw [hval]
      exact Finset.add_mem_add
        (Finset.add_mem_add (Finset.sub_mem_sub (Finset.add_mem_add hz₀_mem hx₁) hx₂) hw) hd₃
    -- Apply `Finset.ruzsa_covering_add` to `B^(k+2)` and `B` to get `Y' ⊆ B^(k+2)`!
    have hBk2_add : (#(B ^ (k + 2) + B) : ℝ) ≤ M ^ (4 * (k + 1) ^ 2 + 12 * (k + 1)) * (#B : ℝ) := by
      have hsub : B ^ (k + 2) + B ⊆ U + (2 • B - 1 • B) := by
        intro z hz
        obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_add.mp hz
        obtain ⟨u, hu, d, hd, rfl⟩ := Finset.mem_add.mp (hcov_U hx)
        obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.mp hd
        have : u + (b₁ - b₂) + b = u + ((b₁ + b) - b₂) := by ring
        rw [this]
        exact Finset.add_mem_add hu
          (Finset.sub_mem_sub (by rw [two_nsmul]; exact Finset.add_mem_add hb₁ hb) (by simpa using hb₂))
      have h2B1 : (#(2 • B - 1 • B) : ℝ) ≤ M ^ 3 * (#B : ℝ) := by
        simpa using card_nsmul_sub_nsmul_le_of_sub B hBne M hSub_le 2 1
      have hcard : (#(B ^ (k + 2) + B) : ℝ) ≤ (#U : ℝ) * (#(2 • B - 1 • B) : ℝ) := by
        have h1 : #(B ^ (k + 2) + B) ≤ #U * #(2 • B - 1 • B) :=
          (Finset.card_le_card hsub).trans Finset.card_add_le
        exact_mod_cast h1
      have hexp : 4 * k ^ 2 + 12 * k + (7 * k + 10) + 3 ≤ 4 * (k + 1) ^ 2 + 12 * (k + 1) := by
        nlinarith
      calc (#(B ^ (k + 2) + B) : ℝ)
          ≤ (#U : ℝ) * (#(2 • B - 1 • B) : ℝ) := hcard
        _ ≤ ((#Y : ℝ) * M ^ (7 * k + 10)) * (M ^ 3 * (#B : ℝ)) :=
            mul_le_mul hU_card h2B1 (Nat.cast_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hMpos.le _))
        _ ≤ ((M ^ (4 * k ^ 2 + 12 * k)) * M ^ (7 * k + 10)) * (M ^ 3 * (#B : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hY_card (pow_nonneg hMpos.le _))
              (mul_nonneg (pow_nonneg hMpos.le 3) (Nat.cast_nonneg _))
        _ = M ^ (4 * k ^ 2 + 12 * k + (7 * k + 10) + 3) * (#B : ℝ) := by
            rw [← mul_assoc, ← pow_add, ← pow_add]
        _ ≤ M ^ (4 * (k + 1) ^ 2 + 12 * (k + 1)) * (#B : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hexp) (Nat.cast_nonneg _)
    obtain ⟨Y', hY'_sub, hY'_card, hY'_cov⟩ := Finset.ruzsa_covering_add hBne hBk2_add
    exact ⟨Y', hY'_sub, hY'_card, hY'_cov⟩

/-- **Combined polynomial sum-difference bound**: for any `B : Finset R` with `1 ∈ B` and
`#(B * B - B * B) ≤ M * #B` (`M ≥ 1`), and any `k, r : ℕ`, let `V := B ^ (k + 1) ∪ -(B ^ (k + 1))`.
Then `#(r • V) ≤ (2 * M ^ (4 * k ^ 2 + 12 * k + 3)) ^ r * #B`, and every `B ^ j` (`1 ≤ j ≤ k + 1`)
is contained in `V`. -/
theorem iterated_ring_poly_bound {R : Type*} [CommRing R] [DecidableEq R]
    (B : Finset R) (h1 : (1 : R) ∈ B) (M : ℝ) (hM : 1 ≤ M)
    (hB : (#(B * B - B * B) : ℝ) ≤ M * (#B : ℝ)) (k r : ℕ) :
    (#(r • (B ^ (k + 1) ∪ -(B ^ (k + 1)))) : ℝ) ≤
      (2 * M ^ (4 * k ^ 2 + 12 * k + 3)) ^ r * (#B : ℝ) := by
  have hBne : B.Nonempty := ⟨1, h1⟩
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
  have hB_sub_BB : B ⊆ B * B := fun b hb => by simpa using Finset.mul_mem_mul hb h1
  have hSub_le : (#(B - B) : ℝ) ≤ M * (#B : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.sub_subset_sub hB_sub_BB hB_sub_BB))).trans hB
  obtain ⟨Y, _, hY_card, hY_cov⟩ := iterated_ring_pow_cover B h1 M hM hB k
  set V : Finset R := B ^ (k + 1) ∪ -(B ^ (k + 1))
  have h2B1 : (#(2 • B - 1 • B) : ℝ) ≤ M ^ 3 * (#B : ℝ) := by
    simpa using card_nsmul_sub_nsmul_le_of_sub B hBne M hSub_le 2 1
  have hBV_pos : (#(B + B ^ (k + 1)) : ℝ) ≤ M ^ (4 * k ^ 2 + 12 * k + 3) * (#B : ℝ) := by
    have hsub : B + B ^ (k + 1) ⊆ Y + (2 • B - 1 • B) := by
      intro z hz
      obtain ⟨b, hb, x, hx, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨y, hy, d, hd, rfl⟩ := Finset.mem_add.mp (hY_cov hx)
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.mp hd
      have : b + (y + (b₁ - b₂)) = y + ((b + b₁) - b₂) := by ring
      rw [this]
      exact Finset.add_mem_add hy
        (Finset.sub_mem_sub (by rw [two_nsmul]; exact Finset.add_mem_add hb hb₁) (by simpa using hb₂))
    have hcard : (#(B + B ^ (k + 1)) : ℝ) ≤ (#Y : ℝ) * (#(2 • B - 1 • B) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_add_le
    calc (#(B + B ^ (k + 1)) : ℝ)
        ≤ (#Y : ℝ) * (#(2 • B - 1 • B) : ℝ) := hcard
      _ ≤ M ^ (4 * k ^ 2 + 12 * k) * (M ^ 3 * (#B : ℝ)) :=
          mul_le_mul hY_card h2B1 (Nat.cast_nonneg _) (pow_nonneg hMpos.le _)
      _ = M ^ (4 * k ^ 2 + 12 * k + 3) * (#B : ℝ) := by rw [← mul_assoc, ← pow_add]
  have hBV_neg : (#(B + -(B ^ (k + 1))) : ℝ) ≤ M ^ (4 * k ^ 2 + 12 * k + 3) * (#B : ℝ) := by
    have hsub : B + -(B ^ (k + 1)) ⊆ (-Y) + (2 • B - 1 • B) := by
      intro z hz
      obtain ⟨b, hb, nx, hnx, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_neg.mp hnx
      obtain ⟨y, hy, d, hd, hyeq⟩ := Finset.mem_add.mp (hY_cov hx)
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.mp hd
      rw [← hyeq]
      have : b + -(y + (b₁ - b₂)) = (-y) + ((b + b₂) - b₁) := by ring
      rw [this]
      exact Finset.add_mem_add (Finset.mem_neg.mpr ⟨y, hy, rfl⟩)
        (Finset.sub_mem_sub (by rw [two_nsmul]; exact Finset.add_mem_add hb hb₂) (by simpa using hb₁))
    have hcard : (#(B + -(B ^ (k + 1))) : ℝ) ≤ (#(-Y) : ℝ) * (#(2 • B - 1 • B) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_add_le
    rw [show (#(-Y) : ℝ) = (#Y : ℝ) by exact_mod_cast Finset.card_neg Y] at hcard
    calc (#(B + -(B ^ (k + 1))) : ℝ)
        ≤ (#Y : ℝ) * (#(2 • B - 1 • B) : ℝ) := hcard
      _ ≤ M ^ (4 * k ^ 2 + 12 * k) * (M ^ 3 * (#B : ℝ)) :=
          mul_le_mul hY_card h2B1 (Nat.cast_nonneg _) (pow_nonneg hMpos.le _)
      _ = M ^ (4 * k ^ 2 + 12 * k + 3) * (#B : ℝ) := by rw [← mul_assoc, ← pow_add]
  have hBV_le : (#(B + V) : ℝ) ≤ (2 * M ^ (4 * k ^ 2 + 12 * k + 3)) * (#B : ℝ) := by
    have hsub : B + V ⊆ (B + B ^ (k + 1)) ∪ (B + -(B ^ (k + 1))) := by
      intro z hz
      obtain ⟨b, hb, v, hv, rfl⟩ := Finset.mem_add.mp hz
      rcases Finset.mem_union.mp hv with h1' | h2'
      · exact Finset.mem_union_left _ (Finset.add_mem_add hb h1')
      · exact Finset.mem_union_right _ (Finset.add_mem_add hb h2')
    have hcard : (#(B + V) : ℝ) ≤ (#(B + B ^ (k + 1)) : ℝ) + (#(B + -(B ^ (k + 1))) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_add hBne V r
  have hprR : (#(r • V) : ℝ) ≤ ((#(B + V) : ℝ) / (#B : ℝ)) ^ r * (#B : ℝ) := by
    have hq := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div] using hq
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hdiv : (#(B + V) : ℝ) / (#B : ℝ) ≤ 2 * M ^ (4 * k ^ 2 + 12 * k + 3) :=
    (div_le_iff₀ hBpos).mpr hBV_le
  exact hprR.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hBpos.le) hdiv r) hBpos.le)

/-- Convenience helper: `1 ∈ B` implies `B ^ j ⊆ B ^ (k + 1) ∪ -(B ^ (k + 1))` for all `j ≤ k + 1`. -/
lemma pow_subset_union_neg {R : Type*} [CommRing R] [DecidableEq R]
    (B : Finset R) (h1 : (1 : R) ∈ B) {j k : ℕ} (hjk : j ≤ k + 1) :
    B ^ j ⊆ B ^ (k + 1) ∪ -(B ^ (k + 1)) :=
  (pow_subset_pow_of_one_mem B h1 hjk).trans Finset.subset_union_left

end LeafDKatzTao


end Mod_LeafD_CZ14_KatzTao

section Mod_LeafD_CZ14_SumProd

open scoped BigOperators Pointwise
open Polynomial Finset LeafDAS

namespace LeafDCZ14

/- ### Part 1: Frobenius Characterization of `ASField p →+* ASField p` -/

lemma asField_charP (p : ℕ) [Fact p.Prime] : CharP (ASField p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (ASField p)).injective p

lemma asTheta_pow_p_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (asTheta p) ^ (p ^ k) = asTheta p + (k : ASField p) := by
  have : CharP (ASField p) p := asField_charP p
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, asTheta_pow_p]
    have hchar : ((k : ASField p) ^ p) = (k : ASField p) := by
      have h1 : ((k : ZMod p) ^ p) = (k : ZMod p) := ZMod.pow_card (k : ZMod p)
      have h2 := congrArg (algebraMap (ZMod p) (ASField p)) h1
      simpa only [map_pow, map_natCast] using h2
    rw [hchar]
    push_cast
    ring

lemma asField_pow_p_pow_add (p : ℕ) [Fact p.Prime] (k : ℕ) (x y : ASField p) :
    (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  have : CharP (ASField p) p := asField_charP p
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

lemma asField_pow_p_pow_sub (p : ℕ) [Fact p.Prime] (k : ℕ) (x y : ASField p) :
    (x - y) ^ (p ^ k) = x ^ (p ^ k) - y ^ (p ^ k) := by
  have h := asField_pow_p_pow_add p k (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma asField_pow_p_pow_sum {ι : Type*} (p : ℕ) [Fact p.Prime] (k : ℕ)
    (s : Finset ι) (f : ι → ASField p) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
    simp [zero_pow hpos.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, asField_pow_p_pow_add, ih, Finset.sum_insert ha]

lemma asField_pow_card (p : ℕ) [Fact p.Prime] (x : ASField p) :
    x ^ (p ^ p) = x := by
  rw [← card_asField p]
  exact FiniteField.pow_card x

lemma asField_zmod_pow_p_pow (p : ℕ) [Fact p.Prime] (k : ℕ) (c : ZMod p) :
    (algebraMap (ZMod p) (ASField p) c) ^ (p ^ k) = algebraMap (ZMod p) (ASField p) c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, ← map_pow, ZMod.pow_card]

/-- Every ring endomorphism `τ : ASField p →+* ASField p` is a Frobenius power `x ↦ x ^ (p ^ r)`
for some `r < p`. -/
theorem asField_ringHom_eq_frob (p : ℕ) [Fact p.Prime] (τ : ASField p →+* ASField p) :
    ∃ r : Fin p, ∀ x : ASField p, τ x = x ^ (p ^ r.val) := by
  have : CharP (ASField p) p := asField_charP p
  have hp : p.Prime := Fact.out
  set θ : ASField p := asTheta p
  set δ : ASField p := τ θ - θ
  have hδ_pow : δ ^ p = δ := by
    have h1 : (δ + θ) ^ p = δ ^ p + θ ^ p := add_pow_char δ θ p
    have h2 : δ + θ = τ θ := sub_add_cancel _ _
    have h3 : (τ θ) ^ p = τ θ + 1 := by
      rw [← map_pow, asTheta_pow_p, map_add, map_one]
    rw [h2, h3, asTheta_pow_p] at h1
    linear_combination -h1
  set P : (ASField p)[X] := X ^ p - X
  have hP_deg : P.natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow p
    · rw [natDegree_X_pow, natDegree_X]; exact hp.one_lt
  have hP_ne0 : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hP_deg; exact absurd hP_deg.symm hp.ne_zero
  set S : Finset (ASField p) := Finset.univ.image (algebraMap (ZMod p) (ASField p))
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro u hu
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hS_card : #S = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) (ASField p)).injective,
        Finset.card_univ, ZMod.card]
  have hR_card : #P.roots.toFinset ≤ p := by
    calc #P.roots.toFinset ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p := hP_deg
  have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hδ_mem : δ ∈ S := by
    rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X, hδ_pow, sub_self]
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hδ_mem
  refine ⟨⟨c.val, ZMod.val_lt c⟩, fun x => ?_⟩
  have hτθ : τ θ = θ ^ (p ^ c.val) := by
    rw [asTheta_pow_p_pow]
    have hc' : algebraMap (ZMod p) (ASField p) c = (c.val : ASField p) := by
      rw [← map_natCast (algebraMap (ZMod p) (ASField p)), ZMod.natCast_zmod_val]
    rw [hc'] at hc
    linear_combination -hc
  rw [← asOfNat_asToNat p x]
  unfold asOfNat
  rw [map_sum, asField_pow_p_pow_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hτθ, mul_pow, asField_zmod_pow_p_pow]
  have hnat : τ (algebraMap (ZMod p) (ASField p) (asDigit p (asToNat p x) i : ZMod p)) =
      algebraMap (ZMod p) (ASField p) (asDigit p (asToNat p x) i : ZMod p) := by
    simp only [map_natCast]
  rw [hnat, ← pow_mul, ← pow_mul, mul_comm i (p ^ c.val)]

/- ### Part 2: Structure of `S₀ ⊆ F⁴` with `|S₀| = |S₀ + S₀| = |S₀ * S₀| = q²` -/

abbrev R4 (p : ℕ) [Fact p.Prime] := ASField p × ASField p × ASField p × ASField p

def π₁₂ {F : Type*} (x : F × F × F × F) : F × F := (x.1, x.2.1)
def π₃₄ {F : Type*} (x : F × F × F × F) : F × F := (x.2.2.1, x.2.2.2)

/-- If `S₀ ⊆ (ASField p)^4` has full projections onto coords `(1,2)` and `(3,4)` and
`#S₀ = #(S₀ + S₀) = #(S₀ * S₀) = q^2`, then `S₀` is the graph of either
`(x, y) ↦ (c₁ x^(p^r), c₂ y^(p^s))` or `(x, y) ↦ (c₂ y^(p^s), c₁ x^(p^r))`
for some `c₁, c₂ ≠ 0` and `r, s : Fin p`. -/
theorem graph_of_closed_S0 (p : ℕ) [Fact p.Prime]
    (S₀ : Finset (R4 p))
    (h12 : S₀.image π₁₂ = Finset.univ)
    (h34 : S₀.image π₃₄ = Finset.univ)
    (hS0 : #S₀ = (p ^ p) ^ 2)
    (hAdd : #(S₀ + S₀) = (p ^ p) ^ 2)
    (hMul : #(S₀ * S₀) = (p ^ p) ^ 2) :
    (∃ c₁ c₂ : ASField p, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ∃ r s : Fin p,
      ∀ x ∈ S₀, x.2.2.1 = c₁ * x.1 ^ (p ^ r.val) ∧ x.2.2.2 = c₂ * x.2.1 ^ (p ^ s.val)) ∨
    (∃ c₁ c₂ : ASField p, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ∃ r s : Fin p,
      ∀ x ∈ S₀, x.2.2.1 = c₂ * x.2.1 ^ (p ^ s.val) ∧ x.2.2.2 = c₁ * x.1 ^ (p ^ r.val)) := by
  have hcardF2 : Fintype.card (ASField p × ASField p) = (p ^ p) ^ 2 := by
    rw [Fintype.card_prod, card_asField p, sq]
  have hπ12_add : ∀ x y : R4 p, π₁₂ (x + y) = π₁₂ x + π₁₂ y := fun _ _ => rfl
  have hπ34_add : ∀ x y : R4 p, π₃₄ (x + y) = π₃₄ x + π₃₄ y := fun _ _ => rfl
  have hπ12_mul : ∀ x y : R4 p, π₁₂ (x * y) = π₁₂ x * π₁₂ y := fun _ _ => rfl
  have hπ34_mul : ∀ x y : R4 p, π₃₄ (x * y) = π₃₄ x * π₃₄ y := fun _ _ => rfl
  have hinj_S0 : Set.InjOn π₁₂ (S₀ : Set (R4 p)) := by
    have hcard_eq : #(S₀.image π₁₂) = #S₀ := by
      rw [h12, Finset.card_univ, hcardF2, hS0]
    exact Finset.injOn_of_card_image_eq hcard_eq
  have hex : ∀ u : ASField p × ASField p, ∃ x ∈ S₀, π₁₂ x = u := fun u =>
    Finset.mem_image.mp (h12.symm ▸ Finset.mem_univ u)
  choose lift hlift_mem hlift_12 using hex
  let φ : ASField p × ASField p → ASField p × ASField p := fun u => π₃₄ (lift u)
  have hS0_eq : ∀ x ∈ S₀, π₃₄ x = φ (π₁₂ x) := by
    intro x hx
    have heq : x = lift (π₁₂ x) := hinj_S0 hx (hlift_mem (π₁₂ x)) (hlift_12 (π₁₂ x)).symm
    exact congrArg π₃₄ heq
  have hφ_surj : Function.Surjective φ := by
    intro v
    obtain ⟨x, hx, hv⟩ := Finset.mem_image.mp (h34.symm ▸ Finset.mem_univ v)
    exact ⟨π₁₂ x, (hS0_eq x hx).symm.trans hv⟩
  have hφ_inj : Function.Injective φ := Finite.injective_iff_surjective.mpr hφ_surj
  have hinj_Add : Set.InjOn π₁₂ ((S₀ + S₀ : Finset (R4 p)) : Set (R4 p)) := by
    have himg : (S₀ + S₀).image π₁₂ = Finset.univ := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      refine ⟨lift u + lift 0, Finset.add_mem_add (hlift_mem u) (hlift_mem 0), ?_⟩
      rw [hπ12_add, hlift_12, hlift_12, add_zero]
    exact Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_univ, hcardF2, hAdd])
  have hinj_Mul : Set.InjOn π₁₂ ((S₀ * S₀ : Finset (R4 p)) : Set (R4 p)) := by
    have himg : (S₀ * S₀).image π₁₂ = Finset.univ := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      refine ⟨lift u * lift 1, Finset.mul_mem_mul (hlift_mem u) (hlift_mem 1), ?_⟩
      rw [hπ12_mul, hlift_12, hlift_12, mul_one]
    exact Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_univ, hcardF2, hMul])
  have hφ_add_eq : ∀ u v u' v' : ASField p × ASField p, u + v = u' + v' → φ u + φ v = φ u' + φ v' := by
    intro u v u' v' huv
    have h1 := hinj_Add (Finset.add_mem_add (hlift_mem u) (hlift_mem v))
      (Finset.add_mem_add (hlift_mem u') (hlift_mem v'))
      (by rw [hπ12_add, hπ12_add, hlift_12, hlift_12, hlift_12, hlift_12, huv])
    have h2 := congrArg π₃₄ h1
    simpa only [hπ34_add, φ] using h2
  have hφ_mul_eq : ∀ u v u' v' : ASField p × ASField p, u * v = u' * v' → φ u * φ v = φ u' * φ v' := by
    intro u v u' v' huv
    have h1 := hinj_Mul (Finset.mul_mem_mul (hlift_mem u) (hlift_mem v))
      (Finset.mul_mem_mul (hlift_mem u') (hlift_mem v'))
      (by rw [hπ12_mul, hπ12_mul, hlift_12, hlift_12, hlift_12, hlift_12, huv])
    have h2 := congrArg π₃₄ h1
    simpa only [hπ34_mul, φ] using h2
  have hφ0 : φ (0, 0) = (0, 0) := by
    obtain ⟨w, hw⟩ := hφ_surj (0, 0)
    have h1 := hφ_mul_eq (0, 0) (0, 0) (0, 0) w (Prod.ext (by simp) (by simp))
    rw [hw] at h1
    have hc1 : (φ (0, 0)).1 * (φ (0, 0)).1 = 0 := by simpa using congrArg Prod.fst h1
    have hc2 : (φ (0, 0)).2 * (φ (0, 0)).2 = 0 := by simpa using congrArg Prod.snd h1
    exact Prod.ext (mul_self_eq_zero.mp hc1) (mul_self_eq_zero.mp hc2)
  have hφ_add : ∀ u v : ASField p × ASField p, φ (u + v) = φ u + φ v := by
    intro u v
    have h1 := hφ_add_eq (u + v) (0, 0) u v (Prod.ext (add_zero _) (add_zero _))
    rw [hφ0] at h1
    exact (Prod.ext (add_zero _) (add_zero _)).symm.trans h1
  have horth : ∀ x y : ASField p, φ (x, 0) * φ (0, y) = (0, 0) := fun x y => by
    have h1 := hφ_mul_eq (x, 0) (0, y) (0, 0) (0, 0) (Prod.ext (by simp) (by simp))
    rw [hφ0] at h1
    exact h1.trans (Prod.ext (mul_zero _) (mul_zero _))
  have hsplit1 : (∀ x : ASField p, (φ (x, 0)).1 = 0) ∨ (∀ y : ASField p, (φ (0, y)).1 = 0) := by
    by_contra h
    push Not at h
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
    exact mul_ne_zero hx hy (by simpa using congrArg Prod.fst (horth x y))
  have hsplit2 : (∀ x : ASField p, (φ (x, 0)).2 = 0) ∨ (∀ y : ASField p, (φ (0, y)).2 = 0) := by
    by_contra h
    push Not at h
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
    exact mul_ne_zero hx hy (by simpa using congrArg Prod.snd (horth x y))
  have hmk_frob : ∀ (σ : ASField p → ASField p),
      (∀ x y, σ (x + y) = σ x + σ y) →
      (∀ x y, σ x * σ y = σ (x * y) * σ 1) →
      Function.Injective σ →
      ∃ c : ASField p, c ≠ 0 ∧ ∃ r : Fin p, ∀ x : ASField p, σ x = c * x ^ (p ^ r.val) := by
    intro σ hadd hmul hinj
    have hσ0 : σ 0 = 0 := by
      have := hadd 0 0; rw [add_zero] at this; linear_combination -this
    have hc : σ 1 ≠ 0 := fun h0 => one_ne_zero (hinj (h0.trans hσ0.symm))
    let τ : ASField p →+* ASField p :=
      { toFun := fun x => (σ 1)⁻¹ * σ x
        map_one' := inv_mul_cancel₀ hc
        map_mul' := fun x y => by
          have hm := hmul x y
          calc (σ 1)⁻¹ * σ (x * y)
              = (σ 1)⁻¹ * (((σ 1)⁻¹ * σ 1) * σ (x * y)) := by rw [inv_mul_cancel₀ hc, one_mul]
            _ = (σ 1)⁻¹ * (σ 1)⁻¹ * (σ (x * y) * σ 1) := by ring
            _ = (σ 1)⁻¹ * (σ 1)⁻¹ * (σ x * σ y) := by rw [hm]
            _ = (σ 1)⁻¹ * σ x * ((σ 1)⁻¹ * σ y) := by ring
        map_zero' := by rw [hσ0, mul_zero]
        map_add' := fun x y => by rw [hadd, mul_add] }
    obtain ⟨r, hr⟩ := asField_ringHom_eq_frob p τ
    refine ⟨σ 1, hc, r, fun x => ?_⟩
    have hx := hr x
    change (σ 1)⁻¹ * σ x = x ^ (p ^ r.val) at hx
    have := congrArg (σ 1 * ·) hx
    simpa [← mul_assoc, mul_inv_cancel₀ hc] using this
  rcases hsplit1 with h1x | h1y <;> rcases hsplit2 with h2x | h2y
  · exfalso
    have h0 : φ (1, 0) = φ (0, 0) := by
      rw [hφ0]; exact Prod.ext (h1x 1) (h2x 1)
    exact one_ne_zero (congrArg Prod.fst (hφ_inj h0))
  · right
    let σ₁ : ASField p → ASField p := fun x => (φ (x, 0)).2
    let σ₂ : ASField p → ASField p := fun y => (φ (0, y)).1
    have hφ_form : ∀ x y : ASField p, φ (x, y) = (σ₂ y, σ₁ x) := fun x y => by
      have hxy : (x, y) = (x, 0) + (0, y) := Prod.ext (add_zero x).symm (zero_add y).symm
      rw [hxy, hφ_add]
      exact Prod.ext (by simp [σ₂, h1x x]) (by simp [σ₁, h2y y])
    have hσ₁_add : ∀ a b, σ₁ (a + b) = σ₁ a + σ₁ b := fun a b => by
      have h := hφ_add (a, 0) (b, 0); simpa [σ₁] using congrArg Prod.snd h
    have hσ₂_add : ∀ a b, σ₂ (a + b) = σ₂ a + σ₂ b := fun a b => by
      have h := hφ_add (0, a) (0, b); simpa [σ₂] using congrArg Prod.fst h
    have hσ₁_mul : ∀ a b, σ₁ a * σ₁ b = σ₁ (a * b) * σ₁ 1 := fun a b => by
      have h := hφ_mul_eq (a, 0) (b, 0) (a * b, 0) (1, 0) (Prod.ext (by simp) (by simp))
      simpa [σ₁] using congrArg Prod.snd h
    have hσ₂_mul : ∀ a b, σ₂ a * σ₂ b = σ₂ (a * b) * σ₂ 1 := fun a b => by
      have h := hφ_mul_eq (0, a) (0, b) (0, a * b) (0, 1) (Prod.ext (by simp) (by simp))
      simpa [σ₂] using congrArg Prod.fst h
    have hσ₁_inj : Function.Injective σ₁ := fun a b hab => by
      have heq : φ (a, 0) = φ (b, 0) := by rw [hφ_form, hφ_form, hab]
      exact congrArg Prod.fst (hφ_inj heq)
    have hσ₂_inj : Function.Injective σ₂ := fun a b hab => by
      have heq : φ (0, a) = φ (0, b) := by rw [hφ_form, hφ_form, hab]
      exact congrArg Prod.snd (hφ_inj heq)
    obtain ⟨c₁, hc₁, r, hr⟩ := hmk_frob σ₁ hσ₁_add hσ₁_mul hσ₁_inj
    obtain ⟨c₂, hc₂, s, hs⟩ := hmk_frob σ₂ hσ₂_add hσ₂_mul hσ₂_inj
    refine ⟨c₁, c₂, hc₁, hc₂, r, s, fun x hx => ?_⟩
    have heq := hS0_eq x hx
    rw [π₃₄, π₁₂, hφ_form] at heq
    exact ⟨(congrArg Prod.fst heq).trans (hs x.2.1), (congrArg Prod.snd heq).trans (hr x.1)⟩
  · left
    let σ₁ : ASField p → ASField p := fun x => (φ (x, 0)).1
    let σ₂ : ASField p → ASField p := fun y => (φ (0, y)).2
    have hφ_form : ∀ x y : ASField p, φ (x, y) = (σ₁ x, σ₂ y) := fun x y => by
      have hxy : (x, y) = (x, 0) + (0, y) := Prod.ext (add_zero x).symm (zero_add y).symm
      rw [hxy, hφ_add]
      exact Prod.ext (by simp [σ₁, h1y y]) (by simp [σ₂, h2x x])
    have hσ₁_add : ∀ a b, σ₁ (a + b) = σ₁ a + σ₁ b := fun a b => by
      have h := hφ_add (a, 0) (b, 0); simpa [σ₁] using congrArg Prod.fst h
    have hσ₂_add : ∀ a b, σ₂ (a + b) = σ₂ a + σ₂ b := fun a b => by
      have h := hφ_add (0, a) (0, b); simpa [σ₂] using congrArg Prod.snd h
    have hσ₁_mul : ∀ a b, σ₁ a * σ₁ b = σ₁ (a * b) * σ₁ 1 := fun a b => by
      have h := hφ_mul_eq (a, 0) (b, 0) (a * b, 0) (1, 0) (Prod.ext (by simp) (by simp))
      simpa [σ₁] using congrArg Prod.fst h
    have hσ₂_mul : ∀ a b, σ₂ a * σ₂ b = σ₂ (a * b) * σ₂ 1 := fun a b => by
      have h := hφ_mul_eq (0, a) (0, b) (0, a * b) (0, 1) (Prod.ext (by simp) (by simp))
      simpa [σ₂] using congrArg Prod.snd h
    have hσ₁_inj : Function.Injective σ₁ := fun a b hab => by
      have heq : φ (a, 0) = φ (b, 0) := by rw [hφ_form, hφ_form, hab]
      exact congrArg Prod.fst (hφ_inj heq)
    have hσ₂_inj : Function.Injective σ₂ := fun a b hab => by
      have heq : φ (0, a) = φ (0, b) := by rw [hφ_form, hφ_form, hab]
      exact congrArg Prod.snd (hφ_inj heq)
    obtain ⟨c₁, hc₁, r, hr⟩ := hmk_frob σ₁ hσ₁_add hσ₁_mul hσ₁_inj
    obtain ⟨c₂, hc₂, s, hs⟩ := hmk_frob σ₂ hσ₂_add hσ₂_mul hσ₂_inj
    refine ⟨c₁, c₂, hc₁, hc₂, r, s, fun x hx => ?_⟩
    have heq := hS0_eq x hx
    rw [π₃₄, π₁₂, hφ_form] at heq
    exact ⟨(congrArg Prod.fst heq).trans (hr x.1), (congrArg Prod.snd heq).trans (hs x.2.1)⟩
  · exfalso
    have h0 : φ (0, 1) = φ (0, 0) := by
      rw [hφ0]; exact Prod.ext (h1y 1) (h2y 1)
    exact one_ne_zero (congrArg Prod.snd (hφ_inj h0))

/- ### Part 3: CZ14 4D Sum-Product Theorem (`cz14_sum_product_4d`) -/

private lemma card_sub_smul_ge_cube (p : ℕ) [Fact p.Prime]
    (S₀ : Finset (R4 p))
    (h12 : S₀.image π₁₂ = Finset.univ)
    (h34 : S₀.image π₃₄ = Finset.univ)
    (c : R4 p) (hc12 : π₁₂ c = (0, 0)) (hc34 : π₃₄ c ≠ (0, 0)) :
    (p ^ p) ^ 3 ≤ #(S₀ - c • S₀) := by
  have h12' : ∀ u : ASField p × ASField p, ∃ x ∈ S₀, π₁₂ x = u := fun u =>
    Finset.mem_image.mp (h12.symm ▸ Finset.mem_univ u)
  have h34' : ∀ v : ASField p × ASField p, ∃ y ∈ S₀, π₃₄ y = v := fun v =>
    Finset.mem_image.mp (h34.symm ▸ Finset.mem_univ v)
  have hc1 : c.1 = 0 := congrArg Prod.fst hc12
  have hc2 : c.2.1 = 0 := congrArg Prod.snd hc12
  have hne : c.2.2.1 ≠ 0 ∨ c.2.2.2 ≠ 0 := by
    by_contra h; push Not at h; exact hc34 (Prod.ext h.1 h.2)
  have hcardF3 : #(Finset.univ : Finset (ASField p × ASField p × ASField p)) = (p ^ p) ^ 3 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, card_asField p]; ring
  rcases hne with hc3 | hc4
  · have hsurj : (S₀ - c • S₀).image (fun z => (z.1, z.2.1, z.2.2.1)) = Finset.univ := by
      ext ⟨u₁, u₂, w⟩
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨x, hx, hx12⟩ := h12' (u₁, u₂)
      obtain ⟨y, hy, hy34⟩ := h34' (c.2.2.1⁻¹ * (x.2.2.1 - w), 0)
      refine ⟨x - c * y, Finset.sub_mem_sub hx (Finset.mem_smul_finset.mpr ⟨y, hy, rfl⟩), ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show x.1 - c.1 * y.1 = u₁
        rw [hc1, zero_mul, sub_zero]; exact congrArg Prod.fst hx12
      · show x.2.1 - c.2.1 * y.2.1 = u₂
        rw [hc2, zero_mul, sub_zero]; exact congrArg Prod.snd hx12
      · show x.2.2.1 - c.2.2.1 * y.2.2.1 = w
        have hy3 : y.2.2.1 = c.2.2.1⁻¹ * (x.2.2.1 - w) := congrArg Prod.fst hy34
        rw [hy3, ← mul_assoc, mul_inv_cancel₀ hc3, one_mul]; ring
    calc (p ^ p) ^ 3 = #(Finset.univ : Finset (ASField p × ASField p × ASField p)) := hcardF3.symm
      _ = #((S₀ - c • S₀).image (fun z => (z.1, z.2.1, z.2.2.1))) := by rw [hsurj]
      _ ≤ #(S₀ - c • S₀) := Finset.card_image_le
  · have hsurj : (S₀ - c • S₀).image (fun z => (z.1, z.2.1, z.2.2.2)) = Finset.univ := by
      ext ⟨u₁, u₂, w⟩
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨x, hx, hx12⟩ := h12' (u₁, u₂)
      obtain ⟨y, hy, hy34⟩ := h34' (0, c.2.2.2⁻¹ * (x.2.2.2 - w))
      refine ⟨x - c * y, Finset.sub_mem_sub hx (Finset.mem_smul_finset.mpr ⟨y, hy, rfl⟩), ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show x.1 - c.1 * y.1 = u₁
        rw [hc1, zero_mul, sub_zero]; exact congrArg Prod.fst hx12
      · show x.2.1 - c.2.1 * y.2.1 = u₂
        rw [hc2, zero_mul, sub_zero]; exact congrArg Prod.snd hx12
      · show x.2.2.2 - c.2.2.2 * y.2.2.2 = w
        have hy4 : y.2.2.2 = c.2.2.2⁻¹ * (x.2.2.2 - w) := congrArg Prod.snd hy34
        rw [hy4, ← mul_assoc, mul_inv_cancel₀ hc4, one_mul]; ring
    calc (p ^ p) ^ 3 = #(Finset.univ : Finset (ASField p × ASField p × ASField p)) := hcardF3.symm
      _ = #((S₀ - c • S₀).image (fun z => (z.1, z.2.1, z.2.2.2))) := by rw [hsurj]
      _ ≤ #(S₀ - c • S₀) := Finset.card_image_le

private lemma add_mem_nsmul_add {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {V : Finset G} {m n : ℕ} {x y : G} (hx : x ∈ m • V) (hy : y ∈ n • V) :
    x + y ∈ (m + n) • V := by
  rw [add_nsmul]
  exact Finset.add_mem_add hx hy

private lemma sub_mem_nsmul_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V : Finset G} (hneg : ∀ v ∈ V, -v ∈ V) {m n : ℕ} {x y : G} (hx : x ∈ m • V) (hy : y ∈ n • V) :
    x - y ∈ (m + n) • V := by
  have hy_neg : -y ∈ n • V := by
    clear hx x m
    induction n generalizing y with
    | zero =>
      simp only [zero_nsmul, Finset.mem_zero] at hy ⊢
      rw [hy, neg_zero]
    | succ n ih =>
      rw [add_nsmul, one_nsmul] at hy ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hy
      rw [neg_add]
      exact Finset.add_mem_add (ih ha) (hneg b hb)
  rw [sub_eq_add_neg]
  exact add_mem_nsmul_add hx hy_neg

private lemma mul_sum_mem_nsmul {R : Type*} [CommRing R] [DecidableEq R]
    {B : Finset R} {m d₁ d₂ : ℕ} {x : R}
    (hx : x ∈ m • (B ^ d₁)) {y : R} (hy : y ∈ B ^ d₂) :
    x * y ∈ m • (B ^ (d₁ + d₂)) := by
  induction m generalizing x with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero] at hx ⊢
    rw [hx, zero_mul]
  | succ m ih =>
    rw [add_nsmul, one_nsmul] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    rw [add_mul]
    exact Finset.add_mem_add (ih ha) (by rw [pow_add]; exact Finset.mul_mem_mul hb hy)

private lemma mul_nsmul_mem_nsmul {R : Type*} [CommRing R] [DecidableEq R]
    {B : Finset R} {m n d₁ d₂ : ℕ} {x y : R}
    (hx : x ∈ m • (B ^ d₁)) (hy : y ∈ n • (B ^ d₂)) :
    x * y ∈ (m * n) • (B ^ (d₁ + d₂)) := by
  induction n generalizing y with
  | zero =>
    simp only [zero_nsmul, mul_zero, Finset.mem_zero] at hy ⊢
    rw [hy, mul_zero]
  | succ n ih =>
    rw [add_nsmul, one_nsmul] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hy
    rw [mul_add, mul_add, mul_one, add_nsmul]
    exact Finset.add_mem_add (ih ha) (mul_sum_mem_nsmul hx hb)

private lemma nsmul_pow_subset_V {R : Type*} [CommRing R] [DecidableEq R]
    {B : Finset R} (h1 : (1 : R) ∈ B) {j k m : ℕ} (hjk : j ≤ k + 1) :
    m • (B ^ j) ⊆ m • (B ^ (k + 1) ∪ -(B ^ (k + 1))) := by
  set V := B ^ (k + 1) ∪ -(B ^ (k + 1))
  have hsub : B ^ j ⊆ V := LeafDKatzTao.pow_subset_union_neg B h1 hjk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_nsmul, one_nsmul, add_nsmul, one_nsmul]
    exact Finset.add_subset_add ih hsub

/-- **CZ14 4D Sum-Product Theorem** over `ASField p`:
If `A ⊆ (ASField pˣ)^4` has small sumset and product set `#(A_R + A_R) ≤ K * #A` and
`#(A * A) ≤ K * #A` (`K ≥ 1`), with `(2 * (2^156 * K^250)^163)^57 * #A < q^3`,
then there exists `A' ⊆ A` with `#A' ≥ #A / (2^20 * K^12)` such that EITHER:
1. One of its 2D projections is small (`#(π₁₂ A')^6 ≤ 9 q^11` or `#(π₃₄ A')^6 ≤ 9 q^11`), OR
2. `A'_R` is contained in a Frobenius graph `{(x₁, x₂, c₁ x₁^(p^r), c₂ x₂^(p^s))}` or
   `{(x₁, x₂, c₂ x₂^(p^s), c₁ x₁^(p^r))}` (`c₁, c₂ ≠ 0`, `r, s < p`). -/
theorem cz14_sum_product_4d (p : ℕ) [Fact p.Prime]
    (A : Finset (R4 p)ˣ) (hA : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (hAdd : (#(A.image Units.val + A.image Units.val) : ℝ) ≤ K * (#A : ℝ))
    (hMul : (#(A * A) : ℝ) ≤ K * (#A : ℝ))
    (hHead : (2 * (2 ^ 156 * K ^ 250) ^ 163) ^ 57 * (#A : ℝ) < ((p ^ p : ℕ) : ℝ) ^ 3) :
    ∃ A' ⊆ A, (#A : ℝ) / (2 ^ 20 * K ^ 12) ≤ (#A' : ℝ) ∧
      ((#((A'.image Units.val).image π₁₂)) ^ 6 ≤ 3 ^ 2 * (p ^ p) ^ 11 ∨
       (#((A'.image Units.val).image π₃₄)) ^ 6 ≤ 3 ^ 2 * (p ^ p) ^ 11 ∨
       (∃ c₁ c₂ : ASField p, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ∃ r s : Fin p,
         ∀ u ∈ A', u.val.2.2.1 = c₁ * u.val.1 ^ (p ^ r.val) ∧ u.val.2.2.2 = c₂ * u.val.2.1 ^ (p ^ s.val)) ∨
       (∃ c₁ c₂ : ASField p, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ∃ r s : Fin p,
         ∀ u ∈ A', u.val.2.2.1 = c₂ * u.val.2.1 ^ (p ^ s.val) ∧ u.val.2.2.2 = c₁ * u.val.1 ^ (p ^ r.val))) := by
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨A', hA'sub, hA'card, hA'sq⟩ := LeafDKatzTao.katz_tao_ring A hA K hK hAdd hMul
  refine ⟨A', hA'sub, hA'card, ?_⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨h12_big, h34_big, hnotA, hnotB⟩ := hnone
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (div_pos hApos (mul_pos (by norm_num) (pow_pos hKpos 12))) hA'card))
  obtain ⟨a₀, ha₀⟩ := hA'ne
  set A'_R : Finset (R4 p) := A'.image Units.val
  set B : Finset (R4 p) := (a₀⁻¹ : (R4 p)ˣ).val • A'_R
  have h1_mem_B : (1 : R4 p) ∈ B := by
    refine Finset.mem_smul_finset.mpr ⟨a₀.val, Finset.mem_image_of_mem Units.val ha₀, ?_⟩
    rw [smul_eq_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hsmul_inj : ∀ u : (R4 p)ˣ, Function.Injective (fun z : R4 p => u.val * z) := by
    intro u z₁ z₂ h
    have h' := congrArg (fun z => (u⁻¹ : (R4 p)ˣ).val * z) h
    simpa [← mul_assoc, ← Units.val_mul] using h'
  have hB_card : #B = #A' := by
    have h1 : #B = #A'_R := Finset.card_image_of_injective A'_R (hsmul_inj a₀⁻¹)
    have h2 : #A'_R = #A' := Finset.card_image_of_injective A' (fun _ _ h => Units.ext h)
    exact h1.trans h2
  have hB_card_le : (#B : ℝ) ≤ (#A : ℝ) := by
    rw [hB_card]; exact Nat.cast_le.mpr (Finset.card_le_card hA'sub)
  set M : ℝ := 2 ^ 156 * K ^ 250
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ K ^ 250 := one_le_pow₀ hK
    have h2 : (1 : ℝ) ≤ 2 ^ 156 := by norm_num
    nlinarith
  have hB_sq : (#(B * B - B * B) : ℝ) ≤ M * (#B : ℝ) := by
    have hcard_eq : #(B * B - B * B) = #(A'_R * A'_R - A'_R * A'_R) := by
      have himg : B * B - B * B = ((a₀⁻¹ * a₀⁻¹ : (R4 p)ˣ).val • (A'_R * A'_R - A'_R * A'_R)) := by
        ext z; simp only [Finset.mem_sub, Finset.mem_mul, Finset.mem_smul_finset, B, smul_eq_mul]
        constructor
        · rintro ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩,
                  _, ⟨_, ⟨x₃, hx₃, rfl⟩, _, ⟨x₄, hx₄, rfl⟩, rfl⟩, rfl⟩
          refine ⟨x₁ * x₂ - x₃ * x₄, ⟨x₁ * x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, x₃ * x₄, ⟨x₃, hx₃, x₄, hx₄, rfl⟩, rfl⟩, ?_⟩
          simp only [Units.val_mul]; ring
        · rintro ⟨_, ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, _, ⟨x₃, hx₃, x₄, hx₄, rfl⟩, rfl⟩, rfl⟩
          refine ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩,
                  _, ⟨_, ⟨x₃, hx₃, rfl⟩, _, ⟨x₄, hx₄, rfl⟩, rfl⟩, ?_⟩
          simp only [Units.val_mul]; ring
      rw [himg]
      exact Finset.card_image_of_injective _ (hsmul_inj (a₀⁻¹ * a₀⁻¹))
    rw [hcard_eq, hB_card]; exact hA'sq
  have hchar_orth : ∀ a : ASField p,
      ∑ x : ASField p, asChar p (a * x) = if a = 0 then (Fintype.card (ASField p) : ℂ) else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have h0 : asChar p 0 = 1 := by
        have h1 := asChar_add p 0 0
        rw [add_zero] at h1
        have hne : asChar p 0 ≠ 0 := fun h => by have := asChar_norm p 0; simp [h] at this
        exact mul_left_cancel₀ hne (by simpa using h1.symm)
      simp [h0]
    · simp only [ha, ↓reduceIte]
      exact asChar_orth p a ha
  -- Unit coordinates of `a₀` and `a₀⁻¹` are nonzero.
  have ha0_vi : a₀.val * (a₀⁻¹ : (R4 p)ˣ).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have ha0_1 : a₀.val.1 ≠ 0 := fun h => by
    have h1 : a₀.val.1 * (a₀⁻¹ : (R4 p)ˣ).val.1 = 1 := congrArg (fun z : R4 p => z.1) ha0_vi
    rw [h, zero_mul] at h1; exact zero_ne_one h1
  have ha0_2 : a₀.val.2.1 ≠ 0 := fun h => by
    have h1 : a₀.val.2.1 * (a₀⁻¹ : (R4 p)ˣ).val.2.1 = 1 := congrArg (fun z : R4 p => z.2.1) ha0_vi
    rw [h, zero_mul] at h1; exact zero_ne_one h1
  have ha0_3 : a₀.val.2.2.1 ≠ 0 := fun h => by
    have h1 : a₀.val.2.2.1 * (a₀⁻¹ : (R4 p)ˣ).val.2.2.1 = 1 := congrArg (fun z : R4 p => z.2.2.1) ha0_vi
    rw [h, zero_mul] at h1; exact zero_ne_one h1
  have ha0_4 : a₀.val.2.2.2 ≠ 0 := fun h => by
    have h1 : a₀.val.2.2.2 * (a₀⁻¹ : (R4 p)ˣ).val.2.2.2 = 1 := congrArg (fun z : R4 p => z.2.2.2) ha0_vi
    rw [h, zero_mul] at h1; exact zero_ne_one h1
  have hinv1 : (a₀⁻¹ : (R4 p)ˣ).val.1 = a₀.val.1⁻¹ :=
    mul_left_cancel₀ ha0_1 ((congrArg (fun z : R4 p => z.1) ha0_vi).trans (mul_inv_cancel₀ ha0_1).symm)
  have hinv2 : (a₀⁻¹ : (R4 p)ˣ).val.2.1 = a₀.val.2.1⁻¹ :=
    mul_left_cancel₀ ha0_2 ((congrArg (fun z : R4 p => z.2.1) ha0_vi).trans (mul_inv_cancel₀ ha0_2).symm)
  have hinv3 : (a₀⁻¹ : (R4 p)ˣ).val.2.2.1 = a₀.val.2.2.1⁻¹ :=
    mul_left_cancel₀ ha0_3 ((congrArg (fun z : R4 p => z.2.2.1) ha0_vi).trans (mul_inv_cancel₀ ha0_3).symm)
  have hinv4 : (a₀⁻¹ : (R4 p)ˣ).val.2.2.2 = a₀.val.2.2.2⁻¹ :=
    mul_left_cancel₀ ha0_4 ((congrArg (fun z : R4 p => z.2.2.2) ha0_vi).trans (mul_inv_cancel₀ ha0_4).symm)
  have hB12_card : #(B.image π₁₂) = #(A'_R.image π₁₂) := by
    have himg : B.image π₁₂ = (A'_R.image π₁₂).image (fun u => ((a₀⁻¹ : (R4 p)ˣ).val.1 * u.1, (a₀⁻¹ : (R4 p)ˣ).val.2.1 * u.2)) := by
      ext u; simp only [B, Finset.mem_image, Finset.mem_smul_finset, smul_eq_mul, π₁₂]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(x.1, x.2.1), ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(a₀⁻¹ : (R4 p)ˣ).val * x, ⟨x, hx, rfl⟩, rfl⟩
    rw [himg]
    apply Finset.card_image_of_injective
    intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ heq
    rw [hinv1, hinv2] at heq
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero ha0_1) (congrArg Prod.fst heq))
      (mul_left_cancel₀ (inv_ne_zero ha0_2) (congrArg Prod.snd heq))
  have hB34_card : #(B.image π₃₄) = #(A'_R.image π₃₄) := by
    have himg : B.image π₃₄ = (A'_R.image π₃₄).image (fun u => ((a₀⁻¹ : (R4 p)ˣ).val.2.2.1 * u.1, (a₀⁻¹ : (R4 p)ˣ).val.2.2.2 * u.2)) := by
      ext u; simp only [B, Finset.mem_image, Finset.mem_smul_finset, smul_eq_mul, π₃₄]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(x.2.2.1, x.2.2.2), ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(a₀⁻¹ : (R4 p)ˣ).val * x, ⟨x, hx, rfl⟩, rfl⟩
    rw [himg]
    apply Finset.card_image_of_injective
    intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ heq
    rw [hinv3, hinv4] at heq
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero ha0_3) (congrArg Prod.fst heq))
      (mul_left_cancel₀ (inv_ne_zero ha0_4) (congrArg Prod.snd heq))
  set S₀ : Finset (R4 p) := 3 • (B * B)
  have hS0_exp : S₀ = B * B + B * B + B * B := by
    change (2 + 1) • (B * B) = B * B + B * B + B * B
    rw [add_nsmul, two_nsmul, one_nsmul]
  have hS0_12 : S₀.image π₁₂ = Finset.univ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    have hbig : 3 ^ 2 * (Fintype.card (ASField p)) ^ 11 < #(B.image π₁₂) ^ 6 := by
      rw [card_asField p, hB12_card]; exact h12_big
    obtain ⟨p₁, hp₁, q₁, hq₁, p₂, hp₂, q₂, hq₂, p₃, hp₃, q₃, hq₃, hu, hv⟩ :=
      LeafDExp.three_hadamard_sq_eq_univ (asChar p) (asChar_add p) (asChar_norm p) hchar_orth (B.image π₁₂) hbig u v
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hp₂
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hq₂
    obtain ⟨x₃, hx₃, rfl⟩ := Finset.mem_image.mp hp₃
    obtain ⟨y₃, hy₃, rfl⟩ := Finset.mem_image.mp hq₃
    refine ⟨x₁ * y₁ + x₂ * y₂ + x₃ * y₃, ?_, Prod.ext hu hv⟩
    rw [hS0_exp]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.mul_mem_mul hx₁ hy₁) (Finset.mul_mem_mul hx₂ hy₂))
      (Finset.mul_mem_mul hx₃ hy₃)
  have hS0_34 : S₀.image π₃₄ = Finset.univ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    have hbig : 3 ^ 2 * (Fintype.card (ASField p)) ^ 11 < #(B.image π₃₄) ^ 6 := by
      rw [card_asField p, hB34_card]; exact h34_big
    obtain ⟨p₁, hp₁, q₁, hq₁, p₂, hp₂, q₂, hq₂, p₃, hp₃, q₃, hq₃, hu, hv⟩ :=
      LeafDExp.three_hadamard_sq_eq_univ (asChar p) (asChar_add p) (asChar_norm p) hchar_orth (B.image π₃₄) hbig u v
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hp₂
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hq₂
    obtain ⟨x₃, hx₃, rfl⟩ := Finset.mem_image.mp hp₃
    obtain ⟨y₃, hy₃, rfl⟩ := Finset.mem_image.mp hq₃
    refine ⟨x₁ * y₁ + x₂ * y₂ + x₃ * y₃, ?_, Prod.ext hu hv⟩
    rw [hS0_exp]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.mul_mem_mul hx₁ hy₁) (Finset.mul_mem_mul hx₂ hy₂))
      (Finset.mul_mem_mul hx₃ hy₃)
  have hHead' : (2 * M ^ 163) ^ 57 * (#A : ℝ) < ((p ^ p : ℕ) : ℝ) ^ 3 := hHead
  have hno_big : ∀ (T : Finset (R4 p)) (m d : ℕ), m ≤ 9 → d ≤ 4 →
      T ⊆ m • (B ^ d) → T.image π₁₂ = Finset.univ → #T ≤ (p ^ p) ^ 2 := by
    intro T m d hm hd hTsub hT12
    by_contra hgt
    push Not at hgt
    have hnot_inj : ¬ Set.InjOn π₁₂ (T : Set (R4 p)) := by
      intro hinj
      have h1 := Finset.card_image_of_injOn hinj
      rw [hT12, Finset.card_univ, Fintype.card_prod, card_asField p, ← sq] at h1
      omega
    unfold Set.InjOn at hnot_inj
    push Not at hnot_inj
    obtain ⟨b, hb, b', hb', h12eq, hne⟩ := hnot_inj
    dsimp only [π₁₂] at h12eq
    have h12_1 : b.1 = b'.1 := (Prod.mk.inj h12eq).1
    have h12_2 : b.2.1 = b'.2.1 := (Prod.mk.inj h12eq).2
    have h34ne : π₃₄ (b - b') ≠ (0, 0) := by
      intro h0
      apply hne
      have h3 : b.2.2.1 = b'.2.2.1 := sub_eq_zero.mp (congrArg Prod.fst h0)
      have h4 : b.2.2.2 = b'.2.2.2 := sub_eq_zero.mp (congrArg Prod.snd h0)
      exact Prod.ext h12_1 (Prod.ext h12_2 (Prod.ext h3 h4))
    have h12zero : π₁₂ (b - b') = (0, 0) :=
      Prod.ext (sub_eq_zero.mpr h12_1) (sub_eq_zero.mpr h12_2)
    have hge_q3 : (p ^ p) ^ 3 ≤ #(S₀ - (b - b') • S₀) :=
      card_sub_smul_ge_cube p S₀ hS0_12 hS0_34 (b - b') h12zero h34ne
    set V : Finset (R4 p) := B ^ 6 ∪ -(B ^ 6)
    have hVneg : ∀ v ∈ V, -v ∈ V := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_neg.mpr ⟨v, h1, rfl⟩)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_neg.mp h2
        rw [neg_neg]; exact Finset.mem_union_left _ hu
    have hS0_pow : S₀ = 3 • (B ^ 2) := by simp only [S₀, sq]
    have hsub_V : S₀ - (b - b') • S₀ ⊆ (3 + (m * 3 + m * 3)) • V := by
      intro z hz
      obtain ⟨x, hx, u, hu, rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hu
      rw [smul_eq_mul, sub_mul]
      have hxV : x ∈ 3 • V := nsmul_pow_subset_V h1_mem_B (k := 5) (by omega) (hS0_pow ▸ hx)
      have hby : b * y ∈ (m * 3) • (B ^ (d + 2)) :=
        mul_nsmul_mem_nsmul (hTsub hb) (hS0_pow ▸ hy)
      have hb'y : b' * y ∈ (m * 3) • (B ^ (d + 2)) :=
        mul_nsmul_mem_nsmul (hTsub hb') (hS0_pow ▸ hy)
      have hbyV : b * y ∈ (m * 3) • V := nsmul_pow_subset_V h1_mem_B (k := 5) (by omega) hby
      have hb'yV : b' * y ∈ (m * 3) • V := nsmul_pow_subset_V h1_mem_B (k := 5) (by omega) hb'y
      exact sub_mem_nsmul_add hVneg hxV (sub_mem_nsmul_add hVneg hbyV hb'yV)
    have hpoly := LeafDKatzTao.iterated_ring_poly_bound B h1_mem_B M hM1 hB_sq 5 (3 + (m * 3 + m * 3))
    have hbase_ge1 : (1 : ℝ) ≤ 2 * M ^ 163 := by
      have : (1 : ℝ) ≤ M ^ 163 := one_le_pow₀ hM1
      linarith
    have hle57 : 3 + (m * 3 + m * 3) ≤ 57 := by omega
    have hq3R : (((p ^ p : ℕ) : ℝ) ^ 3) ≤ (#(S₀ - (b - b') • S₀) : ℝ) := by exact_mod_cast hge_q3
    have hbound : (#(S₀ - (b - b') • S₀) : ℝ) ≤ (2 * M ^ 163) ^ 57 * (#A : ℝ) := by
      have hbase_nn : (0 : ℝ) ≤ (2 * M ^ 163) ^ 57 := pow_nonneg (by linarith) 57
      calc (#(S₀ - (b - b') • S₀) : ℝ)
          ≤ (#((3 + (m * 3 + m * 3)) • V) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_V)
        _ ≤ (2 * M ^ 163) ^ (3 + (m * 3 + m * 3)) * (#B : ℝ) := by simpa [V] using hpoly
        _ ≤ (2 * M ^ 163) ^ 57 * (#A : ℝ) :=
            mul_le_mul (pow_le_pow_right₀ hbase_ge1 hle57) hB_card_le (Nat.cast_nonneg _) hbase_nn
    exact not_le_of_gt hHead' (hq3R.trans hbound)
  have hS0_le : #S₀ ≤ (p ^ p) ^ 2 := hno_big S₀ 3 2 (by omega) (by omega) (by simp [S₀, sq]) hS0_12
  have hS0_ge : (p ^ p) ^ 2 ≤ #S₀ := by
    have h1 : #(S₀.image π₁₂) ≤ #S₀ := Finset.card_image_le
    rw [hS0_12, Finset.card_univ, Fintype.card_prod, card_asField p, ← sq] at h1; exact h1
  have hS0_eq : #S₀ = (p ^ p) ^ 2 := le_antisymm hS0_le hS0_ge
  have hS0_add_12 : (S₀ + S₀).image π₁₂ = Finset.univ := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (hS0_12.symm ▸ Finset.mem_univ u)
    obtain ⟨y, hy, hy0⟩ := Finset.mem_image.mp (hS0_12.symm ▸ Finset.mem_univ (0 : ASField p × ASField p))
    dsimp only [π₁₂] at hxu hy0
    refine ⟨x + y, Finset.add_mem_add hx hy, ?_⟩
    have hx1 : x.1 = u.1 := (Prod.ext_iff.mp hxu).1
    have hx2 : x.2.1 = u.2 := (Prod.ext_iff.mp hxu).2
    have hy1' : y.1 = 0 := (Prod.ext_iff.mp hy0).1
    have hy2' : y.2.1 = 0 := (Prod.ext_iff.mp hy0).2
    exact Prod.ext (by show x.1 + y.1 = u.1; rw [hx1, hy1', add_zero])
      (by show x.2.1 + y.2.1 = u.2; rw [hx2, hy2', add_zero])
  have hS0_add_eq : #(S₀ + S₀) = (p ^ p) ^ 2 := by
    refine le_antisymm (hno_big (S₀ + S₀) 6 2 (by omega) (by omega) ?_ hS0_add_12) ?_
    · rw [show S₀ + S₀ = 6 • (B ^ 2) by simp only [S₀, sq, ← add_nsmul]]
    · have h1 : #((S₀ + S₀).image π₁₂) ≤ #(S₀ + S₀) := Finset.card_image_le
      rw [hS0_add_12, Finset.card_univ, Fintype.card_prod, card_asField p, ← sq] at h1; exact h1
  have hS0_mul_12 : (S₀ * S₀).image π₁₂ = Finset.univ := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (hS0_12.symm ▸ Finset.mem_univ u)
    obtain ⟨y, hy, hy1⟩ := Finset.mem_image.mp (hS0_12.symm ▸ Finset.mem_univ ((1, 1) : ASField p × ASField p))
    dsimp only [π₁₂] at hxu hy1
    refine ⟨x * y, Finset.mul_mem_mul hx hy, ?_⟩
    have hx1 : x.1 = u.1 := (Prod.ext_iff.mp hxu).1
    have hx2 : x.2.1 = u.2 := (Prod.ext_iff.mp hxu).2
    have hy1' : y.1 = 1 := (Prod.ext_iff.mp hy1).1
    have hy2' : y.2.1 = 1 := (Prod.ext_iff.mp hy1).2
    exact Prod.ext (by show x.1 * y.1 = u.1; rw [hx1, hy1', mul_one])
      (by show x.2.1 * y.2.1 = u.2; rw [hx2, hy2', mul_one])
  have hS0_mul_eq : #(S₀ * S₀) = (p ^ p) ^ 2 := by
    refine le_antisymm (hno_big (S₀ * S₀) 9 4 (by omega) (by omega) ?_ hS0_mul_12) ?_
    · intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hz
      have hmem := mul_nsmul_mem_nsmul (show x ∈ 3 • (B ^ 2) by simpa only [S₀, sq] using hx)
        (show y ∈ 3 • (B ^ 2) by simpa only [S₀, sq] using hy)
      rw [show 3 * 3 = 9 from rfl, show 2 + 2 = 4 from rfl] at hmem
      exact hmem
    · have h1 : #((S₀ * S₀).image π₁₂) ≤ #(S₀ * S₀) := Finset.card_image_le
      rw [hS0_mul_12, Finset.card_univ, Fintype.card_prod, card_asField p, ← sq] at h1; exact h1
  have hS0B_sub : S₀ ⊆ S₀ * B := fun s hs => by simpa using Finset.mul_mem_mul hs h1_mem_B
  have hS0B_12 : (S₀ * B).image π₁₂ = Finset.univ := by
    ext u; simp only [Finset.mem_univ, iff_true]
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (hS0_12.symm ▸ Finset.mem_univ u)
    exact Finset.mem_image.mpr ⟨x, hS0B_sub hx, hxu⟩
  have hS0B_eq : #(S₀ * B) = (p ^ p) ^ 2 := by
    refine le_antisymm (hno_big (S₀ * B) 3 3 (by omega) (by omega) ?_ hS0B_12) ?_
    · intro z hz
      obtain ⟨x, hx, b, hb, rfl⟩ := Finset.mem_mul.mp hz
      have hmem := mul_sum_mem_nsmul (show x ∈ 3 • (B ^ 2) by simpa only [S₀, sq] using hx)
        (show b ∈ B ^ 1 by simpa only [pow_one] using hb)
      rw [show 2 + 1 = 3 from rfl] at hmem
      exact hmem
    · rw [← hS0_eq]; exact Finset.card_le_card hS0B_sub
  have hS0B_eq_S0 : S₀ * B = S₀ := (Finset.eq_of_subset_of_card_le hS0B_sub (by omega)).symm
  rcases graph_of_closed_S0 p S₀ hS0_12 hS0_34 hS0_eq hS0_add_eq hS0_mul_eq with
    ⟨c₁, c₂, hc₁, hc₂, r, s, hgraph⟩ | ⟨c₁, c₂, hc₁, hc₂, r, s, hgraph⟩
  · obtain ⟨e, heS0, he12⟩ := Finset.mem_image.mp (hS0_12.symm ▸ Finset.mem_univ ((1, 1) : ASField p × ASField p))
    dsimp only [π₁₂] at he12
    have he1 : e.1 = 1 := (Prod.mk.inj he12).1
    have he2 : e.2.1 = 1 := (Prod.mk.inj he12).2
    have he3 : e.2.2.1 = c₁ := by have := (hgraph e heS0).1; rw [he1, one_pow, mul_one] at this; exact this
    have he4 : e.2.2.2 = c₂ := by have := (hgraph e heS0).2; rw [he2, one_pow, mul_one] at this; exact this
    have hB_graph : ∀ b ∈ B, b.2.2.1 = b.1 ^ (p ^ r.val) ∧ b.2.2.2 = b.2.1 ^ (p ^ s.val) := by
      intro b hb
      have heb : e * b ∈ S₀ := hS0B_eq_S0 ▸ Finset.mul_mem_mul heS0 hb
      have hg := hgraph (e * b) heb
      constructor
      · have h3 : e.2.2.1 * b.2.2.1 = c₁ * (e.1 * b.1) ^ (p ^ r.val) := hg.1
        rw [he3, he1, one_mul] at h3; exact mul_left_cancel₀ hc₁ h3
      · have h4 : e.2.2.2 * b.2.2.2 = c₂ * (e.2.1 * b.2.1) ^ (p ^ s.val) := hg.2
        rw [he4, he2, one_mul] at h4; exact mul_left_cancel₀ hc₂ h4
    let c₁' : ASField p := a₀.val.2.2.1 * ((a₀.val.1) ^ (p ^ r.val))⁻¹
    let c₂' : ASField p := a₀.val.2.2.2 * ((a₀.val.2.1) ^ (p ^ s.val))⁻¹
    have hc₁' : c₁' ≠ 0 := mul_ne_zero ha0_3 (inv_ne_zero (pow_ne_zero _ ha0_1))
    have hc₂' : c₂' ≠ 0 := mul_ne_zero ha0_4 (inv_ne_zero (pow_ne_zero _ ha0_2))
    obtain ⟨u, hu, hbad⟩ := hnotA c₁' c₂' hc₁' hc₂' r s
    have hb : (a₀⁻¹ : (R4 p)ˣ).val * u.val ∈ B :=
      Finset.mem_smul_finset.mpr ⟨u.val, Finset.mem_image_of_mem Units.val hu, rfl⟩
    have hg := hB_graph _ hb
    refine hbad ?_ ?_
    · have h3 : a₀.val.2.2.1⁻¹ * u.val.2.2.1 = (a₀.val.1⁻¹ * u.val.1) ^ (p ^ r.val) := by
        simpa [hinv1, hinv3] using hg.1
      rw [mul_pow, inv_pow] at h3
      have := congrArg (a₀.val.2.2.1 * ·) h3
      simpa [c₁', ← mul_assoc, mul_inv_cancel₀ ha0_3] using this
    · have h4 : a₀.val.2.2.2⁻¹ * u.val.2.2.2 = (a₀.val.2.1⁻¹ * u.val.2.1) ^ (p ^ s.val) := by
        simpa [hinv2, hinv4] using hg.2
      rw [mul_pow, inv_pow] at h4
      have := congrArg (a₀.val.2.2.2 * ·) h4
      simpa [c₂', ← mul_assoc, mul_inv_cancel₀ ha0_4] using this
  · obtain ⟨e, heS0, he12⟩ := Finset.mem_image.mp (hS0_12.symm ▸ Finset.mem_univ ((1, 1) : ASField p × ASField p))
    dsimp only [π₁₂] at he12
    have he1 : e.1 = 1 := (Prod.mk.inj he12).1
    have he2 : e.2.1 = 1 := (Prod.mk.inj he12).2
    have he3 : e.2.2.1 = c₂ := by have := (hgraph e heS0).1; rw [he2, one_pow, mul_one] at this; exact this
    have he4 : e.2.2.2 = c₁ := by have := (hgraph e heS0).2; rw [he1, one_pow, mul_one] at this; exact this
    have hB_graph : ∀ b ∈ B, b.2.2.1 = b.2.1 ^ (p ^ s.val) ∧ b.2.2.2 = b.1 ^ (p ^ r.val) := by
      intro b hb
      have heb : e * b ∈ S₀ := hS0B_eq_S0 ▸ Finset.mul_mem_mul heS0 hb
      have hg := hgraph (e * b) heb
      constructor
      · have h3 : e.2.2.1 * b.2.2.1 = c₂ * (e.2.1 * b.2.1) ^ (p ^ s.val) := hg.1
        rw [he3, he2, one_mul] at h3; exact mul_left_cancel₀ hc₂ h3
      · have h4 : e.2.2.2 * b.2.2.2 = c₁ * (e.1 * b.1) ^ (p ^ r.val) := hg.2
        rw [he4, he1, one_mul] at h4; exact mul_left_cancel₀ hc₁ h4
    let c₁' : ASField p := a₀.val.2.2.2 * ((a₀.val.1) ^ (p ^ r.val))⁻¹
    let c₂' : ASField p := a₀.val.2.2.1 * ((a₀.val.2.1) ^ (p ^ s.val))⁻¹
    have hc₁' : c₁' ≠ 0 := mul_ne_zero ha0_4 (inv_ne_zero (pow_ne_zero _ ha0_1))
    have hc₂' : c₂' ≠ 0 := mul_ne_zero ha0_3 (inv_ne_zero (pow_ne_zero _ ha0_2))
    obtain ⟨u, hu, hbad⟩ := hnotB c₁' c₂' hc₁' hc₂' r s
    have hb : (a₀⁻¹ : (R4 p)ˣ).val * u.val ∈ B :=
      Finset.mem_smul_finset.mpr ⟨u.val, Finset.mem_image_of_mem Units.val hu, rfl⟩
    have hg := hB_graph _ hb
    refine hbad ?_ ?_
    · have h3 : a₀.val.2.2.1⁻¹ * u.val.2.2.1 = (a₀.val.2.1⁻¹ * u.val.2.1) ^ (p ^ s.val) := by
        simpa [hinv2, hinv3] using hg.1
      rw [mul_pow, inv_pow] at h3
      have := congrArg (a₀.val.2.2.1 * ·) h3
      simpa [c₂', ← mul_assoc, mul_inv_cancel₀ ha0_3] using this
    · have h4 : a₀.val.2.2.2⁻¹ * u.val.2.2.2 = (a₀.val.1⁻¹ * u.val.1) ^ (p ^ r.val) := by
        simpa [hinv1, hinv4] using hg.2
      rw [mul_pow, inv_pow] at h4
      have := congrArg (a₀.val.2.2.2 * ·) h4
      simpa [c₁', ← mul_assoc, mul_inv_cancel₀ ha0_4] using this

/- ### Part 4: Curve Encoding `enc(x) = (x, x^4 + θ x^2 + x)` & Frobenius Killer -/

noncomputable def enc2F (p : ℕ) [Fact p.Prime] (x : ASField p) : ASField p :=
  x ^ 4 + asTheta p * x ^ 2 + x

noncomputable def encF (p : ℕ) [Fact p.Prime] (x : ASField p) : ASField p × ASField p :=
  (x, enc2F p x)

/-- For `p ≥ 5`, `(x, y) ↦ encF p x + encF p y` has fiber size at most `4`. -/
theorem enc_sum_fiber_le_four (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (u v : ASField p) :
    ((Finset.univ : Finset (ASField p × ASField p)).filter fun xy =>
      xy.1 + xy.2 = u ∧ enc2F p xy.1 + enc2F p xy.2 = v).card ≤ 4 := by
  have : CharP (ASField p) p := asField_charP p
  set θ : ASField p := asTheta p
  set P : (ASField p)[X] := X ^ 4 + (C u - X) ^ 4 + C θ * (X ^ 2 + (C u - X) ^ 2) + C (u - v)
  have h2ne0 : (2 : ASField p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ASField p) = 0 := by simpa using h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ASField p) p 2).mp h2'
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hexp : P = C 2 * X ^ 4 + C (-4 * u) * X ^ 3 + C (6 * u ^ 2 + 2 * θ) * X ^ 2 +
      C (-4 * u ^ 3 - 2 * θ * u) * X + C (u ^ 4 + θ * u ^ 2 + u - v) := by
    simp only [P, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hcoeff4 : P.coeff 4 = 2 := by
    rw [hexp]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hP_ne0 : P ≠ 0 := fun h0 => h2ne0 (by rw [← hcoeff4, h0, coeff_zero])
  have hP_deg : P.natDegree ≤ 4 := by
    rw [hexp]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))))
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 2).trans (by omega))))
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 4))
      ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 3).trans (by omega))))
  have hcard_le : ((Finset.univ : Finset (ASField p × ASField p)).filter fun xy =>
      xy.1 + xy.2 = u ∧ enc2F p xy.1 + enc2F p xy.2 = v).card ≤ P.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      have hy : y = u - x := eq_sub_of_add_eq' hxy.1
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      simp only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
      have h2 := hxy.2
      rw [hy] at h2
      simp only [enc2F] at h2
      linear_combination h2
    · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hxeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      dsimp only at hxeq
      subst hxeq
      exact Prod.ext rfl (add_left_cancel (h1.1.trans h2.1.symm))
  exact hcard_le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))

private lemma asTheta_poly2_ne_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b c : ZMod p) (hc : c ≠ 0) :
    algebraMap (ZMod p) (ASField p) a * (asTheta p) ^ 2 +
    algebraMap (ZMod p) (ASField p) b * asTheta p +
    algebraMap (ZMod p) (ASField p) c ≠ 0 := by
  intro h0
  have hdim : (asPowerBasis p).dim = p := asPowerBasis_dim p
  have h0lt : 0 < (asPowerBasis p).dim := by rw [hdim]; omega
  have h1lt : 1 < (asPowerBasis p).dim := by rw [hdim]; omega
  have h2lt : 2 < (asPowerBasis p).dim := by rw [hdim]; omega
  have hrepr := congrArg (fun z => (asPowerBasis p).basis.repr z ⟨0, h0lt⟩) h0
  have hbasis : ∀ (k : ℕ) (hk : k < (asPowerBasis p).dim),
      (asTheta p) ^ k = (asPowerBasis p).basis ⟨k, hk⟩ := fun k hk => by
    rw [PowerBasis.coe_basis, asPowerBasis_gen]
  have hsum : algebraMap (ZMod p) (ASField p) a * (asTheta p) ^ 2 +
      algebraMap (ZMod p) (ASField p) b * asTheta p +
      algebraMap (ZMod p) (ASField p) c =
      a • (asPowerBasis p).basis ⟨2, h2lt⟩ +
      b • (asPowerBasis p).basis ⟨1, h1lt⟩ +
      c • (asPowerBasis p).basis ⟨0, h0lt⟩ := by
    simp only [Algebra.smul_def, ← hbasis 2 h2lt, ← hbasis 1 h1lt, ← hbasis 0 h0lt, pow_one, pow_zero, mul_one]
  rw [hsum] at hrepr
  simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, Finsupp.single_apply, Fin.mk.injEq, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply] at hrepr
  norm_num at hrepr
  exact hc hrepr

private lemma frob_pow_shift (p : ℕ) [Fact p.Prime] (r s : Fin p) (x : ASField p) :
    (x ^ (p ^ r.val)) ^ (p ^ ((s.val + p - r.val) % p)) = x ^ (p ^ s.val) := by
  rw [← pow_mul, ← pow_add]
  by_cases hrs : r.val ≤ s.val
  · have hmod : (s.val + p - r.val) % p = s.val - r.val := by
      have : s.val + p - r.val = (s.val - r.val) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show r.val + (s.val - r.val) = s.val by omega]
  · have hmod : (s.val + p - r.val) % p = s.val + p - r.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod, show r.val + (s.val + p - r.val) = s.val + p by omega, pow_add, pow_mul,
        asField_pow_card p]

private lemma frob_bijective (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Function.Bijective (fun x : ASField p => x ^ (p ^ k)) := by
  have hinj : Function.Injective (fun x : ASField p => x ^ (p ^ k)) := by
    intro x y hxy
    dsimp only at hxy
    have h0 : (x - y) ^ (p ^ k) = 0 := by
      rw [asField_pow_p_pow_sub p k x y, hxy, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- **Frobenius-Killing Lemma on `ASField p` (`p ≥ 5`)**:
Suppose `G ⊆ F × F` has `#G > 16 * p ^ ((p - 1) / 2) * p ^ p` and `f₁ : F → F` has NO fixed points.
Then `{(encF x₁ + encF x₂, encF (f₁ x₁) + encF (f₂ x₂)) : (x₁, x₂) ∈ G}` is NOT contained
in either Frobenius graph `{(y₁, y₂, c₁ y₁^(p^r), c₂ y₂^(p^s))}` or
`{(y₁, y₂, c₂ y₂^(p^s), c₁ y₁^(p^r))}` for ANY `c₁, c₂ ≠ 0`, `r, s : Fin p`! -/
theorem enc_curve_not_in_frob_graph (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (G : Finset (ASField p × ASField p)) (f₁ f₂ : ASField p → ASField p)
    (hno_fp : ∀ x, f₁ x ≠ x)
    (hG : 16 * p ^ ((p - 1) / 2) * p ^ p < #G)
    (c₁ c₂ : ASField p) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (r s : Fin p) :
    (¬ ∀ xy ∈ G,
        f₁ xy.1 + f₂ xy.2 = c₁ * (xy.1 + xy.2) ^ (p ^ r.val) ∧
        enc2F p (f₁ xy.1) + enc2F p (f₂ xy.2) = c₂ * (enc2F p xy.1 + enc2F p xy.2) ^ (p ^ s.val)) ∧
    (¬ ∀ xy ∈ G,
        f₁ xy.1 + f₂ xy.2 = c₂ * (enc2F p xy.1 + enc2F p xy.2) ^ (p ^ s.val) ∧
        enc2F p (f₁ xy.1) + enc2F p (f₂ xy.2) = c₁ * (xy.1 + xy.2) ^ (p ^ r.val)) := by
  have : CharP (ASField p) p := asField_charP p
  set θ : ASField p := asTheta p
  have hsum : ∑ α : ASField p, (G.filter fun xy => xy.2 = α).card = #G := by
    have h := Finset.sum_card_fiberwise_eq_card_filter G (Finset.univ : Finset (ASField p)) Prod.snd
    simpa using h
  obtain ⟨α, _, hα_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ASField p))
    (fun α => (G.filter fun xy => xy.2 = α).card) Finset.univ_nonempty
  set S₁ : Finset (ASField p) := (G.filter fun xy => xy.2 = α).image Prod.fst
  have hS1_card : 16 * p ^ ((p - 1) / 2) < #S₁ := by
    have h1 : #G ≤ p ^ p * (G.filter fun xy => xy.2 = α).card := by
      rw [← hsum]
      calc ∑ a : ASField p, (G.filter fun xy => xy.2 = a).card
          ≤ ∑ _a : ASField p, (G.filter fun xy => xy.2 = α).card := Finset.sum_le_sum fun a _ => hα_max a (Finset.mem_univ a)
        _ = Fintype.card (ASField p) * (G.filter fun xy => xy.2 = α).card := by simp
        _ = p ^ p * (G.filter fun xy => xy.2 = α).card := by rw [card_asField p]
    have h2 : #S₁ = (G.filter fun xy => xy.2 = α).card := by
      apply Finset.card_image_of_injOn
      intro ⟨x₁, y₁⟩ h1' ⟨x₂, y₂⟩ h2' hxeq
      dsimp only at hxeq
      have hy1 : y₁ = α := (Finset.mem_filter.mp h1').2
      have hy2 : y₂ = α := (Finset.mem_filter.mp h2').2
      exact Prod.ext hxeq (hy1.trans hy2.symm)
    rw [h2]
    have hmul : 16 * p ^ ((p - 1) / 2) * p ^ p < p ^ p * (G.filter fun xy => xy.2 = α).card := lt_of_lt_of_le hG h1
    rw [mul_comm (p ^ p)] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hS1_mem : ∀ x ∈ S₁, (x, α) ∈ G := by
    intro x hx
    obtain ⟨⟨x', y'⟩, hxy, hxeq⟩ := Finset.mem_image.mp hx
    dsimp only at hxeq
    have hy' : y' = α := (Finset.mem_filter.mp hxy).2
    rw [← hxeq, ← hy']
    exact (Finset.mem_filter.mp hxy).1
  set β : ASField p := f₂ α
  have henc_frob : ∀ (t : Fin p) (x : ASField p),
      (enc2F p x) ^ (p ^ t.val) =
        (x ^ (p ^ t.val)) ^ 4 + (θ + (t.val : ASField p)) * (x ^ (p ^ t.val)) ^ 2 + x ^ (p ^ t.val) := by
    intro t x
    simp only [enc2F]
    rw [asField_pow_p_pow_add, asField_pow_p_pow_add, mul_pow, asTheta_pow_p_pow,
        ← pow_mul, ← pow_mul, mul_comm 4, mul_comm 2, pow_mul, pow_mul]
  have hroots_contrad : ∀ (k : ℕ) (P : (ASField p)[X]), P ≠ 0 → P.natDegree ≤ 16 * p ^ ((p - 1) / 2) →
      (∀ x ∈ S₁, P.eval (x ^ (p ^ k)) = 0) → False := by
    intro k P hP0 hPdeg heval
    have hsub : S₁.image (fun x => x ^ (p ^ k)) ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      exact heval x hx
    have hcard : #S₁ ≤ P.natDegree := by
      calc #S₁ = #(S₁.image (fun x => x ^ (p ^ k))) :=
            (Finset.card_image_of_injective S₁ (frob_bijective p k).1).symm
        _ ≤ #P.roots.toFinset := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hdeg_C_mul_X_pow : ∀ (a : ASField p) (n : ℕ), (C a * X ^ n : (ASField p)[X]).natDegree ≤ n := fun a n =>
    (natDegree_C_mul_le a (X ^ n)).trans (natDegree_X_pow_le n)
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  constructor
  · -- CASE A
    intro hA
    set d : ASField p := c₁ * α ^ (p ^ r.val) - β
    have hf1_eq : ∀ x ∈ S₁, f₁ x = c₁ * x ^ (p ^ r.val) + d := by
      intro x hx
      have h1 := (hA (x, α) (hS1_mem x hx)).1
      rw [asField_pow_p_pow_add, mul_add] at h1
      linear_combination h1
    have he2_eq : ∀ x ∈ S₁,
        enc2F p (c₁ * x ^ (p ^ r.val) + d) + enc2F p β =
        c₂ * ((x ^ (p ^ s.val)) ^ 4 + (θ + (s.val : ASField p)) * (x ^ (p ^ s.val)) ^ 2 +
              x ^ (p ^ s.val) + (enc2F p α) ^ (p ^ s.val)) := by
      intro x hx
      have h2 := (hA (x, α) (hS1_mem x hx)).2
      rw [hf1_eq x hx, asField_pow_p_pow_add, henc_frob s x] at h2
      simpa only [add_assoc] using h2
    by_cases hrs : r = s
    · subst hrs
      set P : (ASField p)[X] :=
        (C c₁ * X + C d) ^ 4 + C θ * (C c₁ * X + C d) ^ 2 + (C c₁ * X + C d) + C (enc2F p β) -
        C c₂ * (X ^ 4 + C (θ + (r.val : ASField p)) * X ^ 2 + X + C ((enc2F p α) ^ (p ^ r.val)))
      have hP_eval : ∀ x ∈ S₁, P.eval (x ^ (p ^ r.val)) = 0 := by
        intro x hx
        have h2 := he2_eq x hx
        simp only [P, enc2F, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h2 ⊢
        linear_combination h2
      have hP_exp : P =
          C (c₁ ^ 4 - c₂) * X ^ 4 +
          C (4 * c₁ ^ 3 * d) * X ^ 3 +
          C (6 * c₁ ^ 2 * d ^ 2 + θ * c₁ ^ 2 - c₂ * (θ + (r.val : ASField p))) * X ^ 2 +
          C (4 * c₁ * d ^ 3 + 2 * θ * c₁ * d + c₁ - c₂) * X +
          C (d ^ 4 + θ * d ^ 2 + d + enc2F p β - c₂ * (enc2F p α) ^ (p ^ r.val)) := by
        simp only [P, map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      have hP_deg : P.natDegree ≤ 16 * p ^ ((p - 1) / 2) := by
        have h4 : P.natDegree ≤ 4 := by
          rw [hP_exp]
          refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
          refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))))
          refine (natDegree_add_le _ _).trans (max_le ?_ ((hdeg_C_mul_X_pow _ 2).trans (by omega)))
          exact (natDegree_add_le _ _).trans (max_le (hdeg_C_mul_X_pow _ 4) ((hdeg_C_mul_X_pow _ 3).trans (by omega)))
        have h1 : 1 ≤ p ^ ((p - 1) / 2) := Nat.one_le_pow _ _ hp_pos
        omega
      have hP0 : P = 0 := by
        by_contra hne0; exact hroots_contrad r.val P hne0 hP_deg hP_eval
      have h4ne0 : (4 : ASField p) ≠ 0 := by
        intro h4
        have hdvd : p ∣ 4 := (CharP.cast_eq_zero_iff (ASField p) p 4).mp (by simpa using h4)
        have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        omega
      have hd0 : d = 0 := by
        have h := congrArg (fun Q : (ASField p)[X] => Q.coeff 3) hP0
        rw [hP_exp] at h
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
        norm_num at h
        rcases h with (h4 | hc1) | hd
        · exact absurd h4 h4ne0
        · exact absurd hc1 hc₁
        · exact hd
      have hc4 : c₁ ^ 4 - c₂ = 0 := by
        have h := congrArg (fun Q : (ASField p)[X] => Q.coeff 4) hP0
        rw [hP_exp] at h
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
        norm_num at h; exact h
      have hc1' : 4 * c₁ * d ^ 3 + 2 * θ * c₁ * d + c₁ - c₂ = 0 := by
        have h := congrArg (fun Q : (ASField p)[X] => Q.coeff 1) hP0
        rw [hP_exp] at h
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
        norm_num at h; exact h
      have hc2' : 6 * c₁ ^ 2 * d ^ 2 + θ * c₁ ^ 2 - c₂ * (θ + (r.val : ASField p)) = 0 := by
        have h := congrArg (fun Q : (ASField p)[X] => Q.coeff 2) hP0
        rw [hP_exp] at h
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
        norm_num at h; exact h
      rw [hd0] at hc1' hc2'
      have hc2_eq : c₂ = c₁ := by linear_combination -hc1'
      have hc1_cube : c₁ ^ 3 = 1 := by
        have h1 : c₁ * (c₁ ^ 3 - 1) = 0 := by linear_combination hc4 + hc2_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc₁)
      have hθ_rel : θ * (c₁ - 1) = (r.val : ASField p) := by
        have h1 : c₁ * (θ * (c₁ - 1) - (r.val : ASField p)) = 0 := by
          rw [hc2_eq] at hc2'; linear_combination hc2'
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc₁)
      have hr0 : (r.val : ZMod p) = 0 := by
        by_contra hrne
        have hpoly : algebraMap (ZMod p) (ASField p) (3 * (r.val : ZMod p)) * θ ^ 2 +
            algebraMap (ZMod p) (ASField p) (3 * (r.val : ZMod p) ^ 2) * θ +
            algebraMap (ZMod p) (ASField p) ((r.val : ZMod p) ^ 3) = 0 := by
          simp only [map_mul, map_pow, map_natCast, map_ofNat]
          have hcube : (θ * c₁) ^ 3 = θ ^ 3 := by rw [mul_pow, hc1_cube, mul_one]
          have hθc : θ * c₁ = θ + (r.val : ASField p) := by linear_combination hθ_rel
          rw [hθc] at hcube
          linear_combination hcube
        exact asTheta_poly2_ne_zero p hp5 _ _ _ (pow_ne_zero 3 hrne) hpoly
      have hr_zero : r.val = 0 := by
        have hmod : r.val % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff r.val p).mp hr0)
        rw [Nat.mod_eq_of_lt r.isLt] at hmod
        exact hmod
      have hθ_ne0 : θ ≠ 0 := by
        intro h0
        have h := asTheta_pow_p p
        rw [show asTheta p = θ from rfl, h0, zero_pow hp_pos.ne', zero_add] at h
        exact zero_ne_one h
      have hc1_one : c₁ = 1 := by
        rw [hr_zero, Nat.cast_zero] at hθ_rel
        exact sub_eq_zero.mp ((mul_eq_zero.mp hθ_rel).resolve_left hθ_ne0)
      have hS1_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀⟩ := hS1_ne
      have hfp : f₁ x₀ = x₀ := by
        have := hf1_eq x₀ hx₀
        rw [hc1_one, hr_zero, pow_zero, pow_one, one_mul, hd0, add_zero] at this
        exact this
      exact hno_fp x₀ hfp
    · -- Subcase A2: `r ≠ s`
      set k := (s.val + p - r.val) % p
      have hk_pos : 1 ≤ k := by
        have hne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
        by_cases hlt : r.val < s.val
        · have : s.val + p - r.val = (s.val - r.val) + p := by omega
          rw [show k = (s.val + p - r.val) % p from rfl, this, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show k = (s.val + p - r.val) % p from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hk_lt : k < p := Nat.mod_lt _ hp_pos
      by_cases hkle : k ≤ (p - 1) / 2
      · set m := p ^ k
        have hm5 : 5 ≤ m := by
          calc 5 ≤ p := hp5
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp_pos hk_pos
        set Q : (ASField p)[X] :=
          C c₂ * (X ^ (4 * m) + C (θ + (s.val : ASField p)) * X ^ (2 * m) + X ^ m + C ((enc2F p α) ^ (p ^ s.val))) -
          ((C c₁ * X + C d) ^ 4 + C θ * (C c₁ * X + C d) ^ 2 + (C c₁ * X + C d) + C (enc2F p β))
        have hQ_eval : ∀ x ∈ S₁, Q.eval (x ^ (p ^ r.val)) = 0 := by
          intro x hx
          have h2 := he2_eq x hx
          have hshift : (x ^ (p ^ r.val)) ^ m = x ^ (p ^ s.val) := frob_pow_shift p r s x
          simp only [Q, enc2F, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h2 ⊢
          have h4m : (x ^ p ^ r.val) ^ (4 * m) = (x ^ p ^ s.val) ^ 4 := by
            rw [mul_comm 4 m, pow_mul, hshift]
          have h2m : (x ^ p ^ r.val) ^ (2 * m) = (x ^ p ^ s.val) ^ 2 := by
            rw [mul_comm 2 m, pow_mul, hshift]
          rw [h4m, h2m, hshift]
          linear_combination -h2
        have hQ_low_deg : (((C c₁ * X + C d) ^ 4 + C θ * (C c₁ * X + C d) ^ 2 +
            (C c₁ * X + C d) + C (enc2F p β) : (ASField p)[X])).natDegree ≤ 4 := by
          have hlin : (C c₁ * X + C d : (ASField p)[X]).natDegree ≤ 1 :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by rw [natDegree_C]; omega))
          refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
          refine (natDegree_add_le _ _).trans (max_le ?_ (hlin.trans (by omega)))
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (natDegree_pow_le).trans (by omega)
          · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by omega))
        have hQ_rest_deg : (C c₂ * (C (θ + (s.val : ASField p)) * X ^ (2 * m) + X ^ m + C ((enc2F p α) ^ (p ^ s.val))) -
            ((C c₁ * X + C d) ^ 4 + C θ * (C c₁ * X + C d) ^ 2 + (C c₁ * X + C d) + C (enc2F p β)) : (ASField p)[X]).natDegree < 4 * m := by
          refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by omega))
          refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
          refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [natDegree_C]; omega))
          refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt (hdeg_C_mul_X_pow _ (2 * m)) (by omega)
          · exact lt_of_le_of_lt (natDegree_X_pow_le m) (by omega)
        have hQ_split : Q = C c₂ * X ^ (4 * m) +
            (C c₂ * (C (θ + (s.val : ASField p)) * X ^ (2 * m) + X ^ m + C ((enc2F p α) ^ (p ^ s.val))) -
            ((C c₁ * X + C d) ^ 4 + C θ * (C c₁ * X + C d) ^ 2 + (C c₁ * X + C d) + C (enc2F p β))) := by
          simp only [Q]; ring
        have hQ_coeff : Q.coeff (4 * m) = c₂ := by
          rw [hQ_split, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
              coeff_eq_zero_of_natDegree_lt hQ_rest_deg, add_zero]
        have hQ_ne0 : Q ≠ 0 := fun h0 => hc₂ (by rw [← hQ_coeff, h0, coeff_zero])
        have hQ_deg : Q.natDegree ≤ 16 * p ^ ((p - 1) / 2) := by
          have h1 : (C c₂ * X ^ (4 * m) : (ASField p)[X]).natDegree ≤ 4 * m := hdeg_C_mul_X_pow c₂ (4 * m)
          have h2 : Q.natDegree ≤ 4 * m := by
            rw [hQ_split]; exact (natDegree_add_le _ _).trans (max_le h1 hQ_rest_deg.le)
          have hmp : m ≤ p ^ ((p - 1) / 2) := Nat.pow_le_pow_right hp_pos hkle
          omega
        exact hroots_contrad r.val Q hQ_ne0 hQ_deg hQ_eval
      · set k' := (r.val + p - s.val) % p
        have hk'_eq : k' = p - k := by
          have hne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
          by_cases hlt : r.val < s.val
          · have hk1 : k = s.val - r.val := by
              have : s.val + p - r.val = (s.val - r.val) + p := by omega
              rw [show k = (s.val + p - r.val) % p from rfl, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hk2 : k' = r.val + p - s.val := Nat.mod_eq_of_lt (by omega)
            omega
          · have hk1 : k = s.val + p - r.val := Nat.mod_eq_of_lt (by omega)
            have hk2 : k' = r.val - s.val := by
              have : r.val + p - s.val = (r.val - s.val) + p := by omega
              rw [show k' = (r.val + p - s.val) % p from rfl, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        have hk'_pos : 1 ≤ k' := by omega
        have hk'_le : k' ≤ (p - 1) / 2 := by omega
        set m := p ^ k'
        have hm5 : 5 ≤ m := by
          calc 5 ≤ p := hp5
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k' := Nat.pow_le_pow_right hp_pos hk'_pos
        set Q' : (ASField p)[X] :=
          (C c₁ * X ^ m + C d) ^ 4 + C θ * (C c₁ * X ^ m + C d) ^ 2 + (C c₁ * X ^ m + C d) + C (enc2F p β) -
          C c₂ * (X ^ 4 + C (θ + (s.val : ASField p)) * X ^ 2 + X + C ((enc2F p α) ^ (p ^ s.val)))
        have hQ'_eval : ∀ x ∈ S₁, Q'.eval (x ^ (p ^ s.val)) = 0 := by
          intro x hx
          have h2 := he2_eq x hx
          have hshift : (x ^ (p ^ s.val)) ^ m = x ^ (p ^ r.val) := frob_pow_shift p s r x
          simp only [Q', enc2F, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, hshift] at h2 ⊢
          linear_combination h2
        have hQ'_split : Q' = C (c₁ ^ 4) * X ^ (4 * m) +
            (C (4 * c₁ ^ 3 * d) * X ^ (3 * m) + C (6 * c₁ ^ 2 * d ^ 2 + θ * c₁ ^ 2) * X ^ (2 * m) +
             C (4 * c₁ * d ^ 3 + 2 * θ * c₁ * d + c₁) * X ^ m +
             C (d ^ 4 + θ * d ^ 2 + d + enc2F p β) -
             C c₂ * (X ^ 4 + C (θ + (s.val : ASField p)) * X ^ 2 + X + C ((enc2F p α) ^ (p ^ s.val)))) := by
          have hp4 : (X ^ m : (ASField p)[X]) ^ 4 = X ^ (4 * m) := by rw [← pow_mul, mul_comm]
          have hp3 : (X ^ m : (ASField p)[X]) ^ 3 = X ^ (3 * m) := by rw [← pow_mul, mul_comm]
          have hp2 : (X ^ m : (ASField p)[X]) ^ 2 = X ^ (2 * m) := by rw [← pow_mul, mul_comm]
          simp only [Q', map_add, map_mul, map_pow, map_ofNat]
          linear_combination C (c₁ ^ 4) * hp4 + C (4 * c₁ ^ 3 * d) * hp3 + C (6 * c₁ ^ 2 * d ^ 2 + θ * c₁ ^ 2) * hp2
        have hQ'_rest_deg :
            (C (4 * c₁ ^ 3 * d) * X ^ (3 * m) + C (6 * c₁ ^ 2 * d ^ 2 + θ * c₁ ^ 2) * X ^ (2 * m) +
             C (4 * c₁ * d ^ 3 + 2 * θ * c₁ * d + c₁) * X ^ m +
             C (d ^ 4 + θ * d ^ 2 + d + enc2F p β) -
             C c₂ * (X ^ 4 + C (θ + (s.val : ASField p)) * X ^ 2 + X + C ((enc2F p α) ^ (p ^ s.val))) : (ASField p)[X]).natDegree < 4 * m := by
          refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
          · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [natDegree_C]; omega))
            refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt (hdeg_C_mul_X_pow _ m) (by omega)))
            exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
              (lt_of_le_of_lt (hdeg_C_mul_X_pow _ (3 * m)) (by omega))
              (lt_of_le_of_lt (hdeg_C_mul_X_pow _ (2 * m)) (by omega)))
          · refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
            refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [natDegree_C]; omega))
            refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt natDegree_X_le (by omega)))
            exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
              (lt_of_le_of_lt (natDegree_X_pow_le 4) (by omega))
              (lt_of_le_of_lt (hdeg_C_mul_X_pow _ 2) (by omega)))
        have hQ'_coeff : Q'.coeff (4 * m) = c₁ ^ 4 := by
          rw [hQ'_split, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
              coeff_eq_zero_of_natDegree_lt hQ'_rest_deg, add_zero]
        have hQ'_ne0 : Q' ≠ 0 := fun h0 => (pow_ne_zero 4 hc₁) (by rw [← hQ'_coeff, h0, coeff_zero])
        have hQ'_deg : Q'.natDegree ≤ 16 * p ^ ((p - 1) / 2) := by
          have h1 : Q'.natDegree ≤ 4 * m := by
            rw [hQ'_split]
            exact (natDegree_add_le _ _).trans (max_le (hdeg_C_mul_X_pow _ (4 * m)) hQ'_rest_deg.le)
          have hmp : m ≤ p ^ ((p - 1) / 2) := Nat.pow_le_pow_right hp_pos hk'_le
          omega
        exact hroots_contrad s.val Q' hQ'_ne0 hQ'_deg hQ'_eval
  · -- CASE B
    intro hB
    set d' : ASField p := c₂ * (enc2F p α) ^ (p ^ s.val) - β
    have hf1_eq : ∀ x ∈ S₁,
        f₁ x = c₂ * ((x ^ (p ^ s.val)) ^ 4 + (θ + (s.val : ASField p)) * (x ^ (p ^ s.val)) ^ 2 + x ^ (p ^ s.val)) + d' := by
      intro x hx
      have h1 := (hB (x, α) (hS1_mem x hx)).1
      rw [asField_pow_p_pow_add, henc_frob s x, mul_add] at h1
      linear_combination h1
    have he2_eq : ∀ x ∈ S₁,
        enc2F p (c₂ * ((x ^ (p ^ s.val)) ^ 4 + (θ + (s.val : ASField p)) * (x ^ (p ^ s.val)) ^ 2 + x ^ (p ^ s.val)) + d') +
          enc2F p β = c₁ * x ^ (p ^ r.val) + c₁ * α ^ (p ^ r.val) := by
      intro x hx
      have h2 := (hB (x, α) (hS1_mem x hx)).2
      dsimp only at h2
      rw [hf1_eq x hx, asField_pow_p_pow_add, mul_add c₁] at h2
      simpa only [β] using h2
    set k := (r.val + p - s.val) % p
    have hk_lt : k < p := Nat.mod_lt _ hp_pos
    by_cases hkle : k ≤ (p - 1) / 2
    · set m := p ^ k
      set U : (ASField p)[X] := C c₂ * (X ^ 4 + C (θ + (s.val : ASField p)) * X ^ 2 + X) + C d'
      set E : (ASField p)[X] := U ^ 4 + C θ * U ^ 2 + U + C (enc2F p β - c₁ * α ^ (p ^ r.val))
      set R : (ASField p)[X] := E - C c₁ * X ^ m
      have hR_eval : ∀ x ∈ S₁, R.eval (x ^ (p ^ s.val)) = 0 := by
        intro x hx
        have h2 := he2_eq x hx
        have hshift : (x ^ (p ^ s.val)) ^ m = x ^ (p ^ r.val) := frob_pow_shift p s r x
        simp only [R, E, U, enc2F, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, hshift] at h2 ⊢
        linear_combination h2
      have hU_split : U = C c₂ * X ^ 4 + (C (c₂ * (θ + (s.val : ASField p))) * X ^ 2 + C c₂ * X + C d') := by
        simp only [U, map_mul]; ring
      have hU_rest_deg : (C (c₂ * (θ + (s.val : ASField p))) * X ^ 2 + C c₂ * X + C d' : (ASField p)[X]).natDegree < 4 := by
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [natDegree_C]; omega))
        exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
          (lt_of_le_of_lt (hdeg_C_mul_X_pow _ 2) (by omega))
          (lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by omega)))
      have hU_deg : U.natDegree = 4 := by
        rw [hU_split, natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_C_mul_X_pow 4 c₂ hc₂
        · rw [natDegree_C_mul_X_pow 4 c₂ hc₂]; exact hU_rest_deg
      have hU_lc : U.leadingCoeff = c₂ := by
        rw [← coeff_natDegree, hU_deg, hU_split, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
            coeff_eq_zero_of_natDegree_lt hU_rest_deg, add_zero]
      have hU4_deg : (U ^ 4).natDegree = 16 := by rw [natDegree_pow, hU_deg]
      have hE_low : (C θ * U ^ 2 + U + C (enc2F p β - c₁ * α ^ (p ^ r.val)) : (ASField p)[X]).natDegree < 16 := by
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [natDegree_C]; omega))
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [hU_deg]; omega))
        exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow, hU_deg])) (by omega)
      have hE_eq : E = U ^ 4 + (C θ * U ^ 2 + U + C (enc2F p β - c₁ * α ^ (p ^ r.val))) := by
        dsimp only [E]; abel
      have hE_deg : E.natDegree = 16 := by
        rw [hE_eq, natDegree_add_eq_left_of_natDegree_lt (by rw [hU4_deg]; exact hE_low), hU4_deg]
      have hE_coeff16 : E.coeff 16 = c₂ ^ 4 := by
        rw [hE_eq, coeff_add, coeff_eq_zero_of_natDegree_lt hE_low, add_zero, ← hU4_deg,
            coeff_natDegree, leadingCoeff_pow, hU_lc]
      have hm_ne16 : m ≠ 16 := by
        intro h16
        have hodd : m % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hp_odd))
        omega
      have hR_ne0 : R ≠ 0 := by
        intro h0
        rcases lt_or_gt_of_ne hm_ne16 with hlt | hgt
        · have hc := congrArg (fun Q : (ASField p)[X] => Q.coeff 16) h0
          simp only [R, coeff_sub, coeff_zero, hE_coeff16, coeff_C_mul, coeff_X_pow] at hc
          rw [if_neg (by omega : 16 ≠ m), mul_zero, sub_zero] at hc
          exact pow_ne_zero 4 hc₂ hc
        · have hc := congrArg (fun Q : (ASField p)[X] => Q.coeff m) h0
          simp only [R, coeff_sub, coeff_zero, coeff_C_mul, coeff_X_pow_self, mul_one] at hc
          rw [coeff_eq_zero_of_natDegree_lt (by rw [hE_deg]; exact hgt), zero_sub, neg_eq_zero] at hc
          exact hc₁ hc
      have hR_deg : R.natDegree ≤ 16 * p ^ ((p - 1) / 2) := by
        have h1 : R.natDegree ≤ max 16 m :=
          (natDegree_sub_le _ _).trans (max_le (by rw [hE_deg]; exact le_max_left 16 m)
            ((hdeg_C_mul_X_pow c₁ m).trans (le_max_right 16 m)))
        have hmp : m ≤ p ^ ((p - 1) / 2) := Nat.pow_le_pow_right hp_pos hkle
        have h1p : 1 ≤ p ^ ((p - 1) / 2) := Nat.one_le_pow _ _ hp_pos
        omega
      exact hroots_contrad s.val R hR_ne0 hR_deg hR_eval
    · set k' := (s.val + p - r.val) % p
      have hne_rs : r.val ≠ s.val := by
        intro h
        have hk0 : k = 0 := by
          rw [show k = (r.val + p - s.val) % p from rfl, h, show s.val + p - s.val = p by omega, Nat.mod_self]
        omega
      have hk'_pos : 1 ≤ k' := by
        by_cases hlt : r.val < s.val
        · have : s.val + p - r.val = (s.val - r.val) + p := by omega
          rw [show k' = (s.val + p - r.val) % p from rfl, this, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show k' = (s.val + p - r.val) % p from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hk'_le : k' ≤ (p - 1) / 2 := by
        by_cases hlt : r.val < s.val
        · have hk1 : k = r.val + p - s.val := Nat.mod_eq_of_lt (by omega)
          have hk2 : k' = s.val - r.val := by
            have : s.val + p - r.val = (s.val - r.val) + p := by omega
            rw [show k' = (s.val + p - r.val) % p from rfl, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hk1 : k = r.val - s.val := by
            have : r.val + p - s.val = (r.val - s.val) + p := by omega
            rw [show k = (r.val + p - s.val) % p from rfl, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hk2 : k' = s.val + p - r.val := Nat.mod_eq_of_lt (by omega)
          omega
      set m := p ^ k'
      have hm5 : 5 ≤ m := by
        calc 5 ≤ p := hp5
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k' := Nat.pow_le_pow_right hp_pos hk'_pos
      set U' : (ASField p)[X] := C c₂ * (X ^ (4 * m) + C (θ + (s.val : ASField p)) * X ^ (2 * m) + X ^ m) + C d'
      set R' : (ASField p)[X] := U' ^ 4 + C θ * U' ^ 2 + U' + C (enc2F p β - c₁ * α ^ (p ^ r.val)) - C c₁ * X
      have hR'_eval : ∀ x ∈ S₁, R'.eval (x ^ (p ^ r.val)) = 0 := by
        intro x hx
        have h2 := he2_eq x hx
        have hshift : (x ^ (p ^ r.val)) ^ m = x ^ (p ^ s.val) := frob_pow_shift p r s x
        have h4m : (x ^ p ^ r.val) ^ (4 * m) = (x ^ p ^ s.val) ^ 4 := by
          rw [mul_comm 4 m, pow_mul, hshift]
        have h2m : (x ^ p ^ r.val) ^ (2 * m) = (x ^ p ^ s.val) ^ 2 := by
          rw [mul_comm 2 m, pow_mul, hshift]
        simp only [R', U', enc2F, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, h4m, h2m, hshift] at h2 ⊢
        linear_combination h2
      have hU'_split : U' = C c₂ * X ^ (4 * m) +
          (C (c₂ * (θ + (s.val : ASField p))) * X ^ (2 * m) + C c₂ * X ^ m + C d') := by
        simp only [U', map_mul]; ring
      have hU'_rest_deg :
          (C (c₂ * (θ + (s.val : ASField p))) * X ^ (2 * m) + C c₂ * X ^ m + C d' : (ASField p)[X]).natDegree < 4 * m := by
        have hd1 : (C (c₂ * (θ + (s.val : ASField p))) * X ^ (2 * m) : (ASField p)[X]).natDegree < 4 * m :=
          lt_of_le_of_lt (hdeg_C_mul_X_pow _ (2 * m)) (by omega)
        have hd2 : (C c₂ * X ^ m : (ASField p)[X]).natDegree < 4 * m :=
          lt_of_le_of_lt (hdeg_C_mul_X_pow _ m) (by omega)
        have hd3 : (C d' : (ASField p)[X]).natDegree < 4 * m := by rw [natDegree_C]; omega
        exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hd1 hd2)) hd3)
      have hU'_deg : U'.natDegree = 4 * m := by
        rw [hU'_split, natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_C_mul_X_pow (4 * m) c₂ hc₂
        · rw [natDegree_C_mul_X_pow (4 * m) c₂ hc₂]; exact hU'_rest_deg
      have hR'_eq : R' = U' ^ 4 + (C θ * U' ^ 2 + U' + C (enc2F p β - c₁ * α ^ (p ^ r.val)) - C c₁ * X) := by
        dsimp only [R']; abel
      have hU'4_deg : (U' ^ 4).natDegree = 16 * m := by rw [natDegree_pow, hU'_deg]; ring
      have hR'_low : (C θ * U' ^ 2 + U' + C (enc2F p β - c₁ * α ^ (p ^ r.val)) - C c₁ * X : (ASField p)[X]).natDegree < 16 * m := by
        have hd1 : (C θ * U' ^ 2 : (ASField p)[X]).natDegree < 16 * m :=
          lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow, hU'_deg])) (by omega)
        have hd2 : U'.natDegree < 16 * m := by rw [hU'_deg]; omega
        have hd3 : (C (enc2F p β - c₁ * α ^ (p ^ r.val)) : (ASField p)[X]).natDegree < 16 * m := by rw [natDegree_C]; omega
        have hd4 : (C c₁ * X : (ASField p)[X]).natDegree < 16 * m :=
          lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by omega)
        exact lt_of_le_of_lt (natDegree_sub_le _ _)
          (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hd1 hd2)) hd3)) hd4)
      have hR'_deg_eq : R'.natDegree = 16 * m := by
        rw [hR'_eq, natDegree_add_eq_left_of_natDegree_lt (by rw [hU'4_deg]; exact hR'_low), hU'4_deg]
      have hR'_ne0 : R' ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hR'_deg_eq; omega
      have hR'_deg : R'.natDegree ≤ 16 * p ^ ((p - 1) / 2) := by
        rw [hR'_deg_eq]
        exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right hp_pos hk'_le)
      exact hroots_contrad r.val R' hR'_ne0 hR'_deg hR'_eval

end LeafDCZ14


end Mod_LeafD_CZ14_SumProd

section Mod_LeafD_CZ14_NMExt

open scoped BigOperators Pointwise Classical
open Polynomial Finset LeafDAS LeafDCZ14

namespace LeafDCZ14NM

/- ### Part 1: Collision Energy & BSG Doubling Helpers -/

/-- Additive collision energy `∑_z r(z)^2`. -/
def addEnergy {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) : ℕ :=
  ∑ z ∈ A + B, (((A ×ˢ B).filter fun p => p.1 + p.2 = z).card) ^ 2

/-- Multiplicative collision energy `∑_z r(z)^2`. -/
def mulEnergy {G : Type*} [CommGroup G] [DecidableEq G] (A B : Finset G) : ℕ :=
  ∑ z ∈ A * B, (((A ×ˢ B).filter fun p => p.1 * p.2 = z).card) ^ 2

lemma addEnergy_eq_sum_fiber {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    addEnergy A B = ∑ p ∈ A ×ˢ B, ((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2).card := by
  unfold addEnergy
  have h1 : ∀ z ∈ A + B,
      (((A ×ˢ B).filter fun p => p.1 + p.2 = z).card) ^ 2 =
      ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = z),
        ((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2).card := by
    intro z _
    calc (((A ×ˢ B).filter fun p => p.1 + p.2 = z).card) ^ 2
        = ((A ×ˢ B).filter fun p => p.1 + p.2 = z).card *
          ((A ×ˢ B).filter fun p => p.1 + p.2 = z).card := sq _
      _ = ∑ _p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = z),
            ((A ×ˢ B).filter fun q => q.1 + q.2 = z).card := by simp
      _ = ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = z),
            ((A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2).card := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl h1]
  have hmaps : ∀ p ∈ A ×ˢ B, p.1 + p.2 ∈ A + B := fun p hp =>
    Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  exact Finset.sum_fiberwise_of_maps_to hmaps _

lemma mulEnergy_eq_sum_fiber {G : Type*} [CommGroup G] [DecidableEq G] (A B : Finset G) :
    mulEnergy A B = ∑ p ∈ A ×ˢ B, ((A ×ˢ B).filter fun q => q.1 * q.2 = p.1 * p.2).card := by
  unfold mulEnergy
  have h1 : ∀ z ∈ A * B,
      (((A ×ˢ B).filter fun p => p.1 * p.2 = z).card) ^ 2 =
      ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
        ((A ×ˢ B).filter fun q => q.1 * q.2 = p.1 * p.2).card := by
    intro z _
    calc (((A ×ˢ B).filter fun p => p.1 * p.2 = z).card) ^ 2
        = ((A ×ˢ B).filter fun p => p.1 * p.2 = z).card *
          ((A ×ˢ B).filter fun p => p.1 * p.2 = z).card := sq _
      _ = ∑ _p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
            ((A ×ˢ B).filter fun q => q.1 * q.2 = z).card := by simp
      _ = ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 * p.2 = z),
            ((A ×ˢ B).filter fun q => q.1 * q.2 = p.1 * p.2).card := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl h1]
  have hmaps : ∀ p ∈ A ×ˢ B, p.1 * p.2 ∈ A * B := fun p hp =>
    Finset.mul_mem_mul (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  exact Finset.sum_fiberwise_of_maps_to hmaps _

/-- Pure-`ℕ` Markov peeling from collision energy to a high-mass subset with uniform fiber bound. -/
lemma peel_heavy_of_sum_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Ω : Finset α) (f : α → β) (M γ : ℝ) (hM : 0 < M) (hγ : 0 < γ)
    (hE : ((∑ x ∈ Ω, (Ω.filter fun y => f y = f x).card : ℕ) : ℝ) ≤ (#Ω : ℝ) ^ 2 / M) :
    let Good := Ω.filter fun x => ((Ω.filter fun y => f y = f x).card : ℝ) ≤ (#Ω : ℝ) * γ / M
    (#(Ω \ Good) : ℝ) ≤ (#Ω : ℝ) / γ ∧
    ∀ z : β, ((Good.filter fun x => f x = z).card : ℝ) ≤ (#Ω : ℝ) * γ / M := by
  intro Good
  constructor
  · have hmarkov : (#(Ω \ Good) : ℝ) * ((#Ω : ℝ) * γ / M) ≤ (#Ω : ℝ) ^ 2 / M := by
      calc (#(Ω \ Good) : ℝ) * ((#Ω : ℝ) * γ / M)
          = ∑ _x ∈ Ω \ Good, ((#Ω : ℝ) * γ / M) := by simp
        _ ≤ ∑ x ∈ Ω \ Good, ((Ω.filter fun y => f y = f x).card : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hnot : ¬ ((Ω.filter fun y => f y = f x).card : ℝ) ≤ (#Ω : ℝ) * γ / M := fun hle =>
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hle⟩)
            linarith
        _ ≤ ∑ x ∈ Ω, ((Ω.filter fun y => f y = f x).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (#Ω : ℝ) ^ 2 / M := by simpa only [Nat.cast_sum] using hE
    by_cases hΩ0 : #Ω = 0
    · simp [Finset.card_eq_zero.mp hΩ0]
    · have hΩpos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΩ0)
      have hfac_pos : 0 < (#Ω : ℝ) * γ / M := div_pos (mul_pos hΩpos hγ) hM
      have hmul : (#(Ω \ Good) : ℝ) * ((#Ω : ℝ) * γ / M) ≤ ((#Ω : ℝ) / γ) * ((#Ω : ℝ) * γ / M) := by
        have hrhs : ((#Ω : ℝ) / γ) * ((#Ω : ℝ) * γ / M) = (#Ω : ℝ) ^ 2 / M := by
          rw [div_mul_div_comm,
              show (#Ω : ℝ) * ((#Ω : ℝ) * γ) = (#Ω : ℝ) ^ 2 * γ by ring,
              show γ * M = M * γ by ring,
              mul_div_mul_right _ _ hγ.ne']
        linarith
      exact le_of_mul_le_mul_right hmul hfac_pos
  · intro z
    by_cases hne : (Good.filter fun x => f x = z).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx0_good : x₀ ∈ Good := (Finset.mem_filter.mp hx₀).1
      have hx0_eq : f x₀ = z := (Finset.mem_filter.mp hx₀).2
      have hsub : Good.filter (fun x => f x = z) ⊆ Ω.filter (fun y => f y = f x₀) := by
        intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ (Finset.mem_filter.mp hy).1,
          (Finset.mem_filter.mp hy).2.trans hx0_eq.symm⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (Finset.mem_filter.mp hx0_good).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ.le) hM.le

/-- Multiplicative BSG doubling extraction: large `mulEnergy A B` yields `A' ⊆ A` with
small `#(A' * A')`. -/
lemma biw_bsg_mul {G : Type*} [CommGroup G] [DecidableEq G]
    (A B : Finset G) (Q γ : ℝ) (hQ : 0 < Q) (hγ : 64 ≤ γ)
    (a c e : ℕ)
    (hA_lo : Q / γ ^ a ≤ (#A : ℝ)) (hB_lo : Q / γ ^ c ≤ (#B : ℝ)) (hB_hi : (#B : ℝ) ≤ Q)
    (hE : (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 / (Q * γ ^ e) ≤ (mulEnergy A B : ℝ)) :
    ∃ A' ⊆ A,
      (#A : ℝ) / (16 * γ ^ (c + e)) ≤ (#A' : ℝ) ∧
      (#(A' * A') : ℝ) ≤ 2 ^ 43 * γ ^ (2 * a + 18 * c + 17 * e) * Q := by
  have hγpos : 0 < γ := by linarith
  have hγ1 : 1 ≤ γ := by linarith
  have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (div_pos hQ (pow_pos hγpos a)) hA_lo
  have hBpos : (0 : ℝ) < (#B : ℝ) := lt_of_lt_of_le (div_pos hQ (pow_pos hγpos c)) hB_lo
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hApos)
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBpos)
  set K₀ : ℝ := γ ^ (c + e)
  have hK0_ge1 : 1 ≤ K₀ := one_le_pow₀ hγ1
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK0_ge1
  have hE_bsg : (#A : ℝ) ^ 2 * (#B : ℝ) / K₀ ≤ (mulEnergy A B : ℝ) := by
    refine le_trans ?_ hE
    have h1 : 1 / K₀ ≤ (#B : ℝ) / (Q * γ ^ e) := by
      have hm : (Q / γ ^ c) / (Q * γ ^ e) = 1 / K₀ := by
        rw [div_div, mul_comm Q (γ ^ e), ← mul_assoc, show γ ^ c * γ ^ e = K₀ by rw [← pow_add],
            mul_comm K₀ Q, ← div_div, div_self hQ.ne']
      rw [← hm]
      exact div_le_div_of_nonneg_right hB_lo (mul_nonneg hQ.le (pow_nonneg hγpos.le e))
    calc (#A : ℝ) ^ 2 * (#B : ℝ) / K₀
        = ((#A : ℝ) ^ 2 * (#B : ℝ)) * (1 / K₀) := by rw [mul_one_div]
      _ ≤ ((#A : ℝ) ^ 2 * (#B : ℝ)) * ((#B : ℝ) / (Q * γ ^ e)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg hApos.le 2) hBpos.le)
      _ = (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 / (Q * γ ^ e) := by ring
  obtain ⟨A', hA'sub, B', _, hA'card, hB'card, hprod, _⟩ :=
    LeafDBSG.bsg_mul A B hAne hBne K₀ hK0_ge1 hE_bsg
  refine ⟨A', hA'sub, hA'card, ?_⟩
  have hB'_lo : Q / (8 * γ ^ (2 * c + e)) ≤ (#B' : ℝ) := by
    calc Q / (8 * γ ^ (2 * c + e))
        = (Q / γ ^ c) / (8 * K₀) := by
          rw [div_div]; congr 1; simp only [K₀]; rw [show 2 * c + e = c + (c + e) by omega, pow_add]; ring
      _ ≤ (#B : ℝ) / (8 * K₀) := div_le_div_of_nonneg_right hB_lo (mul_nonneg (by norm_num) hK0_pos.le)
      _ ≤ (#B' : ℝ) := hB'card
  have hprod_hi : (#(A' * B') : ℝ) ≤ 2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q := by
    have h1 : (#(A' * B') : ℝ) * (Q / γ ^ a) ≤ 2 ^ 20 * K₀ ^ 8 * Q ^ 2 := by
      calc (#(A' * B') : ℝ) * (Q / γ ^ a)
          ≤ (#(A' * B') : ℝ) * (#A : ℝ) := mul_le_mul_of_nonneg_left hA_lo (Nat.cast_nonneg _)
        _ ≤ 2 ^ 20 * K₀ ^ 8 * (#B : ℝ) ^ 2 := hprod
        _ ≤ 2 ^ 20 * K₀ ^ 8 * Q ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBpos.le hB_hi 2)
              (mul_nonneg (by norm_num) (pow_nonneg hK0_pos.le 8))
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hγpos.le a)
    have hlhs : (#(A' * B') : ℝ) * (Q / γ ^ a) * γ ^ a = Q * (#(A' * B') : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero a hγpos.ne'), mul_comm]
    have hrhs : 2 ^ 20 * K₀ ^ 8 * Q ^ 2 * γ ^ a = Q * (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) := by
      have hk : K₀ ^ 8 * γ ^ a = γ ^ (a + 8 * c + 8 * e) := by
        simp only [K₀, ← pow_mul, ← pow_add]; congr 1; omega
      calc 2 ^ 20 * K₀ ^ 8 * Q ^ 2 * γ ^ a = Q * (2 ^ 20 * (K₀ ^ 8 * γ ^ a) * Q) := by ring
        _ = Q * (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) := by rw [hk]
    exact le_of_mul_le_mul_left (by linarith) hQ
  have hruz : (#(A' * A') : ℝ) * (#B' : ℝ) ≤ (#(A' * B') : ℝ) ^ 2 := by
    have hnat := Finset.ruzsa_triangle_inequality_mul_mul_mul A' B' A'
    have hR : (#(A' * A') : ℝ) * (#B' : ℝ) ≤ (#(A' * B') : ℝ) * (#(B' * A') : ℝ) := by
      exact_mod_cast hnat
    simpa [mul_comm B' A', sq] using hR
  have hsq : (#(A' * A') : ℝ) * (Q / (8 * γ ^ (2 * c + e))) ≤
      (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) ^ 2 := by
    calc (#(A' * A') : ℝ) * (Q / (8 * γ ^ (2 * c + e)))
        ≤ (#(A' * A') : ℝ) * (#B' : ℝ) := mul_le_mul_of_nonneg_left hB'_lo (Nat.cast_nonneg _)
      _ ≤ (#(A' * B') : ℝ) ^ 2 := hruz
      _ ≤ (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_hi 2
  have hden_pos : (0 : ℝ) < 8 * γ ^ (2 * c + e) := mul_pos (by norm_num) (pow_pos hγpos _)
  have hmul := mul_le_mul_of_nonneg_right hsq hden_pos.le
  have hlhs : (#(A' * A') : ℝ) * (Q / (8 * γ ^ (2 * c + e))) * (8 * γ ^ (2 * c + e)) =
      Q * (#(A' * A') : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne', mul_comm]
  have hrhs : (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) ^ 2 * (8 * γ ^ (2 * c + e)) =
      Q * (2 ^ 43 * γ ^ (2 * a + 18 * c + 17 * e) * Q) := by
    have hp : (γ ^ (a + 8 * c + 8 * e)) ^ 2 * γ ^ (2 * c + e) = γ ^ (2 * a + 18 * c + 17 * e) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h2 : ((2 : ℝ) ^ 20) ^ 2 * 8 = (2 : ℝ) ^ 43 := by norm_num
    calc (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) ^ 2 * (8 * γ ^ (2 * c + e))
        = Q * (((2 : ℝ) ^ 20) ^ 2 * 8 * ((γ ^ (a + 8 * c + 8 * e)) ^ 2 * γ ^ (2 * c + e)) * Q) := by ring
      _ = Q * (2 ^ 43 * γ ^ (2 * a + 18 * c + 17 * e) * Q) := by rw [h2, hp]
  exact le_of_mul_le_mul_left (by linarith) hQ

/-- Additive BSG doubling extraction: large `addEnergy A B` yields `A' ⊆ A` with
small `#(A' + A')`. -/
lemma biw_bsg_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (Q γ : ℝ) (hQ : 0 < Q) (hγ : 64 ≤ γ)
    (a c e : ℕ)
    (hA_lo : Q / γ ^ a ≤ (#A : ℝ)) (hB_lo : Q / γ ^ c ≤ (#B : ℝ)) (hB_hi : (#B : ℝ) ≤ Q)
    (hE : (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 / (Q * γ ^ e) ≤ (addEnergy A B : ℝ)) :
    ∃ A' ⊆ A,
      (#A : ℝ) / (16 * γ ^ (c + e)) ≤ (#A' : ℝ) ∧
      (#(A' + A') : ℝ) ≤ 2 ^ 43 * γ ^ (2 * a + 18 * c + 17 * e) * Q := by
  have hγpos : 0 < γ := by linarith
  have hγ1 : 1 ≤ γ := by linarith
  have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (div_pos hQ (pow_pos hγpos a)) hA_lo
  have hBpos : (0 : ℝ) < (#B : ℝ) := lt_of_lt_of_le (div_pos hQ (pow_pos hγpos c)) hB_lo
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hApos)
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBpos)
  set K₀ : ℝ := γ ^ (c + e)
  have hK0_ge1 : 1 ≤ K₀ := one_le_pow₀ hγ1
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK0_ge1
  have hE_bsg : (#A : ℝ) ^ 2 * (#B : ℝ) / K₀ ≤ (addEnergy A B : ℝ) := by
    refine le_trans ?_ hE
    have h1 : 1 / K₀ ≤ (#B : ℝ) / (Q * γ ^ e) := by
      have hm : (Q / γ ^ c) / (Q * γ ^ e) = 1 / K₀ := by
        rw [div_div, mul_comm Q (γ ^ e), ← mul_assoc, show γ ^ c * γ ^ e = K₀ by rw [← pow_add],
            mul_comm K₀ Q, ← div_div, div_self hQ.ne']
      rw [← hm]
      exact div_le_div_of_nonneg_right hB_lo (mul_nonneg hQ.le (pow_nonneg hγpos.le e))
    calc (#A : ℝ) ^ 2 * (#B : ℝ) / K₀
        = ((#A : ℝ) ^ 2 * (#B : ℝ)) * (1 / K₀) := by rw [mul_one_div]
      _ ≤ ((#A : ℝ) ^ 2 * (#B : ℝ)) * ((#B : ℝ) / (Q * γ ^ e)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg hApos.le 2) hBpos.le)
      _ = (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 / (Q * γ ^ e) := by ring
  obtain ⟨A', hA'sub, B', _, hA'card, hB'card, hprod, _⟩ :=
    LeafDBSG.bsg_add A B hAne hBne K₀ hK0_ge1 hE_bsg
  refine ⟨A', hA'sub, hA'card, ?_⟩
  have hB'_lo : Q / (8 * γ ^ (2 * c + e)) ≤ (#B' : ℝ) := by
    calc Q / (8 * γ ^ (2 * c + e))
        = (Q / γ ^ c) / (8 * K₀) := by
          rw [div_div]; congr 1; simp only [K₀]; rw [show 2 * c + e = c + (c + e) by omega, pow_add]; ring
      _ ≤ (#B : ℝ) / (8 * K₀) := div_le_div_of_nonneg_right hB_lo (mul_nonneg (by norm_num) hK0_pos.le)
      _ ≤ (#B' : ℝ) := hB'card
  have hprod_hi : (#(A' + B') : ℝ) ≤ 2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q := by
    have h1 : (#(A' + B') : ℝ) * (Q / γ ^ a) ≤ 2 ^ 20 * K₀ ^ 8 * Q ^ 2 := by
      calc (#(A' + B') : ℝ) * (Q / γ ^ a)
          ≤ (#(A' + B') : ℝ) * (#A : ℝ) := mul_le_mul_of_nonneg_left hA_lo (Nat.cast_nonneg _)
        _ ≤ 2 ^ 20 * K₀ ^ 8 * (#B : ℝ) ^ 2 := hprod
        _ ≤ 2 ^ 20 * K₀ ^ 8 * Q ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBpos.le hB_hi 2)
              (mul_nonneg (by norm_num) (pow_nonneg hK0_pos.le 8))
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hγpos.le a)
    have hlhs : (#(A' + B') : ℝ) * (Q / γ ^ a) * γ ^ a = Q * (#(A' + B') : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero a hγpos.ne'), mul_comm]
    have hrhs : 2 ^ 20 * K₀ ^ 8 * Q ^ 2 * γ ^ a = Q * (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) := by
      have hk : K₀ ^ 8 * γ ^ a = γ ^ (a + 8 * c + 8 * e) := by
        simp only [K₀, ← pow_mul, ← pow_add]; congr 1; omega
      calc 2 ^ 20 * K₀ ^ 8 * Q ^ 2 * γ ^ a = Q * (2 ^ 20 * (K₀ ^ 8 * γ ^ a) * Q) := by ring
        _ = Q * (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) := by rw [hk]
    exact le_of_mul_le_mul_left (by linarith) hQ
  have hruz : (#(A' + A') : ℝ) * (#B' : ℝ) ≤ (#(A' + B') : ℝ) ^ 2 := by
    have hnat := Finset.ruzsa_triangle_inequality_add_add_add A' B' A'
    have hR : (#(A' + A') : ℝ) * (#B' : ℝ) ≤ (#(A' + B') : ℝ) * (#(B' + A') : ℝ) := by
      exact_mod_cast hnat
    simpa [add_comm B' A', sq] using hR
  have hsq : (#(A' + A') : ℝ) * (Q / (8 * γ ^ (2 * c + e))) ≤
      (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) ^ 2 := by
    calc (#(A' + A') : ℝ) * (Q / (8 * γ ^ (2 * c + e)))
        ≤ (#(A' + A') : ℝ) * (#B' : ℝ) := mul_le_mul_of_nonneg_left hB'_lo (Nat.cast_nonneg _)
      _ ≤ (#(A' + B') : ℝ) ^ 2 := hruz
      _ ≤ (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_hi 2
  have hden_pos : (0 : ℝ) < 8 * γ ^ (2 * c + e) := mul_pos (by norm_num) (pow_pos hγpos _)
  have hmul := mul_le_mul_of_nonneg_right hsq hden_pos.le
  have hlhs : (#(A' + A') : ℝ) * (Q / (8 * γ ^ (2 * c + e))) * (8 * γ ^ (2 * c + e)) =
      Q * (#(A' + A') : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne', mul_comm]
  have hrhs : (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) ^ 2 * (8 * γ ^ (2 * c + e)) =
      Q * (2 ^ 43 * γ ^ (2 * a + 18 * c + 17 * e) * Q) := by
    have hp : (γ ^ (a + 8 * c + 8 * e)) ^ 2 * γ ^ (2 * c + e) = γ ^ (2 * a + 18 * c + 17 * e) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h2 : ((2 : ℝ) ^ 20) ^ 2 * 8 = (2 : ℝ) ^ 43 := by norm_num
    calc (2 ^ 20 * γ ^ (a + 8 * c + 8 * e) * Q) ^ 2 * (8 * γ ^ (2 * c + e))
        = Q * (((2 : ℝ) ^ 20) ^ 2 * 8 * ((γ ^ (a + 8 * c + 8 * e)) ^ 2 * γ ^ (2 * c + e)) * Q) := by ring
      _ = Q * (2 ^ 43 * γ ^ (2 * a + 18 * c + 17 * e) * Q) := by rw [h2, hp]
  exact le_of_mul_le_mul_left (by linarith) hQ

/- ### Part 2: BIW Peeling & Single-Subset Condenser (CZ14 Lemmas 11.2.15–11.2.18) -/

def PlusFriendly (p : ℕ) [Fact p.Prime] (γ : ℝ) (A : Finset (R4 p)ˣ) : Prop :=
  ∀ C : Finset (R4 p)ˣ,
    (((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 4 ≤ (#C : ℝ)) →
    ((#C : ℝ) ≤ ((p ^ p : ℕ) : ℝ) ^ 2) →
    (addEnergy (A.image Units.val) (C.image Units.val) : ℝ) ≤
      (#A : ℝ) ^ 2 * (#C : ℝ) ^ 2 / (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 11)

def TimesFriendly (p : ℕ) [Fact p.Prime] (γ : ℝ) (A : Finset (R4 p)ˣ) : Prop :=
  ∀ B : Finset (R4 p)ˣ,
    (((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 4 ≤ (#B : ℝ)) →
    ((#B : ℝ) ≤ ((p ^ p : ℕ) : ℝ) ^ 2) →
    (mulEnergy A B : ℝ) ≤
      (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 / (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 11)

def SumProdExpanding (p : ℕ) [Fact p.Prime] (γ : ℝ) (A₀ : Finset (R4 p)ˣ) : Prop :=
  ∀ A₁ ⊆ A₀,
    (((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 37 ≤ (#A₁ : ℝ)) →
    ¬ ((#(A₁.image Units.val + A₁.image Units.val) : ℝ) ≤ γ ^ 346 * (#A₁ : ℝ) ∧
       (#(A₁ * A₁) : ℝ) ≤ γ ^ 346 * (#A₁ : ℝ))

/-- **CZ14 Lemma 11.2.16**: small multiplicative doubling + `SumProdExpanding` implies `PlusFriendly`. -/
lemma biw_plus_of_small_mul (p : ℕ) [Fact p.Prime] (γ : ℝ) (hγ : 64 ≤ γ)
    (A₀ A' : Finset (R4 p)ˣ) (hsub : A' ⊆ A₀) (hexp : SumProdExpanding p γ A₀)
    (hA'_lo : ((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 21 ≤ (#A' : ℝ))
    (hA'_mul : (#(A' * A') : ℝ) ≤ γ ^ 298 * (#A' : ℝ)) :
    PlusFriendly p γ A' := by
  intro C hC_lo hC_hi
  by_contra hgt
  push Not at hgt
  have hγpos : 0 < γ := by linarith
  have hγ1 : 1 ≤ γ := by linarith
  set Q : ℝ := ((p ^ p : ℕ) : ℝ) ^ 2
  have hQpos : (0 : ℝ) < Q := pow_pos (Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos p)) 2
  set A'_R := A'.image Units.val
  set C_R := C.image Units.val
  have hA'R_card : (#A'_R : ℝ) = (#A' : ℝ) := by
    exact_mod_cast Finset.card_image_of_injective A' (fun _ _ h => Units.ext h)
  have hCR_card : (#C_R : ℝ) = (#C : ℝ) := by
    exact_mod_cast Finset.card_image_of_injective C (fun _ _ h => Units.ext h)
  obtain ⟨A₁_R, hA₁R_sub, hA₁R_card, hA₁R_add⟩ := biw_bsg_add A'_R C_R Q γ hQpos hγ 21 4 11
    (by rw [hA'R_card]; exact hA'_lo) (by rw [hCR_card]; exact hC_lo)
    (by rw [hCR_card]; exact hC_hi) (by rw [hA'R_card, hCR_card]; exact hgt.le)
  set A₁ : Finset (R4 p)ˣ := A'.filter fun u => u.val ∈ A₁_R
  have hA₁_sub : A₁ ⊆ A' := Finset.filter_subset _ _
  have hA₁_img : A₁.image Units.val = A₁_R := by
    ext x; simp only [A₁, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨u, ⟨_, hu⟩, hux⟩ => hux ▸ hu, fun hx => by
      obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (hA₁R_sub hx)
      exact ⟨u, ⟨hu, hux.symm ▸ hx⟩, hux⟩⟩
  have hA₁_card_eq : (#A₁ : ℝ) = (#A₁_R : ℝ) := by
    exact_mod_cast (show #A₁ = #A₁_R by rw [← hA₁_img, Finset.card_image_of_injective A₁ (fun _ _ h => Units.ext h)])
  have hA₁_lo : Q / γ ^ 37 ≤ (#A₁ : ℝ) := by
    have h16 : (16 : ℝ) ≤ γ := by linarith
    calc Q / γ ^ 37 = (Q / γ ^ 21) / (γ * γ ^ 15) := by
          rw [div_div]; congr 1; rw [← pow_succ', ← pow_add]
      _ ≤ (Q / γ ^ 21) / (16 * γ ^ 15) :=
          div_le_div_of_nonneg_left (div_nonneg hQpos.le (pow_nonneg hγpos.le 21))
            (mul_pos (by norm_num) (pow_pos hγpos 15))
            (mul_le_mul_of_nonneg_right h16 (pow_nonneg hγpos.le 15))
      _ ≤ (#A' : ℝ) / (16 * γ ^ 15) :=
          div_le_div_of_nonneg_right hA'_lo (mul_nonneg (by norm_num) (pow_nonneg hγpos.le 15))
      _ ≤ (#A₁_R : ℝ) := by simpa [hA'R_card] using hA₁R_card
      _ = (#A₁ : ℝ) := hA₁_card_eq.symm
  have hA₁_add : (#(A₁.image Units.val + A₁.image Units.val) : ℝ) ≤ γ ^ 346 * (#A₁ : ℝ) := by
    rw [hA₁_img]
    have hQ_le : Q ≤ γ ^ 37 * (#A₁ : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hA₁_lo (pow_nonneg hγpos.le 37)
      rw [div_mul_cancel₀ _ (pow_ne_zero 37 hγpos.ne')] at hm; linarith
    have h2_43 : (2 : ℝ) ^ 43 ≤ γ ^ 8 := by
      calc (2 : ℝ) ^ 43 ≤ (2 : ℝ) ^ 48 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (64 : ℝ) ^ 8 := by norm_num
        _ ≤ γ ^ 8 := pow_le_pow_left₀ (by norm_num) hγ 8
    calc (#(A₁_R + A₁_R) : ℝ)
        ≤ 2 ^ 43 * γ ^ (2 * 21 + 18 * 4 + 17 * 11) * Q := hA₁R_add
      _ ≤ γ ^ 8 * γ ^ 301 * (γ ^ 37 * (#A₁ : ℝ)) := by
          have h1 : (2 : ℝ) ^ 43 * γ ^ 301 ≤ γ ^ 8 * γ ^ 301 :=
            mul_le_mul_of_nonneg_right h2_43 (pow_nonneg hγpos.le 301)
          exact mul_le_mul h1 hQ_le hQpos.le (mul_nonneg (pow_nonneg hγpos.le 8) (pow_nonneg hγpos.le 301))
      _ = γ ^ 346 * (#A₁ : ℝ) := by rw [← mul_assoc, ← pow_add, ← pow_add]
  have hA₁_mul : (#(A₁ * A₁) : ℝ) ≤ γ ^ 346 * (#A₁ : ℝ) := by
    have hA'_le : (#A' : ℝ) ≤ 16 * γ ^ 15 * (#A₁ : ℝ) := by
      have h1 : (#A' : ℝ) / (16 * γ ^ 15) ≤ (#A₁ : ℝ) := by
        rw [hA₁_card_eq]; simpa [hA'R_card] using hA₁R_card
      have hm := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (pow_nonneg hγpos.le 15))
      rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 15 hγpos.ne'))] at hm
      linarith
    have h16 : (16 : ℝ) ≤ γ := by linarith
    calc (#(A₁ * A₁) : ℝ) ≤ (#(A' * A') : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.mul_subset_mul hA₁_sub hA₁_sub))
      _ ≤ γ ^ 298 * (#A' : ℝ) := hA'_mul
      _ ≤ γ ^ 298 * (16 * γ ^ 15 * (#A₁ : ℝ)) := mul_le_mul_of_nonneg_left hA'_le (pow_nonneg hγpos.le 298)
      _ ≤ γ ^ 298 * (γ * γ ^ 15 * (#A₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 (pow_nonneg hγpos.le 15)) (Nat.cast_nonneg _))
            (pow_nonneg hγpos.le 298)
      _ = γ ^ 314 * (#A₁ : ℝ) := by rw [← pow_succ', ← mul_assoc, ← pow_add]
      _ ≤ γ ^ 346 * (#A₁ : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hγ1 (by omega)) (Nat.cast_nonneg _)
  exact hexp A₁ (hA₁_sub.trans hsub) hA₁_lo ⟨hA₁_add, hA₁_mul⟩

/-- **CZ14 Lemma 11.2.18 (Greedy Peeling Partition)**. -/
lemma biw_peel_partition (p : ℕ) [Fact p.Prime] (γ : ℝ) (hγ : 64 ≤ γ)
    (A₁ : Finset (R4 p)ˣ) (hexp : SumProdExpanding p γ A₁)
    (hA₁_lo : ((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 4 ≤ (#A₁ : ℝ)) :
    ∃ (P : List (Finset (R4 p)ˣ)) (A_mul : Finset (R4 p)ˣ),
      P.Pairwise Disjoint ∧
      (∀ X ∈ P, Disjoint X A_mul ∧ PlusFriendly p γ X) ∧
      (∀ u, u ∈ A₁ ↔ u ∈ A_mul ∨ ∃ X ∈ P, u ∈ X) ∧
      ((#A_mul : ℝ) < (#A₁ : ℝ) / γ ∨ TimesFriendly p γ A_mul) := by
  have hγpos : 0 < γ := by linarith
  set Q : ℝ := ((p ^ p : ℕ) : ℝ) ^ 2
  have hQpos : (0 : ℝ) < Q := pow_pos (Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos p)) 2
  suffices h : ∀ (n : ℕ) (R : Finset (R4 p)ˣ), #R ≤ n → R ⊆ A₁ →
      ∃ (P : List (Finset (R4 p)ˣ)) (A_mul : Finset (R4 p)ˣ),
        P.Pairwise Disjoint ∧
        (∀ X ∈ P, Disjoint X A_mul ∧ PlusFriendly p γ X) ∧
        (∀ u, u ∈ R ↔ u ∈ A_mul ∨ ∃ X ∈ P, u ∈ X) ∧
        ((#A_mul : ℝ) < (#A₁ : ℝ) / γ ∨ TimesFriendly p γ A_mul) by
    exact h #A₁ A₁ le_rfl Subset.rfl
  intro n
  induction n with
  | zero =>
    intro R hR0 _
    have hRemp : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR0)
    subst hRemp
    refine ⟨[], ∅, List.Pairwise.nil, by simp, by simp, Or.inl ?_⟩
    have hA1pos : (0 : ℝ) < (#A₁ : ℝ) := lt_of_lt_of_le (div_pos hQpos (pow_pos hγpos 4)) hA₁_lo
    simp [div_pos hA1pos hγpos]
  | succ n ih =>
    intro R hRle hRsub
    by_cases hdone : (#R : ℝ) < (#A₁ : ℝ) / γ ∨ TimesFriendly p γ R
    · exact ⟨[], R, List.Pairwise.nil, by simp, by simp, hdone⟩
    · push Not at hdone
      obtain ⟨hR_ge, hnot_tf⟩ := hdone
      unfold TimesFriendly at hnot_tf
      push Not at hnot_tf
      obtain ⟨B, hB_lo, hB_hi, hE_gt⟩ := hnot_tf
      have hR_lo : Q / γ ^ 5 ≤ (#R : ℝ) := by
        calc Q / γ ^ 5 = (Q / γ ^ 4) / γ := by rw [div_div, pow_succ]
          _ ≤ (#A₁ : ℝ) / γ := div_le_div_of_nonneg_right hA₁_lo hγpos.le
          _ ≤ (#R : ℝ) := hR_ge
      obtain ⟨X, hXsub, hXcard, hXmul⟩ := biw_bsg_mul R B Q γ hQpos hγ 5 4 11 hR_lo hB_lo hB_hi hE_gt.le
      have hX_lo : Q / γ ^ 21 ≤ (#X : ℝ) := by
        have h16 : (16 : ℝ) ≤ γ := by linarith
        calc Q / γ ^ 21 = (Q / γ ^ 5) / (γ * γ ^ 15) := by rw [div_div]; congr 1; rw [← pow_succ', ← pow_add]
          _ ≤ (Q / γ ^ 5) / (16 * γ ^ 15) :=
              div_le_div_of_nonneg_left (div_nonneg hQpos.le (pow_nonneg hγpos.le 5))
                (mul_pos (by norm_num) (pow_pos hγpos 15))
                (mul_le_mul_of_nonneg_right h16 (pow_nonneg hγpos.le 15))
          _ ≤ (#R : ℝ) / (16 * γ ^ 15) :=
              div_le_div_of_nonneg_right hR_lo (mul_nonneg (by norm_num) (pow_nonneg hγpos.le 15))
          _ ≤ (#X : ℝ) := hXcard
      have hX_mul : (#(X * X) : ℝ) ≤ γ ^ 298 * (#X : ℝ) := by
        have hQ_le : Q ≤ γ ^ 21 * (#X : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hX_lo (pow_nonneg hγpos.le 21)
          rw [div_mul_cancel₀ _ (pow_ne_zero 21 hγpos.ne')] at hm; linarith
        have h2_43 : (2 : ℝ) ^ 43 ≤ γ ^ 8 := by
          calc (2 : ℝ) ^ 43 ≤ (2 : ℝ) ^ 48 := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = (64 : ℝ) ^ 8 := by norm_num
            _ ≤ γ ^ 8 := pow_le_pow_left₀ (by norm_num) hγ 8
        calc (#(X * X) : ℝ)
            ≤ 2 ^ 43 * γ ^ (2 * 5 + 18 * 4 + 17 * 11) * Q := hXmul
          _ ≤ γ ^ 8 * γ ^ 269 * (γ ^ 21 * (#X : ℝ)) := by
              have h1 : (2 : ℝ) ^ 43 * γ ^ 269 ≤ γ ^ 8 * γ ^ 269 :=
                mul_le_mul_of_nonneg_right h2_43 (pow_nonneg hγpos.le 269)
              exact mul_le_mul h1 hQ_le hQpos.le (mul_nonneg (pow_nonneg hγpos.le 8) (pow_nonneg hγpos.le 269))
          _ = γ ^ 298 * (#X : ℝ) := by rw [← mul_assoc, ← pow_add, ← pow_add]
      have hX_pf : PlusFriendly p γ X :=
        biw_plus_of_small_mul p γ hγ A₁ X (hXsub.trans hRsub) hexp hX_lo hX_mul
      have hX_pos : 0 < #X := Nat.cast_pos.mp (lt_of_lt_of_le (div_pos hQpos (pow_pos hγpos 21)) hX_lo)
      have hR'_le : #(R \ X) ≤ n := by
        have h1 : #(R \ X) + #X = #R := Finset.card_sdiff_add_card_eq_card hXsub
        omega
      obtain ⟨P', A_mul, hP'_pw, hP'_info, hP'_cov, hAmul_done⟩ := ih (R \ X) hR'_le (Finset.sdiff_subset.trans hRsub)
      refine ⟨X :: P', A_mul, ?_, ?_, ?_, hAmul_done⟩
      · refine List.pairwise_cons.mpr ⟨fun Y hY => ?_, hP'_pw⟩
        rw [Finset.disjoint_left]
        intro u huX huY
        have hu_sdiff : u ∈ R \ X := (hP'_cov u).mpr (Or.inr ⟨Y, hY, huY⟩)
        exact (Finset.mem_sdiff.mp hu_sdiff).2 huX
      · intro Y hY
        rcases List.mem_cons.mp hY with rfl | hY'
        · refine ⟨?_, hX_pf⟩
          rw [Finset.disjoint_left]
          intro u huX huA
          exact (Finset.mem_sdiff.mp ((hP'_cov u).mpr (Or.inl huA))).2 huX
        · exact hP'_info Y hY'
      · intro u
        constructor
        · intro huR
          by_cases huX : u ∈ X
          · exact Or.inr ⟨X, List.mem_cons_self, huX⟩
          · rcases (hP'_cov u).mp (Finset.mem_sdiff.mpr ⟨huR, huX⟩) with h1 | ⟨Y, hY, huY⟩
            · exact Or.inl h1
            · exact Or.inr ⟨Y, List.mem_cons_of_mem _ hY, huY⟩
        · rintro (h1 | ⟨Y, hY, huY⟩)
          · exact Finset.sdiff_subset ((hP'_cov u).mpr (Or.inl h1))
          · rcases List.mem_cons.mp hY with rfl | hY'
            · exact hXsub huY
            · exact Finset.sdiff_subset ((hP'_cov u).mpr (Or.inr ⟨Y, hY', huY⟩))

/-- **BIW Single-Subset Condenser (CZ14 Lemma 11.2.15, pure `Finset` form)**. -/
theorem biw_single_subset_condenser (p : ℕ) [Fact p.Prime] (γ : ℝ) (hγ : 64 ≤ γ)
    (A₁ A₂ A₃ : Finset (R4 p)ˣ)
    (hexp : SumProdExpanding p γ A₁)
    (h1_lo : ((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 4 ≤ (#A₁ : ℝ))
    (h2_lo : ((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 4 ≤ (#A₂ : ℝ))
    (h2_hi : (#A₂ : ℝ) ≤ ((p ^ p : ℕ) : ℝ) ^ 2)
    (h3_lo : ((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 4 ≤ (#A₃ : ℝ))
    (h3_hi : (#A₃ : ℝ) ≤ ((p ^ p : ℕ) : ℝ) ^ 2) :
    ∃ Good ⊆ A₁ ×ˢ A₂ ×ˢ A₃,
      (#((A₁ ×ˢ A₂ ×ˢ A₃) \ Good) : ℝ) ≤ (2 / γ) * (#(A₁ ×ˢ A₂ ×ˢ A₃) : ℝ) ∧
      ∀ w : R4 p,
        ((Good.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ) ≤
          (#A₁ : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10) := by
  have hγpos : 0 < γ := by linarith
  set Q : ℝ := ((p ^ p : ℕ) : ℝ) ^ 2
  have hQpos : (0 : ℝ) < Q := pow_pos (Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos p)) 2
  have hMpos : 0 < Q * γ ^ 11 := mul_pos hQpos (pow_pos hγpos 11)
  obtain ⟨P, A_mul, hP_pw, hP_info, hP_cov, hAmul_done⟩ := biw_peel_partition p γ hγ A₁ hexp h1_lo
  let goodPlus (X : Finset (R4 p)ˣ) : Finset ((R4 p)ˣ × (R4 p)ˣ × (R4 p)ˣ) :=
    (X ×ˢ A₂ ×ˢ A₃).filter fun t =>
      (((X ×ˢ A₃).filter fun q => q.1.val * t.2.1.val + q.2.val = t.1.val * t.2.1.val + t.2.2.val).card : ℝ) ≤
        (#X : ℝ) * (#A₃ : ℝ) * γ / (Q * γ ^ 11)
  let goodTimes : Finset ((R4 p)ˣ × (R4 p)ˣ × (R4 p)ˣ) :=
    if TimesFriendly p γ A_mul then
      (A_mul ×ˢ A₂ ×ˢ A₃).filter fun t =>
        (((A_mul ×ˢ A₂).filter fun q => q.1 * q.2 = t.1 * t.2.1).card : ℝ) ≤
          (#A_mul : ℝ) * (#A₂ : ℝ) * γ / (Q * γ ^ 11)
    else ∅
  have hPlus_ok : ∀ X ∈ P,
      (#((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X) : ℝ) ≤ (#X : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / γ ∧
      ∀ w : R4 p,
        ((goodPlus X |>.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ) ≤
          (#X : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by
    intro X hX
    have hX_pf : PlusFriendly p γ X := (hP_info X hX).2
    have hper_a2 : ∀ a₂ ∈ A₂,
        let slice := (X ×ˢ A₃).filter fun p =>
          (((X ×ˢ A₃).filter fun q => q.1.val * a₂.val + q.2.val = p.1.val * a₂.val + p.2.val).card : ℝ) ≤
            (#X : ℝ) * (#A₃ : ℝ) * γ / (Q * γ ^ 11)
        (#((X ×ˢ A₃) \ slice) : ℝ) ≤ (#X : ℝ) * (#A₃ : ℝ) / γ ∧
        ∀ w : R4 p, ((slice.filter fun p => p.1.val * a₂.val + p.2.val = w).card : ℝ) ≤
          (#X : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by
      intro a₂ _
      set C : Finset (R4 p)ˣ := A₃.image (a₂⁻¹ * ·)
      have hC_card : #C = #A₃ := Finset.card_image_of_injective A₃ (mul_right_injective a₂⁻¹)
      have hC_cardR : (#C : ℝ) = (#A₃ : ℝ) := by exact_mod_cast hC_card
      have hE_C := hX_pf C (by rw [hC_cardR]; exact h3_lo) (by rw [hC_cardR]; exact h3_hi)
      have hE_eq : ∑ p ∈ X ×ˢ A₃,
          ((X ×ˢ A₃).filter fun q => q.1.val * a₂.val + q.2.val = p.1.val * a₂.val + p.2.val).card =
          addEnergy (X.image Units.val) (C.image Units.val) := by
        rw [addEnergy_eq_sum_fiber]
        refine Finset.sum_bij (fun pr _ => (pr.1.val, (a₂⁻¹ * pr.2 : (R4 p)ˣ).val)) ?_ ?_ ?_ ?_
        · intro ⟨a₁, a₃⟩ hp
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Units.val (Finset.mem_product.mp hp).1,
            Finset.mem_image_of_mem Units.val (Finset.mem_image_of_mem _ (Finset.mem_product.mp hp).2)⟩
        · intro ⟨a₁, a₃⟩ _ ⟨b₁, b₃⟩ _ h
          exact Prod.ext (Units.ext (Prod.mk.inj h).1) (mul_left_cancel (Units.ext (Prod.mk.inj h).2))
        · intro ⟨x, y⟩ hy
          obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hy).1
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hy).2
          obtain ⟨a₃, ha₃, rfl⟩ := Finset.mem_image.mp hc
          exact ⟨(a₁, a₃), Finset.mem_product.mpr ⟨ha₁, ha₃⟩, rfl⟩
        · intro ⟨a₁, a₃⟩ _
          refine Finset.card_bij (fun q _ => (q.1.val, (a₂⁻¹ * q.2 : (R4 p)ˣ).val)) ?_ ?_ ?_
          · intro ⟨b₁, b₃⟩ hq
            simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
            refine ⟨⟨Finset.mem_image_of_mem Units.val hq.1.1,
              Finset.mem_image_of_mem Units.val (Finset.mem_image_of_mem _ hq.1.2)⟩, ?_⟩
            have h := congrArg ((a₂⁻¹ : (R4 p)ˣ).val * ·) hq.2
            have ha2 : (a₂⁻¹ : (R4 p)ˣ).val * a₂.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            simp only [mul_add, Units.val_mul] at h ⊢
            calc b₁.val + (a₂⁻¹ : (R4 p)ˣ).val * b₃.val
                = b₁.val * ((a₂⁻¹ : (R4 p)ˣ).val * a₂.val) + (a₂⁻¹ : (R4 p)ˣ).val * b₃.val := by rw [ha2, mul_one]
              _ = (a₂⁻¹ : (R4 p)ˣ).val * (b₁.val * a₂.val) + (a₂⁻¹ : (R4 p)ˣ).val * b₃.val := by ring
              _ = (a₂⁻¹ : (R4 p)ˣ).val * (a₁.val * a₂.val) + (a₂⁻¹ : (R4 p)ˣ).val * a₃.val := h
              _ = a₁.val * ((a₂⁻¹ : (R4 p)ˣ).val * a₂.val) + (a₂⁻¹ : (R4 p)ˣ).val * a₃.val := by ring
              _ = a₁.val + (a₂⁻¹ : (R4 p)ˣ).val * a₃.val := by rw [ha2, mul_one]
          · intro ⟨b₁, b₃⟩ _ ⟨c₁, c₃⟩ _ h
            exact Prod.ext (Units.ext (Prod.mk.inj h).1) (mul_left_cancel (Units.ext (Prod.mk.inj h).2))
          · intro ⟨x, y⟩ hq
            simp only [Finset.mem_filter, Finset.mem_product] at hq
            obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hq.1.1
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq.1.2
            obtain ⟨b₃, hb₃, rfl⟩ := Finset.mem_image.mp hc
            refine ⟨(b₁, b₃), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₃⟩, ?_⟩, rfl⟩
            have h := congrArg (a₂.val * ·) hq.2
            have ha2 : a₂.val * (a₂⁻¹ : (R4 p)ˣ).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            simp only [mul_add, Units.val_mul] at h ⊢
            calc b₁.val * a₂.val + b₃.val
                = a₂.val * b₁.val + (a₂.val * (a₂⁻¹ : (R4 p)ˣ).val) * b₃.val := by rw [ha2, one_mul, mul_comm]
              _ = a₂.val * b₁.val + a₂.val * ((a₂⁻¹ : (R4 p)ˣ).val * b₃.val) := by ring
              _ = a₂.val * a₁.val + a₂.val * ((a₂⁻¹ : (R4 p)ˣ).val * a₃.val) := h
              _ = a₁.val * a₂.val + (a₂.val * (a₂⁻¹ : (R4 p)ˣ).val) * a₃.val := by ring
              _ = a₁.val * a₂.val + a₃.val := by rw [ha2, one_mul]
      have hpeel := peel_heavy_of_sum_fiber (X ×ˢ A₃) (fun pr => pr.1.val * a₂.val + pr.2.val)
        (Q * γ ^ 11) γ hMpos hγpos (by
          rw [hE_eq, Finset.card_product, Nat.cast_mul, mul_pow]
          dsimp only [Q]; rw [← hC_cardR]; exact hE_C)
      refine ⟨by simpa [Finset.card_product, mul_assoc] using hpeel.1, fun w => ?_⟩
      have h2 := hpeel.2 w
      rw [Finset.card_product, Nat.cast_mul] at h2
      exact h2.trans_eq (by
        rw [show (Q * γ ^ 11 : ℝ) = (Q * γ ^ 10) * γ by rw [mul_assoc, ← pow_succ],
            mul_div_mul_right _ _ hγpos.ne'])
    constructor
    · have hcard_sdiff : #((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X) =
          ∑ a₂ ∈ A₂, #((X ×ˢ A₃) \ ((X ×ˢ A₃).filter fun p =>
            (((X ×ˢ A₃).filter fun q => q.1.val * a₂.val + q.2.val = p.1.val * a₂.val + p.2.val).card : ℝ) ≤
              (#X : ℝ) * (#A₃ : ℝ) * γ / (Q * γ ^ 11))) := by
        have h1 : ∀ a₂ ∈ A₂,
            (((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X).filter fun t => t.2.1 = a₂).card =
            #((X ×ˢ A₃) \ ((X ×ˢ A₃).filter fun p =>
              (((X ×ˢ A₃).filter fun q => q.1.val * a₂.val + q.2.val = p.1.val * a₂.val + p.2.val).card : ℝ) ≤
                (#X : ℝ) * (#A₃ : ℝ) * γ / (Q * γ ^ 11))) := by
          intro a₂ ha₂
          refine Finset.card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
          · intro ⟨a₁, b₂, a₃⟩ ht
            simp only [Finset.mem_filter, Finset.mem_sdiff, goodPlus, Finset.mem_product] at ht ⊢
            obtain ⟨⟨⟨h1', _, h3'⟩, hnot⟩, rfl⟩ := ht
            exact ⟨⟨h1', h3'⟩, fun ⟨_, hle⟩ => hnot ⟨⟨h1', ha₂, h3'⟩, hle⟩⟩
          · intro ⟨a₁, b₂, a₃⟩ h1 ⟨c₁, d₂, c₃⟩ h2 heq
            exact Prod.ext (Prod.mk.inj heq).1 (Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) (Prod.mk.inj heq).2)
          · intro ⟨a₁, a₃⟩ hp
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product] at hp
            refine ⟨(a₁, a₂, a₃), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_sdiff, goodPlus, Finset.mem_product]
            exact ⟨⟨⟨hp.1.1, ha₂, hp.1.2⟩, fun ⟨_, hle⟩ => hp.2 ⟨hp.1, hle⟩⟩, trivial⟩
        have hfib := Finset.sum_card_fiberwise_eq_card_filter ((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X) A₂ (fun t => t.2.1)
        have hfilt : ((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X).filter (fun t => t.2.1 ∈ A₂) = (X ×ˢ A₂ ×ˢ A₃) \ goodPlus X :=
          Finset.filter_true_of_mem fun t ht => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_sdiff.mp ht).1).2).1
        rw [hfilt] at hfib
        rw [← hfib, Finset.sum_congr rfl h1]
      have hcardR : (#((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X) : ℝ) =
          ∑ a₂ ∈ A₂, (#((X ×ˢ A₃) \ ((X ×ˢ A₃).filter fun p =>
            (((X ×ˢ A₃).filter fun q => q.1.val * a₂.val + q.2.val = p.1.val * a₂.val + p.2.val).card : ℝ) ≤
              (#X : ℝ) * (#A₃ : ℝ) * γ / (Q * γ ^ 11))) : ℝ) := by exact_mod_cast hcard_sdiff
      rw [hcardR]
      calc ∑ a₂ ∈ A₂, _ ≤ ∑ _a₂ ∈ A₂, ((#X : ℝ) * (#A₃ : ℝ) / γ) :=
            Finset.sum_le_sum fun a₂ ha₂ => (hper_a2 a₂ ha₂).1
        _ = (#A₂ : ℝ) * ((#X : ℝ) * (#A₃ : ℝ) / γ) := by simp
        _ = (#X : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / γ := by ring
    · intro w
      have hfib_eq : (goodPlus X |>.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card =
          ∑ a₂ ∈ A₂, (((X ×ˢ A₃).filter fun p =>
            (((X ×ˢ A₃).filter fun q => q.1.val * a₂.val + q.2.val = p.1.val * a₂.val + p.2.val).card : ℝ) ≤
              (#X : ℝ) * (#A₃ : ℝ) * γ / (Q * γ ^ 11)).filter fun p => p.1.val * a₂.val + p.2.val = w).card := by
        have hfib := Finset.sum_card_fiberwise_eq_card_filter
          (goodPlus X |>.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w) A₂ (fun t => t.2.1)
        have hfilt : (goodPlus X |>.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).filter (fun t => t.2.1 ∈ A₂) =
            (goodPlus X |>.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w) :=
          Finset.filter_true_of_mem fun t ht =>
            (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2).1
        rw [hfilt] at hfib
        rw [← hfib]
        refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
        refine Finset.card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
        · intro ⟨a₁, b₂, a₃⟩ ht
          simp only [Finset.mem_filter, goodPlus, Finset.mem_product] at ht ⊢
          obtain ⟨⟨⟨⟨h1', _, h3'⟩, hle⟩, hw⟩, rfl⟩ := ht
          exact ⟨⟨⟨h1', h3'⟩, hle⟩, hw⟩
        · intro ⟨a₁, b₂, a₃⟩ h1 ⟨c₁, d₂, c₃⟩ h2 heq
          exact Prod.ext (Prod.mk.inj heq).1 (Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) (Prod.mk.inj heq).2)
        · intro ⟨a₁, a₃⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          refine ⟨(a₁, a₂, a₃), ?_, rfl⟩
          simp only [Finset.mem_filter, goodPlus, Finset.mem_product]
          exact ⟨⟨⟨⟨hp.1.1.1, ha₂, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩, trivial⟩
      have hfibR : ((goodPlus X |>.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ) =
          ∑ a₂ ∈ A₂, ((((X ×ˢ A₃).filter fun pr =>
            (((X ×ˢ A₃).filter fun q => q.1.val * a₂.val + q.2.val = pr.1.val * a₂.val + pr.2.val).card : ℝ) ≤
              (#X : ℝ) * (#A₃ : ℝ) * γ / (Q * γ ^ 11)).filter fun pr => pr.1.val * a₂.val + pr.2.val = w).card : ℝ) := by
        rw [hfib_eq, Nat.cast_sum]
      rw [hfibR]
      calc ∑ a₂ ∈ A₂, _ ≤ ∑ _a₂ ∈ A₂, ((#X : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10)) :=
            Finset.sum_le_sum fun a₂ ha₂ => (hper_a2 a₂ ha₂).2 w
        _ = (#A₂ : ℝ) * ((#X : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10)) := by simp
        _ = (#X : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by ring
  have hTimes_ok :
      (#((A_mul ×ˢ A₂ ×ˢ A₃) \ goodTimes) : ℝ) ≤
        ((#A_mul : ℝ) / γ + (#A₁ : ℝ) / γ) * (#A₂ : ℝ) * (#A₃ : ℝ) ∧
      ∀ w : R4 p,
        ((goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ) ≤
          (#A_mul : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by
    by_cases htf : TimesFriendly p γ A_mul
    · have hE_B := htf A₂ h2_lo h2_hi
      have hpeel := peel_heavy_of_sum_fiber (A_mul ×ˢ A₂) (fun p => p.1 * p.2)
        (Q * γ ^ 11) γ hMpos hγpos (by
          rw [← mulEnergy_eq_sum_fiber, Finset.card_product, Nat.cast_mul, mul_pow]
          exact hE_B)
      set slice := (A_mul ×ˢ A₂).filter fun p =>
        (((A_mul ×ˢ A₂).filter fun q => q.1 * q.2 = p.1 * p.2).card : ℝ) ≤ (#A_mul : ℝ) * (#A₂ : ℝ) * γ / (Q * γ ^ 11)
      constructor
      · have hsdiff_eq : #((A_mul ×ˢ A₂ ×ˢ A₃) \ goodTimes) = #((A_mul ×ˢ A₂) \ slice) * #A₃ := by
          have heq : (A_mul ×ˢ A₂ ×ˢ A₃) \ goodTimes = (((A_mul ×ˢ A₂) \ slice) ×ˢ A₃).image (fun x => (x.1.1, x.1.2, x.2)) := by
            ext ⟨a₁, a₂, a₃⟩
            simp only [Finset.mem_sdiff, goodTimes, htf, ↓reduceIte, Finset.mem_filter, Finset.mem_product,
              Finset.mem_image, slice]
            constructor
            · rintro ⟨⟨h1', h2', h3'⟩, hnot⟩
              exact ⟨((a₁, a₂), a₃), ⟨⟨⟨h1', h2'⟩, fun ⟨_, hle⟩ => hnot ⟨⟨h1', h2', h3'⟩, hle⟩⟩, h3'⟩, rfl⟩
            · rintro ⟨⟨⟨b₁, b₂⟩, b₃⟩, ⟨⟨⟨h1', h2'⟩, hnot⟩, h3'⟩, heq⟩
              cases heq; exact ⟨⟨h1', h2', h3'⟩, fun ⟨_, hle⟩ => hnot ⟨⟨h1', h2'⟩, hle⟩⟩
          rw [heq, Finset.card_image_of_injective, Finset.card_product]
          intro ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩ h
          cases h; rfl
        have hsdiffR : (#((A_mul ×ˢ A₂ ×ˢ A₃) \ goodTimes) : ℝ) = (#((A_mul ×ˢ A₂) \ slice) : ℝ) * (#A₃ : ℝ) := by
          exact_mod_cast hsdiff_eq
        rw [hsdiffR]
        have h1 : (#((A_mul ×ˢ A₂) \ slice) : ℝ) ≤ (#A_mul : ℝ) * (#A₂ : ℝ) / γ := by
          simpa [slice, Finset.card_product, Nat.cast_mul] using hpeel.1
        have h2 : (#A_mul : ℝ) * (#A₂ : ℝ) / γ * (#A₃ : ℝ) ≤
            ((#A_mul : ℝ) / γ + (#A₁ : ℝ) / γ) * (#A₂ : ℝ) * (#A₃ : ℝ) := by
          have hnn : (0 : ℝ) ≤ (#A₁ : ℝ) / γ * (#A₂ : ℝ) * (#A₃ : ℝ) :=
            mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hγpos.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          linarith [show ((#A_mul : ℝ) / γ + (#A₁ : ℝ) / γ) * (#A₂ : ℝ) * (#A₃ : ℝ) =
            (#A_mul : ℝ) * (#A₂ : ℝ) / γ * (#A₃ : ℝ) + (#A₁ : ℝ) / γ * (#A₂ : ℝ) * (#A₃ : ℝ) by ring]
        exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2
      · intro w
        have hfib_eq : (goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card =
            ∑ a₃ ∈ A₃, (slice.filter fun pr => (pr.1 * pr.2 : (R4 p)ˣ).val = w - a₃.val).card := by
          have hfib := Finset.sum_card_fiberwise_eq_card_filter
            (goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w) A₃ (fun t => t.2.2)
          have hfilt : (goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).filter (fun t => t.2.2 ∈ A₃) =
              (goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w) :=
            Finset.filter_true_of_mem fun t ht => by
              have := (Finset.mem_filter.mp ht).1
              simp only [goodTimes, htf, ↓reduceIte, Finset.mem_filter, Finset.mem_product] at this
              exact this.1.2.2
          rw [hfilt] at hfib
          rw [← hfib]
          refine Finset.sum_congr rfl fun a₃ ha₃ => ?_
          refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
          · intro ⟨a₁, a₂, b₃⟩ ht
            simp only [Finset.mem_filter, goodTimes, htf, ↓reduceIte, Finset.mem_product, slice] at ht ⊢
            obtain ⟨⟨⟨⟨h1', h2', _⟩, hle⟩, hw⟩, rfl⟩ := ht
            exact ⟨⟨⟨h1', h2'⟩, hle⟩, by simp only [Units.val_mul]; linear_combination hw⟩
          · intro ⟨a₁, a₂, b₃⟩ h1 ⟨c₁, c₂, d₃⟩ h2 heq
            exact Prod.ext (Prod.mk.inj heq).1 (Prod.ext (Prod.mk.inj heq).2 ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
          · intro ⟨a₁, a₂⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, slice, Units.val_mul] at hp
            refine ⟨(a₁, a₂, a₃), ?_, rfl⟩
            simp only [Finset.mem_filter, goodTimes, htf, ↓reduceIte, Finset.mem_product]
            exact ⟨⟨⟨⟨hp.1.1.1, hp.1.1.2, ha₃⟩, hp.1.2⟩, by linear_combination hp.2⟩, trivial⟩
        have hfibR : ((goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ) =
            ∑ a₃ ∈ A₃, ((slice.filter fun pr => (pr.1 * pr.2 : (R4 p)ˣ).val = w - a₃.val).card : ℝ) := by
          rw [hfib_eq, Nat.cast_sum]
        rw [hfibR]
        calc ∑ a₃ ∈ A₃, ((slice.filter fun pr => (pr.1 * pr.2 : (R4 p)ˣ).val = w - a₃.val).card : ℝ)
            ≤ ∑ _a₃ ∈ A₃, ((#A_mul : ℝ) * (#A₂ : ℝ) / (Q * γ ^ 10)) := by
              refine Finset.sum_le_sum fun a₃ _ => ?_
              by_cases hex : ∃ u : (R4 p)ˣ, u.val = w - a₃.val
              · obtain ⟨u, hu⟩ := hex
                have hsub : slice.filter (fun pr => (pr.1 * pr.2 : (R4 p)ˣ).val = w - a₃.val) ⊆
                    slice.filter (fun pr => pr.1 * pr.2 = u) := fun pr hpr =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpr).1,
                    Units.ext ((Finset.mem_filter.mp hpr).2.trans hu.symm)⟩
                have h2u := hpeel.2 u
                simp only [Finset.card_product, Nat.cast_mul] at h2u
                have hle := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans h2u
                simpa only [
                  show (Q * γ ^ 11 : ℝ) = (Q * γ ^ 10) * γ by rw [mul_assoc, ← pow_succ],
                  mul_div_mul_right _ _ hγpos.ne'] using hle
              · have hemp : slice.filter (fun pr => (pr.1 * pr.2 : (R4 p)ˣ).val = w - a₃.val) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro pr _ heq; exact hex ⟨pr.1 * pr.2, heq⟩
                rw [hemp, Finset.card_empty, Nat.cast_zero]
                exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                  (mul_nonneg hQpos.le (pow_nonneg hγpos.le 10))
          _ = (#A₃ : ℝ) * ((#A_mul : ℝ) * (#A₂ : ℝ) / (Q * γ ^ 10)) := by simp
          _ = (#A_mul : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by ring
    · have hsmall : (#A_mul : ℝ) < (#A₁ : ℝ) / γ := hAmul_done.resolve_right htf
      simp only [goodTimes, htf, ↓reduceIte, Finset.sdiff_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      constructor
      · rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
        have h1 : (#A_mul : ℝ) ≤ (#A_mul : ℝ) / γ + (#A₁ : ℝ) / γ := by
          have : (0 : ℝ) ≤ (#A_mul : ℝ) / γ := div_nonneg (Nat.cast_nonneg _) hγpos.le
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      · intro _; exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (mul_nonneg hQpos.le (pow_nonneg hγpos.le 10))
  let GoodPlusAll : Finset ((R4 p)ˣ × (R4 p)ˣ × (R4 p)ˣ) := P.toFinset.biUnion goodPlus
  let Good : Finset ((R4 p)ˣ × (R4 p)ˣ × (R4 p)ˣ) := GoodPlusAll ∪ goodTimes
  have hP_sum_card : (∑ X ∈ P.toFinset, #X) + #A_mul = #A₁ := by
    have hdisj_all : Disjoint (P.toFinset.biUnion id) A_mul := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨X, hX, huX⟩ := Finset.mem_biUnion.mp hu1
      exact Finset.disjoint_left.mp (hP_info X (List.mem_toFinset.mp hX)).1 huX hu2
    have hcard_biU : #(P.toFinset.biUnion id) = ∑ X ∈ P.toFinset, #X := by
      have hpw : ∀ L : List (Finset (R4 p)ˣ), L.Pairwise Disjoint →
          ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → Disjoint X Y := by
        intro L hL
        induction hL with
        | nil => intro _ h; cases h
        | cons hhd _ ih =>
          intro X hX Y hY hne
          rcases List.mem_cons.mp hX with rfl | hX'
          · rcases List.mem_cons.mp hY with rfl | hY'
            · exact (hne rfl).elim
            · exact hhd Y hY'
          · rcases List.mem_cons.mp hY with rfl | hY'
            · exact (hhd X hX').symm
            · exact ih X hX' Y hY' hne
      apply Finset.card_biUnion
      intro X hX Y hY hne
      exact hpw P hP_pw X (List.mem_toFinset.mp hX) Y (List.mem_toFinset.mp hY) hne
    have hunion : P.toFinset.biUnion id ∪ A_mul = A₁ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, id_eq, hP_cov u, or_comm]
    rw [← hunion, Finset.card_union_of_disjoint hdisj_all, hcard_biU]
  have hGood_sub : Good ⊆ A₁ ×ˢ A₂ ×ˢ A₃ := by
    intro t ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · obtain ⟨X, hX, htX⟩ := Finset.mem_biUnion.mp h1
      have hm := (Finset.mem_filter.mp htX).1
      exact Finset.mem_product.mpr ⟨(hP_cov t.1).mpr (Or.inr ⟨X, List.mem_toFinset.mp hX, (Finset.mem_product.mp hm).1⟩),
        (Finset.mem_product.mp hm).2⟩
    · by_cases htf : TimesFriendly p γ A_mul
      · simp only [goodTimes, htf, ↓reduceIte, Finset.mem_filter, Finset.mem_product] at h2
        exact Finset.mem_product.mpr ⟨(hP_cov t.1).mpr (Or.inl h2.1.1), Finset.mem_product.mpr h2.1.2⟩
      · simp only [goodTimes, htf, ↓reduceIte, Finset.notMem_empty] at h2
  refine ⟨Good, hGood_sub, ?_, ?_⟩
  · have hsdiff_sub : (A₁ ×ˢ A₂ ×ˢ A₃) \ Good ⊆
        (P.toFinset.biUnion fun X => (X ×ˢ A₂ ×ˢ A₃) \ goodPlus X) ∪ ((A_mul ×ˢ A₂ ×ˢ A₃) \ goodTimes) := by
      intro t ht
      obtain ⟨ht_in, ht_not⟩ := Finset.mem_sdiff.mp ht
      have ht1 := (Finset.mem_product.mp ht_in).1
      have ht23 := (Finset.mem_product.mp ht_in).2
      rcases (hP_cov t.1).mp ht1 with hAmul | ⟨X, hX, hXmem⟩
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hAmul, ht23⟩, ?_⟩)
        exact fun h => ht_not (Finset.mem_union_right _ h)
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨X, List.mem_toFinset.mpr hX,
          Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hXmem, ht23⟩, ?_⟩⟩)
        exact fun h => ht_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨X, List.mem_toFinset.mpr hX, h⟩))
    have hcard_le : #((A₁ ×ˢ A₂ ×ˢ A₃) \ Good) ≤
        (∑ X ∈ P.toFinset, #((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X)) + #((A_mul ×ˢ A₂ ×ˢ A₃) \ goodTimes) :=
      (Finset.card_le_card hsdiff_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _))
    have hcardR : (#((A₁ ×ˢ A₂ ×ˢ A₃) \ Good) : ℝ) ≤
        (∑ X ∈ P.toFinset, (#((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X) : ℝ)) + (#((A_mul ×ˢ A₂ ×ˢ A₃) \ goodTimes) : ℝ) := by
      exact_mod_cast hcard_le
    have hsum_P : ∑ X ∈ P.toFinset, (#((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X) : ℝ) ≤
        (∑ X ∈ P.toFinset, (#X : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / γ := by
      calc ∑ X ∈ P.toFinset, (#((X ×ˢ A₂ ×ˢ A₃) \ goodPlus X) : ℝ)
          ≤ ∑ X ∈ P.toFinset, ((#X : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / γ) :=
            Finset.sum_le_sum fun X hX => (hPlus_ok X (List.mem_toFinset.mp hX)).1
        _ = (∑ X ∈ P.toFinset, (#X : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / γ := by
            rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    have hPsumR : (∑ X ∈ P.toFinset, (#X : ℝ)) + (#A_mul : ℝ) = (#A₁ : ℝ) := by exact_mod_cast hP_sum_card
    have hprod_eq : (#(A₁ ×ˢ A₂ ×ˢ A₃) : ℝ) = (#A₁ : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) := by
      simp [Finset.card_product, mul_assoc]
    rw [hprod_eq]
    have hT1 := hTimes_ok.1
    calc (#((A₁ ×ˢ A₂ ×ˢ A₃) \ Good) : ℝ)
        ≤ (∑ X ∈ P.toFinset, (#X : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / γ +
          ((#A_mul : ℝ) / γ + (#A₁ : ℝ) / γ) * (#A₂ : ℝ) * (#A₃ : ℝ) := by linarith
      _ = ((∑ X ∈ P.toFinset, (#X : ℝ)) + (#A_mul : ℝ) + (#A₁ : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / γ := by ring
      _ = (2 * (#A₁ : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / γ := by rw [hPsumR]; ring
      _ = (2 / γ) * ((#A₁ : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ)) := by ring
  · intro w
    have hfilt_sub : Good.filter (fun t => t.1.val * t.2.1.val + t.2.2.val = w) ⊆
        (P.toFinset.biUnion fun X => (goodPlus X).filter fun t => t.1.val * t.2.1.val + t.2.2.val = w) ∪
        (goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w) := by
      intro t ht
      obtain ⟨htG, htw⟩ := Finset.mem_filter.mp ht
      rcases Finset.mem_union.mp htG with h1 | h2
      · obtain ⟨X, hX, htX⟩ := Finset.mem_biUnion.mp h1
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_filter.mpr ⟨htX, htw⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, htw⟩)
    have hcard_le : (Good.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card ≤
        (∑ X ∈ P.toFinset, ((goodPlus X).filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card) +
        (goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card :=
      (Finset.card_le_card hfilt_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _))
    have hcardR : ((Good.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ) ≤
        (∑ X ∈ P.toFinset, (((goodPlus X).filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ)) +
        ((goodTimes.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ) := by
      exact_mod_cast hcard_le
    have hsum_P : ∑ X ∈ P.toFinset, (((goodPlus X).filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ) ≤
        (∑ X ∈ P.toFinset, (#X : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by
      calc ∑ X ∈ P.toFinset, _ ≤ ∑ X ∈ P.toFinset, ((#X : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10)) :=
            Finset.sum_le_sum fun X hX => (hPlus_ok X (List.mem_toFinset.mp hX)).2 w
        _ = (∑ X ∈ P.toFinset, (#X : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by
            rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    have hPsumR : (∑ X ∈ P.toFinset, (#X : ℝ)) + (#A_mul : ℝ) = (#A₁ : ℝ) := by exact_mod_cast hP_sum_card
    have hT2 := hTimes_ok.2 w
    calc ((Good.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card : ℝ)
        ≤ (∑ X ∈ P.toFinset, (#X : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) +
          (#A_mul : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by linarith
      _ = ((∑ X ∈ P.toFinset, (#X : ℝ)) + (#A_mul : ℝ)) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by ring
      _ = (#A₁ : ℝ) * (#A₂ : ℝ) * (#A₃ : ℝ) / (Q * γ ^ 10) := by rw [hPsumR]

/- ### Part 3: Full 6-Source Curve Condenser (`cz14_six_source_condenser`) -/

private lemma partition_four_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (Φ : α → β)
    (hfib : ∀ y : β, (G.filter fun x => Φ x = y).card ≤ 4) :
    ∃ pieces : Fin 4 → Finset α,
      (∀ i, pieces i ⊆ G) ∧
      (∀ i j, i ≠ j → Disjoint (pieces i) (pieces j)) ∧
      (∀ x ∈ G, ∃ i, x ∈ pieces i) ∧
      (∀ i, Set.InjOn Φ (pieces i : Set α)) := by
  classical
  let idx (x : α) : ℕ := ((G.filter fun x' => Φ x' = Φ x).toList).idxOf x
  have hidx_lt : ∀ x ∈ G, idx x < 4 := by
    intro x hx
    have hmem : x ∈ (G.filter fun x' => Φ x' = Φ x).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx, rfl⟩)
    have hlt := List.idxOf_lt_length_of_mem hmem
    have hlen : ((G.filter fun x' => Φ x' = Φ x).toList).length ≤ 4 := by
      rw [Finset.length_toList]; exact hfib (Φ x)
    dsimp only [idx]; omega
  let pieces : Fin 4 → Finset α := fun i => G.filter fun x => idx x = i.val
  refine ⟨pieces, fun i => Finset.filter_subset _ _, fun i j hij => ?_, fun x hx => ?_, fun i => ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hij (Fin.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
  · exact ⟨⟨idx x, hidx_lt x hx⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro x hx y hy hΦ
    simp only [Finset.mem_coe, pieces, Finset.mem_filter] at hx hy
    have hL : (G.filter fun x' => Φ x' = Φ x).toList = (G.filter fun x' => Φ x' = Φ y).toList := by rw [hΦ]
    have hx_mem : x ∈ (G.filter fun x' => Φ x' = Φ x).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx.1, rfl⟩)
    have hy_mem : y ∈ (G.filter fun x' => Φ x' = Φ x).toList :=
      hL ▸ Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hy.1, rfl⟩)
    have hidx_eq : ((G.filter fun x' => Φ x' = Φ x).toList).idxOf x =
        ((G.filter fun x' => Φ x' = Φ x).toList).idxOf y := by
      have h1 : idx x = idx y := hx.2.trans hy.2.symm
      dsimp only [idx] at h1; rw [← hL] at h1; exact h1
    have hgetx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx_mem)
    have hgety := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy_mem)
    rw [← hgetx, ← hgety]; congr 1

noncomputable def mkR4Unit (p : ℕ) [Fact p.Prime] (x : R4 p)
    (h1 : x.1 ≠ 0) (h2 : x.2.1 ≠ 0) (h3 : x.2.2.1 ≠ 0) (h4 : x.2.2.2 ≠ 0) : (R4 p)ˣ :=
  ⟨x, (x.1⁻¹, x.2.1⁻¹, x.2.2.1⁻¹, x.2.2.2⁻¹),
   Prod.ext (mul_inv_cancel₀ h1) (Prod.ext (mul_inv_cancel₀ h2) (Prod.ext (mul_inv_cancel₀ h3) (mul_inv_cancel₀ h4))),
   Prod.ext (inv_mul_cancel₀ h1) (Prod.ext (inv_mul_cancel₀ h2) (Prod.ext (inv_mul_cancel₀ h3) (inv_mul_cancel₀ h4)))⟩

noncomputable def pairPhi (p : ℕ) [Fact p.Prime]
    (g₁ g₂ : ASField p → ASField p) (xy : ASField p × ASField p) : R4 p :=
  (xy.1 + xy.2, enc2F p xy.1 + enc2F p xy.2,
   g₁ xy.1 + g₂ xy.2, enc2F p (g₁ xy.1) + enc2F p (g₂ xy.2))

def isUnit4 {p : ℕ} [Fact p.Prime] (x : R4 p) : Prop :=
  x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2 ≠ 0

noncomputable def pairToUnit (p : ℕ) [Fact p.Prime]
    (g₁ g₂ : ASField p → ASField p) (xy : ASField p × ASField p) : (R4 p)ˣ :=
  if h : isUnit4 (pairPhi p g₁ g₂ xy) then
    mkR4Unit p (pairPhi p g₁ g₂ xy) h.1 h.2.1 h.2.2.1 h.2.2.2
  else 1

lemma pairToUnit_val (p : ℕ) [Fact p.Prime] (g₁ g₂ : ASField p → ASField p)
    (xy : ASField p × ASField p) (h : isUnit4 (pairPhi p g₁ g₂ xy)) :
    (pairToUnit p g₁ g₂ xy).val = pairPhi p g₁ g₂ xy := by
  simp only [pairToUnit, h, dif_pos, mkR4Unit]

private lemma pair_decomp_four (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (γ : ℝ) (hγ : 64 ≤ γ) (hHead : γ ^ 804000000 < ((p ^ p : ℕ) : ℝ))
    (Sa Sb : Finset (ASField p)) (g₁ g₂ : ASField p → ASField p)
    (hSa : ((p ^ p : ℕ) : ℝ) / γ ≤ (#Sa : ℝ))
    (hSb : ((p ^ p : ℕ) : ℝ) / γ ≤ (#Sb : ℝ))
    (hg₂ : ∀ y, ((Sb.filter fun x => g₂ x = y).card : ℝ) ≤ γ ^ 20) :
    ∃ (G : Fin 4 → Finset (ASField p × ASField p)),
      (∀ i, G i ⊆ Sa ×ˢ Sb) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
      (∀ i, Set.InjOn (pairPhi p g₁ g₂) (G i : Set _)) ∧
      (∀ i, ∀ xy ∈ G i, isUnit4 (pairPhi p g₁ g₂ xy)) ∧
      (∀ i, G i = ∅ ∨ ((p ^ p : ℕ) : ℝ) ^ 2 / γ ^ 4 ≤ (#(G i) : ℝ)) ∧
      (#((Sa ×ˢ Sb) \ (Finset.univ.biUnion G)) : ℝ) ≤ (4 / 3 / γ) * (#(Sa ×ˢ Sb) : ℝ) := by
  classical
  have hγpos : 0 < γ := by linarith
  have hγ1 : 1 ≤ γ := by linarith
  have hqpos : (0 : ℝ) < ((p ^ p : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos p)
  set Q : ℝ := ((p ^ p : ℕ) : ℝ) ^ 2
  have hQpos : (0 : ℝ) < Q := pow_pos hqpos 2
  have hSab_lo : Q / γ ^ 2 ≤ (#(Sa ×ˢ Sb) : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul,
        show Q / γ ^ 2 = (((p ^ p : ℕ) : ℝ) / γ) * (((p ^ p : ℕ) : ℝ) / γ) by simp [Q, sq, div_mul_div_comm]]
    exact mul_le_mul hSa hSb (div_nonneg hqpos.le hγpos.le) (Nat.cast_nonneg _)
  set U := (Sa ×ˢ Sb).filter fun xy => isUnit4 (pairPhi p g₁ g₂ xy)
  set L : ℕ := Nat.floor (γ ^ 20)
  have hL_ge1 : 1 ≤ L := Nat.le_floor (by simpa using one_le_pow₀ (n := 20) hγ1)
  have hL_le : (L : ℝ) ≤ γ ^ 20 := Nat.floor_le (pow_nonneg hγpos.le 20)
  have hnonunit : (#((Sa ×ˢ Sb) \ U) : ℝ) ≤ 10 * γ ^ 20 * ((p ^ p : ℕ) : ℝ) := by
    have hcard_nat : #((Sa ×ˢ Sb) \ U) ≤ 10 * L * p ^ p := by
      have henc_fib : ∀ v : ASField p, ((Finset.univ : Finset (ASField p)).filter fun z => enc2F p z = v).card ≤ 4 := by
        intro v
        set P : (ASField p)[X] := X ^ 4 + C (asTheta p) * X ^ 2 + X - C v
        have hP_deg : P.natDegree = 4 := by
          have hlow : (C (asTheta p) * X ^ 2 + X - C v : (ASField p)[X]).natDegree < 4 := by
            refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by rw [natDegree_C]; omega))
            refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt natDegree_X_le (by omega)))
            exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)) (by omega)
          have hsplit : P = X ^ 4 + (C (asTheta p) * X ^ 2 + X - C v) := by dsimp only [P]; abel
          rw [hsplit, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hlow), natDegree_X_pow]
        have hP_ne0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; omega
        have hsub : (Finset.univ : Finset (ASField p)).filter (fun z => enc2F p z = v) ⊆ P.roots.toFinset := by
          intro z hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
          have h := (Finset.mem_filter.mp hz).2
          simp only [P, enc2F, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h ⊢
          linear_combination h
        exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans (by omega)))
      have hg₂_nat : ∀ y, (Sb.filter fun z => g₂ z = y).card ≤ L := fun y => Nat.le_floor (hg₂ y)
      have hper_x : ∀ x ∈ Sa, (Sb.filter fun y => ¬ isUnit4 (pairPhi p g₁ g₂ (x, y))).card ≤ 10 * L := by
        intro x _
        let B₁ := Sb.filter fun y => x + y = 0
        let B₂ := Sb.filter fun y => enc2F p x + enc2F p y = 0
        let B₃ := Sb.filter fun y => g₁ x + g₂ y = 0
        let B₄ := Sb.filter fun y => enc2F p (g₁ x) + enc2F p (g₂ y) = 0
        have hsub : Sb.filter (fun y => ¬ isUnit4 (pairPhi p g₁ g₂ (x, y))) ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ := by
          intro y hy
          have hnot := (Finset.mem_filter.mp hy).2
          have hyS := (Finset.mem_filter.mp hy).1
          simp only [isUnit4, pairPhi, not_and_or, not_not] at hnot
          rcases hnot with h1 | h2 | h3 | h4
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, h1⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyS, h2⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyS, h3⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyS, h4⟩)
        have h1 : #B₁ ≤ 1 := (Finset.card_le_card (fun y hy => Finset.mem_singleton.mpr
          (eq_neg_of_add_eq_zero_right (Finset.mem_filter.mp hy).2))).trans (by simp)
        have h2 : #B₂ ≤ 4 := (Finset.card_le_card (fun y hy => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, eq_neg_of_add_eq_zero_right (Finset.mem_filter.mp hy).2⟩)).trans (henc_fib _)
        have h3 : #B₃ ≤ L := (Finset.card_le_card (fun y hy => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hy).1, eq_neg_of_add_eq_zero_right (Finset.mem_filter.mp hy).2⟩)).trans (hg₂_nat _)
        have h4 : #B₄ ≤ 4 * L := by
          set Z := (Finset.univ : Finset (ASField p)).filter fun z => enc2F p z = -(enc2F p (g₁ x))
          have hsub4 : B₄ ⊆ Z.biUnion (fun z => Sb.filter fun y => g₂ y = z) := fun y hy =>
            Finset.mem_biUnion.mpr ⟨g₂ y,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_neg_of_add_eq_zero_right (Finset.mem_filter.mp hy).2⟩,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, rfl⟩⟩
          calc #B₄ ≤ ∑ z ∈ Z, (Sb.filter fun y => g₂ y = z).card :=
                (Finset.card_le_card hsub4).trans Finset.card_biUnion_le
            _ ≤ ∑ _z ∈ Z, L := Finset.sum_le_sum fun z _ => hg₂_nat z
            _ = #Z * L := by simp
            _ ≤ 4 * L := Nat.mul_le_mul_right L (henc_fib _)
        have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
        omega
      have hsdiff_eq : #((Sa ×ˢ Sb) \ U) = ∑ x ∈ Sa, (Sb.filter fun y => ¬ isUnit4 (pairPhi p g₁ g₂ (x, y))).card := by
        have heq : (Sa ×ˢ Sb) \ U = (Sa ×ˢ Sb).filter (fun xy => ¬ isUnit4 (pairPhi p g₁ g₂ xy)) := by
          ext xy; simp only [U, Finset.mem_sdiff, Finset.mem_filter]; tauto
        rw [heq, Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
      rw [hsdiff_eq]
      calc ∑ x ∈ Sa, (Sb.filter fun y => ¬ isUnit4 (pairPhi p g₁ g₂ (x, y))).card
          ≤ ∑ _x ∈ Sa, (10 * L) := Finset.sum_le_sum hper_x
        _ = #Sa * (10 * L) := by simp
        _ ≤ p ^ p * (10 * L) := Nat.mul_le_mul_right _ ((Finset.card_le_univ Sa).trans_eq (card_asField p))
        _ = 10 * L * p ^ p := by ring
    have hcardR : (#((Sa ×ˢ Sb) \ U) : ℝ) ≤ 10 * (L : ℝ) * ((p ^ p : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    exact hcardR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (by norm_num)) hqpos.le)
  have hfib4 : ∀ w : R4 p, (U.filter fun xy => pairPhi p g₁ g₂ xy = w).card ≤ 4 := by
    intro w
    have hsub : U.filter (fun xy => pairPhi p g₁ g₂ xy = w) ⊆
        (Finset.univ : Finset (ASField p × ASField p)).filter (fun xy => xy.1 + xy.2 = w.1 ∧ enc2F p xy.1 + enc2F p xy.2 = w.2.1) := by
      intro xy hxy
      have hw := (Finset.mem_filter.mp hxy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg (fun z : R4 p => z.1) hw, congrArg (fun z : R4 p => z.2.1) hw⟩
    exact (Finset.card_le_card hsub).trans (enc_sum_fiber_le_four p hp5 w.1 w.2.1)
  obtain ⟨raw, hraw_sub, hraw_disj, hraw_cov, hraw_inj⟩ := partition_four_injOn U (pairPhi p g₁ g₂) hfib4
  let keep (i : Fin 4) : Finset (ASField p × ASField p) :=
    if (#(Sa ×ˢ Sb) : ℝ) / (4 * γ) ≤ (#(raw i) : ℝ) then raw i else ∅
  refine ⟨keep, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i xy hxy => ?_, fun i => ?_, ?_⟩
  · dsimp only [keep]; split_ifs
    · exact (hraw_sub i).trans (Finset.filter_subset _ _)
    · exact Finset.empty_subset _
  · dsimp only [keep]; split_ifs
    · exact hraw_disj i j hij
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  · dsimp only [keep]; split_ifs
    · exact hraw_inj i
    · simp
  · dsimp only [keep] at hxy; split_ifs at hxy
    · exact (Finset.mem_filter.mp (hraw_sub i hxy)).2
    · exact (Finset.notMem_empty _ hxy).elim
  · dsimp only [keep]; split_ifs with hk
    · right
      have h4 : (4 : ℝ) ≤ γ := by linarith
      calc Q / γ ^ 4 = (Q / γ ^ 2) / (γ * γ) := by rw [div_div]; congr 1; ring
        _ ≤ (Q / γ ^ 2) / (4 * γ) :=
            div_le_div_of_nonneg_left (div_nonneg hQpos.le (pow_nonneg hγpos.le 2)) (mul_pos (by norm_num) hγpos)
              (mul_le_mul_of_nonneg_right h4 hγpos.le)
        _ ≤ (#(Sa ×ˢ Sb) : ℝ) / (4 * γ) := div_le_div_of_nonneg_right hSab_lo (mul_nonneg (by norm_num) hγpos.le)
        _ ≤ (#(raw i) : ℝ) := hk
    · left; rfl
  · have hdrop_sub : (Sa ×ˢ Sb) \ (Finset.univ.biUnion keep) ⊆
        ((Sa ×ˢ Sb) \ U) ∪ (Finset.univ.biUnion fun i => raw i \ keep i) := by
      intro xy hxy
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hxy
      by_cases hU : xy ∈ U
      · obtain ⟨i, hi⟩ := hraw_cov xy hU
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨hi, fun hk => h2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hk⟩)⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, hU⟩)
    have hcard_le : #((Sa ×ˢ Sb) \ (Finset.univ.biUnion keep)) ≤
        #((Sa ×ˢ Sb) \ U) + ∑ i : Fin 4, #(raw i \ keep i) :=
      (Finset.card_le_card hdrop_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hcardR : (#((Sa ×ˢ Sb) \ (Finset.univ.biUnion keep)) : ℝ) ≤
        (#((Sa ×ˢ Sb) \ U) : ℝ) + ∑ i : Fin 4, (#(raw i \ keep i) : ℝ) := by exact_mod_cast hcard_le
    have hsum_drop : ∑ i : Fin 4, (#(raw i \ keep i) : ℝ) ≤ (#(Sa ×ˢ Sb) : ℝ) / γ := by
      calc ∑ i : Fin 4, (#(raw i \ keep i) : ℝ)
          ≤ ∑ _i : Fin 4, ((#(Sa ×ˢ Sb) : ℝ) / (4 * γ)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [keep]; split_ifs with hk
            · rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
              exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hγpos.le)
            · rw [Finset.sdiff_empty]; linarith
        _ = 4 * ((#(Sa ×ˢ Sb) : ℝ) / (4 * γ)) := by simp
        _ = (#(Sa ×ˢ Sb) : ℝ) / γ := by
            rw [mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
    have hnu_tiny : 10 * γ ^ 20 * ((p ^ p : ℕ) : ℝ) ≤ (1 / 3 / γ) * (#(Sa ×ˢ Sb) : ℝ) := by
      have h30 : (30 : ℝ) * γ ^ 23 ≤ ((p ^ p : ℕ) : ℝ) := by
        have h1 : (30 : ℝ) ≤ γ := by linarith
        calc (30 : ℝ) * γ ^ 23 ≤ γ * γ ^ 23 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hγpos.le 23)
          _ = γ ^ 24 := (pow_succ' γ 23).symm
          _ ≤ γ ^ 804000000 := pow_le_pow_right₀ hγ1 (by omega)
          _ ≤ ((p ^ p : ℕ) : ℝ) := hHead.le
      have hmul : 10 * γ ^ 20 * ((p ^ p : ℕ) : ℝ) ≤ (1 / 3 / γ) * (Q / γ ^ 2) := by
        have hrhs : (1 / 3 / γ) * (Q / γ ^ 2) = ((p ^ p : ℕ) : ℝ) * (((p ^ p : ℕ) : ℝ) / (3 * γ ^ 3)) := by
          simp only [Q, sq]; ring
        rw [hrhs]
        have h3 : 10 * γ ^ 20 ≤ ((p ^ p : ℕ) : ℝ) / (3 * γ ^ 3) := by
          rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hγpos 3))]
          linarith [show 10 * γ ^ 20 * (3 * γ ^ 3) = 30 * γ ^ 23 by ring]
        have := mul_le_mul_of_nonneg_left h3 hqpos.le
        linarith [show ((p ^ p : ℕ) : ℝ) * (10 * γ ^ 20) = 10 * γ ^ 20 * ((p ^ p : ℕ) : ℝ) by ring]
      exact hmul.trans (mul_le_mul_of_nonneg_left hSab_lo (div_nonneg (by norm_num) hγpos.le))
    linarith [hnonunit, show (1 / 3 / γ) * (#(Sa ×ˢ Sb) : ℝ) + (#(Sa ×ˢ Sb) : ℝ) / γ = (4 / 3 / γ) * (#(Sa ×ˢ Sb) : ℝ) by ring]

private lemma curve_piece_expanding (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (γ : ℝ) (hγ : 64 ≤ γ) (hHead : γ ^ 804000000 < ((p ^ p : ℕ) : ℝ))
    (S₁ S₂ : Finset (ASField p)) (f₁ f₂ : ASField p → ASField p)
    (hno_fp : ∀ x, f₁ x ≠ x)
    (hf₁ : ∀ y, ((S₁.filter fun x => f₁ x = y).card : ℝ) ≤ γ ^ 20)
    (hf₂ : ∀ y, ((S₂.filter fun x => f₂ x = y).card : ℝ) ≤ γ ^ 20)
    (G : Finset (ASField p × ASField p))
    (hG_sub : G ⊆ S₁ ×ˢ S₂)
    (hG_inj : Set.InjOn (pairPhi p f₁ f₂) (G : Set _))
    (hG_unit : ∀ xy ∈ G, isUnit4 (pairPhi p f₁ f₂ xy)) :
    SumProdExpanding p γ (G.image (pairToUnit p f₁ f₂)) := by
  have hγpos : 0 < γ := by linarith
  have hγ1 : 1 ≤ γ := by linarith
  have hqpos : (0 : ℝ) < ((p ^ p : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos p)
  set Q : ℝ := ((p ^ p : ℕ) : ℝ) ^ 2
  have hQpos : (0 : ℝ) < Q := pow_pos hqpos 2
  have hA_inj : Set.InjOn (pairToUnit p f₁ f₂) (G : Set _) := fun x hx y hy h =>
    hG_inj hx hy (by rw [← pairToUnit_val p f₁ f₂ x (hG_unit x hx), ← pairToUnit_val p f₁ f₂ y (hG_unit y hy), h])
  intro A_sub hA_sub hA_lo ⟨hA_add, hA_mul⟩
  have hA_ne : A_sub.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (div_pos hQpos (pow_pos hγpos 37)) hA_lo))
  have hA_hi : (#A_sub : ℝ) ≤ Q := by
    have h1 : #A_sub ≤ #G := (Finset.card_le_card hA_sub).trans_eq (Finset.card_image_of_injOn hA_inj)
    have h2 : #G ≤ (p ^ p) ^ 2 := (Finset.card_le_univ G).trans_eq (by
      rw [Fintype.card_prod, card_asField p, sq])
    have h3 : (#A_sub : ℝ) ≤ (((p ^ p) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (h1.trans h2)
    simpa only [Q, Nat.cast_pow] using h3
  have hK_ge1 : (1 : ℝ) ≤ γ ^ 346 := one_le_pow₀ hγ1
  have hHead_sp : (2 * (2 ^ 156 * (γ ^ 346) ^ 250) ^ 163) ^ 57 * (#A_sub : ℝ) < ((p ^ p : ℕ) : ℝ) ^ 3 := by
    have h2_bound : (2 : ℝ) ^ 1449453 ≤ γ ^ 241576 := by
      calc (2 : ℝ) ^ 1449453 ≤ (2 : ℝ) ^ (6 * 241576) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ 6) ^ 241576 := pow_mul 2 6 241576
        _ ≤ γ ^ 241576 := pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ^ 6 ≤ γ) 241576
    have hexpand : (2 * (2 ^ 156 * (γ ^ 346) ^ 250) ^ 163) ^ 57 = (2 : ℝ) ^ 1449453 * γ ^ 803671500 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
    have hlt_q : (2 : ℝ) ^ 1449453 * γ ^ 803671500 < ((p ^ p : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ 1449453 * γ ^ 803671500
          ≤ γ ^ 241576 * γ ^ 803671500 := mul_le_mul_of_nonneg_right h2_bound (pow_nonneg hγpos.le _)
        _ = γ ^ (241576 + 803671500) := (pow_add γ _ _).symm
        _ ≤ γ ^ 804000000 := pow_le_pow_right₀ hγ1 (by omega)
        _ < ((p ^ p : ℕ) : ℝ) := hHead
    rw [hexpand]
    calc (2 : ℝ) ^ 1449453 * γ ^ 803671500 * (#A_sub : ℝ)
        ≤ (2 : ℝ) ^ 1449453 * γ ^ 803671500 * Q :=
          mul_le_mul_of_nonneg_left hA_hi (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hγpos.le _))
      _ < ((p ^ p : ℕ) : ℝ) * Q := mul_lt_mul_of_pos_right hlt_q hQpos
      _ = ((p ^ p : ℕ) : ℝ) ^ 3 := by simp only [Q]; ring
  obtain ⟨A', hA'sub, hA'card, hcases⟩ :=
    cz14_sum_product_4d p A_sub hA_ne (γ ^ 346) hK_ge1 hA_add hA_mul hHead_sp
  have hA'_lo : Q / γ ^ 4193 ≤ (#A' : ℝ) := by
    have h2_20 : (2 : ℝ) ^ 20 ≤ γ ^ 4 := by
      calc (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 24 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (64 : ℝ) ^ 4 := by norm_num
        _ ≤ γ ^ 4 := pow_le_pow_left₀ (by norm_num) hγ 4
    calc Q / γ ^ 4193 = (Q / γ ^ 37) / (γ ^ 4 * (γ ^ 346) ^ 12) := by
          rw [div_div]; congr 1; rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ (Q / γ ^ 37) / (2 ^ 20 * (γ ^ 346) ^ 12) :=
          div_le_div_of_nonneg_left (div_nonneg hQpos.le (pow_nonneg hγpos.le 37))
            (mul_pos (by norm_num) (pow_pos (pow_pos hγpos _) 12))
            (mul_le_mul_of_nonneg_right h2_20 (pow_nonneg (pow_nonneg hγpos.le _) 12))
      _ ≤ (#A_sub : ℝ) / (2 ^ 20 * (γ ^ 346) ^ 12) :=
          div_le_div_of_nonneg_right hA_lo (mul_nonneg (by norm_num) (pow_nonneg (pow_nonneg hγpos.le _) 12))
      _ ≤ (#A' : ℝ) := hA'card
  set G' : Finset (ASField p × ASField p) := G.filter fun xy => pairToUnit p f₁ f₂ xy ∈ A'
  have hG'_img : G'.image (pairToUnit p f₁ f₂) = A' := by
    ext u; simp only [G', Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨xy, ⟨_, hxy⟩, hEq⟩ => hEq ▸ hxy, fun hu => by
      obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp (hA_sub (hA'sub hu))
      exact ⟨xy, ⟨hxy, hu⟩, rfl⟩⟩
  have hG'_card : #G' = #A' := by
    rw [← hG'_img]; exact (Finset.card_image_of_injOn (hA_inj.mono (Finset.filter_subset _ _))).symm
  have hG'_big : 16 * p ^ ((p - 1) / 2) * p ^ p < #G' := by
    have hsq_p : (p ^ ((p - 1) / 2)) ^ 2 ≤ p ^ p := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    have hsq_pR : ((p ^ ((p - 1) / 2) : ℕ) : ℝ) ^ 2 ≤ ((p ^ p : ℕ) : ℝ) := by exact_mod_cast hsq_p
    have h256 : (256 : ℝ) * γ ^ 8386 < ((p ^ p : ℕ) : ℝ) := by
      calc (256 : ℝ) * γ ^ 8386 ≤ γ ^ 2 * γ ^ 8386 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hγpos.le _)
        _ = γ ^ 8388 := (pow_add γ _ _).symm
        _ ≤ γ ^ 804000000 := pow_le_pow_right₀ hγ1 (by omega)
        _ < ((p ^ p : ℕ) : ℝ) := hHead
    have hltR : ((16 * p ^ ((p - 1) / 2) * p ^ p : ℕ) : ℝ) < (#G' : ℝ) := by
      rw [hG'_card]
      have hsq_lt : (((16 * p ^ ((p - 1) / 2) * p ^ p : ℕ) : ℝ)) ^ 2 < (Q / γ ^ 4193) ^ 2 := by
        rw [div_pow, ← pow_mul γ 4193 2, lt_div_iff₀ (pow_pos hγpos _)]
        have hcast : ((16 * p ^ ((p - 1) / 2) * p ^ p : ℕ) : ℝ) =
            16 * ((p ^ ((p - 1) / 2) : ℕ) : ℝ) * ((p ^ p : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast]
        calc (16 * ((p ^ ((p - 1) / 2) : ℕ) : ℝ) * ((p ^ p : ℕ) : ℝ)) ^ 2 * γ ^ (4193 * 2)
            = ((p ^ ((p - 1) / 2) : ℕ) : ℝ) ^ 2 * ((p ^ p : ℕ) : ℝ) ^ 2 * (256 * γ ^ 8386) := by ring
          _ ≤ ((p ^ p : ℕ) : ℝ) * ((p ^ p : ℕ) : ℝ) ^ 2 * (256 * γ ^ 8386) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_pR (pow_nonneg hqpos.le 2))
                (mul_nonneg (by norm_num) (pow_nonneg hγpos.le _))
          _ < ((p ^ p : ℕ) : ℝ) * ((p ^ p : ℕ) : ℝ) ^ 2 * ((p ^ p : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_left h256 (mul_pos hqpos (pow_pos hqpos 2))
          _ = Q ^ 2 := by simp only [Q]; ring
      have h1 : ((16 * p ^ ((p - 1) / 2) * p ^ p : ℕ) : ℝ) < Q / γ ^ 4193 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (16 * p ^ ((p - 1) / 2) * p ^ p),
          div_nonneg hQpos.le (pow_nonneg hγpos.le 4193)]
      exact lt_of_lt_of_le h1 hA'_lo
    exact_mod_cast hltR
  rcases hcases with h12_sm | h34_sm | ⟨c₁, c₂, hc₁, hc₂, r, s, hgrA⟩ | ⟨c₁, c₂, hc₁, hc₂, r, s, hgrB⟩
  · have hcard12 : #A' ≤ 4 * #((A'.image Units.val).image π₁₂) := by
      rw [← hG'_card]
      have hfib := Finset.sum_card_fiberwise_eq_card_filter G' ((A'.image Units.val).image π₁₂)
        (fun xy => (xy.1 + xy.2, enc2F p xy.1 + enc2F p xy.2))
      have hfilt : G'.filter (fun xy => (xy.1 + xy.2, enc2F p xy.1 + enc2F p xy.2) ∈ (A'.image Units.val).image π₁₂) = G' :=
        Finset.filter_true_of_mem fun xy hxy => by
          have hu : pairToUnit p f₁ f₂ xy ∈ A' := (Finset.mem_filter.mp hxy).2
          have hv := pairToUnit_val p f₁ f₂ xy (hG_unit xy (Finset.filter_subset _ _ hxy))
          exact Finset.mem_image.mpr ⟨(pairToUnit p f₁ f₂ xy).val, Finset.mem_image_of_mem Units.val hu, by rw [hv]; rfl⟩
      rw [hfilt] at hfib; rw [← hfib]
      calc ∑ uv ∈ (A'.image Units.val).image π₁₂, _
          ≤ ∑ _uv ∈ (A'.image Units.val).image π₁₂, 4 := Finset.sum_le_sum fun uv _ => by
            have hsub : G'.filter (fun xy => (xy.1 + xy.2, enc2F p xy.1 + enc2F p xy.2) = uv) ⊆
                (Finset.univ : Finset (ASField p × ASField p)).filter (fun xy => xy.1 + xy.2 = uv.1 ∧ enc2F p xy.1 + enc2F p xy.2 = uv.2) :=
              fun xy hxy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Prod.mk.inj (Finset.mem_filter.mp hxy).2).1, (Prod.mk.inj (Finset.mem_filter.mp hxy).2).2⟩
            exact (Finset.card_le_card hsub).trans (enc_sum_fiber_le_four p hp5 uv.1 uv.2)
        _ = 4 * #((A'.image Units.val).image π₁₂) := by simp [mul_comm]
    have h12_lo : Q / γ ^ 4194 ≤ (#((A'.image Units.val).image π₁₂) : ℝ) := by
      have h4 : (4 : ℝ) ≤ γ := by linarith
      have hR : (#A' : ℝ) ≤ 4 * (#((A'.image Units.val).image π₁₂) : ℝ) := by exact_mod_cast hcard12
      calc Q / γ ^ 4194 = (Q / γ ^ 4193) / γ := by rw [div_div, pow_succ]
        _ ≤ (Q / γ ^ 4193) / 4 := div_le_div_of_nonneg_left (div_nonneg hQpos.le (pow_nonneg hγpos.le _)) (by norm_num) h4
        _ ≤ (#A' : ℝ) / 4 := div_le_div_of_nonneg_right hA'_lo (by norm_num)
        _ ≤ (#((A'.image Units.val).image π₁₂) : ℝ) := by linarith
    have hsmR : ((#((A'.image Units.val).image π₁₂) : ℝ)) ^ 6 ≤ 9 * ((p ^ p : ℕ) : ℝ) ^ 11 := by
      have : ((#((A'.image Units.val).image π₁₂)) ^ 6 : ℕ) ≤ 3 ^ 2 * (p ^ p) ^ 11 := h12_sm
      exact_mod_cast this
    have hpow6 : (Q / γ ^ 4194) ^ 6 ≤ 9 * ((p ^ p : ℕ) : ℝ) ^ 11 :=
      (pow_le_pow_left₀ (div_nonneg hQpos.le (pow_nonneg hγpos.le _)) h12_lo 6).trans hsmR
    have h9 : 9 * γ ^ 25164 < ((p ^ p : ℕ) : ℝ) := by
      calc (9 : ℝ) * γ ^ 25164 ≤ γ * γ ^ 25164 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγpos.le _)
        _ = γ ^ 25165 := (pow_succ' γ _).symm
        _ ≤ γ ^ 804000000 := pow_le_pow_right₀ hγ1 (by omega)
        _ < ((p ^ p : ℕ) : ℝ) := hHead
    have hlt : 9 * ((p ^ p : ℕ) : ℝ) ^ 11 < (Q / γ ^ 4194) ^ 6 := by
      rw [div_pow, ← pow_mul γ 4194 6, lt_div_iff₀ (pow_pos hγpos _)]
      have hQ6 : Q ^ 6 = ((p ^ p : ℕ) : ℝ) ^ 11 * ((p ^ p : ℕ) : ℝ) := by simp only [Q]; ring
      rw [hQ6]
      have := mul_lt_mul_of_pos_left h9 (pow_pos hqpos 11)
      linarith [show 9 * ((p ^ p : ℕ) : ℝ) ^ 11 * γ ^ (4194 * 6) = ((p ^ p : ℕ) : ℝ) ^ 11 * (9 * γ ^ 25164) by ring]
    linarith
  · set L := Nat.floor (γ ^ 20)
    have hL_le : (L : ℝ) ≤ γ ^ 20 := Nat.floor_le (pow_nonneg hγpos.le 20)
    have hcard34 : #A' ≤ 4 * L * L * #((A'.image Units.val).image π₃₄) := by
      rw [← hG'_card]
      have hfib := Finset.sum_card_fiberwise_eq_card_filter G' ((A'.image Units.val).image π₃₄)
        (fun xy => (f₁ xy.1 + f₂ xy.2, enc2F p (f₁ xy.1) + enc2F p (f₂ xy.2)))
      have hfilt : G'.filter (fun xy => (f₁ xy.1 + f₂ xy.2, enc2F p (f₁ xy.1) + enc2F p (f₂ xy.2)) ∈ (A'.image Units.val).image π₃₄) = G' :=
        Finset.filter_true_of_mem fun xy hxy => by
          have hu : pairToUnit p f₁ f₂ xy ∈ A' := (Finset.mem_filter.mp hxy).2
          have hv := pairToUnit_val p f₁ f₂ xy (hG_unit xy (Finset.filter_subset _ _ hxy))
          exact Finset.mem_image.mpr ⟨(pairToUnit p f₁ f₂ xy).val, Finset.mem_image_of_mem Units.val hu, by rw [hv]; rfl⟩
      rw [hfilt] at hfib; rw [← hfib]
      calc ∑ uv ∈ (A'.image Units.val).image π₃₄, _
          ≤ ∑ _uv ∈ (A'.image Units.val).image π₃₄, (4 * L * L) := Finset.sum_le_sum fun uv _ => by
            set Z := (Finset.univ : Finset (ASField p × ASField p)).filter fun ab =>
              ab.1 + ab.2 = uv.1 ∧ enc2F p ab.1 + enc2F p ab.2 = uv.2
            have hsub : G'.filter (fun xy => (f₁ xy.1 + f₂ xy.2, enc2F p (f₁ xy.1) + enc2F p (f₂ xy.2)) = uv) ⊆
                Z.biUnion fun ab => (S₁.filter fun x => f₁ x = ab.1) ×ˢ (S₂.filter fun y => f₂ y = ab.2) := by
              intro xy hxy
              have hS12 := hG_sub (Finset.filter_subset _ _ (Finset.mem_filter.mp hxy).1)
              have hEq := (Finset.mem_filter.mp hxy).2
              exact Finset.mem_biUnion.mpr ⟨(f₁ xy.1, f₂ xy.2),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2⟩,
                Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hS12).1, rfl⟩,
                  Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hS12).2, rfl⟩⟩⟩
            calc (G'.filter _).card
                ≤ ∑ ab ∈ Z, ((S₁.filter fun x => f₁ x = ab.1) ×ˢ (S₂.filter fun y => f₂ y = ab.2)).card :=
                  (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              _ ≤ ∑ _ab ∈ Z, (L * L) := Finset.sum_le_sum fun ab _ => by
                  rw [Finset.card_product]
                  exact Nat.mul_le_mul (Nat.le_floor (hf₁ ab.1)) (Nat.le_floor (hf₂ ab.2))
              _ = #Z * (L * L) := by simp
              _ ≤ 4 * (L * L) := Nat.mul_le_mul_right _ (enc_sum_fiber_le_four p hp5 uv.1 uv.2)
              _ = 4 * L * L := by ring
        _ = 4 * L * L * #((A'.image Units.val).image π₃₄) := by simp [mul_comm]
    have h34_lo : Q / γ ^ 4234 ≤ (#((A'.image Units.val).image π₃₄) : ℝ) := by
      have h4 : (4 : ℝ) ≤ γ := by linarith
      have hR : (#A' : ℝ) ≤ 4 * (L : ℝ) * (L : ℝ) * (#((A'.image Units.val).image π₃₄) : ℝ) := by exact_mod_cast hcard34
      have h4LL : 4 * (L : ℝ) * (L : ℝ) ≤ γ ^ 41 := by
        calc 4 * (L : ℝ) * (L : ℝ) ≤ γ * γ ^ 20 * γ ^ 20 := by
              have h1 := mul_le_mul h4 hL_le (Nat.cast_nonneg _) hγpos.le
              exact mul_le_mul h1 hL_le (Nat.cast_nonneg _) (mul_nonneg hγpos.le (pow_nonneg hγpos.le 20))
          _ = γ ^ 41 := by rw [← pow_succ', ← pow_add]
      have hR' : (#A' : ℝ) ≤ γ ^ 41 * (#((A'.image Units.val).image π₃₄) : ℝ) :=
        hR.trans (mul_le_mul_of_nonneg_right h4LL (Nat.cast_nonneg _))
      calc Q / γ ^ 4234 = (Q / γ ^ 4193) / γ ^ 41 := by rw [div_div, ← pow_add]
        _ ≤ (#A' : ℝ) / γ ^ 41 := div_le_div_of_nonneg_right hA'_lo (pow_nonneg hγpos.le 41)
        _ ≤ (#((A'.image Units.val).image π₃₄) : ℝ) := (div_le_iff₀ (pow_pos hγpos 41)).mpr (by linarith)
    have hsmR : ((#((A'.image Units.val).image π₃₄) : ℝ)) ^ 6 ≤ 9 * ((p ^ p : ℕ) : ℝ) ^ 11 := by
      have : ((#((A'.image Units.val).image π₃₄)) ^ 6 : ℕ) ≤ 3 ^ 2 * (p ^ p) ^ 11 := h34_sm
      exact_mod_cast this
    have hpow6 : (Q / γ ^ 4234) ^ 6 ≤ 9 * ((p ^ p : ℕ) : ℝ) ^ 11 :=
      (pow_le_pow_left₀ (div_nonneg hQpos.le (pow_nonneg hγpos.le _)) h34_lo 6).trans hsmR
    have h9 : 9 * γ ^ 25404 < ((p ^ p : ℕ) : ℝ) := by
      calc (9 : ℝ) * γ ^ 25404 ≤ γ * γ ^ 25404 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγpos.le _)
        _ = γ ^ 25405 := (pow_succ' γ _).symm
        _ ≤ γ ^ 804000000 := pow_le_pow_right₀ hγ1 (by omega)
        _ < ((p ^ p : ℕ) : ℝ) := hHead
    have hlt : 9 * ((p ^ p : ℕ) : ℝ) ^ 11 < (Q / γ ^ 4234) ^ 6 := by
      rw [div_pow, ← pow_mul γ 4234 6, lt_div_iff₀ (pow_pos hγpos _)]
      have hQ6 : Q ^ 6 = ((p ^ p : ℕ) : ℝ) ^ 11 * ((p ^ p : ℕ) : ℝ) := by simp only [Q]; ring
      rw [hQ6]
      have := mul_lt_mul_of_pos_left h9 (pow_pos hqpos 11)
      linarith [show 9 * ((p ^ p : ℕ) : ℝ) ^ 11 * γ ^ (4234 * 6) = ((p ^ p : ℕ) : ℝ) ^ 11 * (9 * γ ^ 25404) by ring]
    linarith
  · refine (enc_curve_not_in_frob_graph p hp5 G' f₁ f₂ hno_fp hG'_big c₁ c₂ hc₁ hc₂ r s).1 ?_
    intro xy hxy
    have hu := hgrA (pairToUnit p f₁ f₂ xy) (Finset.mem_filter.mp hxy).2
    rw [pairToUnit_val p f₁ f₂ xy (hG_unit xy (Finset.filter_subset _ _ hxy))] at hu
    exact hu
  · refine (enc_curve_not_in_frob_graph p hp5 G' f₁ f₂ hno_fp hG'_big c₁ c₂ hc₁ hc₂ r s).2 ?_
    intro xy hxy
    have hu := hgrB (pairToUnit p f₁ f₂ xy) (Finset.mem_filter.mp hxy).2
    rw [pairToUnit_val p f₁ f₂ xy (hG_unit xy (Finset.filter_subset _ _ hxy))] at hu
    exact hu

/-- **6-source non-malleable condenser output** over `ASField p`. -/
noncomputable def ext6F (p : ℕ) [Fact p.Prime]
    (x₁ x₂ x₃ x₄ x₅ x₆ : ASField p) : ASField p × ASField p :=
  ((x₁ + x₂) * (x₃ + x₄) + (x₅ + x₆),
   (enc2F p x₁ + enc2F p x₂) * (enc2F p x₃ + enc2F p x₄) + (enc2F p x₅ + enc2F p x₆))

/-- **Main CZ14 6-Source Non-Malleable Condenser Theorem (`cz14_six_source_condenser`)**. -/
theorem cz14_six_source_condenser (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (γ : ℝ) (hγ : 64 ≤ γ) (hHead : γ ^ 804000000 < ((p ^ p : ℕ) : ℝ))
    (S₁ S₂ S₃ S₄ S₅ S₆ : Finset (ASField p))
    (hS₁ : ((p ^ p : ℕ) : ℝ) / γ ≤ (#S₁ : ℝ))
    (hS₂ : ((p ^ p : ℕ) : ℝ) / γ ≤ (#S₂ : ℝ))
    (hS₃ : ((p ^ p : ℕ) : ℝ) / γ ≤ (#S₃ : ℝ))
    (hS₄ : ((p ^ p : ℕ) : ℝ) / γ ≤ (#S₄ : ℝ))
    (hS₅ : ((p ^ p : ℕ) : ℝ) / γ ≤ (#S₅ : ℝ))
    (hS₆ : ((p ^ p : ℕ) : ℝ) / γ ≤ (#S₆ : ℝ))
    (f₁ f₂ f₃ f₄ f₅ f₆ : ASField p → ASField p)
    (hno_fp : ∀ x, f₁ x ≠ x)
    (hf₁ : ∀ y, ((S₁.filter fun x => f₁ x = y).card : ℝ) ≤ γ ^ 20)
    (hf₂ : ∀ y, ((S₂.filter fun x => f₂ x = y).card : ℝ) ≤ γ ^ 20)
    (hf₃ : ∀ y, ((S₃.filter fun x => f₃ x = y).card : ℝ) ≤ γ ^ 20)
    (hf₄ : ∀ y, ((S₄.filter fun x => f₄ x = y).card : ℝ) ≤ γ ^ 20)
    (hf₅ : ∀ y, ((S₅.filter fun x => f₅ x = y).card : ℝ) ≤ γ ^ 20)
    (hf₆ : ∀ y, ((S₆.filter fun x => f₆ x = y).card : ℝ) ≤ γ ^ 20) :
    let Ω := (S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄) ×ˢ (S₅ ×ˢ S₆)
    ∃ H ⊆ Ω,
      (#(Ω \ H) : ℝ) ≤ (6 / γ) * (#Ω : ℝ) ∧
      ∀ w : R4 p,
        ((H.filter fun t =>
          let z := ext6F p t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2
          let z' := ext6F p (f₁ t.1.1) (f₂ t.1.2) (f₃ t.2.1.1) (f₄ t.2.1.2) (f₅ t.2.2.1) (f₆ t.2.2.2)
          (z.1, z.2, z'.1, z'.2) = w).card : ℝ) ≤
          (#Ω : ℝ) / (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10) := by
  intro Ω
  have hγpos : 0 < γ := by linarith
  set Q : ℝ := ((p ^ p : ℕ) : ℝ) ^ 2
  have hQpos : (0 : ℝ) < Q := pow_pos (Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos p)) 2
  obtain ⟨G₁, hG₁_sub, hG₁_disj, hG₁_inj, hG₁_unit, hG₁_sz, hG₁_drop⟩ :=
    pair_decomp_four p hp5 γ hγ hHead S₁ S₂ f₁ f₂ hS₁ hS₂ hf₂
  obtain ⟨G₂, hG₂_sub, hG₂_disj, hG₂_inj, hG₂_unit, hG₂_sz, hG₂_drop⟩ :=
    pair_decomp_four p hp5 γ hγ hHead S₃ S₄ f₃ f₄ hS₃ hS₄ hf₄
  obtain ⟨G₃, hG₃_sub, hG₃_disj, hG₃_inj, hG₃_unit, hG₃_sz, hG₃_drop⟩ :=
    pair_decomp_four p hp5 γ hγ hHead S₅ S₆ f₅ f₆ hS₅ hS₆ hf₆
  let A₁f (i : Fin 4) : Finset (R4 p)ˣ := (G₁ i).image (pairToUnit p f₁ f₂)
  let A₂f (i : Fin 4) : Finset (R4 p)ˣ := (G₂ i).image (pairToUnit p f₃ f₄)
  let A₃f (i : Fin 4) : Finset (R4 p)ˣ := (G₃ i).image (pairToUnit p f₅ f₆)
  have hA1_inj : ∀ i, Set.InjOn (pairToUnit p f₁ f₂) (G₁ i : Set _) := fun i x hx y hy h =>
    hG₁_inj i hx hy (by rw [← pairToUnit_val p _ _ _ (hG₁_unit i x hx), ← pairToUnit_val p _ _ _ (hG₁_unit i y hy), h])
  have hA2_inj : ∀ i, Set.InjOn (pairToUnit p f₃ f₄) (G₂ i : Set _) := fun i x hx y hy h =>
    hG₂_inj i hx hy (by rw [← pairToUnit_val p _ _ _ (hG₂_unit i x hx), ← pairToUnit_val p _ _ _ (hG₂_unit i y hy), h])
  have hA3_inj : ∀ i, Set.InjOn (pairToUnit p f₅ f₆) (G₃ i : Set _) := fun i x hx y hy h =>
    hG₃_inj i hx hy (by rw [← pairToUnit_val p _ _ _ (hG₃_unit i x hx), ← pairToUnit_val p _ _ _ (hG₃_unit i y hy), h])
  have hA1_card : ∀ i, #(A₁f i) = #(G₁ i) := fun i => Finset.card_image_of_injOn (hA1_inj i)
  have hA2_card : ∀ i, #(A₂f i) = #(G₂ i) := fun i => Finset.card_image_of_injOn (hA2_inj i)
  have hA3_card : ∀ i, #(A₃f i) = #(G₃ i) := fun i => Finset.card_image_of_injOn (hA3_inj i)
  have htriple : ∀ t : Fin 4 × Fin 4 × Fin 4,
      ∃ H_t ⊆ G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2,
        (#((G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) \ H_t) : ℝ) ≤ (2 / γ) * (#(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) : ℝ) ∧
        ∀ w : R4 p,
          ((H_t.filter fun x =>
            let z := ext6F p x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
            let z' := ext6F p (f₁ x.1.1) (f₂ x.1.2) (f₃ x.2.1.1) (f₄ x.2.1.2) (f₅ x.2.2.1) (f₆ x.2.2.2)
            (z.1, z.2, z'.1, z'.2) = w).card : ℝ) ≤
            (#(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) : ℝ) / (Q * γ ^ 10) := by
    intro ⟨i₁, i₂, i₃⟩
    rcases hG₁_sz i₁ with h1e | h1lo
    · exact ⟨∅, Finset.empty_subset _, by simp [h1e], fun _ => by simp [h1e]⟩
    rcases hG₂_sz i₂ with h2e | h2lo
    · exact ⟨∅, Finset.empty_subset _, by simp [h2e], fun _ => by simp [h2e]⟩
    rcases hG₃_sz i₃ with h3e | h3lo
    · exact ⟨∅, Finset.empty_subset _, by simp [h3e], fun _ => by simp [h3e]⟩
    have hA2_hi : (#(A₂f i₂) : ℝ) ≤ Q := by
      have h1 : #(A₂f i₂) ≤ (p ^ p) ^ 2 := (hA2_card i₂).le.trans ((Finset.card_le_univ _).trans_eq (by
        rw [Fintype.card_prod, card_asField p, sq]))
      have h2 : (#(A₂f i₂) : ℝ) ≤ (((p ^ p) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      simpa only [Q, Nat.cast_pow] using h2
    have hA3_hi : (#(A₃f i₃) : ℝ) ≤ Q := by
      have h1 : #(A₃f i₃) ≤ (p ^ p) ^ 2 := (hA3_card i₃).le.trans ((Finset.card_le_univ _).trans_eq (by
        rw [Fintype.card_prod, card_asField p, sq]))
      have h2 : (#(A₃f i₃) : ℝ) ≤ (((p ^ p) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      simpa only [Q, Nat.cast_pow] using h2
    have hexp1 : SumProdExpanding p γ (A₁f i₁) :=
      curve_piece_expanding p hp5 γ hγ hHead S₁ S₂ f₁ f₂ hno_fp hf₁ hf₂ (G₁ i₁) (hG₁_sub i₁) (hG₁_inj i₁) (hG₁_unit i₁)
    obtain ⟨Good, hGood_sub, hGood_drop, hGood_fib⟩ :=
      biw_single_subset_condenser p γ hγ (A₁f i₁) (A₂f i₂) (A₃f i₃) hexp1
        (by rw [hA1_card]; exact h1lo) (by rw [hA2_card]; exact h2lo) hA2_hi
        (by rw [hA3_card]; exact h3lo) hA3_hi
    let fwd : (ASField p × ASField p) × (ASField p × ASField p) × (ASField p × ASField p) →
        (R4 p)ˣ × (R4 p)ˣ × (R4 p)ˣ :=
      fun x => (pairToUnit p f₁ f₂ x.1, pairToUnit p f₃ f₄ x.2.1, pairToUnit p f₅ f₆ x.2.2)
    have hfwd_inj : Set.InjOn fwd ((G₁ i₁ ×ˢ G₂ i₂ ×ˢ G₃ i₃ : Finset _) : Set _) := by
      intro x hx y hy heq
      simp only [Finset.mem_coe, Finset.mem_product] at hx hy
      simp only [fwd, Prod.mk.injEq] at heq
      exact Prod.ext (hA1_inj i₁ hx.1 hy.1 heq.1) (Prod.ext (hA2_inj i₂ hx.2.1 hy.2.1 heq.2.1) (hA3_inj i₃ hx.2.2 hy.2.2 heq.2.2))
    let H_t := (G₁ i₁ ×ˢ G₂ i₂ ×ˢ G₃ i₃).filter fun x => fwd x ∈ Good
    have hH_t_img : H_t.image fwd = Good := by
      ext u; simp only [H_t, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨x, ⟨_, hx⟩, hEq⟩ => hEq ▸ hx, fun hu => by
        have hmem := hGood_sub hu
        have hm23 := Finset.mem_product.mp (Finset.mem_product.mp hmem).2
        obtain ⟨x₁, hx₁, h1⟩ := Finset.mem_image.mp (Finset.mem_product.mp hmem).1
        obtain ⟨x₂, hx₂, h2⟩ := Finset.mem_image.mp hm23.1
        obtain ⟨x₃, hx₃, h3⟩ := Finset.mem_image.mp hm23.2
        exact ⟨(x₁, x₂, x₃), ⟨Finset.mem_product.mpr ⟨hx₁, Finset.mem_product.mpr ⟨hx₂, hx₃⟩⟩,
          by simp only [fwd, h1, h2, h3]; exact hu⟩, by simp only [fwd, h1, h2, h3]⟩⟩
    have hdrop_eq : #((G₁ i₁ ×ˢ G₂ i₂ ×ˢ G₃ i₃) \ H_t) = #((A₁f i₁ ×ˢ A₂f i₂ ×ˢ A₃f i₃) \ Good) := by
      have h1 : #(G₁ i₁ ×ˢ G₂ i₂ ×ˢ G₃ i₃) = #(A₁f i₁ ×ˢ A₂f i₂ ×ˢ A₃f i₃) := by
        simp only [Finset.card_product, hA1_card, hA2_card, hA3_card]
      have h2 : #H_t = #Good := by
        rw [← hH_t_img]; exact (Finset.card_image_of_injOn (hfwd_inj.mono (Finset.filter_subset _ _))).symm
      have h3 : #((G₁ i₁ ×ˢ G₂ i₂ ×ˢ G₃ i₃) \ H_t) + #H_t = #(G₁ i₁ ×ˢ G₂ i₂ ×ˢ G₃ i₃) :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => fwd x ∈ Good) (G₁ i₁ ×ˢ G₂ i₂ ×ˢ G₃ i₃))
      have h4 := Finset.card_sdiff_add_card_eq_card hGood_sub
      omega
    refine ⟨H_t, Finset.filter_subset _ _, ?_, fun w => ?_⟩
    · rw [hdrop_eq, show (#(G₁ i₁ ×ˢ G₂ i₂ ×ˢ G₃ i₃) : ℝ) = (#(A₁f i₁ ×ˢ A₂f i₂ ×ˢ A₃f i₃) : ℝ) by
        simp only [Finset.card_product, hA1_card, hA2_card, hA3_card]]
      exact hGood_drop
    · have hfib_le : (H_t.filter fun x =>
          let z := ext6F p x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
          let z' := ext6F p (f₁ x.1.1) (f₂ x.1.2) (f₃ x.2.1.1) (f₄ x.2.1.2) (f₅ x.2.2.1) (f₆ x.2.2.2)
          (z.1, z.2, z'.1, z'.2) = w).card ≤
          (Good.filter fun t => t.1.val * t.2.1.val + t.2.2.val = w).card := by
        refine Finset.card_le_card_of_injOn fwd ?_ (hfwd_inj.mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, H_t] at hx ⊢
        refine ⟨hx.1.2, ?_⟩
        have hx23 := Finset.mem_product.mp (Finset.mem_product.mp hx.1.1).2
        have h1 := pairToUnit_val p f₁ f₂ x.1 (hG₁_unit i₁ x.1 (Finset.mem_product.mp hx.1.1).1)
        have h2 := pairToUnit_val p f₃ f₄ x.2.1 (hG₂_unit i₂ x.2.1 hx23.1)
        have h3 := pairToUnit_val p f₅ f₆ x.2.2 (hG₃_unit i₃ x.2.2 hx23.2)
        simp only [fwd, h1, h2, h3]
        exact hx.2
      have hfibR := (Nat.cast_le.mpr hfib_le).trans (hGood_fib w)
      simpa only [Finset.card_product, Nat.cast_mul, hA1_card, hA2_card, hA3_card, mul_assoc] using hfibR
  choose H_t hH_sub hH_drop hH_fib using htriple
  set H := (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).biUnion H_t
  have hH_sub_Ω : H ⊆ Ω := by
    intro x hx
    obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
    have hmem := hH_sub t hxt
    have hm1 := (Finset.mem_product.mp hmem).1
    have hm23 := Finset.mem_product.mp (Finset.mem_product.mp hmem).2
    exact Finset.mem_product.mpr ⟨hG₁_sub t.1 hm1, Finset.mem_product.mpr ⟨hG₂_sub t.2.1 hm23.1, hG₃_sub t.2.2 hm23.2⟩⟩
  have hsum_G_le : (∑ t : Fin 4 × Fin 4 × Fin 4, #(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2)) ≤ #Ω := by
    have hdisj : ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)) : Set (Fin 4 × Fin 4 × Fin 4)).PairwiseDisjoint
        (fun t : Fin 4 × Fin 4 × Fin 4 => G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      apply hne
      have h1 : t₁.1 = t₂.1 := by
        by_contra h; exact Finset.disjoint_left.mp (hG₁_disj _ _ h)
          (Finset.mem_product.mp hx1).1 (Finset.mem_product.mp hx2).1
      have h2 : t₁.2.1 = t₂.2.1 := by
        by_contra h; exact Finset.disjoint_left.mp (hG₂_disj _ _ h)
          (Finset.mem_product.mp (Finset.mem_product.mp hx1).2).1 (Finset.mem_product.mp (Finset.mem_product.mp hx2).2).1
      have h3 : t₁.2.2 = t₂.2.2 := by
        by_contra h; exact Finset.disjoint_left.mp (hG₃_disj _ _ h)
          (Finset.mem_product.mp (Finset.mem_product.mp hx1).2).2 (Finset.mem_product.mp (Finset.mem_product.mp hx2).2).2
      exact Prod.ext h1 (Prod.ext h2 h3)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
    have hm1 := (Finset.mem_product.mp hxt).1
    have hm23 := Finset.mem_product.mp (Finset.mem_product.mp hxt).2
    exact Finset.mem_product.mpr ⟨hG₁_sub t.1 hm1, Finset.mem_product.mpr ⟨hG₂_sub t.2.1 hm23.1, hG₃_sub t.2.2 hm23.2⟩⟩
  refine ⟨H, hH_sub_Ω, ?_, ?_⟩
  · set U₁ := Finset.univ.biUnion G₁
    set U₂ := Finset.univ.biUnion G₂
    set U₃ := Finset.univ.biUnion G₃
    have hdrop_sub : Ω \ H ⊆
        (((S₁ ×ˢ S₂) \ U₁) ×ˢ (S₃ ×ˢ S₄) ×ˢ (S₅ ×ˢ S₆)) ∪
        ((S₁ ×ˢ S₂) ×ˢ ((S₃ ×ˢ S₄) \ U₂) ×ˢ (S₅ ×ˢ S₆)) ∪
        ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄) ×ˢ ((S₅ ×ˢ S₆) \ U₃)) ∪
        (Finset.univ.biUnion fun t : Fin 4 × Fin 4 × Fin 4 => (G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) \ H_t t) := by
      intro x hx
      obtain ⟨hxΩ, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hx1 := (Finset.mem_product.mp hxΩ).1
      have hx23 := Finset.mem_product.mp (Finset.mem_product.mp hxΩ).2
      have hx2 := hx23.1
      have hx3 := hx23.2
      by_cases h1 : x.1 ∈ U₁
      · by_cases h2 : x.2.1 ∈ U₂
        · by_cases h3 : x.2.2 ∈ U₃
          · obtain ⟨i₁, _, hi₁⟩ := Finset.mem_biUnion.mp h1
            obtain ⟨i₂, _, hi₂⟩ := Finset.mem_biUnion.mp h2
            obtain ⟨i₃, _, hi₃⟩ := Finset.mem_biUnion.mp h3
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i₁, i₂, i₃), Finset.mem_univ _,
              Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hi₁, Finset.mem_product.mpr ⟨hi₂, hi₃⟩⟩, ?_⟩⟩)
            exact fun h => hxnot (Finset.mem_biUnion.mpr ⟨(i₁, i₂, i₃), Finset.mem_univ _, h⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨hx1, Finset.mem_product.mpr ⟨hx2, Finset.mem_sdiff.mpr ⟨hx3, h3⟩⟩⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨hx1, Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hx2, h2⟩, hx3⟩⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hx1, h1⟩, Finset.mem_product.mpr ⟨hx2, hx3⟩⟩)))
    have hcard_le : #(Ω \ H) ≤
        #((S₁ ×ˢ S₂) \ U₁) * #(S₃ ×ˢ S₄) * #(S₅ ×ˢ S₆) +
        #(S₁ ×ˢ S₂) * #((S₃ ×ˢ S₄) \ U₂) * #(S₅ ×ˢ S₆) +
        #(S₁ ×ˢ S₂) * #(S₃ ×ˢ S₄) * #((S₅ ×ˢ S₆) \ U₃) +
        ∑ t : Fin 4 × Fin 4 × Fin 4, #((G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) \ H_t t) := by
      have h1 := (Finset.card_le_card hdrop_sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) Finset.card_biUnion_le))
      simpa only [Finset.card_product, mul_assoc] using h1
    have hcardR : (#(Ω \ H) : ℝ) ≤
        (#((S₁ ×ˢ S₂) \ U₁) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ) +
        (#(S₁ ×ˢ S₂) : ℝ) * (#((S₃ ×ˢ S₄) \ U₂) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ) +
        (#(S₁ ×ˢ S₂) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#((S₅ ×ˢ S₆) \ U₃) : ℝ) +
        ∑ t : Fin 4 × Fin 4 × Fin 4, (#((G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) \ H_t t) : ℝ) := by
      exact_mod_cast hcard_le
    have hΩ_eq : (#Ω : ℝ) = (#(S₁ ×ˢ S₂) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ) := by
      simp [Ω, Finset.card_product, mul_assoc]
    have ht1 : (#((S₁ ×ˢ S₂) \ U₁) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ) ≤ (4 / 3 / γ) * (#Ω : ℝ) := by
      rw [hΩ_eq]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG₁_drop (Nat.cast_nonneg (α := ℝ) #(S₃ ×ˢ S₄)))
        (Nat.cast_nonneg (α := ℝ) #(S₅ ×ˢ S₆))
      linarith [show (4 / 3 / γ) * (#(S₁ ×ˢ S₂) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ) =
        (4 / 3 / γ) * ((#(S₁ ×ˢ S₂) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ)) by ring]
    have ht2 : (#(S₁ ×ˢ S₂) : ℝ) * (#((S₃ ×ˢ S₄) \ U₂) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ) ≤ (4 / 3 / γ) * (#Ω : ℝ) := by
      rw [hΩ_eq]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂_drop (Nat.cast_nonneg (α := ℝ) #(S₁ ×ˢ S₂)))
        (Nat.cast_nonneg (α := ℝ) #(S₅ ×ˢ S₆))
      linarith [show (#(S₁ ×ˢ S₂) : ℝ) * ((4 / 3 / γ) * (#(S₃ ×ˢ S₄) : ℝ)) * (#(S₅ ×ˢ S₆) : ℝ) =
        (4 / 3 / γ) * ((#(S₁ ×ˢ S₂) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ)) by ring]
    have ht3 : (#(S₁ ×ˢ S₂) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#((S₅ ×ˢ S₆) \ U₃) : ℝ) ≤ (4 / 3 / γ) * (#Ω : ℝ) := by
      rw [hΩ_eq]
      have := mul_le_mul_of_nonneg_left hG₃_drop (mul_nonneg (Nat.cast_nonneg (α := ℝ) #(S₁ ×ˢ S₂)) (Nat.cast_nonneg (α := ℝ) #(S₃ ×ˢ S₄)))
      linarith [show (#(S₁ ×ˢ S₂) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * ((4 / 3 / γ) * (#(S₅ ×ˢ S₆) : ℝ)) =
        (4 / 3 / γ) * ((#(S₁ ×ˢ S₂) : ℝ) * (#(S₃ ×ˢ S₄) : ℝ) * (#(S₅ ×ˢ S₆) : ℝ)) by ring]
    have ht4 : ∑ t : Fin 4 × Fin 4 × Fin 4, (#((G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) \ H_t t) : ℝ) ≤ (2 / γ) * (#Ω : ℝ) := by
      have hsumR : (∑ t : Fin 4 × Fin 4 × Fin 4, (#(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) : ℝ)) ≤ (#Ω : ℝ) := by
        exact_mod_cast hsum_G_le
      calc ∑ t : Fin 4 × Fin 4 × Fin 4, _
          ≤ ∑ t : Fin 4 × Fin 4 × Fin 4, ((2 / γ) * (#(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) : ℝ)) :=
            Finset.sum_le_sum fun t _ => hH_drop t
        _ = (2 / γ) * ∑ t : Fin 4 × Fin 4 × Fin 4, (#(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / γ) * (#Ω : ℝ) := mul_le_mul_of_nonneg_left hsumR (div_nonneg (by norm_num) hγpos.le)
    linarith [show (4 / 3 / γ) * (#Ω : ℝ) + (4 / 3 / γ) * (#Ω : ℝ) + (4 / 3 / γ) * (#Ω : ℝ) + (2 / γ) * (#Ω : ℝ) =
      (6 / γ) * (#Ω : ℝ) by ring]
  · intro w
    let pred : (ASField p × ASField p) × (ASField p × ASField p) × (ASField p × ASField p) → Prop :=
      fun x =>
        let z := ext6F p x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
        let z' := ext6F p (f₁ x.1.1) (f₂ x.1.2) (f₃ x.2.1.1) (f₄ x.2.1.2) (f₅ x.2.2.1) (f₆ x.2.2.2)
        (z.1, z.2, z'.1, z'.2) = w
    have hfilt_sub : H.filter pred ⊆
        Finset.univ.biUnion fun t : Fin 4 × Fin 4 × Fin 4 => (H_t t).filter pred := by
      intro x hx
      obtain ⟨hxH, hxw⟩ := Finset.mem_filter.mp hx
      obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hxH
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hxt, hxw⟩⟩
    have hcard_le : (H.filter pred).card ≤ ∑ t : Fin 4 × Fin 4 × Fin 4, ((H_t t).filter pred).card :=
      (Finset.card_le_card hfilt_sub).trans Finset.card_biUnion_le
    have hcardR : ((H.filter pred).card : ℝ) ≤ ∑ t : Fin 4 × Fin 4 × Fin 4, (((H_t t).filter pred).card : ℝ) := by
      exact_mod_cast hcard_le
    have hsumR : (∑ t : Fin 4 × Fin 4 × Fin 4, (#(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) : ℝ)) ≤ (#Ω : ℝ) := by
      exact_mod_cast hsum_G_le
    calc ((H.filter pred).card : ℝ)
        ≤ ∑ t : Fin 4 × Fin 4 × Fin 4, (((H_t t).filter pred).card : ℝ) := hcardR
      _ ≤ ∑ t : Fin 4 × Fin 4 × Fin 4, ((#(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) : ℝ) / (Q * γ ^ 10)) :=
          Finset.sum_le_sum fun t _ => hH_fib t w
      _ = (∑ t : Fin 4 × Fin 4 × Fin 4, (#(G₁ t.1 ×ˢ G₂ t.2.1 ×ˢ G₃ t.2.2) : ℝ)) / (Q * γ ^ 10) :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (#Ω : ℝ) / (Q * γ ^ 10) :=
          div_le_div_of_nonneg_right hsumR (mul_nonneg hQpos.le (pow_nonneg hγpos.le 10))

end LeafDCZ14NM


end Mod_LeafD_CZ14_NMExt

section Mod_LeafD_AdvSRCond

open scoped BigOperators Classical
open Finset Filter ComplexityTheory LeafDAS LeafDCZ14 LeafDCZ14NM

namespace LeafDAdvSRCond

/- ## Section 1: Concrete `ℕ` Construction & `CohenPT.Runs` Poly-Time Proofs -/

def advP (n : ℕ) : ℕ :=
  if 360 ≤ n then chooseASPrime (n / 6) else 1

def advB (n : ℕ) : ℕ := (advP n ^ advP n).size - 1

def advAeff (n : ℕ) : ℕ := (advB n / 10 ^ 9) / 10

def advB0 (n : ℕ) : ℕ := advB n - advAeff n

def blk (b₀ x i : ℕ) : ℕ := (x / 2 ^ (i * b₀)) % 2 ^ b₀

def advExt6 (p b b₀ x α : ℕ) : ℕ :=
  let s := α * 2 ^ b₀
  let y₀ := blk b₀ x 0 + s
  let y₁ := blk b₀ x 1 + s
  let y₂ := blk b₀ x 2 + s
  let y₃ := blk b₀ x 3 + s
  let y₄ := blk b₀ x 4 + s
  let y₅ := blk b₀ x 5 + s
  let z₁ := asAdd p (asMul p (asAdd p y₀ y₁) (asAdd p y₂ y₃)) (asAdd p y₄ y₅)
  let z₂ := asAdd p
    (asMul p (asAdd p (asEnc2 p y₀) (asEnc2 p y₁)) (asAdd p (asEnc2 p y₂) (asEnc2 p y₃)))
    (asAdd p (asEnc2 p y₄) (asEnc2 p y₅))
  z₁ + z₂ * 2 ^ (b + 1)

def advRow (n x α j : ℕ) : ℕ :=
  let p := advP n
  let b := advB n
  let b₀ := advB0 n
  if j < 6 then blk b₀ x j else advExt6 p b b₀ x α

def advsrcondLenFn (u : ℕ) : ℕ :=
  let n := u.size - 1
  let p := advP n
  2 ^ (2 * (p ^ p).size)

def advsrcondFn (s : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let n := s.1.size - 1
  advRow n s.2.1 s.2.2.1 s.2.2.2

lemma size_two_pow_sub_one (k : ℕ) : (2 ^ k).size - 1 = k := by
  rw [Nat.size_pow]; omega

lemma two_pow_size_sub_one_le {k : ℕ} (hk : 0 < k) : 2 ^ (k.size - 1) ≤ k := by
  have h1 : 1 ≤ k.size := by
    have := Nat.lt_size.mpr (show 2 ^ 0 ≤ k by omega)
    omega
  by_contra hlt
  push Not at hlt
  have hs : k.size ≤ k.size - 1 := Nat.size_le.mpr hlt
  omega

lemma lt_two_pow_size (k : ℕ) : k < 2 ^ k.size := Nat.lt_size_self k

lemma advP_spec {n : ℕ} (hn : 360 ≤ n) :
    (advP n).Prime ∧ 5 ≤ advP n ∧ advP n < n / 6 ∧
    2 ^ (n / 18) < advP n ^ advP n ∧ advP n ^ advP n ≤ 2 ^ (n / 6) := by
  have h := chooseASPrime_spec (show 60 ≤ n / 6 by omega)
  have hdiv : (n / 6) / 3 = n / 18 := by rw [Nat.div_div_eq_div_mul]
  simpa only [advP, hn, ↓reduceIte, hdiv] using h

lemma advB_bounds {n : ℕ} (hn : 360 ≤ n) :
    n / 18 ≤ advB n ∧ advB n ≤ n / 6 ∧
    2 ^ advB n ≤ advP n ^ advP n ∧ advP n ^ advP n < 2 ^ (advB n + 1) ∧
    (advP n ^ advP n).size = advB n + 1 := by
  have hsp := advP_spec hn
  have hpp_pos : 0 < advP n ^ advP n := pow_pos hsp.1.pos _
  have hsz_ge1 : 1 ≤ (advP n ^ advP n).size := by
    have := Nat.lt_size.mpr (show 2 ^ 0 ≤ advP n ^ advP n by omega); omega
  have hsz_eq : (advP n ^ advP n).size = advB n + 1 := by unfold advB; omega
  have hlo : 2 ^ advB n ≤ advP n ^ advP n := two_pow_size_sub_one_le hpp_pos
  have hhi : advP n ^ advP n < 2 ^ (advB n + 1) := hsz_eq ▸ lt_two_pow_size _
  have hb_lo : n / 18 ≤ advB n := by
    have hlt : 2 ^ (n / 18) < 2 ^ (advB n + 1) := lt_trans hsp.2.2.2.1 hhi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have hb_hi : advB n ≤ n / 6 := by
    have hle : 2 ^ advB n ≤ 2 ^ (n / 6) := le_trans hlo hsp.2.2.2.2
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  exact ⟨hb_lo, hb_hi, hlo, hhi, hsz_eq⟩

lemma blk_lt (b₀ x i : ℕ) : blk b₀ x i < 2 ^ b₀ :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

lemma blk_inj {b₀ x y : ℕ} (hx : x < 2 ^ (6 * b₀)) (hy : y < 2 ^ (6 * b₀))
    (h : ∀ i : Fin 6, blk b₀ x i.val = blk b₀ y i.val) : x = y := by
  have haux : ∀ k a b : ℕ, a < 2 ^ (k * b₀) → b < 2 ^ (k * b₀) →
      (∀ i < k, blk b₀ a i = blk b₀ b i) → a = b := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb _; simp only [zero_mul, pow_zero] at ha hb; omega
    | succ k ih =>
      intro a b ha hb hall
      have hmod : a % 2 ^ b₀ = b % 2 ^ b₀ := by
        simpa [blk] using hall 0 (Nat.zero_lt_succ k)
      have hdiv_lt : ∀ z, z < 2 ^ ((k + 1) * b₀) → z / 2 ^ b₀ < 2 ^ (k * b₀) := by
        intro z hz
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow_add]
        simpa only [show k * b₀ + b₀ = (k + 1) * b₀ by ring] using hz
      have hdiv_eq : a / 2 ^ b₀ = b / 2 ^ b₀ := by
        apply ih _ _ (hdiv_lt a ha) (hdiv_lt b hb)
        intro i hi
        have hstep := hall (i + 1) (Nat.succ_lt_succ hi)
        unfold blk at hstep ⊢
        rw [Nat.div_div_eq_div_mul, ← pow_add, show b₀ + i * b₀ = (i + 1) * b₀ by ring]
        rw [Nat.div_div_eq_div_mul, ← pow_add, show b₀ + i * b₀ = (i + 1) * b₀ by ring]
        exact hstep
      rw [← Nat.mod_add_div a (2 ^ b₀), ← Nat.mod_add_div b (2 ^ b₀), hmod, hdiv_eq]
  exact haux 6 x y hx hy (fun i hi => h ⟨i, hi⟩)

lemma blk_mod_eq (b₀ x : ℕ) {i : ℕ} (hi : i < 6) :
    blk b₀ (x % 2 ^ (6 * b₀)) i = blk b₀ x i := by
  unfold blk
  have h1 : 2 ^ (6 * b₀) = 2 ^ (i * b₀) * 2 ^ (b₀ + (5 - i) * b₀) := by
    rw [← pow_add]; congr 1
    have : i + 1 + (5 - i) = 6 := by omega
    calc 6 * b₀ = (i + 1 + (5 - i)) * b₀ := by rw [this]
      _ = i * b₀ + (b₀ + (5 - i) * b₀) := by ring
  rw [h1, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_right b₀ ((5 - i) * b₀)))]

lemma advRow_mod_eq (n x α j : ℕ) :
    advRow n (x % 2 ^ (6 * advB0 n)) α j = advRow n x α j := by
  unfold advRow
  split_ifs with hj
  · exact blk_mod_eq _ _ hj
  · unfold advExt6
    dsimp only
    rw [blk_mod_eq _ _ (by omega), blk_mod_eq _ _ (by omega), blk_mod_eq _ _ (by omega),
        blk_mod_eq _ _ (by omega), blk_mod_eq _ _ (by omega), blk_mod_eq _ _ (by omega)]

lemma advRow_lt {n : ℕ} (hn : 360 ≤ n) (x α j : ℕ) :
    advRow n x α j < 2 ^ (2 * (advP n ^ advP n).size) := by
  have hsp := advP_spec hn
  have hbb := advB_bounds hn
  have hp_pos : 0 < advP n := hsp.1.pos
  have h2sz : 2 * (advP n ^ advP n).size = 2 * (advB n + 1) := by omega
  unfold advRow
  split_ifs with hj
  · have hlt := blk_lt (advB0 n) x j
    have hle : advB0 n ≤ 2 * (advP n ^ advP n).size := by unfold advB0; omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle)
  · unfold advExt6
    dsimp only
    have hasAdd_lt : ∀ a b, asAdd (advP n) a b < 2 ^ (advB n + 1) :=
      fun a b => lt_trans (asAdd_lt hp_pos a b) hbb.2.2.2.1
    set M := 2 ^ (advB n + 1)
    have hM2 : M * M = 2 ^ (2 * (advP n ^ advP n).size) := by
      simp only [M, ← pow_add, h2sz]; congr 1; omega
    rw [← hM2]
    have hMpos : 0 < M := Nat.pow_pos (by decide)
    have hz1 := hasAdd_lt
      (asMul (advP n) (asAdd (advP n) (blk (advB0 n) x 0 + α * 2 ^ advB0 n) (blk (advB0 n) x 1 + α * 2 ^ advB0 n))
        (asAdd (advP n) (blk (advB0 n) x 2 + α * 2 ^ advB0 n) (blk (advB0 n) x 3 + α * 2 ^ advB0 n)))
      (asAdd (advP n) (blk (advB0 n) x 4 + α * 2 ^ advB0 n) (blk (advB0 n) x 5 + α * 2 ^ advB0 n))
    have hz2 := hasAdd_lt
      (asMul (advP n) (asAdd (advP n) (asEnc2 (advP n) (blk (advB0 n) x 0 + α * 2 ^ advB0 n))
          (asEnc2 (advP n) (blk (advB0 n) x 1 + α * 2 ^ advB0 n)))
        (asAdd (advP n) (asEnc2 (advP n) (blk (advB0 n) x 2 + α * 2 ^ advB0 n))
          (asEnc2 (advP n) (blk (advB0 n) x 3 + α * 2 ^ advB0 n))))
      (asAdd (advP n) (asEnc2 (advP n) (blk (advB0 n) x 4 + α * 2 ^ advB0 n))
        (asEnc2 (advP n) (blk (advB0 n) x 5 + α * 2 ^ advB0 n)))
    have hmul : asAdd (advP n)
        (asMul (advP n) (asAdd (advP n) (asEnc2 (advP n) (blk (advB0 n) x 0 + α * 2 ^ advB0 n))
            (asEnc2 (advP n) (blk (advB0 n) x 1 + α * 2 ^ advB0 n)))
          (asAdd (advP n) (asEnc2 (advP n) (blk (advB0 n) x 2 + α * 2 ^ advB0 n))
            (asEnc2 (advP n) (blk (advB0 n) x 3 + α * 2 ^ advB0 n))))
        (asAdd (advP n) (asEnc2 (advP n) (blk (advB0 n) x 4 + α * 2 ^ advB0 n))
          (asEnc2 (advP n) (blk (advB0 n) x 5 + α * 2 ^ advB0 n))) * M ≤ (M - 1) * M :=
      Nat.mul_le_mul_right M (by omega)
    have hMM : M + (M - 1) * M = M * M := by
      cases M with
      | zero => omega
      | succ m => simp [Nat.mul_succ, Nat.succ_mul, Nat.add_comm]
    omega

lemma advExt6_asOfNat {n : ℕ} (hn : 360 ≤ n) (x α : ℕ) :
    let p := advP n
    haveI : Fact p.Prime := ⟨(advP_spec hn).1⟩
    let b := advB n
    let b₀ := advB0 n
    let z := advExt6 p b b₀ x α
    let e := fun i => asOfNat p (blk b₀ x i + α * 2 ^ b₀)
    (asOfNat p (z % 2 ^ (b + 1)), asOfNat p (z / 2 ^ (b + 1))) =
      ext6F p (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) := by
  intro p b b₀ z e
  have : Fact p.Prime := ⟨(advP_spec hn).1⟩
  have hsp := advP_spec hn
  have hbb := advB_bounds hn
  have hp_pos : 0 < p := hsp.1.pos
  set s := α * 2 ^ b₀
  set y₀ := blk b₀ x 0 + s
  set y₁ := blk b₀ x 1 + s
  set y₂ := blk b₀ x 2 + s
  set y₃ := blk b₀ x 3 + s
  set y₄ := blk b₀ x 4 + s
  set y₅ := blk b₀ x 5 + s
  set z₁ := asAdd p (asMul p (asAdd p y₀ y₁) (asAdd p y₂ y₃)) (asAdd p y₄ y₅)
  set z₂ := asAdd p
    (asMul p (asAdd p (asEnc2 p y₀) (asEnc2 p y₁)) (asAdd p (asEnc2 p y₂) (asEnc2 p y₃)))
    (asAdd p (asEnc2 p y₄) (asEnc2 p y₅))
  have hz1_lt : z₁ < 2 ^ (b + 1) := lt_trans (asAdd_lt hp_pos _ _) hbb.2.2.2.1
  have hmod : z % 2 ^ (b + 1) = z₁ := by
    change (z₁ + z₂ * 2 ^ (b + 1)) % 2 ^ (b + 1) = z₁
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz1_lt]
  have hdiv : z / 2 ^ (b + 1) = z₂ := by
    change (z₁ + z₂ * 2 ^ (b + 1)) / 2 ^ (b + 1) = z₂
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hz1_lt, zero_add]
  rw [hmod, hdiv]
  simp only [z₁, z₂, ext6F, enc2F, asOfNat_asAdd, asOfNat_asMul, asOfNat_asEnc2, e, y₀, y₁, y₂, y₃, y₄, y₅, s]

section PolyTime

open ComplexityTheory BitstringEncoding CohenPT

variable [CohenPTToolkit]

private lemma runs_advP {X A : Type} [BitstringEncoding A] {e : X → A}
    {n : X → ℕ} (hn : Runs e n) (hnle : ∀ x, n x ≤ len (e x)) (hpos : ∀ x, 0 < len (e x)) :
    Runs e (fun x => advP (n x)) := by
  have hcond : Runs e (fun x => decide (359 < n x)) := (Runs.const 359).lt hn
  have hL : Runs e (fun x => n x / 6) := hn.div (Runs.const 6)
  have hLle : ∀ x, n x / 6 ≤ len (e x) := fun x => le_trans (Nat.div_le_self _ _) (hnle x)
  have hch := LeafDAS.runs_chooseASPrime hL hLle hpos
  exact (hcond.branch hch (Runs.const 1)).eqv (fun x => by
    unfold advP
    by_cases h : 360 ≤ n x <;> simp [h, show (359 < n x ↔ 360 ≤ n x) by omega])

omit [CohenPTToolkit] in
private lemma advP_le_len {X A : Type} [BitstringEncoding A] {e : X → A}
    {n : X → ℕ} (hnle : ∀ x, n x ≤ len (e x)) (hpos : ∀ x, 0 < len (e x)) (x : X) :
    advP (n x) ≤ len (e x) := by
  unfold advP
  split_ifs with h
  · have := chooseASPrime_le (n x / 6); have := hnle x; omega
  · exact hpos x

omit [CohenPTToolkit] in
private lemma advP_pow_le_two_len {X A : Type} [BitstringEncoding A] {e : X → A}
    {n : X → ℕ} (hnle : ∀ x, n x ≤ len (e x)) (x : X) :
    advP (n x) ^ advP (n x) ≤ 2 ^ len (e x) := by
  unfold advP
  split_ifs with h
  · have hsp := chooseASPrime_spec (show 60 ≤ n x / 6 by omega)
    have hle : n x / 6 ≤ len (e x) := le_trans (Nat.div_le_self _ _) (hnle x)
    exact le_trans hsp.2.2.2.2 (Nat.pow_le_pow_right (by decide) hle)
  · simp [Nat.one_le_pow]

omit [CohenPTToolkit] in
private lemma len_quad_ge_fst (s : ℕ × ℕ × ℕ × ℕ) :
    s.1.size ≤ len s ∧ 2 * s.1.size + 1 ≤ len s ∧ 1 ≤ len s := by
  have h1 : len s = 2 * len s.1 + 1 + len s.2 := len_pair s.1 s.2
  have h2 : len s.1 = s.1.size := len_nat s.1
  omega

lemma advsrcondFn_pt : IsPolyTime advsrcondFn := by
  set e : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) := id
  have hself : Runs e id := Runs.self e
  have hu : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => s.1) := hself.comp PT.fst
  have hx : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => s.2.1) := hself.comp (PT.comp PT.fst PT.snd)
  have hα : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.1) := hself.comp (PT.comp PT.fst (PT.comp PT.snd PT.snd))
  have hj : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.2) := hself.comp (PT.comp PT.snd (PT.comp PT.snd PT.snd))
  have hn : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => s.1.size - 1) := hu.size.sub (Runs.const 1)
  have hnle : ∀ s : ℕ × ℕ × ℕ × ℕ, s.1.size - 1 ≤ len s := fun s => by have := len_quad_ge_fst s; omega
  have hpos : ∀ s : ℕ × ℕ × ℕ × ℕ, 0 < len s := fun s => by have := len_quad_ge_fst s; omega
  have hp : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => advP (s.1.size - 1)) := runs_advP hn hnle hpos
  have hple : ∀ s : ℕ × ℕ × ℕ × ℕ, advP (s.1.size - 1) ≤ len s := advP_le_len hnle hpos
  have hpp_le : ∀ s : ℕ × ℕ × ℕ × ℕ, advP (s.1.size - 1) ^ advP (s.1.size - 1) ≤ 2 ^ len s :=
    advP_pow_le_two_len hnle
  have hpp : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => advP (s.1.size - 1) ^ advP (s.1.size - 1)) :=
    hp.pow hp hple (fun s => le_trans (hple s) (le_of_lt Nat.lt_two_pow_self))
  have hb : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => advB (s.1.size - 1)) := hpp.size.sub (Runs.const 1)
  have hble : ∀ s : ℕ × ℕ × ℕ × ℕ, advB (s.1.size - 1) ≤ (s.1.size - 1) / 6 := by
    intro s
    unfold advB advP
    split_ifs with h
    · have hsp := chooseASPrime_spec (show 60 ≤ (s.1.size - 1) / 6 by omega)
      have h1 : 2 ^ ((chooseASPrime ((s.1.size - 1) / 6) ^ chooseASPrime ((s.1.size - 1) / 6)).size - 1) ≤
          2 ^ ((s.1.size - 1) / 6) :=
        le_trans (two_pow_size_sub_one_le (pow_pos hsp.1.pos _)) hsp.2.2.2.2
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
    · simp
  have hb0 : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => advB0 (s.1.size - 1)) :=
    hb.sub ((hb.div (Runs.const (10 ^ 9))).div (Runs.const 10))
  have hb0_le : ∀ s : ℕ × ℕ × ℕ × ℕ, advB0 (s.1.size - 1) ≤ (s.1.size - 1) / 6 :=
    fun s => le_trans (Nat.sub_le _ _) (hble s)
  have h2b0 : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => 2 ^ advB0 (s.1.size - 1)) :=
    Runs.two hb0 (fun s => le_trans (hb0_le s) (by have := hnle s; dsimp only [e, id]; omega)) hpos
  have h2b1 : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => 2 ^ (advB (s.1.size - 1) + 1)) :=
    Runs.two (hb.add (Runs.const 1)) (fun s => by have := hble s; have := len_quad_ge_fst s; dsimp only [e, id]; omega) hpos
  have hblk_const : ∀ i : ℕ, i < 6 → Runs e (fun s : ℕ × ℕ × ℕ × ℕ => blk (advB0 (s.1.size - 1)) s.2.1 i) := by
    intro i hi
    have hpow : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => 2 ^ (i * advB0 (s.1.size - 1))) :=
      Runs.two ((Runs.const i).mul hb0) (fun s => by
        have h1 := hb0_le s; have h2 := hnle s
        have h3 : i * ((s.1.size - 1) / 6) ≤ 6 * ((s.1.size - 1) / 6) := Nat.mul_le_mul_right _ (by omega)
        have h4 : 6 * ((s.1.size - 1) / 6) ≤ s.1.size - 1 := Nat.mul_div_le _ _
        have h5 : i * advB0 (s.1.size - 1) ≤ i * ((s.1.size - 1) / 6) := Nat.mul_le_mul_left i h1
        dsimp only [e, id]; omega) hpos
    exact (hx.div hpow).mod h2b0
  have hblk_j : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => blk (advB0 (s.1.size - 1)) s.2.1 (s.2.2.2 % 6)) := by
    have hj6 : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.2 % 6) := hj.mod (Runs.const 6)
    have hpow : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => 2 ^ ((s.2.2.2 % 6) * advB0 (s.1.size - 1))) :=
      Runs.two (hj6.mul hb0) (fun s => by
        have h1 := hb0_le s; have h2 := hnle s
        have hm : s.2.2.2 % 6 < 6 := Nat.mod_lt _ (by decide)
        have h3 : (s.2.2.2 % 6) * ((s.1.size - 1) / 6) ≤ 6 * ((s.1.size - 1) / 6) := Nat.mul_le_mul_right _ (by omega)
        have h4 : 6 * ((s.1.size - 1) / 6) ≤ s.1.size - 1 := Nat.mul_div_le _ _
        have h5 : (s.2.2.2 % 6) * advB0 (s.1.size - 1) ≤ (s.2.2.2 % 6) * ((s.1.size - 1) / 6) := Nat.mul_le_mul_left _ h1
        dsimp only [e, id]; omega) hpos
    exact (hx.div hpow).mod h2b0
  have hs_shift : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.1 * 2 ^ advB0 (s.1.size - 1)) := hα.mul h2b0
  have hy0 := (hblk_const 0 (by omega)).add hs_shift
  have hy1 := (hblk_const 1 (by omega)).add hs_shift
  have hy2 := (hblk_const 2 (by omega)).add hs_shift
  have hy3 := (hblk_const 3 (by omega)).add hs_shift
  have hy4 := (hblk_const 4 (by omega)).add hs_shift
  have hy5 := (hblk_const 5 (by omega)).add hs_shift
  have hz1 := runs_asAdd hp (runs_asMul hp (runs_asAdd hp hy0 hy1 hple hpp_le) (runs_asAdd hp hy2 hy3 hple hpp_le) hple hpp_le)
    (runs_asAdd hp hy4 hy5 hple hpp_le) hple hpp_le
  have he0 := runs_asEnc2 hp hy0 hple hpp_le
  have he1 := runs_asEnc2 hp hy1 hple hpp_le
  have he2 := runs_asEnc2 hp hy2 hple hpp_le
  have he3 := runs_asEnc2 hp hy3 hple hpp_le
  have he4 := runs_asEnc2 hp hy4 hple hpp_le
  have he5 := runs_asEnc2 hp hy5 hple hpp_le
  have hz2 := runs_asAdd hp (runs_asMul hp (runs_asAdd hp he0 he1 hple hpp_le) (runs_asAdd hp he2 he3 hple hpp_le) hple hpp_le)
    (runs_asAdd hp he4 he5 hple hpp_le) hple hpp_le
  have hext6 := hz1.add (hz2.mul h2b1)
  have hcond : Runs e (fun s : ℕ × ℕ × ℕ × ℕ => decide (s.2.2.2 < 6)) := hj.lt (Runs.const 6)
  have hbr := hcond.branch hblk_j hext6
  have hfinal : Runs e advsrcondFn := hbr.eqv (fun s => by
    unfold advsrcondFn advRow advExt6
    by_cases hlt : s.2.2.2 < 6
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp [hlt])
  obtain ⟨g, hg, hEq⟩ := hfinal
  exact (funext hEq) ▸ hg

lemma advsrcondLenFn_pt : IsPolyTime advsrcondLenFn := by
  have hpair_pt : IsPolyTime (fun p : ℕ × ℕ => advsrcondLenFn p.1) := by
    set e : (ℕ × ℕ) → (ℕ × ℕ) := id
    have hself : Runs e id := Runs.self e
    have hu : Runs e (fun p : ℕ × ℕ => p.1) := hself.comp PT.fst
    have hlen : ∀ p : ℕ × ℕ, 2 * p.1.size + 1 ≤ len p := fun p => by
      have h1 : len p = 2 * len p.1 + 1 + len p.2 := len_pair p.1 p.2
      have h2 : len p.1 = p.1.size := len_nat p.1
      omega
    have hn : Runs e (fun p : ℕ × ℕ => p.1.size - 1) := hu.size.sub (Runs.const 1)
    have hnle : ∀ p : ℕ × ℕ, p.1.size - 1 ≤ len p := fun p => by have := hlen p; omega
    have hpos : ∀ p : ℕ × ℕ, 0 < len p := fun p => by have := hlen p; omega
    have hp := runs_advP hn hnle hpos
    have hple := advP_le_len hnle hpos
    have hpp : Runs e (fun p : ℕ × ℕ => advP (p.1.size - 1) ^ advP (p.1.size - 1)) :=
      hp.pow hp hple (fun p => le_trans (hple p) (le_of_lt Nat.lt_two_pow_self))
    have hcond : Runs e (fun p : ℕ × ℕ => decide (359 < p.1.size - 1)) := (Runs.const 359).lt hn
    have h2sz : Runs e (fun p : ℕ × ℕ =>
        if decide (359 < p.1.size - 1) then 2 * (advP (p.1.size - 1) ^ advP (p.1.size - 1)).size else 0) :=
      hcond.branch ((Runs.const 2).mul hpp.size) (Runs.const 0)
    have h2sz_le : ∀ p : ℕ × ℕ,
        (if decide (359 < p.1.size - 1) then 2 * (advP (p.1.size - 1) ^ advP (p.1.size - 1)).size else 0) ≤ len (e p) := by
      intro p
      dsimp only [e, id]
      split_ifs with h
      · simp only [decide_eq_true_eq] at h
        have h360 : 360 ≤ p.1.size - 1 := by omega
        have hsp := advP_spec h360
        have hlt : advP (p.1.size - 1) ^ advP (p.1.size - 1) < 2 ^ p.1.size :=
          lt_of_le_of_lt hsp.2.2.2.2 (Nat.pow_lt_pow_right (by decide) (by omega))
        have hsz : (advP (p.1.size - 1) ^ advP (p.1.size - 1)).size ≤ p.1.size := Nat.size_le.mpr hlt
        have := hlen p; omega
      · exact Nat.zero_le _
    have hpow := Runs.two h2sz h2sz_le hpos
    have hfinal : Runs e (fun p : ℕ × ℕ => advsrcondLenFn p.1) :=
      (hcond.branch hpow (Runs.const 4)).eqv (fun p => by
        unfold advsrcondLenFn
        by_cases h : 360 ≤ p.1.size - 1
        · have h' : 359 < p.1.size - 1 := by omega
          simp [h']
        · have h' : ¬ (359 < p.1.size - 1) := by omega
          simp [h', advP, h])
    obtain ⟨g, hg, hEq⟩ := hfinal
    exact (funext hEq) ▸ hg
  have h := PT.comp hpair_pt (PT.pair PT.id' (PT.const 0))
  exact h

end PolyTime

/- ## Section 2: Combinatorial Helpers (Light-Fiber Peeling & 6-Coordinate Pigeonhole) -/

/-- Peel light fibers of `g : ℕ → ℕ` on `T`: keeps `T' ⊆ T` where every nonempty fiber of `g`
has size at least `#T / (#Y * E)`, dropping at most `#T / E` elements. -/
lemma peel_light_fibers (T Y : Finset ℕ) (g : ℕ → ℕ) (E : ℕ)
    (hgY : ∀ x ∈ T, g x ∈ Y) :
    let T' := T.filter fun x => #T ≤ (T.filter fun u => g u = g x).card * (#Y * E)
    T' ⊆ T ∧
    #(T \ T') * E ≤ #T ∧
    ∀ y, (T'.filter fun x => g x = y).Nonempty →
      #T ≤ (T'.filter fun x => g x = y).card * (#Y * E) := by
  intro T'
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · have hfib := Finset.sum_card_fiberwise_eq_card_filter (T \ T') Y g
    have hfilt : (T \ T').filter (fun x => g x ∈ Y) = T \ T' :=
      Finset.filter_true_of_mem fun x hx => hgY x (Finset.sdiff_subset hx)
    rw [hfilt] at hfib
    have hle_each : ∀ y ∈ Y, ((T \ T').filter fun x => g x = y).card * (#Y * E) ≤ #T := by
      intro y _
      by_cases hne : ((T \ T').filter fun x => g x = y).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀s := (Finset.mem_filter.mp hx₀).1
        have hgy : g x₀ = y := (Finset.mem_filter.mp hx₀).2
        have hnot : ¬ (#T ≤ (T.filter fun u => g u = y).card * (#Y * E)) := by
          intro hge
          exact (Finset.mem_sdiff.mp hx₀s).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx₀s).1, hgy ▸ hge⟩)
        have hsub : (T \ T').filter (fun x => g x = y) ⊆ T.filter (fun u => g u = y) :=
          Finset.filter_subset_filter _ Finset.sdiff_subset
        have hlt : (T.filter fun u => g u = y).card * (#Y * E) < #T := Nat.lt_of_not_ge hnot
        exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)) (le_of_lt hlt)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
    by_cases hY0 : #Y = 0
    · have hemp : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h := hgY x hx
        rw [Finset.card_eq_zero.mp hY0] at h
        exact Finset.notMem_empty _ h
      simp [hemp]
    · have hsum : #(T \ T') * (#Y * E) ≤ #Y * #T := by
        rw [← hfib, Finset.sum_mul]
        calc ∑ y ∈ Y, ((T \ T').filter fun x => g x = y).card * (#Y * E)
            ≤ ∑ _y ∈ Y, #T := Finset.sum_le_sum hle_each
          _ = #Y * #T := by simp
      have hrew : #(T \ T') * (#Y * E) = #Y * (#(T \ T') * E) := by ring
      rw [hrew] at hsum
      exact Nat.le_of_mul_le_mul_left hsum (Nat.pos_of_ne_zero hY0)
  · intro y ⟨x₀, hx₀⟩
    have hx₀T' := (Finset.mem_filter.mp hx₀).1
    have hgy : g x₀ = y := (Finset.mem_filter.mp hx₀).2
    have hge : #T ≤ (T.filter fun u => g u = y).card * (#Y * E) := by
      have h := (Finset.mem_filter.mp hx₀T').2
      rwa [hgy] at h
    have heq : T'.filter (fun x => g x = y) = T.filter (fun u => g u = y) := by
      ext u
      simp only [T', Finset.mem_filter]
      exact ⟨fun ⟨⟨huT, _⟩, hgu⟩ => ⟨huT, hgu⟩, fun ⟨huT, hgu⟩ => ⟨⟨huT, hgu ▸ hge⟩, hgu⟩⟩
    rwa [heq]

/-- Single-coordinate pigeonhole: if every `u ∈ R` has `b u ∈ W (a u)` with `#(W y) ≤ M`,
there exists `g : ℕ → ℕ` and `V ⊆ R` with `#R ≤ M * #V` and `∀ u ∈ V, b u = g (a u)`. -/
private lemma pigeonhole_one_coord (R : Finset ℕ) (a b : ℕ → ℕ)
    (W : ℕ → Finset ℕ) (M : ℕ)
    (hmem : ∀ u ∈ R, b u ∈ W (a u)) (hW : ∀ y, #(W y) ≤ M) :
    ∃ g : ℕ → ℕ, ∃ V ⊆ R,
      #R ≤ M * #V ∧ ∀ u ∈ V, b u = g (a u) := by
  have hper : ∀ y ∈ R.image a, ∃ z,
      (R.filter fun u => a u = y).card ≤ M * (R.filter fun u => a u = y ∧ b u = z).card := by
    intro y hy
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hy
    set Ry := R.filter fun u => a u = a u₀
    have hRy_ne : Ry.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, rfl⟩⟩
    have hWy_ne : (W (a u₀)).Nonempty := ⟨b u₀, hmem u₀ hu₀⟩
    obtain ⟨z, _, hz_max⟩ := Finset.exists_max_image (W (a u₀))
      (fun z => (Ry.filter fun u => b u = z).card) hWy_ne
    have hfib := Finset.sum_card_fiberwise_eq_card_filter Ry (W (a u₀)) b
    have hfilt : Ry.filter (fun u => b u ∈ W (a u₀)) = Ry :=
      Finset.filter_true_of_mem fun u hu => by
        have h1 := Finset.mem_filter.mp hu
        rw [← h1.2]; exact hmem u h1.1
    rw [hfilt] at hfib
    refine ⟨z, ?_⟩
    have heq : R.filter (fun u => a u = a u₀ ∧ b u = z) = Ry.filter (fun u => b u = z) := by
      ext u; simp [Ry, and_assoc]
    rw [heq]
    calc #Ry = ∑ w ∈ W (a u₀), (Ry.filter fun u => b u = w).card := hfib.symm
      _ ≤ ∑ _w ∈ W (a u₀), (Ry.filter fun u => b u = z).card := Finset.sum_le_sum hz_max
      _ = #(W (a u₀)) * (Ry.filter fun u => b u = z).card := by simp
      _ ≤ M * (Ry.filter fun u => b u = z).card := Nat.mul_le_mul_right _ (hW (a u₀))
  let g : ℕ → ℕ := fun y =>
    if h : y ∈ R.image a then Classical.choose (hper y h) else 0
  let V : Finset ℕ := R.filter fun u => b u = g (a u)
  refine ⟨g, V, Finset.filter_subset _ _, ?_, fun u hu => (Finset.mem_filter.mp hu).2⟩
  have hfibR := Finset.sum_card_fiberwise_eq_card_filter R (R.image a) a
  have hfiltR : R.filter (fun u => a u ∈ R.image a) = R :=
    Finset.filter_true_of_mem fun u hu => Finset.mem_image_of_mem a hu
  rw [hfiltR] at hfibR
  have hfibV := Finset.sum_card_fiberwise_eq_card_filter V (R.image a) a
  have hfiltV : V.filter (fun u => a u ∈ R.image a) = V :=
    Finset.filter_true_of_mem fun u hu => Finset.mem_image_of_mem a (Finset.filter_subset _ _ hu)
  rw [hfiltV] at hfibV
  rw [← hfibR, ← hfibV, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hspec := Classical.choose_spec (hper y hy)
  have hgy : g y = Classical.choose (hper y hy) := dif_pos hy
  have hveq : V.filter (fun u => a u = y) = R.filter (fun u => a u = y ∧ b u = g y) := by
    ext u; simp only [V, Finset.mem_filter]
    exact ⟨fun ⟨⟨huR, hbu⟩, hay⟩ => ⟨huR, hay, hay ▸ hbu⟩, fun ⟨huR, hay, hbu⟩ => ⟨⟨huR, hay.symm ▸ hbu⟩, hay⟩⟩
  rw [hveq, hgy]
  exact hspec

/-- 6-coordinate iterated pigeonhole: extracts `V ⊆ R` and `g : Fin 6 → ℕ → ℕ` with
`#R ≤ M^6 * #V` and `∀ u ∈ V, ∀ i : Fin 6, blk b₀ (f u) i = g i (blk b₀ u i)`. -/
private lemma pigeonhole_six_coords (b₀ M : ℕ) (R : Finset ℕ) (f : ℕ → ℕ)
    (W : Fin 6 → ℕ → Finset ℕ)
    (hmem : ∀ u ∈ R, ∀ i : Fin 6, blk b₀ (f u) i.val ∈ W i (blk b₀ u i.val))
    (hW : ∀ i y, #(W i y) ≤ M) :
    ∃ g : Fin 6 → ℕ → ℕ, ∃ V ⊆ R,
      #R ≤ M ^ 6 * #V ∧ ∀ u ∈ V, ∀ i : Fin 6, blk b₀ (f u) i.val = g i (blk b₀ u i.val) := by
  obtain ⟨g₀, V₀, hV₀, h0, hg₀⟩ := pigeonhole_one_coord R (fun u => blk b₀ u 0) (fun u => blk b₀ (f u) 0)
    (W 0) M (fun u hu => hmem u hu 0) (hW 0)
  obtain ⟨g₁, V₁, hV₁, h1, hg₁⟩ := pigeonhole_one_coord V₀ (fun u => blk b₀ u 1) (fun u => blk b₀ (f u) 1)
    (W 1) M (fun u hu => hmem u (hV₀ hu) 1) (hW 1)
  obtain ⟨g₂, V₂, hV₂, h2, hg₂⟩ := pigeonhole_one_coord V₁ (fun u => blk b₀ u 2) (fun u => blk b₀ (f u) 2)
    (W 2) M (fun u hu => hmem u (hV₀ (hV₁ hu)) 2) (hW 2)
  obtain ⟨g₃, V₃, hV₃, h3, hg₃⟩ := pigeonhole_one_coord V₂ (fun u => blk b₀ u 3) (fun u => blk b₀ (f u) 3)
    (W 3) M (fun u hu => hmem u (hV₀ (hV₁ (hV₂ hu))) 3) (hW 3)
  obtain ⟨g₄, V₄, hV₄, h4, hg₄⟩ := pigeonhole_one_coord V₃ (fun u => blk b₀ u 4) (fun u => blk b₀ (f u) 4)
    (W 4) M (fun u hu => hmem u (hV₀ (hV₁ (hV₂ (hV₃ hu)))) 4) (hW 4)
  obtain ⟨g₅, V₅, hV₅, h5, hg₅⟩ := pigeonhole_one_coord V₄ (fun u => blk b₀ u 5) (fun u => blk b₀ (f u) 5)
    (W 5) M (fun u hu => hmem u (hV₀ (hV₁ (hV₂ (hV₃ (hV₄ hu))))) 5) (hW 5)
  let g : Fin 6 → ℕ → ℕ := fun i =>
    match i with
    | ⟨0, _⟩ => g₀ | ⟨1, _⟩ => g₁ | ⟨2, _⟩ => g₂
    | ⟨3, _⟩ => g₃ | ⟨4, _⟩ => g₄ | ⟨5, _⟩ => g₅
  refine ⟨g, V₅, hV₅.trans (hV₄.trans (hV₃.trans (hV₂.trans (hV₁.trans hV₀)))), ?_, ?_⟩
  · calc #R ≤ M * #V₀ := h0
      _ ≤ M * (M * #V₁) := Nat.mul_le_mul_left _ h1
      _ ≤ M * (M * (M * #V₂)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ ≤ M * (M * (M * (M * #V₃))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3))
      _ ≤ M * (M * (M * (M * (M * #V₄)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)))
      _ ≤ M * (M * (M * (M * (M * (M * #V₅))))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5))))
      _ = M ^ 6 * #V₅ := by ring
  · intro u hu i
    fin_cases i
    · exact hg₀ u (hV₁ (hV₂ (hV₃ (hV₄ (hV₅ hu)))))
    · exact hg₁ u (hV₂ (hV₃ (hV₄ (hV₅ hu))))
    · exact hg₂ u (hV₃ (hV₄ (hV₅ hu)))
    · exact hg₃ u (hV₄ (hV₅ hu))
    · exact hg₄ u (hV₅ hu)
    · exact hg₅ u hu

/-- Greedy coordinate-function decomposition of `S*` into pairwise-disjoint `(V_q, g_q)` pairs
with `#V_q * (E * M^6) ≥ #S*`, leaving remainder `#R_end * E ≤ #S*`. -/
private lemma greedy_extract_coord_funcs (b₀ M E : ℕ) (_hM : 1 ≤ M) (_hE : 1 ≤ E)
    (Sstar : Finset ℕ) (f : ℕ → ℕ) (W : Fin 6 → ℕ → Finset ℕ)
    (hmem : ∀ u ∈ Sstar, ∀ i : Fin 6, blk b₀ (f u) i.val ∈ W i (blk b₀ u i.val))
    (hW : ∀ i y, #(W i y) ≤ M) :
    ∀ R : Finset ℕ, R ⊆ Sstar →
      ∃ L : List (Finset ℕ × (Fin 6 → ℕ → ℕ)),
        (∀ p ∈ L, p.1 ⊆ R ∧ #Sstar ≤ E * M ^ 6 * p.1.card ∧
          ∀ u ∈ p.1, ∀ i : Fin 6, blk b₀ (f u) i.val = p.2 i (blk b₀ u i.val)) ∧
        L.Pairwise (fun p₁ p₂ => Disjoint p₁.1 p₂.1) ∧
        #(R \ L.foldr (fun p acc => p.1 ∪ acc) ∅) * E ≤ #Sstar := by
  intro R
  induction hn : #R using Nat.strong_induction_on generalizing R with
  | h k ih =>
    intro hRsub
    by_cases hdone : #R * E ≤ #Sstar
    · exact ⟨[], fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil, by simpa using hdone⟩
    · have hRbig : #Sstar < #R * E := Nat.lt_of_not_ge hdone
      obtain ⟨g, V, hVsub, hVcard, hVg⟩ := pigeonhole_six_coords b₀ M R f W
        (fun u hu i => hmem u (hRsub hu) i) hW
      have hVpos : 0 < #V := by
        by_contra h0
        have hV0 : #V = 0 := by omega
        rw [hV0, mul_zero] at hVcard
        have hR0 : #R = 0 := by omega
        rw [hR0, zero_mul] at hRbig
        exact Nat.not_lt_zero _ hRbig
      have hVsz : #Sstar ≤ E * M ^ 6 * #V := by
        have h1 : #R * E ≤ (M ^ 6 * #V) * E := Nat.mul_le_mul_right E hVcard
        have h2 : (M ^ 6 * #V) * E = E * M ^ 6 * #V := by ring
        omega
      have hR'_lt : #(R \ V) < k := by
        have := Finset.card_sdiff_add_card_eq_card hVsub
        omega
      obtain ⟨L', hL'_info, hL'_pw, hL'_rem⟩ :=
        ih #(R \ V) hR'_lt (R \ V) rfl (Finset.sdiff_subset.trans hRsub)
      refine ⟨(V, g) :: L', ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hVsub, hVsz, hVg⟩
        · have h := hL'_info p hp'
          exact ⟨h.1.trans Finset.sdiff_subset, h.2.1, h.2.2⟩
      · refine List.pairwise_cons.mpr ⟨fun p hp' => ?_, hL'_pw⟩
        rw [Finset.disjoint_left]
        intro u huV hup
        exact (Finset.mem_sdiff.mp ((hL'_info p hp').1 hup)).2 huV
      · have hsdiff : R \ (V ∪ L'.foldr (fun p acc => p.1 ∪ acc) ∅) =
            (R \ V) \ L'.foldr (fun p acc => p.1 ∪ acc) ∅ := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
        simpa only [List.foldr_cons, hsdiff] using hL'_rem

/- ## Section 3: Subcase A (CZ14 Row 6), Subcase B (Small-Image Row `i`), & Core Soundness -/

/-- Subcase A: on `V_c ⊆ ∏ S_{i,0}` where all 6 coordinate maps `g_i` have fiber size `≤ γ^20`,
`cz14_six_source_condenser` + light-fiber peeling gives `H_good ⊆ V_c` with dropped mass
`≤ #V_c / 2^β_b` and Row 6 conditional min-entropy `≥ β_b`. -/
private lemma subcase_A_sound {n : ℕ} (hn : 10 ^ 15 ≤ n)
    (α α' : ℕ) (hα : α < 2 ^ advAeff n) (hα' : α' < 2 ^ advAeff n) (hαne : α ≠ α')
    (f : ℕ → ℕ) (g : Fin 6 → ℕ → ℕ)
    (S₀ : Fin 6 → Finset ℕ) (V_c : Finset ℕ)
    (hS₀_lt : ∀ i, ∀ y ∈ S₀ i, y < 2 ^ advB0 n)
    (hS₀_fib : ∀ i y, (S₀ i |>.filter fun z => g i z = y).card ≤ 2 ^ (20 * (advB n / 10 ^ 9)))
    (hVc_sub : V_c ⊆ range (2 ^ (6 * advB0 n)))
    (hVc_in : ∀ u ∈ V_c, ∀ i : Fin 6, blk (advB0 n) u i.val ∈ S₀ i)
    (hVc_g : ∀ u ∈ V_c, ∀ i : Fin 6, blk (advB0 n) (f u) i.val = g i (blk (advB0 n) u i.val))
    (hVc_g_lt : ∀ i, ∀ y ∈ S₀ i, g i y < 2 ^ advB0 n)
    (hVc_big : 2 ^ (6 * advB0 n) ≤ 64 * 2 ^ (66 * ((advB n / 10 ^ 9) / 1000)) * #V_c) :
    let β_b := (advB n / 10 ^ 9) / 1000
    ∃ H_good ⊆ V_c,
      #(V_c \ H_good) * 2 ^ β_b ≤ #V_c ∧
      ∀ z' z : ℕ,
        2 ^ β_b * (H_good.filter fun u => advRow n u α 6 = z ∧ advRow n (f u) α' 6 = z').card ≤
          (H_good.filter fun u => advRow n (f u) α' 6 = z').card := by
  intro β_b
  have hn360 : 360 ≤ n := by omega
  have hsp := advP_spec hn360
  have hbb := advB_bounds hn360
  set p := advP n
  have : Fact p.Prime := ⟨hsp.1⟩
  have hp5 : 5 ≤ p := hsp.2.1
  set b := advB n
  set g_bits := b / 10 ^ 9
  set a_eff := advAeff n
  set b₀ := advB0 n
  have hb_ge : 5 * 10 ^ 13 ≤ b := by have := hbb.1; omega
  have hgb_ge : 50000 ≤ g_bits := by omega
  have hβ_ge : 50 ≤ β_b := by omega
  have ha_le : a_eff ≤ g_bits / 10 := le_rfl
  have hb0_add : b₀ + a_eff = b := by unfold b₀ advB0; omega
  set γ : ℝ := ((2 ^ g_bits : ℕ) : ℝ)
  have hγ : (64 : ℝ) ≤ γ := by
    have hnat : 64 ≤ 2 ^ g_bits :=
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ g_bits := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [γ]; exact_mod_cast hnat
  have hγpos : 0 < γ := by linarith
  have hHead : γ ^ 804000000 < ((p ^ p : ℕ) : ℝ) := by
    have hnat : (2 ^ g_bits) ^ 804000000 < p ^ p := by
      rw [← pow_mul]
      have hexp : g_bits * 804000000 < b := by omega
      exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hexp) hbb.2.2.1
    simpa only [γ, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr hnat
  -- Embed `y ∈ range (2^b₀)` into `ASField p` via `y + α * 2^b₀ < 2^b ≤ p^p`
  have hy_lt_pp : ∀ y < 2 ^ b₀, ∀ c < 2 ^ a_eff, y + c * 2 ^ b₀ < p ^ p := by
    intro y hy c hc
    have h1 : y + c * 2 ^ b₀ < 2 ^ b₀ + (2 ^ a_eff - 1) * 2 ^ b₀ := by
      have : c * 2 ^ b₀ ≤ (2 ^ a_eff - 1) * 2 ^ b₀ := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : 2 ^ b₀ + (2 ^ a_eff - 1) * 2 ^ b₀ = 2 ^ b := by
      have hpos : 1 ≤ 2 ^ a_eff := Nat.one_le_pow _ _ (by decide)
      calc 2 ^ b₀ + (2 ^ a_eff - 1) * 2 ^ b₀ = (1 + (2 ^ a_eff - 1)) * 2 ^ b₀ := by ring
        _ = 2 ^ a_eff * 2 ^ b₀ := by rw [Nat.add_sub_of_le hpos]
        _ = 2 ^ (a_eff + b₀) := (pow_add 2 _ _).symm
        _ = 2 ^ b := by congr 1; omega
    exact lt_of_lt_of_le (h2 ▸ h1) hbb.2.2.1
  let emb (c : ℕ) (y : ℕ) : ASField p := asOfNat p (y + c * 2 ^ b₀)
  have hemb_inj : ∀ c < 2 ^ a_eff, Set.InjOn (emb c) (range (2 ^ b₀) : Set ℕ) := by
    intro c hc y₁ hy₁ y₂ hy₂ heq
    have h1 := hy_lt_pp y₁ (Finset.mem_range.mp hy₁) c hc
    have h2 := hy_lt_pp y₂ (Finset.mem_range.mp hy₂) c hc
    have hnat : y₁ + c * 2 ^ b₀ = y₂ + c * 2 ^ b₀ := by
      have := congrArg (asToNat p) heq
      simpa only [emb, asToNat_asOfNat p h1, asToNat_asOfNat p h2] using this
    omega
  let SF (i : Fin 6) : Finset (ASField p) := (S₀ i).image (emb α)
  have hSF_card : ∀ i, #(SF i) = #(S₀ i) := fun i =>
    Finset.card_image_of_injOn ((hemb_inj α hα).mono (fun y hy => Finset.mem_range.mpr (hS₀_lt i y hy)))
  -- Product size lower bound: `#V_c ≤ ∏ #(S₀ i)` gives each `#(S₀ i) ≥ 2^b₀ / (64 * 2^(66*β_b)) ≥ p^p / γ`
  have hVc_le_prod : #V_c ≤ #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5) := by
    let pack (u : ℕ) := ((blk b₀ u 0, blk b₀ u 1), (blk b₀ u 2, blk b₀ u 3), (blk b₀ u 4, blk b₀ u 5))
    have hle := Finset.card_le_card_of_injOn pack
      (t := (S₀ 0 ×ˢ S₀ 1) ×ˢ (S₀ 2 ×ˢ S₀ 3) ×ˢ (S₀ 4 ×ˢ S₀ 5))
      (fun u hu => Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hVc_in u hu 0, hVc_in u hu 1⟩,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hVc_in u hu 2, hVc_in u hu 3⟩,
          Finset.mem_product.mpr ⟨hVc_in u hu 4, hVc_in u hu 5⟩⟩⟩)
      (fun u₁ hu₁ u₂ hu₂ heq => blk_inj (Finset.mem_range.mp (hVc_sub hu₁)) (Finset.mem_range.mp (hVc_sub hu₂)) (fun i => by
        fin_cases i <;> simp only [pack, Prod.mk.injEq] at heq <;> tauto))
    simpa only [Finset.card_product, mul_assoc] using hle
  have hSi_le : ∀ i : Fin 6, #(S₀ i) ≤ 2 ^ b₀ := fun i =>
    (Finset.card_le_card (fun y hy => Finset.mem_range.mpr (hS₀_lt i y hy))).trans_eq (Finset.card_range _)
  have hSF_lo : ∀ i : Fin 6, ((p ^ p : ℕ) : ℝ) / γ ≤ (#(SF i) : ℝ) := by
    intro i
    have hprod_le : #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5) ≤ #(S₀ i) * (2 ^ b₀) ^ 5 := by
      fin_cases i
      · calc #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5)
            ≤ #(S₀ 0) * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ := by gcongr <;> exact hSi_le _
          _ = #(S₀ 0) * (2 ^ b₀) ^ 5 := by ring
      · calc #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5)
            ≤ 2 ^ b₀ * #(S₀ 1) * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ := by gcongr <;> exact hSi_le _
          _ = #(S₀ 1) * (2 ^ b₀) ^ 5 := by ring
      · calc #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5)
            ≤ 2 ^ b₀ * 2 ^ b₀ * #(S₀ 2) * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ := by gcongr <;> exact hSi_le _
          _ = #(S₀ 2) * (2 ^ b₀) ^ 5 := by ring
      · calc #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5)
            ≤ 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * #(S₀ 3) * 2 ^ b₀ * 2 ^ b₀ := by gcongr <;> exact hSi_le _
          _ = #(S₀ 3) * (2 ^ b₀) ^ 5 := by ring
      · calc #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5)
            ≤ 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * #(S₀ 4) * 2 ^ b₀ := by gcongr <;> exact hSi_le _
          _ = #(S₀ 4) * (2 ^ b₀) ^ 5 := by ring
      · calc #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5)
            ≤ 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * #(S₀ 5) := by gcongr <;> exact hSi_le _
          _ = #(S₀ 5) * (2 ^ b₀) ^ 5 := by ring
    have hnat1 : 2 ^ b₀ ≤ 64 * 2 ^ (66 * β_b) * #(S₀ i) := by
      have hmul : 2 ^ b₀ * (2 ^ b₀) ^ 5 ≤ (64 * 2 ^ (66 * β_b) * #(S₀ i)) * (2 ^ b₀) ^ 5 := by
        have h6 : 2 ^ b₀ * (2 ^ b₀) ^ 5 = 2 ^ (6 * b₀) := by rw [← pow_succ', ← pow_mul, mul_comm]
        rw [h6]
        calc 2 ^ (6 * b₀) ≤ 64 * 2 ^ (66 * β_b) * #V_c := hVc_big
          _ ≤ 64 * 2 ^ (66 * β_b) * (#(S₀ i) * (2 ^ b₀) ^ 5) := Nat.mul_le_mul_left _ (hVc_le_prod.trans hprod_le)
          _ = (64 * 2 ^ (66 * β_b) * #(S₀ i)) * (2 ^ b₀) ^ 5 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.pow_pos (by decide)) 5)
    have hnat2 : p ^ p ≤ 2 ^ g_bits * #(S₀ i) := by
      have hexp : a_eff + 66 * β_b + 7 ≤ g_bits := by omega
      calc p ^ p ≤ 2 ^ (b + 1) := le_of_lt hbb.2.2.2.1
        _ = 2 ^ (a_eff + 1) * 2 ^ b₀ := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (a_eff + 1) * (64 * 2 ^ (66 * β_b) * #(S₀ i)) := Nat.mul_le_mul_left _ hnat1
        _ = 2 ^ (a_eff + 66 * β_b + 7) * #(S₀ i) := by
            rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; ring_nf
        _ ≤ 2 ^ g_bits * #(S₀ i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp)
    rw [hSF_card, div_le_iff₀ hγpos, mul_comm]
    dsimp only [γ]; exact_mod_cast hnat2
  -- Define tampering functions `fF i : ASField p → ASField p` with no fixed points!
  let fF (i : Fin 6) (z : ASField p) : ASField p :=
    let nval := asToNat p z
    let y := nval % 2 ^ b₀
    if nval / 2 ^ b₀ = α ∧ y ∈ S₀ i then emb α' (g i y) else z + 1
  have hfF_emb : ∀ i, ∀ y ∈ S₀ i, fF i (emb α y) = emb α' (g i y) := by
    intro i y hy
    have hylt := hS₀_lt i y hy
    have hlt := hy_lt_pp y hylt α hα
    have hto : asToNat p (emb α y) = y + α * 2 ^ b₀ := asToNat_asOfNat p hlt
    have hmod : (y + α * 2 ^ b₀) % 2 ^ b₀ = y := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hylt]
    have hdiv : (y + α * 2 ^ b₀) / 2 ^ b₀ = α := by
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hylt, zero_add]
    simp only [fF, hto, hmod, hdiv, hy, and_self, ↓reduceIte]
  have hno_fp : ∀ z : ASField p, fF 0 z ≠ z := by
    intro z
    dsimp only [fF]
    split_ifs with h
    · intro heq
      have h1 := hy_lt_pp (g 0 (asToNat p z % 2 ^ b₀)) (hVc_g_lt 0 _ h.2) α' hα'
      have hto : g 0 (asToNat p z % 2 ^ b₀) + α' * 2 ^ b₀ = asToNat p z := by
        have := congrArg (asToNat p) heq
        simpa only [emb, asToNat_asOfNat p h1] using this
      have hdiv : (g 0 (asToNat p z % 2 ^ b₀) + α' * 2 ^ b₀) / 2 ^ b₀ = α' := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt (hVc_g_lt 0 _ h.2), zero_add]
      rw [hto, h.1] at hdiv
      exact hαne hdiv
    · intro heq
      have : (1 : ASField p) = 0 := by linear_combination heq
      exact one_ne_zero this
  have hfF_fib : ∀ i : Fin 6, ∀ w : ASField p, (((SF i).filter fun z => fF i z = w).card : ℝ) ≤ γ ^ 20 := by
    intro i w
    by_cases hex : ∃ y₀ ∈ S₀ i, emb α' (g i y₀) = w
    · obtain ⟨y₀, hy₀, rfl⟩ := hex
      have hsub : (SF i).filter (fun z => fF i z = emb α' (g i y₀)) ⊆
          ((S₀ i).filter fun y => g i y = g i y₀).image (emb α) := by
        intro z hz
        obtain ⟨hzS, hfz⟩ := Finset.mem_filter.mp hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzS
        rw [hfF_emb i y hy] at hfz
        have hgy : g i y = g i y₀ :=
          hemb_inj α' hα' (Finset.mem_range.mpr (hVc_g_lt i y hy))
            (Finset.mem_range.mpr (hVc_g_lt i y₀ hy₀)) hfz
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, hgy⟩)
      have hcard : ((SF i).filter fun z => fF i z = emb α' (g i y₀)).card ≤ 2 ^ (20 * g_bits) :=
        ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hS₀_fib i (g i y₀))
      have hR : (((SF i).filter fun z => fF i z = emb α' (g i y₀)).card : ℝ) ≤ ((2 ^ (20 * g_bits) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard
      simpa only [γ, ← Nat.cast_pow, ← pow_mul, mul_comm g_bits 20] using hR
    · have hemp : (SF i).filter (fun z => fF i z = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z hz hfz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [hfF_emb i y hy] at hfz
        exact hex ⟨y, hy, hfz⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact pow_nonneg hγpos.le 20
  -- Apply `cz14_six_source_condenser`!
  obtain ⟨H_F, hHF_sub, hHF_drop, hHF_fib⟩ :=
    cz14_six_source_condenser p hp5 γ hγ hHead (SF 0) (SF 1) (SF 2) (SF 3) (SF 4) (SF 5)
      (hSF_lo 0) (hSF_lo 1) (hSF_lo 2) (hSF_lo 3) (hSF_lo 4) (hSF_lo 5)
      (fF 0) (fF 1) (fF 2) (fF 3) (fF 4) (fF 5) hno_fp
      (hfF_fib 0) (hfF_fib 1) (hfF_fib 2) (hfF_fib 3) (hfF_fib 4) (hfF_fib 5)
  set Ω_F := (SF 0 ×ˢ SF 1) ×ˢ (SF 2 ×ˢ SF 3) ×ˢ (SF 4 ×ˢ SF 5)
  let fwd (u : ℕ) :=
    ((emb α (blk b₀ u 0), emb α (blk b₀ u 1)),
     (emb α (blk b₀ u 2), emb α (blk b₀ u 3)),
     (emb α (blk b₀ u 4), emb α (blk b₀ u 5)))
  have hfwd_mem : ∀ u ∈ V_c, fwd u ∈ Ω_F := fun u hu =>
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (hVc_in u hu 0),
        Finset.mem_image_of_mem _ (hVc_in u hu 1)⟩,
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (hVc_in u hu 2),
          Finset.mem_image_of_mem _ (hVc_in u hu 3)⟩,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (hVc_in u hu 4),
          Finset.mem_image_of_mem _ (hVc_in u hu 5)⟩⟩⟩
  have hfwd_inj : Set.InjOn fwd (V_c : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    apply blk_inj (Finset.mem_range.mp (hVc_sub hu₁)) (Finset.mem_range.mp (hVc_sub hu₂))
    intro i
    apply hemb_inj α hα (Finset.mem_range.mpr (blk_lt b₀ u₁ i.val)) (Finset.mem_range.mpr (blk_lt b₀ u₂ i.val))
    fin_cases i <;> simp only [fwd, Prod.mk.injEq] at heq <;> tauto
  set H_q := V_c.filter fun u => fwd u ∈ H_F
  have hΩF_le : #Ω_F ≤ 64 * 2 ^ (66 * β_b) * #V_c := by
    have h1 : #Ω_F = #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5) := by
      simp only [Ω_F, Finset.card_product, hSF_card, mul_assoc]
    have h2 : #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5) ≤ 2 ^ (6 * b₀) := by
      calc #(S₀ 0) * #(S₀ 1) * #(S₀ 2) * #(S₀ 3) * #(S₀ 4) * #(S₀ 5)
          ≤ 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ * 2 ^ b₀ := by gcongr <;> exact hSi_le _
        _ = 2 ^ (6 * b₀) := by rw [show 6 * b₀ = b₀ + b₀ + b₀ + b₀ + b₀ + b₀ by ring, pow_add, pow_add, pow_add, pow_add, pow_add]
    exact (h1.le.trans h2).trans hVc_big
  have hdrop_Hq : #(V_c \ H_q) * (2 * 2 ^ β_b) ≤ #V_c := by
    have hsub : #(V_c \ H_q) ≤ #(Ω_F \ H_F) :=
      Finset.card_le_card_of_injOn fwd
        (fun u hu => Finset.mem_sdiff.mpr ⟨hfwd_mem u (Finset.mem_sdiff.mp hu).1,
          fun hmem => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hmem⟩)⟩)
        (hfwd_inj.mono Finset.sdiff_subset)
    have hR1 : (#(V_c \ H_q) : ℝ) ≤ (6 / γ) * (#Ω_F : ℝ) := (Nat.cast_le.mpr hsub).trans hHF_drop
    have hΩR : (#Ω_F : ℝ) ≤ (64 * 2 ^ (66 * β_b) : ℝ) * (#V_c : ℝ) := by exact_mod_cast hΩF_le
    have hmulR : (#(V_c \ H_q) : ℝ) * (2 * 2 ^ β_b : ℝ) ≤ (#V_c : ℝ) := by
      have hexp : 67 * β_b + 10 ≤ g_bits := by omega
      have hratio : (6 / γ) * (64 * 2 ^ (66 * β_b) : ℝ) * (2 * 2 ^ β_b : ℝ) ≤ 1 := by
        rw [show (6 / γ) * (64 * 2 ^ (66 * β_b) : ℝ) * (2 * 2 ^ β_b : ℝ) =
          (768 * (2 : ℝ) ^ (67 * β_b)) / γ by
          rw [show 67 * β_b = 66 * β_b + β_b by omega, pow_add]; ring]
        rw [div_le_one hγpos]
        have hnat : 768 * 2 ^ (67 * β_b) ≤ 2 ^ g_bits :=
          calc 768 * 2 ^ (67 * β_b) ≤ 2 ^ 10 * 2 ^ (67 * β_b) := Nat.mul_le_mul_right _ (by norm_num)
            _ = 2 ^ (67 * β_b + 10) := by rw [← pow_add, add_comm]
            _ ≤ 2 ^ g_bits := Nat.pow_le_pow_right (by decide) hexp
        dsimp only [γ]; exact_mod_cast hnat
      calc (#(V_c \ H_q) : ℝ) * (2 * 2 ^ β_b : ℝ)
          ≤ ((6 / γ) * (#Ω_F : ℝ)) * (2 * 2 ^ β_b : ℝ) :=
            mul_le_mul_of_nonneg_right hR1 (by positivity)
        _ ≤ ((6 / γ) * ((64 * 2 ^ (66 * β_b) : ℝ) * (#V_c : ℝ))) * (2 * 2 ^ β_b : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩR (by positivity)) (by positivity)
        _ = ((6 / γ) * (64 * 2 ^ (66 * β_b) : ℝ) * (2 * 2 ^ β_b : ℝ)) * (#V_c : ℝ) := by ring
        _ ≤ 1 * (#V_c : ℝ) := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
        _ = (#V_c : ℝ) := one_mul _
    exact_mod_cast hmulR
  -- Peel light `z' = advRow n (f u) α' 6` from `H_q`
  have hY_sub : ∀ u ∈ H_q, advRow n (f u) α' 6 ∈ range (2 ^ (2 * b + 2)) := fun u _ =>
    Finset.mem_range.mpr (by
      have hlt := advRow_lt hn360 (f u) α' 6
      rwa [hbb.2.2.2.2, show 2 * (b + 1) = 2 * b + 2 by ring] at hlt)
  have hpeel := peel_light_fibers H_q (range (2 ^ (2 * b + 2))) (fun u => advRow n (f u) α' 6) (2 * 2 ^ β_b) hY_sub
  set H_good := H_q.filter fun u => #H_q ≤ (H_q.filter fun v => advRow n (f v) α' 6 = advRow n (f u) α' 6).card *
    (#(range (2 ^ (2 * b + 2))) * (2 * 2 ^ β_b))
  refine ⟨H_good, hpeel.1.trans (Finset.filter_subset _ _), ?_, ?_⟩
  · -- Dropped mass: `V_c \ H_good ⊆ (V_c \ H_q) ∪ (H_q \ H_good)`
    have hsub : V_c \ H_good ⊆ (V_c \ H_q) ∪ (H_q \ H_good) := by
      intro u hu
      obtain ⟨huV, hunot⟩ := Finset.mem_sdiff.mp hu
      by_cases huH : u ∈ H_q
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huH, hunot⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huV, huH⟩)
    have hcard : #(V_c \ H_good) ≤ #(V_c \ H_q) + #(H_q \ H_good) :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hHq_le : #H_q ≤ #V_c := Finset.card_le_card (Finset.filter_subset _ _)
    have h1 := hdrop_Hq
    have h2 : #(H_q \ H_good) * (2 * 2 ^ β_b) ≤ #V_c := hpeel.2.1.trans hHq_le
    have h3 : (#(V_c \ H_q) + #(H_q \ H_good)) * (2 * 2 ^ β_b) ≤ 2 * #V_c := by
      rw [add_mul]; omega
    have h4 : #(V_c \ H_good) * (2 * 2 ^ β_b) ≤ 2 * #V_c :=
      le_trans (Nat.mul_le_mul_right _ hcard) h3
    have h5 : 2 * (#(V_c \ H_good) * 2 ^ β_b) ≤ 2 * #V_c := by
      linarith [show 2 * (#(V_c \ H_good) * 2 ^ β_b) = #(V_c \ H_good) * (2 * 2 ^ β_b) by ring]
    omega
  · -- Row 6 conditional min-entropy `≥ β_b` on `H_good`!
    intro z' z
    by_cases hne : (H_good.filter fun u => advRow n (f u) α' 6 = z').Nonempty
    · have hHq_ge : #V_c ≤ 2 * #H_q := by
        have hsd : #(V_c \ H_q) + #H_q = #V_c := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have h2b : 2 ≤ 2 * 2 ^ β_b := by have := Nat.one_le_pow β_b 2 (by decide); omega
        have hle : #(V_c \ H_q) * 2 ≤ #V_c := le_trans (Nat.mul_le_mul_left _ h2b) hdrop_Hq
        omega
      have hden : #V_c ≤ 2 * (H_good.filter fun u => advRow n (f u) α' 6 = z').card *
          (2 ^ (2 * b + 2) * (2 * 2 ^ β_b)) := by
        have hp2 := hpeel.2.2 z' hne
        rw [Finset.card_range] at hp2
        calc #V_c ≤ 2 * #H_q := hHq_ge
          _ ≤ 2 * ((H_good.filter fun u => advRow n (f u) α' 6 = z').card * (2 ^ (2 * b + 2) * (2 * 2 ^ β_b))) :=
              Nat.mul_le_mul_left 2 hp2
          _ = 2 * (H_good.filter fun u => advRow n (f u) α' 6 = z').card * (2 ^ (2 * b + 2) * (2 * 2 ^ β_b)) := by ring
      -- Map fiber of `(z, z')` on `H_good` injectively into `H_F` fiber of `w : R4 p`
      let w : R4 p := (asOfNat p (z % 2 ^ (b + 1)), asOfNat p (z / 2 ^ (b + 1)),
        asOfNat p (z' % 2 ^ (b + 1)), asOfNat p (z' / 2 ^ (b + 1)))
      have hnum_le : (H_good.filter fun u => advRow n u α 6 = z ∧ advRow n (f u) α' 6 = z').card ≤
          (H_F.filter fun t =>
            let zz := ext6F p t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2
            let zz' := ext6F p (fF 0 t.1.1) (fF 1 t.1.2) (fF 2 t.2.1.1) (fF 3 t.2.1.2) (fF 4 t.2.2.1) (fF 5 t.2.2.2)
            (zz.1, zz.2, zz'.1, zz'.2) = w).card := by
        apply Finset.card_le_card_of_injOn fwd
        · intro u hu
          obtain ⟨huG, hz, hz'⟩ := Finset.mem_filter.mp hu
          have huHq := hpeel.1 huG
          have huVc := (Finset.mem_filter.mp huHq).1
          have hfwdH := (Finset.mem_filter.mp huHq).2
          refine Finset.mem_filter.mpr ⟨hfwdH, ?_⟩
          have hz_eq := advExt6_asOfNat hn360 u α
          have hz'_eq := advExt6_asOfNat hn360 (f u) α'
          have hrow6 : advRow n u α 6 = advExt6 p b b₀ u α := by simp [advRow, p, b, b₀]
          have hrow6' : advRow n (f u) α' 6 = advExt6 p b b₀ (f u) α' := by simp [advRow, p, b, b₀]
          rw [hrow6] at hz; rw [hrow6'] at hz'
          have hf0 := hfF_emb 0 (blk b₀ u 0) (hVc_in u huVc 0)
          have hf1 := hfF_emb 1 (blk b₀ u 1) (hVc_in u huVc 1)
          have hf2 := hfF_emb 2 (blk b₀ u 2) (hVc_in u huVc 2)
          have hf3 := hfF_emb 3 (blk b₀ u 3) (hVc_in u huVc 3)
          have hf4 := hfF_emb 4 (blk b₀ u 4) (hVc_in u huVc 4)
          have hf5 := hfF_emb 5 (blk b₀ u 5) (hVc_in u huVc 5)
          have hg0 : blk b₀ (f u) 0 = g 0 (blk b₀ u 0) := hVc_g u huVc 0
          have hg1 : blk b₀ (f u) 1 = g 1 (blk b₀ u 1) := hVc_g u huVc 1
          have hg2 : blk b₀ (f u) 2 = g 2 (blk b₀ u 2) := hVc_g u huVc 2
          have hg3 : blk b₀ (f u) 3 = g 3 (blk b₀ u 3) := hVc_g u huVc 3
          have hg4 : blk b₀ (f u) 4 = g 4 (blk b₀ u 4) := hVc_g u huVc 4
          have hg5 : blk b₀ (f u) 5 = g 5 (blk b₀ u 5) := hVc_g u huVc 5
          dsimp only [fwd]
          rw [hf0, hf1, hf2, hf3, hf4, hf5, ← hg0, ← hg1, ← hg2, ← hg3, ← hg4, ← hg5]
          have h12 : ext6F p (emb α (blk b₀ u 0)) (emb α (blk b₀ u 1)) (emb α (blk b₀ u 2))
              (emb α (blk b₀ u 3)) (emb α (blk b₀ u 4)) (emb α (blk b₀ u 5)) =
              (asOfNat p (z % 2 ^ (b + 1)), asOfNat p (z / 2 ^ (b + 1))) := by
            rw [← hz]; exact hz_eq.symm
          have h34 : ext6F p (emb α' (blk b₀ (f u) 0)) (emb α' (blk b₀ (f u) 1)) (emb α' (blk b₀ (f u) 2))
              (emb α' (blk b₀ (f u) 3)) (emb α' (blk b₀ (f u) 4)) (emb α' (blk b₀ (f u) 5)) =
              (asOfNat p (z' % 2 ^ (b + 1)), asOfNat p (z' / 2 ^ (b + 1))) := by
            rw [← hz']; exact hz'_eq.symm
          simp only [h12, h34, w]
        · exact hfwd_inj.mono ((Finset.filter_subset _ _).trans (hpeel.1.trans (Finset.filter_subset _ _)))
      have hnumR : ((H_good.filter fun u => advRow n u α 6 = z ∧ advRow n (f u) α' 6 = z').card : ℝ) ≤
          (#Ω_F : ℝ) / (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10) := (Nat.cast_le.mpr hnum_le).trans (hHF_fib w)
      have hΩR : (#Ω_F : ℝ) ≤ (64 * 2 ^ (66 * β_b) : ℝ) * (#V_c : ℝ) := by exact_mod_cast hΩF_le
      have hdenR : (#V_c : ℝ) ≤ 2 * ((H_good.filter fun u => advRow n (f u) α' 6 = z').card : ℝ) *
          ((2 ^ (2 * b + 2) : ℕ) : ℝ) * (2 * 2 ^ β_b : ℝ) := by
        have h1 : (#V_c : ℝ) ≤ ((2 * (H_good.filter fun u => advRow n (f u) α' 6 = z').card *
            (2 ^ (2 * b + 2) * (2 * 2 ^ β_b)) : ℕ) : ℝ) := Nat.cast_le.mpr hden
        push_cast at h1 ⊢; linarith
      have h2b_le_pp : ((2 ^ (2 * b) : ℕ) : ℝ) ≤ ((p ^ p : ℕ) : ℝ) ^ 2 := by
        have h1 : 2 ^ (2 * b) ≤ (p ^ p) ^ 2 := by
          rw [show 2 * b = b * 2 by ring, pow_mul]; exact Nat.pow_le_pow_left hbb.2.2.1 2
        exact_mod_cast h1
      have hq2g : 0 < ((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10 :=
        mul_pos (pow_pos (Nat.cast_pos.mpr (pow_pos hsp.1.pos p)) 2) (pow_pos hγpos 10)
      have hfinalR : (2 ^ β_b : ℝ) * ((H_good.filter fun u => advRow n u α 6 = z ∧ advRow n (f u) α' 6 = z').card : ℝ) ≤
          ((H_good.filter fun u => advRow n (f u) α' 6 = z').card : ℝ) := by
        have hexp : 68 * β_b + 10 ≤ 10 * g_bits := by omega
        have hconst : (2 ^ β_b : ℝ) * (64 * 2 ^ (66 * β_b) : ℝ) * (2 * ((2 ^ (2 * b + 2) : ℕ) : ℝ) * (2 * 2 ^ β_b : ℝ)) ≤
            ((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10 := by
          have h22 : ((2 ^ (2 * b + 2) : ℕ) : ℝ) = 4 * ((2 ^ (2 * b) : ℕ) : ℝ) := by
            rw [pow_add]; push_cast; ring
          rw [h22]
          have hpow10 : (1024 : ℝ) * (2 : ℝ) ^ (68 * β_b) ≤ γ ^ 10 := by
            have hnat : 1024 * 2 ^ (68 * β_b) ≤ (2 ^ g_bits) ^ 10 := by
              rw [← pow_mul]
              calc 1024 * 2 ^ (68 * β_b) = 2 ^ 10 * 2 ^ (68 * β_b) := by norm_num
                _ = 2 ^ (68 * β_b + 10) := by rw [← pow_add, add_comm]
                _ ≤ 2 ^ (g_bits * 10) := Nat.pow_le_pow_right (by decide) (by omega)
            dsimp only [γ]; exact_mod_cast hnat
          calc (2 ^ β_b : ℝ) * (64 * 2 ^ (66 * β_b) : ℝ) * (2 * (4 * ((2 ^ (2 * b) : ℕ) : ℝ)) * (2 * 2 ^ β_b : ℝ))
              = ((2 ^ (2 * b) : ℕ) : ℝ) * (1024 * (2 : ℝ) ^ (68 * β_b)) := by
                rw [show 68 * β_b = β_b + 66 * β_b + β_b by omega, pow_add, pow_add]; ring
            _ ≤ ((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10 :=
                mul_le_mul h2b_le_pp hpow10 (by positivity) (by positivity)
        have hstep := mul_le_mul_of_nonneg_left hnumR (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) β_b)
        have hstep2 : (2 ^ β_b : ℝ) * (#Ω_F : ℝ) / (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10) ≤
            ((H_good.filter fun u => advRow n (f u) α' 6 = z').card : ℝ) := by
          rw [div_le_iff₀ hq2g]
          calc (2 ^ β_b : ℝ) * (#Ω_F : ℝ)
              ≤ (2 ^ β_b : ℝ) * ((64 * 2 ^ (66 * β_b) : ℝ) * (#V_c : ℝ)) :=
                mul_le_mul_of_nonneg_left hΩR (by positivity)
            _ ≤ (2 ^ β_b : ℝ) * ((64 * 2 ^ (66 * β_b) : ℝ) *
                  (2 * ((H_good.filter fun u => advRow n (f u) α' 6 = z').card : ℝ) *
                    ((2 ^ (2 * b + 2) : ℕ) : ℝ) * (2 * 2 ^ β_b : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdenR (by positivity)) (by positivity)
            _ = ((2 ^ β_b : ℝ) * (64 * 2 ^ (66 * β_b) : ℝ) *
                  (2 * ((2 ^ (2 * b + 2) : ℕ) : ℝ) * (2 * 2 ^ β_b : ℝ))) *
                  ((H_good.filter fun u => advRow n (f u) α' 6 = z').card : ℝ) := by ring
            _ ≤ (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10) *
                  ((H_good.filter fun u => advRow n (f u) α' 6 = z').card : ℝ) :=
                mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _)
            _ = ((H_good.filter fun u => advRow n (f u) α' 6 = z').card : ℝ) *
                  (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10) := by ring
        have hrew : (2 ^ β_b : ℝ) * ((#Ω_F : ℝ) / (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10)) =
            (2 ^ β_b : ℝ) * (#Ω_F : ℝ) / (((p ^ p : ℕ) : ℝ) ^ 2 * γ ^ 10) := by ring
        exact hstep.trans (hrew ▸ hstep2)
      exact_mod_cast hfinalR
    · have hemp : H_good.filter (fun u => advRow n u α 6 = z ∧ advRow n (f u) α' 6 = z') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu ⟨_, hz'⟩
        exact hne ⟨u, Finset.mem_filter.mpr ⟨hu, hz'⟩⟩
      rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _

/-- Subcase B: if coordinate `i : Fin 6` falls in the heavy-preimage set `S_{i,1}`
(so `#(g_i(S_{i,1})) * 2^(20 * g_bits) ≤ 2^b₀`), then light-fiber peeling on `blk b₀ (f u) i`
gives `H_good ⊆ V_c` with dropped mass `≤ #V_c / 2^β_b` and Row `i` conditional min-entropy `≥ β_b`. -/
private lemma subcase_B_sound {n : ℕ} (hn : 10 ^ 15 ≤ n)
    (α α' : ℕ) (f : ℕ → ℕ) (i : Fin 6) (Y_img : Finset ℕ) (V_c : Finset ℕ)
    (hVc_sub : V_c ⊆ range (2 ^ (6 * advB0 n)))
    (hY_mem : ∀ u ∈ V_c, blk (advB0 n) (f u) i.val ∈ Y_img)
    (hY_small : #Y_img * 2 ^ (20 * (advB n / 10 ^ 9)) ≤ 2 ^ advB0 n)
    (hVc_big : 2 ^ (6 * advB0 n) ≤ 64 * 2 ^ (66 * ((advB n / 10 ^ 9) / 1000)) * #V_c) :
    let β_b := (advB n / 10 ^ 9) / 1000
    ∃ H_good ⊆ V_c,
      #(V_c \ H_good) * 2 ^ β_b ≤ #V_c ∧
      ∀ z' z : ℕ,
        2 ^ β_b * (H_good.filter fun u => advRow n u α i.val = z ∧ advRow n (f u) α' i.val = z').card ≤
          (H_good.filter fun u => advRow n (f u) α' i.val = z').card := by
  intro β_b
  have hn360 : 360 ≤ n := by omega
  have hbb := advB_bounds hn360
  set b := advB n
  set g_bits := b / 10 ^ 9
  set b₀ := advB0 n
  have hgb_ge : 50000 ≤ g_bits := by have := hbb.1; omega
  have hpeel := peel_light_fibers V_c Y_img (fun u => blk b₀ (f u) i.val) (2 ^ β_b) hY_mem
  set H_good := V_c.filter fun u => #V_c ≤ (V_c.filter fun v => blk b₀ (f v) i.val = blk b₀ (f u) i.val).card *
    (#Y_img * 2 ^ β_b)
  have hrow_eq : ∀ u c, advRow n u c i.val = blk b₀ u i.val := fun u c => by
    simp [advRow, i.isLt, b₀]
  refine ⟨H_good, hpeel.1, hpeel.2.1, fun z' z => ?_⟩
  simp only [hrow_eq]
  by_cases hne : (H_good.filter fun u => blk b₀ (f u) i.val = z').Nonempty
  · have hden := hpeel.2.2 z' hne
    -- Any single value `blk b₀ u i = z` occurs at most `2 ^ (5 * b₀)` times in `range (2^(6*b₀))`!
    have hnum_le : (H_good.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z').card ≤ 2 ^ (5 * b₀) := by
      let drop_i (u : ℕ) : Fin 5 → ℕ := fun k => blk b₀ u (if k.val < i.val then k.val else k.val + 1)
      have hcard := Finset.card_le_card_of_injOn drop_i
        (s := H_good.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z')
        (t := Fintype.piFinset fun _ : Fin 5 => range (2 ^ b₀))
        (fun u _ => Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (blk_lt b₀ u _))
        (fun u₁ hu₁ u₂ hu₂ heq => by
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)
          apply blk_inj (Finset.mem_range.mp (hVc_sub (hpeel.1 h1.1))) (Finset.mem_range.mp (hVc_sub (hpeel.1 h2.1)))
          intro j
          by_cases hji : j = i
          · subst hji; exact h1.2.1.trans h2.2.1.symm
          · by_cases hlt : j.val < i.val
            · have hk := congrFun heq ⟨j.val, by omega⟩
              simpa only [drop_i, hlt, ↓reduceIte] using hk
            · have hgt : i.val < j.val := by have := Fin.val_ne_of_ne hji; omega
              have hk := congrFun heq ⟨j.val - 1, by omega⟩
              have hnot : ¬ (j.val - 1 < i.val) := by omega
              have hadd : j.val - 1 + 1 = j.val := by omega
              simpa only [drop_i, hnot, ↓reduceIte, hadd] using hk)
      have hpi : (Fintype.piFinset fun _ : Fin 5 => range (2 ^ b₀)).card = 2 ^ (5 * b₀) := by
        rw [Fintype.card_piFinset]; simp [← pow_mul, mul_comm]
      exact hcard.trans_eq hpi
    -- Compare `2^β_b * 2^(5*b₀)` with `#V_c / (#Y_img * 2^β_b)`!
    have hmul_le : 2 ^ β_b * (H_good.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z').card *
        (64 * 2 ^ (66 * β_b) * (#Y_img * 2 ^ β_b)) ≤
        (H_good.filter fun u => blk b₀ (f u) i.val = z').card *
        (64 * 2 ^ (66 * β_b) * (#Y_img * 2 ^ β_b)) := by
      have hexp : 68 * β_b + 6 ≤ 20 * g_bits := by omega
      have hLHS : 2 ^ β_b * 2 ^ (5 * b₀) * (64 * 2 ^ (66 * β_b) * (#Y_img * 2 ^ β_b)) ≤ 2 ^ (6 * b₀) := by
        calc 2 ^ β_b * 2 ^ (5 * b₀) * (64 * 2 ^ (66 * β_b) * (#Y_img * 2 ^ β_b))
            = 2 ^ (5 * b₀) * (#Y_img * (64 * 2 ^ (68 * β_b))) := by
              rw [show 68 * β_b = β_b + 66 * β_b + β_b by omega, pow_add, pow_add]; ring
          _ ≤ 2 ^ (5 * b₀) * (#Y_img * 2 ^ (20 * g_bits)) := by
              apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left
              calc 64 * 2 ^ (68 * β_b) = 2 ^ 6 * 2 ^ (68 * β_b) := by norm_num
                _ = 2 ^ (68 * β_b + 6) := by rw [← pow_add, add_comm]
                _ ≤ 2 ^ (20 * g_bits) := Nat.pow_le_pow_right (by decide) hexp
          _ ≤ 2 ^ (5 * b₀) * 2 ^ b₀ := Nat.mul_le_mul_left _ hY_small
          _ = 2 ^ (6 * b₀) := by rw [← pow_add]; congr 1; omega
      have hRHS : 2 ^ (6 * b₀) ≤ (H_good.filter fun u => blk b₀ (f u) i.val = z').card *
          (64 * 2 ^ (66 * β_b) * (#Y_img * 2 ^ β_b)) := by
        calc 2 ^ (6 * b₀) ≤ 64 * 2 ^ (66 * β_b) * #V_c := hVc_big
          _ ≤ 64 * 2 ^ (66 * β_b) * ((H_good.filter fun u => blk b₀ (f u) i.val = z').card * (#Y_img * 2 ^ β_b)) :=
              Nat.mul_le_mul_left _ hden
          _ = (H_good.filter fun u => blk b₀ (f u) i.val = z').card * (64 * 2 ^ (66 * β_b) * (#Y_img * 2 ^ β_b)) := by ring
      exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnum_le)) (hLHS.trans hRHS)
    have hYpos : 0 < #Y_img := by
      obtain ⟨u₀, hu₀⟩ := hne
      exact Finset.card_pos.mpr ⟨blk b₀ (f u₀) i.val, hY_mem u₀ (hpeel.1 (Finset.mem_filter.mp hu₀).1)⟩
    exact Nat.le_of_mul_le_mul_right hmul_le (by positivity)
  · have hemp : H_good.filter (fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z') = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u hu ⟨_, hz'⟩
      exact hne ⟨u, Finset.mem_filter.mpr ⟨hu, hz'⟩⟩
    rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _

/-- Core `6 * b₀`-bit soundness of `advRow`: partitions `range (2 ^ (6 * b₀))` into pairwise-disjoint
pieces `P q` (`q ∈ Q`) with assigned row `row q : Fin 7`, dropping at most `16 * 2^(6*b₀) / 2^β_b` inputs,
such that on each `P q`, row `row q` has conditional min-entropy `≥ β_b` given tampered row `row q`. -/
private theorem advsrcond_core_sound {n : ℕ} (hn : 10 ^ 15 ≤ n)
    (α α' : ℕ) (hα : α < 2 ^ advAeff n) (hα' : α' < 2 ^ advAeff n) (hαne : α ≠ α')
    (f : ℕ → ℕ) :
    let b₀ := advB0 n
    let β_b := (advB n / 10 ^ 9) / 1000
    ∃ (K : ℕ) (P : ℕ → Finset ℕ) (row : ℕ → Fin 7),
      (∀ q < K, P q ⊆ range (2 ^ (6 * b₀))) ∧
      (∀ q₁ < K, ∀ q₂ < K, q₁ ≠ q₂ → Disjoint (P q₁) (P q₂)) ∧
      #(range (2 ^ (6 * b₀)) \ (range K).biUnion P) * 2 ^ β_b ≤ 16 * 2 ^ (6 * b₀) ∧
      ∀ q < K, ∀ z' z : ℕ,
        2 ^ β_b * ((P q).filter fun u => advRow n u α (row q).val = z ∧ advRow n (f u) α' (row q).val = z').card ≤
          ((P q).filter fun u => advRow n (f u) α' (row q).val = z').card := by
  intro b₀ β_b
  have hn360 : 360 ≤ n := by omega
  have hbb := advB_bounds hn360
  set b := advB n
  set g_bits := b / 10 ^ 9
  have hβ_ge : 50 ≤ β_b := by have := hbb.1; omega
  have hb0_ge : 10 ^ 13 ≤ b₀ := by unfold b₀ advB0 advAeff; have := hbb.1; omega
  set Ω₀ := range (2 ^ (6 * b₀))
  have hΩ₀_card : #Ω₀ = 2 ^ (6 * b₀) := Finset.card_range _
  -- Step A: Heavy-pair sets `H i ⊆ range (2^b₀) ×ˢ range (2^b₀)`
  let H (i : Fin 6) : Finset (ℕ × ℕ) :=
    (range (2 ^ b₀) ×ˢ range (2 ^ b₀)).filter fun yy =>
      2 ^ (6 * b₀) ≤ (Ω₀.filter fun u => blk b₀ u i.val = yy.1 ∧ blk b₀ (f u) i.val = yy.2).card *
        2 ^ (b₀ + 3 * β_b)
  have hH_card : ∀ i : Fin 6, #(H i) ≤ 2 ^ (b₀ + 3 * β_b) := by
    intro i
    have hsum : #(H i) * 2 ^ (6 * b₀) ≤ 2 ^ (b₀ + 3 * β_b) * 2 ^ (6 * b₀) := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter Ω₀ (H i) (fun u => (blk b₀ u i.val, blk b₀ (f u) i.val))
      calc #(H i) * 2 ^ (6 * b₀)
          = ∑ _yy ∈ H i, 2 ^ (6 * b₀) := by simp
        _ ≤ ∑ yy ∈ H i, (Ω₀.filter fun u => blk b₀ u i.val = yy.1 ∧ blk b₀ (f u) i.val = yy.2).card *
              2 ^ (b₀ + 3 * β_b) := Finset.sum_le_sum fun yy hyy => (Finset.mem_filter.mp hyy).2
        _ = (∑ yy ∈ H i, (Ω₀.filter fun u => (blk b₀ u i.val, blk b₀ (f u) i.val) = yy).card) *
              2 ^ (b₀ + 3 * β_b) := by
            rw [← Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun yy _ => by congr 1; ext u; cases yy; simp
        _ = (Ω₀.filter fun u => (blk b₀ u i.val, blk b₀ (f u) i.val) ∈ H i).card * 2 ^ (b₀ + 3 * β_b) := by
            rw [hfib]
        _ ≤ #Ω₀ * 2 ^ (b₀ + 3 * β_b) := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
        _ = 2 ^ (b₀ + 3 * β_b) * 2 ^ (6 * b₀) := by rw [hΩ₀_card, mul_comm]
    exact Nat.le_of_mul_le_mul_right hsum (Nat.pow_pos (by decide))
  -- Step B: Split `Ω₀` into `S'` and `S''`
  set S' := Ω₀.filter fun u => ∃ i : Fin 6, (blk b₀ u i.val, blk b₀ (f u) i.val) ∉ H i
  set S'' := Ω₀ \ S'
  -- Partition `S'` into `T i` by smallest failing `i : Fin 6`
  let T (i : Fin 6) : Finset ℕ :=
    S'.filter fun u => (blk b₀ u i.val, blk b₀ (f u) i.val) ∉ H i ∧
      ∀ j : Fin 6, j.val < i.val → (blk b₀ u j.val, blk b₀ (f u) j.val) ∈ H j
  have hT_disj : ∀ i₁ i₂ : Fin 6, i₁ ≠ i₂ → Disjoint (T i₁) (T i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro u h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact h1'.1 (h2'.2 i₁ hlt)
    · exact h2'.1 (h1'.2 i₂ hgt)
  have hT_cov : ∀ u ∈ S', ∃ i : Fin 6, u ∈ T i := by
    intro u hu
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hu).2
    have hex' : ∃ k, ∃ hk : k < 6, (blk b₀ u k, blk b₀ (f u) k) ∉ H ⟨k, hk⟩ := ⟨i.val, i.isLt, hi⟩
    let k₀ := Nat.find hex'
    obtain ⟨hk₀, hnot₀⟩ := Nat.find_spec hex'
    refine ⟨⟨k₀, hk₀⟩, Finset.mem_filter.mpr ⟨hu, hnot₀, fun j hj => ?_⟩⟩
    by_contra hnotj
    exact Nat.find_min hex' hj ⟨j.isLt, hnotj⟩
  -- For each `i : Fin 6`, build `P_S' i ⊆ T i` (empty if `T i` is small, else light-peeled!)
  have hS'_piece : ∀ i : Fin 6,
      ∃ P_i ⊆ T i,
        #(T i \ P_i) * 2 ^ β_b ≤ 2 ^ (6 * b₀) + #(T i) ∧
        ∀ z' z : ℕ,
          2 ^ β_b * (P_i.filter fun u => advRow n u α i.val = z ∧ advRow n (f u) α' i.val = z').card ≤
            (P_i.filter fun u => advRow n (f u) α' i.val = z').card := by
    intro i
    by_cases hbig : 2 ^ (6 * b₀) ≤ #(T i) * 2 ^ β_b
    · have hpeel := peel_light_fibers (T i) (range (2 ^ b₀)) (fun u => blk b₀ (f u) i.val) (2 ^ β_b)
        (fun u _ => Finset.mem_range.mpr (blk_lt b₀ (f u) i.val))
      set P_i := (T i).filter fun u => #(T i) ≤ ((T i).filter fun v => blk b₀ (f v) i.val = blk b₀ (f u) i.val).card *
        (#(range (2 ^ b₀)) * 2 ^ β_b)
      refine ⟨P_i, hpeel.1, le_trans hpeel.2.1 (Nat.le_add_left _ _), fun z' z => ?_⟩
      have hrow_eq : ∀ u c, advRow n u c i.val = blk b₀ u i.val := fun u c => by simp [advRow, i.isLt, b₀]
      simp only [hrow_eq]
      by_cases hne : (P_i.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z').Nonempty
      · obtain ⟨u₀, hu₀⟩ := hne
        have hu₀P := (Finset.mem_filter.mp hu₀).1
        have hu₀T := hpeel.1 hu₀P
        have hu₀z := (Finset.mem_filter.mp hu₀).2
        have hden := hpeel.2.2 z' ⟨u₀, Finset.mem_filter.mpr ⟨hu₀P, hu₀z.2⟩⟩
        rw [Finset.card_range] at hden
        have hnotH : (z, z') ∉ H i := by
          have := (Finset.mem_filter.mp hu₀T).2.1
          rwa [hu₀z.1, hu₀z.2] at this
        have hnum_lt : (Ω₀.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z').card *
            2 ^ (b₀ + 3 * β_b) < 2 ^ (6 * b₀) := by
          by_contra hge
          push Not at hge
          have hzz' : (z, z') ∈ range (2 ^ b₀) ×ˢ range (2 ^ b₀) :=
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hu₀z.1 ▸ blk_lt b₀ u₀ i.val),
              Finset.mem_range.mpr (hu₀z.2 ▸ blk_lt b₀ (f u₀) i.val)⟩
          exact hnotH (Finset.mem_filter.mpr ⟨hzz', hge⟩)
        have hsub : P_i.filter (fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z') ⊆
            Ω₀.filter (fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z') :=
          Finset.filter_subset_filter _ (hpeel.1.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
        have hnum_le := Finset.card_le_card hsub
        have hmul : 2 ^ β_b * (P_i.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z').card *
            (2 ^ (b₀ + 2 * β_b)) ≤
            (P_i.filter fun u => blk b₀ (f u) i.val = z').card * (2 ^ (b₀ + 2 * β_b)) := by
          calc 2 ^ β_b * (P_i.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z').card * 2 ^ (b₀ + 2 * β_b)
              = (P_i.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z').card * 2 ^ (b₀ + 3 * β_b) := by
                rw [show b₀ + 3 * β_b = β_b + (b₀ + 2 * β_b) by omega, pow_add]; ring
            _ ≤ (Ω₀.filter fun u => blk b₀ u i.val = z ∧ blk b₀ (f u) i.val = z').card * 2 ^ (b₀ + 3 * β_b) :=
                Nat.mul_le_mul_right _ hnum_le
            _ ≤ 2 ^ (6 * b₀) := le_of_lt hnum_lt
            _ ≤ #(T i) * 2 ^ β_b := hbig
            _ ≤ ((P_i.filter fun u => blk b₀ (f u) i.val = z').card * (2 ^ b₀ * 2 ^ β_b)) * 2 ^ β_b :=
                Nat.mul_le_mul_right _ hden
            _ = (P_i.filter fun u => blk b₀ (f u) i.val = z').card * 2 ^ (b₀ + 2 * β_b) := by
                rw [show b₀ + 2 * β_b = b₀ + β_b + β_b by omega, pow_add, pow_add]; ring
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    · refine ⟨∅, Finset.empty_subset _, ?_, fun _ _ => by simp⟩
      rw [Finset.sdiff_empty]
      exact le_trans (le_of_lt (Nat.lt_of_not_ge hbig)) (Nat.le_add_right _ _)
  choose P_S' hPS'_sub hPS'_drop hPS'_min using hS'_piece
  -- Total dropped mass inside `S'`
  have hS'_drop_tot : #(S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') * 2 ^ β_b ≤ 7 * 2 ^ (6 * b₀) := by
    have hsub : S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S' ⊆
        (Finset.univ : Finset (Fin 6)).biUnion (fun i => T i \ P_S' i) := by
      intro u hu
      obtain ⟨huS', hunot⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨i, hi⟩ := hT_cov u huS'
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hi,
        fun h => hunot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)⟩⟩
    have hTsum : ∑ i : Fin 6, #(T i) ≤ 2 ^ (6 * b₀) := by
      rw [← Finset.card_biUnion (fun i₁ _ i₂ _ h => hT_disj i₁ i₂ h)]
      exact (Finset.card_le_card (fun u hu => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
        exact Finset.filter_subset _ _ (Finset.filter_subset _ _ hi))).trans_eq hΩ₀_card
    calc #(S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') * 2 ^ β_b
        ≤ (∑ i : Fin 6, #(T i \ P_S' i)) * 2 ^ β_b :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ i : Fin 6, #(T i \ P_S' i) * 2 ^ β_b := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin 6, (2 ^ (6 * b₀) + #(T i)) := Finset.sum_le_sum fun i _ => hPS'_drop i
      _ = 6 * 2 ^ (6 * b₀) + ∑ i : Fin 6, #(T i) := by rw [Finset.sum_add_distrib]; simp
      _ ≤ 6 * 2 ^ (6 * b₀) + 2 ^ (6 * b₀) := Nat.add_le_add_left hTsum _
      _ = 7 * 2 ^ (6 * b₀) := by ring
  -- Step C: Process `S''`
  by_cases hS''_small : #S'' * 2 ^ β_b ≤ 2 ^ (6 * b₀)
  · -- Just drop all of `S''`! Only 6 pieces (`P_S' 0..5`)!
    refine ⟨6, fun q => if h : q < 6 then P_S' ⟨q, h⟩ else ∅,
      fun q => if h : q < 6 then ⟨q, by omega⟩ else ⟨0, by decide⟩, ?_, ?_, ?_, ?_⟩
    · intro q hq; simp only [hq, ↓reduceDIte]
      exact (hPS'_sub ⟨q, hq⟩).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    · intro q₁ hq₁ q₂ hq₂ hne
      simp only [hq₁, hq₂, ↓reduceDIte]
      exact (hT_disj ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ (fun h => hne (congrArg Fin.val h))).mono (hPS'_sub _) (hPS'_sub _)
    · have hunion_eq : (range 6).biUnion (fun q => if h : q < 6 then P_S' ⟨q, h⟩ else ∅) =
          (Finset.univ : Finset (Fin 6)).biUnion P_S' := by
        ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, hq, hu⟩ => ⟨⟨q, hq⟩, by simpa [hq] using hu⟩,
          fun ⟨i, hi⟩ => ⟨i.val, i.isLt, by simpa [i.isLt] using hi⟩⟩
      rw [hunion_eq]
      have hsub : Ω₀ \ (Finset.univ : Finset (Fin 6)).biUnion P_S' ⊆
          (S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') ∪ S'' := by
        intro u hu
        obtain ⟨huΩ, hunot⟩ := Finset.mem_sdiff.mp hu
        by_cases huS' : u ∈ S'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huS', hunot⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huΩ, huS'⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      calc #(Ω₀ \ (Finset.univ : Finset (Fin 6)).biUnion P_S') * 2 ^ β_b
          ≤ (#(S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') + #S'') * 2 ^ β_b := Nat.mul_le_mul_right _ hcard
        _ = #(S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') * 2 ^ β_b + #S'' * 2 ^ β_b := add_mul _ _ _
        _ ≤ 7 * 2 ^ (6 * b₀) + 2 ^ (6 * b₀) := Nat.add_le_add hS'_drop_tot hS''_small
        _ ≤ 16 * 2 ^ (6 * b₀) := by omega
    · intro q hq z' z
      simp only [hq, ↓reduceDIte]
      exact hPS'_min ⟨q, hq⟩ z' z
  · -- Large `S''`: `#S'' * 2^β_b > 2^(6*b₀)`!
    have hS''_big : 2 ^ (6 * b₀) < #S'' * 2 ^ β_b := Nat.lt_of_not_ge hS''_small
    -- Step C1: Remove high-degree `V_i` from `S''`
    let V_i (i : Fin 6) : Finset ℕ :=
      (range (2 ^ b₀)).filter fun y => 2 ^ (10 * β_b) < ((H i).filter fun yy => yy.1 = y).card
    have hVi_card : ∀ i : Fin 6, #(V_i i) * 2 ^ (7 * β_b) ≤ 2 ^ b₀ := by
      intro i
      have hsum : #(V_i i) * 2 ^ (10 * β_b) ≤ #(H i) := by
        have hfib := Finset.sum_card_fiberwise_eq_card_filter (H i) (V_i i) Prod.fst
        calc #(V_i i) * 2 ^ (10 * β_b)
            = ∑ _y ∈ V_i i, 2 ^ (10 * β_b) := by simp
          _ ≤ ∑ y ∈ V_i i, ((H i).filter fun yy => yy.1 = y).card :=
              Finset.sum_le_sum fun y hy => le_of_lt (Finset.mem_filter.mp hy).2
          _ = ((H i).filter fun yy => yy.1 ∈ V_i i).card := hfib
          _ ≤ #(H i) := Finset.card_le_card (Finset.filter_subset _ _)
      have hle : #(V_i i) * 2 ^ (7 * β_b) * 2 ^ (3 * β_b) ≤ 2 ^ b₀ * 2 ^ (3 * β_b) := by
        calc #(V_i i) * 2 ^ (7 * β_b) * 2 ^ (3 * β_b)
            = #(V_i i) * 2 ^ (10 * β_b) := by rw [mul_assoc, ← pow_add]; congr 2; omega
          _ ≤ #(H i) := hsum
          _ ≤ 2 ^ (b₀ + 3 * β_b) := hH_card i
          _ = 2 ^ b₀ * 2 ^ (3 * β_b) := pow_add 2 _ _
      exact Nat.le_of_mul_le_mul_right hle (Nat.pow_pos (by decide))
    set V_bad := S''.filter fun u => ∃ i : Fin 6, blk b₀ u i.val ∈ V_i i
    have hVbad_card : #V_bad * 2 ^ (7 * β_b) ≤ 6 * 2 ^ (6 * b₀) := by
      have hsub : V_bad ⊆ (Finset.univ : Finset (Fin 6)).biUnion
          (fun i => Ω₀.filter fun u => blk b₀ u i.val ∈ V_i i) := by
        intro u hu
        obtain ⟨huS'', i, hi⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.sdiff_subset huS'', hi⟩⟩
      have hper : ∀ i : Fin 6, (Ω₀.filter fun u => blk b₀ u i.val ∈ V_i i).card ≤ #(V_i i) * 2 ^ (5 * b₀) := by
        intro i
        let split_i (u : ℕ) : ℕ × (Fin 5 → ℕ) :=
          (blk b₀ u i.val, fun k => blk b₀ u (if k.val < i.val then k.val else k.val + 1))
        have hle := Finset.card_le_card_of_injOn split_i
          (t := V_i i ×ˢ Fintype.piFinset fun _ : Fin 5 => range (2 ^ b₀))
          (fun u hu => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).2,
            Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (blk_lt b₀ u _)⟩)
          (fun u₁ hu₁ u₂ hu₂ heq => by
            apply blk_inj (Finset.mem_range.mp (Finset.filter_subset _ _ hu₁))
              (Finset.mem_range.mp (Finset.filter_subset _ _ hu₂))
            intro j
            by_cases hji : j = i
            · subst hji; exact (Prod.mk.inj heq).1
            · by_cases hlt : j.val < i.val
              · have hk := congrFun (Prod.mk.inj heq).2 ⟨j.val, by omega⟩
                simpa only [hlt, ↓reduceIte] using hk
              · have hgt : i.val < j.val := by have := Fin.val_ne_of_ne hji; omega
                have hk := congrFun (Prod.mk.inj heq).2 ⟨j.val - 1, by omega⟩
                have hnot : ¬ (j.val - 1 < i.val) := by omega
                have hadd : j.val - 1 + 1 = j.val := by omega
                simpa only [hnot, ↓reduceIte, hadd] using hk)
        have hcard_t : (V_i i ×ˢ Fintype.piFinset fun _ : Fin 5 => range (2 ^ b₀)).card = #(V_i i) * 2 ^ (5 * b₀) := by
          rw [Finset.card_product, Fintype.card_piFinset]; simp [← pow_mul, mul_comm]
        exact hle.trans_eq hcard_t
      calc #V_bad * 2 ^ (7 * β_b)
          ≤ (∑ i : Fin 6, (Ω₀.filter fun u => blk b₀ u i.val ∈ V_i i).card) * 2 ^ (7 * β_b) :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ i : Fin 6, (Ω₀.filter fun u => blk b₀ u i.val ∈ V_i i).card * 2 ^ (7 * β_b) := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin 6, (#(V_i i) * 2 ^ (7 * β_b)) * 2 ^ (5 * b₀) :=
            Finset.sum_le_sum fun i _ => by
              have := Nat.mul_le_mul_right (2 ^ (7 * β_b)) (hper i)
              linarith [show #(V_i i) * 2 ^ (5 * b₀) * 2 ^ (7 * β_b) = #(V_i i) * 2 ^ (7 * β_b) * 2 ^ (5 * b₀) by ring]
        _ ≤ ∑ _i : Fin 6, 2 ^ b₀ * 2 ^ (5 * b₀) := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hVi_card i)
        _ = 6 * (2 ^ b₀ * 2 ^ (5 * b₀)) := by simp
        _ = 6 * 2 ^ (6 * b₀) := by rw [← pow_add]; congr 2; omega
    set Sstar := S'' \ V_bad
    have hVbad_tiny : #V_bad * 2 ^ β_b ≤ 2 ^ (6 * b₀) := by
      have h6 : 6 ≤ 2 ^ (6 * β_b) := calc 6 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (6 * β_b) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : (#V_bad * 2 ^ β_b) * 2 ^ (6 * β_b) ≤ 2 ^ (6 * b₀) * 2 ^ (6 * β_b) := by
        calc (#V_bad * 2 ^ β_b) * 2 ^ (6 * β_b) = #V_bad * 2 ^ (7 * β_b) := by
              rw [mul_assoc, ← pow_add]; congr 2; omega
          _ ≤ 6 * 2 ^ (6 * b₀) := hVbad_card
          _ ≤ 2 ^ (6 * β_b) * 2 ^ (6 * b₀) := Nat.mul_le_mul_right _ h6
          _ = 2 ^ (6 * b₀) * 2 ^ (6 * β_b) := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide))
    have hSstar_big : 2 ^ (6 * b₀) ≤ #Sstar * 2 ^ (2 * β_b) := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => ∃ i : Fin 6, blk b₀ u i.val ∈ V_i i) S'')
      have hV2 : #V_bad * (2 * 2 ^ β_b) ≤ 2 ^ (6 * b₀) := by
        have h12 : 12 ≤ 2 ^ (6 * β_b) := calc 12 ≤ 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (6 * β_b) := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : (#V_bad * (2 * 2 ^ β_b)) * 2 ^ (6 * β_b) ≤ 2 ^ (6 * b₀) * 2 ^ (6 * β_b) := by
          calc (#V_bad * (2 * 2 ^ β_b)) * 2 ^ (6 * β_b) = 2 * (#V_bad * 2 ^ (7 * β_b)) := by
                rw [show 7 * β_b = β_b + 6 * β_b by omega, pow_add]; ring
            _ ≤ 2 * (6 * 2 ^ (6 * b₀)) := Nat.mul_le_mul_left 2 hVbad_card
            _ = 12 * 2 ^ (6 * b₀) := by ring
            _ ≤ 2 ^ (6 * β_b) * 2 ^ (6 * b₀) := Nat.mul_le_mul_right _ h12
            _ = 2 ^ (6 * b₀) * 2 ^ (6 * β_b) := mul_comm _ _
        exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by decide))
      have h2le : 2 ≤ 2 ^ β_b := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ β_b := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 2 ^ (6 * b₀) ≤ 2 * (#Sstar * 2 ^ β_b) := by
        have hmul : (#Sstar + #V_bad) * (2 * 2 ^ β_b) = 2 * (#S'' * 2 ^ β_b) := by
          rw [hsd]; ring
        have : 2 * 2 ^ (6 * b₀) < 2 * (#Sstar * 2 ^ β_b) + #V_bad * (2 * 2 ^ β_b) := by
          linarith [show (#Sstar + #V_bad) * (2 * 2 ^ β_b) = 2 * (#Sstar * 2 ^ β_b) + #V_bad * (2 * 2 ^ β_b) by ring]
        omega
      calc 2 ^ (6 * b₀) ≤ 2 * (#Sstar * 2 ^ β_b) := h1
        _ ≤ 2 ^ β_b * (#Sstar * 2 ^ β_b) := Nat.mul_le_mul_right _ h2le
        _ = #Sstar * 2 ^ (2 * β_b) := by rw [show 2 * β_b = β_b + β_b by omega, pow_add]; ring
    -- Step C2: Greedy extraction of `(V_q, g_q)` on `Sstar`
    let W (i : Fin 6) (y : ℕ) : Finset ℕ :=
      if y ∈ V_i i then ∅ else ((H i).filter fun yy => yy.1 = y).image Prod.snd
    have hW_mem : ∀ u ∈ Sstar, ∀ i : Fin 6, blk b₀ (f u) i.val ∈ W i (blk b₀ u i.val) := by
      intro u hu i
      obtain ⟨huS'', hunotV⟩ := Finset.mem_sdiff.mp hu
      have hnotVi : blk b₀ u i.val ∉ V_i i := fun h => hunotV (Finset.mem_filter.mpr ⟨huS'', i, h⟩)
      have hinH : (blk b₀ u i.val, blk b₀ (f u) i.val) ∈ H i := by
        by_contra hnot
        exact (Finset.mem_sdiff.mp huS'').2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset huS'', i, hnot⟩)
      simp only [W, hnotVi, ↓reduceIte]
      exact Finset.mem_image.mpr ⟨(blk b₀ u i.val, blk b₀ (f u) i.val), Finset.mem_filter.mpr ⟨hinH, rfl⟩, rfl⟩
    have hW_le : ∀ i y, #(W i y) ≤ 2 ^ (10 * β_b) := by
      intro i y
      dsimp only [W]; split_ifs with h
      · simp
      · by_cases hy : y < 2 ^ b₀
        · have hle : ((H i).filter fun yy => yy.1 = y).card ≤ 2 ^ (10 * β_b) := by
            by_contra hgt; push Not at hgt
            exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, hgt⟩)
          exact Finset.card_image_le.trans hle
        · have hemp : (H i).filter (fun yy => yy.1 = y) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro yy hyy heq
            have h1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.filter_subset _ _ hyy)).1
            exact hy (heq ▸ h1)
          simp [hemp]
    obtain ⟨L, hL_info, hL_pw, hL_rem⟩ :=
      greedy_extract_coord_funcs b₀ (2 ^ (10 * β_b)) (2 ^ β_b) (Nat.one_le_pow _ _ (by decide))
        (Nat.one_le_pow _ _ (by decide)) Sstar f W hW_mem hW_le Sstar Subset.rfl
    -- Step C3: On EACH `(V_q, g_q) ∈ L`, apply 64-way pre-image dichotomy!
    let S_supp (i : Fin 6) : Finset ℕ := Sstar.image (fun u => blk b₀ u i.val)
    have hSsupp_lt : ∀ i, ∀ y ∈ S_supp i, y < 2 ^ b₀ := fun i y hy => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy; exact blk_lt b₀ u i.val
    have hpiece_per_q : ∀ p ∈ L,
        ∃ (P_q : (Fin 6 → Bool) → Finset ℕ) (r_q : (Fin 6 → Bool) → Fin 7),
          (∀ c, P_q c ⊆ p.1) ∧
          (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (P_q c₁) (P_q c₂)) ∧
          #(p.1 \ Finset.univ.biUnion P_q) * 2 ^ β_b ≤ 2 * #p.1 ∧
          ∀ c z' z,
            2 ^ β_b * ((P_q c).filter fun u => advRow n u α (r_q c).val = z ∧ advRow n (f u) α' (r_q c).val = z').card ≤
              ((P_q c).filter fun u => advRow n (f u) α' (r_q c).val = z').card := by
      intro ⟨Vq, gq⟩ hmemL
      have hq := hL_info (Vq, gq) hmemL
      -- Partition `S_supp i` into `S0 i` (fiber ≤ 2^(20*g_bits)) and `S1 i` (fiber > 2^(20*g_bits))
      let S0 (i : Fin 6) : Finset ℕ :=
        (S_supp i).filter fun y => ((S_supp i).filter fun w => gq i w = gq i y).card ≤ 2 ^ (20 * g_bits)
      let S1 (i : Fin 6) : Finset ℕ := S_supp i \ S0 i
      let Vc (c : Fin 6 → Bool) : Finset ℕ :=
        Vq.filter fun u => ∀ i : Fin 6, blk b₀ u i.val ∈ (if c i then S1 i else S0 i)
      have hVc_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (Vc c₁) (Vc c₂) := by
        intro c₁ c₂ hne
        rw [Finset.disjoint_left]
        intro u h1 h2
        have ⟨i, hi⟩ : ∃ i, c₁ i ≠ c₂ i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        have hm1 := (Finset.mem_filter.mp h1).2 i
        have hm2 := (Finset.mem_filter.mp h2).2 i
        cases hci1 : c₁ i <;> cases hci2 : c₂ i
        · exact hi (hci1.trans hci2.symm)
        · simp only [hci1, Bool.false_eq_true, ↓reduceIte] at hm1
          simp only [hci2, ↓reduceIte] at hm2
          exact (Finset.mem_sdiff.mp hm2).2 hm1
        · simp only [hci1, ↓reduceIte] at hm1
          simp only [hci2, Bool.false_eq_true, ↓reduceIte] at hm2
          exact (Finset.mem_sdiff.mp hm1).2 hm2
        · exact hi (hci1.trans hci2.symm)
      have hVc_cov : ∀ u ∈ Vq, ∃ c : Fin 6 → Bool, u ∈ Vc c := by
        intro u hu
        refine ⟨fun i => decide (blk b₀ u i.val ∉ S0 i), Finset.mem_filter.mpr ⟨hu, fun i => ?_⟩⟩
        have hmemS : blk b₀ u i.val ∈ S_supp i := Finset.mem_image_of_mem _ (hq.1 hu)
        by_cases h0 : blk b₀ u i.val ∈ S0 i
        · simp [h0]
        · simp [h0, S1, hmemS]
      have hper_c : ∀ c : Fin 6 → Bool, #Vq ≤ 64 * 2 ^ β_b * #(Vc c) →
          ∃ Pc ⊆ Vc c, ∃ rc : Fin 7,
            #(Vc c \ Pc) * 2 ^ β_b ≤ #(Vc c) ∧
            ∀ z' z,
              2 ^ β_b * (Pc.filter fun u => advRow n u α rc.val = z ∧ advRow n (f u) α' rc.val = z').card ≤
                (Pc.filter fun u => advRow n (f u) α' rc.val = z').card := by
        intro c hbigc
        · -- Size lower bound on `Vc c`
          have hVc_big : 2 ^ (6 * b₀) ≤ 64 * 2 ^ (66 * β_b) * #(Vc c) := by
            have hM6 : (2 ^ (10 * β_b)) ^ 6 = 2 ^ (60 * β_b) := by rw [← pow_mul]; congr 1; omega
            have hVq_big : #Sstar ≤ 2 ^ (61 * β_b) * #Vq := by
              have h1 := hq.2.1
              rw [hM6, ← pow_add, show β_b + 60 * β_b = 61 * β_b by omega] at h1
              exact h1
            calc 2 ^ (6 * b₀) ≤ #Sstar * 2 ^ (2 * β_b) := hSstar_big
              _ ≤ (2 ^ (61 * β_b) * #Vq) * 2 ^ (2 * β_b) := Nat.mul_le_mul_right _ hVq_big
              _ ≤ (2 ^ (61 * β_b) * (64 * 2 ^ β_b * #(Vc c))) * 2 ^ (2 * β_b) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbigc)
              _ ≤ 64 * 2 ^ (66 * β_b) * #(Vc c) := by
                  have hle : 2 ^ (64 * β_b) ≤ 2 ^ (66 * β_b) := Nat.pow_le_pow_right (by decide) (by omega)
                  have heq : (2 ^ (61 * β_b) * (64 * 2 ^ β_b * #(Vc c))) * 2 ^ (2 * β_b) =
                      64 * 2 ^ (64 * β_b) * #(Vc c) := by
                    rw [show 64 * β_b = 61 * β_b + β_b + 2 * β_b by omega, pow_add, pow_add]; ring
                  rw [heq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hle)
          have hVc_sub_Ω : Vc c ⊆ Ω₀ := (Finset.filter_subset _ _).trans (hq.1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
          by_cases hall_false : ∀ i : Fin 6, c i = false
          · -- Subcase A!
            let S0' (i : Fin 6) : Finset ℕ := (S0 i).filter fun y => gq i y < 2 ^ b₀
            have hS0'_in : ∀ u ∈ Vc c, ∀ i : Fin 6, blk b₀ u i.val ∈ S0' i := by
              intro u hu i
              have h1 := (Finset.mem_filter.mp hu).2 i
              simp only [hall_false i, Bool.false_eq_true, ↓reduceIte] at h1
              have h2 := hq.2.2 u (Finset.filter_subset _ _ hu) i
              dsimp only at h2
              exact Finset.mem_filter.mpr ⟨h1, h2 ▸ blk_lt b₀ (f u) i.val⟩
            have hS0'_fib : ∀ i y, ((S0' i).filter fun w => gq i w = y).card ≤ 2 ^ (20 * g_bits) := by
              intro i y
              by_cases hne : ((S0' i).filter fun w => gq i w = y).Nonempty
              · obtain ⟨w₀, hw₀⟩ := hne
                have hw₀S0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₀).1).1
                have hgw₀ : gq i w₀ = y := (Finset.mem_filter.mp hw₀).2
                have hle := (Finset.mem_filter.mp hw₀S0).2
                rw [hgw₀] at hle
                exact (Finset.card_le_card (Finset.filter_subset_filter _
                  ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))).trans hle
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
            obtain ⟨H_good, hHg_sub, hHg_drop, hHg_min⟩ :=
              subcase_A_sound hn α α' hα hα' hαne f gq S0' (Vc c)
                (fun i y hy => hSsupp_lt i y (Finset.filter_subset _ _ (Finset.filter_subset _ _ hy)))
                hS0'_fib hVc_sub_Ω hS0'_in (fun u hu i => hq.2.2 u (Finset.filter_subset _ _ hu) i)
                (fun i y hy => (Finset.mem_filter.mp hy).2) hVc_big
            exact ⟨H_good, hHg_sub, ⟨6, by decide⟩, hHg_drop, hHg_min⟩
          · -- Subcase B! Some `i : Fin 6` has `c i = true`
            push Not at hall_false
            obtain ⟨i, hci⟩ := hall_false
            have hci_true : c i = true := by cases h : c i <;> simp_all
            set Y_img := (S1 i).image (gq i)
            have hY_mem : ∀ u ∈ Vc c, blk b₀ (f u) i.val ∈ Y_img := by
              intro u hu
              have h1 := (Finset.mem_filter.mp hu).2 i
              simp only [hci_true, ↓reduceIte] at h1
              rw [hq.2.2 u (Finset.filter_subset _ _ hu) i]
              exact Finset.mem_image_of_mem _ h1
            have hY_small : #Y_img * 2 ^ (20 * g_bits) ≤ 2 ^ b₀ := by
              have hfib := Finset.sum_card_fiberwise_eq_card_filter (S_supp i) Y_img (gq i)
              have hle_each : ∀ y ∈ Y_img, 2 ^ (20 * g_bits) ≤ ((S_supp i).filter fun w => gq i w = y).card := by
                intro y hy
                obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hy
                have hnot := (Finset.mem_sdiff.mp hw₀).2
                have hmemS := (Finset.mem_sdiff.mp hw₀).1
                have hgt : 2 ^ (20 * g_bits) < ((S_supp i).filter fun w => gq i w = gq i w₀).card := by
                  by_contra hle; push Not at hle
                  exact hnot (Finset.mem_filter.mpr ⟨hmemS, hle⟩)
                exact le_of_lt hgt
              calc #Y_img * 2 ^ (20 * g_bits)
                  = ∑ _y ∈ Y_img, 2 ^ (20 * g_bits) := by simp
                _ ≤ ∑ y ∈ Y_img, ((S_supp i).filter fun w => gq i w = y).card := Finset.sum_le_sum hle_each
                _ = ((S_supp i).filter fun w => gq i w ∈ Y_img).card := hfib
                _ ≤ #(S_supp i) := Finset.card_le_card (Finset.filter_subset _ _)
                _ ≤ 2 ^ b₀ := (Finset.card_le_card (fun y hy => Finset.mem_range.mpr (hSsupp_lt i y hy))).trans_eq (Finset.card_range _)
            obtain ⟨H_good, hHg_sub, hHg_drop, hHg_min⟩ :=
              subcase_B_sound hn α α' f i Y_img (Vc c) hVc_sub_Ω hY_mem hY_small hVc_big
            exact ⟨H_good, hHg_sub, ⟨i.val, by omega⟩, hHg_drop, hHg_min⟩
      let P_q (c : Fin 6 → Bool) : Finset ℕ :=
        if h : #Vq ≤ 64 * 2 ^ β_b * #(Vc c) then Classical.choose (hper_c c h) else ∅
      let r_q (c : Fin 6 → Bool) : Fin 7 :=
        if h : #Vq ≤ 64 * 2 ^ β_b * #(Vc c) then Classical.choose (Classical.choose_spec (hper_c c h)).2 else ⟨0, by decide⟩
      refine ⟨P_q, r_q, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [P_q]; split_ifs with h
        · exact (Classical.choose_spec (hper_c c h)).1.trans (Finset.filter_subset _ _)
        · exact Finset.empty_subset _
      · intro c₁ c₂ hne
        have hsub1 : P_q c₁ ⊆ Vc c₁ := by
          dsimp only [P_q]; split_ifs with h1
          · exact (Classical.choose_spec (hper_c c₁ h1)).1
          · exact Finset.empty_subset _
        have hsub2 : P_q c₂ ⊆ Vc c₂ := by
          dsimp only [P_q]; split_ifs with h2
          · exact (Classical.choose_spec (hper_c c₂ h2)).1
          · exact Finset.empty_subset _
        exact (hVc_disj c₁ c₂ hne).mono hsub1 hsub2
      · have hsub : Vq \ Finset.univ.biUnion P_q ⊆ Finset.univ.biUnion (fun c => Vc c \ P_q c) := by
          intro u hu
          obtain ⟨huV, hunot⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨c, hc⟩ := hVc_cov u huV
          exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hc,
            fun h => hunot (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)⟩⟩
        have hVcsum : ∑ c : Fin 6 → Bool, #(Vc c) = #Vq := by
          rw [← Finset.card_biUnion (fun c₁ _ c₂ _ h => hVc_disj c₁ c₂ h)]
          congr 1; ext u
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨c, hc⟩ => Finset.filter_subset _ _ hc, hVc_cov u⟩
        have hcard64 : (Finset.univ : Finset (Fin 6 → Bool)).card = 64 := by simp
        have hmul64 : #(Vq \ Finset.univ.biUnion P_q) * (64 * 2 ^ β_b) ≤ 2 * (64 * #Vq) := by
          calc #(Vq \ Finset.univ.biUnion P_q) * (64 * 2 ^ β_b)
              ≤ (∑ c : Fin 6 → Bool, #(Vc c \ P_q c)) * (64 * 2 ^ β_b) :=
                Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
            _ = ∑ c : Fin 6 → Bool, #(Vc c \ P_q c) * (64 * 2 ^ β_b) := Finset.sum_mul _ _ _
            _ ≤ ∑ c : Fin 6 → Bool, (#Vq + 64 * #(Vc c)) := by
                refine Finset.sum_le_sum fun c _ => ?_
                dsimp only [P_q]; split_ifs with h
                · have hsp := (Classical.choose_spec (Classical.choose_spec (hper_c c h)).2).1
                  have h1 : #(Vc c \ Classical.choose (hper_c c h)) * (64 * 2 ^ β_b) ≤ 64 * #(Vc c) := by
                    calc #(Vc c \ Classical.choose (hper_c c h)) * (64 * 2 ^ β_b)
                        = 64 * (#(Vc c \ Classical.choose (hper_c c h)) * 2 ^ β_b) := by ring
                      _ ≤ 64 * #(Vc c) := Nat.mul_le_mul_left 64 hsp
                  omega
                · rw [Finset.sdiff_empty]
                  have hlt : 64 * 2 ^ β_b * #(Vc c) < #Vq := Nat.lt_of_not_ge h
                  have : #(Vc c) * (64 * 2 ^ β_b) = 64 * 2 ^ β_b * #(Vc c) := mul_comm _ _
                  omega
            _ = 64 * #Vq + 64 * ∑ c : Fin 6 → Bool, #(Vc c) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, hcard64, smul_eq_mul, ← Finset.mul_sum]
            _ = 2 * (64 * #Vq) := by rw [hVcsum]; ring
        have hrew : #(Vq \ Finset.univ.biUnion P_q) * (64 * 2 ^ β_b) = 64 * (#(Vq \ Finset.univ.biUnion P_q) * 2 ^ β_b) := by ring
        have hrew2 : 2 * (64 * #Vq) = 64 * (2 * #Vq) := by ring
        rw [hrew, hrew2] at hmul64
        exact Nat.le_of_mul_le_mul_left hmul64 (by decide)
      · intro c z' z
        dsimp only [P_q, r_q]; split_ifs with h
        · exact (Classical.choose_spec (Classical.choose_spec (hper_c c h)).2).2 z' z
        · simp
    -- Package ALL pieces via non-dependent `choose` on `q : ℕ` (eliminates dependent `Classical.choose`!)
    have hpiece_nat : ∀ q : ℕ,
        ∃ (P_q : (Fin 6 → Bool) → Finset ℕ) (r_q : (Fin 6 → Bool) → Fin 7),
          (∀ hq : q < L.length, ∀ c, P_q c ⊆ L[q].1) ∧
          (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (P_q c₁) (P_q c₂)) ∧
          (∀ hq : q < L.length, #(L[q].1 \ Finset.univ.biUnion P_q) * 2 ^ β_b ≤ 2 * #L[q].1) ∧
          ∀ c z' z,
            2 ^ β_b * ((P_q c).filter fun u => advRow n u α (r_q c).val = z ∧ advRow n (f u) α' (r_q c).val = z').card ≤
              ((P_q c).filter fun u => advRow n (f u) α' (r_q c).val = z').card := by
      intro q
      by_cases hq : q < L.length
      · obtain ⟨P_q, r_q, h1, h2, h3, h4⟩ := hpiece_per_q L[q] (List.getElem_mem hq)
        exact ⟨P_q, r_q, fun _ => h1, h2, fun _ => h3, h4⟩
      · exact ⟨fun _ => ∅, fun _ => ⟨0, by decide⟩, fun h => (hq h).elim, fun _ _ _ => Finset.disjoint_empty_left _,
          fun h => (hq h).elim, fun _ _ _ => by simp⟩
    choose Pq rq hPq_sub hPq_disj hPq_drop hPq_min using hpiece_nat
    let eBool : (Fin 6 → Bool) ≃ Fin 64 :=
      (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 6 → Bool) = 64))
    let P_all (idx : ℕ) : Finset ℕ :=
      if h6 : idx < 6 then P_S' ⟨idx, h6⟩
      else Pq ((idx - 6) / 64) (eBool.symm ⟨(idx - 6) % 64, Nat.mod_lt _ (by decide)⟩)
    let r_all (idx : ℕ) : Fin 7 :=
      if h6 : idx < 6 then ⟨idx, by omega⟩
      else rq ((idx - 6) / 64) (eBool.symm ⟨(idx - 6) % 64, Nat.mod_lt _ (by decide)⟩)
    have hL_get_disj : ∀ q₁ q₂ (h1 : q₁ < L.length) (h2 : q₂ < L.length), q₁ ≠ q₂ → Disjoint L[q₁].1 L[q₂].1 := by
      intro q₁ q₂ h1 h2 hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hL_pw q₁ q₂ h1 h2 hlt
      · exact (List.pairwise_iff_getElem.mp hL_pw q₂ q₁ h2 h1 hgt).symm
    refine ⟨6 + 64 * L.length, P_all, r_all, ?_, ?_, ?_, ?_⟩
    · intro idx hidx
      dsimp only [P_all]; split_ifs with h6
      · exact (hPS'_sub ⟨idx, h6⟩).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      · have hq : (idx - 6) / 64 < L.length := by omega
        exact (hPq_sub _ hq _).trans ((hL_info _ (List.getElem_mem hq)).1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
    · intro idx₁ h1 idx₂ h2 hne
      dsimp only [P_all]
      by_cases ha : idx₁ < 6 <;> by_cases hb : idx₂ < 6
      · simp only [ha, hb, ↓reduceDIte]
        exact (hT_disj ⟨idx₁, ha⟩ ⟨idx₂, hb⟩ (fun h => hne (congrArg Fin.val h))).mono (hPS'_sub _) (hPS'_sub _)
      · have hq₂ : (idx₂ - 6) / 64 < L.length := by omega
        simp only [ha, hb, ↓reduceDIte]
        have hsub1 : P_S' ⟨idx₁, ha⟩ ⊆ S' := (hPS'_sub _).trans (Finset.filter_subset _ _)
        have hsub2 : ∀ c, Pq ((idx₂ - 6) / 64) c ⊆ S'' := fun c =>
          (hPq_sub _ hq₂ c).trans ((hL_info _ (List.getElem_mem hq₂)).1.trans Finset.sdiff_subset)
        exact Finset.disjoint_sdiff.mono hsub1 (hsub2 _)
      · have hq₁ : (idx₁ - 6) / 64 < L.length := by omega
        simp only [ha, hb, ↓reduceDIte]
        have hsub2 : P_S' ⟨idx₂, hb⟩ ⊆ S' := (hPS'_sub _).trans (Finset.filter_subset _ _)
        have hsub1 : ∀ c, Pq ((idx₁ - 6) / 64) c ⊆ S'' := fun c =>
          (hPq_sub _ hq₁ c).trans ((hL_info _ (List.getElem_mem hq₁)).1.trans Finset.sdiff_subset)
        exact Finset.disjoint_sdiff.symm.mono (hsub1 _) hsub2
      · have hq₁ : (idx₁ - 6) / 64 < L.length := by omega
        have hq₂ : (idx₂ - 6) / 64 < L.length := by omega
        simp only [ha, hb, ↓reduceDIte]
        by_cases hqq : (idx₁ - 6) / 64 = (idx₂ - 6) / 64
        · rw [hqq]
          have hmod_ne : (idx₁ - 6) % 64 ≠ (idx₂ - 6) % 64 := by omega
          have hfin_ne : (⟨(idx₁ - 6) % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) ≠
              ⟨(idx₂ - 6) % 64, Nat.mod_lt _ (by decide)⟩ := fun h => hmod_ne (congrArg Fin.val h)
          have hc_ne : eBool.symm ⟨(idx₁ - 6) % 64, Nat.mod_lt _ (by decide)⟩ ≠
              eBool.symm ⟨(idx₂ - 6) % 64, Nat.mod_lt _ (by decide)⟩ := fun h => hfin_ne (eBool.symm.injective h)
          exact hPq_disj _ _ _ hc_ne
        · exact (hL_get_disj _ _ hq₁ hq₂ hqq).mono (hPq_sub _ hq₁ _) (hPq_sub _ hq₂ _)
    · set U_all := (range (6 + 64 * L.length)).biUnion P_all
      set U_L := L.foldr (fun p acc => p.1 ∪ acc) ∅
      have hfold_mem_gen : ∀ (L' : List (Finset ℕ × (Fin 6 → ℕ → ℕ))) (u : ℕ),
          u ∈ L'.foldr (fun p acc => p.1 ∪ acc) ∅ ↔ ∃ q, ∃ hq : q < L'.length, u ∈ L'[q].1 := by
        intro L'
        induction L' with
        | nil => intro u; simp
        | cons hd tl ih =>
          intro u
          simp only [List.foldr_cons, Finset.mem_union]
          constructor
          · rintro (h1 | h2)
            · exact ⟨0, Nat.zero_lt_succ _, h1⟩
            · obtain ⟨q, hq, hu⟩ := (ih u).mp h2
              exact ⟨q + 1, Nat.succ_lt_succ hq, hu⟩
          · rintro ⟨q, hq, hu⟩
            cases q with
            | zero => exact Or.inl hu
            | succ q' => exact Or.inr ((ih u).mpr ⟨q', Nat.lt_of_succ_lt_succ hq, hu⟩)
      have hsub_drop : Ω₀ \ U_all ⊆
          (S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') ∪ V_bad ∪ (Sstar \ U_L) ∪
          (range L.length).biUnion (fun q => if hq : q < L.length then
            L[q].1 \ Finset.univ.biUnion (Pq q) else ∅) := by
        intro u hu
        obtain ⟨huΩ, hunot⟩ := Finset.mem_sdiff.mp hu
        by_cases huS' : u ∈ S'
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨huS', fun hmem => ?_⟩)))
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
          exact hunot (Finset.mem_biUnion.mpr ⟨i.val, Finset.mem_range.mpr (by omega), by
            dsimp only [P_all]; rw [dif_pos i.isLt]; exact hi⟩)
        · have huS'' : u ∈ S'' := Finset.mem_sdiff.mpr ⟨huΩ, huS'⟩
          by_cases huV : u ∈ V_bad
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ huV))
          · have huSt : u ∈ Sstar := Finset.mem_sdiff.mpr ⟨huS'', huV⟩
            by_cases huUL : u ∈ U_L
            · obtain ⟨q, hq, huq⟩ := (hfold_mem_gen L u).mp huUL
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq, ?_⟩)
              rw [dif_pos hq]
              refine Finset.mem_sdiff.mpr ⟨huq, fun hmem => ?_⟩
              obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hmem
              set idx := 6 + 64 * q + (eBool c).val
              have hidx_lt : idx < 6 + 64 * L.length := by have := (eBool c).isLt; omega
              have hnot6 : ¬ idx < 6 := by omega
              have hqeq : (idx - 6) / 64 = q := by
                have := (eBool c).isLt
                have : idx - 6 = (eBool c).val + 64 * q := by omega
                rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (eBool c).isLt, zero_add]
              have hmodeq : (idx - 6) % 64 = (eBool c).val := by
                have := (eBool c).isLt
                have : idx - 6 = (eBool c).val + 64 * q := by omega
                rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (eBool c).isLt]
              apply hunot
              refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_range.mpr hidx_lt, ?_⟩
              dsimp only [P_all]
              rw [dif_neg hnot6, hqeq]
              have hceq : eBool.symm ⟨(idx - 6) % 64, Nat.mod_lt _ (by decide)⟩ = c := by
                have : (⟨(idx - 6) % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = eBool c := Fin.ext hmodeq
                rw [this, Equiv.symm_apply_apply]
              rwa [hceq]
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huSt, huUL⟩))
      have hcard_le : #(Ω₀ \ U_all) ≤
          #(S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') + #V_bad + #(Sstar \ U_L) +
          ∑ q ∈ range L.length, (if hq : q < L.length then #(L[q].1 \ Finset.univ.biUnion (Pq q)) else 0) := by
        have h1 := (Finset.card_le_card hsub_drop).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)) Finset.card_biUnion_le))
        have hsum_eq : (∑ q ∈ range L.length, #(if hq : q < L.length then L[q].1 \ Finset.univ.biUnion (Pq q) else ∅)) =
            ∑ q ∈ range L.length, (if hq : q < L.length then #(L[q].1 \ Finset.univ.biUnion (Pq q)) else 0) :=
          Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
        rwa [hsum_eq] at h1
      have hL_sum_le : (∑ q ∈ range L.length, if hq : q < L.length then #L[q].1 else 0) ≤ #Sstar := by
        have hdisj : ((range L.length : Finset ℕ) : Set ℕ).PairwiseDisjoint
            (fun q => if hq : q < L.length then L[q].1 else ∅) := by
          intro q₁ hq₁ q₂ hq₂ hne
          dsimp only [Function.onFun]
          have h1 := Finset.mem_range.mp hq₁; have h2 := Finset.mem_range.mp hq₂
          simp only [h1, h2, ↓reduceDIte]
          exact hL_get_disj q₁ q₂ h1 h2 hne
        have hcard_eq : (∑ q ∈ range L.length, if hq : q < L.length then #L[q].1 else 0) =
            #((range L.length).biUnion fun q => if hq : q < L.length then L[q].1 else ∅) := by
          rw [Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
        rw [hcard_eq]
        refine Finset.card_le_card fun u hu => ?_
        obtain ⟨q, hq, huq⟩ := Finset.mem_biUnion.mp hu
        have hq' := Finset.mem_range.mp hq
        rw [dif_pos hq'] at huq
        exact (hL_info _ (List.getElem_mem hq')).1 huq
      have hSstar_le : #Sstar ≤ 2 ^ (6 * b₀) :=
        (Finset.card_le_card (Finset.sdiff_subset.trans Finset.sdiff_subset)).trans_eq hΩ₀_card
      have hsum_drop : (∑ q ∈ range L.length, (if hq : q < L.length then #(L[q].1 \ Finset.univ.biUnion (Pq q)) else 0)) * 2 ^ β_b ≤
          2 * 2 ^ (6 * b₀) := by
        rw [Finset.sum_mul]
        calc ∑ q ∈ range L.length, _
            ≤ ∑ q ∈ range L.length, (2 * if hq : q < L.length then #L[q].1 else 0) := by
              refine Finset.sum_le_sum fun q _ => ?_
              split_ifs with hq
              · exact hPq_drop q hq
              · simp
          _ = 2 * ∑ q ∈ range L.length, (if hq : q < L.length then #L[q].1 else 0) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * #Sstar := Nat.mul_le_mul_left 2 hL_sum_le
          _ ≤ 2 * 2 ^ (6 * b₀) := Nat.mul_le_mul_left 2 hSstar_le
      calc #(Ω₀ \ U_all) * 2 ^ β_b
          ≤ (#(S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') + #V_bad + #(Sstar \ U_L) +
              ∑ q ∈ range L.length, (if hq : q < L.length then #(L[q].1 \ Finset.univ.biUnion (Pq q)) else 0)) * 2 ^ β_b :=
            Nat.mul_le_mul_right _ hcard_le
        _ = #(S' \ (Finset.univ : Finset (Fin 6)).biUnion P_S') * 2 ^ β_b +
            #V_bad * 2 ^ β_b + #(Sstar \ U_L) * 2 ^ β_b +
            (∑ q ∈ range L.length, (if hq : q < L.length then #(L[q].1 \ Finset.univ.biUnion (Pq q)) else 0)) * 2 ^ β_b := by ring
        _ ≤ 7 * 2 ^ (6 * b₀) + 2 ^ (6 * b₀) + 2 ^ (6 * b₀) + 2 * 2 ^ (6 * b₀) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hS'_drop_tot hVbad_tiny) (hL_rem.trans hSstar_le)) hsum_drop
        _ ≤ 16 * 2 ^ (6 * b₀) := by omega
    · intro idx _ z' z
      dsimp only [P_all, r_all]
      by_cases h6 : idx < 6
      · simp only [h6, ↓reduceDIte]
        exact hPS'_min ⟨idx, h6⟩ z' z
      · simp only [h6, ↓reduceDIte]
        exact hPq_min _ _ z' z

/- ## Section 4: Top-Bit Slice Lifting & Main Export (`advsrcond_exists`) -/

/-- **Main 7-Row Non-Malleable Somewhere Condenser with Advice Theorem (`LeafD.R1.H2.R1.H2`)**. -/
theorem advsrcond_exists [CohenPTToolkit] :
    ∃ c_a c_m c_k c_e : ℕ, 1 ≤ c_a ∧ 1 ≤ c_m ∧ 2 ≤ c_k ∧ 1 ≤ c_e ∧
      ∃ (advLen : ℕ → ℕ) (advCond : ℕ × ℕ × ℕ × ℕ → ℕ),
        IsPolyTime advLen ∧ IsPolyTime advCond ∧
        ∀ᶠ n : ℕ in atTop,
          let a := n / c_a
          let m := (advLen (2 ^ n)).size - 1
          (n / c_m ≤ m ∧ m ≤ n) ∧
          (∀ x < 2 ^ n, ∀ α < 2 ^ a, ∀ j < 7, advCond (2 ^ n, x, α, j) < 2 ^ m) ∧
          ∀ (α α' : ℕ), α < 2 ^ a → α' < 2 ^ a → α ≠ α' →
            ∀ (f : ℕ → ℕ), (∀ x < 2 ^ n, f x < 2 ^ n) →
              ∃ (Q : Finset ℕ) (P : ℕ → Finset ℕ) (row : ℕ → Fin 7),
                (∀ q ∈ Q, P q ⊆ range (2 ^ n)) ∧
                (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Disjoint (P q₁) (P q₂)) ∧
                2 ^ (n / c_e) * (range (2 ^ n) \ Q.biUnion P).card ≤ 2 ^ n ∧
                ∀ q ∈ Q, ∀ z' z : ℕ,
                  2 ^ (m / c_k) * ((P q).filter fun x =>
                    advCond (2 ^ n, x, α, (row q).val) = z ∧
                    advCond (2 ^ n, f x, α', (row q).val) = z').card ≤
                  ((P q).filter fun x => advCond (2 ^ n, f x, α', (row q).val) = z').card := by
  refine ⟨2 * 10 ^ 11, 9, 3 * 10 ^ 12, 10 ^ 14, by norm_num, by norm_num, by norm_num, by norm_num,
    advsrcondLenFn, advsrcondFn, advsrcondLenFn_pt, advsrcondFn_pt, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨10 ^ 15, fun n hn => ?_⟩
  have hn360 : 360 ≤ n := by omega
  have hbb := advB_bounds hn360
  set b := advB n
  set b₀ := advB0 n
  set β_b := (b / 10 ^ 9) / 1000
  set m := (advsrcondLenFn (2 ^ n)).size - 1
  have hm_eq : m = 2 * (b + 1) := by
    simp only [m, advsrcondLenFn, size_two_pow_sub_one, hbb.2.2.2.2, b]
  have h6b0_le : 6 * b₀ ≤ n := by unfold b₀ advB0; have := hbb.2.1; omega
  have hα_le : n / (2 * 10 ^ 11) ≤ advAeff n := by unfold advAeff; have := hbb.1; omega
  have hmk_le : m / (3 * 10 ^ 12) ≤ β_b := by omega
  have hce_le : n / 10 ^ 14 + 4 ≤ β_b := by have := hbb.1; omega
  dsimp only
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · intro x _ α _ j _
    simp only [advsrcondFn, size_two_pow_sub_one]
    have hlt := advRow_lt hn360 x α j
    rwa [hbb.2.2.2.2, ← hm_eq] at hlt
  · intro α α' hα hα' hαne f _
    have hα_eff : α < 2 ^ advAeff n := lt_of_lt_of_le hα (Nat.pow_le_pow_right (by decide) hα_le)
    have hα'_eff : α' < 2 ^ advAeff n := lt_of_lt_of_le hα' (Nat.pow_le_pow_right (by decide) hα_le)
    -- Slice `range (2^n)` by top bits `t ∈ range (2^(n - 6*b₀))`
    set r_top := n - 6 * b₀
    have hr_add : 6 * b₀ + r_top = n := by omega
    have hper_t : ∀ t : ℕ,
        let f_t : ℕ → ℕ := fun u => f (u + t * 2 ^ (6 * b₀)) % 2 ^ (6 * b₀)
        ∃ (K : ℕ) (P : ℕ → Finset ℕ) (row : ℕ → Fin 7),
          (∀ q < K, P q ⊆ range (2 ^ (6 * b₀))) ∧
          (∀ q₁ < K, ∀ q₂ < K, q₁ ≠ q₂ → Disjoint (P q₁) (P q₂)) ∧
          #(range (2 ^ (6 * b₀)) \ (range K).biUnion P) * 2 ^ β_b ≤ 16 * 2 ^ (6 * b₀) ∧
          ∀ q < K, ∀ z' z : ℕ,
            2 ^ β_b * ((P q).filter fun u => advRow n u α (row q).val = z ∧ advRow n (f_t u) α' (row q).val = z').card ≤
              ((P q).filter fun u => advRow n (f_t u) α' (row q).val = z').card :=
      fun t => advsrcond_core_sound hn α α' hα_eff hα'_eff hαne (fun u => f (u + t * 2 ^ (6 * b₀)) % 2 ^ (6 * b₀))
    choose Kt Pt rt hPt_sub hPt_disj hPt_drop hPt_min using hper_t
    set Kmax := (range (2 ^ r_top)).sup Kt + 1
    have hKt_lt : ∀ t < 2 ^ r_top, Kt t < Kmax := fun t ht =>
      Nat.lt_succ_of_le (Finset.le_sup (f := Kt) (Finset.mem_range.mpr ht))
    -- Encode `(t, q)` into `idx = t * Kmax + q`
    let Q : Finset ℕ := (range (2 ^ r_top)).biUnion fun t => (range (Kt t)).image (fun q => t * Kmax + q)
    let lift (t u : ℕ) : ℕ := u + t * 2 ^ (6 * b₀)
    let P_tot (idx : ℕ) : Finset ℕ := (Pt (idx / Kmax) (idx % Kmax)).image (lift (idx / Kmax))
    let r_tot (idx : ℕ) : Fin 7 := rt (idx / Kmax) (idx % Kmax)
    have hKpos : 0 < Kmax := Nat.succ_pos _
    have hQ_decode : ∀ idx ∈ Q, idx / Kmax < 2 ^ r_top ∧ idx % Kmax < Kt (idx / Kmax) := by
      intro idx hidx
      obtain ⟨t, ht, hmem⟩ := Finset.mem_biUnion.mp hidx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hmem
      have ht' := Finset.mem_range.mp ht
      have hq' := Finset.mem_range.mp hq
      have hqlt : q < Kmax := lt_trans hq' (hKt_lt t ht')
      have hdiv : (t * Kmax + q) / Kmax = t := by
        rw [mul_comm t Kmax, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hqlt, add_zero]
      have hmod : (t * Kmax + q) % Kmax = q := by
        rw [mul_comm t Kmax, Nat.mul_add_mod, Nat.mod_eq_of_lt hqlt]
      rw [hdiv, hmod]; exact ⟨ht', hq'⟩
    have hlift_lt : ∀ t < 2 ^ r_top, ∀ u < 2 ^ (6 * b₀), lift t u < 2 ^ n := by
      intro t ht u hu
      dsimp only [lift]
      have h1 : t * 2 ^ (6 * b₀) ≤ (2 ^ r_top - 1) * 2 ^ (6 * b₀) := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ (6 * b₀) + (2 ^ r_top - 1) * 2 ^ (6 * b₀) = 2 ^ n := by
        have hpos : 1 ≤ 2 ^ r_top := Nat.one_le_pow _ _ (by decide)
        calc 2 ^ (6 * b₀) + (2 ^ r_top - 1) * 2 ^ (6 * b₀) = (1 + (2 ^ r_top - 1)) * 2 ^ (6 * b₀) := by ring
          _ = 2 ^ r_top * 2 ^ (6 * b₀) := by rw [Nat.add_sub_of_le hpos]
          _ = 2 ^ (r_top + 6 * b₀) := (pow_add 2 _ _).symm
          _ = 2 ^ n := by congr 1; omega
      omega
    have hlift_inj : ∀ t, Function.Injective (lift t) := fun t u₁ u₂ h => by dsimp only [lift] at h; omega
    refine ⟨Q, P_tot, r_tot, ?_, ?_, ?_, ?_⟩
    · intro idx hidx x hx
      obtain ⟨ht, hq⟩ := hQ_decode idx hidx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have hu' : u < 2 ^ (6 * b₀) := Finset.mem_range.mp (hPt_sub (idx / Kmax) (idx % Kmax) hq hu)
      exact Finset.mem_range.mpr (hlift_lt _ ht u hu')
    · intro idx₁ h1 idx₂ h2 hne
      obtain ⟨ht1, hq1⟩ := hQ_decode idx₁ h1
      obtain ⟨ht2, hq2⟩ := hQ_decode idx₂ h2
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hx2
      have hu₁lt : u₁ < 2 ^ (6 * b₀) := Finset.mem_range.mp (hPt_sub _ _ hq1 hu₁)
      have hu₂lt : u₂ < 2 ^ (6 * b₀) := Finset.mem_range.mp (hPt_sub _ _ hq2 hu₂)
      have ht_eq : idx₁ / Kmax = idx₂ / Kmax := by
        have h1d : lift (idx₁ / Kmax) u₁ / 2 ^ (6 * b₀) = idx₁ / Kmax := by
          dsimp only [lift]; rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu₁lt, zero_add]
        have h2d : lift (idx₂ / Kmax) u₂ / 2 ^ (6 * b₀) = idx₂ / Kmax := by
          dsimp only [lift]; rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu₂lt, zero_add]
        rw [← h1d, ← h2d, hEq]
      have hu_eq : u₁ = u₂ := by dsimp only [lift] at hEq; rw [ht_eq] at hEq; omega
      have hmod_ne : idx₁ % Kmax ≠ idx₂ % Kmax := by
        intro hm; apply hne
        rw [← Nat.div_add_mod idx₁ Kmax, ← Nat.div_add_mod idx₂ Kmax, ht_eq, hm]
      have hd := hPt_disj (idx₁ / Kmax) (idx₁ % Kmax) hq1 (idx₂ % Kmax) (ht_eq ▸ hq2) hmod_ne
      exact Finset.disjoint_left.mp hd hu₁ (by rw [hu_eq, ht_eq]; exact hu₂)
    · -- Total dropped mass across `range (2^n)`
      have hsub : range (2 ^ n) \ Q.biUnion P_tot ⊆
          (range (2 ^ r_top)).biUnion fun t =>
            (range (2 ^ (6 * b₀)) \ (range (Kt t)).biUnion (Pt t)).image (lift t) := by
        intro x hx
        obtain ⟨hxlt, hxnot⟩ := Finset.mem_sdiff.mp hx
        have hxlt' := Finset.mem_range.mp hxlt
        set t := x / 2 ^ (6 * b₀)
        set u := x % 2 ^ (6 * b₀)
        have ht : t < 2 ^ r_top := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow_add, show r_top + 6 * b₀ = n by omega]
          exact hxlt'
        have hu : u < 2 ^ (6 * b₀) := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hxu : lift t u = x := by
          dsimp only [lift, t, u]
          calc x % 2 ^ (6 * b₀) + x / 2 ^ (6 * b₀) * 2 ^ (6 * b₀)
              = x % 2 ^ (6 * b₀) + 2 ^ (6 * b₀) * (x / 2 ^ (6 * b₀)) := by rw [mul_comm (x / 2 ^ (6 * b₀))]
            _ = x := Nat.mod_add_div x (2 ^ (6 * b₀))
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht,
          Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu, fun hmem => ?_⟩, hxu⟩⟩
        obtain ⟨q, hq, huq⟩ := Finset.mem_biUnion.mp hmem
        have hq' := Finset.mem_range.mp hq
        have hqlt : q < Kmax := lt_trans hq' (hKt_lt t ht)
        set idx := t * Kmax + q
        have hidxQ : idx ∈ Q := Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, Finset.mem_image_of_mem _ hq⟩
        have hdiv : idx / Kmax = t := by
          dsimp only [idx]; rw [mul_comm t Kmax, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hqlt, add_zero]
        have hmod : idx % Kmax = q := by
          dsimp only [idx]; rw [mul_comm t Kmax, Nat.mul_add_mod, Nat.mod_eq_of_lt hqlt]
        apply hxnot
        refine Finset.mem_biUnion.mpr ⟨idx, hidxQ, ?_⟩
        dsimp only [P_tot]; rw [hdiv, hmod]
        exact Finset.mem_image.mpr ⟨u, huq, hxu⟩
      have hcard_le : (range (2 ^ n) \ Q.biUnion P_tot).card ≤
          ∑ t ∈ range (2 ^ r_top), #(range (2 ^ (6 * b₀)) \ (range (Kt t)).biUnion (Pt t)) := by
        calc (range (2 ^ n) \ Q.biUnion P_tot).card
            ≤ ∑ t ∈ range (2 ^ r_top), #((range (2 ^ (6 * b₀)) \ (range (Kt t)).biUnion (Pt t)).image (lift t)) :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ = ∑ t ∈ range (2 ^ r_top), #(range (2 ^ (6 * b₀)) \ (range (Kt t)).biUnion (Pt t)) :=
              Finset.sum_congr rfl fun t _ => Finset.card_image_of_injective _ (hlift_inj t)
      have hmul : (range (2 ^ n) \ Q.biUnion P_tot).card * 2 ^ β_b ≤ 16 * 2 ^ n := by
        calc (range (2 ^ n) \ Q.biUnion P_tot).card * 2 ^ β_b
            ≤ (∑ t ∈ range (2 ^ r_top), #(range (2 ^ (6 * b₀)) \ (range (Kt t)).biUnion (Pt t))) * 2 ^ β_b :=
              Nat.mul_le_mul_right _ hcard_le
          _ = ∑ t ∈ range (2 ^ r_top), #(range (2 ^ (6 * b₀)) \ (range (Kt t)).biUnion (Pt t)) * 2 ^ β_b :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ _t ∈ range (2 ^ r_top), (16 * 2 ^ (6 * b₀)) :=
              Finset.sum_le_sum fun t _ => hPt_drop t
          _ = 2 ^ r_top * (16 * 2 ^ (6 * b₀)) := by simp
          _ = 16 * 2 ^ n := by rw [← hr_add, pow_add]; ring
      have h16 : 2 ^ (n / 10 ^ 14) * 16 ≤ 2 ^ β_b := by
        calc 2 ^ (n / 10 ^ 14) * 16 = 2 ^ (n / 10 ^ 14 + 4) := by rw [pow_add]; norm_num
          _ ≤ 2 ^ β_b := Nat.pow_le_pow_right (by decide) hce_le
      have hstep : 16 * (2 ^ (n / 10 ^ 14) * (range (2 ^ n) \ Q.biUnion P_tot).card) ≤ 16 * 2 ^ n := by
        calc 16 * (2 ^ (n / 10 ^ 14) * (range (2 ^ n) \ Q.biUnion P_tot).card)
            = (range (2 ^ n) \ Q.biUnion P_tot).card * (2 ^ (n / 10 ^ 14) * 16) := by ring
          _ ≤ (range (2 ^ n) \ Q.biUnion P_tot).card * 2 ^ β_b := Nat.mul_le_mul_left _ h16
          _ ≤ 16 * 2 ^ n := hmul
      exact Nat.le_of_mul_le_mul_left hstep (by decide)
    · -- Min-entropy bound on each lifted piece `P_tot idx`
      intro idx hidx z' z
      obtain ⟨_, hq⟩ := hQ_decode idx hidx
      set t := idx / Kmax
      set q := idx % Kmax
      have hcore := hPt_min t q hq z' z
      have hcard_num : ((P_tot idx).filter fun x => advsrcondFn (2 ^ n, x, α, (r_tot idx).val) = z ∧
          advsrcondFn (2 ^ n, f x, α', (r_tot idx).val) = z').card =
          ((Pt t q).filter fun u => advRow n u α (rt t q).val = z ∧
            advRow n (f (lift t u) % 2 ^ (6 * b₀)) α' (rt t q).val = z').card := by
        symm
        refine Finset.card_bij (fun u _ => lift t u) ?_ ?_ ?_
        · intro u hu
          obtain ⟨huP, hz, hz'⟩ := Finset.mem_filter.mp hu
          have hult : u < 2 ^ (6 * b₀) := Finset.mem_range.mp (hPt_sub t q hq huP)
          have hmod_u : lift t u % 2 ^ (6 * b₀) = u := by
            dsimp only [lift]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hult]
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huP, ?_, ?_⟩
          · simp only [advsrcondFn, size_two_pow_sub_one, r_tot]
            rw [← advRow_mod_eq, hmod_u]; exact hz
          · simp only [advsrcondFn, size_two_pow_sub_one, r_tot]
            rw [← advRow_mod_eq]; exact hz'
        · intro u₁ _ u₂ _ h; exact hlift_inj t h
        · intro x hx
          obtain ⟨hxP, hz, hz'⟩ := Finset.mem_filter.mp hx
          obtain ⟨u, huP, rfl⟩ := Finset.mem_image.mp hxP
          have hult : u < 2 ^ (6 * b₀) := Finset.mem_range.mp (hPt_sub t q hq huP)
          have hmod_u : lift t u % 2 ^ (6 * b₀) = u := by
            dsimp only [lift]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hult]
          refine ⟨u, Finset.mem_filter.mpr ⟨huP, ?_, ?_⟩, rfl⟩
          · simp only [advsrcondFn, size_two_pow_sub_one, r_tot] at hz
            rwa [← advRow_mod_eq, hmod_u] at hz
          · simp only [advsrcondFn, size_two_pow_sub_one, r_tot] at hz'
            rwa [← advRow_mod_eq] at hz'
      have hcard_den : ((P_tot idx).filter fun x => advsrcondFn (2 ^ n, f x, α', (r_tot idx).val) = z').card =
          ((Pt t q).filter fun u => advRow n (f (lift t u) % 2 ^ (6 * b₀)) α' (rt t q).val = z').card := by
        symm
        refine Finset.card_bij (fun u _ => lift t u) ?_ ?_ ?_
        · intro u hu
          obtain ⟨huP, hz'⟩ := Finset.mem_filter.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huP, ?_⟩
          simp only [advsrcondFn, size_two_pow_sub_one, r_tot]
          rw [← advRow_mod_eq]; exact hz'
        · intro u₁ _ u₂ _ h; exact hlift_inj t h
        · intro x hx
          obtain ⟨hxP, hz'⟩ := Finset.mem_filter.mp hx
          obtain ⟨u, huP, rfl⟩ := Finset.mem_image.mp hxP
          refine ⟨u, Finset.mem_filter.mpr ⟨huP, ?_⟩, rfl⟩
          simp only [advsrcondFn, size_two_pow_sub_one, r_tot] at hz'
          rwa [← advRow_mod_eq] at hz'
      rw [hcard_num, hcard_den]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hmk_le)) hcore

end LeafDAdvSRCond


end Mod_LeafD_AdvSRCond

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  fun htk => by
    haveI : CohenPTToolkit := ⟨htk⟩
    exact LeafDAdvSRCond.advsrcond_exists
