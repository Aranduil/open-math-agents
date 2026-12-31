import OMAReductions.R_opg_5_flow_conjecture_R1_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Local Projective Flexibility of Nowhere-Zero `ℤ/5ℤ`-Flows at Degree-3 Vertices

Proves `OMA.R_opg_5_flow_conjecture_R1_H1_R1_H2_R1.H1`: in any finite multigraph admitting a
nowhere-zero `ZMod 5`-flow, at any vertex `x` of degree `3` with distinct incident non-loop edges
`a, b`, there exist two nowhere-zero `ZMod 5`-flows `f, g` with `f a * g b ≠ g a * f b`.

### Proof Overview (Deletion-Contraction Symmetry of the Three Projective Classes)
At a degree-3 vertex `x` with incident non-loop edges `{a, b, c}`, orienting `{a, b, c}` outward
from `x` via signs `s_e ∈ {1, -1}` gives `s_a f a + s_b f b + s_c f c = 0` in `ZMod 5` with all
three summands nonzero. Every such triple falls into one of three disjoint projective classes:
`C_a` (`s_b f b = s_c f c`), `C_b` (`s_a f a = s_c f c`), and `C_c` (`s_a f a = s_b f b`).

By induction on the number of edges outside `{a, b, c}`:
1. **Base case (`S = {a, b, c}`):** Either all three edges share the same other endpoint `y ≠ x`
   (the theta graph, where swapping the outward flow values on any two of `{a, b, c}` is an
   explicit involution proving `|C_a| = |C_b| = |C_c|`), or some other endpoint has degree `1`
   and no nowhere-zero flow exists (`|C_a| = |C_b| = |C_c| = 0`).
2. **Loop step (`t e₀ = h e₀`):** Deleting `e₀` multiplies each class count by `4`.
3. **Non-loop step (`t e₀ ≠ h e₀`, `e₀ ∉ {a, b, c}`):** Since `t e₀ ≠ x` and `h e₀ ≠ x`,
   contracting `e₀` fixes `x` and `{a, b, c}` with their signs, yielding the exact
   deletion-contraction identity `|C(G/e₀)| = |C(G)| + |C(G\e₀)|` for every projective class.

Hence `|C_a| = |C_b| = |C_c|` universally. Existence of one nowhere-zero `ZMod 5`-flow makes all
three classes nonempty; choosing `f ∈ C_c` and `g ∈ C_b` yields `f a * g b ≠ g a * f b`.

Author: Xavier Butler (with AI research assistance).
-/

namespace FiveFlowH1Aux

open Finset
open scoped Classical

private lemma zmod5_mul_ne_zero {u v : ZMod 5} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  revert u v
  decide

private lemma zmod5_sum_three_eq_zero {u v w : ZMod 5} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hsum : u + v + w = 0) : u = v ∨ u = w ∨ v = w := by
  revert u v w
  decide

private def div {V E : Type} [DecidableEq V] (S : Finset E) (t h : E → V) (f : E → ZMod 5)
    (v : V) : ZMod 5 :=
  ∑ e ∈ S, ((if t e = v then f e else 0) - (if h e = v then f e else 0))

private def IsFlow {V E : Type} [DecidableEq V] (S : Finset E) (t h : E → V)
    (f : E → ZMod 5) : Prop :=
  (∀ e ∈ S, f e ≠ 0) ∧ (∀ e, e ∉ S → f e = 0) ∧ ∀ v : V, div S t h f v = 0

private def sgn {V E : Type} [DecidableEq V] (t : E → V) (x : V) (e : E) : ZMod 5 :=
  if t e = x then 1 else -1

private def incEdges {V E : Type} [DecidableEq V] (S : Finset E) (t h : E → V) (x : V) :
    Finset E :=
  S.filter fun e => ¬ (t e = x ↔ h e = x)

private noncomputable def flowSet {V E : Type} [DecidableEq V] [Fintype E]
    (S : Finset E) (t h : E → V) (P : (E → ZMod 5) → Prop) : Finset (E → ZMod 5) :=
  Finset.univ.filter fun f => IsFlow S t h f ∧ P f

private lemma mem_flowSet {V E : Type} [DecidableEq V] [Fintype E]
    {S : Finset E} {t h : E → V} {P : (E → ZMod 5) → Prop} {f : E → ZMod 5} :
    f ∈ flowSet S t h P ↔ IsFlow S t h f ∧ P f := by
  simp [flowSet]

private lemma sgn_ne_zero {V E : Type} [DecidableEq V] (t : E → V) (x : V) (e : E) :
    sgn t x e ≠ 0 := by
  unfold sgn
  split_ifs <;> decide

private lemma sgn_mul_self {V E : Type} [DecidableEq V] (t : E → V) (x : V) (e : E) :
    sgn t x e * sgn t x e = 1 := by
  unfold sgn
  split_ifs <;> decide

private lemma term_at_x_eq {V E : Type} [DecidableEq V] {t h : E → V} {x : V} {e : E}
    (he : ¬ (t e = x ↔ h e = x)) (f : E → ZMod 5) :
    ((if t e = x then f e else 0) - (if h e = x then f e else 0)) = sgn t x e * f e := by
  unfold sgn
  by_cases ht : t e = x
  · have hh : h e ≠ x := fun h' => he ⟨fun _ => h', fun _ => ht⟩
    simp [ht, hh]
  · have hh : h e = x := by
      by_contra h'
      exact he ⟨fun a => (ht a).elim, fun a => (h' a).elim⟩
    simp [ht, hh]

private lemma term_at_x_zero {V E : Type} [DecidableEq V] {t h : E → V} {x : V} {e : E}
    (he : t e = x ↔ h e = x) (f : E → ZMod 5) :
    ((if t e = x then f e else 0) - (if h e = x then f e else 0)) = 0 := by
  by_cases ht : t e = x
  · have hh : h e = x := he.mp ht
    simp [ht, hh]
  · have hh : h e ≠ x := fun h' => ht (he.mpr h')
    simp [ht, hh]

private lemma div_at_x_of_inc3 {V E : Type} [DecidableEq V] [DecidableEq E]
    {S : Finset E} {t h : E → V} {x : V} {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinc : incEdges S t h x = {a, b, c}) (f : E → ZMod 5) :
    div S t h f x = sgn t x a * f a + sgn t x b * f b + sgn t x c * f c := by
  unfold div
  have hsub : incEdges S t h x ⊆ S := Finset.filter_subset _ S
  rw [← Finset.sum_subset hsub]
  · rw [hinc, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have ha : ¬ (t a = x ↔ h a = x) := by
        have : a ∈ incEdges S t h x := by rw [hinc]; simp
        exact (Finset.mem_filter.mp this).2
      have hb : ¬ (t b = x ↔ h b = x) := by
        have : b ∈ incEdges S t h x := by rw [hinc]; simp
        exact (Finset.mem_filter.mp this).2
      have hc : ¬ (t c = x ↔ h c = x) := by
        have : c ∈ incEdges S t h x := by rw [hinc]; simp
        exact (Finset.mem_filter.mp this).2
      rw [term_at_x_eq ha, term_at_x_eq hb, term_at_x_eq hc, add_assoc]
    · simp [hbc]
    · simp [hab, hac]
  · intro e heS hnot
    have heq : t e = x ↔ h e = x := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨heS, hne⟩)
    exact term_at_x_zero heq f

/- ### Base Case: `S = {a, b, c}` -/

private def otherEnd {V E : Type} [DecidableEq V] (t h : E → V) (x : V) (e : E) : V :=
  if t e = x then h e else t e

private lemma otherEnd_ne_x {V E : Type} [DecidableEq V] {t h : E → V} {x : V} {e : E}
    (he : ¬ (t e = x ↔ h e = x)) : otherEnd t h x e ≠ x := by
  unfold otherEnd
  split_ifs with ht
  · intro hh; exact he ⟨fun _ => hh, fun _ => ht⟩
  · exact ht

private lemma term_at_otherEnd {V E : Type} [DecidableEq V] {t h : E → V} {x : V} {e : E}
    (he : ¬ (t e = x ↔ h e = x)) (f : E → ZMod 5) (v : V) (hvx : v ≠ x) :
    ((if t e = v then f e else 0) - (if h e = v then f e else 0)) =
      if otherEnd t h x e = v then -(sgn t x e * f e) else 0 := by
  unfold otherEnd sgn
  by_cases ht : t e = x
  · have hxv : x ≠ v := Ne.symm hvx
    rw [ht]
    simp only [↓reduceIte, hxv, zero_sub, one_mul]
    split_ifs <;> simp
  · have hh : h e = x := by
      by_contra h'
      exact he ⟨fun a => (ht a).elim, fun a => (h' a).elim⟩
    have hxv : x ≠ v := Ne.symm hvx
    rw [hh]
    simp only [ht, ↓reduceIte, hxv, sub_zero, neg_mul, one_mul, neg_neg]

private lemma flow_empty_of_isolated_endpoint {V E : Type} [DecidableEq V] [DecidableEq E]
    {t h : E → V} {x : V} {a b c : E}
    (hinc : incEdges ({a, b, c} : Finset E) t h x = {a, b, c})
    {e₀ e₁ e₂ : E} (hperm : ({a, b, c} : Finset E) = {e₀, e₁, e₂})
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂)
    (hsep1 : otherEnd t h x e₁ ≠ otherEnd t h x e₀)
    (hsep2 : otherEnd t h x e₂ ≠ otherEnd t h x e₀)
    {f : E → ZMod 5} (hf : IsFlow {a, b, c} t h f) : False := by
  have he_inc : ∀ e ∈ ({a, b, c} : Finset E), ¬ (t e = x ↔ h e = x) := fun e he => by
    have : e ∈ incEdges ({a, b, c} : Finset E) t h x := by rw [hinc]; exact he
    exact (Finset.mem_filter.mp this).2
  have he0 : e₀ ∈ ({a, b, c} : Finset E) := by rw [hperm]; simp
  have he1 : e₁ ∈ ({a, b, c} : Finset E) := by rw [hperm]; simp
  have he2 : e₂ ∈ ({a, b, c} : Finset E) := by rw [hperm]; simp
  let w := otherEnd t h x e₀
  have hwx : w ≠ x := otherEnd_ne_x (he_inc e₀ he0)
  have hdiv := hf.2.2 w
  unfold div at hdiv
  rw [hperm, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hdiv
  · rw [term_at_otherEnd (he_inc e₀ he0) f w hwx,
        term_at_otherEnd (he_inc e₁ he1) f w hwx,
        term_at_otherEnd (he_inc e₂ he2) f w hwx] at hdiv
    simp only [w, ↓reduceIte, hsep1, hsep2, add_zero] at hdiv
    exact zmod5_mul_ne_zero (sgn_ne_zero t x e₀) (hf.1 e₀ he0) (neg_eq_zero.mp hdiv)
  · simp [h12]
  · simp [h01, h02]

private lemma theta_isFlow_iff {V E : Type} [DecidableEq V] [DecidableEq E]
    {t h : E → V} {x : V} {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinc : incEdges ({a, b, c} : Finset E) t h x = {a, b, c})
    (heq1 : otherEnd t h x a = otherEnd t h x b)
    (heq2 : otherEnd t h x b = otherEnd t h x c) (f : E → ZMod 5) :
    IsFlow {a, b, c} t h f ↔
      (f a ≠ 0 ∧ f b ≠ 0 ∧ f c ≠ 0) ∧ (∀ e, e ≠ a → e ≠ b → e ≠ c → f e = 0) ∧
      sgn t x a * f a + sgn t x b * f b + sgn t x c * f c = 0 := by
  have he_inc : ∀ e ∈ ({a, b, c} : Finset E), ¬ (t e = x ↔ h e = x) := fun e he => by
    have : e ∈ incEdges ({a, b, c} : Finset E) t h x := by rw [hinc]; exact he
    exact (Finset.mem_filter.mp this).2
  constructor
  · intro ⟨h1, h2, h3⟩
    refine ⟨⟨h1 a (by simp), h1 b (by simp), h1 c (by simp)⟩,
      fun e ha hb hc => h2 e (by simp [ha, hb, hc]), ?_⟩
    have hx := h3 x
    rwa [div_at_x_of_inc3 hab hac hbc hinc f] at hx
  · intro ⟨⟨hfa, hfb, hfc⟩, hout, hsum⟩
    refine ⟨fun e he => by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption,
      fun e he => hout e (fun h' => he (by simp [h']))
        (fun h' => he (by simp [h'])) (fun h' => he (by simp [h'])),
      fun v => ?_⟩
    by_cases hvx : v = x
    · subst hvx; rw [div_at_x_of_inc3 hab hac hbc hinc f]; exact hsum
    · unfold div
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]
      rw [term_at_otherEnd (he_inc a (by simp)) f v hvx,
        term_at_otherEnd (he_inc b (by simp)) f v hvx,
        term_at_otherEnd (he_inc c (by simp)) f v hvx, heq1, heq2]
      split_ifs
      · calc -(sgn t x a * f a) + (-(sgn t x b * f b) + -(sgn t x c * f c))
            = -(sgn t x a * f a + sgn t x b * f b + sgn t x c * f c) := by ring
          _ = 0 := by rw [hsum, neg_zero]
      · simp

private def swapVal {V E : Type} [DecidableEq V] [DecidableEq E]
    (t : E → V) (x : V) (e₁ e₂ : E) (f : E → ZMod 5) : E → ZMod 5 :=
  Function.update (Function.update f e₁ (sgn t x e₁ * (sgn t x e₂ * f e₂)))
    e₂ (sgn t x e₂ * (sgn t x e₁ * f e₁))

private lemma swapVal_involutive {V E : Type} [DecidableEq V] [DecidableEq E]
    (t : E → V) (x : V) {e₁ e₂ : E} (h12 : e₁ ≠ e₂) (f : E → ZMod 5) :
    swapVal t x e₁ e₂ (swapVal t x e₁ e₂ f) = f := by
  funext e
  by_cases h1 : e = e₁
  · rw [h1]
    simp only [swapVal, Function.update_of_ne h12, Function.update_self]
    calc sgn t x e₁ * (sgn t x e₂ * (sgn t x e₂ * (sgn t x e₁ * f e₁)))
        = (sgn t x e₁ * sgn t x e₁) * ((sgn t x e₂ * sgn t x e₂) * f e₁) := by ring
      _ = f e₁ := by rw [sgn_mul_self, sgn_mul_self, one_mul, one_mul]
  · by_cases h2 : e = e₂
    · rw [h2]
      simp only [swapVal, Function.update_self, Function.update_of_ne h12]
      calc sgn t x e₂ * (sgn t x e₁ * (sgn t x e₁ * (sgn t x e₂ * f e₂)))
          = (sgn t x e₂ * sgn t x e₂) * ((sgn t x e₁ * sgn t x e₁) * f e₂) := by ring
        _ = f e₂ := by rw [sgn_mul_self, sgn_mul_self, one_mul, one_mul]
    · simp [swapVal, Function.update_of_ne h2, Function.update_of_ne h1]

private lemma swapVal_isFlow {V E : Type} [DecidableEq V] [DecidableEq E]
    {t h : E → V} {x : V} {a b c e₁ e₂ e₃ : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinc : incEdges ({a, b, c} : Finset E) t h x = {a, b, c})
    (heq1 : otherEnd t h x a = otherEnd t h x b)
    (heq2 : otherEnd t h x b = otherEnd t h x c)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hperm : ({a, b, c} : Finset E) = {e₁, e₂, e₃})
    {f : E → ZMod 5} (hf : IsFlow {a, b, c} t h f) :
    IsFlow {a, b, c} t h (swapVal t x e₁ e₂ f) := by
  have hiff := (theta_isFlow_iff hab hac hbc hinc heq1 heq2 f).mp hf
  have hs1 : sgn t x e₁ * swapVal t x e₁ e₂ f e₁ = sgn t x e₂ * f e₂ := by
    simp only [swapVal, Function.update_of_ne h12, Function.update_self]
    rw [← mul_assoc, sgn_mul_self, one_mul]
  have hs2 : sgn t x e₂ * swapVal t x e₁ e₂ f e₂ = sgn t x e₁ * f e₁ := by
    simp only [swapVal, Function.update_self]
    rw [← mul_assoc, sgn_mul_self, one_mul]
  have hs3 : swapVal t x e₁ e₂ f e₃ = f e₃ := by
    simp only [swapVal, Function.update_of_ne h23.symm, Function.update_of_ne h13.symm]
  have hne_out : ∀ e, e ≠ a → e ≠ b → e ≠ c → swapVal t x e₁ e₂ f e = 0 := by
    intro e ha' hb' hc'
    have henot : e ∉ ({e₁, e₂, e₃} : Finset E) := by rw [← hperm]; simp [ha', hb', hc']
    have hne1 : e ≠ e₁ := fun h' => henot (by simp [h'])
    have hne2 : e ≠ e₂ := fun h' => henot (by simp [h'])
    simp only [swapVal, Function.update_of_ne hne2, Function.update_of_ne hne1]
    exact hiff.2.1 e ha' hb' hc'
  have hfe_ne : ∀ e ∈ ({a, b, c} : Finset E), swapVal t x e₁ e₂ f e ≠ 0 := by
    intro e he
    rw [hperm] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with he_eq | he_eq | he_eq
    · rw [he_eq]
      intro hz
      have hmul := congrArg (sgn t x e₁ * ·) hz
      rw [mul_zero, hs1] at hmul
      exact zmod5_mul_ne_zero (sgn_ne_zero t x e₂) (hf.1 e₂ (by rw [hperm]; simp)) hmul
    · rw [he_eq]
      intro hz
      have hmul := congrArg (sgn t x e₂ * ·) hz
      rw [mul_zero, hs2] at hmul
      exact zmod5_mul_ne_zero (sgn_ne_zero t x e₁) (hf.1 e₁ (by rw [hperm]; simp)) hmul
    · rw [he_eq, hs3]
      exact hf.1 e₃ (by rw [hperm]; simp)
  have hsum_set : ∀ g : E → ZMod 5,
      sgn t x a * g a + sgn t x b * g b + sgn t x c * g c =
      ∑ e ∈ ({a, b, c} : Finset E), sgn t x e * g e := fun g => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, add_assoc]
  have hsum_swap : sgn t x a * swapVal t x e₁ e₂ f a + sgn t x b * swapVal t x e₁ e₂ f b +
      sgn t x c * swapVal t x e₁ e₂ f c = 0 := by
    rw [hsum_set, hperm, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton, hs1, hs2, hs3]
    have horig := hiff.2.2
    rw [hsum_set, hperm, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at horig
    calc sgn t x e₂ * f e₂ + (sgn t x e₁ * f e₁ + sgn t x e₃ * f e₃)
        = sgn t x e₁ * f e₁ + (sgn t x e₂ * f e₂ + sgn t x e₃ * f e₃) := by ring
      _ = 0 := horig
  exact (theta_isFlow_iff hab hac hbc hinc heq1 heq2 _).mpr
    ⟨⟨hfe_ne a (by simp), hfe_ne b (by simp), hfe_ne c (by simp)⟩, hne_out, hsum_swap⟩

private lemma base_case_theta_swap {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {t h : E → V} {x : V} {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinc : incEdges ({a, b, c} : Finset E) t h x = {a, b, c})
    (heq1 : otherEnd t h x a = otherEnd t h x b)
    (heq2 : otherEnd t h x b = otherEnd t h x c) :
    (flowSet {a, b, c} t h (fun f => sgn t x a * f a = sgn t x b * f b)).card =
      (flowSet {a, b, c} t h (fun f => sgn t x a * f a = sgn t x c * f c)).card ∧
    (flowSet {a, b, c} t h (fun f => sgn t x a * f a = sgn t x b * f b)).card =
      (flowSet {a, b, c} t h (fun f => sgn t x b * f b = sgn t x c * f c)).card := by
  have swap_card : ∀ (e₁ e₂ e₃ : E),
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ → ({a, b, c} : Finset E) = {e₁, e₂, e₃} →
      (flowSet {a, b, c} t h (fun f => sgn t x e₃ * f e₃ = sgn t x e₁ * f e₁)).card =
      (flowSet {a, b, c} t h (fun f => sgn t x e₃ * f e₃ = sgn t x e₂ * f e₂)).card := by
    intro e₁ e₂ e₃ h12 h13 h23 hperm
    refine Finset.card_bij (fun f _ => swapVal t x e₁ e₂ f) ?_ ?_ ?_
    · intro f hf
      rw [mem_flowSet] at hf ⊢
      refine ⟨swapVal_isFlow hab hac hbc hinc heq1 heq2 h12 h13 h23 hperm hf.1, ?_⟩
      have hs2 : sgn t x e₂ * swapVal t x e₁ e₂ f e₂ = sgn t x e₁ * f e₁ := by
        simp only [swapVal, Function.update_self]
        rw [← mul_assoc, sgn_mul_self, one_mul]
      have hs3 : swapVal t x e₁ e₂ f e₃ = f e₃ := by
        simp only [swapVal, Function.update_of_ne h23.symm, Function.update_of_ne h13.symm]
      rw [hs3, hs2]
      exact hf.2
    · intro f₁ _ f₂ _ hfeq
      have := congrArg (swapVal t x e₁ e₂) hfeq
      simpa [swapVal_involutive t x h12] using this
    · intro g hg
      rw [mem_flowSet] at hg
      refine ⟨swapVal t x e₁ e₂ g, ?_, swapVal_involutive t x h12 g⟩
      rw [mem_flowSet]
      refine ⟨swapVal_isFlow hab hac hbc hinc heq1 heq2 h12 h13 h23 hperm hg.1, ?_⟩
      have hs1 : sgn t x e₁ * swapVal t x e₁ e₂ g e₁ = sgn t x e₂ * g e₂ := by
        simp only [swapVal, Function.update_of_ne h12, Function.update_self]
        rw [← mul_assoc, sgn_mul_self, one_mul]
      have hs3 : swapVal t x e₁ e₂ g e₃ = g e₃ := by
        simp only [swapVal, Function.update_of_ne h23.symm, Function.update_of_ne h13.symm]
      rw [hs3, hs1]
      exact hg.2
  have h1 := swap_card b c a hbc hab.symm hac.symm (by ext e; simp [or_comm, or_left_comm])
  have h2 := swap_card a c b hac hab hbc.symm (by ext e; simp [or_comm])
  refine ⟨h1, ?_⟩
  have hsymm : (fun f : E → ZMod 5 => sgn t x a * f a = sgn t x b * f b) =
      (fun f : E → ZMod 5 => sgn t x b * f b = sgn t x a * f a) := by
    funext f; exact propext eq_comm
  rw [hsymm]
  exact h2

private lemma base_case_eq {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {t h : E → V} {x : V} {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinc : incEdges ({a, b, c} : Finset E) t h x = {a, b, c}) :
    (flowSet {a, b, c} t h (fun f => sgn t x a * f a = sgn t x b * f b)).card =
      (flowSet {a, b, c} t h (fun f => sgn t x a * f a = sgn t x c * f c)).card ∧
    (flowSet {a, b, c} t h (fun f => sgn t x a * f a = sgn t x b * f b)).card =
      (flowSet {a, b, c} t h (fun f => sgn t x b * f b = sgn t x c * f c)).card := by
  by_cases h1 : otherEnd t h x a = otherEnd t h x b ∧ otherEnd t h x b = otherEnd t h x c
  · exact base_case_theta_swap hab hac hbc hinc h1.1 h1.2
  · have hemp : ∀ P : (E → ZMod 5) → Prop, (flowSet {a, b, c} t h P).card = 0 := by
      intro P
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have hfl := (mem_flowSet.mp hf).1
      by_cases hab' : otherEnd t h x a = otherEnd t h x b
      · have hbc' : otherEnd t h x b ≠ otherEnd t h x c := fun h' => h1 ⟨hab', h'⟩
        have hac' : otherEnd t h x a ≠ otherEnd t h x c := by rwa [hab']
        exact flow_empty_of_isolated_endpoint hinc
          (e₀ := c) (e₁ := a) (e₂ := b) (by ext e; simp [or_comm, or_left_comm])
          hac.symm hbc.symm hab hac' hbc' hfl
      · by_cases hac' : otherEnd t h x a = otherEnd t h x c
        · have hcb' : otherEnd t h x c ≠ otherEnd t h x b := by rw [← hac']; exact hab'
          exact flow_empty_of_isolated_endpoint hinc
            (e₀ := b) (e₁ := a) (e₂ := c) (by ext e; simp [or_left_comm])
            hab.symm hbc hac hab' hcb' hfl
        · exact flow_empty_of_isolated_endpoint hinc
            (e₀ := a) (e₁ := b) (e₂ := c) rfl
            hab hac hbc (Ne.symm hab') (Ne.symm hac') hfl
    rw [hemp, hemp, hemp]
    exact ⟨rfl, rfl⟩

/- ### Inductive Step 1: Loop Edge `t e₀ = h e₀` -/

private lemma loop_card_mul {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {S : Finset E} {t h : E → V} {e₀ : E}
    (he₀ : e₀ ∈ S) (hloop : t e₀ = h e₀)
    {P : (E → ZMod 5) → Prop} (hP : ∀ f val, P (Function.update f e₀ val) ↔ P f) :
    (flowSet S t h P).card = 4 * (flowSet (S.erase e₀) t h P).card := by
  have hdiv_eq : ∀ f : E → ZMod 5, ∀ v : V, div S t h f v = div (S.erase e₀) t h f v := by
    intro f v
    unfold div
    rw [← Finset.add_sum_erase S _ he₀, hloop, sub_self, zero_add]
  have hdiv_upd : ∀ f : E → ZMod 5, ∀ val : ZMod 5, ∀ v : V,
      div (S.erase e₀) t h (Function.update f e₀ val) v = div (S.erase e₀) t h f v := by
    intro f val v
    unfold div
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    simp [Function.update_of_ne hne]
  let nz : Finset (ZMod 5) := Finset.univ.filter fun u : ZMod 5 => u ≠ 0
  have hnz : nz.card = 4 := by decide
  rw [← hnz, ← Finset.card_product]
  refine Finset.card_bij (fun f _ => (f e₀, Function.update f e₀ 0)) ?_ ?_ ?_
  · intro f hf
    rw [mem_flowSet] at hf
    obtain ⟨⟨h1, h2, h3⟩, hPf⟩ := hf
    rw [Finset.mem_product, mem_flowSet]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 e₀ he₀⟩, ⟨?_, ?_, ?_⟩, (hP f 0).mpr hPf⟩
    · intro e he
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      dsimp only
      rw [Function.update_of_ne hne]
      exact h1 e (Finset.mem_of_mem_erase he)
    · intro e he
      dsimp only
      by_cases heq : e = e₀
      · rw [heq]; simp
      · rw [Function.update_of_ne heq]
        exact h2 e (fun hS => he (Finset.mem_erase.mpr ⟨heq, hS⟩))
    · intro v
      rw [hdiv_upd, ← hdiv_eq]
      exact h3 v
  · intro f₁ _ f₂ _ hpair
    simp only [Prod.mk.injEq] at hpair
    funext e
    by_cases heq : e = e₀
    · rw [heq]; exact hpair.1
    · have := congrFun hpair.2 e
      simpa [Function.update_of_ne heq] using this
  · intro ⟨u, g⟩ hug
    rw [Finset.mem_product, mem_flowSet] at hug
    have hu : u ≠ 0 := (Finset.mem_filter.mp hug.1).2
    obtain ⟨⟨h1, h2, h3⟩, hPg⟩ := hug.2
    refine ⟨Function.update g e₀ u, ?_, ?_⟩
    · rw [mem_flowSet]
      refine ⟨⟨?_, ?_, ?_⟩, (hP g u).mpr hPg⟩
      · intro e he
        by_cases heq : e = e₀
        · rw [heq]; simpa using hu
        · rw [Function.update_of_ne heq]
          exact h1 e (Finset.mem_erase.mpr ⟨heq, he⟩)
      · intro e he
        have hne : e ≠ e₀ := fun h' => he (h' ▸ he₀)
        rw [Function.update_of_ne hne]
        exact h2 e (fun h' => he (Finset.mem_of_mem_erase h'))
      · intro v
        rw [hdiv_eq, hdiv_upd]
        exact h3 v
    · simp only [Prod.mk.injEq, Function.update_self, true_and]
      funext e
      by_cases heq : e = e₀
      · rw [heq]
        simp only [Function.update_self]
        exact (h2 e₀ (Finset.notMem_erase e₀ S)).symm
      · simp [Function.update_of_ne heq]

/- ### Inductive Step 2: Non-Loop Edge `t e₀ ≠ h e₀` (Deletion-Contraction) -/

private def cMap {V : Type} [DecidableEq V] (u w v : V) : V :=
  if v = w then u else v

private lemma div_contract_ne {V E : Type} [DecidableEq V] {S : Finset E} {t h : E → V}
    {u w : V} (f : E → ZMod 5) {v : V} (hvu : v ≠ u) (hvw : v ≠ w) :
    div S (cMap u w ∘ t) (cMap u w ∘ h) f v = div S t h f v := by
  unfold div cMap
  refine Finset.sum_congr rfl fun e _ => ?_
  have ht_iff : (if t e = w then u else t e) = v ↔ t e = v := by
    split_ifs with h1
    · exact ⟨fun h2 => (hvu h2.symm).elim, fun h2 => (hvw (h2.symm.trans h1)).elim⟩
    · rfl
  have hh_iff : (if h e = w then u else h e) = v ↔ h e = v := by
    split_ifs with h1
    · exact ⟨fun h2 => (hvu h2.symm).elim, fun h2 => (hvw (h2.symm.trans h1)).elim⟩
    · rfl
  simp only [Function.comp_apply, ht_iff, hh_iff]

private lemma div_contract_w {V E : Type} [DecidableEq V] {S : Finset E} {t h : E → V}
    {u w : V} (huw : u ≠ w) (f : E → ZMod 5) :
    div S (cMap u w ∘ t) (cMap u w ∘ h) f w = 0 := by
  unfold div cMap
  refine Finset.sum_eq_zero fun e _ => ?_
  have ht : (if t e = w then u else t e) ≠ w := by
    split_ifs with h1
    · exact huw
    · exact h1
  have hh : (if h e = w then u else h e) ≠ w := by
    split_ifs with h1
    · exact huw
    · exact h1
  simp [Function.comp_apply, ht, hh]

private lemma div_contract_u {V E : Type} [DecidableEq V] {S : Finset E} {t h : E → V}
    {u w : V} (huw : u ≠ w) (f : E → ZMod 5) :
    div S (cMap u w ∘ t) (cMap u w ∘ h) f u = div S t h f u + div S t h f w := by
  unfold div cMap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply]
  by_cases ht1 : t e = w <;> by_cases ht2 : t e = u <;>
    by_cases hh1 : h e = w <;> by_cases hh2 : h e = u
  all_goals first
    | exact (huw (ht2.symm.trans ht1)).elim
    | exact (huw (hh2.symm.trans hh1)).elim
    | (simp [ht1, ht2, hh1, hh2, huw, huw.symm]; try ring)

private lemma del_contract_card {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {S : Finset E} {t h : E → V} {e₀ : E}
    (he₀ : e₀ ∈ S) (hnl : t e₀ ≠ h e₀)
    {P : (E → ZMod 5) → Prop} (hP : ∀ f val, P (Function.update f e₀ val) ↔ P f) :
    (flowSet (S.erase e₀) (cMap (t e₀) (h e₀) ∘ t) (cMap (t e₀) (h e₀) ∘ h) P).card =
      (flowSet S t h P).card + (flowSet (S.erase e₀) t h P).card := by
  let u := t e₀
  let w := h e₀
  have huw : u ≠ w := hnl
  let S' := S.erase e₀
  let t' := cMap u w ∘ t
  let h' := cMap u w ∘ h
  let C := flowSet S' t' h' P
  let C0 := C.filter fun g => div S' t h g u = 0
  let C1 := C.filter fun g => div S' t h g u ≠ 0
  have hpart : C.card = C1.card + C0.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := fun g => div S' t h g u = 0)
    change C0.card + C1.card = C.card at hsplit
    omega
  change C.card = _
  rw [hpart]
  congr 1
  · refine Finset.card_bij (fun g _ => Function.update g e₀ (-div S' t h g u)) ?_ ?_ ?_
    · intro g hg
      have hg_f := Finset.mem_filter.mp hg
      have hgC := mem_flowSet.mp hg_f.1
      obtain ⟨⟨h1, h2, h3⟩, hPg⟩ := hgC
      have hdiv_ne : div S' t h g u ≠ 0 := hg_f.2
      have hdiv_upd : ∀ v : V, div S' t h (Function.update g e₀ (-div S' t h g u)) v =
          div S' t h g v := fun v => by
        unfold div
        refine Finset.sum_congr rfl fun e he => ?_
        simp [Function.update_of_ne (Finset.mem_erase.mp he).1]
      rw [mem_flowSet]
      refine ⟨⟨?_, ?_, ?_⟩, (hP g _).mpr hPg⟩
      · intro e he
        by_cases heq : e = e₀
        · rw [heq]; simp [hdiv_ne]
        · rw [Function.update_of_ne heq]
          exact h1 e (Finset.mem_erase.mpr ⟨heq, he⟩)
      · intro e he
        have hne : e ≠ e₀ := fun h' => he (h' ▸ he₀)
        rw [Function.update_of_ne hne]
        exact h2 e (fun h' => he (Finset.mem_of_mem_erase h'))
      · intro v
        unfold div
        rw [← Finset.add_sum_erase S _ he₀]
        change ((if u = v then Function.update g e₀ (-div S' t h g u) e₀ else 0) -
          (if w = v then Function.update g e₀ (-div S' t h g u) e₀ else 0)) +
          div S' t h (Function.update g e₀ (-div S' t h g u)) v = 0
        rw [Function.update_self, hdiv_upd]
        by_cases hvu : v = u
        · rw [hvu]
          simp [huw.symm]
        · by_cases hvw : v = w
          · rw [hvw]
            have hsum0 : div S' t h g u + div S' t h g w = 0 := by
              have h3u : div S' (cMap u w ∘ t) (cMap u w ∘ h) g u = 0 := h3 u
              rwa [div_contract_u huw g] at h3u
            simp only [huw, ↓reduceIte, zero_sub, neg_neg]
            exact hsum0
          · have hne0 : div S' t h g v = 0 := by
              have h3v : div S' (cMap u w ∘ t) (cMap u w ∘ h) g v = 0 := h3 v
              rwa [div_contract_ne g hvu hvw] at h3v
            simp [Ne.symm hvu, Ne.symm hvw, hne0]
    · intro g₁ hg₁ g₂ hg₂ heq
      have hg1_0 : g₁ e₀ = 0 :=
        (mem_flowSet.mp (Finset.mem_filter.mp hg₁).1).1.2.1 e₀ (Finset.notMem_erase e₀ S)
      have hg2_0 : g₂ e₀ = 0 :=
        (mem_flowSet.mp (Finset.mem_filter.mp hg₂).1).1.2.1 e₀ (Finset.notMem_erase e₀ S)
      funext e
      by_cases h1 : e = e₀
      · rw [h1]; exact hg1_0.trans hg2_0.symm
      · have := congrFun heq e
        simpa [Function.update_of_ne h1] using this
    · intro f hf
      rw [mem_flowSet] at hf
      obtain ⟨⟨h1, h2, h3⟩, hPf⟩ := hf
      let g := Function.update f e₀ 0
      have hdiv_g : ∀ v : V, div S' t h g v = div S' t h f v := fun v => by
        unfold div
        refine Finset.sum_congr rfl fun e he => ?_
        simp [g, Function.update_of_ne (Finset.mem_erase.mp he).1]
      have hdiv_f_split : ∀ v : V,
          ((if u = v then f e₀ else 0) - (if w = v then f e₀ else 0)) + div S' t h f v = 0 :=
        fun v => by
          have hv := h3 v
          unfold div at hv
          rw [← Finset.add_sum_erase S _ he₀] at hv
          exact hv
      have hdiv_u : div S' t h g u = -f e₀ := by
        rw [hdiv_g]
        have hu' := hdiv_f_split u
        simp only [↓reduceIte, huw.symm, sub_zero] at hu'
        exact eq_neg_of_add_eq_zero_right hu'
      have hdiv_w : div S' t h g w = f e₀ := by
        rw [hdiv_g]
        have hw' := hdiv_f_split w
        simp only [huw, ↓reduceIte, zero_sub] at hw'
        have : div S' t h f w - f e₀ = 0 := by
          calc div S' t h f w - f e₀ = -f e₀ + div S' t h f w := by ring
            _ = 0 := hw'
        exact sub_eq_zero.mp this
      refine ⟨g, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_flowSet.mpr ⟨⟨?_, ?_, ?_⟩, (hP f 0).mpr hPf⟩, ?_⟩
        · intro e he
          dsimp only [g]
          rw [Function.update_of_ne (Finset.mem_erase.mp he).1]
          exact h1 e (Finset.mem_of_mem_erase he)
        · intro e he
          dsimp only [g]
          by_cases heq : e = e₀
          · rw [heq]; simp
          · rw [Function.update_of_ne heq]
            exact h2 e (fun hS => he (Finset.mem_erase.mpr ⟨heq, hS⟩))
        · intro v
          change div S' (cMap u w ∘ t) (cMap u w ∘ h) g v = 0
          by_cases hvu : v = u
          · rw [hvu, div_contract_u huw g, hdiv_u, hdiv_w, neg_add_cancel]
          · by_cases hvw : v = w
            · rw [hvw]; exact div_contract_w huw g
            · rw [div_contract_ne g hvu hvw, hdiv_g]
              have hv' := hdiv_f_split v
              simpa [Ne.symm hvu, Ne.symm hvw] using hv'
        · rw [hdiv_u]
          exact neg_ne_zero.mpr (h1 e₀ he₀)
      · rw [hdiv_u, neg_neg]
        funext e
        by_cases heq : e = e₀
        · rw [heq]; simp
        · simp [g, Function.update_of_ne heq]
  · congr 1
    ext g
    simp only [C0, C, Finset.mem_filter, mem_flowSet]
    constructor
    · intro ⟨⟨⟨h1, h2, h3⟩, hPg⟩, hdiv_u⟩
      refine ⟨⟨h1, h2, fun v => ?_⟩, hPg⟩
      by_cases hvu : v = u
      · rw [hvu]; exact hdiv_u
      · by_cases hvw : v = w
        · rw [hvw]
          have h3u : div S' (cMap u w ∘ t) (cMap u w ∘ h) g u = 0 := h3 u
          rw [div_contract_u huw g, hdiv_u, zero_add] at h3u
          exact h3u
        · have h3v : div S' (cMap u w ∘ t) (cMap u w ∘ h) g v = 0 := h3 v
          rwa [div_contract_ne g hvu hvw] at h3v
    · intro ⟨⟨h1, h2, h3⟩, hPg⟩
      refine ⟨⟨⟨h1, h2, fun v => ?_⟩, hPg⟩, h3 u⟩
      change div S' (cMap u w ∘ t) (cMap u w ∘ h) g v = 0
      by_cases hvu : v = u
      · rw [hvu, div_contract_u huw g, h3 u, h3 w, add_zero]
      · by_cases hvw : v = w
        · rw [hvw]; exact div_contract_w huw g
        · rw [div_contract_ne g hvu hvw]
          exact h3 v

/- ### Main Deletion-Contraction Induction: `|C_c| = |C_b|` and `|C_c| = |C_a|` -/

private theorem card_proj_classes_eq {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (n : ℕ) :
    ∀ (S : Finset E) (t h : E → V) (x : V) (a b c : E),
      (S \ {a, b, c}).card = n →
      a ≠ b → a ≠ c → b ≠ c →
      incEdges S t h x = {a, b, c} →
      (flowSet S t h (fun f => sgn t x a * f a = sgn t x b * f b)).card =
        (flowSet S t h (fun f => sgn t x a * f a = sgn t x c * f c)).card ∧
      (flowSet S t h (fun f => sgn t x a * f a = sgn t x b * f b)).card =
        (flowSet S t h (fun f => sgn t x b * f b = sgn t x c * f c)).card := by
  induction n with
  | zero =>
    intro S t h x a b c hcard hab hac hbc hinc
    have hsub : ({a, b, c} : Finset E) ⊆ S := by
      rw [← hinc]; exact Finset.filter_subset _ S
    have hSeq : S = {a, b, c} := by
      have hemp : S \ {a, b, c} = ∅ := Finset.card_eq_zero.mp hcard
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hsub
    subst hSeq
    exact base_case_eq hab hac hbc hinc
  | succ n ih =>
    intro S t h x a b c hcard hab hac hbc hinc
    have hne : (S \ {a, b, c}).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀_diff⟩ := hne
    have he₀S : e₀ ∈ S := (Finset.mem_sdiff.mp he₀_diff).1
    have he₀_not : e₀ ∉ ({a, b, c} : Finset E) := (Finset.mem_sdiff.mp he₀_diff).2
    have hne_a : e₀ ≠ a := fun h' => he₀_not (by simp [h'])
    have hne_b : e₀ ≠ b := fun h' => he₀_not (by simp [h'])
    have hne_c : e₀ ≠ c := fun h' => he₀_not (by simp [h'])
    have hcard' : (S.erase e₀ \ {a, b, c}).card = n := by
      have heq : S.erase e₀ \ {a, b, c} = (S \ {a, b, c}).erase e₀ := by
        ext e; simp only [mem_sdiff, mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem he₀_diff, hcard]
      omega
    have hinc_erase : incEdges (S.erase e₀) t h x = {a, b, c} := by
      ext e
      simp only [incEdges, mem_filter, mem_erase]
      constructor
      · intro ⟨⟨_, heS⟩, hne'⟩
        rw [← hinc]
        exact Finset.mem_filter.mpr ⟨heS, hne'⟩
      · intro he3
        have hmem : e ∈ incEdges S t h x := by rw [hinc]; exact he3
        have hne0 : e ≠ e₀ := fun h' => he₀_not (h' ▸ he3)
        exact ⟨⟨hne0, (Finset.mem_filter.mp hmem).1⟩, (Finset.mem_filter.mp hmem).2⟩
    have hP_ab : ∀ (f : E → ZMod 5) (val : ZMod 5), (sgn t x a * Function.update f e₀ val a =
        sgn t x b * Function.update f e₀ val b) ↔ (sgn t x a * f a = sgn t x b * f b) := by
      intro f val; simp [Function.update_of_ne hne_a.symm, Function.update_of_ne hne_b.symm]
    have hP_ac : ∀ (f : E → ZMod 5) (val : ZMod 5), (sgn t x a * Function.update f e₀ val a =
        sgn t x c * Function.update f e₀ val c) ↔ (sgn t x a * f a = sgn t x c * f c) := by
      intro f val; simp [Function.update_of_ne hne_a.symm, Function.update_of_ne hne_c.symm]
    have hP_bc : ∀ (f : E → ZMod 5) (val : ZMod 5), (sgn t x b * Function.update f e₀ val b =
        sgn t x c * Function.update f e₀ val c) ↔ (sgn t x b * f b = sgn t x c * f c) := by
      intro f val; simp [Function.update_of_ne hne_b.symm, Function.update_of_ne hne_c.symm]
    by_cases hloop : t e₀ = h e₀
    · obtain ⟨ih1, ih2⟩ := ih (S.erase e₀) t h x a b c hcard' hab hac hbc hinc_erase
      rw [loop_card_mul he₀S hloop (P := fun f => sgn t x a * f a = sgn t x b * f b) hP_ab,
        loop_card_mul he₀S hloop (P := fun f => sgn t x a * f a = sgn t x c * f c) hP_ac,
        loop_card_mul he₀S hloop (P := fun f => sgn t x b * f b = sgn t x c * f c) hP_bc]
      exact ⟨by omega, by omega⟩
    · have he₀_iff : t e₀ = x ↔ h e₀ = x := by
        by_contra hne'
        have : e₀ ∈ incEdges S t h x := Finset.mem_filter.mpr ⟨he₀S, hne'⟩
        rw [hinc] at this
        exact he₀_not this
      have ht0_ne_x : t e₀ ≠ x := fun ht' => hloop (ht'.trans (he₀_iff.mp ht').symm)
      have hh0_ne_x : h e₀ ≠ x := fun hh' => ht0_ne_x (he₀_iff.mpr hh')
      let t' := cMap (t e₀) (h e₀) ∘ t
      let h' := cMap (t e₀) (h e₀) ∘ h
      have hcMap_x : ∀ v : V, cMap (t e₀) (h e₀) v = x ↔ v = x := by
        intro v; unfold cMap
        split_ifs with h1
        · exact ⟨fun h2 => (ht0_ne_x h2).elim, fun h2 => (hh0_ne_x (h1.symm.trans h2)).elim⟩
        · rfl
      have hsgn_eq : ∀ e : E, sgn t' x e = sgn t x e := by
        intro e; unfold sgn t'; simp only [Function.comp_apply, hcMap_x]
      have hinc_contract : incEdges (S.erase e₀) t' h' x = {a, b, c} := by
        rw [← hinc_erase]
        ext e
        simp only [incEdges, mem_filter, t', h', Function.comp_apply, hcMap_x]
      obtain ⟨ihd1, ihd2⟩ := ih (S.erase e₀) t h x a b c hcard' hab hac hbc hinc_erase
      obtain ⟨ihc1, ihc2⟩ := ih (S.erase e₀) t' h' x a b c hcard' hab hac hbc hinc_contract
      have hdc_ab := del_contract_card he₀S hloop
        (P := fun f => sgn t x a * f a = sgn t x b * f b) hP_ab
      have hdc_ac := del_contract_card he₀S hloop
        (P := fun f => sgn t x a * f a = sgn t x c * f c) hP_ac
      have hdc_bc := del_contract_card he₀S hloop
        (P := fun f => sgn t x b * f b = sgn t x c * f c) hP_bc
      have hEq_ab : (fun f : E → ZMod 5 => sgn t' x a * f a = sgn t' x b * f b) =
          (fun f : E → ZMod 5 => sgn t x a * f a = sgn t x b * f b) := by
        funext f; simp [hsgn_eq]
      have hEq_ac : (fun f : E → ZMod 5 => sgn t' x a * f a = sgn t' x c * f c) =
          (fun f : E → ZMod 5 => sgn t x a * f a = sgn t x c * f c) := by
        funext f; simp [hsgn_eq]
      have hEq_bc : (fun f : E → ZMod 5 => sgn t' x b * f b = sgn t' x c * f c) =
          (fun f : E → ZMod 5 => sgn t x b * f b = sgn t x c * f c) := by
        funext f; simp [hsgn_eq]
      rw [hEq_ab, hEq_ac] at ihc1
      rw [hEq_ab, hEq_bc] at ihc2
      dsimp only [t', h'] at ihc1 ihc2
      exact ⟨by omega, by omega⟩

private theorem five_flow_local_flexibility
    (V E : Type) [Fintype E] [DecidableEq V]
    (t h : E → V)
    (hgood : ∃ f : E → ZMod 5, (∀ e, f e ≠ 0) ∧ ∀ x : V,
      (∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))) = 0)
    (x : V)
    (hdeg : (univ.filter fun e => ¬(t e ∈ ({x} : Finset V) ↔ h e ∈ ({x} : Finset V))).card = 3)
    (a b : E)
    (ha : a ∈ univ.filter fun e => ¬(t e ∈ ({x} : Finset V) ↔ h e ∈ ({x} : Finset V)))
    (hb : b ∈ univ.filter fun e => ¬(t e ∈ ({x} : Finset V) ↔ h e ∈ ({x} : Finset V)))
    (hab : a ≠ b) :
    ∃ f g : E → ZMod 5,
      ((∀ e, f e ≠ 0) ∧ ∀ v : V,
        (∑ e, ((if t e = v then f e else 0) - (if h e = v then f e else 0))) = 0) ∧
      ((∀ e, g e ≠ 0) ∧ ∀ v : V,
        (∑ e, ((if t e = v then g e else 0) - (if h e = v then g e else 0))) = 0) ∧
      f a * g b ≠ g a * f b := by
  classical
  have hinc_eq : incEdges (univ : Finset E) t h x =
      univ.filter fun e => ¬(t e ∈ ({x} : Finset V) ↔ h e ∈ ({x} : Finset V)) := by
    ext e; simp [incEdges]
  have hcard3 : (incEdges (univ : Finset E) t h x).card = 3 := by rwa [hinc_eq]
  have ha' : a ∈ incEdges (univ : Finset E) t h x := by rwa [hinc_eq]
  have hb' : b ∈ incEdges (univ : Finset E) t h x := by rwa [hinc_eq]
  have hsub2 : ({a, b} : Finset E) ⊆ incEdges (univ : Finset E) t h x := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hcard_sdiff : (incEdges (univ : Finset E) t h x \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub2, hcard3, Finset.card_pair hab]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hc_mem : c ∈ incEdges (univ : Finset E) t h x \ {a, b} := by rw [hc_eq]; simp
  have hc' : c ∈ incEdges (univ : Finset E) t h x := (Finset.mem_sdiff.mp hc_mem).1
  have hnot_ab : c ∉ ({a, b} : Finset E) := (Finset.mem_sdiff.mp hc_mem).2
  have hac : a ≠ c := fun h' => hnot_ab (by simp [h'])
  have hbc : b ≠ c := fun h' => hnot_ab (by simp [h'])
  have hinc3 : incEdges (univ : Finset E) t h x = {a, b, c} := by
    ext e
    by_cases heab : e ∈ ({a, b} : Finset E)
    · simp only [mem_insert, mem_singleton] at heab ⊢
      rcases heab with rfl | rfl
      · exact ⟨fun _ => Or.inl rfl, fun _ => ha'⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hb'⟩
    · constructor
      · intro he
        have : e ∈ incEdges (univ : Finset E) t h x \ {a, b} := Finset.mem_sdiff.mpr ⟨he, heab⟩
        rw [hc_eq, Finset.mem_singleton] at this
        simp [this]
      · intro he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ha'
        · exact hb'
        · exact hc'
  obtain ⟨heq1, heq2⟩ := card_proj_classes_eq ((univ : Finset E) \ {a, b, c}).card
    univ t h x a b c rfl hab hac hbc hinc3
  obtain ⟨f₀, hf₀_nz, hf₀_div⟩ := hgood
  have hf₀_flow : IsFlow (univ : Finset E) t h f₀ :=
    ⟨fun e _ => hf₀_nz e, fun e he => (he (Finset.mem_univ e)).elim, hf₀_div⟩
  have hsum0 : sgn t x a * f₀ a + sgn t x b * f₀ b + sgn t x c * f₀ c = 0 := by
    have := hf₀_div x
    rwa [← div_at_x_of_inc3 hab hac hbc hinc3 f₀]
  have hpos_one :
      0 < (flowSet univ t h (fun f => sgn t x a * f a = sgn t x b * f b)).card ∨
      0 < (flowSet univ t h (fun f => sgn t x a * f a = sgn t x c * f c)).card ∨
      0 < (flowSet univ t h (fun f => sgn t x b * f b = sgn t x c * f c)).card := by
    rcases zmod5_sum_three_eq_zero
      (zmod5_mul_ne_zero (sgn_ne_zero t x a) (hf₀_nz a))
      (zmod5_mul_ne_zero (sgn_ne_zero t x b) (hf₀_nz b))
      (zmod5_mul_ne_zero (sgn_ne_zero t x c) (hf₀_nz c)) hsum0 with h1 | h2 | h3
    · exact Or.inl (Finset.card_pos.mpr ⟨f₀, mem_flowSet.mpr ⟨hf₀_flow, h1⟩⟩)
    · exact Or.inr (Or.inl (Finset.card_pos.mpr ⟨f₀, mem_flowSet.mpr ⟨hf₀_flow, h2⟩⟩))
    · exact Or.inr (Or.inr (Finset.card_pos.mpr ⟨f₀, mem_flowSet.mpr ⟨hf₀_flow, h3⟩⟩))
  have hpos_ab : 0 < (flowSet univ t h (fun f => sgn t x a * f a = sgn t x b * f b)).card := by
    omega
  have hpos_ac : 0 < (flowSet univ t h (fun f => sgn t x a * f a = sgn t x c * f c)).card := by
    omega
  obtain ⟨f, hf_mem⟩ := Finset.card_pos.mp hpos_ab
  obtain ⟨g, hg_mem⟩ := Finset.card_pos.mp hpos_ac
  obtain ⟨⟨hf_nz, _, hf_div⟩, hf_eq⟩ := mem_flowSet.mp hf_mem
  obtain ⟨⟨hg_nz, _, hg_div⟩, hg_eq⟩ := mem_flowSet.mp hg_mem
  refine ⟨f, g, ⟨fun e => hf_nz e (Finset.mem_univ e), hf_div⟩,
    ⟨fun e => hg_nz e (Finset.mem_univ e), hg_div⟩, ?_⟩
  intro hbad
  have hsum_g : sgn t x a * g a + sgn t x b * g b + sgn t x c * g c = 0 := by
    have := hg_div x
    rwa [← div_at_x_of_inc3 hab hac hbc hinc3 g]
  have hgb_eq : sgn t x b * g b = 3 * (sgn t x a * g a) := by
    rw [← hg_eq] at hsum_g
    have h2 : (2 : ZMod 5) * (sgn t x a * g a) + sgn t x b * g b = 0 := by
      calc (2 : ZMod 5) * (sgn t x a * g a) + sgn t x b * g b
          = sgn t x a * g a + sgn t x b * g b + sgn t x a * g a := by ring
        _ = 0 := hsum_g
    have h3 : sgn t x b * g b = -(2 : ZMod 5) * (sgn t x a * g a) := by
      calc sgn t x b * g b
          = ((2 : ZMod 5) * (sgn t x a * g a) + sgn t x b * g b) -
              (2 : ZMod 5) * (sgn t x a * g a) := by ring
        _ = 0 - (2 : ZMod 5) * (sgn t x a * g a) := by rw [h2]
        _ = -(2 : ZMod 5) * (sgn t x a * g a) := by ring
    simpa [show (-(2 : ZMod 5)) = 3 by decide] using h3
  have hmul_eq : (sgn t x a * f a) * (sgn t x b * g b) = (sgn t x a * g a) * (sgn t x b * f b) := by
    calc (sgn t x a * f a) * (sgn t x b * g b)
        = (sgn t x a * sgn t x b) * (f a * g b) := by ring
      _ = (sgn t x a * sgn t x b) * (g a * f b) := by rw [hbad]
      _ = (sgn t x a * g a) * (sgn t x b * f b) := by ring
  rw [hgb_eq, ← hf_eq] at hmul_eq
  have hdiff : ((3 : ZMod 5) - 1) * ((sgn t x a * f a) * (sgn t x a * g a)) = 0 := by
    calc ((3 : ZMod 5) - 1) * ((sgn t x a * f a) * (sgn t x a * g a))
        = (sgn t x a * f a) * (3 * (sgn t x a * g a)) -
            (sgn t x a * g a) * (sgn t x a * f a) := by ring
      _ = 0 := sub_eq_zero.mpr hmul_eq
  have hne2 : ((3 : ZMod 5) - 1) ≠ 0 := by decide
  have hne_fg : (sgn t x a * f a) * (sgn t x a * g a) ≠ 0 :=
    zmod5_mul_ne_zero
      (zmod5_mul_ne_zero (sgn_ne_zero t x a) (hf_nz a (Finset.mem_univ a)))
      (zmod5_mul_ne_zero (sgn_ne_zero t x a) (hg_nz a (Finset.mem_univ a)))
  exact zmod5_mul_ne_zero hne2 hne_fg hdiff

end FiveFlowH1Aux

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R1_H1_R1_H2_R1.H1 :=
  fun V E _ _ _ _ t h _ _ hgood _ x hdeg a b ha hb hab =>
    FiveFlowH1Aux.five_flow_local_flexibility V E t h hgood x hdeg a b ha hb hab
