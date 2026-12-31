import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.CauchyIntegral

-- Credit: @William7743

/-!
# Finite four-point transport from a holomorphic boundary matching

A finite walk in the unit disc follows the linear Taylor coefficient of
the chart. Squared discrepancies have mean increase of order r^3, since
the quadratic terms have opposite signs on the two coordinate axes.
The mean loss of 1 - |z|^2 is r^2. The same reserve covers fourth powers
of the steps and branches that stop far from a boundary match. Finite
depth is enforced by a decaying coefficient of the radial reserve.
All tests on the resulting finite set are handled by exact telescoping.
-/

open Finset Metric
open scoped BigOperators Real NNReal

namespace RouteEightTransport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def stencil (u h : E) (f : E → ℝ) : ℝ :=
  f (u+h) + f (u-h) + f (u+Complex.I • h) + f (u-Complex.I • h) - 4*f u

def Osc (ε : ℝ) (A : Set E) (f : E → ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ‖a-b‖ ≤ ε → |f a - f b| ≤ 1

def Moves (ε : ℝ) (L : (E → ℝ) → ℝ) (e c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u h : I → E) (q : I → ℝ),
    (∀ j, 0 ≤ q j ∧ ‖u j‖ ≤ 3 ∧ ‖h j‖ ≤ 1/2) ∧
    (∑ j, q j * ‖h j‖^4) ≤ c ∧
    ∀ f : E → ℝ, Osc ε (Set.range u) f →
      |L f - ∑ j, q j * stencil (u j) (h j) f| ≤ e

variable {ε e c e' c' : ℝ} {L L' : (E → ℝ) → ℝ}

lemma Moves.adjust (a : Moves ε L e c) (he : e ≤ e') (hc : c ≤ c')
    (hl : ∀ f, L' f = L f) : Moves ε L' e' c' := by
  obtain ⟨I, inst, u, h, q, p, C, A⟩ := a
  exact ⟨I,inst,u,h,q,p,C.trans hc,fun f hf => by rw [hl]; exact (A f hf).trans he⟩

lemma Moves.mix {S : Type} [Fintype S] {l : S → (E → ℝ) → ℝ} {r b : S → ℝ}
    (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, Moves ε (l i) (r i) (b i)) :
    Moves ε (fun f => ∑ i, w i*l i f) (∑ i, w i*r i) (∑ i, w i*b i) := by
  classical
  unfold Moves at hm
  choose I t u h q p C A using hm
  let _ : ∀ i, Fintype (I i) := t
  refine ⟨Σ i, I i, inferInstance, fun j => u j.1 j.2, fun j => h j.1 j.2,
    fun j => w j.1 * q j.1 j.2, ?_, ?_, ?_⟩
  · intro j
    exact ⟨mul_nonneg (hw j.1) (p j.1 j.2).1, (p j.1 j.2).2⟩
  · rw [Fintype.sum_sigma]
    refine sum_le_sum fun i _ => ?_
    simpa only [Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (C i) (hw i)
  · intro f hf
    rw [Fintype.sum_sigma, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hi : Osc ε (Set.range (u i)) f := by
      intro x hx y hy hxy
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact hf _ ⟨⟨i,a⟩,rfl⟩ _ ⟨⟨i,b⟩,rfl⟩ hxy
    have hle := mul_le_mul_of_nonneg_left (A i f hi) (hw i)
    rw [← abs_of_nonneg (hw i), ← abs_mul, mul_sub] at hle
    simpa only [Finset.mul_sum,mul_assoc,abs_of_nonneg (hw i)] using hle

lemma Moves.plus (a : Moves ε L e c) (b : Moves ε L' e' c') :
    Moves ε (fun f => L f + L' f) (e+e') (c+c') := by
  let l : Bool → (E → ℝ) → ℝ := fun i => if i then L' else L
  let r : Bool → ℝ := fun i => if i then e' else e
  let B : Bool → ℝ := fun i => if i then c' else c
  have p : ∀ i, Moves ε (l i) (r i) (B i) := by
    rintro (_|_)
    · exact a
    · exact b
  have t := Moves.mix (fun _ => 1) (fun _ => zero_le_one) p
  simpa [Fintype.sum_bool,l,r,B,add_comm] using t

lemma Moves.scale (a : Moves ε L e c) (w : ℝ) (hw : 0 ≤ w) :
    Moves ε (fun f => w * L f) (w*e) (w*c) := by
  have t := Moves.mix (l := fun _ : Unit => L) (r := fun _ => e) (b := fun _ => c)
    (fun _ => w) (fun _ => hw) (fun _ => a)
  simpa using t

lemma Moves.one (u h : E) (hu : ‖u‖ ≤ 3) (hh : ‖h‖ ≤ 1/2) :
    Moves ε (fun f => stencil u h f / 4) 0 (‖h‖^4 / 4) := by
  refine ⟨Unit, inferInstance, fun _ => u, fun _ => h, fun _ => 1/4,
    fun _ => ⟨by norm_num, hu, hh⟩, ?_, ?_⟩
  · simp only [Fintype.sum_unique]
    exact le_of_eq (by ring)
  · intro f _
    simp only [Fintype.sum_unique]
    rw [show stencil u h f / 4 - 1 / 4 * stencil u h f = 0 by ring, abs_zero]

lemma Moves.pair (u v : E) (hu : ‖u‖ ≤ 3) (hv : ‖v‖ ≤ 3) (h : ‖u-v‖ ≤ ε) :
    Moves ε (fun f => f u - f v) 1 0 := by
  let x : Bool → E := fun i => if i then u else v
  refine ⟨Bool, inferInstance, x, fun _ => 0, fun _ => 0, ?_, by simp, ?_⟩
  · rintro (_|_) <;> simp [x,hu,hv]
  · intro f hf
    simpa using hf u ⟨true,rfl⟩ v ⟨false,rfl⟩ h

end RouteEightTransport

namespace RouteEightTransport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
variable {ε : ℝ}

lemma Moves.bridge (n : ℕ) (u v : E) (hu : ‖u‖ ≤ 3) (hv : ‖v‖ ≤ 3)
    (h : ‖u-v‖ ≤ n*ε) : Moves ε (fun f => f u - f v) n 0 := by
  induction n generalizing u with
  | zero =>
    have e : u=v := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
    subst v
    exact ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun _ => 0,
      fun i => i.elim, by simp, fun f _ => by simp⟩
  | succ n ih =>
    push_cast at h ⊢
    let t : ℝ := 1 / (n+1:ℝ)
    have ht : 0 ≤ t := by unfold t; positivity
    have u₀ : 0 ≤ 1-t := by
      exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr (by simp))
    have et : t * (n+1:ℝ) = 1 := div_mul_cancel₀ _ (by positivity)
    let z : E := (1-t) • u + t • v
    have hz : ‖z‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg u₀, Real.norm_of_nonneg ht]
      nlinarith [mul_le_mul_of_nonneg_left hu u₀,mul_le_mul_of_nonneg_left hv ht]
    have near : ‖u-z‖ ≤ ε := by
      have eqn : u-z = t • (u-v) := by
        unfold z
        rw [sub_smul,one_smul,smul_sub]
        abel
      rw [eqn,norm_smul,Real.norm_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left h ht).trans (by rw [← mul_assoc,et,one_mul])
    have far : ‖z-v‖ ≤ (n:ℝ)*ε := by
      have eqn : z-v = (1-t) • (u-v) := by
        unfold z
        rw [smul_sub,sub_smul (1:ℝ) t v,one_smul]
        abel
      rw [eqn,norm_smul,Real.norm_of_nonneg u₀]
      refine (mul_le_mul_of_nonneg_left h u₀).trans ?_
      rw [← mul_assoc,sub_mul,et,one_mul,add_sub_cancel_right]
    exact ((Moves.pair u z hu hz near).plus (ih z hz far)).adjust
      (by linarith) (by norm_num) (fun f => by ring)

omit [NormedSpace ℝ E] in
lemma Moves.finish {L : (E → ℝ) → ℝ} (a : Moves ε L 1 ε) (x : E) {n : ℕ}
    (v : Fin n → E) :
    ∃ (m : ℕ) (u h : Fin m → E) (q : Fin m → ℝ),
      (∀ j, 0 ≤ q j ∧ ‖u j‖ ≤ 3 ∧ ‖h j‖ ≤ 1/2) ∧
      (∑ j, q j * ‖h j‖^4) ≤ ε ∧
      let A := {x} ∪ Set.range v ∪ Set.range u ∪ Set.range (u+h) ∪ Set.range (u-h) ∪
        Set.range (u+Complex.I • h) ∪ Set.range (u-Complex.I • h)
      ∀ f : E → ℝ, (∀ a ∈ A, ∀ b ∈ A, ‖a‖ ≤ 4 → ‖b‖ ≤ 4 → ‖a-b‖ ≤ ε →
        |f a - f b| ≤ 1) →
        |L f - ∑ j, q j * stencil (u j) (h j) f| ≤ 1 := by
  obtain ⟨I,inst,u,h,q,p,c,l⟩ := a
  let e := (Fintype.equivFin I).symm
  refine ⟨_, u ∘ e, h ∘ e, q ∘ e, fun j => p (e j), ?_, ?_⟩
  · exact (e.sum_comp (fun j => q j * ‖h j‖ ^ 4)).trans_le c
  · intro A f hf
    have mem (i : I) : u i ∈ A := by
      have h₁ : u i ∈ Set.range (u ∘ e) := ⟨e.symm i,by simp⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h₁))))
    have hf' : Osc ε (Set.range u) f := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact hf _ (mem i) _ (mem j) ((p i).2.1.trans (by norm_num)) ((p j).2.1.trans (by norm_num))
    have t := l f hf'
    rw [← e.sum_comp (fun j => q j * stencil (u j) (h j) f)] at t
    exact t

end RouteEightTransport

namespace RouteEightTransport

noncomputable def axis : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

noncomputable def avg (a : Fin 4 → ℝ) : ℝ := ∑ j, (1/4:ℝ)*a j

lemma axis_norm (j : Fin 4) : ‖axis j‖ = 1 := by
  fin_cases j <;> simp [axis]

lemma avg_apply (a : Fin 4 → ℝ) :
    avg a = (a 0 + a 1 + a 2 + a 3) / 4 := by
  simp [avg,Fin.sum_univ_succ]
  ring

lemma avg_const (r : ℝ) : avg (fun _ => r) = r := by
  rw [avg_apply]
  ring

lemma avg_add (a b : Fin 4 → ℝ) :
    avg (fun i => a i + b i) = avg a + avg b := by
  simp only [avg_apply]
  ring

lemma avg_sub (a b : Fin 4 → ℝ) :
    avg (fun i => a i - b i) = avg a - avg b := by
  simp only [avg_apply]
  ring

lemma avg_mul (s : ℝ) (a : Fin 4 → ℝ) :
    avg (fun i => s * a i) = s * avg a := by
  simp only [avg_apply]
  ring

lemma avg_sum {A : Type} [Fintype A] (f : Fin 4 → A → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]

lemma avg_mono {a b : Fin 4 → ℝ} (h : ∀ j, a j ≤ b j) : avg a ≤ avg b :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (by norm_num)

lemma avg_nonneg {a : Fin 4 → ℝ} (h : ∀ j, 0 ≤ a j) : 0 ≤ avg a :=
  (avg_const 0).symm.trans_le (avg_mono h)

lemma avg_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x h : E) (f : E → ℝ) :
    avg (fun j => f (x + axis j • h)) = f x + stencil x h f / 4 := by
  rw [avg_apply]
  simp [stencil,axis,sub_eq_add_neg]
  ring

lemma avg_radius (x h : ℂ) :
    avg (fun j => ‖x + axis j * h‖ ^ 2) = ‖x‖^2 + ‖h‖^2 := by
  have p := parallelogram_law_with_norm ℂ x h
  have q := parallelogram_law_with_norm ℂ x (Complex.I*h)
  rw [norm_mul, Complex.norm_I, one_mul] at q
  rw [avg_apply]
  simp [axis, ← sub_eq_add_neg]
  linarith

lemma avg_double (x h : ℂ) :
    avg (fun j => ‖x - (axis j)^2 * h‖ ^ 2) = ‖x‖^2 + ‖h‖^2 := by
  have p := parallelogram_law_with_norm ℂ x h
  rw [avg_apply]
  simp [axis,Complex.I_sq,sub_eq_add_neg] at p ⊢
  linarith

lemma avg_mul_right (a : Fin 4 → ℝ) (s : ℝ) :
    avg (fun i => a i * s) = avg a * s := by
  simp only [avg_apply]
  ring

lemma Moves.average {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Fin 4 → (E → ℝ) → ℝ} {ε : ℝ} {r b : Fin 4 → ℝ}
    (hm : ∀ i, Moves ε (l i) (r i) (b i)) :
    Moves ε (fun f => avg fun i => l i f) (avg r) (avg b) :=
  Moves.mix _ (fun _ => by norm_num) hm

end RouteEightTransport

namespace RouteEightTransport

abbrev Mat (N : ℕ) := Fin N → Fin N → ℝ
abbrev Grid (N M n : ℕ) := Fin N × Fin M × Fin (n+1)
abbrev State (N M n : ℕ) := Grid N M n → ℂ
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ

structure Table (N M n : ℕ) where
  ε : ℝ
  B : ℝ
  δ : ℝ
  x : Fin N → Vec n
  v : Fin N → Fin N → Vec n
  ok : Fin N → Fin N → Prop
  g : Mat N
  w : Fin N → Fin M → ℝ
  epspos : 0 < ε
  price : 0 ≤ B
  dpos : 0 < δ
  reflexive : ∀ i, ok i i
  fixed : ∀ i, v i i = x i
  gpos : ∀ i j, 0 ≤ g i j
  load : ∀ j, (∑ i, g i j) ≤ 1
  wpos : ∀ i a, 0 ≤ w i a
  prob : ∀ i, (∑ a, w i a) = 1

variable {N M n : ℕ} (T : Table N M n)

def row (Z : State N M n) (i : Fin N) (a : Fin M) : Vec n := fun l => Z (i,a,l)

def Table.Legal (W : Mat N) : Prop :=
  ∀ i, (∑ j, W i j) = 1 ∧ ∀ j, 0 ≤ W i j ∧ (W i j ≠ 0 → T.ok i j)

noncomputable def Table.cost (W : Mat N) : ℝ :=
  T.B * ∑ i, ∑ j, W i j * T.g i j

noncomputable def Table.charge (W : Mat N) (i : Fin N) (f : Vec n → ℝ) : ℝ :=
  ∑ j, W i j * f (T.v i j)

noncomputable def Table.center (Z : State N M n) (i : Fin N) (f : Vec n → ℝ) : ℝ :=
  ∑ a, T.w i a * f (row Z i a)

def Table.Game (Z : State N M n) (t : ℝ) : Prop :=
  ∃ W : Mat N, T.Legal W ∧ T.cost W ≤ T.δ/2+t ∧
    ∀ i, Moves T.ε (fun f => T.charge W i f - T.center Z i f) (1+t) t

def diagM (N : ℕ) : Mat N := fun i j => if i=j then 1 else 0

lemma Table.legal_diag : T.Legal (diagM N) := by
  intro i
  refine ⟨by simp [diagM], ?_⟩
  intro j
  by_cases e : i=j
  · subst j
    simp [diagM, T.reflexive]
  · simp [diagM,e]

lemma Table.charge_diag (i : Fin N) (f : Vec n → ℝ) :
    T.charge (diagM N) i f = f (T.x i) := by
  simp [Table.charge,diagM,T.fixed]

lemma Table.cost_diag : T.cost (diagM N) ≤ T.B * N := by
  unfold Table.cost
  refine mul_le_mul_of_nonneg_left ?_ T.price
  have h (i : Fin N) : T.g i i ≤ 1 :=
    (single_le_sum (f := fun j => T.g j i) (fun j _ => T.gpos j i) (mem_univ i)).trans (T.load i)
  simpa [diagM] using (show (∑ i, T.g i i) ≤ ∑ _i : Fin N, (1:ℝ) from
    sum_le_sum fun i _ => h i)

lemma row_norm (Z : State N M n) (i : Fin N) (a : Fin M) : ‖row Z i a‖ ≤ ‖Z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).mpr fun l => norm_le_pi_norm Z (i,a,l)

lemma Table.mixLegal {S : Type} [Fintype S] {W : S → Mat N} (h : ∀ j, T.Legal (W j))
    (w : S → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : (∑ a, w a) = 1) :
    T.Legal (fun i j => ∑ a, w a * W a i j) := by
  intro i
  constructor
  · rw [sum_comm]
    simpa only [← Finset.mul_sum,fun a => (h a i).1,mul_one] using
      (show (∑ a, w a * (∑ j, W a i j)) = 1 from by simp only [fun a => (h a i).1,mul_one,hw1])
  · intro j
    refine ⟨sum_nonneg (fun a _ => mul_nonneg (hw a) ((h a i).2 j).1),?_⟩
    intro h1
    by_contra h2
    apply h1
    refine sum_eq_zero (fun a _ => ?_)
    exact mul_eq_zero_of_right _ (by by_contra hn; exact h2 (((h a i).2 j).2 hn))

end RouteEightTransport

namespace RouteEightTransport

variable {N M n : ℕ} (T : Table N M n)

noncomputable def Table.selected (d : Fin N → Fin M → Fin N) : Mat N :=
  fun i j => ∑ a, T.w i a * (if d i a = j then 1 else 0)

lemma Table.selected_sum (d : Fin N → Fin M → Fin N) (i : Fin N) (p : Fin N → ℝ) :
    ∑ j, T.selected d i j * p j = ∑ a, T.w i a * p (d i a) := by
  simp only [Table.selected,Finset.sum_mul]
  rw [sum_comm]
  simp

lemma Table.selected_legal (d : Fin N → Fin M → Fin N)
    (ho : ∀ i a, T.ok i (d i a)) : T.Legal (T.selected d) := by
  intro i
  constructor
  · simpa [T.prob] using T.selected_sum d i (fun _ => 1)
  · intro j
    constructor
    · unfold Table.selected
      exact sum_nonneg (fun a _ => mul_nonneg (T.wpos i a) (by split <;> norm_num))
    · intro hn
      by_contra hf
      apply hn
      refine sum_eq_zero fun a _ => ?_
      have e : d i a ≠ j := by rintro rfl; exact hf (ho i a)
      simp [e]

lemma Table.terminal {Z : State N M n} {t : ℝ} (ht : 0 ≤ t) (hz : ‖Z‖ ≤ 3)
    (d : Fin N → Fin M → Fin N)
    (bill : T.B * (∑ i, ∑ a, T.w i a*T.g i (d i a)) ≤ T.δ/2)
    (good : ∀ i a, T.ok i (d i a) ∧ ‖T.v i (d i a)‖ ≤ 3 ∧
       ‖T.v i (d i a) - row Z i a‖ ≤ T.ε) : T.Game Z t := by
  refine ⟨T.selected d,T.selected_legal d (fun i a => (good i a).1),?_,?_⟩
  · unfold Table.cost
    simp_rw [T.selected_sum]
    linarith
  · intro i
    have h (a : Fin M) : Moves T.ε
        (fun f => f (T.v i (d i a)) - f (row Z i a)) 1 0 :=
      Moves.pair _ _ (good i a).2.1 ((row_norm Z i a).trans hz) (good i a).2.2
    refine (Moves.mix (T.w i) (T.wpos i) h).adjust ?_ ?_ ?_
    · simp [T.prob,ht]
    · simpa using ht
    · intro f
      unfold Table.charge Table.center
      rw [T.selected_sum d i (fun j => f (T.v i j))]
      simp only [mul_sub,sum_sub_distrib]

lemma Table.fallback {Z : State N M n} {t : ℝ} {J : ℕ} (ht : 0 ≤ t) (hz : ‖Z‖ ≤ 3)
    (hx : ∀ i, ‖T.x i‖ ≤ 3) (hj : 6 ≤ (J:ℝ) * T.ε)
    (hp : T.B * N ≤ t) (hs : (J:ℝ) ≤ t) : T.Game Z t := by
  refine ⟨diagM N,T.legal_diag,T.cost_diag.trans (by linarith [T.dpos]),?_⟩
  intro i
  have h (a : Fin M) : Moves T.ε (fun f => f (T.x i) - f (row Z i a)) J 0 := by
    refine Moves.bridge _ _ _ (hx i) ((row_norm Z i a).trans hz) ?_
    exact (norm_sub_le _ _).trans ((add_le_add (hx i) ((row_norm Z i a).trans hz)).trans
      (by linarith))
  refine (Moves.mix (T.w i) (T.wpos i) h).adjust ?_ ?_ ?_
  · rw [← Finset.sum_mul, T.prob, one_mul]; linarith
  · simpa using ht
  · intro f
    rw [T.charge_diag]
    simp only [Table.center,mul_sub,sum_sub_distrib,← Finset.sum_mul,T.prob,one_mul]

end RouteEightTransport

namespace RouteEightTransport

variable {N M n : ℕ} (T : Table N M n)

lemma Table.mixcost {S : Type} [Fintype S] (W : S → Mat N) (w : S → ℝ) :
    T.cost (fun i j => ∑ a, w a * W a i j) = ∑ a, w a * T.cost (W a) := by
  unfold Table.cost
  simp only [Finset.sum_mul,mul_assoc]
  have h (a : S) : w a * (T.B * ∑ i, ∑ j, W a i j * T.g i j) =
      T.B * ∑ i, ∑ j, w a * (W a i j * T.g i j) := by
    rw [mul_left_comm]
    simp only [Finset.mul_sum]
  simp_rw [h]
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_comm (f := fun a i => ∑ j, w a * (W a i j * T.g i j))]
  exact sum_congr rfl fun i _ => sum_comm

lemma Table.mixcharge {S : Type} [Fintype S] (W : S → Mat N) (w : S → ℝ)
    (i : Fin N) (f : Vec n → ℝ) :
    T.charge (fun i j => ∑ a, w a * W a i j) i f = ∑ a, w a * T.charge (W a) i f := by
  unfold Table.charge
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact sum_comm

noncomputable def step (Z H : State N M n) (j : Fin 4) : State N M n := Z + axis j • H

lemma Table.stepcenter (Z H : State N M n) (i : Fin N) (f : Vec n → ℝ) :
    avg (fun j => T.center (step Z H j) i f) = T.center Z i f +
       ∑ a, T.w i a * (stencil (row Z i a) (row H i a) f / 4) := by
  unfold Table.center
  rw [avg_sum,← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  rw [avg_mul]
  change T.w i a * avg (fun j => f (row Z i a + axis j • row H i a)) = _
  rw [avg_step, mul_add]

lemma Table.advance {Z H : State N M n} {t : ℝ} {r : Fin 4 → ℝ}
    (hz : ‖Z‖ ≤ 3) (hh : ‖H‖ ≤ 1/2)
    (hr : avg r + ‖H‖^4 / 4 ≤ t) (g : ∀ j, T.Game (step Z H j) (r j)) :
    T.Game Z t := by
  classical
  unfold Table.Game at g
  choose W hw bill move using g
  let V : Mat N := fun i j => avg (fun a => W a i j)
  have low : avg r ≤ t := by linarith [show 0 ≤ ‖H‖^4 by positivity]
  refine ⟨V, T.mixLegal hw (fun _ => 1/4) (fun _ => by norm_num) (by simp), ?_, ?_⟩
  · have h : T.cost V = avg (fun a => T.cost (W a)) :=
      T.mixcost W (fun _ => 1/4)
    rw [h]
    refine (avg_mono bill).trans ?_
    rw [avg_add,avg_const]
    linarith
  · intro i
    have m := Moves.average (fun j => move j i)
    have q := Moves.mix (T.w i) (T.wpos i) (fun a =>
      Moves.one (ε := T.ε) (row Z i a) (row H i a) ((row_norm Z i a).trans hz)
        ((row_norm H i a).trans hh))
    refine (m.plus q).adjust ?_ ?_ ?_
    · rw [avg_add,avg_const]
      simpa using low
    · refine (add_le_add le_rfl ?_).trans hr
      have hs : ∑ a, T.w i a * (‖row H i a‖^4 / 4) ≤ ∑ a, T.w i a * (‖H‖^4 / 4) := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (T.wpos i a)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (row_norm H i a) 4)
          (by norm_num)
      rwa [← Finset.sum_mul, T.prob,one_mul] at hs
    · intro f
      have ch : T.charge V i f = avg (fun a => T.charge (W a) i f) :=
        T.mixcharge W (fun _ => 1/4) i f
      rw [avg_sub,T.stepcenter,ch]
      ring

end RouteEightTransport

namespace RouteEightTransport

variable {N M n : ℕ} (T : Table N M n)

def Table.Target : Prop :=
  ∃ W : Mat N, T.cost W ≤ T.δ ∧ T.Legal W ∧
    ∀ i, Moves T.ε (fun f => T.charge W i f - f (T.x i)) 1 T.ε

lemma Table.settle {Z : State N M n} {t : ℝ}
    (hz : ∀ i a, row Z i a = T.x i) (ht : 0 ≤ t) (hu : t ≤ 1) (he : t ≤ T.ε)
    (hb : t*(1+T.B*N) ≤ T.δ/2) (h : T.Game Z t) : T.Target := by
  obtain ⟨W,hW,C,H⟩ := h
  let V : Bool → Mat N := fun a => if a then W else diagM N
  let w : Bool → ℝ := fun a => if a then 1-t else t
  have hv : ∀ a, T.Legal (V a) := by
    rintro (_|_)
    · exact T.legal_diag
    · exact hW
  have hw : ∀ a, 0 ≤ w a := by
    rintro (_|_)
    · exact ht
    · exact sub_nonneg.mpr hu
  have hw1 : (∑ a, w a) = 1 := by simp [w]
  refine ⟨fun i j => ∑ a, w a * V a i j, ?_,T.mixLegal hv w hw hw1,?_⟩
  · rw [T.mixcost V w,Fintype.sum_bool]
    change (1-t)*T.cost W + t*T.cost (diagM N) ≤ _
    have hp := mul_le_mul_of_nonneg_left C (sub_nonneg.mpr hu)
    have hq := mul_le_mul_of_nonneg_left T.cost_diag ht
    nlinarith [mul_nonneg ht T.dpos.le]
  · intro i
    refine ((H i).scale (1-t) (sub_nonneg.mpr hu)).adjust ?_ ?_ ?_
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg t]
    · intro f
      rw [T.mixcharge V w,Fintype.sum_bool]
      have cen : T.center Z i f = f (T.x i) := by
        unfold Table.center
        simp_rw [hz]
        rw [← Finset.sum_mul,T.prob,one_mul]
      change (1-t)*T.charge W i f + t*T.charge (diagM N) i f - f (T.x i) = _
      rw [cen,T.charge_diag]
      ring

lemma Table.small : ∃ τ : ℝ, 0 < τ ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ τ → t ≤ 1 ∧ t ≤ T.ε ∧ t*(1+T.B*N) ≤ T.δ/2 := by
  have p : 0 < 1 + T.B * N :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg T.price (Nat.cast_nonneg _))
  refine ⟨min 1 (min T.ε (T.δ/2/(1+T.B*N))),
    lt_min zero_lt_one (lt_min T.epspos (div_pos (half_pos T.dpos) p)),?_⟩
  intro t _ h
  obtain ⟨a,b⟩ := le_min_iff.mp h
  obtain ⟨c,d⟩ := le_min_iff.mp b
  exact ⟨a,c,(le_div_iff₀ p).mp d⟩

end RouteEightTransport

namespace RouteEightTransport

variable {J : Type} [Fintype J] {P : ℂ → J → ℂ}

lemma closedDiskSum {z u : ℂ} (hz : ‖z‖ ≤ 1) (hu : u ∈ closedBall z 1) :
    u ∈ closedBall (0:ℂ) 2 := by
  rw [mem_closedBall] at hu ⊢
  have p := dist_triangle u z 0
  simp only [dist_zero_right] at p ⊢
  linarith

lemma coefficientBound (hP : DifferentiableOn ℂ P (ball 0 3)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ n : ℕ, ‖cauchyPowerSeries P z 1 n‖ ≤ K := by
  have hp : ContinuousOn P (closedBall 0 2) :=
    hP.continuousOn.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn hp
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro z hz n
  have circle (θ : ℝ) : ‖P (circleMap z 1 θ)‖ ≤ K := by
    have m : circleMap z 1 θ ∈ closedBall z 1 :=
      sphere_subset_closedBall (circleMap_mem_sphere z zero_le_one θ)
    exact hK _ (closedDiskSum hz m)
  have i := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 2*π) (f := fun t => ‖P (circleMap z 1 t)‖) (C := K)
    (fun t _ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact circle t)
  have pi : 0 < 2*π := by positivity
  rw [sub_zero,abs_of_pos pi] at i
  refine (norm_cauchyPowerSeries_le P z 1 n).trans ?_
  rw [abs_one,inv_one,one_pow,mul_one,inv_mul_le_iff₀ pi]
  exact (le_trans (le_abs_self _) (by rwa [Real.norm_eq_abs] at i : _ ≤ K * (2*π))).trans
    (by rw [mul_comm K]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) pi.le)

lemma uniformTaylor (hP : DifferentiableOn ℂ P (ball 0 3)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ∃ a b : J → ℂ, ‖a‖ ≤ K ∧ ‖b‖ ≤ K ∧
      ∀ h : ℂ, ‖h‖ ≤ 1/2 →
        ‖P (z+h) - (P z + h • a + h^2 • b)‖ ≤ 2*K*‖h‖^3 := by
  obtain ⟨K,k1,bound⟩ := coefficientBound hP
  have hk : 0 ≤ K := by linarith
  refine ⟨K,k1,?_⟩
  intro z hz
  let p := cauchyPowerSeries P z 1
  have hd : DifferentiableOn ℂ P (closedBall z 1) :=
    hP.mono (fun _ hu => closedBall_subset_ball (by norm_num : (2:ℝ) < 3) (closedDiskSum hz hu))
  have series : HasFPowerSeriesOnBall P p z 1 := by
    simpa only [ENNReal.coe_one,NNReal.coe_one] using
      (hd.hasFPowerSeriesOnBall (R := (1:ℝ≥0)) (by norm_num))
  have cc (n : ℕ) : ‖p.coeff n‖ ≤ K := by
    have q := (p n).le_opNorm (fun _ => (1:ℂ))
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,one_pow,one_smul] at q
    simp only [norm_one,prod_const_one,mul_one] at q
    exact q.trans (bound z hz n)
  refine ⟨p.coeff 1,p.coeff 2,cc _,cc _,?_⟩
  intro h hh
  have mem : h ∈ eball (0:ℂ) 1 := by
    rw [mem_eball,← ENNReal.ofReal_one,edist_lt_ofReal,dist_zero_right]
    linarith
  have hs := (hasSum_nat_add_iff' 3).mpr (series.hasSum mem)
  have h0 : p.coeff 0 = P z := by
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using series.coeff_zero (fun _ => h)
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,sum_range_succ,sum_range_zero,
    h0,zero_add,pow_zero,one_smul,pow_one] at hs
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (K*‖h‖^3)
  have res : K * ‖h‖ ^ 3 * (1 - 1/2)⁻¹ = 2*K*‖h‖^3 := by ring
  rw [← res]
  refine hs.norm_le_of_bounded hg (fun n => ?_)
  rw [norm_smul,norm_pow,pow_add]
  calc
    _ ≤ (1/2:ℝ)^n*‖h‖^3*K :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg h) hh n)
        (by positivity)) (cc _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end RouteEightTransport

namespace RouteEightTransport

lemma scalarDrift {K r : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (kr : K*r ≤ 1/2) {e b : ℂ} (he : ‖e‖ ≤ 1) (hb : ‖b‖ ≤ K*r^2)
    {d : Fin 4 → ℂ} (h : ∀ j, ‖d j - (e - axis j ^ 2 * b)‖ ≤ 2*K*r^3) :
    avg (fun j => ‖d j‖^2) ≤ ‖e‖^2 + 11*K*r^3 := by
  have r2 : r^2 ≤ 1 := by nlinarith
  have kb : K*r^2 ≤ 1 := by
    rw [pow_two,← mul_assoc]
    exact (mul_le_mul kr hr1 hr (by norm_num)).trans (by norm_num)
  have kt : 2*K*r^3 ≤ 1 := by
    calc
      _ = 2*(K*r)*r^2 := by ring
      _ ≤ 2*(1/2:ℝ)*1 := mul_le_mul (by linarith) r2 (sq_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have bs : ‖b‖^2 ≤ K*r^3 := by
    calc
      _ ≤ (K*r^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = (K*r)*(K*r^3) := by ring
      _ ≤ K*r^3 := mul_le_of_le_one_left (by positivity) (by linarith)
  have q (j : Fin 4) : ‖d j‖^2 ≤ ‖e - axis j ^ 2 * b‖^2 + 10*K*r^3 := by
    let u := e - axis j ^ 2 * b
    have hn : ‖u‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_pow,axis_norm,one_pow,one_mul]
      linarith
    have z : ‖d j‖ ≤ ‖u‖ + 2*K*r^3 := by
      have q₀ := norm_le_norm_sub_add (d j) u
      exact q₀.trans (by rw [add_comm]; exact add_le_add le_rfl (h j))
    refine (pow_le_pow_left₀ (norm_nonneg _) z 2).trans ?_
    change (‖u‖ + 2*K*r^3)^2 ≤ ‖u‖^2 + 10*K*r^3
    have p : 0 ≤ 2*K*r^3 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hn p,mul_le_mul_of_nonneg_left kt p]
  refine (avg_mono q).trans ?_
  rw [avg_add,avg_double,avg_const]
  linarith

noncomputable def debt {J : Type} [Fintype J] (Z U : J → ℂ) : ℝ :=
  ∑ j, ‖Z j-U j‖^2

lemma debt_nn {J : Type} [Fintype J] (Z U : J → ℂ) : 0 ≤ debt Z U :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma debt_large {J : Type} [Fintype J] {Z U : J → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ¬ ‖Z-U‖ ≤ a) : a^2 ≤ debt Z U := by
  rw [pi_norm_le_iff_of_nonneg ha] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (pow_le_pow_left₀ ha hi.le 2).trans
    (single_le_sum (f := fun j => ‖Z j-U j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i))

variable {N M n : ℕ}
noncomputable def jump (z : ℂ) (r : ℝ) (j : Fin 4) : ℂ := z + axis j * (r:ℂ)

lemma panelDrift {K r : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ r) (hr1 : r ≤ 1/2)
    (kr : K*r ≤ 1/2) {P : ℂ → State N M n} {z : ℂ} {Z a b : State N M n}
    (he : ‖Z-P z‖ ≤ 1) (hb : ‖b‖ ≤ K)
    (ht : ∀ h : ℂ, ‖h‖ ≤ 1/2 →
        ‖P (z+h) - (P z + h • a + h^2 • b)‖ ≤ 2*K*‖h‖^3) :
    avg (fun j => debt (step Z ((r:ℂ) • a) j) (P (jump z r j))) ≤
      debt Z (P z) + Fintype.card (Grid N M n) * (11*K*r^3) := by
  let d := fun (i : Grid N M n) (j : Fin 4) =>
    step Z ((r:ℂ) • a) j i - P (jump z r j) i
  have q (i : Grid N M n) : avg (fun j => ‖d i j‖^2) ≤ ‖Z i - P z i‖^2 + 11*K*r^3 := by
    refine scalarDrift hk hr (by linarith) kr (b := (r:ℂ)^2*b i)
      ((norm_le_pi_norm (Z-P z) i).trans he) ?_ ?_
    · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ i).trans hb) (sq_nonneg _)
    · intro j
      have hm : ‖axis j * (r:ℂ)‖ = r := by
        rw [norm_mul,axis_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg hr]
      have m := ht (axis j*(r:ℂ)) (hm.trans_le hr1)
      rw [hm] at m
      have u := (norm_le_pi_norm _ i).trans m
      rw [Pi.sub_apply,norm_sub_rev] at u
      refine le_trans (le_of_eq ?_) u
      congr 1
      simp only [d,step,jump,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
  unfold debt
  rw [avg_sum]
  have h := sum_le_sum (s := Finset.univ) fun i _ => q i
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,d] using h

end RouteEightTransport

namespace RouteEightTransport

lemma nearBoundary {J : Type} [Fintype J] {P : ℂ → J → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 3)) {e : ℝ} (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → 1-ρ ≤ ‖z‖ →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ‖P c - P z‖ ≤ e := by
  have hp : ContinuousOn P (closedBall 0 1) :=
    hP.continuousOn.mono (closedBall_subset_ball (by norm_num))
  have un := (isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hp
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp un e he
  let ρ := min (d/2) (1/2)
  have hl : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hh : ρ ≤ 1/2 := min_le_right _ _
  refine ⟨ρ,hl,hh,?_⟩
  intro z hz hz'
  have h0 : 0 < ‖z‖ := by linarith
  let c := (‖z‖:ℂ)⁻¹*z
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h0.le,inv_mul_cancel₀ h0.ne']
  refine ⟨c,hc,?_⟩
  have dst : dist c z = 1-‖z‖ := by
    have q : c-z = (1-(‖z‖:ℂ))*c := by
      rw [sub_mul,one_mul]
      unfold c
      rw [mul_inv_cancel_left₀ (by exact_mod_cast h0.ne')]
    rw [dist_eq_norm,q,norm_mul,hc,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hz)]
  have h1 : c ∈ closedBall (0:ℂ) 1 := by simpa [mem_closedBall] using hc.le
  have h2 : z ∈ closedBall (0:ℂ) 1 := by simpa [mem_closedBall] using hz
  have hr : ρ ≤ d/2 := min_le_left _ _
  simpa [dist_eq_norm] using (h c h1 z h2 (by linarith)).le

variable {N M n : ℕ} (T : Table N M n)

def Table.Boundary (P : ℂ → State N M n) : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 → ∃ d : Fin N → Fin M → Fin N,
    T.B * (∑ i, ∑ a, T.w i a * T.g i (d i a)) ≤ T.δ/2 ∧
    ∀ i a, T.ok i (d i a) ∧ ‖T.v i (d i a)‖ ≤ 3 ∧
      ‖T.v i (d i a) - row (P c) i a‖ ≤ T.ε/3

lemma Table.good {P : ℂ → State N M n} (hb : T.Boundary P)
    {Z : State N M n} (hz : ‖Z‖ ≤ 3) {t : ℝ} (ht : 0 ≤ t)
    {z c : ℂ} (hc : ‖c‖ = 1) (hpc : ‖P c - P z‖ ≤ T.ε/3)
    (hZ : ‖Z-P z‖ ≤ T.ε/3) : T.Game Z t := by
  obtain ⟨d,price,good⟩ := hb c hc
  refine T.terminal ht hz d price ?_
  intro i a
  obtain ⟨ok,nv,near⟩ := good i a
  refine ⟨ok,nv,?_⟩
  have p : ‖row (P c) i a - row (P z) i a‖ ≤ T.ε/3 :=
    (row_norm (P c - P z) i a).trans hpc
  have q : ‖row (P z) i a - row Z i a‖ ≤ T.ε/3 := by
    rw [norm_sub_rev]
    exact (row_norm (Z - P z) i a).trans hZ
  have r := norm_sub_le_norm_sub_add_norm_sub (T.v i (d i a)) (row (P c) i a) (row Z i a)
  have s := norm_sub_le_norm_sub_add_norm_sub (row (P c) i a) (row (P z) i a) (row Z i a)
  linarith

end RouteEightTransport

namespace RouteEightTransport

noncomputable def reserve (a L r : ℝ) (m : ℕ) := a + L*(1-r^2)^m

lemma reserve_nn {a L r : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hr : 0 < r) (hr1 : r ≤ 1/2) (m : ℕ) : 0 ≤ reserve a L r m := by
  have h : 0 ≤ 1-r^2 := by nlinarith
  exact add_nonneg ha (mul_nonneg hL (pow_nonneg h m))

lemma jump_in {z : ℂ} {r ρ : ℝ} (hz : ‖z‖ < 1-ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (j : Fin 4) : ‖jump z r j‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,axis_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  linarith

lemma reserve_decay {a L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hr1 : r ≤ 1/2)
    (m : ℕ) (z : ℂ) :
    avg (fun j => reserve a L r m * (1 - ‖jump z r j‖^2)) + a*r^2 ≤
      reserve a L r (m+1) * (1 - ‖z‖^2) := by
  unfold jump reserve
  rw [avg_mul,avg_sub,avg_const,avg_radius, Complex.norm_real, Real.norm_of_nonneg hr.le,
    pow_succ (1-r^2) m]
  have h : 0 ≤ 1-r^2 := by nlinarith
  have p := mul_nonneg (mul_nonneg hL (pow_nonneg h m)) (mul_nonneg (sq_nonneg r)
    (sq_nonneg ‖z‖))
  linarith only [p]

lemma choose_step {a K ρ A F : ℝ} (ha : 0 < a) (hk : 1 ≤ K) (hp : 0 < ρ)
    (hu : ρ ≤ 1/2) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ K*r ≤ 1/2 ∧
      A*(F*(11*K*r^3)) + (K*r)^4/4 ≤ a*r^2 := by
  have hk' : 0 < K := by linarith
  let C := A*F*11*K + K^4
  have hc : 0 < C := by unfold C; positivity
  let r := min ρ (min (1/2/K) (a/C))
  have h₀ : 0 < r := lt_min hp (lt_min (by positivity) (by positivity))
  have hr : r ≤ ρ := min_le_left _ _
  have h₁ : r ≤ min (1/2/K) (a/C) := min_le_right _ _
  have kr : K*r ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk').mp (le_min_iff.mp h₁).1
  have cr : r*C ≤ a := (le_div_iff₀ hc).mp (le_min_iff.mp h₁).2
  refine ⟨r,h₀,hr,kr,?_⟩
  have h₂ : r^4 ≤ 4*r^3 := by
    rw [pow_succ,mul_comm (r^3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have p := mul_le_mul_of_nonneg_right cr (sq_nonneg r)
  unfold C at p
  linarith only [p,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ K^4)]

lemma reserve_end {a L r : ℝ} (ha : 0 < a) (hL : 0 < L) (hr : 0 < r) :
    ∃ m : ℕ, reserve a L r m ≤ 2*a := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos ha hL)
    (show 1-r^2 < 1 by nlinarith)
  refine ⟨m,?_⟩
  unfold reserve
  linarith [(lt_div_iff₀ hL).mp hm]

end RouteEightTransport

namespace RouteEightTransport

variable {N M n : ℕ}

noncomputable def credit (P : ℂ → State N M n) (A a L r : ℝ) (m : ℕ) (z : ℂ)
    (Z : State N M n) : ℝ :=
  A * debt Z (P z) + reserve a L r m * (1-‖z‖^2)

lemma credit_step {K A a L r : ℝ} (hk : 0 ≤ K) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hr : 0 < r) (hr1 : r ≤ 1/2) (kr : K*r ≤ 1/2)
    (small : A*(Fintype.card (Grid N M n) * (11*K*r^3)) + (K*r)^4/4 ≤ a*r^2)
    (m : ℕ) {P : ℂ → State N M n} {z : ℂ} {Z u b : State N M n}
    (he : ‖Z-P z‖ ≤ 1) (hu : ‖u‖ ≤ K) (hb : ‖b‖ ≤ K)
    (ht : ∀ h : ℂ, ‖h‖ ≤ 1/2 →
        ‖P (z+h) - (P z + h • u + h^2 • b)‖ ≤ 2*K*‖h‖^3) :
    let H := (r:ℂ) • u
    ‖H‖ ≤ 1/2 ∧
    avg (fun j => credit P A a L r m (jump z r j) (step Z H j)) + ‖H‖^4 / 4 ≤
      credit P A a L r (m+1) z Z := by
  intro H
  have hH : ‖H‖ ≤ K*r := by
    unfold H
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hu hr.le
  refine ⟨hH.trans kr,?_⟩
  have de := mul_le_mul_of_nonneg_left (panelDrift hk hr.le hr1 kr he hb ht) hA
  have re := reserve_decay (a := a) hL hr hr1 m z
  have ce := pow_le_pow_left₀ (norm_nonneg _) hH 4
  unfold credit
  rw [avg_add,avg_mul]
  unfold H at *
  linarith only [de,re,ce,small]

lemma credit_nn {A a L r : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hL : 0 ≤ L)
    (hr : 0 < r) (hr1 : r ≤ 1/2) (m : ℕ) {P : ℂ → State N M n}
    {z : ℂ} (hz : ‖z‖ ≤ 1) (Z : State N M n) :
    0 ≤ credit P A a L r m z Z := by
  have h : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  exact add_nonneg (mul_nonneg hA (debt_nn _ _))
    (mul_nonneg (reserve_nn ha.le hL hr hr1 m) h)

lemma step_norm {P : ℂ → State N M n} {z : ℂ} {Z H : State N M n}
    (hp : ‖P z‖ ≤ 3/2) (he : ‖Z-P z‖ ≤ 1/2) (hh : ‖H‖ ≤ 1/2)
    (j : Fin 4) : ‖step Z H j‖ ≤ 3 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,axis_norm,one_mul]
  linarith [norm_le_norm_sub_add Z (P z)]

end RouteEightTransport

namespace RouteEightTransport

variable {N M n : ℕ} (T : Table N M n)

lemma Table.walk {P : ℂ → State N M n} (bd : T.Boundary P)
    (size : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P z‖ ≤ 3/2) (hx : ∀ i, ‖T.x i‖ ≤ 3)
    {J : ℕ} (hj : 6 ≤ (J:ℝ) * T.ε)
    {K D A a L r ρ η : ℝ} (hp : T.B * N ≤ D) (hs : (J:ℝ) ≤ D)
    (hA : 0 ≤ A) (ha : 0 < a) (hL : 0 ≤ L) (heta : 0 < η)
    (he : η ≤ T.ε/3) (he1 : η ≤ 1/2) (bad : D ≤ A*η^2) (late : D ≤ L*ρ)
    (hk : 1 ≤ K) (hr : 0 < r) (hr1 : r ≤ 1/2) (kr : K*r ≤ 1/2) (hrρ : r ≤ ρ)
    (small : A*(Fintype.card (Grid N M n)*(11*K*r^3)) + (K*r)^4/4 ≤ a*r^2)
    (near : ∀ z : ℂ, ‖z‖ ≤ 1 → 1-ρ ≤ ‖z‖ →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ‖P c - P z‖ ≤ T.ε/3)
    (tay : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ u b : State N M n, ‖u‖ ≤ K ∧ ‖b‖ ≤ K ∧
      ∀ h : ℂ, ‖h‖ ≤ 1/2 →
        ‖P (z+h) - (P z + h • u + h^2 • b)‖ ≤ 2*K*‖h‖^3) :
    ∀ m : ℕ, ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ Z : State N M n, ‖Z‖ ≤ 3 →
      T.Game Z (credit P A a L r m z Z) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro z hz Z hZ
    have pos := credit_nn (P := P) hA ha hL hr hr1 m hz Z
    have fail (h : D ≤ credit P A a L r m z Z) : T.Game Z (credit P A a L r m z Z) :=
      T.fallback pos hZ hx hj (hp.trans h) (hs.trans h)
    by_cases close : ‖Z - P z‖ ≤ η
    · by_cases exit : 1-ρ ≤ ‖z‖
      · obtain ⟨c,hc,q⟩ := near z hz exit
        exact T.good bd hZ pos hc q (close.trans he)
      have inside := lt_of_not_ge exit
      cases m with
      | zero =>
        apply fail
        have hrad : ρ ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
        have hpos : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
        unfold credit reserve
        rw [pow_zero,mul_one]
        linarith only [late,mul_le_mul_of_nonneg_left hrad hL,
          mul_nonneg ha.le hpos,mul_nonneg hA (debt_nn Z (P z))]
      | succ m =>
        obtain ⟨u,b,hu,hb,ht⟩ := tay z hz
        have hsmall : ‖Z-P z‖ ≤ 1/2 := close.trans he1
        have hu₁ : ‖Z-P z‖ ≤ 1 := by linarith
        obtain ⟨hH,stepPay⟩ := credit_step (by linarith : 0 ≤ K) hA hL hr hr1 kr
          small m hu₁ hu hb ht
        exact T.advance hZ hH stepPay (fun j =>
          ih m (Nat.lt_succ_self m) (jump z r j) (jump_in inside hr hrρ j) _
            (step_norm (size z hz) hsmall hH j))
    · apply fail
      have hpos : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
      exact (bad.trans (mul_le_mul_of_nonneg_left (debt_large heta.le close) hA)).trans
        (le_add_of_nonneg_right (mul_nonneg (reserve_nn ha.le hL hr hr1 m) hpos))

end RouteEightTransport

namespace RouteEightTransport

variable {N M n : ℕ} (T : Table N M n)

lemma Table.win (P : ℂ → State N M n) (hP : DifferentiableOn ℂ P (ball 0 3))
    (initial : ∀ i a, row (P 0) i a = T.x i)
    (size : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P z‖ ≤ 3/2)
    (bd : T.Boundary P) : T.Target := by
  have start : ‖P 0‖ ≤ 3 := (size 0 (by simp)).trans (by norm_num)
  have hx (i : Fin N) : ‖T.x i‖ ≤ 3 := by
    by_cases u : Nonempty (Fin M)
    · obtain ⟨a⟩ := u
      rw [← initial i a]
      exact (row_norm (P 0) i a).trans start
    · let _ : IsEmpty (Fin M) := not_nonempty_iff.mp u
      have h := T.prob i
      simp at h
  obtain ⟨K,hk,tay⟩ := uniformTaylor hP
  have he : 0 < T.ε/3 := div_pos T.epspos (by norm_num)
  obtain ⟨ρ,hρ,hu,near⟩ := nearBoundary hP he
  obtain ⟨τ,hτ,shrink⟩ := T.small
  obtain ⟨J,hJ⟩ := exists_nat_gt (6/T.ε)
  have hj : 6 ≤ (J:ℝ) * T.ε := ((div_lt_iff₀ T.epspos).mp hJ).le
  let D : ℝ := (J:ℝ) + T.B * N + 1
  have hB : 0 ≤ T.B * N := mul_nonneg T.price (Nat.cast_nonneg _)
  have j0 : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  have hd : 0 < D := by unfold D; linarith
  have hp : T.B * N ≤ D := by unfold D; linarith
  have hs : (J:ℝ) ≤ D := by unfold D; linarith
  let η := min (T.ε/3) (1/2)
  have heta : 0 < η := lt_min he (by norm_num)
  let A := D/η^2
  let L := D/ρ
  have hA : 0 ≤ A := (div_pos hd (sq_pos_of_pos heta)).le
  have hL : 0 < L := div_pos hd hρ
  have bad : D ≤ A*η^2 := le_of_eq (div_mul_cancel₀ _ (by positivity)).symm
  have late : D ≤ L*ρ := le_of_eq (div_mul_cancel₀ _ hρ.ne').symm
  have ha : 0 < τ/2 := half_pos hτ
  obtain ⟨r,hr,hrρ,kr,small⟩ := choose_step ha hk hρ hu hA
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Grid N M n)))
  obtain ⟨m,hm⟩ := reserve_end ha hL hr
  have h := T.walk bd size hx hj hp hs hA ha hL.le heta (min_le_left _ _) (min_le_right _ _)
    bad late hk hr (hrρ.trans hu) kr hrρ small near tay m 0 (by simp) (P 0) start
  have h0 : 0 ≤ credit P A (τ/2) L r m 0 (P 0) :=
    credit_nn hA ha hL.le hr (hrρ.trans hu) _ (by simp) _
  have h1 : credit P A (τ/2) L r m 0 (P 0) ≤ τ := by
    simp [credit,debt]
    linarith only [hm]
  obtain ⟨a,b,c⟩ := shrink _ h0 h1
  exact T.settle initial h0 a b c h

end RouteEightTransport

open RouteEightTransport

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n N M D E ε B δ he hB hd x v ok ho hv g hg hl w hw hp P hP init size bd
  let T : Table N M n := ⟨ε,B,δ,x,v,ok,g,w,he,hB,hd,ho,hv,hg,hl,hw,hp⟩
  have z : ∀ i a, row (P 0) i a = T.x i := fun i a => funext (init i a)
  have s (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖P u‖ ≤ 3/2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)).mpr (size u hu)
  obtain ⟨W,price,legal,moves⟩ := T.win P hP z s bd
  exact ⟨W,price,fun i => ⟨(legal i).1,(legal i).2,
    (moves i).finish (x i) (v i)⟩⟩
