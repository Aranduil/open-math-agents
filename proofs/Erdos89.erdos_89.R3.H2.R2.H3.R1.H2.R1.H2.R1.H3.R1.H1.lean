import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib
/-!
极限测度的独立投影障碍。依据 Liam Price 的形式化，保留被此命题引用的引理。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Apache-2.0
-/
section
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology
namespace Erdos89.Pencil
-- NoProduct
theorem leading_nonneg {P : ℝ[X]} (hd : 0 < P.natDegree)
    (h : ∀ n : ℕ, 0 ≤ P.eval (n:ℝ)) : 0 ≤ P.leadingCoeff := by
  by_contra! hn
  have ht := (-P).tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (by simpa))
    (by rw [leadingCoeff_neg]; exact neg_nonneg.mpr hn.le)
  obtain ⟨n,hn⟩ := ((ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp_apply,eval_neg] at hn
  linarith [h n]
theorem degree_comparison {P Q : ℝ[X]} (h : ∀ n : ℕ, 0 ≤ P.eval (n:ℝ))
    (he : ∀ n : ℕ, P.eval (n:ℝ) ≤ Q.eval (n:ℝ)) : P.natDegree ≤ Q.natDegree := by
  by_contra! hd
  have hp := lt_of_le_of_lt (Nat.zero_le _) hd
  have h₁ := leading_nonneg hp h
  have h₂ := leading_nonneg (P:= -(P-Q)) (by
      rw [natDegree_neg,natDegree_sub_eq_left_of_natDegree_lt hd]
      exact hp) (by intro n; simpa using he n)
  rw [leadingCoeff_neg,leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)] at h₂
  have h₀ := leadingCoeff_eq_zero.mp (le_antisymm (neg_nonneg.mp h₂) h₁)
  simp [h₀] at hp
theorem even_start {P : ℝ[X]} (h : ∀ n : ℤ, 0 < P.eval (n:ℝ))
    (h₀ : ∃ n : ℤ, P.eval (n:ℝ) ≠ P.eval 0) : 2 ≤ P.natDegree := by
  by_contra! hd
  have ht := eq_X_add_C_of_natDegree_le_one (p:=P) (by omega)
  have hv (n : ℤ) : 0 < P.coeff 1 * n + P.coeff 0 := by
    simpa using (show 0 < eval (n:ℝ) (C (P.coeff 1) * X + C (P.coeff 0)) from
      ht ▸ h n)
  have hz : P.coeff 1 = 0 := by
    rcases lt_trichotomy 0 (P.coeff 1) with ha|ha|ha
    · obtain ⟨n,hn⟩ := exists_int_gt (P.coeff 0 / P.coeff 1)
      have hu := (div_lt_iff₀ ha).mp hn
      have hw := hv (-n)
      push_cast at hw
      nlinarith
    · exact ha.symm
    obtain ⟨n,hn⟩ := exists_int_gt (P.coeff 0 / (-P.coeff 1))
    have hu := (div_lt_iff₀ (by linarith : 0 < - P.coeff 1)).mp hn
    nlinarith [hv n]
  obtain ⟨n,hn⟩ := h₀
  apply hn
  conv_lhs => rw [ht]
  conv_rhs => rw [ht]
  simp [hz]
theorem incompatible_degrees {P Q S : ℝ[X]}
    (hp : ∀ n : ℤ, 0 < P.eval (n:ℝ)) (hq : ∀ n : ℤ, 0 < Q.eval (n:ℝ))
    (hp' : ∃ n : ℤ, P.eval (n:ℝ) ≠ P.eval 0)
    (hq' : ∃ n : ℤ, Q.eval (n:ℝ) ≠ Q.eval 0)
    (hs : S.natDegree ≤ 3) (he : ∀ n : ℤ, P.eval (n:ℝ)*Q.eval (n:ℝ) ≤ S.eval (n:ℝ)) :
    False := by
  have hm := degree_comparison (P:=P*Q) (Q:=S)
    (by intro n; simpa using (mul_pos (hp n) (hq n)).le)
    (by intro n; simpa using he n)
  rw [natDegree_mul (by intro e; simpa [e] using hp 0) (by intro e; simpa [e] using hq 0)] at hm
  have hl := even_start hp hp'
  have hr := even_start hq hq'
  omega
def d4 (f : ℤ → ℝ) (i : ℤ) :=
  f (i+4) - 4*f (i+3) + 6*f (i+2) - 4*f (i+1) + f i
theorem four_zero {f : ℤ → ℝ} (h : ∀ i, d4 f i = 0)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) (h₂ : f 2 = 0) (h₃ : f 3 = 0) : ∀ i, f i = 0 := by
  have ht (i : ℤ) : f i = 0 ∧ f (i+1) = 0 ∧ f (i+2) = 0 ∧ f (i+3) = 0 := by
    induction i using Int.induction_on with
    | zero => exact ⟨h₀,h₁,h₂,h₃⟩
    | succ i ih =>
      simp only [add_assoc]
      exact ⟨ih.2.1,ih.2.2.1,ih.2.2.2,by
        have he := h i
        unfold d4 at he
        change f ((i:ℤ)+4) = _
        linarith⟩
    | pred i ih =>
      have he := h (-(i:ℤ)-1)
      unfold d4 at he
      simp only [sub_add_cancel,sub_add_eq_add_sub,show ∀ a : ℤ, a+2-1 = a+1 from by omega,
        show ∀ a : ℤ, a+3-1 = a+2 from by omega,show ∀ a : ℤ, a+4-1 = a+3 from by omega] at he ⊢
      exact ⟨by linarith,ih.1,ih.2.1,ih.2.2.1⟩
  exact fun i => (ht i).1
end Erdos89.Pencil
end
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology
namespace Erdos89.Pencil
theorem cubic_interp (f : ℤ → ℝ) (h : ∀ i, d4 f i = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ ∀ i : ℤ, p.eval (i:ℝ) = f i := by
  let a := (f 3 - 3*f 2 + 3*f 1 - f 0)/6
  let b := (f 2 - 2*f 1 + f 0)/2
  let p : ℝ[X] := C (f 0) + X * (C (f 1-f 0) + (X - 1) * (C b + (X-C 2)*C a))
  have he (t : ℝ) :
      p.eval t = f 0 + t * (f 1-f 0 + (t-1) * (b + (t-2)*a)) := by
    simp only [p,eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
  refine ⟨p,by unfold p; compute_degree!,?_⟩
  let g := fun n : ℤ => p.eval (n:ℝ) - f n
  have hh (i : ℤ) : d4 g i = 0 := by
    have hi := h i
    simp only [d4,g,he] at hi ⊢
    push_cast
    linarith only [hi]
  have hz : ∀ i, g i = 0 := by
    apply four_zero hh <;> simp [g,he,a,b] <;> ring
  exact fun i => sub_eq_zero.mp (hz i)
variable {E : Type*} [AddCommGroup E] {f g : E → ℝ} {a b : E}
def diff (a : E) (f : E → ℝ) (z : E) := f (z+a)-f z
theorem diff_comm (a b : E) (f : E → ℝ) : diff a (diff b f) = diff b (diff a f) := by
  ext z
  simp only [diff,add_right_comm z a b]
  ring
def run : List E → (E → ℝ) → E → ℝ
  | [],f => f
  | a::l,f => diff a (run l f)
theorem run_diff (l : List E) (a : E) (f : E → ℝ) : run l (diff a f) = diff a (run l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [run,ih,run,diff_comm]
theorem run_add (l : List E) (f g : E → ℝ) :
    run l (fun z => f z + g z) = fun z => run l f z + run l g z := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [run,ih]
    ext z
    simp only [run,diff]
    ring
theorem run_smul (l : List E) (s : ℝ) (f : E → ℝ) :
    run l (fun z => s*f z) = fun z => s*run l f z := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [run,ih]
    ext z
    simp only [run,diff,mul_sub]
theorem run_zero (l : List E) : run l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [run,ih,diff,funext_iff]
theorem run_const (l : List E) (ha : a ∈ l) (h : ∀ z, f (z+a) = f z) :
    run l f = fun _ => 0 := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl|hx
    · rw [run,← run_diff,show diff a f = _ from
        (funext fun z => sub_eq_zero.mpr (h z) : diff a f = fun _ => 0),run_zero]
    rw [run,ih hx]
    ext z
    simp [diff]
theorem run_project {D : Type*} [AddCommGroup D] (n : E →+ D) (g : D → ℝ)
    (l : List E) (z : E) : run l (g ∘ n) z = run (l.map n) g (n z) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,run,diff,ih,map_add]
theorem run_four (a : E) (f : E → ℝ) (z : E) (i : ℤ) :
    run [a,a,a,a] f (z + i • a) = d4 (fun j => f (z + j • a)) i := by
  have e₂ : (2:ℤ) • a = a+a := by module
  have e₃ : (3:ℤ) • a = a+a+a := by module
  have e₄ : (4:ℤ) • a = a+a+a+a := by module
  simp only [d4,run,diff,add_smul,one_smul,e₂,e₃,e₄,add_assoc]
  ring
end Erdos89.Pencil
end
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
abbrev Row (K : Type) := K × K
abbrev Mat (K : Type) := Row K × Row K
def normal (t : K) : Mat K →+ Row K where
  toFun z := z.2 - t • z.1
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add]; abel
@[simp] theorem normal_apply (t : K) (z : Mat K) : normal t z = z.2 - t • z.1 := rfl
def tangent (t : K) (x : Row K) : Mat K := (x,t • x)
@[simp] theorem normal_tangent (t u : K) (x : Row K) :
    normal t (tangent u x) = (u-t) • x := by
  simp [tangent,sub_smul]
theorem cross_step {t u : K} (h : u ≠ t) (v : Mat K) :
    ∃ a, normal u a = 0 ∧ normal t a = normal t v := by
  refine ⟨tangent u ((u-t)⁻¹ • normal t v),by simp [tangent],?_⟩
  rw [normal_tangent,smul_inv_smul₀ (sub_ne_zero.mpr h)]
structure Form (K : Type) where
  a : ℝ
  b : K
  c : ℝ
namespace Form
open RCLike
def q (f : Form K) (t : K) : ℝ :=
  f.a + 2 * (re f.b * re t + im f.b * im t) + f.c * ‖t‖^2
def det (f : Form K) := f.a*f.c - ‖f.b‖^2
def scale (f : Form K) (x : ℝ) : Form K := ⟨x*f.a,x • f.b,x*f.c⟩
theorem q_scale (f : Form K) (x : ℝ) (t : K) : (f.scale x).q t = x*f.q t := by
  simp only [scale,q,smul_re,smul_im]
  ring
theorem det_scale (f : Form K) (x : ℝ) : (f.scale x).det = x^2 * f.det := by
  simp only [det,scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring
theorem extrapolate (f : Form K) (t : K) : f.q t =
    3 * f.q (t+1) + (-3) * f.q (t+2) + f.q (t+3) := by
  norm_num [q,norm_sq_eq_def]
  ring
theorem curvature (f : Form K) (t : K) :
    (f.q (t+1)+f.q (t+(-1))-2*f.q t)/2 = f.c := by
  norm_num [q,norm_sq_eq_def]
  ring
theorem along_re (f : Form K) (t : K) :
    (f.q (t+1)-f.q (t+(-1)))/4 = re f.b + f.c * re t := by
  norm_num [q,norm_sq_eq_def]
  ring
theorem along_im (f : Form K) (t : K) :
    (f.q (t+I)-f.q (t+(-I)))/4 = im f.b + f.c * im t := by
  simp only [q,norm_sq_eq_def,map_add,map_neg,I_re]
  linear_combination I_im f.b + f.c * (I_im t)
theorem expansion (f : Form K) (t : K) : f.det =
    f.q t * f.c - (re f.b + f.c * re t)^2 - (im f.b + f.c * im t)^2 := by
  simp only [q,det,norm_sq_eq_def]
  ring
theorem det_le (f : Form K) (t : K) : f.det ≤ f.q t * f.c := by
  rw [expansion f t]
  nlinarith only [sq_nonneg (re f.b + f.c * re t),sq_nonneg (im f.b + f.c * im t)]
end Form
end Erdos89.Pencil
end
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
scoped instance rowHaar : (volume : Measure (Row K)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure K) (volume : Measure K)
scoped instance matHaar : (volume : Measure (Mat K)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Row K)) (volume : Measure (Row K))
section Translate
variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] {f g : E → ℝ} {a : E}
theorem ae_move {p : E → Prop} (h : ∀ᵐ z ∂μ, p z) (a : E) :
    ∀ᵐ z ∂μ, p (z+a) := (measurePreserving_add_right μ a).quasiMeasurePreserving.ae h
theorem ae_steps {p : E → Prop} (h : ∀ᵐ z ∂μ, p z) (a : E) :
    ∀ᵐ z ∂μ, ∀ i : ℤ, p (z+i • a) := ae_all_iff.mpr (fun _ => ae_move h _)
theorem run_ae (l : List E) (h : f =ᵐ[μ] g) : run l f =ᵐ[μ] run l g := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    filter_upwards [ih,ae_move (p:=fun z => run l f z = run l g z) ih a] with z hz hz'
    exact congrArg₂ (· - ·) hz' hz
end Translate
def RidgeAt (F : Mat K → Form K) (t : K) :=
  ∃ g : Row K → ℝ, (fun z => (F z).q t) =ᵐ[volume] g ∘ normal t
def CubicAt (f : Mat K → ℝ) (a : Mat K) (z : Mat K) :=
  ∃ P : ℝ[X], P.natDegree ≤ 3 ∧ ∀ i : ℤ, P.eval (i:ℝ) = f (z+i • a)
variable {F : Mat K → Form K} {t : K}
theorem RidgeAt.zero (h : RidgeAt F t) (l : List (Mat K))
    {a} (ha : a ∈ l) (ht : normal t a = 0) :
    run l (fun z => (F z).q t) =ᵐ[volume] fun _ => 0 := by
  obtain ⟨g,hg⟩ := h
  apply (run_ae l hg).trans
  rw [run_const l ha (f:=g ∘ normal t) (by
    intro z
    simp only [Function.comp_apply,map_add,ht,add_zero])]
theorem RidgeAt.same (h : RidgeAt F t) {a : Mat K} (ha : normal t a = 0) :
    ∀ᵐ z ∂volume, ∀ i : ℤ, (F (z+i • a)).q t = (F z).q t := by
  obtain ⟨g,hg⟩ := h
  filter_upwards [hg,ae_steps (p:=fun z => (F z).q t = g (normal t z)) hg a]
    with z hz hz' i
  rw [hz' i,map_add,map_zsmul,ha,smul_zero,add_zero]
  exact hz.symm
set_option maxHeartbeats 1600000 in
theorem RidgeAt.run_vanish (h : RidgeAt F t) (h₁ : RidgeAt F (t+1))
    (h₂ : RidgeAt F (t+2)) (h₃ : RidgeAt F (t+3)) (v : Mat K) :
    run [v,v,v,v] (fun z => (F z).q t) =ᵐ[volume] fun _ => 0 := by
  obtain ⟨a,ha,ha'⟩ := cross_step (t:=t) (u:=t+1) (by simp) v
  obtain ⟨b,hb,hb'⟩ := cross_step (t:=t) (u:=t+2) (by simp) v
  obtain ⟨c,hc,hc'⟩ := cross_step (t:=t) (u:=t+3) (by simp) v
  let l := [a,b,c,a]
  let f := fun x z => (F z).q x
  have hz : run l (f t) =ᵐ[volume] fun _ => 0 := by
    have e : f t = fun z => 3 * f (t+1) z + (-3) * f (t+2) z + f (t+3) z :=
      funext fun z => (F z).extrapolate t
    rw [e,run_add,run_add,run_smul,run_smul]
    filter_upwards [h₁.zero l (by simp [l]) ha,h₂.zero l (by simp [l]) hb,
      h₃.zero l (by simp [l]) hc] with z h₁ h₂ h₃
    unfold f
    rw [h₁,h₂,h₃]
    ring
  obtain ⟨g,hg⟩ := h
  apply (run_ae [v,v,v,v] hg).trans
  have he : run [v,v,v,v] (g ∘ normal t) = run l (g ∘ normal t) := by
    ext z
    rw [run_project,run_project]
    simp only [l,List.map_cons,List.map_nil,ha',hb',hc']
  rw [he]
  exact (run_ae l hg.symm).trans hz
theorem RidgeAt.cubic (h : RidgeAt F t) (h₁ : RidgeAt F (t+1))
    (h₂ : RidgeAt F (t+2)) (h₃ : RidgeAt F (t+3)) (v : Mat K) :
    ∀ᵐ z ∂volume, CubicAt (fun z => (F z).q t) v z := by
  let f := fun z => (F z).q t
  filter_upwards [ae_steps (p:=fun z => run [v,v,v,v] f z = 0)
    (h.run_vanish h₁ h₂ h₃ v) v] with z hz
  exact cubic_interp (fun i => f (z+i • v)) (fun i => (run_four v f z i).symm.trans (hz i))
theorem cubic_all (hf : ∀ᵐ t ∂volume, RidgeAt F t) (v : Mat K) :
    ∀ᵐ t ∂volume, ∀ᵐ z ∂volume, CubicAt (fun z => (F z).q t) v z := by
  filter_upwards [hf,ae_move hf 1,ae_move hf 2,ae_move hf 3] with t h₀ h₁ h₂ h₃
  exact h₀.cubic h₁ h₂ h₃ v
end Erdos89.Pencil
end
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
open RCLike
def PolynomialAt (f : Mat K → ℝ) (a z : Mat K) :=
  ∃ p : ℝ[X], ∀ i : ℤ, p.eval (i:ℝ) = f (z+i • a)
variable {F : Mat K → Form K} {t : K} {v z : Mat K}
theorem curvature_cubic
    (h : CubicAt (fun z => (F z).q t) v z)
    (h₁ : CubicAt (fun z => (F z).q (t+1)) v z)
    (h₂ : CubicAt (fun z => (F z).q (t+(-1))) v z) :
    CubicAt (fun z => (F z).c) v z := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := h₁
  obtain ⟨r,hr,er⟩ := h₂
  refine ⟨C (1/2) * (q+r+ C (-2) * p),?_,?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_add_le ..).trans
    exact max_le ((natDegree_add_le ..).trans (max_le hq hr))
      ((natDegree_C_mul_le ..).trans hp)
  intro i
  simp only [eval_mul,eval_C,eval_add,ep,eq,er]
  linarith only [(F (z+i • v)).curvature t]
theorem polynomial_det
    (h : CubicAt (fun z => (F z).q t) v z)
    (h₁ : CubicAt (fun z => (F z).q (t+1)) v z)
    (h₂ : CubicAt (fun z => (F z).q (t+(-1))) v z)
    (h₃ : CubicAt (fun z => (F z).q (t+I)) v z)
    (h₄ : CubicAt (fun z => (F z).q (t+(-I))) v z) :
    PolynomialAt (fun z => (F z).det) v z := by
  obtain ⟨r,-,er⟩ := curvature_cubic h h₁ h₂
  obtain ⟨p,-,ep⟩ := h
  obtain ⟨p₁,-,e₁⟩ := h₁
  obtain ⟨p₂,-,e₂⟩ := h₂
  obtain ⟨p₃,-,e₃⟩ := h₃
  obtain ⟨p₄,-,e₄⟩ := h₄
  refine ⟨p*r - (C (1/4)*(p₁-p₂))^2 - (C (1/4)*(p₃-p₄))^2,?_⟩
  intro i
  simp only [eval_pow,eval_mul,eval_C,eval_sub,ep,er,e₁,e₂,e₃,e₄]
  rw [(F (z+i • v)).expansion t,← Form.along_re,← Form.along_im]
  ring
theorem degree_data (hf : ∀ᵐ t ∂volume, RidgeAt F t) (v : Mat K) :
    ∀ᵐ z ∂volume, CubicAt (fun z => (F z).c) v z ∧
      PolynomialAt (fun z => (F z).det) v z := by
  have h := cubic_all hf v
  obtain ⟨t,ha,hb,hc,hd,he⟩ :=
    (h.and ((ae_move h 1).and ((ae_move h (-1)).and
      ((ae_move h I).and (ae_move h (-I)))))).exists
  filter_upwards [ha,hb,hc,hd,he] with z a b c d e
  exact ⟨curvature_cubic a b c,polynomial_det a b c d e⟩
theorem degree_drop (hf : ∀ᵐ t ∂volume, RidgeAt F t) (h : RidgeAt F t)
    (hv : normal t v = 0) :
    ∀ᵐ z ∂volume, ∃ P : ℝ[X], P.natDegree ≤ 3 ∧
      ∀ i : ℤ, (F (z+i • v)).det ≤ P.eval (i:ℝ) := by
  filter_upwards [degree_data hf v,h.same hv] with z hz he
  obtain ⟨p,hp,e⟩ := hz.1
  refine ⟨C ((F z).q t)*p,(natDegree_C_mul_le ..).trans hp,?_⟩
  intro i
  rw [eval_mul,eval_C,e,← he i]
  exact Form.det_le _ _
end Erdos89.Pencil
end
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology
namespace Erdos89.Pencil
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant] {f : E → ℝ} {a b : E}
def window (x : E) := (1+‖x‖)⁻¹
omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem window_pos (x : E) : 0 < window x := by unfold window; positivity
omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem window_bound (x : E) : window x ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
omit [μ.IsAddRightInvariant] [NormedSpace ℝ E] in
theorem window_meas (a : E) : AEStronglyMeasurable (fun z => window (z-a)) μ := by
  apply Continuous.aestronglyMeasurable
  exact (continuous_const.add (continuous_id.sub continuous_const).norm).inv₀
    (fun z => (window_pos (z-a) |> inv_pos.mp).ne')
omit [μ.IsAddRightInvariant] [NormedSpace ℝ E] in
theorem window_integrable (hf : Integrable f μ) :
    Integrable (fun z => f z * window z) μ := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (by simpa using window_meas (μ:=μ) (0:E)))
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (window_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (window_bound _)
omit [MeasurableSpace E] [BorelSpace E] in
theorem window_escape (ha : a ≠ 0) (z : E) :
    Tendsto (fun n : ℕ => window (z-n • a)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ‖z-n • a‖) atTop atTop := by
    apply tendsto_atTop_mono _
      (tendsto_atTop_add_const_right atTop (-‖z‖)
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (norm_pos_iff.mpr ha)))
    intro n
    rw [norm_sub_rev,← sub_eq_add_neg]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
  exact (tendsto_atTop_add_const_left atTop 1 h).inv_tendsto_atTop
theorem shifted_integral (hf : Integrable f μ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => ∫ z, f (z+n • a) * window z ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ∫ z, f z * window (z-n • a) ∂μ) atTop
      (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun _ => hf.aestronglyMeasurable.mul (window_meas _)) hf.norm
    · intro n
      filter_upwards with z
      rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (window_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (window_bound _)
    filter_upwards with z
    simpa using (window_escape ha z).const_mul (f z)
  rw [integral_zero] at h
  apply h.congr
  intro n
  rw [← integral_add_right_eq_self (μ:=μ) (fun z => f z * window (z-n • a)) (n • a)]
  simp
set_option maxHeartbeats 1600000 in
theorem no_two_periods [NeZero μ] (hf : Integrable f μ) (hp : ∀ᵐ z ∂μ, 0 < f z)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ᵐ z ∂μ, (∀ i : ℤ, f (z+i • a) = f z) ∨ (∀ i : ℤ, f (z+i • b) = f z)) :
    False := by
  have hw := window_integrable hf
  have hv := (shifted_integral hf ha).add (shifted_integral hf hb)
  have ht : (∫ z, f z*window z ∂μ) ≤ 0+0 := by
    apply ge_of_tendsto hv
    filter_upwards with n
    have h₁ := window_integrable (hf.comp_add_right (n • a))
    have h₂ := window_integrable (hf.comp_add_right (n • b))
    rw [← integral_add h₁ h₂]
    apply integral_mono_ae hw (h₁.add h₂)
    filter_upwards [h,ae_move hp (n • a),ae_move hp (n • b)] with z hz h₁ h₂
    rw [Pi.add_apply,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (window_pos z).le
    rcases hz with h|h
    · simpa only [natCast_zsmul] using (h n).symm.le.trans (le_add_of_nonneg_right h₂.le)
    simpa only [natCast_zsmul] using (h n).symm.le.trans (le_add_of_nonneg_left h₁.le)
  have hn : 0 ≤ᵐ[μ] fun z => f z * window z :=
    hp.mono fun z hz => (mul_pos hz (window_pos _)).le
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hw).mp
    (le_antisymm (by simpa using ht) (integral_nonneg_of_ae hn))
  obtain ⟨z,hz,he⟩ := (hp.and he).exists
  exact (mul_pos hz (window_pos _)).ne' he
end Erdos89.Pencil
end
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
variable {F : Mat K → Form K} {t : K} {u v : Mat K} {f : Mat K → ℝ}
set_option maxHeartbeats 1600000 in
theorem period_alternative (hf : ∀ᵐ t ∂volume, RidgeAt F t)
    (hp : ∀ᵐ z ∂volume, 0 < (F z).det)
    (h : RidgeAt F t) (hv : normal t (u+v) = 0)
    (hm : ∀ i : ℤ, ∀ᵐ z ∂volume,
      (F (z+i • u)).det * (F (z+i • v)).det =
        (F z).det * (F (z+i • (u+v))).det) :
    ∀ᵐ z ∂volume, (∀ i : ℤ, (F (z+i • u)).det = (F z).det) ∨
      (∀ i : ℤ, (F (z+i • v)).det = (F z).det) := by
  filter_upwards [ae_all_iff.mpr hm,hp,ae_steps hp u,ae_steps hp v,
    degree_data hf u,degree_data hf v,degree_drop hf h hv] with z he hz hu hv' h₁ h₂ h₃
  obtain ⟨P,hP⟩ := h₁.2
  obtain ⟨Q,hQ⟩ := h₂.2
  obtain ⟨S,hs,hS⟩ := h₃
  by_contra! e
  obtain ⟨⟨i,hi⟩,j,hj⟩ := e
  apply incompatible_degrees (P:=P) (Q:=Q) (S:=C (F z).det*S)
  · intro n
    rw [hP]
    exact hu n
  · intro n
    rw [hQ]
    exact hv' n
  · refine ⟨i,?_⟩
    rw [hP,← Int.cast_zero (R:=ℝ),hP,zero_smul,add_zero]
    exact hi
  · refine ⟨j,?_⟩
    rw [hQ,← Int.cast_zero (R:=ℝ),hQ,zero_smul,add_zero]
    exact hj
  · exact (natDegree_C_mul_le ..).trans hs
  intro n
  rw [eval_mul,eval_C,hP,hQ,he]
  exact mul_le_mul_of_nonneg_left (hS n) hz.le
theorem obstruction (hf : ∀ᵐ t ∂volume, RidgeAt F t)
    (hp : ∀ᵐ z ∂volume, 0 < (F z).det) (hf' : Integrable f volume)
    (hp' : ∀ᵐ z ∂volume, 0 < f z) {G : ℝ → ℝ} (hg : ∀ᵐ z ∂volume, f z = G (F z).det)
    (h : RidgeAt F t) (hu : u ≠ 0) (hv : v ≠ 0) (ht : normal t (u+v) = 0)
    (hm : ∀ i : ℤ, ∀ᵐ z ∂volume,
      (F (z+i • u)).det * (F (z+i • v)).det =
        (F z).det * (F (z+i • (u+v))).det) : False := by
  apply no_two_periods hf' hp' hu hv
  filter_upwards [period_alternative hf hp h ht hm,hg,ae_steps hg u,ae_steps hg v]
    with z hz he hu hv
  rcases hz with h|h
  · exact Or.inl fun i => by rw [hu i,h i,he]
  exact Or.inr fun i => by rw [hv i,h i,he]
theorem tangent_span (A : Mat K →+ Mat K) {s t : K} (he : s ≠ t)
    (hs : ∀ x, A (tangent s x) = 0)
    (ht : ∀ x, A (tangent t x) = 0) : A = 0 := by
  ext1 z
  let x := (s-t)⁻¹ • normal t z
  have hh : normal t (tangent s x) = normal t z := by
    rw [normal_tangent,show x = _ from rfl,smul_inv_smul₀ (sub_ne_zero.mpr he)]
  have eq : z = tangent s x + tangent t (z.1-x) := by
    change s • x - t • x = z.2 - t • z.1 at hh
    apply Prod.ext
    · simp [tangent]
    simp only [tangent,Prod.snd_add,smul_sub]
    linear_combination (norm:=abel) -hh
  rw [eq,map_add,hs,ht,add_zero]
  rfl
theorem many_tangent {A : Mat K →+ Mat K} (ha : A ≠ 0) :
    ∀ᵐ t ∂volume, ∃ x, A (tangent t x) ≠ 0 := by
  by_cases h : ∃ s, ∀ x, A (tangent s x) = 0
  · obtain ⟨s,hs⟩ := h
    have hu : ∀ᵐ t ∂volume, t ≠ s := by simp [ae_iff]
    filter_upwards [hu] with t ht
    by_contra! he
    exact ha (tangent_span _ ht he hs)
  push Not at h
  exact Eventually.of_forall h
theorem split_tangent {A B : Mat K →+ Mat K} (ha : A ≠ 0) (hb : B ≠ 0) :
    ∀ᵐ t ∂volume, ∃ z, normal t z = 0 ∧ A z ≠ 0 ∧ B z ≠ 0 := by
  filter_upwards [many_tangent ha,many_tangent hb] with t hx hy
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  have h (x) : normal t (tangent t x) = 0 := by rw [normal_tangent,sub_self,zero_smul]
  by_cases he : B (tangent t x) = 0
  · by_cases he' : A (tangent t y) = 0
    · refine ⟨tangent t x+tangent t y,?_,?_,?_⟩ <;> simp only [map_add,h,he,he',add_zero,zero_add]
      · exact hx
      exact hy
    exact ⟨_,h y,he',hy⟩
  exact ⟨_,h x,hx,he⟩
end Erdos89.Pencil
end
noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Nontrivial U] [Nontrivial W]
    {F : Mat K → Form K} {t : K} {u v : Mat K} {f : Mat K → ℝ}
set_option maxHeartbeats 1600000 in
theorem tangent_components (A : Mat K ≃+ U × W) :
    ∀ᵐ t ∂volume, ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ normal t (u+v) = 0 ∧
      (A u).2 = 0 ∧ (A v).1 = 0 := by
  let X : Mat K →+ Mat K := A.symm.toAddMonoidHom.comp
    (((AddMonoidHom.fst U W).prod (0 : U × W →+ W)).comp A.toAddMonoidHom)
  let Y : Mat K →+ Mat K := A.symm.toAddMonoidHom.comp
    (((0 : U × W →+ U).prod (AddMonoidHom.snd U W)).comp A.toAddMonoidHom)
  have hx (z) : A (X z) = ((A z).1,0) := A.apply_symm_apply _
  have hy (z) : A (Y z) = (0,(A z).2) := A.apply_symm_apply _
  have h₁ : X ≠ 0 := by
    obtain ⟨x,hx'⟩ := exists_ne (0:U)
    intro he
    have h := hx (A.symm (x,0))
    apply hx'
    simpa [he] using congrArg Prod.fst h.symm
  have h₂ : Y ≠ 0 := by
    obtain ⟨y,hy'⟩ := exists_ne (0:W)
    intro he
    have h := hy (A.symm (0,y))
    apply hy'
    simpa [he] using congrArg Prod.snd h.symm
  filter_upwards [split_tangent h₁ h₂] with t ht
  obtain ⟨z,hz,hx',hy'⟩ := ht
  have he : X z + Y z = z := A.injective (by simp [hx,hy])
  exact ⟨_,_,hx',hy',he.symm ▸ hz,congrArg Prod.snd (hx z),congrArg Prod.fst (hy z)⟩
omit [Nontrivial U] [Nontrivial W] in
theorem product_shift (A : Mat K ≃+ U × W) {l : U → ℝ} {r : W → ℝ}
    (h : ∀ᵐ z ∂volume, f z = l (A z).1 * r (A z).2)
    (hu : (A u).2 = 0) (hv : (A v).1 = 0) (i : ℤ) :
    ∀ᵐ z ∂volume, f (z+i • u) * f (z+i • v) = f z * f (z+i • (u+v)) := by
  filter_upwards [h,ae_move h (i • u),ae_move h (i • v),ae_move h (i • (u+v))]
    with z hz hx hy hw
  rw [hz,hx,hy,hw]
  simp only [map_add,map_zsmul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,hu,hv,
    smul_zero,zero_add,add_zero]
  ring
theorem density_shift {n : ℕ} {c : ℝ} (hn : n ≠ 0) (hc : 0 < c)
    (hd : ∀ᵐ z ∂volume, 0 < (F z).det)
    (he : ∀ᵐ z ∂volume, f z = c / (F z).det^n)
    (h : ∀ᵐ z ∂volume, f (z+u) * f (z+v) = f z * f (z+(u+v))) :
    ∀ᵐ z ∂volume, (F (z+u)).det * (F (z+v)).det = (F z).det * (F (z+(u+v))).det := by
  filter_upwards [hd,ae_move hd u,ae_move hd v,ae_move hd (u+v),
    he,ae_move he u,ae_move he v,ae_move he (u+v),h]
    with z hz hu hv hw ez eu ev ew h
  rw [ez,eu,ev,ew,div_mul_div_comm,div_mul_div_comm] at h
  apply (pow_left_inj₀ (mul_pos hu hv).le (mul_pos hz hw).le hn).mp
  rw [mul_pow,mul_pow]
  exact (mul_left_cancel₀ (mul_pos hc hc).ne'
    ((div_eq_div_iff (by positivity) (by positivity)).mp h)).symm
theorem no_product {n : ℕ} {c : ℝ} (hn : n ≠ 0) (hc : 0 < c)
    (hf : ∀ᵐ t ∂volume, RidgeAt F t) (hd : ∀ᵐ z ∂volume, 0 < (F z).det)
    (hi : Integrable f volume) (he : ∀ᵐ z ∂volume, f z = c / (F z).det^n)
    (A : Mat K ≃+ U × W) {l : U → ℝ} {r : W → ℝ}
    (h : ∀ᵐ z ∂volume, f z = l (A z).1 * r (A z).2) : False := by
  obtain ⟨t,ht,u,v,hu,hv,ht',hx,hy⟩ := (hf.and (tangent_components A)).exists
  have hp : ∀ᵐ z ∂volume, 0 < f z := by
    filter_upwards [he,hd] with z hz hd
    rw [hz]
    exact div_pos hc (pow_pos hd _)
  apply obstruction (G:=fun x => c/x^n) hf hd hi hp he ht hu hv ht'
  intro i
  rw [smul_add]
  exact density_shift hn hc hd he (by simpa only [smul_add] using product_shift A h hx hy i)
end Erdos89.Pencil
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}
-- OffsetDensity
theorem measurableSet_ae_prod [SFinite ν] {p : X × Y → Prop}
    (hp : MeasurableSet {x | p x}) : MeasurableSet {x | ∀ᵐ y ∂ν, p (x,y)} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=ν) hp.compl) measurable_const
def Represents (μ : Measure X) (f : X → Y) (ν : Measure Y) :=
  ∀ p : Y → Prop, MeasurableSet {y | p y} → ((∀ᵐ x ∂μ, p (f x)) ↔ ∀ᵐ y ∂ν, p y)
namespace Represents
variable {f : X → Y} {g : Y → Z}
theorem of_preserving (h : MeasurePreserving f μ ν) : Represents μ f ν := by
  intro p hp
  rw [ae_iff,ae_iff]
  change μ (f ⁻¹' ({y | p y})ᶜ) = 0 ↔ _
  rw [h.measure_preimage hp.compl.nullMeasurableSet]
  rfl
theorem comp (h : Represents μ f ν) (k : Represents ν g ρ) (hg : Measurable g) :
    Represents μ (g ∘ f) ρ := by
  intro p hp
  exact (h (p ∘ g) (hg hp)).trans (k p hp)
theorem congr (h : Represents μ f ν) {f' : X → Y} (he : ∀ᵐ x ∂μ, f x = f' x) :
    Represents μ f' ν := by
  intro p hp
  rw [← h p hp]
  apply eventually_congr
  filter_upwards [he] with x hx
  rw [hx]
theorem prod [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite κ] {g : Z → W}
    (h : Represents μ f ν) (k : Represents ρ g κ) (hf : Measurable f) (hg : Measurable g) :
    Represents (μ.prod ρ) (Prod.map f g) (ν.prod κ) := by
  intro p hp
  have hfg : Measurable (Prod.map f g) := hf.prodMap hg
  rw [Measure.ae_prod_iff_ae_ae (p:=fun x => p (Prod.map f g x)) (hfg hp),Measure.ae_prod_iff_ae_ae hp]
  refine Iff.trans ?_ (h (fun y => ∀ᵐ w ∂κ, p (y,w)) (measurableSet_ae_prod hp))
  apply eventually_congr
  filter_upwards with x
  exact k (fun w => p (f x,w)) (measurable_prodMk_left hp)
end Represents
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}
theorem measurable_imp {p q : X → Prop} (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x → q x} := by
  simp only [imp_iff_not_or]
  exact hp.compl.union hq
theorem ae_iff_and_imp {p q : X → Prop} (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x ↔ q x} := by
  simp only [iff_iff_implies_and_implies,ofPred_and]
  exact (measurable_imp hp hq).inter (measurable_imp hq hp)
namespace Represents
theorem refl (μ : Measure X) : Represents μ id μ := by intro _ _; rfl
theorem map {f : X → Y} (hf : Measurable f) :
    Represents μ f (μ.map f) := of_preserving ⟨hf,rfl⟩
theorem cancel {f : X → Y} {g : Y → Z} (h : Represents μ f ν)
    (k : Represents μ (g ∘ f) ρ) (hg : Measurable g) : Represents ν g ρ := by
  intro p hp
  exact (h (p ∘ g) (hg hp)).symm.trans (k p hp)
set_option maxHeartbeats 1600000 in
theorem fiber_imp [SFinite ν] [SFinite ρ] {f : X → Y → Z}
    (h : Represents (μ.prod ν) (fun z => (z.1,f z.1 z.2)) (μ.prod ρ))
    (hf : Measurable (fun z : X × Y => f z.1 z.2)) {p : X × Z → Prop}
    (hp : MeasurableSet {z | p z}) :
    ∀ᵐ x ∂μ, (∀ᵐ y ∂ν, p (x,f x y)) ↔ (∀ᵐ z ∂ρ, p (x,z)) := by
  let l := fun x => ∀ᵐ y ∂ν, p (x,f x y)
  let r := fun x => ∀ᵐ z ∂ρ, p (x,z)
  have hp' : MeasurableSet {z : X × Y | p (z.1,f z.1 z.2)} :=
    (measurable_fst.prodMk hf) hp
  have hl : MeasurableSet {x | l x} :=
    measurableSet_ae_prod (p:=fun z => p (z.1,f z.1 z.2)) hp'
  have hr : MeasurableSet {x | r x} := measurableSet_ae_prod hp
  have he (q : X → Prop) (hq : MeasurableSet {x | q x}) :
      (∀ᵐ x ∂μ, q x → l x) ↔ ∀ᵐ x ∂μ, q x → r x := by
    have h₁ := measurable_imp (p:=fun z : X × Y => q z.1) (measurable_fst hq) hp'
    have h₂ := measurable_imp (p:=fun z : X × Z => q z.1) (measurable_fst hq) hp
    have hw := h (fun z => q z.1 → p z) h₂
    rw [Measure.ae_prod_iff_ae_ae h₁,Measure.ae_prod_iff_ae_ae h₂] at hw
    simp only [eventually_imp_distrib_left] at hw
    exact hw
  filter_upwards [(he l hl).mp (by simp),(he r hr).mpr (by simp)] with x hx hy
  exact ⟨hx,hy⟩
end Represents
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {μ ν : Measure (Row K)} {r s : K}
    {p : Row K → Prop}
def Shear (μ ν : Measure (Row K)) (r : K) : Prop :=
  ∃ ρ : Measure (Row K), SFinite ρ ∧
    Represents (μ.prod ν) (fun z => (z.1,z.2+r • z.1)) (μ.prod ρ)
abbrev Pair (K : Type) := Row K × Row K
def delta (x : Pair K) := x.1 - x.2
theorem delta_cont : Continuous (delta (K:=K)) := continuous_fst.sub continuous_snd
theorem Shear.translate [SFinite ν] (h : Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b + r • (y-x))) := by
  obtain ⟨ρ,hρ,h⟩ := h
  have hm : Measurable (fun z : Pair K => z.2+r • z.1) := by fun_prop
  have hi := h.fiber_imp (f:=fun a b => b+r • a) hm (p:=fun z => p (z.2-r • z.1))
    ((show Measurable (fun z : Pair K => z.2-r • z.1) by fun_prop) hp)
  filter_upwards [hi] with x hx
  have hu := h.fiber_imp (f:=fun a b => b+r • a) hm (p:=fun z => p (z.2-r • x))
    ((show Measurable (fun z : Pair K => z.2-r • x) by fun_prop) hp)
  filter_upwards [hu] with y hy
  simp only [add_sub_cancel_right] at hx
  rw [hx,← hy]
  simp only [smul_sub,add_sub_assoc]
theorem Shear.single [SFinite μ] [SFinite ν] (h : Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ x ∂μ.prod μ, (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b+r • delta x)) := by
  have hm : MeasurableSet {x : Pair K | (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b+r • delta x))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : Pair K × Row K => p (z.2+r • delta z.1))
    exact (show Measurable (fun z : Pair K × Row K => z.2+r • delta z.1) by unfold delta; fun_prop) hp
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact (Measure.ae_ae_comm hm).mpr (h.translate hp)
abbrev Quad (K : Type) := Pair K × Pair K
def shift (a : Row K) (d : Quad K) (b : Row K) :=
  b + a.2 • delta d.2 + a.1 • delta d.1
theorem Shear.double [SFinite μ] [SFinite ν] (h : Shear μ ν r) (k : Shear μ ν s)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift (r,s) d b)) := by
  have hm : MeasurableSet {d : Quad K |
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift (r,s) d b))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : Quad K × Row K => p (shift (r,s) z.1 z.2))
    exact (show Measurable (fun z : Quad K × Row K => shift (r,s) z.1 z.2) by
      unfold shift delta; fun_prop) hp
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [h.single hp] with x hx
  filter_upwards [k.single (p:=fun b => p (b+r • delta x))
    ((show Measurable (fun b => b+r • delta x) by fun_prop) hp)] with y hy
  exact hx.trans hy
set_option maxHeartbeats 1600000 in
theorem all_shifts [SFinite μ] [SFinite ν] (h : ∀ᵐ r ∂volume, Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ), (∀ᵐ b ∂ν, p b) ↔
      (∀ᵐ a ∂(volume : Measure (Row K)), ∀ᵐ b ∂ν, p (shift a d b)) := by
  have hm : MeasurableSet {z : Row K × Quad K |
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift z.1 z.2 b))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : (Row K × Quad K) × Row K => p (shift z.1.1 z.1.2 z.2))
    exact (show Measurable (fun z : (Row K × Quad K) × Row K => shift z.1.1 z.1.2 z.2) by
      unfold shift delta; fun_prop) hp
  have hh : ∀ᵐ a ∂(volume : Measure (Row K)), ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift a d b)) := by
    have hh' : MeasurableSet {a : Row K | ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
        (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift a d b))} := measurableSet_ae_prod hm
    apply (Measure.ae_prod_iff_ae_ae hh').mpr
    filter_upwards [h] with r hr
    filter_upwards [h] with s hs
    exact hr.double hs hp
  filter_upwards [(Measure.ae_ae_comm (p:=fun a d => (∀ᵐ b ∂ν, p b) ↔
    (∀ᵐ b ∂ν, p (shift a d b))) hm).mp hh] with d hd
  exact eventually_const.symm.trans (eventually_congr hd)
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {μ ν : Measure (Row K)} {r s : K}
    {p : Row K → Prop}
section Haar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m₀ : Measure E} [m₀.IsAddHaarMeasure]
theorem linear_ae (e : E ≃ₗ[ℝ] E) {p : E → Prop} :
    (∀ᵐ x ∂m₀, p (e x)) ↔ ∀ᵐ x ∂m₀, p x := by
  rw [ae_iff,ae_iff]
  change m₀ (e ⁻¹' {x | ¬p x}) = 0 ↔ _
  rw [Measure.addHaar_preimage_linearEquiv,← LinearEquiv.coe_det,mul_eq_zero,
    or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (Units.ne_zero _)))]
theorem Represents.linear (e : E ≃ₗ[ℝ] E) : Represents m₀ e m₀ :=
  fun _ _ => linear_ae e
end Haar
def Full (μ : Measure (Row K)) :=
  ∀ f : Row K →ₗ[K] K, f ≠ 0 → ∀ c : K, ¬∀ᵐ x ∂μ, f x = c
theorem Full.choose [SFinite μ] [NeZero μ] (h : Full μ) {p : Pair K → Prop}
    (hp : ∀ᵐ x ∂μ.prod μ, p x) (f : Row K →ₗ[K] K) (hf : f ≠ 0) :
    ∃ x, p x ∧ f (delta x) ≠ 0 := by
  by_contra! he
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  apply h f hf (f x)
  filter_upwards [hx] with y hy
  exact (sub_eq_zero.mp ((map_sub f x y).symm.trans (he _ hy))).symm
def area (x : Row K) : Row K →ₗ[K] K where
  toFun y := x.1*y.2 - x.2*y.1
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring
theorem area_ne {x : Row K} (hx : x ≠ 0) : area x ≠ 0 := by
  intro he
  have h₁ := DFunLike.congr_fun he (0,1)
  have h₂ := DFunLike.congr_fun he (1,0)
  simp [area] at h₁ h₂
  exact hx (Prod.ext h₁ h₂)
theorem Full.directions [SFinite μ] [NeZero μ] (h : Full μ) {p : Quad K → Prop}
    (hp : ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ), p d) :
    ∃ d, p d ∧ area (delta d.1) (delta d.2) ≠ 0 := by
  obtain ⟨x,hx,h₁⟩ := h.choose (Measure.ae_ae_of_ae_prod hp)
    (area (1,0)) (area_ne (by simp))
  have hn : delta x ≠ 0 := fun he => h₁ (by rw [he,map_zero])
  obtain ⟨y,hy,h₂⟩ := h.choose hx (area (delta x)) (area_ne hn)
  exact ⟨(x,y),hy,h₂⟩
def combine (x y : Row K) : Row K →ₗ[K] Row K where
  toFun a := a.2 • y + a.1 • x
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_eq_mul,mul_smul,RingHom.id_apply]
theorem combine_bij {x y : Row K} (h : area x y ≠ 0) :
    Function.Bijective (combine x y) := by
  suffices hh : Function.Injective (combine x y) from ⟨hh,LinearMap.surjective_of_injective hh⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  have e₁ := congrArg (area y) ha
  have e₂ := congrArg (area x) ha
  change area y (a.2 • y+a.1 • x) = area y 0 at e₁
  change area x (a.2 • y+a.1 • x) = area x 0 at e₂
  have e (z : Row K) : area z z = 0 := sub_eq_zero.mpr (mul_comm ..)
  have h' : area y x ≠ 0 := by
    rw [show area y x = -(area x y) from by simp [area]; ring]
    exact neg_ne_zero.mpr h
  simp only [map_add,map_smul,map_zero,e,mul_zero,zero_add,add_zero,smul_eq_mul] at e₁ e₂
  exact Prod.ext (eq_zero_of_ne_zero_of_mul_right_eq_zero h' e₁)
    (eq_zero_of_ne_zero_of_mul_right_eq_zero h e₂)
theorem good_shift {d : Quad K} (hd : area (delta d.1) (delta d.2) ≠ 0)
    (b : Row K) : Represents volume (fun a => shift a d b) volume := by
  let e := (LinearEquiv.ofBijective _ (combine_bij hd)).restrictScalars ℝ
  have hh := (Represents.linear (m₀:=volume) e).comp
    (Represents.of_preserving (measurePreserving_add_left volume b))
    (measurable_const.add measurable_id)
  apply hh.congr
  filter_upwards with a
  change b + (a.2 • delta d.2 + a.1 • delta d.1) = _
  rw [shift,add_assoc]
theorem Full.volume [SFinite μ] [SFinite ν] [NeZero μ] [NeZero ν] (h : Full μ)
    (hs : ∀ᵐ r ∂volume, Shear μ ν r) : Represents ν id volume := by
  intro p hp
  obtain ⟨d,he,hd⟩ := h.directions (all_shifts hs hp)
  have hs' : MeasurableSet {z : Row K × Row K | p (shift z.1 d z.2)} :=
    (show Measurable (fun z : Row K × Row K => shift z.1 d z.2) by unfold shift delta; fun_prop) hp
  apply he.trans
  rw [Measure.ae_ae_comm hs']
  refine Iff.trans ?_ (eventually_const (f:=ae ν))
  apply eventually_congr
  filter_upwards with b
  exact good_shift hd b p hp
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}
def offsets (u v : K) (z : Mat K) := (normal u z,normal v z)
def marginal (μ : Measure (Mat K)) (u : K) := μ.map (normal u)
theorem normal_cont (u : K) : Continuous (normal u) :=
  show Continuous (fun z : Mat K => z.2-u • z.1) by fun_prop
theorem offsets_cont (u v : K) : Continuous (offsets u v) :=
  (normal_cont u).prodMk (normal_cont v)
instance marginalFinite [IsFiniteMeasure μ] : IsFiniteMeasure (marginal μ u) := by
  unfold marginal
  infer_instance
instance marginalNz [NeZero μ] : NeZero (marginal μ u) :=
  ⟨(Measure.map_ne_zero_iff (normal_cont u).measurable.aemeasurable).mpr (NeZero.ne _)⟩
def Decoupled (μ : Measure (Mat K)) (u v : K) :=
  Represents μ (offsets u v) ((marginal μ u).prod (marginal μ v))
def Nonflat (μ : Measure (Mat K)) :=
  ∀ f : Row K →ₗ[K] K, f ≠ 0 → ∀ a b : K, ¬∀ᵐ z ∂μ, f z.1 = a ∧ f z.2 = b
theorem norm_combo (u v t : K) (z : Mat K) :
    (v-u) • normal t z = (v-t) • normal u z + (t-u) • normal v z := by
  simp only [normal_apply]
  module
theorem units_ae (u : K) : ∀ᵐ v ∂volume, v ≠ u := by simp [ae_iff]
theorem marginal_eq {p : Row K → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂marginal μ t, p x) ↔ ∀ᵐ z ∂μ, p (normal t z) :=
  ae_map_iff (normal_cont t).measurable.aemeasurable hp
theorem scalar_offset (f : Row K →ₗ[K] K) (t : K) (z : Mat K) :
    f (normal t z) = f z.2 - t*f z.1 := by rw [normal_apply,map_sub,map_smul,smul_eq_mul]
theorem distinct_rows (h : Nonflat μ) (f : Row K →ₗ[K] K) (hf : f ≠ 0)
    (htu : u ≠ t) {a b : K} (ha : ∀ᵐ z ∂μ, f (normal t z) = a)
    (hb : ∀ᵐ z ∂μ, f (normal u z) = b) : False := by
  apply h f hf ((a-b)/(u-t)) (a+t*((a-b)/(u-t)))
  filter_upwards [ha,hb] with z ha hb
  rw [scalar_offset] at ha hb
  have he : f z.1 = (a-b)/(u-t) := by
    rw [eq_div_iff (sub_ne_zero.mpr htu)]
    linear_combination ha - hb
  exact ⟨he,by rw [← he]; linear_combination ha⟩
set_option maxHeartbeats 1600000 in
theorem full_offset [IsFiniteMeasure μ] [NeZero μ]
    (h : Nonflat μ) (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) (t : K) :
    Full (marginal μ t) := by
  obtain ⟨u,hu,htu⟩ := (ht.and (units_ae t)).exists
  obtain ⟨v,hv,htv⟩ := (hu.and (units_ae t)).exists
  intro f hf c hc
  have hm := f.continuous_of_finiteDimensional.measurable
  have hh := (marginal_eq (μ:=μ) (t:=t) (p:=fun x => f x = c)
    (measurableSet_eq_fun hm measurable_const)).mp hc
  let P := fun x : Mat K => (v-u)*c = (v-t)*f x.1 + (t-u)*f x.2
  have he : ∀ᵐ x ∂(marginal μ u).prod (marginal μ v), P x := by
    apply (hv P (measurableSet_eq_fun measurable_const (by fun_prop))).mp
    filter_upwards [hh] with z hz
    have h' := congrArg f (norm_combo u v t z)
    simp only [map_add,map_smul,smul_eq_mul,hz] at h'
    exact h'
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)).exists
  let b := ((v-u)*c - (t-u)*f y)/(v-t)
  apply distinct_rows h f hf htu (b:=b) hh
  apply (marginal_eq (μ:=μ) (t:=u) (p:=fun x => f x = b)
    (measurableSet_eq_fun hm measurable_const)).mp
  filter_upwards [hy] with x hx
  change (v-u)*c = (v-t)*f x + (t-u)*f y at hx
  rw [show b = _ from rfl,eq_div_iff (sub_ne_zero.mpr htv),mul_comm]
  exact (eq_sub_iff_add_eq.mpr hx.symm)
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}
theorem affine_ae (a : K) {b : K} (hb : b ≠ 0)
    {p : K → Prop} (hp : ∀ᵐ t ∂volume, p t) : ∀ᵐ t ∂volume, p ((t+a)/b) := by
  let l := (LinearEquiv.smulOfNeZero K K b⁻¹ (inv_ne_zero hb)).restrictScalars ℝ
  have he : ∀ᵐ x ∂volume, p (l x) := (linear_ae l).mpr hp
  filter_upwards [ae_move he a] with t ht
  rw [div_eq_mul_inv,mul_comm]
  exact ht
theorem generic_parameter (u : K) {p : K → Prop} (hp : ∀ᵐ t ∂volume, p t) :
    ∀ᵐ v ∂volume, ∀ᵐ r ∂volume, p ((v+r*u)/(1+r)) := by
  obtain ⟨S,hs,hm,he⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hu : ∀ᵐ t ∂volume, t ∉ S := by simpa [ae_iff] using he
  have hm' : MeasurableSet {x : K × K | (x.1+x.2*u)/(1+x.2) ∉ S} :=
    (show Measurable (fun x : K × K => (x.1+x.2*u)/(1+x.2)) by fun_prop) hm.compl
  suffices hw : ∀ᵐ v ∂volume, ∀ᵐ r ∂volume, (v+r*u)/(1+r) ∉ S from
    hw.mono fun _ h => h.mono fun _ hy => by_contra fun hz => hy (hs hz)
  apply (Measure.ae_ae_comm (p:=fun v r => (v+r*u)/(1+r) ∉ S) hm').mpr
  filter_upwards [units_ae (-1:K)] with r hr
  exact affine_ae _ (by simpa [add_comm] using sub_ne_zero.mpr hr) hu
theorem shear_eq (u v : K) (hr : 1+r ≠ 0) (z : Mat K) :
    normal v z + r • normal u z = (1+r) • normal ((v+r*u)/(1+r)) z := by
  simp only [normal_apply,smul_sub,smul_smul]
  rw [mul_div_cancel₀ _ hr]
  module
theorem shear_of_third [IsFiniteMeasure μ] (h : Decoupled μ u v)
    (hr : 1+r ≠ 0) (h' : Decoupled μ u ((v+r*u)/(1+r))) :
    Shear (marginal μ u) (marginal μ v) r := by
  let w := (v+r*u)/(1+r)
  let f := fun x : Row K => (1+r) • x
  have hf : Measurable f := by unfold f; fun_prop
  let ρ := (marginal μ w).map f
  refine ⟨ρ,by unfold ρ; infer_instance,?_⟩
  let g := fun z : Mat K => (z.1,z.2+r • z.1)
  apply Represents.cancel (g:=g) h _ (by unfold g; fun_prop)
  have ht := (Represents.refl (marginal μ u)).prod
    (Represents.map (μ:=marginal μ w) hf) measurable_id hf
  apply (Represents.comp h' ht (measurable_id.prodMap hf)).congr
  filter_upwards with z
  exact Prod.ext rfl (shear_eq u v hr z).symm
theorem offset_volume [IsFiniteMeasure μ] [NeZero μ] (h : Nonflat μ)
    (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) :
    ∀ᵐ v ∂volume, Represents (marginal μ v) id volume := by
  obtain ⟨u,hu⟩ := ht.exists
  filter_upwards [hu,generic_parameter u hu] with v hv hh
  apply (full_offset h ht u).volume
  filter_upwards [hh,units_ae (-1:K)] with r hr he
  exact shear_of_third hv (by simpa [add_comm] using sub_ne_zero.mpr he) hr
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}
def pairLinear (u v : K) : Mat K →ₗ[K] Mat K where
  toFun := offsets u v
  map_add' := by intro x y; simp only [offsets,map_add];rfl
  map_smul' := by
    intro r z
    simp only [offsets,normal_apply,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> module
theorem pairBij (h : u ≠ v) : Function.Bijective (pairLinear u v) := by
  suffices hi : Function.Injective (pairLinear u v) from ⟨hi,LinearMap.surjective_of_injective hi⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  have hu : z.2 = u • z.1 := sub_eq_zero.mp (congrArg Prod.fst hz)
  have hv : z.2 = v • z.1 := sub_eq_zero.mp (congrArg Prod.snd hz)
  have hx : (u-v) • z.1 = 0 := by rw [sub_smul,← hu,← hv,sub_self]
  have he := (smul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr h)
  exact Prod.ext he (hu.trans (by rw [he,smul_zero];rfl))
def coordinates (h : u ≠ v) := (LinearEquiv.ofBijective _ (pairBij h)).restrictScalars ℝ
theorem point_class [IsFiniteMeasure μ] [NeZero μ] (h : Nonflat μ)
    (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) :
    Represents μ id volume := by
  have hv := offset_volume h ht
  obtain ⟨u,hu,hu'⟩ := (ht.and hv).exists
  obtain ⟨v,hv,hv',he⟩ := (hu.and (hv.and (units_ae u))).exists
  let e := coordinates he.symm
  have hp : Represents μ e volume :=
    Represents.comp (f:=offsets u v) (g:=Prod.map id id) hv
      (hu'.prod hv' measurable_id measurable_id) (measurable_id.prodMap measurable_id)
  have hk := hp.comp (Represents.linear e.symm) e.symm.continuous_of_finiteDimensional.measurable
  exact hk.congr (Eventually.of_forall e.symm_apply_apply)
section Density
variable {X : Type*} [MeasurableSpace X] {m n : Measure X}
theorem Represents.ac (h : Represents m id n) : m ≪ n := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs he
  have hf := h (fun x => x ∉ s) hs.compl
  simpa [ae_iff] using hf.mpr (by simpa [ae_iff] using he)
theorem Represents.reverse (h : Represents m id n) : Represents n id m :=
  fun p hp => (h p hp).symm
def density (m n : Measure X) (x : X) := (m.rnDeriv n x).toReal
theorem density_integrable [IsFiniteMeasure m] : Integrable (density m n) n :=
  Measure.integrable_toReal_rnDeriv
end Density
end Erdos89.Pencil
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}
open MeasurableSpace
-- GraphLaw
def tests (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :=
  generateSetAlgebra (countableGeneratingSet X)
theorem tests_countable (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    (tests X).Countable := countable_generateSetAlgebra countable_countableGeneratingSet
theorem tests_generate (X : Type*) [m : MeasurableSpace X] [CountablyGenerated X] :
    generateFrom (tests X) = m := by
  rw [tests,generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]
theorem tests_meas [CountablyGenerated X] {A : Set X} (h : A ∈ tests X) : MeasurableSet A := by
  rw [← tests_generate X]
  exact measurableSet_generateFrom h
theorem tests_pi [CountablyGenerated X] : IsPiSystem (tests X) :=
  fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
theorem tests_univ [CountablyGenerated X] : univ ∈ tests X :=
  isSetAlgebra_generateSetAlgebra.univ_mem
theorem tests_eq [CountablyGenerated X] {m n : Measure X} (hm : m univ ≠ ∞)
    (he : ∀ A ∈ tests X, m A = n A) : m = n :=
  Measure.ext_of_generateFrom_of_iUnion (tests X) (fun _ => univ)
    (tests_generate X).symm tests_pi (Set.iUnion_const _) (fun _ => tests_univ) (fun _ => hm) he
theorem tests_prod_eq [CountablyGenerated X] {m n : Measure (X × X)}
    (hm : m univ ≠ ∞)
    (he : ∀ A ∈ tests X, ∀ B ∈ tests X, m (A ×ˢ B) = n (A ×ˢ B)) : m = n := by
  have hs : IsCountablySpanning (tests X) := ⟨fun _ => univ,fun _ => tests_univ,Set.iUnion_const _⟩
  have hg := generateFrom_prod_eq hs hs
  rw [tests_generate] at hg
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) hg (tests_pi.prod tests_pi)
    (Set.iUnion_const _) _ (fun _ => hm)
  · intro s h
    obtain ⟨A,hA,B,hB,rfl⟩ := h
    exact he A hA B hB
  exact fun _ => ⟨univ,tests_univ,univ,tests_univ,univ_prod_univ⟩
theorem ae_measures_equal [CountablyGenerated Y] {M N : X → Measure Y}
    (hf : ∀ᵐ x ∂μ, M x univ ≠ ∞)
    (h : ∀ A, MeasurableSet A → ∀ᵐ x ∂μ, M x A = N x A) :
    M =ᵐ[μ] N := by
  have ht : ∀ᵐ x ∂μ, ∀ A ∈ tests Y, M x A = N x A :=
    (ae_ball_iff (tests_countable Y)).mpr fun _ ha => h _ (tests_meas ha)
  filter_upwards [hf,ht] with x hx ht
  exact tests_eq hx ht
theorem ae_prod_measures_equal [CountablyGenerated Y] {M N : X → Measure (Y × Y)}
    (hf : ∀ᵐ x ∂μ, M x univ ≠ ∞)
    (h : ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
      ∀ᵐ x ∂μ, M x (A ×ˢ B) = N x (A ×ˢ B)) :
    M =ᵐ[μ] N := by
  have ht : ∀ᵐ x ∂μ, ∀ A ∈ tests Y, ∀ B ∈ tests Y,
      M x (A ×ˢ B) = N x (A ×ˢ B) := by
    rw [ae_ball_iff (tests_countable Y)]
    intro A hA
    rw [ae_ball_iff (tests_countable Y)]
    exact fun _ hB => h _ (tests_meas hA) _ (tests_meas hB)
  filter_upwards [hf,ht] with x hx ht
  exact tests_prod_eq hx ht
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}
open MeasurableSpace
def Slices (μ : Measure X) (L : Measure (X × Y)) (A : X → Measure Y) : Prop :=
  ∀ s : Set Y, MeasurableSet s → Measurable (fun t => A t s) ∧
    ∀ U : Set X, MeasurableSet U → L (U ×ˢ s) = ∫⁻ t in U, A t s ∂μ
variable {L : Measure (X × Y)} {A : X → Measure Y}
    {B : X × X → Measure (Y × Y)}
theorem Slices.total (h : Slices μ L A) (s : Set Y) (hs : MeasurableSet s) :
    (∫⁻ t, A t s ∂μ) = L (univ ×ˢ s) := by
  simpa using ((h s hs).2 univ MeasurableSet.univ).symm
theorem Slices.finite [IsFiniteMeasure L] (h : Slices μ L A) :
    ∀ᵐ t ∂μ, IsFiniteMeasure (A t) := by
  have h' := ae_lt_top (μ:=μ) (h univ MeasurableSet.univ).1 (by
    rw [h.total _ MeasurableSet.univ]
    exact measure_ne_top _ _)
  exact h'.mono fun _ ht => ⟨ht⟩
def interleave (z : (X × Y) × (X × Y)) := ((z.1.1,z.2.1),(z.1.2,z.2.2))
theorem interleave_meas :
    Measurable (interleave (X:=X) (Y:=Y)) := by unfold interleave; fun_prop
set_option maxHeartbeats 1600000 in
theorem Slices.rect [SFinite μ] [IsFiniteMeasure L] (h : Slices μ L A)
    (h' : Slices (μ.prod μ) ((L.prod L).map interleave) B)
    (s t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∀ᵐ x ∂μ.prod μ, A x.1 s * A x.2 t = B x (s ×ˢ t) := by
  have hm := (h s hs).1
  have hn := (h t ht).1
  have hh := (hm.comp measurable_fst).mul (hn.comp measurable_snd)
  apply ae_eq_of_setLIntegral_prod_eq (μ:=μ.prod μ) (f:=fun x => A x.1 s*A x.2 t)
    (g:=fun x => B x (s ×ˢ t)) hh.aemeasurable (h' _ (hs.prod ht)).1.aemeasurable
  · rw [lintegral_prod_mul hm.aemeasurable hn.aemeasurable,h.total s hs,h.total t ht]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  intro U hU V hV
  rw [← (h' _ (hs.prod ht)).2 _ (hU.prod hV),Measure.map_apply interleave_meas
    ((hU.prod hV).prod (hs.prod ht))]
  have he : interleave ⁻¹' ((U ×ˢ V) ×ˢ s ×ˢ t) = (U ×ˢ s) ×ˢ V ×ˢ t := by
    ext z
    simp only [Set.mem_preimage,interleave,mem_prod]
    tauto
  rw [he,Measure.prod_prod,(h s hs).2 _ hU,(h t ht).2 _ hV,← Measure.prod_restrict]
  exact lintegral_prod_mul hm.aemeasurable hn.aemeasurable
theorem Slices.pairs [SFinite μ] [IsFiniteMeasure L] [CountablyGenerated Y]
    (h : Slices μ L A) (h' : Slices (μ.prod μ) ((L.prod L).map interleave) B) :
    ∀ᵐ x ∂μ.prod μ, (A x.1).prod (A x.2) = B x := by
  have hx : ∀ᵐ x ∂μ.prod μ, IsFiniteMeasure (A x.1) ∧ IsFiniteMeasure (A x.2) :=
    (Measure.quasiMeasurePreserving_fst.ae h.finite).and
      (Measure.quasiMeasurePreserving_snd.ae h.finite)
  refine ae_prod_measures_equal (M:=fun x : X × X => (A x.1).prod (A x.2)) (N:=B) ?_ ?_
  · filter_upwards [hx] with x hh
    obtain ⟨h₁,h₂⟩ := hh
    exact measure_ne_top _ _
  intro s hs t ht
  filter_upwards [hx,h.rect h' s t hs ht] with x hx he
  obtain ⟨h₁,h₂⟩ := hx
  exact (Measure.prod_prod ..).trans he
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}
def slice (ρ : Measure Z) (g : X × Z → Y) (w : X × Z → ℝ≥0∞) (t : X) :=
  (ρ.withDensity (fun z => w (t,z))).map (fun z => g (t,z))
def labeled (μ : Measure X) (ρ : Measure Z) (g : X × Z → Y) (w : X × Z → ℝ≥0∞) :=
  ((μ.prod ρ).withDensity w).map (fun x => (x.1,g x))
variable {g : X × Z → Y} {w : X × Z → ℝ≥0∞}
theorem slice_eval (hg : Measurable g) (t : X) {s : Set Y} (hs : MeasurableSet s) :
    slice ρ g w t s = ∫⁻ z, (g ⁻¹' s).indicator w (t,z) ∂ρ := by
  have hm : Measurable (fun z => g (t,z)) := hg.comp measurable_prodMk_left
  rw [slice,Measure.map_apply hm hs,withDensity_apply _ (hm hs),← lintegral_indicator (hm hs)]
  rfl
theorem labeled_slices [SFinite μ] [SFinite ρ] (hg : Measurable g) (hw : Measurable w) :
    Slices μ (labeled μ ρ g w) (slice ρ g w) := by
  intro s hs
  have he : (fun t => slice ρ g w t s) =
      fun t => ∫⁻ z, (g ⁻¹' s).indicator w (t,z) ∂ρ := funext fun _ => slice_eval hg _ hs
  have hm := hw.indicator (hg hs)
  refine ⟨he.symm ▸ hm.lintegral_prod_right',?_⟩
  intro U hU
  have h : Measurable (fun x => (x.1,g x)) := measurable_fst.prodMk hg
  rw [labeled,Measure.map_apply h (hU.prod hs),withDensity_apply _ (h (hU.prod hs))]
  have he' : (fun x => (x.1,g x)) ⁻¹' (U ×ˢ s) = (g ⁻¹' s) ∩ (U ×ˢ univ) := by
    ext x
    simp [and_comm]
  rw [he',← Measure.restrict_restrict (hg hs),← lintegral_indicator (hg hs),
    setLIntegral_prod _ hm.aemeasurable]
  simp only [Measure.restrict_univ,slice_eval hg _ hs]
theorem Represents.weight {w : X → ℝ≥0∞}
    (hw : Measurable w) (hp : ∀ᵐ x ∂μ, w x ≠ 0) :
    Represents μ id (μ.withDensity w) := by
  intro p _
  exact ⟨fun h => (withDensity_absolutelyContinuous μ w).ae_le h,
    fun h => (withDensity_absolutelyContinuous' hw.aemeasurable hp).ae_le h⟩
theorem slice_rep (t : X) (hg : Measurable g) (hw : Measurable w)
    (hp : ∀ᵐ z ∂ρ, w (t,z) ≠ 0) :
    Represents ρ (fun z => g (t,z)) (slice ρ g w t) := by
  have hm : Measurable (fun z => g (t,z)) := hg.comp measurable_prodMk_left
  have h : Measurable (fun z => w (t,z)) := hw.comp measurable_prodMk_left
  exact (Represents.weight h hp).comp (Represents.map hm) hm
theorem Represents.transfer {f : X → Y} {m : Measure Y} (h : Represents μ f ν)
    (h' : Represents μ f m) : Represents ν id m :=
  fun p hp => (h p hp).symm.trans (h' p hp)
theorem Represents.to_map {f : X → Y} (h : Represents μ f ν)
    (hf : Measurable f) : Represents ν id (μ.map f) :=
  h.transfer (Represents.map hf)
theorem Represents.trans {f : X → Y} {m : Measure Y} (h : Represents μ f ν)
    (h' : Represents ν id m) : Represents μ f m :=
  fun p hp => (h p hp).trans (h' p hp)
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}
def singleMap (Z : Ω → Mat K) (x : K × Ω) := normal x.1 (Z x.2)
def doubleMap (Z : Ω → Mat K) (x : Row K × Ω) :=
  offsets x.1.1 x.1.2 (Z x.2)
theorem single_meas (hz : Measurable Z) : Measurable (singleMap Z) := by
  unfold singleMap
  simp only [normal_apply]
  fun_prop
theorem double_meas (hz : Measurable Z) : Measurable (doubleMap Z) := by
  unfold doubleMap offsets
  simp only [normal_apply]
  fun_prop
def labels (m : Measure Ω) (Z : Ω → Mat K) (w : K × Ω → ℝ≥0∞) :=
  labeled volume m (singleMap Z) w
def singleSlice (m : Measure Ω) (Z : Ω → Mat K) (w : K × Ω → ℝ≥0∞) :=
  slice m (singleMap Z) w
def doubleSlice (m : Measure Ω) (Z : Ω → Mat K) (j : Row K × Ω → ℝ≥0∞) :=
  slice m (doubleMap Z) j
structure IndependentLabels (m : Measure Ω) (Z : Ω → Mat K) (w : K × Ω → ℝ≥0∞)
    (j : Row K × Ω → ℝ≥0∞) : Prop where
  point : Measurable Z
  one : Measurable w
  two : Measurable j
  nonzero : ∀ᵐ x ∂(volume : Measure K).prod m, w x ≠ 0
  nonzero₂ : ∀ᵐ x ∂(volume : Measure (Row K)).prod m, j x ≠ 0
  finite : IsFiniteMeasure (labels m Z w)
  product : labeled volume m (doubleMap Z) j =
    ((labels m Z w).prod (labels m Z w)).map interleave
namespace IndependentLabels
variable [IsFiniteMeasure m] (h : IndependentLabels m Z w j)
include h
theorem slices : Slices volume (labels m Z w) (singleSlice m Z w) :=
  labeled_slices (single_meas h.point) h.one
theorem cut :
    ∀ᵐ t ∂(volume : Measure (Row K)),
      (singleSlice m Z w t.1).prod (singleSlice m Z w t.2) = doubleSlice m Z j t := by
  have := h.finite
  apply h.slices.pairs
  rw [← h.product]
  exact labeled_slices (double_meas h.point) h.two
theorem marginal_class : ∀ᵐ t ∂volume, IsFiniteMeasure (singleSlice m Z w t) ∧
    Represents (singleSlice m Z w t) id (marginal (m.map Z) t) := by
  have := h.finite
  filter_upwards [h.slices.finite,Measure.ae_ae_of_ae_prod h.nonzero] with t ht he
  refine ⟨ht,?_⟩
  rw [marginal,Measure.map_map (normal_cont t).measurable h.point]
  exact (slice_rep t (single_meas h.point) h.one he).to_map
    ((normal_cont _).measurable.comp h.point)
theorem decoupled : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled (m.map Z) u v := by
  apply Measure.ae_ae_of_ae_prod (p:=fun x : Row K => Decoupled (m.map Z) x.1 x.2)
  filter_upwards [h.cut,Measure.ae_ae_of_ae_prod h.nonzero₂,
    Measure.quasiMeasurePreserving_fst.ae h.marginal_class,
    Measure.quasiMeasurePreserving_snd.ae h.marginal_class] with t ht hj hu hv
  obtain ⟨h₁,hu⟩ := hu
  obtain ⟨h₂,hv⟩ := hv
  have hs : Represents m (offsets t.1 t.2 ∘ Z) (doubleSlice m Z j t) :=
    slice_rep t (double_meas h.point) h.two hj
  rw [← ht] at hs
  have he := hs.trans (hu.prod hv measurable_id measurable_id)
  exact (Represents.map h.point).cancel he (offsets_cont _ _).measurable
theorem volume_class [NeZero m] (hz : Nonflat (m.map Z)) : Represents (m.map Z) id volume := by
  have : NeZero (m.map Z) := ⟨(Measure.map_ne_zero_iff h.point.aemeasurable).mpr (NeZero.ne _)⟩
  exact point_class hz h.decoupled
end IndependentLabels
end Erdos89.Pencil
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}
variable {L : Measure (X × Y)} {A : X → Measure Y}
-- LabelRigidity
theorem Slices.unique [SigmaFinite μ] [IsFiniteMeasure L]
    [MeasurableSpace.CountablyGenerated Y] {B : X → Measure Y}
    (h : Slices μ L A) (h' : Slices μ L B) : A =ᵐ[μ] B := by
  apply ae_measures_equal (h.finite.mono fun x hx => measure_ne_top _ _)
  intro s hs
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (h s hs).1 (h' s hs).1
  intro t ht _
  rw [← (h s hs).2 t ht,← (h' s hs).2 t ht]
theorem Slices.density [SFinite μ] [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Slices μ ((μ.prod ν).withDensity f) (fun x => ν.withDensity (fun y => f (x,y))) := by
  intro s hs
  constructor
  · simp only [withDensity_apply _ hs]
    exact hf.lintegral_prod_right'
  intro U hU
  rw [withDensity_apply f (hU.prod hs),setLIntegral_prod _ hf.aemeasurable]
  simp only [withDensity_apply _ hs]
theorem labeled_integral [SFinite μ] [SFinite ρ]
    {g : X × Z → Y} {w : X × Z → ℝ≥0∞} (hg : Measurable g) (hw : Measurable w)
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    labeled μ ρ g w s = ∫⁻ t, slice ρ g w t (Prod.mk t ⁻¹' s) ∂μ := by
  let f := fun x : X × Z => (x.1,g x)
  have hf : Measurable f := measurable_fst.prodMk hg
  rw [labeled,Measure.map_apply hf hs,withDensity_apply _ (hf hs),
    ← lintegral_indicator (hf hs),lintegral_prod _ (hw.indicator (hf hs)).aemeasurable]
  apply lintegral_congr
  intro x
  rw [slice_eval hg x (measurable_prodMk_left hs)]
  rfl
set_option maxHeartbeats 1600000 in
theorem labeled_class [SFinite μ] [SFinite ν] [SFinite ρ]
    {g : X × Z → Y} {w : X × Z → ℝ≥0∞} (hg : Measurable g) (hw : Measurable w)
    (he : ∀ᵐ t ∂μ, Represents (slice ρ g w t) id ν) :
    Represents (labeled μ ρ g w) id (μ.prod ν) := by
  intro p hp
  simp only [id_eq,ae_iff]
  change labeled μ ρ g w {y | p y}ᶜ = 0 ↔ (μ.prod ν) {y | p y}ᶜ = 0
  rw [labeled_integral hg hw hp.compl,Measure.prod_apply hp.compl]
  let b := fun t : X => Prod.mk t ⁻¹' {y | p y}ᶜ
  have hs : Measurable (fun t => slice ρ g w t (b t)) := by
    have hf : Measurable (fun z => (z.1,g z)) := measurable_fst.prodMk hg
    have h := (hw.indicator (hf hp.compl)).lintegral_prod_right' (ν:=ρ)
    unfold b
    simp only [slice_eval hg _ (measurable_prodMk_left hp.compl)]
    exact h
  rw [lintegral_eq_zero_iff hs,lintegral_eq_zero_iff (measurable_measure_prodMk_left hp.compl)]
  apply eventually_congr
  filter_upwards [he] with t ht
  have hh := ht (fun y => p (t,y)) (measurable_prodMk_left hp)
  simp only [id_eq,ae_iff] at hh
  exact hh
theorem Slices.rn [SigmaFinite μ] [SigmaFinite ν] [IsFiniteMeasure L]
    [MeasurableSpace.CountablyGenerated Y] (h : Slices μ L A) (he : Represents L id (μ.prod ν)) :
    ∀ᵐ t ∂μ, A t = ν.withDensity (fun a => L.rnDeriv (μ.prod ν) (t,a)) := by
  apply h.unique
  have hs := Slices.density (μ:=μ) (ν:=ν) (Measure.measurable_rnDeriv L (μ.prod ν))
  rwa [Measure.withDensity_rnDeriv_eq _ _ he.ac] at hs
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}
abbrev dim (K : Type) [RCLike K] := Module.finrank ℝ K
def jac (u v : K) := ENNReal.ofReal (‖u-v‖^(2*dim K))
theorem jac_pos (h : u ≠ v) : 0 < jac u v :=
  ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _)
theorem unit_mul_preserves (c : K) (hc : ‖c‖ = 1) :
    MeasurePreserving (fun x : K => c*x) volume volume := by
  let e : K ≃ₗᵢ[ℝ] K :=
    { (LinearEquiv.smulOfNeZero K K c (by intro h; simp [h] at hc)).restrictScalars ℝ with
      norm_map' := by
        intro x
        change ‖c*x‖ = _
        rw [norm_mul,hc,one_mul] }
  exact e.measurePreserving
set_option maxHeartbeats 1600000 in
theorem mul_preserves (c : K) (hc : c ≠ 0) :
    MeasurePreserving (fun x : K => c*x)
      (ENNReal.ofReal (‖c‖^dim K) • volume) volume := by
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let d := ‖c‖⁻¹ • c
  have hd : ‖d‖ = 1 := by
    rw [show d = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hs : MeasurePreserving (fun x : K => ‖c‖ • x)
      (ENNReal.ofReal (‖c‖^dim K) • volume) volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_smul,Measure.map_addHaar_smul _ hn.ne',abs_of_pos (by positivity),
      smul_smul,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one,one_smul]
  have he : (fun x : K => c*x) = (fun x : K => ‖c‖ • x) ∘ (fun x => d*x) := by
    ext1 x
    simp only [Function.comp_apply,d,smul_mul_assoc,smul_inv_smul₀ hn.ne']
  rw [he]
  exact hs.comp ((unit_mul_preserves d hd).smul_measure _)
theorem scale_row (c : K) (hc : c ≠ 0) :
    MeasurePreserving (fun x : Row K => c • x)
      (ENNReal.ofReal (‖c‖^(2*dim K)) • volume) volume := by
  have h := (mul_preserves c hc).prod (mul_preserves c hc)
  rw [Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,← ENNReal.ofReal_mul
    (by positivity),← pow_add,← two_mul] at h
  exact h
theorem shift_row (u : K) :
    MeasurePreserving (fun z : Mat K => (normal u z,z.1)) volume volume := by
  have h : MeasurePreserving (fun z : Mat K => (z.1,normal u z)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure (Row K))).skew_product
      (μc:=volume) (g:=fun x y => y-u • x)
    · unfold Function.uncurry
      fun_prop
    filter_upwards with a
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right _ _).map_eq
  exact Measure.measurePreserving_swap.comp h
theorem offsets_preserve (h : u ≠ v) :
    MeasurePreserving (offsets u v) (jac u v • volume) volume := by
  have hs := (MeasurePreserving.id (volume : Measure (Row K))).prod
    (scale_row (u-v) (sub_ne_zero.mpr h))
  rw [Measure.prod_smul_right] at hs
  have he : offsets u v = (fun z : Mat K => (z.1,z.1+z.2)) ∘
      Prod.map id (fun x : Row K => (u-v) • x) ∘ (fun z => (normal u z,z.1)) := by
    ext1 z
    refine Prod.ext rfl ?_
    change normal v z = normal u z + (u-v) • z.1
    rw [normal_apply,normal_apply,sub_smul]
    abel
  rw [he]
  exact (measurePreserving_prod_add volume volume).comp
    (hs.comp ((shift_row u).smul_measure (jac u v)))
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}
theorem pull_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} (hg : MeasurePreserving g μ ν)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply hg.measurable hs,withDensity_apply _ (hg.measurable hs),
    withDensity_apply _ hs,← hg.map_eq,setLIntegral_map hs hf hg.measurable]
  rfl
def labelPDF (L : Measure (K × Row K)) (t : K) (z : Mat K) :=
  L.rnDeriv volume (t,normal t z)
theorem labelPDF_meas (L : Measure (K × Row K)) :
    Measurable (Function.uncurry (labelPDF L)) := by
  apply (Measure.measurable_rnDeriv ..).comp
  simp only [normal_apply]
  fun_prop
theorem labelPDF_one (L : Measure (K × Row K)) (t : K) :
    Measurable (labelPDF L t) := (labelPDF_meas L).comp measurable_prodMk_left
theorem coords_change {u v : K} (h : u ≠ v) (L : Measure (K × Row K)) :
    (volume.withDensity (fun z : Mat K =>
      jac u v * (labelPDF L u z * labelPDF L v z))).map (offsets u v) =
        ((volume : Measure (Row K)).withDensity (fun a => L.rnDeriv volume (u,a))).prod
        ((volume : Measure (Row K)).withDensity (fun a => L.rnDeriv volume (v,a))) := by
  have h₁ (u : K) : Measurable (fun a => L.rnDeriv volume (u,a)) :=
    (Measure.measurable_rnDeriv ..).comp measurable_prodMk_left
  rw [prod_withDensity (h₁ u) (h₁ v)]
  have hw : Measurable (fun x : Mat K => L.rnDeriv volume (u,x.1) * L.rnDeriv volume (v,x.2)) :=
    ((h₁ u).comp measurable_fst).mul ((h₁ v).comp measurable_snd)
  have he := pull_density (offsets_preserve h) hw
  rw [withDensity_smul_measure,← withDensity_smul _
    (hw.comp (offsets_cont _ _).measurable)] at he
  exact he
namespace IndependentLabels
variable [IsFiniteMeasure m] [NeZero m] (h : IndependentLabels m Z w j)
include h
theorem labels_class (hz : Nonflat (m.map Z)) : Represents (labels m Z w) id volume := by
  have : NeZero (m.map Z) := ⟨(Measure.map_ne_zero_iff h.point.aemeasurable).mpr (NeZero.ne _)⟩
  apply labeled_class (single_meas h.point) h.one
  filter_upwards [h.marginal_class,offset_volume hz h.decoupled] with t ht he
  exact ht.2.trans he
theorem labels_density (hz : Nonflat (m.map Z)) :
    ∀ᵐ t ∂volume, singleSlice m Z w t =
      volume.withDensity (fun a => (labels m Z w).rnDeriv volume (t,a)) := by
  have := h.finite
  exact h.slices.rn (h.labels_class hz)
theorem pair_image (hz : Nonflat (m.map Z)) :
    ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      (m.withDensity (fun a => j ((t,u),a))).map Z =
        volume.withDensity (fun z : Mat K =>
          jac t u * (labelPDF (labels m Z w) t z * labelPDF (labels m Z w) u z)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h.cut,h.labels_density hz] with t ht he
  filter_upwards [ht,h.labels_density hz,units_ae t] with u hu hu' hne
  rw [he,hu'] at hu
  apply ((offsets_cont t u).measurableEmbedding (coordinates hne.symm).injective).map_injective
  rw [coords_change hne.symm,hu,Measure.map_map (offsets_cont ..).measurable h.point]
  rfl
end IndependentLabels
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}
open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m]
    {g : K × Ω → ℝ≥0∞} {c : ℝ≥0∞}
def givenPoint {E : Type*} [MeasurableSpace E] (X : Ω → E)
    (m : Measure Ω) [IsFiniteMeasure m] : Kernel E Ω :=
  (m.map (fun a => (X a,id a))).condKernel
instance {E : Type*} [MeasurableSpace E] (X : Ω → E) :
    IsMarkovKernel (givenPoint X m) := by unfold givenPoint; infer_instance
set_option maxHeartbeats 1600000 in
theorem weighted_map {E : Type*} [MeasurableSpace E] {X : Ω → E} {f : Ω → ℝ≥0∞}
    (hX : Measurable X) (hf : Measurable f) :
    (m.withDensity f).map X =
    (m.map X).withDensity (fun z => ∫⁻ a, f a ∂givenPoint X m z) := by
  let ρ := m.map (fun a => (X a,id a))
  ext s hs
  rw [Measure.map_apply hX hs,withDensity_apply _ (hX hs),withDensity_apply _ hs]
  have he := Measure.setLIntegral_condKernel (ρ:=ρ) (hf.comp measurable_snd) hs
    MeasurableSet.univ
  simp only [Measure.restrict_univ,Function.comp_apply] at he
  have hρ : ρ.fst = m.map X := Measure.fst_map_prodMk measurable_id
  rw [hρ] at he
  change _ = ∫⁻ z in s, ∫⁻ a, f a ∂ρ.condKernel z ∂m.map X
  rw [he]
  unfold ρ
  rw [setLIntegral_map (hs.prod MeasurableSet.univ)
    (show Measurable (fun z : E × Ω => f z.2) from hf.comp measurable_snd)
    (hX.prodMk measurable_id)]
  rw [show (fun a => (X a,id a)) ⁻¹' s ×ˢ (univ : Set Ω) = X ⁻¹' s by ext; simp]
  rfl
theorem weighted_density {E : Type*} [MeasurableSpace E] {X : Ω → E} {f : Ω → ℝ≥0∞}
    {ν : Measure E} [SigmaFinite ν] (hX : Measurable X)
    (hf : Measurable f) (ha : m.map X ≪ ν) :
    (m.withDensity f).map X = ν.withDensity (fun z =>
      (m.map X).rnDeriv ν z * ∫⁻ a, f a ∂givenPoint X m z) := by
  rw [weighted_map hX hf]
  exact (withDensity_mul ν (Measure.measurable_rnDeriv _ _) (hf.lintegral_kernel
    (κ:=givenPoint X m)) |>.trans (by rw [Measure.withDensity_rnDeriv_eq _ _ ha])).symm
def pairWeight (g : K × Ω → ℝ≥0∞) (c : ℝ≥0∞) (x : Row K × Ω) :=
  jac x.1.1 x.1.2 * (c * (g (x.1.1,x.2) * g (x.1.2,x.2)))
def kernelGram (κ : Kernel (Mat K) Ω) (g : K × Ω → ℝ≥0∞) (z : Mat K) (t u : K) :=
  ∫⁻ a, g (t,a) * g (u,a) ∂κ z
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gram_meas (κ : Kernel (Mat K) Ω) [IsMarkovKernel κ] (hg : Measurable g) :
    Measurable (fun x : Mat K × Row K => kernelGram κ g x.1 x.2.1 x.2.2) := by
  have h : Measurable (fun y : (Mat K × Row K) × Ω =>
      g (y.1.2.1,y.2) * g (y.1.2.2,y.2)) := by fun_prop
  exact h.lintegral_kernel_prod_right' (κ:=κ.comap Prod.fst measurable_fst)
theorem ae_move_out {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace T] {μ : Measure X} {ν : Measure Y} {ρ : Measure T}
    [SFinite μ] [SFinite ν] [SFinite ρ] {p : X → Y → T → Prop}
    (hp : MeasurableSet {z : X × Y × T | p z.1 z.2.1 z.2.2})
    (h : ∀ᵐ y ∂ν, ∀ᵐ t ∂ρ, ∀ᵐ x ∂μ, p x y t) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ∀ᵐ t ∂ρ, p x y t := by
  refine Eventually.mono ((Measure.ae_ae_comm (ν:=ν.prod ρ)
    (p:=fun x z => p x z.1 z.2) hp).mpr ?_) (fun x hx =>
      Measure.ae_ae_of_ae_prod (p:=fun z => p x z.1 z.2) hx)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr h
  exact measurableSet_ae_prod (p:=fun z : (Y × T) × X => p z.2 z.1.1 z.1.2)
    (measurable_swap hp)
def Regular (x : ℝ≥0∞) := 0 < x ∧ x < ∞
theorem regular_meas : MeasurableSet {x | Regular x} :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)
theorem rn_regular {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [SigmaFinite μ] [SigmaFinite ν] (h : Represents μ id ν) :
    ∀ᵐ x ∂ν, Regular (μ.rnDeriv ν x) :=
  Eventually.and (h.reverse.ac.ae_le (Measure.rnDeriv_pos h.ac)) (Measure.rnDeriv_lt_top _ _)
theorem label_regular {L : Measure (K × Row K)} [IsFiniteMeasure L]
    (h : Represents L id volume) : ∀ᵐ z ∂volume, ∀ᵐ t ∂volume, Regular (labelPDF L t z) := by
  refine (Measure.ae_ae_comm (p:=fun t z => Regular (labelPDF L t z))
    ((labelPDF_meas L) regular_meas)).mp ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (rn_regular h)] with t ht
  exact (shift_row t).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae ht)
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}
open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m]
    {g : K × Ω → ℝ≥0∞} {c : ℝ≥0∞}
namespace IndependentLabels
variable [NeZero m] (h : IndependentLabels m Z w (pairWeight g c))
include h
set_option maxHeartbeats 1600000 in
theorem gram_at {t u : K} (hz : Nonflat (m.map Z)) (hg : Measurable g) (hu : t ≠ u)
    (ht : (m.withDensity (fun a => pairWeight g c ((t,u),a))).map Z =
      volume.withDensity (fun z : Mat K => jac t u *
        (labelPDF (labels m Z w) t z * labelPDF (labels m Z w) u z))) :
    ∀ᵐ z ∂volume, ((m.map Z).rnDeriv volume z * c) * kernelGram (givenPoint Z m) g z t u =
      labelPDF (labels m Z w) t z * labelPDF (labels m Z w) u z := by
  have hm : Measurable (fun a => pairWeight g c ((t,u),a)) :=
    h.two.comp measurable_prodMk_left
  rw [weighted_density h.point hm (h.volume_class hz).ac] at ht
  have hp := (withDensity_eq_iff_of_sigmaFinite
    ((Measure.measurable_rnDeriv ..).mul hm.lintegral_kernel).aemeasurable
    (measurable_const.mul ((labelPDF_one _ _).mul (labelPDF_one _ _))).aemeasurable).mp ht
  filter_upwards [hp] with z he
  apply (ENNReal.mul_right_inj (jac_pos hu).ne' ENNReal.ofReal_ne_top).mp
  simp only [pairWeight,Pi.mul_apply] at he
  have hm' : Measurable (fun a => g (t,a) * g (u,a)) :=
    (hg.comp measurable_prodMk_left).mul (hg.comp measurable_prodMk_left)
  rw [lintegral_const_mul _ (show Measurable (fun a => c * (g (t,a) * g (u,a))) from
    measurable_const.mul hm'),lintegral_const_mul _ hm'] at he
  rw [← he]
  unfold kernelGram
  ac_rfl
theorem conditional_gram (hz : Nonflat (m.map Z)) (hg : Measurable g) :
    ∀ᵐ z ∂volume, ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      ((m.map Z).rnDeriv volume z * c) * kernelGram (givenPoint Z m) g z t u =
        labelPDF (labels m Z w) t z * labelPDF (labels m Z w) u z := by
  refine ae_move_out ?_ ?_
  · have hl := labelPDF_meas (labels m Z w)
    apply measurableSet_eq_fun
    · exact (((Measure.measurable_rnDeriv ..).comp measurable_fst).mul
        measurable_const).mul (gram_meas _ hg)
    exact (hl.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      (hl.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  filter_upwards [h.pair_image hz] with t ht
  filter_upwards [ht, units_ae t] with u he htu
  exact h.gram_at hz hg htu.symm he
end IndependentLabels
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : K → ℝ≥0∞} {g : K × Ω → ℝ≥0∞} {d : ℝ≥0∞}
theorem Regular.inv {a : ℝ≥0∞} (h : Regular a) : Regular a⁻¹ :=
  ⟨ENNReal.inv_pos.mpr h.2.ne,ENNReal.inv_lt_top.mpr h.1⟩
theorem Regular.mul {a b : ℝ≥0∞} (h : Regular a) (h' : Regular b) : Regular (a*b) :=
  ⟨ENNReal.mul_pos h.1.ne' h'.1.ne',ENNReal.mul_lt_top h.2 h'.2⟩
set_option maxHeartbeats 1600000 in
theorem ae_sequence {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [FirstCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : Ω → X} (hf : Measurable f) (m : Measure Ω) :
    ∀ᵐ t ∂m, ∀ S ∈ ae m, ∃ u : ℕ → Ω, (∀ i, u i ∈ S) ∧
      Tendsto (fun i => f (u i)) atTop (𝓝 (f t)) := by
  have hs : ∀ᵐ y ∂m.map f, y ∈ (m.map f).support := Measure.support_mem_ae
  filter_upwards [ae_of_ae_map hf.aemeasurable hs] with t ht S hS
  have hcl : f t ∈ closure (f '' S) := by
    apply _root_.mem_closure_iff.mpr
    intro U hU hu
    have hpos := (Measure.mem_support_iff_forall _).mp ht U (hU.mem_nhds hu)
    rw [Measure.map_apply hf hU.measurableSet] at hpos
    by_contra h
    apply hpos.ne'
    exact measure_mono_null (fun a ha hsa => h ⟨f a,ha,a,hsa,rfl⟩) hS
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp hcl
  choose u hu he using hv
  exact ⟨u,hu,by simpa only [he] using hv'⟩
def adjusted (g : K × Ω → ℝ≥0∞) (p : K → ℝ≥0∞) (t : K) (a : Ω) :=
  (p t)⁻¹ * g (t,a)
theorem adjusted_meas (hg : Measurable g) (p : K → ℝ≥0∞) (t : K) :
    Measurable (adjusted g p t) := measurable_const.mul (hg.comp measurable_prodMk_left)
theorem adjusted_gram (hg : Measurable g) {t u : K} (hd : Regular d)
    (ht : Regular (p t)) (hu : Regular (p u))
    (he : d * (∫⁻ a, g (t,a) * g (u,a) ∂m) = p t * p u) :
    ∫⁻ a, adjusted g p t a * adjusted g p u a ∂m = d⁻¹ := by
  have hh : Measurable (fun a => g (t,a) * g (u,a)) :=
    (hg.comp measurable_prodMk_left).mul (hg.comp measurable_prodMk_left)
  apply (ENNReal.mul_right_inj hd.1.ne' hd.2.ne).mp
  simp only [adjusted,mul_mul_mul_comm (p t)⁻¹ _ (p u)⁻¹,lintegral_const_mul _ hh]
  rw [mul_left_comm d,he,mul_mul_mul_comm,ENNReal.inv_mul_cancel ht.1.ne' ht.2.ne,
    ENNReal.inv_mul_cancel hu.1.ne' hu.2.ne,one_mul,ENNReal.mul_inv_cancel hd.1.ne' hd.2.ne]
set_option maxHeartbeats 1600000 in
theorem adjusted_diagonal (hg : Measurable g) (hp : Measurable p)
    (hgc : ∀ a, Continuous fun t => g (t,a)) (hgr : ∀ t a, Regular (g (t,a)))
    (hpr : ∀ᵐ t ∂volume, Regular (p t))
    (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      ∫⁻ a, adjusted g p t a * adjusted g p u a ∂m = d) :
    ∀ᵐ t ∂volume, ∫⁻ a, adjusted g p t a * adjusted g p t a ∂m ≤ d := by
  filter_upwards [ae_sequence (measurable_id.prodMk hp) volume,he,hpr] with t hs ht hr
  obtain ⟨u,hu,hl⟩ := hs _ ht
  have h₁ : Tendsto u atTop (𝓝 t) := hl.fst_nhds
  have h₂ : Tendsto (fun i => p (u i)) atTop (𝓝 (p t)) := hl.snd_nhds
  let F := fun (i : ℕ) a => adjusted g p t a * adjusted g p (u i) a
  have hF : ∀ i, Measurable (F i) := fun i =>
    (adjusted_meas hg _ _).mul (adjusted_meas hg _ _)
  have hf (a : Ω) : Tendsto (fun i => F i a) atTop
      (𝓝 (adjusted g p t a * adjusted g p t a)) := by
    have h := hr.inv.mul (hgr t a)
    apply ENNReal.Tendsto.mul tendsto_const_nhds (.inl h.1.ne') _ (.inr h.2.ne)
    exact ENNReal.Tendsto.mul h₂.inv (.inl hr.inv.1.ne') (((hgc a).tendsto t).comp h₁)
      (.inr hr.inv.2.ne)
  have hv : Tendsto (fun i => ∫⁻ a, F i a ∂m) atTop (𝓝 d) :=
    tendsto_const_nhds.congr (fun i => (hu i).symm)
  have h := lintegral_liminf_le (μ:=m) (u:=atTop) hF
  simpa only [fun a => (hf a).liminf_eq,hv.liminf_eq] using h
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : K → ℝ≥0∞} {g : K × Ω → ℝ≥0∞} {d : ℝ≥0∞}
theorem sq_pair {a b : ℝ≥0∞} (ha : Regular a) (hb : Regular b) :
    a*b+a*b ≤ a*a+b*b ∧ (a*b+a*b = a*a+b*b → a = b) := by
  have h₁ := (ha.mul hb).2.ne
  have h₂ := (ha.mul ha).2.ne
  have h₃ := (hb.mul hb).2.ne
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨h₁,h₁⟩)
      (ENNReal.add_ne_top.mpr ⟨h₂,h₃⟩),
    ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h₁,h₁⟩)
      (ENNReal.add_ne_top.mpr ⟨h₂,h₃⟩),
    ← ENNReal.toReal_eq_toReal_iff' ha.2.ne hb.2.ne,
    ENNReal.toReal_add h₁ h₁, ENNReal.toReal_add h₂ h₃]
  simp only [ENNReal.toReal_mul]
  constructor
  · nlinarith [sq_nonneg (a.toReal-b.toReal)]
  intro h
  nlinarith [sq_nonneg (a.toReal-b.toReal)]
set_option maxHeartbeats 1600000 in
theorem diagonal_eq {f k : Ω → ℝ≥0∞}
    (hf : Measurable f) (hk : Measurable k) (hfr : ∀ a, Regular (f a))
    (hkr : ∀ a, Regular (k a)) (hd : d < ∞)
    (h₁ : ∫⁻ a, f a * f a ∂m ≤ d) (h₂ : ∫⁻ a, k a * k a ∂m ≤ d)
    (h₃ : ∫⁻ a, f a * k a ∂m = d) : f =ᵐ[m] k := by
  let F := fun a => f a * k a + f a * k a
  let G := fun a => f a * f a + k a * k a
  have hFG : F ≤ᵐ[m] G := Eventually.of_forall (fun a => (sq_pair (hfr a) (hkr a)).1)
  have hF : ∫⁻ a, F a ∂m = d+d := by
    unfold F
    rw [lintegral_add_left (show Measurable (fun a => f a * k a) from hf.mul hk),h₃]
  have hG : ∫⁻ a, G a ∂m ≤ ∫⁻ a, F a ∂m := by
    unfold G
    rw [lintegral_add_left (show Measurable (fun a => f a * f a) from hf.mul hf),hF]
    exact add_le_add h₁ h₂
  have hn : ∫⁻ a, F a ∂m ≠ ∞ := by rw [hF]; exact ENNReal.add_ne_top.mpr ⟨hd.ne,hd.ne⟩
  have he := ae_eq_of_ae_le_of_lintegral_le hFG hn
    ((hf.mul hf).add (hk.mul hk)).aemeasurable hG
  exact he.mono (fun a ha => (sq_pair (hfr a) (hkr a)).2 ha)
set_option maxHeartbeats 1600000 in
theorem proportional [SFinite m] (hg : Measurable g) (hp : Measurable p) (hd : Regular d)
    (hgc : ∀ a, Continuous fun t => g (t,a)) (hgr : ∀ t a, Regular (g (t,a)))
    (hpr : ∀ᵐ t ∂volume, Regular (p t))
    (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      d * (∫⁻ a, g (t,a) * g (u,a) ∂m) = p t * p u) :
    ∃ f : Ω → ℝ≥0∞, (∀ a, Regular (f a)) ∧ (∫⁻ a, f a * f a ∂m = d⁻¹) ∧
      ∀ᵐ a ∂m, ∀ᵐ t ∂volume, g (t,a) = p t * f a := by
  have hc : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      ∫⁻ a, adjusted g p t a * adjusted g p u a ∂m = d⁻¹ := by
    filter_upwards [he,hpr] with t ht hr
    filter_upwards [ht,hpr] with u hu hs
    exact adjusted_gram hg hd hr hs hu
  have hdiag := adjusted_diagonal hg hp hgc hgr hpr hc
  obtain ⟨s,⟨hs,hds⟩,hrs⟩ := ((hc.and hdiag).and hpr).exists
  let f := adjusted g p s
  have hfr : ∀ a, Regular (f a) := fun a => hrs.inv.mul (hgr s a)
  have hall : ∀ᵐ t ∂volume, f =ᵐ[m] adjusted g p t := by
    filter_upwards [hs,hpr,hdiag] with t ht hr hdt
    exact diagonal_eq (adjusted_meas hg _ _) (adjusted_meas hg _ _) hfr
      (fun a => hr.inv.mul (hgr t a)) hd.inv.2 hds hdt ht
  refine ⟨f,hfr,?_,?_⟩
  · obtain ⟨t,ht,he⟩ := (hs.and hall).exists
    exact (lintegral_congr_ae (he.mono (fun a ha => congrArg (f a * ·) ha))).trans ht
  have hf : Measurable f := adjusted_meas hg _ _
  apply (Measure.ae_ae_comm (p:=fun t a => g (t,a) = p t * f a)
    (measurableSet_eq_fun hg ((hp.comp measurable_fst).mul (hf.comp measurable_snd)))).mp
  filter_upwards [hall,hpr] with t ht hr
  filter_upwards [ht] with a ha
  change f a = (p t)⁻¹ * g (t,a) at ha
  rw [ha,← mul_assoc, ENNReal.mul_inv_cancel hr.1.ne' hr.2.ne,one_mul]
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : K → ℝ≥0∞} {g : K × Ω → ℝ≥0∞} {d : ℝ≥0∞}
    {H : Ω → Form K} {n : ℕ}
theorem Regular.real {a : ℝ≥0∞} (h : Regular a) : 0 < a.toReal :=
  ENNReal.toReal_pos h.1.ne' h.2.ne
theorem Form.cont (F : Form K) : Continuous F.q := by
  unfold q
  fun_prop
theorem Form.ext_q {F G : Form K} (h : F.q =ᵐ[volume] G.q) : F = G := by
  have he := Measure.eq_of_ae_eq h F.cont G.cont
  have ha : F.a = G.a := by simpa [q] using congrFun he 0
  have hc : F.c = G.c := by rw [← F.curvature 0, ← G.curvature 0, he]
  have hb : F.b = G.b := by
    apply RCLike.ext
    · simpa using (show RCLike.re F.b + F.c * RCLike.re (0:K) =
        RCLike.re G.b + G.c * RCLike.re (0:K) by
        rw [← F.along_re,← G.along_re,he])
    simpa using (show RCLike.im F.b + F.c * RCLike.im (0:K) =
        RCLike.im G.b + G.c * RCLike.im (0:K) by
        rw [← F.along_im,← G.along_im,he])
  cases F
  cases G
  congr
structure Normalized (F : Form K) : Prop where
  det : F.det = 1
  pos : ∀ t, 0 < F.q t
structure Shapes (H : Ω → Form K) : Prop where
  a : Measurable (fun a => (H a).a)
  b : Measurable (fun a => (H a).b)
  c : Measurable (fun a => (H a).c)
  good : ∀ a, Normalized (H a)
def inverseQ (H : Ω → Form K) (n : ℕ) (x : K × Ω) :=
  ENNReal.ofReal (((H x.2).q x.1 ^ n)⁻¹)
theorem Shapes.meas (h : Shapes H) (n : ℕ) : Measurable (inverseQ H n) := by
  have ha : Measurable (fun x : K × Ω => (H x.2).a) := h.a.comp measurable_snd
  have hb : Measurable (fun x : K × Ω => (H x.2).b) := h.b.comp measurable_snd
  have hc : Measurable (fun x : K × Ω => (H x.2).c) := h.c.comp measurable_snd
  unfold inverseQ Form.q
  fun_prop
theorem Shapes.cont (h : Shapes H) (n : ℕ) (a : Ω) :
    Continuous (fun t => inverseQ H n (t,a)) :=
  ENNReal.continuous_ofReal.comp (((H a).cont.pow n).inv₀
    (fun t => (pow_pos ((h.good a).pos t) n).ne'))
theorem Shapes.reg (h : Shapes H) (n : ℕ) (t : K) (a : Ω) :
    Regular (inverseQ H n (t,a)) :=
  ⟨ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos ((h.good a).pos t) n)), ENNReal.ofReal_lt_top⟩
def root (n : ℕ) (a : ℝ≥0∞) := a.toReal ^ (n:ℝ)⁻¹
theorem root_pow (hn : n ≠ 0) (a : ℝ≥0∞) : root n a ^ n = a.toReal :=
  Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn
theorem Regular.root_pos {a : ℝ≥0∞} (h : Regular a) (n : ℕ) : 0 < root n a :=
  Real.rpow_pos_of_pos h.real _
theorem Shapes.root_eq (h : Shapes H) (hn : n ≠ 0) {a : Ω} {r s : ℝ≥0∞}
    (hr : Regular r) (hs : Regular s) {t : K} (he : inverseQ H n (t,a) = r * s) :
    ((H a).scale (root n s)).q t = root n r⁻¹ := by
  rw [Form.q_scale, ← pow_left_inj₀ (mul_pos (hs.root_pos n) ((h.good a).pos t)).le
    (hr.inv.root_pos _).le hn,mul_pow, root_pow hn,root_pow hn,ENNReal.toReal_inv]
  have hq := pow_pos ((h.good a).pos t) n
  have hv : ((H a).q t ^ n)⁻¹ = r.toReal * s.toReal := by
    rw [← ENNReal.toReal_mul,← he]
    exact (ENNReal.toReal_ofReal (inv_pos.mpr hq).le).symm
  apply (mul_left_cancel₀ hr.real.ne')
  rw [← mul_assoc,← hv,inv_mul_cancel₀ hq.ne',mul_inv_cancel₀ hr.real.ne']
theorem proportional_unique {F G : Form K} {a b : ℝ≥0∞} (ha : Regular a) (hb : Regular b)
    (hf : Normalized F) (hg : Normalized G) (hn : n ≠ 0)
    (h : (F.scale (root n a)).q =ᵐ[volume] (G.scale (root n b)).q) : a = b ∧ F = G := by
  have hs := Form.ext_q h
  have hd := congrArg Form.det hs
  rw [Form.det_scale,Form.det_scale,hf.det,hg.det,mul_one,mul_one,
    sq_eq_sq₀ (ha.root_pos _).le (hb.root_pos _).le] at hd
  refine ⟨?_,?_⟩
  · apply (ENNReal.toReal_eq_toReal_iff' ha.2.ne hb.2.ne).mp
    rw [← root_pow hn,← root_pow hn b,hd]
  apply Form.ext_q
  filter_upwards [h] with t ht
  rw [Form.q_scale,Form.q_scale,hd] at ht
  exact mul_left_cancel₀ (hb.root_pos n).ne' ht
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : K → ℝ≥0∞} {g : K × Ω → ℝ≥0∞} {d : ℝ≥0∞}
    {H : Ω → Form K} {n : ℕ}
def meanForm (m : Measure Ω) (H : Ω → Form K) : Form K :=
  ⟨∫ a, (H a).a ∂m,∫ a, (H a).b ∂m,∫ a, (H a).c ∂m⟩
def fitted (m : Measure Ω) (H : Ω → Form K) (d : ℝ≥0∞) (n : ℕ) : Form K :=
  (meanForm m H).scale (root (2*n) d⁻¹)
theorem fitted_meas {E : Type*} [MeasurableSpace E] (h : Shapes H)
    (κ : ProbabilityTheory.Kernel E Ω) {D : E → ℝ≥0∞} (hD : Measurable D) (n : ℕ) :
    Measurable (fun x : E × K => (fitted (κ x.1) H (D x.1) n).q x.2) := by
  have ha : Measurable (fun x : E × K => (meanForm (κ x.1) H).a) :=
    (h.a.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
  have hb : Measurable (fun x : E × K => (meanForm (κ x.1) H).b) :=
    (h.b.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
  have hc : Measurable (fun x : E × K => (meanForm (κ x.1) H).c) :=
    (h.c.stronglyMeasurable.integral_kernel (κ:=κ)).measurable.comp measurable_fst
  simp only [fitted,Form.q,root]
  fun_prop
theorem meanForm_eq [IsProbabilityMeasure m] {F : Form K}
    (he : ∀ᵐ a ∂m, H a = F) : meanForm m H = F := by
  have eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : Form K → E) : ∫ a, f (H a) ∂m = f F := by
    rw [integral_congr_ae (g:=fun _ => f F) (he.mono fun a ha => congrArg f ha)]
    simp
  unfold meanForm
  rw [eq Form.a,eq Form.b,eq Form.c]
set_option maxHeartbeats 1600000 in
theorem gram_form [IsProbabilityMeasure m] (hn : n ≠ 0) (h : Shapes H)
    (hp : Measurable p) (hd : Regular d) (hpr : ∀ᵐ t ∂volume, Regular (p t))
    (he : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume,
      d * (∫⁻ a, inverseQ H n (t,a) * inverseQ H n (u,a) ∂m) = p t * p u) :
    0 < (fitted m H d n).det ∧ (fitted m H d n).det ^ n = (d⁻¹).toReal ∧
      ∀ᵐ t ∂volume, (fitted m H d n).q t = root n (p t)⁻¹ := by
  obtain ⟨f,hf,h2,hg⟩ := proportional (h.meas n) hp hd (h.cont n) (h.reg n) hpr he
  have hall : ∀ᵐ a ∂m, ((H a).scale (root n (f a))).q =ᵐ[volume]
      fun t => root n (p t)⁻¹ := by
    filter_upwards [hg] with a ha
    filter_upwards [ha,hpr] with t ht hr
    exact h.root_eq hn hr (hf a) ht
  obtain ⟨a,ha⟩ := hall.exists
  have hh : ∀ᵐ b ∂m, f b = f a ∧ H b = H a :=
    hall.mono (fun b hb => proportional_unique (hf b) (hf a) (h.good b) (h.good a)
      hn (hb.trans ha.symm))
  have heq : f a * f a = d⁻¹ := by
    rw [lintegral_congr_ae (g:=fun _ => f a * f a)
      (hh.mono fun b hb => congrArg (fun x => x*x) hb.1)] at h2
    simpa using h2
  have hpn : 2*n ≠ 0 := by omega
  have hscale : root (2*n) d⁻¹ = root n (f a) := by
    apply (pow_left_inj₀ (hd.inv.root_pos _).le ((hf a).root_pos _).le hpn).mp
    rw [root_pow hpn,mul_comm 2,pow_mul,root_pow hn,sq,← ENNReal.toReal_mul,heq]
  rw [fitted,meanForm_eq (hh.mono fun b hb => hb.2),hscale]
  refine ⟨?_,?_,ha⟩
  · rw [Form.det_scale,(h.good a).det,mul_one]
    exact pow_pos ((hf a).root_pos n) _
  rw [Form.det_scale,(h.good a).det,mul_one,← pow_mul,hscale.symm,root_pow hpn]
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {Z : Ω → Mat K} {w : K × Ω → ℝ≥0∞} {j : Row K × Ω → ℝ≥0∞}
open ProbabilityTheory
variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m]
    {g : K × Ω → ℝ≥0∞} {c : ℝ≥0∞}
variable [NeZero m] {H : Ω → Form K} {n : ℕ}
namespace IndependentLabels
variable (h : IndependentLabels m Z w (pairWeight (inverseQ H n) c))
include h
set_option maxHeartbeats 1600000 in
theorem point_density (hz : Nonflat (m.map Z)) (hH : Shapes H) (hn : n ≠ 0)
    (hc : Regular c) :
    ∃ F : Mat K → Form K, (∀ᵐ t ∂volume, RidgeAt F t) ∧
      (∀ᵐ z ∂volume, 0 < (F z).det) ∧
      ∀ᵐ z ∂volume, density (m.map Z) volume z = c.toReal⁻¹ / (F z).det ^ n := by
  let L := labels m Z w
  let D := fun z => (m.map Z).rnDeriv volume z * c
  let F := fun z => fitted (givenPoint Z m z) H (D z) n
  have hm : Measurable D := (Measure.measurable_rnDeriv ..).mul measurable_const
  have hL : IsFiniteMeasure L := h.finite
  have hall : ∀ᵐ z ∂volume, 0 < (F z).det ∧
      (F z).det ^ n = ((D z)⁻¹).toReal ∧
      ∀ᵐ t ∂volume, (F z).q t = root n (labelPDF L t z)⁻¹ := by
    filter_upwards [rn_regular (h.volume_class hz),label_regular (h.labels_class hz),
      h.conditional_gram hz (hH.meas n)] with z hr hp he
    exact gram_form (p:=fun t => labelPDF L t z) hn hH
      ((labelPDF_meas L).comp measurable_prodMk_right) (hr.mul hc) hp he
  refine ⟨F,?_,hall.mono (fun _ hz => hz.1),?_⟩
  · have he : ∀ᵐ t ∂volume, ∀ᵐ z ∂volume, (F z).q t = root n (labelPDF L t z)⁻¹ := by
      refine (Measure.ae_ae_comm (p:=fun z t =>
        (F z).q t = root n (labelPDF L t z)⁻¹) ?_).mp (hall.mono fun _ h => h.2.2)
      apply measurableSet_eq_fun (fitted_meas hH _ hm n)
      have : Measurable (fun x : Mat K × K => labelPDF L x.2 x.1) :=
        (labelPDF_meas L).comp measurable_swap
      unfold root
      fun_prop
    filter_upwards [he] with t ht
    exact ⟨fun y => root n (L.rnDeriv volume (t,y))⁻¹,ht⟩
  filter_upwards [hall] with z he
  rw [he.2.1,ENNReal.toReal_inv,div_inv_eq_mul]
  unfold density D
  rw [ENNReal.toReal_mul,mul_left_comm,inv_mul_cancel₀ hc.real.ne',mul_one]
theorem excluded (hz : Nonflat (m.map Z)) (hH : Shapes H) (hn : n ≠ 0)
    (hc : Regular c) {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Nontrivial U] [Nontrivial W] (A : Mat K ≃+ U × W) {l : U → ℝ} {r : W → ℝ}
    (hp : ∀ᵐ z ∂volume, density (m.map Z) volume z = l (A z).1 * r (A z).2) : False := by
  obtain ⟨F,hf,hd,he⟩ := h.point_density hz hH hn hc
  exact no_product hn (inv_pos.mpr hc.real) hf hd density_integrable he A hp
end IndependentLabels
end Erdos89.Pencil
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {μ : Measure (Mat K)} [IsFiniteMeasure μ]
    {A B : Mat K →ₗ[ℝ] Row K}
-- IndependentRows
def Split (μ : Measure (Mat K)) (A B : Mat K →ₗ[ℝ] Row K) :=
  μ.map (A.prod B) = (μ.map A).prod (μ.map B)
set_option maxHeartbeats 1600000 in
theorem Split.surj (h : Split μ A B) (hμ : volume ≪ μ)
    (hA : Function.Surjective A) (hB : Function.Surjective B) :
    Function.Surjective (A.prod B) := by
  have ha := A.continuous_of_finiteDimensional
  have hb := B.continuous_of_finiteDimensional
  let S := (LinearMap.range (A.prod B) : Set (Mat K))
  have hS : IsClosed S := (LinearMap.range (A.prod B)).closed_of_finiteDimensional
  have hs : ∀ᵐ z ∂μ.map (A.prod B), z ∈ S := by
    apply (ae_map_iff (A.prod B).continuous_of_finiteDimensional.measurable.aemeasurable
      hS.measurableSet).mpr
    exact Eventually.of_forall fun z => ⟨z,rfl⟩
  unfold Split at h
  rw [h,Measure.map_prod_map _ _ ha.measurable hb.measurable] at hs
  have H : ∀ᵐ z ∂(volume : Measure (Mat K × Mat K)), Prod.map A B z ∈ S :=
    (hμ.prod hμ).ae_le (ae_of_ae_map (ha.prodMap hb).measurable.aemeasurable hs)
  have hc := (hS.preimage (ha.prodMap hb)).closure_eq
  rintro ⟨u,v⟩
  obtain ⟨x,rfl⟩ := hA u
  obtain ⟨y,rfl⟩ := hB v
  have hxy : (x,y) ∈ (Prod.map A B) ⁻¹' S := by
    rw [← hc]
    exact Measure.dense_of_ae H (x,y)
  exact hxy
def jacLinear (E : Mat K ≃ₗ[ℝ] Mat K) := ENNReal.ofReal |LinearMap.det E.symm.toLinearMap|
theorem linear_volume (E : Mat K ≃ₗ[ℝ] Mat K) :
    MeasurePreserving E volume (jacLinear E • volume) := by
  have hm := E.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply (show Measurable E from hm) hs]
  exact Measure.addHaar_preimage_linearEquiv _ E s
omit [IsFiniteMeasure μ] in
theorem Split.factors_ac (hμ : μ ≪ volume) (E : Mat K ≃ₗ[ℝ] Mat K)
    (he : E.toLinearMap = A.prod B) : Measure.AbsolutelyContinuous (μ.map A) volume ∧ Measure.AbsolutelyContinuous (μ.map B) volume := by
  have hm : μ.map E ≪ volume :=
    ((hμ.map (linear_volume E).measurable).trans (by
      rw [(linear_volume E).map_eq]
      exact Measure.smul_absolutelyContinuous))
  have hf := (hm.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  have hs := (hm.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  rw [Measure.map_map measurable_fst (linear_volume E).measurable] at hf
  rw [Measure.map_map measurable_snd (linear_volume E).measurable] at hs
  rw [show (E : Mat K → Mat K) = ⇑(A.prod B) from congrArg DFunLike.coe he] at hf hs
  exact ⟨hf,hs⟩
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K] {μ : Measure (Mat K)} [IsFiniteMeasure μ]
    {A B : Mat K →ₗ[ℝ] Row K}
theorem density_eq {E : Type*} [MeasurableSpace E] {m n : Measure E}
    [SigmaFinite m] [SigmaFinite n] (h : m ≪ n) :
    n.withDensity (m.rnDeriv n) = m := Measure.withDensity_rnDeriv_eq _ _ h
theorem linear_density (E : Mat K ≃ₗ[ℝ] Mat K) (hμ : μ ≪ volume)
    {f : Mat K → ℝ≥0∞} (hf : Measurable f) (hp : μ.map E = volume.withDensity f) :
    ∀ᵐ z ∂volume, μ.rnDeriv volume z = jacLinear E.symm * f (E z) := by
  have he := (linear_volume E).measurable
  have ht := pull_density (linear_volume E.symm) (hf.comp he)
  rw [show (f ∘ E) ∘ E.symm = f by ext1 z; simp,
    ← hp,Measure.map_map (linear_volume E.symm).measurable he,
    show (E.symm ∘ E) = id by ext1 z; simp,Measure.map_id,withDensity_smul_measure,
    ← withDensity_smul _ (hf.comp he)] at ht
  have hd := density_eq hμ
  exact (withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv ..).aemeasurable
    (measurable_const.mul (hf.comp he)).aemeasurable).mp (hd.trans ht)
set_option maxHeartbeats 1600000 in
theorem Split.factor (h : Split μ A B) (hμ : Represents μ id volume)
    (hA : Function.Surjective A) (hB : Function.Surjective B) :
    ∃ (E : Mat K ≃+ Mat K) (l r : Row K → ℝ),
      ∀ᵐ z ∂volume, density μ volume z = l (E z).1 * r (E z).2 := by
  have hs := h.surj hμ.reverse.ac hA hB
  let E := LinearEquiv.ofBijective (A.prod B) ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  obtain ⟨ha,hb⟩ := Split.factors_ac (A:=A) (B:=B) hμ.ac E rfl
  have hp : μ.map E = volume.withDensity (fun z : Mat K =>
      (μ.map A).rnDeriv volume z.1 * (μ.map B).rnDeriv volume z.2) := by
    have e := prod_withDensity (μ:=volume) (ν:=volume)
      (Measure.measurable_rnDeriv (μ.map A) volume) (Measure.measurable_rnDeriv (μ.map B) volume)
    rw [density_eq ha,density_eq hb] at e
    exact Eq.trans h e
  refine ⟨E.toAddEquiv,fun u => (jacLinear E.symm).toReal * density (μ.map A) volume u,
    density (μ.map B) volume,?_⟩
  filter_upwards [linear_density E hμ.ac
    (show Measurable (fun z : Mat K =>
      (μ.map A).rnDeriv volume z.1 * (μ.map B).rnDeriv volume z.2) from
      ((Measure.measurable_rnDeriv ..).comp measurable_fst).mul
        ((Measure.measurable_rnDeriv ..).comp measurable_snd)) hp] with z he
  unfold density
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_mul,← mul_assoc]
  rfl
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {m : Measure Ω} [IsFiniteMeasure m] [NeZero m] {Z : Ω → Mat K}
    {w : K × Ω → ℝ≥0∞} {H : Ω → Form K} {n : ℕ} {c : ℝ≥0∞}
theorem IndependentLabels.no_split
    (h : IndependentLabels m Z w (pairWeight (inverseQ H n) c))
    (hz : Nonflat (m.map Z)) (hH : Shapes H) (hn : n ≠ 0) (hc : Regular c)
    (hA : Function.Surjective A) (hB : Function.Surjective B) (hi : Split (m.map Z) A B) :
    False := by
  obtain ⟨E,l,r,he⟩ := hi.factor (h.volume_class hz) hA hB
  exact h.excluded hz hH hn hc E he
end Erdos89.Pencil
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
-- LimitPoint
abbrev Label (K : Type) := K × Row K
abbrev Line (K : Type) := Label K × Label K
def onLine (a : Line K) (t : K) := a.1 + t • a.2
def evaluate (z : Line K × Row K) : Label K × Label K :=
  (onLine z.1 z.2.1,onLine z.1 z.2.2)
theorem evaluate_cont : Continuous (evaluate (K:=K)) := by
  unfold evaluate onLine
  fun_prop
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
theorem iid_event {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s : Set X}
    (h : ∀ᵐ a ∂μ.prod μ, a.1 ∈ s → a.2 ∈ s)
    (hs : 0 < μ s) : ∀ᵐ x ∂μ, x ∈ s := by
  by_contra h'
  have hm : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx hxs
    exact h' (hx.mono fun y hy => hy hxs)
  apply hs.ne'
  simpa [ae_iff] using hm
variable {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    {ν : Measure (Row K)}
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}
def Wide (m : Measure (Label K)) :=
  ∀ f : Label K →ₗ[K] K, f ≠ 0 → ∀ c, ¬∀ᵐ z ∂m, f z = c
def decode (a : Line K) : Mat K :=
  let x := -a.2.1⁻¹ • a.2.2
  (x,a.1.2 + a.1.1 • x)
def goodLine (a : Line K) : Prop := a.2.1 ≠ 0
theorem decode_meas : Measurable (decode (K:=K)) := by
  unfold decode
  fun_prop
theorem normal_decode {a : Line K} (ha : goodLine a) (t : K) :
    normal (onLine a t).1 (decode a) = (onLine a t).2 := by
  simp only [normal_apply,onLine,decode,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,add_smul,mul_smul,neg_smul,smul_neg,smul_inv_smul₀
      (show a.2.1 ≠ 0 from ha)]
  abel
structure LimitPair (ρ : Measure (Line K)) (P : Measure (Label K)) (ν : Measure (Row K)) :
    Prop where
  source : IsProbabilityMeasure ρ
  label : IsProbabilityMeasure P
  slope : IsProbabilityMeasure ν
  diffuse : ν ≪ volume
  law : (ρ.prod ν).map evaluate = P.prod P
  wide : Wide P
namespace LimitPair
variable (h : LimitPair ρ P ν)
include h
set_option maxHeartbeats 1600000 in
theorem avoid (c : K) : ∀ᵐ z ∂P, z.1 ≠ c := by
  have := h.label
  have := h.slope
  have hp : ∀ᵐ z ∂P.prod P, z.1.1 = c → z.2.1 = c := by
    rw [← h.law]
    apply (ae_map_iff evaluate_cont.measurable.aemeasurable ?_).mpr
    · apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · filter_upwards with a
        by_cases ha : a.2.1 = 0
        · filter_upwards with x
          simp [evaluate,onLine,ha]
        have hu := units_ae ((c-a.1.1)/a.2.1)
        filter_upwards [h.diffuse.ae_le (Measure.quasiMeasurePreserving_fst.ae hu)] with z hz he
        exact False.elim (hz ((eq_div_iff ha).mpr (by
          change a.1.1 + z.1*a.2.1 = c at he
          linear_combination he)))
      simp only [imp_iff_not_or]
      apply MeasurableSet.union
      · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
      exact measurableSet_eq_fun (by fun_prop) measurable_const
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
      (measurableSet_eq_fun (by fun_prop) measurable_const)
  by_contra ha
  have h₀ : 0 < P {z | z.1 = c} := by simpa [ae_iff,pos_iff_ne_zero] using ha
  exact h.wide (LinearMap.fst K K _) (by
    intro he
    have hh := LinearMap.congr_fun he ((1,0) : Label K)
    exact one_ne_zero hh) c (iid_event (s:={z : Label K | z.1 = c}) hp h₀)
theorem regular : ∀ᵐ a ∂ρ, goodLine a := by
  have := h.label
  have := h.slope
  have he : ∀ᵐ z ∂P.prod P, z.2.1 ≠ z.1.1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isOpen_ne_fun continuous_snd.fst continuous_fst.fst).measurableSet).mpr
    exact Eventually.of_forall fun x => h.avoid x.1
  rw [← h.law] at he
  have hp := ae_of_ae_map evaluate_cont.measurable.aemeasurable he
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with a ha
  obtain ⟨z,hz⟩ := ha.exists
  intro e
  simp [evaluate,onLine,e] at hz
end LimitPair
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}
set_option maxHeartbeats 1600000 in
theorem LimitPair.nonflat (h : LimitPair ρ P ν) : Nonflat (ρ.map decode) := by
  have := h.label
  have := h.slope
  intro f hf a b hh
  let l : Label K →ₗ[K] K :=
    f.comp (LinearMap.snd K K (Row K)) + a • (LinearMap.fst K K (Row K))
  have hl (z : Label K) : l z = f z.2 + a * z.1 := rfl
  have hn : l ≠ 0 := by
    intro he
    apply hf
    apply LinearMap.ext
    intro x
    simpa [hl] using LinearMap.congr_fun he ((0,x) : Label K)
  apply h.wide l hn b
  have he : ∀ᵐ z ∂ρ.prod ν, l (evaluate z).1 = b := by
    have hd := ae_of_ae_map decode_meas.aemeasurable hh
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.regular.and hd)] with z hz
    rw [hl]
    change f (onLine z.1 z.2.1).2 + a * (onLine z.1 z.2.1).1 = b
    rw [← normal_decode hz.1,scalar_offset,hz.2.1,hz.2.2,mul_comm a,sub_add_cancel]
  have hp : ∀ᵐ z ∂P.prod P, l z.1 = b := by
    rw [← h.law]
    exact (ae_map_iff evaluate_cont.measurable.aemeasurable
      (measurableSet_eq_fun (l.continuous_of_finiteDimensional.measurable.comp
        measurable_fst) measurable_const)).mpr he
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with z hz
  exact hz.exists.choose_spec
end Erdos89.Pencil
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}
-- RowLimit
def radial (n : ℕ) (s : K) := ENNReal.ofReal (((1+‖s‖^2)^n)⁻¹)
def slopePair (c : ℝ≥0∞) (z : Row K) :=
  jac z.1 z.2 * (c * (radial (2*dim K) z.1 * radial (2*dim K) z.2))
def reference (K : Type) [RCLike K] (c : ℝ≥0∞) : Measure (Row K) :=
  volume.withDensity (slopePair c)
def stretch (a : Line K) := if a.2.1 = 0 then (1:K) else a.2.1
theorem stretch_ne (a : Line K) : stretch a ≠ 0 := by unfold stretch; split <;> simp_all
theorem stretch_meas : Measurable (stretch (K:=K)) :=
  Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
    measurable_const (measurable_fst.comp measurable_snd)
def chartForm (b : K) (r : ℝ) : Form K :=
  ⟨r+r⁻¹*‖b‖^2,(-r⁻¹) • b,r⁻¹⟩
theorem chart_q (b t : K) (r : ℝ) : (chartForm b r).q t = r + r⁻¹*‖t-b‖^2 := by
  simp only [chartForm,Form.q,RCLike.smul_re,RCLike.smul_im,RCLike.norm_sq_eq_def,map_sub]
  ring
theorem chart_normalized (b : K) {r : ℝ} (hr : 0 < r) : Normalized (chartForm b r) := by
  constructor
  · simp only [chartForm,Form.det,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hr)]
    field_simp
    ring
  intro t
  rw [chart_q]
  positivity
def pattern (a : Line K) : Form K := chartForm a.1.1 ‖stretch a‖
theorem pattern_shapes : Shapes (pattern (K:=K)) := by
  have hh : Measurable (fun a : Line K => ‖stretch a‖) := stretch_meas.norm
  refine ⟨?_,?_,?_,fun a => chart_normalized _ (norm_pos_iff.mpr (stretch_ne a))⟩ <;>
    unfold pattern chartForm <;> fun_prop
def slope (a : Line K) (s : K) := (onLine a s).1
def slopes (a : Line K) := Prod.map (slope a) (slope a)
theorem slope_apply (a : Line K) (s : K) : slope a s = a.1.1 + a.2.1 * s := by
  simp [slope,onLine,mul_comm]
theorem slope_volume {a : Line K} (ha : goodLine a) :
    MeasurePreserving (slopes a)
      (ENNReal.ofReal (‖a.2.1‖^(2*dim K)) • volume) volume := by
  have hs := (measurePreserving_add_left volume (a.1.1,a.1.1)).comp (scale_row _ ha)
  have he : slopes a = (fun x => (a.1.1,a.1.1) + x) ∘ (fun x => a.2.1 • x) := by
    ext1 z
    simp [slopes,Prod.ext_iff,slope_apply]
  rwa [he]
theorem inverseQ_slope {a : Line K} (ha : goodLine a) (s : K) (n : ℕ) :
    ENNReal.ofReal (‖a.2.1‖^n) * inverseQ pattern n (slope a s,a) = radial n s := by
  have hr := norm_pos_iff.mpr (show a.2.1 ≠ 0 from ha)
  have hq : (pattern a).q (slope a s) = ‖a.2.1‖ * (1+‖s‖^2) := by
    rw [pattern,chart_q,slope_apply,add_sub_cancel_left,norm_mul,stretch,if_neg ha]
    field_simp
  unfold inverseQ radial
  rw [← ENNReal.ofReal_mul (by positivity),hq,mul_pow,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]
theorem jac_slope (a : Line K) (s t : K) :
    jac (slope a s) (slope a t) = ENNReal.ofReal (‖a.2.1‖^(2*dim K)) * jac s t := by
  rw [jac,jac,slope_apply,slope_apply,add_sub_add_left_eq_sub,← mul_sub,
    norm_mul,mul_pow,ENNReal.ofReal_mul (by positivity)]
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}
set_option maxHeartbeats 1600000 in
theorem mixture_change {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {μ η : Measure B} [SFinite m] [SFinite μ] [SFinite η]
    {f : A → B → B} {q : B × A → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hq : Measurable q)
    (he : ∀ᵐ x ∂m, μ.map (f x) = η.withDensity (fun t => q (t,x))) :
    (m.prod μ).map (fun z => (f z.1 z.2,z.1)) = (η.prod m).withDensity q := by
  have ha : Measurable (fun z : A × B => (f z.1 z.2,z.1)) := hf.prodMk measurable_fst
  ext s hs
  rw [Measure.map_apply ha hs,Measure.prod_apply (ha hs),withDensity_apply q hs,
    ← lintegral_indicator hs,lintegral_prod_symm _ (hq.indicator hs).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  have hm : Measurable (f x) := hf.comp measurable_prodMk_left
  have h := congrArg (fun ν : Measure B => ν ((fun y => (y,x)) ⁻¹' s)) hx
  change (μ.map (f x)) _ = (_ : Measure B) _ at h
  rw [Measure.map_apply hm (measurable_prodMk_right hs),withDensity_apply _
    (measurable_prodMk_right hs),← lintegral_indicator (measurable_prodMk_right hs)] at h
  exact h
variable {c : ℝ≥0∞}
def lineWeight (c : ℝ≥0∞) := pairWeight (inverseQ (pattern (K:=K)) (2*dim K)) c
theorem weight_meas (c : ℝ≥0∞) : Measurable (lineWeight (K:=K) c) := by
  have hg := pattern_shapes.meas (K:=K) (2*dim K)
  unfold lineWeight pairWeight jac
  fun_prop
theorem weight_regular (hc : Regular c) {s t : K} (h : s ≠ t) (a : Line K) :
    Regular (lineWeight c ((s,t),a)) :=
  Regular.mul ⟨jac_pos h,ENNReal.ofReal_lt_top⟩ (hc.mul
    ((pattern_shapes.reg _ _ _).mul (pattern_shapes.reg _ _ _)))
theorem weight_change {a : Line K} (ha : goodLine a) (c : ℝ≥0∞) :
    (reference K c).map (slopes a) = volume.withDensity (fun z => lineWeight c (z,a)) := by
  have hm : Measurable (fun z => lineWeight c (z,a)) :=
    (weight_meas c).comp measurable_prodMk_right
  have he := pull_density (slope_volume ha) hm
  rw [withDensity_smul_measure,← withDensity_smul _
    (hm.comp (slope_volume ha).measurable)] at he
  apply Eq.trans _ he
  unfold reference
  congr 2
  ext1 z
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,slopes,Prod.map,
    lineWeight,pairWeight,slopePair,jac_slope,← inverseQ_slope ha]
  ac_rfl
def setSlopes (z : Line K × Row K) := (slopes z.1 z.2,z.1)
theorem setSlopes_cont : Continuous (setSlopes (K:=K)) := by
  unfold setSlopes slopes Prod.map slope onLine
  fun_prop
theorem LimitPair.slope_law (h : LimitPair ρ P (reference K c)) :
    (ρ.prod (reference K c)).map setSlopes = (volume.prod ρ).withDensity (lineWeight c) := by
  have := h.slope
  have := h.source
  have hm : Measurable (Function.uncurry (slopes (K:=K))) :=
    setSlopes_cont.measurable.fst
  exact mixture_change hm (weight_meas c) (h.regular.mono (fun _ ha => weight_change ha c))
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}
def keepFirst {X A : Type*} (z : (X × X) × A) := (z.1.1,z.2)
theorem keepFirst_meas {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] :
    Measurable (keepFirst (X:=X) (A:=A)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd
def firstWeight {X A : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : (X × X) × A → ℝ≥0∞) (x : X × A) :=
  ∫⁻ t, q ((x.1,t),x.2) ∂μ
theorem firstWeight_meas {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) [SFinite μ] {q : (X × X) × A → ℝ≥0∞} (hq : Measurable q) :
    Measurable (firstWeight μ q) :=
  Measurable.lintegral_prod_right' (f:=fun x : (X × A) × X => q ((x.1.1,x.2),x.1.2))
    (by fun_prop)
set_option maxHeartbeats 1600000 in
theorem firstWeight_project {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) (m : Measure A) [SFinite μ] [SFinite m]
    {q : (X × X) × A → ℝ≥0∞} (hq : Measurable q) :
    (((μ.prod μ).prod m).withDensity q).map keepFirst =
      (μ.prod m).withDensity (firstWeight μ q) := by
  ext s hs
  rw [Measure.map_apply keepFirst_meas hs,withDensity_apply _ (keepFirst_meas hs),
    withDensity_apply _ hs,← lintegral_indicator (keepFirst_meas hs),
    ← lintegral_indicator hs,lintegral_prod_symm _
      (hq.indicator (keepFirst_meas hs)).aemeasurable,
    lintegral_prod_symm _ ((firstWeight_meas μ hq).indicator hs).aemeasurable]
  apply lintegral_congr
  intro a
  have hm : Measurable (fun z => (keepFirst ⁻¹' s).indicator q (z,a)) :=
    (hq.indicator (keepFirst_meas hs)).comp measurable_prodMk_right
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : (x,a) ∈ s
  · simp [indicator,keepFirst,firstWeight,hx]
  simp [indicator,keepFirst,hx]
variable {c : ℝ≥0∞}
theorem weights_nonzero (hc : Regular c) [IsProbabilityMeasure ρ] :
    (∀ᵐ x ∂(volume : Measure K).prod ρ, firstWeight volume (lineWeight c) x ≠ 0) ∧
    (∀ᵐ z ∂(volume : Measure (Row K)).prod ρ, lineWeight c z ≠ 0) := by
  constructor
  · filter_upwards with x he
    have hm : Measurable (fun t => lineWeight c ((x.1,t),x.2)) := (weight_meas c).comp (by fun_prop : Measurable (fun t : K => ((x.1,t),x.2)))
    obtain ⟨t,ht,h⟩ := ((units_ae x.1).and ((lintegral_eq_zero_iff hm).mp he)).exists
    exact (weight_regular hc ht.symm x.2).1.ne' h
  have h : ∀ᵐ z : Row K ∂volume, z.2 ≠ z.1 :=
    (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_snd continuous_fst).measurableSet).mpr
      (Eventually.of_forall units_ae)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  exact (weight_regular hc hz.symm z.2).1.ne'
theorem first_labels [IsProbabilityMeasure ρ]
    (c : ℝ≥0∞) :
    labels ρ decode (firstWeight volume (lineWeight c)) =
      (labeled volume ρ (doubleMap decode) (lineWeight c)).map
        (fun z => (z.1.1,z.2.1)) := by
  unfold labels labeled
  rw [← firstWeight_project volume ρ (weight_meas c),
    Measure.map_map (measurable_fst.prodMk (single_meas decode_meas)) keepFirst_meas,
    Measure.map_map (show Measurable (fun z : Row K × Mat K => (z.1.1,z.2.1))
      by fun_prop) (measurable_fst.prodMk (double_meas decode_meas))]
  rfl
end Erdos89.Pencil
end
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology
namespace Erdos89.Pencil
variable {K : Type} [RCLike K]
variable {ρ : Measure (Line K)} {P : Measure (Label K)} {ν : Measure (Row K)}
namespace LimitPair
variable {c : ℝ≥0∞} (h : LimitPair ρ P (reference K c))
include h
theorem pair_graph :
    labeled volume ρ (doubleMap decode) (lineWeight c) = (P.prod P).map interleave := by
  have := h.slope
  unfold labeled
  rw [← h.slope_law,← h.law,Measure.map_map
    (measurable_fst.prodMk (double_meas decode_meas)) setSlopes_cont.measurable,
    Measure.map_map interleave_meas evaluate_cont.measurable]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.regular] with z hz
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact normal_decode hz z.2.1
  exact normal_decode hz z.2.2
theorem single_graph :
    labels ρ decode (firstWeight volume (lineWeight c)) = P := by
  have := h.source
  have := h.label
  rw [first_labels,h.pair_graph,Measure.map_map (show Measurable
    (fun z : Row K × Mat K => (z.1.1,z.2.1)) by fun_prop) interleave_meas]
  exact Measure.fst_prod
theorem graphs (hc : Regular c) :
    IndependentLabels ρ decode (firstWeight volume (lineWeight c)) (lineWeight c) := by
  have := h.source
  obtain ⟨h₁,h₂⟩ := weights_nonzero (ρ:=ρ) hc
  refine ⟨decode_meas, firstWeight_meas _ (weight_meas c),weight_meas c,h₁,h₂,?_,?_⟩
  · have := h.label
    rw [h.single_graph]
    infer_instance
  rw [h.single_graph,h.pair_graph]
theorem no_split (hc : Regular c)
    {A B : Mat K →ₗ[ℝ] Row K} (ha : Function.Surjective A) (hb : Function.Surjective B)
    (hi : Split (ρ.map decode) A B) : False := by
  have := h.source
  have hsb : StandardBorelSpace (Line K) := ⟨⟨inferInstance,inferInstance,PolishSpace.mk⟩⟩
  have hn : 2 * dim K ≠ 0 := mul_ne_zero (by decide) Module.finrank_pos.ne'
  exact (h.graphs hc).no_split h.nonflat pattern_shapes hn hc ha hb hi
end LimitPair
end Erdos89.Pencil
end
end

open Erdos89.Pencil MeasureTheory
open scoped ENNReal Classical

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro K _ c hc hc'
  dsimp only
  intro m p hm hp hn hd hl hw A B ha hb h
  have H : LimitPair m p (reference K c) := ⟨hm,hp,hn,hd,hl,hw⟩
  exact H.no_split ⟨hc,hc'⟩ ha hb h
