import OMAStatements.S_mo_317327
import Mathlib

namespace Mo317

/- 在次数一至三用齐次余链表述消没。取不变原函数时始终用有序多元组，
不预先假定交错性，这一点在特征三也适用。 -/
def Acyc (G K : Type) [Group G] [Field K] : Prop :=
 (∀ f : G → G → K,
   (∀ g a b, f (g*a) (g*b) = f a b) →
   (∀ a b c, f b c - f a c + f a b = 0) →
   ∀ a b, f a b = 0) ∧
 (∀ f : G → G → G → K,
   (∀ g a b c, f (g*a) (g*b) (g*c) = f a b c) →
   (∀ a b c d, f b c d - f a c d + f a b d - f a b c = 0) →
   ∃ u : G → G → K, (∀ g a b, u (g*a) (g*b) = u a b) ∧
    ∀ a b c, f a b c = u b c - u a c + u a b) ∧
 (∀ f : G → G → G → G → K,
   (∀ g a b c d, f (g*a) (g*b) (g*c) (g*d) = f a b c d) →
   (∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0) →
   ∃ u : G → G → G → K, (∀ g a b c, u (g*a) (g*b) (g*c) = u a b c) ∧
    ∀ a b c d, f a b c d = u b c d - u a c d + u a b d - u a b c)

def Exact3 (G X K : Type) [Group G] [MulAction G X] [Field K] : Prop :=
 ∀ f : X → X → X → X → K,
   (∀ (g : G) a b c d, f (g • a) (g • b) (g • c) (g • d) = f a b c d) →
   (∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0) →
   ∃ u : X → X → X → K, (∀ (g : G) a b c, u (g • a) (g • b) (g • c) = u a b c) ∧
    ∀ a b c d, f a b c d = u b c d - u a c d + u a b d - u a b c

end Mo317

namespace Mo317
abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev Pt := OnePoint ℝ
noncomputable instance slAct : MulAction SL Pt :=
  MulAction.compHom Pt Matrix.SpecialLinearGroup.toGL
end Mo317

namespace Mo317
def Alt {X K : Type} [Field K] (f : X → X → X → X → K) : Prop :=
 (∀ a b c d, f b a c d = -f a b c d) ∧
 (∀ a b c d, f a c b d = -f a b c d) ∧
 (∀ a b c d, f a b d c = -f a b c d)
def KillsAlt (G X K : Type) [Group G] [MulAction G X] [Field K] : Prop :=
 ∀ f : X → X → X → X → K,
   (∀ (g : G) a b c d, f (g • a) (g • b) (g • c) (g • d) = f a b c d) →
   (∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0) →
   Alt f → ∀ a b c d, f a b c d = 0
end Mo317

namespace Mo317
def Five {K : Type} [Field K] (D : ℝ → K) : Prop :=
  D 0 = 0 ∧ D 1 = 0 ∧
  (∀ x, D x⁻¹ = -D x) ∧ (∀ x, D (1-x) = -D x) ∧
  ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 →
    D x - D y + D (y/x) - D ((y/x)*((1-x)/(1-y))) + D ((1-x)/(1-y)) = 0
end Mo317

namespace Mo317
open Polynomial
abbrev RP := Polynomial ℝ
/- 对有理函数 a/b 的两个点取特殊值之差，所得函数满足以下关系。
参数同时乘非零多项式不改变值。 -/
structure Law {V : Type} [AddCommGroup V] (F : RP → RP → V) : Prop where
  self : ∀ a, F a a = 0
  const : ∀ a b, F (C a) (C b) = 0
  scale : ∀ a b d, d ≠ 0 → F (a*d) (b*d) = F a b
  inv : ∀ a b, F a b = -F b a
  sub : ∀ a b, F (b-a) b = -F a b
  five : ∀ a b d e, a ≠ 0 → b ≠ 0 → d ≠ 0 → e ≠ 0 → a ≠ b → d ≠ e →
    F a b - F d e + F (d*b) (e*a) - F (d*(a-b)) ((d-e)*a) + F (e*(a-b)) ((d-e)*b) = 0
end Mo317

namespace Mo317
open Polynomial
structure Pairing {V : Type} [AddCommGroup V] (B : RP → RP → V) : Prop where
  inv : ∀ a b, B a b = - B b a
  self : ∀ a, B a a = 0
  const : ∀ a x, B a (C x) = 0
  mul : ∀ a b c, b ≠ 0 → c ≠ 0 → B a (b*c) = B a b + B a c
noncomputable def wedge {V : Type} [AddCommGroup V] (B : RP → RP → V) (a b : RP) : V :=
  B a (a-b) + B (a-b) b + B b a
end Mo317

namespace Mo317
open Polynomial
def SmallP (a : RP) : Prop := a ≠ 0 ∧ a.natDegree ≤ 1
def SplitP (a : RP) : Prop := ∃ x y : RP, SmallP x ∧ SmallP y ∧ a = x*y
def QuadP (a : RP) : Prop := a.Monic ∧ Irreducible a ∧ a.natDegree = 2
def SplitZero {V : Type} [AddCommGroup V] (F : RP → RP → V) : Prop :=
  ∀ a b, SplitP a → SplitP b → SplitP (a-b) → F a b = 0
end Mo317

namespace Mo317
open Polynomial
noncomputable def form (t : OnePoint ℝ) (a : RP) : ℝ :=
  Option.elim (show Option ℝ from t) (a.coeff 1) (fun x => a.eval x)
end Mo317

namespace Mo317
open Polynomial
/- 用 P 的非实根把次数小于二的实多项式与复数对应。乘积在复数域相等
当且仅当对应多项式之差为 P 的倍数。 -/
structure Chart (P : RP) where
  L : ℂˣ → RP
  index : ℂˣ → OnePoint ℝ
  surj : Function.Surjective index
  sim : ∀ a, SmallP (L a)
  one : L 1 = 1
  real : ∀ (a : ℂˣ), (a : ℂ).im = 0 → ∃ r : ℝ, L a = C r
  lift : ∀ A, SmallP A → ∃ a, L a = A
  diff : ∀ a b c d, a*b = c*d ↔ ∃ r, L a * L b - L c * L d = C r * P
  mul : ∀ u a b r, L a = C r * L b → L (u*a) = C r * L (u*b)
  sub : ∀ u a b c, L a - L b = L c → L (u*a) - L (u*b) = L (u*c)
  ev : ∀ t, ∃ r : ℝ, r ≠ 0 ∧ ∀ a, form (index t) (L a) = r * ((t*a : ℂˣ) : ℂ).im
end Mo317

namespace Mo317
open Polynomial
variable {P : RP} {V : Type} [AddCommGroup V]
noncomputable def relE (Z : Chart P) (F : RP → RP → V) (a b : ℂˣ) : V :=
  F (Z.L a * Z.L b) (Z.L (a*b))
def Cyc (E : ℂˣ → ℂˣ → V) : Prop :=
  (∀ a b, E a b = E b a) ∧
  (∀ a b c, E a b + E (a*b) c = E b c + E a (b*c))
def CharQuad (F : RP → RP → V) (P : RP) : Prop :=
  ∃ w : RP → V, (∀ a, SmallP a → ∀ r : ℝ, r ≠ 0 → w (C r * a) = w a) ∧
    (∀ r, w (C r) = 0) ∧
    ∀ a b c d, SmallP a → SmallP b → SmallP c → SmallP d →
      (∃ r, a*b-c*d = C r * P) →
      F (a*b) (c*d) = w a + w b - (w c + w d)
end Mo317

namespace Mo317
open Polynomial
variable {K : Type} [Field K]
structure DataF (D : ℝ → K) (F : OnePoint ℝ → RP → RP → K) : Prop where
  law : ∀ s t, Law (fun a b => F s a b - F t a b)
  eval : ∀ (s : ℝ) (a b : RP), b.eval s ≠ 0 → F (s : OnePoint ℝ) a b = D (a.eval s / b.eval s)
  prod : ∀ (s : OnePoint ℝ) (a b c d : RP), a.natDegree ≤ 1 → b.natDegree ≤ 1 →
    c.natDegree ≤ 1 → d.natDegree ≤ 1 →
    form s a * form s b ≠ 0 ∨ form s c * form s d ≠ 0 →
    F s (a*b) (c*d) = D (form s a * form s b / (form s c * form s d))
end Mo317

namespace Mo317
open Polynomial
variable {P : RP} {K : Type} [Field K]
def Rotates (Z : Chart P) (F : OnePoint ℝ → RP → RP → K) : Prop :=
  ∀ t s u : ℂˣ,
  (∀ a b, F (Z.index (u*t)) (Z.L a) (Z.L b) - F (Z.index (u*s)) (Z.L a) (Z.L b) =
    F (Z.index t) (Z.L (u*a)) (Z.L (u*b)) - F (Z.index s) (Z.L (u*a)) (Z.L (u*b))) ∧
  ∀ a b, F (Z.index (u*t)) (Z.L a * Z.L b) (Z.L (a*b)) - F (Z.index (u*s)) (Z.L a * Z.L b) (Z.L (a*b)) =
    F (Z.index t) (Z.L (u*a) * Z.L (u*b)) (Z.L (u*(a*b)) * Z.L u) -
    F (Z.index s) (Z.L (u*a) * Z.L (u*b)) (Z.L (u*(a*b)) * Z.L u)
end Mo317

namespace Mo317
open Polynomial
variable {V : Type} [AddCommGroup V]
def LinearPair (F B : RP → RP → V) : Prop :=
 Pairing B ∧ (∀ a P, QuadP P → B a P = 0) ∧
 (∀ a b, SmallP a → SmallP b → F a b = wedge B a b) ∧
 SplitZero (fun a b => F a b - wedge B a b)
end Mo317

section
open CategoryTheory groupHomology Finsupp
noncomputable section
namespace Mo317


private abbrev barC (G K : Type) [Zero K] (n : ℕ) := (Fin n → G) →₀ K
private abbrev barD (G K : Type) [Group G] [Field K] (n : ℕ) :
    barC G K (n + 1) →ₗ[K] barC G K n :=
  (inhomogeneousChains.d (Rep.trivial K G K) n).hom

variable {G : Type} [Group G] {K : Type} [Field K]

set_option maxHeartbeats 1800000 in
private lemma barDSingle (n : ℕ) (g : Fin (n + 1) → G) (r : K) :
    barD G K n (single g r) = single (fun i : Fin n => g i.succ) r +
      Finset.univ.sum (fun j : Fin (n + 1) =>
        (-1 : K) ^ ((j : ℕ) + 1) • single (Fin.contractNth j (· * ·) g) r) :=
  inhomogeneousChains.d_single (A := Rep.trivial K G K) n g r

set_option maxHeartbeats 1800000 in
private lemma barD2 (a b c : G) (r : K) :
    barD G K 2 (single ![a,b,c] r) =
      single ![b,c] r - single ![a*b,c] r +
        single ![a,b*c] r - single ![a,b] r := by
  have h0 : Fin.contractNth (0 : Fin 3) (· * ·) ![a,b,c] = ![a*b,c] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth ((0 : Fin 2).succ) (· * ·) ![a,b,c] = ![a,b*c] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth ((0 : Fin 1).succ.succ) (· * ·) ![a,b,c] = ![a,b] := by
    ext i; fin_cases i <;> rfl
  have ht : (fun i : Fin 2 => (![a,b,c] : Fin 3 → G) i.succ) = ![b,c] := by
    ext i; fin_cases i <;> rfl
  rw [barDSingle]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_succ, pow_zero, neg_mul, one_mul, neg_neg, neg_one_smul, one_smul,
    add_zero, h0, h1, h2, ht, sub_eq_add_neg, add_assoc]

set_option maxHeartbeats 1800000 in
private lemma barD3 (a b c d : G) (r : K) :
    barD G K 3 (single ![a,b,c,d] r) =
      single ![b,c,d] r - single ![a*b,c,d] r +
        single ![a,b*c,d] r - single ![a,b,c*d] r + single ![a,b,c] r := by
  have h0 : Fin.contractNth (0 : Fin 4) (· * ·) ![a,b,c,d] = ![a*b,c,d] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth ((0 : Fin 3).succ) (· * ·) ![a,b,c,d] = ![a,b*c,d] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth ((0 : Fin 2).succ.succ) (· * ·) ![a,b,c,d] = ![a,b,c*d] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth ((0 : Fin 1).succ.succ.succ) (· * ·) ![a,b,c,d] = ![a,b,c] := by
    ext i; fin_cases i <;> rfl
  have ht : (fun i : Fin 3 => (![a,b,c,d] : Fin 4 → G) i.succ) = ![b,c,d] := by
    ext i; fin_cases i <;> rfl
  rw [barDSingle]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    pow_succ, pow_zero, neg_mul, one_mul, neg_neg, neg_one_smul, one_smul,
    add_zero, h0, h1, h2, h3, ht, sub_eq_add_neg, add_assoc]

/- 齐次三阶上闭链均为上边界时，三阶群同调为零。 -/
set_option maxHeartbeats 1800000 in
theorem ofCocycles {G : Type} [Group G] {K : Type} [Field K]
 (h : ∀ f : G → G → G → G → K,
   (∀ g a b c d, f (g*a) (g*b) (g*c) (g*d) = f a b c d) →
   (∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0) →
   ∃ u : G → G → G → K, (∀ g a b c, u (g*a) (g*b) (g*c) = u a b c) ∧
    ∀ a b c d, f a b c d = u b c d - u a c d + u a b d - u a b c) :
 Subsingleton (groupHomology (Rep.trivial K G K) 3) := by
  classical
  let C := inhomogeneousChains (Rep.trivial K G K)
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply (C.exactAt_iff_isZero_homology 3).mp
  rw [HomologicalComplex.exactAt_iff' _ 4 3 2 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  change ∀ z : barC G K 3, barD G K 2 z = 0 → ∃ w, barD G K 3 w = z
  intro z hz
  change z ∈ LinearMap.range (barD G K 3)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ z).mp
  intro φ hφ
  have hkill (w : barC G K 4) : φ (barD G K 3 w) = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨w, rfl⟩
  let f : G → G → G → G → K := fun a b c d =>
    φ (single ![a⁻¹*b, b⁻¹*c, c⁻¹*d] 1)
  have hinv : ∀ g a b c d, f (g*a) (g*b) (g*c) (g*d) = f a b c d := by
    intro g a b c d
    simp [f, mul_assoc]
  have hcoc : ∀ a b c d e,
      f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0 := by
    intro a b c d e
    have hh := hkill (single ![a⁻¹*b, b⁻¹*c, c⁻¹*d, d⁻¹*e] 1)
    rw [barD3] at hh
    simpa [f, map_add, map_sub, mul_assoc] using hh
  obtain ⟨u, hu, hfu⟩ := h f hinv hcoc
  let ψ : barC G K 2 →ₗ[K] K :=
    Finsupp.linearCombination K (fun g : Fin 2 → G => u 1 (g 0) (g 0 * g 1))
  have heq : φ = ψ.comp (barD G K 2) := by
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext
    intro r
    have hg : g = ![g 0, g 1, g 2] := by
      ext i; fin_cases i <;> rfl
    have hh := hfu 1 (g 0) (g 0 * g 1) (g 0 * g 1 * g 2)
    have hu' := hu (g 0) 1 (g 1) (g 1 * g 2)
    simp only [mul_one] at hu'
    simp [f, mul_assoc] at hh
    rw [hu'] at hh
    change φ (single g r) = ψ (barD G K 2 (single g r))
    rw [hg, barD2]
    have hs : single ![g 0, g 1, g 2] r = r • single ![g 0, g 1, g 2] (1 : K) := by
      simp
    rw [hs, map_smul]
    simp only [map_sub, map_add]
    simp [ψ, hh, smul_eq_mul, mul_add, mul_sub, mul_assoc]
  rw [heq, LinearMap.comp_apply, hz, map_zero]

end Mo317

end
end

namespace Mo317

private def abelH1 (G K : Type) [Group G] [Field K] : Prop :=
 ∀ f : G → G → K,
   (∀ g a b, f (g*a) (g*b) = f a b) →
   (∀ a b c, f b c - f a c + f a b = 0) → ∀ a b, f a b = 0
private def abelH2 (G K : Type) [Group G] [Field K] : Prop :=
 ∀ f : G → G → G → K,
   (∀ g a b c, f (g*a) (g*b) (g*c) = f a b c) →
   (∀ a b c d, f b c d - f a c d + f a b d - f a b c = 0) →
   ∃ u : G → G → K, (∀ g a b, u (g*a) (g*b) = u a b) ∧
    ∀ a b c, f a b c = u b c - u a c + u a b

private theorem abel_one {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    (h : Function.Surjective (fun x : G => x^p)) : abelH1 G (ZMod p) := by
  intro f hi hc
  have hzero : f 1 1 = 0 := by simpa using hc 1 1 1
  have hadd (a b : G) : f 1 (a*b) = f 1 a + f 1 b := by
    have hi' := hi a 1 b
    simp only [mul_one] at hi'
    have hc' := hc 1 a (a*b)
    rw [hi'] at hc'
    linear_combination -hc'
  have hpow (a : G) (n : ℕ) : f 1 (a^n) = (n : ZMod p) * f 1 a := by
    induction n with
    | zero => simp [hzero]
    | succ n ih => rw [pow_succ, hadd, ih]; push_cast; ring
  have hall (a : G) : f 1 a = 0 := by
    obtain ⟨b, rfl⟩ := h a
    simpa using hpow b p
  intro a b
  have hi' := hi a⁻¹ a b
  simpa [hall] using hi'.symm

variable {G K : Type} [CommGroup G] [Field K]

private def abelSh11 (f : G → G → G → K) (a b x y : G) : K :=
  (f (a*x) (b*x) (b*y)) - (f (a*x) (a*y) (b*y))
private theorem abelSh11_inv_left
    (f : G → G → G → K)
    (hi : ∀ g r s t, f (g*r) (g*s) (g*t) = f r s t)
    (g a b x y : G) :
    abelSh11 f (g*a) (g*b) x y = abelSh11 f a b x y := by
  simp only [abelSh11, mul_assoc, hi]
private theorem abelSh11_inv_right
    (f : G → G → G → K)
    (hi : ∀ g r s t, f (g*r) (g*s) (g*t) = f r s t)
    (g a b x y : G) :
    abelSh11 f a b (g*x) (g*y) = abelSh11 f a b x y := by
  have he (r s : G) : r*(g*s) = g*(r*s) := by ac_rfl
  simp only [abelSh11, he, hi]
private def abelSh21 (f : G → G → G → G → K) (a b c x y : G) : K :=
  (f (a*x) (b*x) (c*x) (c*y)) - (f (a*x) (b*x) (b*y) (c*y)) + (f (a*x) (a*y) (b*y) (c*y))
private theorem abelSh21_inv_left
    (f : G → G → G → G → K)
    (hi : ∀ g r s t u, f (g*r) (g*s) (g*t) (g*u) = f r s t u)
    (g a b c x y : G) :
    abelSh21 f (g*a) (g*b) (g*c) x y = abelSh21 f a b c x y := by
  simp only [abelSh21, mul_assoc, hi]
private theorem abelSh21_inv_right
    (f : G → G → G → G → K)
    (hi : ∀ g r s t u, f (g*r) (g*s) (g*t) (g*u) = f r s t u)
    (g a b c x y : G) :
    abelSh21 f a b c (g*x) (g*y) = abelSh21 f a b c x y := by
  have he (r s : G) : r*(g*s) = g*(r*s) := by ac_rfl
  simp only [abelSh21, he, hi]
private def abelSh12 (f : G → G → G → G → K) (a b x y z : G) : K :=
  (f (a*x) (b*x) (b*y) (b*z)) - (f (a*x) (a*y) (b*y) (b*z)) + (f (a*x) (a*y) (a*z) (b*z))
private theorem abelSh12_inv_left
    (f : G → G → G → G → K)
    (hi : ∀ g r s t u, f (g*r) (g*s) (g*t) (g*u) = f r s t u)
    (g a b x y z : G) :
    abelSh12 f (g*a) (g*b) x y z = abelSh12 f a b x y z := by
  simp only [abelSh12, mul_assoc, hi]
private theorem abelSh12_inv_right
    (f : G → G → G → G → K)
    (hi : ∀ g r s t u, f (g*r) (g*s) (g*t) (g*u) = f r s t u)
    (g a b x y z : G) :
    abelSh12 f a b (g*x) (g*y) (g*z) = abelSh12 f a b x y z := by
  have he (r s : G) : r*(g*s) = g*(r*s) := by ac_rfl
  simp only [abelSh12, he, hi]
private theorem abelSh11_coc (f : G → G → G → K)
    (hc : ∀ r s t u, (f s t u) - (f r t u) + (f r s u) - (f r s t) = 0) (a b c x y : G) :
    abelSh11 f b c x y - abelSh11 f a c x y + abelSh11 f a b x y
      + f (a*y) (b*y) (c*y) - f (a*x) (b*x) (c*x) = 0 := by
  simp only [abelSh11]
  linear_combination (hc (a*x) (b*x) (c*x) (c*y)) - (hc (a*x) (b*x) (b*y) (c*y)) + (hc (a*x) (a*y) (b*y) (c*y))
private theorem abelSh21_coc (f : G → G → G → G → K)
    (hc : ∀ r s t u v, (f s t u v) - (f r t u v) + (f r s u v) - (f r s t v) + (f r s t u) = 0) (a b c d x y : G) :
    abelSh21 f b c d x y - abelSh21 f a c d x y + abelSh21 f a b d x y
      - abelSh21 f a b c x y - f (a*y) (b*y) (c*y) (d*y)
      + f (a*x) (b*x) (c*x) (d*x) = 0 := by
  simp only [abelSh21]
  linear_combination (hc (a*x) (b*x) (c*x) (d*x) (d*y)) - (hc (a*x) (b*x) (c*x) (c*y) (d*y)) + (hc (a*x) (b*x) (b*y) (c*y) (d*y)) - (hc (a*x) (a*y) (b*y) (c*y) (d*y))
private theorem abelSh22_coc (f : G → G → G → G → K)
    (hc : ∀ r s t u v, (f s t u v) - (f r t u v) + (f r s u v) - (f r s t v) + (f r s t u) = 0) (a b c x y z : G) :
    abelSh12 f b c x y z - abelSh12 f a c x y z + abelSh12 f a b x y z
      + abelSh21 f a b c y z - abelSh21 f a b c x z + abelSh21 f a b c x y = 0 := by
  simp only [abelSh21, abelSh12]
  linear_combination (hc (a*x) (b*x) (c*x) (c*y) (c*z)) - (hc (a*x) (b*x) (b*y) (c*y) (c*z)) + (hc (a*x) (b*x) (b*y) (b*z) (c*z)) + (hc (a*x) (a*y) (b*y) (c*y) (c*z)) - (hc (a*x) (a*y) (b*y) (b*z) (c*z)) + (hc (a*x) (a*y) (a*z) (b*z) (c*z))
private def abelEZ1 (f : G → G → G → K) (a b : G × G) : K :=
  -(f (a.1*a.2) (a.1*b.2) (b.1*b.2))
private theorem abelEZ1_inv (f : G → G → G → K)
    (hi : ∀ g r s t, f (g*r) (g*s) (g*t) = f r s t)
    (g a b : G × G) :
    abelEZ1 f (g*a) (g*b) = abelEZ1 f a b := by
  have he (r s : G × G) : (g*r).1*(g*s).2 = (g.1*g.2)*(r.1*s.2) := by
    dsimp; ac_rfl
  simp only [abelEZ1, he, hi]
set_option maxHeartbeats 2000000 in
private theorem abelEZ1_coc (f : G → G → G → K)
    (hc : ∀ r s t u, (f s t u) - (f r t u) + (f r s u) - (f r s t) = 0) (a b c : G × G) :
    f (a.1*a.2) (b.1*b.2) (c.1*c.2) = f (a.1*c.2) (b.1*c.2) (c.1*c.2) + f (a.1*a.2) (a.1*b.2) (a.1*c.2) + abelSh11 f a.1 b.1 b.2 c.2 + ((abelEZ1 f b c) - (abelEZ1 f a c) + (abelEZ1 f a b)) := by
  simp only [abelEZ1, abelSh11]
  linear_combination (hc (a.1*a.2) (a.1*a.2) (b.1*b.2) (c.1*c.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*b.2) (a.1*c.2)) - (hc (a.1*a.2) (a.1*b.2) (b.1*b.2) (b.1*c.2)) + (hc (a.1*a.2) (a.1*b.2) (a.1*c.2) (b.1*c.2)) - (hc (a.1*a.2) (a.1*c.2) (b.1*c.2) (c.1*c.2)) + (hc (a.1*a.2) (b.1*b.2) (b.1*c.2) (c.1*c.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*c.2) (c.1*c.2)) + (hc (a.1*a.2) (a.1*a.2) (a.1*b.2) (b.1*b.2))
private def abelEZ2 (f : G → G → G → G → K) (a b c : G × G) : K :=
  (f (a.1*a.2) (a.1*a.2) (b.1*b.2) (c.1*c.2)) - (f (a.1*a.2) (a.1*a.2) (a.1*b.2) (a.1*c.2)) - (f (a.1*a.2) (a.1*b.2) (b.1*b.2) (b.1*c.2)) + (f (a.1*a.2) (a.1*b.2) (a.1*c.2) (b.1*c.2)) - (f (a.1*a.2) (a.1*c.2) (b.1*c.2) (c.1*c.2)) + (f (a.1*a.2) (b.1*b.2) (b.1*c.2) (c.1*c.2)) - (f (a.1*a.2) (a.1*a.2) (a.1*c.2) (c.1*c.2)) + (f (a.1*a.2) (a.1*a.2) (a.1*b.2) (b.1*b.2))
private theorem abelEZ2_inv (f : G → G → G → G → K)
    (hi : ∀ g r s t u, f (g*r) (g*s) (g*t) (g*u) = f r s t u)
    (g a b c : G × G) :
    abelEZ2 f (g*a) (g*b) (g*c) = abelEZ2 f a b c := by
  have he (r s : G × G) : (g*r).1*(g*s).2 = (g.1*g.2)*(r.1*s.2) := by
    dsimp; ac_rfl
  simp only [abelEZ2, he, hi]
set_option maxHeartbeats 2000000 in
private theorem abelEZ2_coc (f : G → G → G → G → K)
    (hc : ∀ r s t u v, (f s t u v) - (f r t u v) + (f r s u v) - (f r s t v) + (f r s t u) = 0) (a b c d : G × G) :
    f (a.1*a.2) (b.1*b.2) (c.1*c.2) (d.1*d.2) = f (a.1*d.2) (b.1*d.2) (c.1*d.2) (d.1*d.2) + f (a.1*a.2) (a.1*b.2) (a.1*c.2) (a.1*d.2) + abelSh21 f a.1 b.1 c.1 c.2 d.2 + abelSh12 f a.1 b.1 b.2 c.2 d.2 + ((abelEZ2 f b c d) - (abelEZ2 f a c d) + (abelEZ2 f a b d) - (abelEZ2 f a b c)) := by
  simp only [abelEZ2, abelSh21, abelSh12]
  linear_combination (hc (a.1*a.2) (a.1*a.2) (b.1*b.2) (c.1*c.2) (d.1*d.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*b.2) (a.1*c.2) (a.1*d.2)) - (hc (a.1*a.2) (a.1*b.2) (b.1*b.2) (b.1*c.2) (b.1*d.2)) + (hc (a.1*a.2) (a.1*b.2) (a.1*c.2) (b.1*c.2) (b.1*d.2)) - (hc (a.1*a.2) (a.1*b.2) (a.1*c.2) (a.1*d.2) (b.1*d.2)) - (hc (a.1*a.2) (a.1*c.2) (b.1*c.2) (c.1*c.2) (c.1*d.2)) + (hc (a.1*a.2) (a.1*c.2) (b.1*c.2) (b.1*d.2) (c.1*d.2)) - (hc (a.1*a.2) (a.1*c.2) (a.1*d.2) (b.1*d.2) (c.1*d.2)) - (hc (a.1*a.2) (a.1*d.2) (b.1*d.2) (c.1*d.2) (d.1*d.2)) - (hc (a.1*a.2) (b.1*b.2) (b.1*b.2) (c.1*c.2) (d.1*d.2)) + (hc (a.1*a.2) (b.1*b.2) (b.1*b.2) (b.1*c.2) (b.1*d.2)) + (hc (a.1*a.2) (b.1*b.2) (b.1*c.2) (c.1*c.2) (c.1*d.2)) - (hc (a.1*a.2) (b.1*b.2) (b.1*c.2) (b.1*d.2) (c.1*d.2)) + (hc (a.1*a.2) (b.1*b.2) (b.1*d.2) (c.1*d.2) (d.1*d.2)) - (hc (a.1*a.2) (b.1*b.2) (c.1*c.2) (c.1*d.2) (d.1*d.2)) + (hc (a.1*a.2) (b.1*b.2) (b.1*b.2) (b.1*d.2) (d.1*d.2)) - (hc (a.1*a.2) (b.1*b.2) (b.1*b.2) (b.1*c.2) (c.1*c.2)) + (hc (a.1*a.2) (a.1*a.2) (a.1*a.2) (c.1*c.2) (d.1*d.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*a.2) (a.1*c.2) (a.1*d.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*c.2) (c.1*c.2) (c.1*d.2)) + (hc (a.1*a.2) (a.1*a.2) (a.1*c.2) (a.1*d.2) (c.1*d.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*d.2) (c.1*d.2) (d.1*d.2)) + (hc (a.1*a.2) (a.1*a.2) (c.1*c.2) (c.1*d.2) (d.1*d.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*a.2) (b.1*b.2) (d.1*d.2)) + (hc (a.1*a.2) (a.1*a.2) (a.1*a.2) (a.1*b.2) (a.1*d.2)) + (hc (a.1*a.2) (a.1*a.2) (a.1*b.2) (b.1*b.2) (b.1*d.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*b.2) (a.1*d.2) (b.1*d.2)) + (hc (a.1*a.2) (a.1*a.2) (a.1*d.2) (b.1*d.2) (d.1*d.2)) - (hc (a.1*a.2) (a.1*a.2) (b.1*b.2) (b.1*d.2) (d.1*d.2)) + (hc (a.1*a.2) (a.1*a.2) (a.1*a.2) (b.1*b.2) (c.1*c.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*a.2) (a.1*b.2) (a.1*c.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*b.2) (b.1*b.2) (b.1*c.2)) + (hc (a.1*a.2) (a.1*a.2) (a.1*b.2) (a.1*c.2) (b.1*c.2)) - (hc (a.1*a.2) (a.1*a.2) (a.1*c.2) (b.1*c.2) (c.1*c.2)) + (hc (a.1*a.2) (a.1*a.2) (b.1*b.2) (b.1*c.2) (c.1*c.2))
private theorem abel_primitive2 (h1 : abelH1 G K) (f : G → G → G → K)
    (hi : ∀ g a b c, f (g*a) (g*b) (g*c) = f a b c)
    (hc : ∀ a b c d, f b c d - f a c d + f a b d - f a b c = 0) :
    ∃ u : (G × G) → (G × G) → K,
      (∀ g a b, u (g*a) (g*b) = u a b) ∧
      ∀ a b c, f (a.1*a.2) (b.1*b.2) (c.1*c.2) =
        f a.1 b.1 c.1 + f a.2 b.2 c.2 + u b c - u a c + u a b := by
  have hs (a b x y : G) : abelSh11 f a b x y = 0 := by
    apply h1 (fun a b => abelSh11 f a b x y)
    · intro g a b
      exact abelSh11_inv_left f hi g a b x y
    · intro a b c
      have hh := abelSh11_coc f hc a b c x y
      have hx : f (a*x) (b*x) (c*x) = f a b c := by
        simpa only [mul_comm] using hi x a b c
      have hy : f (a*y) (b*y) (c*y) = f a b c := by
        simpa only [mul_comm] using hi y a b c
      rw [hx, hy] at hh
      linear_combination hh
  refine ⟨abelEZ1 f, abelEZ1_inv f hi, ?_⟩
  intro a b c
  have he := abelEZ1_coc f hc a b c
  have hx : f (a.1*c.2) (b.1*c.2) (c.1*c.2) = f a.1 b.1 c.1 := by
    simpa only [mul_comm] using hi c.2 a.1 b.1 c.1
  rw [hx, hi, hs] at he
  linear_combination he

/- 低阶上同调消没后，群乘法拉回的三次余循环模余边界等于两个投影拉回之和。
迭代到 p 次，借助 p 次幂映射可逆得到消没。 -/
private theorem abel_primitive3 (h1 : abelH1 G K) (h2 : abelH2 G K)
    (f : G → G → G → G → K)
    (hi : ∀ g a b c d, f (g*a) (g*b) (g*c) (g*d) = f a b c d)
    (hc : ∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0) :
    ∃ u : (G × G) → (G × G) → (G × G) → K,
      (∀ g a b c, u (g*a) (g*b) (g*c) = u a b c) ∧
      ∀ a b c d, f (a.1*a.2) (b.1*b.2) (c.1*c.2) (d.1*d.2) =
        f a.1 b.1 c.1 d.1 + f a.2 b.2 c.2 d.2 +
        u b c d - u a c d + u a b d - u a b c := by
  classical
  have hs (t : G) : ∃ v : G → G → K,
      (∀ g a b, v (g*a) (g*b) = v a b) ∧
      ∀ a b c, abelSh21 f a b c 1 t = v b c - v a c + v a b := by
    apply h2 (fun a b c => abelSh21 f a b c 1 t)
    · intro g a b c
      exact abelSh21_inv_left f hi g a b c 1 t
    · intro a b c d
      have hh := abelSh21_coc f hc a b c d 1 t
      have ht : f (a*t) (b*t) (c*t) (d*t) = f a b c d := by
        simpa only [mul_comm] using hi t a b c d
      simp only [mul_one, ht] at hh
      linear_combination hh
  choose v hv hd using hs
  let U : G → G → G → G → K := fun a b x y => v (x⁻¹*y) a b
  have hUa (g a b x y : G) : U (g*a) (g*b) x y = U a b x y := hv _ _ _ _
  have hUb (g a b x y : G) : U a b (g*x) (g*y) = U a b x y := by
    have he : (g*x)⁻¹*(g*y) = x⁻¹*y := by group
    change v ((g*x)⁻¹*(g*y)) a b = v (x⁻¹*y) a b
    rw [he]
  have hUd (a b c x y : G) :
      abelSh21 f a b c x y = U b c x y - U a c x y + U a b x y := by
    have hh := abelSh21_inv_right f hi x⁻¹ a b c x y
    simp only [inv_mul_cancel] at hh
    rw [← hh]
    exact hd _ _ _ _
  have hmixed (a b x y z : G) :
      abelSh12 f a b x y z = -(U a b y z - U a b x z + U a b x y) := by
    have hz : ∀ a b, abelSh12 f a b x y z +
        (U a b y z - U a b x z + U a b x y) = 0 := by
      apply h1
      · intro g a b
        simp only [abelSh12_inv_left f hi, hUa]
      · intro a b c
        have hh := abelSh22_coc f hc a b c x y z
        rw [hUd, hUd, hUd] at hh
        linear_combination hh
    linear_combination hz a b
  refine ⟨fun a b c => abelEZ2 f a b c + U a.1 b.1 b.2 c.2, ?_, ?_⟩
  · intro g a b c
    dsimp only
    rw [abelEZ2_inv f hi]
    change _ + U (g.1*a.1) (g.1*b.1) (g.2*b.2) (g.2*c.2) = _
    rw [hUa, hUb]
  · intro a b c d
    have he := abelEZ2_coc f hc a b c d
    have hx : f (a.1*d.2) (b.1*d.2) (c.1*d.2) (d.1*d.2) = f a.1 b.1 c.1 d.1 := by
      simpa only [mul_comm] using hi d.2 a.1 b.1 c.1 d.1
    rw [hx, hi, hUd, hmixed] at he
    dsimp only
    linear_combination he

private theorem abel_power2 (h1 : abelH1 G K) (f : G → G → G → K)
    (hi : ∀ g a b c, f (g*a) (g*b) (g*c) = f a b c) (hc : ∀ a b c d, (f b c d) - (f a c d) + (f a b d) - (f a b c) = 0) (n : ℕ) :
    ∃ u : G → G → K, (∀ g a b, u (g*a) (g*b) = u a b) ∧
      ∀ a b c, f (a^n) (b^n) (c^n) = (n : K)*f a b c + ((u b c) - (u a c) + (u a b)) := by
  obtain ⟨v, hv, hd⟩ := abel_primitive2 h1 f hi hc
  induction n with
  | zero =>
    refine ⟨fun _ _ => f 1 1 1, by intros; rfl, ?_⟩
    intro a b c
    simp

  | succ n ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨fun a b => u a b + v (a^n, a) (b^n, b), ?_, ?_⟩
    · intro g a b
      dsimp only
      rw [hu]
      have hh := hv (g^n, g) (a^n, a) (b^n, b)
      simp only [Prod.mul_def, mul_pow] at hh ⊢
      rw [hh]
    · intro a b c
      dsimp only
      have hh := hd (a^n, a) (b^n, b) (c^n, c)
      dsimp only at hh
      rw [he] at hh
      simp only [pow_succ, Nat.cast_succ]
      linear_combination hh

private theorem abel_power3 (h1 : abelH1 G K) (h2 : abelH2 G K) (f : G → G → G → G → K)
    (hi : ∀ g a b c d, f (g*a) (g*b) (g*c) (g*d) = f a b c d) (hc : ∀ a b c d e, (f b c d e) - (f a c d e) + (f a b d e) - (f a b c e) + (f a b c d) = 0) (n : ℕ) :
    ∃ u : G → G → G → K, (∀ g a b c, u (g*a) (g*b) (g*c) = u a b c) ∧
      ∀ a b c d, f (a^n) (b^n) (c^n) (d^n) = (n : K)*f a b c d + ((u b c d) - (u a c d) + (u a b d) - (u a b c)) := by
  obtain ⟨v, hv, hd⟩ := abel_primitive3 h1 h2 f hi hc
  induction n with
  | zero =>
    have hz : f 1 1 1 1 = 0 := by simpa using hc 1 1 1 1 1
    refine ⟨fun _ _ _ => 0, by intros; rfl, ?_⟩
    intro a b c d
    simp [hz]

  | succ n ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨fun a b c => u a b c + v (a^n, a) (b^n, b) (c^n, c), ?_, ?_⟩
    · intro g a b c
      dsimp only
      rw [hu]
      have hh := hv (g^n, g) (a^n, a) (b^n, b) (c^n, c)
      simp only [Prod.mul_def, mul_pow] at hh ⊢
      rw [hh]
    · intro a b c d
      dsimp only
      have hh := hd (a^n, a) (b^n, b) (c^n, c) (d^n, d)
      dsimp only at hh
      rw [he] at hh
      simp only [pow_succ, Nat.cast_succ]
      linear_combination hh

theorem abelAcyc {G : Type} [CommGroup G] {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) (h : Function.Bijective (fun x : G => x^p)) : Acyc G (ZMod p) := by
  have h1 : abelH1 G (ZMod p) := abel_one h.2
  let e : G ≃* G := MulEquiv.ofBijective (powMonoidHom p) h
  have er (a : G) : (e.symm a)^p = a := e.apply_symm_apply a
  have h2 : abelH2 G (ZMod p) := by
    intro f hi hc
    obtain ⟨u, hu, hd⟩ := abel_power2 h1 f hi hc p
    refine ⟨fun a b => u (e.symm a) (e.symm b), ?_, ?_⟩
    · intro g a b
      simp only [map_mul, hu]
    · intro a b c
      have hh := hd (e.symm a) (e.symm b) (e.symm c)
      simpa only [er, ZMod.natCast_self, zero_mul, zero_add] using hh
  refine ⟨h1, h2, ?_⟩
  intro f hi hc
  obtain ⟨u, hu, hd⟩ := abel_power3 h1 h2 f hi hc p
  refine ⟨fun a b c => u (e.symm a) (e.symm b) (e.symm c), ?_, ?_⟩
  · intro g a b c
    simp only [map_mul, hu]
  · intro a b c d
    have hh := hd (e.symm a) (e.symm b) (e.symm c) (e.symm d)
    simpa only [er, ZMod.natCast_self, zero_mul, zero_add] using hh

end Mo317

namespace Mo317


/- 一阶不变齐次上链的正合性。 -/
def Exact1 (G X K : Type) [Group G] [MulAction G X] [Field K] : Prop :=
 ∀ f : X → X → K,
   (∀ (g : G) a b, f (g • a) (g • b) = f a b) →
   (∀ a b c, f b c - f a c + f a b = 0) →
   ∃ u : X → K, (∀ (g : G) a, u (g • a) = u a) ∧
    ∀ a b, f a b = u b - u a

/- 二阶不变齐次上链的正合性。 -/
def Exact2 (G X K : Type) [Group G] [MulAction G X] [Field K] : Prop :=
 ∀ f : X → X → X → K,
   (∀ (g : G) a b c, f (g • a) (g • b) (g • c) = f a b c) →
   (∀ a b c d, f b c d - f a c d + f a b d - f a b c = 0) →
   ∃ u : X → X → K, (∀ (g : G) a b, u (g • a) (g • b) = u a b) ∧
    ∀ a b c, f a b c = u b c - u a c + u a b

set_option maxHeartbeats 1800000 in
private theorem desc_orbits {G Y : Type} [Group G] [MulAction G Y] :
 ∃ r : Y → Y, ∃ t : Y → G,
   (∀ (g : G) y, r (g • y) = r y) ∧ (∀ y, t y • r y = y) := by
 classical
 let q : Y → MulAction.orbitRel.Quotient G Y := Quotient.mk _
 let r : Y → Y := fun y => (q y).out
 have hr : ∀ (g : G) y, r (g • y) = r y := by
   intro g y
   apply congrArg Quotient.out
   exact MulAction.orbitRel.Quotient.quotient_smul_eq
 have ht : ∀ y, ∃ g : G, g • r y = y := by
   intro y
   exact Quotient.exact (Quotient.out_eq (q y)).symm
 choose t ht using ht
 exact ⟨r, t, hr, ht⟩

set_option maxHeartbeats 1800000 in
private theorem desc_retract {G : Type} [Group G] (H : Subgroup G) :
 ∃ r : G → H, ∀ (h : H) a, r ((h : G) * a) = h * r a := by
 obtain ⟨s, r, hs, hr⟩ := desc_orbits (G := H) (Y := G)
 refine ⟨r, ?_⟩
 intro h a
 apply Subtype.ext
 apply mul_right_cancel (b := s a)
 have e := hr ((h : G) * a)
 change (r ((h : G) * a) : G) * s ((h : G) * a) = (h : G) * a at e
 have e' := hr a
 change (r a : G) * s a = a at e'
 change (r ((h : G) * a) : G) * s a = ((h : G) * (r a : G)) * s a
 rw [mul_assoc, e']
 simpa only [show s ((h : G) * a) = s a from hs h a] using e

set_option maxHeartbeats 1800000 in
private theorem desc_local1 {G K : Type} [Group G] [Field K]
 (H : Subgroup G) (hH : Acyc H K) (f : G → G → K)
 (hi : ∀ (h : H) a b, f ((h:G)*a) ((h:G)*b) = f a b)
 (hc : ∀ a b c, f b c - f a c + f a b = 0) :
 ∃ u : G → K, (∀ (h : H) a, u ((h:G)*a) = u a) ∧
   ∀ a b, f a b = u b - u a := by
 obtain ⟨r, hr⟩ := desc_retract H
 have hz := hH.1 (fun a b : H => f a b) (fun g a b => hi g a b)
   (fun a b c => hc a b c)
 refine ⟨fun a => f (r a) a, ?_, ?_⟩
 · intro h a
   simpa only [hr, Subgroup.coe_mul] using hi h (r a) a
 · intro a b
   have z := hz (r a) (r b)
   linear_combination hc (r a) a b - hc (r a) (r b) b + z

set_option maxHeartbeats 1800000 in
private theorem desc_local2 {G K : Type} [Group G] [Field K]
 (H : Subgroup G) (hH : Acyc H K) (f : G → G → G → K)
 (hi : ∀ (h : H) a b c, f ((h:G)*a) ((h:G)*b) ((h:G)*c) = f a b c)
 (hc : ∀ a b c d, f b c d - f a c d + f a b d - f a b c = 0) :
 ∃ u : G → G → K,
   (∀ (h : H) a b, u ((h:G)*a) ((h:G)*b) = u a b) ∧
   ∀ a b c, f a b c = u b c - u a c + u a b := by
 obtain ⟨r, hr⟩ := desc_retract H
 obtain ⟨v, hv, he⟩ := hH.2.1 (fun a b c : H => f a b c)
   (fun g a b c => hi g a b c) (fun a b c d => hc a b c d)
 refine ⟨fun a b => v (r a) (r b) + f (r a) a b - f (r a) (r b) b, ?_, ?_⟩
 · intro h a b
   simp only [hr, Subgroup.coe_mul, hv, hi]
 · intro a b c
   linear_combination hc (r a) a b c - hc (r a) (r b) b c +
     hc (r a) (r b) (r c) c + he (r a) (r b) (r c)

set_option maxHeartbeats 1800000 in
private theorem desc_local3 {G K : Type} [Group G] [Field K]
 (H : Subgroup G) (hH : Acyc H K) (f : G → G → G → G → K)
 (hi : ∀ (h : H) a b c d,
   f ((h:G)*a) ((h:G)*b) ((h:G)*c) ((h:G)*d) = f a b c d)
 (hc : ∀ a b c d e,
   f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0) :
 ∃ u : G → G → G → K,
   (∀ (h : H) a b c, u ((h:G)*a) ((h:G)*b) ((h:G)*c) = u a b c) ∧
   ∀ a b c d, f a b c d = u b c d - u a c d + u a b d - u a b c := by
 obtain ⟨r, hr⟩ := desc_retract H
 obtain ⟨v, hv, he⟩ := hH.2.2 (fun a b c d : H => f a b c d)
   (fun g a b c d => hi g a b c d) (fun a b c d e => hc a b c d e)
 refine ⟨fun a b c => v (r a) (r b) (r c) + f (r a) a b c -
   f (r a) (r b) b c + f (r a) (r b) (r c) c, ?_, ?_⟩
 · intro h a b c
   simp only [hr, Subgroup.coe_mul, hv, hi]
 · intro a b c d
   linear_combination hc (r a) a b c d - hc (r a) (r b) b c d +
     hc (r a) (r b) (r c) c d - hc (r a) (r b) (r c) (r d) d +
     he (r a) (r b) (r c) (r d)

set_option maxHeartbeats 1800000 in
private theorem desc_glue {G Y V : Type} [Group G] [MulAction G Y]
 (S : G → V → V) (hS : ∀ g h v, S (g*h) v = S g (S h v))
 (P : Y → V → Prop)
 (hP : ∀ g y v, P y v → P (g • y) (S g v))
 (hl : ∀ y, ∃ v, (∀ h : MulAction.stabilizer G y, S h v = v) ∧ P y v) :
 ∃ u : Y → V, (∀ g y, u (g • y) = S g (u y)) ∧ ∀ y, P y (u y) := by
 classical
 obtain ⟨r, t, hr, ht⟩ := desc_orbits (G := G) (Y := Y)
 choose v hv hp using hl
 refine ⟨fun y => S (t y) (v (r y)), ?_, ?_⟩
 · intro g y
   have hk : (t (g • y))⁻¹ * g * t y ∈ MulAction.stabilizer G (r y) := by
     change ((t (g • y))⁻¹ * g * t y) • r y = r y
     rw [mul_smul, mul_smul, ht y]
     calc
       (t (g • y))⁻¹ • (g • y) = (t (g • y))⁻¹ • (t (g • y) • r (g • y)) :=
         congrArg (fun z => (t (g • y))⁻¹ • z) (ht (g • y)).symm
       _ = r (g • y) := inv_smul_smul _ _
       _ = r y := hr g y
   let k : MulAction.stabilizer G (r y) := ⟨_, hk⟩
   have he : g * t y = t (g • y) * (k : G) := by dsimp [k]; group
   change S (t (g • y)) (v (r (g • y))) = S g (S (t y) (v (r y)))
   rw [hr, ← hS, he, hS, hv (r y) k]
 · intro y
   simpa only [ht y] using hP (t y) (r y) (v (r y)) (hp (r y))

set_option maxHeartbeats 1800000 in
private theorem desc_param1 {G Y K : Type} [Group G] [MulAction G Y] [Field K]
 (hY : ∀ y : Y, Acyc (MulAction.stabilizer G y) K)
 (f : Y → G → G → K)
 (hi : ∀ g y a b, f (g • y) (g*a) (g*b) = f y a b)
 (hc : ∀ y a b c, f y b c - f y a c + f y a b = 0) :
 ∃ u : Y → G → K,
   (∀ g y a, u (g • y) (g*a) = u y a) ∧
   ∀ y a b, f y a b = u y b - u y a := by
 let S : G → (G → K) → (G → K) :=
   fun g u a => u (g⁻¹*a)
 let P : Y → (G → K) → Prop :=
   fun y u => ∀ a b, f y a b = u b - u a
 have hs : ∀ g h u, S (g*h) u = S g (S h u) := by
   intros g h u
   funext a
   simp only [S, mul_inv_rev, mul_assoc]
 have hp : ∀ g y u, P y u → P (g • y) (S g u) := by
   intro g y u he a b
   change f (g • y) a b = u (g⁻¹*b) - u (g⁻¹*a)
   have e := hi g y (g⁻¹*a) (g⁻¹*b)
   simp only [mul_inv_cancel_left] at e
   exact e.trans (he (g⁻¹*a) (g⁻¹*b))
 have hl : ∀ y, ∃ u, (∀ h : MulAction.stabilizer G y, S h u = u) ∧ P y u := by
   intro y
   have hy : ∀ (h : MulAction.stabilizer G y) a b,
       f y ((h:G)*a) ((h:G)*b) = f y a b := by
     intro h a b
     simpa only [MulAction.mem_stabilizer_iff.mp h.property] using hi (h:G) y a b
   obtain ⟨u, hu, he⟩ := desc_local1 (MulAction.stabilizer G y) (hY y) (f y) hy (hc y)
   refine ⟨u, ?_, he⟩
   intro h
   funext a
   exact hu h⁻¹ a
 obtain ⟨u, hu, he⟩ := desc_glue S hs P hp hl
 refine ⟨u, ?_, he⟩
 intro g y a
 rw [hu]
 change u y (g⁻¹*(g*a)) = u y a
 simp only [inv_mul_cancel_left]

set_option maxHeartbeats 1800000 in
private theorem desc_param2 {G Y K : Type} [Group G] [MulAction G Y] [Field K]
 (hY : ∀ y : Y, Acyc (MulAction.stabilizer G y) K)
 (f : Y → G → G → G → K)
 (hi : ∀ g y a b c, f (g • y) (g*a) (g*b) (g*c) = f y a b c)
 (hc : ∀ y a b c d, f y b c d - f y a c d + f y a b d - f y a b c = 0) :
 ∃ u : Y → G → G → K,
   (∀ g y a b, u (g • y) (g*a) (g*b) = u y a b) ∧
   ∀ y a b c, f y a b c = u y b c - u y a c + u y a b := by
 let S : G → (G → G → K) → (G → G → K) :=
   fun g u a b => u (g⁻¹*a) (g⁻¹*b)
 let P : Y → (G → G → K) → Prop :=
   fun y u => ∀ a b c, f y a b c = u b c - u a c + u a b
 have hs : ∀ g h u, S (g*h) u = S g (S h u) := by
   intros g h u
   funext a b
   simp only [S, mul_inv_rev, mul_assoc]
 have hp : ∀ g y u, P y u → P (g • y) (S g u) := by
   intro g y u he a b c
   change f (g • y) a b c = u (g⁻¹*b) (g⁻¹*c) - u (g⁻¹*a) (g⁻¹*c) + u (g⁻¹*a) (g⁻¹*b)
   have e := hi g y (g⁻¹*a) (g⁻¹*b) (g⁻¹*c)
   simp only [mul_inv_cancel_left] at e
   exact e.trans (he (g⁻¹*a) (g⁻¹*b) (g⁻¹*c))
 have hl : ∀ y, ∃ u, (∀ h : MulAction.stabilizer G y, S h u = u) ∧ P y u := by
   intro y
   have hy : ∀ (h : MulAction.stabilizer G y) a b c,
       f y ((h:G)*a) ((h:G)*b) ((h:G)*c) = f y a b c := by
     intro h a b c
     simpa only [MulAction.mem_stabilizer_iff.mp h.property] using hi (h:G) y a b c
   obtain ⟨u, hu, he⟩ := desc_local2 (MulAction.stabilizer G y) (hY y) (f y) hy (hc y)
   refine ⟨u, ?_, he⟩
   intro h
   funext a b
   exact hu h⁻¹ a b
 obtain ⟨u, hu, he⟩ := desc_glue S hs P hp hl
 refine ⟨u, ?_, he⟩
 intro g y a b
 rw [hu]
 change u y (g⁻¹*(g*a)) (g⁻¹*(g*b)) = u y a b
 simp only [inv_mul_cancel_left]

set_option maxHeartbeats 1800000 in
private theorem desc_param3 {G Y K : Type} [Group G] [MulAction G Y] [Field K]
 (hY : ∀ y : Y, Acyc (MulAction.stabilizer G y) K)
 (f : Y → G → G → G → G → K)
 (hi : ∀ g y a b c d, f (g • y) (g*a) (g*b) (g*c) (g*d) = f y a b c d)
 (hc : ∀ y a b c d e, f y b c d e - f y a c d e + f y a b d e - f y a b c e + f y a b c d = 0) :
 ∃ u : Y → G → G → G → K,
   (∀ g y a b c, u (g • y) (g*a) (g*b) (g*c) = u y a b c) ∧
   ∀ y a b c d, f y a b c d = u y b c d - u y a c d + u y a b d - u y a b c := by
 let S : G → (G → G → G → K) → (G → G → G → K) :=
   fun g u a b c => u (g⁻¹*a) (g⁻¹*b) (g⁻¹*c)
 let P : Y → (G → G → G → K) → Prop :=
   fun y u => ∀ a b c d, f y a b c d = u b c d - u a c d + u a b d - u a b c
 have hs : ∀ g h u, S (g*h) u = S g (S h u) := by
   intros g h u
   funext a b c
   simp only [S, mul_inv_rev, mul_assoc]
 have hp : ∀ g y u, P y u → P (g • y) (S g u) := by
   intro g y u he a b c d
   change f (g • y) a b c d = u (g⁻¹*b) (g⁻¹*c) (g⁻¹*d) - u (g⁻¹*a) (g⁻¹*c) (g⁻¹*d) + u (g⁻¹*a) (g⁻¹*b) (g⁻¹*d) - u (g⁻¹*a) (g⁻¹*b) (g⁻¹*c)
   have e := hi g y (g⁻¹*a) (g⁻¹*b) (g⁻¹*c) (g⁻¹*d)
   simp only [mul_inv_cancel_left] at e
   exact e.trans (he (g⁻¹*a) (g⁻¹*b) (g⁻¹*c) (g⁻¹*d))
 have hl : ∀ y, ∃ u, (∀ h : MulAction.stabilizer G y, S h u = u) ∧ P y u := by
   intro y
   have hy : ∀ (h : MulAction.stabilizer G y) a b c d,
       f y ((h:G)*a) ((h:G)*b) ((h:G)*c) ((h:G)*d) = f y a b c d := by
     intro h a b c d
     simpa only [MulAction.mem_stabilizer_iff.mp h.property] using hi (h:G) y a b c d
   obtain ⟨u, hu, he⟩ := desc_local3 (MulAction.stabilizer G y) (hY y) (f y) hy (hc y)
   refine ⟨u, ?_, he⟩
   intro h
   funext a b c
   exact hu h⁻¹ a b c
 obtain ⟨u, hu, he⟩ := desc_glue S hs P hp hl
 refine ⟨u, ?_, he⟩
 intro g y a b c
 rw [hu]
 change u y (g⁻¹*(g*a)) (g⁻¹*(g*b)) (g⁻¹*(g*c)) = u y a b c
 simp only [inv_mul_cancel_left]

/- 用单点、二元组、三元组稳定子的消没性下降三阶上链。 -/
set_option maxHeartbeats 1800000 in
theorem descent {G X K : Type} [Group G] [MulAction G X] [Nonempty X] [Field K]
 (h1 : ∀ x : X, Acyc (MulAction.stabilizer G x) K)
 (h2 : ∀ x y : X, Acyc (MulAction.stabilizer G (x,y)) K)
 (h3 : ∀ x y z : X, Acyc (MulAction.stabilizer G (x,y,z)) K)
 (h : Exact3 G X K) : Exact3 G G K := by
 classical
 intro f fi fc
 obtain ⟨u, ui, ue⟩ := desc_param3 h1 (fun _ => f)
   (fun g _ a b c d => fi g a b c d) (fun _ a b c d e => fc a b c d e)
 have vi : ∀ (g : G) (p : X × X) a b c,
     u (g • p.2) (g*a) (g*b) (g*c) - u (g • p.1) (g*a) (g*b) (g*c) =
     u p.2 a b c - u p.1 a b c := by
   intros; rw [ui, ui]
 have vc : ∀ (p : X × X) a b c d,
     (u p.2 b c d - u p.1 b c d) - (u p.2 a c d - u p.1 a c d) +
     (u p.2 a b d - u p.1 a b d) - (u p.2 a b c - u p.1 a b c) = 0 := by
   intro p a b c d
   linear_combination ue p.1 a b c d - ue p.2 a b c d
 obtain ⟨v, vi, ve⟩ := desc_param2 (fun p : X × X => h2 p.1 p.2)
   (fun p a b c => u p.2 a b c - u p.1 a b c) vi vc
 have vi_tuple : ∀ (g : G) x y a b,
     v (g • x,g • y) (g*a) (g*b) = v (x,y) a b := by
   intro g x y a b
   simpa only [Prod.smul_mk] using vi g (x,y) a b
 have wi : ∀ (g : G) (p : X × X × X) a b,
     v (g • (p.2.1,p.2.2)) (g*a) (g*b) - v (g • (p.1,p.2.2)) (g*a) (g*b) +
     v (g • (p.1,p.2.1)) (g*a) (g*b) =
     v (p.2.1,p.2.2) a b - v (p.1,p.2.2) a b + v (p.1,p.2.1) a b := by
   intros; rw [vi, vi, vi]
 have wc : ∀ (p : X × X × X) a b c,
     (v (p.2.1,p.2.2) b c - v (p.1,p.2.2) b c + v (p.1,p.2.1) b c) -
     (v (p.2.1,p.2.2) a c - v (p.1,p.2.2) a c + v (p.1,p.2.1) a c) +
     (v (p.2.1,p.2.2) a b - v (p.1,p.2.2) a b + v (p.1,p.2.1) a b) = 0 := by
   intro p a b c
   linear_combination ve (p.1,p.2.2) a b c - ve (p.2.1,p.2.2) a b c -
     ve (p.1,p.2.1) a b c
 obtain ⟨w, wi, we⟩ := desc_param1 (fun p : X × X × X => h3 p.1 p.2.1 p.2.2)
   (fun p a b => v (p.2.1,p.2.2) a b - v (p.1,p.2.2) a b + v (p.1,p.2.1) a b) wi wc
 have wi_tuple : ∀ (g : G) x y z a,
     w (g • x,g • y,g • z) (g*a) = w (x,y,z) a := by
   intro g x y z a
   simpa only [Prod.smul_mk] using wi g (x,y,z) a
 let F : X → X → X → X → G → K := fun x y z t a =>
   w (y,z,t) a - w (x,z,t) a + w (x,y,t) a - w (x,y,z) a
 have Fe : ∀ x y z t a b, F x y z t a = F x y z t b := by
   intro x y z t a b
   dsimp [F]
   linear_combination we (y,z,t) a b - we (x,z,t) a b + we (x,y,t) a b - we (x,y,z) a b
 have Fi : ∀ (g : G) x y z t, F (g • x) (g • y) (g • z) (g • t) 1 = F x y z t 1 := by
   intro g x y z t
   rw [Fe (g • x) (g • y) (g • z) (g • t) 1 (g*1)]
   dsimp [F]
   rw [wi_tuple, wi_tuple, wi_tuple, wi_tuple]
 have Fc : ∀ x y z t s,
     F y z t s 1 - F x z t s 1 + F x y t s 1 - F x y z s 1 + F x y z t 1 = 0 := by
   intros; dsimp [F]; ring
 obtain ⟨U, Ui, Ue⟩ := h (fun x y z t => F x y z t 1) Fi Fc
 let pt : X := Classical.choice inferInstance
 refine ⟨fun a b c => u (a • pt) a b c + v (a • pt,b • pt) b c -
   w (a • pt,b • pt,c • pt) c + U (a • pt) (b • pt) (c • pt), ?_, ?_⟩
 · intro g a b c
   change u ((g*a) • pt) (g*a) (g*b) (g*c) +
     v ((g*a) • pt,(g*b) • pt) (g*b) (g*c) -
     w ((g*a) • pt,(g*b) • pt,(g*c) • pt) (g*c) +
     U ((g*a) • pt) ((g*b) • pt) ((g*c) • pt) = _
   simp only [mul_smul, ui, Ui]
   rw [vi_tuple, wi_tuple]
 · intro a b c d
   have eU := Ue (a • pt) (b • pt) (c • pt) (d • pt)
   have eF := Fe (a • pt) (b • pt) (c • pt) (d • pt) d 1
   dsimp [F] at eU eF
   linear_combination ue (a • pt) a b c d - ve (a • pt,b • pt) b c d -
     we (a • pt,b • pt,c • pt) c d + eU + eF

/- 同一构造的二阶下降。 -/
set_option maxHeartbeats 1800000 in
theorem descent2 {G X K : Type} [Group G] [MulAction G X] [Nonempty X] [Field K]
 (h1 : ∀ x : X, Acyc (MulAction.stabilizer G x) K)
 (h2 : ∀ x y : X, Acyc (MulAction.stabilizer G (x,y)) K)
 (h : Exact2 G X K) : Exact2 G G K := by
 classical
 intro f fi fc
 obtain ⟨u, ui, ue⟩ := desc_param2 h1 (fun _ => f)
   (fun g _ a b c => fi g a b c) (fun _ a b c d => fc a b c d)
 have vi : ∀ (g : G) (p : X × X) a b,
     u (g • p.2) (g*a) (g*b) - u (g • p.1) (g*a) (g*b) =
     u p.2 a b - u p.1 a b := by
   intros; rw [ui, ui]
 have vc : ∀ (p : X × X) a b c,
     (u p.2 b c - u p.1 b c) - (u p.2 a c - u p.1 a c) +
     (u p.2 a b - u p.1 a b) = 0 := by
   intro p a b c
   linear_combination ue p.1 a b c - ue p.2 a b c
 obtain ⟨v, vi, ve⟩ := desc_param1 (fun p : X × X => h2 p.1 p.2)
   (fun p a b => u p.2 a b - u p.1 a b) vi vc
 have vi_tuple : ∀ (g : G) x y a,
     v (g • x,g • y) (g*a) = v (x,y) a := by
   intro g x y a
   simpa only [Prod.smul_mk] using vi g (x,y) a
 let F : X → X → X → G → K := fun x y z a => v (y,z) a - v (x,z) a + v (x,y) a
 have Fe : ∀ x y z a b, F x y z a = F x y z b := by
   intro x y z a b
   dsimp [F]
   linear_combination ve (y,z) a b - ve (x,z) a b + ve (x,y) a b
 have Fi : ∀ (g : G) x y z, F (g • x) (g • y) (g • z) 1 = F x y z 1 := by
   intro g x y z
   rw [Fe (g • x) (g • y) (g • z) 1 (g*1)]
   dsimp [F]
   rw [vi_tuple, vi_tuple, vi_tuple]
 have Fc : ∀ x y z t, F y z t 1 - F x z t 1 + F x y t 1 - F x y z 1 = 0 := by
   intros; dsimp [F]; ring
 obtain ⟨U, Ui, Ue⟩ := h (fun x y z => F x y z 1) Fi Fc
 let pt : X := Classical.choice inferInstance
 refine ⟨fun a b => u (a • pt) a b + v (a • pt,b • pt) b - U (a • pt) (b • pt), ?_, ?_⟩
 · intro g a b
   change u ((g*a) • pt) (g*a) (g*b) + v ((g*a) • pt,(g*b) • pt) (g*b) -
     U ((g*a) • pt) ((g*b) • pt) = _
   simp only [mul_smul, ui, Ui]
   rw [vi_tuple]
 · intro a b c
   have eU := Ue (a • pt) (b • pt) (c • pt)
   have eF := Fe (a • pt) (b • pt) (c • pt) c 1
   dsimp [F] at eU eF
   linear_combination ue (a • pt) a b c - ve (a • pt,b • pt) b c - eU - eF

/- 同一构造的一阶下降。 -/
set_option maxHeartbeats 1800000 in
theorem descent1 {G X K : Type} [Group G] [MulAction G X] [Nonempty X] [Field K]
 (h1 : ∀ x : X, Acyc (MulAction.stabilizer G x) K)
 (h : Exact1 G X K) : Exact1 G G K := by
 classical
 intro f fi fc
 obtain ⟨u, ui, ue⟩ := desc_param1 h1 (fun _ => f)
   (fun g _ a b => fi g a b) (fun _ a b c => fc a b c)
 let F : X → X → G → K := fun x y a => u y a - u x a
 have Fe : ∀ x y a b, F x y a = F x y b := by
   intro x y a b
   dsimp [F]
   linear_combination ue y a b - ue x a b
 have Fi : ∀ (g : G) x y, F (g • x) (g • y) 1 = F x y 1 := by
   intro g x y
   rw [Fe (g • x) (g • y) 1 (g*1)]
   dsimp [F]
   rw [ui, ui]
 have Fc : ∀ x y z, F y z 1 - F x z 1 + F x y 1 = 0 := by
   intros; dsimp [F]; ring
 obtain ⟨U, Ui, Ue⟩ := h (fun x y => F x y 1) Fi Fc
 let pt : X := Classical.choice inferInstance
 refine ⟨fun a => u (a • pt) a - U (a • pt), ?_, ?_⟩
 · intro g a
   change u ((g*a) • pt) (g*a) - U ((g*a) • pt) = _
   simp only [mul_smul, ui, Ui]
 · intro a b
   have eU := Ue (a • pt) (b • pt)
   have eF := Fe (a • pt) (b • pt) b 1
   dsimp [F] at eU eF
   linear_combination ue (a • pt) a b - eF - eU

/- 各阶正合性与稳定子消没性推出群的一至三阶消没性。 -/
set_option maxHeartbeats 1800000 in
theorem descent_acyc {G X K : Type} [Group G] [MulAction G X] [Nonempty X] [Field K]
 (h1 : ∀ x : X, Acyc (MulAction.stabilizer G x) K)
 (h2 : ∀ x y : X, Acyc (MulAction.stabilizer G (x,y)) K)
 (h3 : ∀ x y z : X, Acyc (MulAction.stabilizer G (x,y,z)) K)
 (e1 : Exact1 G X K) (e2 : Exact2 G X K) (e3 : Exact3 G X K) : Acyc G K := by
 refine ⟨?_, descent2 h1 h2 e2, descent h1 h2 h3 e3⟩
 intro f fi fc a b
 obtain ⟨u, ui, ue⟩ := descent1 h1 e1 f fi fc
 have ha := ui a (1 : G)
 have hb := ui b (1 : G)
 change u (a*1) = u 1 at ha
 change u (b*1) = u 1 at hb
 simp only [mul_one] at ha hb
 rw [ue, ha, hb, sub_self]

end Mo317

namespace Mo317
noncomputable section
open scoped MatrixGroups
open Matrix OnePoint

private theorem stab_acyc_equiv {G H K : Type} [Group G] [Group H] [Field K]
    (e : G ≃* H) (h : Acyc H K) : Acyc G K := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hi hc a b
    have hf := h.1 (fun a b => f (e.symm a) (e.symm b))
      (by intro g a b; simpa using hi (e.symm g) (e.symm a) (e.symm b))
      (by intro a b c; exact hc _ _ _) (e a) (e b)
    simpa using hf
  · intro f hi hc
    obtain ⟨u, hu, he⟩ := h.2.1 (fun a b c => f (e.symm a) (e.symm b) (e.symm c))
      (by intro g a b c; simpa using hi (e.symm g) (e.symm a) (e.symm b) (e.symm c))
      (by intro a b c d; exact hc _ _ _ _)
    refine ⟨fun a b => u (e a) (e b), ?_, ?_⟩
    · intro g a b; simpa using hu (e g) (e a) (e b)
    · intro a b c; simpa using he (e a) (e b) (e c)
  · intro f hi hc
    obtain ⟨u, hu, he⟩ := h.2.2
      (fun a b c d => f (e.symm a) (e.symm b) (e.symm c) (e.symm d))
      (by intro g a b c d; simpa using hi (e.symm g) (e.symm a) (e.symm b) (e.symm c) (e.symm d))
      (by intro a b c d e; exact hc _ _ _ _ _)
    refine ⟨fun a b c => u (e a) (e b) (e c), ?_, ?_⟩
    · intro g a b c; simpa using hu (e g) (e a) (e b) (e c)
    · intro a b c d; simpa using he (e a) (e b) (e c) (e d)

private theorem stab_real_pow {p : ℕ} (hp : Odd p) :
    Function.Bijective (fun a : ℝ => a ^ p) := by
  refine ⟨hp.pow_injective, ?_⟩
  intro a
  by_cases ha : 0 ≤ a
  · exact ⟨a ^ ((p : ℝ)⁻¹), Real.rpow_inv_natCast_pow ha hp.pos.ne'⟩
  · refine ⟨-((-a) ^ ((p : ℝ)⁻¹)), ?_⟩
    dsimp only
    rw [hp.neg_pow, Real.rpow_inv_natCast_pow (by linarith) hp.pos.ne', neg_neg]

private theorem stab_units_pow {p : ℕ} (hp : Odd p) :
    Function.Bijective (fun a : ℝˣ => a ^ p) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    apply Units.ext
    exact hp.pow_injective (congrArg Units.val h)
  · intro a
    obtain ⟨b, hb⟩ := (stab_real_pow hp).2 (a : ℝ)
    have hbn : b ≠ 0 := by
      intro h
      apply a.ne_zero
      rw [← hb, h]
      exact zero_pow hp.pos.ne'
    refine ⟨Units.mk0 b hbn, ?_⟩
    apply Units.ext
    exact hb

private theorem stab_infty (g : SL) : g • (∞ : Pt) = ∞ ↔ g 1 0 = 0 := by
  classical
  exact OnePoint.smul_infty_eq_self_iff

private theorem stab_det (g : SL) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

private theorem stab_finite (g : SL) (hg : g 1 0 = 0) (t : ℝ) :
    g • (t : Pt) = t ↔ g 0 1 = (g 1 1 - g 0 0) * t := by
  classical
  have hd := stab_det g
  have hn : g 1 1 ≠ 0 := by intro h; simp [hg, h] at hd
  change Matrix.SpecialLinearGroup.toGL g • (t : Pt) = t ↔ _
  rw [OnePoint.smul_some_eq_ite]
  change (if g 1 0 * t + g 1 1 = 0 then (∞ : Pt)
    else ↑((g 0 0 * t + g 0 1) / (g 1 0 * t + g 1 1))) = ↑t ↔ _
  simp only [hg, zero_mul, zero_add, hn, ↓reduceIte, OnePoint.coe_eq_coe]
  rw [div_eq_iff hn]
  constructor <;> intro h <;> nlinarith

private def stab_upper (s : Set ℝ) : Subgroup SL :=
  MulAction.stabilizer SL (∞ : Pt) ⊓ ⨅ t ∈ s, MulAction.stabilizer SL (t : Pt)

private theorem stab_upper_mem (s : Set ℝ) (g : SL) :
    g ∈ stab_upper s ↔ g 1 0 = 0 ∧ ∀ t ∈ s, g 0 1 = (g 1 1 - g 0 0) * t := by
  simp only [stab_upper, Subgroup.mem_inf, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  rw [stab_infty]
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨h, fun t ht => (stab_finite g h t).1 (hs t ht)⟩
  · rintro ⟨h, hs⟩
    exact ⟨h, fun t ht => (stab_finite g h t).2 (hs t ht)⟩

private theorem stab_upper_zero {s : Set ℝ} (g : stab_upper s) : (g : SL) 1 0 = 0 :=
  ((stab_upper_mem s g).1 g.property).1

private theorem stab_upper_diag {s : Set ℝ} (g : stab_upper s) :
    (g : SL) 0 0 * (g : SL) 1 1 = 1 := by
  simpa [stab_upper_zero g] using stab_det g

private def stab_diag (s : Set ℝ) : stab_upper s →* ℝˣ where
  toFun g := ⟨(g : SL) 0 0, (g : SL) 1 1, stab_upper_diag g,
    by rw [mul_comm]; exact stab_upper_diag g⟩
  map_one' := by apply Units.ext; rfl
  map_mul' g h := by
    apply Units.ext
    change ((g : SL) * (h : SL)) 0 0 = (g : SL) 0 0 * (h : SL) 0 0
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      stab_upper_zero h]

private def stab_tri (a : ℝˣ) (b : ℝ) : SL :=
  ⟨!![(a : ℝ), b; 0, (↑a⁻¹ : ℝ)], by simp [Matrix.det_fin_two]⟩

private theorem stab_tri_mem (s : Set ℝ) (a : ℝˣ) (b : ℝ)
    (h : ∀ t ∈ s, b = ((↑a⁻¹ : ℝ) - (a : ℝ)) * t) : stab_tri a b ∈ stab_upper s := by
  rw [stab_upper_mem]
  exact ⟨rfl, h⟩

private theorem stab_diag_inj {s : Set ℝ} (t : ℝ) (ht : t ∈ s) :
    Function.Injective (stab_diag s) := by
  intro g h he
  have ha : (g : SL) 0 0 = (h : SL) 0 0 := congrArg Units.val he
  have hd : (g : SL) 1 1 = (h : SL) 1 1 := congrArg (fun u : ℝˣ => (↑u⁻¹ : ℝ)) he
  have hg := ((stab_upper_mem s g).1 g.property).2 t ht
  have hh := ((stab_upper_mem s h).1 h.property).2 t ht
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hg.trans (by rw [ha, hd]; exact hh.symm)
  · exact (stab_upper_zero g).trans (stab_upper_zero h).symm
  · exact hd

private theorem stab_nonempty_pow {s : Set ℝ} (t : ℝ) (ht : t ∈ s)
    {p : ℕ} (hp : Odd p) : Function.Bijective (fun g : stab_upper s => g ^ p) := by
  have hinj := stab_diag_inj t ht
  refine ⟨?_, ?_⟩
  · intro g h he
    apply hinj
    apply (stab_units_pow hp).1
    simpa only [map_pow] using congrArg (stab_diag s) he
  · intro g
    obtain ⟨r, hr⟩ := (stab_units_pow hp).2 (stab_diag s g)
    let b : ℝ := ((↑r⁻¹ : ℝ) - (r : ℝ)) * t
    have hb : ∀ u ∈ s, b = ((↑r⁻¹ : ℝ) - (r : ℝ)) * u := by
      intro u hu
      by_cases htu : t = u
      · simp [b, htu]
      · have hg := ((stab_upper_mem s g).1 g.property).2
        have hmul : ((g : SL) 1 1 - (g : SL) 0 0) * (t - u) = 0 := by
          have h1 := hg t ht
          have h2 := hg u hu
          nlinarith
        have hd : (g : SL) 1 1 = (g : SL) 0 0 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr htu))
        have hd' : (stab_diag s g)⁻¹ = stab_diag s g := Units.ext hd
        have hr' : r⁻¹ = r := (stab_units_pow hp).1 (by simp only [inv_pow, hr, hd'])
        simp [b, hr']
    let h : stab_upper s := ⟨stab_tri r b, stab_tri_mem s r b hb⟩
    refine ⟨h, hinj ?_⟩
    rw [map_pow]
    change r ^ p = stab_diag s g
    exact hr

private theorem stab_ker_diag (g : (stab_diag ∅).ker) :
    ((g : stab_upper ∅) : SL) 0 0 = 1 ∧ ((g : stab_upper ∅) : SL) 1 1 = 1 := by
  have h : stab_diag ∅ (g : stab_upper ∅) = 1 := g.property
  exact ⟨congrArg Units.val h, congrArg (fun u : ℝˣ => (↑u⁻¹ : ℝ)) h⟩

private def stab_ker_add : (stab_diag ∅).ker →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (((g : stab_upper ∅) : SL) 0 1)
  map_one' := rfl
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change (((g : stab_upper ∅) : SL) * ((h : stab_upper ∅) : SL)) 0 1 =
      ((g : stab_upper ∅) : SL) 0 1 + ((h : stab_upper ∅) : SL) 0 1
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      (stab_ker_diag g).1, (stab_ker_diag h).2, add_comm]

private theorem stab_ker_add_bij : Function.Bijective stab_ker_add := by
  refine ⟨?_, ?_⟩
  · intro g h he
    have hb : ((g : stab_upper ∅) : SL) 0 1 = ((h : stab_upper ∅) : SL) 0 1 :=
      congrArg Multiplicative.toAdd he
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact (stab_ker_diag g).1.trans (stab_ker_diag h).1.symm
    · exact hb
    · exact (stab_upper_zero (g : stab_upper ∅)).trans (stab_upper_zero (h : stab_upper ∅)).symm
    · exact (stab_ker_diag g).2.trans (stab_ker_diag h).2.symm
  · intro b
    let g : stab_upper ∅ := ⟨stab_tri 1 b.toAdd,
      stab_tri_mem ∅ 1 b.toAdd (by simp)⟩
    have hg : g ∈ (stab_diag ∅).ker := by
      change stab_diag ∅ g = 1
      apply Units.ext
      rfl
    exact ⟨⟨g, hg⟩, rfl⟩

private theorem stab_add_pow {p : ℕ} (hp : p ≠ 0) :
    Function.Bijective (fun a : Multiplicative ℝ => a ^ p) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  refine ⟨?_, ?_⟩
  · intro a b h
    apply Multiplicative.toAdd.injective
    have h' := congrArg Multiplicative.toAdd h
    simp only [toAdd_pow, nsmul_eq_mul] at h'
    exact mul_left_cancel₀ hp' h'
  · intro a
    refine ⟨Multiplicative.ofAdd (a.toAdd / p), ?_⟩
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul, hp', mul_div_cancel₀]

private theorem stab_upper_acyc {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (ab : ∀ {G : Type} [CommGroup G], Function.Bijective (fun x : G => x^p) → Acyc G (ZMod p))
    (extn : ∀ {G Q : Type} [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
      Acyc π.ker (ZMod p) → Acyc Q (ZMod p) → Acyc G (ZMod p))
    (s : Set ℝ) : Acyc (stab_upper s) (ZMod p) := by
  have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_cases hs : s.Nonempty
  · obtain ⟨t, ht⟩ := hs
    letI : CommGroup (stab_upper s) := MonoidHom.commGroupOfInjective (stab_diag s) (stab_diag_inj t ht)
    exact ab (stab_nonempty_pow t ht ho)
  · have hs' : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    subst s
    apply extn (stab_diag ∅)
    · intro a
      exact ⟨⟨stab_tri a 0, stab_tri_mem ∅ a 0 (by simp)⟩, Units.ext rfl⟩
    · exact stab_acyc_equiv (MulEquiv.ofBijective stab_ker_add stab_ker_add_bij)
        (ab (stab_add_pow ho.pos.ne'))
    · exact ab (stab_units_pow ho)

private def stab_fix (s : Set Pt) : Subgroup SL where
  carrier := {g | ∀ x ∈ s, g • x = x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x hx
    rw [mul_smul, hh x hx, hg x hx]
  inv_mem' := by
    intro g hg x hx
    rw [inv_smul_eq_iff, hg x hx]

private theorem stab_fix_upper (s : Set Pt) (hs : (∞ : Pt) ∈ s) :
    stab_fix s = stab_upper {t : ℝ | (t : Pt) ∈ s} := by
  ext g
  change (∀ x ∈ s, g • x = x) ↔ _
  rw [stab_upper_mem]
  constructor
  · intro hg
    have h0 := (stab_infty g).1 (hg ∞ hs)
    exact ⟨h0, fun t ht => (stab_finite g h0 t).1 (hg t ht)⟩
  · rintro ⟨h0, hg⟩ x hx
    cases x using OnePoint.rec with
    | infty => exact (stab_infty g).2 h0
    | coe t => exact (stab_finite g h0 t).2 (hg t hx)

private def stab_fix_conj (q : SL) (s : Set Pt) :
    stab_fix s ≃* stab_fix {x | q • x ∈ s} where
  toFun g := ⟨q⁻¹ * (g : SL) * q, by
    intro x hx
    simp only [mul_smul]
    rw [g.property (q • x) hx, inv_smul_smul]⟩
  invFun g := ⟨q * (g : SL) * q⁻¹, by
    intro x hx
    simp only [mul_smul]
    rw [g.property (q⁻¹ • x) (by simpa using hx), smul_inv_smul]⟩
  left_inv g := by apply Subtype.ext; simp [mul_assoc]
  right_inv g := by apply Subtype.ext; simp [mul_assoc]
  map_mul' g h := by apply Subtype.ext; simp [mul_assoc]

private theorem stab_trans (x : Pt) : ∃ q : SL, q • (∞ : Pt) = x := by
  classical
  cases x using OnePoint.rec with
  | infty => exact ⟨1, one_smul SL _⟩
  | coe t =>
    let q : SL := ⟨!![t, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    refine ⟨q, ?_⟩
    change Matrix.SpecialLinearGroup.toGL q • (∞ : Pt) = ↑t
    rw [OnePoint.smul_infty_eq_ite]
    change (if (1 : ℝ) = 0 then (∞ : Pt) else ↑(t / 1)) = ↑t
    simp

private theorem stab_fix_acyc {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (ab : ∀ {G : Type} [CommGroup G], Function.Bijective (fun x : G => x^p) → Acyc G (ZMod p))
    (extn : ∀ {G Q : Type} [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
      Acyc π.ker (ZMod p) → Acyc Q (ZMod p) → Acyc G (ZMod p))
    (s : Set Pt) (hs : s.Nonempty) : Acyc (stab_fix s) (ZMod p) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨q, hq⟩ := stab_trans x
  apply stab_acyc_equiv (stab_fix_conj q s)
  have hi : (∞ : Pt) ∈ {y | q • y ∈ s} := by simpa [hq] using hx
  rw [stab_fix_upper _ hi]
  exact stab_upper_acyc hp ab extn _

theorem stabilizers {p : ℕ} [Fact p.Prime] (hp : 2 < p)
 (ab : ∀ {G : Type} [CommGroup G], Function.Bijective (fun x : G => x^p) → Acyc G (ZMod p))
 (extn : ∀ {G Q : Type} [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
    Acyc π.ker (ZMod p) → Acyc Q (ZMod p) → Acyc G (ZMod p)) :
 (∀ x : Pt, Acyc (MulAction.stabilizer SL x) (ZMod p)) ∧
 (∀ x y : Pt, Acyc (MulAction.stabilizer SL (x,y)) (ZMod p)) ∧
 (∀ x y z : Pt, Acyc (MulAction.stabilizer SL (x,y,z)) (ZMod p)) := by
  have hone (x : Pt) : stab_fix {x} = MulAction.stabilizer SL x := by
    ext g
    simp [stab_fix, MulAction.mem_stabilizer_iff]
  have htwo (x y : Pt) : stab_fix {x, y} = MulAction.stabilizer SL (x, y) := by
    ext g
    simp [stab_fix, MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]
  have hthree (x y z : Pt) : stab_fix {x, y, z} = MulAction.stabilizer SL (x, y, z) := by
    ext g
    simp [stab_fix, MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [← hone]
    exact stab_fix_acyc hp ab extn {x} (by simp)
  · intro x y
    rw [← htwo]
    exact stab_fix_acyc hp ab extn {x, y} (by simp)
  · intro x y z
    rw [← hthree]
    exact stab_fix_acyc hp ab extn {x, y, z} (by simp)

end
end Mo317

namespace Mo317

open scoped OnePoint

private def normalDelta {X K : Type} [Field K] (u : X → X → X → K)
    (a b c d : X) : K := u b c d - u a c d + u a b d - u a b c

private theorem normalDelta_closed {X K : Type} [Field K]
    (u : X → X → X → K) (a b c d e : X) :
    normalDelta u b c d e - normalDelta u a c d e + normalDelta u a b d e -
      normalDelta u a b c e + normalDelta u a b c d = 0 := by
  simp only [normalDelta]
  ring

private theorem normal_pair (a b c d : Pt) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : SL, g • a = c ∧ g • b = d := by
  let e := OnePoint.equivProjectivization ℝ
  have hs (g : SL) (x : Pt) : e (g • x) = g • e x := by
    change e (g.toGL • x) = g • e x
    rw [OnePoint.equivProjectivization_smul]
    rfl
  obtain ⟨g, hga, hgb⟩ :=
    (MulAction.is_two_pretransitive_iff.mp
      (inferInstance : MulAction.IsMultiplyPretransitive SL (Projectivization ℝ (Fin 2 → ℝ)) 2))
      (e.injective.ne hab) (e.injective.ne hcd)
  exact ⟨g, e.injective ((hs g a).trans hga), e.injective ((hs g b).trans hgb)⟩

private theorem normal_reduce {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (h : KillsAlt SL Pt K)
    (killRepeat : ∀ F : Pt → Pt → Pt → Pt → K,
      (∀ (g : SL) a b c d, F (g • a) (g • b) (g • c) (g • d) = F a b c d) →
      (∀ a b c d e, F b c d e - F a c d e + F a b d e - F a b c e + F a b c d = 0) →
      (∀ a b c, F a a b c = 0) →
      (∀ a b c, F a b b c = 0) →
      (∀ a b c, F a b c c = 0) →
      (∀ a b c d, F b a c d = - F a b c d) →
      (∀ a b c, F a b a c = 0) →
      ∀ a b c, F a b c b = 0) : Exact3 SL Pt K := by
  classical
  intro f hi hc
  have hdiag (a : Pt) : f a a a a = 0 := by
    have := hc a a a a a
    linear_combination this
  let u₀ : Pt → Pt → Pt → K := fun a b c =>
    if a = b then f a a a c else if b = c then -f a b b b else 0
  have hu₀ (g : SL) (a b c : Pt) : u₀ (g • a) (g • b) (g • c) = u₀ a b c := by
    simp only [u₀, smul_left_cancel_iff, hi]
  have hu₀aa (a c : Pt) : u₀ a a c = f a a a c := by simp [u₀]
  have hu₀bb (a b : Pt) : u₀ a b b = -f a b b b := by
    by_cases hab : a = b
    · subst b; simp [u₀, hdiag]
    · simp [u₀, hab]
  let F₀ : Pt → Pt → Pt → Pt → K := fun a b c d => f a b c d - normalDelta u₀ a b c d
  have hi₀ (g : SL) (a b c d : Pt) :
      F₀ (g • a) (g • b) (g • c) (g • d) = F₀ a b c d := by
    simp only [F₀, normalDelta, hi, hu₀]
  have hc₀ (a b c d e : Pt) :
      F₀ b c d e - F₀ a c d e + F₀ a b d e - F₀ a b c e + F₀ a b c d = 0 := by
    dsimp only [F₀]
    linear_combination hc a b c d e - normalDelta_closed u₀ a b c d e
  have h00 (a b c : Pt) : F₀ a a b c = 0 := by
    simp only [F₀, normalDelta, hu₀aa]
    linear_combination hc a a a b c
  have h01 (a b c : Pt) : F₀ a b b c = 0 := by
    simp only [F₀, normalDelta, hu₀aa, hu₀bb]
    linear_combination -hc a b b b c
  have h02 (a b c : Pt) : F₀ a b c c = 0 := by
    simp only [F₀, normalDelta, hu₀bb]
    linear_combination hc a b c c c
  have hpair (a b : Pt) : F₀ a b a b = 0 := by
    by_cases hab : a = b
    · subst b; exact h00 a a a
    obtain ⟨g, hga, hgb⟩ := normal_pair a b b a hab (Ne.symm hab)
    have he := hi₀ g a b a b
    rw [hga, hgb] at he
    have hd := hc₀ a b a b a
    rw [h00, h01, h02] at hd
    apply (mul_eq_zero.mp (show (2 : K) * F₀ a b a b = 0 by
      linear_combination hd - he)).resolve_left h2
  have hU (a b c : Pt) : F₀ b a b c = F₀ a b a c := by
    have hd := hc₀ a b a b c
    rw [h00, h01, hpair] at hd
    linear_combination hd
  let u₁ : Pt → Pt → Pt → K := fun a b c => F₀ a b a c / 2
  have hu₁ (g : SL) (a b c : Pt) : u₁ (g • a) (g • b) (g • c) = u₁ a b c := by
    simp only [u₁, hi₀]
  have hu₁aa (a c : Pt) : u₁ a a c = 0 := by simp [u₁, h00]
  have hu₁bb (a b : Pt) : u₁ a b b = 0 := by simp [u₁, hpair]
  have hu₁ab (a b : Pt) : u₁ a b a = 0 := by simp [u₁, h02]
  let F : Pt → Pt → Pt → Pt → K := fun a b c d => F₀ a b c d - normalDelta u₁ a b c d
  have hI (g : SL) (a b c d : Pt) : F (g • a) (g • b) (g • c) (g • d) = F a b c d := by
    simp only [F, normalDelta, hi₀, hu₁]
  have hC (a b c d e : Pt) :
      F b c d e - F a c d e + F a b d e - F a b c e + F a b c d = 0 := by
    dsimp only [F]
    linear_combination hc₀ a b c d e - normalDelta_closed u₁ a b c d e
  have hA (a b c : Pt) : F a a b c = 0 := by
    simp [F, normalDelta, h00, hu₁aa]
  have hB (a b c : Pt) : F a b b c = 0 := by
    simp [F, normalDelta, h01, hu₁aa, hu₁bb]
  have hD (a b c : Pt) : F a b c c = 0 := by
    simp [F, normalDelta, h02, hu₁bb]
  have hR (a b c : Pt) : F a b a c = 0 := by
    simp only [F, normalDelta, hu₁aa, hu₁ab, sub_zero, u₁, hU]
    field_simp [h2]
    <;> ring
  have hS (a b c d : Pt) : F b a c d = -F a b c d := by
    have hd := hC a b a c d
    rw [hA, hR, hR] at hd
    linear_combination hd
  have hT := killRepeat F hI hC hA hB hD hS hR
  have hM (a b c d : Pt) : F a c b d = -F a b c d := by
    have hd := hC a b c b d
    rw [hR, hB, hT] at hd
    linear_combination -hd
  have hE (a b c : Pt) : F a b c a = 0 := by
    rw [← neg_eq_zero, ← hS, hT]
  have hL (a b c d : Pt) : F a b d c = -F a b c d := by
    have hd := hC a b c d c
    rw [hT, hT, hD] at hd
    linear_combination hd
  have hzero := h F hI hC ⟨hS, hM, hL⟩
  refine ⟨fun a b c => u₀ a b c + u₁ a b c, ?_, ?_⟩
  · intro g a b c; dsimp only; rw [hu₀, hu₁]
  · intro a b c d
    have hz := hzero a b c d
    dsimp only [F, F₀, normalDelta] at hz
    linear_combination hz

private theorem normal_root : ∃ x : ℝ, x ^ 3 - 3 * x = 1 ∧ x ^ 2 - 1 ≠ 0 := by
  have hv := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    (f := fun x : ℝ => x ^ 3 - 3 * x)
    (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x) (Set.Icc 1 2))
  obtain ⟨x, hx, he⟩ := hv (show (1 : ℝ) ∈ Set.Icc ((1 : ℝ)^3-3*1) ((2 : ℝ)^3-3*2) by norm_num)
  refine ⟨x, he, ?_⟩
  have hgt : 1 < x := by
    have hn : x ≠ 1 := by intro hh; rw [hh] at he; norm_num at he
    exact lt_of_le_of_ne hx.1 (Ne.symm hn)
  nlinarith

private noncomputable def normalCycle (t : ℝ) (ht : t ≠ 0) : SL :=
  ⟨!![0, t; -(1 / t), 1], by simp [Matrix.det_fin_two, ht]⟩

private theorem normalCycle_points (t : ℝ) (ht : t ≠ 0) :
    normalCycle t ht • (∞ : Pt) = (0 : ℝ) ∧
    normalCycle t ht • ((0 : ℝ) : Pt) = (t : Pt) ∧
    normalCycle t ht • (t : Pt) = (∞ : Pt) := by
  change (normalCycle t ht).toGL • (∞ : Pt) = (0 : ℝ) ∧
    (normalCycle t ht).toGL • ((0 : ℝ) : Pt) = (t : Pt) ∧
    (normalCycle t ht).toGL • (t : Pt) = (∞ : Pt)
  simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
    normalCycle, Matrix.SpecialLinearGroup.toGL, ht]

set_option maxHeartbeats 1800000 in
private theorem normalCycle_cubeRoot (t : ℝ) (ht : t ≠ 0) :
    ∃ r : SL, r ^ 3 = normalCycle t ht := by
  obtain ⟨x, hx, hs⟩ := normal_root
  let s := x ^ 2 - 1
  have hs' : s ≠ 0 := hs
  have hx4 : x ^ 4 = 3 * x ^ 2 + x := by linear_combination x * hx
  have hx3 : x ^ 3 = 3 * x + 1 := by linarith
  have hx5 : x ^ 5 = x ^ 2 + 9 * x + 3 := by linear_combination (x ^ 2 + 3) * hx
  have hx6 : x ^ 6 = 9 * x ^ 2 + 6 * x + 1 := by
    linear_combination (x ^ 3 + 3 * x + 1) * hx
  let r : SL := ⟨!![x / s, t / s; -(1 / t) / s, (1+x) / s], by
    rw [Matrix.det_fin_two]
    change x / s * ((1 + x) / s) - (t / s) * (-(1 / t) / s) = 1
    field_simp [ht, hs']
    dsimp only [s]
    ring_nf
    simp only [hx6, hx5, hx4, hx3]
    <;> ring⟩
  refine ⟨r, ?_⟩
  apply Subtype.ext
  change (!![x / s, t / s; -(1 / t) / s, (1+x) / s] : Matrix (Fin 2) (Fin 2) ℝ) ^ 3 =
    !![0, t; -(1 / t), 1]
  rw [pow_succ, pow_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · change ((x / s) * (x / s) + (t / s) * (-(1 / t) / s)) * (x / s) + ((x / s) * (t / s) + (t / s) * ((1 + x) / s)) * (-(1 / t) / s) = 0
    field_simp [ht, hs'] <;> dsimp only [s] <;> ring_nf <;>
      simp only [hx6, hx5, hx4, hx3] <;> ring
  · change ((x / s) * (x / s) + (t / s) * (-(1 / t) / s)) * (t / s) + ((x / s) * (t / s) + (t / s) * ((1 + x) / s)) * ((1 + x) / s) = t
    field_simp [ht, hs'] <;> dsimp only [s] <;> ring_nf <;>
      simp only [hx6, hx5, hx4, hx3] <;> ring
  · change ((-(1 / t) / s) * (x / s) + ((1 + x) / s) * (-(1 / t) / s)) * (x / s) + ((-(1 / t) / s) * (t / s) + ((1 + x) / s) * ((1 + x) / s)) * (-(1 / t) / s) = -(1 / t)
    field_simp [ht, hs'] <;> dsimp only [s] <;> ring_nf <;>
      simp only [hx6, hx5, hx4, hx3] <;> ring
  · change ((-(1 / t) / s) * (x / s) + ((1 + x) / s) * (-(1 / t) / s)) * (t / s) + ((-(1 / t) / s) * (t / s) + ((1 + x) / s) * ((1 + x) / s)) * ((1 + x) / s) = 1
    field_simp [ht, hs'] <;> dsimp only [s] <;> ring_nf <;>
      simp only [hx6, hx5, hx4, hx3] <;> ring

/- 特征三时不能除以三。将三点循环嵌入九点循环，用同一余循环在不同
五元组上的等式作线性组合，消掉首尾重复的值。 -/
private theorem normal_nine_algebra {K : Type} [Field K]
    (f : ZMod 9 → ZMod 9 → ZMod 9 → ZMod 9 → K)
    (hn : ∀ a b c d, f a b c d = f 0 (b-a) (c-a) (d-a))
    (hc : ∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0)
    (hA : ∀ a b c, f a a b c = 0)
    (hB : ∀ a b c, f a b b c = 0)
    (hD : ∀ a b c, f a b c c = 0)
    (hR : ∀ a b c, f a b a c = 0)
    (hS : ∀ a b c d, f b a c d = -f a b c d) : f 0 3 6 0 = 0 := by
  have n0 : f 3 6 0 3 = f 0 3 6 0 := by
    simpa only [show (6 : ZMod 9) - 3 = 3 by decide, show (0 : ZMod 9) - 3 = 6 by decide, show (3 : ZMod 9) - 3 = 0 by decide] using hn 3 6 0 3
  have n1 : f 0 6 0 3 = 0 := by
    exact hR 0 6 3
  have n2 : f 0 3 0 3 = 0 := by
    exact hR 0 3 3
  have n5 : f 3 6 0 6 = f 0 3 6 3 := by
    simpa only [show (6 : ZMod 9) - 3 = 3 by decide, show (0 : ZMod 9) - 3 = 6 by decide, show (6 : ZMod 9) - 3 = 3 by decide] using hn 3 6 0 6
  have n6 : f 0 6 0 6 = 0 := by
    exact hR 0 6 6
  have n7 : f 0 3 0 6 = 0 := by
    exact hR 0 3 6
  have n8 : f 0 3 6 6 = 0 := by
    exact hD 0 3 6
  have n9 : f 2 4 8 4 = f 0 2 6 2 := by
    simpa only [show (4 : ZMod 9) - 2 = 2 by decide, show (8 : ZMod 9) - 2 = 6 by decide, show (4 : ZMod 9) - 2 = 2 by decide] using hn 2 4 8 4
  have n12 : f 0 2 4 4 = 0 := by
    exact hD 0 2 4
  have n14 : f 1 3 0 5 = f 0 2 8 4 := by
    simpa only [show (3 : ZMod 9) - 1 = 2 by decide, show (0 : ZMod 9) - 1 = 8 by decide, show (5 : ZMod 9) - 1 = 4 by decide] using hn 1 3 0 5
  have n15 : f 0 3 0 5 = 0 := by
    exact hR 0 3 5
  have n16 : f 0 1 0 5 = 0 := by
    exact hR 0 1 5
  have n19 : f 2 4 6 8 = f 0 2 4 6 := by
    simpa only [show (4 : ZMod 9) - 2 = 2 by decide, show (6 : ZMod 9) - 2 = 4 by decide, show (8 : ZMod 9) - 2 = 6 by decide] using hn 2 4 6 8
  have n23 : f 2 4 7 4 = f 0 2 5 2 := by
    simpa only [show (4 : ZMod 9) - 2 = 2 by decide, show (7 : ZMod 9) - 2 = 5 by decide, show (4 : ZMod 9) - 2 = 2 by decide] using hn 2 4 7 4
  have n27 : f 2 4 0 6 = f 0 2 7 4 := by
    simpa only [show (4 : ZMod 9) - 2 = 2 by decide, show (0 : ZMod 9) - 2 = 7 by decide, show (6 : ZMod 9) - 2 = 4 by decide] using hn 2 4 0 6
  have n28 : f 0 4 0 6 = 0 := by
    exact hR 0 4 6
  have n29 : f 0 2 0 6 = 0 := by
    exact hR 0 2 6
  have n31 : f 1 2 3 6 = f 0 1 2 5 := by
    simpa only [show (2 : ZMod 9) - 1 = 1 by decide, show (3 : ZMod 9) - 1 = 2 by decide, show (6 : ZMod 9) - 1 = 5 by decide] using hn 1 2 3 6
  have n36 : f 2 4 5 4 = f 0 2 3 2 := by
    simpa only [show (4 : ZMod 9) - 2 = 2 by decide, show (5 : ZMod 9) - 2 = 3 by decide, show (4 : ZMod 9) - 2 = 2 by decide] using hn 2 4 5 4
  have n40 : f 2 3 2 3 = 0 := by
    exact hR 2 3 3
  have n42 : f 0 2 2 3 = 0 := by
    exact hB 0 2 3
  have n43 : f 0 2 3 3 = 0 := by
    exact hD 0 2 3
  have n45 : f 1 7 0 1 = -f 0 3 2 3 := by
    simpa only [show (1 : ZMod 9) - 7 = 3 by decide, show (0 : ZMod 9) - 7 = 2 by decide, show (1 : ZMod 9) - 7 = 3 by decide] using (hS 7 1 0 1).trans (congrArg Neg.neg (hn 7 1 0 1))
  have n46 : f 0 7 0 1 = 0 := by
    exact hR 0 7 1
  have n47 : f 0 1 0 1 = 0 := by
    exact hR 0 1 1
  have n50 : f 1 7 0 7 = -f 0 3 2 0 := by
    simpa only [show (1 : ZMod 9) - 7 = 3 by decide, show (0 : ZMod 9) - 7 = 2 by decide, show (7 : ZMod 9) - 7 = 0 by decide] using (hS 7 1 0 7).trans (congrArg Neg.neg (hn 7 1 0 7))
  have n51 : f 0 7 0 7 = 0 := by
    exact hR 0 7 7
  have n52 : f 0 1 0 7 = 0 := by
    exact hR 0 1 7
  have n53 : f 0 1 7 7 = 0 := by
    exact hD 0 1 7
  have n54 : f 2 5 2 4 = 0 := by
    exact hR 2 5 4
  have n55 : f 0 5 2 4 = -f 0 4 6 8 := by
    simpa only [show (0 : ZMod 9) - 5 = 4 by decide, show (2 : ZMod 9) - 5 = 6 by decide, show (4 : ZMod 9) - 5 = 8 by decide] using (hS 5 0 2 4).trans (congrArg Neg.neg (hn 5 0 2 4))
  have n56 : f 0 2 2 4 = 0 := by
    exact hB 0 2 4
  have n58 : f 2 6 8 6 = f 0 4 6 4 := by
    simpa only [show (6 : ZMod 9) - 2 = 4 by decide, show (8 : ZMod 9) - 2 = 6 by decide, show (6 : ZMod 9) - 2 = 4 by decide] using hn 2 6 8 6
  have n59 : f 0 6 8 6 = -f 0 3 2 0 := by
    simpa only [show (0 : ZMod 9) - 6 = 3 by decide, show (8 : ZMod 9) - 6 = 2 by decide, show (6 : ZMod 9) - 6 = 0 by decide] using (hS 6 0 8 6).trans (congrArg Neg.neg (hn 6 0 8 6))
  have n61 : f 0 2 6 6 = 0 := by
    exact hD 0 2 6
  have n62 : f 1 3 0 7 = f 0 2 8 6 := by
    simpa only [show (3 : ZMod 9) - 1 = 2 by decide, show (0 : ZMod 9) - 1 = 8 by decide, show (7 : ZMod 9) - 1 = 6 by decide] using hn 1 3 0 7
  have n63 : f 0 3 0 7 = 0 := by
    exact hR 0 3 7
  have n65 : f 1 2 3 5 = f 0 1 2 4 := by
    simpa only [show (2 : ZMod 9) - 1 = 1 by decide, show (3 : ZMod 9) - 1 = 2 by decide, show (5 : ZMod 9) - 1 = 4 by decide] using hn 1 2 3 5
  have n68 : f 2 5 0 5 = f 0 3 7 3 := by
    simpa only [show (5 : ZMod 9) - 2 = 3 by decide, show (0 : ZMod 9) - 2 = 7 by decide, show (5 : ZMod 9) - 2 = 3 by decide] using hn 2 5 0 5
  have n69 : f 0 5 0 5 = 0 := by
    exact hR 0 5 5
  have n70 : f 0 2 0 5 = 0 := by
    exact hR 0 2 5
  have n71 : f 0 2 5 5 = 0 := by
    exact hD 0 2 5
  have n73 : f 1 2 3 7 = f 0 1 2 6 := by
    simpa only [show (2 : ZMod 9) - 1 = 1 by decide, show (3 : ZMod 9) - 1 = 2 by decide, show (7 : ZMod 9) - 1 = 6 by decide] using hn 1 2 3 7
  have n76 : f 2 3 7 3 = f 0 1 5 1 := by
    simpa only [show (3 : ZMod 9) - 2 = 1 by decide, show (7 : ZMod 9) - 2 = 5 by decide, show (3 : ZMod 9) - 2 = 1 by decide] using hn 2 3 7 3
  have n79 : f 2 4 0 5 = f 0 2 7 3 := by
    simpa only [show (4 : ZMod 9) - 2 = 2 by decide, show (0 : ZMod 9) - 2 = 7 by decide, show (5 : ZMod 9) - 2 = 3 by decide] using hn 2 4 0 5
  have n80 : f 0 4 0 5 = 0 := by
    exact hR 0 4 5
  have n81 : f 1 5 0 5 = f 0 4 8 4 := by
    simpa only [show (5 : ZMod 9) - 1 = 4 by decide, show (0 : ZMod 9) - 1 = 8 by decide, show (5 : ZMod 9) - 1 = 4 by decide] using hn 1 5 0 5
  have n82 : f 0 1 5 5 = 0 := by
    exact hD 0 1 5
  have n84 : f 4 5 4 5 = 0 := by
    exact hR 4 5 5
  have n85 : f 0 5 4 5 = -f 0 4 8 0 := by
    simpa only [show (0 : ZMod 9) - 5 = 4 by decide, show (4 : ZMod 9) - 5 = 8 by decide, show (5 : ZMod 9) - 5 = 0 by decide] using (hS 5 0 4 5).trans (congrArg Neg.neg (hn 5 0 4 5))
  have n86 : f 0 4 4 5 = 0 := by
    exact hB 0 4 5
  have n87 : f 0 4 5 5 = 0 := by
    exact hD 0 4 5
  have n88 : f 1 5 0 1 = f 0 4 8 0 := by
    simpa only [show (5 : ZMod 9) - 1 = 4 by decide, show (0 : ZMod 9) - 1 = 8 by decide, show (1 : ZMod 9) - 1 = 0 by decide] using hn 1 5 0 1
  have n89 : f 0 5 0 1 = 0 := by
    exact hR 0 5 1
  have n91 : f 1 2 4 7 = f 0 1 3 6 := by
    simpa only [show (2 : ZMod 9) - 1 = 1 by decide, show (4 : ZMod 9) - 1 = 3 by decide, show (7 : ZMod 9) - 1 = 6 by decide] using hn 1 2 4 7
  have n94 : f 1 7 1 4 = 0 := by
    exact hR 1 7 4
  have n95 : f 0 7 1 4 = -f 0 2 3 6 := by
    simpa only [show (0 : ZMod 9) - 7 = 2 by decide, show (1 : ZMod 9) - 7 = 3 by decide, show (4 : ZMod 9) - 7 = 6 by decide] using (hS 7 0 1 4).trans (congrArg Neg.neg (hn 7 0 1 4))
  have n96 : f 0 1 1 4 = 0 := by
    exact hB 0 1 4
  have n98 : f 1 4 7 4 = f 0 3 6 3 := by
    simpa only [show (4 : ZMod 9) - 1 = 3 by decide, show (7 : ZMod 9) - 1 = 6 by decide, show (4 : ZMod 9) - 1 = 3 by decide] using hn 1 4 7 4
  have n99 : f 0 1 4 4 = 0 := by
    exact hD 0 1 4
  have n100 : f 1 3 7 3 = f 0 2 6 2 := by
    simpa only [show (3 : ZMod 9) - 1 = 2 by decide, show (7 : ZMod 9) - 1 = 6 by decide, show (3 : ZMod 9) - 1 = 2 by decide] using hn 1 3 7 3
  have n102 : f 0 1 3 3 = 0 := by
    exact hD 0 1 3
  have n103 : f 1 7 1 3 = 0 := by
    exact hR 1 7 3
  have n104 : f 0 7 1 3 = -f 0 2 3 5 := by
    simpa only [show (0 : ZMod 9) - 7 = 2 by decide, show (1 : ZMod 9) - 7 = 3 by decide, show (3 : ZMod 9) - 7 = 5 by decide] using (hS 7 0 1 3).trans (congrArg Neg.neg (hn 7 0 1 3))
  have n105 : f 0 1 1 3 = 0 := by
    exact hB 0 1 3
  have n106 : f 2 5 0 2 = f 0 3 7 0 := by
    simpa only [show (5 : ZMod 9) - 2 = 3 by decide, show (0 : ZMod 9) - 2 = 7 by decide, show (2 : ZMod 9) - 2 = 0 by decide] using hn 2 5 0 2
  have n107 : f 0 5 0 2 = 0 := by
    exact hR 0 5 2
  have n108 : f 0 2 0 2 = 0 := by
    exact hR 0 2 2
  have n109 : f 3 7 0 7 = f 0 4 6 4 := by
    simpa only [show (7 : ZMod 9) - 3 = 4 by decide, show (0 : ZMod 9) - 3 = 6 by decide, show (7 : ZMod 9) - 3 = 4 by decide] using hn 3 7 0 7
  have n110 : f 0 3 7 7 = 0 := by
    exact hD 0 3 7
  have e0 := hc 0 3 6 0 3
  simp only [n0, n1, n2] at e0
  have e1 := hc 0 3 6 0 6
  simp only [n5, n6, n7, n8] at e1
  have e2 := hc 0 2 4 8 4
  simp only [n9, n12] at e2
  have e3 := hc 0 1 3 0 5
  simp only [n14, n15, n16] at e3
  have e4 := hc 0 2 4 6 8
  simp only [n19] at e4
  have e5 := hc 0 2 4 7 4
  simp only [n23, n12] at e5
  have e6 := hc 0 2 4 0 6
  simp only [n27, n28, n29] at e6
  have e7 := hc 0 1 2 3 6
  simp only [n31] at e7
  have e8 := hc 0 2 4 5 4
  simp only [n36, n12] at e8
  have e9 := hc 0 2 3 2 3
  simp only [n40, n42, n43] at e9
  have e10 := hc 0 1 7 0 1
  simp only [n45, n46, n47] at e10
  have e11 := hc 0 1 7 0 7
  simp only [n50, n51, n52, n53] at e11
  have e12 := hc 0 2 5 2 4
  simp only [n54, n55, n56] at e12
  have e13 := hc 0 2 6 8 6
  simp only [n58, n59, n61] at e13
  have e14 := hc 0 1 3 0 7
  simp only [n62, n63, n52] at e14
  have e15 := hc 0 1 2 3 5
  simp only [n65] at e15
  have e16 := hc 0 2 5 0 5
  simp only [n68, n69, n70, n71] at e16
  have e17 := hc 0 1 2 3 7
  simp only [n73] at e17
  have e18 := hc 0 2 3 7 3
  simp only [n76, n43] at e18
  have e19 := hc 0 2 4 0 5
  simp only [n79, n80, n70] at e19
  have e20 := hc 0 1 5 0 5
  simp only [n81, n69, n16, n82] at e20
  have e21 := hc 0 4 5 4 5
  simp only [n84, n85, n86, n87] at e21
  have e22 := hc 0 1 5 0 1
  simp only [n88, n89, n47] at e22
  have e23 := hc 0 1 2 4 7
  simp only [n91] at e23
  have e24 := hc 0 1 7 1 4
  simp only [n94, n95, n96] at e24
  have e25 := hc 0 1 4 7 4
  simp only [n98, n99] at e25
  have e26 := hc 0 1 3 7 3
  simp only [n100, n102] at e26
  have e27 := hc 0 1 7 1 3
  simp only [n103, n104, n105] at e27
  have e28 := hc 0 2 5 0 2
  simp only [n106, n107, n108] at e28
  have e29 := hc 0 3 7 0 7
  simp only [n109, n51, n63, n110] at e29
  by_cases h3 : (3 : K) = 0
  · linear_combination -e0 + e2 + -e3 + e4 + e5 + -e6 + -e7 + e8 + -e9 + e10 + -e11 + e12 + -e13 + e14 + -e15 + e16 + -e17 + -e18 + e19 + e20 + e21 + -e22 + e23 + -e24 + -e25 + -e26 + -e27 + -e28 + e29 +
      (f 0 3 6 0 + -f 0 2 4 6 + -f 0 2 5 2 + f 0 1 2 3 + f 0 1 7 1 + f 0 1 3 7 + -f 0 3 7 3) * h3
  · exact (mul_eq_zero.mp (show (3 : K) * f 0 3 6 0 = 0 by
      linear_combination e0 + e1)).resolve_left h3

private theorem normal_nine_zero {K : Type} [Field K]
    (F : Pt → Pt → Pt → Pt → K)
    (hi : ∀ (g : SL) a b c d, F (g • a) (g • b) (g • c) (g • d) = F a b c d)
    (hc : ∀ a b c d e, F b c d e - F a c d e + F a b d e - F a b c e + F a b c d = 0)
    (hA : ∀ a b c, F a a b c = 0)
    (hB : ∀ a b c, F a b b c = 0)
    (hD : ∀ a b c, F a b c c = 0)
    (hR : ∀ a b c, F a b a c = 0)
    (hS : ∀ a b c d, F b a c d = -F a b c d)
    (r : SL) (a : Pt) (hp : r ^ 9 • a = a) :
    F a (r ^ 3 • a) (r ^ 6 • a) a = 0 := by
  have hper (n : ℕ) : (r ^ 9) ^ n • a = a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, hp]
  have hmod (n : ℕ) : r ^ (n % 9) • a = r ^ n • a := by
    calc
      r ^ (n % 9) • a = r ^ (n % 9) • ((r ^ 9) ^ (n / 9) • a) := by rw [hper]
      _ = r ^ n • a := by rw [← mul_smul, ← pow_mul, ← pow_add, Nat.mod_add_div]
  let q : ZMod 9 → Pt := fun i => r ^ i.val • a
  have hq (i j : ZMod 9) : q (i + j) = r ^ i.val • q j := by
    dsimp only [q]
    rw [ZMod.val_add, hmod, pow_add, mul_smul]
  let f : ZMod 9 → ZMod 9 → ZMod 9 → ZMod 9 → K :=
    fun i j k l => F (q i) (q j) (q k) (q l)
  have hn (i j k l : ZMod 9) : f i j k l = f 0 (j-i) (k-i) (l-i) := by
    have he := hi (r ^ (-i).val) (q i) (q j) (q k) (q l)
    rw [← hq, ← hq, ← hq, ← hq] at he
    simpa [f, sub_eq_add_neg, add_comm] using he.symm
  have hz := normal_nine_algebra f hn
    (fun i j k l m => hc (q i) (q j) (q k) (q l) (q m))
    (fun i j k => hA (q i) (q j) (q k))
    (fun i j k => hB (q i) (q j) (q k))
    (fun i j k => hD (q i) (q j) (q k))
    (fun i j k => hR (q i) (q j) (q k))
    (fun i j k l => hS (q i) (q j) (q k) (q l))
  simpa [f, q, ZMod.val_ofNat] using hz

private theorem normal_last_repeat {K : Type} [Field K]
    (F : Pt → Pt → Pt → Pt → K)
    (hi : ∀ (g : SL) a b c d, F (g • a) (g • b) (g • c) (g • d) = F a b c d)
    (hc : ∀ a b c d e, F b c d e - F a c d e + F a b d e - F a b c e + F a b c d = 0)
    (hA : ∀ a b c, F a a b c = 0)
    (hB : ∀ a b c, F a b b c = 0)
    (hD : ∀ a b c, F a b c c = 0)
    (hR : ∀ a b c, F a b a c = 0)
    (hS : ∀ a b c d, F b a c d = -F a b c d)
    (a b c : Pt) : F a b c a = 0 := by
  by_cases hab : a = b
  · subst b; exact hA a c a
  by_cases hac : a = c
  · subst c; exact hR a b a
  by_cases hbc : b = c
  · subst c; exact hB a b a
  obtain ⟨g, hga, hgb⟩ := normal_pair a b ∞ ((0 : ℝ) : Pt) hab (OnePoint.infty_ne_coe 0)
  have hci : g • c ≠ (∞ : Pt) := by
    intro he; apply hac; exact (MulAction.injective g) (hga.trans he.symm)
  obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp hci
  have ht0 : t ≠ 0 := by
    intro he
    apply hbc
    apply MulAction.injective g
    change g • b = g • c
    rw [hgb, ← ht, he]
  obtain ⟨r, hr⟩ := normalCycle_cubeRoot t ht0
  obtain ⟨h1, h2, h3⟩ := normalCycle_points t ht0
  have hr3 : r ^ 3 • (∞ : Pt) = ((0 : ℝ) : Pt) := by rw [hr, h1]
  have hr6 : r ^ 6 • (∞ : Pt) = (t : Pt) := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, mul_smul, hr3, hr, h2]
  have hr9 : r ^ 9 • (∞ : Pt) = (∞ : Pt) := by
    rw [show (9 : ℕ) = 3 + 6 by decide, pow_add, mul_smul, hr6, hr, h3]
  have hz := normal_nine_zero F hi hc hA hB hD hR hS r ∞ hr9
  rw [hr3, hr6] at hz
  have he := hi g a b c a
  rw [hga, hgb, ← ht] at he
  exact he.symm.trans hz

theorem normalizeSL {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (h : KillsAlt SL Pt K) : Exact3 SL Pt K := by
  apply normal_reduce h2 h
  intro F hi hc hA hB hD hS hR a b c
  have hz := normal_last_repeat F hi hc hA hB hD hR hS b a c
  rw [hS] at hz
  exact neg_eq_zero.mp hz

end Mo317

namespace Mo317
open scoped MatrixGroups
open OnePoint
private abbrev crossGL := Matrix.GeneralLinearGroup (Fin 2) ℝ

private noncomputable def crossMat (a b c d : ℝ) (h : a*d-b*c ≠ 0) : crossGL :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a,b;c,d] (by simpa [Matrix.det_fin_two] using h)

private lemma crossMat_det (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    ((crossMat a b c d h).det : ℝ) = a*d-b*c := by
  simp [crossMat, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

private lemma crossMat_inf (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    crossMat a b c d h • (∞ : Pt) = if c = 0 then ∞ else ↑(a/c) := by
  simp [OnePoint.smul_infty_eq_ite, crossMat]

private lemma crossMat_coe (a b c d z : ℝ) (h : a*d-b*c ≠ 0) :
    crossMat a b c d h • (z : Pt) =
      if c*z+d = 0 then ∞ else ↑((a*z+b)/(c*z+d)) := by
  simp [OnePoint.smul_some_eq_ite, crossMat]

private lemma cross_to_inf (a : Pt) : ∃ g : crossGL, g • a = ∞ := by
  cases a using OnePoint.rec with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe a =>
    refine ⟨crossMat 0 (-1) 1 (-a) (by norm_num), ?_⟩
    simp [crossMat_coe]

private lemma cross_normalize (a b c : Pt) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∃ g : crossGL, g • a = ∞ ∧ g • b = (0 : ℝ) ∧ g • c = (1 : ℝ) := by
  obtain ⟨g, hg⟩ := cross_to_inf a
  have hb : g • b ≠ (∞ : Pt) := by
    rw [← hg]; exact (MulAction.injective g).ne hab.symm
  have hc : g • c ≠ (∞ : Pt) := by
    rw [← hg]; exact (MulAction.injective g).ne hac.symm
  obtain ⟨u, hu⟩ : ∃ u : ℝ, g • b = (u : Pt) := by
    cases h : g • b using OnePoint.rec with
    | infty => exact (hb h).elim
    | coe u => exact ⟨u, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, g • c = (v : Pt) := by
    cases h : g • c using OnePoint.rec with
    | infty => exact (hc h).elim
    | coe v => exact ⟨v, rfl⟩
  have huv : v-u ≠ 0 := by
    intro he
    have : v = u := sub_eq_zero.mp he
    apply hbc
    apply (MulAction.injective g)
    simp [hu, hv, this]
  let k := crossMat 1 (-u) 0 (v-u) (by simpa using huv)
  refine ⟨k*g, ?_, ?_, ?_⟩
  · simp [mul_smul, hg, k, crossMat_inf]
  · simp [mul_smul, hu, k, crossMat_coe, huv]
  · simp [mul_smul, hv, k, crossMat_coe, huv, ← sub_eq_add_neg]

private lemma cross_pos_lift (g : crossGL) (hg : 0 < (g.det : ℝ)) :
    ∃ s : SL, ∀ x : Pt, s • x = g • x := by
  let t := (Real.sqrt (g.det : ℝ))⁻¹
  have hs : Real.sqrt (g.det : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hg)
  have ht : t ≠ 0 := inv_ne_zero hs
  have ht2 : t^2 * (g.det : ℝ) = 1 := by
    dsimp [t]
    rw [inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ (ne_of_gt hg)]
  let s : SL := ⟨t • (g : Matrix (Fin 2) (Fin 2) ℝ), by
    simpa [Matrix.det_smul, Matrix.GeneralLinearGroup.val_det_apply] using ht2⟩
  refine ⟨s, ?_⟩
  intro x
  change Matrix.SpecialLinearGroup.toGL s • x = g • x
  have he (i j : Fin 2) : Matrix.SpecialLinearGroup.toGL s i j = t * g i j := rfl
  cases x using OnePoint.rec with
  | infty =>
    simp only [OnePoint.smul_infty_eq_ite, he, mul_eq_zero, ht, false_or]
    rw [mul_div_mul_left _ _ ht]
  | coe x =>
    simp only [OnePoint.smul_some_eq_ite, he, ← mul_add, mul_assoc,
      mul_eq_zero, ht, false_or]
    rw [mul_div_mul_left _ _ ht]

private lemma cross_pos_inv {K : Type} [Field K]
    (f : Pt → Pt → Pt → Pt → K)
    (hi : ∀ (s : SL) a b c d, f (s • a) (s • b) (s • c) (s • d) = f a b c d)
    (g : crossGL) (hg : 0 < (g.det : ℝ)) (a b c d : Pt) :
    f (g • a) (g • b) (g • c) (g • d) = f a b c d := by
  obtain ⟨s, hs⟩ := cross_pos_lift g hg
  simpa only [hs] using hi s a b c d

private lemma cross_self_neg {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {z : K} (hz : z = -z) : z = 0 := by
  apply (mul_eq_zero.mp (show (2 : K)*z = 0 by linear_combination hz)).resolve_left h2

private lemma cross_repeated {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {f : Pt → Pt → Pt → Pt → K} (ha : Alt f) (a b c d : Pt)
    (he : a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d) : f a b c d = 0 := by
  rcases ha with ⟨h₁,h₂,h₃⟩
  apply cross_self_neg h2
  rcases he with h|h|h|h|h|h
  · subst b; exact h₁ a a c d
  · subst c
    have := h₁ a b a d
    have := h₂ b a a d
    linear_combination 2 * (h₁ a b a d) - (h₂ b a a d)
  · subst d
    linear_combination 2 * (h₃ a b c a) - 2 * (h₂ a b a c) + (h₁ a a b c)
  · subst c; exact h₂ a b b d
  · subst d
    linear_combination 2 * (h₃ a b c b) - (h₂ a b b c)
  · subst d; exact h₃ a b c c

private lemma cross_even1 {K : Type} [Field K] {f : Pt → Pt → Pt → Pt → K}
    (ha : Alt f) (a b c d : Pt) : f b a d c = f a b c d := by
  rw [ha.1, ha.2.2, neg_neg]

private lemma cross_even2 {K : Type} [Field K] {f : Pt → Pt → Pt → Pt → K}
    (ha : Alt f) (a b c d : Pt) : f c d a b = f a b c d := by
  rw [ha.2.1, ha.1, ha.2.2, ha.2.1]
  simp

private lemma cross_negative_swap {K : Type} [Field K]
    {f : Pt → Pt → Pt → Pt → K} (ha : Alt f)
    (a b c d : Pt) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) :
    ∃ s : crossGL, (s.det : ℝ) < 0 ∧
      (∀ {L : Type} [Field L] (F : Pt → Pt → Pt → Pt → L), Alt F →
        F (s • a) (s • b) (s • c) (s • d) = F a b c d) := by
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := cross_normalize a b c hab hac hbc
  have hd : n • d ≠ (∞ : Pt) := by
    rw [← hn₁]; exact (MulAction.injective n).ne had.symm
  obtain ⟨x, hx⟩ : ∃ x : ℝ, n • d = (x : Pt) := by
    cases h : n • d using OnePoint.rec with
    | infty => exact (hd h).elim
    | coe x => exact ⟨x, rfl⟩
  have det_conj (m : crossGL) : (((n⁻¹*m*n).det : ℝ)) = (m.det : ℝ) := by
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [mul_comm ((n.det : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ n.det.ne_zero, mul_one]
  by_cases hp : 0 < x
  · let m := crossMat 0 x 1 0 (by simpa using ne_of_gt hp)
    have hm₁ : m • (∞ : Pt) = (0 : ℝ) := by simp [m, crossMat_inf]
    have hm₂ : m • (0 : ℝ) = (∞ : Pt) := by simp [m, crossMat_coe]
    have hm₃ : m • (1 : ℝ) = (x : Pt) := by simp [m, crossMat_coe]
    have hm₄ : m • (x : Pt) = (1 : ℝ) := by simp [m, crossMat_coe, ne_of_gt hp]
    refine ⟨n⁻¹*m*n, ?_, ?_⟩
    · rw [det_conj, crossMat_det]; linarith
    · intro L _ F hF
      have h₁ : (n⁻¹*m*n) • a = b := by
        apply (MulAction.injective n); simp [mul_smul, hn₁, hn₂, hm₁]
      have h₂ : (n⁻¹*m*n) • b = a := by
        apply (MulAction.injective n); simp [mul_smul, hn₁, hn₂, hm₂]
      have h₃ : (n⁻¹*m*n) • c = d := by
        apply (MulAction.injective n); simp [mul_smul, hn₃, hx, hm₃]
      have h₄ : (n⁻¹*m*n) • d = c := by
        apply (MulAction.injective n); simp [mul_smul, hn₃, hx, hm₄]
      rw [h₁,h₂,h₃,h₄]; exact cross_even1 hF a b c d
  · have hx1 : x-1 ≠ 0 := by linarith
    let m := crossMat 1 (-x) 1 (-1) (by convert hx1 using 1 <;> ring)
    have hm₁ : m • (∞ : Pt) = (1 : ℝ) := by simp [m, crossMat_inf]
    have hm₂ : m • (0 : ℝ) = (x : Pt) := by simp [m, crossMat_coe]
    have hm₃ : m • (1 : ℝ) = (∞ : Pt) := by simp [m, crossMat_coe]
    have hm₄ : m • (x : Pt) = (0 : ℝ) := by
      simp [m, crossMat_coe, ← sub_eq_add_neg, hx1]
    refine ⟨n⁻¹*m*n, ?_, ?_⟩
    · rw [det_conj, crossMat_det]; linarith
    · intro L _ F hF
      have h₁ : (n⁻¹*m*n) • a = c := by
        apply (MulAction.injective n); simp [mul_smul, hn₁, hn₃, hm₁]
      have h₂ : (n⁻¹*m*n) • b = d := by
        apply (MulAction.injective n); simp [mul_smul, hn₂, hx, hm₂]
      have h₃ : (n⁻¹*m*n) • c = a := by
        apply (MulAction.injective n); simp [mul_smul, hn₁, hn₃, hm₃]
      have h₄ : (n⁻¹*m*n) • d = b := by
        apply (MulAction.injective n); simp [mul_smul, hn₂, hx, hm₄]
      rw [h₁,h₂,h₃,h₄]; exact cross_even2 hF a b c d

private lemma cross_gl_inv {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {f : Pt → Pt → Pt → Pt → K}
    (hi : ∀ (s : SL) a b c d, f (s • a) (s • b) (s • c) (s • d) = f a b c d)
    (ha : Alt f) (g : crossGL) (a b c d : Pt) :
    f (g • a) (g • b) (g • c) (g • d) = f a b c d := by
  by_cases he : a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d
  · rw [cross_repeated h2 ha a b c d he]
    apply cross_repeated h2 ha
    rcases he with h|h|h|h|h|h <;> simp_all
  push Not at he
  rcases he with ⟨hab,hac,had,hbc,hbd,hcd⟩
  rcases lt_or_gt_of_ne g.det.ne_zero with hg|hg
  · obtain ⟨s, hs, hswap⟩ := cross_negative_swap ha a b c d hab hac hbc had
    have hgs : 0 < ((g*s).det : ℝ) := by
      simpa only [map_mul, Units.val_mul] using mul_pos_of_neg_of_neg hg hs
    let F := fun a b c d : Pt => f (g • a) (g • b) (g • c) (g • d)
    have hF : Alt F := ⟨fun a b c d => ha.1 _ _ _ _,
      fun a b c d => ha.2.1 _ _ _ _, fun a b c d => ha.2.2 _ _ _ _⟩
    have hswap' := hswap F hF
    have hpos := cross_pos_inv f hi (g*s) hgs a b c d
    simp only [mul_smul] at hpos
    exact hswap'.symm.trans hpos
  · exact cross_pos_inv f hi g hg a b c d

private lemma cross_five {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {f : Pt → Pt → Pt → Pt → K}
    (hi : ∀ (s : SL) a b c d, f (s • a) (s • b) (s • c) (s • d) = f a b c d)
    (hc : ∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0)
    (ha : Alt f) : Five (fun x : ℝ => f ∞ (0 : ℝ) (1 : ℝ) x) := by
  let D := fun x : ℝ => f ∞ (0 : ℝ) (1 : ℝ) x
  have hz : D 0 = 0 := cross_repeated h2 ha _ _ _ _ (by simp)
  have ho : D 1 = 0 := cross_repeated h2 ha _ _ _ _ (by simp)
  have hi' := cross_gl_inv h2 hi ha
  have hinv : ∀ x : ℝ, D x⁻¹ = -D x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hz]
    let g := crossMat 0 1 1 0 (by norm_num)
    have hg := hi' g ∞ (0 : ℝ) (1 : ℝ) (x : Pt)
    simp only [g, crossMat_inf, crossMat_coe] at hg
    norm_num [hx] at hg
    dsimp [D]
    rw [ha.1] at hg
    linear_combination -hg
  have hone : ∀ x : ℝ, D (1-x) = -D x := by
    intro x
    let g := crossMat (-1) 1 0 1 (by norm_num)
    have hg := hi' g ∞ (0 : ℝ) (1 : ℝ) (x : Pt)
    simp [g, crossMat_inf, crossMat_coe] at hg
    have he : -x+1 = 1-x := by ring
    rw [he, ha.2.1] at hg
    dsimp [D]
    linear_combination -hg
  refine ⟨hz, ho, hinv, hone, ?_⟩
  intro x y hx hy hx1 hy1
  have hxm : x-1 ≠ 0 := sub_ne_zero.mpr hx1
  have hym : y-1 ≠ 0 := sub_ne_zero.mpr hy1
  have h1x : 1-x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1-y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hA : f ∞ (0 : ℝ) (x : Pt) (y : Pt) = D (y/x) := by
    let g := crossMat 1 0 0 x (by simpa using hx)
    have hg := hi' g ∞ (0 : ℝ) (x : Pt) (y : Pt)
    simpa [g, crossMat_inf, crossMat_coe, hx, D] using hg.symm
  have hB : f ∞ (1 : ℝ) (x : Pt) (y : Pt) = -D ((1-x)/(1-y)) := by
    let g := crossMat 1 (-1) 0 (x-1) (by simpa using hxm)
    have hg := hi' g ∞ (1 : ℝ) (x : Pt) (y : Pt)
    have he : (y-1)/(x-1) = ((1-x)/(1-y))⁻¹ := by field_simp <;> ring
    have hg' : f ∞ (1 : ℝ) (x : Pt) (y : Pt) = D ((y-1)/(x-1)) := by
      simpa [g, crossMat_inf, crossMat_coe, hxm, ← sub_eq_add_neg, D] using hg.symm
    rw [hg', he, hinv]
  have hC : f (0 : ℝ) (1 : ℝ) (x : Pt) (y : Pt) =
      -D ((y/x)*((1-x)/(1-y))) := by
    let g := crossMat x (-x) (x-1) 0 (by
      have : x*(x-1) ≠ 0 := mul_ne_zero hx hxm
      simpa using this)
    have hg := hi' g (0 : ℝ) (1 : ℝ) (x : Pt) (y : Pt)
    have hxden : (x-1)*x ≠ 0 := mul_ne_zero hxm hx
    have hyden : (x-1)*y ≠ 0 := mul_ne_zero hxm hy
    have he₁ : (x*x-x)/((x-1)*x) = 1 := by field_simp <;> ring
    have he₂ : (x*y-x)/((x-1)*y) = ((y/x)*((1-x)/(1-y)))⁻¹ := by
      field_simp <;> ring
    have hg' : D ((x*y-x)/((x-1)*y)) = f (0 : ℝ) (1 : ℝ) (x : Pt) (y : Pt) := by
      simpa [g, crossMat_coe, hxm, hxden, hyden, ← sub_eq_add_neg, he₁, D] using hg
    rw [← hg', he₂, hinv]
  have hδ := hc ∞ (0 : ℝ) (1 : ℝ) (x : Pt) (y : Pt)
  rw [hA, hB, hC] at hδ
  change D x - D y + D (y/x) - D ((y/x)*((1-x)/(1-y))) + D ((1-x)/(1-y)) = 0
  dsimp [D] at *
  linear_combination hδ

theorem crossRatio {K : Type} [Field K] (h2 : (2:K) ≠ 0)
    (h : ∀ D : ℝ → K, Five D → ∀ x, D x = 0) : KillsAlt SL Pt K := by
  intro f hi hc ha a b c d
  have hz := h _ (cross_five h2 hi hc ha)
  by_cases he : a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d
  · exact cross_repeated h2 ha a b c d he
  push Not at he
  rcases he with ⟨hab,hac,had,hbc,hbd,hcd⟩
  obtain ⟨g,hg₁,hg₂,hg₃⟩ := cross_normalize a b c hab hac hbc
  have hi' := cross_gl_inv h2 hi ha g a b c d
  rw [hg₁,hg₂,hg₃] at hi'
  rw [← hi']
  cases hd : g • d using OnePoint.rec with
  | infty => exact cross_repeated h2 ha _ _ _ _ (by simp)
  | coe x => exact hz x
end Mo317

namespace Mo317
open Polynomial
noncomputable section

private def spTerm {K : Type} [Field K] (D : ℝ → K)
    (i j : ℤ) (x y : ℝ) : K := if i = j then D (x / y) else 0

private def spSub (i j k : ℤ) (x y z : ℝ) : Prop :=
  (i < j ∧ k = j ∧ z = -y) ∨
  (j < i ∧ k = i ∧ z = x) ∨
  (i = j ∧ k < i ∧ x = y) ∨
  (i = j ∧ k = i ∧ z = x-y)

private lemma sp_five_regular {K : Type} [Field K] {D : ℝ → K}
    (hd : Five D) {a b d e : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd' : d ≠ 0) (he : e ≠ 0) (hab : a-b ≠ 0) (hde : d-e ≠ 0) :
    D (a/b) - D (d/e) + D (d*b/(e*a)) -
      D (d*(a-b)/((d-e)*a)) + D (e*(a-b)/((d-e)*b)) = 0 := by
  have h := hd.2.2.2.2 (a/b) (d/e) (div_ne_zero ha hb) (div_ne_zero hd' he)
    (by intro h; apply hab; apply sub_eq_zero.mpr; exact (div_eq_one_iff_eq hb).mp h)
    (by intro h; apply hde; apply sub_eq_zero.mpr; exact (div_eq_one_iff_eq he).mp h)
  have h₁ : d/e/(a/b) = d*b/(e*a) := by field_simp
  have h₂ : (1-a/b)/(1-d/e) = e*(a-b)/((d-e)*b) := by
    rw [one_sub_div hb, one_sub_div he]
    have hed : e-d ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hde))
    field_simp
    <;> ring
  have h₃ : (d/e/(a/b))*((1-a/b)/(1-d/e)) = d*(a-b)/((d-e)*a) := by
    rw [h₁, h₂]
    field_simp
  rw [h₃, h₁, h₂] at h
  exact h

private lemma sp_div_sub {K : Type} [Field K] {D : ℝ → K}
    (hd : Five D) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a/(a-b)) = -D (a/b) := by
  have h : a/(a-b) = (1-(a/b)⁻¹)⁻¹ := by field_simp
  rw [h, hd.2.2.1, hd.2.2.2.1, hd.2.2.1]
  simp

private lemma sp_inv_pair {K : Type} [Field K] {D : ℝ → K}
    (hd : Five D) (a b : ℝ) : D (a/b) + D (b/a) = 0 := by
  have h := hd.2.2.1 (a/b)
  rw [inv_div] at h
  rw [h, add_neg_cancel]

private lemma sp_ratio_sub {K : Type} [Field K] {D : ℝ → K}
    (hd : Five D) {a b : ℝ} (ha : a ≠ 0) : D ((a-b)/a) = D (a/b) := by
  rw [sub_div, div_self ha, hd.2.2.2.1]
  have h := hd.2.2.1 (a/b)
  rw [inv_div] at h
  rw [h, neg_neg]

private lemma sp_neg_ratio_sub {K : Type} [Field K] {D : ℝ → K}
    (hd : Five D) {a b : ℝ} (hb : b ≠ 0) : D (-((a-b)/b)) = -D (a/b) := by
  have h : -((a-b)/b) = 1-a/b := by field_simp <;> ring
  rw [h, hd.2.2.2.1]

private lemma sp_neg_div_sub {K : Type} [Field K] {D : ℝ → K}
    (hd : Five D) {a b : ℝ} (hb : b ≠ 0) : D (-(b/(a-b))) = D (a/b) := by
  have h : -(b/(a-b)) = (1-a/b)⁻¹ := by
    rw [one_sub_div hb, inv_div, ← neg_sub a b, div_neg]
  rw [h, hd.2.2.1, hd.2.2.2.1, neg_neg]

private lemma sp_five_numeric {K : Type} [Field K] {D : ℝ → K}
    (hd : Five D) {i j k l m n : ℤ} {a b d e u v : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd' : d ≠ 0) (he : e ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hab : spSub i j m a b u) (hde : spSub k l n d e v) :
    spTerm D i j a b - spTerm D k l d e +
      spTerm D (k+j) (l+i) (d*b) (e*a) -
      spTerm D (k+m) (n+i) (d*u) (v*a) +
      spTerm D (l+m) (n+j) (e*u) (v*b) = 0 := by
  rcases hab with ⟨hij, rfl, rfl⟩ | ⟨hji, rfl, rfl⟩ |
    ⟨rfl, hm, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hde with ⟨hkl, rfl, rfl⟩ | ⟨hlk, rfl, rfl⟩ |
    ⟨rfl, hn, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [spTerm, ite_true]
    try split_ifs <;> try omega <;> try contradiction
  all_goals
    try simp only [zero_sub, sub_zero, zero_add, add_zero, hd.1, hd.2.1,
      mul_neg, neg_mul, neg_div_neg_eq, neg_div, div_neg, neg_neg, mul_div_mul_right _ _ hb,
      mul_div_mul_right _ _ ha, mul_div_mul_left _ _ he,
      mul_div_mul_left _ _ hd', div_self hb, div_self he, div_self ha, div_self hd']
  all_goals try (exact sp_five_regular hd ha hb hd' he hu hv)
  all_goals try (solve | ring)
  all_goals try (exact sp_inv_pair hd _ _)
  all_goals try (simp only [sp_div_sub hd hd' he, sp_ratio_sub hd ha,
    sp_neg_ratio_sub hd hb, sp_neg_div_sub hd he, sub_self, neg_add_cancel,
    add_neg_cancel, sub_neg_eq_add])

private structure SpFrame where
  rank : RP → ℤ
  lc : RP → ℝ
  cf : RP → ℤ → ℝ
  cf_sub : ∀ (a b : RP) (n : ℤ), cf (a-b) n = cf a n - cf b n
  cf_at : ∀ a, cf a (rank a) = lc a
  cf_above : ∀ a n, rank a < n → cf a n = 0
  lc_ne : ∀ a, a ≠ 0 → lc a ≠ 0
  rank_mul : ∀ a b, a ≠ 0 → b ≠ 0 → rank (a*b) = rank a + rank b
  lc_mul : ∀ a b, lc (a*b) = lc a * lc b
  rank_C : ∀ x : ℝ, rank (C x) = 0
  lc_C : ∀ x : ℝ, lc (C x) = x

private lemma SpFrame.sub_data (v : SpFrame) (a b : RP)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a-b ≠ 0) :
    spSub (v.rank a) (v.rank b) (v.rank (a-b)) (v.lc a) (v.lc b) (v.lc (a-b)) := by
  have hbound : v.rank (a-b) ≤ max (v.rank a) (v.rank b) := by
    by_contra! h
    have h₁ := v.cf_above a (v.rank (a-b)) (lt_of_le_of_lt (le_max_left _ _) h)
    have h₂ := v.cf_above b (v.rank (a-b)) (lt_of_le_of_lt (le_max_right _ _) h)
    have h₃ := v.cf_sub a b (v.rank (a-b))
    rw [v.cf_at, h₁, h₂, sub_self] at h₃
    exact v.lc_ne _ hab h₃
  rcases lt_trichotomy (v.rank a) (v.rank b) with h | h | h
  · have hc : v.cf (a-b) (v.rank b) = -v.lc b := by
      rw [v.cf_sub, v.cf_above a _ h, v.cf_at, zero_sub]
    have he : v.rank (a-b) = v.rank b := by
      apply le_antisymm
      · simpa [max_eq_right h.le] using hbound
      · by_contra! hn
        rw [v.cf_above _ _ hn] at hc
        exact v.lc_ne b hb (neg_eq_zero.mp hc.symm)
    exact Or.inl ⟨h, he, by rw [← v.cf_at, he, hc]⟩
  · have hbnd : v.rank (a-b) ≤ v.rank a := by simpa [h] using hbound
    rcases lt_or_eq_of_le hbnd with hn | hn
    · refine Or.inr (Or.inr (Or.inl ⟨h, hn, ?_⟩))
      have hc := v.cf_sub a b (v.rank a)
      rw [v.cf_above _ _ hn, v.cf_at, h, v.cf_at] at hc
      exact sub_eq_zero.mp hc.symm
    · refine Or.inr (Or.inr (Or.inr ⟨h, hn, ?_⟩))
      rw [← v.cf_at, hn, v.cf_sub, v.cf_at, h, v.cf_at]
  · have hc : v.cf (a-b) (v.rank a) = v.lc a := by
      rw [v.cf_sub, v.cf_at, v.cf_above b _ h, sub_zero]
    have he : v.rank (a-b) = v.rank a := by
      apply le_antisymm
      · simpa [max_eq_left h.le] using hbound
      · by_contra! hn
        rw [v.cf_above _ _ hn] at hc
        exact v.lc_ne a ha hc.symm
    exact Or.inr (Or.inl ⟨h, he, by rw [← v.cf_at, he, hc]⟩)

private def spHigh : SpFrame where
  rank p := p.natDegree
  lc p := p.leadingCoeff
  cf p n := if 0 ≤ n then p.coeff n.toNat else 0
  cf_sub a b n := by split_ifs <;> simp [coeff_sub]
  cf_at a := by simp only [Int.natCast_nonneg, if_true, Int.toNat_natCast, coeff_natDegree]
  cf_above a n hn := by
    have hn0 : 0 ≤ n := by omega
    simp only [if_pos hn0]
    apply coeff_eq_zero_of_natDegree_lt
    omega
  lc_ne a ha := leadingCoeff_ne_zero.mpr ha
  rank_mul a b ha hb := by simp [natDegree_mul ha hb]
  lc_mul a b := leadingCoeff_mul a b
  rank_C x := by simp
  lc_C x := by simp

private def spLow : SpFrame where
  rank p := -(p.natTrailingDegree : ℤ)
  lc p := p.trailingCoeff
  cf p n := if n ≤ 0 then p.coeff (-n).toNat else 0
  cf_sub a b n := by split_ifs <;> simp [coeff_sub]
  cf_at a := by simp [trailingCoeff]
  cf_above a n hn := by
    split_ifs with hn0
    · apply coeff_eq_zero_of_lt_natTrailingDegree
      omega
    · rfl
  lc_ne a ha := trailingCoeff_nonzero_iff_nonzero.mpr ha
  rank_mul a b ha hb := by simp only [natTrailingDegree_mul ha hb, Nat.cast_add]; omega
  lc_mul a b := trailingCoeff_mul a b
  rank_C x := by simp
  lc_C x := by simp [trailingCoeff]

private def SpFrame.shift (v : SpFrame) (s : ℝ) : SpFrame where
  rank a := v.rank (taylor s a)
  lc a := v.lc (taylor s a)
  cf a n := v.cf (taylor s a) n
  cf_sub a b n := by rw [map_sub, v.cf_sub]
  cf_at a := v.cf_at _
  cf_above a n h := v.cf_above _ _ h
  lc_ne a ha := v.lc_ne _ ((taylor_eq_zero s a).not.mpr ha)
  rank_mul a b ha hb := by
    rw [taylor_mul, v.rank_mul _ _ ((taylor_eq_zero s a).not.mpr ha)
      ((taylor_eq_zero s b).not.mpr hb)]
  lc_mul a b := by rw [taylor_mul, v.lc_mul]
  rank_C x := by rw [taylor_C, v.rank_C]
  lc_C x := by rw [taylor_C, v.lc_C]

private def SpFrame.value {K : Type} [Field K] (v : SpFrame) (D : ℝ → K)
    (a b : RP) : K :=
  if a = 0 ∨ b = 0 then 0 else spTerm D (v.rank a) (v.rank b) (v.lc a) (v.lc b)

private lemma SpFrame.value_nonzero {K : Type} [Field K] (v : SpFrame)
    (D : ℝ → K) {a b : RP} (ha : a ≠ 0) (hb : b ≠ 0) :
    v.value D a b = spTerm D (v.rank a) (v.rank b) (v.lc a) (v.lc b) := by
  simp [SpFrame.value, ha, hb]

private lemma SpFrame.value_zero_left {K : Type} [Field K] (v : SpFrame)
    (D : ℝ → K) (b : RP) : v.value D 0 b = 0 := by simp [SpFrame.value]

private lemma SpFrame.value_zero_right {K : Type} [Field K] (v : SpFrame)
    (D : ℝ → K) (a : RP) : v.value D a 0 = 0 := by simp [SpFrame.value]

private lemma SpFrame.value_self {K : Type} [Field K] (v : SpFrame)
    {D : ℝ → K} (hd : Five D) (a : RP) : v.value D a a = 0 := by
  by_cases ha : a = 0
  · simp [ha, v.value_zero_left]
  · simp [v.value_nonzero D ha ha, spTerm, div_self (v.lc_ne a ha), hd.2.1]

private lemma SpFrame.value_const {K : Type} [Field K] (v : SpFrame)
    {D : ℝ → K} (hd : Five D) (a b : ℝ) : v.value D (C a) (C b) = D (a/b) := by
  by_cases ha : a = 0
  · simp [ha, v.value_zero_left, hd.1]
  by_cases hb : b = 0
  · simp [hb, v.value_zero_right, hd.1]
  rw [v.value_nonzero D (C_ne_zero.mpr ha) (C_ne_zero.mpr hb)]
  simp [spTerm, v.rank_C, v.lc_C]

private lemma SpFrame.value_scale {K : Type} [Field K] (v : SpFrame)
    {D : ℝ → K} (a b c : RP) (hc : c ≠ 0) :
    v.value D (a*c) (b*c) = v.value D a b := by
  by_cases ha : a = 0
  · simp [ha, v.value_zero_left]
  by_cases hb : b = 0
  · simp [hb, v.value_zero_right]
  simp only [v.value_nonzero D ha hb,
    v.value_nonzero D (mul_ne_zero ha hc) (mul_ne_zero hb hc),
    v.rank_mul _ _ ha hc, v.rank_mul _ _ hb hc, v.lc_mul, spTerm,
    add_left_inj, mul_div_mul_right _ _ (v.lc_ne _ hc)]

private lemma SpFrame.value_inv {K : Type} [Field K] (v : SpFrame)
    {D : ℝ → K} (hd : Five D) (a b : RP) : v.value D a b = -v.value D b a := by
  by_cases ha : a = 0
  · simp [ha, v.value_zero_left, v.value_zero_right]
  by_cases hb : b = 0
  · simp [hb, v.value_zero_left, v.value_zero_right]
  rw [v.value_nonzero D ha hb, v.value_nonzero D hb ha]
  by_cases h : v.rank a = v.rank b
  · simp only [spTerm, if_pos h, if_pos h.symm]
    rw [← hd.2.2.1, inv_div]
  · simp [spTerm, h, Ne.symm h]

private lemma SpFrame.value_sub {K : Type} [Field K] (v : SpFrame)
    {D : ℝ → K} (hd : Five D) (a b : RP) : v.value D (b-a) b = -v.value D a b := by
  by_cases ha : a = 0
  · simp [ha, v.value_self hd, v.value_zero_left]
  by_cases hb : b = 0
  · simp [hb, v.value_zero_right]
  by_cases hab : b = a
  · simp [hab, v.value_self hd, v.value_zero_left]
  rw [v.value_nonzero D (sub_ne_zero.mpr hab) hb, v.value_nonzero D ha hb]
  have h := v.sub_data b a hb ha (sub_ne_zero.mpr hab)
  rcases h with ⟨h, hr, hc⟩ | ⟨h, hr, hc⟩ | ⟨h, hr, hc⟩ | ⟨h, hr, hc⟩
  · simp [spTerm, hr, ne_of_lt h, ne_of_gt h]
  · simp [spTerm, hr, hc, ne_of_lt h, ne_of_gt h,
      div_self (v.lc_ne b hb), hd.2.1]
  · have hh : v.rank (b-a) ≠ v.rank a := by omega
    simp [spTerm, h, hh, hc, div_self (v.lc_ne a ha), hd.2.1]
  · simp only [spTerm, hr, if_pos rfl, if_pos h.symm, hc]
    rw [sub_div, div_self (v.lc_ne b hb), hd.2.2.2.1]
    simp

private lemma SpFrame.value_five {K : Type} [Field K] (v : SpFrame)
    {D : ℝ → K} (hd : Five D) (a b d e : RP)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd' : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hde : d ≠ e) :
    v.value D a b - v.value D d e + v.value D (d*b) (e*a) -
      v.value D (d*(a-b)) ((d-e)*a) + v.value D (e*(a-b)) ((d-e)*b) = 0 := by
  have hu := sub_ne_zero.mpr hab
  have hv := sub_ne_zero.mpr hde
  simp only [v.value_nonzero D ha hb, v.value_nonzero D hd' he,
    v.value_nonzero D (mul_ne_zero hd' hb) (mul_ne_zero he ha),
    v.value_nonzero D (mul_ne_zero hd' hu) (mul_ne_zero hv ha),
    v.value_nonzero D (mul_ne_zero he hu) (mul_ne_zero hv hb),
    v.rank_mul _ _ hd' hb, v.rank_mul _ _ he ha,
    v.rank_mul _ _ hd' hu, v.rank_mul _ _ hv ha,
    v.rank_mul _ _ he hu, v.rank_mul _ _ hv hb, v.lc_mul]
  exact sp_five_numeric hd (v.lc_ne a ha) (v.lc_ne b hb) (v.lc_ne d hd')
    (v.lc_ne e he) (v.lc_ne _ hu) (v.lc_ne _ hv)
    (v.sub_data a b ha hb hu) (v.sub_data d e hd' he hv)

private lemma SpFrame.law_difference {K : Type} [Field K] (v w : SpFrame)
    {D : ℝ → K} (hd : Five D) : Law (fun a b => v.value D a b - w.value D a b) where
  self a := by rw [v.value_self hd, w.value_self hd, sub_self]
  const a b := by rw [v.value_const hd, w.value_const hd, sub_self]
  scale a b c hc := by rw [v.value_scale a b c hc, w.value_scale a b c hc]
  inv a b := by rw [v.value_inv hd a b, w.value_inv hd a b]; abel
  sub a b := by rw [v.value_sub hd a b, w.value_sub hd a b]; abel
  five a b d e ha hb hd' he hab hde := by
    have h₁ := v.value_five hd a b d e ha hb hd' he hab hde
    have h₂ := w.value_five hd a b d e ha hb hd' he hab hde
    linear_combination h₁ - h₂

private lemma SpFrame.shift_value {K : Type} [Field K] (v : SpFrame) (s : ℝ)
    (D : ℝ → K) (a b : RP) :
    (v.shift s).value D a b = v.value D (taylor s a) (taylor s b) := by
  simp only [SpFrame.value, SpFrame.shift, taylor_eq_zero]

private lemma spLow_value {K : Type} [Field K] {D : ℝ → K} (hd : Five D)
    (a b : RP) (hb : b.coeff 0 ≠ 0) :
    spLow.value D a b = D (a.coeff 0 / b.coeff 0) := by
  have hb0 : b ≠ 0 := by intro h; simpa [h] using hb
  have hbn : b.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hb)
  have hbc : b.trailingCoeff = b.coeff 0 := trailingCoeff_eq_coeff_zero hb
  by_cases ha0 : a = 0
  · simp [ha0, SpFrame.value_zero_left, hd.1]
  rw [SpFrame.value_nonzero _ _ ha0 hb0]
  change (if -(a.natTrailingDegree : ℤ) = -(b.natTrailingDegree : ℤ)
    then D (a.trailingCoeff / b.trailingCoeff) else 0) = _
  by_cases ha : a.coeff 0 = 0
  · have han : a.natTrailingDegree ≠ 0 := natTrailingDegree_ne_zero.mpr ⟨ha0, ha⟩
    have hh : -(a.natTrailingDegree : ℤ) ≠ -(b.natTrailingDegree : ℤ) := by
      rw [hbn]; omega
    simp [hh, ha, hd.1]
  · have han := natTrailingDegree_eq_zero.mpr (Or.inr ha)
    simp [han, hbn, hbc, trailingCoeff_eq_coeff_zero ha]

private lemma spHigh_value {K : Type} [Field K] {D : ℝ → K} (hd : Five D)
    (a b : RP) (n : ℕ) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hbc : b.coeff n ≠ 0) : spHigh.value D a b = D (a.coeff n / b.coeff n) := by
  have hb0 : b ≠ 0 := by intro h; simpa [h] using hbc
  have hbn : b.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero hb hbc
  have hbl : b.leadingCoeff = b.coeff n := by rw [leadingCoeff, hbn]
  by_cases ha0 : a = 0
  · simp [ha0, SpFrame.value_zero_left, hd.1]
  rw [SpFrame.value_nonzero _ _ ha0 hb0]
  change (if (a.natDegree : ℤ) = (b.natDegree : ℤ)
    then D (a.leadingCoeff / b.leadingCoeff) else 0) = _
  by_cases hac : a.coeff n = 0
  · have han : a.natDegree ≠ n := by
      intro h
      exact (leadingCoeff_ne_zero.mpr ha0) (by simpa [leadingCoeff, h] using hac)
    have hh : (a.natDegree : ℤ) ≠ (b.natDegree : ℤ) := by rw [hbn]; exact_mod_cast han
    simp [hh, hac, hd.1]
  · have han := natDegree_eq_of_le_of_coeff_ne_zero ha hac
    have hal : a.leadingCoeff = a.coeff n := by rw [leadingCoeff, han]
    simp [han, hbn, hal, hbl]

private def spAt (s : OnePoint ℝ) : SpFrame :=
  Option.elim (show Option ℝ from s) spHigh (fun x => spLow.shift x)

private lemma spAt_eval {K : Type} [Field K] {D : ℝ → K} (hd : Five D)
    (s : ℝ) (a b : RP) (hb : b.eval s ≠ 0) :
    (spAt (s : OnePoint ℝ)).value D a b = D (a.eval s / b.eval s) := by
  change (spLow.shift s).value D a b = _
  rw [SpFrame.shift_value]
  simpa only [taylor_coeff_zero] using
    spLow_value hd (taylor s a) (taylor s b) (by simpa using hb)

private lemma spAt_eval_either {K : Type} [Field K] {D : ℝ → K} (hd : Five D)
    (s : ℝ) (a b : RP) (h : a.eval s ≠ 0 ∨ b.eval s ≠ 0) :
    (spAt (s : OnePoint ℝ)).value D a b = D (a.eval s / b.eval s) := by
  rcases h with h | h
  · rw [SpFrame.value_inv _ hd a b, spAt_eval hd s b a h,
      ← hd.2.2.1, inv_div]
  · exact spAt_eval hd s a b h

private lemma spHigh_value_either {K : Type} [Field K] {D : ℝ → K} (hd : Five D)
    (a b : RP) (n : ℕ) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (h : a.coeff n ≠ 0 ∨ b.coeff n ≠ 0) :
    spHigh.value D a b = D (a.coeff n / b.coeff n) := by
  rcases h with h | h
  · rw [SpFrame.value_inv _ hd a b, spHigh_value hd b a n hb ha h,
      ← hd.2.2.1, inv_div]
  · exact spHigh_value hd a b n ha hb h

theorem specialize {K : Type} [Field K] {D : ℝ → K} (hd : Five D) :
 ∃ F : OnePoint ℝ → RP → RP → K,
 (∀ (s t : OnePoint ℝ), Law (fun (a b : RP) => F s a b - F t a b)) ∧
 (∀ (s : ℝ) (a b : RP), b.eval s ≠ 0 →
    F (s : OnePoint ℝ) a b = D (a.eval s / b.eval s)) ∧
 (∀ (s : OnePoint ℝ) (a b c d : RP), a.natDegree ≤ 1 → b.natDegree ≤ 1 →
    c.natDegree ≤ 1 → d.natDegree ≤ 1 →
    form s a * form s b ≠ 0 ∨ form s c * form s d ≠ 0 →
    F s (a*b) (c*d) = D (form s a * form s b / (form s c * form s d))) := by
  refine ⟨fun s a b => (spAt s).value D a b,
    fun s t => SpFrame.law_difference (spAt s) (spAt t) hd,
    fun s a b hb => spAt_eval hd s a b hb, ?_⟩
  intro s a b c d ha hb hc hd' h
  cases s with
  | infty =>
    change spHigh.value D (a*b) (c*d) = D (a.coeff 1 * b.coeff 1 / (c.coeff 1 * d.coeff 1))
    change a.coeff 1 * b.coeff 1 ≠ 0 ∨ c.coeff 1 * d.coeff 1 ≠ 0 at h
    have hab : (a*b).natDegree ≤ 2 := le_trans natDegree_mul_le (by omega)
    have hcd : (c*d).natDegree ≤ 2 := le_trans natDegree_mul_le (by omega)
    have habc : (a*b).coeff 2 = a.coeff 1 * b.coeff 1 :=
      coeff_mul_add_eq_of_natDegree_le ha hb
    have hcdc : (c*d).coeff 2 = c.coeff 1 * d.coeff 1 :=
      coeff_mul_add_eq_of_natDegree_le hc hd'
    simpa only [habc, hcdc] using
      spHigh_value_either hd (a*b) (c*d) 2 hab hcd (by simpa only [habc, hcdc] using h)
  | coe s =>
    change a.eval s * b.eval s ≠ 0 ∨ c.eval s * d.eval s ≠ 0 at h
    change (spAt (s : OnePoint ℝ)).value D (a*b) (c*d) =
      D (a.eval s * b.eval s / (c.eval s * d.eval s))
    simpa only [eval_mul] using
      spAt_eval_either hd s (a*b) (c*d) (by simpa only [eval_mul] using h)

end
end Mo317

namespace Mo317
open Polynomial

private theorem high_quadratic_factor (p : RP) (hp : p ≠ 0) (hd : 2 ≤ p.natDegree) :
    ∃ A Q : RP, A ≠ 0 ∧ Q ≠ 0 ∧ p = A * Q ∧ A.natDegree = 2 := by
  let f := p * C p.leadingCoeff⁻¹
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hf : f.IsMonicOfDegree (p.natDegree - 2 + 2) := by
    refine ⟨?_, monic_mul_leadingCoeff_inv hp⟩
    dsimp [f]
    rw [natDegree_mul_C (inv_ne_zero hl)]
    omega
  obtain ⟨A, Q, hA, hQ, he⟩ := hf.eq_isMonicOfDegree_two_mul_isMonicOfDegree
  have he' : p = A * (Q * C p.leadingCoeff) := by
    calc
      p = f * C p.leadingCoeff := by dsimp [f]; simp [mul_assoc, ← C_mul, hl]
      _ = A * (Q * C p.leadingCoeff) := by rw [he, mul_assoc]
  refine ⟨A, Q * C p.leadingCoeff, hA.monic.ne_zero, ?_, he', hA.natDegree_eq⟩
  exact right_ne_zero_of_mul (he' ▸ hp)

private theorem high_factor (p : RP) (hp : p ≠ 0) (n : ℕ) (hn : 3 ≤ n)
    (hd : p.natDegree ≤ n) :
    ∃ A Q : RP, A ≠ 0 ∧ Q ≠ 0 ∧ p = A * Q ∧
      A.natDegree ≤ (if n = 3 then 1 else 2) ∧
      Q.natDegree ≤ n - (if n = 3 then 1 else 2) ∧
      (p.natDegree = n → A.natDegree = (if n = 3 then 1 else 2)) := by
  by_cases hn3 : n = 3
  · subst n
    simp only [ite_true]
    by_cases hd3 : p.natDegree = 3
    · obtain ⟨A, Q, hA, hQ, he, hdeg⟩ := high_quadratic_factor p hp (by omega)
      have hQdeg : Q.natDegree = 1 := by
        have := natDegree_mul hA hQ
        rw [← he, hd3, hdeg] at this
        omega
      exact ⟨Q, A, hQ, hA, he.trans (mul_comm _ _), by omega, by omega, fun _ => hQdeg⟩
    · refine ⟨1, p, one_ne_zero, hp, by simp, by simp, ?_, ?_⟩
      · omega
      · exact fun he => (hd3 he).elim
  · simp only [if_neg hn3]
    by_cases hd2 : 2 ≤ p.natDegree
    · obtain ⟨A, Q, hA, hQ, he, hdeg⟩ := high_quadratic_factor p hp hd2
      have hQdeg := natDegree_mul hA hQ
      rw [← he, hdeg] at hQdeg
      exact ⟨A, Q, hA, hQ, he, by omega, by omega, fun _ => hdeg⟩
    · refine ⟨1, p, one_ne_zero, hp, by simp, by simp, ?_, ?_⟩
      · omega
      · intro he
        omega

private theorem high_small_multiples {A B D E : RP} {m : ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hc : IsCoprime A B)
    (hD : D.natDegree < m) (hE : E.natDegree < m)
    (hf : m ≤ max A.natDegree B.natDegree) (he : A * D = B * E) :
    D = 0 ∧ E = 0 := by
  by_cases hD0 : D = 0
  · refine ⟨hD0, ?_⟩
    have : B * E = 0 := by rw [← he, hD0, mul_zero]
    exact (mul_eq_zero.mp this).resolve_left hB
  have hE0 : E ≠ 0 := by
    intro hE0
    have : A * D = 0 := by rw [he, hE0, mul_zero]
    exact (mul_ne_zero hA hD0) this
  have hBD : B ∣ D := hc.symm.dvd_of_dvd_mul_left ⟨E, he⟩
  have hAE : A ∣ E := hc.dvd_of_dvd_mul_left ⟨D, he.symm⟩
  have := natDegree_le_of_dvd hBD hD0
  have := natDegree_le_of_dvd hAE hE0
  omega

private theorem high_lt_of_mem {m : ℕ} (hm : 0 < m) (p : degreeLT ℝ m) :
    (p : RP).natDegree < m := by
  by_cases hp : (p : RP) = 0
  · simpa [hp] using hm
  · exact (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)

private theorem high_mem_of_lt {m : ℕ} {p : RP} (hp : p.natDegree < m) :
    p ∈ degreeLT ℝ m := by
  apply mem_degreeLT.mpr
  exact (degree_le_natDegree).trans_lt (by exact_mod_cast hp)

/- 将 a、b、a-b 各取一个齐次次数 m 的因子 A、B、C。
在次数小于 m 的多项式中解 AD - BE = CJ，未知数个数 3m 大于方程数 2m。 -/
private theorem high_syzygy {A B C : RP} {m : ℕ} (hm : 0 < m)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hdA : A.natDegree ≤ m) (hdB : B.natDegree ≤ m) (hdC : C.natDegree ≤ m)
    (hAB : IsCoprime A B) (hAC : IsCoprime A C) (hBC : IsCoprime B C)
    (hfAB : m ≤ max A.natDegree B.natDegree)
    (hfAC : m ≤ max A.natDegree C.natDegree)
    (hfBC : m ≤ max B.natDegree C.natDegree) :
    ∃ D E J : RP, D ≠ 0 ∧ E ≠ 0 ∧ J ≠ 0 ∧
      D.natDegree < m ∧ E.natDegree < m ∧ J.natDegree < m ∧
      A * D - B * E = C * J := by
  let T := degreeLT ℝ m × degreeLT ℝ m × degreeLT ℝ m
  have hmul (P : RP) (hP : P.natDegree ≤ m) (Q : degreeLT ℝ m) :
      (P * (Q : RP)).natDegree < 2 * m := by
    have := natDegree_mul_le (p := P) (q := (Q : RP))
    have := high_lt_of_mem hm Q
    omega
  let L : T →ₗ[ℝ] degreeLT ℝ (2 * m) := {
    toFun := fun x => ⟨A * (x.1 : RP) - B * (x.2.1 : RP) - C * (x.2.2 : RP), by
      apply high_mem_of_lt
      exact (natDegree_sub_le _ _).trans_lt (max_lt
        ((natDegree_sub_le _ _).trans_lt (max_lt (hmul A hdA _) (hmul B hdB _)))
        (hmul C hdC _))⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      change A * ((x.1 : RP) + (y.1 : RP)) -
        B * ((x.2.1 : RP) + (y.2.1 : RP)) - C * ((x.2.2 : RP) + (y.2.2 : RP)) =
        (A * (x.1 : RP) - B * (x.2.1 : RP) - C * (x.2.2 : RP)) +
        (A * (y.1 : RP) - B * (y.2.1 : RP) - C * (y.2.2 : RP))
      ring
    map_smul' := by
      intro r x
      apply Subtype.ext
      change A * (r • (x.1 : RP)) - B * (r • (x.2.1 : RP)) - C * (r • (x.2.2 : RP)) =
        r • (A * (x.1 : RP) - B * (x.2.1 : RP) - C * (x.2.2 : RP))
      simp only [smul_sub, mul_smul_comm] }
  have hdim (k : ℕ) : Module.finrank ℝ (degreeLT ℝ k) = k := by
    rw [(degreeLTEquiv ℝ k).finrank_eq]
    simp
  have hni : ¬ Function.Injective L := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    dsimp [T] at hh
    simp only [Module.finrank_prod, hdim] at hh
    omega
  have hex : ∃ x : T, L x = 0 ∧ x ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hni
    intro x y he
    have hz : L (x-y) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (hh _ hz)
  obtain ⟨x, hx, hx0⟩ := hex
  have hrel : A * (x.1 : RP) - B * (x.2.1 : RP) = C * (x.2.2 : RP) := by
    have hh := congrArg (fun p : degreeLT ℝ (2*m) => (p : RP)) hx
    exact sub_eq_zero.mp hh
  have hnz : ¬ ((x.1 : RP) = 0 ∧ (x.2.1 : RP) = 0 ∧ (x.2.2 : RP) = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hx0
    apply Prod.ext
    · exact Subtype.ext h1
    · exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)
  have hdD := high_lt_of_mem hm x.1
  have hdE := high_lt_of_mem hm x.2.1
  have hdJ := high_lt_of_mem hm x.2.2
  refine ⟨x.1, x.2.1, x.2.2, ?_, ?_, ?_, hdD, hdE, hdJ, hrel⟩
  · intro hz
    have he : B * (x.2.1 : RP) = C * (-(x.2.2 : RP)) := by
      rw [hz, mul_zero, zero_sub] at hrel
      linear_combination -hrel
    have hh := high_small_multiples hB hC hBC hdE (by simpa using hdJ) hfBC he
    exact hnz ⟨hz, hh.1, neg_eq_zero.mp hh.2⟩
  · intro hz
    have he : A * (x.1 : RP) = C * (x.2.2 : RP) := by simpa [hz] using hrel
    have hh := high_small_multiples hA hC hAC hdD hdJ hfAC he
    exact hnz ⟨hh.1, hz, hh.2⟩
  · intro hz
    have he : A * (x.1 : RP) = B * (x.2.1 : RP) := by
      apply sub_eq_zero.mp
      simpa [hz] using hrel
    have hh := high_small_multiples hA hB hAB hdD hdE hfAB he
    exact hnz ⟨hh.1, hh.2, hz⟩

end Mo317

namespace Mo317
open Polynomial

/- 比较 a/b 与 AD/(BE) 的五项关系。其余三项分别约去 AB、AC、BC，
使分子分母的最大次数严格下降。 -/
private theorem high_step {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) {n : ℕ} (hn : 3 ≤ n)
    (small : ∀ p q : RP, p ≠ 0 → q ≠ 0 → p.natDegree < n → q.natDegree < n → F p q = 0)
    (a b : RP) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) (hmax : max a.natDegree b.natDegree = n) : F a b = 0 := by
  by_cases heq : a = b
  · subst b
    exact h.self a
  let c := a-b
  have hc : c ≠ 0 := sub_ne_zero.mpr heq
  have hda : a.natDegree ≤ n := by omega
  have hdb : b.natDegree ≤ n := by omega
  have hdc : c.natDegree ≤ n := (natDegree_sub_le a b).trans (le_of_eq hmax)
  have hac : IsCoprime a c := by
    dsimp [c]
    simpa only [mul_one] using (IsCoprime.mul_sub_left_right_iff (x := a) (y := b) (z := 1)).mpr hab
  have hbc : IsCoprime b c := by
    dsimp [c]
    simpa only [mul_one] using (IsCoprime.sub_mul_left_right_iff (x := b) (y := a) (z := 1)).mpr hab.symm
  let m := if n = 3 then 1 else 2
  have hm : 0 < m := by dsimp [m]; split_ifs <;> omega
  have hmn : m ≤ n := by dsimp [m]; split_ifs <;> omega
  have hmn2 : 2*m ≤ n := by dsimp [m]; split_ifs <;> omega
  obtain ⟨A, P, hA, hP, haP, hdA, hdP, hfullA⟩ := high_factor a ha n hn hda
  obtain ⟨B, Q, hB, hQ, hbQ, hdB, hdQ, hfullB⟩ := high_factor b hb n hn hdb
  obtain ⟨C, R, hC, hR, hcR, hdC, hdR, hfullC⟩ := high_factor c hc n hn hdc
  change A.natDegree ≤ m at hdA
  change B.natDegree ≤ m at hdB
  change C.natDegree ≤ m at hdC
  change P.natDegree ≤ n-m at hdP
  change Q.natDegree ≤ n-m at hdQ
  change R.natDegree ≤ n-m at hdR
  have hAB : IsCoprime A B := IsCoprime.mono ⟨P, haP⟩ ⟨Q, hbQ⟩ hab
  have hAC : IsCoprime A C := IsCoprime.mono ⟨P, haP⟩ ⟨R, hcR⟩ hac
  have hBC : IsCoprime B C := IsCoprime.mono ⟨Q, hbQ⟩ ⟨R, hcR⟩ hbc
  have hmaxac : max a.natDegree c.natDegree = n := by
    have hh := natDegree_sub_le a c
    have he : a-c = b := by dsimp [c]; ring
    rw [he] at hh
    omega
  have hmaxbc : max b.natDegree c.natDegree = n := by
    have hh := natDegree_add_le b c
    have he : b+c = a := by dsimp [c]; ring
    rw [he] at hh
    omega
  have hfull {p q K L : RP} (hdp : p.natDegree ≤ n) (hdq : q.natDegree ≤ n)
      (hh : max p.natDegree q.natDegree = n)
      (hp : p.natDegree = n → K.natDegree = m)
      (hq : q.natDegree = n → L.natDegree = m) : m ≤ max K.natDegree L.natDegree := by
    have : p.natDegree = n ∨ q.natDegree = n := by omega
    rcases this with ht | ht
    · rw [hp ht]; exact le_max_left _ _
    · rw [hq ht]; exact le_max_right _ _
  obtain ⟨D, E, J, hD, hE, hJ, hdD, hdE, hdJ, hrel⟩ := high_syzygy hm hA hB hC
    hdA hdB hdC hAB hAC hBC
    (hfull hda hdb hmax hfullA hfullB)
    (hfull hda hdc hmaxac hfullA hfullC)
    (hfull hdb hdc hmaxbc hfullB hfullC)
  have hprod (p q : RP) (hp : p.natDegree ≤ n-m) (hq : q.natDegree < m) :
      (p*q).natDegree < n := by
    have := natDegree_mul_le (p := p) (q := q)
    omega
  have hsmallprod (p q : RP) (hp : p.natDegree ≤ m) (hq : q.natDegree < m) :
      (p*q).natDegree < n := by
    have := natDegree_mul_le (p := p) (q := q)
    omega
  have hz0 : F (A*D) (B*E) = 0 := small _ _ (mul_ne_zero hA hD) (mul_ne_zero hB hE)
    (hsmallprod A D hdA hdD) (hsmallprod B E hdB hdE)
  have hz1 : F ((A*D)*b) ((B*E)*a) = 0 := by
    have he1 : (A*D)*b = (Q*D)*(A*B) := by rw [hbQ]; ring
    have he2 : (B*E)*a = (P*E)*(A*B) := by rw [haP]; ring
    rw [he1, he2, h.scale _ _ _ (mul_ne_zero hA hB)]
    exact small _ _ (mul_ne_zero hQ hD) (mul_ne_zero hP hE)
      (hprod Q D hdQ hdD) (hprod P E hdP hdE)
  have hz2 : F ((A*D)*(a-b)) ((A*D-B*E)*a) = 0 := by
    have he1 : (A*D)*(a-b) = (R*D)*(A*C) := by change (A*D)*c = _; rw [hcR]; ring
    have he2 : (A*D-B*E)*a = (P*J)*(A*C) := by rw [hrel, haP]; ring
    rw [he1, he2, h.scale _ _ _ (mul_ne_zero hA hC)]
    exact small _ _ (mul_ne_zero hR hD) (mul_ne_zero hP hJ)
      (hprod R D hdR hdD) (hprod P J hdP hdJ)
  have hz3 : F ((B*E)*(a-b)) ((A*D-B*E)*b) = 0 := by
    have he1 : (B*E)*(a-b) = (R*E)*(B*C) := by change (B*E)*c = _; rw [hcR]; ring
    have he2 : (A*D-B*E)*b = (Q*J)*(B*C) := by rw [hrel, hbQ]; ring
    rw [he1, he2, h.scale _ _ _ (mul_ne_zero hB hC)]
    exact small _ _ (mul_ne_zero hR hE) (mul_ne_zero hQ hJ)
      (hprod R E hdR hdE) (hprod Q J hdQ hdJ)
  have hde : A*D ≠ B*E := by
    intro he
    have hh : C*J = 0 := by rw [← hrel, he, sub_self]
    exact mul_ne_zero hC hJ hh
  have hh := h.five a b (A*D) (B*E) ha hb (mul_ne_zero hA hD) (mul_ne_zero hB hE) heq hde
  simpa only [hz0, hz1, hz2, hz3, sub_zero, add_zero] using hh

theorem high {V : Type} [AddCommGroup V] {F : RP → RP → V} (h : Law F)
    (low : ∀ a b : RP, a ≠ 0 → b ≠ 0 → a.natDegree ≤ 2 → b.natDegree ≤ 2 → F a b = 0)
    (a b : RP) (ha : a ≠ 0) (hb : b ≠ 0) : F a b = 0 := by
  have H : ∀ n : ℕ, ∀ a b : RP, a ≠ 0 → b ≠ 0 →
      max a.natDegree b.natDegree ≤ n → F a b = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b ha hb hd
      by_cases hn : n ≤ 2
      · exact low a b ha hb (by omega) (by omega)
      have hn3 : 3 ≤ n := by omega
      let g := GCDMonoid.gcd a b
      let p := a / g
      let q := b / g
      have hg : g ≠ 0 := gcd_ne_zero_of_right hb
      have hp : p ≠ 0 := left_div_gcd_ne_zero ha
      have hq : q ≠ 0 := right_div_gcd_ne_zero hb
      have hpg : p*g = a := by
        simpa only [mul_comm] using (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left a b))
      have hqg : q*g = b := by
        simpa only [mul_comm] using (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right a b))
      have hpq : IsCoprime p q := isCoprime_div_gcd_div_gcd hb
      have hdp : p.natDegree ≤ a.natDegree := by
        rw [← hpg, natDegree_mul hp hg]
        omega
      have hdq : q.natDegree ≤ b.natDegree := by
        rw [← hqg, natDegree_mul hq hg]
        omega
      have hh : F a b = F p q := by rw [← hpg, ← hqg]; exact h.scale _ _ _ hg
      rw [hh]
      by_cases hlt : max p.natDegree q.natDegree < n
      · exact ih _ hlt p q hp hq le_rfl
      · apply high_step h hn3 ?_ p q hp hq hpq (by omega)
        intro u v hu hv hdu hdv
        exact ih (max u.natDegree v.natDegree) (by omega) u v hu hv le_rfl
  exact H (max a.natDegree b.natDegree) a b ha hb le_rfl

end Mo317

namespace Mo317
open Polynomial

private theorem pair_aux_mul_left {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (a b : RP) (ha : a ≠ 0) (hb : b ≠ 0) (c : RP) :
    B (a*b) c = B a c + B b c := by
  rw [h.inv (a*b) c, h.mul c a b ha hb, neg_add, ← h.inv a c, ← h.inv b c]

private theorem pair_aux_mul_right {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (b c : RP) (hb : b ≠ 0) (hc : c ≠ 0) (a : RP) :
    B a (b*c) = B a b + B a c := h.mul a b c hb hc

private theorem pair_aux_neg_right {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (a b : RP) : B a (-b) = B a b := by
  by_cases hb : b = 0
  · simp [hb]
  · have hn : (C (-1 : ℝ) : RP) ≠ 0 := by simp
    have he : -b = b * C (-1 : ℝ) := by simp
    rw [he, h.mul a b _ hb hn, h.const, add_zero]

private theorem pair_aux_neg_left {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (a b : RP) : B (-a) b = B a b := by
  rw [h.inv (-a) b, pair_aux_neg_right h, ← h.inv a b]

private theorem pair_aux_wself {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (a : RP) : wedge B a a = 0 := by
  simp only [wedge, sub_self, h.self]
  rw [h.inv a 0]
  abel

private theorem pair_aux_winv {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (a b : RP) :
    wedge B a b = -wedge B b a := by
  have he : b-a = -(a-b) := by ring
  simp only [wedge, he, pair_aux_neg_right h, pair_aux_neg_left h]
  rw [h.inv b (a-b), h.inv (a-b) a, h.inv a b]
  abel

private theorem pair_aux_wzero {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (b : RP) : wedge B 0 b = 0 := by
  simp only [wedge, zero_sub, pair_aux_neg_right h, pair_aux_neg_left h, h.self]
  rw [h.inv b 0]
  abel

private theorem pair_aux_wzero_right {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (a : RP) : wedge B a 0 = 0 := by
  rw [pair_aux_winv h, pair_aux_wzero h, neg_zero]

private theorem pair_aux_wscale {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) (a b d : RP) (hd : d ≠ 0) :
    wedge B (a*d) (b*d) = wedge B a b := by
  by_cases ha : a = 0
  · simp [ha, pair_aux_wzero h]
  by_cases hb : b = 0
  · simp [hb, pair_aux_wzero_right h]
  by_cases hab : a = b
  · simp [hab, pair_aux_wself h]
  have hs : a-b ≠ 0 := sub_ne_zero.mpr hab
  have he : a*d-b*d = (a-b)*d := by ring
  simp only [wedge, he,
    pair_aux_mul_left h a d ha hd, pair_aux_mul_left h b d hb hd,
    pair_aux_mul_left h (a-b) d hs hd,
    pair_aux_mul_right h a d ha hd, pair_aux_mul_right h b d hb hd,
    pair_aux_mul_right h (a-b) d hs hd, h.self]
  rw [h.inv d (a-b), h.inv d a, h.inv d b]
  abel

private theorem pair_aux_wlaw {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (h : Pairing B) : Law (wedge B) := by
  refine ⟨pair_aux_wself h, ?_, pair_aux_wscale h, pair_aux_winv h, ?_, ?_⟩
  · intro a b
    simp only [wedge, ← C_sub, h.const, add_zero]
  · intro a b
    have he : b-a-b = -a := by ring
    have he' : b-a = -(a-b) := by ring
    simp only [wedge, he]
    simp only [he', pair_aux_neg_right h, pair_aux_neg_left h]
    rw [h.inv (a-b) a, h.inv a b, h.inv b (a-b)]
    abel
  · intro a b d e ha hb hd he hab hde
    by_cases hk : d*b = e*a
    · have h₁ : d*(a-b) = (d-e)*a := by linear_combination -hk
      have h₂ : e*(a-b) = (d-e)*b := by linear_combination -hk
      have hw : wedge B a b = wedge B d e := by
        calc
          wedge B a b = wedge B (a*d) (b*d) := (pair_aux_wscale h a b d hd).symm
          _ = wedge B (d*a) (e*a) := by rw [mul_comm a d, mul_comm b d, hk]
          _ = wedge B d e := pair_aux_wscale h d e a ha
      rw [hk, h₁, h₂, pair_aux_wself h, pair_aux_wself h, pair_aux_wself h, hw]
      abel
    · have hab' : a-b ≠ 0 := sub_ne_zero.mpr hab
      have hde' : d-e ≠ 0 := sub_ne_zero.mpr hde
      have hk' : d*b-e*a ≠ 0 := sub_ne_zero.mpr hk
      have h₁ : d*(a-b)-(d-e)*a = -(d*b-e*a) := by ring
      have h₂ : e*(a-b)-(d-e)*b = -(d*b-e*a) := by ring
      simp only [wedge, h₁, h₂, pair_aux_neg_right h, pair_aux_neg_left h,
        pair_aux_mul_left h d b hd hb, pair_aux_mul_left h e a he ha,
        pair_aux_mul_left h d (a-b) hd hab', pair_aux_mul_left h (d-e) a hde' ha,
        pair_aux_mul_left h e (a-b) he hab', pair_aux_mul_left h (d-e) b hde' hb,
        pair_aux_mul_right h d b hd hb, pair_aux_mul_right h e a he ha,
        pair_aux_mul_right h d (a-b) hd hab', pair_aux_mul_right h (d-e) a hde' ha,
        pair_aux_mul_right h e (a-b) he hab', pair_aux_mul_right h (d-e) b hde' hb,
        h.self]
      simp only [h.inv b a, h.inv d a, h.inv e a, h.inv d b, h.inv e b,
        h.inv e d, h.inv (a-b) a, h.inv (a-b) b,
        h.inv (a-b) d, h.inv (a-b) e, h.inv (d-e) a,
        h.inv (d-e) b, h.inv (d-e) d, h.inv (d-e) e,
        h.inv (d*b-e*a) a, h.inv (d*b-e*a) b,
        h.inv (d*b-e*a) d, h.inv (d*b-e*a) e]
      abel

theorem subtractLaw {V : Type} [AddCommGroup V] {F B : RP → RP → V}
    (hf : Law F) (hb : Pairing B) : Law (fun a b => F a b - wedge B a b) := by
  have hw := pair_aux_wlaw hb
  constructor
  · intro a
    rw [hf.self, hw.self, sub_self]
  · intro a b
    rw [hf.const, hw.const, sub_self]
  · intro a b d hd
    rw [hf.scale a b d hd, hw.scale a b d hd]
  · intro a b
    rw [hf.inv a b, hw.inv a b]
    abel
  · intro a b
    rw [hf.sub a b, hw.sub a b]
    abel
  · intro a b d e ha hb hd he hab hde
    have h₁ := hf.five a b d e ha hb hd he hab hde
    have h₂ := hw.five a b d e ha hb hd he hab hde
    calc
      _ = (F a b - F d e + F (d*b) (e*a) - F (d*(a-b)) ((d-e)*a) +
          F (e*(a-b)) ((d-e)*b)) -
        (wedge B a b - wedge B d e + wedge B (d*b) (e*a) -
          wedge B (d*(a-b)) ((d-e)*a) + wedge B (e*(a-b)) ((d-e)*b)) := by abel
      _ = 0 := by rw [h₁, h₂, sub_self]

private def pair_aux_sum {V : Type} [AddCommGroup V]
    (f : RP → RP → V) (s t : Multiset RP) : V :=
  (s.map fun a => (t.map fun b => f a b).sum).sum

private theorem pair_aux_sum_cons_left {V : Type} [AddCommGroup V]
    (f : RP → RP → V) (a : RP) (s t : Multiset RP) :
    pair_aux_sum f (a ::ₘ s) t = (t.map (f a)).sum + pair_aux_sum f s t := by
  simp [pair_aux_sum]

private theorem pair_aux_sum_cons_right {V : Type} [AddCommGroup V]
    (f : RP → RP → V) (b : RP) (s t : Multiset RP) :
    pair_aux_sum f s (b ::ₘ t) = (s.map fun a => f a b).sum + pair_aux_sum f s t := by
  simp [pair_aux_sum, Multiset.sum_map_add]

private theorem pair_aux_sum_flip {V : Type} [AddCommGroup V]
    (f : RP → RP → V) (hi : ∀ a b, f a b = -f b a) (a : RP) (s : Multiset RP) :
    (s.map fun b => f b a).sum = -(s.map (f a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih => simp only [Multiset.map_cons, Multiset.sum_cons, hi b a, ih, neg_add]

private theorem pair_aux_sum_inv {V : Type} [AddCommGroup V]
    (f : RP → RP → V) (hi : ∀ a b, f a b = -f b a) (s t : Multiset RP) :
    pair_aux_sum f s t = -pair_aux_sum f t s := by
  induction s using Multiset.induction_on with
  | empty => simp [pair_aux_sum]
  | @cons a s ih =>
    rw [pair_aux_sum_cons_left, pair_aux_sum_cons_right, pair_aux_sum_flip f hi, ih]
    abel

private theorem pair_aux_sum_self {V : Type} [AddCommGroup V]
    (f : RP → RP → V) (hi : ∀ a b, f a b = -f b a) (hs : ∀ a, f a a = 0)
    (s : Multiset RP) : pair_aux_sum f s s = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [pair_aux_sum]
  | @cons a s ih =>
    rw [pair_aux_sum_cons_left, pair_aux_sum_cons_right]
    simp only [Multiset.map_cons, Multiset.sum_cons, hs, zero_add,
      pair_aux_sum_flip f hi, ih]
    abel

theorem makePair {V : Type} [AddCommGroup V] (f : RP → RP → V)
    (hi : ∀ a b, f a b = -f b a) (hs : ∀ a, f a a = 0) :
    ∃ B : RP → RP → V, Pairing B ∧ ∀ a b : RP,
      a.Monic → Irreducible a → b.Monic → Irreducible b → B a b = f a b := by
  classical
  let nf := UniqueFactorizationMonoid.normalizedFactors (α := RP)
  let B : RP → RP → V := fun a b => pair_aux_sum f (nf a) (nf b)
  refine ⟨B, ?_, ?_⟩
  · constructor
    · intro a b
      exact pair_aux_sum_inv f hi (nf a) (nf b)
    · intro a
      exact pair_aux_sum_self f hi hs (nf a)
    · intro a x
      have hx : nf (C x) = 0 := by
        by_cases hx : x = 0
        · simp [nf, hx]
        · exact UniqueFactorizationMonoid.normalizedFactors_of_isUnit
            (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hx))
      simp [B, hx, pair_aux_sum]
    · intro a b c hb hc
      dsimp [B, nf]
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hb hc]
      simp [pair_aux_sum, Multiset.map_add, Multiset.sum_add, Multiset.sum_map_add]
  · intro a b ha ia hb ib
    simp [B, nf, UniqueFactorizationMonoid.normalizedFactors_irreducible ia,
      UniqueFactorizationMonoid.normalizedFactors_irreducible ib,
      ha.normalize_eq_self, hb.normalize_eq_self, pair_aux_sum]

end Mo317

namespace Mo317
open Polynomial

private theorem low317_zero {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (a : RP) : F 0 a = 0 := by
  by_cases ha : a = 0
  · subst a; exact h.self 0
  · simpa using (h.scale 0 1 a ha).trans (by simpa using h.const 0 1)

private theorem low317_sub {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (a b : RP) : F a (a-b) = -F a b := by
  rw [h.inv, h.sub, neg_neg, h.inv]

private theorem low317_smallC (r : ℝ) (hr : r ≠ 0) : SmallP (C r) :=
  ⟨by simpa using hr, by simp⟩

private theorem low317_small_mulC {a : RP} (ha : SmallP a) (r : ℝ) (hr : r ≠ 0) :
    SmallP (C r * a) :=
  ⟨mul_ne_zero (by simpa using hr) ha.1, (natDegree_C_mul_le _ _).trans ha.2⟩

private theorem low317_const_ratio {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (a : RP) (r s : ℝ) : F (C r * a) (C s * a) = 0 := by
  by_cases ha : a = 0
  · simp only [ha, mul_zero]; exact h.self 0
  · exact (h.scale _ _ _ ha).trans (h.const r s)

private theorem low317_const_denom {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F)
    (m : ∀ a b : RP, a.Monic → b.Monic → a.natDegree = 1 → b.natDegree = 1 → F a b = 0)
    (a : RP) (ha : a.natDegree ≤ 1) (r : ℝ) : F a (C r) = 0 := by
  by_cases hd : a.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd]; exact h.const _ _
  have hd : a.natDegree = 1 := by omega
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at hd
  have hc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
  let d := a * C a.leadingCoeff⁻¹
  let e := (a - C r) * C a.leadingCoeff⁻¹
  have hdeg : (a - C r).natDegree = 1 := by simpa using hd
  have hlc : (a - C r).leadingCoeff = a.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (lt_of_le_of_lt degree_C_le (by rw [degree_eq_natDegree ha0, hd]; norm_num))
  have hm : F d e = 0 := m d e (monic_mul_leadingCoeff_inv ha0)
    (by dsimp [e]; rw [← hlc]; exact monic_mul_leadingCoeff_inv (by intro hz; simp [hz] at hdeg))
    (by dsimp [d]; rw [natDegree_mul_C (inv_ne_zero hc)]; exact hd)
    (by dsimp [e]; rw [natDegree_mul_C (inv_ne_zero hc)]; exact hdeg)
  have hs := h.scale a (a-C r) (C a.leadingCoeff⁻¹) (by simpa using inv_ne_zero hc)
  change F d e = F a (a-C r) at hs
  rw [low317_sub h] at hs
  rw [hm] at hs
  exact neg_eq_zero.mp hs.symm

theorem smallLaw {V : Type} [AddCommGroup V] {F : RP → RP → V} (h : Law F)
    (m : ∀ a b : RP, a.Monic → b.Monic → a.natDegree = 1 → b.natDegree = 1 → F a b = 0) :
    ∀ a b, SmallP a → SmallP b → F a b = 0 := by
  intro a b ha hb
  by_cases haD : a.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero haD, h.inv, low317_const_denom h m b hb.2, neg_zero]
  by_cases hbD : b.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hbD]; exact low317_const_denom h m a ha.2 _
  have haD : a.natDegree = 1 := by have := ha.2; omega
  have hbD : b.natDegree = 1 := by have := hb.2; omega
  have ca : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha.1
  have cb : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb.1
  let d := a * C a.leadingCoeff⁻¹
  let e := b * C b.leadingCoeff⁻¹
  have hdM : d.Monic := monic_mul_leadingCoeff_inv ha.1
  have heM : e.Monic := monic_mul_leadingCoeff_inv hb.1
  have hdD : d.natDegree = 1 := by dsimp [d]; rw [natDegree_mul_C (inv_ne_zero ca), haD]
  have heD : e.natDegree = 1 := by dsimp [e]; rw [natDegree_mul_C (inv_ne_zero cb), hbD]
  have ad : a = C a.leadingCoeff * d := by dsimp [d]; rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ ca, C_1, mul_one]
  have be : b = C b.leadingCoeff * e := by dsimp [e]; rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ cb, C_1, mul_one]
  by_cases hab : a = b
  · subst b; exact h.self a
  by_cases hde : d = e
  · rw [ad, be, hde]; exact low317_const_ratio h _ _ _
  have hc : ∃ r : ℝ, d-e = C r := by
    refine ⟨d.coeff 0-e.coeff 0, ?_⟩
    conv_lhs => rw [hdM.eq_X_add_C hdD, heM.eq_X_add_C heD]
    rw [C_sub]
    ring
  obtain ⟨r, hr⟩ := hc
  have hdb : F (d*b) (e*a) = 0 := by
    convert low317_const_ratio h (a*b) a.leadingCoeff⁻¹ b.leadingCoeff⁻¹ using 1 <;> dsimp [d, e] <;> ring
  have hda : F (d*(a-b)) ((d-e)*a) = 0 := by
    rw [hr]
    have hs := h.scale (C a.leadingCoeff⁻¹*(a-b)) (C r) a ha.1
    have hz := low317_const_denom h m (C a.leadingCoeff⁻¹*(a-b))
      ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ha.2 hb.2))) r
    convert hs.trans hz using 1 <;> dsimp [d] <;> ring
  have heb : F (e*(a-b)) ((d-e)*b) = 0 := by
    rw [hr]
    have hs := h.scale (C b.leadingCoeff⁻¹*(a-b)) (C r) b hb.1
    have hz := low317_const_denom h m (C b.leadingCoeff⁻¹*(a-b))
      ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ha.2 hb.2))) r
    convert hs.trans hz using 1 <;> dsimp [e] <;> ring
  have hf := h.five a b d e ha.1 hb.1 hdM.ne_zero heM.ne_zero hab hde
  simpa [m d e hdM heM hdD heD, hdb, hda, heb] using hf

private theorem low317_small_all {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (l : ∀ a b, SmallP a → SmallP b → F a b = 0)
    (a b : RP) (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) : F a b = 0 := by
  by_cases ha0 : a = 0
  · subst a; exact low317_zero h b
  by_cases hb0 : b = 0
  · subst b; rw [h.inv, low317_zero h, neg_zero]
  exact l a b ⟨ha0, ha⟩ ⟨hb0, hb⟩

private def low317_det (x y : RP) : ℝ := x.coeff 1 * y.coeff 0 - y.coeff 1 * x.coeff 0

private theorem low317_proportional {x y : RP} (hx : SmallP x) (hy : SmallP y)
    (hd : low317_det x y = 0) : ∃ r : ℝ, y = C r * x := by
  have ex := eq_X_add_C_of_natDegree_le_one hx.2
  have ey := eq_X_add_C_of_natDegree_le_one hy.2
  dsimp [low317_det] at hd
  by_cases hx1 : x.coeff 1 = 0
  · have hx0 : x.coeff 0 ≠ 0 := by
      intro hz
      apply hx.1
      simpa [hx1, hz] using ex
    have hy1 : y.coeff 1 = 0 := by
      rw [hx1, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hx0
    refine ⟨y.coeff 0 / x.coeff 0, ?_⟩
    conv_lhs => rw [ey]
    conv_rhs => arg 2; rw [ex]
    rw [hx1, hy1]
    simp only [C_0, zero_mul, zero_add, ← C_mul, div_mul_cancel₀ _ hx0]
  · let r := y.coeff 1 / x.coeff 1
    have h1 : r * x.coeff 1 = y.coeff 1 := div_mul_cancel₀ _ hx1
    have h0 : r * x.coeff 0 = y.coeff 0 := by
      dsimp [r]
      field_simp
      nlinarith
    refine ⟨r, ?_⟩
    conv_lhs => rw [ey]
    conv_rhs => arg 2; rw [ex]
    simp only [mul_add, ← mul_assoc, ← C_mul, h1, h0]

private theorem low317_det_identity {x z u : RP}
    (hx : SmallP x) (hz : SmallP z) (hu : SmallP u) :
    C (low317_det u z) * x - C (low317_det u x) * z = C (low317_det x z) * u := by
  conv_lhs =>
    arg 1; arg 2; rw [eq_X_add_C_of_natDegree_le_one hx.2]
  conv_lhs =>
    arg 2; arg 2; rw [eq_X_add_C_of_natDegree_le_one hz.2]
  conv_rhs =>
    arg 2; rw [eq_X_add_C_of_natDegree_le_one hu.2]
  simp only [low317_det, map_sub, map_mul]
  ring

theorem splitLaw {V : Type} [AddCommGroup V] {F : RP → RP → V} (h : Law F)
    (l : ∀ a b, SmallP a → SmallP b → F a b = 0) : SplitZero F := by
  intro a b ha hb hc
  obtain ⟨x, y, hx, hy, haxy⟩ := ha
  obtain ⟨z, w, hz, hw, hbzw⟩ := hb
  obtain ⟨u, v, hu, hv, hcuv⟩ := hc
  have ha0 : a ≠ 0 := by rw [haxy]; exact mul_ne_zero hx.1 hy.1
  have hb0 : b ≠ 0 := by rw [hbzw]; exact mul_ne_zero hz.1 hw.1
  have hab : a ≠ b := sub_ne_zero.mp (by rw [hcuv]; exact mul_ne_zero hu.1 hv.1)
  have red (p q t : RP) (ht : t ≠ 0) (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) :
      F (p*t) (q*t) = 0 :=
    (h.scale _ _ _ ht).trans (low317_small_all h l p q hp hq)
  by_cases hxz : low317_det x z = 0
  · obtain ⟨r, hr⟩ := low317_proportional hx hz hxz
    rw [haxy, hbzw, hr]
    convert red y (C r*w) x hx.1 hy.2 ((natDegree_C_mul_le _ _).trans hw.2) using 1 <;> ring
  by_cases hux : low317_det u x = 0
  · have hxu : low317_det x u = 0 := by dsimp [low317_det] at *; linarith
    obtain ⟨r, hr⟩ := low317_proportional hx hu hxu
    have hzF : F a (a-b) = 0 := by
      rw [hcuv, haxy, hr]
      convert red y (C r*v) x hx.1 hy.2 ((natDegree_C_mul_le _ _).trans hv.2) using 1 <;> ring
    rw [low317_sub h] at hzF
    exact neg_eq_zero.mp hzF
  by_cases huz : low317_det u z = 0
  · have hzu : low317_det z u = 0 := by dsimp [low317_det] at *; linarith
    obtain ⟨r, hr⟩ := low317_proportional hz hu hzu
    have haeq : a = (w+C r*v)*z := by rw [hr, hbzw] at hcuv; linear_combination hcuv
    rw [haeq, hbzw]
    convert red (w+C r*v) w z hz.1
      ((natDegree_add_le _ _).trans (max_le hw.2 ((natDegree_C_mul_le _ _).trans hv.2))) hw.2 using 1 <;> ring
  let α := low317_det u z
  let β := low317_det u x
  let γ := low317_det x z
  let d := C α*x
  let e := C β*z
  have hd : SmallP d := low317_small_mulC hx α huz
  have he : SmallP e := low317_small_mulC hz β hux
  have hde : d-e = C γ*u := low317_det_identity hx hz hu
  have hdene : d ≠ e := sub_ne_zero.mp (by
    rw [hde]; exact mul_ne_zero (by simpa [γ] using hxz) hu.1)
  have hdb : F (d*b) (e*a) = 0 := by
    rw [haxy, hbzw]
    convert red (C α*w) (C β*y) (x*z) (mul_ne_zero hx.1 hz.1)
      ((natDegree_C_mul_le _ _).trans hw.2) ((natDegree_C_mul_le _ _).trans hy.2) using 1 <;>
      dsimp [d, e] <;> ring
  have hda : F (d*(a-b)) ((d-e)*a) = 0 := by
    rw [hcuv, hde, haxy]
    convert red (C α*v) (C γ*y) (x*u) (mul_ne_zero hx.1 hu.1)
      ((natDegree_C_mul_le _ _).trans hv.2) ((natDegree_C_mul_le _ _).trans hy.2) using 1 <;>
      dsimp [d] <;> ring
  have heb : F (e*(a-b)) ((d-e)*b) = 0 := by
    rw [hcuv, hde, hbzw]
    convert red (C β*v) (C γ*w) (z*u) (mul_ne_zero hz.1 hu.1)
      ((natDegree_C_mul_le _ _).trans hv.2) ((natDegree_C_mul_le _ _).trans hw.2) using 1 <;>
      dsimp [e] <;> ring
  have hf := h.five a b d e ha0 hb0 hd.1 he.1 hab hdene
  simpa [l d e hd he, hdb, hda, heb] using hf

private def low317_Q (a : RP) : Prop := Irreducible a ∧ a.natDegree = 2

private theorem low317_split_small {a : RP} (ha : SmallP a) : SplitP a :=
  ⟨a, 1, ha, ⟨one_ne_zero, by simp⟩, (mul_one a).symm⟩

private theorem low317_split_ne {a : RP} (ha : SplitP a) : a ≠ 0 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := ha
  exact mul_ne_zero hx.1 hy.1

private theorem low317_split_degree {a : RP} (ha : SplitP a) : a.natDegree ≤ 2 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := ha
  rw [natDegree_mul hx.1 hy.1]
  have := hx.2
  have := hy.2
  omega

private theorem low317_split_neg {a : RP} (ha : SplitP a) : SplitP (-a) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := ha
  exact ⟨-x, y, ⟨neg_ne_zero.mpr hx.1, by simpa using hx.2⟩, hy, by ring⟩

private theorem low317_Q_neg {a : RP} (ha : low317_Q a) : low317_Q (-a) :=
  ⟨Associated.irreducible ⟨-1, mul_neg_one a⟩ ha.1, by simpa using ha.2⟩

private theorem low317_class {a : RP} (ha : a ≠ 0) (hd : a.natDegree ≤ 2) :
    SplitP a ∨ low317_Q a := by
  by_cases hs : a.natDegree ≤ 1
  · exact Or.inl (low317_split_small ⟨ha, hs⟩)
  have hd2 : a.natDegree = 2 := by omega
  rcases irreducible_or_factor (not_isUnit_of_natDegree_pos a (by omega)) with hi | ⟨x, y, hx, hy, hxy⟩
  · exact Or.inr ⟨hi, hd2⟩
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hxy; exact ha hxy
  have hy0 : y ≠ 0 := by intro hz; simp [hz] at hxy; exact ha hxy
  have dx : x.natDegree ≠ 0 := by
    intro hz
    exact hx (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hx0, hz]; rfl))
  have dy : y.natDegree ≠ 0 := by
    intro hz
    exact hy (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hy0, hz]; rfl))
  have hh : x.natDegree + y.natDegree = 2 := by rw [← natDegree_mul hx0 hy0, ← hxy, hd2]
  exact Or.inl ⟨x, y, ⟨hx0, by omega⟩, ⟨hy0, by omega⟩, hxy⟩

private theorem low317_quadNorm {a : RP} (ha : low317_Q a) :
    QuadP (a * C a.leadingCoeff⁻¹) := by
  refine ⟨monic_mul_leadingCoeff_inv ha.1.ne_zero, irreducible_mul_leadingCoeff_inv.mpr ha.1, ?_⟩
  rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr ha.1.ne_zero)), ha.2]

private theorem low317_unNorm {a : RP} (ha : a ≠ 0) :
    a = C a.leadingCoeff * (a * C a.leadingCoeff⁻¹) := by
  rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr ha), C_1, mul_one]

private theorem low317_sameLC {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (m : ∀ a b, QuadP a → QuadP b → F a b = 0)
    {a b : RP} (ha : low317_Q a) (hb : low317_Q b)
    (hc : a.leadingCoeff = b.leadingCoeff) : F a b = 0 := by
  have hm := m _ _ (low317_quadNorm ha) (low317_quadNorm hb)
  rw [← hc] at hm
  exact (h.scale a b (C a.leadingCoeff⁻¹)
    (by simpa using inv_ne_zero (leadingCoeff_ne_zero.mpr ha.1.ne_zero))).symm.trans hm

private theorem low317_allSplit {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (s : SplitZero F)
    (q : ∀ a b P, SplitP a → SplitP b → QuadP P → ∀ r : ℝ, a-b = C r * P → F a b = 0)
    {a b : RP} (ha : SplitP a) (hb : SplitP b) : F a b = 0 := by
  by_cases hab : a = b
  · subst b; exact h.self a
  have hd : (a-b).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (low317_split_degree ha) (low317_split_degree hb))
  rcases low317_class (sub_ne_zero.mpr hab) hd with hc | hc
  · exact s a b ha hb hc
  · exact q a b _ ha hb (low317_quadNorm hc) (a-b).leadingCoeff
      (low317_unNorm (sub_ne_zero.mpr hab))

private theorem low317_twoSplit_right {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (z : ∀ a b, SplitP a → SplitP b → F a b = 0)
    {a b : RP} (hb : SplitP b) (hc : SplitP (a-b)) : F a b = 0 := by
  have he : F (b-a) b = 0 := z _ _ (by
    rw [show b-a = -(a-b) by ring]; exact low317_split_neg hc) hb
  rw [h.sub] at he
  exact neg_eq_zero.mp he

private theorem low317_small_second {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (z : ∀ a b, SplitP a → SplitP b → F a b = 0)
    (m : ∀ a b, QuadP a → QuadP b → F a b = 0)
    (a b : RP) (haD : a.natDegree ≤ 2) (hbD : b.natDegree ≤ 1) : F a b = 0 := by
  by_cases ha0 : a = 0
  · subst a; exact low317_zero h b
  by_cases hb0 : b = 0
  · subst b; rw [h.inv, low317_zero h, neg_zero]
  have hb : SplitP b := low317_split_small ⟨hb0, hbD⟩
  rcases low317_class ha0 haD with ha | ha
  · exact z a b ha hb
  by_cases hab : a = b
  · subst b; exact h.self a
  have hcD : (a-b).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le haD (by omega))
  rcases low317_class (sub_ne_zero.mpr hab) hcD with hc | hc
  · exact low317_twoSplit_right h z hb hc
  have hlc : (a-b).leadingCoeff = a.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rw [ha.2]; omega))
  have he := low317_sameLC h m ha hc hlc.symm
  rw [low317_sub h] at he
  exact neg_eq_zero.mp he

private theorem low317_quadPair {V : Type} [AddCommGroup V] {F : RP → RP → V}
    (h : Law F) (z : ∀ a b, SplitP a → SplitP b → F a b = 0)
    (m : ∀ a b, QuadP a → QuadP b → F a b = 0)
    {a b : RP} (ha : low317_Q a) (hb : low317_Q b) : F a b = 0 := by
  let d := a * C a.leadingCoeff⁻¹
  let e := b * C b.leadingCoeff⁻¹
  have hd : QuadP d := low317_quadNorm ha
  have he : QuadP e := low317_quadNorm hb
  by_cases hab : a = b
  · subst b; exact h.self a
  by_cases hde : d = e
  · calc
      F a b = F (C a.leadingCoeff*d) (C b.leadingCoeff*e) :=
        congrArg₂ F (low317_unNorm ha.1.ne_zero) (low317_unNorm hb.1.ne_zero)
      _ = 0 := by rw [hde]; exact low317_const_ratio h _ _ _
  have hdeD : (d-e).natDegree ≤ 1 := by
    have htt := Polynomial.IsMonicOfDegree.natDegree_sub_lt (by decide : (2 : ℕ) ≠ 0)
      (show d.IsMonicOfDegree 2 from ⟨hd.2.2, hd.1⟩)
      (show e.IsMonicOfDegree 2 from ⟨he.2.2, he.1⟩)
    omega
  have habD : (a-b).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le ha.2.le hb.2.le)
  have hdb : F (d*b) (e*a) = 0 := by
    convert low317_const_ratio h (a*b) a.leadingCoeff⁻¹ b.leadingCoeff⁻¹ using 1 <;> dsimp [d, e] <;> ring
  have hda : F (d*(a-b)) ((d-e)*a) = 0 := by
    have hs := h.scale (C a.leadingCoeff⁻¹*(a-b)) (d-e) a ha.1.ne_zero
    have hz := low317_small_second h z m (C a.leadingCoeff⁻¹*(a-b)) (d-e)
      ((natDegree_C_mul_le _ _).trans habD) hdeD
    convert hs.trans hz using 1 <;> dsimp [d] <;> ring
  have heb : F (e*(a-b)) ((d-e)*b) = 0 := by
    have hs := h.scale (C b.leadingCoeff⁻¹*(a-b)) (d-e) b hb.1.ne_zero
    have hz := low317_small_second h z m (C b.leadingCoeff⁻¹*(a-b)) (d-e)
      ((natDegree_C_mul_le _ _).trans habD) hdeD
    convert hs.trans hz using 1 <;> dsimp [e] <;> ring
  have hf := h.five a b d e ha.1.ne_zero hb.1.ne_zero hd.1.ne_zero he.1.ne_zero hab hde
  simpa [m d e hd he, hdb, hda, heb] using hf

theorem lowLaw {V : Type} [AddCommGroup V] {F : RP → RP → V} (h : Law F)
    (s : SplitZero F)
    (q : ∀ a b P, SplitP a → SplitP b → QuadP P → ∀ r : ℝ, a-b = C r * P → F a b = 0)
    (m : ∀ a b, QuadP a → QuadP b → F a b = 0) :
    ∀ a b : RP, a ≠ 0 → b ≠ 0 → a.natDegree ≤ 2 → b.natDegree ≤ 2 → F a b = 0 := by
  have z : ∀ a b, SplitP a → SplitP b → F a b = 0 :=
    fun _ _ ha hb => low317_allSplit h s q ha hb
  intro a b ha0 hb0 haD hbD
  by_cases hab : a = b
  · subst b; exact h.self a
  have hc0 : a-b ≠ 0 := sub_ne_zero.mpr hab
  have hcD : (a-b).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le haD hbD)
  rcases low317_class ha0 haD with ha | ha
  · rcases low317_class hb0 hbD with hb | hb
    · exact z a b ha hb
    rcases low317_class hc0 hcD with hc | hc
    · have he := z a (a-b) ha hc
      rw [low317_sub h] at he
      exact neg_eq_zero.mp he
    have he := low317_quadPair h z m (low317_Q_neg hc) hb
    rw [show -(a-b) = b-a by ring, h.sub] at he
    exact neg_eq_zero.mp he
  · rcases low317_class hb0 hbD with hb | hb
    · rcases low317_class hc0 hcD with hc | hc
      · exact low317_twoSplit_right h z hb hc
      have he := low317_quadPair h z m ha hc
      rw [low317_sub h] at he
      exact neg_eq_zero.mp he
    · exact low317_quadPair h z m ha hb

end Mo317

namespace Mo317
open Polynomial

private noncomputable def mc317E (z : ℂ) : RP →+* ℂ :=
  eval₂RingHom Complex.ofRealHom z

@[simp] private theorem mc317E_C (z : ℂ) (r : ℝ) : mc317E z (C r) = (r : ℂ) := by
  simp [mc317E]

private noncomputable def mc317L (z w : ℂ) : RP :=
  C (w.im / z.im) * (X - C z.re) + C w.re

private theorem mc317L_degree (z w : ℂ) : (mc317L z w).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · simp

@[simp] private theorem mc317L_eval (z : ℂ) (hz : z.im ≠ 0) (w : ℂ) :
    mc317E z (mc317L z w) = w := by
  change (mc317L z w).eval₂ Complex.ofRealHom z = w
  simp only [mc317L, eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]

private theorem mc317E_low_zero (z : ℂ) (hz : z.im ≠ 0) (A : RP)
    (hA : A.natDegree ≤ 1) (h : mc317E z A = 0) : A = 0 := by
  have he := eq_X_add_C_of_natDegree_le_one hA
  have hval : (A.coeff 1 : ℂ) * z + (A.coeff 0 : ℂ) = 0 := by
    have h' := h
    rw [he] at h'
    simpa [mc317E] using h'
  have hi := congrArg Complex.im hval
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at hi
  have hc1 : A.coeff 1 = 0 := (mul_eq_zero.mp hi).resolve_right hz
  simp only [hc1, Complex.ofReal_zero, zero_mul, zero_add] at hval
  have hc0 : A.coeff 0 = 0 := Complex.ofReal_injective hval
  rw [he, hc1, hc0]
  simp

private theorem mc317E_low_inj (z : ℂ) (hz : z.im ≠ 0) (A B : RP)
    (hA : A.natDegree ≤ 1) (hB : B.natDegree ≤ 1)
    (h : mc317E z A = mc317E z B) : A = B := by
  apply sub_eq_zero.mp
  apply mc317E_low_zero z hz (A - B)
  · exact (natDegree_sub_le A B).trans (max_le hA hB)
  · simp only [map_sub, h, sub_self]

private theorem mc317_root (P : RP) (hP : QuadP P) :
    ∃ z : ℂ, z.im ≠ 0 ∧ mc317E z P = 0 := by
  obtain ⟨z, hz⟩ := Complex.exists_root (f := P.map Complex.ofRealHom) (by
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hP.2.2]
    norm_num)
  have he : mc317E z P = 0 := by
    change P.eval₂ Complex.ofRealHom z = 0
    rw [← Polynomial.eval_map]
    exact hz
  refine ⟨z, ?_, he⟩
  intro hi
  have heq : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hr : P.eval z.re = 0 := by
    apply Complex.ofReal_injective
    change Complex.ofRealHom (P.eval z.re) = Complex.ofRealHom 0
    rw [← eval₂_at_apply]
    have h' := he
    change P.eval₂ Complex.ofRealHom z = 0 at h'
    rw [heq] at h'
    exact h'
  exact hP.2.1.not_isRoot_of_natDegree_ne_one (by rw [hP.2.2]; decide) hr

private theorem mc317_kernel_two (P : RP) (hP : QuadP P) (z : ℂ)
    (hz : z.im ≠ 0) (hroot : mc317E z P = 0) (A : RP)
    (hA : A.natDegree ≤ 2) :
    mc317E z A = 0 ↔ ∃ r : ℝ, A = C r * P := by
  constructor
  · intro h
    refine ⟨A.coeff 2, ?_⟩
    apply sub_eq_zero.mp
    apply mc317E_low_zero z hz (A - C (A.coeff 2) * P)
    · have hdeg : (A - C (A.coeff 2) * P).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans
          (max_le hA ((natDegree_C_mul_le _ _).trans hP.2.2.le))
      have hcP : P.coeff 2 = 1 := hP.2.2 ▸ hP.1.coeff_natDegree
      have hc : (A - C (A.coeff 2) * P).coeff 2 = 0 := by
        simp [coeff_sub, coeff_C_mul, hcP]
      exact natDegree_le_pred hdeg hc
    · simp only [map_sub, map_mul, hroot, mul_zero, sub_zero, h]
  · rintro ⟨r, rfl⟩
    simp only [map_mul, hroot, mul_zero]

private noncomputable def mc317Index (z : ℂ) (t : ℂˣ) : OnePoint ℝ :=
  if (t : ℂ).im = 0 then (none : Option ℝ)
  else (some (z.re + z.im * (t : ℂ).re / (t : ℂ).im) : Option ℝ)

private theorem mc317Index_surj (z : ℂ) (hz : z.im ≠ 0) :
    Function.Surjective (mc317Index z) := by
  intro x
  change Option ℝ at x
  cases x with
  | none =>
      refine ⟨1, ?_⟩
      simp [mc317Index]
      rfl
  | some x =>
      let w : ℂ := ⟨(x - z.re) / z.im, 1⟩
      have hw : w ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        norm_num [w] at this
      refine ⟨Units.mk0 w hw, ?_⟩
      change (if w.im = 0 then none else some (z.re + z.im * w.re / w.im)) = some x
      simp only [w, one_ne_zero, ↓reduceIte, div_one]
      congr 1
      field_simp
      <;> ring

private theorem mc317Index_ev (z : ℂ) (hz : z.im ≠ 0) (t : ℂˣ) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ a : ℂˣ,
      form (mc317Index z t) (mc317L z (a : ℂ)) = r * ((t * a : ℂˣ) : ℂ).im := by
  by_cases ht : (t : ℂ).im = 0
  · have htr : (t : ℂ).re ≠ 0 := by
      intro hr
      apply Units.ne_zero t
      apply Complex.ext <;> simp [hr, ht]
    refine ⟨((t : ℂ).re * z.im)⁻¹, inv_ne_zero (mul_ne_zero htr hz), ?_⟩
    intro a
    simp [mc317Index, ht, form, mc317L, coeff_C_mul, Complex.mul_im]
    field_simp
    <;> ring
  · refine ⟨((t : ℂ).im)⁻¹, inv_ne_zero ht, ?_⟩
    intro a
    simp [mc317Index, ht, form, mc317L, Complex.mul_im]
    field_simp
    <;> ring

theorem makeChart (P : RP) (hP : QuadP P) : Nonempty (Chart P) := by
  classical
  obtain ⟨z, hz, hroot⟩ := mc317_root P hP
  refine ⟨{
    L := fun a => mc317L z (a : ℂ)
    index := mc317Index z
    surj := mc317Index_surj z hz
    sim := ?_
    one := ?_
    real := ?_
    lift := ?_
    diff := ?_
    mul := ?_
    sub := ?_
    ev := mc317Index_ev z hz }⟩
  · intro a
    refine ⟨?_, mc317L_degree z (a : ℂ)⟩
    intro h
    have he := congrArg (mc317E z) h
    simp only [mc317L_eval z hz, map_zero] at he
    exact Units.ne_zero a he
  · simp [mc317L]
  · intro a ha
    exact ⟨(a : ℂ).re, by simp [mc317L, ha]⟩
  · intro A hA
    have hn : mc317E z A ≠ 0 := by
      intro h
      exact hA.1 (mc317E_low_zero z hz A hA.2 h)
    refine ⟨Units.mk0 (mc317E z A) hn, ?_⟩
    apply mc317E_low_inj z hz _ _ (mc317L_degree _ _) hA.2
    exact mc317L_eval z hz _
  · intro a b c d
    have hdeg : (mc317L z (a : ℂ) * mc317L z (b : ℂ) -
        mc317L z (c : ℂ) * mc317L z (d : ℂ)).natDegree ≤ 2 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact natDegree_mul_le_of_le (mc317L_degree _ _) (mc317L_degree _ _)
      · exact natDegree_mul_le_of_le (mc317L_degree _ _) (mc317L_degree _ _)
    rw [← mc317_kernel_two P hP z hz hroot _ hdeg]
    simp only [map_sub, map_mul, mc317L_eval z hz, sub_eq_zero]
    exact ⟨fun h => congrArg (fun u : ℂˣ => (u : ℂ)) h, fun h => Units.ext h⟩
  · intro u a b r h
    have he := congrArg (mc317E z) h
    simp only [map_mul, mc317E_C, mc317L_eval z hz] at he
    apply mc317E_low_inj z hz _ _ (mc317L_degree _ _)
      ((natDegree_C_mul_le _ _).trans (mc317L_degree _ _))
    simp only [map_mul, mc317E_C, mc317L_eval z hz, Units.val_mul, he]
    ring
  · intro u a b c h
    have he := congrArg (mc317E z) h
    simp only [map_sub, mc317L_eval z hz] at he
    apply mc317E_low_inj z hz _ _
      ((natDegree_sub_le _ _).trans (max_le (mc317L_degree _ _) (mc317L_degree _ _)))
      (mc317L_degree _ _)
    simp only [map_sub, mc317L_eval z hz, Units.val_mul]
    rw [← mul_sub, he]

end Mo317

namespace Mo317
open Polynomial
variable {P : RP} {V : Type} [AddCommGroup V] {F : RP → RP → V}

private theorem rel317_small_scale {A : RP} (hA : SmallP A) (r : ℝ) (hr : r ≠ 0) :
    SmallP (C r * A) :=
  ⟨mul_ne_zero (by simpa using hr) hA.1, (natDegree_C_mul_le _ _).trans hA.2⟩

private theorem rel317_split_small {A : RP} (hA : SmallP A) : SplitP A := by
  exact ⟨A, 1, hA, ⟨one_ne_zero, by simp⟩, by simp⟩

private theorem rel317_split_scale {A : RP} (hA : SplitP A) (r : ℝ) (hr : r ≠ 0) :
    SplitP (C r * A) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hA
  exact ⟨C r * x, y, rel317_small_scale hx r hr, hy, by ring⟩

private theorem rel317_small_zero (h : Law F) (s : SplitZero F)
    {A B : RP} (hA : SmallP A) (hB : SmallP B) : F A B = 0 := by
  by_cases hab : A = B
  · rw [hab]; exact h.self B
  · exact s A B (rel317_split_small hA) (rel317_split_small hB)
      (rel317_split_small ⟨sub_ne_zero.mpr hab,
        (natDegree_sub_le _ _).trans (max_le hA.2 hB.2)⟩)

private theorem rel317_delta (Z : Chart P) (a b : ℂˣ) :
    ∃ r : ℝ, Z.L a * Z.L b - Z.L (a*b) = C r * P := by
  simpa only [Z.one, mul_one] using (Z.diff a b (a*b) 1).mp (by simp)

private theorem rel317_symm (Z : Chart P) (F : RP → RP → V) (a b : ℂˣ) :
    relE Z F a b = relE Z F b a := by
  simp only [relE, mul_comm]

/- 扣除一次因子间的配对后，固定模 P 的乘积，各种分解之间的值具有传递性。 -/
theorem relTrans (hP : QuadP P) (Z : Chart P) (h : Law F) (s : SplitZero F)
    (a b c d : ℂˣ) (eq : a*b=c*d) :
    F (Z.L a * Z.L b) (Z.L c * Z.L d) = relE Z F a b - relE Z F c d := by
  let A := Z.L a * Z.L b
  let B := Z.L c * Z.L d
  let T := Z.L (a*b)
  have hA : A ≠ 0 := mul_ne_zero (Z.sim a).1 (Z.sim b).1
  have hB : B ≠ 0 := mul_ne_zero (Z.sim c).1 (Z.sim d).1
  have hT : T ≠ 0 := (Z.sim (a*b)).1
  have sA : SplitP A := ⟨Z.L a, Z.L b, Z.sim a, Z.sim b, rfl⟩
  have sB : SplitP B := ⟨Z.L c, Z.L d, Z.sim c, Z.sim d, rfl⟩
  change F A B = F A T - F B (Z.L (c*d))
  rw [← eq]
  change F A B = F A T - F B T
  by_cases ha : A = T
  · rw [ha, h.self, zero_sub]; exact h.inv T B
  by_cases hb : B = T
  · rw [hb, h.self, sub_zero]
  obtain ⟨k, hk⟩ := rel317_delta Z a b
  change A - T = C k * P at hk
  obtain ⟨l, hl⟩ := rel317_delta Z c d
  rw [← eq] at hl
  change B - T = C l * P at hl
  have hk0 : k ≠ 0 := by
    intro hz; have hz' := hk; simp [hz] at hz'; exact ha (sub_eq_zero.mp hz')
  have hl0 : l ≠ 0 := by
    intro hz; have hz' := hl; simp [hz] at hz'; exact hb (sub_eq_zero.mp hz')
  have hd : C k * B - C l * A = C (k-l) * T := by
    rw [map_sub]
    have he : C k * (B-T) - C l * (A-T) = 0 := by rw [hk, hl]; ring
    linear_combination he
  have hz : F (C k * B) (C l * A) = 0 := by
    by_cases hkl : k = l
    · have he : C k * B = C l * A := sub_eq_zero.mp (by simpa [hkl] using hd)
      rw [he]; exact h.self _
    · apply s _ _ (rel317_split_scale sB k hk0) (rel317_split_scale sA l hl0)
      rw [hd]
      exact rel317_split_small (rel317_small_scale (Z.sim (a*b)) (k-l) (sub_ne_zero.mpr hkl))
  have hz4 : F (B*(A-T)) ((B-T)*A) = 0 := by
    rw [hk, hl]
    calc
      F (B*(C k*P)) ((C l*P)*A) = F ((C k*B)*P) ((C l*A)*P) := by
        congr 1 <;> ring
      _ = F (C k*B) (C l*A) := h.scale _ _ _ hP.1.ne_zero
      _ = 0 := hz
  have hz5 : F (T*(A-T)) ((B-T)*T) = 0 := by
    rw [hk, hl]
    calc
      F (T*(C k*P)) ((C l*P)*T) = F (C k*(T*P)) (C l*(T*P)) := by
        congr 1 <;> ring
      _ = F (C k) (C l) := h.scale _ _ _ (mul_ne_zero hT hP.1.ne_zero)
      _ = 0 := h.const k l
  have hf := h.five A T B T hA hT hB hT ha hb
  rw [hz4, hz5, mul_comm T A, h.scale B A T hT, h.inv B A] at hf
  have he : F A T - F B T - F A B = 0 := by
    simpa only [sub_zero, add_zero, neg_zero, sub_eq_add_neg] using hf
  exact (sub_eq_zero.mp he).symm

private theorem rel317_const_mul (Z : Chart P) {a : ℂˣ} {r : ℝ}
    (ha : Z.L a = C r) (b : ℂˣ) : Z.L (a*b) = C r * Z.L b := by
  simpa only [Z.one, mul_one, mul_comm b a] using
    Z.mul b a 1 r (by simpa only [Z.one, mul_one] using ha)

private theorem rel317_const_zero (Z : Chart P) (h : Law F)
    {a : ℂˣ} {r : ℝ} (ha : Z.L a = C r) (b : ℂˣ) : relE Z F a b = 0 := by
  simp only [relE, ha, rel317_const_mul Z ha b]
  exact h.self _

private theorem rel317_const_shift (Z : Chart P) (h : Law F)
    {a : ℂˣ} {r : ℝ} (ha : Z.L a = C r) (b c : ℂˣ) :
    relE Z F (a*b) c = relE Z F b c := by
  have hr : C r ≠ (0 : RP) := by rw [← ha]; exact (Z.sim a).1
  unfold relE
  rw [rel317_const_mul Z ha b, mul_assoc a b c, rel317_const_mul Z ha (b*c)]
  calc
    F (C r * Z.L b * Z.L c) (C r * Z.L (b*c)) =
        F ((Z.L b * Z.L c) * C r) (Z.L (b*c) * C r) := by congr 1 <;> ring
    _ = F (Z.L b * Z.L c) (Z.L (b*c)) := h.scale _ _ _ hr

private theorem rel317_const_shift_right (Z : Chart P) (h : Law F)
    {a : ℂˣ} {r : ℝ} (ha : Z.L a = C r) (b c : ℂˣ) :
    relE Z F b (a*c) = relE Z F b c := by
  rw [rel317_symm Z F b (a*c), rel317_const_shift Z h ha, rel317_symm Z F c b]

private theorem rel317_nondegenerate (Z : Chart P) (a b : ℂˣ)
    (ha : ¬ ∃ r : ℝ, Z.L a = C r) (hb : ¬ ∃ r : ℝ, Z.L b = C r) :
    Z.L a * Z.L b ≠ Z.L (a*b) := by
  intro he
  have hda : (Z.L a).natDegree ≠ 0 := by
    intro hd; exact ha ⟨_, eq_C_of_natDegree_eq_zero hd⟩
  have hdb : (Z.L b).natDegree ≠ 0 := by
    intro hd; exact hb ⟨_, eq_C_of_natDegree_eq_zero hd⟩
  have hd := (Z.sim (a*b)).2
  rw [← he, natDegree_mul (Z.sim a).1 (Z.sim b).1] at hd
  omega

private theorem rel317_compare (hP : QuadP P) (Z : Chart P) (h : Law F)
    (s : SplitZero F) (a b c : ℂˣ)
    (ha : Z.L a * Z.L b ≠ Z.L (a*b))
    (hc : Z.L c * Z.L b ≠ Z.L (c*b)) :
    relE Z F a b + relE Z F c (a*b) = relE Z F c b + relE Z F a (c*b) := by
  let A := Z.L a * Z.L b
  let B := Z.L (a*b)
  let D := Z.L c * Z.L b
  let E := Z.L (c*b)
  have hA : A ≠ 0 := mul_ne_zero (Z.sim a).1 (Z.sim b).1
  have hB : B ≠ 0 := (Z.sim (a*b)).1
  have hD : D ≠ 0 := mul_ne_zero (Z.sim c).1 (Z.sim b).1
  have hE : E ≠ 0 := (Z.sim (c*b)).1
  obtain ⟨k, hk⟩ := rel317_delta Z a b
  obtain ⟨l, hl⟩ := rel317_delta Z c b
  change A-B = C k*P at hk
  change D-E = C l*P at hl
  have hk0 : k ≠ 0 := by
    intro hz; have hz' := hk; simp [hz] at hz'; exact ha (sub_eq_zero.mp hz')
  have hl0 : l ≠ 0 := by
    intro hz; have hz' := hl; simp [hz] at hz'; exact hc (sub_eq_zero.mp hz')
  have hz4 : F (D*(A-B)) ((D-E)*A) = 0 := by
    rw [hk, hl]
    calc
      F (D*(C k*P)) ((C l*P)*A) =
          F ((C k*Z.L c)*(Z.L b*P)) ((C l*Z.L a)*(Z.L b*P)) := by
        dsimp [A, D]; congr 1 <;> ring
      _ = F (C k*Z.L c) (C l*Z.L a) :=
        h.scale _ _ _ (mul_ne_zero (Z.sim b).1 hP.1.ne_zero)
      _ = 0 := rel317_small_zero h s (rel317_small_scale (Z.sim c) k hk0)
        (rel317_small_scale (Z.sim a) l hl0)
  have hz5 : F (E*(A-B)) ((D-E)*B) = 0 := by
    rw [hk, hl]
    calc
      F (E*(C k*P)) ((C l*P)*B) = F ((C k*E)*P) ((C l*B)*P) := by
        congr 1 <;> ring
      _ = F (C k*E) (C l*B) := h.scale _ _ _ hP.1.ne_zero
      _ = 0 := rel317_small_zero h s (rel317_small_scale (Z.sim (c*b)) k hk0)
        (rel317_small_scale (Z.sim (a*b)) l hl0)
  have ht3 : F (D*B) (E*A) = relE Z F c (a*b) - relE Z F a (c*b) := by
    calc
      F (D*B) (E*A) = F ((Z.L c*Z.L (a*b))*Z.L b) ((Z.L a*Z.L (c*b))*Z.L b) := by
        dsimp [A, B, D, E]; congr 1 <;> ring
      _ = F (Z.L c*Z.L (a*b)) (Z.L a*Z.L (c*b)) := h.scale _ _ _ (Z.sim b).1
      _ = relE Z F c (a*b) - relE Z F a (c*b) := relTrans hP Z h s c (a*b) a (c*b) (by ac_rfl)
  have hf := h.five A B D E hA hB hD hE ha hc
  rw [hz4, hz5, ht3] at hf
  change relE Z F a b - relE Z F c b +
    (relE Z F c (a*b) - relE Z F a (c*b)) - 0 + 0 = 0 at hf
  apply sub_eq_zero.mp
  calc
    relE Z F a b + relE Z F c (a*b) - (relE Z F c b + relE Z F a (c*b)) =
        relE Z F a b - relE Z F c b +
          (relE Z F c (a*b) - relE Z F a (c*b)) - 0 + 0 := by abel
    _ = 0 := hf

theorem relCyc (hP : QuadP P) (Z : Chart P) (h : Law F) (s : SplitZero F) :
    Cyc (relE Z F) := by
  refine ⟨rel317_symm Z F, ?_⟩
  intro a b c
  by_cases ha : ∃ r : ℝ, Z.L a = C r
  · obtain ⟨r, hr⟩ := ha
    rw [rel317_const_zero Z h hr, rel317_const_shift Z h hr, rel317_const_zero Z h hr]
    simp
  by_cases hb : ∃ r : ℝ, Z.L b = C r
  · obtain ⟨r, hr⟩ := hb
    rw [rel317_symm Z F a b, rel317_const_zero Z h hr,
      mul_comm a b, rel317_const_shift Z h hr, rel317_const_zero Z h hr,
      rel317_const_shift_right Z h hr]
  by_cases hc : ∃ r : ℝ, Z.L c = C r
  · obtain ⟨r, hr⟩ := hc
    rw [rel317_symm Z F (a*b) c, rel317_const_zero Z h hr,
      rel317_symm Z F b c, rel317_const_zero Z h hr,
      mul_comm b c, rel317_const_shift_right Z h hr]
    simp
  have ht := rel317_compare hP Z h s a b c
    (rel317_nondegenerate Z a b ha hb) (rel317_nondegenerate Z c b hc hb)
  simpa only [rel317_symm Z F c (a*b), rel317_symm Z F c b, mul_comm c b] using ht
end Mo317

namespace Mo317
open Polynomial

private theorem rot317_transport {P : RP} (Z : Chart P) (t u : ℂˣ) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ a,
      form (Z.index (u*t)) (Z.L a) = k * form (Z.index t) (Z.L (u*a)) := by
  obtain ⟨r, hr, he⟩ := Z.ev (u*t)
  obtain ⟨q, hq, hf⟩ := Z.ev t
  refine ⟨r/q, div_ne_zero hr hq, ?_⟩
  intro a
  rw [he, hf]
  have hm : u*t*a = t*(u*a) := by ac_rfl
  rw [hm]
  field_simp

private theorem rot317_common_zero {P : RP} (Z : Chart P) (t a b : ℂˣ)
    (ha : form (Z.index t) (Z.L a) = 0)
    (hb : form (Z.index t) (Z.L b) = 0) :
    ∃ r : ℝ, Z.L a = C r * Z.L b := by
  obtain ⟨q, hq, hf⟩ := Z.ev t
  have hai : ((t*a : ℂˣ) : ℂ).im = 0 := by
    exact (mul_eq_zero.mp ((hf a).symm.trans ha)).resolve_left hq
  have hbi : ((t*b : ℂˣ) : ℂ).im = 0 := by
    exact (mul_eq_zero.mp ((hf b).symm.trans hb)).resolve_left hq
  obtain ⟨r, hr⟩ := Z.real (t*a) hai
  obtain ⟨v, hv⟩ := Z.real (t*b) hbi
  have hv0 : v ≠ 0 := by
    intro hzero
    apply (Z.sim (t*b)).1
    simp [hv, hzero]
  have hp : Z.L (t*a) = C (r/v) * Z.L (t*b) := by
    rw [hr, hv, ← C_mul, div_mul_cancel₀ r hv0]
  have hp' := Z.mul t⁻¹ (t*a) (t*b) (r/v) hp
  exact ⟨r/v, by simpa only [inv_mul_cancel_left] using hp'⟩

private theorem rot317_proportional {K : Type} [Field K]
    {G : RP → RP → K} (h : Law G) {A B : RP} (hB : B ≠ 0)
    {r : ℝ} (hr : A = C r * B) : G A B = 0 := by
  have hs := h.scale (C r) 1 B hB
  rw [one_mul, ← hr] at hs
  exact hs.trans (by simpa only [C_1] using h.const r 1)

private theorem rot317_factor (s t : OnePoint ℝ) :
    ∃ d : RP, SmallP d ∧ form s d ≠ 0 ∧ form t d ≠ 0 := by
  let x : ℝ := Option.elim (show Option ℝ from s) 0 id
  let y : ℝ := Option.elim (show Option ℝ from t) 0 id
  let r : ℝ := |x| + |y| + 1
  refine ⟨X + C r, ⟨X_add_C_ne_zero r, ?_⟩, ?_, ?_⟩
  · exact natDegree_add_le_of_degree_le natDegree_X_le (by simp)
  · cases s using OnePoint.rec with
    | infty =>
      change (X + C r).coeff 1 ≠ 0
      simp
    | coe s =>
      change (X + C r).eval s ≠ 0
      rw [eval_add, eval_X, eval_C]
      change s + (|s| + |y| + 1) ≠ 0
      have := neg_abs_le s
      have := abs_nonneg y
      linarith
  · cases t using OnePoint.rec with
    | infty =>
      change (X + C r).coeff 1 ≠ 0
      simp
    | coe t =>
      change (X + C r).eval t ≠ 0
      rw [eval_add, eval_X, eval_C]
      change t + (|x| + |t| + 1) ≠ 0
      have := neg_abs_le t
      have := abs_nonneg x
      linarith

private theorem rot317_linear_formula {K : Type} [Field K]
    {D : ℝ → K} {F : OnePoint ℝ → RP → RP → K} (h : DataF D F)
    (s t : OnePoint ℝ) (A B : RP) (hA : A.natDegree ≤ 1) (hB : B.natDegree ≤ 1)
    (hs : form s A ≠ 0 ∨ form s B ≠ 0)
    (ht : form t A ≠ 0 ∨ form t B ≠ 0) :
    F s A B - F t A B = D (form s A / form s B) - D (form t A / form t B) := by
  obtain ⟨d, hd, hds, hdt⟩ := rot317_factor s t
  have hs' : form s A * form s d ≠ 0 ∨ form s B * form s d ≠ 0 :=
    hs.imp (fun hh => mul_ne_zero hh hds) (fun hh => mul_ne_zero hh hds)
  have ht' : form t A * form t d ≠ 0 ∨ form t B * form t d ≠ 0 :=
    ht.imp (fun hh => mul_ne_zero hh hdt) (fun hh => mul_ne_zero hh hdt)
  calc
    _ = F s (A*d) (B*d) - F t (A*d) (B*d) :=
      ((h.law s t).scale A B d hd.1).symm
    _ = _ := by
      rw [h.prod s A d B d hA hd.2 hB hd.2 hs',
        h.prod t A d B d hA hd.2 hB hd.2 ht',
        mul_div_mul_right _ _ hds, mul_div_mul_right _ _ hdt]

private theorem rot317_linear {P : RP} (Z : Chart P)
    {K : Type} [Field K] {D : ℝ → K} {F : OnePoint ℝ → RP → RP → K}
    (h : DataF D F) (t s u a b : ℂˣ) :
    F (Z.index (u*t)) (Z.L a) (Z.L b) - F (Z.index (u*s)) (Z.L a) (Z.L b) =
      F (Z.index t) (Z.L (u*a)) (Z.L (u*b)) -
        F (Z.index s) (Z.L (u*a)) (Z.L (u*b)) := by
  classical
  by_cases hp : ∃ r : ℝ, Z.L a = C r * Z.L b
  · obtain ⟨r, hr⟩ := hp
    have hleft := rot317_proportional (h.law (Z.index (u*t)) (Z.index (u*s)))
      (Z.sim b).1 hr
    have hright := rot317_proportional (h.law (Z.index t) (Z.index s))
      (Z.sim (u*b)).1 (Z.mul u a b r hr)
    exact hleft.trans hright.symm
  · have hn (v : ℂˣ) : form (Z.index v) (Z.L a) ≠ 0 ∨
        form (Z.index v) (Z.L b) ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hp (rot317_common_zero Z v a b hh.1 hh.2)
    have hn' (v : ℂˣ) : form (Z.index v) (Z.L (u*a)) ≠ 0 ∨
        form (Z.index v) (Z.L (u*b)) ≠ 0 := by
      obtain ⟨k, hk, he⟩ := rot317_transport Z v u
      rcases hn (u*v) with ha | hb
      · left; intro hh; exact ha (by rw [he, hh, mul_zero])
      · right; intro hh; exact hb (by rw [he, hh, mul_zero])
    rw [rot317_linear_formula h _ _ _ _ (Z.sim a).2 (Z.sim b).2 (hn _) (hn _),
      rot317_linear_formula h _ _ _ _ (Z.sim (u*a)).2 (Z.sim (u*b)).2 (hn' _) (hn' _)]
    have hratio (v : ℂˣ) :
        form (Z.index (u*v)) (Z.L a) / form (Z.index (u*v)) (Z.L b) =
          form (Z.index v) (Z.L (u*a)) / form (Z.index v) (Z.L (u*b)) := by
      obtain ⟨k, hk, he⟩ := rot317_transport Z v u
      rw [he a, he b, mul_div_mul_left _ _ hk]
    rw [hratio t, hratio s]

private theorem rot317_product_form {A B C' E : RP}
    (hA : A.natDegree ≤ 1) (hB : B.natDegree ≤ 1)
    (hC : C'.natDegree ≤ 1) (hE : E.natDegree ≤ 1)
    (he : A*B = C'*E) (s : OnePoint ℝ) :
    form s A * form s B = form s C' * form s E := by
  cases s using OnePoint.rec with
  | infty =>
    change A.coeff 1 * B.coeff 1 = C'.coeff 1 * E.coeff 1
    have hc := congrArg (fun p : RP => p.coeff (1+1)) he
    simpa only [coeff_mul_add_eq_of_natDegree_le hA hB,
      coeff_mul_add_eq_of_natDegree_le hC hE] using hc
  | coe x =>
    change A.eval x * B.eval x = C'.eval x * E.eval x
    have hc := congrArg (fun p : RP => p.eval x) he
    simpa only [eval_mul] using hc

private theorem rot317_product_shift {P : RP} (Z : Chart P) (u a b c d : ℂˣ)
    (he : Z.L a * Z.L b = Z.L c * Z.L d) :
    Z.L (u*a) * Z.L (u*b) = Z.L (u*c) * Z.L (u*d) := by
  apply Polynomial.funext
  intro x
  obtain ⟨t, ht⟩ := Z.surj (x : OnePoint ℝ)
  obtain ⟨k, hk, hf⟩ := rot317_transport Z t u
  have he' := rot317_product_form (Z.sim a).2 (Z.sim b).2 (Z.sim c).2 (Z.sim d).2
    he (Z.index (u*t))
  rw [hf a, hf b, hf c, hf d] at he'
  have he'' : k*k * (form (Z.index t) (Z.L (u*a)) * form (Z.index t) (Z.L (u*b))) =
      k*k * (form (Z.index t) (Z.L (u*c)) * form (Z.index t) (Z.L (u*d))) := by
    linear_combination he'
  have heval := mul_left_cancel₀ (mul_ne_zero hk hk) he''
  rw [ht] at heval
  change (Z.L (u*a)).eval x * (Z.L (u*b)).eval x =
    (Z.L (u*c)).eval x * (Z.L (u*d)).eval x at heval
  simpa only [eval_mul] using heval

private theorem rot317_product_nonzero {P : RP} (hP : QuadP P)
    {A B C' E : RP} (hA : A.natDegree ≤ 1) (hB : B.natDegree ≤ 1)
    (hC : C'.natDegree ≤ 1) (hE : E.natDegree ≤ 1)
    {r : ℝ} (hr : r ≠ 0) (he : A*B - C'*E = C r * P) (s : OnePoint ℝ) :
    form s A * form s B ≠ 0 ∨ form s C' * form s E ≠ 0 := by
  by_contra hh
  push Not at hh
  cases s using OnePoint.rec with
  | infty =>
    have hc := congrArg (fun p : RP => p.coeff (1+1)) he
    have hpc : P.coeff 2 = 1 := hP.2.2 ▸ hP.1.coeff_natDegree
    rw [coeff_sub, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le hA hB,
      coeff_mul_add_eq_of_natDegree_le hC hE, hpc, mul_one] at hc
    exact hr (by change A.coeff 1 * B.coeff 1 = 0 ∧ C'.coeff 1 * E.coeff 1 = 0 at hh; linarith [hh.1, hh.2])
  | coe x =>
    have hc := congrArg (fun p : RP => p.eval x) he
    simp only [eval_sub, eval_mul, eval_C] at hc
    change A.eval x * B.eval x = 0 ∧ C'.eval x * E.eval x = 0 at hh
    have hz : P.eval x = 0 := (mul_eq_zero.mp (by linarith [hh.1, hh.2] : r * P.eval x = 0)).resolve_left hr
    exact hP.2.1.not_isRoot_of_natDegree_ne_one (by rw [hP.2.2]; decide) hz

private theorem rot317_quadratic {P : RP} (hP : QuadP P) (Z : Chart P)
    {K : Type} [Field K] {D : ℝ → K} {F : OnePoint ℝ → RP → RP → K}
    (h : DataF D F) (t s u a b c d : ℂˣ) (hm : a*b = c*d) :
    F (Z.index (u*t)) (Z.L a * Z.L b) (Z.L c * Z.L d) -
      F (Z.index (u*s)) (Z.L a * Z.L b) (Z.L c * Z.L d) =
    F (Z.index t) (Z.L (u*a) * Z.L (u*b)) (Z.L (u*c) * Z.L (u*d)) -
      F (Z.index s) (Z.L (u*a) * Z.L (u*b)) (Z.L (u*c) * Z.L (u*d)) := by
  classical
  by_cases he : Z.L a * Z.L b = Z.L c * Z.L d
  · have he' := rot317_product_shift Z u a b c d he
    rw [he, he']
    exact ((h.law _ _).self _).trans ((h.law _ _).self _).symm
  · obtain ⟨r, hr⟩ := (Z.diff a b c d).mp hm
    have hr0 : r ≠ 0 := by
      intro hz
      apply he
      apply sub_eq_zero.mp
      simpa [hz] using hr
    have hn (v : OnePoint ℝ) := rot317_product_nonzero hP
      (Z.sim a).2 (Z.sim b).2 (Z.sim c).2 (Z.sim d).2 hr0 hr v
    have hpoint (v : ℂˣ) :
        F (Z.index (u*v)) (Z.L a * Z.L b) (Z.L c * Z.L d) =
          F (Z.index v) (Z.L (u*a) * Z.L (u*b)) (Z.L (u*c) * Z.L (u*d)) := by
      obtain ⟨k, hk, hf⟩ := rot317_transport Z v u
      have hn' : form (Z.index v) (Z.L (u*a)) * form (Z.index v) (Z.L (u*b)) ≠ 0 ∨
          form (Z.index v) (Z.L (u*c)) * form (Z.index v) (Z.L (u*d)) ≠ 0 := by
        rcases hn (Z.index (u*v)) with hab | hcd
        · left; intro hz; apply hab
          rw [hf a, hf b]
          calc
            _ = (k*k) * (form (Z.index v) (Z.L (u*a)) * form (Z.index v) (Z.L (u*b))) := by ring
            _ = 0 := by rw [hz, mul_zero]
        · right; intro hz; apply hcd
          rw [hf c, hf d]
          calc
            _ = (k*k) * (form (Z.index v) (Z.L (u*c)) * form (Z.index v) (Z.L (u*d))) := by ring
            _ = 0 := by rw [hz, mul_zero]
      rw [h.prod _ _ _ _ _ (Z.sim a).2 (Z.sim b).2 (Z.sim c).2 (Z.sim d).2 (hn _),
        h.prod _ _ _ _ _ (Z.sim (u*a)).2 (Z.sim (u*b)).2 (Z.sim (u*c)).2 (Z.sim (u*d)).2 hn']
      congr 1
      rw [hf a, hf b, hf c, hf d]
      calc
        _ = ((k*k) * (form (Z.index v) (Z.L (u*a)) * form (Z.index v) (Z.L (u*b)))) /
          ((k*k) * (form (Z.index v) (Z.L (u*c)) * form (Z.index v) (Z.L (u*d)))) := by ring
        _ = _ := mul_div_mul_left _ _ (mul_ne_zero hk hk)
    rw [hpoint t, hpoint s]

theorem rotates {P : RP} (hP : QuadP P) (Z : Chart P) {K : Type} [Field K]
    {D : ℝ → K} {F : OnePoint ℝ → RP → RP → K} (h : DataF D F) : Rotates Z F := by
  intro t s u
  constructor
  · intro a b
    exact rot317_linear Z h t s u a b
  · intro a b
    simpa only [Z.one, mul_one] using
      rot317_quadratic hP Z h t s u a b (a*b) 1 (by simp)

end Mo317

namespace Mo317
open Polynomial

private theorem glue317_const_left {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (r : ℝ) (a : RP) : B (C r) a = 0 := by
  rw [hb.inv, hb.const, neg_zero]

private theorem glue317_mul_left {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (a b c : RP) (ha : a ≠ 0) (hb' : b ≠ 0) :
    B (a*b) c = B a c + B b c := by
  rw [hb.inv, hb.mul _ _ _ ha hb', neg_add, ← hb.inv a c, ← hb.inv b c]

private theorem glue317_C_left {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (a b : RP) (r : ℝ) (hr : r ≠ 0) :
    B (C r * a) b = B a b := by
  by_cases ha : a = 0
  · simp [ha]
  rw [glue317_mul_left hb _ _ _ (by simpa using hr) ha,
    glue317_const_left hb, zero_add]

private theorem glue317_C_right {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (a b : RP) (r : ℝ) (hr : r ≠ 0) :
    B a (C r * b) = B a b := by
  rw [hb.inv, glue317_C_left hb _ _ _ hr, ← hb.inv a b]

private theorem glue317_norm_left {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (a b : RP) : B (normalize a) b = B a b := by
  classical
  rw [normalize_apply, Polynomial.coe_normUnit, mul_comm]
  exact glue317_C_left hb _ _ _ (normUnit a.leadingCoeff).ne_zero

private theorem glue317_all_zero {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (b : RP)
    (hz : ∀ a : RP, a.Monic → Irreducible a → B a b = 0) : ∀ a, B a b = 0 := by
  intro a
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => simpa using glue317_const_left hb 0 b
  | unit u hu =>
    obtain ⟨r, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact glue317_const_left hb r b
  | mul a i ha hi ih =>
    rw [glue317_mul_left hb _ _ _ hi.ne_zero ha, ih, add_zero]
    rw [← glue317_norm_left hb i b]
    exact hz _ (monic_normalize hi.ne_zero) ((normalize_associated i).symm.irreducible hi)

private theorem glue317_linear_irred {a : RP} (ha : a.Monic) (hd : a.natDegree = 1) :
    Irreducible a := by
  apply irreducible_of_degree_eq_one
  rw [degree_eq_natDegree ha.ne_zero, hd]
  norm_num

private theorem glue317_small_eval {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (P : RP) (w : RP → V)
    (ws : ∀ a, SmallP a → ∀ r : ℝ, r ≠ 0 → w (C r * a) = w a)
    (wc : ∀ r, w (C r) = 0)
    (hl : ∀ a : RP, a.Monic → a.natDegree = 1 → B a P = w a) :
    ∀ a, SmallP a → B a P = w a := by
  intro a ha
  by_cases hd : a.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd, glue317_const_left hb, wc]
  have hd : a.natDegree = 1 := by have := ha.2; omega
  have hc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha.1
  let A := a * C a.leadingCoeff⁻¹
  have hA : A.Monic := monic_mul_leadingCoeff_inv ha.1
  have hD : A.natDegree = 1 := by
    dsimp [A]; rw [natDegree_mul_C (inv_ne_zero hc), hd]
  have he : a = C a.leadingCoeff * A := by
    dsimp [A]
    rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
  calc
    B a P = B A P := by rw [he, glue317_C_left hb _ _ _ hc]
    _ = w A := hl A hA hD
    _ = w a := by rw [he, ws A ⟨hA.ne_zero, by omega⟩ _ hc]

private theorem glue317_small_zero {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (b : RP)
    (hl : ∀ a : RP, a.Monic → a.natDegree = 1 → B a b = 0) :
    ∀ a, SmallP a → B a b = 0 :=
  glue317_small_eval hb b (fun _ => 0) (by intros; rfl) (by intros; rfl) hl

private theorem glue317_split_zero {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (b : RP)
    (hs : ∀ a, SmallP a → B a b = 0) : ∀ a, SplitP a → B a b = 0 := by
  rintro a ⟨x,y,hx,hy,rfl⟩
  rw [glue317_mul_left hb _ _ _ hx.1 hy.1, hs x hx, hs y hy, add_zero]

private theorem glue317_split_ne {a : RP} (ha : SplitP a) : a ≠ 0 := by
  obtain ⟨x,y,hx,hy,rfl⟩ := ha
  exact mul_ne_zero hx.1 hy.1

private theorem glue317_small_split {a : RP} (ha : SmallP a) : SplitP a := by
  exact ⟨a,1,ha,⟨one_ne_zero, by simp⟩, (mul_one a).symm⟩

private theorem glue317_pow_left {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) (a b : RP) (ha : a ≠ 0) (n : ℕ) :
    B (a^n) b = n • B a b := by
  induction n with
  | zero => simpa using glue317_const_left hb 1 b
  | succ n ih => rw [pow_succ, glue317_mul_left hb _ _ _ (pow_ne_zero _ ha) ha, ih,
      succ_nsmul]

private theorem glue317_wedge_power {V : Type} [AddCommGroup V]
    {B : RP → RP → V} (hb : Pairing B) {p : ℕ} (kill : ∀ v : V, p • v = 0) :
    wedge B (X^p) 1 = 0 := by
  unfold wedge
  rw [glue317_pow_left hb _ _ (X_ne_zero) p, kill]
  have hr : B (X^p-1) 1 = 0 := by simpa using hb.const (X^p-1) 1
  have hl : B 1 (X^p) = 0 := by simpa using glue317_const_left hb 1 (X^p)
  rw [hr, hl, add_zero, add_zero]

theorem linPair {V : Type} [AddCommGroup V] {F : RP → RP → V} (h : Law F) :
    ∃ B, LinearPair F B := by
  classical
  let f : RP → RP → V := fun a b => if a.natDegree = 1 ∧ b.natDegree = 1 then F b a else 0
  have fi : ∀ a b, f a b = -f b a := by
    intro a b
    dsimp [f]
    by_cases ha : a.natDegree = 1 <;> by_cases hb : b.natDegree = 1 <;>
      simp [ha, hb, h.inv b a]
  have fs : ∀ a, f a a = 0 := by intro a; simp [f, h.self]
  obtain ⟨B,hB,eB⟩ := makePair f fi fs
  have hG := subtractLaw h hB
  have gm : ∀ a b : RP, a.Monic → b.Monic → a.natDegree = 1 → b.natDegree = 1 →
      F a b - wedge B a b = 0 := by
    intro a b ha hb da db
    have ec : a-b = C (a.coeff 0 - b.coeff 0) := by
      calc
        a-b = (X + C (a.coeff 0)) - (X + C (b.coeff 0)) :=
          congrArg₂ (fun x y : RP => x-y) (ha.eq_X_add_C da) (hb.eq_X_add_C db)
        _ = C (a.coeff 0 - b.coeff 0) := by rw [C_sub]; ring
    have eb : B b a = F a b := by
      rw [eB b a hb (glue317_linear_irred hb db) ha (glue317_linear_irred ha da)]
      simp [f, da, db]
    rw [wedge, ec, hB.const, glue317_const_left hB, eb]
    abel
  have gs := smallLaw hG gm
  refine ⟨B,hB,?_,?_,splitLaw hG gs⟩
  · intro a P hP
    apply glue317_all_zero hB P _ a
    intro b hb ib
    rw [eB b P hb ib hP.1 hP.2.1]
    simp [f, hP.2.2]
  · intro a b ha hb
    exact sub_eq_zero.mp (gs a b ha hb)

theorem glueLaw {V : Type} [AddCommGroup V] {p : ℕ} (hp : p ≠ 0)
    (kill : ∀ v : V, p • v = 0) {F : RP → RP → V} (h : Law F) (s : SplitZero F)
    (q : ∀ P, QuadP P → CharQuad F P) : F (X^p) 1 = 0 := by
  classical
  have qw : ∀ P, ∃ w : RP → V, QuadP P →
      (∀ a, SmallP a → ∀ r : ℝ, r ≠ 0 → w (C r * a) = w a) ∧
      (∀ r, w (C r) = 0) ∧
      ∀ a b c d, SmallP a → SmallP b → SmallP c → SmallP d →
        (∃ r, a*b-c*d = C r * P) → F (a*b) (c*d) = w a + w b - (w c + w d) := by
    intro P
    by_cases hP : QuadP P
    · obtain ⟨w,hw⟩ := q P hP
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => 0, fun h' => (hP h').elim⟩
  choose w hw using qw
  let f : RP → RP → V := fun a b =>
    if a.natDegree = 1 ∧ b.natDegree = 2 then w b a
    else if a.natDegree = 2 ∧ b.natDegree = 1 then -w a b else 0
  have fi : ∀ a b, f a b = -f b a := by
    intro a b
    dsimp [f]
    by_cases a1 : a.natDegree = 1 <;> by_cases a2 : a.natDegree = 2 <;>
      by_cases b1 : b.natDegree = 1 <;> by_cases b2 : b.natDegree = 2 <;>
      (first | omega | simp [a1,a2,b1,b2])
  have fs : ∀ a, f a a = 0 := by
    intro a
    dsimp [f]
    have h12 : ¬ (a.natDegree = 1 ∧ a.natDegree = 2) := by omega
    have h21 : ¬ (a.natDegree = 2 ∧ a.natDegree = 1) := by omega
    simp [h12,h21]
  obtain ⟨B,hB,eB⟩ := makePair f fi fs
  have bss : ∀ a b, SmallP a → SmallP b → B a b = 0 := by
    intro a b ha hb
    apply glue317_small_zero hB b _ a ha
    intro A hA dA
    rw [hB.inv]
    suffices B b A = 0 by rw [this, neg_zero]
    apply glue317_small_zero hB A _ b hb
    intro D hD dD
    rw [eB D A hD (glue317_linear_irred hD dD) hA (glue317_linear_irred hA dA)]
    simp [f,dA,dD]
  have btt : ∀ a b, SplitP a → SplitP b → B a b = 0 := by
    intro a b ha hb
    apply glue317_split_zero hB b _ a ha
    intro x hx
    rw [hB.inv]
    suffices B b x = 0 by rw [this,neg_zero]
    exact glue317_split_zero hB x (fun y hy => bss y x hy hx) b hb
  have bsp : ∀ a P, SmallP a → QuadP P → B a P = w P a := by
    intro a P ha hP
    apply glue317_small_eval hB P (w P) (hw P hP).1 (hw P hP).2.1 _ a ha
    intro A hA dA
    rw [eB A P hA (glue317_linear_irred hA dA) hP.1 hP.2.1]
    simp [f,dA,hP.2.2]
  let G := fun a b => F a b - wedge B a b
  have hG : Law G := subtractLaw h hB
  have sG : SplitZero G := by
    intro a b ha hb hc
    dsimp [G]
    rw [s a b ha hb hc]
    simp [wedge,btt a (a-b) ha hc,btt (a-b) b hc hb,btt b a hb ha]
  have qG : ∀ a b P, SplitP a → SplitP b → QuadP P → ∀ r : ℝ,
      a-b = C r * P → G a b = 0 := by
    intro a b P ha hb hP r he
    by_cases hr : r = 0
    · have hab : a = b := sub_eq_zero.mp (by simpa [hr] using he)
      rw [hab]; exact hG.self b
    obtain ⟨x,y,hx,hy,rfl⟩ := ha
    obtain ⟨z,t,hz,ht,rfl⟩ := hb
    have hf := (hw P hP).2.2 x y z t hx hy hz ht ⟨r,he⟩
    have ep : B (x*y) P = w P x + w P y := by
      rw [glue317_mul_left hB _ _ _ hx.1 hy.1,bsp x P hx hP,bsp y P hy hP]
    have eq : B (z*t) P = w P z + w P t := by
      rw [glue317_mul_left hB _ _ _ hz.1 ht.1,bsp z P hz hP,bsp t P ht hP]
    have ez : B (z*t) (x*y) = 0 :=
      btt _ _ ⟨z,t,hz,ht,rfl⟩ ⟨x,y,hx,hy,rfl⟩
    dsimp [G]
    rw [hf,wedge,he,glue317_C_right hB _ _ _ hr,glue317_C_left hB _ _ _ hr,
      hB.inv P (z*t),ep,eq,ez]
    abel
  let f' : RP → RP → V := fun a b => if QuadP a ∧ QuadP b then G b a else 0
  have fi' : ∀ a b, f' a b = -f' b a := by
    intro a b
    by_cases ha : QuadP a <;> by_cases hb : QuadP b <;> simp [f',ha,hb,hG.inv b a]
  have fs' : ∀ a, f' a a = 0 := by intro a; simp [f',hG.self]
  obtain ⟨D,hD,eD⟩ := makePair f' fi' fs'
  have dsmall : ∀ a b, SmallP a → D a b = 0 := by
    intro a b ha
    apply glue317_small_zero hD b _ a ha
    intro A hA dA
    rw [hD.inv]
    suffices D b A = 0 by rw [this,neg_zero]
    apply glue317_all_zero hD A _ b
    intro J hJ iJ
    rw [eD J A hJ iJ hA (glue317_linear_irred hA dA)]
    have hn : ¬ QuadP A := by intro hh; have := hh.2.2; omega
    simp [f',hn]
  have dsplit : ∀ a b, SplitP a → D a b = 0 := by
    intro a b ha
    exact glue317_split_zero hD b (fun x hx => dsmall x b hx) a ha
  have dw : ∀ a b, SplitP a → SplitP b → wedge D a b = 0 := by
    intro a b ha hb
    have hab : D (a-b) b = 0 := by rw [hD.inv,dsplit b (a-b) hb,neg_zero]
    simp [wedge,dsplit a (a-b) ha,hab,dsplit b a hb]
  let H := fun a b => G a b - wedge D a b
  have hH : Law H := subtractLaw hG hD
  have sH : SplitZero H := by
    intro a b ha hb hc
    dsimp [H]
    rw [sG a b ha hb hc,dw a b ha hb,sub_self]
  have qH : ∀ a b P, SplitP a → SplitP b → QuadP P → ∀ r : ℝ,
      a-b = C r * P → H a b = 0 := by
    intro a b P ha hb hP r he
    dsimp [H]
    rw [qG a b P ha hb hP r he,dw a b ha hb,sub_self]
  have mH : ∀ a b, QuadP a → QuadP b → H a b = 0 := by
    intro a b ha hb
    by_cases he : a = b
    · rw [he]; exact hH.self b
    have hs : SmallP (a-b) := by
      refine ⟨sub_ne_zero.mpr he, ?_⟩
      have ht := Polynomial.IsMonicOfDegree.natDegree_sub_lt (by decide : (2:ℕ) ≠ 0)
        (show a.IsMonicOfDegree 2 from ⟨ha.2.2,ha.1⟩)
        (show b.IsMonicOfDegree 2 from ⟨hb.2.2,hb.1⟩)
      omega
    have e1 : D a (a-b) = 0 := by rw [hD.inv,dsmall (a-b) a hs,neg_zero]
    have e2 : D (a-b) b = 0 := dsmall _ _ hs
    have e3 : D b a = G a b := by
      rw [eD b a hb.1 hb.2.1 ha.1 ha.2.1]
      simp [f',ha,hb]
    dsimp [H]
    simp [wedge,e1,e2,e3]
  have hh := high hH (lowLaw hH sH qH mH) (X^p) 1
    (pow_ne_zero _ X_ne_zero) one_ne_zero
  dsimp [H,G] at hh
  rw [glue317_wedge_power hB kill,glue317_wedge_power hD kill,sub_zero,sub_zero] at hh
  exact hh

end Mo317

namespace Mo317
open Polynomial
noncomputable section
variable {P : RP} {K : Type} [Field K] {B B' : RP → RP → K}

private theorem bRight (h : Pairing B) (a b : RP) (r : ℝ) (hr : r ≠ 0) :
    B a (C r * b) = B a b := by
  by_cases hb : b = 0
  · rw [hb, mul_zero]
  rw [h.mul _ _ _ (C_ne_zero.mpr hr) hb, h.const, zero_add]

private theorem bLeft (h : Pairing B) (a b : RP) (r : ℝ) (hr : r ≠ 0) :
    B (C r * a) b = B a b := by
  rw [h.inv, bRight h _ _ _ hr, ← h.inv]

private theorem bProd (h : Pairing B) (a b d : RP) (ha : a ≠ 0) (hb : b ≠ 0) :
    B (a*b) d = B a d + B b d := by
  rw [h.inv, h.mul d a b ha hb, neg_add, ← h.inv, ← h.inv]

private theorem bDiff (h : Pairing B) (h' : Pairing B') :
    Pairing (fun a b => B a b - B' a b) := by
  constructor
  · intro a b
    rw [h.inv a b, h'.inv a b]
    abel
  · intro a
    rw [h.self, h'.self, sub_self]
  · intro a x
    rw [h.const, h'.const, sub_self]
  · intro a b c hb hc
    rw [h.mul a b c hb hc, h'.mul a b c hb hc]
    abel

private theorem scaledConst (Z : Chart P) (u a : ℂˣ) (r : ℝ)
    (h : Z.L a = C r) : Z.L (u*a) = C r * Z.L u := by
  simpa only [mul_one] using Z.mul u a 1 r (by rw [Z.one, mul_one, h])

set_option maxHeartbeats 1800000 in
private theorem bShift (Z : Chart P) (h : Pairing B) (h' : Pairing B') (u : ℂˣ)
    (transport : ∀ a b, wedge B' (Z.L a) (Z.L b) = wedge B (Z.L (u*a)) (Z.L (u*b)))
    (a b : ℂˣ) :
    B (Z.L (u*a)) (Z.L (u*b)) =
      B' (Z.L a) (Z.L b) + B (Z.L (u*a)) (Z.L u) - B (Z.L (u*b)) (Z.L u) := by
  have reduced (x y : ℂˣ) (s : ℝ) (eq : Z.L x - Z.L y = C s) :
      B (Z.L (u*x)) (Z.L (u*y)) =
        B' (Z.L x) (Z.L y) + B (Z.L (u*x)) (Z.L u) - B (Z.L (u*y)) (Z.L u) := by
    by_cases hs : s = 0
    · rw [hs, map_zero] at eq
      have e := sub_eq_zero.mp eq
      have eu : Z.L (u*x) = Z.L (u*y) := by
        simpa using Z.mul u x y 1 (by simp [e])
      rw [e, eu, h.self, h'.self]
      abel
    obtain ⟨z, hz⟩ := Z.lift (C s) ⟨C_ne_zero.mpr hs, by simp⟩
    have ed := Z.sub u x y z (eq.trans hz.symm)
    rw [scaledConst Z u z s hz] at ed
    have tr := transport x y
    unfold wedge at tr
    rw [eq, ed, h'.const, h'.inv (C s), h'.const, h'.inv (Z.L y) (Z.L x),
      bRight h _ _ s hs, bLeft h _ _ s hs, h.inv (Z.L u) (Z.L (u*y)),
      h.inv (Z.L (u*y)) (Z.L (u*x))] at tr
    linear_combination tr
  obtain ⟨A, a₀, ea⟩ := exists_eq_X_add_C_of_natDegree_le_one (Z.sim a).2
  obtain ⟨D, b₀, eb⟩ := exists_eq_X_add_C_of_natDegree_le_one (Z.sim b).2
  by_cases ha : A = 0
  · simp only [ha, map_zero, zero_mul, zero_add] at ea
    have hn : a₀ ≠ 0 := fun e => (Z.sim a).1 (by rw [ea, e, map_zero])
    rw [scaledConst Z u a a₀ ea, ea, bLeft h _ _ _ hn, bLeft h _ _ _ hn, h.self,
      h'.inv (C a₀), h'.const, h.inv (Z.L u) (Z.L (u*b))]
    abel
  by_cases hb : D = 0
  · simp only [hb, map_zero, zero_mul, zero_add] at eb
    have hn : b₀ ≠ 0 := fun e => (Z.sim b).1 (by rw [eb, e, map_zero])
    rw [scaledConst Z u b b₀ eb, eb, bRight h _ _ _ hn, bLeft h _ _ _ hn, h.self, h'.const]
    abel
  let r := A / D
  have hr : r ≠ 0 := div_ne_zero ha hb
  obtain ⟨y, ey⟩ := Z.lift (C r * Z.L b)
    ⟨mul_ne_zero (C_ne_zero.mpr hr) (Z.sim b).1, by
      apply le_trans natDegree_mul_le
      simpa using (Z.sim b).2⟩
  have he : Z.L a - Z.L y = C (a₀ - r*b₀) := by
    rw [ey, ea, eb, mul_add (C r), ← mul_assoc (C r), ← map_mul, show r*D=A from div_mul_cancel₀ _ hb,
      map_sub, map_mul]
    ring
  have aux := reduced a y _ he
  rw [Z.mul u y b r ey, ey, bRight h _ _ _ hr, bRight h' _ _ _ hr, bLeft h _ _ _ hr] at aux
  exact aux

private theorem bQuad (h : Pairing B) (hP : QuadP P) (hz : ∀ a, B a P = 0)
    (a b : RP) (he : ∃ r, a-b = C r * P) : wedge B a b = B b a := by
  obtain ⟨r, hr⟩ := he
  have aux (x : RP) : B x (a-b) = 0 := by
    rw [hr]
    by_cases hr' : r = 0
    · rw [hr', map_zero, zero_mul, ← C_0, h.const]
    rw [bRight h _ _ _ hr', hz]
  rw [wedge, aux, h.inv (a-b) b, aux, neg_zero, zero_add, zero_add]

def CoB (f : ℂˣ → ℂˣ → K) : Prop :=
  ∃ w : ℂˣ → K, ∀ a b, f a b = w a + w b - w (a*b)

/- 同时平移两个特殊化点时，二次因子所给的二余循环只改变一个余边界。
这里要一起计入一次多项式的配对在坐标变换下产生的修正。 -/
set_option maxHeartbeats 1800000 in
private theorem cbStep (Z : Chart P) (hP : QuadP P) (h : Pairing B) (h' : Pairing B')
    (hz : ∀ a, B a P = 0) (hz' : ∀ a, B' a P = 0)
    (u : ℂˣ)
    (transport : ∀ a b, wedge B' (Z.L a) (Z.L b) = wedge B (Z.L (u*a)) (Z.L (u*b)))
    (G H : RP → RP → K)
    (transF : ∀ a b, H (Z.L a * Z.L b) (Z.L (a*b)) =
      G (Z.L (u*a) * Z.L (u*b)) (Z.L (u*(a*b)) * Z.L u))
    (R : RP → RP → K) (eR : ∀ a b, R a b = G a b - wedge B a b)
    (cy : Cyc (relE Z R))
    (tr : ∀ a b c d, a*b=c*d → R (Z.L a * Z.L b) (Z.L c * Z.L d) =
          relE Z R a b - relE Z R c d) :
    CoB (fun a b => relE Z (fun x y => H x y - wedge B' x y) a b - relE Z R a b) := by
  let E := relE Z R
  let U := fun x => B (Z.L (u*x)) (Z.L u)
  refine ⟨fun x => -E u x - (U x + U x), ?_⟩
  intro a b
  have e : (u*a)*(u*b)=u*(a*b)*u := by ac_rfl
  have j := tr (u*a) (u*b) (u*(a*b)) u e
  rw [eR, bQuad h hP hz _ _ ((Z.diff ..).mp e),
    bProd h _ _ _ (Z.sim _).1 (Z.sim _).1,
    h.mul _ _ _ (Z.sim _).1 (Z.sim _).1, h.mul _ _ _ (Z.sim _).1 (Z.sim _).1,
    bShift Z h h' u transport (a*b) a, bShift Z h h' u transport (a*b) b,
    h.inv (Z.L u) (Z.L (u*a)), h.inv (Z.L u) (Z.L (u*b))] at j
  have i := cy.2 u a (u*b)
  rw [show a*(u*b)=u*(a*b) by ac_rfl, cy.1 u (u*(a*b)), mul_comm u b] at i
  have k := cy.2 a b u
  rw [cy.1 (a*b) u, cy.1 b u] at k
  rw [mul_comm b u] at i k
  change H _ _ - wedge B' (Z.L a * Z.L b) (Z.L (a*b)) - relE Z R a b = _
  have ep := (Z.diff a b (a*b) 1).mp (by simp)
  rw [Z.one, mul_one] at ep
  rw [transF, bQuad h' hP hz' _ _ ep, h'.mul _ _ _ (Z.sim _).1 (Z.sim _).1]
  dsimp only [E,U]
  linear_combination j + i - k

/- 把 t/s 写成 u 的 p 次幂。在 s, us, …, u^p s 上逐段相加。
模余边界每步相同，故总和是 p 倍，从而为零。 -/
set_option maxHeartbeats 1800000 in
private theorem cbGlobal {p : ℕ} (hp : p ≠ 0) (kill : ∀ x : K, p • x = 0)
    (E : ℂˣ → ℂˣ → ℂˣ → ℂˣ → K)
    (add : ∀ t s v a b, E t v a b = E t s a b + E s v a b)
    (step : ∀ t s u, CoB (fun a b => E (u*t) (u*s) a b - E t s a b)) (t s : ℂˣ) :
    CoB (E t s) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (↑(t/s) : ℂ) (Nat.pos_of_ne_zero hp)
  have hn : z ≠ 0 := by
    intro h
    exact (t/s).ne_zero (by rw [← hz, h, zero_pow hp])
  let u : ℂˣ := Units.mk0 z hn
  have hu : u^p = t/s := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hz
  have iter (n : ℕ) : CoB (fun a b => E (u^n*s) s a b - n • E (u*s) s a b) := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0, ?_⟩
      intro a b
      simp only [pow_zero, one_mul, zero_smul, sub_zero, zero_add]
      have hh := add s s s a b
      linear_combination -hh
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := step (u*s) s (u^n)
      refine ⟨fun x => v x + w x, ?_⟩
      intro a b
      dsimp only at hv hw ⊢
      have hw' := hw a b
      rw [pow_succ, mul_assoc, succ_nsmul, add (u^n*(u*s)) (u^n*s) s]
      linear_combination hv a b + hw'
  simpa only [hu, div_mul_cancel, kill, sub_zero] using iter p

private theorem injL (Z : Chart P) : Function.Injective Z.L := by
  intro a b he
  have e := (Z.diff a 1 b 1).mpr ⟨0, by rw [he, sub_self, map_zero, zero_mul]⟩
  simpa only [mul_one] using e

set_option maxHeartbeats 1800000 in
private theorem charOfCob {p : ℕ} (hp : p ≠ 0) (kill : ∀ x : K, p • x = 0)
    (roots : ∀ a : ℝ, ∃ b : ℝ, b^p = a)
    (Z : Chart P) (R : RP → RP → K) (h : Law R)
    (tr : ∀ a b c d, a*b=c*d → R (Z.L a * Z.L b) (Z.L c * Z.L d) =
          relE Z R a b - relE Z R c d) (hc : CoB (relE Z R)) : CharQuad R P := by
  classical
  obtain ⟨v, hv⟩ := hc
  have add (a b : ℂˣ) (r : ℝ) (hr : Z.L b = C r) : v (a*b) = v a + v b := by
    have he := hv a b
    rw [relE, scaledConst Z a b r hr, hr, mul_comm (Z.L a), h.self] at he
    exact (sub_eq_zero.mp he.symm).symm
  have zer (a : ℂˣ) (r : ℝ) (hr : Z.L a = C r) : v a = 0 := by
    obtain ⟨d, hd⟩ := roots r
    have nd : d ≠ 0 := by
      intro h0
      apply (Z.sim a).1
      rw [hr, ← hd, h0, zero_pow hp, map_zero]
    obtain ⟨b, hb⟩ := Z.lift (C d) ⟨C_ne_zero.mpr nd, by simp⟩
    have hpow (n : ℕ) : Z.L (b^n) = C (d^n) ∧ v (b^n) = n • v b := by
      induction n with
      | zero =>
        have hh := add 1 1 1 (by rw [Z.one, map_one])
        simp only [mul_one] at hh
        have hh' : v 1 = 0 := by linear_combination -hh
        simp only [pow_zero, Z.one, map_one, zero_smul, hh', and_self]
      | succ n ih =>
        rw [pow_succ, scaledConst Z _ _ _ hb, ih.1, ← map_mul, ← pow_succ', add _ _ _ hb,
          ih.2, succ_nsmul]
        exact ⟨rfl, rfl⟩
    have ha : a = b^p := injL Z (by rw [hr, (hpow p).1, hd])
    rw [ha, (hpow p).2, kill]
  let w := fun A : RP => if hs : SmallP A then v (Z.lift A hs).choose else 0
  have hw (a : ℂˣ) : w (Z.L a) = v a := by
    dsimp only [w]
    rw [dif_pos (Z.sim a), injL Z (Z.lift _ (Z.sim a)).choose_spec]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro A hA r hr
    obtain ⟨a, rfl⟩ := Z.lift A hA
    obtain ⟨b, hb⟩ := Z.lift (C r) ⟨C_ne_zero.mpr hr, by simp⟩
    rw [← scaledConst Z a b r hb, hw, hw, add _ _ _ hb, zer b r hb, add_zero]
  · intro r
    by_cases hs : SmallP (C r)
    · obtain ⟨a, ha⟩ := Z.lift _ hs
      rw [← ha, hw, zer a r ha]
    · exact dif_neg hs
  · intro A B C' D hA hB hC hD he
    obtain ⟨a,rfl⟩ := Z.lift _ hA
    obtain ⟨b,rfl⟩ := Z.lift _ hB
    obtain ⟨c,rfl⟩ := Z.lift _ hC
    obtain ⟨d,rfl⟩ := Z.lift _ hD
    have eq := (Z.diff ..).mpr he
    rw [tr _ _ _ _ eq, hv, hv, eq, hw, hw, hw, hw]
    abel

private theorem lpDiff {A G : RP → RP → K} (h : LinearPair A B) (h' : LinearPair G B') :
    LinearPair (fun a b => A a b - G a b) (fun a b => B a b - B' a b) := by
  refine ⟨bDiff h.1 h'.1, ?_, ?_, ?_⟩
  · intro a q hq
    dsimp only
    rw [h.2.1 a q hq, h'.2.1 a q hq, sub_self]
  · intro a b ha hb
    dsimp only
    rw [h.2.2.1 a b ha hb, h'.2.2.1 a b ha hb]
    dsimp only [wedge]
    ring
  · intro a b ha hb hc
    have hh := h.2.2.2 a b ha hb hc
    have hj := h'.2.2.2 a b ha hb hc
    unfold wedge at *
    linear_combination hh - hj

set_option maxHeartbeats 1800000 in
private theorem qLaw {p : ℕ} (hp : p ≠ 0) (kill : ∀ x : K, p • x = 0)
    (roots : ∀ a : ℝ, ∃ b : ℝ, b^p = a)
    (hP : QuadP P) (Z : Chart P)
    {D : ℝ → K} {F : OnePoint ℝ → RP → RP → K} (hf : DataF D F)
    (rot : Rotates Z F) (s₀ : OnePoint ℝ) (A : OnePoint ℝ → RP → RP → K)
    (lp : ∀ t, LinearPair (fun a b => F t a b - F s₀ a b) (A t))
    (v : OnePoint ℝ) :
    CharQuad (fun a b => F v a b - F s₀ a b - wedge (fun x y => A v x y - A s₀ x y) a b) P := by
  let G := fun (t s : ℂˣ) a b => F (Z.index t) a b - F (Z.index s) a b
  let M := fun (t s : ℂˣ) a b => A (Z.index t) a b - A (Z.index s) a b
  let R := fun (t s : ℂˣ) a b => G t s a b - wedge (M t s) a b
  have lm (t s : ℂˣ) : LinearPair (G t s) (M t s) := by
    simpa only [sub_sub_sub_cancel_right] using lpDiff (lp (Z.index t)) (lp (Z.index s))
  have law (t s : ℂˣ) : Law (R t s) := subtractLaw (hf.law _ _) (lm t s).1
  have cyc (t s) := relCyc hP Z (law t s) (lm t s).2.2.2
  have tr (t s) := relTrans hP Z (law t s) (lm t s).2.2.2
  let E := fun t s => relE Z (R t s)
  have step (t s u : ℂˣ) : CoB (fun a b => E (u*t) (u*s) a b - E t s a b) := by
    have l := lm t s
    have l' := lm (u*t) (u*s)
    refine cbStep Z hP l.1 l'.1 (fun a => l.2.1 a _ hP) (fun a => l'.2.1 a _ hP)
      u ?_ (G t s) (G (u*t) (u*s)) (rot t s u).2 (R t s) (fun _ _ => rfl) (cyc t s) (tr t s)
    intro a b
    rw [← l'.2.2.1 _ _ (Z.sim a) (Z.sim b), ← l.2.2.1 _ _ (Z.sim _) (Z.sim _)]
    exact (rot t s u).1 a b
  have add (t s w a b) : E t w a b = E t s a b + E s w a b := by
    dsimp only [E, relE, R, G, M, wedge]
    abel
  obtain ⟨t, ht⟩ := Z.surj v
  obtain ⟨s, hs⟩ := Z.surj s₀
  have cq := charOfCob hp kill roots Z (R t s) (law t s) (tr t s) (cbGlobal hp kill E add step t s)
  simpa only [R, G, M, ht, hs] using cq

/- 在两个实点之间比较同一个五项函数。先扣去一次因子间的配对，
再对每个不可约二次因子消去相对余循环，最后代入 X^p。 -/
set_option maxHeartbeats 1800000 in
private theorem fiveEval {p : ℕ} (hp : p ≠ 0) (kill : ∀ x : K, p • x = 0)
    (roots : ∀ a : ℝ, ∃ b : ℝ, b^p = a)
    {D : ℝ → K} {F : OnePoint ℝ → RP → RP → K} (hf : DataF D F) (hz : D 0 = 0) (x : ℝ) :
    D x = 0 := by
  obtain ⟨y,rfl⟩ := roots x
  let s := ((0 : ℝ) : OnePoint ℝ)
  let t := (y : OnePoint ℝ)
  choose A hA using fun v => linPair (hf.law v s)
  let M := fun a b => A t a b - A s a b
  let G := fun a b => F t a b - F s a b
  have h : LinearPair G M := by
    simpa only [sub_self, sub_zero] using lpDiff (hA t) (hA s)
  have q (Q : RP) (hq : QuadP Q) : CharQuad (fun a b => G a b - wedge M a b) Q := by
    obtain ⟨Z⟩ := makeChart Q hq
    exact qLaw hp kill roots hq Z hf (rotates hq Z hf) s A hA t
  have he := glueLaw hp kill (subtractLaw (hf.law t s) h.1) h.2.2.2 q
  have hpow (n : ℕ) (a : RP) : M a (X^n) = n • M a X := by
    induction n with
    | zero => rw [pow_zero, ← C_1, h.1.const, zero_smul]
    | succ n ih =>
      rw [pow_succ, h.1.mul _ _ _ (pow_ne_zero _ X_ne_zero) X_ne_zero, ih, succ_nsmul]
  have hw : wedge M (X^p) 1 = 0 := by
    rw [wedge, h.1.inv (X^p), hpow, kill, hpow, kill, ← C_1, h.1.const]
    abel
  rw [hw, sub_zero] at he
  change F (y : OnePoint ℝ) (X^p) 1 - F ((0 : ℝ) : OnePoint ℝ) (X^p) 1 = 0 at he
  rw [hf.eval y (X^p) 1 (by simp), hf.eval 0 (X^p) 1 (by simp)] at he
  simpa only [eval_pow, eval_X, eval_one, div_one, zero_pow hp, hz, sub_zero] using he

end
end Mo317

namespace Mo317
theorem extendAcyc {K : Type} [Field K] {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (hs : Function.Surjective π)
    (h : Acyc π.ker K) (hq : Acyc Q K) : Acyc G K := by
  letI : MulAction G Q := MulAction.compHom Q π
  have stab (x : Q) : MulAction.stabilizer G x = π.ker := by
    ext g
    change π g * x = x ↔ π g = 1
    exact mul_eq_right
  have stab' (x y : Q) : MulAction.stabilizer G (x,y) = π.ker := by
    ext g
    simp only [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]
    change (π g * x = x ∧ π g * y = y) ↔ π g = 1
    rw [mul_eq_right, mul_eq_right, and_self]
  have stab'' (x y z : Q) : MulAction.stabilizer G (x,y,z) = π.ker := by
    ext g
    simp only [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]
    change (π g * x = x ∧ π g * y = y ∧ π g * z = z) ↔ π g = 1
    simp only [mul_eq_right, and_self]
  refine descent_acyc (G := G) (X := Q) (K := K)
    (fun x => by rw [stab]; exact h)
    (fun x y => by rw [stab']; exact h)
    (fun x y z => by rw [stab'']; exact h) ?_ ?_ ?_
  · intro f hi hc
    have z := hq.1 f (by
      intro q
      obtain ⟨g,rfl⟩ := hs q
      exact hi g) hc
    exact ⟨fun _ => 0, fun _ _ => rfl, fun a b => by rw [z, sub_zero]⟩
  · intro f hi hc
    obtain ⟨u, hu, he⟩ := hq.2.1 f (by
      intro q
      obtain ⟨g,rfl⟩ := hs q
      exact hi g) hc
    exact ⟨u, fun g => hu (π g), he⟩
  · intro f hi hc
    obtain ⟨u, hu, he⟩ := hq.2.2 f (by
      intro q
      obtain ⟨g,rfl⟩ := hs q
      exact hi g) hc
    exact ⟨u, fun g => hu (π g), he⟩

end Mo317

namespace Mo317
private theorem fiveZero {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (D : ℝ → ZMod p) (hd : Five D) (x : ℝ) : D x = 0 := by
  have hpr : p.Prime := Fact.out
  have ho := hpr.odd_of_ne_two (by omega)
  have roots (a : ℝ) : ∃ b : ℝ, b^p = a := by
    by_cases ha : 0 ≤ a
    · exact ⟨a ^ ((p : ℝ)⁻¹), Real.rpow_inv_natCast_pow ha hpr.ne_zero⟩
    · refine ⟨-((-a) ^ ((p : ℝ)⁻¹)), ?_⟩
      rw [ho.neg_pow, Real.rpow_inv_natCast_pow (by linarith) hpr.ne_zero, neg_neg]
  have kill (z : ZMod p) : p • z = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨F,h,e,r⟩ := specialize hd
  exact fiveEval hpr.ne_zero kill roots (show DataF D F from ⟨h,e,r⟩) hd.1 x
end Mo317

open Mo317 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317327.main) := by
  rintro ⟨p,hp,ht,hn⟩
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have he : ((2 : ℕ) : ZMod p) = 0 := by simpa only [Nat.cast_ofNat] using h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) ht) ((CharP.cast_eq_zero_iff _ p 2).mp he)
  obtain ⟨h₁,h₂,h₃⟩ := stabilizers ht (fun {_} _ => abelAcyc ht) (fun {_ _} _ _ => extendAcyc)
  have e : Exact3 SL Pt (ZMod p) := normalizeSL h2 (crossRatio h2 (fiveZero ht))
  have h := ofCocycles (G := SL) (K := ZMod p) (descent h₁ h₂ h₃ e)
  exact not_nontrivial_iff_subsingleton.mpr h hn
