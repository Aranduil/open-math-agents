import OMAReductions.R_oeis_a349229_R1_H1_R1_H4_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
lemma Multiset.esymm_of_card_lt {R : Type*} [CommRing R] {a : Multiset R} {k : ℕ}
    (h : a.card < k) : a.esymm k = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty k h]
namespace OAI
namespace TPC
open Finset MvPolynomial
theorem QfR {s : ℕ} (x y : Fin s → ℚ)
    (hpower : ∀ j : ℕ, 1 ≤ j → j ≤ s → ∑ i, x i^j = ∑ i, y i^j) :
    ∀ k : ℕ, k ≤ s →
      eval x (esymm (Fin s) ℚ k) = eval y (esymm (Fin s) ℚ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hks
    by_cases hk : k=0
    · subst k
      simp
    have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have he (a : ℕ × ℕ) (ha : a ∈ (antidiagonal k).filter (fun a => a.1< k)) :
        eval x ((-1: MvPolynomial (Fin s) ℚ)^a.1 * esymm (Fin s) ℚ a.1 * psum (Fin s) ℚ a.2) =
          eval y ((-1: MvPolynomial (Fin s) ℚ)^a.1 * esymm (Fin s) ℚ a.1 * psum (Fin s) ℚ a.2) := by
      obtain ⟨ha,hak⟩ := mem_filter.mp ha
      have hab : a.1+a.2=k := mem_antidiagonal.mp ha
      have hp := hpower a.2 (by omega) (by omega)
      have hi := ih a.1 hak (by omega)
      simp only [map_mul,map_pow,map_neg,map_one]
      rw [hi]
      have heval : eval x (psum (Fin s) ℚ a.2) = eval y (psum (Fin s) ℚ a.2) := by
        simpa [psum] using hp
      rw [heval]
    have hsum := sum_congr rfl he
    have hx := congrArg (eval x) (mul_esymm_eq_sum (Fin s) ℚ k)
    have hy := congrArg (eval y) (mul_esymm_eq_sum (Fin s) ℚ k)
    simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum] at hx hy
    have heq : (k:ℚ)*eval x (esymm (Fin s) ℚ k) =
        (k:ℚ)*eval y (esymm (Fin s) ℚ k) := by
      rw [hx,hy]
      simpa only [map_mul,map_pow,map_neg,map_one] using
        congrArg (fun z : ℚ => (-1:ℚ)^(k+1)*z) hsum
    exact mul_left_cancel₀ (by exact_mod_cast hk : (k:ℚ)≠0) heq
theorem QfX {s : ℕ} (x y : Fin s → ℚ)
    (hpower : ∀ j : ℕ, 1 ≤ j → j ≤ s → ∑ i, x i^j = ∑ i, y i^j) :
    (univ.val.map x) = (univ.val.map y) := by
  let a : Multiset ℚ := univ.val.map x
  let b : Multiset ℚ := univ.val.map y
  have ha : a.card=s := by simp [a]
  have hb : b.card=s := by simp [b]
  have he : ∀ k : ℕ, a.esymm k=b.esymm k := by
    intro k
    by_cases hk : k ≤ s
    · have hx := aeval_esymm_eq_multiset_esymm (Fin s) ℚ k x
      have hy := aeval_esymm_eq_multiset_esymm (Fin s) ℚ k y
      rw [aeval_eq_eval] at hx hy
      exact hx.symm.trans ((QfR x y hpower k hk).trans hy)
    · rw [Multiset.esymm_of_card_lt (by omega : a.card< k),
        Multiset.esymm_of_card_lt (by omega : b.card< k)]
  have hprod : (a.map (fun t => Polynomial.X-Polynomial.C t)).prod =
      (b.map (fun t => Polynomial.X-Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,ha,hb]
    apply sum_congr rfl
    intro k _
    rw [he k]
  have hr := congrArg Polynomial.roots hprod
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using hr
noncomputable def QaJ {s N : ℕ} (x : Fin s → Fin N) (k : ℕ) :
    Finset (Fin s → Fin N) := by
  classical
  exact univ.filter (fun y => ∀ j ∈ Icc 1 k,
    (∑ i, ((x i).val+1)^j) = ∑ i, ((y i).val+1)^j)
@[simp] lemma Qbm {s N k : ℕ} {x y : Fin s → Fin N} :
    y ∈ QaJ x k ↔ ∀ j ∈ Icc 1 k,
      (∑ i, ((x i).val+1)^j) = ∑ i, ((y i).val+1)^j := by
  classical
  simp [QaJ]
lemma QfT {s N k : ℕ} (hsk : s ≤ k)
    (x y : Fin s → Fin N) (hy : y ∈ QaJ x k) :
    (List.ofFn y).Perm (List.ofFn x) := by
  classical
  have hp := Qbm.mp hy
  let v : Fin N → ℚ := fun a => (a.val:ℚ)+1
  have hv : Function.Injective v := by
    intro a b hab
    have he : (a.val:ℚ)=(b.val:ℚ) := add_right_cancel hab
    exact Fin.ext (by exact_mod_cast he)
  have hq : ∀ j : ℕ, 1 ≤ j → j ≤ s →
      (∑ i, v (y i)^j) = ∑ i, v (x i)^j := by
    intro j hj hjs
    have hh := (hp j (mem_Icc.mpr ⟨hj,hjs.trans hsk⟩)).symm
    dsimp only [v]
    exact_mod_cast hh
  have hm := QfX (fun i => v (y i)) (fun i => v (x i)) hq
  have hu : (univ:Finset (Fin s)).val=(List.finRange s:Multiset (Fin s)) := by
    apply Multiset.ext.mpr
    intro i
    simp
  apply Multiset.coe_eq_coe.mp
  rw [List.ofFn_eq_map,List.ofFn_eq_map,← Multiset.map_coe,← Multiset.map_coe,← hu]
  apply Multiset.map_injective hv
  simpa only [Multiset.map_map,Function.comp_def] using hm
theorem QfS {s N k : ℕ} (hsk : s ≤ k)
    (x : Fin s → Fin N) : (QaJ x k).card ≤ s.factorial := by
  classical
  let A := QaJ x k
  have hinj : Function.Injective (List.ofFn : (Fin s → Fin N) → List (Fin N)) :=
    List.ofFn_injective
  have hsub : A.image List.ofFn ⊆ (List.ofFn x).permutations.toFinset := by
    intro l hl
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr
      (QfT hsk x y hy))
  calc
    A.card = (A.image List.ofFn).card := (card_image_of_injective A hinj).symm
    _ ≤ ((List.ofFn x).permutations.toFinset).card := card_le_card hsub
    _ ≤ (List.ofFn x).permutations.length := List.toFinset_card_le _
    _ = s.factorial := by rw [List.length_permutations,List.length_ofFn]
noncomputable def Qab (s k N : ℕ) : ℕ :=
  ∑ x : Fin s → Fin N, (QaJ x k).card
theorem QfO {s k N : ℕ} (hsk : s ≤ k) :
    Qab s k N ≤ N^s*s.factorial := by
  unfold Qab
  calc
    _ ≤ ∑ _x : Fin s → Fin N, s.factorial :=
      sum_le_sum (fun x _ => QfS hsk x)
    _ = _ := by simp
lemma Qch (s k N : ℕ) : N^s ≤ Qab s k N := by
  classical
  have hx (x : Fin s → Fin N) : 1 ≤ (QaJ x k).card := by
    apply card_pos.mpr
    refine ⟨x,?_⟩
    simp [QaJ]
  unfold Qab
  calc
    _ = ∑ _x : Fin s → Fin N, 1 := by simp
    _ ≤ _ := sum_le_sum (fun x _ => hx x)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
noncomputable def Qac (k : ℕ) : Measure (Fin k → AddCircle (1:ℝ)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)
instance (k : ℕ) : IsProbabilityMeasure (Qac k) := by
  unfold Qac
  infer_instance
noncomputable def Qaa {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∏ j, fourier (m j) (α j)
lemma QfU (n : ℤ) :
    (∫ x : AddCircle (1:ℝ), fourier n x ∂AddCircle.haarAddCircle) =
      if n=0 then (1:ℂ) else 0 := by
  by_cases hn : n=0
  · subst n
    simp
  · simp only [hn,ite_false]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index hn (by norm_num))
theorem Qcg {k : ℕ} (m : Fin k → ℤ) :
    (∫ α, Qaa m α ∂Qac k) =
      if m=0 then (1:ℂ) else 0 := by
  unfold Qaa Qac
  rw [integral_fintype_prod_eq_prod]
  simp_rw [QfU]
  by_cases hm : m=0
  · subst m
    simp
  · simp only [hm,ite_false]
    obtain ⟨j,hj⟩ : ∃ j, m j≠0 := by
      by_contra hn
      push Not at hn
      apply hm
      funext j
      exact hn j
    apply prod_eq_zero (mem_univ j)
    simp [hj]
lemma QaV {k : ℕ} (m n : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    Qaa (m+n) α =
      Qaa m α*Qaa n α := by
  simp only [Qaa,Pi.add_apply,fourier_add,prod_mul_distrib]
lemma Qa2 {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    Qaa (-m) α = conj (Qaa m α) := by
  simp only [Qaa,Pi.neg_apply,fourier_neg,map_prod]
lemma Qbh {k : ℕ} (m : Fin k → ℤ) :
    Continuous (Qaa m) := by
  unfold Qaa
  fun_prop
lemma Qbj {k : ℕ} (m : Fin k → ℤ) :
    Integrable (Qaa m) (Qac k) := by
  exact (Qbh m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
lemma Qbi {k : ℕ} (m n : Fin k → ℤ) :
    (∫ α, Qaa m α*conj (Qaa n α)
      ∂Qac k) = if m=n then (1:ℂ) else 0 := by
  simp_rw [← Qa2,← QaV]
  rw [Qcg]
  simp only [← sub_eq_add_neg,sub_eq_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable def Qai (k N : ℕ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ n : Fin N, Qaa
    (fun j => (((n.val+1)^(j.val+1):ℕ):ℤ)) α
def Qae {s N : ℕ} (k : ℕ) (x : Fin s → Fin N) : Fin k → ℤ :=
  fun j => ∑ i, (((x i).val+1)^(j.val+1):ℕ)
lemma Qbx {s k : ℕ} (S : Finset (Fin s))
    (m : Fin s → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    Qaa (∑ i ∈ S, m i) α =
      ∏ i ∈ S, Qaa (m i) α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Qaa]
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,QaV,ih]
lemma QbA (s k N : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    Qai k N α ^ s =
      ∑ x : Fin s → Fin N, Qaa (Qae k x) α := by
  classical
  rw [Qai,Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [← Qbx]
  congr 1
  ext j
  simp [Qae]
lemma QfV {s k N : ℕ} (x y : Fin s → Fin N) :
    Qae k x = Qae k y ↔
      y ∈ QaJ x k := by
  classical
  constructor
  · intro h
    apply Qbm.mpr
    intro j hj
    have hj1 := (mem_Icc.mp hj).1
    have hjk := (mem_Icc.mp hj).2
    have hq := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simp only [Qae,Nat.sub_add_cancel hj1] at hq
    exact_mod_cast hq
  · intro h
    funext j
    have hj : j.val+1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,by omega⟩
    have hq := (Qbm.mp h) (j.val+1) hj
    dsimp only [Qae]
    exact_mod_cast hq
theorem QfW (s k N : ℕ) :
    (∫ α, (Qai k N α)^s *
        conj ((Qai k N α)^s) ∂Qac k) =
      (Qab s k N:ℂ) := by
  classical
  have hi (x y : Fin s → Fin N) :
      Integrable (fun α => Qaa (Qae k x) α *
        conj (Qaa (Qae k y) α))
        (Qac k) := by
    simp_rw [← Qa2,← QaV]
    exact Qbj _
  simp_rw [QbA,map_sum,sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),Qbi,
    QfV]
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,Qab,Nat.cast_sum]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped ComplexConjugate
lemma QfM {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ‖Qaa m α‖=1 := by
  simp [Qaa,norm_prod,fourier_apply,Circle.norm_coe]
theorem Qbk (s k N : ℕ) :
    (∫ α, ‖Qai k N α‖^(2*s) ∂Qac k) =
      (Qab s k N:ℝ) := by
  have hp (α : Fin k → AddCircle (1:ℝ)) :
      ((‖Qai k N α‖^(2*s):ℝ):ℂ) =
      (Qai k N α)^s *
        conj ((Qai k N α)^s) := by
    simpa only [norm_pow,← Complex.ofReal_pow,← pow_mul,Nat.mul_comm] using
      (Complex.mul_conj' ((Qai k N α)^s)).symm
  have hc : Complex.ofReal (∫ α, ‖Qai k N α‖^(2*s)
      ∂Qac k) = (Qab s k N:ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hp]
    exact QfW s k N
  exact_mod_cast hc
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset
open scoped BigOperators Classical
lemma Qf7 {ι : Type*} (S : Finset ι)
    (K : ι → ι → ℝ) (w v : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, w j * K i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, (v i * w i) * (v j * w j) * K i j) ≤
      C * ∑ i ∈ S, (v i) ^ 2 * w i := by
  have he : (∑ i ∈ S, ∑ j ∈ S,
      ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j)) =
      ∑ i ∈ S, (v i) ^ 2 * w i * ∑ j ∈ S, w j * K i j := by
    simp only [add_div, add_mul, sum_add_distrib]
    rw [sum_comm (s := S) (t := S)
      (f := fun i j => (v j) ^ 2 / 2 * (w i * w j * K i j))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hsymm j hj i hi]
    ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hv : v i * v j ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (v i - v j)]
      convert! mul_le_mul_of_nonneg_right hv
        (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hK i hi j hj)) using 1; ring
    _ = _ := he
    _ ≤ ∑ i ∈ S, (v i) ^ 2 * w i * C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (sq_nonneg _) (hw i hi))
    _ = _ := by rw [← sum_mul, mul_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical ComplexConjugate
lemma Qgm {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    {B : ℝ} (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B) :
    ‖∑ i ∈ S, a i • v i‖^2 ≤ B * ∑ i ∈ S, ‖a i‖^2 := by
  calc
    _ = (inner ℂ (∑ i ∈ S, a i • v i) (∑ i ∈ S, a i • v i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ ≤ ‖inner ℂ (∑ i ∈ S, a i • v i) (∑ i ∈ S, a i • v i)‖ := re_le_norm _
    _ = ‖∑ i ∈ S, ∑ j ∈ S, conj (a i) * a j * inner ℂ (v i) (v j)‖ := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖conj (a i) * a j * inner ℂ (v i) (v j)‖ := by
      exact (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ = ∑ i ∈ S, ∑ j ∈ S,
        (‖a i‖ * 1) * (‖a j‖ * 1) * ‖inner ℂ (v i) (v j)‖ := by
      simp only [norm_mul, norm_conj, mul_one]
    _ ≤ B * ∑ i ∈ S, ‖a i‖^2 := by
      simpa only [mul_one] using Qf7 S
        (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ => 1) (fun i => ‖a i‖) B
        (fun _ _ => by norm_num) (fun _ _ _ _ => norm_nonneg _)
        (fun i _ j _ => norm_inner_symm _ _) (by simpa only [one_mul] using hrow)
theorem Qgl {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (u : E)
    {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B) :
    (∑ i ∈ S, ‖inner ℂ (v i) u‖^2) ≤ B * ‖u‖^2 := by
  let b := fun i => inner ℂ (v i) u
  let z := ∑ i ∈ S, b i • v i
  let A := ∑ i ∈ S, ‖b i‖^2
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : inner ℂ z u = (A : ℂ) := by
    dsimp only [z, A]
    rw [sum_inner]
    push_cast
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left]
    exact conj_mul' (b i)
  have hc : A ≤ ‖z‖ * ‖u‖ := by
    calc
      A = ‖inner ℂ z u‖ := by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
      _ ≤ _ := norm_inner_le_norm _ _
  have hz2 : ‖z‖^2 ≤ B*A := Qgm S v b hrow
  have hc2 : A^2 ≤ ‖z‖^2 * ‖u‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hA hc 2
  have hprod := mul_le_mul_of_nonneg_right hz2 (sq_nonneg ‖u‖)
  by_cases hAz : A = 0
  · change A ≤ B * ‖u‖^2
    rw [hAz]
    exact mul_nonneg hB (sq_nonneg _)
  · change A ≤ B * ‖u‖^2
    have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    apply (mul_le_mul_iff_right₀ hApos).mp
    calc
      A * A = A^2 := by ring
      _ ≤ B * A * ‖u‖^2 := hc2.trans hprod
      _ = A * (B * ‖u‖^2) := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped ComplexConjugate Classical
noncomputable def QaK {k : ℕ} (m : Fin k → ℤ) :
    Lp ℂ 2 (Qac k) :=
  ContinuousMap.toLp 2 (Qac k) ℂ
    ⟨Qaa m,Qbh m⟩
lemma Qbo {k : ℕ} (m : Fin k → ℤ) :
    (QaK m : (Fin k → AddCircle (1:ℝ)) → ℂ) =ᵐ[Qac k]
      Qaa m :=
  ContinuousMap.coeFn_toAEEqFun (Qac k)
    ⟨Qaa m,Qbh m⟩
lemma QcA {k : ℕ} (m n : Fin k → ℤ) :
    inner ℂ (QaK m) (QaK n) = if m=n then 1 else 0 := by
  rw [L2.inner_def]
  have hh : (∫ α, inner ℂ (QaK m α) (QaK n α)
      ∂Qac k) =
      ∫ α, Qaa n α*conj (Qaa m α)
        ∂Qac k := by
    apply integral_congr_ae
    filter_upwards [Qbo m,Qbo n] with α hm hn
    rw [hm,hn]
    simp only [RCLike.inner_apply',mul_comm]
  rw [hh,Qbi]
  simp only [eq_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Metric Set
open scoped ComplexConjugate
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
noncomputable def QaR (δ : ℝ) (x : AddCircle (1:ℝ)) : ℂ :=
  (closedBall 0 δ).indicator (fun _ => 1) x
lemma QbG {δ : ℝ} (hδ : 0≤δ) (hδhalf : δ≤1/2) :
    AddCircle.haarAddCircle.real (closedBall (0:AddCircle (1:ℝ)) δ)=2*δ := by
  have hμ : (volume : Measure (AddCircle (1:ℝ)))=AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  rw [← hμ,measureReal_def,AddCircle.volume_closedBall,
    min_eq_right (by linarith : 2*δ≤1),ENNReal.toReal_ofReal (by positivity)]
lemma QcC {δ : ℝ} {n : ℤ}
    (hphase : 2*Real.pi*|(n:ℝ)| * δ≤1) (x : AddCircle (1:ℝ)) (hx : x∈closedBall 0 δ) :
    (1/2:ℝ)≤(fourier n x).re := by
  let y := AddCircle.equivIoc (1:ℝ) (-(1/2:ℝ)) x
  have hy : -(1/2:ℝ)<(y:ℝ) ∧ (y:ℝ)≤1/2 := by
    have hh := y.property
    change -(1/2:ℝ)<(y:ℝ) ∧ (y:ℝ)≤-(1/2:ℝ)+1 at hh
    constructor <;> linarith [hh.1,hh.2]
  have hyx : ((y:ℝ):AddCircle (1:ℝ))=x := AddCircle.coe_equivIoc
  have hn : ‖x‖=|(y:ℝ)| := by
    rw [← hyx]
    exact (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).mpr
      (by simpa using abs_le.mpr ⟨hy.1.le,hy.2⟩)
  have hyδ : |(y:ℝ)|≤δ := by
    simpa only [mem_closedBall,dist_zero_right,hn] using hx
  have ha : |2*Real.pi*(n:ℝ)*(y:ℝ)|≤1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact (mul_le_mul_of_nonneg_left hyδ (by positivity)).trans hphase
  have hs : (2*Real.pi*(n:ℝ)*(y:ℝ))^2≤1 := by
    nlinarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*(n:ℝ)*(y:ℝ))
  rw [← hyx,fourier_coe_apply]
  have he : (Complex.exp (2*↑Real.pi*Complex.I*(n:ℂ)*(y:ℂ)/(1:ℂ))).re =
      Real.cos (2*Real.pi*(n:ℝ)*(y:ℝ)) := by
    rw [show 2*↑Real.pi*Complex.I*(n:ℂ)*(y:ℂ)/(1:ℂ)=
      ((2*Real.pi*(n:ℝ)*(y:ℝ):ℝ):ℂ)*Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  norm_num only [Complex.ofReal_one] at *
  rw [he]
  linarith
theorem QcD {δ : ℝ} {n : ℤ}
    (hδ : 0≤δ) (hδhalf : δ≤1/2) (hphase : 2*Real.pi*|(n:ℝ)| * δ≤1) :
    δ≤‖∫ x : AddCircle (1:ℝ), conj (fourier n x)*QaR δ x
      ∂AddCircle.haarAddCircle‖ := by
  have hi : IntegrableOn (fun x : AddCircle (1:ℝ) => conj (fourier n x))
      (closedBall 0 δ) AddCircle.haarAddCircle := by
    exact ((Complex.continuous_conj.comp (fourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have heq : (∫ x : AddCircle (1:ℝ), conj (fourier n x)*QaR δ x
      ∂AddCircle.haarAddCircle) =
      ∫ x in closedBall (0:AddCircle (1:ℝ)) δ, conj (fourier n x)
        ∂AddCircle.haarAddCircle := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈closedBall (0:AddCircle (1:ℝ)) δ <;>
      simp [QaR,hx]
  rw [heq]
  apply le_trans _ (Complex.re_le_norm _)
  change δ≤ RCLike.re (∫ x in closedBall (0:AddCircle (1:ℝ)) δ,
    conj (fourier n x) ∂AddCircle.haarAddCircle)
  rw [← integral_re hi]
  have hh := setIntegral_mono_on (integrableOn_const (C := (1/2:ℝ))) hi.re
    measurableSet_closedBall (fun x hx => by
      change (1/2:ℝ)≤(conj (fourier n x)).re
      simpa only [Complex.conj_re] using QcC hphase x hx)
  rw [setIntegral_const,smul_eq_mul,QbG hδ hδhalf] at hh
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset
open scoped ComplexConjugate
lemma Qcy {k : ℕ} (m : Fin k → ℤ)
    (α β : Fin k → AddCircle (1:ℝ)) :
    Qaa m (α+β)=
      Qaa m α*Qaa m β := by
  simp only [Qaa,Pi.add_apply,fourier_apply,zsmul_add,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]
lemma Qcz {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    Qaa m (-α)=conj (Qaa m α) := by
  simp only [Qaa,Pi.neg_apply,fourier_apply,zsmul_neg,
    AddCircle.toCircle_neg,Circle.coe_inv_eq_conj,map_prod]
lemma QfD {k : ℕ}
    (g : (Fin k → AddCircle (1:ℝ)) → ℂ) (m : Fin k → ℤ)
    (β : Fin k → AddCircle (1:ℝ)) :
    (∫ α, conj (Qaa m α)*g (α+β) ∂Qac k) =
      Qaa m β*
        ∫ α, conj (Qaa m α)*g α ∂Qac k := by
  have : (Qac k).IsAddRightInvariant := by
    unfold Qac
    infer_instance
  rw [← integral_add_right_eq_self
    (fun α => conj (Qaa m α)*g (α+β)) (-β)]
  simp only [neg_add_cancel_right,Qcy,
    Qcz,map_mul,Complex.conj_conj]
  simp_rw [show ∀ α, conj (Qaa m α)*
      Qaa m β*g α =
      Qaa m β*(conj (Qaa m α)*g α)
    from fun α => by ring]
  exact integral_const_mul _ _
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set Metric
open scoped Classical ComplexConjugate
noncomputable def Qal {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  (Set.univ.pi (fun j => closedBall 0 (δ j))).indicator (fun _ => 1) α
lemma QfG {k : ℕ} (δ : Fin k → ℝ) :
    MeasurableSet (Set.univ.pi (fun j => closedBall (0:AddCircle (1:ℝ)) (δ j))) := by
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_closedBall)
lemma Qce {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) :
    Qal δ α=∏ j,QaR (δ j) (α j) := by
  simp [Qal,QaR,Set.indicator,Finset.prod_boole]
lemma QfH {k : ℕ} (δ : Fin k → ℝ) :
    MemLp (Qal δ) 2 (Qac k) :=
  (memLp_const (1:ℂ)).indicator (QfG δ)
lemma QfI {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) :
    ‖Qal δ α‖^2=
      ∏ j,(closedBall (0:AddCircle (1:ℝ)) (δ j)).indicator (fun _ => (1:ℝ)) (α j) := by
  rw [Qce,norm_prod,← Finset.prod_pow]
  apply prod_congr rfl
  intro j _
  by_cases h : α j∈closedBall (0:AddCircle (1:ℝ)) (δ j) <;>
    simp [QaR,h]
lemma QfJ {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j, 0≤δ j) (hδhalf : ∀ j,δ j≤1/2) :
    (∫ α, ‖Qal δ α‖^2 ∂Qac k)=∏ j,2*δ j := by
  simp_rw [QfI]
  unfold Qac
  rw [integral_fintype_prod_eq_prod]
  apply prod_congr rfl
  intro j _
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one,
    QbG (hδ j) (hδhalf j)]
lemma QfF {k : ℕ} (δ : Fin k → ℝ) (m : Fin k → ℤ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)≤‖∫ α,conj (Qaa m α)*Qal δ α
      ∂Qac k‖ := by
  simp_rw [Qce,Qaa,map_prod,← prod_mul_distrib]
  unfold Qac
  change (∏ j,δ j)≤‖∫ α,∏ j,(fun x : AddCircle (1:ℝ) =>
    conj (fourier (m j) x)*QaR (δ j) x) (α j)
      ∂Measure.pi (fun _ : Fin k => AddCircle.haarAddCircle)‖
  have hi := integral_fintype_prod_eq_prod
    (E := fun _ : Fin k => AddCircle (1:ℝ))
    (μ := fun _ : Fin k => AddCircle.haarAddCircle)
    (fun j x => conj (fourier (m j) x)*QaR (δ j) x)
  rw [hi,norm_prod]
  apply prod_le_prod (fun j _ => hδ j)
  intro j _
  exact QcD (hδ j) (hδhalf j) (hphase j)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical ComplexConjugate
lemma Qfw {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    (ha : ∀ i∈S, ‖a i‖≤1) :
    ‖∑ i∈S,a i • v i‖^2≤∑ i∈S,∑ j∈S,‖inner ℂ (v i) (v j)‖ := by
  calc
    _ = (inner ℂ (∑ i∈S,a i • v i) (∑ i∈S,a i • v i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ ≤ ‖inner ℂ (∑ i∈S,a i • v i) (∑ i∈S,a i • v i)‖ := re_le_norm _
    _ = ‖∑ i∈S,∑ j∈S,conj (a i)*a j*inner ℂ (v i) (v j)‖ := by
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i∈S,∑ j∈S,‖conj (a i)*a j*inner ℂ (v i) (v j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul,norm_conj]
      have hmul : ‖a i‖*‖a j‖≤1 := by
        calc
          _ ≤ 1*1 := mul_le_mul (ha i hi) (ha j hj) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
theorem Qfv {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    (R : ι → ι → Prop) {V : ℝ} (ha : ∀ i∈S,‖a i‖≤1)
    (hR : ∀ i∈S,∀ j∈S,‖inner ℂ (v i) (v j)‖ ≤ (if R i j then V else 0)) :
    ‖∑ i∈S,a i • v i‖^2≤ V*(((S×ˢS).filter (fun p => R p.1 p.2)).card:ℝ) := by
  apply (Qfw S v a ha).trans
  calc
    _ ≤ ∑ i∈S,∑ j∈S,if R i j then V else 0 :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => hR i hi j hj))
    _ = _ := by
      rw [← sum_product S S (fun p : ι×ι => if R p.1 p.2 then V else 0)]
      simp only [card_eq_sum_ones,Nat.cast_sum,sum_filter]
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      by_cases h : R p.1 p.2 <;> simp [h]
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Finset Set Metric
open scoped Classical ComplexConjugate
def Qas {k : ℕ} (δ : Fin k → ℝ)
    (β γ : Fin k → AddCircle (1:ℝ)) : Prop := ∀ j, ‖β j-γ j‖≤2*δ j
lemma Qf8 {k : ℕ} (δ : Fin k → ℝ)
    (α β γ : Fin k → AddCircle (1:ℝ))
    (hβ : α+β∈Set.univ.pi (fun j => closedBall 0 (δ j)))
    (hγ : α+γ∈Set.univ.pi (fun j => closedBall 0 (δ j))) :
    Qas δ β γ := by
  intro j
  have hb : ‖α j+β j‖≤δ j := by
    simpa only [mem_closedBall,dist_zero_right,Pi.add_apply] using hβ j (mem_univ j)
  have hc : ‖α j+γ j‖≤δ j := by
    simpa only [mem_closedBall,dist_zero_right,Pi.add_apply] using hγ j (mem_univ j)
  calc
    _ = ‖(α j+β j)-(α j+γ j)‖ := by congr 1; abel
    _ ≤ ‖α j+β j‖+‖α j+γ j‖ := norm_sub_le _ _
    _ ≤ _ := by linarith
lemma Qci {k : ℕ} (δ : Fin k → ℝ)
    (α β γ : Fin k → AddCircle (1:ℝ)) :
    ‖conj (Qal δ (α+β))*Qal δ (α+γ)‖≤
      if Qas δ β γ then ‖Qal δ (α+β)‖^2 else 0 := by
  by_cases hb : α+β∈Set.univ.pi (fun j => closedBall 0 (δ j))
  · by_cases hc : α+γ∈Set.univ.pi (fun j => closedBall 0 (δ j))
    · have hn := Qf8 δ α β γ hb hc
      simp [Qal,hb,hc,hn]
    · simp only [Qal,indicator_of_mem hb,indicator_of_notMem hc,
        mul_zero,norm_zero,norm_one,one_pow]
      split_ifs <;> norm_num
  · simp [Qal,hb]
lemma QbC {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) :
    MemLp (fun α => Qal δ (α+β)) 2 (Qac k) := by
  have : (Qac k).IsAddRightInvariant := by
    unfold Qac
    infer_instance
  exact (QfH δ).comp_measurePreserving
    (measurePreserving_add_right (Qac k) β)
lemma Qga {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (β γ : Fin k → AddCircle (1:ℝ)) :
    ‖∫ α,conj (Qal δ (α+β))*Qal δ (α+γ)
      ∂Qac k‖≤
      if Qas δ β γ then ∏ j,2*δ j else 0 := by
  apply (norm_integral_le_integral_norm _).trans
  by_cases hn : Qas δ β γ
  · rw [if_pos hn]
    have hi := (QbC δ β).norm.integrable_sq
    have hh := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      hi (Filter.Eventually.of_forall (fun α => by
        simpa only [if_pos hn] using Qci δ α β γ))
    apply hh.trans_eq
    have : (Qac k).IsAddRightInvariant := by
      unfold Qac
      infer_instance
    rw [integral_add_right_eq_self (fun α => ‖Qal δ α‖^2) β,
      QfJ δ hδ hδhalf]
  · rw [if_neg hn]
    have hz : ∀ α, ‖conj (Qal δ (α+β))*
        Qal δ (α+γ)‖=0 := by
      intro α
      have hh := Qci δ α β γ
      rw [if_neg hn] at hh
      exact le_antisymm hh (norm_nonneg _)
    simp only [hz,integral_zero,le_refl]
noncomputable def halaszWindowL2 {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) : Lp ℂ 2 (Qac k) :=
  (QbC δ β).toLp (fun α => Qal δ (α+β))
lemma QbB {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) :
    (halaszWindowL2 δ β : (Fin k → AddCircle (1:ℝ)) → ℂ) =ᵐ[Qac k]
      (fun α => Qal δ (α+β)) :=
  (QbC δ β).coeFn_toLp
lemma Qf9 {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (β γ : Fin k → AddCircle (1:ℝ)) :
    ‖inner ℂ (halaszWindowL2 δ β) (halaszWindowL2 δ γ)‖≤
      if Qas δ β γ then ∏ j,2*δ j else 0 := by
  rw [L2.inner_def]
  have he : (∫ α,inner ℂ (halaszWindowL2 δ β α) (halaszWindowL2 δ γ α)
      ∂Qac k)=
      ∫ α,conj (Qal δ (α+β))*Qal δ (α+γ)
        ∂Qac k := by
    apply integral_congr_ae
    filter_upwards [QbB δ β,QbB δ γ] with α hb hc
    rw [hb,hc]
    simp only [RCLike.inner_apply']
  rw [he]
  exact Qga δ hδ hδhalf β γ
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical ComplexConjugate
lemma QcB {k : ℕ} (δ : Fin k → ℝ)
    (m : Fin k → ℤ) (β : Fin k → AddCircle (1:ℝ)) :
    inner ℂ (QaK m) (halaszWindowL2 δ β)=
      Qaa m β*
        ∫ α,conj (Qaa m α)*Qal δ α
          ∂Qac k := by
  rw [L2.inner_def]
  have he : (∫ α,inner ℂ (QaK m α) (halaszWindowL2 δ β α)
      ∂Qac k)=
      ∫ α,conj (Qaa m α)*Qal δ (α+β)
        ∂Qac k := by
    apply integral_congr_ae
    filter_upwards [Qbo m,QbB δ β] with α hm hb
    rw [hm,hb]
    simp only [RCLike.inner_apply']
  rw [he,QfD]
theorem Qgb {ι : Type*} {k : ℕ}
    (B : Finset ι) (S : Finset (Fin k → ℤ))
    (β : ι → Fin k → AddCircle (1:ℝ)) (a : ι → ℂ) (δ : Fin k → ℝ)
    (ha : ∀ b∈B,‖a b‖≤1) (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ m∈S,∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)^2*(∑ m∈S,‖∑ b∈B,a b*Qaa m (β b)‖^2)≤
      (∏ j,2*δ j)*
        (((B×ˢB).filter (fun p => Qas δ (β p.1) (β p.2))).card:ℝ) := by
  let u := ∑ b∈B,a b • halaszWindowL2 δ (β b)
  have he (m : Fin k → ℤ) : inner ℂ (QaK m) u=
      (∫ α,conj (Qaa m α)*Qal δ α
        ∂Qac k)*
      (∑ b∈B,a b*Qaa m (β b)) := by
    simp only [u,inner_sum,inner_smul_right,QcB,mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have hb := Qgl S QaK u (B := 1) (by norm_num)
    (fun m hm => by
      simp only [QcA,apply_ite norm,norm_one,norm_zero]
      simp [hm])
  have hs := Qfv B (fun b => halaszWindowL2 δ (β b)) a
    (fun b c => Qas δ (β b) (β c)) ha
    (fun b _ c _ => Qf9 δ hδ hδhalf (β b) (β c))
  apply le_trans _ (hb.trans (by simpa only [one_mul] using hs))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [he,norm_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (prod_nonneg (fun j _ => hδ j))
    (QfF δ m hδ hδhalf (hphase m hm)) 2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbV (S : Finset ℤ) {a b : ℝ} (hab : a≤ b)
    (hS : ∀ d∈S,a≤(d:ℝ) ∧ (d:ℝ)≤ b) : (S.card:ℝ)≤ b-a+1 := by
  have hcf : ⌈a⌉≤⌊b⌋+1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact hab.trans (Int.lt_floor_add_one b).le
  have hsub : S⊆Icc ⌈a⌉ ⌊b⌋ := by
    intro d hd
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (hS d hd).1,Int.le_floor.mpr (hS d hd).2⟩
  have hcard : ((Icc ⌈a⌉ ⌊b⌋).card:ℝ)=(⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ hcf
  have hh : (S.card:ℝ)≤((Icc ⌈a⌉ ⌊b⌋).card:ℝ) := by
    exact_mod_cast card_le_card hsub
  rw [hcard] at hh
  linarith [Int.floor_le b,Int.le_ceil a]
theorem QdM (S : Finset ℤ) {K γ δ : ℝ}
    (hK : 0≤ K) (hγ : 0<γ) (hδ : 0≤δ) (hδhalf : δ≤1/2)
    (hS : ∀ d∈S, |(d:ℝ)|≤ K ∧ ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ) :
    (S.card:ℝ)≤4*K*δ+2*K*γ+4*δ/γ+2 := by
  let f : ℤ → ℤ := fun d => round (γ*(d:ℝ))
  have hnear (d : ℤ) (hd : d∈S) : |γ*(d:ℝ)-(f d:ℝ)|≤δ := by
    simpa only [AddCircle.norm_eq,inv_one,one_mul,mul_one,f] using (hS d hd).2
  have himage : ∀ j∈S.image f, -K*γ-δ≤(j:ℝ) ∧ (j:ℝ)≤ K*γ+δ := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    have hdK := abs_le.mp (hS d hd).1
    have hnd := abs_le.mp (hnear d hd)
    constructor <;> nlinarith
  have hjcard := QbV (S.image f)
    (show -K*γ-δ≤ K*γ+δ by nlinarith [mul_nonneg hK hγ.le]) himage
  have hfcard (j : ℤ) : ((S.filter (fun d => f d=j)).card:ℝ)≤2*δ/γ+1 := by
    have hh := QbV (S.filter (fun d => f d=j))
      (show ((j:ℝ)-δ)/γ≤((j:ℝ)+δ)/γ from
        (div_le_div_iff_of_pos_right hγ).mpr (by linarith)) (by
          intro d hd
          obtain ⟨hd,hf⟩ := mem_filter.mp hd
          have hn := abs_le.mp (hnear d hd)
          rw [hf] at hn
          constructor
          · apply (div_le_iff₀ hγ).mpr
            nlinarith [hn.2]
          · apply (le_div_iff₀ hγ).mpr
            nlinarith [hn.1])
    convert! hh using 1; ring
  have hsum : (S.card:ℝ)=∑ j∈S.image f,((S.filter (fun d => f d=j)).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_image f S
  calc
    _ = _ := hsum
    _ ≤ ∑ _j∈S.image f,(2*δ/γ+1) := sum_le_sum (fun j _ => hfcard j)
    _ = ((S.image f).card:ℝ)*(2*δ/γ+1) := by simp; ring
    _ ≤ (2*K*γ+2*δ+1)*(2*δ/γ+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ _ := by
      have hδ2 : 4*δ^2≤2*δ := by nlinarith
      have hγ0 : γ≠0 := ne_of_gt hγ
      apply (le_of_sub_nonneg ?_)
      field_simp
      nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable def Qaw {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) : ℕ := by
  classical
  exact (univ.filter (fun xy : ι × ι => f xy.1-f xy.2=w)).card
noncomputable def Qa5 {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ x, Qaa (f x) α
noncomputable def Qa0 {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  Qa5 f α * conj (Qa5 f α) *
    Qaa (-w) α
theorem Qb7 {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) :
    (∫ α, Qa0 f w α ∂Qac k) =
      (Qaw f w:ℂ) := by
  classical
  have hi (x y : ι) : Integrable (fun α =>
      (Qaa (f x) α * conj (Qaa (f y) α)) *
        Qaa (-w) α) (Qac k) := by
    simp_rw [← Qa2,← QaV]
    exact Qbj _
  unfold Qa0 Qa5
  simp_rw [map_sum,sum_mul,mul_sum,sum_mul]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),← Qa2,
    ← QaV,Qcg,
    ← sub_eq_add_neg,sub_eq_zero]
  rw [← Fintype.sum_prod_type']
  simp only [sum_boole,Qaw]
lemma QeZ {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    ‖Qa0 f w α‖ = ‖Qa5 f α‖^2 := by
  simp only [Qa0,norm_mul,Complex.norm_conj,
    QfM,mul_one,pow_two]
lemma QeY {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) :
    (∫ α, ‖Qa5 f α‖^2 ∂Qac k) =
      (Qaw f 0:ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hc := Qb7 f 0
  convert! hc using 1
  · apply integral_congr_ae
    filter_upwards [] with α
    simp [Qa0,Qaa,Complex.mul_conj']
theorem Qgc {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) :
    Qaw f w ≤ Qaw f 0 := by
  have h := norm_integral_le_integral_norm (Qa0 f w)
    (μ := Qac k)
  rw [Qb7] at h
  simp_rw [QeZ] at h
  rw [QeY,Complex.norm_natCast] at h
  exact_mod_cast h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qad {α β : Type*} (F : Finset α) (f : α → β) : ℕ := by
  exact ∑ t ∈ F.image f, (F.filter (fun x => f x=t)).card^2
lemma Qat {α β : Type*} (F : Finset α) (f : α → β) :
    Qad F f = ∑ x ∈ F, (F.filter (fun y => f y=f x)).card := by
  unfold Qad
  calc
    _ = ∑ t ∈ F.image f, ∑ x ∈ F.filter (fun x => f x=t),
        (F.filter (fun y => f y=f x)).card := by
      apply sum_congr rfl
      intro t _
      rw [show (∑ x ∈ F.filter (fun x => f x=t),
          (F.filter (fun y => f y=f x)).card) =
          ∑ _x ∈ F.filter (fun x => f x=t), (F.filter (fun y => f y=t)).card from
        sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])]
      simp [pow_two]
    _ = _ := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) _
lemma Qdr {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ) :
    Qad F (fun x => (f x,g x)) =
      ∑ t ∈ F.image f, Qad (F.filter (fun x => f x=t)) g := by
  rw [Qat]
  calc
    _ = ∑ t ∈ F.image f, ∑ x ∈ F.filter (fun x => f x=t),
        (F.filter (fun y => (f y,g y)=(f x,g x))).card := by
      convert! (sum_fiberwise_of_maps_to (s := F) (t := F.image f) (g := f)
        (fun x hx => mem_image_of_mem f hx)
        (fun x => (F.filter (fun y => (f y,g y)=(f x,g x))).card)).symm using 1
      apply sum_congr rfl
      intro x _
      congr 1
      ext y
      simp only [mem_filter]
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [Qat]
      apply sum_congr rfl
      intro x hx
      have hxt := (mem_filter.mp hx).2
      congr 1
      ext y
      simp only [mem_filter,Prod.mk.injEq]
      rw [hxt]
      tauto
lemma Qcx {α β : Type*} (F : Finset α) (f : α → β) :
    F.card^2 ≤ (F.image f).card * Qad F f := by
  have h := sq_sum_le_card_mul_sum_sq (s := F.image f)
    (f := fun t => (F.filter (fun x => f x=t)).card)
  rw [← card_eq_sum_card_image f F] at h
  exact h
theorem Qdt {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ) (B : ℕ)
    (hB : ∀ t ∈ F.image f, ((F.filter (fun x => f x=t)).image g).card ≤ B) :
    Qad F f ≤ B * Qad F (fun x => (f x,g x)) := by
  rw [Qdr,mul_sum]
  change (∑ t ∈ F.image f, (F.filter (fun x => f x=t)).card^2) ≤ _
  apply sum_le_sum
  intro t ht
  exact (Qcx _ g).trans
    (Nat.mul_le_mul_right _ (hB t ht))
lemma QaX {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ)
    (h : ∀ x∈F, ∀ y∈F, f y=f x ↔ g y=g x) :
    Qad F f = Qad F g := by
  rw [Qat,Qat]
  apply sum_congr rfl
  intro x hx
  congr 1
  ext y
  simpa only [mem_filter] using and_congr_right (fun hy => h x hx y hy)
lemma QbP {α β : Type*} {F G : Finset α} (hFG : F⊆G)
    (f : α → β) : Qad F f ≤ Qad G f := by
  rw [Qat,Qat]
  calc
    _ ≤ ∑ x∈F, (G.filter (fun y => f y=f x)).card := by
      apply sum_le_sum
      intro x _
      exact card_le_card (filter_subset_filter _ hFG)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hFG (fun _ _ _ => Nat.zero_le _)
lemma Qds {α β γ : Type*} (F : Finset α) (G : Finset β)
    (g : β → γ) :
    Qad (F×ˢG) (fun x => (x.1,g x.2)) = F.card * Qad G g := by
  rw [Qat,Qat,sum_product]
  have hf (a : α) (ha : a∈F) (b : β) :
      ((F×ˢG).filter (fun y => (y.1,g y.2)=(a,g b))).card =
        (G.filter (fun y => g y=g b)).card := by
    have he : (F×ˢG).filter (fun y => (y.1,g y.2)=(a,g b)) =
        {a}×ˢ(G.filter (fun y => g y=g b)) := by
      ext y
      simp only [mem_filter,mem_product,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,hG⟩,he,hg⟩
        exact ⟨he,hG,hg⟩
      · rintro ⟨he,hG,hg⟩
        exact ⟨⟨he ▸ ha,hG⟩,he,hg⟩
    rw [he,card_product,card_singleton,one_mul]
  calc
    _ = ∑ _a∈F, ∑ b∈G, (G.filter (fun y => g y=g b)).card := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b _
      simpa only [filter_congr_decidable] using hf a ha b
    _ = _ := by simp
lemma Qdu {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) :
    Qad univ f = Qaw f 0 := by
  rw [Qat]
  unfold Qaw
  rw [show (univ.filter (fun xy : ι × ι => f xy.1-f xy.2=0)) =
      univ.filter (fun xy : ι × ι => f xy.2=f xy.1) by
    ext xy
    simp only [mem_filter,mem_univ,true_and,sub_eq_zero]
    exact eq_comm]
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [← Fintype.sum_prod_type']
  congr 1
  funext x
  by_cases h : f x.2=f x.1 <;> simp [h]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable def Qaj {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ x∈F, Qaa (f x) α
lemma Qa6 {ι : Type*} {k : ℕ}
    (F : Finset ι) (f : ι → Fin k → ℤ) : Continuous (Qaj F f) := by
  exact continuous_finsetSum F (fun x _ => Qbh (f x))
lemma Qcd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (f : (Fin k → AddCircle (1:ℝ)) → E) (hf : Continuous f) :
    Integrable f (Qac k) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem Qbs {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) :
    (∫ α, ‖Qaj F f α‖^2 ∂Qac k) =
      (Qad F f : ℝ) := by
  have hi (x y : ι) : Integrable (fun α =>
      Qaa (f x) α * conj (Qaa (f y) α))
      (Qac k) := by
    simp_rw [← Qa2,← QaV]
    exact Qbj _
  have hc : (∫ α, Qaj F f α * conj (Qaj F f α)
      ∂Qac k) = (Qad F f : ℂ) := by
    unfold Qaj
    simp_rw [map_sum,sum_mul,mul_sum]
    rw [integral_finsetSum F (fun x _ => integrable_finsetSum F (fun y _ => hi x y))]
    simp_rw [integral_finsetSum F (fun y _ => hi _ y),Qbi]
    rw [Qat,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    simp only [sum_boole]
    congr 2
    ext y
    simp only [mem_filter]
    exact and_congr_right (fun _ => eq_comm)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.mul_conj',Complex.ofReal_pow,Complex.ofReal_natCast] using hc
lemma QbR {ι κ : Type*} {k : ℕ} (F : Finset ι) (G : Finset κ)
    (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    Qaj (F×ˢG) (fun x => f x.1+g x.2) α =
      Qaj F f α * Qaj G g α := by
  simp only [Qaj,sum_product,QaV,sum_mul,mul_sum]
  rw [sum_comm]
lemma Qbt {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) (s : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    Qaj (Fintype.piFinset (fun _ : Fin s => F))
        (fun x => ∑ i, f (x i)) α = (Qaj F f α)^s := by
  rw [Qaj,Qaj,sum_pow']
  apply sum_congr rfl
  intro x _
  exact Qbx univ (fun i => f (x i)) α
theorem Qdx {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (s : ℕ) :
    (∫ α, ‖Qaj F f α‖^2 * ‖Qaj G g α‖^(2*s)
      ∂Qac k) =
      (Qad (F×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x => f x.1+∑ i, g (x.2 i)) : ℝ) := by
  rw [← Qbs]
  apply integral_congr_ae
  filter_upwards [] with α
  rw [QbR F (Fintype.piFinset (fun _ : Fin s => G)) f
    (fun x => ∑ i, g (x i)),Qbt,norm_mul,mul_pow,norm_pow]
  congr 1
  rw [← pow_mul,Nat.mul_comm s 2]
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma Qcc {k : ℕ}
    (F G : (Fin k → AddCircle (1:ℝ)) → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, 0≤ F x) (hG0 : ∀ x, 0≤ G x)
    {θ : ℝ} (hθ0 : 0<θ) (hθ1 : θ<1) :
    (∫ x, (F x)^θ*(G x)^(1-θ) ∂Qac k) ≤
      (∫ x, F x ∂Qac k)^θ *
        (∫ x, G x ∂Qac k)^(1-θ) := by
  have hq0 : 0<1-θ := by linarith
  have hFc : Continuous (fun x => (F x)^θ) :=
    hF.rpow_const (fun x => Or.inr hθ0.le)
  have hGc : Continuous (fun x => (G x)^(1-θ)) :=
    hG.rpow_const (fun x => Or.inr hq0.le)
  have hpq : (1/θ).HolderConjugate (1/(1-θ)) := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · exact (one_lt_div hθ0).mpr hθ1
    · simp only [one_div,inv_inv]
      ring
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Qac k) hpq
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hF0 x) _))
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hG0 x) _))
    (hFc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hGc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hp (x : Fin k → AddCircle (1:ℝ)) : ((F x)^θ)^(1/θ)=F x := by
    rw [← Real.rpow_mul (hF0 x),mul_one_div_cancel hθ0.ne',Real.rpow_one]
  have hq (x : Fin k → AddCircle (1:ℝ)) : ((G x)^(1-θ))^(1/(1-θ))=G x := by
    rw [← Real.rpow_mul (hG0 x),mul_one_div_cancel hq0.ne',Real.rpow_one]
  simp_rw [hp,hq] at h
  simpa only [one_div,inv_inv] using h
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
theorem QbU {d k : ℕ} (hk : 2≤ k)
    (A B : (Fin d → AddCircle (1:ℝ)) → ℝ)
    (hA : Continuous A) (hB : Continuous B)
    (hA0 : ∀ x, 0≤ A x) (hB0 : ∀ x, 0≤ B x) :
    (∫ x, (A x)^(1-1/(k:ℝ))*(B x)^(1/(k:ℝ)) ∂Qac d)^k ≤
      (∫ x, A x ∂Qac d)^(k-1) *
        (∫ x, B x ∂Qac d) := by
  have hk0 : (0:ℝ)< k := by exact_mod_cast (by omega : 0< k)
  have hk1 : (1:ℝ)< k := by exact_mod_cast (by omega : 1< k)
  have hθ0 : 0<1-1/(k:ℝ) := by
    have : 1/(k:ℝ)<1 := (div_lt_one hk0).mpr hk1
    linarith
  have hθ1 : 1-1/(k:ℝ)<1 := by
    have := one_div_pos.mpr hk0
    linarith
  have h := Qcc A B hA hB hA0 hB0 hθ0 hθ1
  simp only [sub_sub_cancel] at h
  have hI : 0≤∫ x, (A x)^(1-1/(k:ℝ))*(B x)^(1/(k:ℝ))
      ∂Qac d := integral_nonneg (fun x =>
    mul_nonneg (Real.rpow_nonneg (hA0 x) _) (Real.rpow_nonneg (hB0 x) _))
  have hAI : 0≤∫ x, A x ∂Qac d := integral_nonneg hA0
  have hBI : 0≤∫ x, B x ∂Qac d := integral_nonneg hB0
  have hexp : (1-1/(k:ℝ))*(k:ℝ)=((k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤ k)]
    push_cast
    field_simp
  have hpow := pow_le_pow_left₀ hI h k
  rw [mul_pow,← Real.rpow_mul_natCast hAI,← Real.rpow_mul_natCast hBI,
    hexp,one_div_mul_cancel hk0.ne',Real.rpow_natCast,Real.rpow_one] at hpow
  exact hpow
lemma QcP {k : ℕ} (hk : 1≤ k)
    {A B C : ℝ} (hA : 0< A)
    (h : A^k ≤ C^k*A^(k-1)*B) : A≤ C^k*B := by
  have hp : 0< A^(k-1) := pow_pos hA _
  apply le_of_mul_le_mul_right _ hp
  calc
    A*A^(k-1) = A^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ C^k*A^(k-1)*B := h
    _ = (C^k*B)*A^(k-1) := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
theorem Qdm {k a b : ℕ} (ha : 0< a) (hb : 0< b)
    (F G : (Fin k → AddCircle (1:ℝ)) → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (he : (∫ x, ‖F x‖^(a+b) ∂Qac k) =
      ∫ x, ‖G x‖^(a+b) ∂Qac k) :
    (∫ x, ‖F x‖^a * ‖G x‖^b ∂Qac k) ≤
      ∫ x, ‖F x‖^(a+b) ∂Qac k := by
  let θ : ℝ := a/(a+b)
  have ha0 : (0:ℝ)< a := by exact_mod_cast ha
  have hb0 : (0:ℝ)< b := by exact_mod_cast hb
  have hab0 : (0:ℝ)< a+b := by positivity
  have hθ0 : 0<θ := div_pos ha0 hab0
  have hθ1 : θ<1 := (div_lt_one hab0).mpr (by linarith)
  have hpowF (x : Fin k → AddCircle (1:ℝ)) : (‖F x‖^(a+b))^θ=‖F x‖^a := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    have hbal : ((a+b:ℕ):ℝ)*θ=a := by
      dsimp [θ]
      push_cast
      field_simp
    rw [hbal,Real.rpow_natCast]
  have hpowG (x : Fin k → AddCircle (1:ℝ)) : (‖G x‖^(a+b))^(1-θ)=‖G x‖^b := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    have hbal : ((a+b:ℕ):ℝ)*(1-θ)=b := by
      dsimp [θ]
      push_cast
      field_simp
      ring
    rw [hbal,Real.rpow_natCast]
  have h := Qcc (fun x => ‖F x‖^(a+b))
    (fun x => ‖G x‖^(a+b)) (hF.norm.pow _) (hG.norm.pow _)
    (fun _ => by positivity) (fun _ => by positivity) hθ0 hθ1
  simp_rw [hpowF,hpowG] at h
  rw [← he] at h
  have hJ : 0≤∫ x, ‖F x‖^(a+b) ∂Qac k :=
    integral_nonneg (fun _ => by positivity)
  exact h.trans (by simpa only [add_sub_cancel,Real.rpow_one] using
    Real.le_rpow_add hJ θ (1-θ))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbO {α β γ : Type*} (F : Finset α)
    (g : α → β) (hg : Set.InjOn g F) (f : β → γ) :
    Qad (F.image g) f = Qad F (fun x => f (g x)) := by
  rw [Qat,Qat,sum_image hg]
  apply sum_congr rfl
  intro x _
  rw [filter_image]
  exact card_image_of_injOn (hg.mono (filter_subset _ _))
lemma QbQ {α : Type*} {k : ℕ} (F : Finset α)
    (f : α → Fin k → ℕ) :
    Qad F (fun x j => (f x j : ℤ)) = Qad F f := by
  apply QaX
  intro x _ y _
  constructor
  · intro h
    funext j
    exact_mod_cast congrFun h j
  · intro h
    exact congrArg (fun v j => (v j : ℤ)) h
lemma Qbr {α β γ : Type*} (F : Finset α)
    (g : α → β) (hg : Set.InjOn g F) (u : α → γ) (v : β → γ)
    (hv : ∀ x∈F, v (g x)=u x) :
    Qad F u = Qad (F.image g) v := by
  rw [QbO F g hg v]
  apply QaX
  intro x hx y hy
  rw [hv x hx,hv y hy]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QaD (p r : ℕ) :
    ZMod (p^(r+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : r+1≠0)) (ZMod p)
lemma QeR {p r : ℕ} [Fact p.Prime] (z : ZMod (p^(r+1))) :
    IsUnit z ↔ QaD p r z≠0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p^(r+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hz : (z.val : ZMod (p^(r+1))) = z := ZMod.natCast_zmod_val z
  calc
    IsUnit z ↔ IsUnit (z.val : ZMod (p^(r+1))) := by rw [hz]
    _ ↔ ¬p∣z.val := ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)
    _ ↔ QaD p r z≠0 := by
      have he : QaD p r z = (z.val:ZMod p) := by
        calc
          _ = QaD p r (z.val:ZMod (p^(r+1))) := congrArg _ hz.symm
          _ = _ := map_natCast _ _
      rw [he]
      exact (ZMod.natCast_eq_zero_iff _ _).not.symm
theorem QeQ {p r k : ℕ} [Fact p.Prime]
    (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => QaD p r (x i)))
    (z : ZMod (p^(r+1))) (hz : ∏ i, (z-x i)=0) : ∃ i, z=x i := by
  classical
  let φ := QaD p r
  have hred : ∏ i, (φ z-φ (x i))=0 := by
    simpa only [map_prod,map_sub,map_zero] using congrArg φ hz
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hred
  have hi' : φ z=φ (x i) := sub_eq_zero.mp hi
  have hu : IsUnit (∏ j ∈ (univ:Finset (Fin k)).erase i, (z-x j)) := by
    apply IsUnit.prod_iff.mpr
    intro j hj
    apply (QeR _).mpr
    change φ (z-x j)≠0
    rw [map_sub,hi',sub_ne_zero]
    intro he
    exact (mem_erase.mp hj).1 (hx he).symm
  have hfactor : (z-x i)*(∏ j ∈ (univ:Finset (Fin k)).erase i, (z-x j))=0 := by
    rw [mul_prod_erase univ (fun j => z-x j) (mem_univ i)]
    exact hz
  exact ⟨i,sub_eq_zero.mp (hu.mul_left_eq_zero.mp hfactor)⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MvPolynomial
lemma QfK {R : Type*} [CommRing R] {s : ℕ}
    (x y : Fin s → R)
    (hu : ∀ j : ℕ, 1≤ j → j≤ s → IsUnit (j:R))
    (hp : ∀ j : ℕ, 1≤ j → j≤ s → ∑ i, x i^j=∑ i, y i^j) :
    ∀ k : ℕ, k≤ s → eval x (esymm (Fin s) R k)=eval y (esymm (Fin s) R k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hks
    by_cases hk : k=0
    · subst k
      simp
    have he (a : ℕ × ℕ) (ha : a∈(antidiagonal k).filter (fun a => a.1< k)) :
        eval x ((-1: MvPolynomial (Fin s) R)^a.1 * esymm (Fin s) R a.1 * psum (Fin s) R a.2) =
          eval y ((-1: MvPolynomial (Fin s) R)^a.1 * esymm (Fin s) R a.1 * psum (Fin s) R a.2) := by
      obtain ⟨ha,hak⟩ := mem_filter.mp ha
      have hab : a.1+a.2=k := mem_antidiagonal.mp ha
      have hj := hp a.2 (by omega) (by omega)
      have hi := ih a.1 hak (by omega)
      simp only [map_mul,map_pow,map_neg,map_one]
      rw [hi]
      have hs : eval x (psum (Fin s) R a.2)=eval y (psum (Fin s) R a.2) := by
        simpa [psum] using hj
      rw [hs]
    have hsum := sum_congr rfl he
    have hx := congrArg (eval x) (mul_esymm_eq_sum (Fin s) R k)
    have hy := congrArg (eval y) (mul_esymm_eq_sum (Fin s) R k)
    simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum] at hx hy
    apply (hu k (by omega) hks).mul_right_inj.mp
    rw [hx,hy]
    simpa only [map_mul,map_pow,map_neg,map_one] using
      congrArg (fun z : R => (-1:R)^(k+1)*z) hsum
theorem QfL {R : Type*} [CommRing R] {s : ℕ}
    (x y : Fin s → R)
    (hu : ∀ j : ℕ, 1≤ j → j≤ s → IsUnit (j:R))
    (hp : ∀ j : ℕ, 1≤ j → j≤ s → ∑ i, x i^j=∑ i, y i^j) :
    (∏ i, (Polynomial.X-Polynomial.C (x i))) =
      ∏ i, (Polynomial.X-Polynomial.C (y i)) := by
  classical
  let a : Multiset R := univ.val.map x
  let b : Multiset R := univ.val.map y
  have ha : a.card=s := by simp [a]
  have hb : b.card=s := by simp [b]
  have he : ∀ k : ℕ, a.esymm k=b.esymm k := by
    intro k
    by_cases hk : k≤ s
    · have hx := aeval_esymm_eq_multiset_esymm (Fin s) R k x
      have hy := aeval_esymm_eq_multiset_esymm (Fin s) R k y
      rw [aeval_eq_eval] at hx hy
      exact hx.symm.trans ((QfK x y hu hp k hk).trans hy)
    · rw [Multiset.esymm_of_card_lt (by omega : a.card< k),
        Multiset.esymm_of_card_lt (by omega : b.card< k)]
  have hprod : (a.map (fun t => Polynomial.X-Polynomial.C t)).prod =
      (b.map (fun t => Polynomial.X-Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,ha,hb]
    apply sum_congr rfl
    intro k _
    rw [he k]
  simpa only [a,b,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using hprod
theorem QeM {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (x y : Fin k → ZMod (p^(r+1)))
    (hp : ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j) :
    (∏ i, (Polynomial.X-Polynomial.C (x i))) =
      ∏ i, (Polynomial.X-Polynomial.C (y i)) := by
  apply QfL x y _ hp
  intro j hj hjk
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega)).mpr
  exact Nat.not_dvd_of_pos_of_lt hj (hjk.trans_lt hkp)
theorem QeP {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (x y : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => QaD p r (x i)))
    (hp : ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j) (i : Fin k) :
    ∃ j, y i=x j := by
  have hpoly := QeM hkp x y hp
  have he := congrArg (Polynomial.eval (y i)) hpoly
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at he
  have hy : ∏ j, (y i-y j)=0 := prod_eq_zero (mem_univ i) (sub_self _)
  exact QeQ x hx (y i) (he.trans hy)
theorem QeO {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => QaD p r (x i)))
    (F : Finset (Fin k → ZMod (p^(r+1))))
    (hF : ∀ y∈F, ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j) :
    F.card ≤ k^k := by
  classical
  let S : Finset (ZMod (p^(r+1))) := univ.image x
  have hs : S.card≤ k := (card_image_le).trans_eq (card_fin k)
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin k => S) := by
    intro y hy
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨j,hj⟩ := QeP hkp x y hx (hF y hy) i
    exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
  calc
    F.card ≤ (Fintype.piFinset (fun _ : Fin k => S)).card := card_le_card hsub
    _ = S.card^k := by simp
    _ ≤ k^k := Nat.pow_le_pow_left hs k
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Polynomial
theorem QeJ {R : Type*} [CommRing R] {k : ℕ}
    (P : Fin k → R[X]) (x y : Fin k → R)
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (hsum : ∀ i, ∑ j, (P i).eval (x j)=∑ j, (P i).eval (y j)) :
    ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hjk
    let l : Fin k := ⟨j-1,by omega⟩
    let Q := P l
    have hd : Q.natDegree < j+1 := by
      exact Nat.lt_succ_of_le (by
        simpa only [Q,l,Nat.sub_add_cancel hj] using hdeg l)
    have heval (z : Fin k → R) :
        (∑ i, Q.eval (z i)) = ∑ m ∈ range (j+1), Q.coeff m*(∑ i, z i^m) := by
      simp_rw [Polynomial.eval_eq_sum_range' hd]
      rw [sum_comm]
      simp_rw [← mul_sum]
    have hs := hsum l
    change (∑ i, Q.eval (x i)) = ∑ i, Q.eval (y i) at hs
    rw [heval,heval,sum_range_succ,sum_range_succ] at hs
    have hsmall : (∑ m ∈ range j, Q.coeff m*(∑ i, x i^m)) =
        ∑ m ∈ range j, Q.coeff m*(∑ i, y i^m) := by
      apply sum_congr rfl
      intro m hm
      have hmj := mem_range.mp hm
      by_cases hm0 : m=0
      · simp [hm0]
      · rw [ih m hmj (by omega) (by omega)]
    rw [hsmall] at hs
    have hu : IsUnit (Q.coeff j) := by
      simpa only [Q,l,Nat.sub_add_cancel hj] using hunit l
    exact hu.mul_right_inj.mp (add_left_cancel hs)
theorem QeL {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => QaD p r (x i)))
    (F : Finset (Fin k → ZMod (p^(r+1))))
    (hF : ∀ y∈F, ∀ i, ∑ j, (P i).eval (x j)=∑ j, (P i).eval (y j)) :
    F.card ≤ k^k := by
  apply QeO hkp x hx F
  intro y hy
  exact QeJ P x y hdeg hunit (hF y hy)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qe1 {n m a : ℕ} (hn : 0< n) (F : Finset ℕ)
    (hbound : ∀ x∈F, x< n*m) (hmod : ∀ x∈F, x%n=a) : F.card≤ m := by
  classical
  have hinj : Set.InjOn (fun x : ℕ => x/n) (F:Set ℕ) := by
    intro x hx y hy he
    change x/n=y/n at he
    calc
      x = x%n+n*(x/n) := (Nat.mod_add_div x n).symm
      _ = y%n+n*(y/n) := by rw [hmod x hx,hmod y hy,he]
      _ = y := Nat.mod_add_div y n
  have hsub : F.image (fun x => x/n) ⊆ range m := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr
      (by simpa only [Nat.mul_comm] using hbound x hx))
  calc
    F.card = (F.image (fun x => x/n)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range m).card := card_le_card hsub
    _ = m := card_range m
lemma QeN {p r j a : ℕ} [Fact p.Prime] (hj : j≤ r+1)
    (F : Finset (ZMod (p^(r+1))))
    (hmod : ∀ z∈F, z.val%(p^j)=a) : F.card≤ p^(r+1-j) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p^(r+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsize : p^j*p^(r+1-j)=p^(r+1) := by rw [← pow_add,Nat.add_sub_of_le hj]
  have hb : ∀ z∈F.image ZMod.val, z< p^j*p^(r+1-j) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    rw [hsize]
    exact ZMod.val_lt w
  have hm : ∀ z∈F.image ZMod.val, z%(p^j)=a := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact hmod w hw
  calc
    F.card = (F.image ZMod.val).card :=
      (card_image_of_injective F (ZMod.val_injective (p^(r+1)))).symm
    _ ≤ p^(r+1-j) := Qe1 (pow_pos hp.pos _) _ hb hm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Polynomial
theorem Qeu {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (F : Finset (Fin k → ZMod (p^(r+1)))) (b : Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun i => QaD p r (x i)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (x i)).val % (p^(min (j.val+1) (r+1))) = b j) :
    F.card ≤ k^k * ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)) := by
  classical
  let T : (Fin k → ZMod (p^(r+1))) → (Fin k → ZMod (p^(r+1))) :=
    fun x j => ∑ i, (P j).eval (x i)
  let S := F.image T
  let R : Fin k → Finset (ZMod (p^(r+1))) := fun j => F.image (fun x => T x j)
  have hR (j : Fin k) : (R j).card ≤ p^(r+1-min (j.val+1) (r+1)) := by
    apply QeN (Nat.min_le_right _ _) (R j)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hmod x hx j
  have hS : S ⊆ Fintype.piFinset R := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_image.mpr ⟨x,hx,rfl⟩
  have hcardS : S.card ≤ ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)) := by
    calc
      S.card ≤ (Fintype.piFinset R).card := card_le_card hS
      _ = ∏ j, (R j).card := Fintype.card_piFinset R
      _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => hR j)
  have hfiber (t : Fin k → ZMod (p^(r+1))) :
      (F.filter (fun y => T y=t)).card ≤ k^k := by
    let B := F.filter (fun y => T y=t)
    change B.card ≤ k^k
    by_cases hB : B.Nonempty
    · obtain ⟨w,hw⟩ := hB
      apply QeL hkp P hdeg hunit w
        (hnonsing w (mem_filter.mp hw).1) B
      intro y hy j
      have he : T w=T y := (mem_filter.mp hw).2.trans (mem_filter.mp hy).2.symm
      exact congrFun he j
    · simp only [not_nonempty_iff_eq_empty.mp hB,card_empty]
      exact Nat.zero_le _
  calc
    F.card = ∑ t∈S, (F.filter (fun y => T y=t)).card := card_eq_sum_card_image T F
    _ ≤ ∑ _t∈S, k^k := sum_le_sum (fun t _ => hfiber t)
    _ = S.card*k^k := by simp
    _ ≤ (∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)))*k^k :=
      Nat.mul_le_mul_right _ hcardS
    _ = _ := Nat.mul_comm _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QcU {r k : ℕ} (hrk : r≤ k) :
    (∑ j∈range k, (r-min (j+1) r)) = r*(r-1)/2 := by
  have hcut : (∑ j∈range r, (r-min (j+1) r)) =
      ∑ j∈range k, (r-min (j+1) r) := by
    apply sum_subset (range_mono hrk)
    intro j _ hj
    have hh : r≤ j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
    rw [Nat.min_eq_right (by omega),Nat.sub_self]
  rw [← hcut]
  calc
    _ = ∑ j∈range r, (r-1-j) := by
      apply sum_congr rfl
      intro j hj
      have hjr := mem_range.mp hj
      omega
    _ = ∑ j∈range r, j := sum_range_reflect (fun j => j) r
    _ = _ := sum_range_id r
theorem QcT {p r k : ℕ} (hrk : r≤ k) :
    (∏ j : Fin k, p^(r-min (j.val+1) r)) = p^(r*(r-1)/2) := by
  rw [prod_pow_eq_pow_sum]
  congr 1
  simpa only [← Fin.sum_univ_eq_sum_range] using QcU hrk
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Polynomial
open scoped Classical
theorem Qev {ι : Type*} {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ j, (P j).natDegree≤ j.val+1)
    (hunit : ∀ j, IsUnit ((P j).coeff (j.val+1)))
    (F : Finset ι) (z : ι → Fin k → ZMod (p^(r+1)))
    (f : ι → Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun j => QaD p r (z x j)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (z x i)).val % p^(min (j.val+1) (r+1)) =
        f x j % p^(min (j.val+1) (r+1))) :
    Qad F f ≤
      (k^k * ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1))) *
        Qad F (fun x => (f x,z x)) := by
  apply Qdt
  intro t _
  convert! Qeu hkp P hdeg hunit
    ((F.filter (fun x => f x=t)).image z)
    (fun j => t j % p^(min (j.val+1) (r+1))) ?_ ?_ using 1
  · congr 1
    ext y
    simp
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hnonsing x (mem_filter.mp hx).1
  · intro y hy j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hmod x (mem_filter.mp hx).1 j,(mem_filter.mp hx).2]
theorem Qew {ι : Type*} {p r k : ℕ}
    [Fact p.Prime] (hkp : k< p) (hrk : r+1≤ k)
    (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ j, (P j).natDegree≤ j.val+1)
    (hunit : ∀ j, IsUnit ((P j).coeff (j.val+1)))
    (F : Finset ι) (z : ι → Fin k → ZMod (p^(r+1)))
    (f : ι → Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun j => QaD p r (z x j)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (z x i)).val % p^(min (j.val+1) (r+1)) =
        f x j % p^(min (j.val+1) (r+1))) :
    Qad F f ≤
      (k^k * p^((r+1)*r/2)) * Qad F (fun x => (f x,z x)) := by
  have h := Qev hkp P hdeg hunit F z f hnonsing hmod
  rw [QcT hrk] at h
  simpa only [Nat.add_sub_cancel] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Polynomial
open scoped Classical
def Qah {s N : ℕ} (k : ℕ) (x : Fin s → Fin N) : Fin k → ℕ :=
  fun j => ∑ i, ((x i).val+1)^(j.val+1)
def QaG {s k N Q : ℕ} (p r : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ZMod (p^(r+1)) :=
  fun i => ((x.1 i).val+1:ℕ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeA {s k N : ℕ} (x y : Fin s → Fin N) :
    Qah k y = Qah k x ↔
      y ∈ QaJ x k := by
  rw [Qbm]
  constructor
  · intro h j hj
    have hj1 := (mem_Icc.mp hj).1
    have hjk := (mem_Icc.mp hj).2
    have he := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simpa only [Qah,Nat.sub_add_cancel hj1] using he.symm
  · intro h
    funext j
    exact (h (j.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).symm
lemma QaY (s k N : ℕ) :
    Qad (univ : Finset (Fin s → Fin N)) (Qah k) =
      Qab s k N := by
  rw [Qat,Qab]
  apply sum_congr rfl
  intro x _
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and,QeA]
lemma Qeo {s k N Q p r : ℕ} (hN : N< p^(r+1))
    (x y : (Fin k → Fin N) × (Fin s → Fin Q))
    (h : QaG p r x = QaG p r y) : x.1=y.1 := by
  funext i
  apply Fin.ext
  have he := congrArg ZMod.val (congrFun h i)
  have hx : (x.1 i).val+1< p^(r+1) := lt_of_le_of_lt (by omega) hN
  have hy : (y.1 i).val+1< p^(r+1) := lt_of_le_of_lt (by omega) hN
  simp only [QaG,ZMod.val_natCast_of_lt hx,
    ZMod.val_natCast_of_lt hy] at he
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QaQ (k N : ℕ) (m : ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  Qaj (univ : Finset (Fin N))
    (fun x j => m*((x.val+1)^(j.val+1):ℕ)) α
lemma Qb9 (k N : ℕ) (m : ℤ) :
    Continuous (QaQ k N m) := Qa6 _ _
theorem Qff (s k N : ℕ) (m : ℤ) (hm : m≠0) :
    (∫ α, ‖QaQ k N m α‖^(2*s) ∂Qac k) =
      (Qab s k N:ℝ) := by
  let f (x : Fin N) : Fin k → ℤ := fun j => m*((x.val+1)^(j.val+1):ℕ)
  let A := Fintype.piFinset (fun _ : Fin s => (univ : Finset (Fin N)))
  have h := Qbs A (fun x => ∑ i, f (x i))
  have hp (α : Fin k → AddCircle (1:ℝ)) :
      Qaj A (fun x => ∑ i, f (x i)) α =
        (QaQ k N m α)^s :=
    Qbt univ f s α
  simp_rw [hp,norm_pow,← pow_mul,Nat.mul_comm s 2] at h
  have he : Qad A (fun x => ∑ i, f (x i)) =
      Qab s k N := by
    change Qad (univ : Finset (Fin s → Fin N)) _ = _
    rw [← QaY s k N]
    apply QaX
    intro x _ y _
    constructor
    · intro hxy
      funext j
      have hj := congrFun hxy j
      simp only [Finset.sum_apply,f,← mul_sum,← Nat.cast_sum] at hj
      have hc := mul_left_cancel₀ hm hj
      exact_mod_cast hc
    · intro hxy
      funext j
      simp only [Finset.sum_apply,f,← mul_sum,← Nat.cast_sum]
      exact congrArg (fun t : ℕ => m*(t:ℤ)) (congrFun hxy j)
  rwa [he] at h
theorem Qfe {a b : ℕ} (ha : 0< a) (hb : 0< b)
    (k N : ℕ) (m : ℤ) (hm : m≠0) :
    (∫ α, ‖Qai k N α‖^(2*a) *
      ‖QaQ k N m α‖^(2*b) ∂Qac k) ≤
        (Qab (a+b) k N : ℝ) := by
  have hF : Continuous (Qai k N) :=
    Qa6 _ _
  have h := Qdm (a := 2*a) (b := 2*b)
    (Nat.mul_pos (by decide : 0<2) ha) (Nat.mul_pos (by decide : 0<2) hb) (Qai k N)
    (QaQ k N m) hF (Qb9 k N m)
    (by rw [← Nat.mul_add,Qbk,Qff _ _ _ _ hm])
  rwa [← Nat.mul_add,Qbk] at h
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
lemma QfC {d : ℕ}
    (F G : (Fin d → AddCircle (1:ℝ)) → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, 0≤ F x) (hG0 : ∀ x, 0≤ G x) :
    (∫ x, F x*G x ∂Qac d)^2 ≤
      (∫ x, (F x)^2 ∂Qac d) *
        (∫ x, (G x)^2 ∂Qac d) := by
  have h := QbU (by omega : 2≤2)
    (fun x => (F x)^2) (fun x => (G x)^2)
    (hF.pow 2) (hG.pow 2) (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  have hs (x : ℝ) (hx : 0≤ x) : (x^2)^(1/(2:ℝ))=x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  norm_num only [Nat.cast_ofNat,show (1:ℝ)-1/2=1/2 by norm_num,
    hs _ (hF0 _),hs _ (hG0 _),Nat.reduceSub,pow_one] at h
  exact h
lemma QcM {s k : ℕ} (hk : 2≤ k)
    {f g : ℝ} (hf : 0≤ f) (hg : 0≤ g) :
    (f^(2*(s+k)))^(1-1/(k:ℝ)) *
        (f^(2*s)*g^k)^(1/(k:ℝ)) = f^(2*(s+k)-2)*g := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (by omega : k≠0)
  have he : ((2*(s+k):ℕ):ℝ)*(1-1/(k:ℝ)) + ((2*s:ℕ):ℝ)*(1/(k:ℝ)) =
      ((2*(s+k)-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2≤2*(s+k))]
    push_cast
    field_simp
    ring
  rw [Real.mul_rpow (pow_nonneg hf _) (pow_nonneg hg _)]
  simp only [← Real.rpow_natCast,← Real.rpow_mul hf,← Real.rpow_mul hg]
  rw [← mul_assoc,← Real.rpow_add' hf]
  · rw [he,mul_one_div_cancel hk0,Real.rpow_one,Real.rpow_natCast]
  · rw [he]
    exact_mod_cast (by omega : 2*(s+k)-2≠0)
noncomputable def QaZ (s k N : ℕ) : ℝ :=
  ∫ α, ‖Qai k N α‖^(2*(s+k)-2) *
    ‖QaQ k N 2 α‖ ∂Qac k
theorem QcN {s k : ℕ} (hs : 0< s) (hk : 2≤ k) (N : ℕ) :
    (QaZ s k N)^(2*k) ≤
      (Qab (s+k) k N:ℝ)^(2*k-1) *
        (Qab s k N:ℝ) := by
  let F := fun α => ‖Qai k N α‖
  let G := fun α => ‖QaQ k N 2 α‖
  have hF : Continuous F := (Qa6 _ _).norm
  have hG : Continuous G := (Qb9 k N 2).norm
  have hF0 : ∀ α, 0≤ F α := fun _ => norm_nonneg _
  have hG0 : ∀ α, 0≤ G α := fun _ => norm_nonneg _
  let B := fun α => (F α)^(2*s)*(G α)^k
  have hB : Continuous B := (hF.pow _).mul (hG.pow _)
  have hB0 : ∀ α, 0≤ B α := fun α => mul_nonneg (pow_nonneg (hF0 α) _)
    (pow_nonneg (hG0 α) _)
  have hI := QbU hk (fun α => (F α)^(2*(s+k))) B
    (hF.pow _) hB (fun α => pow_nonneg (hF0 α) _) hB0
  have heq (α : Fin k → AddCircle (1:ℝ)) :
      ((F α)^(2*(s+k)))^(1-1/(k:ℝ))*(B α)^(1/(k:ℝ)) =
        (F α)^(2*(s+k)-2)*G α :=
    QcM hk (hF0 α) (hG0 α)
  simp_rw [heq] at hI
  change (QaZ s k N)^k ≤ _ at hI
  rw [Qbk] at hI
  have hC := QfC (fun α => (F α)^s*(G α)^k)
    (fun α => (F α)^s) ((hF.pow _).mul (hG.pow _)) (hF.pow _)
    (fun α => mul_nonneg (pow_nonneg (hF0 α) _) (pow_nonneg (hG0 α) _))
    (fun α => pow_nonneg (hF0 α) _)
  have hprod (α : Fin k → AddCircle (1:ℝ)) :
      ((F α)^s*(G α)^k)*(F α)^s=B α := by dsimp [B]; ring
  simp_rw [hprod,mul_pow,← pow_mul,Nat.mul_comm s 2,Nat.mul_comm k 2] at hC
  rw [Qbk] at hC
  have hM := Qfe hs (by omega : 0< k) k N 2 (by norm_num)
  have hC' : (∫ α, B α ∂Qac k)^2 ≤
      (Qab (s+k) k N:ℝ)*(Qab s k N:ℝ) :=
    hC.trans (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _))
  have hpow := pow_le_pow_left₀ (pow_nonneg
    (integral_nonneg (fun α => mul_nonneg (pow_nonneg (hF0 α) _) (hG0 α))) _) hI 2
  rw [mul_pow] at hpow
  have h := hpow.trans (mul_le_mul_of_nonneg_left hC'
    (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))
  rw [← pow_mul,← pow_mul,← mul_assoc,← pow_succ,
    show k*2=2*k by omega,show (k-1)*2+1=2*k-1 by omega] at h
  exact h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable def QaC {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) : ℕ :=
  ((F×ˢG).filter (fun x => f x.1=g x.2)).card
theorem QbK {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) :
    (∫ α, Qaj F f α * conj (Qaj G g α)
      ∂Qac k) = (QaC F G f g:ℂ) := by
  have hi (x : ι) (y : κ) : Integrable (fun α =>
      Qaa (f x) α * conj (Qaa (g y) α))
      (Qac k) := by
    simp_rw [← Qa2,← QaV]
    exact Qbj _
  unfold Qaj
  simp_rw [map_sum,sum_mul,mul_sum]
  rw [integral_finsetSum F (fun x _ => integrable_finsetSum G (fun y _ => hi x y))]
  simp_rw [integral_finsetSum G (fun y _ => hi _ y),Qbi]
  simp only [QaC,card_eq_sum_ones,sum_filter,sum_product,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
theorem QcZ {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) :
    (QaC F G f g:ℝ) ≤
      ∫ α, ‖Qaj F f α‖ * ‖Qaj G g α‖
        ∂Qac k := by
  have h := norm_integral_le_integral_norm
    (fun α => Qaj F f α * conj (Qaj G g α))
    (μ := Qac k)
  rw [QbK,Complex.norm_natCast] at h
  simpa only [norm_mul,Complex.norm_conj] using h
def QaP (n k N : ℕ) (x : Fin N × (Fin n → Fin N)) : Fin k → ℤ :=
  fun j => 2*((x.1.val+1)^(j.val+1):ℕ)+Qae k x.2 j
noncomputable def QaE (n k N : ℕ) : ℕ :=
  QaC univ univ (QaP n k N)
    (Qae (s := n+2) (N := N) k)
lemma QeX (n k N : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    Qaj univ (QaP n k N) α =
      QaQ k N 2 α * (Qai k N α)^n := by
  let f (x : Fin N) : Fin k → ℤ := fun j => 2*((x.val+1)^(j.val+1):ℕ)
  let g (x : Fin N) : Fin k → ℤ := fun j => ((x.val+1)^(j.val+1):ℕ)
  have h := QbR (univ : Finset (Fin N))
    (Fintype.piFinset (fun _ : Fin n => (univ : Finset (Fin N)))) f
    (fun x => ∑ i, g (x i)) α
  rw [Qbt] at h
  have hf : (fun x : Fin N × (Fin n → Fin N) => f x.1+∑ i, g (x.2 i)) =
      QaP n k N := by
    funext x j
    simp only [Pi.add_apply,Finset.sum_apply,QaP,
      Qae,f,g]
  rw [hf] at h
  simpa only [Fintype.piFinset_univ,univ_product_univ,QaQ,
    Qai,Qaj,f,g] using h
theorem QeW {s k : ℕ} (hk : 2≤ k) (N : ℕ) :
    (QaE (s+k-2) k N:ℝ) ≤ QaZ s k N := by
  have hn : s+k-2+2=s+k := by omega
  have h := QcZ (univ : Finset (Fin N × (Fin (s+k-2) → Fin N)))
    (univ : Finset (Fin (s+k-2+2) → Fin N)) (QaP (s+k-2) k N)
    (Qae k)
  simp_rw [QeX,show ∀ α, Qaj univ
      (Qae (s := s+k-2+2) (N := N) k) α =
        (Qai k N α)^(s+k-2+2) by
    intro α
    exact (QbA _ _ _ α).symm,
    norm_mul,norm_pow] at h
  change (QaE (s+k-2) k N:ℝ) ≤ _ at h
  convert! h using 1
  unfold QaZ
  apply integral_congr_ae
  filter_upwards [] with α
  rw [mul_comm,mul_assoc,← pow_add]
  congr 2
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdn {α : Type*} [DecidableEq α]
    {a b i j : α} (hab : a≠b) (hij : i≠j) :
    ∃ e : Equiv.Perm α, e a=i ∧ e b=j := by
  let e := Equiv.swap a i
  have hea : e a=i := Equiv.swap_apply_left _ _
  have hne : a≠e.symm j := by
    intro h
    apply hij
    calc
      i = e a := hea.symm
      _ = e (e.symm j) := congrArg e h
      _ = j := e.apply_symm_apply j
  refine ⟨e.setValue b j,?_,Equiv.setValue_eq _ _ _⟩
  change e (Equiv.swap b (e.symm j) a)=i
  rw [Equiv.swap_apply_of_ne_of_ne hab hne,hea]
lemma QdA {n k N : ℕ} (e : Equiv.Perm (Fin n))
    (x : Fin n → Fin N) :
    Qae k (x ∘ e)=Qae k x := by
  funext j
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)
def Qbb {n N : ℕ} (a : Fin N) (x : Fin n → Fin N) :
    Fin (n+2) → Fin N := Fin.cons a (Fin.cons a x)
lemma QeV {n k N : ℕ} (a : Fin N) (x : Fin n → Fin N) :
    Qae k (Qbb a x)=
      QaP n k N (a,x) := by
  funext j
  simp only [Qae,Qbb,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,QaP]
  ring
noncomputable def QaT (n k N : ℕ) (i j : Fin (n+2)) :
    Finset ((Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) :=
  univ.filter (fun xy => xy.1 i=xy.1 j ∧
    Qae k xy.1=Qae k xy.2)
lemma Qbw {n N : ℕ} (x : Fin (n+2) → Fin N) (hx : x 0=x 1) :
    Qbb (x 0) (fun a : Fin n => x a.succ.succ)=x := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun c => ?_) b
    · exact hx
    · rfl
lemma Qcw (n k N : ℕ) :
    (QaT n k N 0 1).card ≤ QaE n k N := by
  let f (xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) :=
    ((xy.1 0,fun a : Fin n => xy.1 a.succ.succ),xy.2)
  let T : Finset ((Fin N × (Fin n → Fin N)) × (Fin (n+2) → Fin N)) :=
    univ.filter (fun x => QaP n k N x.1=Qae k x.2)
  have hmap : Set.MapsTo f (QaT n k N 0 1) T := by
    intro xy hxy
    obtain ⟨hc,hv⟩ := (mem_filter.mp hxy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change QaP n k N (xy.1 0,fun a => xy.1 a.succ.succ) = _
    rw [← QeV,Qbw xy.1 hc]
    exact hv
  have hinj : Set.InjOn f (QaT n k N 0 1) := by
    intro xy hxy uv huv heq
    have hc := (mem_filter.mp hxy).2.1
    have hd := (mem_filter.mp huv).2.1
    have ha := congrArg (fun z => z.1.1) heq
    have ht := congrArg (fun z => z.1.2) heq
    have hy := congrArg Prod.snd heq
    change xy.1 0=uv.1 0 at ha
    change (fun a : Fin n => xy.1 a.succ.succ)=
      (fun a : Fin n => uv.1 a.succ.succ) at ht
    change xy.2=uv.2 at hy
    apply Prod.ext _ hy
    rw [← Qbw xy.1 hc,← Qbw uv.1 hd]
    exact congrArg₂ Qbb ha ht
  have h := card_le_card_of_injOn f hmap hinj
  simpa only [T,QaE,QaC,univ_product_univ] using h
theorem QeI {n k N : ℕ} (i j : Fin (n+2)) (hij : i≠j) :
    (QaT n k N i j).card ≤ QaE n k N := by
  obtain ⟨e,he0,he1⟩ := Qdn
    (show (0 : Fin (n+2))≠1 by
      intro h
      have h' : (0:ℕ)=1 := congrArg Fin.val h
      omega) hij
  let f (xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) := (xy.1 ∘ e,xy.2)
  apply le_trans (b := (QaT n k N 0 1).card)
  · apply card_le_card_of_injOn f
    · intro xy hxy
      obtain ⟨hc,hv⟩ := (mem_filter.mp hxy).2
      change f xy ∈ QaT n k N 0 1
      simp only [QaT,mem_filter,mem_univ,true_and,f,
        Function.comp_apply,he0,he1]
      exact ⟨hc,(QdA e xy.1).trans hv⟩
    · intro xy _ uv _ heq
      have hy := congrArg (fun z : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) => z.2) heq
      change xy.2=uv.2 at hy
      apply Prod.ext _ hy
      funext a
      have ha := congrFun (congrArg Prod.fst heq) (e.symm a)
      simpa only [f,Function.comp_apply,e.apply_symm_apply] using ha
  · exact Qcw n k N
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical ComplexConjugate
lemma Qbf {α : Type*} {k : ℕ}
    (F : Finset α) (f : α → Fin k → ℤ) :
    QaC F F f f=Qad F f := by
  have h := QbK F F f f
  simp_rw [Complex.mul_conj'] at h
  simp_rw [← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal,Qbs] at h
  exact_mod_cast h.symm
lemma Qc0 {α β : Type*} {k : ℕ}
    (F : Finset α) (G : Finset β) (f : α → Fin k → ℤ) (g : β → Fin k → ℤ) :
    QaC F G f g=QaC G F g f := by
  unfold QaC
  simp only [card_eq_sum_ones,sum_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [eq_comm]
theorem Qdl {α : Type*} {k : ℕ}
    (F G : Finset α) (f : α → Fin k → ℤ) :
    Qad F f ≤ 2*QaC (F\G) F f f + Qad G f := by
  let A := (((F\G)×ˢF).filter (fun x => f x.1=f x.2))
  let B := ((F×ˢ(F\G)).filter (fun x => f x.1=f x.2))
  let C := ((G×ˢG).filter (fun x => f x.1=f x.2))
  have hc : ((F×ˢF).filter (fun x => f x.1=f x.2)) ⊆ A∪B∪C := by
    intro x hx
    have hx' := mem_filter.mp hx
    have hxF := mem_product.mp hx'.1
    by_cases h1 : x.1∈G
    · by_cases h2 : x.2∈G
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,hx'.2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨hxF.1,mem_sdiff.mpr ⟨hxF.2,h2⟩⟩,hx'.2⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hxF.1,h1⟩,hxF.2⟩,hx'.2⟩))
  have hcard : QaC F F f f ≤ A.card+B.card+C.card := by
    exact (card_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le A B) _))
  have hb : B.card=A.card := Qc0 F (F\G) f f
  have hC : C.card=Qad G f := Qbf G f
  rw [Qbf,hb,hC] at hcard
  change _ ≤ 2*A.card+_
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qdk {α β γ : Type*} [Add γ]
    (F : Finset α) (G : Finset β) (f : α → γ) (g : β → γ) :
    F.card * Qad G g ≤
      Qad (F×ˢG) (fun x => f x.1+g x.2) := by
  rw [Qat,Qat,sum_product,mul_sum]
  have hl (a : α) (ha : a∈F) (b : β) :
      (G.filter (fun y => g y=g b)).card ≤
        ((F×ˢG).filter (fun y => f y.1+g y.2=f a+g b)).card := by
    calc
      _ = ({a}×ˢ(G.filter (fun y => g y=g b))).card := by simp
      _ ≤ _ := by
        apply card_le_card
        intro y hy
        obtain ⟨hy1,hy2⟩ := mem_product.mp hy
        have hy1' : y.1=a := mem_singleton.mp hy1
        obtain ⟨hyG,hyg⟩ := mem_filter.mp hy2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hy1' ▸ ha,hyG⟩,by rw [hy1',hyg]⟩
  calc
    _ = ∑ _a∈F, ∑ b∈G, (G.filter (fun y => g y=g b)).card := by
      rw [← mul_sum]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b _
      exact hl a ha b
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def halaszTupleJoin (a b N : ℕ) :
    ((Fin a → Fin N) × (Fin b → Fin N)) ≃ (Fin (a+b) → Fin N) where
  toFun x := Fin.append x.1 x.2
  invFun y := (fun i => y (i.castAdd b),fun i => y (i.natAdd a))
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp
  right_inv y := Fin.append_castAdd_natAdd
lemma QbX {a b k N : ℕ} (x : (Fin a → Fin N) × (Fin b → Fin N)) :
    Qah k (halaszTupleJoin a b N x) =
      Qah k x.1+Qah k x.2 := by
  funext j
  unfold Qah halaszTupleJoin
  rw [Fin.sum_univ_add]
  simp only [Equiv.coe_fn_mk,Fin.append_left,Fin.append_right,Pi.add_apply]
theorem Qf0 (a b k N : ℕ) :
    Qad ((univ : Finset (Fin a → Fin N))×ˢ(univ : Finset (Fin b → Fin N)))
      (fun x => Qah k x.1+Qah k x.2) =
      Qab (a+b) k N := by
  let e := halaszTupleJoin a b N
  have he := QbO
    (univ : Finset ((Fin a → Fin N) × (Fin b → Fin N))) e e.injective.injOn
    (Qah k)
  have he' : Qad (univ : Finset (Fin (a+b) → Fin N))
      (Qah k) =
      Qad (univ : Finset ((Fin a → Fin N) × (Fin b → Fin N)))
        (fun x => Qah k (e x)) := by
    convert! he using 1
    congr 1
    ext y
    simp only [mem_image,mem_univ,true_and,true_iff]
    exact e.surjective y
  rw [QaY] at he'
  rw [he']
  simp only [univ_product_univ]
  apply QaX
  intro x _ y _
  rw [QbX,QbX]
theorem halasz_vinogradov_diagonal_extension (s k N : ℕ) :
    N^k*Qab s k N ≤ Qab (k+s) k N := by
  have h := Qdk
    (univ : Finset (Fin k → Fin N)) (univ : Finset (Fin s → Fin N))
    (Qah k) (Qah k)
  rw [QaY,Qf0] at h
  simpa using h
end TPC
end OAI
namespace OAI
namespace TPC
lemma QcL {k : ℕ} (hk : 0< k) {A B I C R : ℝ}
    (hA : 0< A) (hB : 0< B) (hC : 0≤ C) (hR : C^2< R)
    (hdiag : R^k*B≤ A) (hmoment : I^(2*k)≤ A^(2*k-1)*B) : C*I< A := by
  by_contra hn
  have hAI : A≤ C*I := le_of_not_gt hn
  have hpow := pow_le_pow_left₀ hA.le hAI (2*k)
  rw [mul_pow] at hpow
  have ha : A^(2*k) ≤ C^(2*k)*A^(2*k-1)*B := by
    calc
      A^(2*k) ≤ C^(2*k)*I^(2*k) := hpow
      _ ≤ C^(2*k)*(A^(2*k-1)*B) :=
        mul_le_mul_of_nonneg_left hmoment (pow_nonneg hC _)
      _ = _ := by ring
  have hb := QcP (by omega : 1≤2*k) hA ha
  have hRpow : C^(2*k)< R^k := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ hR (sq_nonneg C) (by omega)
  have hstrict : C^(2*k)*B< R^k*B := mul_lt_mul_of_pos_right hRpow hB
  linarith
theorem QcO {s k N : ℕ} (hs : 0< s) (hk : 2≤ k)
    {C : ℝ} (hC : 0≤ C) (hN : C^2< N) :
    C*QaZ s k N < (Qab (s+k) k N:ℝ) := by
  have hN0 : 0< N := by exact_mod_cast lt_of_le_of_lt (sq_nonneg C) hN
  have hJs : 0<(Qab s k N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos hN0) (Qch s k N)
  have hJ : 0<(Qab (s+k) k N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos hN0)
      (Qch (s+k) k N)
  have hdiag : (N:ℝ)^k*(Qab s k N:ℝ) ≤
      (Qab (s+k) k N:ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_comm k s] using
      halasz_vinogradov_diagonal_extension s k N)
  exact QcL (by omega : 0< k) hJ hJs hC hN hdiag
    (QcN hs hk N)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaS {n N ℓ : ℕ} (L : Fin ℓ → Fin n) :
    Finset (Fin n → Fin N) := univ.filter (fun x => Function.Injective (x ∘ L))
noncomputable def Qbn {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2)) : ℕ :=
  (univ.filter (fun xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) =>
    ¬Function.Injective (xy.1 ∘ L) ∧
    Qae k xy.1=Qae k xy.2)).card
theorem Qct {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2))
    (hL : Function.Injective L) :
    Qbn (k := k) (N := N) L ≤ ℓ^2*QaE n k N := by
  let P := (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun ij => ij.1≠ij.2)
  let S := fun ij : Fin ℓ × Fin ℓ => QaT n k N (L ij.1) (L ij.2)
  have hsub : (univ.filter (fun xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) =>
      ¬Function.Injective (xy.1 ∘ L) ∧
      Qae k xy.1=Qae k xy.2)) ⊆
      P.biUnion S := by
    intro xy hxy
    obtain ⟨hbad,hfreq⟩ := (mem_filter.mp hxy).2
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hbad
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hne⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,hij,hfreq⟩
  have hP : P.card≤ℓ^2 := by
    calc
      P.card ≤ (univ : Finset (Fin ℓ × Fin ℓ)).card := card_filter_le _ _
      _ = ℓ^2 := by simp [pow_two]
  calc
    Qbn (k := k) (N := N) L ≤ (P.biUnion S).card := card_le_card hsub
    _ ≤ ∑ ij∈P, (S ij).card := card_biUnion_le
    _ ≤ ∑ _ij∈P, QaE n k N := by
      apply sum_le_sum
      intro ij hij
      exact QeI _ _ (fun h => (mem_filter.mp hij).2 (hL h))
    _ = P.card*QaE n k N := by simp
    _ ≤ ℓ^2*QaE n k N := Nat.mul_le_mul_right _ hP
lemma Qbu (n k N : ℕ) :
    Qad (univ : Finset (Fin n → Fin N)) (Qae k) =
      Qab n k N := by
  rw [← QaY n k N]
  apply QaX
  intro x _ y _
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    simp only [Qae,← Nat.cast_sum] at hj
    exact_mod_cast hj
  · intro h
    funext j
    simp only [Qae,← Nat.cast_sum]
    exact_mod_cast congrFun h j
theorem Qem {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2))
    (hL : Function.Injective L) :
    Qab (n+2) k N ≤ 2*(ℓ^2*QaE n k N) +
      Qad (QaS (N := N) L) (Qae k) := by
  have h := Qdl (univ : Finset (Fin (n+2) → Fin N))
    (QaS (N := N) L) (Qae k)
  rw [Qbu] at h
  apply h.trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left 2
  convert! Qct (k := k) (N := N) L hL using 1
  unfold QaC Qbn
  congr 1
  ext xy
  simp only [mem_filter,mem_product,mem_sdiff,mem_univ,true_and,
    QaS,and_true]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qc4 {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (W : Finset (Fin k → ℤ)) :
    (univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W)).card≤
      W.card*Qaw f 0 := by
  have hsub : univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W) ⊆
      W.biUnion (fun w => univ.filter (fun xy : ι×ι => f xy.1-f xy.2=w)) := by
    intro xy hxy
    exact mem_biUnion.mpr ⟨f xy.1-f xy.2,(mem_filter.mp hxy).2,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ w∈W,(univ.filter (fun xy : ι×ι => f xy.1-f xy.2=w)).card := card_biUnion_le
    _ = ∑ w∈W,Qaw f w := rfl
    _ ≤ ∑ _w∈W,Qaw f 0 :=
      sum_le_sum (fun w _ => Qgc f w)
    _ = _ := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
noncomputable def Qag {k : ℕ} (γ : Fin k → ℝ)
    (m : Fin k → ℤ) : Fin k → AddCircle (1:ℝ) :=
  fun j => ((γ j*(m j:ℝ):ℝ):AddCircle (1:ℝ))
lemma Qfd {k : ℕ} (γ : Fin k → ℝ) (m n : Fin k → ℤ) :
    Qaa m (Qag γ n)=
      Qaa n (Qag γ m) := by
  unfold Qaa Qag
  apply prod_congr rfl
  intro j _
  rw [fourier_coe_apply,fourier_coe_apply]
  congr 1
  push_cast
  ring
lemma Qfh (γ d : ℝ) :
    ‖((|γ| * d:ℝ):AddCircle (1:ℝ))‖=‖((γ*d:ℝ):AddCircle (1:ℝ))‖ := by
  rcases le_total 0 γ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_mul,AddCircle.coe_neg,norm_neg]
lemma Qfg {k : ℕ} (γ δ : Fin k → ℝ) (m n : Fin k → ℤ) :
    Qas δ (Qag γ m) (Qag γ n) ↔
      Qas δ (Qag (fun j => |γ j|) m)
        (Qag (fun j => |γ j|) n) := by
  unfold Qas Qag
  simp only [← AddCircle.coe_sub,← mul_sub,Qfh]
lemma Qf4 {k M : ℕ} (s : ℕ) (a : Fin M → ℂ)
    (α : Fin k → AddCircle (1:ℝ)) :
    (∑ b : Fin M,a b*Qaa
      (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)) α)^s=
      ∑ x : Fin s → Fin M,(∏ i,a (x i))*
        Qaa (Qae k x) α := by
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← Qbx]
  congr 2
  ext j
  simp [Qae]
lemma Qfi {k M : ℕ} (s : ℕ) (γ : Fin k → ℝ)
    (a : Fin M → ℂ) (m : Fin k → ℤ) :
    (∑ b : Fin M,a b*Qaa m
      (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))))^s=
      ∑ x : Fin s → Fin M,(∏ i,a (x i))*
        Qaa m
          (Qag γ (Qae k x)) := by
  simp_rw [Qfd γ m]
  rw [Qf4]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa9 (L : ℕ) (γ δ : ℝ) : Finset ℤ :=
  (Icc (-(L:ℤ)) L).filter (fun d => ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ)
lemma QdN (L : ℕ) {γ δ : ℝ}
    (hγ : 0<γ) (hδ : 0≤δ) (hδhalf : δ≤1/2) :
    ((Qa9 L γ δ).card:ℝ)≤4*(L:ℝ)*δ+2*L*γ+4*δ/γ+2 := by
  apply QdM _ (Nat.cast_nonneg _) hγ hδ hδhalf
  intro d hd
  obtain ⟨hd,hn⟩ := mem_filter.mp hd
  refine ⟨?_,hn⟩
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  exact_mod_cast abs_le.mpr ⟨hl,hu⟩
lemma QdO (L : ℕ) (γ δ : ℝ) :
    ((Qa9 L γ δ).card:ℝ)≤2*(L:ℝ)+1 := by
  have h := card_filter_le (Icc (-(L:ℤ)) L)
    (fun d => ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ)
  have he : ((Icc (-(L:ℤ)) (L:ℤ)).card:ℤ)=2*(L:ℤ)+1 := by
    rw [Int.card_Icc_of_le]
    · ring
    · omega
  have heR : ((Icc (-(L:ℤ)) (L:ℤ)).card:ℝ)=2*(L:ℝ)+1 := by exact_mod_cast he
  change ((Qa9 L γ δ).card:ℝ)≤_
  rw [← heR]
  exact_mod_cast h
theorem QeC {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (L : Fin k → ℕ) (γ δ : Fin k → ℝ)
    (hγ : ∀ j,0<γ j) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hdiff : ∀ x y j, |f x j-f y j|≤(L j:ℤ)) :
    ((univ.filter (fun xy : ι×ι => Qas δ
      (Qag γ (f xy.1)) (Qag γ (f xy.2)))).card:ℝ)≤
      (Qaw f 0:ℝ)*
        ∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2) := by
  let W := Fintype.piFinset (fun j => Qa9 (L j) (γ j) (2*δ j))
  have hsub : univ.filter (fun xy : ι×ι => Qas δ
      (Qag γ (f xy.1)) (Qag γ (f xy.2))) ⊆
      univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W) := by
    intro xy hxy
    have hn := (mem_filter.mp hxy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr (abs_le.mp (hdiff xy.1 xy.2 j)),?_⟩
    have hh := hn j
    simpa only [Qag,Pi.sub_apply,← AddCircle.coe_sub,
      ← mul_sub,← Int.cast_sub] using hh
  have hcount := (card_le_card hsub).trans (Qc4 f W)
  have hW : (W.card:ℝ)≤∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2) := by
    simp only [W,Fintype.card_piFinset,Nat.cast_prod]
    apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro j _
    have hh := QdN (L j) (hγ j)
      (show 0≤2*δ j from mul_nonneg (by norm_num) (hδ j)) (show 2*δ j≤1/2 by linarith [hδquarter j])
    apply le_min (QdO (L j) (γ j) (2*δ j))
    convert! hh using 1; ring
  calc
    _ ≤ (W.card:ℝ)*(Qaw f 0:ℝ) := by exact_mod_cast hcount
    _ ≤ (∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2))*
        (Qaw f 0:ℝ) :=
      mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _
theorem QeD {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (L : Fin k → ℕ) (γ δ : Fin k → ℝ)
    (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hdiff : ∀ x y j, |f x j-f y j|≤(L j:ℤ)) :
    ((univ.filter (fun xy : ι×ι => Qas δ
      (Qag γ (f xy.1)) (Qag γ (f xy.2)))).card:ℝ)≤
      (Qaw f 0:ℝ)*
        ∏ j,min (2*(L j:ℝ)+1)
          (8*(L j:ℝ)*δ j+2*L j* |γ j| +8*δ j/ |γ j| +2) := by
  have he : (univ.filter (fun xy : ι×ι => Qas δ
      (Qag γ (f xy.1)) (Qag γ (f xy.2)))) =
      univ.filter (fun xy : ι×ι => Qas δ
        (Qag (fun j => |γ j|) (f xy.1))
        (Qag (fun j => |γ j|) (f xy.2))) := by
    ext xy
    simp only [mem_filter,Qfg γ δ]
  rw [he]
  exact QeC f L (fun j => |γ j|) δ
    (fun j => abs_pos.mpr (hγ j)) hδ hδquarter hdiff
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qbz {s k M : ℕ} (x : Fin s → Fin M) (j : Fin k) :
    0≤ Qae k x j := by
  unfold Qae
  exact sum_nonneg (fun _ _ => Int.natCast_nonneg _)
lemma Qby {s k M : ℕ} (x : Fin s → Fin M) (j : Fin k) :
    Qae k x j≤(s*M^(j.val+1):ℕ) := by
  unfold Qae
  have hh : (∑ i, ((x i).val+1)^(j.val+1))≤ s*M^(j.val+1) := by
    calc
      _ ≤ ∑ _i : Fin s,M^(j.val+1) := sum_le_sum (fun i _ =>
        Nat.pow_le_pow_left (by omega : (x i).val+1≤ M) _)
      _ = _ := by simp
  exact_mod_cast hh
lemma QfQ {s k M : ℕ}
    (x y : Fin s → Fin M) (j : Fin k) :
    |Qae k x j-Qae k y j|≤
      (s*M^(j.val+1):ℕ) := by
  apply abs_le.mpr
  constructor <;> linarith [Qbz x j,
    Qbz y j,Qby x j,
    Qby y j]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qez {k M : ℕ} (s : ℕ) (S : Finset (Fin k → ℤ))
    (a : Fin M → ℂ) (γ δ : Fin k → ℝ) (ha : ∀ b,‖a b‖≤1)
    (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hphase : ∀ m∈S,∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)^2*(∑ m∈S,
      ‖∑ b : Fin M,a b*Qaa m
        (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s))≤
      (∏ j,2*δ j)*(Qab s k M:ℝ)*
        ∏ j,min (2*((s*M^(j.val+1):ℕ):ℝ)+1)
          (8*((s*M^(j.val+1):ℕ):ℝ)*δ j+2*((s*M^(j.val+1):ℕ):ℝ)* |γ j| +
            8*δ j/ |γ j| +2) := by
  let F : (Fin s → Fin M) → Fin k → ℤ := Qae k
  let A : (Fin s → Fin M) → ℂ := fun x => ∏ i,a (x i)
  let β : (Fin s → Fin M) → Fin k → AddCircle (1:ℝ) :=
    fun x => Qag γ (F x)
  have hA (x : Fin s → Fin M) : ‖A x‖≤1 := by
    change ‖∏ i,a (x i)‖≤1
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin s,(1:ℝ) := prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => ha _)
      _ = 1 := by simp
  have hh := Qgb (univ : Finset (Fin s → Fin M)) S β A δ
    (fun x _ => hA x) hδ (fun j => (hδquarter j).trans (by norm_num)) hphase
  have hc := QeD F (fun j => s*M^(j.val+1)) γ δ hγ hδ hδquarter
    (fun x y j => QfQ x y j)
  rw [← Qdu,Qbu] at hc
  have hV : 0≤∏ j,2*δ j := prod_nonneg (fun j _ =>
    mul_nonneg (by norm_num) (hδ j))
  have hp := mul_le_mul_of_nonneg_left hc hV
  simp only [univ_product_univ] at hh
  have hs := hh.trans hp
  have he (m : Fin k → ℤ) :
      ‖∑ x : Fin s → Fin M,A x*Qaa m (β x)‖^2=
      ‖∑ b : Fin M,a b*Qaa m
        (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s) := by
    rw [show (∑ x : Fin s → Fin M,A x*Qaa m (β x))=
      (∑ b : Fin M,a b*Qaa m
        (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))))^s from
      (Qfi s γ a m).symm]
    rw [norm_pow,← pow_mul,Nat.mul_comm s 2]
  simpa only [he,mul_assoc] using hs
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbT {ι : Type*} (S : Finset ι)
    (w f : ι → ℝ) (hw : ∀ i, 0≤ w i) (hf : ∀ i, 0≤ f i)
    {s : ℕ} (hs : 1≤ s) :
    (∑ i∈S, w i*f i)^s ≤ (∑ i∈S,w i)^(s-1)*(∑ i∈S,w i*(f i)^s) := by
  have hsR : (1:ℝ)≤ s := by exact_mod_cast hs
  have hs0 : (s:ℝ)≠0 := by exact_mod_cast (by omega : s≠0)
  have h := Real.inner_le_weight_mul_Lp_of_nonneg S hsR w f hw hf
  have hp := pow_le_pow_left₀ (sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))) h s
  have hW : 0≤∑ i∈S,w i := sum_nonneg (fun i _ => hw i)
  have hF : 0≤∑ i∈S,w i*(f i)^(s:ℝ) := sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _))
  have he : (1-(s:ℝ)⁻¹)*(s:ℝ)=((s-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hs,Nat.cast_one]
    field_simp
  rw [mul_pow,← Real.rpow_mul_natCast hW,← Real.rpow_mul_natCast hF,
    he,inv_mul_cancel₀ hs0,Real.rpow_one,Real.rpow_natCast] at hp
  simpa only [Real.rpow_natCast] using hp
theorem Qdy {ι : Type*} (S : Finset ι)
    (w f : ι → ℝ) (hw : ∀ i, 0≤ w i) (hf : ∀ i, 0≤ f i)
    {s : ℕ} (hs : 1≤ s) :
    (∑ i∈S,w i*f i)^(2*s) ≤
      (∑ i∈S,w i)^(2*s-2)*(∑ i∈S,(w i)^2)*(∑ i∈S,(f i)^(2*s)) := by
  have h := QbT S w f hw hf hs
  have hp := pow_le_pow_left₀ (pow_nonneg
    (sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))) s) h 2
  have hc := sum_mul_sq_le_sq_mul_sq S w (fun i => (f i)^s)
  rw [mul_pow,← pow_mul,← pow_mul] at hp
  rw [show s*2=2*s by omega,show (s-1)*2=2*s-2 by omega] at hp
  simp only [← pow_mul,show s*2=2*s by omega] at hc
  exact hp.trans (by
    have hh := mul_le_mul_of_nonneg_left hc (pow_nonneg
      (sum_nonneg (s := S) (fun i _ => hw i)) (2*s-2))
    simpa only [mul_assoc] using hh)
lemma QcS {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    {r : ℕ} (hr : 1≤ r) :
    ‖∑ i∈S,z i‖^r≤(S.card:ℝ)^(r-1)*(∑ i∈S,‖z i‖^r) := by
  have hh := QbT S (fun _ => (1:ℝ)) (fun i => ‖z i‖)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _) hr
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S z) r
  exact hn.trans (by simpa using hh)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdw {α β : Type*} (F : Finset α) (f : α → β) (z : β → ℂ) :
    ‖∑ a∈F,z (f a)‖≤∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ)*‖z c‖ := by
  apply (norm_sum_le _ _).trans_eq
  rw [← sum_fiberwise_of_maps_to (s := F) (t := F.image f) (g := f)
    (fun a ha => mem_image_of_mem f ha)]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ _a∈F.filter (fun a => f a=c), ‖z c‖ := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = _ := by simp
theorem Qdv {α β : Type*} (F : Finset α) (f : α → β)
    (z : β → ℂ) {s : ℕ} (hs : 1≤ s) :
    ‖∑ a∈F,z (f a)‖^(2*s) ≤ (F.card:ℝ)^(2*s-2)*
      (Qad F f:ℝ)*(∑ c∈F.image f,‖z c‖^(2*s)) := by
  have h := Qdy (F.image f)
    (fun c => ((F.filter (fun a => f a=c)).card:ℝ)) (fun c => ‖z c‖)
    (fun _ => Nat.cast_nonneg _) (fun _ => norm_nonneg _) hs
  have hcard : (∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ))=(F.card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_image f F).symm
  have henergy : (∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ)^2)=
      (Qad F f:ℝ) := by
    simp only [Qad,Nat.cast_sum,Nat.cast_pow]
  rw [hcard,henergy] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (Qdw F f z) _).trans h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qc9 {ι : Type*} (B : Finset ι) (k M r s : ℕ)
    (hr : 1≤ r) (hs : 1≤ s) (α : ι → Fin k → AddCircle (1:ℝ)) :
    ∃ ε : ι → ℂ, (∀ b, ‖ε b‖=1) ∧
    ‖∑ b∈B,Qai k M (α b)‖^(2*r*s) ≤
      (B.card:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*
        (Qab r k M:ℝ)*
          ∑ c∈(univ : Finset (Fin r → Fin M)).image (Qae k),
            ‖∑ b∈B,ε b*Qaa c (α b)‖^(2*s) := by
  let P := fun b => Qai k M (α b)
  choose ε hεnorm hεeq using (fun b : ι => Complex.exists_norm_eq_mul_self ((P b)^r))
  refine ⟨ε,hεnorm,?_⟩
  let V := fun c : Fin k → ℤ => ∑ b∈B,ε b*Qaa c (α b)
  have hnonneg : 0≤∑ b∈B,‖P b‖^r := sum_nonneg (fun _ _ => by positivity)
  have hexpand : ((∑ b∈B,‖P b‖^r:ℝ):ℂ)=∑ x : Fin r → Fin M,
      V (Qae k x) := by
    push_cast
    simp_rw [show ∀ b, ((‖P b‖:ℝ):ℂ)^r=ε b*(P b)^r from fun b => by
      simpa only [norm_pow,Complex.ofReal_pow] using hεeq b]
    dsimp only [P]
    simp_rw [QbA,mul_sum]
    exact sum_comm
  have hnorm : (∑ b∈B,‖P b‖^r:ℝ)=
      ‖∑ x : Fin r → Fin M,V (Qae k x)‖ := by
    have hh := congrArg norm hexpand
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnonneg] using hh
  have h1 := QcS B P hr
  have hp := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) r) h1 (2*s)
  rw [mul_pow,← pow_mul,← pow_mul,hnorm] at hp
  have h2 := Qdv (univ : Finset (Fin r → Fin M))
    (Qae k) V hs
  rw [Qbu] at h2
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← pow_mul] at h2
  have hh := mul_le_mul_of_nonneg_left h2
    (pow_nonneg (Nat.cast_nonneg B.card) ((r-1)*(2*s)))
  have he : r*(2*s)=2*r*s := by ring
  rw [he] at hp
  have himage (d : DecidableEq (Fin k → ℤ)) :
      @Finset.image (Fin r → Fin M) (Fin k → ℤ) d (Qae k) univ =
      @Finset.image (Fin r → Fin M) (Fin k → ℤ)
        (fun a b => Fintype.decidablePiFintype a b) (Qae k) univ := by
    ext c
    simp only [mem_image]
  rw [himage] at hh
  exact hp.trans (by simpa only [V,mul_assoc] using hh)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qda (k M₁ M₂ r s : ℕ) (hr : 1≤ r) (hs : 1≤ s)
    (γ δ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j)
    (hδquarter : ∀ j,δ j≤1/4)
    (hphase : ∀ j,2*Real.pi*((r*M₁^(j.val+1):ℕ):ℝ)*δ j≤1) :
    (∏ j,δ j)^2*
      ‖∑ b : Fin M₂,Qai k M₁
        (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
        (Qab r k M₁:ℝ)*(∏ j,2*δ j)*
          (Qab s k M₂:ℝ)*
            ∏ j,min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
              (8*((s*M₂^(j.val+1):ℕ):ℝ)*δ j+
                2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*δ j/ |γ j| +2) := by
  let α : Fin M₂ → Fin k → AddCircle (1:ℝ) := fun b =>
    Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))
  let S := (univ : Finset (Fin r → Fin M₁)).image (Qae k)
  obtain ⟨ε,hε,hd⟩ := Qc9 (univ : Finset (Fin M₂)) k M₁ r s hr hs α
  have hm := Qez s S ε γ δ (fun b => (hε b).le) hγ hδ hδquarter (by
    intro m hm j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    have hx : |(Qae k x j:ℝ)|≤((r*M₁^(j.val+1):ℕ):ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast Qbz x j)]
      exact_mod_cast Qby x j
    have hpi : 0≤2*Real.pi*δ j := mul_nonneg (by positivity) (hδ j)
    nlinarith [mul_le_mul_of_nonneg_left hx hpi,hphase j])
  let C := (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
    (Qab r k M₁:ℝ)
  have hC : 0≤ C := by dsimp only [C]; positivity
  have hd' :
      ‖∑ b : Fin M₂,Qai k M₁ (α b)‖^(2*r*s)≤
        C*∑ m∈S,‖∑ b : Fin M₂,ε b*Qaa m (α b)‖^(2*s) := by
    simpa only [card_univ,Fintype.card_fin,C,S] using hd
  calc
    _ ≤ (∏ j,δ j)^2*(C*∑ m∈S,
          ‖∑ b : Fin M₂,ε b*Qaa m (α b)‖^(2*s)) :=
      mul_le_mul_of_nonneg_left hd' (sq_nonneg _)
    _ = C*((∏ j,δ j)^2*∑ m∈S,
          ‖∑ b : Fin M₂,ε b*Qaa m (α b)‖^(2*s)) := by ring
    _ ≤ C*((∏ j,2*δ j)*(Qab s k M₂:ℝ)*
          ∏ j,min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
            (8*((s*M₂^(j.val+1):ℕ):ℝ)*δ j+
              2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*δ j/ |γ j| +2)) :=
      mul_le_mul_of_nonneg_left hm hC
    _ = _ := by dsimp only [C]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qao {k : ℕ} (r M : ℕ) (j : Fin k) : ℝ :=
  1/(16*(r:ℝ)*(M:ℝ)^(j.val+1))
lemma QbM {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M) (j : Fin k) :
    0< Qao r M j := by
  have hrR : 0<(r:ℝ) := by exact_mod_cast (show 0< r by omega)
  have hMR : 0<(M:ℝ) := by exact_mod_cast (show 0< M by omega)
  unfold Qao
  positivity
lemma Qdf {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M) (j : Fin k) :
    Qao r M j≤1/4 := by
  have hrR : 1≤(r:ℝ) := by exact_mod_cast hr
  have hMR : 1≤(M:ℝ) := by exact_mod_cast hM
  have hp : 1≤(M:ℝ)^(j.val+1) := one_le_pow₀ hMR
  have hd : 16≤16*(r:ℝ)*(M:ℝ)^(j.val+1) := by nlinarith
  unfold Qao
  apply (div_le_iff₀ (by linarith : 0<16*(r:ℝ)*(M:ℝ)^(j.val+1))).mpr
  linarith
lemma Qdd {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M) (j : Fin k) :
    2*Real.pi*((r*M^(j.val+1):ℕ):ℝ)*Qao r M j≤1 := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have he : 2*Real.pi*((r*M^(j.val+1):ℕ):ℝ)*Qao r M j=Real.pi/8 := by
    unfold Qao
    push_cast
    field_simp [hr0,hM0]
    ring
  rw [he]
  linarith [Real.pi_lt_four]
lemma Qde {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M) :
    (∏ j : Fin k,Qao r M j)*
      ((16*(r:ℝ))^k*(M:ℝ)^(∑ j : Fin k, (j.val+1)))=1 := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have he (j : Fin k) : Qao r M j*(16*(r:ℝ)*(M:ℝ)^(j.val+1))=1 := by
    unfold Qao
    exact one_div_mul_cancel (mul_ne_zero (mul_ne_zero (by norm_num) hr0) (pow_ne_zero _ hM0))
  calc
    _ = (∏ j : Fin k,Qao r M j)*
        (∏ j : Fin k,16*(r:ℝ)*(M:ℝ)^(j.val+1)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
    _ = ∏ j : Fin k,Qao r M j*(16*(r:ℝ)*(M:ℝ)^(j.val+1)) :=
      (prod_mul_distrib).symm
    _ = 1 := by simp only [he,prod_const_one]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QaM {k : ℕ} (r s M₁ M₂ : ℕ)
    (γ : Fin k → ℝ) (j : Fin k) : ℝ :=
  min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
    (8*((s*M₂^(j.val+1):ℕ):ℝ)*Qao r M₁ j+
      2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*Qao r M₁ j/ |γ j| +2)
theorem Qdc (k M₁ M₂ r s : ℕ) (hr : 1≤ r) (hs : 1≤ s)
    (hM₁ : 1≤ M₁) (γ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) :
    ‖∑ b : Fin M₂,Qai k M₁
      (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      (32*(r:ℝ))^k*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))*
        (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
          (Qab r k M₁:ℝ)*(Qab s k M₂:ℝ)*
            ∏ j,QaM r s M₁ M₂ γ j := by
  let δ : Fin k → ℝ := Qao r M₁
  let P := ∏ j,δ j
  let Q := (16*(r:ℝ))^k*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))
  let C := (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
    (Qab r k M₁:ℝ)
  let U := (Qab s k M₂:ℝ)*∏ j,QaM r s M₁ M₂ γ j
  have hP : 0< P := prod_pos (fun j _ => QbM hr hM₁ j)
  have hPQ : P*Q=1 := Qde hr hM₁
  have hQ : 0≤ Q := by
    dsimp only [Q]
    positivity
  have htwo : (∏ j : Fin k,2*δ j)=(2:ℝ)^k*P := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have hd := Qda k M₁ M₂ r s hr hs γ δ hγ
    (fun j => (QbM hr hM₁ j).le)
    (fun j => Qdf hr hM₁ j)
    (fun j => Qdd hr hM₁ j)
  have hscaled : P^2*
      ‖∑ b : Fin M₂,Qai k M₁
        (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      C*((2:ℝ)^k*P)*U := by
    convert! hd using 1
    dsimp only [C,U,QaM]
    rw [htwo]
    ring
  have hcancel : P*
      ‖∑ b : Fin M₂,Qai k M₁
        (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      C*(2:ℝ)^k*U := by
    apply (mul_le_mul_iff_right₀ hP).mp
    convert! hscaled using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hcancel hQ
  have hpw : (16*(r:ℝ))^k*(2:ℝ)^k=(32*(r:ℝ))^k := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    _ = Q*(P*‖∑ b : Fin M₂,Qai k M₁
        (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s)) := by
      rw [← mul_assoc,mul_comm Q P,hPQ,one_mul]
    _ ≤ Q*(C*(2:ℝ)^k*U) := hmul
    _ = ((16*(r:ℝ))^k*(2:ℝ)^k)*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))*C*U := by
      dsimp only [Q]
      ring
    _ = _ := by rw [hpw]; dsimp only [C,U]; ring
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qam {k : ℕ} (r M : ℕ)
    (γ : Fin k → ℝ) (j : Fin k) : ℝ :=
  min (2*(r:ℝ)+1) ((5/2:ℝ)/(M:ℝ)^(j.val+1)+2*r*|γ j|+
    1/(2*r*((M:ℝ)^(j.val+1))^2*|γ j|))
lemma Qf3 {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    (γ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) (j : Fin k) :
    QaM r r M M γ j≤
      (M:ℝ)^(j.val+1)*Qam r M γ j := by
  let m : ℝ := (M:ℝ)^(j.val+1)
  let g := |γ j|
  have hrR : 0<(r:ℝ) := by exact_mod_cast (show 0< r by omega)
  have hMR : 1≤(M:ℝ) := by exact_mod_cast hM
  have hm : 1≤ m := one_le_pow₀ hMR
  have hm0 : 0< m := by linarith
  have hg : 0< g := abs_pos.mpr (hγ j)
  have htriv : 2*(r:ℝ)*m+1≤ m*(2*r+1) := by nlinarith
  have he : 8*(r:ℝ)*m*(1/(16*r*m))+2*r*m*g+8*(1/(16*r*m))/g+2=
      m*((5/2:ℝ)/m+2*r*g+1/(2*r*m^2*g)) := by
    field_simp
    ring
  unfold QaM Qao Qam
  push_cast
  change min (2*((r:ℝ)*m)+1)
      (8*((r:ℝ)*m)*(1/(16*r*m))+2*((r:ℝ)*m)*g+8*(1/(16*r*m))/g+2)≤
    m*min (2*(r:ℝ)+1) ((5/2:ℝ)/m+2*r*g+1/(2*r*m^2*g))
  rw [show 8*((r:ℝ)*m)*(1/(16*r*m))+2*((r:ℝ)*m)*g+8*(1/(16*r*m))/g+2=
      8*(r:ℝ)*m*(1/(16*r*m))+2*r*m*g+8*(1/(16*r*m))/g+2 by ring,he,
    mul_min_of_nonneg _ _ hm0.le]
  apply min_le_min _ le_rfl
  simpa only [mul_assoc] using htriv
end TPC
end OAI
namespace OAI
namespace TPC
theorem Qc6 {s k n N ℓ : ℕ} (hs : 0< s) (hk : 2≤ k)
    (hn : n+2=s+k) (L : Fin ℓ → Fin (n+2)) (hL : Function.Injective L)
    (hN : (4*(ℓ:ℝ)^2)^2<(N:ℝ)) :
    Qab (n+2) k N ≤
      2*Qad (QaS (N := N) L) (Qae k) := by
  have hp := Qem (k := k) (N := N) L hL
  have hpR : (Qab (n+2) k N:ℝ) ≤
      2*((ℓ:ℝ)^2*(QaE n k N:ℝ)) +
        (Qad (QaS (N := N) L)
          (Qae k):ℝ) := by exact_mod_cast hp
  have hn' : n=s+k-2 := by omega
  have hr : (QaE n k N:ℝ) ≤ QaZ s k N := by
    rw [hn']
    exact QeW hk N
  have hc : 0≤4*(ℓ:ℝ)^2 := by positivity
  have hsmall := QcO hs hk hc hN
  rw [← hn] at hsmall
  have hbad := mul_le_mul_of_nonneg_left hr hc
  have he : (Qab (n+2) k N:ℝ) <
      2*(Qad (QaS (N := N) L)
        (Qae k):ℝ) := by
    nlinarith only [hpR,hsmall,hbad]
  exact_mod_cast he.le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qd4 {L r m : ℕ} (hL : 0< L) (hm : 0< m)
    (hbound : m< L^r) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ L≤ p) :
    (P.filter (fun p => p∣m)).card< r := by
  let D := P.filter (fun p => p∣m)
  have hsub : D⊆m.primeFactors := by
    intro p hp
    obtain ⟨hpP,hpm⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hpP).1,hpm,hm.ne'⟩
  have hdvd : (∏ p∈D, p)∣m :=
    (prod_dvd_prod_of_subset D m.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd m)
  have hprod : L^D.card≤∏ p∈D, p := by
    calc
      L^D.card = ∏ _p∈D, L := by simp
      _ ≤ ∏ p∈D, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hP p (mem_filter.mp hp).1).2)
  by_contra! hn
  change r≤ D.card at hn
  have hpow : L^r≤ L^D.card := Nat.pow_le_pow_right hL hn
  have hle := Nat.le_of_dvd hm hdvd
  exact (not_lt_of_ge (hpow.trans (hprod.trans hle))) hbound
lemma QcV {L r N : ℕ} (hL : 0< L) (hN : N≤ L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤ p)
    (a b : Fin N) (hab : a≠b) :
    (P.filter (fun p => (((a.val+1:ℕ):ZMod p)=((b.val+1:ℕ):ZMod p)))).card≤ r := by
  let m := Nat.dist (a.val+1) (b.val+1)
  have hm : 0< m := Nat.dist_pos_of_ne (fun h => hab (Fin.ext (by omega)))
  have hmN : m< N := by dsimp [m,Nat.dist]; have := a.isLt; have := b.isLt; omega
  have hd := Qd4 hL hm (hmN.trans_le hN) P hP
  apply le_trans _ hd.le
  apply card_le_card
  intro p hp
  obtain ⟨hp,hcong⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_⟩
  have hmod := (ZMod.natCast_eq_natCast_iff (a.val+1) (b.val+1) p).mp hcong
  change p∣Nat.dist (a.val+1) (b.val+1)
  rcases le_total (a.val+1) (b.val+1) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact (Nat.modEq_iff_dvd' h).mp hmod
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact (Nat.modEq_iff_dvd' h).mp hmod.symm
theorem QbF {L r N ℓ : ℕ} (hL : 0< L) (hN : N≤ L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤ p)
    (x : Fin ℓ → Fin N) (hx : Function.Injective x) :
    (P.filter (fun p => ¬Function.Injective
      (fun i => (((x i).val+1:ℕ):ZMod p)))).card≤ℓ^2*r := by
  let I := (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun ij => ij.1≠ij.2)
  let B := fun ij : Fin ℓ × Fin ℓ => P.filter (fun p =>
    ((((x ij.1).val+1:ℕ):ZMod p)=(((x ij.2).val+1:ℕ):ZMod p)))
  have hsub : (P.filter (fun p => ¬Function.Injective
      (fun i => (((x i).val+1:ℕ):ZMod p))))⊆I.biUnion B := by
    intro p hp
    obtain ⟨hpP,hbad⟩ := mem_filter.mp hp
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hbad
    exact mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hne⟩,
      mem_filter.mpr ⟨hpP,hij⟩⟩
  have hI : I.card≤ℓ^2 := by
    calc
      I.card ≤ (univ : Finset (Fin ℓ × Fin ℓ)).card := card_filter_le _ _
      _ = ℓ^2 := by simp [pow_two]
  calc
    _ ≤ (I.biUnion B).card := card_le_card hsub
    _ ≤ I.card*r := card_biUnion_le_card_mul I B r (fun ij hij =>
      QcV hL hN P hP _ _ (fun h => (mem_filter.mp hij).2 (hx h)))
    _ ≤ ℓ^2*r := Nat.mul_le_mul_right _ hI
theorem Qdo {L r N ℓ : ℕ} (hL : 0< L) (hN : N≤ L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤ p) (hcard : 2*(ℓ^2*r)< P.card)
    (x y : Fin ℓ → Fin N) (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ p∈P, Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p)) ∧
      Function.Injective (fun i => (((y i).val+1:ℕ):ZMod p)) := by
  let Bx := P.filter (fun p => ¬Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p)))
  let By := P.filter (fun p => ¬Function.Injective (fun i => (((y i).val+1:ℕ):ZMod p)))
  by_contra! hn
  have hsub : P⊆Bx∪By := by
    intro p hp
    by_cases hxp : Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hn p hp hxp⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hxp⟩)
  have hbX := QbF hL hN P hP x hx
  have hbY := QbF hL hN P hP y hy
  have hbad := (card_le_card hsub).trans (card_union_le Bx By)
  change P.card≤ Bx.card+By.card at hbad
  change Bx.card≤ℓ^2*r at hbX
  change By.card≤ℓ^2*r at hbY
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdq {α ι : Type*} {k : ℕ}
    (F : Finset α) (S : Finset ι) (G : ι → Finset α) (f : α → Fin k → ℤ)
    (hcover : ∀ x∈F, ∀ y∈F, f x=f y → ∃ i∈S, x∈G i ∧ y∈G i) :
    Qad F f≤∑ i∈S, Qad (G i) f := by
  let T := fun i => ((G i×ˢG i).filter (fun xy => f xy.1=f xy.2))
  have hsub : ((F×ˢF).filter (fun xy => f xy.1=f xy.2))⊆S.biUnion T := by
    intro xy hxy
    obtain ⟨hxy,hf⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨i,hi,hxi,hyi⟩ := hcover xy.1 hx xy.2 hy hf
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr ⟨hxi,hyi⟩,hf⟩⟩
  calc
    Qad F f = ((F×ˢF).filter (fun xy => f xy.1=f xy.2)).card :=
      (Qbf F f).symm
    _ ≤ (S.biUnion T).card := card_le_card hsub
    _ ≤ ∑ i∈S, (T i).card := card_biUnion_le
    _ = _ := sum_congr rfl (fun i _ => Qbf (G i) f)
noncomputable def Qbc {n N ℓ : ℕ}
    (L : Fin ℓ → Fin n) (p : ℕ) : Finset (Fin n → Fin N) :=
  univ.filter (fun x => Function.Injective (fun i => (((x (L i)).val+1:ℕ):ZMod p)))
theorem Qc5 {n k N ℓ R r : ℕ} (hR : 0< R)
    (hN : N≤ R^r) (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤ p)
    (hcard : 2*(ℓ^2*r)< P.card) (L : Fin ℓ → Fin n) :
    Qad (QaS (N := N) L) (Qae k) ≤
      ∑ p∈P, Qad (Qbc (N := N) L p)
        (Qae k) := by
  apply Qdq
  intro x hx y hy _
  have hxI := (mem_filter.mp hx).2
  have hyI := (mem_filter.mp hy).2
  obtain ⟨p,hp,hxp,hyp⟩ := Qdo hR hN P hP hcard
    (x ∘ L) (y ∘ L) hxI hyI
  exact ⟨p,hp,mem_filter.mpr ⟨mem_univ _,hxp⟩,mem_filter.mpr ⟨mem_univ _,hyp⟩⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbS {ι R : Type*} [Fintype ι] [CommSemiring R]
    {k : ℕ} (x y : ι → R)
    (hpower : ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j)
    (c : R) : ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, (x i+c)^j=∑ i, (y i+c)^j := by
  intro j _ hjk
  have he (z : ι → R) : (∑ i, (z i+c)^j) =
      ∑ m∈range (j+1), (∑ i, z i^m)*c^(j-m)*(Nat.choose j m:R) := by
    simp only [add_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [← sum_mul,← sum_mul]
  rw [he,he]
  apply sum_congr rfl
  intro m hm
  have hmj : m≤ j := by have := mem_range.mp hm; omega
  have hp : (∑ i, x i^m)=∑ i, y i^m := by
    by_cases hz : m=0
    · simp [hz]
    · exact hpower m (by omega) (hmj.trans hjk)
  rw [hp]
lemma QeB {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) (a : ℕ) :
    (∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j) ↔
      (∀ j : ℕ, 1≤ j → j≤ k → ∑ i, (x i+a)^j=∑ i, (y i+a)^j) := by
  constructor
  · exact fun h => QbS x y h a
  · intro h j hj hjk
    have hz : ∀ j : ℕ, 1≤ j → j≤ k →
        (∑ i, ((x i:ℤ)+a)^j)=∑ i, ((y i:ℤ)+a)^j := by
      intro j hj hjk
      exact_mod_cast h j hj hjk
    have ht := QbS _ _ hz (-(a:ℤ)) j hj hjk
    simp only [add_neg_cancel_right] at ht
    exact_mod_cast ht
lemma Qb5 {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) :
    (fun j : Fin k => ∑ i, x i^(j.val+1)) = (fun j : Fin k => ∑ i, y i^(j.val+1)) ↔
      ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j := by
  constructor
  · intro h j hj hjk
    have he := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simpa only [Nat.sub_add_cancel hj] using he
  · intro h
    funext j
    exact h (j.val+1) (by omega) (by omega)
lemma QeK {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) (a : ℕ) :
    (fun j : Fin k => ∑ i, x i^(j.val+1)) = (fun j : Fin k => ∑ i, y i^(j.val+1)) ↔
      (fun j : Fin k => ∑ i, (x i+a)^(j.val+1)) =
        (fun j : Fin k => ∑ i, (y i+a)^(j.val+1)) := by
  rw [Qb5,Qb5]
  exact QeB x y a
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Polynomial
open scoped Classical
def QaA {s k N Q : ℕ} (p a : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ℕ :=
  fun j => (∑ i, ((x.1 i).val+1+a)^(j.val+1)) +
    p^(j.val+1)*Qah k x.2 j
def QaL {s k N Q : ℕ} (p a : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ℕ :=
  fun j => Qah k x.1 j +
    ∑ i, (p*((x.2 i).val+1)-a)^(j.val+1)
lemma QcR {s k N Q p a : ℕ} (ha : a< p)
    (x y : (Fin k → Fin N) × (Fin s → Fin Q)) :
    QaL p a x = QaL p a y ↔
      QaA p a x = QaA p a y := by
  let v (z : (Fin k → Fin N) × (Fin s → Fin Q)) : (Fin k ⊕ Fin s) → ℕ :=
    Sum.elim (fun i => (z.1 i).val+1) (fun i => p*((z.2 i).val+1)-a)
  have hadd (z : (Fin k → Fin N) × (Fin s → Fin Q)) (i : Fin s) :
      p*((z.2 i).val+1)-a+a=p*((z.2 i).val+1) := by
    apply Nat.sub_add_cancel
    exact ha.le.trans (Nat.le_mul_of_pos_right p (by omega))
  have h := QeK (k := k) (v x) (v y) a
  have hraw (z : (Fin k → Fin N) × (Fin s → Fin Q)) :
      (fun j : Fin k => ∑ i, v z i^(j.val+1)) = QaL p a z := by
    funext j
    simp only [v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      QaL,Qah]
  have hshift (z : (Fin k → Fin N) × (Fin s → Fin Q)) :
      (fun j : Fin k => ∑ i, (v z i+a)^(j.val+1)) =
        QaA p a z := by
    funext j
    simp only [v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hadd,mul_pow,
      ← mul_sum,QaA,Qah]
  rw [hraw,hraw,hshift,hshift] at h
  exact h
lemma Qfm {s k N Q : ℕ} (p a r : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) (j : Fin k) :
    (∑ i, (((X+C (a : ZMod (p^(r+1))))^(j.val+1)).eval
      (QaG p r x i))).val % p^(min (j.val+1) (r+1)) =
        QaA p a x j % p^(min (j.val+1) (r+1)) := by
  have hcast : (∑ i, (((X+C (a : ZMod (p^(r+1))))^(j.val+1)).eval
      (QaG p r x i))) =
      ((∑ i, ((x.1 i).val+1+a)^(j.val+1) : ℕ) : ZMod (p^(r+1))) := by
    simp only [eval_pow,eval_add,eval_X,eval_C,QaG,Nat.cast_sum,
      Nat.cast_pow,Nat.cast_add]
  rw [hcast,ZMod.val_natCast,Nat.mod_mod_of_dvd _
    (pow_dvd_pow p (Nat.min_le_right _ _))]
  have hd : p^(min (j.val+1) (r+1)) ∣
      p^(j.val+1)*Qah k x.2 j :=
    dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.min_le_left _ _)) _
  simp only [QaA,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,
    add_zero,Nat.mod_mod]
theorem Qfn {s k N Q p r : ℕ} [Fact p.Prime]
    (hkp : k< p) (hrk : r+1≤ k) (a : ℕ)
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q)))
    (hF : ∀ x∈F, Function.Injective
      (fun i => (((x.1 i).val+1:ℕ) : ZMod p))) :
    Qad F (QaA p a) ≤
      (k^k*p^((r+1)*r/2)) * Qad F
        (fun x => (QaA p a x,QaG p r x)) := by
  apply Qew hkp hrk
    (fun j => (X+C (a : ZMod (p^(r+1))))^(j.val+1))
  · intro j
    have hb : (X+C (a : ZMod (p^(r+1)))).natDegree≤1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le (j.val+1) hb
  · intro j
    simp only [coeff_X_add_C_pow,Nat.choose_self,Nat.sub_self,pow_zero,
      Nat.cast_one,mul_one,isUnit_one]
  · intro x hx
    simpa only [QaG,map_natCast] using hF x hx
  · exact fun x _ j => Qfm p a r x j
lemma Qfo {s k N Q p r : ℕ}
    (hp : 0< p) (a : ℕ) (hN : N< p^(r+1))
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q))) :
    Qad F
      (fun x => (QaA p a x,QaG p r x)) ≤
        N^k * Qab s k Q := by
  have he : Qad F
      (fun x => (QaA p a x,QaG p r x)) =
      Qad F (fun x => (x.1,Qah k x.2)) := by
    apply QaX
    intro x _ y _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hf,hz⟩
      have hxy := Qeo hN y x hz
      refine ⟨hxy,?_⟩
      funext j
      have hj := congrFun hf j
      simp only [QaA,hxy] at hj
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) (Nat.add_left_cancel hj)
    · rintro ⟨hz,hf⟩
      constructor
      · funext j
        simp only [QaA,hz,hf]
      · funext i
        simp only [QaG,hz]
  rw [he]
  calc
    _ ≤ Qad
        ((univ : Finset (Fin k → Fin N)) ×ˢ (univ : Finset (Fin s → Fin Q)))
        (fun x => (x.1,Qah k x.2)) :=
      QbP (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) _
    _ = _ := by
      rw [Qds,QaY]
      simp
theorem QcQ {s k N Q p r a : ℕ} [Fact p.Prime]
    (hkp : k< p) (hrk : r+1≤ k) (ha : a< p) (hN : N< p^(r+1))
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q)))
    (hF : ∀ x∈F, Function.Injective
      (fun i => (((x.1 i).val+1:ℕ) : ZMod p))) :
    Qad F (QaL p a) ≤
      (k^k*p^((r+1)*r/2)) * (N^k*Qab s k Q) := by
  have he : Qad F (QaL p a) =
      Qad F (QaA p a) := by
    exact QaX F _ _ (fun x _ y _ =>
      QcR ha y x)
  rw [he]
  exact (Qfn hkp hrk a F hF).trans
    (Nat.mul_le_mul_left _ (Qfo
      (Fact.out : p.Prime).pos a hN F))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qbd {M : ℕ} (p : ℕ) (x : Fin M) : Fin (M/p+1) :=
  ⟨x.val/p,lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_of_lt x.isLt)) (Nat.lt_succ_self _)⟩
def QaW {M p : ℕ} (hp : 0< p) (x : Fin M) : Fin p :=
  ⟨x.val%p,Nat.mod_lt _ hp⟩
lemma Qe5 {M p : ℕ} (hp : 0< p) (b : Fin p)
    (x : Fin M) (hx : QaW hp x=b) :
    p*((Qbd p x).val+1)-(p-1-b.val)=x.val+1 := by
  have hm : x.val%p=b.val := congrArg Fin.val hx
  have hd := Nat.mod_add_div x.val p
  dsimp [Qbd]
  rw [Nat.mul_add,Nat.mul_one]
  omega
lemma Qe4 {M p : ℕ} (hp : 0< p) (b : Fin p) :
    Set.InjOn (Qbd (M := M) p)
      ((univ.filter (fun x : Fin M => QaW hp x=b)) : Set (Fin M)) := by
  intro x hx y hy hxy
  apply Fin.ext
  have hx' : x.val%p=b.val := congrArg Fin.val (mem_filter.mp hx).2
  have hy' : y.val%p=b.val := congrArg Fin.val (mem_filter.mp hy).2
  have hd : x.val/p=y.val/p := congrArg Fin.val hxy
  change x.val/p=y.val/p at hd
  have hdx := Nat.mod_add_div x.val p
  have hdy := Nat.mod_add_div y.val p
  rw [hd] at hdx
  omega
def Qbe {s k N M : ℕ} (p : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin M)) :
    (Fin k → Fin N) × (Fin s → Fin (M/p+1)) :=
  (x.1,fun i => Qbd p (x.2 i))
lemma Qe6 {s k N M p : ℕ} (hp : 0< p)
    (Z : Finset (Fin k → Fin N)) (b : Fin p) :
    Set.InjOn (Qbe (s := s) (k := k) (N := N) (M := M) p)
      ((Z×ˢFintype.piFinset (fun _ : Fin s =>
        univ.filter (fun x => QaW hp x=b))) :
          Finset ((Fin k → Fin N) × (Fin s → Fin M))) := by
  intro x hx y hy hxy
  apply Prod.ext
  · exact congrArg (fun z : (Fin k → Fin N) × (Fin s → Fin (M/p+1)) => z.1) hxy
  · funext i
    apply Qe4 hp b
    · exact Fintype.mem_piFinset.mp (mem_product.mp hx).2 i
    · exact Fintype.mem_piFinset.mp (mem_product.mp hy).2 i
    · exact congrFun (congrArg
        (fun z : (Fin k → Fin N) × (Fin s → Fin (M/p+1)) => z.2) hxy) i
lemma Qe7 {s k N M p : ℕ} (hp : 0< p)
    (Z : Finset (Fin k → Fin N)) (b : Fin p)
    (x : (Fin k → Fin N) × (Fin s → Fin M))
    (hx : x∈Z×ˢFintype.piFinset (fun _ : Fin s =>
      univ.filter (fun x => QaW hp x=b))) :
    QaL p (p-1-b.val) (Qbe p x) =
      fun j => Qah k x.1 j + Qah k x.2 j := by
  funext j
  dsimp [QaL,Qbe,Qah]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Qe5 hp b (x.2 i)
    (mem_filter.mp (Fintype.mem_piFinset.mp (mem_product.mp hx).2 i)).2]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QfE {ι : Type*} {k : ℕ} (S : Finset ι)
    (F : (Fin k → AddCircle (1:ℝ)) → ℂ)
    (G : ι → (Fin k → AddCircle (1:ℝ)) → ℂ)
    (hF : Continuous F) (hG : ∀ b∈S, Continuous (G b)) (n : ℕ) :
    (∫ α, ‖F α‖^2 * ‖∑ b∈S, G b α‖^(n+1) ∂Qac k) ≤
      (S.card:ℝ)^n * ∑ b∈S,
        ∫ α, ‖F α‖^2 * ‖G b α‖^(n+1) ∂Qac k := by
  have hi (b : ι) (hb : b∈S) : Integrable
      (fun α => ‖F α‖^2 * ‖G b α‖^(n+1)) (Qac k) :=
    Qcd _ ((hF.norm.pow 2).mul ((hG b hb).norm.pow _))
  have hpoint (α : Fin k → AddCircle (1:ℝ)) :
      ‖F α‖^2 * ‖∑ b∈S, G b α‖^(n+1) ≤
        (S.card:ℝ)^n * ∑ b∈S, ‖F α‖^2 * ‖G b α‖^(n+1) := by
    have hs := pow_sum_le_card_mul_sum_pow
      (s := S) (f := fun b => ‖G b α‖) (fun b _ => norm_nonneg (G b α)) n
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun b => G b α)) (n+1)
    calc
      _ ≤ ‖F α‖^2 * ((S.card:ℝ)^n * ∑ b∈S, ‖G b α‖^(n+1)) :=
        mul_le_mul_of_nonneg_left (hn.trans hs) (sq_nonneg _)
      _ = _ := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro b _
        ring
  calc
    _ ≤ ∫ α, (S.card:ℝ)^n * ∑ b∈S, ‖F α‖^2 * ‖G b α‖^(n+1)
        ∂Qac k := by
      apply integral_mono
      · exact Qcd _ ((hF.norm.pow 2).mul
          ((continuous_finsetSum S hG).norm.pow _))
      · exact (integrable_finsetSum S hi).const_mul _
      · exact hpoint
    _ = _ := by rw [integral_const_mul,integral_finsetSum S hi]
theorem Qe0 {ι κ : Type*} {k p s : ℕ}
    (hs : 0< s) (F : Finset ι) (G : Finset κ) (c : κ → Fin p)
    (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (B : ℕ)
    (hB : ∀ b : Fin p,
      Qad (F×ˢFintype.piFinset (fun _ : Fin s => G.filter (fun x => c x=b)))
        (fun x => f x.1+∑ i, g (x.2 i)) ≤ B) :
    Qad (F×ˢFintype.piFinset (fun _ : Fin s => G))
      (fun x => f x.1+∑ i, g (x.2 i)) ≤ p^(2*s)*B := by
  have hsplit (α : Fin k → AddCircle (1:ℝ)) :
      Qaj G g α =
        ∑ b : Fin p, Qaj (G.filter (fun x => c x=b)) g α := by
    exact (sum_fiberwise_of_maps_to (s := G) (t := univ) (g := c)
      (fun _ _ => mem_univ _) (fun x => Qaa (g x) α)).symm
  have h := QfE (univ : Finset (Fin p))
    (Qaj F f)
    (fun b => Qaj (G.filter (fun x => c x=b)) g)
    (Qa6 F f)
    (fun b _ => Qa6 _ g) (2*s-1)
  have hexp : 2*s-1+1=2*s := by omega
  simp_rw [hexp,← hsplit,Qdx] at h
  have hb (b : Fin p) :
      (Qad (F×ˢFintype.piFinset (fun _ : Fin s => G.filter (fun x => c x=b)))
        (fun x => f x.1+∑ i, g (x.2 i)) : ℝ) ≤ B := by
    exact_mod_cast hB b
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun b _ => hb b)) (by positivity))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hp : (p:ℝ)^(2*s-1)*((p:ℝ)*B)=(p:ℝ)^(2*s)*B := by
    rw [← mul_assoc,← pow_succ,hexp]
  rw [hp] at hh
  exact_mod_cast hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qdz {s k N M p r : ℕ} [Fact p.Prime]
    (hkp : k< p) (hrk : r+1≤ k) (hN : N< p^(r+1))
    (Z : Finset (Fin k → Fin N))
    (hZ : ∀ z∈Z, Function.Injective (fun i => (((z i).val+1:ℕ):ZMod p))) (b : Fin p) :
    Qad
      (Z×ˢFintype.piFinset (fun _ : Fin s =>
        univ.filter (fun x : Fin M => QaW (Fact.out : p.Prime).pos x=b)))
      (fun x j => Qah k x.1 j+Qah k x.2 j) ≤
      (k^k*p^((r+1)*r/2)) * (N^k*Qab s k (M/p+1)) := by
  let F := Z×ˢFintype.piFinset (fun _ : Fin s =>
    univ.filter (fun x : Fin M => QaW (Fact.out : p.Prime).pos x=b))
  let q := Qbe (s := s) (k := k) (N := N) (M := M) p
  let I := F.image q
  have hq : Set.InjOn q F := Qe6 (Fact.out : p.Prime).pos Z b
  have hI : ∀ x∈I, Function.Injective (fun i => (((x.1 i).val+1:ℕ):ZMod p)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hZ y.1 (mem_product.mp hy).1
  have ha : p-1-b.val< p := by have := b.isLt; omega
  have he := Qbr F q hq
    (fun x j => Qah k x.1 j+Qah k x.2 j)
    (QaL p (p-1-b.val))
    (fun x hx => Qe7 (Fact.out : p.Prime).pos Z b x hx)
  have hb := QcQ (a := p-1-b.val) (r := r)
    (s := s) (N := N) (Q := M/p+1) hkp hrk ha hN I hI
  apply he.trans_le
  convert! hb using 1
  congr 1
  ext z
  simp only [I,mem_image]
theorem QeE {s k N M p r : ℕ} [Fact p.Prime]
    (hs : 0< s) (hkp : k< p) (hrk : r+1≤ k) (hN : N< p^(r+1))
    (Z : Finset (Fin k → Fin N))
    (hZ : ∀ z∈Z, Function.Injective (fun i => (((z i).val+1:ℕ):ZMod p))) :
    Qad (Z×ˢ(univ : Finset (Fin s → Fin M)))
      (fun x j => Qah k x.1 j+Qah k x.2 j) ≤
      p^(2*s) * ((k^k*p^((r+1)*r/2)) * (N^k*Qab s k (M/p+1))) := by
  let f (z : Fin k → Fin N) : Fin k → ℤ := fun j => Qah k z j
  let g (x : Fin M) : Fin k → ℤ := fun j => ((x.val+1)^(j.val+1):ℕ)
  have he (G : Finset (Fin M)) :
      Qad (Z×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x => f x.1+∑ i, g (x.2 i)) =
      Qad (Z×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x j => Qah k x.1 j+Qah k x.2 j) := by
    rw [← QbQ]
    congr 1
    funext x j
    simp only [f,g,Pi.add_apply,Finset.sum_apply,Qah,Nat.cast_add,Nat.cast_sum]
  have hh := Qe0 hs Z (univ : Finset (Fin M))
    (QaW (Fact.out : p.Prime).pos) f g
    ((k^k*p^((r+1)*r/2)) * (N^k*Qab s k (M/p+1)))
    (by
      intro b
      rw [he]
      exact Qdz hkp hrk hN Z hZ b)
  rw [he] at hh
  simpa only [Fintype.piFinset_univ] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qe3 (s k N p : ℕ) :
    Qad
      (Qbc (N := N) (fun i : Fin k => i.castAdd s) p)
      (Qae k) =
    Qad
      ((univ.filter (fun z : Fin k → Fin N => Function.Injective
        (fun i => (((z i).val+1:ℕ):ZMod p))))×ˢ(univ : Finset (Fin s → Fin N)))
      (fun x j => Qah k x.1 j+Qah k x.2 j) := by
  let Z := (univ : Finset (Fin k → Fin N)).filter (fun z => Function.Injective
    (fun i => (((z i).val+1:ℕ):ZMod p)))
  let F := Z×ˢ(univ : Finset (Fin s → Fin N))
  let e := halaszTupleJoin k s N
  have himage : F.image e =
      Qbc (N := N) (fun i : Fin k => i.castAdd s) p := by
    ext x
    constructor
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have hzI := (mem_filter.mp (mem_product.mp hz).1).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa only [e,halaszTupleJoin,Equiv.coe_fn_mk,Fin.append_left] using hzI
    · intro hx
      refine mem_image.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      exact (mem_filter.mp hx).2
  have hf (z : (Fin k → Fin N) × (Fin s → Fin N)) :
      Qae k (e z) =
        (fun j => ((Qah k z.1 j+
          Qah k z.2 j:ℕ):ℤ)) := by
    funext j
    simp only [Qae,e,halaszTupleJoin,Equiv.coe_fn_mk,
      Fin.sum_univ_add,Fin.append_left,Fin.append_right,Qah,
      Nat.cast_add,Nat.cast_sum]
  have he := Qbr F e e.injective.injOn
    (fun z j => ((Qah k z.1 j+
      Qah k z.2 j:ℕ):ℤ)) (Qae k)
    (fun z _ => hf z)
  rw [QbQ] at he
  convert! he.symm using 1
  congr 1
  convert! himage.symm using 1
  ext x
  simp only [mem_image]
theorem Qe2 {s k N p : ℕ} [Fact p.Prime]
    (hs : 0< s) (hk : 0< k) (hkp : k< p) (hNp : N< p^k) :
    Qad
      (Qbc (N := N) (fun i : Fin k => i.castAdd s) p)
      (Qae k) ≤
      p^(2*s)*((k^k*p^(k*(k-1)/2))*(N^k*Qab s k (N/p+1))) := by
  rw [Qe3]
  have hk1 : k-1+1=k := Nat.sub_add_cancel hk
  have h := QeE (s := s) (M := N) (r := k-1) hs hkp (by omega)
    (by simpa only [hk1] using hNp)
    ((univ : Finset (Fin k → Fin N)).filter (fun z => Function.Injective
      (fun i => (((z i).val+1:ℕ):ZMod p))))
    (fun z hz => (mem_filter.mp hz).2)
  simpa only [hk1] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qc7 {s k m N ℓ : ℕ} (hs : 0< s) (hk : 2≤ k)
    (hm : m=s+k) (L : Fin ℓ → Fin m) (hL : Function.Injective L)
    (hN : (4*(ℓ:ℝ)^2)^2<(N:ℝ)) :
    Qab m k N ≤
      2*Qad (QaS (N := N) L) (Qae k) := by
  obtain ⟨n,hn⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
  have hnk : n+2=s+k := hn.symm.trans hm
  clear hm
  subst m
  exact Qc6 hs hk hnk L hL hN
theorem QfZ {s k N R : ℕ} (hs : 0< s) (hk : 2≤ k)
    (hsize : (4*(k:ℝ)^2)^2<(N:ℝ)) (hkR : k< R) (hNR : N< R^k)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤ p)
    (hcard : 2*(k^2*k)< P.card) :
    Qab (k+s) k N ≤
      2*∑ p∈P, p^(2*s)*((k^k*p^(k*(k-1)/2))*
        (N^k*Qab s k (N/p+1))) := by
  let L : Fin k → Fin (k+s) := fun i => i.castAdd s
  have hL : Function.Injective L := Fin.castAdd_injective k s
  have hD := Qc7 hs hk (Nat.add_comm k s) L hL hsize
  have hC := Qc5 (k := k) (N := N)
    (by omega : 0< R) hNR.le P hP hcard L
  apply hD.trans
  apply Nat.mul_le_mul_left 2
  apply hC.trans
  apply sum_le_sum
  intro p hp
  have : Fact p.Prime := ⟨(hP p hp).1⟩
  have hNp : N< p^k := hNR.trans_le (Nat.pow_le_pow_left (hP p hp).2 k)
  exact Qe2 hs (by omega) (lt_of_lt_of_le hkR (hP p hp).2) hNp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
set_option maxHeartbeats 1200000 in
theorem QfN (s k : ℕ) {N M : ℕ} (hNM : N≤ M) :
    Qab s k N≤ Qab s k M := by
  let e : (Fin s → Fin N) → (Fin s → Fin M) := fun x i => (x i).castLE hNM
  have he : Function.Injective e := by
    intro x y h
    funext i
    exact Fin.castLE_injective hNM (congrFun h i)
  have hf (x : Fin s → Fin N) :
      Qah k (e x)=Qah k x := rfl
  have hm := QbP
    (subset_univ ((univ : Finset (Fin s → Fin N)).image e)) (Qah k)
  rw [QaY] at hm
  have ht := Qbr (univ : Finset (Fin s → Fin N)) e he.injOn
    (Qah k) (Qah k) (fun x _ => hf x)
  rw [QaY] at ht
  apply ht.trans_le
  convert! hm using 1
  congr 1
  ext x
  simp only [mem_image]
theorem QfY {s k N R B : ℕ} (hs : 0< s) (hk : 2≤ k)
    (hsize : (4*(k:ℝ)^2)^2<(N:ℝ)) (hkR : k< R) (hNR : N< R^k)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤ p ∧ p≤ B)
    (hcard : 2*(k^2*k)< P.card) :
    Qab (k+s) k N ≤
      2*P.card*(B^(2*s)*((k^k*B^(k*(k-1)/2))*
        (N^k*Qab s k (N/R+1)))) := by
  have h := QfZ hs hk hsize hkR hNR P
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hcard
  have hb : ∀ p∈P, p^(2*s)*((k^k*p^(k*(k-1)/2))*
      (N^k*Qab s k (N/p+1))) ≤
      B^(2*s)*((k^k*B^(k*(k-1)/2))*(N^k*Qab s k (N/R+1))) := by
    intro p hp
    have hpB := (hP p hp).2.2
    have hdiv : N/p+1≤ N/R+1 := Nat.add_le_add_right
      (Nat.div_le_div_left (hP p hp).2.1 (by omega : 0< R)) 1
    have hcount := QfN s k hdiv
    gcongr
  apply h.trans
  have hsum := sum_le_sum hb
  simp only [sum_const,nsmul_eq_mul] at hsum
  calc
    _ ≤ 2*(P.card*(B^(2*s)*((k^k*B^(k*(k-1)/2))*
      (N^k*Qab s k (N/R+1))))) := Nat.mul_le_mul_left 2 hsum
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
lemma Qfz :
    ∀ᶠ x : ℝ in atTop, x/4≤ Chebyshev.theta x := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlog := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/32)
  have hshift : Tendsto (fun x : ℝ => x+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_id
  have hroot : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hlog2 : (1:ℝ)/2≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  filter_upwards [hshift.eventually hlog,hroot.eventually (eventually_ge_atTop (16*|C|)),
    eventually_ge_atTop (4:ℝ)] with x hl hs hx
  have hx0 : 0≤ x := by linarith
  have hxs := Real.sq_sqrt hx0
  have hlogx : Real.log (x+2)≤ x/16 := by
    change ‖Real.log (x+2)‖≤(1/32:ℝ)*‖x+2‖ at hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_nonneg (by linarith : 0≤ x+2)] at hl
    have ha := le_abs_self (Real.log (x+2))
    linarith
  have hsC : C*Real.sqrt x≤ x/16 := by
    have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
    have hc := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg x)
    nlinarith only [hm,hc,hxs]
  have hpsi := Chebyshev.psi_ge' hx0
  have htheta := hC x
  have hhalf := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0≤ x-1)
  linarith
lemma QfA {x : ℝ} (hx : 0≤ x) : Chebyshev.theta x≤2*x := by
  have hl : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have h4 : Real.log 4≤2 := by
    have he : Real.log 4=2*Real.log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
    linarith
  exact (Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right h4 hx)
def QaU (R : ℕ) : Finset ℕ := Nat.primesLE (16*R)\Nat.primesLE R
lemma Qb6 {R p : ℕ} (hp : p∈QaU R) :
    p.Prime ∧ R< p ∧ p≤16*R := by
  have h := mem_sdiff.mp hp
  have ha := Nat.mem_primesLE.mp h.1
  have hb : ¬p≤ R := by intro he; exact h.2 (Nat.mem_primesLE.mpr ⟨he,ha.2⟩)
  exact ⟨ha.2,by omega,ha.1⟩
lemma QeT (R : ℕ) :
    (∑ p∈QaU R, Real.log (p:ℝ)) =
      Chebyshev.theta (16*(R:ℝ))-Chebyshev.theta (R:ℝ) := by
  rw [show 16*(R:ℝ)=((16*R:ℕ):ℝ) by push_cast; rfl,
    Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
  apply (eq_sub_iff_add_eq).mpr
  exact sum_sdiff (f := fun p : ℕ => Real.log (p:ℝ))
    (Nat.primesLE_mono (by omega : R≤16*R))
theorem QeS :
    ∀ᶠ R : ℕ in atTop, Real.sqrt (R:ℝ)≤(QaU R).card := by
  have ht : Tendsto (fun R : ℕ => 16*(R:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<16)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [ht.eventually Qfz,ht.eventually hlog,
    eventually_ge_atTop (1:ℕ)] with R htheta hl hR
  have hR0 : (0:ℝ)< R := by exact_mod_cast (by omega : 0< R)
  have hs0 : 0< Real.sqrt (R:ℝ) := Real.sqrt_pos.mpr hR0
  have hlogBound : Real.log (16*(R:ℝ))≤ Real.sqrt (R:ℝ) := by
    change ‖Real.log (16*(R:ℝ))‖≤(1/4:ℝ)*‖(16*(R:ℝ))^(1/2:ℝ)‖ at hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
      (Real.rpow_nonneg (by positivity) _),← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0:ℝ)≤16)] at hl
    norm_num at hl
    linarith [le_abs_self (Real.log (16*(R:ℝ)))]
  have hmass : 2*(R:ℝ)≤∑ p∈QaU R, Real.log (p:ℝ) := by
    rw [QeT]
    have hu := QfA hR0.le
    linarith
  have hsum : (∑ p∈QaU R, Real.log (p:ℝ)) ≤
      ((QaU R).card:ℝ)*Real.sqrt (R:ℝ) := by
    calc
      _ ≤ ∑ _p∈QaU R, Real.sqrt (R:ℝ) := by
        apply sum_le_sum
        intro p hp
        have h := Qb6 hp
        exact (Real.log_le_log (by exact_mod_cast h.1.pos)
          (by exact_mod_cast h.2.2)).trans hlogBound
      _ = _ := by simp
  have hs := Real.sq_sqrt hR0.le
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QcK : ∃ R₀ : ℕ, ∀ s k N R : ℕ,
    0< s → 2≤ k → (4*(k:ℝ)^2)^2<(N:ℝ) → k< R → N< R^k →
    R₀≤ R → (2*(k^2*k)+1)^2≤ R →
    Qab (k+s) k N ≤
      2*(2*(k^2*k)+1)*((16*R)^(2*s)*((k^k*(16*R)^(k*(k-1)/2))*
        (N^k*Qab s k (N/R+1)))) := by
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp QeS
  refine ⟨R₀,?_⟩
  intro s k N R hs hk hsize hkR hNR hR0 hmany
  have hroot : ((2*(k^2*k)+1:ℕ):ℝ)≤ Real.sqrt (R:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hmany
  have hcard : 2*(k^2*k)+1≤(QaU R).card := by
    exact_mod_cast hroot.trans (hR₀ R hR0)
  obtain ⟨P,hP,hPcard⟩ := exists_subset_card_eq hcard
  have hb : ∀ p∈P, p.Prime ∧ R≤ p ∧ p≤16*R := by
    intro p hp
    have hh := Qb6 (hP hp)
    exact ⟨hh.1,hh.2.1.le,hh.2.2⟩
  have h := QfY hs hk hsize hkR hNR P hb
    (by rw [hPcard]; omega)
  simpa only [hPcard] using h
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qfc {k : ℕ} {x R Q a e : ℝ}
    (hx : 0< x) (hR : 0< R) (hQ : 0≤ Q) (he : 0≤ e) (hae : e≤ a)
    (hRQ : Q≤2*x/R) (hRx : R≤2*x^(1/(k:ℝ))) :
    R^a*x^k*Q^e ≤ 2^a*x^((k:ℝ)+e+(a-e)/(k:ℝ)) := by
  have hbase : 0≤ R^a*x^k := mul_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hx.le _)
  have hfirst : R^a*x^k*(2*x/R)^e =
      2^e*x^((k:ℝ)+e)*R^(a-e) := by
    rw [Real.div_rpow (by positivity : 0≤2*x) hR.le,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx.le,
      Real.rpow_add hx,Real.rpow_natCast,Real.rpow_sub hR]
    field_simp
  have hlast : 2^e*x^((k:ℝ)+e)*(2*x^(1/(k:ℝ)))^(a-e) =
      2^a*x^((k:ℝ)+e+(a-e)/(k:ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le]
    have htwo : (2:ℝ)^e*2^(a-e)=2^a := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      ring
    have hxexp : (1/(k:ℝ))*(a-e)=(a-e)/(k:ℝ) := by ring
    rw [hxexp]
    calc
      _ = (2^e*2^(a-e))*(x^((k:ℝ)+e)*x^((a-e)/(k:ℝ))) := by ring
      _ = _ := by rw [htwo,← Real.rpow_add hx]
  calc
    _ ≤ R^a*x^k*(2*x/R)^e :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hQ hRQ he) hbase
    _ = 2^e*x^((k:ℝ)+e)*R^(a-e) := hfirst
    _ ≤ 2^e*x^((k:ℝ)+e)*(2*x^(1/(k:ℝ)))^(a-e) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hRx (sub_nonneg.mpr hae))
      positivity
    _ = _ := hlast
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def halaszRootScale (N k : ℕ) : ℕ := ⌊(N:ℝ)^(1/(k:ℝ))⌋₊+1
lemma Qfa (N k : ℕ) : 0< halaszRootScale N k := by
  unfold halaszRootScale
  omega
lemma Qb8 {N k : ℕ} (hk : 0< k) : N<(halaszRootScale N k)^k := by
  have hroot : 0≤(N:ℝ)^(1/(k:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlt : (N:ℝ)^(1/(k:ℝ))<(halaszRootScale N k:ℝ) := by
    simpa only [halaszRootScale,Nat.cast_add,Nat.cast_one] using
      Nat.lt_floor_add_one ((N:ℝ)^(1/(k:ℝ)))
  have hp := pow_lt_pow_left₀ hlt hroot hk.ne'
  have he : ((N:ℝ)^(1/(k:ℝ)))^k=(N:ℝ) := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hk.ne'
  rw [he] at hp
  exact_mod_cast hp
lemma Qfb {N k : ℕ} (hN : 1≤ N) :
    (halaszRootScale N k:ℝ)≤2*(N:ℝ)^(1/(k:ℝ)) := by
  have hroot : 1≤(N:ℝ)^(1/(k:ℝ)) := Real.one_le_rpow
    (by exact_mod_cast hN) (by positivity)
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/(k:ℝ)))
  simp only [halaszRootScale,Nat.cast_add,Nat.cast_one]
  linarith
lemma Qe8 {N k T : ℕ} (hk : 0< k) (hT : T^k≤ N) :
    T< halaszRootScale N k := by
  by_contra! h
  have hpow := Nat.pow_le_pow_left h k
  have hstrict := Qb8 (N := N) hk
  omega
lemma Qe9 {N k : ℕ} (hk : 2≤ k) (hN : 2^k≤ N) :
    halaszRootScale N k≤ N := by
  let x := (N:ℝ)^(1/(k:ℝ))
  have hk0 : k≠0 := by omega
  have hx0 : 0≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hxk : x^k=(N:ℝ) := by
    simpa only [x,one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hk0
  have hx2 : (2:ℝ)≤ x := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hx0 hk0
    have hN' : (2:ℝ)^k≤(N:ℝ) := by exact_mod_cast hN
    rw [hxk] at hh
    linarith
  have hsquare : x^2≤ x^k := pow_le_pow_right₀ (by linarith : 1≤ x) hk
  have hfloor := Nat.floor_le hx0
  have hreal : (halaszRootScale N k:ℝ)≤(N:ℝ) := by
    simp only [halaszRootScale,Nat.cast_add,Nat.cast_one]
    change (⌊x⌋₊:ℝ)+1≤(N:ℝ)
    rw [hxk] at hsquare
    nlinarith
  exact_mod_cast hreal
lemma Qc8 {N R : ℕ} (hR : 0< R) (hRN : R≤ N) :
    ((N/R+1:ℕ):ℝ)≤2*(N:ℝ)/(R:ℝ) := by
  have hr : (0:ℝ)< R := by exact_mod_cast hR
  have hone : (1:ℝ)≤(N:ℝ)/(R:ℝ) :=
    (le_div_iff₀ hr).mpr (by simpa only [one_mul] using
      (show (R:ℝ)≤ N by exact_mod_cast hRN))
  have hd : ((N/R:ℕ):ℝ)≤(N:ℝ)/(R:ℝ) := Nat.cast_div_le
  push_cast
  rw [show 2*(N:ℝ)/(R:ℝ)=2*((N:ℝ)/(R:ℝ)) by ring]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
def Qay (s k : ℕ) : ℕ := 2*s+k*(k-1)/2
theorem QeF {s k N R : ℕ} {A e : ℝ}
    (hN : 0< N) (hR : 0< R) (hRN : R≤ N)
    (hroot : (R:ℝ)≤2*(N:ℝ)^(1/(k:ℝ))) (hA : 0≤ A)
    (he : 0≤ e) (hea : e≤(Qay s k:ℝ))
    (hshort : (Qab s k (N/R+1):ℝ)≤ A*((N/R+1:ℕ):ℝ)^e)
    (hstep : Qab (k+s) k N ≤
      2*(2*(k^2*k)+1)*((16*R)^(2*s)*((k^k*(16*R)^(k*(k-1)/2))*
        (N^k*Qab s k (N/R+1))))) :
    (Qab (k+s) k N:ℝ) ≤
      (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(Qay s k)))*
        (N:ℝ)^((k:ℝ)+e+((Qay s k:ℝ)-e)/(k:ℝ)) := by
  let a := Qay s k
  let C : ℝ := 2*(2*(k^2*k)+1)*(k:ℝ)^k*16^a
  have hC : 0≤ C := by dsimp [C]; positivity
  have hN0 : (0:ℝ)< N := by exact_mod_cast hN
  have hR0 : (0:ℝ)< R := by exact_mod_cast hR
  have hnat : Qab (k+s) k N ≤
      (2*(2*(k^2*k)+1)*k^k*16^a)*R^a*N^k*Qab s k (N/R+1) := by
    convert! hstep using 1
    simp only [a,Qay,pow_add,mul_pow]
    ring
  have hreal : (Qab (k+s) k N:ℝ) ≤
      C*(R:ℝ)^a*(N:ℝ)^k*(Qab s k (N/R+1):ℝ) := by
    dsimp only [C]
    exact_mod_cast hnat
  have hscale := Qfc hN0 hR0 (by positivity : (0:ℝ)≤(N/R+1:ℕ))
    he hea (Qc8 hR hRN) hroot
  rw [Real.rpow_natCast] at hscale
  have hmul := mul_le_mul_of_nonneg_left hscale (mul_nonneg hA hC)
  have h32 : (16:ℝ)^a*2^a=(32:ℝ)^a := by rw [← mul_pow]; norm_num
  calc
    (Qab (k+s) k N:ℝ)
        ≤ C*(R:ℝ)^a*(N:ℝ)^k*(A*((N/R+1:ℕ):ℝ)^e) :=
      hreal.trans (mul_le_mul_of_nonneg_left hshort (by positivity))
    _ = (A*C)*((R:ℝ)^a*(N:ℝ)^k*((N/R+1:ℕ):ℝ)^e) := by ring
    _ ≤ (A*C)*(2^a*(N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ))) := by
      simpa only [Real.rpow_natCast] using hmul
    _ = _ := by
      dsimp only [C]
      rw [show A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*16^a)*
          (2^a*(N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ))) =
          (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k)*(16^a*2^a))*
            (N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ)) by ring,h32]
      dsimp only [a]
      ring
theorem QeG : ∃ R₀ : ℕ, ∀ s k N : ℕ, ∀ A e : ℝ,
    0< s → 2≤ k → 2^k≤ N → (4*(k:ℝ)^2)^2<(N:ℝ) →
    R₀≤ halaszRootScale N k → (2*(k^2*k)+1)^2≤ halaszRootScale N k →
    k< halaszRootScale N k → 0≤ A → 0≤ e → e≤(Qay s k:ℝ) →
    ((Qab s k (N/halaszRootScale N k+1):ℝ)≤
      A*((N/halaszRootScale N k+1:ℕ):ℝ)^e) →
    (Qab (k+s) k N:ℝ) ≤
      (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(Qay s k)))*
        (N:ℝ)^((k:ℝ)+e+((Qay s k:ℝ)-e)/(k:ℝ)) := by
  obtain ⟨R₀,hstep⟩ := QcK
  refine ⟨R₀,?_⟩
  intro s k N A e hs hk hN hsize hR0 hmany hkR hA he hea hshort
  have hN0 : 0< N := (pow_pos (by omega : 0<(2:ℕ)) k).trans_le hN
  have h := hstep s k N (halaszRootScale N k) hs hk hsize hkR
    (Qb8 (by omega)) hR0 hmany
  exact QeF hN0 (Qfa N k)
    (Qe9 hk hN) (Qfb (by omega)) hA he hea hshort h
end TPC
end OAI
namespace OAI
namespace TPC
def QaI (k : ℕ) : ℕ := k*(k-1)/2
def QaH (k : ℕ) : ℕ := k+QaI k
noncomputable def QaB (k n : ℕ) : ℝ :=
  (QaI k:ℝ)*(1-1/(k:ℝ))^n
noncomputable def Qan (k n : ℕ) : ℝ :=
  2*(((n+1)*k:ℕ):ℝ)-(QaH k:ℝ)+QaB k n
lemma Qa8 {k : ℕ} (hk : 0< k) :
    (QaI k:ℝ)=(k:ℝ)*(k-1)/2 := by
  have h := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
  have hR : (2:ℝ)*(QaI k:ℝ)=(k:ℝ)*((k-1:ℕ):ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hk,Nat.cast_one] at hR
  linarith
lemma Qcf {k : ℕ} (hk : 0< k) :
    (QaH k:ℝ)=(k:ℝ)*(k+1)/2 := by
  simp only [QaH,Nat.cast_add,Qa8 hk]
  ring
lemma Qbq {k : ℕ} (hk : 0< k) :
    0≤1-1/(k:ℝ) ∧ 1-1/(k:ℝ)≤1 := by
  have hk1 : (1:ℝ)≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ)< k := by exact_mod_cast hk
  have hi : 1/(k:ℝ)≤1 := (div_le_one hk0).mpr hk1
  constructor <;> linarith [one_div_pos.mpr hk0]
lemma Qbp {k : ℕ} (hk : 0< k) (n : ℕ) :
    0≤ QaB k n ∧
      QaB k n≤(QaI k:ℝ) := by
  have hr := Qbq hk
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.1 _)
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ hr.1 hr.2)
lemma QbH (k n : ℕ) :
    QaB k (n+1)=(1-1/(k:ℝ))*QaB k n := by
  simp only [QaB,pow_succ]
  ring
lemma QbJ (k : ℕ) : Qan k 0=k := by
  simp only [Qan,QaB,pow_zero,mul_one,
    zero_add,one_mul,QaH,Nat.cast_add]
  ring
lemma QcG (k n : ℕ) :
    Qan k (n+1)=Qan k n+2*k-
      QaB k n/(k:ℝ) := by
  simp only [Qan,QbH,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring
lemma QbI {k : ℕ} (hk : 0< k) (n : ℕ) :
    (k:ℝ)≤ Qan k n ∧
      Qan k n≤(Qay ((n+1)*k) k:ℝ) := by
  have hk0 : (0:ℝ)< k := by exact_mod_cast hk
  have hd (n : ℕ) : QaB k n/(k:ℝ)≤ k := by
    apply (div_le_iff₀ hk0).mpr
    have hh := (Qbp hk n).2
    rw [Qa8 hk] at hh
    nlinarith
  constructor
  · induction n with
    | zero => exact (QbJ k).ge
    | succ n ih =>
      rw [QcG]
      linarith [hd n]
  · have hh := (Qbp hk n).2
    simp only [Qan,QaH,Nat.cast_add,
      Qay,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    change 2*(((n:ℝ)+1)*k)-((k:ℝ)+(QaI k:ℝ))+
      QaB k n ≤ 2*(((n:ℝ)+1)*k)+(QaI k:ℝ)
    linarith [show (0:ℝ)≤(QaI k:ℝ) from Nat.cast_nonneg _]
lemma QcF {k : ℕ} (hk : 0< k) (n : ℕ) :
    (k:ℝ)+Qan k n +
      ((Qay ((n+1)*k) k:ℝ)-Qan k n)/(k:ℝ) =
      Qan k (n+1) := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have ha : (Qay ((n+1)*k) k:ℝ) =
      2*(((n+1)*k:ℕ):ℝ)+(QaI k:ℝ) := by
    simp only [Qay,QaI,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
  rw [ha]
  simp only [Qan,QbH,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [Qcf hk,Qa8 hk]
  field_simp
  ring
end TPC
end OAI
namespace OAI
namespace TPC
def QaF (R₀ k : ℕ) : ℕ := R₀+(2*(k^2*k)+1)^2+k+2
def QaN (R₀ k : ℕ) : ℕ :=
  (QaF R₀ k)^k+(4*k^2)^2+2^k+1
lemma QdT {R₀ k N : ℕ} (hk : 2≤ k)
    (hN : QaN R₀ k< N) :
    2^k≤ N ∧ (4*(k:ℝ)^2)^2<(N:ℝ) ∧ R₀≤ halaszRootScale N k ∧
      (2*(k^2*k)+1)^2≤ halaszRootScale N k ∧ k< halaszRootScale N k := by
  have hparts : (QaF R₀ k)^k< N ∧
      (4*k^2)^2< N ∧ 2^k< N := by
    unfold QaN at hN
    generalize (QaF R₀ k)^k=a at *
    generalize (4*k^2)^2=b at *
    generalize 2^k=c at *
    omega
  have hsmall := hparts.2.1
  have htwo := hparts.2.2.le
  have hT := hparts.1.le
  have hroot := Qe8 (by omega : 0< k) hT
  have hR0 : R₀≤ QaF R₀ k := by
    unfold QaF
    omega
  have hm : (2*(k^2*k)+1)^2≤ QaF R₀ k := by
    unfold QaF
    omega
  have hkt : k< QaF R₀ k := by
    unfold QaF
    omega
  exact ⟨htwo,by exact_mod_cast hsmall,hR0.trans hroot.le,hm.trans hroot.le,hkt.trans hroot⟩
end TPC
end OAI
namespace OAI
namespace TPC
def Qau (R₀ k : ℕ) : ℕ :=
  k.factorial+(QaN R₀ k)^(k+k*(k-1)/2)+
    2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)+1
def Qaq (R₀ k n : ℕ) : ℕ :=
  (Qau R₀ k)^(n+1)*32^(k*n*(n+1))
lemma Qbg (R₀ k : ℕ) :
    1≤ Qau R₀ k ∧ k.factorial≤ Qau R₀ k ∧
    (QaN R₀ k)^(k+k*(k-1)/2)≤ Qau R₀ k ∧
    2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤ Qau R₀ k := by
  unfold Qau
  omega
lemma QdQ (R₀ k n : ℕ) :
    Qau R₀ k≤ Qaq R₀ k n := by
  have hb := (Qbg R₀ k).1
  have hp : Qau R₀ k≤(Qau R₀ k)^(n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (by omega : 1≤ n+1)
  have h32 : 1≤(32:ℕ)^(k*n*(n+1)) := Nat.one_le_pow _ _ (by decide)
  exact hp.trans (Nat.le_mul_of_pos_right _ (by omega))
lemma QdS (R₀ k : ℕ) :
    Qaq R₀ k 0=Qau R₀ k := by
  simp [Qaq]
theorem QdR (R₀ k n : ℕ) :
    Qaq R₀ k n *
      (2*(2*(k^2*k)+1)*k^k*32^(2*((n+1)*k)+k*(k-1)/2)) ≤
        Qaq R₀ k (n+1) := by
  have hc := (Qbg R₀ k).2.2.2
  have hfactor : 2*(2*(k^2*k)+1)*k^k*32^(2*((n+1)*k)+k*(k-1)/2) =
      (2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2))*32^(2*((n+1)*k)) := by
    rw [pow_add]
    ring
  rw [hfactor]
  calc
    _ ≤ Qaq R₀ k n *
        (Qau R₀ k*32^(2*((n+1)*k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = Qaq R₀ k (n+1) := by
      unfold Qaq
      rw [pow_succ]
      have he : k*n*(n+1)+2*((n+1)*k)=k*(n+1)*(n+1+1) := by ring
      rw [← he,pow_add]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qf1 (s k N : ℕ) : Qab s k N≤ N^(2*s) := by
  have hf (x : Fin s → Fin N) : (QaJ x k).card≤ N^s := by
    calc
      _ ≤ (univ : Finset (Fin s → Fin N)).card := card_le_card (subset_univ _)
      _ = _ := by simp
  unfold Qab
  calc
    _ ≤ ∑ _x : Fin s → Fin N, N^s := sum_le_sum (fun x _ => hf x)
    _ = _ := by simp [← pow_add,two_mul]
theorem Qft {s k N H K : ℕ} {e : ℝ}
    (hN : 1≤ N) (hNH : N≤ H) (he : (2*s:ℕ)≤ e+(K:ℝ)) :
    (Qab s k N:ℝ)≤(H:ℝ)^K*(N:ℝ)^e := by
  have hN1 : (1:ℝ)≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ)< N := lt_of_lt_of_le zero_lt_one hN1
  have hcount : (Qab s k N:ℝ)≤(N:ℝ)^(2*s) := by
    exact_mod_cast Qf1 s k N
  calc
    _ ≤ (N:ℝ)^(2*s) := hcount
    _ = (N:ℝ)^((2*s:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (N:ℝ)^(e+(K:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 he
    _ = (N:ℝ)^e*(N:ℝ)^K := by rw [Real.rpow_add hN0,Real.rpow_natCast]
    _ ≤ (N:ℝ)^e*(H:ℝ)^K := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNH) K)
      (Real.rpow_nonneg hN0.le _)
    _ = _ := mul_comm _ _
end TPC
end OAI
namespace OAI
namespace TPC
theorem QcH : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k → ∀ n N : ℕ, 1≤ N →
    (Qab ((n+1)*k) k N:ℝ) ≤
      (Qaq R₀ k n:ℝ)*(N:ℝ)^(Qan k n) := by
  obtain ⟨R₀,hstep⟩ := QeG
  refine ⟨R₀,?_⟩
  intro k hk n
  have hk0 : 0< k := by omega
  induction n with
  | zero =>
    intro N hN
    simp only [Nat.zero_add,one_mul,QbJ,
      Real.rpow_natCast,QdS]
    have hf := (Qbg R₀ k).2.1
    have hnat : Qab k k N≤ Qau R₀ k*N^k := by
      calc
        _ ≤ N^k*k.factorial := QfO (N := N) (le_refl k)
        _ ≤ N^k*Qau R₀ k := Nat.mul_le_mul_left _ hf
        _ = _ := Nat.mul_comm _ _
    exact_mod_cast hnat
  | succ n ih =>
    intro N hN
    by_cases hsmall : N≤ QaN R₀ k
    · have hd := (Qbp hk0 (n+1)).1
      have he : ((2*((n+1+1)*k):ℕ):ℝ)≤
          Qan k (n+1)+(QaH k:ℝ) := by
        unfold Qan
        push_cast
        linarith
      have hh := Qft (s := (n+1+1)*k) (k := k)
        (K := QaH k) hN hsmall he
      have hB : (QaN R₀ k)^(QaH k)≤
          Qaq R₀ k (n+1) :=
        (Qbg R₀ k).2.2.1.trans
          (QdQ R₀ k (n+1))
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hlarge : QaN R₀ k< N := by omega
      obtain ⟨hpow,hsize,hR0,hmany,hkR⟩ := QdT hk hlarge
      have hs : 0<(n+1)*k := Nat.mul_pos (by omega) hk0
      have he0 : 0≤ Qan k n :=
        (show (0:ℝ)≤ k from Nat.cast_nonneg _).trans
          (QbI hk0 n).1
      have hh := hstep ((n+1)*k) k N (Qaq R₀ k n:ℝ)
        (Qan k n) hs hk hpow hsize hR0 hmany hkR
        (Nat.cast_nonneg _) he0 (QbI hk0 n).2
        (ih (N/halaszRootScale N k+1) (Nat.le_add_left 1 _))
      rw [QcF hk0 n] at hh
      rw [show k+(n+1)*k=(n+1+1)*k by ring] at hh
      have hcoef : (Qaq R₀ k n:ℝ)*
          (2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(Qay ((n+1)*k) k)) ≤
          (Qaq R₀ k (n+1):ℝ) := by
        exact_mod_cast QdR R₀ k n
      exact hh.trans (mul_le_mul_of_nonneg_right hcoef
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
end TPC
end OAI
namespace OAI
namespace TPC
lemma QcI {k : ℕ} (hk : 2≤ k) :
    (1-1/(k:ℝ))^k≤(1/2:ℝ) := by
  have hk0 : (0:ℝ)< k := by exact_mod_cast (show 0< k by omega)
  have hq := (Qbq (by omega : 0< k)).1
  have hki : 0≤1/(k:ℝ) := by positivity
  have hb := one_add_mul_le_pow (show (-2:ℝ)≤1/(k:ℝ) by linarith) k
  have hb2 : (2:ℝ)≤(1+1/(k:ℝ))^k := by
    simpa only [mul_one_div_cancel hk0.ne',one_add_one_eq_two] using hb
  have hprod : (1-1/(k:ℝ))^k*(1+1/(k:ℝ))^k≤1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (mul_nonneg hq (by positivity))
    nlinarith [sq_nonneg (1/(k:ℝ))]
  have hp := pow_nonneg hq k
  nlinarith
lemma QcE {k : ℕ} (hk : 2≤ k) :
    QaB k (10*k)≤(k:ℝ)^2/2048 := by
  have hkpos : 0< k := by omega
  have hq := (Qbq hkpos).1
  have hp := pow_le_pow_left₀ (pow_nonneg hq k) (QcI hk) 10
  norm_num at hp
  have he : (1-1/(k:ℝ))^(10*k)=((1-1/(k:ℝ))^k)^10 := by
    rw [← pow_mul]
    congr 1
    omega
  unfold QaB
  rw [he]
  have htri0 : (0:ℝ)≤(QaI k:ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hp htri0
  rw [Qa8 hkpos] at hm
  rw [Qa8 hkpos]
  have hk0 : (0:ℝ)≤ k := Nat.cast_nonneg _
  simp only [one_div] at *
  nlinarith
theorem QcJ : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k →
    ∀ N : ℕ, 1≤ N →
    (Qab ((10*k+1)*k) k N:ℝ) ≤
      (Qaq R₀ k (10*k):ℝ)*
        (N:ℝ)^(2*(((10*k+1)*k:ℕ):ℝ)-(QaH k:ℝ)+(k:ℝ)^2/2048) := by
  obtain ⟨R₀,hmean⟩ := QcH
  refine ⟨R₀,?_⟩
  intro k hk N hN
  apply (hmean k hk (10*k) N hN).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  unfold Qan
  linarith [QcE hk]
end TPC
end OAI
namespace OAI
namespace TPC
private lemma four_terms {b e a c d f : ℕ} (hb : 4≤ b)
    (ha : a≤ b^e) (hc : c≤ b^e) (hd : d≤ b^e) (hf : f≤ b^e) :
    a+c+d+f≤ b^(e+1) := by
  rw [pow_succ]
  have hh := Nat.mul_le_mul_left (b^e) hb
  omega
lemma QdU {R₀ k : ℕ} (hk : 2≤ k) :
    QaN R₀ k≤(R₀+k+32)^(10*k) := by
  let b := R₀+k+32
  have hb : 32≤ b := by omega
  have hb1 : 1≤ b := by omega
  have hkb : k≤ b := by omega
  have hRb : R₀≤ b := by omega
  have h3 : 1≤ b^3 := Nat.one_le_pow _ _ hb1
  have hm : 2*(k^2*k)+1≤ b^4 := by
    have hk3 : k^2*k≤ b^3 := by simpa [pow_succ] using Nat.pow_le_pow_left hkb 3
    have hfour : b^3*3≤ b^3*b := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_succ] at hfour
    change b^3*3≤ b^4 at hfour
    omega
  have hm2 : (2*(k^2*k)+1)^2≤ b^8 := by
    simpa [← pow_mul] using Nat.pow_le_pow_left hm 2
  have hbe : b≤ b^8 := by simpa using pow_le_pow_right₀ hb1 (by decide : 1≤8)
  have hT : QaF R₀ k≤ b^9 := by
    exact four_terms (by omega) (hRb.trans hbe) hm2 (hkb.trans hbe)
      ((show 2≤ b by omega).trans hbe)
  have hp : (QaF R₀ k)^k≤ b^(9*k) := by
    simpa [← pow_mul] using Nat.pow_le_pow_left hT k
  have hs : (4*k^2)^2≤ b^8 := by
    have hkk := Nat.pow_le_pow_left hkb 2
    have hb2 : 4≤ b^2 := by nlinarith
    have hmul := Nat.mul_le_mul hb2 hkk
    have ht : 4*k^2≤ b^4 := by simpa [← pow_add] using hmul
    simpa [← pow_mul] using Nat.pow_le_pow_left ht 2
  have hs' : (4*k^2)^2≤ b^(9*k) := hs.trans (pow_le_pow_right₀ hb1 (by omega))
  have htwo : 2^k≤ b^(9*k) := (Nat.pow_le_pow_left (by omega : 2≤ b) k).trans
    (pow_le_pow_right₀ hb1 (by omega))
  have hone : 1≤ b^(9*k) := Nat.one_le_pow _ _ hb1
  exact (four_terms (by omega) hp hs' htwo hone).trans
    (pow_le_pow_right₀ hb1 (by omega))
lemma QdP {R₀ k : ℕ} (hk : 2≤ k) :
    Qau R₀ k≤(R₀+k+32)^(11*k^3) := by
  let b := R₀+k+32
  have hb : 32≤ b := by omega
  have hb1 : 1≤ b := by omega
  have hkb : k≤ b := by omega
  have hk1 : 1≤ k := by omega
  have hk3 : k≤ k^3 := by simpa using pow_le_pow_right₀ hk1 (by decide : 1≤3)
  have htri : k*(k-1)/2≤ k^2 := (Nat.div_le_self _ _).trans (by
    simpa [pow_two] using Nat.mul_le_mul_left k (Nat.sub_le k 1))
  have hK : k+k*(k-1)/2≤ k^2 := by
    have he := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
    have hsub : k*(k-1)=k^2-k := by
      rw [Nat.mul_sub_left_distrib,pow_two,mul_one]
    rw [hsub] at he ⊢
    have hkk : k≤ k^2 := by simpa using pow_le_pow_right₀ hk1 (by decide : 1≤2)
    omega
  have hH : (QaN R₀ k)^(k+k*(k-1)/2)≤ b^(10*k^3) := by
    have hh := Nat.pow_le_pow_left (QdU (R₀ := R₀) hk) (k+k*(k-1)/2)
    rw [← pow_mul] at hh
    apply hh.trans (pow_le_pow_right₀ hb1 _)
    nlinarith
  have hfact : k.factorial≤ b^(10*k^3) := (Nat.factorial_le_pow k).trans
    ((Nat.pow_le_pow_left hkb k).trans (pow_le_pow_right₀ hb1 (by omega)))
  have h3 : 1≤ b^3 := Nat.one_le_pow _ _ hb1
  have hm : 2*(k^2*k)+1≤ b^4 := by
    have hk3b : k^2*k≤ b^3 := by simpa [pow_succ] using Nat.pow_le_pow_left hkb 3
    have hfour : b^3*3≤ b^3*b := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_succ] at hfour
    change b^3*3≤ b^4 at hfour
    omega
  have hstep : 2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤ b^(10*k^3) := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (show 2≤ b by omega) hm) (Nat.pow_le_pow_left hkb k))
      (Nat.pow_le_pow_left hb (k*(k-1)/2))
    have hh' : 2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤ b^(5+k+k*(k-1)/2) := by
      convert! hh using 1
      simp only [pow_add,pow_succ]
      ring
    apply hh'.trans (pow_le_pow_right₀ hb1 _)
    have hk2 : k^2≤ k^3 := pow_le_pow_right₀ hk1 (by decide : 2≤3)
    have hk32 : 2≤ k^3 := (show 2≤ k from hk).trans hk3
    omega
  have hone : 1≤ b^(10*k^3) := Nat.one_le_pow _ _ hb1
  exact (four_terms (by omega) hfact hH hstep hone).trans
    (pow_le_pow_right₀ hb1 (by nlinarith))
theorem Qfj {R₀ k : ℕ} (hk : 2≤ k) :
    Qaq R₀ k (10*k)≤(R₀+k+32)^(256*k^4) := by
  let b := R₀+k+32
  have hb : 32≤ b := by omega
  have hb1 : 1≤ b := by omega
  have hk1 : 1≤ k := by omega
  have h1 := Nat.pow_le_pow_left (QdP (R₀ := R₀) hk) (10*k+1)
  have h2 := Nat.pow_le_pow_left hb (k*(10*k)*(10*k+1))
  have hmul := Nat.mul_le_mul h1 h2
  unfold Qaq
  apply hmul.trans
  rw [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ hb1
  have h34 : k^3≤ k^4 := pow_le_pow_right₀ hk1 (by decide : 3≤4)
  have h24 : k^2≤ k^4 := pow_le_pow_right₀ hk1 (by decide : 2≤4)
  have he : 11*k^3*(10*k+1)+k*(10*k)*(10*k+1)=110*k^4+111*k^3+10*k^2 := by ring
  rw [he]
  omega
end TPC
end OAI
namespace OAI
namespace TPC
theorem QeU : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k →
    ∀ N : ℕ, 1≤ N →
    (Qab ((10*k+1)*k) k N:ℝ) ≤
      (R₀+k+32:ℝ)^(256*k^4)*
        (N:ℝ)^(2*(((10*k+1)*k:ℕ):ℝ)-(QaH k:ℝ)+(k:ℝ)^2/2048) := by
  obtain ⟨R₀,hmean⟩ := QcJ
  refine ⟨R₀,?_⟩
  intro k hk N hN
  apply (hmean k hk N hN).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast Qfj (R₀ := R₀) hk
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QcW (k : ℕ) :
    (∑ j : Fin k, ((j.val+1:ℕ):ℝ))=(k:ℝ)*(k+1)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    push_cast
    ring
lemma QcX {k : ℕ} (hk : 0< k) :
    ((∑ j : Fin k, (j.val+1):ℕ):ℝ)=(QaH k:ℝ) := by
  rw [Qcf hk]
  simpa only [Nat.cast_sum] using QcW k
lemma Qb3 {k r M : ℕ} (γ : Fin k → ℝ) (j : Fin k) :
    0≤ Qam r M γ j := by
  unfold Qam
  positivity
lemma QbL {k r s M₁ M₂ : ℕ} (γ : Fin k → ℝ) (j : Fin k) :
    0≤ QaM r s M₁ M₂ γ j := by
  unfold QaM Qao
  positivity
theorem QeH {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    (γ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) {C ε : ℝ}
    (hJ : (Qab r k M:ℝ)≤
      C*(M:ℝ)^(2*(r:ℝ)-((∑ j : Fin k,(j.val+1):ℕ):ℝ)+ε)) :
    ‖∑ b : Fin M,Qai k M
      (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*r) ≤
      (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*
        ∏ j,Qam r M γ j := by
  let K := ∑ j : Fin k,(j.val+1)
  let e : ℝ := 2*(r:ℝ)-(K:ℝ)+ε
  let W := ∏ j,Qam r M γ j
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0< M by omega)
  have hW0 : 0≤ W := prod_nonneg (fun j _ => Qb3 γ j)
  have hweights : (∏ j,QaM r r M M γ j)≤(M:ℝ)^K*W := by
    calc
      _ ≤ ∏ j : Fin k,(M:ℝ)^(j.val+1)*Qam r M γ j :=
        prod_le_prod (fun j _ => QbL γ j)
          (fun j _ => Qf3 hr hM γ hγ j)
      _ = _ := by rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  have hJ2 : (Qab r k M:ℝ)^2≤(C*(M:ℝ)^e)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2
  have hbase := Qdc k M M r r hr hr hM γ hγ
  have hbound :
      ‖∑ b : Fin M,Qai k M
        (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*r) ≤
      (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
        (C*(M:ℝ)^e)^2*((M:ℝ)^K*W) := by
    apply hbase.trans
    calc
      _ = (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          (Qab r k M:ℝ)^2*(∏ j,QaM r r M M γ j) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hJ2 (by positivity)) hweights
        (prod_nonneg (fun j _ => QbL γ j)) (by positivity)
  apply hbound.trans_eq
  have hr2 : 2≤2*r := by omega
  have hexp : (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+2*e+(K:ℝ)=
      4*(r:ℝ)^2+2*ε := by
    dsimp only [e]
    push_cast [Nat.cast_sub hr,Nat.cast_sub hr2]
    ring
  calc
    _ = (32*(r:ℝ))^k*C^2*
        ((M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          ((M:ℝ)^e)^2*(M:ℝ)^K)*W := by ring
    _ = (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*W := by
      rw [← Real.rpow_natCast (M:ℝ) K,← Real.rpow_natCast (M:ℝ) ((r-1)*(2*r)),
        ← Real.rpow_natCast (M:ℝ) (r*(2*r-2)),
        ← Real.rpow_natCast ((M:ℝ)^e) 2,← Real.rpow_mul hM0.le]
      rw [← Real.rpow_add hM0,← Real.rpow_add hM0,← Real.rpow_add hM0,
        ← Real.rpow_add hM0]
      norm_num only [Nat.cast_ofNat]
      rw [show (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+e*2+(K:ℝ)=
        4*(r:ℝ)^2+2*ε by nlinarith only [hexp]]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
noncomputable def halaszLogTaylor (k : ℕ) (z h : ℝ) : ℝ :=
  ∑ i∈range k,(-1:ℝ)^i*(h/z)^(i+1)/(i+1)
lemma Qei (k : ℕ) {z h : ℝ}
    (hz : 0< z) (hh : 0≤ h) (hhz : h≤ z/2) :
    |Real.log (z+h)-Real.log z-halaszLogTaylor k z h|≤2*(h/z)^(k+1) := by
  have hu : 0≤ h/z := div_nonneg hh hz.le
  have hu2 : h/z≤1/2 := (div_le_iff₀ hz).mpr (by linarith)
  have hu1 : |-(h/z)|<1 := by rw [abs_neg,abs_of_nonneg hu]; linarith
  have hl := Real.abs_log_sub_add_sum_range_le hu1 k
  have he : (∑ i∈range k, (-(h/z))^(i+1)/((i+1:ℕ):ℝ)) =
      -halaszLogTaylor k z h := by
    rw [halaszLogTaylor,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [neg_eq_neg_one_mul,mul_pow,pow_succ (-1:ℝ)]
    push_cast
    ring
  simp only [Nat.cast_add,Nat.cast_one] at he
  rw [he,sub_neg_eq_add,abs_neg,abs_of_nonneg hu] at hl
  have hlog : Real.log (z+h)=Real.log z+Real.log (1+h/z) := by
    rw [← Real.log_mul hz.ne' (by linarith : 1+h/z≠0)]
    congr 1
    field_simp
  rw [hlog]
  have hden : (h/z)^(k+1)/(1-h/z)≤2*(h/z)^(k+1) := by
    apply (div_le_iff₀ (by linarith : 0<1-h/z)).mpr
    nlinarith [pow_nonneg hu (k+1)]
  convert! hl.trans hden using 1
  congr 1
  ring
lemma Qdp (x y : ℝ) :
    ‖Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ))‖≤|x-y| := by
  have he : Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ))=
      Complex.exp (Complex.I*(y:ℂ))*
        (Complex.exp (Complex.I*((x-y:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y))
lemma Qeg (k : ℕ) {z h : ℝ} (t : ℝ)
    (hz : 0< z) (hh : 0≤ h) (hhz : h≤ z/2) :
    ‖Complex.exp (Complex.I*((t*Real.log (z+h):ℝ):ℂ))-
      Complex.exp (Complex.I*((t*(Real.log z+halaszLogTaylor k z h):ℝ):ℂ))‖≤
      2*|t| *(h/z)^(k+1) := by
  have hp := Qdp (t*Real.log (z+h))
    (t*(Real.log z+halaszLogTaylor k z h))
  have he : t*Real.log (z+h)-t*(Real.log z+halaszLogTaylor k z h)=
      t*(Real.log (z+h)-Real.log z-halaszLogTaylor k z h) := by ring
  rw [he,abs_mul] at hp
  exact hp.trans (by
    have hh := mul_le_mul_of_nonneg_left (Qei k hz hh hhz)
      (abs_nonneg t)
    nlinarith)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
noncomputable def Qak {k : ℕ} (t z : ℝ) (j : Fin k) : ℝ :=
  t*(-1:ℝ)^j.val/(2*Real.pi*(j.val+1)*z^(j.val+1))
lemma QbY {k : ℕ} {t z : ℝ}
    (ht : t≠0) (hz : z≠0) (j : Fin k) : Qak t z j≠0 := by
  unfold Qak
  exact div_ne_zero (mul_ne_zero ht (pow_ne_zero _ (by norm_num)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (by positivity)) (pow_ne_zero _ hz))
lemma Qd8 {k : ℕ} (t z : ℝ) (j : Fin k) :
    |Qak t z j|=|t|/(2*Real.pi*(j.val+1)*|z|^(j.val+1)) := by
  simp only [Qak,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    mul_one,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_pos Real.pi_pos]
  rw [abs_of_nonneg (show 0≤(j.val:ℝ)+1 by positivity)]
lemma Qef (k : ℕ) (t : ℝ) {z : ℝ} (hz : z≠0) (a b : ℕ) :
    Qaa (fun j : Fin k => ((a^(j.val+1):ℕ):ℤ))
      (Qag (Qak t z)
        (fun j => ((b^(j.val+1):ℕ):ℤ)))=
      Complex.exp (Complex.I*((t*halaszLogTaylor k z ((a*b:ℕ):ℝ):ℝ):ℂ)) := by
  have he (j : Fin k) :
      fourier ((a^(j.val+1):ℕ):ℤ)
        (Qag (Qak t z)
          (fun j => ((b^(j.val+1):ℕ):ℤ)) j)=
      Complex.exp (Complex.I*((t*((-1:ℝ)^j.val*
        (((a*b:ℕ):ℝ)/z)^(j.val+1)/(j.val+1)):ℝ):ℂ)) := by
    dsimp only [Qag]
    rw [fourier_coe_apply]
    dsimp only [Qak]
    congr 1
    push_cast
    have hzC : (z:ℂ)≠0 := by exact_mod_cast hz
    have hpiC : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    simp only [div_pow,mul_pow]
    field_simp [hzC,hpiC]
  unfold Qaa
  simp_rw [he]
  rw [← Complex.exp_sum]
  congr 1
  rw [halaszLogTaylor,← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [mul_sum,mul_sum]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qel {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    {t z : ℝ} (ht : t≠0) (hz : 0< z) (j : Fin k) :
    Qam r M (Qak t z) j =
      min (2*(r:ℝ)+1)
        ((5/2:ℝ)/(M:ℝ)^(j.val+1)+
          (r:ℝ)*|t|/(Real.pi*(j.val+1)*z^(j.val+1))+
          Real.pi*(j.val+1)*z^(j.val+1)/
            ((r:ℝ)*((M:ℝ)^(j.val+1))^2*|t|)) := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have hj0 : (j.val:ℝ)+1≠0 := by positivity
  have ht0 : |t|≠0 := abs_ne_zero.mpr ht
  unfold Qam
  rw [Qd8,abs_of_pos hz]
  congr 1
  field_simp [hr0,hM0,hj0,ht0,hz.ne',Real.pi_ne_zero]
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qej {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    {t z N A B E η : ℝ} (ht : t≠0) (hz : 0< z) (j : Fin k)
    (h₁ : 1/(M:ℝ)^(j.val+1)≤ A*N^(-η))
    (h₂ : |t|/z^(j.val+1)≤ B*N^(-η))
    (h₃ : z^(j.val+1)/(((M:ℝ)^(j.val+1))^2*|t|)≤ E*N^(-η)) :
    Qam r M (Qak t z) j ≤
      ((5/2:ℝ)*A+(r:ℝ)/(Real.pi*(j.val+1))*B+
        Real.pi*(j.val+1)/(r:ℝ)*E)*N^(-η) := by
  have hr0 : 0<(r:ℝ) := by exact_mod_cast (show 0< r by omega)
  have hj0 : 0<(j.val:ℝ)+1 := by positivity
  rw [Qel hr hM ht hz]
  apply (min_le_right _ _).trans
  have hh := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤5/2))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(r:ℝ)/(Real.pi*(j.val+1)))))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤ Real.pi*(j.val+1)/(r:ℝ)))
  convert! hh using 1
  · field_simp
  · ring
lemma QfB {N α lam d η : ℝ} (hN : 1≤ N)
    (h₁ : η≤α*d) (h₂ : η≤ d-lam) (h₃ : η≤ lam-d+2*α*d) :
    N^(-α*d)≤ N^(-η) ∧ N^(lam-d)≤ N^(-η) ∧
      N^(d-2*α*d-lam)≤ N^(-η) := by
  refine ⟨Real.rpow_le_rpow_of_exponent_le hN (by linarith),
    Real.rpow_le_rpow_of_exponent_le hN (by linarith),
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)⟩
end TPC
end OAI
namespace OAI
namespace TPC
lemma QbW {M : ℕ} (hM : 1≤ M)
    {N α : ℝ} (hN : 0< N) (hscale : N^α≤2*(M:ℝ)) (d : ℕ) :
    1/(M:ℝ)^d≤(2:ℝ)^d*N^(-α*(d:ℝ)) := by
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0< M by omega)
  have hp : N^(α*(d:ℝ))≤(2:ℝ)^d*(M:ℝ)^d := by
    calc
      _ = (N^α)^d := by rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
      _ ≤ (2*(M:ℝ))^d := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hscale d
      _ = _ := mul_pow _ _ _
  calc
    _ ≤ (2:ℝ)^d/N^(α*(d:ℝ)) := by
      apply (div_le_div_iff₀ (pow_pos hM0 d) (Real.rpow_pos_of_pos hN _)).mpr
      simpa only [one_mul] using hp
    _ = _ := by rw [show -α*(d:ℝ)= -(α*(d:ℝ)) by ring,Real.rpow_neg hN.le]; ring
lemma QdB {t z N lam : ℝ} (hN : 0< N)
    (hz : N≤ z) (ht : |t|=N^lam) (d : ℕ) :
    |t|/z^d≤ N^(lam-(d:ℝ)) := by
  have hz0 : 0< z := hN.trans_le hz
  calc
    _ ≤ |t|/N^d := div_le_div_of_nonneg_left (abs_nonneg t)
      (pow_pos hN d) (pow_le_pow_left₀ hN.le hz d)
    _ = _ := by rw [ht,Real.rpow_sub hN,Real.rpow_natCast]
lemma Qen {M : ℕ} (hM : 1≤ M)
    {t z N α lam : ℝ} (hN : 0< N) (hz : 0≤ z) (hzhi : z≤2*N)
    (ht : |t|=N^lam) (hscale : N^α≤2*(M:ℝ)) (d : ℕ) :
    z^d/(((M:ℝ)^d)^2*|t|)≤(8:ℝ)^d*N^((d:ℝ)-2*α*(d:ℝ)-lam) := by
  have hinv := QbW hM hN hscale d
  have hsq := pow_le_pow_left₀ (by positivity : 0≤1/(M:ℝ)^d) hinv 2
  have hzpow := pow_le_pow_left₀ hz hzhi d
  have hmult := mul_le_mul hzpow hsq (by positivity) (by positivity)
  have hmult' := mul_le_mul_of_nonneg_right hmult
    (Real.rpow_nonneg hN.le (-lam))
  calc
    _ = (z^d*(1/(M:ℝ)^d)^2)*N^(-lam) := by
      rw [ht,Real.rpow_neg hN.le]
      ring
    _ ≤ ((2*N)^d*((2:ℝ)^d*N^(-α*(d:ℝ)))^2)*N^(-lam) := hmult'
    _ = (8:ℝ)^d*N^((d:ℝ)-2*α*(d:ℝ)-lam) := by
      rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_natCast N d,
        ← Real.rpow_natCast (N^(-α*(d:ℝ))) 2,← Real.rpow_mul hN.le]
      norm_num only [Nat.cast_ofNat]
      have he : (2:ℝ)^d*(2:ℝ)^(d*2)=(8:ℝ)^d := by
        rw [show d*2=2*d by omega,pow_mul,← mul_pow]
        norm_num
      calc
        _ = ((2:ℝ)^d*(2:ℝ)^(d*2))*(N^(d:ℝ)*N^((-α*(d:ℝ))*(2:ℝ))*N^(-lam)) := by ring
        _ = _ := by rw [he,← Real.rpow_add hN,← Real.rpow_add hN]; congr 2; ring
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qap (k r : ℕ) : ℝ :=
  (8:ℝ)^(k+2)*(r+k+1)
lemma Qb0 (k r : ℕ) : 0< Qap k r := by
  unfold Qap
  positivity
lemma Qeb {k r : ℕ} (hr : 1≤ r) (j : Fin k) :
    (5/2:ℝ)*(2:ℝ)^(j.val+1)+(r:ℝ)/(Real.pi*(j.val+1))+
      Real.pi*(j.val+1)/(r:ℝ)*(8:ℝ)^(j.val+1) ≤ Qap k r := by
  have hrR : 1≤(r:ℝ) := by exact_mod_cast hr
  have hd : 1≤(j.val:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j.val)
  have hdk : (j.val:ℝ)+1≤ k := by exact_mod_cast (show j.val+1≤ k by omega)
  have hpi : 1≤ Real.pi*((j.val:ℝ)+1) := by nlinarith [Real.pi_gt_three]
  have hdiv : (r:ℝ)/(Real.pi*(j.val+1))≤ r := div_le_self (by positivity) hpi
  have hdiv' : Real.pi*(j.val+1)/(r:ℝ)≤4*k := by
    apply (div_le_iff₀ (by positivity : 0<(r:ℝ))).mpr
    nlinarith [Real.pi_lt_four,show (0:ℝ)≤ k by positivity]
  have hdN : j.val+1≤ k := by omega
  have hpow8 : (8:ℝ)^(j.val+1)≤(8:ℝ)^k := pow_le_pow_right₀ (by norm_num) hdN
  have hpow2 : (2:ℝ)^(j.val+1)≤(8:ℝ)^k :=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤8) _).trans hpow8
  have hterm := mul_le_mul hdiv' hpow8 (by positivity) (by positivity : (0:ℝ)≤4*k)
  have hP : 1≤(8:ℝ)^k := one_le_pow₀ (by norm_num)
  have hrP : (r:ℝ)≤ r*(8:ℝ)^k := le_mul_of_one_le_right (by positivity) hP
  unfold Qap
  rw [show (8:ℝ)^(k+2)=64*(8:ℝ)^k by rw [pow_add]; norm_num only [pow_two]; ring]
  have hkP : 0≤(k:ℝ)*(8:ℝ)^k := by positivity
  have hrP0 : 0≤(r:ℝ)*(8:ℝ)^k := by positivity
  nlinarith only [hpow2,hdiv,hterm,hP,hrP,hkP,hrP0]
lemma Qd9 {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    {t z N α lam η : ℝ} (hN : 1≤ N) (hz : N≤ z) (hzhi : z≤2*N)
    (ht : |t|=N^lam) (hscale : N^α≤2*(M:ℝ)) (j : Fin k)
    (h₁ : η≤α*(j.val+1)) (h₂ : η≤(j.val+1)-lam)
    (h₃ : η≤ lam-(j.val+1)+2*α*(j.val+1)) :
    Qam r M (Qak t z) j ≤
      Qap k r*N^(-η) := by
  have hN0 : 0< N := by linarith
  have hz0 : 0< z := hN0.trans_le hz
  have ht0 : t≠0 := by
    intro ht0
    have hp := Real.rpow_pos_of_pos hN0 lam
    rw [ht0,abs_zero] at ht
    linarith
  have hrate := QfB (d := ((j.val+1:ℕ):ℝ)) hN
    (by simpa only [Nat.cast_add,Nat.cast_one] using h₁)
    (by simpa only [Nat.cast_add,Nat.cast_one] using h₂)
    (by simpa only [Nat.cast_add,Nat.cast_one] using h₃)
  have ha := (QbW hM hN0 hscale (j.val+1)).trans
    (mul_le_mul_of_nonneg_left hrate.1 (by positivity : (0:ℝ)≤2^(j.val+1)))
  have hb := (QdB hN0 hz ht (j.val+1)).trans hrate.2.1
  have he := (Qen hM hN0 hz0.le hzhi ht hscale (j.val+1)).trans
    (mul_le_mul_of_nonneg_left hrate.2.2 (by positivity : (0:ℝ)≤8^(j.val+1)))
  have hh := Qej (B := 1) hr hM ht0 hz0 j ha
    (by simpa only [one_mul] using hb) he
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using Qeb hr j)
    (Real.rpow_nonneg hN0.le _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qek (k r : ℕ) : 2*(r:ℝ)+1≤ Qap k r := by
  have hp : (8:ℝ)^2≤(8:ℝ)^(k+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul := mul_le_mul_of_nonneg_right hp (show (0:ℝ)≤ r+k+1 by positivity)
  unfold Qap
  norm_num at hmul
  nlinarith [show (0:ℝ)≤ k by positivity]
lemma Qfk {k r M : ℕ} (γ : Fin k → ℝ)
    (S : Finset (Fin k)) {C N η : ℝ} (hN : 0< N)
    (htriv : ∀ j,Qam r M γ j≤ C)
    (hsel : ∀ j∈S,Qam r M γ j≤ C*N^(-η)) :
    (∏ j : Fin k,Qam r M γ j)≤ C^k*N^(-(S.card:ℝ)*η) := by
  let w : Fin k → ℝ := fun j => if j∈S then η else 0
  have hw : ∀ j,Qam r M γ j≤ C*N^(-w j) := by
    intro j
    by_cases hj : j∈S
    · simpa only [w,if_pos hj] using hsel j hj
    · simpa only [w,if_neg hj,neg_zero,Real.rpow_zero,mul_one] using htriv j
  have hs : (∑ j,w j)=(S.card:ℝ)*η := by
    simp [w]
  calc
    _ ≤ ∏ j,C*N^(-w j) :=
      prod_le_prod (fun j _ => Qb3 γ j) (fun j _ => hw j)
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
        ← Real.rpow_sum_of_pos hN,sum_neg_distrib,hs]
      congr 2
      ring
theorem QbZ {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    {t z N α lam η : ℝ} (hN : 1≤ N) (hz : N≤ z) (hzhi : z≤2*N)
    (ht : |t|=N^lam) (hscale : N^α≤2*(M:ℝ)) (S : Finset (Fin k))
    (h₁ : ∀ j∈S,η≤α*(j.val+1)) (h₂ : ∀ j∈S,η≤(j.val+1)-lam)
    (h₃ : ∀ j∈S,η≤ lam-(j.val+1)+2*α*(j.val+1)) :
    (∏ j : Fin k,Qam r M (Qak t z) j)≤
      (Qap k r)^k*N^(-(S.card:ℝ)*η) := by
  apply Qfk _ S (by linarith : 0< N)
  · intro j
    exact (min_le_left _ _).trans (Qek k r)
  · intro j hj
    exact Qd9 hr hM hN hz hzhi ht hscale j
      (h₁ j hj) (h₂ j hj) (h₃ j hj)
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qeq {lam : ℝ}
    (hlo : 49/100≤ lam) (hhi : lam≤9/10) :
    (1:ℝ)/16+(6:ℝ)^2/1024≤ min (1/3:ℝ) (min (1-lam) (lam-1/3)) := by
  apply le_min
  · norm_num
  · apply le_min <;> linarith
lemma Qes {lam : ℝ} (hlo : 9/10≤ lam) (hhi : lam≤48) :
    (1:ℝ)/32≤ lam/2-1/3-(3*lam+6)^2/1024 := by
  have hprod : 0≤(lam-9/10)*(48-lam) := mul_nonneg (by linarith) (by linarith)
  nlinarith
lemma QdW {m : ℝ} (hm : 8≤ m) :
    m^2/4≤(2*m+1)*(m-6)-(12*m)^2/1024 := by
  have hh : 0≤ m*(m-8) := mul_nonneg (by linarith) (by linarith)
  nlinarith
lemma QdX {m lam j : ℝ} (hm : 8≤ m)
    (hlamlo : 6*m-6≤ lam) (hlamhi : lam≤6*m)
    (hjlo : 8*m≤ j) (hjhi : j≤10*m) :
    m-6≤ min (j/4) (min (j-lam) (lam-j/2)) := by
  apply le_min
  · linarith
  · apply le_min <;> linarith
lemma Qfu {lam k : ℝ} (hk : 3*lam+3≤ k) :
    lam-(k+1)/3≤-(4/3:ℝ) := by linarith
lemma Qd6 {lam m : ℝ} (hlam : lam≤6*m) :
    lam-(12*m+1)/2≤-(1/2:ℝ) := by linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qba (m : ℕ) (hm : 1≤ m) (i : Fin (2*m+1)) : Fin (12*m) :=
  ⟨8*m-1+i.val,by omega⟩
lemma QdV {m : ℕ} (hm : 1≤ m) :
    Function.Injective (Qba m hm) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  dsimp only [Qba] at hv
  omega
def Qa4 (m : ℕ) (hm : 1≤ m) : Finset (Fin (12*m)) :=
  univ.image (Qba m hm)
lemma Qd0 {m : ℕ} (hm : 1≤ m) :
    (Qa4 m hm).card=2*m+1 := by
  rw [Qa4,card_image_of_injective _ (QdV hm)]
  simp
lemma Qd1 {m : ℕ} (hm : 1≤ m) {j : Fin (12*m)}
    (hj : j∈Qa4 m hm) : 8*m≤ j.val+1 ∧ j.val+1≤10*m := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  dsimp only [Qba]
  have hi := i.isLt
  omega
theorem QdZ {m r M : ℕ} (hm : 8≤ m)
    (hr : 1≤ r) (hM : 1≤ M) {t z N lam : ℝ} (hN : 1≤ N)
    (hz : N≤ z) (hzhi : z≤2*N) (ht : |t|=N^lam)
    (hscale : N^(1/4:ℝ)≤2*(M:ℝ))
    (hlo : 6*(m:ℝ)-6≤ lam) (hhi : lam≤6*m) :
    (∏ j : Fin (12*m),Qam r M (Qak t z) j)≤
      (Qap (12*m) r)^(12*m)*N^(-((2*m+1:ℕ):ℝ)*((m:ℝ)-6)) := by
  have hm1 : 1≤ m := by omega
  have hdeg (j : Fin (12*m)) (hj : j∈Qa4 m hm1) :
      (m:ℝ)-6≤ min (((j.val:ℝ)+1)/4)
        (min (((j.val:ℝ)+1)-lam) (lam-((j.val:ℝ)+1)/2)) := by
    have hj' := Qd1 hm1 hj
    apply QdX (by exact_mod_cast hm) hlo hhi
    · exact_mod_cast hj'.1
    · exact_mod_cast hj'.2
  have hh := QbZ hr hM hN hz hzhi ht hscale
    (Qa4 m hm1)
    (η := (m:ℝ)-6)
    (fun j hj => by have hd := (le_min_iff.mp (hdeg j hj)).1; linarith)
    (fun j hj => (le_min_iff.mp (le_min_iff.mp (hdeg j hj)).2).1)
    (fun j hj => by have hd := (le_min_iff.mp (le_min_iff.mp (hdeg j hj)).2).2; linarith)
  simpa only [Qd0] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qaf (k : ℕ) : ℕ := (10*k+1)*k
lemma Qa1 {k : ℕ} (hk : 2≤ k) : 1≤ Qaf k := by
  unfold Qaf
  nlinarith
theorem Qca : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k →
    ∀ M : ℕ, 1≤ M → ∀ γ : Fin k → ℝ, (∀ j,γ j≠0) →
    ‖∑ b : Fin M,Qai k M
      (Qag γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^
        (2*Qaf k*Qaf k) ≤
      (32*(Qaf k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
        (M:ℝ)^(4*(Qaf k:ℝ)^2+(k:ℝ)^2/1024)*
          ∏ j,Qam (Qaf k) M γ j := by
  obtain ⟨R₀,hR⟩ := QeU
  refine ⟨R₀,?_⟩
  intro k hk M hM γ hγ
  have hJ := hR k hk M hM
  rw [← QcX (by omega : 0< k)] at hJ
  have h := QeH (Qa1 hk) hM γ hγ
    (C := (R₀+k+32:ℝ)^(256*k^4)) (ε := (k:ℝ)^2/2048) hJ
  convert! h using 1
  have he : 2*((k:ℝ)^2/2048)=(k:ℝ)^2/1024 := by ring
  rw [he,← pow_mul,show (256*k^4)*2=512*k^4 by omega]
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qey {x B M N d : ℝ} {p : ℕ}
    (hp : 0< p) (hx : 0≤ x) (hB : 0≤ B) (hM : 0< M) (hN : 0< N)
    (h : x^p≤ B*M^(2*p)*N^d) :
    x/M^2≤ B^((p:ℝ)⁻¹)*N^(d/(p:ℝ)) := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hden : 0<(M^2)^p := pow_pos (pow_pos hM 2) p
  have hn : (x/M^2)^p≤ B*N^d := by
    rw [div_pow]
    apply (div_le_iff₀ hden).mpr
    convert! h using 1
    rw [← pow_mul]
    ring
  have hroot : x/M^2≤(B*N^d)^((p:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity : 0≤ x/M^2)
      (mul_nonneg hB (Real.rpow_nonneg hN.le _)) hpR).mpr
    simpa only [Real.rpow_natCast] using hn
  apply hroot.trans_eq
  rw [Real.mul_rpow hB (Real.rpow_nonneg hN.le _),← Real.rpow_mul hN.le]
  rw [div_eq_mul_inv]
lemma Qb2 {x A D M N ε σ d : ℝ} {p : ℕ}
    (hp : 0< p) (hx : 0≤ x) (hA : 0≤ A) (hD : 0≤ D)
    (hM : 1≤ M) (hMN : M≤ N) (hε : 0≤ε) (hδ : ε-σ≤ d)
    (h : x^p≤ A*M^(((2*p:ℕ):ℝ)+ε)*D*N^(-σ)) :
    x/M^2≤(A*D)^((p:ℝ)⁻¹)*N^(d/(p:ℝ)) := by
  have hM0 : 0< M := by linarith
  have hN : 1≤ N := hM.trans hMN
  have hN0 : 0< N := hM0.trans_le hMN
  apply Qey hp hx (mul_nonneg hA hD) hM0 hN0
  apply h.trans
  have hscale : M^ε*N^(-σ)≤ N^d := by
    calc
      _ ≤ N^ε*N^(-σ) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hM0.le hMN hε) (Real.rpow_nonneg hN0.le _)
      _ = N^(ε-σ) := by rw [← Real.rpow_add hN0]; rfl
      _ ≤ N^d := Real.rpow_le_rpow_of_exponent_le hN hδ
  rw [Real.rpow_add hM0,Real.rpow_natCast]
  calc
    _ = (A*D*M^(2*p))*(M^ε*N^(-σ)) := by ring
    _ ≤ (A*D*M^(2*p))*N^d :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qd2 : ∃ R₀ : ℕ, ∀ m : ℕ, 8≤ m →
    ∀ M : ℕ, 1≤ M → ∀ t z N lam : ℝ, (M:ℝ)≤ N → N≤ z → z≤2*N →
    |t|=N^lam → N^(1/4:ℝ)≤2*(M:ℝ) →
    6*(m:ℝ)-6≤ lam → lam≤6*m →
    let k := 12*m
    let r := Qaf k
    let p := 2*r*r
    ‖∑ b : Fin M,Qai k M
      (Qag (Qak t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
      ((32*(r:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*(Qap k r)^k)^((p:ℝ)⁻¹)*
        N^(-(m:ℝ)^2/(4*(p:ℝ))) := by
  obtain ⟨R₀,hR⟩ := Qca
  refine ⟨R₀,?_⟩
  intro m hm M hM t z N lam hMN hz hzhi ht hscale hlo hhi
  dsimp only
  let k := 12*m
  let r := Qaf k
  let p := 2*r*r
  have hk : 2≤ k := by dsimp only [k]; omega
  have hr : 1≤ r := Qa1 hk
  have hp : 0< p := by dsimp only [p]; positivity
  have hMR : 1≤(M:ℝ) := by exact_mod_cast hM
  have hN : 1≤ N := hMR.trans hMN
  have hN0 : 0< N := by linarith
  have ht0 : t≠0 := by
    intro ht0
    have hh := Real.rpow_pos_of_pos hN0 lam
    rw [ht0,abs_zero] at ht
    linarith
  have hz0 : z≠0 := by linarith
  have hbase := hR k hk M hM (Qak t z)
    (QbY ht0 hz0)
  have hweights := QdZ hm hr hM hN hz hzhi ht hscale hlo hhi
  have hbound := hbase.trans (mul_le_mul_of_nonneg_left hweights (by positivity))
  let A := (32*(r:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)
  let D := (Qap k r)^k
  have hexp : 4*(r:ℝ)^2=((2*p:ℕ):ℝ) := by
    dsimp only [p]
    push_cast
    ring
  have hbound' :
      ‖∑ b : Fin M,Qai k M
        (Qag (Qak t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^p ≤
      A*(M:ℝ)^(((2*p:ℕ):ℝ)+(k:ℝ)^2/1024)*D*
        N^(-(((2*m+1:ℕ):ℝ)*((m:ℝ)-6))) := by
    convert! hbound using 1
    dsimp only [A,D,k,r]
    rw [hexp]
    ring_nf
  have hmargin : (k:ℝ)^2/1024-((2*m+1:ℕ):ℝ)*((m:ℝ)-6)≤ -(m:ℝ)^2/4 := by
    have hh := QdW (by exact_mod_cast hm : (8:ℝ)≤ m)
    dsimp only [k]
    push_cast
    nlinarith only [hh]
  have hh := Qb2 hp (by positivity)
    (show 0≤ A by dsimp only [A]; positivity)
    (show 0≤ D by dsimp only [D]; exact pow_nonneg (Qb0 _ _).le _)
    hMR hMN (by positivity : (0:ℝ)≤(k:ℝ)^2/1024) hmargin hbound'
  convert! hh using 1
  congr 1
  congr 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qex {k : ℕ} (hk : 2≤ k) (R₀ : ℕ) :
    (32*Qaf k)^k*(R₀+k+32)^(512*k^4)*
      (8^(k+2)*(Qaf k+k+1))^k ≤
    (R₀+k+32)^(6*(2*Qaf k*Qaf k)) := by
  let R := R₀+k+32
  let r := Qaf k
  have hRk : k≤ R := by dsimp [R]; omega
  have hR32 : 32≤ R := by dsimp [R]; omega
  have hR1 : 1≤ R := by omega
  have hkk : k≤ k^2 := by nlinarith
  have hr : r≤11*k^2 := by dsimp [r,Qaf]; nlinarith only [hkk]
  have hrlo : 10*k^2≤ r := by dsimp [r,Qaf]; nlinarith
  have hR2 : k^2≤ R^2 := Nat.pow_le_pow_left hRk 2
  have h32 : 1024≤ R^2 := by simpa using Nat.pow_le_pow_left hR32 2
  have hbase : 32*r≤ R^4 := by
    calc
      _ ≤ 352*k^2 := by nlinarith only [hr]
      _ ≤ 1024*k^2 := by omega
      _ ≤ R^2*k^2 := Nat.mul_le_mul_right _ h32
      _ ≤ R^2*R^2 := Nat.mul_le_mul_left _ hR2
      _ = _ := by ring
  have hshort : r+k+1≤ R^3 := by
    have hkpos : 1≤ k^2 := by nlinarith
    calc
      _ ≤ 13*k^2 := by nlinarith only [hr,hkk,hkpos]
      _ ≤ 32*k^2 := by omega
      _ ≤ R*k^2 := Nat.mul_le_mul_right _ hR32
      _ ≤ R*R^2 := Nat.mul_le_mul_left _ hR2
      _ = _ := by ring
  have hcost : 8^(k+2)*(r+k+1)≤ R^(k+5) := by
    calc
      _ ≤ R^(k+2)*R^3 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by omega : 8≤ R) _) hshort
      _ = _ := by rw [← pow_add]
  have hk4 : k^2≤ k^4 := by
    have hh := Nat.pow_le_pow_right (by omega : 1≤ k) (by norm_num : 2≤4)
    exact hh
  have hr2 : 100*k^4≤ r^2 := by
    have hh := Nat.pow_le_pow_left hrlo 2
    nlinarith only [hh]
  have he : 4*k+512*k^4+(k+5)*k≤6*(2*r*r) := by
    nlinarith only [hkk,hk4,hr2]
  calc
    _ ≤ (R^4)^k*R^(512*k^4)*(R^(k+5))^k :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase k))
        (Nat.pow_le_pow_left hcost k)
    _ = R^(4*k+512*k^4+(k+5)*k) := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hR1 he
lemma Qb1 {k : ℕ} (hk : 2≤ k) (R₀ : ℕ) :
    ((32*(Qaf k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
      (Qap k (Qaf k))^k)^
        (((2*Qaf k*Qaf k:ℕ):ℝ)⁻¹) ≤
      (R₀+k+32:ℝ)^6 := by
  have hp : 0<2*Qaf k*Qaf k := by
    have hr := Qa1 hk
    positivity
  have hB : (32*(Qaf k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
      (Qap k (Qaf k))^k ≤
      (R₀+k+32:ℝ)^(6*(2*Qaf k*Qaf k)) := by
    dsimp only [Qap]
    exact_mod_cast Qex hk R₀
  apply (Real.rpow_inv_le_iff_of_pos (by dsimp only [Qap]; positivity) (by positivity)
    (by exact_mod_cast hp)).mpr
  simpa only [Real.rpow_natCast,← pow_mul] using hB
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qet {lam k d : ℝ}
    (hlo : 9/10≤ lam) (hhi : lam≤48) (hk0 : 0≤ k) (hk : k≤3*lam+6)
    (hdlo : 3*lam/2≤ d) (hdhi : d≤3*lam/2+1) :
    (1:ℝ)/32+k^2/1024≤ min (d/3) (min (d-lam) (lam-d/3)) := by
  have hm := Qes hlo hhi
  have hk2 : k^2≤(3*lam+6)^2 := by nlinarith
  apply le_min
  · nlinarith
  · apply le_min <;> nlinarith
noncomputable def Qav (lam : ℝ) : ℕ := 3*⌈lam⌉₊+3
noncomputable def QaO (lam : ℝ) : ℕ := ⌈3*lam/2⌉₊
lemma Qer {lam : ℝ} (hlo : 9/10≤ lam) :
    2≤ Qav lam ∧ 1≤ QaO lam ∧
    QaO lam≤ Qav lam ∧
    3*lam+3≤(Qav lam:ℝ) ∧
    (Qav lam:ℝ)≤3*lam+6 ∧
    3*lam/2≤(QaO lam:ℝ) ∧
    (QaO lam:ℝ)≤3*lam/2+1 := by
  have hc := Nat.le_ceil lam
  have hc' := Nat.ceil_lt_add_one (by linarith : 0≤ lam)
  have hd := Nat.le_ceil (3*lam/2)
  have hd' := Nat.ceil_lt_add_one (by linarith : 0≤3*lam/2)
  have hklo : 3*lam+3≤(Qav lam:ℝ) := by
    dsimp only [Qav]
    push_cast
    linarith
  have hkhi : (Qav lam:ℝ)≤3*lam+6 := by
    dsimp only [Qav]
    push_cast
    linarith
  have hdlo : 3*lam/2≤(QaO lam:ℝ) := hd
  have hdhi : (QaO lam:ℝ)≤3*lam/2+1 := hd'.le
  refine ⟨?_,?_,?_,hklo,hkhi,hdlo,hdhi⟩
  · unfold Qav
    omega
  · exact_mod_cast (show (1:ℝ)≤ QaO lam by linarith)
  · exact_mod_cast (show (QaO lam:ℝ)≤ Qav lam by linarith)
lemma Qfr {k r M d : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    (hd0 : 1≤ d) (hdk : d≤ k) {t z N lam η : ℝ} (hN : 1≤ N)
    (hz : N≤ z) (hzhi : z≤2*N) (ht : |t|=N^lam)
    (hscale : N^(1/3:ℝ)≤2*(M:ℝ))
    (h₁ : η≤(d:ℝ)/3) (h₂ : η≤(d:ℝ)-lam) (h₃ : η≤ lam-(d:ℝ)/3) :
    (∏ j : Fin k,Qam r M (Qak t z) j)≤
      (Qap k r)^k*N^(-η) := by
  let j : Fin k := ⟨d-1,by omega⟩
  have hj : (j.val:ℝ)+1=d := by
    dsimp only [j]
    rw [Nat.cast_sub hd0,Nat.cast_one]
    ring
  have hh := QbZ hr hM hN hz hzhi ht hscale {j}
    (η := η)
    (fun i hi => by have hi' := mem_singleton.mp hi; subst i; rw [hj]; linarith)
    (fun i hi => by have hi' := mem_singleton.mp hi; subst i; rw [hj]; exact h₂)
    (fun i hi => by have hi' := mem_singleton.mp hi; subst i; rw [hj]; linarith)
  simpa using hh
end TPC
end OAI
namespace OAI
namespace TPC
lemma QdY {lam : ℝ} (hlam : 48≤ lam) :
    8≤⌈lam/6⌉₊ ∧ 6*(⌈lam/6⌉₊:ℝ)-6≤ lam ∧ lam≤6*(⌈lam/6⌉₊:ℝ) ∧
      (12*⌈lam/6⌉₊:ℝ)≤2*lam+12 := by
  have hlo := Nat.le_ceil (lam/6)
  have hhi := Nat.ceil_lt_add_one (by linarith : 0≤ lam/6)
  refine ⟨?_,by linarith,by linarith,?_⟩
  · exact_mod_cast (show (8:ℝ)≤⌈lam/6⌉₊ by linarith)
  · linarith
lemma Qd5 {m : ℕ} (hm : 8≤ m) {lam : ℝ}
    (hlo : 6*(m:ℝ)-6≤ lam) :
    1/((10^8:ℝ)*lam^2)≤
      (m:ℝ)^2/(4*((2*Qaf (12*m)*Qaf (12*m):ℕ):ℝ)) := by
  have hmR : (8:ℝ)≤ m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  have hlam : 5*(m:ℝ)≤ lam := by linarith
  have hlam0 : 0< lam := by linarith
  have hr : (Qaf (12*m):ℝ)≤1584*(m:ℝ)^2 := by
    simp only [Qaf,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  have hr0 : 0<(Qaf (12*m):ℝ) := by
    exact_mod_cast (show 0< Qaf (12*m) from
      lt_of_lt_of_le Nat.zero_lt_one (Qa1 (by omega)))
  have hp : 0<((2*Qaf (12*m)*Qaf (12*m):ℕ):ℝ) := by
    push_cast
    positivity
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<10^8*lam^2) (by positivity :
    (0:ℝ)<4*((2*Qaf (12*m)*Qaf (12*m):ℕ):ℝ))).mpr
  have hr2 : (Qaf (12*m):ℝ)^2≤1584^2*(m:ℝ)^4 := by
    calc
      _ ≤ (1584*(m:ℝ)^2)^2 := pow_le_pow_left₀ hr0.le hr 2
      _ = _ := by ring
  have hlam2 : 25*(m:ℝ)^2≤ lam^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlam2 (sq_nonneg (m:ℝ))
  push_cast
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qd3 : ∃ R₀ : ℕ, ∀ m : ℕ, 8≤ m →
    ∀ M : ℕ, 1≤ M → ∀ t z N lam : ℝ, (M:ℝ)≤ N → N≤ z → z≤2*N →
    |t|=N^lam → N^(1/4:ℝ)≤2*(M:ℝ) → 6*(m:ℝ)-6≤ lam → lam≤6*m →
    ‖∑ b : Fin M,Qai (12*m) M
      (Qag (Qak t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
      (R₀+12*m+32:ℝ)^6*N^(-1/((10^8:ℝ)*lam^2)) := by
  obtain ⟨R₀,hR⟩ := Qd2
  refine ⟨R₀,?_⟩
  intro m hm M hM t z N lam hMN hz hzhi ht hscale hlo hhi
  have h := hR m hm M hM t z N lam hMN hz hzhi ht hscale hlo hhi
  have hC := Qb1 (k := 12*m) (by omega) R₀
  push_cast at hC
  have hN : 1≤ N := (show (1:ℝ)≤ M by exact_mod_cast hM).trans hMN
  have hb := neg_le_neg (Qd5 hm hlo)
  have he : -(m:ℝ)^2/(4*((2*Qaf (12*m)*Qaf (12*m):ℕ):ℝ)) ≤
      -1/((10^8:ℝ)*lam^2) := by simpa only [neg_div] using hb
  push_cast at h he
  exact h.trans (mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hN he)
    (Real.rpow_nonneg (by linarith) _) (by positivity))
theorem Qfs : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k →
    ∀ M : ℕ, 1≤ M → ∀ d : ℕ, 1≤ d → d≤ k → ∀ t z N lam q : ℝ,
    (M:ℝ)≤ N → N≤ z → z≤2*N → |t|=N^lam → N^(1/3:ℝ)≤2*(M:ℝ) →
    q+(k:ℝ)^2/1024≤ min ((d:ℝ)/3) (min ((d:ℝ)-lam) (lam-(d:ℝ)/3)) →
    ‖∑ b : Fin M,Qai k M
      (Qag (Qak t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
      (R₀+k+32:ℝ)^6*N^(-q/((2*Qaf k*Qaf k:ℕ):ℝ)) := by
  obtain ⟨R₀,hR⟩ := Qca
  refine ⟨R₀,?_⟩
  intro k hk M hM d hd hdk t z N lam q hMN hz hzhi ht hscale hsave
  let r := Qaf k
  let p := 2*r*r
  let ε : ℝ := (k:ℝ)^2/1024
  let A := (32*(r:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)
  let D := (Qap k r)^k
  have hr : 1≤ r := Qa1 hk
  have hp : 0< p := by dsimp only [p]; positivity
  have hN : 1≤ N := (show (1:ℝ)≤ M by exact_mod_cast hM).trans hMN
  have hN0 : 0< N := by linarith
  have ht0 : t≠0 := by
    intro ht0
    have hpos := Real.rpow_pos_of_pos hN0 lam
    rw [ht0,abs_zero] at ht
    linarith
  have hz0 : z≠0 := by linarith
  have hbase := hR k hk M hM (Qak t z)
    (QbY ht0 hz0)
  have hw := Qfr hr hM hd hdk hN hz hzhi ht hscale
    (le_min_iff.mp hsave).1 (le_min_iff.mp (le_min_iff.mp hsave).2).1
    (le_min_iff.mp (le_min_iff.mp hsave).2).2
  have hh := hbase.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hexp : 4*(r:ℝ)^2=((2*p:ℕ):ℝ) := by dsimp only [p]; push_cast; ring
  have hbound :
      ‖∑ b : Fin M,Qai k M
        (Qag (Qak t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^p ≤
        A*(M:ℝ)^(((2*p:ℕ):ℝ)+ε)*D*N^(-(q+ε)) := by
    convert! hh using 1
    dsimp only [A,D,ε,r]
    rw [hexp]
    ring
  have hroot := Qb2 hp (by positivity)
    (show 0≤ A by dsimp only [A]; positivity)
    (show 0≤ D by dsimp only [D]; exact pow_nonneg (Qb0 _ _).le _)
    (show (1:ℝ)≤ M by exact_mod_cast hM) hMN (by dsimp only [ε]; positivity)
    (show ε-(q+ε)≤-q by linarith) hbound
  exact hroot.trans (mul_le_mul_of_nonneg_right (Qb1 hk R₀)
    (Real.rpow_nonneg hN0.le _))
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qcv {k : ℕ} (hk : 2≤ k) (hkhi : k≤150)
    {lam : ℝ} (hlam : 49/100≤ lam) :
    1/((10^15:ℝ)*lam^2) ≤
      (1/32:ℝ)/((2*Qaf k*Qaf k:ℕ):ℝ) := by
  have hk0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hkR : (k:ℝ)≤150 := by exact_mod_cast hkhi
  have hk2 : (k:ℝ)^2≤150^2 := pow_le_pow_left₀ hk0 hkR 2
  have hr : (Qaf k:ℝ)≤225150 := by
    simp only [Qaf,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  have hr0 : 0<(Qaf k:ℝ) := by
    exact_mod_cast (show 0< Qaf k from
      lt_of_lt_of_le Nat.zero_lt_one (Qa1 hk))
  have hr2 := pow_le_pow_left₀ hr0.le hr 2
  have hp : 0<((2*Qaf k*Qaf k:ℕ):ℝ) := by
    push_cast
    positivity
  have hlam0 : 0< lam := by linarith
  have hlam2 : (49/100:ℝ)^2≤ lam^2 := pow_le_pow_left₀ (by norm_num) hlam 2
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<10^15*lam^2) hp).mpr
  push_cast
  nlinarith
lemma Qep {lam : ℝ} (hlo : 49/100≤ lam) (hhi : lam≤9/10) :
    (1:ℝ)/32+(6:ℝ)^2/1024≤ min (1/3:ℝ) (min (1-lam) (lam-1/3)) := by
  have hh := Qeq hlo hhi
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qcu : ∃ R₀ : ℕ, ∀ lam : ℝ,
    49/100≤ lam → lam≤48 → ∃ k : ℕ, 2≤ k ∧ k≤150 ∧
      lam-((k:ℝ)+1)/3≤-(1/2:ℝ) ∧
      ∀ M : ℕ, 1≤ M → ∀ t z N : ℝ, (M:ℝ)≤ N → N≤ z → z≤2*N →
      |t|=N^lam → N^(1/3:ℝ)≤2*(M:ℝ) →
      ‖∑ b : Fin M,Qai k M
        (Qag (Qak t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
        (R₀+182:ℝ)^6*N^(-1/((10^15:ℝ)*lam^2)) := by
  obtain ⟨R₀,hR⟩ := Qfs
  refine ⟨R₀,?_⟩
  intro lam hlo hhi
  have hfinish (k d : ℕ) (hk : 2≤ k) (hkhi : k≤150) (hd : 1≤ d) (hdk : d≤ k)
      (hdeg : (1:ℝ)/32+(k:ℝ)^2/1024≤
        min ((d:ℝ)/3) (min ((d:ℝ)-lam) (lam-(d:ℝ)/3))) :
      ∀ M : ℕ,1≤ M → ∀ t z N : ℝ,(M:ℝ)≤ N → N≤ z → z≤2*N →
      |t|=N^lam → N^(1/3:ℝ)≤2*(M:ℝ) →
      ‖∑ b : Fin M,Qai k M
        (Qag (Qak t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
        (R₀+182:ℝ)^6*N^(-1/((10^15:ℝ)*lam^2)) := by
    intro M hM t z N hMN hz hzhi ht hscale
    have hp := hR k hk M hM d hd hdk t z N lam (1/32) hMN hz hzhi ht hscale hdeg
    have hN : 1≤ N := (show (1:ℝ)≤ M by exact_mod_cast hM).trans hMN
    have he := neg_le_neg (Qcv hk hkhi hlo)
    have he' : -(1/32:ℝ)/((2*Qaf k*Qaf k:ℕ):ℝ)≤
        -1/((10^15:ℝ)*lam^2) := by simpa only [neg_div] using he
    apply hp.trans
    apply mul_le_mul
    · apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show R₀+k+32≤ R₀+182 by omega)
    · exact Real.rpow_le_rpow_of_exponent_le hN he'
    · exact Real.rpow_nonneg (by linarith) _
    · positivity
  by_cases hlow : lam≤9/10
  · refine ⟨6,by norm_num,by norm_num,by norm_num; linarith,?_⟩
    apply hfinish 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_one] using Qep hlo hlow
  · have hmed : 9/10≤ lam := by linarith
    obtain ⟨hk,hd,hdk,hkl,hkh,hdl,hdh⟩ := Qer hmed
    have hk150 : Qav lam≤150 := by
      exact_mod_cast (show (Qav lam:ℝ)≤150 by linarith)
    refine ⟨Qav lam,hk,hk150,?_,?_⟩
    · have ht := Qfu hkl
      linarith
    · apply hfinish (Qav lam) (QaO lam) hk hk150 hd hdk
      exact Qet hmed hhi (by positivity) hkh hdl hdh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
lemma Qeh (k : ℕ) (t : ℝ) {z : ℝ} (hz : z≠0) (a b : ℕ) :
    Complex.exp (Complex.I*((t*(Real.log z+halaszLogTaylor k z ((a*b:ℕ):ℝ)):ℝ):ℂ))=
      Complex.exp (Complex.I*((t*Real.log z:ℝ):ℂ))*
        Qaa (fun j : Fin k => ((a^(j.val+1):ℕ):ℤ))
          (Qag (Qak t z)
            (fun j => ((b^(j.val+1):ℕ):ℤ))) := by
  rw [Qef k t hz,← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem Qd7 (k M₁ M₂ : ℕ) (t : ℝ) {z : ℝ}
    (hz : 0< z) (hM : ((M₁*M₂:ℕ):ℝ)≤ z/2) :
    ‖∑ b : Fin M₂,∑ a : Fin M₁,
      Complex.exp (Complex.I*((t*Real.log (z+(a.val+1)*(b.val+1)):ℝ):ℂ))‖≤
      ‖∑ b : Fin M₂,Qai k M₁
        (Qag (Qak t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖+
        ((M₁*M₂:ℕ):ℝ)*(2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
  let U := ∑ b : Fin M₂,∑ a : Fin M₁,
    Complex.exp (Complex.I*((t*Real.log (z+(a.val+1)*(b.val+1)):ℝ):ℂ))
  let V := ∑ b : Fin M₂,∑ a : Fin M₁,
    Complex.exp (Complex.I*((t*(Real.log z+
      halaszLogTaylor k z (((a.val+1)*(b.val+1):ℕ):ℝ)):ℝ):ℂ))
  have hdiff : ‖U-V‖≤((M₁*M₂:ℕ):ℝ)*(2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
    dsimp only [U,V]
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    calc
      _ ≤ ∑ _b : Fin M₂,∑ _a : Fin M₁,
          (2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
        apply sum_le_sum
        intro b _
        apply sum_le_sum
        intro a _
        have hab : ((a.val+1)*(b.val+1):ℕ)≤ M₁*M₂ :=
          Nat.mul_le_mul (by omega) (by omega)
        have habR : (((a.val+1)*(b.val+1):ℕ):ℝ)≤((M₁*M₂:ℕ):ℝ) := by exact_mod_cast hab
        have hh := Qeg k t hz
          (Nat.cast_nonneg ((a.val+1)*(b.val+1))) (habR.trans hM)
        have hp := pow_le_pow_left₀ (by positivity :
            0≤(((a.val+1)*(b.val+1):ℕ):ℝ)/z)
          (div_le_div_of_nonneg_right habR hz.le) (k+1)
        have hb := mul_le_mul_of_nonneg_left hp (by positivity : 0≤2*|t|)
        simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hh.trans hb
      _ = _ := by simp; ring
  have hV : ‖V‖=‖∑ b : Fin M₂,Qai k M₁
      (Qag (Qak t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖ := by
    have he : V=Complex.exp (Complex.I*((t*Real.log z:ℝ):ℂ))*
        (∑ b : Fin M₂,Qai k M₁
          (Qag (Qak t z)
            (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))) := by
      dsimp only [V]
      simp_rw [Qeh k t hz.ne']
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Qai,mul_sum]
    rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  have hn : ‖U‖≤‖V‖+‖U-V‖ := by
    calc
      _ = ‖V+(U-V)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  exact hn.trans (by rw [hV]; exact add_le_add le_rfl hdiff)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qfq (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1) (N d : ℕ) :
    ‖(∑ n∈range N,f (n+d))-(∑ n∈range N,f n)‖≤2*d := by
  have he : (∑ n∈range N,f (n+d))-(∑ n∈range N,f n)=
      (∑ n∈range d,f (n+N))-(∑ n∈range d,f n) := by
    have h1 := sum_range_add f N d
    have h2 := sum_range_add f d N
    rw [Nat.add_comm d N] at h2
    have hh := h1.symm.trans h2
    simp_rw [Nat.add_comm] at hh ⊢
    linear_combination -hh
  rw [he]
  have h1 : ‖∑ n∈range d,f (n+N)‖≤ d := by
    calc
      _ ≤ ∑ n∈range d,‖f (n+N)‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  have h2 : ‖∑ n∈range d,f n‖≤ d := by
    calc
      _ ≤ ∑ n∈range d,‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  exact (norm_sub_le _ _).trans (by linarith)
theorem Qdb (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1)
    (N M₁ M₂ : ℕ) (B : ℝ)
    (hB : ∀ n∈range N, ‖∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1))‖≤ B) :
    ((M₁*M₂:ℕ):ℝ)*‖∑ n∈range N,f n‖≤(N:ℝ)*B+2*((M₁*M₂:ℕ):ℝ)^2 := by
  let S := ∑ n∈range N,f n
  let T := ∑ a : Fin M₁,∑ b : Fin M₂,∑ n∈range N,f (n+(a.val+1)*(b.val+1))
  have he : T=∑ n∈range N,∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1)) := by
    calc
      _ = ∑ a : Fin M₁,∑ n∈range N,∑ b : Fin M₂,f (n+(a.val+1)*(b.val+1)) := by
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
      _ = _ := sum_comm
  have hT : ‖T‖≤(N:ℝ)*B := by
    rw [he]
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum hB).trans_eq (by simp)
  have herror : ‖T-((M₁*M₂:ℕ):ℂ)*S‖≤2*((M₁*M₂:ℕ):ℝ)^2 := by
    have he' : T-((M₁*M₂:ℕ):ℂ)*S=
        ∑ a : Fin M₁,∑ b : Fin M₂,((∑ n∈range N,
          f (n+(a.val+1)*(b.val+1)))-S) := by
      simp only [T,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_mul]
      ring
    rw [he']
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    calc
      _ ≤ ∑ _a : Fin M₁,∑ _b : Fin M₂,2*((M₁*M₂:ℕ):ℝ) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro b _
        have hh := Qfq f hf N ((a.val+1)*(b.val+1))
        have hab : (a.val+1)*(b.val+1)≤ M₁*M₂ := Nat.mul_le_mul (by omega) (by omega)
        exact hh.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hab)
      _ = _ := by simp [pow_two]; ring
  calc
    _ = ‖((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = ‖T+(((M₁*M₂:ℕ):ℂ)*S-T)‖ := by congr 1; ring
    _ ≤ ‖T‖+‖((M₁*M₂:ℕ):ℂ)*S-T‖ := norm_add_le _ _
    _ = ‖T‖+‖T-((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_sub_rev]
    _ ≤ _ := add_le_add hT herror
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
theorem Qee (k H M : ℕ) (hM : 1≤ M) (t : ℝ)
    {x A : ℝ} (hx : 0< x) (hMx : (M:ℝ)^2≤ x/2)
    (hpoly : ∀ n∈range H,
      ‖∑ b : Fin M,Qai k M
        (Qag (Qak t (x+n))
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2≤ A) :
    ‖∑ n∈range H,Complex.exp (Complex.I*((t*Real.log (x+n):ℝ):ℂ))‖≤
      (H:ℝ)*(A+2*|t| *((M:ℝ)^2/x)^(k+1))+2*(M:ℝ)^2 := by
  let f : ℕ → ℂ := fun n => Complex.exp (Complex.I*((t*Real.log (x+n):ℝ):ℂ))
  let T := 2*|t| *((M:ℝ)^2/x)^(k+1)
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0< M by omega)
  have hM2 : 0<(M:ℝ)^2 := sq_pos_of_pos hM0
  have hf : ∀ n,‖f n‖≤1 := by
    intro n
    dsimp only [f]
    rw [Complex.norm_exp_I_mul_ofReal]
  have hB : ∀ n∈range H,‖∑ a : Fin M,∑ b : Fin M,
      f (n+(a.val+1)*(b.val+1))‖≤(M:ℝ)^2*(A+T) := by
    intro n hn
    have hxn : 0< x+n := by positivity
    have hlocal := Qd7 k M M t hxn
      (by push_cast; nlinarith [show (0:ℝ)≤ n by positivity])
    have hp := (div_le_iff₀ hM2).mp (hpoly n hn)
    have hquot : (M:ℝ)^2/(x+n)≤(M:ℝ)^2/x :=
      div_le_div_of_nonneg_left (sq_nonneg _) hx (by linarith [show (0:ℝ)≤ n from Nat.cast_nonneg n])
    have herror := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0≤(M:ℝ)^2/(x+n)) hquot (k+1))
      (by positivity : 0≤2*|t|)
    have heq : (∑ a : Fin M,∑ b : Fin M,f (n+(a.val+1)*(b.val+1)))=
        ∑ b : Fin M,∑ a : Fin M,Complex.exp
          (Complex.I*((t*Real.log ((x+n)+(a.val+1)*(b.val+1)):ℝ):ℂ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      dsimp only [f]
      congr 3
      push_cast
      ring_nf
    rw [heq]
    apply hlocal.trans
    push_cast at hp hlocal ⊢
    simp only [← pow_two] at hp hlocal ⊢
    have hE := mul_le_mul_of_nonneg_left herror (sq_nonneg (M:ℝ))
    dsimp only [T] at *
    nlinarith
  have hh := Qdb f hf H M M ((M:ℝ)^2*(A+T)) hB
  dsimp only [f] at hh
  apply (mul_le_mul_iff_right₀ hM2).mp
  convert! hh using 1
  · push_cast
    ring
  · dsimp only [T]
    push_cast
    ring
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qax (N α : ℝ) : ℕ := ⌊N^α⌋₊
lemma Qa7 {N α : ℝ} (hN : 1≤ N) (hα : 0≤α) :
    1≤ Qax N α ∧ N^α≤2*(Qax N α:ℝ) ∧
      (Qax N α:ℝ)≤ N^α := by
  have hy : 1≤ N^α := Real.one_le_rpow hN hα
  have hy0 : 0≤ N^α := by linarith
  have hp : 1≤ Qax N α := (Nat.le_floor_iff hy0).mpr (by exact_mod_cast hy)
  have hpR : 1≤(Qax N α:ℝ) := by exact_mod_cast hp
  refine ⟨hp,?_,Nat.floor_le hy0⟩
  have hh : N^α<(Qax N α:ℝ)+1 := Nat.lt_floor_add_one _
  linarith
lemma Qfp {N α : ℝ} (hN : 1≤ N) (hα : 0≤α) :
    (Qax N α:ℝ)^2≤ N^(2*α) := by
  have hb := (Qa7 hN hα).2.2
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
  convert! hh using 1
  rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0≤ N)]
  congr 1
  ring
lemma Qcb {N α : ℝ} (hN : 1≤ N) (hα : 0≤α) (hα1 : α≤1) :
    (Qax N α:ℝ)≤ N := by
  apply (Qa7 hN hα).2.2.trans
  convert! Real.rpow_le_rpow_of_exponent_le hN hα1 using 1
  exact (Real.rpow_one N).symm
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qfx {M k : ℕ} {N x t α lam : ℝ}
    (hN : 1≤ N) (hx : N≤ x) (hM : (M:ℝ)^2≤ N^(2*α)) (ht : |t|=N^lam)
    (hexp : lam+(2*α-1)*((k:ℝ)+1)≤-(1/2:ℝ)) :
    2*|t| * ((M:ℝ)^2/x)^(k+1)≤2*N^(-(1/2:ℝ)) := by
  have hN0 : 0< N := by linarith
  have hx0 : 0< x := hN0.trans_le hx
  have hquot : (M:ℝ)^2/x≤ N^(2*α-1) := by
    calc
      _ ≤ N^(2*α)/x := div_le_div_of_nonneg_right hM hx0.le
      _ ≤ N^(2*α)/N := div_le_div_of_nonneg_left
        (Real.rpow_nonneg hN0.le _) hN0 hx
      _ = _ := by rw [Real.rpow_sub hN0,Real.rpow_one]
  have hp := pow_le_pow_left₀ (by positivity : 0≤(M:ℝ)^2/x) hquot (k+1)
  calc
    _ ≤ 2*|t| * (N^(2*α-1))^(k+1) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2*N^(lam+(2*α-1)*((k:ℝ)+1)) := by
      rw [ht,← Real.rpow_natCast,← Real.rpow_mul hN0.le]
      push_cast
      rw [Real.rpow_add hN0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN hexp) (by norm_num)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
theorem Qb4 {N H k : ℕ} (hN : 1≤ N) (hH : H≤ N)
    {a t α lam A : ℝ} (ha : a∈Set.Icc (0:ℝ) 1) (hα : 0≤α) (hαhi : α≤1/3)
    (hA : 0≤ A) (hhalf : (N:ℝ)^(2/3:ℝ)≤(N:ℝ)/2) (ht : |t|=(N:ℝ)^lam)
    (htaylor : lam+(2*α-1)*((k:ℝ)+1)≤-(1/2:ℝ))
    (hpoly : ∀ z∈Set.Icc (N:ℝ) (2*N),
      ‖∑ b : Fin (Qax N α),Qai k (Qax N α)
        (Qag (Qak t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(Qax N α:ℝ)^2≤ A) :
    ‖∑ n∈range H,Complex.exp (Complex.I*((t*Real.log ((N:ℝ)+a+n):ℝ):ℂ))‖≤
      (N:ℝ)*A+4*(N:ℝ)^(2/3:ℝ) := by
  have hNR : 1≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  let M := Qax N α
  have hM := (Qa7 hNR hα).1
  have hM2 : (M:ℝ)^2≤(N:ℝ)^(2*α) := Qfp hNR hα
  have hM23 : (M:ℝ)^2≤(N:ℝ)^(2/3:ℝ) := hM2.trans
    (Real.rpow_le_rpow_of_exponent_le hNR (by linarith))
  have hMx : (M:ℝ)^2≤((N:ℝ)+a)/2 := by linarith [ha.1]
  have hx : 0<(N:ℝ)+a := by linarith [ha.1]
  have h := Qee k H M hM t hx hMx (A := A) (fun n hn => by
    apply hpoly
    have hnN : n+1≤ N := by have := mem_range.mp hn; omega
    have hnNR : (n:ℝ)+1≤ N := by exact_mod_cast hnN
    exact ⟨by linarith [ha.1,show (0:ℝ)≤ n from Nat.cast_nonneg n],by linarith [ha.2]⟩)
  have he := Qfx hNR (show (N:ℝ)≤(N:ℝ)+a by linarith [ha.1]) hM2 ht htaylor
  have hHR : (H:ℝ)≤ N := by exact_mod_cast hH
  have herr : (H:ℝ)*(2*(N:ℝ)^(-(1/2:ℝ)))≤2*(N:ℝ)^(2/3:ℝ) := by
    calc
      _ ≤ (N:ℝ)*(2*(N:ℝ)^(-(1/2:ℝ))) :=
        mul_le_mul_of_nonneg_right hHR (by positivity)
      _ = 2*((N:ℝ)^(1:ℝ)*(N:ℝ)^(-(1/2:ℝ))) := by rw [Real.rpow_one]; ring
      _ = 2*(N:ℝ)^(1/2:ℝ) := by rw [← Real.rpow_add hN0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hNR (by norm_num : (1/2:ℝ)≤2/3)) (by norm_num)
  apply h.trans
  have hmain := mul_le_mul_of_nonneg_right hHR hA
  have herror := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H)
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
theorem Qed : ∃ C : ℝ, 1≤ C ∧ ∀ N H : ℕ,
    1≤ N → H≤ N → ∀ a t lam : ℝ, a∈Set.Icc (0:ℝ) 1 → 49/100≤ lam →
    (N:ℝ)^(2/3:ℝ)≤(N:ℝ)/2 → |t|=(N:ℝ)^lam →
    ‖∑ n∈range H,Complex.exp (Complex.I*((t*Real.log ((N:ℝ)+a+n):ℝ):ℂ))‖≤
      (N:ℝ)*(C*(lam+1)^6*(N:ℝ)^(-1/((10^15:ℝ)*lam^2)))+
        4*(N:ℝ)^(2/3:ℝ) := by
  obtain ⟨R₁,hR₁⟩ := Qcu
  obtain ⟨R₂,hR₂⟩ := Qd3
  let R := max R₁ R₂
  let C : ℝ := (R+200:ℝ)^6
  have hC : 1≤ C := by
    dsimp only [C]
    exact one_le_pow₀ (by have := (Nat.cast_nonneg R : (0:ℝ)≤ R); linarith)
  refine ⟨C,hC,?_⟩
  intro N H hN hH a t lam ha hlam hhalf ht
  have hNR : 1≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hlam0 : 0< lam := by linarith
  have hlam1 : 1≤ lam+1 := by linarith
  have hC0 : 0≤ C := by linarith
  have hA0 : 0≤ C*(lam+1)^6*(N:ℝ)^(-1/((10^15:ℝ)*lam^2)) := by positivity
  by_cases hsmall : lam≤48
  · obtain ⟨k,hk,hkhi,htay,hpoly⟩ := hR₁ lam hlam hsmall
    apply Qb4 hN hH ha (by norm_num : (0:ℝ)≤1/3)
      (by norm_num : (1/3:ℝ)≤1/3) hA0 hhalf ht
      (by convert! htay using 1; ring)
    intro z hz
    have hM := Qa7 hNR (by norm_num : (0:ℝ)≤1/3)
    have hp := hpoly (Qax N (1/3)) hM.1 t z N
      (Qcb hNR (by norm_num) (by norm_num)) hz.1 hz.2 ht hM.2.1
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
    calc
      (R₁+182:ℝ)^6 ≤ C := by
        apply pow_le_pow_left₀ (by positivity)
        have hR : R₁≤ R := le_max_left _ _
        have hRR : (R₁:ℝ)≤ R := by exact_mod_cast hR
        linarith
      _ ≤ C*(lam+1)^6 := le_mul_of_one_le_right hC0 (one_le_pow₀ hlam1)
  · have hlarge : 48≤ lam := by linarith
    obtain ⟨hm,hlo,hhi,hkbound⟩ := QdY hlarge
    let m := ⌈lam/6⌉₊
    apply Qb4 (k := 12*m) hN hH ha
      (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1/3) hA0 hhalf ht
    · have hh := Qd6 (m := m) hhi
      convert! hh using 1; push_cast; ring
    · intro z hz
      have hM := Qa7 hNR (by norm_num : (0:ℝ)≤1/4)
      have hp := hR₂ m hm (Qax N (1/4)) hM.1 t z N lam
        (Qcb hNR (by norm_num) (by norm_num)) hz.1 hz.2
        ht hM.2.1 hlo hhi
      apply hp.trans
      apply mul_le_mul
      · calc
          (R₂+12*m+32:ℝ)^6 ≤ ((R+200:ℝ)*(lam+1))^6 := by
            apply pow_le_pow_left₀ (by positivity)
            have hR : R₂≤ R := le_max_right _ _
            have hRR : (R₂:ℝ)≤ R := by exact_mod_cast hR
            have hR0 : 0≤(R:ℝ) := Nat.cast_nonneg _
            have hRL : 0≤(R:ℝ)*lam := mul_nonneg hR0 hlam0.le
            dsimp only [m]
            nlinarith
          _ = C*(lam+1)^6 := by rw [mul_pow]
      · apply Real.rpow_le_rpow_of_exponent_le hNR
        rw [neg_div,neg_div]
        apply neg_le_neg
        apply one_div_le_one_div_of_le (by positivity : (0:ℝ)<10^8*lam^2)
        nlinarith [sq_nonneg lam]
      · exact Real.rpow_nonneg hN0.le _
      · positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qfy (w : ℕ → ℝ) (H : ℕ) :
    (∑ n∈range H,(w n-w (n+1)))=w 0-w H := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ,ih]; ring
theorem Qf6 (f : ℕ → ℂ) (w : ℕ → ℝ) (H : ℕ) (B : ℝ)
    (hw : ∀ n≤ H,0≤ w n) (hdec : ∀ n< H,w (n+1)≤ w n)
    (hB : ∀ n≤ H,‖∑ i∈range n,f i‖≤ B) :
    ‖∑ n∈range H,(w n:ℂ)*f n‖≤ w 0*B := by
  have hB0 : 0≤ B := by simpa only [sum_range_zero,norm_zero] using hB 0 (Nat.zero_le H)
  by_cases hH : H=0
  · subst H
    simpa only [sum_range_zero,norm_zero] using mul_nonneg (hw 0 le_rfl) hB0
  have hlast : H-1≤ H := Nat.sub_le H 1
  have heq := sum_range_by_parts w f H
  simp only [Complex.real_smul,Complex.ofReal_sub] at heq
  rw [heq]
  calc
    _ ≤ ‖(w (H-1):ℂ)*(∑ n∈range H,f n)‖+
        ‖∑ n∈range (H-1),((w (n+1):ℂ)-(w n:ℂ))*(∑ i∈range (n+1),f i)‖ := norm_sub_le _ _
    _ ≤ w (H-1)*B+∑ n∈range (H-1),(w n-w (n+1))*B := by
      apply add_le_add
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _ hlast)]
        exact mul_le_mul_of_nonneg_left (hB H le_rfl) (hw _ hlast)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro n hn
        have hnH : n< H := by have := mem_range.mp hn; omega
        have hdiff : 0≤ w n-w (n+1) := sub_nonneg.mpr (hdec n hnH)
        rw [← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hdec n hnH)),neg_sub]
        exact mul_le_mul_of_nonneg_left (hB (n+1) (by omega)) hdiff
    _ = w 0*B := by rw [← sum_mul,Qfy]; ring
lemma QcY {x : ℝ} (hx : 0< x) (s : ℂ) :
    (x:ℂ)^(-s)=(x^(-s.re):ℝ)*
      Complex.exp (Complex.I*((-s.im*Real.log x:ℝ):ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Real.rpow_def_of_pos hx,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.ofReal_log hx.le]
  congr 1
  apply Complex.ext <;> simp [mul_comm]
theorem Qf5 {x : ℝ} (hx : 0< x) (s : ℂ) (hσ : 0≤ s.re)
    (H : ℕ) (B : ℝ)
    (hB : ∀ n≤ H,‖∑ i∈range n,Complex.exp
      (Complex.I*((-s.im*Real.log (x+i):ℝ):ℂ))‖≤ B) :
    ‖∑ n∈range H,((x+n:ℝ):ℂ)^(-s)‖≤ x^(-s.re)*B := by
  have heq : (∑ n∈range H,((x+n:ℝ):ℂ)^(-s))=
      ∑ n∈range H,((x+n)^(-s.re):ℝ)*Complex.exp
        (Complex.I*((-s.im*Real.log (x+n):ℝ):ℂ)) := by
    apply sum_congr rfl
    intro n _
    exact QcY (by positivity) s
  rw [heq]
  have h := Qf6
    (fun n => Complex.exp (Complex.I*((-s.im*Real.log (x+n):ℝ):ℂ)))
    (fun n => (x+n)^(-s.re)) H B
    (fun n _ => Real.rpow_nonneg (by positivity) _)
    (fun n _ => Real.rpow_le_rpow_of_nonpos (by positivity)
      (by push_cast; linarith) (neg_nonpos.mpr hσ)) hB
  simpa only [Nat.cast_zero,add_zero] using h
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory Set
lemma Qc1 {δ x L : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hL : 0 < L) :
    δ*x-x^3/(1000*L^2) ≤
      1000*δ^(3/2:ℝ)*L-x^3/(2000*L^2) := by
  have hr : δ^(3/2:ℝ) = δ*Real.sqrt δ := by
    by_cases hz : δ=0
    · simp [hz]
    have hδ0 : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hz)
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hδ0,Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hd : Real.sqrt δ^2 = δ := Real.sq_sqrt hδ
  have hl2 : 0 < L^2 := sq_pos_of_pos hL
  have hx3 : 0 ≤ x^3 := pow_nonneg hx _
  have he : x^3/(1000*L^2) = 2*(x^3/(2000*L^2)) := by
    field_simp
    ring
  rw [he,hr]
  by_cases hsmall : x ≤ 1000*Real.sqrt δ*L
  · have hh := mul_le_mul_of_nonneg_left hsmall hδ
    have hn : 0 ≤ x^3/(2000*L^2) := by positivity
    nlinarith only [hh,hn]
  · have hbig : 1000*Real.sqrt δ*L ≤ x := (lt_of_not_ge hsmall).le
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 1000*Real.sqrt δ*L) hbig
    have hs' : 2000*δ*L^2 ≤ x^2 := by
      have hn : 0 ≤ δ*L^2 := by positivity
      nlinarith only [hs,hd,hn]
    have hc : δ*x ≤ x^3/(2000*L^2) := by
      apply (le_div_iff₀ (by positivity : 0 < 2000*L^2)).mpr
      have hh := mul_le_mul_of_nonneg_right hs' hx
      nlinarith only [hh]
    have hn : 0 ≤ 1000*(δ*Real.sqrt δ)*L := by positivity
    linarith only [hc,hn]
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qc2 {δ y L : ℝ} (hδ : 0≤δ) (hy : 0≤ y) (hL : 0< L) :
    δ*y-y^3/((10^15:ℝ)*L^2)≤(10^9:ℝ)*δ^(3/2:ℝ)*L := by
  have hh := Qc1 hδ hy (show 0<(10^6:ℝ)*L by positivity)
  have he : (1000:ℝ)*((10^6:ℝ)*L)^2=(10^15:ℝ)*L^2 := by ring
  rw [he] at hh
  have hn : 0≤ y^3/(2000*((10^6:ℝ)*L)^2) := by positivity
  nlinarith
lemma Qea {N L lam : ℝ} (hL : 0< L)
    (hy : 0< Real.log N) (hLlam : L=lam*Real.log N) :
    (-1/((10^15:ℝ)*lam^2))*Real.log N =
      -(Real.log N)^3/((10^15:ℝ)*L^2) := by
  have hlam : 0< lam := by nlinarith
  rw [hLlam]
  field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
theorem Qec : ∃ C : ℝ, 1≤ C ∧ ∀ N H : ℕ,
    1≤ N → H≤ N → ∀ a : ℝ, a∈Set.Icc (0:ℝ) 1 → ∀ s : ℂ,
    2/3≤ s.re → ∀ L lam : ℝ, 0< L → 1≤ Real.log N →
    L=lam*Real.log N → 49/100≤ lam →
    (N:ℝ)^(2/3:ℝ)≤(N:ℝ)/2 → |s.im|=(N:ℝ)^lam →
    ‖∑ n∈range H,(((N:ℝ)+a+n:ℝ):ℂ)^(-s)‖≤
      C*(L+1)^6*Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)+4 := by
  obtain ⟨C,hC,hphase⟩ := Qed
  refine ⟨C,hC,?_⟩
  intro N H hN hH a ha s hσ L lam hL hy hLy hlam hhalf ht
  have hNR : 1≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hx : 0<(N:ℝ)+a := by linarith [ha.1]
  have hlam0 : 0< lam := by linarith
  have hlamL : lam≤ L := by nlinarith
  let δ := max (1-s.re) 0
  let η := 1/((10^15:ℝ)*lam^2)
  let A := C*(lam+1)^6*(N:ℝ)^(-η)
  have hA : 0≤ A := by dsimp only [A]; positivity
  have hw := Qf5 hx s (by linarith : 0≤ s.re) H
    ((N:ℝ)*A+4*(N:ℝ)^(2/3:ℝ)) (fun n hn => by
      have hh := hphase N n hN (hn.trans hH) a (-s.im) lam ha hlam hhalf
        (by simpa only [abs_neg] using ht)
      simpa only [A,η,neg_div] using hh)
  have hwbase : ((N:ℝ)+a)^(-s.re)≤(N:ℝ)^(-s.re) :=
    Real.rpow_le_rpow_of_nonpos hN0 (by linarith [ha.1]) (by linarith)
  apply hw.trans
  apply (mul_le_mul_of_nonneg_right hwbase (by positivity)).trans
  have hmain : (N:ℝ)^(-s.re)*((N:ℝ)*A)=
      C*(lam+1)^6*Real.exp ((1-s.re)*Real.log N-
        (Real.log N)^3/((10^15:ℝ)*L^2)) := by
    have hp : (N:ℝ)^(-s.re)*(N:ℝ)*(N:ℝ)^(-η)=
        (N:ℝ)^(1-s.re-η) := by
      calc
        _ = (N:ℝ)^(-s.re+1)*(N:ℝ)^(-η) := by
          rw [Real.rpow_add hN0,Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
    dsimp only [A]
    calc
      _ = C*(lam+1)^6*((N:ℝ)^(-s.re)*(N:ℝ)*(N:ℝ)^(-η)) := by ring
      _ = C*(lam+1)^6*Real.exp ((1-s.re-η)*Real.log N) := by
        rw [hp,Real.rpow_def_of_pos hN0]
        congr 2
        ring
      _ = _ := by
        congr 2
        have he := Qea hL (show 0< Real.log N by linarith) hLy
        dsimp only [η]
        calc
          _ = (1-s.re)*Real.log N+(-1/((10^15:ℝ)*lam^2))*Real.log N := by ring
          _ = _ := by rw [he]; ring
  have htail : (N:ℝ)^(-s.re)*(N:ℝ)^(2/3:ℝ)≤1 := by
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hNR
    linarith
  have hcubic : (1-s.re)*Real.log N-(Real.log N)^3/((10^15:ℝ)*L^2)≤
      (10^9:ℝ)*δ^(3/2:ℝ)*L := by
    have hh := Qc2 (show 0≤δ from le_max_right _ _)
      (show 0≤ Real.log N by linarith) hL
    have hm := mul_le_mul_of_nonneg_right (show 1-s.re≤δ from le_max_left _ _)
      (show 0≤ Real.log N by linarith)
    linarith
  have hcoef : C*(lam+1)^6≤ C*(L+1)^6 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) 6) (by linarith)
  have hresult := mul_le_mul hcoef (Real.exp_le_exp.mpr hcubic)
    (Real.exp_pos _).le (by positivity : 0≤ C*(L+1)^6)
  rw [mul_add,hmain]
  nlinarith only [hresult,htail]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qdi (f : ℕ → ℂ) {B : ℝ} (hB : 0≤ B)
    (hzero : ‖f 0‖≤ B)
    (K : ℕ) (hblock : ∀ k< K, ∀ H : ℕ, H≤2^k → ‖∑ i∈range H,f (2^k+i)‖≤ B) :
    ∀ M : ℕ, M≤2^K → ‖∑ n∈range M,f n‖≤((K:ℝ)+1)*B := by
  induction K with
  | zero =>
    intro M hM
    have hM1 : M≤1 := by simpa only [pow_zero] using hM
    interval_cases M
    · simpa using hB
    · simpa using hzero
  | succ K ih =>
    have hprev : ∀ k< K, ∀ H : ℕ, H≤2^k → ‖∑ i∈range H,f (2^k+i)‖≤ B :=
      fun k hk H hH => hblock k (by omega) H hH
    intro M hM
    by_cases hsmall : M≤2^K
    · have hh := ih hprev M hsmall
      push_cast
      linarith
    · have hsplit : M=2^K+(M-2^K) := by omega
      have htail : M-2^K≤2^K := by rw [pow_succ] at hM; omega
      conv_lhs => rw [hsplit, sum_range_add]
      apply (norm_add_le _ _).trans
      have hleft := ih hprev (2^K) le_rfl
      have hright := hblock K (by omega) (M-2^K) htail
      push_cast
      linarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qf2 {δ L : ℝ} (hδ : 0≤δ) (hL : 0< L)
    (hδhi : δ≤4*L^(-(2/3:ℝ))) :
    δ^(3/2:ℝ)*L≤(4:ℝ)^(3/2:ℝ) := by
  calc
    _ ≤ (4*L^(-(2/3:ℝ)))^(3/2:ℝ)*L := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hδ hδhi (by norm_num)) hL.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL.le _),
        ← Real.rpow_mul hL.le]
      norm_num only [show (-(2/3:ℝ))*(3/2)=-1 by norm_num,Real.rpow_neg_one]
      field_simp
lemma QbN (k : ℕ) : Real.log ((2^k:ℕ):ℝ)=(k:ℝ)*Real.log 2 := by
  push_cast
  rw [Real.log_pow]
lemma Qdj {k : ℕ} (hk : 3≤ k) :
    1≤ Real.log ((2^k:ℕ):ℝ) ∧
      ((2^k:ℕ):ℝ)^(2/3:ℝ)≤((2^k:ℕ):ℝ)/2 := by
  have hkR : (3:ℝ)≤ k := by exact_mod_cast hk
  have hlog2 : (1/2:ℝ)≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  refine ⟨?_,?_⟩
  · rw [QbN]
    nlinarith
  · have hp : ((2^k:ℕ):ℝ)=(2:ℝ)^(k:ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    rw [hp,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    have he : (k:ℝ)*(2/3)≤(k:ℝ)-1 := by linarith
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he
    simpa only [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
theorem Qdh : ∃ C : ℝ, 1≤ C ∧ ∀ K : ℕ, ∀ L : ℝ,
    1≤ L → (K:ℝ)*Real.log 2≤(100/49:ℝ)*L → ∀ a : ℝ,
    a∈Set.Icc (0:ℝ) 1 → ∀ s : ℂ, 2/3≤ s.re → |s.im|=Real.exp L →
    max (1-s.re) 0≤4*L^(-(2/3:ℝ)) →
    ‖∑ n∈range (2^K-1),(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖≤
      ((K:ℝ)+1)*C*(L+1)^6 := by
  obtain ⟨C₀,hC₀,hblock⟩ := Qec
  let D := (10^9:ℝ)*(4:ℝ)^(3/2:ℝ)
  let C := C₀*Real.exp D+8
  have hCE : 0≤ C₀*Real.exp D := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hC : 1≤ C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro K L hL hKL a ha s hσ ht hδ
  have hL0 : 0< L := by linarith
  have hpow : 1≤(L+1)^6 := one_le_pow₀ (by linarith)
  have hB0 : 0≤ C*(L+1)^6 := by positivity
  let f : ℕ → ℂ := fun n => if n=0 then 0 else (((n:ℝ)+a:ℝ):ℂ)^(-s)
  have hf0 : ‖f 0‖≤ C*(L+1)^6 := by simpa [f] using hB0
  have hblocks : ∀ k< K, ∀ H : ℕ, H≤2^k →
      ‖∑ i∈range H,f (2^k+i)‖≤ C*(L+1)^6 := by
    intro k hk H hH
    have hNk : 1≤2^k := Nat.one_le_pow _ _ (by norm_num)
    have heq : (∑ i∈range H,f (2^k+i))=
        ∑ i∈range H,((((2^k:ℕ):ℝ)+a+i:ℝ):ℂ)^(-s) := by
      apply sum_congr rfl
      intro i _
      have hn : 2^k+i≠0 := by omega
      simp only [f,if_neg hn,Nat.cast_add]
      congr 2
      ring
    rw [heq]
    by_cases hsmall : k<3
    · have hNH : H≤4 := by interval_cases k <;> norm_num at hH ⊢ <;> omega
      have hs : ‖∑ i∈range H,((((2^k:ℕ):ℝ)+a+i:ℝ):ℂ)^(-s)‖≤ H := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _i∈range H,(1:ℝ) := by
            apply sum_le_sum
            intro i _
            have hx : (1:ℝ)≤((2^k:ℕ):ℝ)+a+i := by
              have hNR : (1:ℝ)≤(2^k:ℕ) := by exact_mod_cast hNk
              have hi : (0:ℝ)≤ i := Nat.cast_nonneg _
              linarith [ha.1]
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith :
              (0:ℝ)<((2^k:ℕ):ℝ)+a+i)]
            simp only [Complex.neg_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
          _ = _ := by simp
      have hHR : (H:ℝ)≤4 := by exact_mod_cast hNH
      have hCB : 8≤ C*(L+1)^6 := by
        have hC8 : 8≤ C := by dsimp only [C]; linarith
        nlinarith
      linarith
    · have hk3 : 3≤ k := by omega
      obtain ⟨hlog,hhalf⟩ := Qdj hk3
      have hy : 0< Real.log ((2^k:ℕ):ℝ) := by linarith
      let lam := L/Real.log ((2^k:ℕ):ℝ)
      have hLy : L=lam*Real.log ((2^k:ℕ):ℝ) := by dsimp only [lam]; field_simp
      have hlam : 49/100≤ lam := by
        apply (le_div_iff₀ hy).mpr
        have hkR : (k:ℝ)≤ K := by exact_mod_cast hk.le
        have hlog2 : 0≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hh := mul_le_mul_of_nonneg_right hkR hlog2
        rw [QbN]
        nlinarith
      have ht' : |s.im|=((2^k:ℕ):ℝ)^lam := by
        rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<(2^k:ℕ)),ht]
        congr 1
        dsimp only [lam]
        field_simp
      have hb := hblock (2^k) H hNk hH a ha s hσ L lam hL0 hlog hLy hlam hhalf ht'
      have hcost := Qf2 (show 0≤ max (1-s.re) 0 from le_max_right _ _) hL0 hδ
      have hexp : Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)≤ Real.exp D := by
        apply Real.exp_le_exp.mpr
        dsimp only [D]
        nlinarith
      have hc : C₀*(L+1)^6*Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)≤
          C₀*(L+1)^6*Real.exp D := mul_le_mul_of_nonneg_left hexp (by positivity)
      apply hb.trans
      dsimp only [C]
      nlinarith
  have hp := Qdi f hB0 hf0 K hblocks (2^K) le_rfl
  have heq : (∑ n∈range (2^K),f n)=
      ∑ n∈range (2^K-1),(((n+1:ℕ):ℝ)+a:ℂ)^(-s) := by
    have hK : 2^K=(2^K-1)+1 := by have := Nat.one_le_pow K 2 (by norm_num); omega
    rw [hK,sum_range_succ']
    simp only [f,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,ite_true,Nat.add_sub_cancel,Complex.ofReal_add,
      Nat.cast_zero,add_zero]
  rw [heq] at hp
  simpa only [mul_assoc] using hp
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qa3 (L : ℝ) : ℕ := ⌈2*L/Real.log 2⌉₊+1
lemma Qdg {L : ℝ} (hL : 100≤ L) :
    let K := Qa3 L
    1≤2^K-1 ∧ (K:ℝ)*Real.log 2≤(100/49:ℝ)*L ∧
      (K:ℝ)≤4*L+2 ∧
      (Real.exp L)^2≤((2^K-1:ℕ):ℝ) ∧
      ((2^K-1:ℕ):ℝ)≤4*(Real.exp L)^2 := by
  have hL0 : 0< L := by linarith
  have hlog : 0< Real.log 2 := Real.log_pos (by norm_num)
  have hloglo : (1/2:ℝ)≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hloghi : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  let K := Qa3 L
  have hceil : 2*L/Real.log 2≤(⌈2*L/Real.log 2⌉₊:ℝ) := Nat.le_ceil _
  have hceilhi := Nat.ceil_lt_add_one (show 0≤2*L/Real.log 2 by positivity)
  have hK : (K:ℝ)<2*L/Real.log 2+2 := by dsimp only [K,Qa3]; push_cast; linarith
  have hKlo : 2*L+Real.log 2≤(K:ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_right hceil hlog.le
    have he : 2*L/Real.log 2*Real.log 2=2*L := by field_simp
    rw [he] at hh
    dsimp only [K,Qa3]
    push_cast
    linarith
  have hKhi : (K:ℝ)*Real.log 2≤2*L+2*Real.log 2 := by
    have hh := mul_lt_mul_of_pos_right hK hlog
    have he : (2*L/Real.log 2+2)*Real.log 2=2*L+2*Real.log 2 := by field_simp
    rw [he] at hh
    exact hh.le
  have hKlinear : (K:ℝ)≤4*L+2 := by
    have hq : 2*L/Real.log 2≤4*L := (div_le_iff₀ hlog).mpr (by nlinarith)
    linarith
  have hpow : ((2^K:ℕ):ℝ)=Real.exp ((K:ℝ)*Real.log 2) := by
    push_cast
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have hexp (y : ℝ) : Real.exp (2*y)=(Real.exp y)^2 := by
    rw [two_mul,Real.exp_add,pow_two]
  have hpowlo : 2*(Real.exp L)^2≤((2^K:ℕ):ℝ) := by
    rw [hpow]
    have hh := Real.exp_le_exp.mpr hKlo
    have he : Real.exp (2*L+Real.log 2)=2*(Real.exp L)^2 := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),hexp]
      ring
    rwa [he] at hh
  have hpowhi : ((2^K:ℕ):ℝ)≤4*(Real.exp L)^2 := by
    rw [hpow]
    have hh := Real.exp_le_exp.mpr hKhi
    have he : Real.exp (2*L+2*Real.log 2)=4*(Real.exp L)^2 := by
      rw [Real.exp_add,hexp,hexp,Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring
    rwa [he] at hh
  have hE : 1≤ Real.exp L := Real.one_le_exp_iff.mpr (by linarith)
  have hNcast : ((2^K-1:ℕ):ℝ)=((2^K:ℕ):ℝ)-1 := by
    rw [Nat.cast_sub (Nat.one_le_pow K 2 (by norm_num)),Nat.cast_one]
  have hN : 1≤2^K-1 := by
    have hh : (1:ℝ)≤((2^K-1:ℕ):ℝ) := by rw [hNcast]; nlinarith
    exact_mod_cast hh
  refine ⟨hN,by nlinarith,hKlinear,?_,?_⟩
  · rw [hNcast]
    nlinarith
  · rw [hNcast]
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter MeasureTheory
open scoped Topology
noncomputable def Qaz (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  (((n+1:ℕ):ℝ)+a:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s)
lemma Qfl {x a : ℝ} (hx : 0< x) (ha : 0≤ a)
    {s : ℂ} (hs : 0< s.re) :
    ‖((x+a:ℝ):ℂ)^(-s)-(x:ℂ)^(-s)‖≤‖s‖*x^(-(s.re+1))*a := by
  have hs0 : -s≠0 := neg_ne_zero.mpr (fun h => by subst s; simp at hs)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => (y:ℂ)^(-s))
    (f' := fun y => -s*(y:ℂ)^(-s-1)) (a := x) (b := x+a)
    (C := ‖s‖*x^(-(s.re+1)))
    (fun y hy => (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) hs0).hasDerivWithinAt)
    (fun y hy => by
      rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1])]
      simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
      rw [show -s.re-1= -(s.re+1) by ring]
      exact Real.rpow_le_rpow_of_nonpos hx hy.1 (by linarith))
    (x+a) (by constructor <;> linarith)
  simpa only [add_sub_cancel_left] using hh
lemma Qbv {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    (n : ℕ) {s : ℂ} (hs : 0< s.re) :
    ‖Qaz a n s‖≤‖s‖*((n+1:ℕ):ℝ)^(-(s.re+1)) := by
  have hh := Qfl
    (x := ((n+1:ℕ):ℝ)) (by positivity) ha.1 hs
  have hpos : 0≤‖s‖*((n+1:ℕ):ℝ)^(-(s.re+1)) := by positivity
  have hh' := hh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 hpos)
  simpa only [Qaz,Complex.ofReal_add,Complex.ofReal_natCast] using hh'
lemma QdH {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0< s.re) : Summable (fun n => Qaz a n s) := by
  have hp : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(s.re+1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
  exact (hp.mul_left ‖s‖).of_norm_bounded (Qbv ha · hs)
lemma QdE {a : ℝ} (ha : 0≤ a) (n : ℕ) :
    Differentiable ℂ (Qaz a n) := by
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast (show n+1≠0 by omega)
  have hna : ((((n+1:ℕ):ℝ)+a):ℂ)≠0 := by
    exact_mod_cast (show (((n+1:ℕ):ℝ)+a)≠0 from (by positivity))
  exact (differentiable_id.neg.const_cpow (Or.inl hna)).sub
    (differentiable_id.neg.const_cpow (Or.inl hn))
lemma QdJ {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 0< s.re) :
    DifferentiableAt ℂ (fun z => ∑' n,Qaz a n z) s := by
  let V := Metric.ball s (s.re/2)
  have hp : Summable (fun n : ℕ => (‖s‖+s.re/2)*((n+1:ℕ):ℝ)^(-(s.re/2+1))) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -(s.re/2+1)< -1)).comp_injective
      Nat.succ_injective).mul_left _
  have hb : ∀ n z,z∈V → ‖Qaz a n z‖≤
      (‖s‖+s.re/2)*((n+1:ℕ):ℝ)^(-(s.re/2+1)) := by
    intro n z hz
    have hdist : ‖z-s‖< s.re/2 := by simpa only [V,Metric.mem_ball,dist_eq_norm] using hz
    have hre : s.re/2< z.re := by
      have h := (Complex.abs_re_le_norm (z-s)).trans_lt hdist
      rw [Complex.sub_re] at h
      have := (abs_lt.mp h).1
      linarith
    have hn : ‖z‖≤‖s‖+s.re/2 := by
      have hh := norm_add_le (z-s) s
      rw [sub_add_cancel] at hh
      linarith
    exact (Qbv ha n (by linarith)).trans
      (mul_le_mul hn
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤ n+1 by omega))
          (by linarith)) (by positivity) (by positivity))
  exact (Complex.differentiableOn_tsum_of_summable_norm hp
    (fun n => (QdE ha.1 n).differentiableOn)
    Metric.isOpen_ball hb).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hs)))
end TPC
end OAI
namespace Erdos970
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma Qgg (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
lemma Qgi (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by
    exact ((RCLike.ofRealCLM (K := 𝕜)).continuous.measurable.comp (show Measurable B1 by unfold B1; fun_prop)).aestronglyMeasurable) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
lemma Qgh (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (Qgi ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [Qgg _ hab h_cont.intervalIntegrable hf_diff]
theorem Qgq (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [Qgh ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end Erdos970
namespace OAI
namespace TPC
open Complex Finset HurwitzZeta
open scoped Classical
noncomputable def mrtVKLog (t : ℝ) : ℝ := Real.log (|t| + 3)
noncomputable def mrtVKRadius (t : ℝ) : ℝ := (mrtVKLog t) ^ (-(2 / 3 : ℝ))
noncomputable def Qar (a : ℝ) (s : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ) ^ (-s)
def Qco : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℂ,
      1 - mrtVKRadius t ≤ s.re → s.re ≤ 1 + 5 * mrtVKRadius t →
      |s.im - t| ≤ 3 * mrtVKRadius t →
        ‖hurwitzZeta (a : UnitAddCircle) s - Qar a s‖ ≤ (mrtVKLog t) ^ C
end TPC
end OAI
namespace OAI
namespace TPC
open Complex HurwitzZeta Filter
open scoped Topology
lemma QdK (a : ℝ) :
    Differentiable ℂ (Qar a) := by
  intro s
  change DifferentiableAt ℂ (fun z => if a=0 then 0 else (a:ℂ)^(-z)) s
  by_cases ha : a=0
  · simp only [if_pos ha]
    exact differentiableAt_const (c := (0:ℂ))
  · simp only [if_neg ha]
    exact differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha))
lemma QdG {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 1< s.re) :
    (∑' n,Qaz a n s)=
      hurwitzZeta (a:UnitAddCircle) s-riemannZeta s-Qar a s := by
  let f : ℕ → ℂ := fun n => 1/((n:ℝ)+a:ℂ)^s
  have hf := hasSum_hurwitzZeta_of_one_lt_re ha hs
  have hf' : Summable f := hf.summable
  have hshift : Summable (fun n => f (n+1)) := hf'.comp_injective Nat.succ_injective
  have hzero : f 0=Qar a s := by
    by_cases ha0 : a=0
    · simp [f,Qar,ha0,zero_cpow (ne_zero_of_one_lt_re hs)]
    · simp [f,Qar,ha0,cpow_neg]
  have htail : (∑' n,f (n+1))=hurwitzZeta (a:UnitAddCircle) s-Qar a s := by
    have hEq := hf'.tsum_eq_zero_add
    have ht := hf.tsum_eq
    change (∑' n,f n)=_ at ht
    rw [ht,hzero] at hEq
    linear_combination -hEq
  have hg : Summable (fun n : ℕ => 1/((n+1:ℕ):ℂ)^s) :=
    (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
  have hzt : (∑' n : ℕ,1/((n+1:ℕ):ℂ)^s)=riemannZeta s := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  calc
    _ = (∑' n,f (n+1))-(∑' n : ℕ,1/((n+1:ℕ):ℂ)^s) := by
      rw [← Summable.tsum_sub hshift hg]
      apply tsum_congr
      intro n
      simp only [Qaz,f,one_div,cpow_neg]
    _ = _ := by rw [htail,hzt]; ring
theorem QdF {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 0< s.re) :
    (∑' n,Qaz a n s)=
      hurwitzZeta (a:UnitAddCircle) s-riemannZeta s-Qar a s := by
  let U : Set ℂ := {z | 0< z.re}
  let F : ℂ → ℂ := fun z =>
    hurwitzZeta (a:UnitAddCircle) z-riemannZeta z-Qar a z
  let G : ℂ → ℂ := fun z => ∑' n,Qaz a n z
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
  have hd : Differentiable ℂ F := by
    intro z
    dsimp only [F]
    rw [← hurwitzZeta_zero]
    exact ((differentiable_hurwitzZeta_sub_hurwitzZeta (a:UnitAddCircle) 0) z).sub
      (QdK a z)
  have hF : AnalyticOnNhd ℂ F U := hd.differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (QdJ ha hz).differentiableWithinAt
  have heq : F=ᶠ[𝓝 (2:ℂ)] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1<(2:ℂ).re by norm_num)] with z hz
    exact (QdG ha hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2:ℂ)∈U by change 0<(2:ℂ).re; norm_num) heq hs).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Complex HurwitzZeta Filter MeasureTheory Finset
open scoped Topology
lemma QdI {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0< s.re) {N : ℕ} (hN : 1≤ N) :
    ‖∑' n,Qaz a (n+N) s‖≤
      ‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have he : -(s.re+1)< -1 := by linarith
  have hp : Summable (fun n : ℕ => ((n+N+1:ℕ):ℝ)^(-(s.re+1))) :=
    (Real.summable_nat_rpow.mpr he).comp_injective (fun _ _ h => by omega)
  have hanti : AntitoneOn (fun x : ℝ => x^(-(s.re+1))) (Set.Ici (N:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hN0 hx) hxy (by linarith)
  have ht := hanti.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt he hN0)
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans hN0 hx)) _)
  have hi : (∫ x in Set.Ioi (N:ℝ),x^(-(s.re+1)))=(N:ℝ)^(-s.re)/s.re := by
    rw [integral_Ioi_rpow_of_lt he hN0]
    rw [show -(s.re+1)+1= -s.re by ring]
    exact neg_div_neg_eq _ _
  calc
    _ ≤ ∑' n : ℕ,‖s‖*((n+N+1:ℕ):ℝ)^(-(s.re+1)) :=
      tsum_of_norm_bounded (hp.mul_left ‖s‖).hasSum
        (fun n => Qbv ha (n+N) hs)
    _ = ‖s‖*(∑' n : ℕ,((n+N+1:ℕ):ℝ)^(-(s.re+1))) := tsum_mul_left
    _ ≤ ‖s‖*((N:ℝ)^(-s.re)/s.re) :=
      mul_le_mul_of_nonneg_left (ht.trans_eq hi) (norm_nonneg s)
    _ = _ := by ring
theorem QdD {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0< s.re) {N : ℕ} (hN : 1≤ N) {E : ℝ}
    (hE : ‖riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s))‖≤ E) :
    ‖hurwitzZeta (a:UnitAddCircle) s-Qar a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))‖≤
      E+‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hd := QdF ha hs
  have hsplit := (QdH ha hs).sum_add_tsum_nat_add N
  have heq : hurwitzZeta (a:UnitAddCircle) s-Qar a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)) =
      (riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s)))+
        ∑' n,Qaz a (n+N) s := by
    rw [hd] at hsplit
    simp only [Qaz,sum_sub_distrib,Complex.ofReal_natCast] at hsplit ⊢
    linear_combination -hsplit
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hE (QdI ha hs hN))
end TPC
end OAI
namespace Erdos970
namespace Complex
open _root_.Complex
end Complex
lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv
lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ DifferentiableAt.comp_ofReal h.differentiableAt
end Erdos970
namespace Erdos970
open _root_.Complex BigOperators Nat Classical Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
lemma QbE (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]
lemma Qcr (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]
noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
lemma Qgo (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, QbE]; ring
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]
lemma Qgp {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert! Qgq apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring
lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]
lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert! integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ _root_.Erdos970.Complex.one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx
lemma Qcq {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])
lemma QbD {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf
lemma Qcp {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ QbD s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ Qcq (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ QbD s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := Qcp s_ne_zero ha
  convert! Qgp (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf
lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1
lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1
lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [Qcr _ _ _ this, sub_eq_add_neg, add_comm]
lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩
lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp
lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s
lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)
lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]
open MeasureTheory in
lemma Qgk : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
open MeasureTheory in
lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp Qgk
lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num
lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos
lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h
lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma Qcs {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]
lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3
lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert! Qcs (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]
lemma Qbl {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert! hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply _root_.Erdos970.Complex.cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| _root_.Erdos970.Complex.cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (Qbl N_pos <| by positivity) tendsto_natCast_atTop_atTop
open MeasureTheory in
lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! Qbl (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]
lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)
open MeasureTheory in
lemma Qcj {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
open MeasureTheory in
lemma Qgf {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := Qcj (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert! hc with _ x; simp only [← Complex.norm_real]; simp
open MeasureTheory in
lemma Qge {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_ofPred_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! Qbl Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! Qbl Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! Qgf Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! Qcj (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf
noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))
lemma Qcl {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
lemma Qck (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero
lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact Qck N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! Qcl Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [QbE, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| Qge Npos reS_pos using 1
lemma Qcn {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma Qcm :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_ofPred_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
lemma Qgj : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_ofPred_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity
lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (Qcm.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (Qcn N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr Qgj
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert! (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, Qgo]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast
open ArithmeticFunction (vonMangoldt)
end Erdos970
namespace OAI
namespace TPC
open Complex HurwitzZeta MeasureTheory Finset Erdos970
lemma Qgd {s : ℂ} (hs : 0< s.re) (hs1 : s≠1)
    {N : ℕ} (hN : 1≤ N) :
    ‖riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s))‖≤
      (N:ℝ)^(1-s.re)/‖1-s‖+(N:ℝ)^(-s.re)/2+
        ‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hN0 : 0< N := by omega
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN0
  have hs0 : s≠0 := fun h => by subst s; simp at hs
  have hsum : (∑ n∈range (N+1),1/(n:ℂ)^s)=
      ∑ n∈range N,((n+1:ℕ):ℂ)^(-s) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_cpow hs0,div_zero,add_zero,one_div,cpow_neg]
  have hint : ‖s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖≤
      ‖s‖*(N:ℝ)^(-s.re)/s.re := by
    have hi := ZetaBnd_aux1b N hN hs (t := s.im)
    rw [s.re_add_im] at hi
    rw [norm_mul]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hi (norm_nonneg s)
  have hpower : ‖(-(N:ℂ)^(1-s))/(1-s)‖=(N:ℝ)^(1-s.re)/‖1-s‖ := by
    rw [norm_div,norm_neg]
    congr 1
    simpa only [Complex.sub_re,Complex.one_re,Complex.ofReal_natCast] using
      Complex.norm_cpow_eq_rpow_re_of_pos hNR (1-s)
  have hhalf : ‖(-(N:ℂ)^(-s))/2‖=(N:ℝ)^(-s.re)/2 := by
    rw [norm_div,norm_neg]
    simp only [Complex.norm_ofNat]
    congr 1
    simpa only [Complex.neg_re,Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hNR (-s)
  rw [← Zeta0EqZeta hN0 hs hs1,riemannZeta0,hsum]
  have heq : ((∑ n∈range N,((n+1:ℕ):ℂ)^(-s))+
      (-(N:ℂ)^(1-s))/(1-s)+(-(N:ℂ)^(-s))/2+
      s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1))-
      (∑ n∈range N,((n+1:ℕ):ℂ)^(-s)) =
      ((-(N:ℂ)^(1-s))/(1-s)+(-(N:ℂ)^(-s))/2)+
        s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans_eq (by rw [hpower,hhalf])) hint)
theorem QdC {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0< s.re) (hs1 : s≠1) {N : ℕ} (hN : 1≤ N) :
    ‖hurwitzZeta (a:UnitAddCircle) s-Qar a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))‖≤
      (N:ℝ)^(1-s.re)/‖1-s‖+(N:ℝ)^(-s.re)/2+
        2*‖s‖*(N:ℝ)^(-s.re)/s.re := by
  apply (QdD ha hs hN (Qgd hs hs1 hN)).trans_eq
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
lemma Qc3 {N E : ℝ} (hE : 1≤ E)
    (hNlo : E^2≤ N) (hNhi : N≤4*E^2) {s : ℂ}
    (hσ : 2/3≤ s.re) (hσhi : s.re≤2) (ht : |s.im|=E) :
    N^(1-s.re)/‖1-s‖+N^(-s.re)/2+2*‖s‖*N^(-s.re)/s.re≤15 := by
  have hE0 : 0< E := by linarith
  have hN : 1≤ N := by nlinarith
  have hN0 : 0< N := by linarith
  have hσ0 : 0< s.re := by linarith
  have hden : E≤‖1-s‖ := by
    have hh := Complex.abs_im_le_norm (1-s)
    simpa only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg,ht] using hh
  have hden0 : 0<‖1-s‖ := hE0.trans_le hden
  have hnorm : ‖s‖≤3*E := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hσ0.le,ht] at hh
    linarith
  have hrootlo : E≤ Real.sqrt N := (Real.le_sqrt hE0.le hN0.le).mpr hNlo
  have hroothi : Real.sqrt N≤2*E := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hneg : N^(-s.re)≤1/E := by
    calc
      _ ≤ N^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = 1/Real.sqrt N := by rw [Real.rpow_neg hN0.le,← Real.sqrt_eq_rpow]; simp only [one_div]
      _ ≤ _ := one_div_le_one_div_of_le hE0 hrootlo
  have hpos : N^(1-s.re)≤2*E := by
    calc
      _ ≤ N^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
      _ ≤ _ := hroothi
  have hfirst : N^(1-s.re)/‖1-s‖≤2 := by
    apply (div_le_iff₀ hden0).mpr
    linarith
  have hsecond : N^(-s.re)/2≤1/2 := by
    have hh : 1/E≤1 := (div_le_one hE0).mpr hE
    linarith
  have hthird : 2*‖s‖*N^(-s.re)/s.re≤12 := by
    apply (div_le_iff₀ hσ0).mpr
    have hmul := mul_le_mul hnorm hneg (Real.rpow_nonneg hN0.le _) (by positivity : 0≤3*E)
    have heq : (3*E)*(1/E)=3 := by field_simp
    rw [heq] at hmul
    linarith
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Complex HurwitzZeta Finset
theorem QdL : ∃ A : ℝ, 1≤ A ∧ ∀ L : ℝ, 100≤ L →
    ∀ a∈Set.Icc (0:ℝ) 1, ∀ s : ℂ, 2/3≤ s.re → s.re≤2 →
    |s.im|=Real.exp L → max (1-s.re) 0≤4*L^(-(2/3:ℝ)) →
      ‖hurwitzZeta (a:UnitAddCircle) s-Qar a s‖≤ A*(L+1)^7 := by
  obtain ⟨C,hC,hpoly⟩ := Qdh
  refine ⟨7*C+15,by linarith,?_⟩
  intro L hL a ha s hσ hσhi ht hδ
  let K := Qa3 L
  let N := 2^K-1
  obtain ⟨hN,hKL,hKhi,hNlo,hNhi⟩ := Qdg hL
  have hσ0 : 0< s.re := by linarith
  have hs1 : s≠1 := by
    intro hs1
    rw [hs1] at ht
    norm_num at ht
    exact (Real.exp_pos L).ne' ht.symm
  have hcut := QdC ha hσ0 hs1 hN
  have hrem := Qc3
    (Real.one_le_exp_iff.mpr (by linarith : 0≤ L)) hNlo hNhi hσ hσhi ht
  have hp := hpoly K L (by linarith) hKL a ha s hσ ht hδ
  have hn : ‖hurwitzZeta (a:UnitAddCircle) s-Qar a s‖≤
      15+((K:ℝ)+1)*C*(L+1)^6 := by
    calc
      _ = ‖(hurwitzZeta (a:UnitAddCircle) s-Qar a s-
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))+
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖ := by congr 1; ring
      _ ≤ ‖hurwitzZeta (a:UnitAddCircle) s-Qar a s-
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖+
          ‖∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hcut.trans hrem) hp
  have hK : (K:ℝ)+1≤7*(L+1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hK (by positivity : 0≤ C*(L+1)^6)
  have hone : 1≤(L+1)^7 := one_le_pow₀ (by linarith)
  apply hn.trans
  have heq : (L+1)^7=(L+1)^6*(L+1) := by ring
  rw [heq] at hone ⊢
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Complex HurwitzZeta
theorem Qgn : Qco := by
  obtain ⟨A,hA,hgrowth⟩ := QdL
  have hrsmall : ∀ᶠ x : ℝ in atTop, x^(-(2/3:ℝ))≤ 1/5 := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).eventually
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1/5))
    exact hh.mono (fun _ hx => hx.le)
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1 hrsmall
  let B := max M₀ (max 100 (128*A))
  have hB100 : 100≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBA : 128*A≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hBM : M₀≤ B := le_max_left _ _
  refine ⟨8,Real.exp B+3,by norm_num,by positivity,?_⟩
  intro t ht a ha s hσ hσhi hsim
  let M := mrtVKLog t
  have hM : B≤ M := by
    have hh : Real.exp B≤|t|+3 := by linarith
    have hl := Real.log_le_log (Real.exp_pos B) hh
    simpa only [Real.log_exp,M,mrtVKLog] using hl
  have hM100 : 100≤ M := hB100.trans hM
  have hM0 : 0 < M := by linarith
  have hR : mrtVKRadius t≤ 1/5 := by
    change M^(-(2/3:ℝ))≤ 1/5
    exact hM₀ M (hBM.trans hM)
  have hR0 : 0 < mrtVKRadius t := by
    change 0 < M^(-(2/3:ℝ))
    exact Real.rpow_pos_of_pos hM0 _
  have hupper : |s.im|≤|t|+3 := by
    have hh : |s.im|≤|t|+|s.im-t| := by
      calc
        _ = |t+(s.im-t)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith
  have hlower : Real.exp B≤|s.im| := by
    have hh : |t|≤|s.im|+|s.im-t| := by
      calc
        _ = |s.im+(t-s.im)| := by congr 1; ring
        _ ≤ |s.im|+|t-s.im| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    linarith
  have him0 : 0 < |s.im| := (Real.exp_pos B).trans_le hlower
  let L := Real.log |s.im|
  have hL : B≤ L := by
    have hh := Real.log_le_log (Real.exp_pos B) hlower
    simpa only [Real.log_exp,L] using hh
  have hL100 : 100≤ L := hB100.trans hL
  have hL0 : 0 < L := by linarith
  have hLM : L≤ M := Real.log_le_log him0 hupper
  have hδ : max (1-s.re) 0≤4*L^(-(2/3:ℝ)) := by
    have hδR : max (1-s.re) 0≤ mrtVKRadius t := max_le_iff.mpr ⟨by linarith,hR0.le⟩
    have hRL : mrtVKRadius t≤ L^(-(2/3:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 hLM (by norm_num)
    have hn : 0≤ L^(-(2/3:ℝ)) := Real.rpow_nonneg hL0.le _
    linarith
  have hg := hgrowth L hL100 a ha s (by linarith) (by linarith)
    (Real.exp_log him0).symm hδ
  apply hg.trans
  have hsize : L+1≤2*M := by linarith
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0≤ L+1) hsize 7) (by linarith : 0≤ A)
  have hcoef : 128*A≤ M := hBA.trans hM
  have hm7 : 0≤ M^7 := pow_nonneg hM0.le _
  have hh := mul_le_mul_of_nonneg_right hcoef hm7
  change A*(L+1)^7≤ M^(8:ℝ)
  rw [Real.rpow_ofNat,show M^8=M^7*M from pow_succ M 7]
  norm_num only [mul_pow] at hp
  nlinarith
end TPC
end OAI
theorem OMA.solution : OMA.R_oeis_a349229_R1_H1_R1_H4_R1.H1 := OAI.TPC.Qgn
