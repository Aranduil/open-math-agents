import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Spectrum
end H1Spectrum
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.ReciprocalWeil
end TwinH2.ReciprocalWeil
section
open Finset Real
namespace H1AWu
noncomputable def completionKloosterman (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ d : (ZMod q)ˣ, ZMod.stdAddChar (a*(d : ZMod q) + b*(↑d⁻¹ : ZMod q))
end H1AWu
end

section
open Finset Real
namespace H1AWu
theorem completionKloosterman_unit_change (q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) (a b : ZMod q) :
    completionKloosterman q a b =
      completionKloosterman q (a*(u : ZMod q)) (b*(↑u⁻¹ : ZMod q)) := by
  unfold completionKloosterman
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro v
  change ZMod.stdAddChar ((a*(u : ZMod q))*(v : ZMod q) +
      (b*(↑u⁻¹ : ZMod q))*(↑v⁻¹ : ZMod q)) =
    ZMod.stdAddChar (a*(↑(u*v) : ZMod q)+b*(↑(u*v)⁻¹ : ZMod q))
  rw [Units.val_mul,mul_inv_rev,Units.val_mul]
  congr 1
  ring
end H1AWu
end

section
open Finset Real
namespace H1AWu
theorem completionKloosterman_neg_neg (q : ℕ) [NeZero q] (a b : ZMod q) :
    completionKloosterman q (-a) (-b) = completionKloosterman q a b := by
  let u : (ZMod q)ˣ := ⟨-1,-1,by simp,by simp⟩
  have h := (completionKloosterman_unit_change q u a b).symm
  change completionKloosterman q (a*(-1)) (b*(-1)) = _ at h
  simpa only [mul_neg_one] using h
end H1AWu
end

section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
abbrev TwoCuspModulus (r s : ℕ) := {c : ℕ // 0 < c ∧ s ∣ c ∧ r.Coprime c}
end
end H1.ShortC2
end

section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
instance {r s : ℕ} (c : TwoCuspModulus r s) : NeZero c.val := ⟨c.property.1.ne'⟩
end
end H1.ShortC2
end

section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Fixed inner and outer radii; there is no scale-dependent choice of bump. -/
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- The real-valued fixed cutoff. -/
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- The complex-valued Schwartz function used with Mathlib's Fourier transform. -/
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
def twoCuspModuli (r s C : ℕ) : Finset (TwoCuspModulus r s) := by
  classical
  let t := (Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)
  let e (c : t) : TwoCuspModulus r s :=
    ⟨c.val, (Finset.mem_Icc.mp (Finset.mem_filter.mp c.property).1).1,
      (Finset.mem_filter.mp c.property).2⟩
  exact t.attach.map ⟨e, fun _ _ h => Subtype.ext (congrArg (fun c : TwoCuspModulus r s => c.val) h)⟩
end
end H1.ShortC2
end

section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
@[simp] theorem mem_twoCuspModuli {r s C : ℕ} (c : TwoCuspModulus r s) :
    c ∈ twoCuspModuli r s C ↔ c.val ≤ C := by
  classical
  unfold twoCuspModuli
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c',_,he⟩
    have hc := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).2
    exact (congrArg Subtype.val he) ▸ hc
  · intro hc
    let c' : ((Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)) :=
      ⟨c.val,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.property.1,hc⟩,c.property.2⟩⟩
    exact ⟨c',Finset.mem_attach _ _,Subtype.ext rfl⟩
end
end H1.ShortC2
end

section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
open Finset
open scoped BigOperators FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Spectrum
noncomputable section
def bfiPoissonWeight (D c : ℝ) (j : ℤ) : ℂ :=
  (D / c) • (𝓕 dyadicCutoffSchwartz) ((D / c) * j)
end
end H1Spectrum
end

section
open Finset H1Spectrum H1.ShortC2 H1Head.BFI H1Head.Pascadi TwinH2.BFISection8
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Transfer
noncomputable section
theorem bfiSection8_sum_coprime_moduli (r K : ℕ) (F : ℕ → ℂ) :
    (∑ c ∈ ((Finset.Icc 1 K).filter fun c => r.Coprime c), F c) =
      ∑ c ∈ twoCuspModuli r 1 K, F c.val := by
  symm
  apply sum_bij (fun c _ => c.val)
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.property.1,(mem_twoCuspModuli c).1 hc⟩,c.property.2.2⟩
  · intro c _ d _ h
    exact Subtype.ext h
  · intro c hc
    obtain ⟨hc',hcop⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc₁,hcK⟩ := Finset.mem_Icc.mp hc'
    let z : TwoCuspModulus r 1 := ⟨c,hc₁,one_dvd c,hcop⟩
    exact ⟨z,(mem_twoCuspModuli z).2 hcK,rfl⟩
  · intros
    rfl
end
end H1Transfer
end

section
open Finset MeasureTheory Real Set
open H1Head.BFI H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
def completedPoissonRow {r : ℕ} (K : ℕ) (w : ℝ → ℂ) (C D : ℝ) (j n : ℤ) : ℂ :=
  ∑ c ∈ twoCuspModuli r 1 K, w ((c.val:ℝ)/C)*bfiPoissonWeight D c.val j*
    completeKloosterman c.val ((j:ZMod c.val)*(r:ZMod c.val)⁻¹) n
end
end H1.ShortC2
end

section
open Finset MeasureTheory
open H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate FourierTransform
namespace H1.ShortC2
noncomputable section
theorem bfiPoissonWeight_neg (D c : ℝ) (j : ℤ) :
    bfiPoissonWeight D c (-j) = conj (bfiPoissonWeight D c j) := by
  have hFourier (x : ℝ) : (𝓕 dyadicCutoffSchwartz) (-x) = conj ((𝓕 dyadicCutoffSchwartz) x) := by
    simp only [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
    change _ = Complex.conjLIE.toLinearIsometry (∫ u : ℝ,
      Complex.exp (↑(-2*Real.pi*u*x)*Complex.I) • dyadicCutoffSchwartz u)
    rw [← Complex.conjLIE.toLinearIsometry.integral_comp_comm]
    apply integral_congr_ae
    filter_upwards with u
    change _ = conj (Complex.exp (↑(-2*Real.pi*u*x)*Complex.I) • dyadicCutoffSchwartz u)
    simp only [smul_eq_mul,map_mul,dyadicCutoffSchwartz_apply,
      Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul,map_neg,neg_neg]
  simp only [bfiPoissonWeight,Int.cast_neg,mul_neg,hFourier,Complex.real_smul,map_mul,Complex.conj_ofReal]
end
end H1.ShortC2
end

section
open Finset MeasureTheory
open H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate FourierTransform
namespace H1.ShortC2
noncomputable section
private theorem stdAddChar_conj {c : ℕ} [NeZero c] (x : ZMod c) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,← AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply]
end
end H1.ShortC2
end

section
open Finset MeasureTheory
open H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate FourierTransform
namespace H1.ShortC2
noncomputable section
theorem completeKloosterman_conj {c : ℕ} [NeZero c] (m : ZMod c) (n : ℤ) :
    conj (completeKloosterman c m n) = completeKloosterman c m n := by
  simp only [completeKloosterman_eq_sum_units,map_sum,stdAddChar_conj,neg_add_rev]
  simpa only [H1AWu.completionKloosterman,neg_mul,add_comm,Int.cast_neg] using
    H1AWu.completionKloosterman_neg_neg c m (n:ZMod c)
end
end H1.ShortC2
end

section
open Finset MeasureTheory
open H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate FourierTransform
namespace H1.ShortC2
noncomputable section
theorem completedPoissonRow_neg {r : ℕ} (K : ℕ) (w : ℝ → ℂ) (C D : ℝ) (j n : ℤ) :
    completedPoissonRow (r := r) K w C D (-j) n =
      conj (completedPoissonRow (r := r) K (fun x => conj (w x)) C D j (-n)) := by
  simp only [completedPoissonRow,map_sum,map_mul,bfiPoissonWeight_neg,completeKloosterman_conj]
  apply sum_congr rfl
  intro c _
  have h : completeKloosterman c.val (((-j:ℤ):ZMod c.val)*(r:ZMod c.val)⁻¹) n =
      completeKloosterman c.val ((j:ZMod c.val)*(r:ZMod c.val)⁻¹) (-n) := by
    simpa only [H1AWu.completionKloosterman,completeKloosterman_eq_sum_units,Int.cast_neg,neg_mul,neg_neg] using
      H1AWu.completionKloosterman_neg_neg c.val ((j:ZMod c.val)*(r:ZMod c.val)⁻¹) (-(n:ZMod c.val))
  rw [h,show conj (conj (w ((c.val:ℝ)/C))) = w ((c.val:ℝ)/C) from star_star _]
end
end H1.ShortC2
end

noncomputable section
open Finset Filter Real H1.ShortC2 H1Spectrum H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical BigOperators FourierTransform SchwartzMap ComplexConjugate ContDiff
namespace SmallSign197
def visibleRow (w:ℝ→ℝ) (C D:ℝ) (K:ℕ) (p:ℤ×ℕ) (s:ℤ) : ℂ :=
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  ∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i

theorem row_eq (w:ℝ→ℝ) (C D:ℝ) (K:ℕ) (p:ℤ×ℕ) (s:ℤ) :
    visibleRow w C D K p s = completedPoissonRow (r:=p.2) K (fun x=>(w x:ℂ)) C D s p.1 := by
  classical
  have hf (v:ℝ) : (𝓕 dyadicCutoffSchwartz) v = (𝓕 (fun x:ℝ=>(dyadicBump x:ℂ))) v := by
    rw [SchwartzMap.fourier_coe] <;> rfl
  unfold visibleRow completedPoissonRow
  dsimp only
  rw [H1Transfer.bfiSection8_sum_coprime_moduli]
  apply sum_congr rfl
  intro c _
  have hc : c.val≠0 := c.property.1.ne'
  simp only [dif_neg hc,bfiPoissonWeight,completeKloosterman,reciprocalPhase,hf] <;> rfl

theorem physical_reflect :
  ∀ (w:ℝ→ℝ)(C D:ℝ)(K:ℕ),
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  let f(p:ℤ×ℕ)(s:ℤ):ℂ:=∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i;
  ∀ (z:ℕ)(m s:ℤ),f (m,z) (-s)=conj (f (-m,z) s) := by
  classical
  intro w C D K bump k f z n s
  change visibleRow w C D K (n,z) (-s)=conj (visibleRow w C D K (-n,z) s)
  simp only [row_eq]
  let wC (u:ℝ):ℂ:=w u
  exact (completedPoissonRow_neg K wC C D s n).trans (congrArg
    (fun g=>conj (completedPoissonRow (r:=z) K g C D s (-n))) (funext (fun u=>Complex.conj_ofReal (w u))))
end SmallSign197
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := SmallSign197.physical_reflect

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
