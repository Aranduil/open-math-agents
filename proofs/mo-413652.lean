import OMAStatements.S_mo_413652
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_413652 Set Filter Topology ContDiff MeasureTheory

namespace OMA.P_mo_413652

private theorem primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ s, HasDerivAt f (g s) s := by
  let f (s : ℝ) := ∫ x in (0:ℝ)..s, g x
  have h (s : ℝ) : HasDerivAt f (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 s)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  refine ⟨f,contDiff_infty_iff_deriv.mpr ⟨fun s => (h s).differentiableAt,?_⟩,h⟩
  rwa [show deriv f = g from funext fun s => (h s).deriv]

variable {f B C : ℝ → ℝ}

private theorem velocity (hb : ∀ s, HasDerivAt B (f s) s)
    (hc : ∀ s, HasDerivAt C (2*s*f s) s)
    (a b : ℝ → ℝ) (x u v : ℝ) (ha : HasDerivAt a u x) (hd : HasDerivAt b v x) :
    HasDerivAt (fun y => surface B C (a y) (b y)) (speed f (a x) (b x) u v) x := by
  have h₂ := (ha.mul hd).sub ((hb (a x)).comp x ha)
  have h₃ := ((ha.pow 2).mul hd).sub ((hc (a x)).comp x ha)
  have h := hd.prodMk (h₂.prodMk h₃)
  convert h using 1
  · rfl
  · simp [speed]
    constructor <;> ring

private theorem straight (hb : ∀ s, HasDerivAt B (f s) s)
    (hc : ∀ s, HasDerivAt C (2*s*f s) s)
    (a b : ℝ → ℝ) (P V : OMA.S_mo_413652.Point) (x : ℝ) (hr : f (a x) < b x)
    (hl : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧
      surface B C (a y) (b y) = P + y • V) : deriv a x = 0 := by
  have hv : ∀ᶠ y in 𝓝 x, speed f (a y) (b y) (deriv a y) (deriv b y) = V := by
    filter_upwards [eventually_eventually_nhds.mpr hl] with y hy
    have d := velocity hb hc a b y _ _ hy.self_of_nhds.1.hasDerivAt
      hy.self_of_nhds.2.1.hasDerivAt
    have dl : HasDerivAt (fun z : ℝ => P + z • V) V y := by
      simpa using ((hasDerivAt_id' y).smul_const V).const_add P
    exact d.unique (dl.congr_of_eventuallyEq (hy.mono fun _ h => h.2.2))
  have hn : (fun y => normal (a y) V) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hv] with y hy
    rw [← hy]
    simp [normal,speed]
    ring
  have da := hl.self_of_nhds.1.hasDerivAt
  have dn := (((da.pow 2).mul_const V.1).sub ((da.const_mul 2).mul_const V.2.1)).add_const V.2.2
  have eq := dn.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hn)
  rw [← hv.self_of_nhds] at eq
  simp [speed] at eq
  have ez : (deriv a x)^2 * (b x - f (a x)) = 0 := by linarith
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ez).resolve_right (sub_ne_zero.mpr hr.ne'))

private theorem forced (hb : ∀ s, HasDerivAt B (f s) s)
    (hc : ∀ s, HasDerivAt C (2*s*f s) s)
    (s : ℝ) (r d : ℝ → ℝ) (h : envelope B C s r d) : r =ᶠ[𝓝 s] f := by
  filter_upwards [h] with y hy
  have e := (velocity hb hc (fun z => z) r y 1 (d y) (hasDerivAt_id' y) hy.1).unique hy.2
  have e₂ := congrArg (fun z => z.2.1) e
  simp [speed,dir] at e₂
  linarith

end OMA.P_mo_413652

open OMA.P_mo_413652

theorem OMA.solution : type_of% @OMA.S_mo_413652.main := by
  intro K hK hd
  obtain ⟨g,hs,hg,_⟩ := hK.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hz (s : ℝ) : g s = 0 ↔ s ∈ K := by
    have h := Set.ext_iff.mp hs s
    simpa [Function.mem_support] using not_congr h
  obtain ⟨f,hf,h⟩ := primitive hg
  obtain ⟨B,hB,hb⟩ := primitive hf
  obtain ⟨C,hC,hc⟩ := primitive (g := fun s => 2*s*f s)
    ((contDiff_const.mul contDiff_id).mul hf)
  refine ⟨f,B,C,hf,hB,hC,fun s => ⟨(hb s).deriv,(hc s).deriv,by rw [(h s).deriv,hz]⟩,
    velocity hb hc,?_,straight hb hc,fun s => ⟨?_,?_,forced hb hc s,?_⟩⟩
  · intro s t u v hr
    constructor
    · simp [normal,speed]
      ring
    · constructor
      · intro hv
        have e₁ : v = 0 := congrArg Prod.fst hv
        subst v
        have e₂ := congrArg (fun z => z.2.1) hv
        simp [speed,sub_ne_zero.mpr hr.ne'] at e₂
        exact ⟨e₂,rfl⟩
      · rintro ⟨rfl,rfl⟩
        simp [speed]
  · rintro ⟨c,hc⟩
    have eq : (fun y => y) =ᶠ[𝓝 s] fun _ => c := by simpa [Filter.EventuallyEq,dir] using hc
    exact one_ne_zero ((hasDerivAt_id' s).unique ((hasDerivAt_const s c).congr_of_eventuallyEq eq))
  · rintro ⟨P,hP⟩
    have env : envelope B C s (fun _ => P.1) (fun _ => 0) := by
      filter_upwards [eventually_eventually_nhds.mpr hP] with y hy
      refine ⟨hasDerivAt_const _ _,?_⟩
      rw [zero_smul]
      exact (hasDerivAt_const y P).congr_of_eventuallyEq hy
    have eq := (forced hb hc s _ _ env).deriv
    have he : ∀ᶠ y in 𝓝 s, y ∈ K := by
      filter_upwards [eq] with y hy
      apply (hz y).mp
      simpa [(h y).deriv] using hy.symm
    obtain ⟨U,hU,ho,hs⟩ := mem_nhds_iff.mp he
    obtain ⟨y,hy,hUy⟩ := hd.exists_mem_open ho ⟨s,hs⟩
    exact hy (hU hUy)
  · constructor
    · rintro ⟨r,d,env,ne⟩ hk
      have eq := (forced hb hc s r d env).deriv_eq
      rw [env.self_of_nhds.1.deriv,(h s).deriv,(hz s).mpr hk] at eq
      exact ne eq
    · intro hk
      refine ⟨f,g,?_,mt (hz s).mp hk⟩
      filter_upwards with y
      refine ⟨h y,?_⟩
      have hv := velocity hb hc (fun x => x) f y 1 _ (hasDerivAt_id' y) (h y)
      convert hv using 1
      simp [dir,speed,mul_comm]
