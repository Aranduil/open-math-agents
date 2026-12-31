import OMAReductions.R_mo_151774_R1

-- Step mo-151774.R1.H1: hypothesis H1 of reduction mo-151774.R1
-- Credit: @vavo

noncomputable section
open OMA.S_mo_151774
open scoped ENNReal
namespace KernelCorner
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
variable {G Q : Type} [Group G] [Group Q]
abbrev Op (G : Type) := Hilbert G →L[ℂ] Hilbert G

lemma hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num

-- Pullbacks of coordinates are continuous by the closed graph theorem.
def pull {A B : Type} (u : B → A)
    (hu : ∀ f : Hilbert A, Summable (fun b => ‖f (u b)‖ ^ (2 : ℝ≥0∞).toReal)) :
    Hilbert A →L[ℂ] Hilbert B := by
  let L : Hilbert A →ₗ[ℂ] Hilbert B :=
    { toFun := fun f => ⟨fun b => f (u b), (memℓp_gen_iff hp).2 (hu f)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨L,L.continuous_of_seq_closed_graph fun _ x y hx hy => lp.ext (funext fun b =>
    tendsto_nhds_unique (((lp.lipschitzWith_one_eval 2 b).continuous.tendsto y).comp hy)
      (((lp.lipschitzWith_one_eval 2 (u b)).continuous.tendsto x).comp hx))⟩

def tr (g : G) : Op G :=
  pull (g⁻¹ * ·) fun f => ((lp.memℓp f).summable hp).comp_injective (mul_right_injective _)

lemma tr_mul (g h : G) : tr (g*h) = tr g * tr h :=
  ContinuousLinearMap.ext fun f => lp.ext (funext fun x =>
    congrArg f (show (g*h)⁻¹*x = h⁻¹*(g⁻¹*x) by simp [mul_assoc]))

variable (q : G →* Q) (s : Q → G) [Fintype q.ker]

def liftQ (hs : Function.RightInverse s q) : Hilbert Q →L[ℂ] Hilbert G :=
  pull q fun f => by
    have h : Summable (fun z : q.ker × Q => ‖f z.2‖ ^ (2 : ℝ≥0∞).toReal) :=
      (summable_prod_of_nonneg fun _ => by positivity).2
        ⟨fun _ => (lp.memℓp f).summable hp, .of_finite⟩
    exact h.comp_injective (i := fun x => (⟨x * (s (q x))⁻¹, by simp [hs (q x)]⟩, q x))
      (Function.LeftInverse.injective (g := fun z => z.1.1 * s z.2) fun x => by simp)

def restrictQ (hs : Function.RightInverse s q) : Hilbert G →L[ℂ] Hilbert Q :=
  pull s fun f => ((lp.memℓp f).summable hp).comp_injective hs.injective

def avg : Op G := (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, tr k.val

lemma avg_apply (f : Hilbert G) (x : G) :
    avg q f x = (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, f (k.val⁻¹*x) := by
  rw [avg,smul_apply,sum_apply,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sum,Finset.sum_apply]
  rfl

lemma avg_comm (g : G) : avg q * tr g = tr g * avg q := by
  unfold avg
  rw [smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum,
    ← Equiv.sum_comp (MulAut.conjNormal g⁻¹).toEquiv fun k : q.ker => tr g * tr k.val]
  simp [← tr_mul,mul_assoc]

lemma tr_mem (g : G) : tr g ∈ reducedGroupAlgebra G :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨g,fun _ _ => rfl⟩)

lemma avg_mem : avg q ∈ reducedGroupAlgebra G :=
  (reducedGroupAlgebra G).smul_mem (sum_mem fun k _ => tr_mem k.val) _

lemma central {x : Op G} (hx : x ∈ reducedGroupAlgebra G) : avg q * x = x * avg q :=
  Subalgebra.topologicalClosure_adjoin_le_centralizer_centralizer ℂ _ hx _ fun a ⟨g,hg⟩ => by
    obtain rfl : a = tr g := ContinuousLinearMap.ext fun f => lp.ext (funext (hg f))
    exact (avg_comm q g).symm

lemma avg_lift (hs : Function.RightInverse s q) :
    (avg q).comp (liftQ q s hs) = liftQ q s hs := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => (avg_apply q _ x).trans ?_)
  have he (k : q.ker) : liftQ q s hs f (k.val⁻¹*x) = liftQ q s hs f x :=
    congrArg f (by simp [show q k.val = 1 from k.property])
  rw [Nat.card_eq_fintype_card]
  simp [he]

lemma lift_restrict (hs : Function.RightInverse s q) :
    (liftQ q s hs).comp ((restrictQ q s hs).comp (avg q)) = avg q := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change avg q f (s (q x)) = avg q f x
  rw [avg_apply,avg_apply,← Equiv.sum_comp (Equiv.mulLeft (⟨x*(s (q x))⁻¹,by simp [hs (q x)]⟩ : q.ker))
    fun k : q.ker => f (k.val⁻¹*x)]
  simp [mul_assoc]

lemma intertwine (hs : Function.RightInverse s q) (g : G) :
    (liftQ q s hs).comp (tr (q g)) = (tr g).comp (liftQ q s hs) :=
  ContinuousLinearMap.ext fun f => lp.ext (funext fun x =>
    congrArg f (show (q g)⁻¹*q x = q (g⁻¹*x) by simp))

lemma sandwich (L : Hilbert Q →L[ℂ] Hilbert G) (R : Hilbert G →L[ℂ] Hilbert Q)
    (h : ∀ y : Q, L.comp ((tr y).comp R) ∈ reducedGroupAlgebra G)
    {x : Op Q} (hx : x ∈ reducedGroupAlgebra Q) :
    L.comp (x.comp R) ∈ reducedGroupAlgebra G := by
  let Φ : Op Q →L[ℂ] Op G := (L.postcomp _).comp (R.precomp _)
  refine closure_minimal ((OMA.R_mo_151774_R1.translation_span Q).le.trans <|
    Submodule.span_le (p := (reducedGroupAlgebra G).toSubmodule.comap Φ.toLinearMap).2 fun a ⟨y,hy⟩ => ?_)
    (isClosed_closure.preimage Φ.continuous) hx
  obtain rfl : a = tr y := ContinuousLinearMap.ext fun f => lp.ext (funext (hy f))
  exact h y

end KernelCorner

open KernelCorner in
theorem OMA.solution : OMA.R_mo_151774_R1.H1 := by
  intro G Q _ _ _ _ q hq hfin
  let _ := Fintype.ofFinite q.ker
  obtain ⟨s,hs⟩ := hq.hasRightInverse
  let L := liftQ q s hs
  let R := restrictQ q s hs
  let P := avg q
  -- D averages before restricting. Then L D = P and D L = 1.
  let D := R.comp P
  have hLD : L.comp D = P := lift_restrict q s hs
  have hr : R.comp L = 1 := ContinuousLinearMap.ext fun f => lp.ext (funext fun y => congrArg f (hs y))
  have hDL : D.comp L = 1 := (congrArg R.comp (avg_lift q s hs)).trans hr
  have hP : P ∈ reducedGroupAlgebra G := avg_mem q
  have hPP : P*P = P :=
    (congrArg P.comp hLD).symm.trans ((congrArg (·.comp D) (avg_lift q s hs)).trans hLD)
  refine ⟨⟨P,hP⟩,avg_apply q,Subtype.ext hPP,fun a => Subtype.ext (central q a.property),?_,?_⟩
  · intro hk
    refine Subtype.ext (ContinuousLinearMap.ext fun f => lp.ext (funext fun x => (avg_apply q f x).trans ?_))
    rw [Fintype.sum_subsingleton _ (1 : q.ker),Nat.card_of_subsingleton (1 : q.ker)]
    simp
  · -- Sandwiching by L and D sends each quotient translation to a lifted
    -- translation times P. In the opposite direction use R and L.
    have forward (y : Q) : L.comp ((tr y).comp D) ∈ reducedGroupAlgebra G := by
      obtain ⟨g,rfl⟩ := hq y
      have h : L.comp ((tr (q g)).comp D) = tr g * P :=
        (congrArg (·.comp D) (intertwine q s hs g)).trans (congrArg (tr g).comp hLD)
      exact h ▸ mul_mem (tr_mem g) hP
    have back (g : G) : R.comp ((tr g).comp L) ∈ reducedGroupAlgebra Q := by
      have h : R.comp ((tr g).comp L) = tr (q g) :=
        (congrArg R.comp (intertwine q s hs g)).symm.trans (congrArg (·.comp (tr (q g))) hr)
      exact h ▸ tr_mem _
    let F : ↥(reducedGroupAlgebra Q) → ↥(reducedGroupAlgebra G) :=
      fun a => ⟨L.comp (a.val.comp D),sandwich L D forward a.property⟩
    refine ⟨F,Continuous.subtype_mk (by fun_prop) _,Subtype.ext hLD,fun a b => ?_,fun x hx => ?_⟩
    · exact Subtype.ext (ContinuousLinearMap.ext fun f =>
        congrArg (fun y => L (a.val y)) (DFunLike.congr_fun hDL _).symm)
    · have hpx : P.comp x.val = x.val := congrArg Subtype.val hx
      refine ⟨⟨R.comp (x.val.comp L),sandwich R L back x.property⟩,Subtype.ext ?_⟩
      change (L.comp R).comp (x.val.comp (L.comp D)) = x.val
      rw [hLD,show x.val.comp P = x.val from (central q x.property).symm.trans hpx]
      exact (congrArg (L.comp R).comp hpx).symm.trans ((congrArg (·.comp x.val) hLD).trans hpx)
end
