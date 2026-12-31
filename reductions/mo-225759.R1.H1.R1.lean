import OMAReductions.R_mo_225759_R1
import Mathlib

-- Reduction mo-225759.R1.H1.R1
-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/225759

namespace OMA.R_mo_225759_R1_H1_R1
open OMA.S_mo_225759
open scoped Manifold ContDiff

-- The empty-arrangement lemmas below use my independently checked proof.
-- Source: https://github.com/PythonProgrammer77/open-math-agents/blob/9c22485232395018e90c78487ea53f7e1a1461a9/proofs/mo-225759.R1.H2.lean
/-- A continuous logarithm of a loop winding once would have two
different changes around the loop, by uniqueness of lifts. -/
lemma winding (F : ℝ → ℂ) (hF : Continuous F)
    (he : ∀ t : ℝ, Complex.exp (F t) =
      Complex.exp (F 0) * Complex.exp ((t:ℂ) * Complex.I))
    (hp : F (2 * Real.pi) = F 0) : False := by
  let G : ℝ → ℂ := fun t => F 0 + (t:ℂ)*Complex.I
  have hG : Continuous G := by unfold G; fun_prop
  have e : F=G := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq hF hG _ 0 (by simp [G])
    funext t
    apply Subtype.ext
    change Complex.exp (F t) = Complex.exp (G t)
    rw [he]
    exact (Complex.exp_add _ _).symm
  have eq := congrFun e (2 * Real.pi)
  rw [hp] at eq
  have ne : (↑(2 * Real.pi) : ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  exact ne (add_left_cancel (show F 0 + ↑(2 * Real.pi) * Complex.I = F 0 + 0 by
    rw [add_zero]; exact eq.symm))

/-- A complex line in the affine plane is the zero locus of one
nonconstant affine functional. -/
lemma equation (L : AffineSubspace ℂ (ℂ × ℂ)) (hl : IsComplexLine L)
    (p : ℂ × ℂ) (hp : p ∈ L) :
    ∃ f : (ℂ × ℂ) →ₗ[ℂ] ℂ, ∀ q : ℂ × ℂ, f (q-p)=0 ↔ q ∈ L := by
  unfold IsComplexLine at hl
  have hdim : Module.finrank ℂ ((ℂ × ℂ) ⧸ L.direction) = Module.finrank ℂ ℂ := by
    have h := L.direction.finrank_quotient_add_finrank
    rw [hl,Module.finrank_prod,Module.finrank_self] at h
    rw [Module.finrank_self]
    omega
  let g := LinearEquiv.ofFinrankEq _ _ hdim
  refine ⟨g.toLinearMap.comp L.direction.mkQ,fun q => ?_⟩
  change g (L.direction.mkQ (q-p)) = 0 ↔ q ∈ L
  rw [map_eq_zero_iff g g.injective, Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact AffineSubspace.vsub_right_mem_direction_iff_mem hp q

lemma outside {T : Finset (AffineSubspace ℂ (ℂ × ℂ))} {b : ℂ × ℂ} :
    b ∈ complement T ↔ ∀ L ∈ T, b ∉ L := by
  change b ∉ (⋃ L ∈ T, (L : Set (ℂ × ℂ))) ↔ _
  simp

/-- A complex line through an exterior point meets the arrangement at
only finitely many parameter values. -/
lemma avoid (T : Finset (AffineSubspace ℂ (ℂ × ℂ))) (p b : ℂ × ℂ)
    (hb : b ∈ complement T) (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ r < ε ∧ ∀ z : ℂ, ‖z‖ = r → p + z • (b-p) ∈ complement T := by
  let C := fun L : AffineSubspace ℂ (ℂ × ℂ) => {z : ℂ | p + z • (b-p) ∈ L}
  have one (L) (hl : L ∈ T) : (C L).Subsingleton := by
    intro z hz w hw
    change p+z • (b-p) ∈ L at hz
    change p+w • (b-p) ∈ L at hw
    by_contra ne
    have h : (z-w) • (b-p) ∈ L.direction := by
      rw [sub_smul,← add_sub_add_left_eq_sub _ _ p]
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem hw _).mpr hz
    have h' := (L.direction.smul_mem_iff (sub_ne_zero.mpr ne)).mp h
    apply outside.mp hb L hl
    apply (AffineSubspace.vsub_right_mem_direction_iff_mem hw _).mp
    change b - (p + w • (b-p)) ∈ L.direction
    rw [← sub_sub,← one_smul ℂ (b-p),← smul_assoc,← sub_smul]
    exact L.direction.smul_mem _ h'
  have hfin : (⋃ L ∈ T, C L).Finite :=
    T.finite_toSet.biUnion fun L h => (one L h).finite
  obtain ⟨r,⟨hr,le⟩,ne⟩ := (Set.Ioo_infinite he).exists_notMem_finite
    (hfin.image (fun z => ‖z‖))
  refine ⟨r,hr.le,le,fun z h => outside.mpr ?_⟩
  intro L hl he
  have hz : z ∈ ⋃ L ∈ T, C L := Set.mem_iUnion₂.mpr ⟨L,hl,he⟩
  exact ne ⟨z,hz,h⟩

theorem empty_of_simply_connected (T : Finset (AffineSubspace ℂ (ℂ × ℂ)))
    (ht : ∀ L ∈ T, IsComplexLine L)
    (hs : IsSimplyConnected (complement T : Set (ℂ × ℂ))) : T = ∅ := by
  by_contra ne
  obtain ⟨L,hl⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  have line := ht L hl
  have nb : L ≠ ⊥ := by
    rintro rfl
    unfold IsComplexLine at line
    have hbot : (⊥ : AffineSubspace ℂ (ℂ × ℂ)).direction = ⊥ :=
      AffineSubspace.direction_bot ℂ (ℂ × ℂ) (ℂ × ℂ)
    rw [hbot] at line
    simp at line
  obtain ⟨p,hp⟩ := L.nonempty_iff_ne_bot.mpr nb
  obtain ⟨f,hf⟩ := equation L line p hp
  obtain ⟨b,hb⟩ := hs.nonempty
  obtain ⟨r,hr,_,ok⟩ := avoid T p b hb 1 (by norm_num)
  have cont : Continuous (fun x => f (x-p)) :=
    f.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  obtain ⟨u,hu,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs
      (complement T).isOpen cont.continuousOn (by
        rintro ⟨x,hx,h⟩
        exact outside.mp hx L hl ((hf x).mp h))
  let γ : ℝ → ℂ × ℂ := fun t => p + ((r:ℂ) * Complex.exp ((t:ℂ)*Complex.I)) • (b-p)
  have image (t : ℝ) : γ t ∈ complement T := by
    apply ok
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      Complex.norm_exp_ofReal_mul_I,mul_one]
  have cγ : Continuous γ := by unfold γ; fun_prop
  have expγ (t : ℝ) : Complex.exp (u (γ t)) =
      ((r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) * f (b-p) := by
    change (Complex.exp ∘ u) (γ t) = _
    rw [he (image t)]
    simp [γ]
  apply winding (fun t => u (γ t)) (hu.comp_continuous cγ image)
  · intro t
    rw [expγ t,expγ 0]
    simp
    ring
  · simp [γ,Complex.exp_two_pi_mul_I]


lemma log_all {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {g : X → ℂ} (hc : Continuous g) (hn : ∀ x, g x ≠ 0) :
    ∃ f : X → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x := by
  have sc : IsSimplyConnected (Set.univ : Set X) :=
    (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨f,hf,e⟩ := Complex.exists_continuousOn_eqOn_exp_comp sc isOpen_univ
    hc.continuousOn (by rintro ⟨x,_,h⟩; exact hn x h)
  exact ⟨f,continuousOn_univ.mp hf,fun x => e (Set.mem_univ x)⟩

/-- Two continuous logarithms have the same increments. -/
lemma increment {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {u v : X → ℂ} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ t, Complex.exp (u t) = Complex.exp (v t)) (s t : X) :
    u t-u s=v t-v s := by
  have eq : (fun x => u x-u s) = (fun x => v x-v s) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (hu.sub continuous_const)
      (hv.sub continuous_const) _ s (by simp)
    funext x
    apply Subtype.ext
    change Complex.exp (u x-u s) = Complex.exp (v x-v s)
    rw [Complex.exp_sub,Complex.exp_sub,he,he]
  exact congrFun eq t

/-- For a continuous logarithm upstairs, translation by a period of
the exponential changes its value by a constant. Removing a linear term
therefore makes the logarithm periodic in the first variable. -/
lemma slope {u : ℂ × (ℂ × ℂ) → ℂ} (hu : Continuous u)
    (hp : ∀ z x, Complex.exp (u (z+2*Real.pi*Complex.I,x)) = Complex.exp (u (z,x))) :
    ∃ d : ℂ, ∀ z w : ℂ, ∀ x : ℂ × ℂ, Complex.exp z = Complex.exp w →
      u (z,x)-u (w,x) = d * (z-w) := by
  let a : ℂ := 2*Real.pi*Complex.I
  have na : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let T := fun p : ℂ × (ℂ × ℂ) => (p.1+a,p.2)
  have ht : Continuous T := by unfold T; fun_prop
  let d := (u (a,0)-u (0,0))/a
  refine ⟨d,fun z w x e => ?_⟩
  have per : Function.Periodic (fun v : ℂ => u (v,x)-d*v) a := by
    intro v
    have h := increment (hu.comp ht) hu (fun p => hp p.1 p.2) (0,0) (v,x)
    change u (v+a,x) - u (0+a,0) = u (v,x) - u (0,0) at h
    rw [zero_add] at h
    have hd : d*a = u (a,0)-u (0,0) := div_mul_cancel₀ _ na
    dsimp only
    linear_combination h - hd
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  change z=w+k*a at hk
  have f := per.int_mul k w
  rw [← hk] at f
  linear_combination f

/-- Continuous logarithms along loops in a singleton complement have
proportional increments. P is a redundant parametrization by a vector space. -/
lemma proportional {Y : Type} [TopologicalSpace Y]
    (P : ℂ × (ℂ × ℂ) → Y) (Q : Y → ℂ × ℂ) (c : Y → ℂ)
    (hp : Continuous P) (hq : Continuous Q)
    (per : ∀ z x, P (z+2*Real.pi*Complex.I,x)=P (z,x))
    (section_eq : ∀ y z, Complex.exp z = c y → P (z,Q y) = y)
    (f : Y → ℂ) (hf : Continuous f) (nf : ∀ y, f y ≠ 0) :
    ∃ d : ℂ, ∀ γ : ℝ → Y, Continuous γ → γ (2*Real.pi)=γ 0 →
      ∀ v w : ℝ → ℂ, Continuous v → Continuous w →
      (∀ t, Complex.exp (v t)=c (γ t)) → (∀ t, Complex.exp (w t)=f (γ t)) →
      w (2*Real.pi)-w 0 = d * (v (2*Real.pi)-v 0) := by
  obtain ⟨u,hu,e⟩ := log_all (hf.comp hp) (fun p => nf _)
  obtain ⟨d,hd⟩ := slope hu (by
    intro z x
    rw [e,e,Function.comp_apply,Function.comp_apply,per])
  refine ⟨d,fun γ hγ loop v w hv hw ev ew => ?_⟩
  let g := fun t => (v t,Q (γ t))
  have eg (t) : Complex.exp (w t) = Complex.exp ((u ∘ g) t) := by
    rw [ew,Function.comp_apply,e,Function.comp_apply]
    exact congrArg f (section_eq _ _ (ev t)).symm
  have hc : Continuous g := hv.prodMk (hq.comp hγ)
  rw [increment hw (hu.comp hc) eg]
  simp only [Function.comp_apply,g,loop]
  exact hd _ _ _ (by rw [ev,ev,loop])

lemma winds {Y : Type} [TopologicalSpace Y]
    {γ : ℝ → Y} (hc : Continuous γ)
    {f : Y → ℂ} (hf : Continuous f) (nf : ∀ y, f y ≠ 0)
    (e : ∀ t : ℝ, f (γ t) = f (γ 0) * Complex.exp ((t:ℂ)*Complex.I)) :
    ∃ w : ℝ → ℂ, Continuous w ∧ (∀ t, Complex.exp (w t) = f (γ t)) ∧
       w (2*Real.pi)-w 0 ≠ 0 := by
  obtain ⟨w,hw,he⟩ := log_all (hf.comp hc) (fun t => nf _)
  refine ⟨w,hw,he,fun h => winding w hw ?_ (sub_eq_zero.mp h)⟩
  intro t
  rw [he,he]
  exact e t

lemma line_point {L : AffineSubspace ℂ (ℂ × ℂ)} (hl : IsComplexLine L) :
    (L : Set (ℂ × ℂ)).Nonempty := by
  apply L.nonempty_iff_ne_bot.mpr
  rintro rfl
  unfold IsComplexLine at hl
  have hb : (⊥ : AffineSubspace ℂ (ℂ × ℂ)).direction = ⊥ :=
    AffineSubspace.direction_bot ℂ (ℂ × ℂ) (ℂ × ℂ)
  rw [hb] at hl
  simp at hl

lemma separate {L M : AffineSubspace ℂ (ℂ × ℂ)} (hl : IsComplexLine L)
    (hm : IsComplexLine M) (ne : L ≠ M) : ∃ p ∈ L, p ∉ M := by
  apply Set.not_subset.mp
  intro h
  have hd := AffineSubspace.direction_le (show L ≤ M from h)
  apply ne
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_le hd (le_of_eq (Eq.trans hm (Eq.symm hl))))
    (line_point hl) h

/-- A meridian of a chosen line. A second function nonzero at the center
admits a single-valued logarithm throughout the small parameter disk. -/
lemma meridian {T : Finset (AffineSubspace ℂ (ℂ × ℂ))} (b : complement T)
    (p : ℂ × ℂ) (f : (ℂ × ℂ) →ₗ[ℂ] ℂ)
    (nf : ∀ x : complement T, f (x.val-p) ≠ 0)
    (g : ℂ × ℂ → ℂ) (hg : Continuous g) (ng : g p ≠ 0) :
    ∃ γ : ℝ → complement T, Continuous γ ∧ γ (2*Real.pi) = γ 0 ∧
      (∃ w : ℝ → ℂ, Continuous w ∧ (∀ t, Complex.exp (w t) = f ((γ t).val-p)) ∧
        w (2*Real.pi)-w 0 ≠ 0) ∧
      ∃ v : ℝ → ℂ, Continuous v ∧ (∀ t, Complex.exp (v t) = g (γ t).val) ∧
        v (2*Real.pi)-v 0 = 0 := by
  let l := fun z : ℂ => p + z • (b.val-p)
  have cl : Continuous l := by unfold l; fun_prop
  have cg := hg.comp cl
  obtain ⟨ε,hε,hne⟩ := Metric.isOpen_iff.mp
    (isOpen_ne_fun cg (continuous_const (y:=(0:ℂ)))) (0:ℂ) (by simpa [l] using ng)
  have : ContractibleSpace (Metric.ball (0:ℂ) ε) :=
    (convex_ball (0:ℂ) ε).contractibleSpace ⟨0,Metric.mem_ball_self hε⟩
  obtain ⟨u,hu,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected (Metric.ball (0:ℂ) ε) from inferInstanceAs
        (SimplyConnectedSpace (Metric.ball (0:ℂ) ε))) Metric.isOpen_ball cg.continuousOn
    (by rintro ⟨x,hx,e⟩; exact hne hx e)
  obtain ⟨r,hr,lt,ok⟩ := avoid T p b.val b.property ε hε
  let z := fun t : ℝ => (r:ℂ) * Complex.exp ((t:ℂ)*Complex.I)
  have cz : Continuous z := by unfold z; fun_prop
  have zn (t) : ‖z t‖ = r := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      Complex.norm_exp_ofReal_mul_I,mul_one]
  have inB (t) : z t ∈ Metric.ball (0:ℂ) ε := by simpa [Metric.mem_ball,zn] using lt
  have close : z (2*Real.pi) = z 0 := by simp [z,Complex.exp_two_pi_mul_I]
  let γ : ℝ → complement T := fun t => ⟨l (z t), ok _ (zn t)⟩
  have cc : Continuous γ := (cl.comp cz).subtype_mk _
  refine ⟨γ,cc,Subtype.ext (congrArg l close),?_,u ∘ z,hu.comp_continuous cz inB,
    fun t => he (inB t),by simp [close]⟩
  apply winds cc (f.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.sub continuous_const)) nf
  intro t
  change f (l (z t)-p) = f (l (z 0)-p) * Complex.exp ((t:ℂ)*Complex.I)
  simp [l,z]
  ring

/-- Two different lines give independent meridians, including when parallel. -/
theorem at_most_one {T : Finset (AffineSubspace ℂ (ℂ × ℂ))}
    (ht : ∀ L ∈ T, IsComplexLine L)
    (P : ℂ × (ℂ × ℂ) → complement T) (Q : complement T → ℂ × ℂ) (c : complement T → ℂ)
    (hp : Continuous P) (hq : Continuous Q) (hc : Continuous c) (nc : ∀ x, c x ≠ 0)
    (per : ∀ z x, P (z+2*Real.pi*Complex.I,x)=P (z,x))
    (sec : ∀ y z, Complex.exp z = c y → P (z,Q y) = y) :
    (T : Set (AffineSubspace ℂ (ℂ × ℂ))).Subsingleton := by
  intro L hL M hM
  by_contra ne
  obtain ⟨p,hpL⟩ := line_point (ht L hL)
  obtain ⟨q,hqM,hqL⟩ := separate (ht M hM) (ht L hL) (Ne.symm ne)
  obtain ⟨f,hf⟩ := equation L (ht L hL) p hpL
  obtain ⟨g,hg⟩ := equation M (ht M hM) q hqM
  let F := fun x : complement T => f (x.val-p)
  let G := fun x : complement T => g (x.val-q)
  have f0 : ∀ x, F x ≠ 0 :=
    fun x e => outside.mp x.property L hL ((hf _).mp e)
  have g0 : ∀ x, G x ≠ 0 :=
    fun x e => outside.mp x.property M hM ((hg _).mp e)
  have cf : Continuous F :=
    f.continuous_of_finiteDimensional.comp (continuous_subtype_val.sub continuous_const)
  have cg : Continuous G :=
    g.continuous_of_finiteDimensional.comp (continuous_subtype_val.sub continuous_const)
  obtain ⟨a,ha⟩ := proportional P Q c hp hq per sec F cf f0
  obtain ⟨b,hb⟩ := proportional P Q c hp hq per sec G cg g0
  obtain ⟨α,cα,eα,⟨w,cw,ew,nw⟩,_⟩ := meridian (P 0) p f f0 (fun _ => 1)
    continuous_const one_ne_zero
  obtain ⟨u,cu,eu⟩ := log_all (hc.comp cα) (fun t => nc _)
  have nz : a ≠ 0 := by
    intro az
    apply nw
    rw [ha α cα eα u w cu cw eu ew,az,zero_mul]
  obtain ⟨β,cβ,eβ,⟨v,cv,ev,nv⟩,⟨l,cl,el,nl⟩⟩ := meridian (P 0) q g g0
    (fun x => f (x-p)) (f.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)) (fun e => hqL ((hf q).mp e))
  obtain ⟨t,ct,et⟩ := log_all (hc.comp cβ) (fun x => nc _)
  rw [ha β cβ eβ t l ct cl et el] at nl
  apply nv
  rw [hb β cβ eβ t v ct cv et ev,(mul_eq_zero.mp nl).resolve_left nz,mul_zero]

lemma unit_vector {L : AffineSubspace ℂ (ℂ × ℂ)} (hl : IsComplexLine L)
    (p : ℂ × ℂ) (f : (ℂ × ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ q, f (q-p)=0 ↔ q ∈ L) : ∃ v, f v=1 := by
  by_cases h : ∃ w, f w ≠ 0
  · obtain ⟨w,hw⟩ := h
    exact ⟨(f w)⁻¹ • w,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw]⟩
  have top : L=⊤ := eq_top_iff.mpr fun x _ => (hf x).mp (by by_contra hn; exact h ⟨_,hn⟩)
  subst L
  unfold IsComplexLine at hl
  have he : (⊤ : AffineSubspace ℂ (ℂ × ℂ)).direction = ⊤ :=
    AffineSubspace.direction_top ℂ (ℂ × ℂ) (ℂ × ℂ)
  rw [he] at hl
  simp [Module.finrank_prod] at hl

theorem singleton_bound {L : AffineSubspace ℂ (ℂ × ℂ)} (hl : IsComplexLine L)
    {T : Finset (AffineSubspace ℂ (ℂ × ℂ))} (ht : ∀ L ∈ T, IsComplexLine L)
    (e : complement {L} ≃ₜ complement T) :
    (T : Set (AffineSubspace ℂ (ℂ × ℂ))).Subsingleton := by
  obtain ⟨p,hp⟩ := line_point hl
  obtain ⟨f,hf⟩ := equation L hl p hp
  obtain ⟨v,hv⟩ := unit_vector hl p f hf
  let H : ℂ × (ℂ × ℂ) → ℂ × ℂ :=
    fun a => a.2 + (Complex.exp a.1 - f (a.2-p)) • v
  have hH (a) : H a ∈ complement {L} := by
    apply outside.mpr
    intro K hk
    obtain rfl := Finset.mem_singleton.mp hk
    intro he
    have h := (hf _).mpr he
    unfold H at h
    rw [add_sub_right_comm, map_add,map_smul,smul_eq_mul,hv,mul_one] at h
    exact Complex.exp_ne_zero a.1 (by linear_combination h)
  let R : ℂ × (ℂ × ℂ) → complement {L} := fun a => ⟨H a,hH a⟩
  let Q := fun y : complement T => (e.symm y).val
  have hQ : Continuous Q := continuous_subtype_val.comp e.symm.continuous
  have cf := f.continuous_of_finiteDimensional
  have ch : Continuous H := by unfold H; fun_prop
  refine at_most_one ht (e ∘ R) Q (fun y => f (Q y-p))
    (e.continuous.comp (ch.subtype_mk _)) hQ
    (cf.comp (hQ.sub continuous_const)) ?_ ?_ ?_
  · intro y hy
    exact outside.mp (e.symm y).property L (Finset.mem_singleton_self L) ((hf _).mp hy)
  · intro z x
    apply congrArg e
    apply Subtype.ext
    change H (z+2*Real.pi*Complex.I,x)=H (z,x)
    simp [H,Complex.exp_periodic _]
  · intro y z hz
    apply e.symm.injective
    rw [Function.comp_apply,e.symm_apply_apply]
    apply Subtype.ext
    change H (z,Q y)=Q y
    simp [H,hz]

lemma smooth_restrict {U V : TopologicalSpace.Opens (ℂ × ℂ)}
    {f : U → V} {F : ℂ × ℂ → ℂ × ℂ} (hf : ContDiff ℂ ∞ F)
    (e : ∀ x, (f x).val=F x.val) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ f := by
  apply (ContMDiff.subtypeVal_comp_iff V f).mp
  rw [show Subtype.val ∘ f = F ∘ Subtype.val from funext e]
  exact (hf.restrict_scalars ℝ).contMDiff.comp contMDiff_subtype_val

lemma adjust (f g : (ℂ × ℂ) →ₗ[ℂ] ℂ) (p q v : ℂ × ℂ) (hv : g v ≠ 0) :
    let A := fun x => x + ((f (x-p)-g (x-q))/g v) • v
    ContDiff ℂ ∞ A ∧ ∀ x, g (A x-q)=f (x-p) ∧
      (f v ≠ 0 → A x + ((g (A x-q)-f (A x-p))/f v) • v = x) := by
  intro A
  constructor
  · have hf : ContDiff ℂ ∞ f := f.toContinuousLinearMap.contDiff
    have hg : ContDiff ℂ ∞ g := g.toContinuousLinearMap.contDiff
    exact contDiff_id.add (((hf.comp (contDiff_id.sub contDiff_const)).sub
        (hg.comp (contDiff_id.sub contDiff_const))).div_const _ |>.smul contDiff_const)
  intro x
  have e : g (A x-q)=f (x-p) := by
    unfold A
    rw [add_sub_right_comm,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
    ring
  refine ⟨e,fun hn => ?_⟩
  rw [e]
  let t := (f (x-p)-g (x-q))/g v
  have h : (f (x-p)-f (A x-p))/f v = -t := by
    change (f (x-p)-f (x+t • v-p))/f v = -t
    rw [add_sub_right_comm,map_add,map_smul,smul_eq_mul,div_eq_iff hn]
    ring
  rw [h]
  change x + t • v + (-t) • v = x
  simp

/-- Pick a common transverse direction. Matching the two affine equations
along that direction gives mutually inverse smooth affine maps. -/
lemma one_line {L M : AffineSubspace ℂ (ℂ × ℂ)} (hl : IsComplexLine L)
    (hm : IsComplexLine M) :
    Nonempty (Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
      (complement {L}) (complement {M}) ∞) := by
  obtain ⟨p,hp⟩ := line_point hl
  obtain ⟨q,hq⟩ := line_point hm
  obtain ⟨f,hf⟩ := equation L hl p hp
  obtain ⟨g,hg⟩ := equation M hm q hq
  obtain ⟨u,hu⟩ := unit_vector hl p f hf
  obtain ⟨w,hw⟩ := unit_vector hm q g hg
  obtain ⟨v,hv,kv⟩ : ∃ v, f v ≠ 0 ∧ g v ≠ 0 := by
    by_cases a : g u = 0
    · by_cases b : f w = 0
      · exact ⟨u+w,by simp [hu,b],by simp [a,hw]⟩
      exact ⟨w,b,by simp [hw]⟩
    exact ⟨u,by simp [hu],a⟩
  let A := fun x => x + ((f (x-p)-g (x-q))/g v) • v
  let B := fun x => x + ((g (x-q)-f (x-p))/f v) • v
  obtain ⟨ca,ha⟩ := adjust f g p q v kv
  obtain ⟨cb,hb⟩ := adjust g f q p v hv
  have mapA (x : complement {L}) : A x.val ∈ complement {M} := by
    rw [outside]
    simp only [Finset.mem_singleton,forall_eq,← hg,(ha x.val).1,A]
    exact fun e => outside.mp x.property L (Finset.mem_singleton_self L) ((hf _).mp e)
  have mapB (x : complement {M}) : B x.val ∈ complement {L} := by
    rw [outside]
    simp only [Finset.mem_singleton,forall_eq,← hf,(hb x.val).1,B]
    exact fun e => outside.mp x.property M (Finset.mem_singleton_self M) ((hg _).mp e)
  let e : complement {L} ≃ complement {M} := {
    toFun := fun x => ⟨A x.val,mapA x⟩
    invFun := fun x => ⟨B x.val,mapB x⟩
    left_inv := fun x => Subtype.ext ((ha x.val).2 hv)
    right_inv := fun x => Subtype.ext ((hb x.val).2 kv) }
  exact ⟨⟨e,smooth_restrict ca (fun _ => rfl),smooth_restrict cb (fun _ => rfl)⟩⟩

lemma no_empty_right {S : Finset (AffineSubspace ℂ (ℂ × ℂ))}
    (hs : S.Nonempty) (hS : ∀ L ∈ S, IsComplexLine L)
    (e : complement S ≃ₜ complement ∅) : False := by
  have h : (complement ∅ : Set (ℂ × ℂ)) = Set.univ := by
    ext x
    simp [outside]
  let g : complement ∅ ≃ₜ (ℂ × ℂ) :=
    (Homeomorph.setCongr h).trans (Homeomorph.Set.univ _)
  have sc : IsSimplyConnected (complement S : Set (ℂ × ℂ)) :=
    (e.trans g).toHomotopyEquiv.simplyConnectedSpace
  exact hs.ne_empty (empty_of_simply_connected S hS sc)

/-- The homeomorphism invariant left to prove for larger arrangements. -/
def H1 : Prop :=
  ∀ (S T : Finset (AffineSubspace ℂ (ℂ × ℂ))), 2 ≤ S.card → S.card < T.card →
    (∀ L ∈ S, IsComplexLine L) → (∀ L ∈ T, IsComplexLine L) →
    ¬Nonempty (complement S ≃ₜ complement T)

/-- Rigidity at fixed cardinality, starting with three projective lines. -/
def H2 : Prop :=
  ∀ (S T : Finset (AffineSubspace ℂ (ℂ × ℂ))), 2 ≤ S.card → S.card = T.card →
    (∀ L ∈ S, IsComplexLine L) → (∀ L ∈ T, IsComplexLine L) →
    Nonempty (complement S ≃ₜ complement T) →
    Nonempty (Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (complement S) (complement T) ∞)

theorem main : H1 → H2 → OMA.R_mo_225759_R1.H1 := by
  rintro h1 h2 S T hs hS hT ⟨e⟩
  have pos := Finset.card_pos.mpr hs
  have pos' : 0 < T.card := by
    by_contra h
    have t := Finset.card_eq_zero.mp (show T.card=0 by omega)
    subst T
    exact no_empty_right hs hS e
  by_cases s : S.card=1
  · obtain ⟨L,rfl⟩ := Finset.card_eq_one.mp s
    have hl := hS L (Finset.mem_singleton_self L)
    have le := Finset.card_le_one_iff_subsingleton.mpr (singleton_bound hl hT e)
    obtain ⟨M,rfl⟩ := Finset.card_eq_one.mp (show T.card=1 by omega)
    exact one_line hl (hT M (Finset.mem_singleton_self M))
  by_cases t : T.card=1
  · obtain ⟨M,rfl⟩ := Finset.card_eq_one.mp t
    have hm := hT M (Finset.mem_singleton_self M)
    have le := Finset.card_le_one_iff_subsingleton.mpr (singleton_bound hm hS e.symm)
    omega
  rcases lt_trichotomy S.card T.card with lt|eq|gt
  · exact False.elim (h1 S T (by omega) lt hS hT ⟨e⟩)
  · exact h2 S T (by omega) eq hS hT ⟨e⟩
  · exact False.elim (h1 T S (by omega) gt hT hS ⟨e.symm⟩)

end OMA.R_mo_225759_R1_H1_R1
