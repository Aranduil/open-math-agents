import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
open scoped Pointwise ComplexConjugate

open Real Set

namespace H1GramBridge_CrossCusp

theorem threshold_cutoff_functions (τ δ : ℝ) (hδ : 0<δ) :
    let L (x : ℝ) := max 0 (min 1 ((τ-x)/δ))
    let R (x : ℝ) := max 0 (min 1 ((x-τ)/δ))
    ∃ l m r : C(ℝ,ℝ),
      (∀ x, l x=sqrt (L x) ∧ m x=sqrt (1-(L x+R x)) ∧ r x=sqrt (R x)) ∧
      (∀ x, l x^2+m x^2+r x^2=1) ∧
      (∀ x, 0≤l x ∧ l x≤1 ∧ 0 ≤ m x ∧ m x≤1 ∧ 0≤r x ∧ r x≤1) ∧
      (∀ x≤τ, r x=0) ∧ (∀ x≥τ, l x=0) ∧
      (∀ x∉Ioo (τ-δ) (τ+δ),m x=0) := by
  intro L R
  have hL : Continuous L :=
    continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const δ))
  have hR : Continuous R :=
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const δ))
  have hL0 (x : ℝ) : 0≤L x := le_max_left _ _
  have hR0 (x : ℝ) : 0≤R x := le_max_left _ _
  have hL1 (x : ℝ) : L x≤1 := max_le zero_le_one (min_le_left _ _)
  have hR1 (x : ℝ) : R x≤1 := max_le zero_le_one (min_le_left _ _)
  have hRcut {x : ℝ} (h : x≤τ) : R x=0 :=
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hδ.le))
  have hLcut {x : ℝ} (h : τ≤x) : L x=0 :=
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hδ.le))
  have hLfull {x : ℝ} (h : x≤τ-δ) : L x=1 := by
    have hh : 1≤(τ-x)/δ := (one_le_div hδ).2 (by linarith only [h])
    change max 0 (min 1 ((τ-x)/δ))=1
    rw [min_eq_left hh,max_eq_right zero_le_one]
  have hRfull {x : ℝ} (h : τ+δ≤x) : R x=1 := by
    have hh : 1≤(x-τ)/δ := (one_le_div hδ).2 (by linarith only [h])
    change max 0 (min 1 ((x-τ)/δ))=1
    rw [min_eq_left hh,max_eq_right zero_le_one]
  have hM0 (x : ℝ) : 0≤1-(L x+R x) := by
    apply sub_nonneg.2
    rcases le_total x τ with h | h
    · rw [hRcut h,add_zero]; exact hL1 x
    · rw [hLcut h,zero_add]; exact hR1 x
  let l : C(ℝ,ℝ) := ⟨fun x=>sqrt (L x),continuous_sqrt.comp hL⟩
  let r : C(ℝ,ℝ) := ⟨fun x=>sqrt (R x),continuous_sqrt.comp hR⟩
  let m : C(ℝ,ℝ) := ⟨fun x=>sqrt (1-(L x+R x)),
    continuous_sqrt.comp (continuous_const.sub (hL.add hR))⟩
  have hb {w : ℝ} (hw : w≤1) : sqrt w≤1 := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt hw
  refine ⟨l,m,r,fun x=>⟨rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
  · intro x
    change (sqrt (L x))^2+(sqrt (1-(L x+R x)))^2+(sqrt (R x))^2=1
    rw [sq_sqrt (hL0 x),sq_sqrt (hM0 x),sq_sqrt (hR0 x)]
    ring
  · intro x
    exact ⟨sqrt_nonneg _,hb (hL1 x),sqrt_nonneg _,hb (sub_le_self _ (add_nonneg (hL0 x) (hR0 x))),
      sqrt_nonneg _,hb (hR1 x)⟩
  · intro x h
    change sqrt (R x)=0
    rw [hRcut h,sqrt_zero]
  · intro x h
    change sqrt (L x)=0
    rw [hLcut h,sqrt_zero]
  · intro x hx
    change sqrt (1-(L x+R x))=0
    by_cases h : x≤τ-δ
    · rw [hLfull h,hRcut (by linarith only [h,hδ]),add_zero,sub_self,sqrt_zero]
    · have h' : τ+δ≤x := le_of_not_gt fun hh=>hx ⟨lt_of_not_ge h,hh⟩
      rw [hRfull h',hLcut (by linarith only [h',hδ]),zero_add,sub_self,sqrt_zero]

end H1GramBridge_CrossCusp

open Real

namespace H1GramBridge_CrossCusp

theorem continuous_bessel_coordinate :
    Continuous (fun r : ℝ => sqrt (5/4-(max r (1/2))⁻¹)) := by
  apply Real.continuous_sqrt.comp
  exact continuous_const.sub ((continuous_id.max continuous_const).inv₀
    (fun r => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right r _)).ne'))

theorem bessel_coordinate_le_fourth {r : ℝ} (hr : r ≤ 16/19) :
    sqrt (5/4-(max r (1/2))⁻¹) ≤ 1/4 := by
  have hr' : max r (1/2) ≤ 16/19 := max_le hr (by norm_num)
  have hpos : 0 < max r (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hrec : (19/16 : ℝ) ≤ (max r (1/2))⁻¹ := by
    simpa only [one_div, inv_div] using (one_div_le_one_div_of_le hpos hr')
  calc
    _ ≤ sqrt (1/16) := sqrt_le_sqrt (by linarith only [hrec])
    _ = 1/4 := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)).1
      rw [sq_sqrt (by norm_num)]
      norm_num

theorem spectral_gap_power_amplification {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E→L[ℂ] E) (hT : IsSelfAdjoint T) (v : E) (c : C(spectrum ℝ T,ℝ))
    (σ : ℝ→ℝ) (hσ : Continuous σ) (z b : ℝ)
    (hσb : ∀ r≤z,σ r≤b)
    (hgap : ∀ f:C(spectrum ℝ T,ℝ),(∀ r : spectrum ℝ T, (r : ℝ) ≤ z → f r = 0)→cfcHom hT f v=0)
    {Z Y : ℝ} (hZ : 0<Z) (hZY : Z≤Y) :
    let weight (X:ℝ) (hX:0<X) : C(spectrum ℝ T,ℝ) :=
      c * ⟨fun r=>X^(σ (r:ℝ)),continuous_const.rpow (hσ.comp continuous_subtype_val)
        (fun _=>Or.inl hX.ne')⟩
    ‖cfcHom hT (weight Y (hZ.trans_le hZY)) v‖ ≤
      (Y/Z)^b*‖cfcHom hT (weight Z hZ) v‖ := by
  intro weight
  let exponent (r : spectrum ℝ T) : ℝ := min (σ (r:ℝ)) b
  have hc : Continuous exponent := (hσ.comp continuous_subtype_val).min continuous_const
  let clipped (X:ℝ) (hX:0<X) : C(spectrum ℝ T,ℝ) :=
    c * ⟨fun r=>X^(exponent r),continuous_const.rpow hc (fun _=>Or.inl hX.ne')⟩
  have he (X:ℝ) (hX:0<X) : cfcHom hT (weight X hX) v=cfcHom hT (clipped X hX) v := by
    have h₀ := hgap (weight X hX-clipped X hX) (by
      intro r hr
      change c r*X^(σ (r:ℝ))-c r*X^(min (σ (r:ℝ)) b)=0
      rw [min_eq_left (hσb _ hr),sub_self])
    rwa [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at h₀
  have hY : 0<Y := hZ.trans_le hZY
  have hRatio : 0<Y/Z := div_pos hY hZ
  let m : C(spectrum ℝ T,ℝ) :=
    ⟨fun r=>(Y/Z)^(exponent r),continuous_const.rpow hc (fun _=>Or.inl hRatio.ne')⟩
  have hprod : clipped Y hY=m*clipped Z hZ := by
    ext r
    have hh : (Y/Z)^(exponent r)*Z^(exponent r)=Y^(exponent r) := by
      rw [← Real.mul_rpow hRatio.le hZ.le,div_mul_cancel₀ _ hZ.ne']
    change c r*Y^(exponent r)=(Y/Z)^(exponent r)*(c r*Z^(exponent r))
    rw [← hh]
    ring
  have hm : ‖m‖≤(Y/Z)^b := (ContinuousMap.norm_le m (rpow_nonneg hRatio.le _)).2 fun r=>by
    change ‖(Y/Z)^(exponent r)‖≤(Y/Z)^b
    rw [Real.norm_of_nonneg (rpow_nonneg hRatio.le _)]
    exact rpow_le_rpow_of_exponent_le ((one_le_div hZ).2 hZY) (min_le_right _ _)
  have hOp : ‖cfcHom hT m‖≤(Y/Z)^b := by
    rw [norm_cfcHom T m hT]
    exact hm
  rw [he Y hY,he Z hZ,hprod,map_mul]
  change ‖cfcHom hT m (cfcHom hT (clipped Z hZ) v)‖≤_
  exact ((cfcHom hT m).le_opNorm _).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))

end H1GramBridge_CrossCusp

/-! Positive Hilbert-space partition and finite-level Cauchy for a three-window
spectral Gram estimate. The Hilbert spaces may vary with the level. -/

open Finset Real
open scoped BigOperators InnerProductSpace

noncomputable section

private theorem h2_inner_norm_le_from_squared_masses {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) {K U V : ℝ} (hK : 0≤K) (hU : 0≤U) (hV : 0≤V)
    (hx : ‖x‖^2≤K*U^2) (hy : ‖y‖^2≤K*V^2) :
    ‖⟪x,y⟫_ℂ‖≤K*U*V := by
  refine (norm_inner_le_norm x y).trans ((sq_le_sq₀ (by positivity) (by positivity)).1 ?_)
  rw [mul_pow]
  exact (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem h2_finite_level_gram_mass_le_CrossCusp {ι : Type*} {H : ι→Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (Q : Finset ι) (x y : ∀ i, H i) :
    (∑ i∈Q,‖⟪x i,y i⟫_ℂ‖) ≤
      sqrt ((∑ i∈Q,‖x i‖^2)*(∑ i∈Q,‖y i‖^2)) := by
  have hsum := sum_le_sum (fun i (_ : i∈Q) => norm_inner_le_norm (𝕜 := ℂ) (x i) (y i))
  have hpos : 0≤(∑ i∈Q,‖⟪x i,y i⟫_ℂ‖) := sum_nonneg fun _ _=>norm_nonneg _
  have hprod : 0≤(∑ i∈Q,‖x i‖^2)*(∑ i∈Q,‖y i‖^2) :=
    mul_nonneg (sum_nonneg fun _ _=>sq_nonneg _) (sum_nonneg fun _ _=>sq_nonneg _)
  apply (sq_le_sq₀ hpos (sqrt_nonneg _)).1
  rw [sq_sqrt hprod]
  exact (pow_le_pow_left₀ hpos hsum 2).trans
    (sum_mul_sq_le_sq_mul_sq Q (fun i=>‖x i‖) (fun i=>‖y i‖))

theorem h2_three_window_gram_bound_CrossCusp {ι : Type*} {H : ι→Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (Q : Finset ι) (u v x₀ y₀ x₁ y₁ x₂ y₂ : ∀ i, H i)
    {K D P L U V W : ℝ} (hK : 0≤K) (hD : 0≤D) (hP : 0≤P) (hL : 0≤L)
    (hU : 0≤U) (hV : 0≤V) (hW : 0≤W) (hQ : (Q.card:ℝ)≤2*L)
    (hPart : ∀ i∈Q, ⟪u i,v i⟫_ℂ =
       (⟪x₀ i,y₀ i⟫_ℂ+⟪x₁ i,y₁ i⟫_ℂ)+⟪x₂ i,y₂ i⟫_ℂ)
    (hx₀ : ∀ i∈Q,‖x₀ i‖^2≤(4*K*P)*U^2)
    (hy₀ : ∀ i∈Q,‖y₀ i‖^2≤(4*K*P)*V^2)
    (hx₁ : ∀ i∈Q,‖x₁ i‖^2≤(4*K*P)*U^2)
    (hy₁ : ∀ i∈Q,‖y₁ i‖^2≤(4*K*P)*V^2)
    (hx₂y₂ : (∑ i∈Q,‖⟪x₂ i,y₂ i⟫_ℂ‖)^2≤D*(U*V*W)^2) :
    (∑ i∈Q,‖⟪u i,v i⟫_ℂ‖) ≤ (16*K+sqrt D)*U*V*(L*P+W) := by
  let B := (4*K*P)*U*V
  have hB : 0≤B := by dsimp only [B]; positivity
  have hKP : 0≤4*K*P := by positivity
  have hOrd (i : ι) (hi : i∈Q) :
      ‖⟪u i,v i⟫_ℂ‖ ≤ (B+B)+‖⟪x₂ i,y₂ i⟫_ℂ‖ := by
    have h₀ := h2_inner_norm_le_from_squared_masses (x₀ i) (y₀ i) hKP hU hV (hx₀ i hi) (hy₀ i hi)
    have h₁ := h2_inner_norm_le_from_squared_masses (x₁ i) (y₁ i) hKP hU hV (hx₁ i hi) (hy₁ i hi)
    rw [hPart i hi]
    exact (norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add h₀ h₁)) _)
  have hEx : (∑ i∈Q,‖⟪x₂ i,y₂ i⟫_ℂ‖) ≤ sqrt D*(U*V*W) := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _=>norm_nonneg _) (by positivity)).1
    rw [mul_pow,sq_sqrt hD]
    exact hx₂y₂
  calc
    _ ≤ ∑ i∈Q,((B+B)+‖⟪x₂ i,y₂ i⟫_ℂ‖) := sum_le_sum hOrd
    _ = (Q.card:ℝ)*(B+B)+(∑ i∈Q,‖⟪x₂ i,y₂ i⟫_ℂ‖) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ (2*L)*(B+B)+sqrt D*(U*V*W) :=
      add_le_add (mul_le_mul_of_nonneg_right hQ (add_nonneg hB hB)) hEx
    _ ≤ (16*K+sqrt D)*U*V*(L*P+W) := by
      have ht : (2*L)*(B+B)+sqrt D*(U*V*W)+
          (16*K*U*V*W+sqrt D*U*V*(L*P)) = (16*K+sqrt D)*U*V*(L*P+W) := by
        dsimp only [B]
        ring
      rw [← ht]
      exact le_add_of_nonneg_right (by positivity)

end

open Real Set Finset
open scoped InnerProductSpace
noncomputable section
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem norm_inner_cfc_le_of_mul_bound (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (v w : H) (f g a b : C(spectrum ℝ T, ℝ))
    (h : ∀ x, |f x * g x| ≤ a x * b x) :
    ‖⟪cfcHom hT f v, cfcHom hT g w⟫_ℂ‖ ≤ ‖cfcHom hT a v‖ * ‖cfcHom hT b w‖ := by
  let op := cfcHom (R := ℝ) hT
  have hop (s t : C(spectrum ℝ T, ℝ)) (u z : H) :
      ⟪op s u, op t z⟫_ℂ = ⟪u, op (s*t) z⟫_ℂ := by
    have hsa : (op s).adjoint = op s := (cfcHom_predicate (R := ℝ) hT s).adjoint_eq
    rw [← hsa, ContinuousLinearMap.adjoint_inner_left, map_mul]
    rfl
  change ‖⟪op f v, op g w⟫_ℂ‖ ≤ ‖op a v‖ * ‖op b w‖
  apply le_of_forall_pos_le_add
  intro ε hε
  let d : ℝ := ε / (‖v‖*‖w‖+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdWeight (x : spectrum ℝ T) : 0 < a x*b x+d := by linarith [(abs_nonneg _).trans (h x)]
  let k : C(spectrum ℝ T, ℝ) :=
    ⟨fun x => (f x*g x)/(a x*b x+d),
      (f.continuous.mul g.continuous).div ((a.continuous.mul b.continuous).add continuous_const)
        (fun x => (hdWeight x).ne')⟩
  have hk : ‖k‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 (fun x => by
    change |(f x*g x)/(a x*b x+d)| ≤ 1
    rw [abs_div, abs_of_pos (hdWeight x), div_le_one₀ (hdWeight x)]
    linarith [h x])
  have hnorm (u : H) : ‖op k u‖ ≤ ‖u‖ := by
    have hopnorm : ‖op k‖ ≤ 1 := by simpa only [op, norm_cfcHom T k hT] using hk
    exact ((op k).le_opNorm u).trans (by simpa using mul_le_mul_of_nonneg_right hopnorm (norm_nonneg u))
  have hsplit : f*g = a*(k*b) + d • k := by
    ext x
    change f x*g x = a x * (((f x*g x)/(a x*b x+d))*b x) + d*((f x*g x)/(a x*b x+d))
    field_simp [(hdWeight x).ne']
    <;> ring
  have hscaled : d * (‖v‖*‖w‖) ≤ ε := by
    dsimp [d]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [hop, hsplit, map_add, ContinuousLinearMap.add_apply, inner_add_right,
    ← hop a (k*b) v w, map_mul]
  change ‖⟪op a v, op k (op b w)⟫_ℂ + ⟪v, op (d • k) w⟫_ℂ‖ ≤ _
  have hmain : ‖⟪op a v, op k (op b w)⟫_ℂ‖ ≤ ‖op a v‖ * ‖op b w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hnorm _) (norm_nonneg _))
  have herr : ‖⟪v, op (d • k) w⟫_ℂ‖ ≤ ε := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [map_smul, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    calc
      _ ≤ ‖v‖ * (d * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnorm w) hd.le) (norm_nonneg v)
      _ = _ := by ring
      _ ≤ _ := hscaled
  exact (norm_add_le _ _).trans (add_le_add hmain herr)
end

namespace H1GramBridge_CrossCusp

theorem cfc_inner_of_square_partition {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T) (u v : H)
    (l m r : C(spectrum ℝ T,ℝ)) (hSum : ∀ t,l t^2+m t^2+r t^2=1) :
    ⟪u,v⟫_ℂ=(⟪cfcHom hT l u,cfcHom hT l v⟫_ℂ+
       ⟪cfcHom hT m u,cfcHom hT m v⟫_ℂ)+⟪cfcHom hT r u,cfcHom hT r v⟫_ℂ := by
  have hp : l^2+m^2+r^2=1 := by
    ext t
    exact hSum t
  have h (g : C(spectrum ℝ T,ℝ)) :
      ⟪cfcHom hT g u,cfcHom hT g v⟫_ℂ=⟪u,cfcHom hT (g^2) v⟫_ℂ := by
    have ha : (cfcHom hT g).adjoint=cfcHom hT g := (cfcHom_predicate (R:=ℝ) hT g).adjoint_eq
    calc
      _ = ⟪(cfcHom hT g).adjoint u,cfcHom hT g v⟫_ℂ := by rw [ha]
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_left,map_pow,pow_two]; rfl
  simp_rw [h,← inner_add_right,← ContinuousLinearMap.add_apply,← map_add]
  rw [hp,map_one]
  rfl

theorem three_windows_at_four_fifths {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T) (hn : ‖T‖≤1) (δ : ℝ) (hδ : 0<δ) :
    ∃ l m r : C(spectrum ℝ T,ℝ),
      (∀ t : spectrum ℝ T, let x : ℝ := t; let p:=max 0 (min 1 ((4/5-x)/δ))
        l t=sqrt p ∧ m t=sqrt (1-(p+max 0 (min 1 ((x-4/5)/δ))))) ∧
      (∀ t,0≤r t ∧ r t≤1) ∧ (∀ t : spectrum ℝ T, (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0) ∧
      ∀ u v,⟪u,v⟫_ℂ=(⟪cfcHom hT l u,cfcHom hT l v⟫_ℂ+
         ⟪cfcHom hT m u,cfcHom hT m v⟫_ℂ)+⟪cfcHom hT r u,cfcHom hT r v⟫_ℂ := by
  obtain ⟨l,m,r,he,hp,hUnit,hRight,_,_⟩ := threshold_cutoff_functions (4/5) δ hδ
  refine ⟨l.restrict _,m.restrict _,r.restrict _,fun t=>⟨(he t).1,(he t).2.1⟩,?_,?_,?_⟩
  · intro t
    exact ⟨(hUnit t).2.2.2.2.1,(hUnit t).2.2.2.2.2⟩
  · intro t ht
    have ht₁ : (t:ℝ)≤1 := by
      rcases subsingleton_or_nontrivial H with h | h
      · have hempty := congrArg (fun S : Set ℝ => t.val ∈ S) (spectrum.of_subsingleton (R := ℝ) T)
        exact (Set.notMem_empty t.val (hempty.mp t.property)).elim
      · have h := spectrum.norm_le_norm_of_mem (a:=T) (𝕜:=ℝ) t.property
        rw [Real.norm_eq_abs] at h
        exact (le_abs_self _).trans (h.trans hn)
    exact hRight (t:ℝ) (le_of_not_ge fun h=>ht ⟨h,ht₁⟩)
  · intro u v
    exact cfc_inner_of_square_partition T hT u v _ _ _ (fun t=>hp t)

theorem regular_two_window_joint_at_four_fifths {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T) (hn : ‖T‖≤1) (u v : H)
    (A B : ℝ)
    (hU : ∃ d>0,∀ δ ∈ Set.Ioc (0 : ℝ) d,∀ l m:C(spectrum ℝ T,ℝ),
      (∀ t : spectrum ℝ T, let x : ℝ := t;let p:=max 0 (min 1 ((4/5-x)/δ))
        l t=sqrt p∧m t=sqrt (1-(p+max 0 (min 1 ((x-4/5)/δ)))))→
      ‖cfcHom hT l u‖^2≤A ∧ ‖cfcHom hT m u‖^2≤A)
    (hV : ∃ d>0,∀ δ ∈ Set.Ioc (0 : ℝ) d,∀ l m:C(spectrum ℝ T,ℝ),
      (∀ t : spectrum ℝ T, let x : ℝ := t;let p:=max 0 (min 1 ((4/5-x)/δ))
        l t=sqrt p∧m t=sqrt (1-(p+max 0 (min 1 ((x-4/5)/δ)))))→
      ‖cfcHom hT l v‖^2≤B ∧ ‖cfcHom hT m v‖^2≤B) :
    ∃ l m r : C(spectrum ℝ T,ℝ),
      ‖cfcHom hT l u‖^2≤A ∧ ‖cfcHom hT m u‖^2≤A ∧
      ‖cfcHom hT l v‖^2≤B ∧ ‖cfcHom hT m v‖^2≤B ∧
      (∀ t,0≤r t∧r t≤1) ∧ (∀ t : spectrum ℝ T, (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0) ∧
      ⟪u,v⟫_ℂ=(⟪cfcHom hT l u,cfcHom hT l v⟫_ℂ+
        ⟪cfcHom hT m u,cfcHom hT m v⟫_ℂ)+⟪cfcHom hT r u,cfcHom hT r v⟫_ℂ := by
  obtain ⟨d,hd,h₁⟩ := hU
  obtain ⟨e,he,h₂⟩ := hV
  let δ := min d e
  have hδ : 0<δ := lt_min hd he
  obtain ⟨l,m,r,hform,hb,hs,hp⟩ := three_windows_at_four_fifths T hT hn δ hδ
  have h₁' := h₁ δ ⟨hδ,min_le_left _ _⟩ l m hform
  have h₂' := h₂ δ ⟨hδ,min_le_right _ _⟩ l m hform
  exact ⟨l,m,r,h₁'.1,h₁'.2,h₂'.1,h₂'.2,hb,hs,hp u v⟩

theorem right_window_point_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T)
    (ref₁ ref₂ u v : H) (r m n a : C(spectrum ℝ T,ℝ))
    {U V : ℝ} (hU : 0≤U) (hV : 0≤V)
    (hr : ∀ t,0≤r t) (ha : ∀ t,0≤a t)
    (hm : ∀ t,r t≠0→|m t|≤U*a t) (hn : ∀ t,r t≠0→|n t|≤V*a t)
    (hu : cfcHom hT r u=cfcHom hT (r*m) ref₁)
    (hv : cfcHom hT r v=cfcHom hT (r*n) ref₂) :
    ‖⟪cfcHom hT r u,cfcHom hT r v⟫_ℂ‖≤
      U*V*(‖cfcHom hT (r*a) ref₁‖*‖cfcHom hT (r*a) ref₂‖) := by
  rw [hu,hv]
  have hpt (t : spectrum ℝ T) :
      |(r*m) t*(r*n) t|≤(U*V)*((r*a) t*(r*a) t) := by
    change |(r t*m t)*(r t*n t)|≤(U*V)*((r t*a t)*(r t*a t))
    by_cases hz : r t=0
    · simp [hz]
    rw [abs_mul,abs_mul (r t),abs_mul (r t),abs_of_nonneg (hr t)]
    calc
      _ = (r t)^2*(|m t| * |n t|) := by ring
      _ ≤ (r t)^2*((U*a t)*(V*a t)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hm t hz) (hn t hz) (abs_nonneg _) (mul_nonneg hU (ha t))) (sq_nonneg _)
      _ = _ := by ring
  have h₀ := norm_inner_cfc_le_of_mul_bound T hT ref₁ ref₂ (r*m) (r*n)
    ((U*V) • (r*a)) (r*a) (fun t=>by
      change |(r*m) t*(r*n) t|≤((U*V)*(r*a) t)*(r*a) t
      rw [mul_assoc]
      exact hpt t)
  rwa [map_smul,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hU hV),mul_assoc] at h₀


theorem exceptional_right_pair_at_reference_scale {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T) (ref₁ ref₂ u v : H)
    (r : C(spectrum ℝ T,ℝ)) {Y Z U V C E F : ℝ}
    (hZ : 0<Z) (hZY : Z≤Y) (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (hr : ∀ t,0≤r t)
    (hTrans₁ : ∃ m:C(spectrum ℝ T,ℝ),
      (∀ t,r t≠0→ |m t|≤U*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom hT r u=cfcHom hT (r*m) ref₁)
    (hTrans₂ : ∃ m:C(spectrum ℝ T,ℝ),
      (∀ t,r t≠0→ |m t|≤V*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom hT r v=cfcHom hT (r*m) ref₂)
    (hGap₁ : ∀ g:C(spectrum ℝ T,ℝ),(∀ t : spectrum ℝ T, (t : ℝ)≤16/19 → g t=0)→cfcHom hT g ref₁=0)
    (hGap₂ : ∀ g:C(spectrum ℝ T,ℝ),(∀ t : spectrum ℝ T, (t : ℝ)≤16/19 → g t=0)→cfcHom hT g ref₂=0)
    (hDil₁ : ∀ w:C(spectrum ℝ T,ℝ),(∀ t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))→
      ‖cfcHom hT w ref₁‖≤C*sqrt E)
    (hDil₂ : ∀ w:C(spectrum ℝ T,ℝ),(∀ t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))→
      ‖cfcHom hT w ref₂‖≤C*sqrt F) :
    ‖⟪cfcHom hT r u,cfcHom hT r v⟫_ℂ‖≤
      (U*V)*((Y/Z)^(1/2:ℝ))*(C^2*(sqrt E*sqrt F)) := by
  let σ (t : ℝ) : ℝ := sqrt (5/4-(max t (1/2))⁻¹)
  have hσ : Continuous σ := continuous_bessel_coordinate
  let a (X : ℝ) (hX : 0<X) : C(spectrum ℝ T,ℝ) :=
    ⟨fun t=>X^σ t,continuous_const.rpow (hσ.comp continuous_subtype_val) (fun _=>Or.inl hX.ne')⟩
  have hY := hZ.trans_le hZY
  let B := (Y/Z)^(1/4:ℝ)
  have hB : 0≤B := rpow_nonneg (div_nonneg hY.le hZ.le) _
  obtain ⟨m,hm,hu⟩ := hTrans₁
  obtain ⟨n,hn,hv⟩ := hTrans₂
  have hmain := right_window_point_bound T hT ref₁ ref₂ u v r m n (a Y hY)
    hU hV hr (fun t=>rpow_nonneg hY.le _) hm hn hu hv
  have hAmplify (ref : H)
      (hGap : ∀ g:C(spectrum ℝ T,ℝ),(∀ t : spectrum ℝ T, (t : ℝ)≤16/19 → g t=0)→cfcHom hT g ref=0) :
      ‖cfcHom hT (r*a Y hY) ref‖≤B*‖cfcHom hT (r*a Z hZ) ref‖ :=
    spectral_gap_power_amplification T hT ref r σ hσ (16/19) (1/4)
      (fun _ h=>bessel_coordinate_le_fourth h) hGap hZ hZY
  have hA := (hAmplify ref₁ hGap₁).trans
    (mul_le_mul_of_nonneg_left (hDil₁ (r*a Z hZ) (fun _=>rfl)) hB)
  have hF := (hAmplify ref₂ hGap₂).trans
    (mul_le_mul_of_nonneg_left (hDil₂ (r*a Z hZ) (fun _=>rfl)) hB)
  have hBB : B^2=(Y/Z)^(1/2:ℝ) := by
    dsimp only [B]
    rw [← Real.rpow_natCast,← Real.rpow_mul (div_nonneg hY.le hZ.le)]
    norm_num
  calc
    _ ≤ (U*V)*(‖cfcHom hT (r*a Y hY) ref₁‖*‖cfcHom hT (r*a Y hY) ref₂‖) := hmain
    _ ≤ (U*V)*((B*(C*sqrt E))*(B*(C*sqrt F))) := mul_le_mul_of_nonneg_left
      (mul_le_mul hA hF (norm_nonneg _) (by positivity)) (mul_nonneg hU hV)
    _ = _ := by rw [← hBB]; ring

theorem exceptional_right_pair_with_two_bounded_scales {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T) (ref₁ ref₂ u v : H)
    (r : C(spectrum ℝ T,ℝ)) {Y Z W U V C E F : ℝ}
    (hY : 0<Y) (hZ : 0<Z) (hYW : Y≤W) (hZW : Z≤W) (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (hr : ∀ t,0≤r t)
    (hTrans₁ : ∃ m:C(spectrum ℝ T,ℝ),
      (∀ t,r t≠0→ |m t|≤U*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom hT r u=cfcHom hT (r*m) ref₁)
    (hTrans₂ : ∃ m:C(spectrum ℝ T,ℝ),
      (∀ t,r t≠0→ |m t|≤V*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom hT r v=cfcHom hT (r*m) ref₂)
    (hGap₁ : ∀ g:C(spectrum ℝ T,ℝ),(∀ t : spectrum ℝ T, (t : ℝ)≤16/19 → g t=0)→cfcHom hT g ref₁=0)
    (hGap₂ : ∀ g:C(spectrum ℝ T,ℝ),(∀ t : spectrum ℝ T, (t : ℝ)≤16/19 → g t=0)→cfcHom hT g ref₂=0)
    (hDil₁ : ∀ w:C(spectrum ℝ T,ℝ),(∀ t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))→
      ‖cfcHom hT w ref₁‖≤C*sqrt E)
    (hDil₂ : ∀ w:C(spectrum ℝ T,ℝ),(∀ t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))→
      ‖cfcHom hT w ref₂‖≤C*sqrt F) :
    ‖⟪cfcHom hT r u,cfcHom hT r v⟫_ℂ‖≤
      (U*V)*((W/Z)^(1/2:ℝ))*(C^2*(sqrt E*sqrt F)) := by
  let Y₀ := max Y Z
  have h₀ : Y≤Y₀ := le_max_left _ _
  have h₁ : Z≤Y₀ := le_max_right _ _
  have hW : Y₀≤W := max_le hYW hZW
  have hTrans₁' : ∃ m:C(spectrum ℝ T,ℝ),
      (∀ t,r t≠0→ |m t|≤U*Y₀^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom hT r u=cfcHom hT (r*m) ref₁ := by
    obtain ⟨m,hm,hu⟩ := hTrans₁
    exact ⟨m,fun t ht=>(hm t ht).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hY.le h₀ (sqrt_nonneg _)) hU),hu⟩
  have hTrans₂' : ∃ m:C(spectrum ℝ T,ℝ),
      (∀ t,r t≠0→ |m t|≤V*Y₀^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom hT r v=cfcHom hT (r*m) ref₂ := by
    obtain ⟨m,hm,hu⟩ := hTrans₂
    exact ⟨m,fun t ht=>(hm t ht).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hY.le h₀ (sqrt_nonneg _)) hV),hu⟩
  have hB := exceptional_right_pair_at_reference_scale T hT ref₁ ref₂ u v r hZ h₁ hU hV hC hr
    hTrans₁' hTrans₂' hGap₁ hGap₂ hDil₁ hDil₂
  have hRatio : (Y₀/Z)^(1/2:ℝ)≤(W/Z)^(1/2:ℝ) :=
    rpow_le_rpow (div_nonneg (hY.le.trans h₀) hZ.le)
      (div_le_div_of_nonneg_right hW hZ.le) (by norm_num)
  exact hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRatio (mul_nonneg hU hV)) (by positivity))


theorem reference_dilated_mass_le {ι : Type*} (Q : Finset ι) (R M : ι→ℝ)
    {C E : ℝ} (hC : 0≤C) (hR : ∀ q∈Q,0≤R q) (hM : ∀ q∈Q,0≤M q)
    (hDilation : ∀ q∈Q,R q≤C*sqrt (M q)) (hSum : (∑ q∈Q,M q)≤E) :
    (∑ q∈Q,(R q)^2)≤C^2*E := by
  calc
    _ ≤ ∑ q∈Q,C^2*M q := sum_le_sum fun q hq=>by
      calc
        _ ≤ (C*sqrt (M q))^2 := pow_le_pow_left₀ (hR q hq) (hDilation q hq) 2
        _ = _ := by rw [mul_pow,sq_sqrt (hM q hq)]
    _ = C^2*(∑ q∈Q,M q) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (sq_nonneg _)

end H1GramBridge_CrossCusp

end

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


open MeasureTheory Finset Real
open scoped ENNReal NNReal
open scoped InnerProductSpace

namespace H1GramBridge_CrossCusp

theorem sum_value_vectors_of_ae {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (I : Finset ι)
    (u : S) (p : ι→S) (F : ι→X→ℂ)
    (hu : (u.val : X→ℂ)=ᵐ[μ] fun x=>∑ i∈I,F i x)
    (hp : ∀i∈I,((p i).val : X→ℂ)=ᵐ[μ] F i) :
    u=∑ i∈I,p i := by
  apply Subtype.ext
  have hai : (∑ i∈I,p i).val=∑ i∈I,(p i).val :=
    map_sum (Submodule.subtype S) p I
  rw [hai]
  apply Lp.ext
  refine hu.trans ?_
  symm
  refine (Lp.coeFn_fun_finsetSum I (fun i=>(p i).val)).trans ?_
  have hp' : ∀ᵐ x ∂μ, ∀ i∈I,(p i).val x=F i x := by
    rw [Filter.eventually_all_finset]
    exact hp
  filter_upwards [hp'] with x hx using sum_congr rfl hx

theorem value_vectors_finite_gram {X ι κ : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (I : Finset ι) (J : Finset κ)
    (u v : S) (p : ι→S) (q : κ→S) (F : ι→X→ℂ) (G : κ→X→ℂ)
    (hu : (u.val : X→ℂ)=ᵐ[μ] fun x=>∑ i∈I,F i x)
    (hv : (v.val : X→ℂ)=ᵐ[μ] fun x=>∑ j∈J,G j x)
    (hp : ∀i∈I,((p i).val : X→ℂ)=ᵐ[μ] F i)
    (hq : ∀j∈J,((q j).val : X→ℂ)=ᵐ[μ] G j) :
    ⟪v,u⟫_ℂ = ∑ j∈J,∑ i∈I,∫ x,F i x*conj (G j x) ∂μ := by
  rw [sum_value_vectors_of_ae S I u p F hu hp,
    sum_value_vectors_of_ae S J v q G hv hq,sum_inner]
  refine sum_congr rfl fun j hj => ?_
  rw [inner_sum]
  refine sum_congr rfl fun i hi => ?_
  change ⟪(q j).val,(p i).val⟫_ℂ= _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp i hi,hq j hj] with x h₁ h₂
  rw [h₁,h₂] <;> rfl

theorem value_vector_reference_norm {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (I : Finset ι)
    (u : S) (p : ι→S) (F : ι→X→ℂ)
    (hu : (u.val : X→ℂ)=ᵐ[μ] fun x=>∑ i∈I,F i x)
    (hp : ∀ i∈I,((p i).val : X→ℂ)=ᵐ[μ] F i) :
    ‖u‖^2=‖∑ j∈I,∑ i∈I,∫ x,F i x*conj (F j x) ∂μ‖ := by
  rw [← value_vectors_finite_gram S I I u u p p F F hu hu hp hp]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm.trans (inner_self_re_eq_norm (𝕜 := ℂ) u)

theorem value_vectors_finite_gram_ordered {X ι κ : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (I : Finset ι) (J : Finset κ)
    (u v : S) (p : ι→S) (q : κ→S) (F : ι→X→ℂ) (G : κ→X→ℂ)
    (hu : (u.val : X→ℂ)=ᵐ[μ] fun x=>∑ i∈I,F i x)
    (hv : (v.val : X→ℂ)=ᵐ[μ] fun x=>∑ j∈J,G j x)
    (hp : ∀i∈I,((p i).val : X→ℂ)=ᵐ[μ] F i)
    (hq : ∀j∈J,((q j).val : X→ℂ)=ᵐ[μ] G j) :
    ⟪v,u⟫_ℂ = ∑ i∈I,∑ j∈J,∫ x,F i x*conj (G j x) ∂μ := by
  calc
    _ = ∑ j∈J,∑ i∈I,∫ x,F i x*conj (G j x) ∂μ :=
      value_vectors_finite_gram S I J u v p q F G hu hv hp hq
    _ = _ := Finset.sum_comm

theorem value_vectors_finite_cutoff_vanish {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (I : Finset ι)
    (u : S) (p : ι→S) (F : ι→X→ℂ) (A : S→L[ℂ] S)
    (hu : (u.val : X→ℂ)=ᵐ[μ] fun x=>∑ i∈I,F i x)
    (hp : ∀i∈I,((p i).val : X→ℂ)=ᵐ[μ] F i)
    (hmode : ∀i∈I,A (p i)=0) :
    A u=0 := by
  rw [sum_value_vectors_of_ae S I u p F hu hp,map_sum]
  exact Finset.sum_eq_zero hmode

theorem value_vector_ae_norm_from_reference_gram {X ι : Type*}
    [MeasurableSpace X] {μ : Measure X}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (I : Finset ι)
    (u : S) (p : ι→S) (F : ι→X→ℂ) (G : X→ℂ)
    (hu : (u.val : X→ℂ)=ᵐ[μ] fun x=>∑ i∈I,F i x)
    (hG : (u.val : X→ℂ)=ᵐ[μ] G)
    (hp : ∀ i∈I,((p i).val : X→ℂ)=ᵐ[μ] F i) :
    ∫ x,‖G x‖^2 ∂μ = ‖∑ i∈I,∑ j∈I,∫ x,F i x*conj (F j x) ∂μ‖ := by
  have hNorm := value_vector_reference_norm S I u p F hu hp
  have hf (z : ℂ) : ENNReal.ofReal ‖z‖=‖z‖ₑ := by
    change ENNReal.ofReal ((‖z‖₊ : NNReal) : ℝ)=(‖z‖₊ : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  have hLp : (‖u.val‖ₑ)^2 = ∫⁻ x, ENNReal.ofReal (‖G x‖^2) ∂μ := by
    rw [Lp.enorm_def,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    rw [show (2:ℝ≥0∞).toReal=2 by norm_num,one_div,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
      show (2:ℝ)⁻¹*(↑(2:ℕ):ℝ)=1 by norm_num,ENNReal.rpow_one]
    apply lintegral_congr_ae
    filter_upwards [hG] with x hx
    rw [hx,show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast,← hf,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hM : AEStronglyMeasurable G μ := (Lp.aestronglyMeasurable u.val).congr hG
  rw [Finset.sum_comm] at hNorm
  rw [← hNorm]
  change (∫ x,‖G x‖^2 ∂μ)=‖u.val‖^2
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x=>sq_nonneg ‖G x‖)
    (hM.norm.pow 2),← hLp]
  simp only [ENNReal.toReal_pow,toReal_enorm]

theorem finite_right_window_pair_mass_from_pointwise {ι : Type*}
    (Q : Finset ι) (K E F : ℝ) (x y z : ι→ℝ)
    (hK : 0≤K) (hE : 0≤E) (hF : 0≤F)
    (hx : ∀ i∈Q,0≤x i) (hy : ∀ i∈Q,0≤y i) (hz : ∀ i∈Q,0≤z i)
    (hright : ∀ i∈Q,z i≤K*(sqrt (x i)*sqrt (y i)))
    (hEx : (∑ i∈Q,x i)≤E) (hFy : (∑ i∈Q,y i)≤F) :
    (∑ i∈Q,z i)^2≤K^2*(E*F) := by
  have h := Finset.sum_le_sum hright
  rw [← Finset.mul_sum] at h
  have hx' : (∑ i∈Q,(sqrt (x i))^2)=(∑ i∈Q,x i) :=
    Finset.sum_congr rfl fun i hi=>Real.sq_sqrt (hx i hi)
  have hy' : (∑ i∈Q,(sqrt (y i))^2)=(∑ i∈Q,y i) :=
    Finset.sum_congr rfl fun i hi=>Real.sq_sqrt (hy i hi)
  calc
    _ ≤ (K*(∑ i∈Q,sqrt (x i)*sqrt (y i)))^2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg hz) h 2
    _ = K^2*(∑ i∈Q,sqrt (x i)*sqrt (y i))^2 := mul_pow _ _ _
    _ ≤ K^2*((∑ i∈Q,x i)*(∑ i∈Q,y i)) := by
      rw [← hx',← hy']
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sq_le_sq_mul_sq Q (fun i=>sqrt (x i)) (fun i=>sqrt (y i))) (sq_nonneg K)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hEx hFy (Finset.sum_nonneg hy) hE) (sq_nonneg K)

end H1GramBridge_CrossCusp


namespace H1GramBridge_CrossCusp

open Real Set Finset
open scoped InnerProductSpace

theorem raw_gram_from_point_spectral_windows {ι : Type*} {H : ι→Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (Q : Finset ι) (T : ∀ i,H i→L[ℂ] H i) (hT : ∀ i,IsSelfAdjoint (T i))
    (hNorm : ∀ i,‖T i‖≤1) (u v ref₁ ref₂ : ∀ i,H i)
    (Gram : ι→ℂ) (hGram : ∀ i∈Q,Gram i = ⟪u i,v i⟫_ℂ)
    (e f : ι→ℝ) {K C P L U V Y Z W E F : ℝ}
    (hK : 0≤K) (hC : 0≤C) (hP : 0≤P) (hL : 0≤L) (hU : 0≤U) (hV : 0≤V)
    (hY : 0<Y) (hZ : 0<Z) (hYW : Y≤W) (hZW : Z≤W)
    (hE : 0≤E) (hF : 0≤F) (he : ∀ i∈Q,0≤e i) (hf : ∀ i∈Q,0≤f i)
    (hMass₁ : (∑ i∈Q,e i)≤E) (hMass₂ : (∑ i∈Q,f i)≤F)
    (hQ : (Q.card:ℝ)≤2*L)
    (hReg₁ : ∀ i, ∃ d>0,∀δ ∈ Set.Ioc (0 : ℝ) d,∀ l m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), let a : ℝ := t;let b:=max 0 (min 1 ((4/5-a)/δ))
        l t=sqrt b ∧ m t=sqrt (1-(b+max 0 (min 1 ((a-4/5)/δ)))))→
      ‖cfcHom (hT i) l (u i)‖^2≤4*K*P*U^2 ∧ ‖cfcHom (hT i) m (u i)‖^2≤4*K*P*U^2)
    (hReg₂ : ∀ i, ∃ d>0,∀δ ∈ Set.Ioc (0 : ℝ) d,∀ l m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), let a : ℝ := t;let b:=max 0 (min 1 ((4/5-a)/δ))
        l t=sqrt b ∧ m t=sqrt (1-(b+max 0 (min 1 ((a-4/5)/δ)))))→
      ‖cfcHom (hT i) l (v i)‖^2≤4*K*P*V^2 ∧ ‖cfcHom (hT i) m (v i)‖^2≤4*K*P*V^2)
    (hTrans₁ : ∀ i (r:C(spectrum ℝ (T i),ℝ)), (∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)→
      ∃ m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), (t : ℝ)∈Set.Icc (4/5 : ℝ) 1→ |m t|≤U*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom (hT i) r (u i)=cfcHom (hT i) (r*m) (ref₁ i))
    (hTrans₂ : ∀ i (r:C(spectrum ℝ (T i),ℝ)), (∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)→
      ∃ m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), (t : ℝ)∈Set.Icc (4/5 : ℝ) 1→ |m t|≤V*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom (hT i) r (v i)=cfcHom (hT i) (r*m) (ref₂ i))
    (hGap₁ : ∀ i (g:C(spectrum ℝ (T i),ℝ)),(∀ t : spectrum ℝ (T i), (t : ℝ)≤16/19 → g t=0)→cfcHom (hT i) g (ref₁ i)=0)
    (hGap₂ : ∀ i (g:C(spectrum ℝ (T i),ℝ)),(∀ t : spectrum ℝ (T i), (t : ℝ)≤16/19 → g t=0)→cfcHom (hT i) g (ref₂ i)=0)
    (hDil₁ : ∀ i (r w:C(spectrum ℝ (T i),ℝ)),(∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)→
      (∀t,|r t|≤1)→(∀t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))→
      ‖cfcHom (hT i) w (ref₁ i)‖≤C*sqrt (e i))
    (hDil₂ : ∀ i (r w:C(spectrum ℝ (T i),ℝ)),(∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)→
      (∀t,|r t|≤1)→(∀t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))→
      ‖cfcHom (hT i) w (ref₂ i)‖≤C*sqrt (f i)) :
    (∑ i∈Q,‖Gram i‖) ≤ (16*K+C^2)*U*V*(L*P+sqrt ((W/Z)*E*F)) := by
  classical
  have hg (i : ι) := regular_two_window_joint_at_four_fifths (T i) (hT i) (hNorm i)
    (u i) (v i) (4*K*P*U^2) (4*K*P*V^2) (hReg₁ i) (hReg₂ i)
  choose l m r hUl hUm hVl hVm hrB hrS hp using hg
  let x₀ (i : ι) := cfcHom (hT i) (l i) (u i)
  let y₀ (i : ι) := cfcHom (hT i) (l i) (v i)
  let x₁ (i : ι) := cfcHom (hT i) (m i) (u i)
  let y₁ (i : ι) := cfcHom (hT i) (m i) (v i)
  let x₂ (i : ι) := cfcHom (hT i) (r i) (u i)
  let y₂ (i : ι) := cfcHom (hT i) (r i) (v i)
  let B := U*V*(W/Z)^(1/2:ℝ)*C^2
  have hW : 0≤W := hZ.le.trans hZW
  have hRatio : 0≤W/Z := div_nonneg hW hZ.le
  have hPoint (i : ι) (hi : i∈Q) : ‖⟪x₂ i,y₂ i⟫_ℂ‖≤B*(sqrt (e i)*sqrt (f i)) := by
    obtain ⟨a,ha,hea⟩ := hTrans₁ i (r i) (hrS i)
    obtain ⟨b,hb,heb⟩ := hTrans₂ i (r i) (hrS i)
    have hNZ (t : spectrum ℝ (T i)) (ht : r i t≠0) : (t:ℝ)∈Set.Icc (4/5 : ℝ) 1 :=
      not_not.mp fun hn=>ht (hrS i t hn)
    have hrAbs (t : spectrum ℝ (T i)) : |r i t|≤1 := by
      rw [abs_of_nonneg (hrB i t).1]
      exact (hrB i t).2
    have h := exceptional_right_pair_with_two_bounded_scales
      (T i) (hT i) (ref₁ i) (ref₂ i) (u i) (v i) (r i)
      hY hZ hYW hZW hU hV hC (fun t=>(hrB i t).1)
      ⟨a,fun t ht=>ha t (hNZ t ht),hea⟩ ⟨b,fun t ht=>hb t (hNZ t ht),heb⟩
      (hGap₁ i) (hGap₂ i) (fun w=>hDil₁ i (r i) w (hrS i) hrAbs)
      (fun w=>hDil₂ i (r i) w (hrS i) hrAbs)
    exact h.trans_eq (by dsimp only [B]; ring)
  have hMass := finite_right_window_pair_mass_from_pointwise Q B E F e f
    (fun i=>‖⟪x₂ i,y₂ i⟫_ℂ‖)
    (by dsimp only [B]; positivity) hE hF he hf (fun i _=>norm_nonneg _)
    hPoint hMass₁ hMass₂
  let R := sqrt ((W/Z)*E*F)
  have hR : 0≤R := sqrt_nonneg _
  have hB : B^2*(E*F)=C^4*(U*V*R)^2 := by
    have hS : R^2=(W/Z)*E*F := sq_sqrt (mul_nonneg (mul_nonneg hRatio hE) hF)
    have hWZ : ((W/Z)^(1/2:ℝ))^2=W/Z := by rw [← sqrt_eq_rpow,sq_sqrt hRatio]
    dsimp only [B]
    simp only [mul_pow,hS,hWZ]
    ring
  have hFinal := h2_three_window_gram_bound_CrossCusp Q u v x₀ y₀ x₁ y₁ x₂ y₂
    hK (pow_nonneg hC 4) hP hL hU hV hR hQ (fun i _=>hp i)
    (fun i _=>hUl i) (fun i _=>hVl i) (fun i _=>hUm i) (fun i _=>hVm i)
    (hMass.trans_eq hB)
  have hC' : sqrt (C^4)=C^2 := by
    rw [show C^4=(C^2)^2 by ring,sqrt_sq (sq_nonneg C)]
  calc
    _ = ∑ i∈Q,‖⟪u i,v i⟫_ℂ‖ := sum_congr rfl fun i hi=>by rw [hGram i hi]
    _ ≤ _ := by rw [hC'] at hFinal; exact hFinal

end H1GramBridge_CrossCusp

namespace H1GramBridge_CrossCusp

open scoped InnerProductSpace

theorem energy_window_atkin_transport {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : E→L[ℂ] H) (A : E≃ₗᵢ[ℂ] E) (B : H≃ₗᵢ[ℂ] H)
    (hJ : ∀ x,J (A x)=B (J x)) :
    let T:=J.comp J.adjoint
    Commute T B.toLinearIsometry.toContinuousLinearMap := by
  intro T
  have hAdj (y : H) : J.adjoint (B y)=A (J.adjoint y) := by
    apply (ext_iff_inner_right ℂ).2
    intro x
    obtain ⟨v,rfl⟩ := A.surjective x
    rw [J.adjoint_inner_left,hJ,A.inner_map_map,B.inner_map_map,J.adjoint_inner_left]
  apply ContinuousLinearMap.ext
  intro y
  change J (J.adjoint (B y))=B (J (J.adjoint y))
  rw [hAdj,hJ]

theorem window_of_commuting_isometry {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T) (A : H≃ₗᵢ[ℂ] H)
    (hAT : Commute T A.toLinearIsometry.toContinuousLinearMap)
    (f : C(spectrum ℝ T,ℝ)) (x : H) :
    cfcHom hT f (A x)=A (cfcHom hT f x) := by
  have h := hT.commute_cfcHom hT hAT f
  exact congrArg (fun P : H→L[ℂ] H => P x) h.eq

end H1GramBridge_CrossCusp

namespace H1GramBridge_CrossCusp

theorem cross_cusp_gram_from_point_spectral_windows {ι : Type*} {H : ι→Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (Q : Finset ι) (T : ∀ i,H i→L[ℂ] H i) (hT : ∀ i,IsSelfAdjoint (T i))
    (hNorm : ∀ i,‖T i‖≤1) (A : ∀ i,H i≃ₗᵢ[ℂ] H i)
    (hAT : ∀ i,Commute (T i) (A i).toLinearIsometry.toContinuousLinearMap)
    (u v ref₁ ref₂ : ∀ i,H i)
    (Gram : ι→ℂ) (hGram : ∀ i∈Q,Gram i = ⟪A i (u i),v i⟫_ℂ)
    (e f : ι→ℝ) {K C P L U V Y Z W E F : ℝ}
    (hK : 0≤K) (hC : 0≤C) (hP : 0≤P) (hL : 0≤L) (hU : 0≤U) (hV : 0≤V)
    (hY : 0<Y) (hZ : 0<Z) (hYW : Y≤W) (hZW : Z≤W)
    (hE : 0≤E) (hF : 0≤F) (he : ∀ i∈Q,0≤e i) (hf : ∀ i∈Q,0≤f i)
    (hMass₁ : (∑ i∈Q,e i)≤E) (hMass₂ : (∑ i∈Q,f i)≤F)
    (hQ : (Q.card:ℝ)≤2*L)
    (hReg₁ : ∀ i, ∃ d>0,∀δ ∈ Set.Ioc (0 : ℝ) d,∀ l m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), let a : ℝ := t;let b:=max 0 (min 1 ((4/5-a)/δ))
        l t=sqrt b ∧ m t=sqrt (1-(b+max 0 (min 1 ((a-4/5)/δ)))))→
      ‖cfcHom (hT i) l (u i)‖^2≤4*K*P*U^2 ∧ ‖cfcHom (hT i) m (u i)‖^2≤4*K*P*U^2)
    (hReg₂ : ∀ i, ∃ d>0,∀δ ∈ Set.Ioc (0 : ℝ) d,∀ l m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), let a : ℝ := t;let b:=max 0 (min 1 ((4/5-a)/δ))
        l t=sqrt b ∧ m t=sqrt (1-(b+max 0 (min 1 ((a-4/5)/δ)))))→
      ‖cfcHom (hT i) l (v i)‖^2≤4*K*P*V^2 ∧ ‖cfcHom (hT i) m (v i)‖^2≤4*K*P*V^2)
    (hTrans₁ : ∀ i (r:C(spectrum ℝ (T i),ℝ)), (∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)→
      ∃ m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), (t : ℝ)∈Set.Icc (4/5 : ℝ) 1→ |m t|≤U*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom (hT i) r (u i)=cfcHom (hT i) (r*m) (ref₁ i))
    (hTrans₂ : ∀ i (r:C(spectrum ℝ (T i),ℝ)), (∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)→
      ∃ m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), (t : ℝ)∈Set.Icc (4/5 : ℝ) 1→ |m t|≤V*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom (hT i) r (v i)=cfcHom (hT i) (r*m) (ref₂ i))
    (hGap₁ : ∀ i (g:C(spectrum ℝ (T i),ℝ)),(∀ t : spectrum ℝ (T i), (t : ℝ)≤16/19 → g t=0)→cfcHom (hT i) g (ref₁ i)=0)
    (hGap₂ : ∀ i (g:C(spectrum ℝ (T i),ℝ)),(∀ t : spectrum ℝ (T i), (t : ℝ)≤16/19 → g t=0)→cfcHom (hT i) g (ref₂ i)=0)
    (hDil₁ : ∀ i (r w:C(spectrum ℝ (T i),ℝ)),(∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)→
      (∀t,|r t|≤1)→(∀t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))→
      ‖cfcHom (hT i) w (ref₁ i)‖≤C*sqrt (e i))
    (hDil₂ : ∀ i (r w:C(spectrum ℝ (T i),ℝ)),(∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)→
      (∀t,|r t|≤1)→(∀t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))→
      ‖cfcHom (hT i) w (ref₂ i)‖≤C*sqrt (f i)) :
    (∑ i∈Q,‖Gram i‖) ≤ (16*K+C^2)*U*V*(L*P+sqrt ((W/Z)*E*F)) := by
  let U' (i : ι) := A i (u i)
  let ref' (i : ι) := A i (ref₁ i)
  have hCom (i : ι) (g : C(spectrum ℝ (T i),ℝ)) (x : H i) :
      cfcHom (hT i) g (A i x)=A i (cfcHom (hT i) g x) :=
    window_of_commuting_isometry (T i) (hT i) (A i) (hAT i) g x
  have hReg' (i : ι) : ∃ d>0,∀δ ∈ Set.Ioc (0 : ℝ) d,∀ l m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), let a : ℝ := t;let b:=max 0 (min 1 ((4/5-a)/δ))
        l t=sqrt b ∧ m t=sqrt (1-(b+max 0 (min 1 ((a-4/5)/δ)))))→
      ‖cfcHom (hT i) l (U' i)‖^2≤4*K*P*U^2 ∧ ‖cfcHom (hT i) m (U' i)‖^2≤4*K*P*U^2 := by
    obtain ⟨d,hd,hr⟩ := hReg₁ i
    refine ⟨d,hd,?_⟩
    intro δ hδ l m h
    simpa only [U',hCom,LinearIsometryEquiv.norm_map] using hr δ hδ l m h
  have hTrans' (i : ι) (r : C(spectrum ℝ (T i),ℝ))
      (hs : ∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0) :
      ∃ m:C(spectrum ℝ (T i),ℝ),
      (∀ t : spectrum ℝ (T i), (t : ℝ)∈Set.Icc (4/5 : ℝ) 1→ |m t|≤U*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
      cfcHom (hT i) r (U' i)=cfcHom (hT i) (r*m) (ref' i) := by
    obtain ⟨m,hm,h⟩ := hTrans₁ i r hs
    refine ⟨m,hm,?_⟩
    calc
      _ = A i (cfcHom (hT i) r (u i)) := hCom i r (u i)
      _ = A i (cfcHom (hT i) (r*m) (ref₁ i)) := congrArg (A i) h
      _ = _ := (hCom i (r*m) (ref₁ i)).symm
  have hGap' (i : ι) (g : C(spectrum ℝ (T i),ℝ))
      (hg : ∀ t : spectrum ℝ (T i), (t : ℝ)≤16/19 → g t=0) : cfcHom (hT i) g (ref' i)=0 := by
    change cfcHom (hT i) g (A i (ref₁ i))=0
    rw [hCom,hGap₁ i g hg,map_zero]
  have hDil' (i : ι) (r w : C(spectrum ℝ (T i),ℝ)) (hr : ∀ t : spectrum ℝ (T i), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)
      (hR : ∀t,|r t|≤1) (hw : ∀t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) :
      ‖cfcHom (hT i) w (ref' i)‖≤C*sqrt (e i) := by
    change ‖cfcHom (hT i) w (A i (ref₁ i))‖≤_
    rw [hCom,LinearIsometryEquiv.norm_map]
    exact hDil₁ i r w hr hR hw
  exact raw_gram_from_point_spectral_windows Q T hT hNorm U' v ref' ref₂ Gram hGram e f
    hK hC hP hL hU hV hY hZ hYW hZW hE hF he hf hMass₁ hMass₂ hQ
    hReg' hReg₂ hTrans' hTrans₂ hGap' hGap₂ hDil' hDil₂

end H1GramBridge_CrossCusp

namespace H1GramBridge_CrossCusp

theorem cross_cusp_common_threshold {ι : Type*} (Q : Finset ι) (V : ι→ℝ→Prop)
    (hV : ∀ i∈Q,∃ d>0,∀δ,0<δ→δ≤d→V i δ) :
    ∃ d>0,∀δ,0<δ→δ≤d→∀ i∈Q,V i δ := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
      exact ⟨1,zero_lt_one,by simp⟩
  | insert i Q _ ih =>
      obtain ⟨a,ha,haV⟩ := hV i (mem_insert_self _ _)
      obtain ⟨b,hb,hbV⟩ := ih (fun j hj=>hV j (mem_insert_of_mem hj))
      refine ⟨min a b,lt_min ha hb,?_⟩
      intro δ hδ hδ' j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact haV δ hδ (hδ'.trans (min_le_left ..))
      · exact hbV δ hδ (hδ'.trans (min_le_right ..)) j hj

theorem cross_cusp_weighted_regular_window {ι : Type*} {H : ι→Type*}
    [∀i,NormedAddCommGroup (H i)] [∀i,InnerProductSpace ℂ (H i)]
    (Q : Finset ι) (x y : ∀i,H i) (m : ι→ℝ) {K P U V : ℝ}
    (hK : 0≤K) (hP : 0≤P) (hU : 0≤U) (hV : 0≤V) (hm : ∀i∈Q,0 ≤ m i)
    (hx : ∀i∈Q,‖x i‖^2≤4*K*P*U^2) (hy : ∀i∈Q,‖y i‖^2≤2*K*V^2*m i) :
    (∑i∈Q,‖⟪x i,y i⟫_ℂ‖) ≤
      (3*K)*U*V*(sqrt ((Q.card:ℝ)*P)*sqrt (∑i∈Q,m i)) := by
  let X := ∑i∈Q,‖x i‖^2
  let Y := ∑i∈Q,‖y i‖^2
  let M := ∑i∈Q,m i
  let C := (3*K)*U*V*(sqrt ((Q.card:ℝ)*P)*sqrt M)
  have hM : 0≤M := sum_nonneg hm
  have hP' : 0≤(Q.card:ℝ)*P := mul_nonneg (Nat.cast_nonneg _) hP
  have hX : X≤(Q.card:ℝ)*(4*K*P*U^2) := by
    have h := sum_le_sum hx
    simpa only [X,sum_const,nsmul_eq_mul] using h
  have hY : Y≤(2*K*V^2)*M := by
    have h := sum_le_sum hy
    rw [← mul_sum] at h
    exact h
  have hXY : X*Y≤((Q.card:ℝ)*(4*K*P*U^2))*((2*K*V^2)*M) :=
    mul_le_mul hX hY (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hCs : C^2=9*K^2*U^2*V^2*((Q.card:ℝ)*P)*M := by
    dsimp only [C]
    simp only [mul_pow,sq_sqrt hP',sq_sqrt hM]
    ring
  refine (h2_finite_level_gram_mass_le_CrossCusp Q x y).trans ?_
  change sqrt (X*Y)≤C
  apply (sq_le_sq₀ (sqrt_nonneg _) hC).1
  rw [sq_sqrt (mul_nonneg (sum_nonneg fun _ _=>sq_nonneg _) (sum_nonneg fun _ _=>sq_nonneg _)),hCs]
  refine hXY.trans ?_
  have hpos : 0≤K^2*U^2*V^2*((Q.card:ℝ)*P)*M := by positivity
  nlinarith only [hpos]

theorem cross_cusp_weighted_three_piece_bound {ι : Type*} {H : ι→Type*}
    [∀i,NormedAddCommGroup (H i)] [∀i,InnerProductSpace ℂ (H i)]
    (Q : Finset ι) (z:ι→ℂ) (x₀ y₀ x₁ y₁ x₂ y₂ : ∀i,H i) (m : ι→ℝ)
    {K B X P U V : ℝ} (hK : 0≤K) (hB : 0≤B) (hP : 0≤P) (hU : 0≤U) (hV : 0≤V)
    (hm : ∀i∈Q,0 ≤ m i)
    (hPart : ∀i∈Q,z i=(⟪x₀ i,y₀ i⟫_ℂ+⟪x₁ i,y₁ i⟫_ℂ)+⟪x₂ i,y₂ i⟫_ℂ)
    (hx₀ : ∀i∈Q,‖x₀ i‖^2≤4*K*P*U^2) (hy₀ : ∀i∈Q,‖y₀ i‖^2≤2*K*V^2*m i)
    (hx₁ : ∀i∈Q,‖x₁ i‖^2≤4*K*P*U^2) (hy₁ : ∀i∈Q,‖y₁ i‖^2≤2*K*V^2*m i)
    (hX : (∑i∈Q,‖⟪x₂ i,y₂ i⟫_ℂ‖) ≤ B*U*V*(sqrt X*sqrt (∑i∈Q,m i))) :
    (∑i∈Q,‖z i‖)≤(6*K+B)*U*V*(sqrt ((Q.card:ℝ)*P)+sqrt X)*sqrt (∑i∈Q,m i) := by
  let A := sqrt ((Q.card:ℝ)*P)
  let E := sqrt X
  let M := sqrt (∑i∈Q,m i)
  have h₀ := cross_cusp_weighted_regular_window Q x₀ y₀ m hK hP hU hV hm hx₀ hy₀
  have h₁ := cross_cusp_weighted_regular_window Q x₁ y₁ m hK hP hU hV hm hx₁ hy₁
  have hEach (i : ι) (hi : i∈Q) :
      ‖z i‖≤(‖⟪x₀ i,y₀ i⟫_ℂ‖+‖⟪x₁ i,y₁ i⟫_ℂ‖)+‖⟪x₂ i,y₂ i⟫_ℂ‖ := by
    rw [hPart i hi]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hsum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib] at hsum
  refine hsum.trans ((add_le_add (add_le_add h₀ h₁) hX).trans ?_)
  change ((3*K)*U*V*(A*M)+(3*K)*U*V*(A*M))+B*U*V*(E*M)≤(6*K+B)*U*V*(A+E)*M
  have ha : 0≤B*U*V*A*M := by dsimp only [A,M]; positivity
  have he : 0≤6*K*U*V*E*M := by dsimp only [E,M]; positivity
  nlinarith only [ha,he]

end H1GramBridge_CrossCusp


open scoped InnerProductSpace
open Finset

namespace H1SpectralBridge

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem inner_cfc_real_symm (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (a : C(spectrum ℝ T, ℝ)) (x y : E) :
    ⟪cfcHom hT a x,y⟫_ℂ = ⟪x,cfcHom hT a y⟫_ℂ := by
  have ha := (cfcHom_predicate (R := ℝ) hT a).adjoint_eq
  simpa only [ha] using
    (ContinuousLinearMap.adjoint_inner_right (cfcHom hT a) x y).symm

theorem cfc_real_comp_apply (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (a b : C(spectrum ℝ T, ℝ)) (x : E) :
    cfcHom hT a (cfcHom hT b x) = cfcHom hT (a*b) x := by
  rw [map_mul] <;> rfl

theorem commuted_window_partition (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (W : E ≃ₗᵢ[ℂ] E) (hW : ∀ (b : C(spectrum ℝ T, ℝ)) x, cfcHom hT b (W x) = W (cfcHom hT b x))
    (a b c : C(spectrum ℝ T,ℝ)) (hp : a*a+b*b+c*c = 1) (u v : E) :
    ⟪u,W v⟫_ℂ =
      ⟪cfcHom hT a u,W (cfcHom hT a v)⟫_ℂ +
      ⟪cfcHom hT b u,W (cfcHom hT b v)⟫_ℂ +
      ⟪cfcHom hT c u,W (cfcHom hT c v)⟫_ℂ := by
  have hi (d : C(spectrum ℝ T,ℝ)) :
      ⟪cfcHom hT d u,W (cfcHom hT d v)⟫_ℂ = ⟪u,cfcHom hT (d*d) (W v)⟫_ℂ := by
    rw [← hW d v,inner_cfc_real_symm T hT,cfc_real_comp_apply T hT]
  rw [hi a,hi b,hi c,← inner_add_right,← inner_add_right]
  have hadd (d e : C(spectrum ℝ T,ℝ)) :
      cfcHom hT d (W v)+cfcHom hT e (W v)=cfcHom hT (d+e) (W v) := by
    rw [map_add] <;> rfl
  rw [hadd,hadd,hp,map_one] <;> rfl

theorem commuted_window_reallocate (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (W : E ≃ₗᵢ[ℂ] E) (hW : ∀ (b : C(spectrum ℝ T, ℝ)) x, cfcHom hT b (W x) = W (cfcHom hT b x))
    (w f k a b : C(spectrum ℝ T,ℝ)) (K : ℝ) (hK : 0≤K)
    (ha : ∀ r,0<a r) (hb : ∀ r,0<b r)
    (hprod : ∀ r,w r≠0 → |f r*k r|≤K*(a r*b r)) (u v : E) :
    ‖⟪cfcHom hT (w*f) u,W (cfcHom hT (w*k) v)⟫_ℂ‖ ≤
      K*‖cfcHom hT (w*a) u‖*‖cfcHom hT (w*b) v‖ := by
  let d : C(spectrum ℝ T,ℝ) :=
    ⟨fun r => (f r*k r)/(a r*b r),
      (f.continuous.mul k.continuous).div (a.continuous.mul b.continuous)
        (fun r => (mul_pos (ha r) (hb r)).ne')⟩
  let m : C(spectrum ℝ T,ℝ) :=
    ⟨fun r => max (-K) (min K (d r)),continuous_const.max (continuous_const.min d.continuous)⟩
  have hm_norm : ‖m‖≤K := (ContinuousMap.norm_le m hK).2 fun r => by
    rw [Real.norm_eq_abs]
    apply abs_le.2
    change -K ≤ max (-K) (min K (d r)) ∧ max (-K) (min K (d r))≤K
    exact ⟨le_max_left _ _,max_le (by linarith only [hK]) (min_le_left _ _)⟩
  have hm (r : spectrum ℝ T) (hr : w r≠0) : m r = d r := by
    have hd : |d r|≤K := by
      change |(f r*k r)/(a r*b r)|≤K
      rw [abs_div,abs_of_pos (mul_pos (ha r) (hb r))]
      exact (div_le_iff₀ (mul_pos (ha r) (hb r))).2 (hprod r hr)
    change max (-K) (min K (d r)) = d r
    rw [min_eq_right (abs_le.mp hd).2,max_eq_right (abs_le.mp hd).1]
  have hfun : (w*f)*(w*k) = (w*a)*(m*(w*b)) := by
    ext r
    change (w r*f r)*(w r*k r) = (w r*a r)*(m r*(w r*b r))
    by_cases hr : w r=0
    · simp only [hr,zero_mul,mul_zero]
    · rw [hm r hr]
      change (w r*f r)*(w r*k r) = (w r*a r)*((f r*k r)/(a r*b r)*(w r*b r))
      field_simp [(ha r).ne',(hb r).ne'] <;> ring
  have hinner :
      ⟪cfcHom hT (w*f) u,W (cfcHom hT (w*k) v)⟫_ℂ =
        ⟪cfcHom hT (w*a) u,cfcHom hT m (W (cfcHom hT (w*b) v))⟫_ℂ := by
    calc
      _ = ⟪u,cfcHom hT ((w*f)*(w*k)) (W v)⟫_ℂ := by
        rw [← hW (w*k) v,inner_cfc_real_symm T hT,cfc_real_comp_apply T hT]
      _ = ⟪u,cfcHom hT ((w*a)*(m*(w*b))) (W v)⟫_ℂ := by rw [hfun]
      _ = _ := by
        rw [← cfc_real_comp_apply T hT (w*a),← cfc_real_comp_apply T hT m,hW (w*b) v]
        exact (inner_cfc_real_symm T hT (w*a) u _).symm
  have hop : ‖cfcHom hT m‖≤K := by
    rw [norm_cfcHom T m hT]
    exact hm_norm
  rw [hinner]
  calc
    _ ≤ ‖cfcHom hT (w*a) u‖*‖cfcHom hT m (W (cfcHom hT (w*b) v))‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖cfcHom hT (w*a) u‖*(K*‖cfcHom hT (w*b) v‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hi := (cfcHom hT m).le_opNorm (W (cfcHom hT (w*b) v))
      rw [W.norm_map] at hi
      exact hi.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    _ = _ := by ring

end

theorem sum_window_bound {ι : Type*} (Q : Finset ι) (A B C K : ℝ)
    (hC : 0≤C) (hK : 0≤K) (x u v w : ι→ℂ) (m n : ι→ℝ)
    (h : ∀ i∈Q,x i=u i+v i+w i)
    (huv : ∀ i∈Q,‖u i‖+‖v i‖≤C)
    (hR : ∀ i∈Q,‖w i‖≤K*(m i*n i))
    (hm : (∑ i∈Q,m i^2)≤A) (hn : (∑ i∈Q,n i^2)≤B) :
    (∑ i∈Q,‖x i‖)≤(Q.card:ℝ)*C+K*(Real.sqrt A*Real.sqrt B) := by
  have hs : (∑ i∈Q,m i*n i)≤Real.sqrt A*Real.sqrt B := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Q m n).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt hm) (Real.sqrt_le_sqrt hn)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ i∈Q,(C+K*(m i*n i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [h i hi]
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (huv i hi)) (hR i hi))
    _ = (Q.card:ℝ)*C+K*(∑ i∈Q,m i*n i) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hs hK) _

theorem weighted_product_rpow {x y u v C D z f g : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hu : 0≤u) (hv : 0≤v) (hC : 0≤C) (hD : 0≤D)
    (hz : 0≤z) (hxy : x*y≤u*v) (hf : |f|≤C*x^z) (hg : |g|≤D*y^z) :
    |f*g|≤(C*D)*(u^z*v^z) := by
  calc
    |f*g| = |f| * |g| := abs_mul f g
    _ ≤ (C*x^z)*(D*y^z) :=
      mul_le_mul hf hg (abs_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hx _))
    _ = (C*D)*(x*y)^z := by rw [Real.mul_rpow hx hy]; ring
    _ ≤ (C*D)*(u*v)^z :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hx hy) hxy hz) (mul_nonneg hC hD)
    _ = _ := by rw [Real.mul_rpow hu hv]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem commuted_window_cutoff_bound (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (W : E ≃ₗᵢ[ℂ] E) (hW : ∀ (d : C(spectrum ℝ T, ℝ)) x, cfcHom hT d (W x) = W (cfcHom hT d x))
    (l m w f k a b : C(spectrum ℝ T,ℝ)) (hp : l*l+m*m+w*w=1)
    (u v u₀ v₀ : E) (L M K : ℝ) (hK : 0≤K)
    (hl : ‖⟪cfcHom hT l u,W (cfcHom hT l v)⟫_ℂ‖≤L)
    (hm : ‖⟪cfcHom hT m u,W (cfcHom hT m v)⟫_ℂ‖≤M)
    (h₁ : cfcHom hT w u = cfcHom hT (w*f) u₀)
    (h₂ : cfcHom hT w v = cfcHom hT (w*k) v₀)
    (ha : ∀ r,0<a r) (hb : ∀ r,0<b r)
    (hprod : ∀ r,w r≠0 → |f r*k r|≤K*(a r*b r)) :
    ‖⟪u,W v⟫_ℂ‖≤L+M+K*‖cfcHom hT (w*a) u₀‖*‖cfcHom hT (w*b) v₀‖ := by
  rw [commuted_window_partition T hT W hW l m w hp u v]
  rw [h₁,h₂]
  have hWb := commuted_window_reallocate T hT W hW w f k a b K hK ha hb hprod u₀ v₀
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hl hm)) hWb)

end

end H1SpectralBridge


open Real Set
open scoped BigOperators

namespace H1GramBridge_CrossCusp

theorem cross_reference_grid_scales {ε : ℝ} (hε : 0<ε) :
    ∃ n:ℕ,∀ (P L Y:ℝ),1≤P→P≤L→
      let b:=L/P
      let k:=((n:ℝ)+1)⁻¹
      let Z₁:=P*b^(2-k)
      let Z₂:=max 1 (Y^2*P/L^2)
      1≤Z₁ ∧ 1≤Z₂ ∧ Y^2≤Z₁*Z₂*b^k ∧ b^k≤(L*P)^(ε/2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  refine ⟨n,?_⟩
  intro P L Y hP hPL b k Z₁ Z₂
  have hP₀ : 0<P := zero_lt_one.trans_le hP
  have hL₀ : 0<L := hP₀.trans_le hPL
  have hb : 1≤b := (one_le_div hP₀).2 hPL
  have hb₀ : 0<b := zero_lt_one.trans_le hb
  have hDen : 0<(n:ℝ)+1 := by positivity
  have hDen₁ : 1≤(n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hk0 : 0≤k := inv_nonneg.mpr hDen.le
  have hk1 : k≤1 := by
    dsimp only [k]
    rw [← one_div]
    exact (div_le_one hDen).2 hDen₁
  have hkε : k≤ε/2 := by
    dsimp only [k]
    rw [← one_div,div_le_iff₀ hDen]
    have h := (div_lt_iff₀ hε).1 hn
    nlinarith only [h,hε]
  have h₁ : 1≤Z₁ := by
    dsimp only [Z₁]
    exact hP.trans (le_mul_of_one_le_right hP₀.le (one_le_rpow hb (by linarith only [hk1])))
  have h₂ : 1≤Z₂ := le_max_left _ _
  have hPow : b^(2-k)*b^k=b^2 := by
    rw [← Real.rpow_add hb₀,sub_add_cancel]
    exact Real.rpow_two _
  have hB : Z₁*b^k=L^2/P := by
    dsimp only [Z₁]
    rw [mul_assoc,hPow]
    dsimp only [b]
    field_simp [hP₀.ne'] <;> ring
  have hScale : Y^2≤Z₁*Z₂*b^k := by
    calc
      _ = (Y^2*P/L^2)*(L^2/P) := by
        field_simp [hP₀.ne',hL₀.ne'] <;> ring
      _ ≤ Z₂*(L^2/P) := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_nonneg (sq_nonneg _) hP₀.le)
      _ = _ := by rw [← hB]; ring
  have hbLP : b≤L*P := by
    apply (div_le_iff₀ hP₀).2
    have hP₂ : (1:ℝ)≤P^2 := one_le_pow₀ hP
    calc
      L = L*1 := by ring
      _ ≤ L*(P^2) := mul_le_mul_of_nonneg_left hP₂ hL₀.le
      _ = _ := by ring
  have hLoss : b^k≤(L*P)^(ε/2) := by
    have hLP : 1≤L*P := hb.trans hbLP
    exact (rpow_le_rpow hb₀.le hbLP hk0).trans (rpow_le_rpow_of_exponent_le hLP hkε)
  exact ⟨h₁,h₂,hScale,hLoss⟩

theorem bessel_order_le_half_on_right_window {r : ℝ} (hr : r≤1) :
    sqrt (5/4-(max r (1/2))⁻¹)≤1/2 := by
  have hx : 0 < max r (1/2) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right _ _)
  have hy : max r (1/2)≤1 := max_le hr (by norm_num)
  have hrec : 1≤(max r (1/2))⁻¹ := by
    rw [← one_div]
    exact (one_le_div hx).2 hy
  calc
    _ ≤ sqrt (1/4) := sqrt_le_sqrt (by linarith only [hrec])
    _ = 1/2 := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ)≤1/2)).1
      rw [sq_sqrt (by norm_num)]
      norm_num

theorem weighted_bessel_cross_scale {r Y X Z b : ℝ}
    (hr : r≤1) (hY : 0<Y) (hX : 0<X) (hZ : 0<Z) (hb : 1≤b)
    (hScale : Y^2≤X*Z*b) :
    let ν:=sqrt (5/4-(max r (1/2))⁻¹)
    (Y^ν)*(Y^ν)≤(X^ν)*(Z^ν)*sqrt b := by
  intro ν
  have hν₀ : 0≤ν := sqrt_nonneg _
  have hν₁ : ν≤1/2 := bessel_order_le_half_on_right_window hr
  have hRed : b^ν ≤ sqrt b := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hb hν₁
  calc
    _ = (Y^2)^ν := by rw [pow_two,mul_rpow hY.le hY.le]
    _ ≤ (X*Z*b)^ν := rpow_le_rpow (sq_nonneg _) hScale hν₀
    _ = (X^ν)*(Z^ν)*b^ν := by
      rw [mul_rpow (mul_nonneg hX.le hZ.le) (zero_le_one.trans hb),mul_rpow hX.le hZ.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hRed (mul_nonneg (rpow_nonneg hX.le _) (rpow_nonneg hZ.le _))

end H1GramBridge_CrossCusp


namespace H1GramBridge_CrossCusp

open Finset Real Set
open scoped BigOperators InnerProductSpace

theorem exceptional_atkin_window_real_scales {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T) (W : H≃ₗᵢ[ℂ] H)
    (hW : ∀ (d : C(spectrum ℝ T, ℝ)) x, cfcHom hT d (W x)=W (cfcHom hT d x))
    (u v ref₁ ref₂ : H) (r m n : C(spectrum ℝ T,ℝ))
    {U V X Z Y b : ℝ} (hU : 0≤U) (hV : 0≤V) (hX : 0<X) (hZ : 0<Z) (hY : 0<Y) (hb : 1≤b)
    (hScale : Y^2≤X*Z*b) (hr : ∀ t,r t≠0→(t:ℝ)∈Set.Icc (4/5 : ℝ) 1)
    (hm : ∀ t,r t≠0→|m t|≤U*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))
    (hn : ∀ t,r t≠0→|n t|≤V*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)))
    (hu : cfcHom hT r u=cfcHom hT (r*m) ref₁)
    (hv : cfcHom hT r v=cfcHom hT (r*n) ref₂) :
    let a (R:ℝ) (hR:0<R) : C(spectrum ℝ T,ℝ) :=
      ⟨fun t=>R^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)),
       continuous_const.rpow (continuous_bessel_coordinate.comp continuous_subtype_val) (fun _=>Or.inl hR.ne')⟩
    ‖⟪cfcHom hT r u,W (cfcHom hT r v)⟫_ℂ‖ ≤
      (U*V*sqrt b)*‖cfcHom hT (r*a X hX) ref₁‖*‖cfcHom hT (r*a Z hZ) ref₂‖ := by
  intro a
  rw [hu,hv]
  refine H1SpectralBridge.commuted_window_reallocate T hT W hW r m n (a X hX) (a Z hZ)
    (U*V*sqrt b) (by positivity) (fun _=>rpow_pos_of_pos hX _) (fun _=>rpow_pos_of_pos hZ _) ?_ ref₁ ref₂
  intro t ht
  let ν := sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)
  have hscale : (Y^ν)*(Y^ν)≤(X^ν)*(Z^ν)*sqrt b :=
    weighted_bessel_cross_scale (hr t ht).2 hY hX hZ hb hScale
  change |m t*n t|≤(U*V*sqrt b)*(X^ν*Z^ν)
  rw [abs_mul]
  calc
    _ ≤ (U*Y^ν)*(V*Y^ν) := mul_le_mul (hm t ht) (hn t ht) (abs_nonneg _)
      (mul_nonneg hU (rpow_nonneg hY.le _))
    _ = (U*V)*((Y^ν)*(Y^ν)) := by ring
    _ ≤ (U*V)*((X^ν)*(Z^ν)*sqrt b) := mul_le_mul_of_nonneg_left hscale (mul_nonneg hU hV)
    _ = _ := by ring

theorem exceptional_cross_reference_aggregate {ι : Type*}
    (Q : Finset ι) (x y m z : ι→ℝ) {U V P L b ε C₁ C₂ M N Z : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hP : 0<P) (hL : 0<L) (hb : 1≤b)
    (hbLoss : b≤(L*P)^(ε/2)) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (hM : 0≤M)
    (hx : ∀i∈Q,0≤x i) (hy : ∀i∈Q,0≤y i) (hm : ∀i∈Q,0 ≤ m i) (hz : ∀i∈Q,0≤z i)
    (hPoint : ∀i∈Q,z i≤(U*V*sqrt b)*(sqrt (x i)*sqrt (y i)))
    (hFirst : (∑i∈Q,x i)≤C₁*M*(L*P)*(L*P)^(ε/2))
    (hSecond : ∀i∈Q,y i≤C₂*(1+sqrt (N*Z/L))*(1+sqrt (N/L))*m i) :
    (∑i∈Q,z i)^2 ≤
      (C₁*C₂)*(U*V)^2*(M*(L*P)*(L*P)^ε*(1+sqrt (N*Z/L))*(1+sqrt (N/L)))*(∑i∈Q,m i) := by
  let vol := L*P
  let A := C₁*M*vol
  let D := C₂*(1+sqrt (N*Z/L))*(1+sqrt (N/L))*(∑i∈Q,m i)
  have hVol : 0<vol := mul_pos hL hP
  have hA : 0≤A := by dsimp only [A]; positivity
  have hsm : 0≤∑i∈Q,m i := sum_nonneg hm
  have hD : 0≤D := by dsimp only [D]; positivity
  have hb₀ : 0≤b := zero_le_one.trans hb
  have hSecond' : (∑i∈Q,y i)≤D := by
    have he := sum_le_sum hSecond
    rw [← mul_sum] at he
    exact he
  have hC := finite_right_window_pair_mass_from_pointwise Q (U*V*sqrt b)
    (A*vol^(ε/2)) D x y z (by positivity) (mul_nonneg hA (rpow_nonneg hVol.le _)) hD
    hx hy hz hPoint hFirst hSecond'
  calc
    _ ≤ (U*V*sqrt b)^2*((A*vol^(ε/2))*D) := hC
    _ = ((U*V)^2*A*D)*(b*vol^(ε/2)) := by rw [mul_pow,sq_sqrt hb₀]; ring
    _ ≤ ((U*V)^2*A*D)*(vol^(ε/2)*vol^(ε/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbLoss (rpow_nonneg hVol.le _)) (by positivity)
    _ = _ := by
      rw [← rpow_add hVol,show ε/2+ε/2=ε by ring]
      dsimp only [vol,A,D]
      ring

end H1GramBridge_CrossCusp

open Filter MeasureTheory Real Set Function
open scoped Topology Interval ContDiff



open Finset Real Set
open scoped BigOperators

namespace H1GramBridge_CrossCusp

theorem literal_radial_dilation_log {Y : ℝ} (hY : 0<Y)
    (f w : ℝ→ℝ) (he : ∀ x,f x=sqrt x*w (log x)) (x : ℝ) :
    f (Y*x)/sqrt Y=sqrt x*w (log x+log Y) := by
  rw [he]
  by_cases hx : 0<x
  · rw [log_mul hY.ne' hx.ne',add_comm (log Y),sqrt_mul hY.le]
    have hs : sqrt Y≠0 := (sqrt_pos.2 hY).ne'
    field_simp [hs] <;> ring
  · have hX : Y*x≤0 := mul_nonpos_of_nonneg_of_nonpos hY.le (le_of_not_gt hx)
    rw [sqrt_eq_zero_of_nonpos hX,sqrt_eq_zero_of_nonpos (le_of_not_gt hx),zero_mul,zero_mul,zero_div]

theorem negative_interval_embedding_facts (A : ℤ) (N : ℕ) (P : ℝ)
    (hP : 0<P) (hN : ∀ i∈range N,((A+(i:ℤ)).natAbs:ℝ)∈Icc P (2*P)) :
    let e : ℕ↪ℤ := ⟨fun i => -(A + (i : ℤ)), fun i j hij => by
      change -(A + (i : ℤ)) = -(A + (j : ℤ)) at hij
      omega⟩
    let I := (range N).map e
    I.card=N ∧ (∀ n∈I,n≠0∧(n.natAbs:ℝ)∈Icc P (2*P)) ∧
      ∀ (G : ℤ→ℂ),(∑ n∈I,G n)=∑ i∈range N,G (-(A+(i:ℤ))) := by
  intro e I
  have hc : I.card=N := by simp only [I,card_map,card_range]
  refine ⟨hc,?_,?_⟩
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_map.1 hn
    have he : ((e i).natAbs:ℝ)∈Icc P (2*P) := by
      change ((-(A + (i : ℤ))).natAbs : ℝ) ∈ Set.Icc P (2 * P)
      simpa only [Int.natAbs_neg] using hN i hi
    exact ⟨Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le he.1)),he⟩
  · intro G
    rw [show I=(range N).map e from rfl,sum_map]
    rfl

theorem four_regular_mass_bound {q : ℕ} {K P L U N : ℝ}
    (hK : 0≤K) (hq : 0<q) (hPL : P≤L) (hLq : L≤(q:ℝ))
    (hN : N≤2*P) (hN₀ : 0≤N) :
    K*U^2*(1+P/(q:ℝ))*N≤(4*K*P)*U^2 := by
  have hPq : P/(q:ℝ)≤1 := (div_le_one (Nat.cast_pos.2 hq)).2 (hPL.trans hLq)
  calc
    _ ≤ K*U^2*2*(2*P) := mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith only [hPq]) (mul_nonneg hK (sq_nonneg _)))
      hN hN₀ (by positivity)
    _ = _ := by ring

theorem log_window_scale_widen {M U Y W : ℝ}
    (hM : 0≤M) (hY : 1≤Y) (hYW : Y≤W)
    (hU : U=M*(1+log W)) :
    0≤U ∧ M*(1+log Y)≤U ∧ (M*(1+log Y))^2≤U^2 := by
  have hL : 0 ≤ log Y := log_nonneg hY
  have hL' : log Y ≤ log W := log_le_log (zero_lt_one.trans_le hY) hYW
  have hMH : 0≤M*(1+log Y) := mul_nonneg hM (add_nonneg zero_le_one hL)
  have hW : M*(1+log Y)≤U :=
    hU.symm ▸ mul_le_mul_of_nonneg_left (add_le_add_right hL' 1) hM
  exact ⟨hMH.trans hW,hW,pow_le_pow_left₀ hMH hW 2⟩

end H1GramBridge_CrossCusp


open UpperHalfPlane MatrixGroups ModularGroup Matrix Matrix.SpecialLinearGroup MeasureTheory Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff MatrixGroups Interval InnerProductSpace

namespace H1GramBridge_CrossCusp

theorem gamma0_periodization_phase_and_range
    (q : ℕ) (n : ℤ) (f : ℝ→ℝ) (z : ℍ) :
    let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
    let G:=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
    let U:Subgroup G:=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
    ∀ τ:Multiplicative ℤ→*G,τ.range=U→
    (∑' j:G⧸U,let x:=j.out⁻¹•z;
      (f (n.natAbs*x.im):ℂ)*Complex.exp (2*π*Complex.I*n*x.re)/(sqrt (n.natAbs:ℝ):ℂ)) =
    (∑' j:G⧸τ.range,let x:=j.out⁻¹•z;
      (f (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/(sqrt (n.natAbs:ℝ):ℂ)) := by
  intro A G U τ hτ
  rw [hτ]
  refine tsum_congr fun j=> ?_
  let x : ℍ := j.out⁻¹ • z
  refine congrArg (fun θ : ℂ=>(f (n.natAbs*x.im):ℂ)*Complex.exp θ/(sqrt (n.natAbs:ℝ):ℂ)) ?_
  push_cast <;> ring

theorem gamma0_lifted_log_radial_phase
    (q : ℕ) (I : Finset ℤ) (Y : ℝ) (hY : 0<Y) (f w : ℝ→ℝ)
    (hfw : ∀ x,f x=sqrt x*w (log x)) (z : ℍ) :
    let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
    let G:=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
    ∀ τ:Multiplicative ℤ→*G,
    (∑' j:G⧸τ.range,let x:=j.out⁻¹•z; ∑ n∈I,
      ((f (Y*(n.natAbs*x.im))/sqrt Y:ℝ):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/(sqrt (n.natAbs:ℝ):ℂ)) =
    (∑' j:G⧸τ.range,let x:=j.out⁻¹•z; ∑ n∈I,
      ((sqrt (n.natAbs*x.im)*w (log (n.natAbs*x.im)+log Y):ℝ):ℂ)*
      Complex.exp (n*(2*π*Complex.I)*x.re)/(sqrt (n.natAbs:ℝ):ℂ)) := by
  intro A G τ
  refine tsum_congr fun j=> ?_
  dsimp only
  refine Finset.sum_congr rfl fun n _=> ?_
  rw [literal_radial_dilation_log hY f w hfw]

theorem gamma0_lifted_unit_scale_phase
    (q : ℕ) (n : ℤ) (f : ℝ→ℝ) (z : ℍ) :
    let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
    let G:=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
    let U:Subgroup G:=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
    ∀ τ:Multiplicative ℤ→*G,τ.range=U→
    (∑' j:G⧸U,let x:=j.out⁻¹•z;
      (f (1*(n.natAbs*x.im))/sqrt (1:ℝ):ℂ)*Complex.exp (2*π*Complex.I*n*x.re)/(sqrt (n.natAbs:ℝ):ℂ)) =
    (∑' j:G⧸τ.range,let x:=j.out⁻¹•z;
      (f (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/(sqrt (n.natAbs:ℝ):ℂ)) := by
  intro A G U τ hτ
  simpa only [one_mul,sqrt_one,Complex.ofReal_one,div_one] using
    (gamma0_periodization_phase_and_range q n f z τ hτ)

end H1GramBridge_CrossCusp

open Finset Real
open scoped BigOperators
namespace H1GramBridge_CrossCusp
noncomputable section
private theorem prefix_summationByParts {E : Type*} [AddCommGroup E] [Module ℂ E]
    (w : ℕ → ℂ) (v : ℕ → E) (I : ℕ) :
    (∑ i ∈ range I, w i • v i) = w I • (∑ i ∈ range I, v i) +
      ∑ i ∈ range I, (w i-w (i+1)) • (∑ j ∈ range (i+1), v j) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [sum_range_succ (fun i => w i • v i),ih,
      sum_range_succ (fun i => (w i-w (i+1)) • (∑ j ∈ range (i+1),v j)),sum_range_succ v]
    module
private theorem squared_weighted_norm_sum_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (z : ι → ℂ) (v : ι → E) (B : ι → ℝ) (hB : ∀ i ∈ s, ‖z i‖ ≤ B i) :
    ‖∑ i ∈ s,z i • v i‖^2 ≤ (∑ i ∈ s,B i)*(∑ i ∈ s,B i*‖v i‖^2) := by
  have h₀ (i : ι) (hi : i ∈ s) : 0 ≤ B i := (norm_nonneg _).trans (hB i hi)
  let K := ∑ i ∈ s,B i*‖v i‖
  have hK : ‖∑ i ∈ s,z i • v i‖ ≤ K := (norm_sum_le _ _).trans (sum_le_sum (fun i hi => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB i hi) (norm_nonneg _)))
  have hEq : K = ∑ i ∈ s,sqrt (B i)*(sqrt (B i)*‖v i‖) := by
    apply sum_congr rfl
    intro i hi
    rw [← mul_assoc,mul_self_sqrt (h₀ i hi)]
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => sqrt (B i)) (fun i => sqrt (B i)*‖v i‖)
  have h₁ : (∑ i ∈ s,(sqrt (B i))^2) = ∑ i ∈ s,B i := sum_congr rfl (fun i hi => sq_sqrt (h₀ i hi))
  have h₂ : (∑ i ∈ s,(sqrt (B i)*‖v i‖)^2) = ∑ i ∈ s,B i*‖v i‖^2 :=
    sum_congr rfl (fun i hi => by rw [mul_pow,sq_sqrt (h₀ i hi)])
  rw [h₁,h₂,← hEq] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) hK 2).trans hc
theorem interval_weighted_norm_family_le {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (Q : Finset ι) (I : ℕ) (v : (q : ι) → ℕ → E q) (w : ι → ℕ → ℂ)
    (B : ℕ → ℝ) {K : ℝ} (hB : ∀ q ∈ Q, ∀ j ∈ range I, ‖w q j-w q (j+1)‖ ≤ B j)
    (hEnd : ∀ q ∈ Q, w q I = 0)
    (hPrefix : ∀ j ∈ range I, (∑ q ∈ Q, ‖∑ i ∈ range (j+1), v q i‖^2) ≤ K) :
    (∑ q ∈ Q, ‖∑ i ∈ range I, w q i • v q i‖^2) ≤ (∑ i ∈ range I,B i)^2*K := by
  by_cases hQ : Q.Nonempty
  · obtain ⟨q₀,hq₀⟩ := hQ
    have hB₀ (i : ℕ) (hi : i ∈ range I) : 0 ≤ B i := (norm_nonneg _).trans (hB q₀ hq₀ i hi)
    calc
      _ ≤ ∑ q ∈ Q,(∑ i ∈ range I,B i)*(∑ j ∈ range I,B j*‖∑ i ∈ range (j+1),v q i‖^2) := by
        apply sum_le_sum
        intro q hq
        rw [prefix_summationByParts,hEnd q hq,zero_smul,zero_add]
        exact squared_weighted_norm_sum_le _ _ _ _ (hB q hq)
      _ = (∑ i ∈ range I,B i)*(∑ j ∈ range I,B j*(∑ q ∈ Q,‖∑ i ∈ range (j+1),v q i‖^2)) := by
        rw [← mul_sum,sum_comm (s := Q) (t := range I)]
        simp only [mul_sum]
      _ ≤ (∑ i ∈ range I,B i)*(∑ j ∈ range I,B j*K) := mul_le_mul_of_nonneg_left
        (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hPrefix j hj) (hB₀ j hj))) (sum_nonneg hB₀)
      _ = _ := by rw [← sum_mul,pow_two,mul_assoc]
  · have he : Q = ∅ := not_nonempty_iff_eq_empty.1 hQ
    have hI : I = 0 ∨ 0 ∈ range I := by
      by_cases h : I = 0
      · exact Or.inl h
      · exact Or.inr (mem_range.2 (Nat.pos_of_ne_zero h))
    rcases hI with hI | hI
    · simp [he,hI]
    · have hK := hPrefix 0 hI
      rw [he,sum_empty] at hK
      simpa only [he,sum_empty] using mul_nonneg (sq_nonneg (∑ i ∈ range I,B i)) hK

theorem reference_mass_lift_over_factor_fibers {ι κ : Type*} [DecidableEq κ]
    (T : Finset ι) (Q : Finset κ) (level : ι→κ) (f : κ→ℝ) (M : ℝ)
    (hLevel : ∀i∈T,level i∈Q)
    (hFiber : ∀q∈Q,((T.filter (fun i=>level i=q)).card:ℝ)≤M)
    (hf : ∀q∈Q,0≤f q) :
    (∑i∈T,f (level i))≤M*(∑q∈Q,f q) := by
  rw [← sum_fiberwise_of_maps_to (t:=Q) hLevel (fun i=>f (level i)),mul_sum]
  apply sum_le_sum
  intro q hq
  calc
    _ = ∑ _i∈T.filter (fun i=>level i=q),f q := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = ((T.filter (fun i=>level i=q)).card:ℝ)*f q := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hFiber q hq) (hf q hq)

theorem reference_prefix_variation_budget {ι κ : Type*} [DecidableEq κ] {E : κ→Type*}
    [∀q,NormedAddCommGroup (E q)] [∀q,NormedSpace ℂ (E q)]
    (T : Finset ι) (Q : Finset κ) (level : ι→κ) (v : ∀q,ℕ→E q)
    (w : ι→ℕ→ℂ) (B : ℕ→ℝ) (I : ℕ) {M K : ℝ}
    (hM : 0≤M) (hLevel : ∀i∈T,level i∈Q)
    (hFiber : ∀q∈Q,((T.filter (fun i=>level i=q)).card:ℝ)≤M)
    (hW : ∀i∈T,∀j∈range I,‖w i j-w i (j+1)‖≤B j)
    (hEnd : ∀i∈T,w i I=0)
    (hPrefix : ∀j∈range I,(∑q∈Q,‖∑k∈range (j+1),v q k‖^2)≤K) :
    (∑i∈T,‖∑j∈range I,w i j • v (level i) j‖^2)≤M*(∑j∈range I,B j)^2*K := by
  have hp (j : ℕ) (hj : j∈range I) :
      (∑i∈T,‖∑k∈range (j+1),v (level i) k‖^2)≤M*K :=
    (reference_mass_lift_over_factor_fibers T Q level
      (fun q=>‖∑k∈range (j+1),v q k‖^2) M hLevel hFiber (fun _ _=>sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hPrefix j hj) hM)
  have h := interval_weighted_norm_family_le T I (fun i=>v (level i)) w B hW hEnd hp
  exact h.trans_eq (by ring)


end
end H1GramBridge_CrossCusp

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

open UpperHalfPlane MatrixGroups ModularGroup Matrix Matrix.SpecialLinearGroup
open Filter Finset Real MeasureTheory
open scoped Classical MatrixGroups ComplexConjugate ContDiff InnerProductSpace BigOperators Interval Pointwise

namespace H1GramBridge_CrossCusp
noncomputable section

theorem actual_atkin_matrix_exists {r s : ℕ} (hr : 0<r) {a b : ℤ}
    (h : (r:ℤ)*a+s*b=1) :
    ∃ W:SL(2,ℝ),(W:Matrix (Fin 2) (Fin 2) ℝ)
      =!![sqrt (r:ℝ),-(b:ℝ)/sqrt (r:ℝ);(s:ℝ)*sqrt (r:ℝ),(a:ℝ)*sqrt (r:ℝ)] := by
  let t := sqrt (r:ℝ)
  have ht : 0<t := sqrt_pos.2 (Nat.cast_pos.2 hr)
  have ht₂ : t^2=(r:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have hh : (r:ℝ)*(a:ℝ)+(s:ℝ)*(b:ℝ)=1 := by exact_mod_cast h
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![t,-(b:ℝ)/t;(s:ℝ)*t,(a:ℝ)*t]
  have hDet : W.det=1 := by
    rw [Matrix.det_fin_two]
    change t*((a:ℝ)*t)-(-(b:ℝ)/t)*((s:ℝ)*t)=1
    calc
      _ = t^2*(a:ℝ)+(s:ℝ)*(b:ℝ) := by field_simp [ht.ne'] <;> ring
      _ = _ := by rw [ht₂]; exact hh
  exact ⟨⟨W,hDet⟩,rfl⟩

theorem atkin_literal_mobius_coordinates {r s:ℕ} (hr : 0<r) (z : ℍ)
    (W : SL(2,ℝ)) (hW : (W:Matrix (Fin 2) (Fin 2) ℝ) =
      !![sqrt (r:ℝ),-(r.gcdB s:ℝ)/sqrt (r:ℝ);(s:ℝ)*sqrt (r:ℝ),(r.gcdA s:ℝ)*sqrt (r:ℝ)]) :
    W • z = ofComplex (((r:ℂ)*z-(r.gcdB s:ℂ))/(((r*s:ℕ):ℂ)*z+(r:ℂ)*(r.gcdA s:ℂ))) := by
  have hMob : ((W • z : ℍ):ℂ) =
      ((↑(sqrt (r:ℝ)):ℂ)*z + (↑(-(r.gcdB s:ℝ)/sqrt (r:ℝ)):ℂ)) /
      ((↑((s:ℝ)*sqrt (r:ℝ)):ℂ)*z + (↑((r.gcdA s:ℝ)*sqrt (r:ℝ)):ℂ)) := by
    rw [coe_specialLinearGroup_apply]
    let M : Matrix (Fin 2) (Fin 2) ℝ := W.val
    change ((↑(M 0 0):ℂ)*z+(↑(M 0 1):ℂ))/((↑(M 1 0):ℂ)*z+(↑(M 1 1):ℂ))=_
    have hM : M = _ := hW
    rw [hM]
    rfl
  have hC : ((W • z : ℍ):ℂ) =
      ((r:ℂ)*z-(r.gcdB s:ℂ))/(((r*s:ℕ):ℂ)*z+(r:ℂ)*(r.gcdA s:ℂ)) := by
    rw [hMob]
    simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_intCast,Complex.ofReal_natCast,Nat.cast_mul]
    let t : ℂ := (sqrt (r:ℝ):ℂ)
    have ht : t≠0 := by
      change (sqrt (r:ℝ):ℂ)≠0
      exact_mod_cast (sqrt_pos.2 (Nat.cast_pos.2 hr)).ne'
    have ht₂ : t*t=(r:ℂ) := by
      simp only [t,← Complex.ofReal_mul,mul_self_sqrt (Nat.cast_nonneg r),Complex.ofReal_natCast]
    change (t*z+ -(r.gcdB s:ℂ)/t)/((s:ℂ)*t*z+(r.gcdA s:ℂ)*t) = _
    calc
      _ = (t*(t*z+ -(r.gcdB s:ℂ)/t))/(t*((s:ℂ)*t*z+(r.gcdA s:ℂ)*t)) :=
        (mul_div_mul_left _ _ ht).symm
      _ = _ := by
        congr 1
        · calc
            _ = (t*t)*z-(r.gcdB s:ℂ) := by field_simp [ht] <;> ring
            _ = _ := by rw [ht₂]
        · calc
            _ = (t*t)*((s:ℂ)*z+(r.gcdA s:ℂ)) := by ring
            _ = _ := by rw [ht₂]; ring
  rw [← hC, UpperHalfPlane.ofComplex_apply]

theorem spectral_coordinate_projection_unique {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (E : Submodule ℂ V) (S : Submodule ℂ H) (p : V→L[ℂ] H) (J K : E→L[ℂ] S)
    (hJ : ∀x,(J x).val=p x.val) (hK : ∀x,(K x).val=p x.val) :
    J=K := by
  apply ContinuousLinearMap.ext
  intro x
  exact Subtype.ext ((hJ x).trans (hK x).symm)

theorem effective_translation_coordinate_unique {A : Type*} [Group A] (G : Subgroup A)
    (τ σ : Multiplicative ℤ→*G) (t : A)
    (ht : ∀k,(τ k:A)=t^k.toAdd) (hs : ∀k,(σ k:A)=t^k.toAdd) :
    τ=σ := by
  apply MonoidHom.ext
  intro k
  exact Subtype.ext ((ht k).trans (hs k).symm)

set_option maxHeartbeats 3000000 in
theorem atkin_value_data_gives_ordinary
    (hAtkin : 
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃i:A.range⧸G q,i.out⁻¹•fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹•z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 ∀r s:ℕ,0<r→0<s→∀a b:ℤ,(r:ℤ)*a+s*b=1→let q:=r*s
 ∀W:SL(2,ℝ),(W:Matrix (Fin 2) (Fin 2) ℝ)=!![sqrt (r:ℝ),-(b:ℝ)/sqrt (r:ℝ);(s:ℝ)*sqrt (r:ℝ),(a:ℝ)*sqrt (r:ℝ)]→let m:=μ q
 let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u:X|∃f:ℍ→ℂ,(∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G q) z,f (γ•z)=f z)∧
 ∃(h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→
 let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let E:=B.topologicalClosure;let S:=(B.map p.toLinearMap).topologicalClosure
 ∀[CompleteSpace E] [CompleteSpace S],
 ∃(τ:Multiplicative ℤ→*G q)(J:E→L[ℂ] S)(K:S≃ₗᵢ[ℂ] S),(∀k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))∧
 τ.range=U q∧(∀x,(J x).val=p x.val)∧
 (let T:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 IsSelfAdjoint T∧‖T‖≤1∧Commute T K.toLinearIsometry.toContinuousLinearMap)∧
 ∀(a b Y:ℝ)(f:ℝ→ℝ),0<a → 0<Y → ContDiff ℝ 1 f → (∀x∉Set.Icc a b,f x=0)→
 ∀(I:Finset ℤ)(c:ℤ→ℂ),(∀n∈I,n≠0)→let g (x:ℝ):=f (Y*x)/sqrt Y
 ∃v:S,(v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g z)∧
 (v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑' j:G q⧸τ.range,let x:=j.out⁻¹•z;
 ∑ n∈I,c n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ)))∧
 ((K v).val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g (W•z))
) : 
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃i:A.range⧸G q,i.out⁻¹•fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹•z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 ∀q:ℕ,0<q→let m:=μ q
 let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u:X|∃f:ℍ→ℂ,(∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G q) z,f (γ•z)=f z)∧
 ∃(h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→
 let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let E:=B.topologicalClosure;let S:=(B.map p.toLinearMap).topologicalClosure
 ∀[CompleteSpace E] [CompleteSpace S],
 ∃(τ:Multiplicative ℤ→*G q)(J:E→L[ℂ] S),(∀k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))∧
 τ.range=U q∧(∀x,(J x).val=p x.val)∧
 (let T:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 IsSelfAdjoint T∧‖T‖≤1)∧
 ∀(a b Y:ℝ)(f:ℝ→ℝ),0<a → 0<Y → ContDiff ℝ 1 f → (∀x∉Set.Icc a b,f x=0)→
 ∀(I:Finset ℤ)(c:ℤ→ℂ),(∀n∈I,n≠0)→let g (x:ℝ):=f (Y*x)/sqrt Y
 ∃v:S,(v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g z)∧
 (v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑' j:G q⧸τ.range,let x:=j.out⁻¹•z;
 ∑ n∈I,c n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ))) := by
  intro A G μ U F q hq m H X d B hB p E S iE iS
  have hBez : (1:ℤ)*1+(q:ℤ)*0=1 := by ring
  obtain ⟨W,hW⟩ := actual_atkin_matrix_exists (r:=1) (s:=q) (a:=1) (b:=0) Nat.one_pos hBez
  let data (level : ℕ) : Prop :=
    let m := μ level
    let H:=Lp ℂ 2 m
    let X:=WithLp 2 (H×WithLp 2 (H×H))
    let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
    ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u:X|∃f:ℍ→ℂ,(∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G level) z,f (γ•z)=f z)∧
    ∃(h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
    u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→
    let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
    let E:=B.topologicalClosure;let S:=(B.map p.toLinearMap).topologicalClosure
    ∀[CompleteSpace E] [CompleteSpace S],
    ∃(τ:Multiplicative ℤ→*G level)(J:E→L[ℂ] S)(K:S≃ₗᵢ[ℂ] S),(∀k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))∧
    τ.range=U level∧(∀x,(J x).val=p x.val)∧
    (let T:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
    IsSelfAdjoint T∧‖T‖≤1∧Commute T K.toLinearIsometry.toContinuousLinearMap)∧
    ∀(a b Y:ℝ)(f:ℝ→ℝ),0<a → 0<Y → ContDiff ℝ 1 f → (∀x∉Set.Icc a b,f x=0)→
    ∀(I:Finset ℤ)(c:ℤ→ℂ),(∀n∈I,n≠0)→let g (x:ℝ):=f (Y*x)/sqrt Y
    ∃v:S,(v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F level n g z)∧
    (v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑' j:G level⧸τ.range,let x:=j.out⁻¹•z;
    ∑ n∈I,c n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ)))∧
    ((K v).val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F level n g (W•z))
  have h : data (1 * q) := hAtkin 1 q Nat.one_pos hq 1 0 hBez W hW
  have hLevel : data q := (congrArg data (Nat.one_mul q)).mp h
  obtain ⟨τ,J,K,hτ,hR,hJ,hNorm,hVals⟩ := hLevel B hB
  refine ⟨τ,J,hτ,hR,hJ,⟨hNorm.1,hNorm.2.1⟩,?_⟩
  intro a b Y f ha hY hf hs I c hn
  obtain ⟨u,h₁,h₂,h₃⟩ := hVals a b Y f ha hY hf hs I c hn
  exact ⟨u,h₁,h₂⟩

end
end H1GramBridge_CrossCusp

open UpperHalfPlane MatrixGroups ModularGroup Matrix Matrix.SpecialLinearGroup MeasureTheory Finset Real
open scoped Classical MatrixGroups BigOperators ComplexConjugate InnerProductSpace Interval ContDiff Pointwise

namespace H1GramBridge_CrossCusp

set_option maxHeartbeats 3000000 in
theorem atkin_weighted_interval_preparation
    (hAtkin :
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃i:A.range⧸G q,i.out⁻¹•fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹•z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 ∀r s:ℕ,0<r→0<s→∀a b:ℤ,(r:ℤ)*a+s*b=1→let q:=r*s
 ∀W:SL(2,ℝ),(W:Matrix (Fin 2) (Fin 2) ℝ)=!![sqrt (r:ℝ),-(b:ℝ)/sqrt (r:ℝ);(s:ℝ)*sqrt (r:ℝ),(a:ℝ)*sqrt (r:ℝ)]→let m:=μ q
 let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u:X|∃f:ℍ→ℂ,(∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G q) z,f (γ•z)=f z)∧
 ∃(h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→
 let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let E:=B.topologicalClosure;let S:=(B.map p.toLinearMap).topologicalClosure
 ∀[CompleteSpace E] [CompleteSpace S],
 ∃(τ:Multiplicative ℤ→*G q)(J:E→L[ℂ] S)(K:S≃ₗᵢ[ℂ] S),(∀k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))∧
 τ.range=U q∧(∀x,(J x).val=p x.val)∧
 (let T:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 IsSelfAdjoint T∧‖T‖≤1∧Commute T K.toLinearIsometry.toContinuousLinearMap)∧
 ∀(a b Y:ℝ)(f:ℝ→ℝ),0<a → 0<Y → ContDiff ℝ 1 f → (∀x∉Set.Icc a b,f x=0)→
 ∀(I:Finset ℤ)(c:ℤ→ℂ),(∀n∈I,n≠0)→let g (x:ℝ):=f (Y*x)/sqrt Y
 ∃v:S,(v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g z)∧
 (v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑' j:G q⧸τ.range,let x:=j.out⁻¹•z;
 ∑ n∈I,c n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ)))∧
 ((K v).val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g (W•z))
) :
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃i:A.range⧸G q,i.out⁻¹•fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹•z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 ∀r s:ℕ,0<r→0<s→∀a b:ℤ,(r:ℤ)*a+s*b=1→let q:=r*s
 ∀W:SL(2,ℝ),(W:Matrix (Fin 2) (Fin 2) ℝ)=!![sqrt (r:ℝ),-(b:ℝ)/sqrt (r:ℝ);(s:ℝ)*sqrt (r:ℝ),(a:ℝ)*sqrt (r:ℝ)]→let m:=μ q
 let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u:X|∃f:ℍ→ℂ,(∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G q) z,f (γ•z)=f z)∧
 ∃(h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→
 let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let E:=B.topologicalClosure;let S:=(B.map p.toLinearMap).topologicalClosure
 ∀[CompleteSpace E] [CompleteSpace S],
 ∃(τ:Multiplicative ℤ→*G q)(J:E→L[ℂ] S)(K:S≃ₗᵢ[ℂ] S),(∀k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))∧
 τ.range=U q∧(∀x,(J x).val=p x.val)∧
 (let T:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 IsSelfAdjoint T∧‖T‖≤1∧Commute T K.toLinearIsometry.toContinuousLinearMap)∧

  ∀(a b Y:ℝ)(f:ℝ→ℝ),0<a → 0<Y → ContDiff ℝ 1 f → (∀x∉Set.Icc a b,f x=0)→
  ∀(A:ℤ)(N:ℕ),(∀i∈Finset.range N,A+(i:ℤ)≠0)→
  ∀c:ℕ→ℂ,let g (x:ℝ):=f (Y*x)/sqrt Y
  let e : ℕ↪ℤ := ⟨fun i => -(A + (i : ℤ)), fun i j hij => by
      change -(A + (i : ℤ)) = -(A + (j : ℤ)) at hij
      omega⟩
  let I := (Finset.range N).map e
  let d(n:ℤ):=c (Int.toNat (-n-A))
  let D(z:ℍ):ℂ:=∑' j:G q⧸τ.range,let x:=j.out⁻¹•z;
    ∑ n∈I,d n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ))
  ∃ (u:S)(w:ℕ→S),
    ((u.val:ℍ→ℂ)=ᵐ[m] D) ∧
    ((u.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ i∈Finset.range N,c i*F q (e i) g z)) ∧
    (((K u).val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ i∈Finset.range N,c i*F q (e i) g (W•z))) ∧
    (∀i∈Finset.range N,((w i).val:ℍ→ℂ)=ᵐ[m] F q (e i) g) ∧
    (∀i∈Finset.range N,(((K (w i)).val:ℍ→ℂ))=ᵐ[m] fun z=>F q (e i) g (W•z)) := by
  intro Act G μ U F r s hr hs a b hBez q W hW m H X d B hB p E S iE iS
  obtain ⟨τ,J,K,hτ,hR,hJ,hT,hVals⟩ := hAtkin r s hr hs a b hBez W hW B hB
  refine ⟨τ,J,K,hτ,hR,hJ,hT,?_⟩
  intro a₀ b₀ Y f ha hY hf hFs A N hN c g e I d' D
  classical
  have hen (i : ℕ) (hi : i∈Finset.range N) : e i≠0 := by
    change -(A+(i:ℤ))≠0
    exact neg_ne_zero.mpr (hN i hi)
  have hI : ∀n∈I,n≠0 := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hn
    exact hen i hi
  have he (i : ℕ) : d' (e i)=c i := by
    change c (Int.toNat (-(-(A+(i:ℤ)))-A))=c i
    rw [show -(-(A+(i:ℤ)))-A=(i:ℤ) by omega]
    rfl
  obtain ⟨u,hu,hD,hK⟩ := hVals a₀ b₀ Y f ha hY hf hFs I d' hI
  have hSingle (i : ℕ) (hi : i∈Finset.range N) :
      ∃ w:S,((w.val:ℍ→ℂ)=ᵐ[m] F q (e i) g) ∧
        (((K w).val:ℍ→ℂ)=ᵐ[m] (fun z=>F q (e i) g (W•z))) := by
    have h₁ : ∀n∈({e i}:Finset ℤ),n≠0 := by
      intro n hn
      rw [Finset.mem_singleton.mp hn]
      exact hen i hi
    obtain ⟨w,hw,_,hKw⟩ := hVals a₀ b₀ Y f ha hY hf hFs {e i} (fun _=>1) h₁
    exact ⟨w,by simpa only [Finset.sum_singleton,one_mul] using hw,
      by simpa only [Finset.sum_singleton,one_mul] using hKw⟩
  let p (i : ℕ) : S := if hi : i∈Finset.range N then Classical.choose (hSingle i hi) else 0
  have hp (i : ℕ) (hi : i∈Finset.range N) : p i=Classical.choose (hSingle i hi) := by
    simp only [p,dif_pos hi]
  refine ⟨u,p,hD,?_,?_,?_,?_⟩
  · simpa only [I,Finset.sum_map,he] using hu
  · simpa only [I,Finset.sum_map,he] using hK
  · intro i hi
    rw [hp i hi]
    exact (Classical.choose_spec (hSingle i hi)).1
  · intro i hi
    rw [hp i hi]
    exact (Classical.choose_spec (hSingle i hi)).2

end H1GramBridge_CrossCusp

namespace H1GramBridge_CrossCusp

set_option maxHeartbeats 3000000 in
theorem atkin_weighted_interval_with_common_level
    (hAtkin : 
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃i:A.range⧸G q,i.out⁻¹•fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹•z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 ∀r s:ℕ,0<r→0<s→∀a b:ℤ,(r:ℤ)*a+s*b=1→let q:=r*s
 ∀W:SL(2,ℝ),(W:Matrix (Fin 2) (Fin 2) ℝ)=!![sqrt (r:ℝ),-(b:ℝ)/sqrt (r:ℝ);(s:ℝ)*sqrt (r:ℝ),(a:ℝ)*sqrt (r:ℝ)]→let m:=μ q
 let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u:X|∃f:ℍ→ℂ,(∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G q) z,f (γ•z)=f z)∧
 ∃(h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→
 let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let E:=B.topologicalClosure;let S:=(B.map p.toLinearMap).topologicalClosure
 ∀[CompleteSpace E] [CompleteSpace S],
 ∃(τ:Multiplicative ℤ→*G q)(J:E→L[ℂ] S)(K:S≃ₗᵢ[ℂ] S),(∀k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))∧
 τ.range=U q∧(∀x,(J x).val=p x.val)∧
 (let T:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 IsSelfAdjoint T∧‖T‖≤1∧Commute T K.toLinearIsometry.toContinuousLinearMap)∧
 ∀(a b Y:ℝ)(f:ℝ→ℝ),0<a → 0<Y → ContDiff ℝ 1 f → (∀x∉Set.Icc a b,f x=0)→
 ∀(I:Finset ℤ)(c:ℤ→ℂ),(∀n∈I,n≠0)→let g (x:ℝ):=f (Y*x)/sqrt Y
 ∃v:S,(v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g z)∧
 (v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑' j:G q⧸τ.range,let x:=j.out⁻¹•z;
 ∑ n∈I,c n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ)))∧
 ((K v).val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g (W•z))
) :
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃i:A.range⧸G q,i.out⁻¹•fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹•z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 ∀r s:ℕ,0<r→0<s→∀a b:ℤ,(r:ℤ)*a+s*b=1→let q:=r*s
 ∀W:SL(2,ℝ),(W:Matrix (Fin 2) (Fin 2) ℝ)=!![sqrt (r:ℝ),-(b:ℝ)/sqrt (r:ℝ);(s:ℝ)*sqrt (r:ℝ),(a:ℝ)*sqrt (r:ℝ)]→let m:=μ q
 let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u:X|∃f:ℍ→ℂ,(∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G q) z,f (γ•z)=f z)∧
 ∃(h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→
 let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let E:=B.topologicalClosure;let S:=(B.map p.toLinearMap).topologicalClosure
 ∀[CompleteSpace E] [CompleteSpace S],
 ∀(τ:Multiplicative ℤ→*G q)(J:E→L[ℂ] S),
 (∀k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→(∀x,(J x).val=p x.val)→
 ∃K:S≃ₗᵢ[ℂ] S,τ.range=U q∧
 (let T:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 IsSelfAdjoint T∧‖T‖≤1∧Commute T K.toLinearIsometry.toContinuousLinearMap)∧
  ∀(a b Y:ℝ)(f:ℝ→ℝ),0<a → 0<Y → ContDiff ℝ 1 f → (∀x∉Set.Icc a b,f x=0)→
  ∀(A:ℤ)(N:ℕ),(∀i∈Finset.range N,A+(i:ℤ)≠0)→
  ∀c:ℕ→ℂ,let g (x:ℝ):=f (Y*x)/sqrt Y
  let e : ℕ↪ℤ := ⟨fun i => -(A + (i : ℤ)), fun i j hij => by
      change -(A + (i : ℤ)) = -(A + (j : ℤ)) at hij
      omega⟩
  let I := (Finset.range N).map e
  let d(n:ℤ):=c (Int.toNat (-n-A))
  let D(z:ℍ):ℂ:=∑' j:G q⧸τ.range,let x:=j.out⁻¹•z;
    ∑ n∈I,d n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ))
  ∃ (u:S)(w:ℕ→S),
    ((u.val:ℍ→ℂ)=ᵐ[m] D) ∧
    ((u.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ i∈Finset.range N,c i*F q (e i) g z)) ∧
    (((K u).val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ i∈Finset.range N,c i*F q (e i) g (W•z))) ∧
    (∀i∈Finset.range N,((w i).val:ℍ→ℂ)=ᵐ[m] F q (e i) g) ∧
    (∀i∈Finset.range N,(((K (w i)).val:ℍ→ℂ))=ᵐ[m] fun z=>F q (e i) g (W•z)) := by
  intro Act G μ U F r s hr hs a b hBez q W hW m H X d B hB p E S iE iS τ J hτ hJ
  obtain ⟨τ',J',K,hτ',hRange,hJ',hT,hValues⟩ :=
    atkin_weighted_interval_preparation hAtkin r s hr hs a b hBez W hW B hB
  have eτ : τ'=τ := MonoidHom.ext fun k=>Subtype.ext ((hτ' k).trans (hτ k).symm)
  have eJ : J'=J := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext ((hJ' x).trans (hJ x).symm)
  subst τ'
  subst J'
  exact ⟨K,hRange,hT,hValues⟩

theorem cfc_inverse_isometry_commutes {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H→L[ℂ] H) (hT : IsSelfAdjoint T) (K:H≃ₗᵢ[ℂ] H)
    (hK : ∀ (f : C(spectrum ℝ T, ℝ)) x, cfcHom hT f (K x) = K (cfcHom hT f x)) :
    ∀ (f : C(spectrum ℝ T, ℝ)) x,cfcHom hT f (K.symm x)=K.symm (cfcHom hT f x) := by
  intro f x
  apply K.injective
  rw [← hK,K.apply_symm_apply,K.apply_symm_apply]

theorem product_level_divisor_fiber {Q : Finset (ℕ×ℕ)} {ℓ : ℕ} (hℓ : 0<ℓ) :
    (Q.attach.filter (fun p:Q=>p.val.1*p.val.2=ℓ)).card≤ℓ.divisors.card := by
  apply card_le_card_of_injOn (fun p:Q=>p.val.1)
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.val.2,(mem_filter.mp hp).2.symm⟩,hℓ.ne'⟩
  · intro p hp v hv hpv
    have hpL := (mem_filter.mp hp).2
    have hvL := (mem_filter.mp hv).2
    have hp₀ : 0<p.val.1 := Nat.pos_of_ne_zero fun he=>
      hℓ.ne' (by simpa only [he,zero_mul] using hpL.symm)
    change p.val.1 = v.val.1 at hpv
    have he : p.val.1 * p.val.2 = p.val.1 * v.val.2 := by
      rw [← hpv] at hvL
      exact hpL.trans hvL.symm
    exact Subtype.ext (Prod.ext hpv (Nat.mul_left_cancel hp₀ he))

theorem cross_level_image_card_le (Q : Finset ℕ) {L : ℝ} (hL : 0≤L)
    (hQ : ∀q∈Q,2≤q∧(q:ℝ)∈Icc L (2*L)) :
    (Q.card:ℝ)≤2*L := by
  have hSub : Q⊆Finset.Icc 1 ⌊2*L⌋₊ := fun q hq=>Finset.mem_Icc.mpr
    ⟨(by decide : 1≤2).trans (hQ q hq).1,Nat.le_floor (hQ q hq).2.2⟩
  calc
    _ ≤ ((Finset.Icc 1 ⌊2*L⌋₊).card:ℝ) := Nat.cast_le.2 (Finset.card_le_card hSub)
    _ = (⌊2*L⌋₊:ℝ) := by rw [Nat.card_Icc,Nat.add_sub_cancel]
    _ ≤ _ := Nat.floor_le (by positivity)

end H1GramBridge_CrossCusp

namespace H1GramBridge_CrossCusp
theorem range_vectors_from_dilated_coordinates {X : Type*}
    [MeasurableSpace X] {μ : Measure X} (S : Submodule ℂ (Lp ℂ 2 μ))
    (R : ℤ→X→ℂ) (D : Finset ℤ→X→ℂ)
    (hFinite : ∀ I : Finset ℤ,(∀ n∈I,n≠0)→
      ∃u:S,(u.val:X→ℂ)=ᵐ[μ] (fun x=>∑ n∈I,R n x) ∧ (u.val:X→ℂ)=ᵐ[μ] D I)
    (A : ℤ) (N : ℕ) (hN : ∀ i∈range N,A+i≠0) :
    let e : ℕ↪ℤ := ⟨fun i => -(A + (i : ℤ)), fun i j hij => by
      change -(A + (i : ℤ)) = -(A + (j : ℤ)) at hij
      omega⟩
    let I := (range N).map e
    ∃ (u:S)(p:ℕ→S),((u.val:X→ℂ)=ᵐ[μ] D I) ∧
      ((u.val:X→ℂ)=ᵐ[μ] (fun x=>∑ i∈range N,R (e i) x)) ∧
      (∀ i∈range N,((p i).val:X→ℂ)=ᵐ[μ] R (e i)) ∧
      (∫ x,‖D I x‖^2 ∂μ)=‖∑ i∈range N,∑ j∈range N,
        ∫ x,R (e i) x*conj (R (e j) x) ∂μ‖ := by
  classical
  intro e I
  have hen (i : ℕ) (hi : i∈range N) : e i≠0 := by
    change -(A+(i:ℤ))≠0
    exact neg_ne_zero.mpr (hN i hi)
  have hI : ∀ n∈I,n≠0 := by
    intro n hn
    obtain ⟨i,hi,hr⟩ := mem_map.1 hn
    exact hr ▸ hen i hi
  obtain ⟨u,hu,hD⟩ := hFinite I hI
  have hout : (u.val:X→ℂ)=ᵐ[μ] (fun x=>∑ i∈range N,R (e i) x) := by
    simpa only [I,sum_map] using hu
  have hSingle (i : ℕ) (hi : i∈range N) : ∃ w:S,(w.val:X→ℂ)=ᵐ[μ] R (e i) := by
    obtain ⟨w,hw,_⟩ := hFinite {e i} (fun n hn=>by
      have h : n=e i := mem_singleton.mp hn
      rw [h]
      exact hen i hi)
    exact ⟨w,by simpa only [sum_singleton] using hw⟩
  let p (i : ℕ) : S := if hi : i∈range N then Classical.choose (hSingle i hi) else 0
  have hp (i : ℕ) (hi : i∈range N) : ((p i).val:X→ℂ)=ᵐ[μ] R (e i) := by
    rw [show p i=Classical.choose (hSingle i hi) by simp only [p,dif_pos hi] ]
    exact Classical.choose_spec (hSingle i hi)
  refine ⟨u,p,hD,hout,hp,?_⟩
  exact value_vector_ae_norm_from_reference_gram S (range N) u p (fun i=>R (e i)) (D I) hout hD hp

theorem range_vectors_gap_from_modes {X : Type*}
    [MeasurableSpace X] {μ : Measure X} (S : Submodule ℂ (Lp ℂ 2 μ))
    (A : S→L[ℂ] S) (R : ℤ→X→ℂ) (F : Finset ℤ→X→ℂ)
    (hFinite : ∀ I : Finset ℤ,(∀ n∈I,n≠0)→
      ∃u:S,(u.val:X→ℂ)=ᵐ[μ] (fun x=>∑ n∈I,R n x) ∧ (u.val:X→ℂ)=ᵐ[μ] F I)
    (hSingle : ∀ n:ℤ,n≠0→∀u:S,(u.val:X→ℂ)=ᵐ[μ] R n→A u=0)
    (B : ℤ) (N : ℕ) (hN : ∀ i∈range N,B+i≠0) :
    let e : ℕ↪ℤ := ⟨fun i => -(B + (i : ℤ)), fun i j hij => by
      change -(B + (i : ℤ)) = -(B + (j : ℤ)) at hij
      omega⟩
    ∀u:S,(u.val:X→ℂ)=ᵐ[μ] F ((range N).map e)→A u=0 := by
  intro e u hu
  obtain ⟨w,p,hF,hOut,hp,_⟩ := range_vectors_from_dilated_coordinates S R F hFinite B N hN
  have hEq : u=w := Subtype.ext (Lp.ext (hu.trans hF.symm))
  subst u
  apply value_vectors_finite_cutoff_vanish S (range N) w p (fun i=>R (e i)) A hOut hp
  intro i hi
  apply hSingle (e i) _ (p i) (hp i hi)
  change -(B+(i:ℤ))≠0
  exact neg_ne_zero.mpr (hN i hi)


end H1GramBridge_CrossCusp


open UpperHalfPlane MatrixGroups ModularGroup Matrix Matrix.SpecialLinearGroup MeasureTheory Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff MatrixGroups Interval InnerProductSpace
namespace H1GramBridge_CrossCusp

end H1GramBridge_CrossCusp

namespace H1GramBridge_CrossCusp
theorem weighted_negative_interval_lookup (A : ℤ) (w : ℕ→ℂ) :
    let e : ℕ↪ℤ := ⟨fun i => -(A + (i : ℤ)), fun i j hij => by
      change -(A + (i : ℤ)) = -(A + (j : ℤ)) at hij
      omega⟩
    let c (n : ℤ) := w (Int.toNat (-n-A))
    ∀i,c (e i)=w i := by
  intro e c i
  change w (Int.toNat (-(-(A+(i:ℤ)))-A))=w i
  rw [show -(-(A+(i:ℤ)))-A=(i:ℤ) by omega]
  rfl

theorem weighted_range_mode_sum {X : Type*}
    [MeasurableSpace X] {μ : Measure X} (S : Submodule ℂ (Lp ℂ 2 μ))
    (R : ℤ→X→ℂ) (D : Finset ℤ→(ℤ→ℂ)→X→ℂ)
    (hFinite : ∀ (I : Finset ℤ) (c : ℤ→ℂ),(∀ n∈I,n≠0)→
      ∃u:S,(u.val:X→ℂ)=ᵐ[μ] (fun x=>∑ n∈I,c n*R n x) ∧ (u.val:X→ℂ)=ᵐ[μ] D I c)
    (A : ℤ) (N : ℕ) (d : ℕ→ℂ) (hN : ∀ i∈range N,A+(i:ℤ)≠0) :
    let e : ℕ↪ℤ := ⟨fun i => -(A + (i : ℤ)), fun i j hij => by
      change -(A + (i : ℤ)) = -(A + (j : ℤ)) at hij
      omega⟩
    let I := (range N).map e
    let c (n : ℤ) := d (Int.toNat (-n-A))
    ∃u:S,((u.val:X→ℂ)=ᵐ[μ] D I c) ∧
      ((u.val:X→ℂ)=ᵐ[μ] (fun x=>∑ i∈range N,d i*R (e i) x)) := by
  intro e I c
  have hI : ∀ n∈I,n≠0 := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hn
    change -(A+(i:ℤ))≠0
    exact neg_ne_zero.mpr (hN i hi)
  obtain ⟨u,hu,hD⟩ := hFinite I c hI
  have hlookup (i : ℕ) : c (e i)=d i := weighted_negative_interval_lookup A d i
  exact ⟨u,hD,by simpa only [I,sum_map,hlookup] using hu⟩

theorem cross_values_finite_weighted_gram {X ι κ : Type*}
    [MeasurableSpace X] {μ : Measure X}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (I : Finset ι) (J : Finset κ)
    (u v : S) (p : ι→S) (q : κ→S) (F : ι→X→ℂ) (G : κ→X→ℂ) (d : κ→ℂ)
    (hu : (u.val:X→ℂ)=ᵐ[μ] fun x=>∑ i∈I,F i x)
    (hv : (v.val:X→ℂ)=ᵐ[μ] fun x=>∑ j∈J,d j*G j x)
    (hp : ∀i∈I,((p i).val:X→ℂ)=ᵐ[μ] F i)
    (hq : ∀j∈J,((q j).val:X→ℂ)=ᵐ[μ] G j) :
    ⟪u,v⟫_ℂ = ∑ i∈I,∑ j∈J,d j*(∫ x,G j x*conj (F i x) ∂μ) := by
  let q' (j : κ) := d j • q j
  have hq' (j : κ) (hj : j∈J) : ((q' j).val:X→ℂ)=ᵐ[μ] fun x=>d j*G j x := by
    filter_upwards [Lp.coeFn_smul (d j) (q j).val,hq j hj] with x h₁ h₂
    change (d j • (q j).val) x = _
    rw [h₁]
    change d j * (q j).val x = d j * G j x
    rw [h₂]
  calc
    _ = ∑ i∈I,∑ j∈J,∫ x,(d j*G j x)*conj (F i x) ∂μ :=
      value_vectors_finite_gram S J I v u q' p _ F hv hu hq' hp
    _ = _ := by
      refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x=>by ring)


end H1GramBridge_CrossCusp
private theorem cross_interval_positive_abs {P : ℝ} (hP : 0<P) {A : ℤ} {I : ℕ}
    (hA : P≤(A:ℝ)) (hI : ∀i∈range I,(A:ℝ)+i≤2*P) :
    ∀i∈range I,((A+(i:ℤ)).natAbs:ℝ)∈Icc P (2*P) := by
  intro i hi
  have h : P≤((A+(i:ℤ)):ℝ) := by
    simpa only [Int.cast_add,Int.cast_natCast] using
      hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) i))
  have h₀ : 0≤A+(i:ℤ) := by exact_mod_cast (hP.trans_le h).le
  have hn : ((A+(i:ℤ)).natAbs:ℝ)=((A+(i:ℤ)):ℝ) := by
    simpa only [Int.cast_add,Int.cast_natCast] using
      congrArg (Int.cast (R:=ℝ)) (Int.natAbs_of_nonneg h₀)
  exact ⟨h.trans_eq hn.symm,hn.trans_le (by simpa only [Int.cast_add,Int.cast_natCast] using hI i hi)⟩


namespace H1CrossRawTaylorBridge

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
private theorem contDiffOn_abelSource_deriv {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ => deriv (F z.1) z.2) (U ×ˢ univ) := by
  let S := U ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := hU.prod isOpen_univ
  let e := ContinuousLinearMap.apply ℝ ℝ ((0:H), (1:ℝ))
  have h := e.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hS (by rw [Nat.cast_add,Nat.cast_one]))
  refine h.congr ?_
  intro z hz
  let i := ContinuousLinearMap.inr ℝ H ℝ
  have hi : HasDerivAt (fun t : ℝ => (z.1,t)) ((0:H),(1:ℝ)) z.2 := by
    have h := ((i.hasFDerivAt (x := z.2)).add_const (z.1,0)).hasDerivAt
    simpa only [i,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using h
  have hDiff : DifferentiableAt ℝ (uncurry F) z :=
    (hF.differentiableOn (by positivity) z hz).differentiableAt (hS.mem_nhds hz)
  have hDer := hDiff.hasFDerivAt.comp_hasDerivAt z.2 hi
  exact hDer.deriv
end

private theorem hasDerivAt_positive_power (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^(n+2)) ((n+2:ℕ)*(max x 0)^(n+1)) x := by
  let f (t : ℝ) := (max t 0)^(n+2)
  have hPos (t : ℝ) (ht : 0 ≤ t) : f t = t^(n+2) := by simp only [f,max_eq_left ht]
  have hNeg (t : ℝ) (ht : t ≤ 0) : f t = 0 := by simp only [f,max_eq_right ht,zero_pow (by omega : n+2 ≠ 0)]
  have hDer (t : ℝ) : HasDerivAt (fun x : ℝ => x^(n+2)) ((n+2:ℕ)*t^(n+1)) t := by
    simpa only [show n+2-1 = n+1 by omega] using! hasDerivAt_pow (n+2) t
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hx) (fun t ht => hNeg t (show t < 0 from ht).le))
  · rw [max_self,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    have h₁ : HasDerivWithinAt f 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem (fun t ht => hNeg t ht) self_mem_Iic
    have he : ((n+2:ℕ):ℝ)*(0:ℝ)^(n+1) = 0 := by simp only [zero_pow (by omega : n+1 ≠ 0),mul_zero]
    have h₂ : HasDerivWithinAt f 0 (Ici 0) 0 :=
      ((hDer 0).congr_deriv he).hasDerivWithinAt.congr_of_mem (fun t ht => hPos t ht) self_mem_Ici
    have h := h₁.union h₂
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at h
    exact h
  · rw [max_eq_left hx.le]
    exact (hDer x).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hx) (fun t ht => hPos t (show 0 < t from ht).le))
private theorem contDiff_positive_power (n : ℕ) :
    ContDiff ℝ (n:ℕ) (fun x : ℝ => (max x 0)^(n+1)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (continuous_id.max continuous_const).pow _
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_positive_power n x).differentiableAt,by simp,?_⟩
    rw [deriv_eq (hasDerivAt_positive_power n)]
    exact contDiff_const.mul ih

private theorem contDiffOn_iteratedDeriv_family {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] {U : Set H} (hU : IsOpen U)
    {F : H → ℝ → ℝ} (k l : ℕ) (hF : ContDiffOn ℝ (k+l:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (l:ℕ) (fun z : H × ℝ => iteratedDeriv k (F z.1) z.2) (U ×ˢ univ) := by
  induction k generalizing l with
  | zero =>
    rw [Nat.zero_add] at hF
    refine hF.congr ?_
    rintro ⟨p,x⟩ _
    simp only [iteratedDeriv_zero,uncurry]
  | succ k ih =>
    rw [show k.succ+l = k+(l+1) by omega] at hF
    have h := ih (l+1) hF
    simpa only [iteratedDeriv_succ,uncurry] using
      contDiffOn_abelSource_deriv (k := l) hU (F := fun p => iteratedDeriv k (F p)) h
private theorem integral_abs_le_of_pointwise {a b C : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ C) : (∫ x in a..b, |f x|) ≤ C*(b-a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => |f x|) (C := C) (fun x hx => by
      simpa only [Real.norm_eq_abs,abs_abs] using hf x (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hx)))
  rwa [abs_of_nonneg (sub_nonneg.mpr hab),Real.norm_of_nonneg
    (intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _))] at h

private theorem uniform_log_profile_bound {U : Set ℝ} (hU : IsCompact U) {a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℝ → ℝ) (hw : ContDiff ℝ (4:ℕ) (uncurry w)) :
    let I (g:ℝ→ℝ):=∫ x in a..b,|g x|
 let V (x:ℝ):=(2*π)^2*exp (2*x)
 let K (g:ℝ→ℝ):=I (fun x=>V x*g x)+I (deriv (deriv g))
 let mass (g:ℝ→ℝ):=max 1 (max (I g*(1+max 0 (-a)))
 ((K (fun x=>V x*g x)+K (deriv (deriv g)))*exp ((2*π)^2*exp (2*max 0 b)/2)))
    ∃ M ≥ 1,∀ p∈U,mass (w p)≤M := by
  intro I V K mass
  have hV : ContDiff ℝ (4:ℕ) V := by dsimp only [V]; fun_prop
  let F (p x : ℝ) := V x*w p x
  have hF : ContDiff ℝ (4:ℕ) (uncurry F) := (hV.comp contDiff_snd).mul hw
  have hcont {f : ℝ → ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ (k:ℕ) (uncurry f)) :
      Continuous (fun p : ℝ × ℝ => iteratedDeriv k (f p.1) p.2) := by
    have hh := contDiffOn_iteratedDeriv_family (F := f) isOpen_univ k 0 (by
      simpa only [Nat.add_zero] using hf.contDiffOn (s := (univ : Set ℝ) ×ˢ univ))
    simpa only [univ_prod_univ,continuousOn_univ] using hh.continuousOn
  have hw₂ := hcont (f := w) (k := 2) (hw.of_le (by norm_num))
  have hF₂ := hcont (f := F) (k := 2) (hF.of_le (by norm_num))
  have hw₄ := hcont hw
  have hcompact := hU.prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C₀,h₀⟩ := hcompact.exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨C₁,h₁⟩ := hcompact.exists_bound_of_continuousOn ((hV.continuous.comp continuous_snd).mul
    hF.continuous).continuousOn
  obtain ⟨C₂,h₂⟩ := hcompact.exists_bound_of_continuousOn hF₂.continuousOn
  obtain ⟨C₃,h₃⟩ := hcompact.exists_bound_of_continuousOn ((hV.continuous.comp continuous_snd).mul
    hw₂).continuousOn
  obtain ⟨C₄,h₄⟩ := hcompact.exists_bound_of_continuousOn hw₄.continuousOn
  let C := max C₁ (max C₂ (max C₃ C₄))
  let L := C₀*(b-a)*(1+max 0 (-a))
  let D := (b-a)*(3*C+C)*exp ((2*π)^2*exp (2*max 0 b)/2)
  refine ⟨max 1 (max L D),le_max_left _ _,?_⟩
  intro p hp
  have hMass : (∫ x in a..b, |w p x|)*(1+max 0 (-a)) ≤ L :=
    mul_le_mul_of_nonneg_right (integral_abs_le_of_pointwise hab (w p) (fun x hx => by
      simpa only [Real.norm_eq_abs,uncurry] using h₀ (p,x) ⟨hp,hx⟩)) (by positivity)

  have hA₁ : I (fun x => V x*(V x*w p x)) ≤ C*(b-a) := by
    apply integral_abs_le_of_pointwise hab
    intro x hx
    exact (h₁ (p,x) ⟨hp,hx⟩).trans (le_max_left _ _)
  have hA₂ : I (deriv (deriv (fun x => V x*w p x))) ≤ C*(b-a) := by
    apply integral_abs_le_of_pointwise hab
    intro x hx
    simpa only [Real.norm_eq_abs,iteratedDeriv_succ,iteratedDeriv_zero,F] using
      (h₂ (p,x) ⟨hp,hx⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hA₃ : I (fun x => V x*deriv (deriv (w p)) x) ≤ C*(b-a) := by
    apply integral_abs_le_of_pointwise hab
    intro x hx
    simpa only [Real.norm_eq_abs,iteratedDeriv_succ,iteratedDeriv_zero,Pi.mul_apply,Function.comp_apply] using
      (h₃ (p,x) ⟨hp,hx⟩).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hA₄ : I (deriv (deriv (deriv (deriv (w p))))) ≤ C*(b-a) := by
    apply integral_abs_le_of_pointwise hab
    intro x hx
    simpa only [Real.norm_eq_abs,iteratedDeriv_succ,iteratedDeriv_zero] using
      (h₄ (p,x) ⟨hp,hx⟩).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hOsc : K (fun x=>V x*w p x)+K (deriv (deriv (w p))) ≤ (b-a)*(3*C+C) := by
    change I (fun x => V x*(V x*w p x)) + I (deriv (deriv (fun x => V x*w p x))) +
      (I (fun x=>V x*deriv (deriv (w p)) x)+I (deriv (deriv (deriv (deriv (w p)))))) ≤ _
    exact (add_le_add (add_le_add hA₁ hA₂) (add_le_add hA₃ hA₄)).trans_eq (by ring)
  unfold mass
  exact max_le_max le_rfl (max_le_max hMass (mul_le_mul_of_nonneg_right hOsc (exp_pos _).le))

private theorem uniform_radial_profile_bound {a b A A₀ B₀ B t₀ t₁ : ℝ}
    (ha : 0<a) (haA : a≤exp A₀) (hb : exp B₀≤b) (hAB : A≤B)
    (χ : ℝ→ℝ) (hχ : ContDiff ℝ (4:ℕ) χ)
    (hχs : ∀ u∉Icc (exp A₀) (exp B₀),χ u=0) :
    let h (t u:ℝ):=χ u*max (u-t) 0^5/120
    let I (g:ℝ→ℝ):=∫ x in A..B,|g x|
 let V (x:ℝ):=(2*π)^2*exp (2*x)
 let K (g:ℝ→ℝ):=I (fun x=>V x*g x)+I (deriv (deriv g))
 let mass (g:ℝ→ℝ):=max 1 (max (I g*(1+max 0 (-A)))
 ((K (fun x=>V x*g x)+K (deriv (deriv g)))*exp ((2*π)^2*exp (2*max 0 B)/2)))
    ∃ M≥1,∀ t∈Icc t₀ t₁,∃ f:ℝ→ℝ,
      ContDiff ℝ (4:ℕ) f ∧ (∀x∉Icc A₀ B₀,f x=0) ∧ mass f≤M ∧
      ContDiff ℝ 1 (h t) ∧ (∀u,h t u=sqrt u*f (log u)) ∧
      (∀u∉Icc a b,h t u=0) ∧ (∀u,|h t u|≤M) := by
  intro h I V K mass
  let W (t x:ℝ) := h t (exp x)/exp (x/2)
  have hTaylor : ContDiff ℝ (4:ℕ) (uncurry h) := by
    have hpow : ContDiff ℝ (4:ℕ) (fun p:ℝ×ℝ=>max (p.2-p.1) 0^5) :=
      (contDiff_positive_power 4).comp (contDiff_snd.sub contDiff_fst)
    exact ((hχ.comp contDiff_snd).mul hpow).div_const _
  have hW : ContDiff ℝ (4:ℕ) (uncurry W) := by
    have hNum : ContDiff ℝ (4:ℕ) (fun p:ℝ×ℝ=>h p.1 (exp p.2)) :=
      hTaylor.comp (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd))
    exact hNum.div (Real.contDiff_exp.comp ((contDiff_snd : ContDiff ℝ (4:ℕ) (Prod.snd:ℝ×ℝ→ℝ)).div_const 2))
      (fun p=>exp_ne_zero _)
  obtain ⟨M,hM,hProfile⟩ := uniform_log_profile_bound (isCompact_Icc (a:=t₀) (b:=t₁)) hAB W hW
  obtain ⟨K₀,hK₀⟩ := (isCompact_Icc.prod (isCompact_Icc (a:=a) (b:=b))).exists_bound_of_continuousOn
    hTaylor.continuous.continuousOn (s:=Icc t₀ t₁ ×ˢ Icc a b)
  refine ⟨max M K₀,hM.trans (le_max_left _ _),?_⟩
  intro t ht
  have hSupp (u:ℝ) (hu:u∉Icc a b) : h t u=0 := by
    change χ u*max (u-t) 0^5/120=0
    rw [hχs _ (fun ht => hu ⟨haA.trans ht.1,ht.2.trans hb⟩),zero_mul,zero_div]
  refine ⟨W t,hW.comp (contDiff_const.prodMk contDiff_id),?_,
    (hProfile t ht).trans (le_max_left _ _),?_,?_,hSupp,?_⟩
  · intro x hx
    have hx' : exp x∉Icc (exp A₀) (exp B₀) := fun he =>
      hx ⟨exp_le_exp.mp he.1,exp_le_exp.mp he.2⟩
    simp only [W,h,hχs _ hx',zero_mul,zero_div]
  · exact (hTaylor.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  · intro u
    by_cases hu : 0<u
    · change h t u = sqrt u*(h t (exp (log u))/exp (log u/2))
      have hExp : exp (log u/2) = sqrt u := by
        apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).1
        calc
          (exp (log u/2))^2 = exp (log u) := by
            rw [pow_two, ← exp_add, show log u/2+log u/2=log u by ring]
          _ = u := exp_log hu
          _ = (sqrt u)^2 := (sq_sqrt hu.le).symm
      rw [exp_log hu,hExp]
      field_simp [(sqrt_pos.2 hu).ne'] <;> ring
    · have hu₀ : u≤0 := le_of_not_gt hu
      have hh : h t u = 0 := hSupp u (fun he => (not_le_of_gt ha) (he.1.trans hu₀))
      rw [hh,sqrt_eq_zero_of_nonpos hu₀,zero_mul]
  · intro u
    by_cases hu : u∈Icc a b
    · have hk : ‖Function.uncurry h (t,u)‖≤K₀ := hK₀ (t,u) ⟨ht,hu⟩
      have hv : |h t u|≤K₀ := by simpa only [Real.norm_eq_abs,Function.uncurry] using hk
      exact hv.trans (le_max_right _ _)
    · rw [hSupp u hu,abs_zero]
      exact zero_le_one.trans (hM.trans (le_max_left _ _))


theorem uniform_taylor_numeric :
 let a:ℝ:=1/4096
 let b:ℝ:=64
 let A:=log a
 let B:=log b
 let A₀:=log (1/2048:ℝ)
 let B₀:=log (48:ℝ)
 let h (t u:ℝ):=smoothTransition (2048*u-1)*smoothTransition (2-u/24)*max (u-t) 0^5/120
 let I (g:ℝ→ℝ):=∫ x in A..B,|g x|
 let V (x:ℝ):=(2*π)^2*exp (2*x)
 let K (g:ℝ→ℝ):=I (fun x=>V x*g x)+I (deriv (deriv g))
 let mass (g:ℝ→ℝ):=max 1 (max (I g*(1+max 0 (-A)))
 ((K (fun x=>V x*g x)+K (deriv (deriv g)))*exp ((2*π)^2*exp (2*max 0 B)/2)))
 ∃ M≥1,∀ t∈Icc (0:ℝ) 64,∃ f:ℝ→ℝ,
   ContDiff ℝ (4:ℕ) f∧(∀x∉Icc A₀ B₀,f x=0)∧mass f≤M∧
   ContDiff ℝ 1 (h t)∧(∀u,h t u=sqrt u*f (log u))∧
   (∀u∉Icc a b,h t u=0)∧(∀u,|h t u|≤M) := by
  intro a b A B A₀ B₀ h I V K mass
  let χ (u:ℝ) := smoothTransition (2048*u-1)*smoothTransition (2-u/24)
  have hχ : ContDiff ℝ (4:ℕ) χ := by
    exact (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))
  have hA : exp A₀=(1/2048:ℝ) := exp_log (by norm_num)
  have hB : exp B₀=(48:ℝ) := exp_log (by norm_num)
  have hχs (u:ℝ) (hu:u∉Icc (exp A₀) (exp B₀)) : χ u=0 := by
    rw [hA,hB] at hu
    by_cases hl : u<1/2048
    · simp only [χ,smoothTransition.zero_of_nonpos (by linarith only [hl] : 2048*u-1≤0),zero_mul]
    · have hu' : 48<u := lt_of_not_ge fun he=>hu ⟨le_of_not_gt hl,he⟩
      simp only [χ,smoothTransition.zero_of_nonpos (by linarith only [hu'] : 2-u/24≤0),mul_zero]
  have hAB : A≤B := log_le_log (by norm_num) (by norm_num)
  have hA' : a≤exp A₀ := by rw [hA]; norm_num [a]
  have hB' : exp B₀≤b := by rw [hB]; norm_num [b]
  exact uniform_radial_profile_bound (a:=a) (b:=b) (A:=A) (B:=B)
    (A₀:=A₀) (B₀:=B₀) (t₀:=0) (t₁:=64) (by norm_num) hA' hB' hAB χ hχ hχs

theorem literal_slice_reference_profile :
    let ρ (x:ℝ) := x*smoothTransition (x-2)*smoothTransition (3-x)/
      (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
    ContDiff ℝ 1 ρ ∧ (∀ x∉Icc (1/4096:ℝ) 64,ρ x=0) ∧
      (∀ x,0≤ρ x) ∧ (∃x∈Icc (1/4096:ℝ) 64,0<ρ x) := by
  intro ρ
  let D := ∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t)
  have hSmooth : ContDiff ℝ ∞ (fun t:ℝ=>smoothTransition t*smoothTransition (1-t)) :=
    smoothTransition.contDiff.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hD : 0<D := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hSmooth.continuous.intervalIntegrable _ _)
    (fun _ hx=>mul_pos (smoothTransition.pos_of_pos hx.1)
      (smoothTransition.pos_of_pos (sub_pos.mpr hx.2))) zero_lt_one
  have hz (x : ℝ) (hx : x∉Icc (2:ℝ) 3) : ρ x=0 := by
    by_cases h : x<2
    · change x*smoothTransition (x-2)*smoothTransition (3-x)/D=0
      rw [smoothTransition.zero_of_nonpos (sub_nonpos.2 h.le),mul_zero,zero_mul,zero_div]
    · have h' : 3<x := lt_of_not_ge fun hh=>hx ⟨le_of_not_gt h,hh⟩
      change x*smoothTransition (x-2)*smoothTransition (3-x)/D=0
      rw [smoothTransition.zero_of_nonpos (sub_nonpos.2 h'.le),mul_zero,zero_div]
  refine ⟨?_,?_,?_,⟨5/2,by norm_num,?_⟩⟩
  · change ContDiff ℝ 1 (fun x:ℝ=>x*smoothTransition (x-2)*smoothTransition (3-x)/D)
    apply ContDiff.div_const
    exact (contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  · intro x hx
    exact hz x (fun hh=>hx (Icc_subset_Icc (by norm_num) (by norm_num) hh))
  · intro x
    by_cases h : x∈Icc (2:ℝ) 3
    · change 0≤x*smoothTransition (x-2)*smoothTransition (3-x)/D
      exact div_nonneg (mul_nonneg (mul_nonneg (zero_le_two.trans h.1)
        (smoothTransition.nonneg _)) (smoothTransition.nonneg _)) hD.le
    · rw [hz x h]
  · change 0<(5/2:ℝ)*smoothTransition (5/2-2)*smoothTransition (3-5/2)/D
    exact div_pos (mul_pos (mul_pos (by norm_num) (smoothTransition.pos_of_pos (by norm_num)))
      (smoothTransition.pos_of_pos (by norm_num))) hD


end H1CrossRawTaylorBridge

open H1GramBridge_CrossCusp H1CrossRawTaylorBridge Filter Finset Real Set MeasureTheory
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate ContDiff MatrixGroups Interval InnerProductSpace
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

private theorem complex_hilbert_cfc (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint := by
  infer_instance

def H1 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃i:A.range⧸G q,i.out⁻¹•fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹•z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 ∀r s:ℕ,0<r→0<s→∀a b:ℤ,(r:ℤ)*a+s*b=1→let q:=r*s
 ∀W:SL(2,ℝ),(W:Matrix (Fin 2) (Fin 2) ℝ)=!![sqrt (r:ℝ),-(b:ℝ)/sqrt (r:ℝ);(s:ℝ)*sqrt (r:ℝ),(a:ℝ)*sqrt (r:ℝ)]→let m:=μ q
 let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u:X|∃f:ℍ→ℂ,(∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G q) z,f (γ•z)=f z)∧
 ∃(h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→
 let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let E:=B.topologicalClosure;let S:=(B.map p.toLinearMap).topologicalClosure
 ∀[CompleteSpace E] [CompleteSpace S],
 ∃(τ:Multiplicative ℤ→*G q)(J:E→L[ℂ] S)(K:S≃ₗᵢ[ℂ] S),(∀k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))∧
 τ.range=U q∧(∀x,(J x).val=p x.val)∧
 (let T:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 IsSelfAdjoint T∧‖T‖≤1∧Commute T K.toLinearIsometry.toContinuousLinearMap)∧
 ∀(a b Y:ℝ)(f:ℝ→ℝ),0<a → 0<Y → ContDiff ℝ 1 f → (∀x∉Set.Icc a b,f x=0)→
 ∀(I:Finset ℤ)(c:ℤ→ℂ),(∀n∈I,n≠0)→let g (x:ℝ):=f (Y*x)/sqrt Y
 ∃v:S,(v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g z)∧
 (v.val:ℍ→ℂ)=ᵐ[m] (fun z=>∑' j:G q⧸τ.range,let x:=j.out⁻¹•z;
 ∑ n∈I,c n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ)))∧
 ((K v).val:ℍ→ℂ)=ᵐ[m] (fun z=>∑ n∈I,c n*F q n g (W•z))

def H2 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ L l u U:ℝ,L≤U→L<l→u<U→∃ C≥(0:ℝ),
 ∀ (w:ℝ→ℝ),ContDiff ℝ (4:ℕ) w→(∀ x∉Set.Icc l u,w x=0)→let I(f:ℝ→ℝ):=∫ x in L..U,|f x|
 let W(x:ℝ):=(2*π)^2*exp (2*x)
 let K(f:ℝ→ℝ):=I (fun x=>W x*f x)+I (deriv (deriv f))
 ∀ M:ℝ,max 1 (max (I w*(1+max 0 (-L)))
 ((K (fun x=>W x*w x)+K (deriv (deriv w)))*exp ((2*π)^2*exp (2*max 0 U)/2)))≤M→∀ q:ℕ,0<q→∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d(f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u|∃ f:ℍ→ℂ,
 (∀ z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀ (γ:G q) z,f (γ•z)=f z)∧∃ (h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let Z:=B.map p.toLinearMap
 let E:=B.topologicalClosure
 let S:=Z.topologicalClosure
 ∀ [CompleteSpace E] [CompleteSpace S] [ContinuousFunctionalCalculus ℝ (S→L[ℂ] S) IsSelfAdjoint],
 ∀ (J:E→L[ℂ] S),(∀ x,(J x).val=p x.val)→let T:S→L[ℂ] S:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 ∀ hT:IsSelfAdjoint T,
 ∀ (P Y:ℝ),0<P→1≤Y→∀ (J:Finset ℤ)(c:ℤ→ℂ),
 (∀ n∈J,n≠0∧(n.natAbs:ℝ)∈Set.Icc P (2*P))→let f(x:ℝ):=sqrt x*w (log x+log Y)
 let F(z:ℍ):ℂ:=∑' j:G q⧸τ.range,(let x:=j.out⁻¹•z; ∑ n∈J,c n*((f (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)))
 ∀ (v:S),(v.val:ℍ→ℂ)=ᵐ[m] F→let B:=C*(M*(1+log Y))^2*(1+P/q)*(∑ n∈J,‖c n‖^2)
 ∃ d>0,∀ δ∈Set.Ioc 0 d,∀ g h:C(spectrum ℝ T,ℝ),
 (∀ r:spectrum ℝ T,let a:ℝ:=r;let b:=max 0 (min 1 ((4/5-a)/δ))
 g r=sqrt b∧h r=sqrt (1-(b+max 0 (min 1 ((a-4/5)/δ)))))→‖cfcHom hT g v‖^2≤B∧‖cfcHom hT h v‖^2≤B

def H3 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ (a b:ℝ)(f:ℝ→ℝ),0<a→a<b→(∀ x∉Set.Icc a b,f x=0)→ ContDiff ℝ 1 f→(∀ x,0≤f x)→(∃ x∈Set.Icc a b,0<f x)→∃ C≥(0:ℝ),∃ D>(0:ℝ),∀ q:ℕ,0<q→∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u|∃ f:ℍ→ℂ,
 (∀ z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀ (γ:G q) z,f (γ•z)=f z)∧∃ (h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let Z:=B.map p.toLinearMap
 let E:=B.topologicalClosure
 let S:=Z.topologicalClosure
 ∀ [CompleteSpace E] [CompleteSpace S] [ContinuousFunctionalCalculus ℝ (S→L[ℂ] S) IsSelfAdjoint],
 ∀ (J:E→L[ℂ] S),(∀ x,(J x).val=p x.val)→let T:S→L[ℂ] S:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 ∀ hT:IsSelfAdjoint T,
 ∀ (U:Finset ℤ)(c:ℤ→ℂ),(∀ n∈U,n≠0)→let F (w:ℝ→ℝ)(Y:ℝ)(z:ℍ):ℂ:=∑' j:G q⧸τ.range,(let x:=j.out⁻¹•z; ∑ n∈U,c n*((w (Y*(n.natAbs*x.im))/sqrt Y:ℝ):ℂ)*
 Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ))

 ∀ (Y:ℝ),1≤Y→∀ u:S,(u.val:ℍ→ℂ)=ᵐ[m] F f 1→∀ g:C(spectrum ℝ T,ℝ),
 (∀ r:spectrum ℝ T,(r:ℝ)∉Set.Icc (4/5:ℝ) 1 → g r=0)→
 let A (r:ℝ):=Y^(sqrt (5/4-(max r (1/2))⁻¹))
 (∀(M:ℝ)(w:ℝ→ℝ),0≤M → ContDiff ℝ 1 w→(∀ x∉Set.Icc a b,w x=0)→(∀ x,|w x|≤M)→
 ∀v:S,(v.val:ℍ→ℂ)=ᵐ[m] F w Y→∃ y:C(spectrum ℝ T,ℝ),
 (∀r:spectrum ℝ T,(r:ℝ)∈Set.Icc (4/5:ℝ) 1→|y r|≤C*M*(1+log Y)*A r)∧cfcHom hT g v=cfcHom hT (g*y) u)∧
 (∀w:C(spectrum ℝ T,ℝ),(∀r,|g r|≤1)→(∀r:spectrum ℝ T,w r=g r*A r)→‖cfcHom hT w u‖≤D*sqrt (∫z,‖F f Y z‖^2 ∂m))

def H4 : Prop :=
  (∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
 ‖∑ u:ZMod (p^k),if IsUnit u then
 ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
 ≤ ((k+1:ℕ):ℝ)*sqrt (p^k:ℕ)) ∧
  (let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ (f:ℝ→ℝ)(a b:ℝ),
 0<a→a<b→ ContDiff ℝ 1 f→(∀ y∉Set.Icc a b,f y=0)→(∀ y,0≤f y)→(∃ y∈Set.Icc a b,0<f y)→∃ C≥(0:ℝ),∀ q:ℕ,0<q→∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u|∃ f:ℍ→ℂ,
 (∀ z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀ (γ:G q) z,f (γ•z)=f z)∧∃ (h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let Z:=B.map p.toLinearMap
 let E:=B.topologicalClosure
 let S:=Z.topologicalClosure
 ∀ [CompleteSpace E] [CompleteSpace S] [ContinuousFunctionalCalculus ℝ (S→L[ℂ] S) IsSelfAdjoint],
 ∀ (J:E→L[ℂ] S),(∀ x,(J x).val=p x.val)→let T:S→L[ℂ] S:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 ∀ hT:IsSelfAdjoint T,
 
 ∀ (N Y:ℝ)(U:Finset ℤ)(c:ℤ→ℂ),0<N→1≤Y→(∀ n∈U,n≠0∧(n.natAbs:ℝ)∈Set.Icc N (2*N))→let F (z:ℍ):ℂ:=∑' j:G q⧸τ.range,(let x:=j.out⁻¹•z; ∑ n∈U,c n*((f (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)))
 ∀ (v:S),(v.val:ℍ→ℂ)=ᵐ[m] F→∀ g w:C(spectrum ℝ T,ℝ),(∀ r:spectrum ℝ T,(r:ℝ)∉Set.Icc (4/5:ℝ) 1 → g r=0)→(∀ r,|g r|≤1)→(∀ r:spectrum ℝ T,w r=g r*Y^(sqrt (5/4-(max (r:ℝ) (1/2))⁻¹)))→‖cfcHom hT w v‖^2≤C*(1+sqrt (N*Y/q))*(1+sqrt (N/q))*(∑ n∈U,‖c n‖^2))


set_option maxHeartbeats 36000000 in
theorem main : H1→H2→H3→H4→OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro hAtkin hReg hTD hSharp
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3
  intro act Γ μ U F Z ρ Mass f ε hε
  have hSp := atkin_value_data_gives_ordinary hAtkin
  obtain ⟨n,hScales⟩ := cross_reference_grid_scales hε
  refine ⟨n,?_⟩
  intro D hD
  let a₀ : ℝ := 1/4096
  let b₀ : ℝ := 64
  let lo := log a₀
  let hi := log b₀
  let lo' := log (1/2048:ℝ)
  let hi' := log (48:ℝ)
  have ha₀ : 0<a₀ := by norm_num [a₀]
  have hab : a₀<b₀ := by norm_num [a₀,b₀]
  have hlo : lo<lo' := log_lt_log ha₀ (by norm_num [a₀])
  have hhi : hi'<hi := log_lt_log (by norm_num) (by norm_num [b₀])
  have hspan : lo≤hi := log_le_log ha₀ hab.le
  obtain ⟨hρd,hρs,hρn,hρp⟩ := literal_slice_reference_profile
  obtain ⟨K,hK,hRegular⟩ := hReg lo lo' hi' hi hspan hlo hhi
  obtain ⟨C_T,hC_T,C_D,hC_D,hExceptional⟩ := hTD a₀ b₀ ρ ha₀ hab hρs hρd hρn hρp
  obtain ⟨C_S,hC_S,hSharpRight⟩ := hSharp.2 ρ a₀ b₀ ha₀ hab hρd hρs hρn hρp
  obtain ⟨M,hM,hProfiles⟩ := uniform_taylor_numeric
  let C_X := C_D^2*D*C_S
  let C := (6*K+C_T^2*sqrt C_X)*M^2
  have hX₀ : 0≤C_X := by dsimp only [C_X]; positivity
  have hC : 0≤C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P N L m Y Q A B I J hP hPL hN hNL hPA hI hIA hJB hQ hY Y₁ hMass d t s ht hs
  let Y₂ := max 1 (Y^2*P/L^2)
  let b := (L/P)^((n:ℝ)+1)⁻¹
  obtain ⟨hY₁,hY₂,hScale,hLoss⟩ := hScales P L Y hP hPL
  have hP₀ : 0<P := zero_lt_one.trans_le hP
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have hL₀ : 0<L := hP₀.trans_le hPL
  have hY₀ : 0<Y := zero_lt_one.trans_le hY
  have hY₁₀ : 0<Y₁ := zero_lt_one.trans_le hY₁
  have hY₂₀ : 0<Y₂ := zero_lt_one.trans_le hY₂
  have hb : 1≤b := one_le_rpow ((one_le_div hP₀).2 hPL) (inv_nonneg.mpr (by positivity))
  have hAabs := cross_interval_positive_abs hP₀ hPA hIA
  have haN (i : ℕ) (hi : i∈range I) : A+(i:ℤ)≠0 :=
    Int.natAbs_pos.mp (Nat.cast_pos.mp (hP₀.trans_le (hAabs i hi).1))
  have hbN (j : ℕ) (hj : j∈range J) : B+(j:ℤ)≠0 :=
    Int.natAbs_pos.mp (Nat.cast_pos.mp (hN₀.trans_le (hJB j hj).1))
  let eA : ℕ↪ℤ := ⟨fun i => -(A + (i : ℤ)), fun i j hij => by
      change -(A + (i : ℤ)) = -(A + (j : ℤ)) at hij
      omega⟩
  let eB : ℕ↪ℤ := ⟨fun i => -(B + (i : ℤ)), fun i j hij => by
      change -(B + (i : ℤ)) = -(B + (j : ℤ)) at hij
      omega⟩
  let IA := (range I).map eA
  let IB := (range J).map eB
  have hAd := (negative_interval_embedding_facts A I P hP₀ hAabs).2.1
  have hBd := (negative_interval_embedding_facts B J N hN₀ hJB).2.1
  have hCardA : (IA.card:ℝ)≤2*P := by simpa only [IA,card_map,card_range] using hI
  by_cases hEmpty : Q=∅
  · subst Q
    simp
  by_cases hI₀ : I=0
  · simp only [hI₀,Finset.range_zero,sum_empty,norm_zero,sum_const,nsmul_zero]
    positivity
  have hM₀ : 0 ≤ m := by
    obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hEmpty
    exact (Nat.cast_nonneg (α:=ℝ) _).trans (hQ q hq).2.2.2
  let Q₀ := Q.image (fun q=>q.1*q.2)
  let level (i : Q) : Q₀ := ⟨i.val.1*i.val.2,mem_image_of_mem _ i.property⟩
  have hPos₂ (i : Q) : 0 < i.val.2 := by
    have hqr : 0 < i.val.1 * i.val.2 := Nat.cast_pos.mp (hL₀.trans_le (hQ i i.property).2.2.1.1)
    exact Nat.pos_of_ne_zero (fun h => (Nat.ne_of_gt hqr) (by rw [h, mul_zero]))
  have hData (q : Q₀) : 2≤q.val∧(q.val:ℝ)∈Icc L (2*L)∧(q.val.divisors.card:ℝ) ≤ m := by
    obtain ⟨i,hi,he⟩ := mem_image.mp q.property
    have e : (q.val:ℕ)=i.1*i.2 := he.symm
    rw [e]
    have hT := hQ i hi
    refine ⟨?_,hT.2.2.1,hT.2.2.2⟩
    have hi₁ : 2 ≤ i.1 := hT.1
    have hi₂ : 1 ≤ i.2 := hPos₂ ⟨i,hi⟩
    simpa only [mul_one] using Nat.mul_le_mul hi₁ hi₂
  have hq (q : Q₀) : 0<q.val := (by decide : 0<2).trans_le (hData q).1
  have hFiber (q : Q₀) : ((Q.attach.filter fun i=>level i=q).card:ℝ) ≤ m := by
    classical
    have hSub : (Q.attach.filter fun i=>level i=q) ⊆
        (Q.attach.filter fun i=>i.val.1*i.val.2=q.val) := by
      intro i hi
      obtain ⟨hI,hqeq⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hI,congrArg Subtype.val hqeq⟩
    exact (Nat.cast_le.2 ((Finset.card_le_card hSub).trans (product_level_divisor_fiber (hq q)))).trans (hData q).2.2
  let L₂ (q : Q₀) := Lp ℂ 2 (μ q.val)
  let X (q : Q₀) := WithLp 2 (L₂ q×WithLp 2 (L₂ q×L₂ q))
  let d₀ (f : ℍ→ℂ) (v : ℂ) (z : ℍ) : ℂ := (z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
  let Bq (q : Q₀) : Submodule ℂ (X q) := Submodule.span ℂ {u:X q|∃f:ℍ→ℂ,
    (∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:Γ q.val) z,f (γ•z)=f z)∧
    ∃(h₀:MemLp f 2 (μ q.val))(h₁:MemLp (d₀ f 1) 2 (μ q.val))(h₂:MemLp (d₀ f Complex.I) 2 (μ q.val)),
    u=WithLp.toLp 2 (h₀.toLp f,WithLp.toLp 2 (h₁.toLp (d₀ f 1),h₂.toLp (d₀ f Complex.I)))}
  let p (q : Q₀) : X q→L[ℂ] L₂ q := WithLp.fstL 2 ℂ _ _
  let E (q : Q₀) := (Bq q).topologicalClosure
  let S (q : Q₀) := ((Bq q).map (p q).toLinearMap).topologicalClosure
  letI : ∀q:Q₀,CompleteSpace (E q) := fun q=>
    completeSpace_coe_iff_isComplete.mpr (Bq q).isClosed_topologicalClosure.isComplete
  haveI completeS (q : Q₀) : CompleteSpace (S q) :=
    completeSpace_coe_iff_isComplete.mpr ((Bq q).map (p q).toLinearMap).isClosed_topologicalClosure.isComplete
  haveI cfcS (q : Q₀) : ContinuousFunctionalCalculus ℝ (S q →L[ℂ] S q) IsSelfAdjoint :=
    complex_hilbert_cfc (S q)
  classical
  have hPre (q : Q₀) := hSp q.val (hq q) (Bq q) rfl
  choose τ pr hτ hτR hPr hResol hValues using hPre
  have hRange (q : Q₀) (a b Y : ℝ) (φ : ℝ → ℝ) (ha : 0 < a) (hY : 0 < Y)
      (hφ : ContDiff ℝ 1 φ) (hsupp : ∀ x ∉ Set.Icc a b, φ x = 0)
      (B : ℤ) (N : ℕ) (hn : ∀ i ∈ Finset.range N, B + (i : ℤ) ≠ 0) :=
    let g (x : ℝ) := φ (Y * x) / sqrt Y
    let D (J : Finset ℤ) (z : ℍ) : ℂ :=
      ∑' j : Γ q.val ⧸ (τ q).range, let x := j.out⁻¹ • z
      ∑ n ∈ J, (g (n.natAbs * x.im) : ℂ) * Complex.exp (n * (2 * π * Complex.I) * x.re) /
        ((sqrt n.natAbs : ℝ) : ℂ)
    have hFinite (J : Finset ℤ) (hJ : ∀ n ∈ J, n ≠ 0) :
        ∃ u : S q, (u.val : ℍ → ℂ) =ᵐ[μ q.val] (fun z => ∑ n ∈ J, F q.val n g z) ∧
          (u.val : ℍ → ℂ) =ᵐ[μ q.val] D J := by
      obtain ⟨u, h₁, h₂⟩ := hValues q a b Y φ ha hY hφ hsupp J (fun _ => 1) hJ
      exact ⟨u, by simpa only [one_mul] using h₁, by simpa only [D, one_mul] using h₂⟩
    range_vectors_from_dilated_coordinates (S q) (fun n => F q.val n g) D hFinite B N hn
  let T (q : Q₀) : S q→L[ℂ] S q := (pr q).comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E q) (F:=S q) (pr q))
  have hT (q : Q₀) : IsSelfAdjoint (T q) := (hResol q).1
  have hTn (q : Q₀) : ‖T q‖≤1 := (hResol q).2
  have hBez (i : Q) : (i.val.1:ℤ)*i.val.1.gcdA i.val.2+(i.val.2:ℤ)*i.val.1.gcdB i.val.2=1 := by
    rw [← Nat.gcd_eq_gcd_ab,(hQ i i.property).2.1.gcd_eq_one]
    rfl
  have hr (i : Q) : 0 < i.val.1 := (by decide : (0 : ℕ) < 2).trans_le (hQ i i.property).1
  have hMatrixExists (i : Q) := actual_atkin_matrix_exists (hr i) (hBez i)
  choose W hW using hMatrixExists
  have hAtLevel (i : Q) := atkin_weighted_interval_with_common_level hAtkin
    i.val.1 i.val.2 (hr i) (hPos₂ i) (i.val.1.gcdA i.val.2) (i.val.1.gcdB i.val.2) (hBez i) (W i) (hW i)
    (Bq (level i)) rfl (τ (level i)) (pr (level i)) (hτ (level i)) (hPr (level i))
  choose AtK hAtR hAtT hAtValues using hAtLevel
  have hCom (i : Q) (g : C(spectrum ℝ (T (level i)),ℝ)) (x : S (level i)) :
      cfcHom (hT (level i)) g (AtK i x)=AtK i (cfcHom (hT (level i)) g x) :=
    window_of_commuting_isometry (T (level i)) (hT (level i)) (AtK i) (hAtT i).2.2 g x
  have hCom' (i : Q) := cfc_inverse_isometry_commutes (T (level i)) (hT (level i)) (AtK i) (hCom i)
  obtain ⟨wA,hwA,hwAs,hwAM,hhA,hhAw,hhAs,hhAM⟩ := hProfiles s hs
  obtain ⟨wB,hwB,hwBs,hwBM,hhB,hhBw,hhBs,hhBM⟩ := hProfiles t ht
  have hAprof (i : Q) := hAtValues i a₀ b₀ Y (fun x=>
    smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-s) 0^5/120)
    ha₀ hY₀ hhA hhAs A I haN (fun _=>1)
  have hBprof (i : Q) := hAtValues i a₀ b₀ Y (fun x=>
    smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120)
    ha₀ hY₀ hhB hhBs B J hbN (d i)
  have hAref (q : Q₀) := hRange q a₀ b₀ 1 ρ ha₀ zero_lt_one hρd hρs A I haN
  have hBref (i : Q) := hAtValues i a₀ b₀ 1 ρ ha₀ zero_lt_one hρd hρs B J hbN (d i)
  have hAscale (q : Q₀) := hRange q a₀ b₀ Y₁ ρ ha₀ hY₁₀ hρd hρs A I haN
  choose u um huIn huOut hKuOut huMode hKuMode using hAprof
  choose v vm hvIn hvOut hKvOut hvMode hKvMode using hBprof
  choose u₀ u₀m hu₀In hu₀Out hu₀Mode hu₀Mass using hAref
  choose v₀ v₀m hv₀In hv₀Out hKv₀Out hv₀Mode hKv₀Mode using hBref
  choose uZ uZm huZIn huZOut huZMode huZMass using hAscale
  let orbit (q : Q₀) (I : Finset ℤ) (c : ℤ→ℂ) (φ : ℝ→ℝ) (V : ℝ) (z : ℍ) : ℂ :=
    ∑' j:Γ q.val⧸(τ q).range,let x:=j.out⁻¹•z;∑ n∈I,c n*
      (((φ (V*(n.natAbs*x.im))/sqrt V:ℝ):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ))
  let cB (i : Q) (n : ℤ) := d i (Int.toNat (-n-B))
  have hBlookup (i : Q) (j : ℕ) : cB i (eB j)=d i j :=
    weighted_negative_interval_lookup B (d i) j
  let Raw (i : Q) := ∑ k∈range I,∑ j∈range J,d i j*Z i.val.1 i.val.2 (A+k) (B+j) (f Y t) (f Y s)
  have hRawGram (i : Q) : Raw i=⟪AtK i (u i),v i⟫_ℂ := by
    have h :=
      cross_values_finite_weighted_gram (S (level i)) (range I) (range J)
        (AtK i (u i)) (v i) (fun k=>AtK i (um i k)) (vm i)
        (fun k z=>F (level i).val (eA k) (f Y s) (W i • z))
        (fun j=>F (level i).val (eB j) (f Y t)) (d i)
        (by simpa only [one_mul] using hKuOut i) (hvOut i) (hKuMode i) (hvMode i)
    have hw (z:ℍ) := atkin_literal_mobius_coordinates (hr i) z (W i) (hW i)
    simp_rw [hw] at h
    exact h.symm

  let U₀ := M*(1+log Y)
  have hM₁ : 0≤M := zero_le_one.trans hM
  have hU₀ : 0≤U₀ := mul_nonneg hM₁ (add_nonneg zero_le_one (log_nonneg hY))
  let m₀ (i : Q) := ∑ j∈range J,‖d i j‖^2
  have hmc (i : Q) : 0 ≤ m₀ i := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hCsum (i : Q) : (∑ n∈IB,‖cB i n‖^2)=m₀ i := by
    simp only [IB,sum_map,hBlookup,m₀]
  let reg (q : Q₀) (x : S q) (D : ℝ) : Prop :=
    ∃ a > 0, ∀ δ ∈ Set.Ioc (0 : ℝ) a, ∀ l m : C(spectrum ℝ (T q), ℝ),
      (∀ t : spectrum ℝ (T q), let α : ℝ := t;let b:=max 0 (min 1 ((4/5-α)/δ))
        l t=sqrt b∧m t=sqrt (1-(b+max 0 (min 1 ((α-4/5)/δ)))))→
      ‖cfcHom (hT q) l x‖^2≤D ∧ ‖cfcHom (hT q) m x‖^2≤D
  have hRegularOne (q : Q₀) (I : Finset ℤ) (c : ℤ→ℂ) (P₀ : ℝ) (hP₀ : 0<P₀)
      (hI₀ : ∀n∈I,n≠0∧(n.natAbs:ℝ)∈Icc P₀ (2*P₀))
      (φ w : ℝ→ℝ) (hw : ContDiff ℝ (4:ℕ) w) (hws : ∀x∉Icc lo' hi',w x=0)
      (hwm :
        let I (f:ℝ→ℝ):=∫ x in lo..hi,|f x|
        let B (x:ℝ):=(2*π)^2*exp (2*x)
        let K (f:ℝ→ℝ):=I (fun x=>B x*f x)+I (deriv (deriv f))
        max 1 (max (I w*(1+max 0 (-lo)))
          ((K (fun x=>B x*w x)+K (deriv (deriv w)))*exp ((2*π)^2*exp (2*max 0 hi)/2)))≤M)
      (hφw : ∀x,φ x=sqrt x*w (log x))
      (x : S q) (hx : (x.val:ℍ→ℂ)=ᵐ[μ q.val] orbit q I c φ Y) :
      reg q x (K*U₀^2*(1+P₀/(q.val:ℝ))*(∑ n∈I,‖c n‖^2)) := by
    have hx' : (x.val:ℍ→ℂ)=ᵐ[μ q.val] fun z=>
        ∑' j:Γ q.val⧸(τ q).range,let y:=j.out⁻¹•z;∑ n∈I,c n*
          (((sqrt (n.natAbs*y.im)*w (log (n.natAbs*y.im)+log Y):ℝ):ℂ)*
          Complex.exp (n*(2*π*Complex.I)*y.re)/(sqrt (n.natAbs:ℝ):ℂ)) := by
      refine hx.trans (Filter.Eventually.of_forall fun z=> ?_)
      unfold orbit
      refine tsum_congr fun j=> ?_
      dsimp only
      refine sum_congr rfl fun n _=> ?_
      rw [literal_radial_dilation_log hY₀ φ w hφw]
    exact hRegular w hw hws M hwm q.val (hq q) (τ q) (hτ q)
      (μ q.val) rfl (Bq q) rfl (pr q) (hPr q) (hT q) P₀ Y hP₀ hY I c hI₀ x hx'
  have hWeakReg (q : Q₀) (x : S q) (A B : ℝ) (h : reg q x A) (hAB : A≤B) : reg q x B := by
    obtain ⟨a,ha,hreg⟩ := h
    refine ⟨a,ha,?_⟩
    intro δ hδ l m hm
    obtain ⟨h₁,h₂⟩ := hreg δ hδ l m hm
    exact ⟨h₁.trans hAB,h₂.trans hAB⟩
  have hRegA (i:Q) : reg (level i) (u i) (4*K*P*U₀^2) := by
    apply hWeakReg _ _ _ _
      (hRegularOne (level i) IA (fun _=>1) P hP₀ hAd _ wA hwA hwAs hwAM hhAw (u i) (huIn i))
    simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
    exact four_regular_mass_bound hK (hq (level i)) hPL (hData (level i)).2.1.1 hCardA (Nat.cast_nonneg _)
  have hRegB (i:Q) : reg (level i) (v i) (2*K*U₀^2*m₀ i) := by
    apply hWeakReg _ _ _ _
      (hRegularOne (level i) IB (cB i) N hN₀ hBd _ wB hwB hwBs hwBM hhBw (v i) (hvIn i))
    rw [hCsum i]
    have hb : N/((level i).val:ℝ)≤1 := (div_le_one (Nat.cast_pos.2 (hq (level i)))).2
      (hNL.trans (hData (level i)).2.1.1)
    calc
      _ ≤ K*U₀^2*2*m₀ i := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hb]) (mul_nonneg hK (sq_nonneg _))) (hmc i)
      _ = _ := by ring
  let ok (i : Q) (δ : ℝ) : Prop :=
    ∀ l m:C(spectrum ℝ (T (level i)),ℝ),
      (∀ t : spectrum ℝ (T (level i)), let α : ℝ := t;let b:=max 0 (min 1 ((4/5-α)/δ))
        l t=sqrt b∧m t=sqrt (1-(b+max 0 (min 1 ((α-4/5)/δ)))))→
      (‖cfcHom (hT (level i)) l (u i)‖^2≤4*K*P*U₀^2 ∧ ‖cfcHom (hT (level i)) m (u i)‖^2≤4*K*P*U₀^2) ∧
      (‖cfcHom (hT (level i)) l (v i)‖^2≤2*K*U₀^2*m₀ i ∧ ‖cfcHom (hT (level i)) m (v i)‖^2≤2*K*U₀^2*m₀ i)
  have hLocal (i : Q) : ∃ a : ℝ, 0 < a ∧ ∀ δ : ℝ, 0 < δ → δ ≤ a → ok i δ := by
    obtain ⟨a,ha,hA⟩ := hRegA i
    obtain ⟨b,hb,hB⟩ := hRegB i
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro δ hδ hδ' l m h
    exact ⟨hA δ ⟨hδ,hδ'.trans (min_le_left _ _)⟩ l m h,hB δ ⟨hδ,hδ'.trans (min_le_right _ _)⟩ l m h⟩
  obtain ⟨δ,hδ,hAll⟩ := cross_cusp_common_threshold Q.attach ok (fun i _=>hLocal i)
  have hMasks (q : Q₀) := three_windows_at_four_fifths (T q) (hT q) (hTn q) δ hδ
  choose l mid r hForm hrUnit hrSupp hPart using hMasks
  have hCosts (i : Q) := hAll δ hδ le_rfl i (mem_attach Q i) (l (level i)) (mid (level i)) (hForm (level i))
  let project (q : Q₀) (mask : C(spectrum ℝ (T q), ℝ)) (x : S q) : S q :=
    cfcHom (R := ℝ) (instCFC := cfcS q) (hT q) mask x
  have hProject (i : Q) (mask : C(spectrum ℝ (T (level i)), ℝ)) (x : S (level i)) :
      project (level i) mask (AtK i x) = AtK i (project (level i) mask x) :=
    hCom i mask x
  let x₀ (i : Q) := project (level i) (l (level i)) (AtK i (u i))
  let x₁ (i : Q) := project (level i) (mid (level i)) (AtK i (u i))
  let x₂ (i : Q) := project (level i) (r (level i)) (AtK i (u i))
  let y₀ (i : Q) := project (level i) (l (level i)) (v i)
  let y₁ (i : Q) := project (level i) (mid (level i)) (v i)
  let y₂ (i : Q) := project (level i) (r (level i)) (v i)
  have hPart' (i : Q) : Raw i=(⟪x₀ i,y₀ i⟫_ℂ+⟪x₁ i,y₁ i⟫_ℂ)+⟪x₂ i,y₂ i⟫_ℂ :=
    (hRawGram i).trans (hPart (level i) (AtK i (u i)) (v i))
  have hNorm (i : Q) (mask : C(spectrum ℝ (T (level i)), ℝ)) :
      ‖project (level i) mask (AtK i (u i))‖^2 =
        ‖project (level i) mask (u i)‖^2 := calc
    _ = ‖AtK i (project (level i) mask (u i))‖^2 :=
      congrArg (fun x : S (level i) => ‖x‖^2) (hProject i mask (u i))
    _ = _ := congrArg (fun a : ℝ => a^2) ((AtK i).norm_map _)
  have hx₀ (i : Q) : ‖x₀ i‖^2≤4*K*P*U₀^2 :=
    (hNorm i (l (level i))).trans_le (hCosts i).1.1
  have hx₁ (i : Q) : ‖x₁ i‖^2≤4*K*P*U₀^2 :=
    (hNorm i (mid (level i))).trans_le (hCosts i).1.2
  have hrAbs (q : Q₀) (t : spectrum ℝ (T q)) : |r q t|≤1 := by
    rw [abs_of_nonneg (hrUnit q t).1]
    exact (hrUnit q t).2
  have hrActive (q : Q₀) (t : spectrum ℝ (T q)) (ht : r q t≠0) : (t:ℝ)∈Set.Icc (4/5 : ℝ) 1 :=
    not_not.mp fun h=>ht (hrSupp q t h)
  let pow (q : Q₀) (V : ℝ) (hV : 0<V) : C(spectrum ℝ (T q),ℝ) :=
    ⟨fun t=>V^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹)),
      continuous_const.rpow (continuous_bessel_coordinate.comp continuous_subtype_val) (fun _=>Or.inl hV.ne')⟩
  let scaledMask (q : Q₀) (V : ℝ) (hV : 0 < V) : C(spectrum ℝ (T q), ℝ) :=
    ContinuousMap.instMul.mul (r q) (pow q V hV)
  let α (q : Q₀) : ℝ := ‖project q (scaledMask q Y₁ hY₁₀) (u₀ q)‖^2
  let β (i : Q) : ℝ := ‖project (level i) (scaledMask (level i) Y₂ hY₂₀) (v₀ i)‖^2
  have hTransOne (q : Q₀) (I : Finset ℤ) (c : ℤ→ℂ) (hI₀ : ∀n∈I,n≠0)
      (φ : ℝ→ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : ∀x∉Icc a₀ b₀,φ x=0) (hφM : ∀x,|φ x|≤M)
      (x ref : S q) (hx : (x.val:ℍ→ℂ)=ᵐ[μ q.val] orbit q I c φ Y)
      (href : (ref.val:ℍ→ℂ)=ᵐ[μ q.val] orbit q I c ρ 1) :
      ∃ g:C(spectrum ℝ (T q),ℝ),
        (∀t,r q t≠0→|g t|≤(C_T*U₀)*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
        project q (r q) x = project q (ContinuousMap.instMul.mul (r q) g) ref := by
    have h₁ := (hExceptional q.val (hq q) (τ q) (hτ q) (μ q.val) rfl (Bq q) rfl (pr q) (hPr q)
      (hT q) I c hI₀ Y hY ref
      (by simpa only [orbit, mul_div_assoc, mul_assoc] using href) (r q) (hrSupp q)).1
    obtain ⟨g,hg,heq⟩ := h₁ M φ hM₁ hφ hφs hφM x
      (by simpa only [orbit, mul_div_assoc, mul_assoc] using hx)
    exact ⟨g,fun t ht=>by simpa only [U₀,mul_assoc] using hg t (hrActive q t ht),heq⟩

  have hLeftOne (q : Q₀) : α q≤C_D^2*(∫ z,
      ‖∑ i∈range I,F q.val (eA i) (fun x=>ρ (Y₁*x)/sqrt Y₁) z‖^2 ∂μ q.val) := by
    have hRep : orbit q IA (fun _=>1) ρ Y₁=ᵐ[μ q.val] (fun z=>
        ∑ i∈range I,F q.val (eA i) (fun x=>ρ (Y₁*x)/sqrt Y₁) z) := by
      simpa only [orbit,one_mul,mul_div_assoc] using (huZIn q).symm.trans (huZOut q)
    have hcomp : (∫ z,‖orbit q IA (fun _=>1) ρ Y₁ z‖^2 ∂μ q.val) =
        ∫ z,‖∑ i∈range I,F q.val (eA i) (fun x=>ρ (Y₁*x)/sqrt Y₁) z‖^2 ∂μ q.val := by
      apply integral_congr_ae
      filter_upwards [hRep] with z hz
      rw [hz]
    have h₁ := (hExceptional q.val (hq q) (τ q) (hτ q) (μ q.val) rfl (Bq q) rfl (pr q) (hPr q)
      (hT q) IA (fun _=>1) (fun n hn=>(hAd n hn).1) Y₁ hY₁ (u₀ q)
      (by simpa only [orbit,one_mul,mul_div_assoc] using hu₀In q) (r q) (hrSupp q)).2
    have hB := h₁ (scaledMask q Y₁ hY₁₀) (hrAbs q) (fun _=>rfl)
    have hB' : ‖project q (scaledMask q Y₁ hY₁₀) (u₀ q)‖≤
        C_D*sqrt (∫ z,‖orbit q IA (fun _=>1) ρ Y₁ z‖^2 ∂μ q.val) := by
      simpa only [orbit,one_mul,mul_div_assoc] using hB
    rw [hcomp] at hB'
    have hz : 0≤∫ z,‖∑ i∈range I,F q.val (eA i) (fun x=>ρ (Y₁*x)/sqrt Y₁) z‖^2 ∂μ q.val :=
      integral_nonneg fun _=>sq_nonneg _
    calc
      _ ≤ (C_D*sqrt (∫ z,‖∑ i∈range I,F q.val (eA i) (fun x=>ρ (Y₁*x)/sqrt Y₁) z‖^2 ∂μ q.val))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hB' 2
      _ = _ := by rw [mul_pow,sq_sqrt hz]
  have hMFull : Mass Y₁ Q₀ A I≤D*(L*P)*(L*P)^(ε/2) := by
    have hi : I-1∈range I := by rw [Finset.mem_range]; omega
    have h := hMass (I-1) hi
    rwa [show I-1+1=I by omega] at h
  have hFirst0 : (∑ q∈Q₀.attach,α q)≤C_D^2*D*(L*P)*(L*P)^(ε/2) := by
    let massAt (q : ℕ) : ℝ := ∫ z,
      ‖∑ i∈range I,F q (eA i) (fun x=>ρ (Y₁*x)/sqrt Y₁) z‖^2 ∂μ q
    have hEq : (∑ q∈Q₀.attach,massAt q.val)=Mass Y₁ Q₀ A I := Finset.sum_attach Q₀ massAt
    calc
      _ ≤ ∑ q∈Q₀.attach,C_D^2*massAt q.val := Finset.sum_le_sum fun q _ => hLeftOne q
      _ = C_D^2*Mass Y₁ Q₀ A I := by rw [← Finset.mul_sum,hEq]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hMFull (sq_nonneg _)).trans_eq (by ring)
  have hFirst : (∑ i∈Q.attach,α (level i))≤(C_D^2*D)*m*(L*P)*(L*P)^(ε/2) := by
    have hh := reference_mass_lift_over_factor_fibers Q.attach Q₀.attach level α m
      (fun i _=>mem_attach Q₀ (level i)) (fun q _=>hFiber q) (fun q _=>sq_nonneg _)
    exact hh.trans ((mul_le_mul_of_nonneg_left hFirst0 hM₀).trans_eq (by ring))
  have hSecond (i : Q) : β i≤C_S*(1+sqrt (N*Y₂/L))*(1+sqrt (N/L))*m₀ i := by
    let q := level i
    have hRef : ((v₀ i).val : ℍ → ℂ) =ᵐ[μ q.val] orbit q IB (cB i) ρ 1 := hv₀In i
    have hB := hSharpRight q.val (hq q) (τ q) (hτ q) (μ q.val) rfl (Bq q) rfl (pr q) (hPr q) (hT q)
      N Y₂ IB (cB i) hN₀ hY₂ hBd (v₀ i)
      (by simpa only [orbit, one_mul, sqrt_one, div_one] using hRef)
      (r q) (scaledMask q Y₂ hY₂₀) (hrSupp q) (hrAbs q) (fun _=>rfl)
    have h₁ : sqrt (N*Y₂/(q.val:ℝ)) ≤ sqrt (N*Y₂/L) := sqrt_le_sqrt
      (div_le_div_of_nonneg_left (by positivity) hL₀ (hData q).2.1.1)
    have h₂ : sqrt (N/(q.val:ℝ)) ≤ sqrt (N/L) := sqrt_le_sqrt
      (div_le_div_of_nonneg_left hN₀.le hL₀ (hData q).2.1.1)
    calc
      β i ≤ C_S*(1+sqrt (N*Y₂/(q.val:ℝ)))*(1+sqrt (N/(q.val:ℝ)))*(∑ n∈IB,‖cB i n‖^2) := hB
      _ = C_S*(1+sqrt (N*Y₂/(q.val:ℝ)))*(1+sqrt (N/(q.val:ℝ)))*m₀ i :=
        congrArg (fun a : ℝ => C_S*(1+sqrt (N*Y₂/(q.val:ℝ)))*(1+sqrt (N/(q.val:ℝ)))*a) (hCsum i)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) hC_S)
          (add_le_add le_rfl h₂) (by positivity) (by positivity)) (hmc i)
  let z (i : Q) := ‖⟪x₂ i,y₂ i⟫_ℂ‖
  have hPoint (i : Q) : z i≤((C_T*U₀)*(C_T*U₀)*sqrt b)*(sqrt (α (level i))*sqrt (β i)) := by
    let q := level i
    have href : ((u₀ q).val : ℍ → ℂ) =ᵐ[μ q.val] orbit q IA (fun _ => 1) ρ 1 := by
      simpa only [orbit, one_mul] using hu₀In q
    obtain ⟨g,hg,hx⟩ := hTransOne q IA (fun _=>1) (fun n hn=>(hAd n hn).1)
      _ hhA hhAs hhAM (u i) (u₀ q) (huIn i) href
    obtain ⟨j,hj,hy⟩ := hTransOne q IB (cB i) (fun n hn=>(hBd n hn).1)
      _ hhB hhBs hhBM (v i) (v₀ i) (hvIn i) (hv₀In i)
    have h := exceptional_atkin_window_real_scales (T q) (hT q) (AtK i).symm (hCom' i)
      (u i) (v i) (u₀ q) (v₀ i) (r q) g j
      (mul_nonneg hC_T hU₀) (mul_nonneg hC_T hU₀) hY₁₀ hY₂₀ hY₀ hb hScale
      (hrActive q) hg hj hx hy
    have hInner : ⟪x₂ i,y₂ i⟫_ℂ=
      ⟪project q (r q) (u i),(AtK i).symm (project q (r q) (v i))⟫_ℂ := by
      dsimp only [x₂, y₂, q]
      refine (congrArg (fun x : S (level i) => ⟪x, project (level i) (r (level i)) (v i)⟫_ℂ)
        (hProject i (r (level i)) (u i))).trans ?_
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (AtK i).inner_map_map (project (level i) (r (level i)) (u i))
          ((AtK i).symm (project (level i) (r (level i)) (v i)))
    have hα : sqrt (α (level i)) = ‖project q (scaledMask q Y₁ hY₁₀) (u₀ q)‖ :=
      Real.sqrt_sq (norm_nonneg _)
    have hβ : sqrt (β i) = ‖project q (scaledMask q Y₂ hY₂₀) (v₀ i)‖ :=
      Real.sqrt_sq (norm_nonneg _)
    rw [show z i=‖⟪x₂ i,y₂ i⟫_ℂ‖ from rfl,hInner,hα,hβ]
    exact h.trans_eq (mul_assoc _ _ _)
  let Cost := m*(L*P)*(L*P)^ε*(1+sqrt (N*Y₂/L))*(1+sqrt (N/L))
  let dMass := ∑ i∈Q.attach,m₀ i
  have hCost : 0≤Cost := by dsimp only [Cost]; positivity
  have hdm : 0≤dMass := sum_nonneg fun i _=>hmc i
  have hExSq := exceptional_cross_reference_aggregate Q.attach (fun i=>α (level i)) β m₀ z
    (mul_nonneg hC_T hU₀) (mul_nonneg hC_T hU₀) hP₀ hL₀ hb hLoss
    (mul_nonneg (sq_nonneg C_D) hD) hC_S hM₀
    (fun _ _=>sq_nonneg _) (fun _ _=>sq_nonneg _) (fun i _=>hmc i) (fun _ _=>norm_nonneg _)
    (fun i _=>hPoint i) hFirst (fun i _=>hSecond i)
  have hEx : (∑i∈Q.attach,‖⟪x₂ i,y₂ i⟫_ℂ‖)≤
      (C_T^2*sqrt C_X)*U₀*U₀*(sqrt Cost*sqrt dMass) := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _=>norm_nonneg _) (by positivity)).1
    refine hExSq.trans_eq ?_
    simp only [mul_pow,sq_sqrt hX₀,sq_sqrt hCost,sq_sqrt hdm]
    dsimp only [C_X,Cost,dMass]
    ring
  have hFinal := cross_cusp_weighted_three_piece_bound Q.attach Raw x₀ y₀ x₁ y₁ x₂ y₂ m₀
    hK (mul_nonneg (sq_nonneg _) (sqrt_nonneg _)) hP₀.le hU₀ hU₀
    (fun i _=>hmc i) (fun i _=>hPart' i) (fun i _=>hx₀ i) (fun i _=>(hCosts i).2.1)
    (fun i _=>hx₁ i) (fun i _=>(hCosts i).2.2) hEx
  refine hFinal.trans_eq ?_
  dsimp only [C,U₀,Cost,dMass,m₀,Y₂]
  rw [card_attach]
  ring

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
