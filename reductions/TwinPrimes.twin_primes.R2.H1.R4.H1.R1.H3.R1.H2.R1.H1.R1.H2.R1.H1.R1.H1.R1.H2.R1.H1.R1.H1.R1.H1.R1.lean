import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
open scoped Pointwise ComplexConjugate

open Real Set

namespace H1GramBridge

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

end H1GramBridge

open Real

namespace H1GramBridge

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

end H1GramBridge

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

theorem h2_finite_level_gram_mass_le {ι : Type*} {H : ι→Type*}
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

theorem h2_three_window_gram_bound {ι : Type*} {H : ι→Type*}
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

namespace H1GramBridge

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

end H1GramBridge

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

namespace H1GramBridge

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

end H1GramBridge


namespace H1GramBridge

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
  have hFinal := h2_three_window_gram_bound Q u v x₀ y₀ x₁ y₁ x₂ y₂
    hK (pow_nonneg hC 4) hP hL hU hV hR hQ (fun i _=>hp i)
    (fun i _=>hUl i) (fun i _=>hVl i) (fun i _=>hUm i) (fun i _=>hVm i)
    (hMass.trans_eq hB)
  have hC' : sqrt (C^4)=C^2 := by
    rw [show C^4=(C^2)^2 by ring,sqrt_sq (sq_nonneg C)]
  calc
    _ = ∑ i∈Q,‖⟪u i,v i⟫_ℂ‖ := sum_congr rfl fun i hi=>by rw [hGram i hi]
    _ ≤ _ := by rw [hC'] at hFinal; exact hFinal

end H1GramBridge


open UpperHalfPlane MatrixGroups ModularGroup Matrix Matrix.SpecialLinearGroup MeasureTheory Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff MatrixGroups Interval InnerProductSpace
namespace H1GramBridge

private theorem range_vectors_from_dilated_coordinates {X : Type*}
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

end H1GramBridge


open Filter MeasureTheory Real Set Function
open scoped Topology Interval ContDiff

namespace H1SameRawTaylorBridge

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


end H1SameRawTaylorBridge


open Finset Real Set
open scoped BigOperators

namespace H1GramBridge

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

end H1GramBridge


open UpperHalfPlane MatrixGroups ModularGroup Matrix Matrix.SpecialLinearGroup MeasureTheory Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff MatrixGroups Interval InnerProductSpace

namespace H1GramBridge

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
      ((f (1*(n.natAbs*x.im))/sqrt (1:ℝ):ℝ):ℂ)*Complex.exp (2*π*Complex.I*n*x.re)/(sqrt (n.natAbs:ℝ):ℂ)) =
    (∑' j:G⧸τ.range,let x:=j.out⁻¹•z;
      (f (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/(sqrt (n.natAbs:ℝ):ℂ)) := by
  intro A G U τ hτ
  simpa only [one_mul,sqrt_one,Complex.ofReal_one,div_one] using
    (gamma0_periodization_phase_and_range q n f z τ hτ)

end H1GramBridge

open H1GramBridge H1SameRawTaylorBridge
open Filter Finset Real Set MeasureTheory
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate ContDiff MatrixGroups Interval InnerProductSpace
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop :=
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
 ∑ n∈I,c n*((g (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ)))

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
  (∀ q:ℕ,0<q→let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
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
 ∀ (f:ℝ→ℝ)(a b:ℝ),0<a→ ContDiff ℝ 1 f→(∀ y∉Set.Icc a b,f y=0)→let F (n:ℤ)(z:ℍ):ℂ:=∑' j:G q⧸τ.range,let x:=j.out⁻¹•z; (f (n.natAbs*x.im):ℂ)*Complex.exp (((n:ℂ)*(2*(Real.pi:ℂ)*Complex.I))*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)
 ∀ (n:ℤ),n≠0→∀ (v:S),(v.val:ℍ→ℂ)=ᵐ[m] F n→∀ g:C(spectrum ℝ T,ℝ),(∀ r:spectrum ℝ T,((r:ℝ)≤16/19) → g r=0)→cfcHom hT g v=0)


private theorem complex_hilbert_cfc (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint := by
  infer_instance

set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hSp hReg hTD hGap
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
  intro act G μ U F R gram ρ h Mass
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
  obtain ⟨C,hC,D,hD,hExceptional⟩ := hTD a₀ b₀ ρ ha₀ hab hρs hρd hρn hρp
  obtain ⟨M,hM,hProfiles⟩ := uniform_taylor_numeric
  let C' := max 1 C
  let B := (16*K+D^2)*(C'*M)^2
  have hC' : 1≤C' := le_max_left _ _
  have hC'C : C≤C' := le_max_right _ _
  have hM0 : 0≤M := zero_le_one.trans hM
  refine ⟨B,?_ ,?_⟩
  · dsimp only [B]
    positivity
  intro P L Y W Z eBound fBound Q A B' I J hP hPL hY hYW hZ hZW hEb hFb
    hLevel hQ hI hJ hIA hJB hMassA hMassB t s ht hs
  have hY₀ : 0<Y := zero_lt_one.trans_le hY
  have hZ₀ : 0<Z := zero_lt_one.trans_le hZ
  have hL₀ : 0≤L := hP.le.trans hPL
  have hq (q : Q) : 0<q.val := Nat.cast_pos.mp (hP.trans_le (hPL.trans (hLevel q q.property)))
  have haN (i : ℕ) (hi : i∈range I) : A+(i:ℤ)≠0 :=
    Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le (hIA i hi).1))
  have hbN (j : ℕ) (hj : j∈range J) : B'+(j:ℤ)≠0 :=
    Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le (hJB j hj).1))
  let eA : ℕ↪ℤ := ⟨fun i => -(A + (i : ℤ)), fun i j hij => by
      change -(A + (i : ℤ)) = -(A + (j : ℤ)) at hij
      omega⟩
  let eB : ℕ↪ℤ := ⟨fun i => -(B' + (i : ℤ)), fun i j hij => by
      change -(B' + (i : ℤ)) = -(B' + (j : ℤ)) at hij
      omega⟩
  let IA := (range I).map eA
  let IB := (range J).map eB
  have hAd := (negative_interval_embedding_facts A I P hP hIA).2.1
  have hBd := (negative_interval_embedding_facts B' J P hP hJB).2.1
  have hCardA : (IA.card:ℝ)≤2*P := by simpa only [IA,card_map,card_range] using hI
  have hCardB : (IB.card:ℝ)≤2*P := by simpa only [IB,card_map,card_range] using hJ
  obtain ⟨wA,hwA,hwAs,hwAM,hhA,hhAw,hhAs,hhAM⟩ := hProfiles s hs
  obtain ⟨wB,hwB,hwBs,hwBM,hhB,hhBw,hhBs,hhBM⟩ := hProfiles t ht
  let L₂ (q : Q) := Lp ℂ 2 (μ q.val)
  let X (q : Q) := WithLp 2 (L₂ q×WithLp 2 (L₂ q×L₂ q))
  let d (f : ℍ→ℂ) (v : ℂ) (z : ℍ) : ℂ := (z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
  let Bq (q : Q) : Submodule ℂ (X q) := Submodule.span ℂ {u:X q|∃f:ℍ→ℂ,
    (∀z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀(γ:G q.val) z,f (γ•z)=f z)∧
    ∃(h₀:MemLp f 2 (μ q.val))(h₁:MemLp (d f 1) 2 (μ q.val))(h₂:MemLp (d f Complex.I) 2 (μ q.val)),
    u=WithLp.toLp 2 (h₀.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}
  let p (q : Q) : X q→L[ℂ] L₂ q := WithLp.fstL 2 ℂ _ _
  let E (q : Q) := (Bq q).topologicalClosure
  let S (q : Q) := ((Bq q).map (p q).toLinearMap).topologicalClosure
  letI : ∀q:Q,CompleteSpace (E q) := fun q=>
    completeSpace_coe_iff_isComplete.mpr (Bq q).isClosed_topologicalClosure.isComplete
  haveI completeS (q : Q) : CompleteSpace (S q) :=
    completeSpace_coe_iff_isComplete.mpr ((Bq q).map (p q).toLinearMap).isClosed_topologicalClosure.isComplete
  haveI cfcS (q : Q) : ContinuousFunctionalCalculus ℝ (S q →L[ℂ] S q) IsSelfAdjoint :=
    complex_hilbert_cfc (S q)
  classical
  have hPre (q : Q) := hSp q.val (hq q) (Bq q) rfl
  choose τ pr hτ hτR hPr hResol hValues using hPre
  have hRange (q : Q) (a b Y : ℝ) (φ : ℝ → ℝ) (ha : 0 < a) (hY : 0 < Y)
      (hφ : ContDiff ℝ 1 φ) (hsupp : ∀ x ∉ Set.Icc a b, φ x = 0)
      (B : ℤ) (N : ℕ) (hn : ∀ i ∈ Finset.range N, B + (i : ℤ) ≠ 0) :=
    let g (x : ℝ) := φ (Y * x) / sqrt Y
    let D (J : Finset ℤ) (z : ℍ) : ℂ :=
      ∑' j : G q.val ⧸ (τ q).range, let x := j.out⁻¹ • z
      ∑ n ∈ J, (g (n.natAbs * x.im) : ℂ) * Complex.exp (n * (2 * π * Complex.I) * x.re) /
        ((sqrt n.natAbs : ℝ) : ℂ)
    have hFinite (J : Finset ℤ) (hJ : ∀ n ∈ J, n ≠ 0) :
        ∃ u : S q, (u.val : ℍ → ℂ) =ᵐ[μ q.val] (fun z => ∑ n ∈ J, F q.val n g z) ∧
          (u.val : ℍ → ℂ) =ᵐ[μ q.val] D J := by
      obtain ⟨u, h₁, h₂⟩ := hValues q a b Y φ ha hY hφ hsupp J (fun _ => 1) hJ
      exact ⟨u, by simpa only [one_mul] using h₁, by simpa only [D, one_mul] using h₂⟩
    range_vectors_from_dilated_coordinates (S q) (fun n => F q.val n g) D hFinite B N hn
  let T (q : Q) : S q→L[ℂ] S q := (pr q).comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E q) (F:=S q) (pr q))
  have hT (q : Q) : IsSelfAdjoint (T q) := (hResol q).1
  have hTn (q : Q) : ‖T q‖≤1 := (hResol q).2
  have hPrepU (q : Q) := hRange q a₀ b₀ Y (fun x=>h x s) ha₀ hY₀ hhA hhAs A I haN
  have hPrepV (q : Q) := hRange q a₀ b₀ Y (fun x=>h x t) ha₀ hY₀ hhB hhBs B' J hbN
  have hRefU (q : Q) := hRange q a₀ b₀ 1 ρ ha₀ zero_lt_one hρd hρs A I haN
  have hRefV (q : Q) := hRange q a₀ b₀ 1 ρ ha₀ zero_lt_one hρd hρs B' J hbN
  have hDilU (q : Q) := hRange q a₀ b₀ Z ρ ha₀ hZ₀ hρd hρs A I haN
  have hDilV (q : Q) := hRange q a₀ b₀ Z ρ ha₀ hZ₀ hρd hρs B' J hbN
  choose u su huIn huOut huMode huMass using hPrepU
  choose v sv hvIn hvOut hvMode hvMass using hPrepV
  choose u₀ su₀ hRuIn hRuOut hRuMode hRuMass using hRefU
  choose v₀ sv₀ hRvIn hRvOut hRvMode hRvMass using hRefV
  choose uZ suZ hZuIn hZuOut hZuMode hZuNorm using hDilU
  choose vZ svZ hZvIn hZvOut hZvMode hZvNorm using hDilV
  let Graw (q : Q) := ∑ i∈range I,∑ j∈range J,gram q.val (A+i) (B'+j) Y (fun x=>h x t) (fun x=>h x s)
  let e (q : Q) := ‖∑ i∈range I,∑ j∈range I,gram q.val (A+i) (A+j) Z ρ ρ‖
  let f (q : Q) := ‖∑ i∈range J,∑ j∈range J,gram q.val (B'+i) (B'+j) Z ρ ρ‖
  have hGram (q : Q) : Graw q=⟪u q,v q⟫_ℂ := by
    exact (value_vectors_finite_gram (S q) (range J) (range I) (v q) (u q) (sv q) (su q)
      (fun j=>R q.val (B'+j) (fun x=>h x t) Y)
      (fun i=>R q.val (A+i) (fun x=>h x s) Y)
      (hvOut q) (huOut q) (hvMode q) (huMode q)).symm
  let orbit (q : Q) (Qn : Finset ℤ) (φ : ℝ→ℝ) (V : ℝ) (z : ℍ) : ℂ :=
    ∑' j:G q.val⧸(τ q).range,let x:=j.out⁻¹•z;
      ∑ n∈Qn,((φ (V*(n.natAbs*x.im))/sqrt V:ℝ):ℂ)*
        Complex.exp (n*(2*π*Complex.I)*x.re)/((sqrt n.natAbs:ℝ):ℂ)
  have hEz (q : Q) : (∫ z,‖orbit q IA ρ Z z‖^2 ∂μ q.val)=e q := by
    refine (hZuNorm q).trans ?_
    change ‖∑ i∈range I,∑ j∈range I,∫ z,
      R q.val (A+i) ρ Z z*conj (R q.val (A+j) ρ Z z) ∂μ q.val‖=e q
    unfold e gram
    congr 1
    exact Finset.sum_comm
  have hFz (q : Q) : (∫ z,‖orbit q IB ρ Z z‖^2 ∂μ q.val)=f q := by
    refine (hZvNorm q).trans ?_
    change ‖∑ i∈range J,∑ j∈range J,∫ z,
      R q.val (B'+i) ρ Z z*conj (R q.val (B'+j) ρ Z z) ∂μ q.val‖=f q
    unfold f gram
    congr 1
    exact Finset.sum_comm
  have hE : (∑ q∈Q.attach,e q)≤eBound := by
    rw [show (∑ q∈Q.attach,e q) = Mass Z Q A I by
      simpa only [e,Mass] using sum_attach Q (fun q=>‖∑ i∈range I,∑ j∈range I,gram q (A+i) (A+j) Z ρ ρ‖)]
    exact hMassA
  have hF : (∑ q∈Q.attach,f q)≤fBound := by
    rw [show (∑ q∈Q.attach,f q) = Mass Z Q B' J by
      simpa only [f,Mass] using sum_attach Q (fun q=>‖∑ i∈range J,∑ j∈range J,gram q (B'+i) (B'+j) Z ρ ρ‖)]
    exact hMassB
  let U₀ := C'*M*(1+log W)
  have hU₀ : 0≤U₀ := by
    have hlog : 0 ≤ log W := log_nonneg (hY.trans hYW)
    have hC₀ : 0≤C' := zero_le_one.trans hC'
    dsimp only [U₀]
    positivity
  have hMScale : M*(1+log Y)≤U₀ := by
    have hh := (log_window_scale_widen hM0 hY hYW (U:=M*(1+log W)) rfl).2.1
    have hz : 0≤M*(1+log W) :=
      mul_nonneg hM0 (add_nonneg zero_le_one (log_nonneg (hY.trans hYW)))
    have h' := hh.trans (le_mul_of_one_le_left hz hC')
    simpa only [U₀,mul_assoc] using h'
  have hCScale : C*M*(1+log Y)≤U₀ := by
    have hL : log Y ≤ log W := log_le_log hY₀ hYW
    have hL₀ : 0 ≤ log Y := log_nonneg hY
    have h₁ := mul_le_mul_of_nonneg_right hC'C hM0
    apply mul_le_mul h₁ (add_le_add_right hL 1)
      (add_nonneg zero_le_one hL₀) (mul_nonneg (zero_le_one.trans hC') hM0)
  have hMScale2 : (M*(1+log Y))^2≤U₀^2 :=
    pow_le_pow_left₀ (mul_nonneg hM0 (add_nonneg zero_le_one (log_nonneg hY))) hMScale 2
  have hRegularOne (q : Q) (N : Finset ℤ) (hN : (N.card:ℝ)≤2*P)
      (hN₀ : ∀ n∈N,n≠0∧(n.natAbs:ℝ)∈Icc P (2*P))
      (φ w : ℝ→ℝ) (hw : ContDiff ℝ (4:ℕ) w)
      (hws : ∀ x∉Icc lo' hi',w x=0)
      (hwm :
        let I (f:ℝ→ℝ):=∫ x in lo..hi,|f x|
        let B (x:ℝ):=(2*π)^2*exp (2*x)
        let K (f:ℝ→ℝ):=I (fun x=>B x*f x)+I (deriv (deriv f))
        max 1 (max (I w*(1+max 0 (-lo)))
          ((K (fun x=>B x*w x)+K (deriv (deriv w)))*exp ((2*π)^2*exp (2*max 0 hi)/2)))≤M) (hφw : ∀x,φ x=sqrt x*w (log x))
      (x : S q) (hx : (x.val:ℍ→ℂ)=ᵐ[μ q.val] orbit q N φ Y) :
      ∃ a > 0, ∀ δ ∈ Set.Ioc (0 : ℝ) a, ∀ l m : C(spectrum ℝ (T q), ℝ),
        (∀ t : spectrum ℝ (T q), let α : ℝ := t;let b:=max 0 (min 1 ((4/5-α)/δ))
          l t=sqrt b ∧ m t=sqrt (1-(b+max 0 (min 1 ((α-4/5)/δ)))))→
        ‖cfcHom (hT q) l x‖^2≤4*K*P*U₀^2 ∧ ‖cfcHom (hT q) m x‖^2≤4*K*P*U₀^2 := by
    have hx' : (x.val:ℍ→ℂ)=ᵐ[μ q.val] fun z=>
        ∑' j:G q.val⧸(τ q).range,let y:=j.out⁻¹•z;∑ n∈N,
          ((sqrt (n.natAbs*y.im)*w (log (n.natAbs*y.im)+log Y):ℝ):ℂ)*
          Complex.exp (n*(2*π*Complex.I)*y.re)/(sqrt (n.natAbs:ℝ):ℂ) := by
      exact hx.trans (Filter.Eventually.of_forall fun z=>gamma0_lifted_log_radial_phase q.val N Y hY₀ φ w hφw z (τ q))
    obtain ⟨a,ha,hreg⟩ := hRegular w hw hws M hwm q.val (hq q) (τ q) (hτ q)
      (μ q.val) rfl (Bq q) rfl (pr q) (hPr q) (hT q) P Y hP hY N (fun _=>1) hN₀ x
      (by simpa only [one_mul] using hx')
    refine ⟨a,ha,?_⟩
    intro δ hδ l m hform
    obtain ⟨h₁,h₂⟩ := hreg δ hδ l m hform
    have hmass : K*(M*(1+log Y))^2*(1+P/(q.val:ℝ))*(∑ n∈N,‖(1:ℂ)‖^2)≤4*K*P*U₀^2 := by
      simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
      exact (four_regular_mass_bound (U:=M*(1+log Y)) hK (hq q) hPL
        (hLevel q q.property) hN (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hMScale2 (by positivity))
    exact ⟨h₁.trans hmass,h₂.trans hmass⟩
  have hTransOne (q : Q) (N : Finset ℤ) (hN : ∀n∈N,n≠0)
      (φ : ℝ→ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : ∀x∉Icc a₀ b₀,φ x=0)
      (hφM : ∀x,|φ x|≤M) (x ref : S q)
      (hx : (x.val:ℍ→ℂ)=ᵐ[μ q.val] orbit q N φ Y)
      (href : (ref.val:ℍ→ℂ)=ᵐ[μ q.val] orbit q N ρ 1)
      (r : C(spectrum ℝ (T q),ℝ)) (hr : ∀ t : spectrum ℝ (T q), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0) :
      ∃ g:C(spectrum ℝ (T q),ℝ),
        (∀ t : spectrum ℝ (T q), (t : ℝ)∈Set.Icc (4/5 : ℝ) 1→|g t|≤U₀*Y^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) ∧
        cfcHom (hT q) r x=cfcHom (hT q) (r*g) ref := by
    have h₁ := (hExceptional q.val (hq q) (τ q) (hτ q) (μ q.val) rfl (Bq q) rfl (pr q) (hPr q)
      (hT q) N (fun _=>1) hN Y hY ref (by simpa only [orbit,one_mul] using href) r hr).1
    obtain ⟨g,hg,heq⟩ := h₁ M φ hM0 hφ hφs hφM x (by simpa only [orbit,one_mul] using hx)
    exact ⟨g,fun t ht=>(hg t ht).trans (mul_le_mul_of_nonneg_right hCScale (rpow_nonneg hY₀.le _)),heq⟩
  have hDilOne (q : Q) (N : Finset ℤ) (hN : ∀n∈N,n≠0) (ref : S q)
      (href : (ref.val:ℍ→ℂ)=ᵐ[μ q.val] orbit q N ρ 1)
      (r w : C(spectrum ℝ (T q),ℝ)) (hr : ∀ t : spectrum ℝ (T q), (t : ℝ)∉Set.Icc (4/5 : ℝ) 1 → r t=0)
      (hR : ∀t,|r t|≤1) (hw : ∀t,w t=r t*Z^(sqrt (5/4-(max (t:ℝ) (1/2))⁻¹))) :
      ‖cfcHom (hT q) w ref‖≤D*sqrt (∫ z,‖orbit q N ρ Z z‖^2 ∂μ q.val) := by
    have h₁ := (hExceptional q.val (hq q) (τ q) (hτ q) (μ q.val) rfl (Bq q) rfl (pr q) (hPr q)
      (hT q) N (fun _=>1) hN Z hZ ref (by simpa only [orbit,one_mul] using href) r hr).2
    simpa only [orbit,one_mul] using h₁ w hR hw
  have hGapOne (q : Q) (A' : ℤ) (I' : ℕ) (hN : ∀i∈range I',A'+(i:ℤ)≠0)
      (ref : S q) (mode : ℕ→S q)
      (hOut : (ref.val:ℍ→ℂ)=ᵐ[μ q.val] (fun z=>∑ i∈range I',R q.val (A'+i) ρ 1 z))
      (hMode : ∀i∈range I',((mode i).val:ℍ→ℂ)=ᵐ[μ q.val] R q.val (A'+i) ρ 1)
      (g : C(spectrum ℝ (T q),ℝ)) (hg : ∀ t : spectrum ℝ (T q), (t : ℝ)≤16/19 → g t=0) :
      cfcHom (hT q) g ref=0 := by
    apply value_vectors_finite_cutoff_vanish (S q) (range I') ref mode
      (fun i=>R q.val (A'+i) ρ 1) (cfcHom (hT q) g) hOut hMode
    intro i hi
    have hmode := (hMode i hi).trans (Filter.Eventually.of_forall fun z=>
      gamma0_lifted_unit_scale_phase q.val (-(A'+(i:ℤ))) ρ z (τ q) (hτR q))
    exact hGap.2 q.val (hq q) (τ q) (hτ q) (μ q.val) rfl (Bq q) rfl (pr q) (hPr q)
      (hT q) ρ a₀ b₀ ha₀ hρd hρs (-(A'+(i:ℤ))) (neg_ne_zero.mpr (hN i hi)) (mode i) hmode g hg
  have hFinal := raw_gram_from_point_spectral_windows Q.attach T hT hTn u v u₀ v₀ Graw
    (fun q _=>hGram q) e f hK hD.le hP.le hL₀ hU₀ hU₀ hY₀ hZ₀ hYW hZW hEb hFb
    (fun _ _=>norm_nonneg _) (fun _ _=>norm_nonneg _) hE hF (by simpa only [card_attach] using hQ)
    (fun q=>hRegularOne q IA hCardA hAd _ wA hwA hwAs hwAM hhAw (u q) (huIn q))
    (fun q=>hRegularOne q IB hCardB hBd _ wB hwB hwBs hwBM hhBw (v q) (hvIn q))
    (fun q=>hTransOne q IA (fun n hn=>(hAd n hn).1) _ hhA hhAs hhAM (u q) (u₀ q) (huIn q) (hRuIn q))
    (fun q=>hTransOne q IB (fun n hn=>(hBd n hn).1) _ hhB hhBs hhBM (v q) (v₀ q) (hvIn q) (hRvIn q))
    (fun q=>hGapOne q A I haN (u₀ q) (su₀ q) (hRuOut q) (hRuMode q))
    (fun q=>hGapOne q B' J hbN (v₀ q) (sv₀ q) (hRvOut q) (hRvMode q))
    (fun q r w hr hb hw=>by rw [← hEz q]; exact hDilOne q IA (fun n hn=>(hAd n hn).1) (u₀ q) (hRuIn q) r w hr hb hw)
    (fun q r w hr hb hw=>by rw [← hFz q]; exact hDilOne q IB (fun n hn=>(hBd n hn).1) (v₀ q) (hRvIn q) r w hr hb hw)
  rw [← sum_attach Q]
  refine hFinal.trans_eq ?_
  dsimp only [B,U₀]
  ring

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
