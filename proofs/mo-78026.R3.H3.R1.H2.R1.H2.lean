import OMAReductions.R_mo_78026_R3_H3_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
section R3WithFacts
variable [_hfact0 : Fact OAI.SR.FS.SmoothingAtlas.R3Prop_IPS]

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
open JP JP.Perturbation zae WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M)
lemma ZBJ {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hquad:A.zk6 Pol Q)
    (hlin:A.zow Pol Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:A.centers × Fin 3→ M→ ℝ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hImm: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8
          φ k l)) x))
    (Ω:A.centers→ Set JP.Base) (hΩ: ∀ i,IsOpen (Ω i))
    (KΩ:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩK: ∀ i,Ω i ⊆ KΩ i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ Ω i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ω i) :
    ∃ ρ₀:ℝ,0 < ρ₀∧
      ∀ (p: ∀ i,Fin 3→ zc7 (Q i)) {ρ R:ℝ} (hρ:0 < ρ),
      ∀ (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
      (D:ℕ→ ℝ) (_hD: ∀ m,0≤ D m)
    (C E:ℕ→ ℝ) (_hC: ∀ m,0≤ C m) (_hE: ∀ m,0≤ E m) (q:ℕ),
    ∃ B T:ℕ→ ℝ,
      (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ {ε τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (Q i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ (∀ a:A.centers × Fin 3,A.zdX d a.1 a.2=φ a)→
      (∀ i,(d i).G=A.zaj i G)→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ ∀ η:ℝ,0≤ η→ η≤ 1→
      τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (Q i)))
        (Finset.univ.sup (fun i:A.centers=>zaK (Pol i))))≤ η→
      (∀ m,A.za1 2 m s (D m) G)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0 < δ→ δ≤ τ→ ∀ u H: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ m,A.TW s m (C m) u)→
      (∀ m,A.TW τ m (E m*δ^2*η^(q+1))
        (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H))→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*η^(q+1)+δ^3/τ))
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)) := by
  have _hcut : OAI.SR.FS.SmoothingAtlas.R3Prop_IPS := @Fact.out OAI.SR.FS.SmoothingAtlas.R3Prop_IPS _
  exact _hcut A Pol hPol Q hQ hquad hlin F hF φ hφ hImm hgood Ω hΩ KΩ hΩK hweight houter
end OAI.SR.FS.SmoothingAtlas
end


namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zav
public def zz7 {n:ℕ} (δ b ξ:ℝ) (N:RVec n):CVec n:=
  fun j=>I * ((Real.sqrt 2 * δ * b * ξ * N j:ℝ):ℂ)
lemma ZCV {n:ℕ} (δ b ξ ζ:ℝ) (N:RVec n)
    (hN:N ⬝ᵥ N=1):
    zca (zz7 δ b ξ N) (zz7 δ b ζ N)=
      δ ^ 2 * b ^ 2 * ξ * ζ:=by
  have hs:Real.sqrt 2 * Real.sqrt 2=2:=Real.mul_self_sqrt (by norm_num)
  unfold zca dotProduct conjugate zz7
  simp only [Complex.star_def,map_mul,conj_I,conj_ofReal,Complex.re_sum,
    mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,
    zero_sub,sub_zero,zero_add,one_mul,neg_re,neg_im,neg_zero]
  have he (j:Fin n):
      -(Real.sqrt 2 * δ * b * ξ * N j * -(Real.sqrt 2 * δ * b * ζ * N j))=
        (2 * δ ^ 2 * b ^ 2 * ξ * ζ) * (N j * N j):=by
    calc
      _=(Real.sqrt 2 * Real.sqrt 2) * δ ^ 2 * b ^ 2 * ξ * ζ * (N j * N j):=by ring
      _=_:=by rw [hs]
  simp only [neg_one_mul,he,← Finset.mul_sum]
  change 2 * δ ^ 2 * b ^ 2 * ξ * ζ * (N ⬝ᵥ N) / 2=_
  rw [hN]
  ring
end zav
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
open SR.WE
lemma zEt {n:ℕ} (τ:ℝ) (Z:Field n) (v:Base) (p:Base):
    zcv τ Z v p=
      SR.zav.zdo τ Prod.fst Z v p:=by
  simp [zcv,SR.zav.zdo,
    zaa,fderiv_fst]
lemma ziG {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {Z:Field n} (hZ:ContDiffOn ℝ ∞ Z U) (τ:ℝ) (v:Base):
    ContDiffOn ℝ ∞ (zcv τ Z v) U:=by
  have hh:ContDiffOn ℝ ∞ (fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) • Z p) U:=by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c:=Complex.I / (τ:ℂ) * (v.1:ℂ))).smul hZ
  exact (zeN hU hZ v).add hh
lemma zX3 {n:ℕ} (τ:ℝ) (Z V:Field n) (v p:Base):
    zcv τ Z v p - (Complex.I / (τ:ℂ) * (v.1:ℂ)) • V p=
      zaa v Z p + (Complex.I / (τ:ℂ) * (v.1:ℂ)) • (Z p - V p):=by
  simp only [zcv,smul_sub]
  abel
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zav
open SR.WE
lemma ZAE:‖zzP‖ ≤ 1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [zLA]
  simp only [norm_div,Real.norm_eq_abs,abs_of_nonneg (by norm_num:(0:ℝ)≤ 2),one_mul]
  have hr:=Complex.abs_re_le_norm z
  linarith [norm_nonneg z]
lemma Zjj {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C D:ℝ} {m:ℕ} {A B:Base→ CVec n} (hs:0 < s)
    (hC:0≤ C) (hD:0≤ D)
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U)
    (hbA:WB U s m C A) (hbB:WB U s m D B):
    WB U s m ((n:ℝ) * (2 ^ m * C * D))
      (fun p=>zca (A p) (B p)):=by
  have hc:=zDd hB
  have hbc:=ZiP hU hs hD hB hbB
  have hd:=hbA.dot hU hs.le hC hD hA hc hbc
  have hds:ContDiffOn ℝ ∞ (fun p=>A p ⬝ᵥ conjugate (B p)) U:=
    ContDiffOn.sum (fun i _=>(contDiffOn_pi.mp hA i).mul (contDiffOn_pi.mp hc i))
  have hh:=hd.linear hU hs.le hds zzP
  simp only [Fintype.card_fin] at hh
  have hn:0≤ (n:ℝ) * (2 ^ m * C * D):=by positivity
  have hh':=hh.mono_const (mul_le_of_le_one_left hn ZAE)
  simpa only [Function.comp_def,zLA,zca,Fintype.card_fin] using hh'
lemma zCf {n:ℕ} (A B C:CVec n):
    zca (A - B) C=zca A C - zca B C:=by
  simp [zca,sub_dotProduct,sub_div]
lemma zCg {n:ℕ} (A B C:CVec n):
    zca A (B - C)=zca A B - zca A C:=by
  have hc:conjugate (B - C)=conjugate B - conjugate C:=by ext i; simp [conjugate]
  simp [zca,hc,dotProduct_sub,sub_div]
lemma ZYe {n:ℕ} (A B Z W:CVec n):
    zca Z W - zca A B=zca (Z - A) W + zca A (W - B):=by
  rw [zCf,zCg]
  ring
lemma zQz {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C D E F:ℝ} {m:ℕ} {A B Z W:Base→ CVec n} (hs:0 < s)
    (hC:0≤ C) (hD:0≤ D) (hE:0≤ E) (hF:0≤ F)
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U)
    (hZ:ContDiffOn ℝ ∞ Z U) (hW:ContDiffOn ℝ ∞ W U)
    (hbA:WB U s m C A) (hbW:WB U s m D W)
    (heZ:WB U s m E (fun p=>Z p - A p))
    (heW:WB U s m F (fun p=>W p - B p)):
    WB U s m ((n:ℝ) * 2 ^ m * (E * D + C * F))
      (fun p=>zca (Z p) (W p) - zca (A p) (B p)):=by
  have h1:=Zjj hU hs hE hD (hZ.sub hA) hW heZ hbW
  have h2:=Zjj hU hs hC hF hA (hW.sub hB) hbA heW
  have hh:=h1.add hU hs.le (zrE (hZ.sub hA) hW)
    (zrE hA (hW.sub hB)) h2
  have he:(n:ℝ) * (2 ^ m * E * D) + (n:ℝ) * (2 ^ m * C * F)=
      (n:ℝ) * 2 ^ m * (E * D + C * F):=by ring
  rw [he] at hh
  exact hh.congr (fun p _=>ZYe (A p) (B p) (Z p) (W p))
end zav
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
open SR.WE
lemma zgA.sub {n:ℕ} {G V W:Field n} {U:Set Base}
    (hV:zgA G U V) (hW:zgA G U W):
    zgA G U (fun p=>V p - W p):=by
  refine ⟨hV.smooth.sub hW.smooth,?_,?_,?_⟩
  · intro p hp; simp [dotProduct_sub,hV.perpX p hp,hW.perpX p hp]
  · intro p hp; simp [dotProduct_sub,hV.perpY p hp,hW.perpY p hp]
  · intro p hp; simp [dotProduct_sub,hV.perpSecond p hp,hW.perpSecond p hp]
lemma zjO {n:ℕ} (τ:ℝ) {V:Field n} {U:Set Base}
    (hV:ContDiffOn ℝ ∞ V U) (v:Base):
    ContDiffOn ℝ ∞ (zfm τ V v) U:=by
  unfold zfm
  simpa only [Pi.smul_def'] using
    (contDiffOn_const (c:=Complex.I / (τ:ℂ) * (v.1:ℂ))).smul hV
lemma zvv {n:ℕ} {τ:ℝ} (hτ:0 < τ) {V:Field n}
    {U:Set Base} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ} (hs:0 < s)
    (hC:0≤ C) (hV:ContDiffOn ℝ ∞ V U) (hb:WB U s m C V)
    (v:Base) (hv:‖v‖ ≤ 1):WB U s m (C / τ) (zfm τ V v):=by
  have hh:=hb.zv1 hU hs hC hV (Complex.I / (τ:ℂ) * (v.1:ℂ))
  apply hh.mono_const
  have hn:‖Complex.I / (τ:ℂ) * (v.1:ℂ)‖ ≤ 1 / τ:=by
    rw [norm_mul,norm_div]
    simp only [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    exact mul_le_of_le_one_right (div_nonneg zero_le_one hτ.le)
      (by simpa only [Real.norm_eq_abs] using (norm_fst_le v).trans hv)
  simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using mul_le_mul_of_nonneg_right hn hC
public def zhQ {n:ℕ} (τ:ℝ) (G V W:Field n) (q:ℕ) (v w:Base):Base→ ℝ:=
  fun p=>SR.zav.zca
      (zcv τ (zbR τ G V (fun _=>0) q) v p)
      (zcv τ (zbR τ G W (fun _=>0) q) w p) -
    SR.zav.zca (zfm τ V v p) (zfm τ W w p)
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace NF
lemma zBY {X Y B:Vec} (hD:gramDet X Y≠ 0) (hB:B≠ 0)
    (hX:X ⬝ᵥ B=0) (hY:Y ⬝ᵥ B=0):zkh X Y B ⬝ᵥ zkh X Y B=1:=by
  have hp:=zM5 hD hB hX hY
  have hs:Real.sqrt (zf9 X Y B ⬝ᵥ zf9 X Y B)≠ 0:=ne_of_gt (Real.sqrt_pos.2 hp)
  have he:=Real.sq_sqrt hp.le
  simp only [zkh,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  field_simp
  nlinarith [he]
end NF
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbx
open SR.WE
open Set
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def trial (H:E→ F) (T:ℝ→ (E→ F)→ E→ F) (η:ℝ):ℕ→ E→ F
  | 0=>H
  | j + 1=>H - T η (trial H T η j)
public structure zdd (U:Set E) (s:ℝ) (reference:E→ F) (r:ℝ) (L:ℕ)
    (T:ℝ→ (E→ F)→ E→ F) (B K:ℕ→ ℝ→ ℝ):Prop where
  B_pos: ∀ m C,1≤ C→ 1≤ B m C
  K_pos: ∀ m C,1≤ C→ 1≤ K m C
  smooth: ∀ η,0 < η→ η≤ 1→ ∀ f,ContDiffOn ℝ ∞ f U→
    zaW U reference r f→ ContDiffOn ℝ ∞ (T η f) U
  value: ∀ η,0 < η→ η≤ 1→ ∀ m C f,1≤ C→
    ContDiffOn ℝ ∞ f U→ zaW U reference r f→
    WB U s (m + L) C f→ WB U s m (η * B m C) (T η f)
  difference: ∀ η,0 < η→ η≤ 1→ ∀ m C D f g,1≤ C→ 0≤ D→
    ContDiffOn ℝ ∞ f U→ ContDiffOn ℝ ∞ g U→
    zaW U reference r f→ zaW U reference r g→
    WB U s (m + L) C f→ WB U s (m + L) C g→
    WB U s (m + L) D (f - g)→
    WB U s m (K m C * η * D) (T η f - T η g)
public def zdy (L:ℕ) (C:ℕ→ ℝ) (B:ℕ→ ℝ→ ℝ):ℕ→ ℕ→ ℝ
  | 0,m=>C m
  | j + 1,m=>C m + B m (zdy L C B j (m + L))
public def zdR (L:ℕ) (C:ℕ→ ℝ) (B K:ℕ→ ℝ→ ℝ):ℕ→ ℕ→ ℝ
  | 0,m=>B m (C (m + L))
  | j + 1,m=>K m (max (zdy L C B (j + 1) (m + L))
      (zdy L C B j (m + L))) * zdR L C B K j (m + L)
lemma znk {L:ℕ} {C:ℕ→ ℝ} {B:ℕ→ ℝ→ ℝ}
    (hC: ∀ m,1≤ C m) (hB: ∀ m t,1≤ t→ 1≤ B m t) (j m:ℕ):
    1≤ zdy L C B j m:=by
  induction j generalizing m with
  | zero=>exact hC m
  | succ j ih=>
    dsimp only [zdy]
    have h:=hB m _ (ih (m + L))
    linarith [hC m]
lemma zzr {L:ℕ} {C:ℕ→ ℝ} {B K:ℕ→ ℝ→ ℝ}
    (hC: ∀ m,1≤ C m) (hB: ∀ m t,1≤ t→ 1≤ B m t)
    (hK: ∀ m t,1≤ t→ 1≤ K m t) (j m:ℕ):
    0≤ zdR L C B K j m:=by
  induction j generalizing m with
  | zero=>exact le_trans zero_le_one (hB m _ (hC _))
  | succ j ih=>
    apply mul_nonneg _ (ih _)
    exact le_trans zero_le_one (hK m _
      ((znk hC hB (j + 1) (m + L)).trans (le_max_left _ _)))
lemma zXj (f:ℕ→ ℝ) (n:ℕ): ∃ D:ℝ,1≤ D∧ ∀ j≤ n,f j≤ D:=by
  induction n with
  | zero=>
    refine ⟨max 1 (f 0),le_max_left _ _,?_⟩
    intro j hj
    have:j=0:=by omega
    subst j
    exact le_max_right _ _
  | succ n ih=>
    obtain ⟨D,hD,hb⟩:=ih
    refine ⟨max D (f (n + 1)),hD.trans (le_max_left _ _),?_⟩
    intro j hj
    by_cases hjn:j≤ n
    · exact (hb j hjn).trans (le_max_left _ _)
    · have:j=n + 1:=by omega
      subst j
      exact le_max_right _ _
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma zP3 (H:E→ F) (T:ℝ→ (E→ F)→ E→ F) (η:ℝ) (j:ℕ):
    trial H T η (j + 2) - trial H T η (j + 1)=
      -(T η (trial H T η (j + 1)) - T η (trial H T η j)):=by
  funext p
  simp only [trial,Pi.sub_apply,Pi.neg_apply]
  abel
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma zP4 (H:E→ F) (T:ℝ→ (E→ F)→ E→ F) (η:ℝ) (j:ℕ):
    trial H T η j + T η (trial H T η j) - H=
      -(trial H T η (j + 1) - trial H T η j):=by
  funext p
  simp only [trial,Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
  abel
end zbx
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
open SR.WE
lemma zLx {n:ℕ} (τ:ℝ) {Z W:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (hW:DifferentiableAt ℝ W p) (v:Base):
    zcv τ (fun p=>Z p - W p) v p=
      zcv τ Z v p - zcv τ W v p:=by
  rw [zcv,zFp hZ hW]
  ext i
  simp only [zcv,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zEK {n:ℕ} (τ:ℝ) (V W:Field n) (v:Base) (p:Base):
    zfm τ (fun p=>V p - W p) v p=
      zfm τ V v p - zfm τ W v p:=by
  simp only [zfm,smul_sub]
lemma zv6 {n:ℕ} (τ:ℝ) {G V W:Field n} {U:Set Base}
    (h:zbD G U) (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U)
    (q:ℕ) (v w:Base):ContDiffOn ℝ ∞ (zhQ τ G V W q v w) U:=by
  have hZ:=ziG h.isOpen
    (zgZ τ h hV (f:=fun _=>0) contDiffOn_const q) τ v
  have hY:=ziG h.isOpen
    (zgZ τ h hW (f:=fun _=>0) contDiffOn_const q) τ w
  exact (SR.zav.zrE hZ hY).sub
    (SR.zav.zrE
      (zjO τ hV v) (zjO τ hW w))
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM
open SR.WE
lemma Zzs {F:RField 4} {U:Set Base} (h:zb6 F U)
    {p:Base} (hp:p∈ U):zdb F p ⬝ᵥ zdb F p=1:=by
  have hn:=zgb (zaa dx F p) (zaa dy F p)
    (zaa dy (zaa dy F) p) (h.determinant p hp)
  exact NF.zBY (h.determinant p hp) (h.good p hp) hn.1 hn.2
lemma zZo {τ:ℝ} (hτ:τ≠ 0) (δ:ℝ) (b:Base→ ℝ)
    (F:RField 4) (v p:Base):
    zfm τ (zc1 δ τ b F) v p=
      SR.zav.zz7 δ (b p) v.1 (zdb F p):=by
  ext i
  have htc:(τ:ℂ)≠ 0:=Complex.ofReal_ne_zero.mpr hτ
  simp only [zfm,zc1,Pi.smul_apply,smul_eq_mul,zJn,
    SR.zav.zz7,Complex.ofReal_mul]
  field_simp
lemma zXJ {F:RField 4} {U:Set Base} (h:zb6 F U)
    {τ:ℝ} (hτ:τ≠ 0) (δ:ℝ) (b:Base→ ℝ) (v w:Base) {p:Base} (hp:p∈ U):
    SR.zav.zca (zfm τ (zc1 δ τ b F) v p)
      (zfm τ (zc1 δ τ b F) w p)=δ ^ 2 * b p ^ 2 * v.1 * w.1:=by
  rw [zZo hτ,zZo hτ]
  exact SR.zav.ZCV _ _ _ _ _ (Zzs h hp)
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM
open SR.WE
public def zob (δ τ:ℝ) (F:RField 4) (b:Base→ ℝ) (q:ℕ) (v w:Base):Base→ ℝ:=
  fun p=>(δ ^ 2)⁻¹ * zhQ τ (fun p=>complexify (F p))
    (zc1 δ τ b F) (zc1 δ τ b F) q v w p
end RM
end SR
namespace SR
namespace RM
open SR.SM
open SR.WE
lemma zXI (δ τ:ℝ) (b c:Base→ ℝ) (F:RField 4):
    zc1 δ τ (fun p=>b p - c p) F=fun p=>zc1 δ τ b F p - zc1 δ τ c F p:=by
  ext p i
  simp only [zc1,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zae
open SR.SM SR.RM
open SR.zdV SR.WE
open Set
public def zhP (δ τ:ℝ) (F:RField 4) (b:Base→ ℝ) (q:ℕ):Base→ Tensor:=
  fun p i=>zob δ τ F b q (zbV i) (zbW i) p
lemma znI {V:Set Base} {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F V) {b:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b V)
    (δ τ:ℝ) (q:ℕ):ContDiffOn ℝ ∞ (zhP δ τ F b q) V:=by
  apply contDiffOn_pi.mpr
  intro i
  have hv:=zmO hF h δ τ hb
  exact (zv6 τ (h.zet hF) hv.smooth hv.smooth q
    (zbV i) (zbW i)).const_smul ((δ ^ 2)⁻¹)
public def zj0 (δ s:ℝ) (F:RField 4) (ψ:Base→ ℝ)
    (Q:Base→ Tensor→L[ℝ] ℝ) (χ e:Base→ Base) (q:ℕ)
    (η:ℝ) (A:Base→ Tensor):Base→ Tensor:=
  fun p=>zcS χ p
    (zhP δ (η * s) F (zb0 ψ (coefficient Q e A)) q (χ p))
end zae
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbx
open SR.WE Set
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zdd.finset_sum {ι:Type} {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} (hs:0≤ s) {reference:E→ F} {r:ℝ} {L:ℕ}
    (a:Finset ι) (T:ι→ ℝ→ (E→ F)→ E→ F) (B K:ι→ ℕ→ ℝ→ ℝ)
    (hT: ∀ i∈ a,zdd U s reference r L (T i) (B i) (K i)):
    zdd U s reference r L (fun η f x=> ∑ i∈ a,T i η f x)
      (fun m C=>1 + ∑ i∈ a,B i m C) (fun m C=>1 + ∑ i∈ a,K i m C):=by
  constructor
  · intro m C hC
    have hh:0≤ ∑ i∈ a,B i m C:=Finset.sum_nonneg
      (fun i hi=>le_trans zero_le_one ((hT i hi).B_pos m C hC))
    linarith
  · intro m C hC
    have hh:0≤ ∑ i∈ a,K i m C:=Finset.sum_nonneg
      (fun i hi=>le_trans zero_le_one ((hT i hi).K_pos m C hC))
    linarith
  · intro η hη hη1 f hf hball
    exact ContDiffOn.sum (fun i hi=>(hT i hi).smooth η hη hη1 f hf hball)
  · intro η hη hη1 m C f hC hf hball hb
    have hh:=WB.finset_sum hU hs a (fun i=>η * B i m C)
      (fun i=>T i η f) (fun i hi=>(hT i hi).smooth η hη hη1 f hf hball)
      (fun i hi=>(hT i hi).value η hη hη1 m C f hC hf hball hb)
    apply hh.mono_const
    rw [← Finset.mul_sum,mul_add,mul_one]
    linarith
  · intro η hη hη1 m C D f g hC hD hf hg hballf hballg hbf hbg hbd
    have hh:=WB.finset_sum hU hs a (fun i=>K i m C * η * D)
      (fun i=>T i η f - T i η g)
      (fun i hi=>((hT i hi).smooth η hη hη1 f hf hballf).sub
        ((hT i hi).smooth η hη hη1 g hg hballg))
      (fun i hi=>(hT i hi).difference η hη hη1 m C D f g hC hD hf hg hballf hballg hbf hbg hbd)
    have hbound:(∑ i∈ a,K i m C * η * D)≤ (1 + ∑ i∈ a,K i m C) * η * D:=by
      rw [← Finset.sum_mul,← Finset.sum_mul,add_mul,one_mul,add_mul]
      have hpos:0≤ η * D:=mul_nonneg hη.le hD
      linarith
    apply (hh.mono_const hbound).congr
    intro x hx
    simp only [Pi.sub_apply,Finset.sum_sub_distrib]
end zbx
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set
lemma zv9 {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F)
    (e:Base→L[ℝ] Base) (v p:Base):
    zaa v (F ∘ e) p=zaa (e v) F (e p):=by
  simp only [zaa,fderiv_comp p (hF.differentiable (by simp) _) e.differentiableAt,
    e.fderiv,ContinuousLinearMap.comp_apply]
lemma ZQs {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F)
    (e:Base→L[ℝ] Base) (v w p:Base):
    zaa v (zaa w (F ∘ e)) p=
      zaa (e v) (zaa (e w) F) (e p):=by
  have he:zaa w (F ∘ e)=(zaa (e w) F) ∘ e:=by
    funext q; exact zv9 hF e w q
  rw [he,zv9 (zbK hF (e w))]
lemma ZNG {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (e:Base→L[ℝ] Base) (v w p:Base)
    (hD:NF.gramDet (zaa dx F (e p)) (zaa dy F (e p))≠ 0)
    (hdet:(e dx).1 * (e dy).2 - (e dx).2 * (e dy).1≠ 0):
    zaf (F ∘ e) v w p=zaf F (e v) (e w) (e p):=by
  unfold zaf
  rw [zv9 hF,zv9 hF,ZQs hF,
    zh1 F (e dx),zh1 F (e dy),Zd3]
  · exact hD
  · exact hdet
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zav
lemma Zjs {n:ℕ} (A B C:CVec n):
    zca (A + B) C=zca A C + zca B C:=by
  simp [zca,add_dotProduct,add_div]
lemma Zjt {n:ℕ} (A B C:CVec n):
    zca A (B + C)=zca A B + zca A C:=by
  have hc:conjugate (B + C)=conjugate B + conjugate C:=by
    ext i; simp [conjugate]
  simp [zca,hc,dotProduct_add,add_div]
lemma zQI {n:ℕ} (a:ℝ) (A B:CVec n):
    zca (a • A) B=a * zca A B:=by
  simp [zca,smul_dotProduct,mul_div_assoc]
lemma zQJ {n:ℕ} (a:ℝ) (A B:CVec n):
    zca A (a • B)=a * zca A B:=by
  have hc:conjugate (a • B)=a • conjugate B:=by
    ext i; simp [conjugate]
  simp [zca,hc,dotProduct_smul,mul_div_assoc]
lemma Zju {n:ℕ} (A B:CVec n):zca A B=zca B A:=by
  unfold zca dotProduct conjugate
  simp only [Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring
end zav
end SR
namespace SR
namespace RM
open SR.SM SR.zae
open SR.zav (zca zdo Zjs Zjt zQI zQJ Zju)
lemma zX1 {n:ℕ} (τ:ℝ) (Z:Field n) (v p:Base):
    zcv τ Z v p=v.1 • zcv τ Z dx p +
      v.2 • zcv τ Z dy p:=by
  unfold zcv
  have hd:zaa v Z p=v.1 • zaa dx Z p + v.2 • zaa dy Z p:=by
    unfold zaa
    conv_lhs=>rw [zvH v]
    simp only [map_add,map_smul]
  rw [hd]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,dx,dy,Complex.ofReal_one,Complex.ofReal_zero,
    mul_one,mul_zero,zero_smul,add_zero,smul_add,smul_eq_mul,Complex.real_smul]
  ring
lemma ZvF {n:ℕ} (τ:ℝ) (Z:Field n) (p v w:Base):
    evaluate (zcz τ Prod.fst Z p) v w=
      zca (zcv τ Z v p) (zcv τ Z w p):=by
  rw [zX1 τ Z v p,zX1 τ Z w p]
  simp only [Zjs,Zjt,zQI,zQJ]
  unfold evaluate zcz
  simp only [← zEt,zbV,zbW,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  rw [Zju (zcv τ Z dy p) (zcv τ Z dx p)]
  ring
lemma zVE {n:ℕ} {Z:Field n} {χ:Base→ Base} {p:Base}
    (hZ:DifferentiableAt ℝ Z (χ p)) (hχ:DifferentiableAt ℝ χ p) (τ:ℝ) (v:Base):
    zdo τ (fun p=>(χ p).1) (Z ∘ χ) v p=
      zcv τ Z (fderiv ℝ χ p v) (χ p):=by
  have hfst:DifferentiableAt ℝ (Prod.fst:Base→ ℝ) (χ p):=differentiableAt_fst
  change zdo τ (Prod.fst ∘ χ) (Z ∘ χ) v p=_
  simp only [zdo,zcv,zaa,
    fderiv_comp p hZ hχ,fderiv_comp p hfst hχ,fderiv_fst,
    ContinuousLinearMap.comp_apply]
  rfl
lemma Zck {n:ℕ} {Z:Field n} {χ:Base→ Base} {p:Base}
    (hZ:DifferentiableAt ℝ Z (χ p)) (hχ:DifferentiableAt ℝ χ p) (τ:ℝ):
    zcz τ (fun p=>(χ p).1) (Z ∘ χ) p=
      zcS χ p (zcz τ Prod.fst Z (χ p)):=by
  ext i
  change zca (zdo τ (fun p=>(χ p).1) (Z ∘ χ) (zbV i) p)
    (zdo τ (fun p=>(χ p).1) (Z ∘ χ) (zbW i) p)=
    evaluate (zcz τ Prod.fst Z (χ p))
      (fderiv ℝ χ p (zbV i)) (fderiv ℝ χ p (zbW i))
  rw [zVE hZ hχ,zVE hZ hχ,
    ZvF]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.zdV
open SR.WE Set
open SR.zav (zdo zca)
public def zpM (b:Base→ ℝ) (χ:Base→ Base):Base→ zae.Tensor:=
  fun p=>zcS χ p
    (fun i=>b (χ p) ^ 2 * (zbV i).1 * (zbW i).1)
lemma zFx {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (p:Base):
    zcz τ φ (fun _=>(0:Ambient n)) p=0:=by
  ext i
  simp [zcz,zdo,zca]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
variable {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
lemma zdu.zAi (h:zdu U V s r ρ R reference F ψ Q χ e)
    (hρ:0 < ρ) {A:Base→ Tensor} (hA:ContDiffOn ℝ ∞ A U)
    (hball:zaW U reference r A) (δ:ℝ) (q:ℕ) (η:ℝ):
    ContDiffOn ℝ ∞ (zj0 δ s F ψ Q χ e q η A) U:=by
  exact h.smoothPullback.clm_apply
    ((znI h.smoothF h.domain (h.zgh hρ hA hball) δ (η * s) q).comp
      h.smoothChi h.chiInto)
end zae
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE
public def zgM (G:Base→ Space) (v:Fin 2) (p:Base):LowJet
  | Sum.inl i=>cvV v i
  | Sum.inr (w,a)=>jet G (v::lowWord w) a p
lemma ZCF (G:Base→ Space) (v:Fin 2) (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet G (v::w) a p=fderiv ℝ (jet G w a) p (cvV v):=rfl
lemma zL9 (G:Base→ Space) (v:Fin 2) (i:zlI) (p:Base):
    fderiv ℝ (fun q=>lowJet G q i) p (cvV v)=zgM G v p i:=by
  cases i with
  | inl i=>
    change fderiv ℝ (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ) p (cvV v)=_
    rw [(ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).fderiv]
    rfl
  | inr i=>rfl
lemma zuo {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (v:Fin 2) (p:Base):
    fderiv ℝ (lowJet G) p (cvV v)=zgM G v p:=by
  ext i
  have h:=congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV v))
    (fderiv_apply ((zep hG).differentiable (by simp) p) i)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    zL9] using h.symm
lemma ZEd (J:LowJet):J= ∑ i:zlI,J i • zn9 i:=by
  ext i
  simp [zn9,Pi.single_apply]
lemma ZnV {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) {c:LowJet→ E}
    (v:Fin 2) (p:Base) (hc:DifferentiableAt ℝ c (lowJet G p)):
    fderiv ℝ (fun q=>c (lowJet G q)) p (cvV v)=
      ∑ i:zlI,(zgM G v p i) • fderiv ℝ c (lowJet G p) (zn9 i):=by
  have hQ:=(zep hG).differentiable (by simp) p
  change fderiv ℝ (c ∘ lowJet G) p (cvV v)=_
  rw [fderiv_comp p hc hQ,ContinuousLinearMap.comp_apply,zuo hG]
  conv_lhs=>rw [ZEd (zgM G v p),map_sum]
  simp only [map_smul]
end JP
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.RM SR.zae Set
lemma zqg {n:ℕ} {B:Fin 3→ RVec n} {ξ:Base} {w:ℝ}
    (hw:w≠ 0) (h:Good B ξ):Good B (w • ξ):=by
  constructor
  · exact smul_ne_zero hw h.1
  · have he:(-(w • ξ).2,(w • ξ).1)=w • (-ξ.2,ξ.1):=by ext <;> simp
    rw [he,zu4]
    exact smul_ne_zero (pow_ne_zero 2 hw) h.2
end zai
end SR
end
section
namespace SR
namespace RM
open SM zai Set
open scoped ContDiff
lemma ZIC {ξ:Base} (hξ:ξ≠ 0):
    (((zbf ξ hξ).symm dx).1 * ((zbf ξ hξ).symm dy).2 -
      ((zbf ξ hξ).symm dx).2 * ((zbf ξ hξ).symm dy).1)≠ 0:=by
  have hd:ξ.1 ^ 2 + ξ.2 ^ 2≠ 0:=(ztP hξ).ne'
  have he:
      (((zbf ξ hξ).symm dx).1 * ((zbf ξ hξ).symm dy).2 -
        ((zbf ξ hξ).symm dx).2 * ((zbf ξ hξ).symm dy).1)=
        (ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹:=by
    simp only [zNc,dx,dy]
    field_simp
    ring
  rw [he]
  exact inv_ne_zero hd
lemma ZID {ξ:Base} (hξ:ξ≠ 0):
    (zbf ξ hξ).symm dy=(ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹ • (-ξ.2,ξ.1):=by
  ext <;> simp [dy,div_eq_mul_inv,mul_comm]
lemma Zed {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {ξ:Base} (hξ:ξ≠ 0) (p:Base)
    (hImm:Function.Injective (fderiv ℝ F ((zbf ξ hξ).symm p))):
    zgw (F ∘ (zbf ξ hξ).symm) p=
      ((ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹) ^ 2 •
        zaF (zak F ((zbf ξ hξ).symm p)) (-ξ.2,ξ.1):=by
  change zaf (F ∘ (zbf ξ hξ).symm) dy dy p=_
  have he:=ZNG hF (zbf ξ hξ).symm.toContinuousLinearMap
    dy dy p (zfX _ hImm) (ZIC hξ)
  simp only [ContinuousLinearEquiv.coe_coe] at he
  rw [he]
  rw [ZID,zsP hF,zu4]
lemma zBf {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {O:Set Base} (hO:IsOpen O) {ξ:Base} (hξ:ξ≠ 0)
    (hImm: ∀ p∈ O,Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ O,Good (zak F p) ξ):
    zb6 (F ∘ (zbf ξ hξ).symm) ((zbf ξ hξ) '' O):=by
  refine ⟨(zbf ξ hξ).isOpenMap O hO,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    apply zfX
    rw [fderiv_comp _ (hF.differentiable (by simp) _)
      (zbf ξ hξ).symm.differentiableAt]
    simpa only [ContinuousLinearEquiv.fderiv,ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      (hImm p hp).comp (zbf ξ hξ).symm.injective
  · rintro _ ⟨p,hp,rfl⟩
    have hi:Function.Injective (fderiv ℝ F
        ((zbf ξ hξ).symm ((zbf ξ hξ) p))):=by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hImm p hp
    rw [Zed hF hξ _ hi,ContinuousLinearEquiv.symm_apply_apply]
    exact smul_ne_zero (pow_ne_zero 2 (inv_ne_zero (ztP hξ).ne'))
      (hgood p hp).2
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
lemma zh3 (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U):
    ContDiff ℝ ∞ (zby ξ hξ U hU)∧
      ContDiff ℝ ∞ (zby ξ hξ U hU).symm:=
  ⟨(zbf ξ hξ).contDiff,(zbf ξ hξ).symm.contDiff⟩
lemma zZG (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U)
    (x:Base):(zby ξ hξ U hU x).1=za5 ξ x:=rfl
end zai
end SR
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace SR
namespace zax
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zE3 {K U:Set E} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ W:Set E,IsOpen W∧K ⊆ W∧W ⊆ U∧
      ∃ φ χ:E→ ℝ,ContDiff ℝ ∞ φ∧ContDiff ℝ ∞ χ∧
        HasCompactSupport φ∧HasCompactSupport χ∧
        (∀ x,φ x∈ Icc (0:ℝ) 1)∧(∀ x,χ x∈ Icc (0:ℝ) 1)∧
        tsupport χ ⊆ U∧tsupport φ ⊆ U∧
        (∀ x∈ W,φ x=1)∧(∀ x∈ tsupport φ,χ x=1):=by
  obtain ⟨V,hV,hKV,hVc,hVU⟩:=zjM hK hU hKU
  obtain ⟨W,hW,hKW,hWc,hWV⟩:=zjM hK hV hKV
  obtain ⟨φ,hφ,hφc,hφr,hφs,hφone⟩:=zky hWc hV hWV
  obtain ⟨χ,hχ,hχc,hχr,hχs,hχone⟩:=zky hVc hU hVU
  refine ⟨W,hW,hKW,?_,φ,χ,hφ,hχ,hφc,hχc,hφr,hχr,hχs,
    hφs.trans (subset_closure.trans hVU),?_,?_⟩
  · exact subset_closure.trans (hWV.trans (subset_closure.trans hVU))
  · exact fun x hx=>hφone x (subset_closure hx)
  · exact fun x hx=>hχone x (subset_closure (hφs hx))
omit [FiniteDimensional ℝ E] in
lemma ZgR {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ:E→ ℝ} {f:E→ F} {U:Set E}
    (hU:IsOpen U) (hχ:ContDiff ℝ ∞ χ)
    (hf:ContDiffOn ℝ ∞ f U) (hs:tsupport χ ⊆ U):
    ContDiff ℝ ∞ (fun x=>χ x • f x):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hn:x ∉ tsupport χ:=fun h=>hx (hs h)
    have hz:=notMem_tsupport_iff_eventuallyEq.mp hn
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    exact (congrArg (fun t:ℝ=>t • f y) hy).trans (zero_smul ℝ _)
lemma zfT {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U:Set E} (hK:IsCompact K) (hU:IsOpen U) (hKU:K ⊆ U)
    {f:E→ F} (hf:ContDiffOn ℝ ∞ f U):
    ∃ W:Set E,IsOpen W∧K ⊆ W∧W ⊆ U∧
      ∃ g:E→ F,ContDiff ℝ ∞ g∧EqOn g f W:=by
  obtain ⟨W,hW,hKW,hWU,φ,χ,hφ,_,_,_,_,_,_,hφs,hφone,_⟩:=
    zE3 hK hU hKU
  exact ⟨W,hW,hKW,hWU,fun x=>φ x • f x,
    ZgR hU hφ hf hφs,fun x hx=>by simp only [hφone x hx,one_smul]⟩
end zax
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zwS (p:M) (ψ:M→ ℝ) (f g:M→ V):
    localize p ψ (f + g)=localize p ψ f + localize p ψ g:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,smul_add]
lemma zuk (p:M) (ψ:M→ ℝ) (a:ℝ) (f:M→ V):
    localize p ψ (a • f)=a • localize p ψ f:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,smul_smul,mul_comm]
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE
open JP (Base)
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zp7 (q m:ℕ) {f:M→ F}
    (hf:ContMDiff pM 𝓘(ℝ,F) ∞ f):
    ∃ C:ℝ,0≤ C∧A.za1 q m 1 C f:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
    (zjW (i:M) (A.weight_support i) f) (q + m)
  refine ⟨∑ i:A.centers,C i,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro i j hj x
  have h:=hb i j hj x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ] at h ⊢
  exact h.trans (Finset.single_le_sum (fun i _=>hC i) (Finset.mem_univ i))
variable {E:M→ Type} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma zlW (m:ℕ) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ∃ C:ℝ,0≤ C∧A.znu e 1 m C u:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (A.zgW e hdomain i hu)
    (zjW (i:M) (A.weight_support i) _) m
  refine ⟨∑ i:A.centers,C i,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro i
  exact (hb i).mono_const (Finset.single_le_sum (fun i _=>hC i) (Finset.mem_univ i))
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZUc (f g:Base→ A.centers→ TF):
    A.zdt (f + g)=A.zdt f + A.zdt g:=by
  funext x
  simp only [zdt,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.zvJ A.zap i (fun y=>f y i) (fun y=>g y i)) x
lemma ZUe (a:ℝ) (f:Base→ A.centers→ TF):
    A.zdt (a • f)=a • A.zdt f:=by
  funext x
  simp only [zdt,Pi.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.zCM A.zap i a (fun y=>f y i)) x
lemma zq4 (u v: ∀ x:M,CT x):
    A.zaC (u - v)=A.zaC u - A.zaC v:=by
  funext x i
  change A.zcd A.zap i (u - v) x=
    A.zcd A.zap i u x - A.zcd A.zap i v x
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [zcd,localize,indicator_of_mem hx,zdm,
      Pi.sub_apply,map_sub,smul_sub]
  · simp only [zcd,localize,indicator_of_notMem hx,sub_self]
public def zBM (f:Base→ A.centers→ TF):Base→ A.centers→ TF:=
  A.zaC (A.zdt f)
lemma zHl (u: ∀ x:M,CT x):
    A.zBM (A.zaC u)=A.zaC u:=by
  unfold zBM
  rw [A.zlC]
variable [CompactSpace M]
lemma zk1 {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C) (hb:A.TW s m C u):
    SR.WE.WB univ s m C (A.zaC u):=
  WB.pi uniqueDiffOn_univ hs hC
    (contDiffOn_pi.mp (A.zop hu).contDiffOn) hb
omit [CompactSpace M] in
lemma zG9 {u: ∀ x:M,CT x}
    (hu:ContDiff ℝ ∞ (A.zaC u)) {s C:ℝ} {m:ℕ}
    (hs:0≤ s) (hC:0≤ C) (hb:SR.WE.WB univ s m C (A.zaC u)):
    A.TW s m C u:=
  fun i=>hb.component uniqueDiffOn_univ hs hC hu.contDiffOn i
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open zae WE
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts SM.Base)
    (hK:(K:Set SM.Base) ⊆ e.source)
lemma ZNN (f g:zah (F:=Tensor) (zbv e K hK)):
    zqJ e he K hK (f - g)=
      zqJ e he K hK f - zqJ e he K hK g:=by
  apply DFunLike.ext
  intro x
  by_cases hx:x∈ e.source <;> simp [zBk,hx,map_sub]
lemma Zee {s:ℝ≥0} {J D:ℝ} {m:ℕ}
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hJ:1≤ J) (hD:0≤ D)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.source s m D (SM.zaa v e))
    (f:zah (F:=Tensor) (zbv e K hK)):
    zal K s m (zqJ e he K hK f)≤
      zd6 m J D * zal (zbv e K hK) s m f:=by
  have hN:0≤ zal (zbv e K hK) s m f:=apply_nonneg _ _
  have hb:=((zdl s m f).zcr e.open_target).zgY
    e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hs hs1 hJ hN he
    f.contDiff.contDiffOn (fun _ hx=>e.map_source hx) hderiv
  have ht:=zHO e.open_source hs (by positivity) hD
    (f.contDiff.comp_contDiffOn he) he hb hfield
  have hg:=ht.zl1 e.open_source K.isCompact.isClosed hK
    (by positivity) (zOd e K hK f)
  apply zdL hs
    (mul_nonneg (zjc m (zero_le_one.trans hJ) hD) hN)
  convert hg using 1 <;> first | rfl | (unfold zd6; ring)
end JP
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def ziT (F:A × ℝ→ E) (v:A) (z:A × ℝ):E:=
  fderiv ℝ F z (v,0)
lemma ziL {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p v:A) (t:ℝ):
    fderiv ℝ (fun q=>F (q,t)) p v=ziT F v (p,t):=by
  rw [(zfg.zM1 hF p t).fderiv]
  rfl
end zha
end SR
end
section
open MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace zeT
open zha
variable {P E:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZfX {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) (v:P):
    ContDiffOn ℝ ∞ (ziT F v) (S ×ˢ Set.univ):=
  (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
lemma ziL {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p:P} (hp:p∈ S) (v:P) (t:ℝ):
    fderiv ℝ (fun q=>F (q,t)) p v=ziT F v (p,t):=by
  have hi:HasFDerivAt (fun q:P=>(q,t)) (ContinuousLinearMap.inl ℝ P ℝ) p:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x:=p)).add_const (0,t)
  have hd:=((hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp p hi
  change fderiv ℝ (F ∘ fun q=>(q,t)) p v=_
  rw [hd.fderiv]
  rfl
end zeT
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
public def mul:Expression→ Expression→ Expression
  | .coeff c,f=>mapCoeff (fun d z=>c z * d z) f
  | .atom w a e,f=> .atom w a (mul e f)
  | .add e g,f=> .add (mul e f) (mul g f)
lemma zKL (e:Expression) (G:Base→ Space) (c:LowJet × ℝ→ ℝ)
    (z:Base × ℝ):
    (e.mapCoeff (fun d x=>c x * d x)).eval G z=c (lowJet G z.1,z.2) * e.eval G z:=by
  induction e with
  | coeff d=>rfl
  | atom w a e ih=>simp only [mapCoeff,eval,ih]; ring
  | add e f ihe ihf=>simp only [mapCoeff,eval,ihe,ihf]; ring
lemma eval_mul (e f:Expression) (G:Base→ Space) (z:Base × ℝ):
    (e.mul f).eval G z=e.eval G z * f.eval G z:=by
  induction e with
  | coeff c=>exact zKL f G c z
  | atom w a e ih=>simp only [mul,eval,ih]; ring
  | add e g ihe ihg=>simp only [mul,eval,ihe,ihg]; ring
lemma zu7 {O:Set LowJet} (e:Expression) (f)
    (hf: ∀ c,ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)→ ContDiffOn ℝ ∞ (f c) (O ×ˢ Set.univ))
    (he:e.zam O):(e.mapCoeff f).zam O:=by
  induction e with
  | coeff c=>exact hf c he
  | atom w a e ih=>exact ih he
  | add e g ihe ihg=>exact ⟨ihe he.1,ihg he.2⟩
lemma zlA {O:Set LowJet} {e f:Expression}
    (he:e.zam O) (hf:f.zam O):(e.mul f).zam O:=by
  induction e with
  | coeff c=>exact zu7 f _ (fun d hd=>he.mul hd) hf
  | atom w a e ih=>exact ih he
  | add e g ihe ihg=>exact ⟨ihe he.1,ihg he.2⟩
end Expression
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace SM
open JP
variable {n:ℕ} {K:Compacts Base}
lemma ZQC (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W Z:zah (F:=Ambient n) K) (v w p:Base):
    zfx τ T (V - W) Z v w p=
      zfx τ T V Z v w p - zfx τ T W Z v w p:=by
  have he:((T (V - W)):Field n)=fun x=>T V x - T W x:=by
    rw [map_sub]
    rfl
  simp only [zfx,he]
  change zav.zca (zcv τ (fun x=>T V x - T W x) v p)
      (zcv τ (T Z) w p) -
      zav.zca (zfm τ (fun x=>V x - W x) v p) (zfm τ Z w p)=_
  rw [zLx τ ((T V).contDiff.differentiable (by simp) p)
    ((T W).contDiff.differentiable (by simp) p),zEK,
    zav.zCf,zav.zCf]
  ring
lemma ZQD (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W Z:zah (F:=Ambient n) K) (v w p:Base):
    zfx τ T Z (V - W) v w p=
      zfx τ T Z V v w p - zfx τ T Z W v w p:=by
  have he:((T (V - W)):Field n)=fun x=>T V x - T W x:=by
    rw [map_sub]
    rfl
  simp only [zfx,he]
  change zav.zca (zcv τ (T Z) v p)
      (zcv τ (fun x=>T V x - T W x) w p) -
      zav.zca (zfm τ Z v p) (zfm τ (fun x=>V x - W x) w p)=_
  rw [zLx τ ((T V).contDiff.differentiable (by simp) p)
    ((T W).contDiff.differentiable (by simp) p),zEK,
    zav.zCg,zav.zCg]
  ring
lemma Zfw (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w p:Base):
    zfx τ T V V v w p - zfx τ T W W v w p=
      zfx τ T (V - W) V v w p + zfx τ T W (V - W) v w p:=by
  rw [ZQC,ZQD]
  ring
lemma zni (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w:Base):
    ContDiff ℝ ∞ (zfx τ T V W v w):=by
  apply contDiffOn_univ.mp
  exact (zav.zrE
    (ziG isOpen_univ (T V).contDiff.contDiffOn τ v)
    (ziG isOpen_univ (T W).contDiff.contDiffOn τ w)).sub
    (zav.zrE (zjO τ V.contDiff.contDiffOn v)
      (zjO τ W.contDiff.contDiffOn w))
end SM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SM
open WE
lemma zHL {n:ℕ} {τ s C E:ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hC:0≤ C) (hE:0≤ E) {Z V:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hbZ:WB U s (m + 1) C Z)
    (he:WB U s m E (fun p=>Z p - V p))
    (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m (C / s + E / τ)
      (fun p=>zcv τ Z v p - zfm τ V v p):=by
  have hd:=hbZ.directional hU hs hZ v
  have hd':WB U s m (C / s) (zaa v Z):=by
    apply hd.mono_const
    exact mul_le_of_le_one_left (div_nonneg hC hs.le) hv
  have hl:=zvv hτ hU.uniqueDiffOn hs hE (hZ.sub hV) he v hv
  have hh:=hd'.add hU.uniqueDiffOn hs.le (zeN hU hZ v)
    (zjO τ (hZ.sub hV) v) hl
  apply hh.congr
  intro p _
  exact zX3 τ Z V v p
end SM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SM
open WE
lemma zQt {n:ℕ} {τ s η C D:ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hη:0≤ η) (hratio:τ / s≤ η) (hC:0≤ C) (hD:0≤ D)
    {Z V:Field n} (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hbZ:WB U s (m + 1) C Z)
    (he:WB U s m (η * D) (fun p=>Z p - V p))
    (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m (η * (C + D) / τ)
      (fun p=>zcv τ Z v p - zfm τ V v p):=by
  apply (zHL hU hτ hs hC (mul_nonneg hη hD) hZ hV hbZ he v hv).mono_const
  have hc:C / s≤ η * C / τ:=by
    apply (le_div_iff₀ hτ).2
    calc
      C / s * τ=(τ / s) * C:=by ring
      _≤ η * C:=mul_le_mul_of_nonneg_right hratio hC
  calc
    C / s + η * D / τ≤ η * C / τ + η * D / τ:=add_le_add hc le_rfl
    _=_:=by ring
lemma ZXC {n:ℕ} {τ s η C D B:ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hη:0≤ η) (hη1:η≤ 1) (hratio:τ / s≤ η)
    (hC:0≤ C) (hD:0≤ D) (hB:0≤ B)
    {Z V:Field n} (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hbZ:WB U s (m + 1) C Z)
    (he:WB U s m (η * D) (fun p=>Z p - V p))
    (hbV:WB U s m B V) (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m ((C + D + B) / τ) (zcv τ Z v):=by
  have hg:=zQt hU hτ hs hη hratio hC hD hZ hV hbZ he v hv
  have hl:=zvv hτ hU.uniqueDiffOn hs hB hV hbV v hv
  have hh:=hg.add hU.uniqueDiffOn hs.le
    ((ziG hU hZ τ v).sub (zjO τ hV v))
    (zjO τ hV v) hl
  apply (hh.congr (fun _ _=>(sub_add_cancel _ _).symm)).mono_const
  calc
    η * (C + D) / τ + B / τ≤ (1 * (C + D)) / τ + B / τ:=
      add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hη1 (add_nonneg hC hD)) hτ.le) le_rfl
    _=_:=by ring
lemma Zi4 {n:ℕ} {τ s η C D B C' D' B':ℝ} {m:ℕ}
    {U:Set Base} (hU:IsOpen U) (hτ:0 < τ) (hs:0 < s)
    (hη:0≤ η) (hη1:η≤ 1) (hratio:τ / s≤ η)
    (hC:0≤ C) (hD:0≤ D) (hB:0≤ B)
    (hC':0≤ C') (hD':0≤ D') (hB':0≤ B')
    {Z V W Y:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (hV:ContDiffOn ℝ ∞ V U)
    (hW:ContDiffOn ℝ ∞ W U) (hY:ContDiffOn ℝ ∞ Y U)
    (hbZ:WB U s (m + 1) C Z)
    (heZ:WB U s m (η * D) (fun p=>Z p - V p))
    (hbV:WB U s m B V)
    (hbW:WB U s (m + 1) C' W)
    (heW:WB U s m (η * D') (fun p=>W p - Y p))
    (hbY:WB U s m B' Y)
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m
      ((n:ℝ) * 2 ^ m * ((C + D) * (C' + D' + B') + B * (C' + D')) * η / τ ^ 2)
      (fun p=>zav.zca (zcv τ Z v p) (zcv τ W w p) -
        zav.zca (zfm τ V v p) (zfm τ Y w p)):=by
  have he1:=zQt hU hτ hs hη hratio hC hD hZ hV hbZ heZ v hv
  have he2:=zQt hU hτ hs hη hratio hC' hD' hW hY hbW heW w hw
  have hw':=ZXC hU hτ hs hη hη1 hratio hC' hD' hB' hW hY hbW heW hbY w hw
  have hv':=zvv hτ hU.uniqueDiffOn hs hB hV hbV v hv
  have hbound:=zav.zQz hU.uniqueDiffOn hs
    (div_nonneg hB hτ.le) (div_nonneg (add_nonneg (add_nonneg hC' hD') hB') hτ.le)
    (div_nonneg (mul_nonneg hη (add_nonneg hC hD)) hτ.le)
    (div_nonneg (mul_nonneg hη (add_nonneg hC' hD')) hτ.le)
    (zjO τ hV v) (zjO τ hY w)
    (ziG hU hZ τ v) (ziG hU hW τ w)
    hv' hw' he1 he2
  convert hbound using 1
  ring
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal zdl zdL)
lemma Zst (δ:ℝ) {τ:ℝ} (hτ:τ≠ 0) {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K)
    (T:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Ambient 4) K)
    (v w p:Base) (hp:p∈ U):
    let V:=zfP δ τ hF h K hKU b
    zav.zca (zcv τ (T V) v p) (zcv τ (T V) w p)=
      δ ^ 2 * b p ^ 2 * v.1 * w.1 + zfx τ T V V v w p:=by
  dsimp only
  have hh:=zXJ h hτ δ b v w hp
  change zav.zca (zfm τ (zfP δ τ hF h K hKU b) v p)
      (zfm τ (zfP δ τ hF h K hKU b) w p)=_ at hh
  rw [zfx,hh]
  ring
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
lemma ZbU (δ τ:ℝ) (hδ:δ≠ 0) (hτ:τ≠ 0)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b:zah (F:=ℝ) K) (v w p:Base) (hp:p∈ U):
    let V:=zfP δ τ hF h K hKU b
    let T:=zfL τ (zfV hF) (h.zet hF) K hKU R q
    zav.zca (zcv τ (T V) v p) (zcv τ (T V) w p)=
      δ ^ 2 * (b p ^ 2 * v.1 * w.1 + zh4 δ τ hF h K hKU R q b v w p):=by
  dsimp only
  rw [Zst δ hτ hF h K hKU b _ v w p hp,zh4]
  field_simp [hδ]
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
lemma zPf (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (b c:zah (F:=ℝ) K):
    zfP δ τ hF h K hKU (b - c)=
      zfP δ τ hF h K hKU b - zfP δ τ hF h K hKU c:=by
  apply DFunLike.ext
  intro p
  exact congrFun (zXI δ τ b c F) p
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
lemma zUI (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b c:zah (F:=ℝ) K):
    zpZ δ τ hF h K hKU R q (b - c)=
      zpZ δ τ hF h K hKU R q b - zpZ δ τ hF h K hKU R q c:=by
  simp only [zpZ,zPf,map_sub]
end RM
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zbi zeU
lemma ZSJ (J K:zg9):
    zgy (J + K)=zgy J + zgy K:=by
  funext w a p
  exact star_add _ _
namespace Perturbation
lemma ZdG {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (L:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ (fun x=>H x + K x) L τ t p=
      ze8 P ε G φ H L τ t p + ze8 P ε G φ K L τ t p:=by
  have he:(fun x=>phase τ φ x • (H x + K x))=
      fun x=>phase τ φ x • H x + phase τ φ x • K x:=by funext x; exact smul_add _ _ _
  simp only [ze8,he,zJj (H:=fun p=>phase τ φ p • H p) (K:=fun p=>phase τ φ p • K p)
    ((zgP hφ τ).smul hH)
    ((zgP hφ τ).smul hK),zF4,Complex.add_re,mul_add,add_div,
    Finset.sum_add_distrib]
lemma ZdH {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (L:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ L (fun x=>H x + K x) τ t p=
      ze8 P ε G φ L H τ t p + ze8 P ε G φ L K τ t p:=by
  have he:(fun x=>phase τ φ x • (H x + K x))=
      fun x=>phase τ φ x • H x + phase τ φ x • K x:=by funext x; exact smul_add _ _ _
  simp only [ze8,he,zJj (H:=fun p=>phase τ φ p • H p) (K:=fun p=>phase τ φ p • K p)
    ((zgP hφ τ).smul hH)
    ((zgP hφ τ).smul hK),ZSJ,zA4,
    Complex.add_re,mul_add,add_div,Finset.sum_add_distrib]
end Perturbation
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Perturbation
lemma ZMC {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (L:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ (fun x=>H x - K x) L τ t p=
      ze8 P ε G φ H L τ t p - ze8 P ε G φ K L τ t p:=by
  have hh:=ZdG P ε G hφ (hH.sub hK) hK L τ t p
  have he:(fun x=>(H x - K x) + K x)=H:=by funext x; exact sub_add_cancel _ _
  rw [he] at hh
  exact eq_sub_of_add_eq hh.symm
lemma ZMD {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (L:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ L (fun x=>H x - K x) τ t p=
      ze8 P ε G φ L H τ t p - ze8 P ε G φ L K τ t p:=by
  have hh:=ZdH P ε G hφ (hH.sub hK) hK L τ t p
  have he:(fun x=>(H x - K x) + K x)=H:=by funext x; exact sub_add_cancel _ _
  rw [he] at hh
  exact eq_sub_of_add_eq hh.symm
lemma ZMz {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H K:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (τ t:ℝ) (p:Base):
    zeK P ε G φ H τ t p - zeK P ε G φ K τ t p=
      ze8 P ε G φ (fun x=>H x - K x) H τ t p +
        ze8 P ε G φ K (fun x=>H x - K x) τ t p:=by
  rw [ZMC P ε G hφ hH hK,
    ZMD P ε G hφ hH hK,
    zA9 P ε G hφ hH,zA9 P ε G hφ hK]
  ring
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE zbi zeU
lemma ZdI {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (H:Base→ Fin 4→ ℂ)
    {K:Base→ Fin 4→ ℂ} (hK:ContDiff ℝ ∞ K) (τ t:ℝ) (p:Base):
    ze8 P ε G φ H K τ t p=
      (conjugated P ε G (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) τ 1 (p,t)).re / 4:=by
  simp only [ze8,Zdz _ G hφ hK,
    conjugated,Complex.re_sum,Complex.real_smul,Finset.sum_div,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
lemma ZMB {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (H K:Base→ Fin 4→ ℂ) (s τ ε C D:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→ 0 < D→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ φ→ ContDiff ℝ ∞ H→ ContDiff ℝ ∞ K→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      WB U s (m + order P) C H→ WB U s (m + order P) D K→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C * D / τ ^ loss P) (ze8 P ε G φ H K τ t):=by
  obtain ⟨E,hE,he⟩:=zC2 hU hO hQ hQO P hP m B F hB hF
  refine ⟨E / 4,div_nonneg hE (by norm_num),?_⟩
  intro G φ H K s τ ε C D hτ hs hτs hs1 hε hε1 hC hD hG hφ hH hK hGQ hGb hHb hKb hφb t ht
  have hpb: ∀ j v,WB U s (m + order P) F
      (fun p=>fderiv ℝ (zgs φ (fun p=> -φ p) j) p (cvV v)):=by
    intro j v
    fin_cases j
    · exact hφb v
    · have hh:=(hφb v).neg hU.uniqueDiffOn
        ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).contDiffOn
      change WB U s (m + order P) F
        (fun p=>fderiv ℝ (fun q=> -φ q) p (cvV v))
      simpa only [fderiv_fun_neg,neg_apply] using hh
    · change WB U s (m + order P) F (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
      simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
        (zdF U s (m + order P)).mono_const hF
  have hhb: ∀ j,WB U s (m + order P) (![C,D,1] j) (zg5 H (zfa K) j):=by
    intro j
    fin_cases j
    · exact hHb
    · exact zQy hU.uniqueDiffOn hs hD.le hK hKb
    · exact (zdF U s (m + order P)).mono_const zero_le_one
  have hh:=he G (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) s τ ε ![C,D,1]
    hτ hs hτs hs1 hε hε1 (fun j=>by fin_cases j; exact hC; exact hD; norm_num)
    hG (zqx hφ hφ.neg) (zqw hH (zsZ hK))
    hGQ hGb hhb hpb t ht 1
  have hsm:ContDiffOn ℝ ∞ (fun p=>conjugated P ε G
      (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) τ 1 (p,t)) U:=
    ContDiffOn.sum fun l _=>
      (zrB (hP l) hG (zqx hφ hφ.neg)
        (zqw hH (zsZ hK)) hO (fun _ hp=>hQO (hGQ hp)) τ 1 t).const_smul _
  have hr:=hh.linear hU.uniqueDiffOn hs.le hsm Complex.reCLM
  have hn:0≤ E * ε * (C * D * 1) / τ ^ loss P:=by positivity
  have hr':=hr.mono_const (mul_le_of_le_one_left hn (by simp:‖Complex.reCLM‖ ≤ 1))
  have hf:=hr'.const_smul hU.uniqueDiffOn (Complex.reCLM.contDiff.comp_contDiffOn hsm) (1 / 4:ℝ)
  have hfun:(fun p=>(1 / 4:ℝ) • Complex.reCLM
      (conjugated P ε G (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) τ 1 (p,t)))=
      ze8 P ε G φ H K τ t:=by
    funext p
    rw [ZdI P ε G hφ H hK]
    simp only [Complex.reCLM_apply,smul_eq_mul]
    ring
  change WB U s m _ _ at hf
  rw [Function.comp_def,hfun] at hf
  convert hf using 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,show (1:Fin 3)≤ 1 by decide,
    show ¬ (2:Fin 3)≤ 1 by decide,↓reduceIte,abs_of_pos (by norm_num:(0:ℝ) < 1 / 4)]
  ring
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE
lemma ZMF {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ 0 K τ t p=0:=by
  have hh:=ZdG P ε G hφ
    (H:=0) (K:=0) contDiff_const contDiff_const K τ t p
  have he:(fun x=>(0:Base→ Fin 4→ ℂ) x + (0:Base→ Fin 4→ ℂ) x)=0:=by
    funext x
    exact zero_add _
  rw [he] at hh
  linarith
lemma ZMH {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (H:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    ze8 P ε G φ H 0 τ t p=0:=by
  have hh:=ZdH P ε G hφ
    (H:=0) (K:=0) contDiff_const contDiff_const H τ t p
  have he:(fun x=>(0:Base→ Fin 4→ ℂ) x + (0:Base→ Fin 4→ ℂ) x)=0:=by
    funext x
    exact zero_add _
  rw [he] at hh
  linarith
lemma ZgX {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (_hG:ContDiff ℝ ∞ G) (_hφ:ContDiff ℝ ∞ φ) (K:Compacts Base)
      (H J:zah (F:=Fin 4→ ℂ) K) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * zal K s (m + order P) H *
          zal K s (m + order P) J / τ ^ loss P)
          (ze8 P ε G φ H J τ t):=by
  obtain ⟨E,hE,he⟩:=ZMB hU hO hQ hQO P hP m B F hB hF
  refine ⟨E,hE,?_⟩
  intro G φ hG hφ K H J s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  let C:=zal K s (m + order P) H
  let D:=zal K s (m + order P) J
  have hC:0≤ C:=apply_nonneg _ _
  have hD:0≤ D:=apply_nonneg _ _
  change WB U s m (E * ε * C * D / τ ^ loss P) _
  by_cases hC0:C=0
  · have hH0:H=0:=zGX s (m + order P) hC0
    have hfun:(H:Base→ Fin 4→ ℂ)=0:=congrArg
      (fun Z:zah (F:=Fin 4→ ℂ) K=>(Z:Base→ Fin 4→ ℂ)) hH0
    have hz:ze8 P ε G φ H J τ t=0:=by
      funext x
      rw [hfun]
      exact ZMF P ε G hφ J τ t x
    rw [hC0,mul_zero,zero_mul,zero_div,hz]
    exact zdF U s m
  by_cases hD0:D=0
  · have hJ0:J=0:=zGX s (m + order P) hD0
    have hfun:(J:Base→ Fin 4→ ℂ)=0:=congrArg
      (fun Z:zah (F:=Fin 4→ ℂ) K=>(Z:Base→ Fin 4→ ℂ)) hJ0
    have hz:ze8 P ε G φ H J τ t=0:=by
      funext x
      rw [hfun]
      exact ZMH P ε G hφ H τ t x
    rw [hD0,mul_zero,zero_div,hz]
    exact zdF U s m
  exact he G φ H J s τ ε C D hτ hs hτs hs1 hε hε1
    (lt_of_le_of_ne hC (Ne.symm hC0)) (lt_of_le_of_ne hD (Ne.symm hD0))
    hG hφ H.contDiff J.contDiff hGQ hGb
    ((zdl s (m + order P) H).zcr hU)
    ((zdl s (m + order P) J).zcr hU) hφb t ht
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE
lemma ZdJ {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hO:IsOpen O) (hP: ∀ l,(P l).zam O)
    {G:Base→ Space} {φ:Base→ ℝ} {H J:Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
    (hH:ContDiff ℝ ∞ H) (hJ:ContDiff ℝ ∞ J)
    (hQ:Set.MapsTo (lowJet G) U O) (ε τ t:ℝ):
    ContDiffOn ℝ ∞ (ze8 P ε G φ H J τ t) U:=by
  have hs:=fun l=>zrB (hP l) hG (zqx hφ hφ.neg)
    (zqw hH (zsZ hJ)) hO hQ τ 1 t
  have hh:ContDiffOn ℝ ∞ (fun p=>
      (conjugated P ε G (zgs φ (fun p=> -φ p))
        (zg5 H (zfa J)) τ 1 (p,t)).re / 4) U:=
    (Complex.reCLM.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun l _=>(hs l).const_smul (ε ^ (l.val + 1)))).div_const 4
  have he:ze8 P ε G φ H J τ t=
      fun p=>(conjugated P ε G (zgs φ (fun p=> -φ p))
        (zg5 H (zfa J)) τ 1 (p,t)).re / 4:=by
    funext p
    exact ZdI P ε G hφ H hJ τ t p
  rw [he]
  exact hh
lemma ZTa {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (_hG:ContDiff ℝ ∞ G) (_hφ:ContDiff ℝ ∞ φ) (K:Compacts Base)
      (H J:zah (F:=Fin 4→ ℂ) K) (s:ℝ≥0) (τ ε A D:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0≤ A→ 0≤ D→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      zal K s (m + order P) H≤ A→
      zal K s (m + order P) J≤ A→
      zal K s (m + order P) (H - J)≤ D→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (2 * E * ε * A * D / τ ^ loss P)
          (fun p=>zeK P ε G φ H τ t p -
            zeK P ε G φ J τ t p):=by
  obtain ⟨E,hE,he⟩:=ZgX hU hO hQ hQO P hP m B F hB hF
  refine ⟨E,hE,?_⟩
  intro G φ hG hφ K H J s τ ε A D hτ hs hτs hs1 hε hε1 hA hD hGQ hGb hφb hH hJ hHJ t ht
  have h1:=he G φ hG hφ K (H - J) H s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  have h2:=he G φ hG hφ K J (H - J) s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
  have h1':=h1.mono_const (show E * ε * zal K s _ (H - J) *
      zal K s _ H / τ ^ loss P≤ E * ε * D * A / τ ^ loss P by gcongr)
  have h2':=h2.mono_const (show E * ε * zal K s _ J *
      zal K s _ (H - J) / τ ^ loss P≤ E * ε * A * D / τ ^ loss P by gcongr)
  have hHQ:Set.MapsTo (lowJet G) U O:=fun _ hx=>hQO (hGQ hx)
  have hadd:=h1'.add hU.uniqueDiffOn hs.le
    (ZdJ hO hP hG hφ (H - J).contDiff H.contDiff hHQ ε τ t)
    (ZdJ hO hP hG hφ J.contDiff (H - J).contDiff hHQ ε τ t) h2'
  have hfinal:=hadd.congr (fun x _=>
    ZMz P ε G hφ (H:=H) (K:=J) H.contDiff J.contDiff τ t x)
  convert hfinal using 1
  ring
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE zbi zeU
namespace Perturbation
lemma ZMG {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ:Base→ ℝ) (H J:Base→ Fin 4→ ℂ)
    (τ t:ℝ) {p:Base} (hp:p ∉ tsupport H):
    ze8 P ε G φ H J τ t p=0:=by
  have hp':p ∉ tsupport (fun x=>phase τ φ x • H x):=
    fun hx=>hp (tsupport_smul_subset_right (phase τ φ) H hx)
  apply Finset.sum_eq_zero
  intro l _
  rw [zNT (P l) G _ _ (p,t)
    (fun w a=>zJl hp' w a)]
  simp only [Complex.zero_re,mul_zero,zero_div]
lemma ZME {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ:Base→ ℝ) (H J:Base→ Fin 4→ ℂ) (τ t:ℝ):
    tsupport (ze8 P ε G φ H J τ t) ⊆ tsupport H:=by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra hn
  exact hp (ZMG P ε G φ H J τ t hn)
lemma ZdF {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (τ t:ℝ):
    tsupport (zeK P ε G φ H τ t) ⊆ tsupport H:=by
  have he:zeK P ε G φ H τ t=ze8 P ε G φ H H τ t:=by
    funext p
    exact (zA9 P ε G hφ hH τ t p).symm
  rw [he]
  exact ZME P ε G φ H H τ t
public def zeI {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (hP: ∀ l,(P l).zam O) {G:Base→ Space} {φ:Base→ ℝ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (H:zah (F:=Fin 4→ ℂ) K) (ε τ t:ℝ):zah (F:=ℝ) K:=
  let hs:=(ZdF P ε G hφ H.contDiff τ t).trans H.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (zoM hU (hs.trans hKU)
      (zF8 hO hP hG hφ H.contDiff hQ ε τ t))
    (subset_closure.trans hs)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
namespace zau
open WE RM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
lemma Zbq (δ:ℝ) (q:ℕ)
    (b d:zah (F:=ℝ) c.zbG):
    c.zed δ q (b - d)=c.zed δ q b - c.zed δ q d:=by
  simp only [zed,zc1,zUI,map_sub]
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM
open zav (zdo)
lemma Zcj {n:ℕ} {φ ψ:Base→ ℝ} {Z W:Field n} {p:Base}
    (hφ:φ=ᶠ[nhds p] ψ) (hZ:Z=ᶠ[nhds p] W) (τ:ℝ):
    zcz τ φ Z p=zcz τ ψ W p:=by
  unfold zcz zdo
  rw [Filter.EventuallyEq.fderiv_eq hφ,Filter.EventuallyEq.fderiv_eq hZ,hZ.eq_of_nhds]
lemma ZIV {n:ℕ}
    (e:OpenPartialHomeomorph Base Base) (he:ContDiffOn ℝ ∞ e e.source)
    (K:Compacts Base) (hK:(K:Set Base) ⊆ e.source)
    {φ:Base→ ℝ} (hφ: ∀ x∈ e.source,(e x).1=φ x) (τ:ℝ)
    (Z:JP.zah (F:=Ambient n) (JP.zbv e K hK))
    {p:Base} (hp:p∈ e.source):
    zcz τ φ (JP.zfi e he K hK Z) p=
      zae.zcS e p (zcz τ Prod.fst Z (e p)):=by
  have hphase:φ=ᶠ[nhds p] (fun x=>(e x).1):=by
    filter_upwards [e.open_source.mem_nhds hp] with x hx using (hφ x hx).symm
  have hseed:(JP.zfi e he K hK Z:Field n)=ᶠ[nhds p] Z ∘ e:=by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    exact Set.indicator_of_mem hx _
  rw [Zcj hphase hseed τ]
  exact Zck (Z.contDiff.differentiable (by simp) _)
    ((he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)) τ
end RM
end SR
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM
open SM (zcv)
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def zw1 (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    SM.Base→ Tensor:=fun y k=>
  zh4 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) c.operator q b
    (zbV k) (zbW k) y
public def zLX (b:zah (F:=ℝ) c.zbG):SM.Base→ Tensor:=
  fun y k=>b y ^ 2 * (zbV k).1 * (zbW k).1
lemma Zzx {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) {y:SM.Base} (hy:y∈ c.e.target):
    zcz τ Prod.fst (c.zc1 δ q b) y=
      δ ^ 2 • (c.zLX b y + c.zw1 δ q b y):=by
  funext k
  simp only [zcz,← SM.zEt,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  exact ZbU δ τ hδ hτ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) c.operator q b
    (zbV k) (zbW k) y hy
lemma ZHw {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) {x:SM.Base} (hx:x∈ c.e.source):
    zcz τ (zaB φ) (zcM (c.zed δ q b)) x=
      δ ^ 2 • (zcS c.e x (c.zLX b (c.e x)) +
        zcS c.e x (c.zw1 δ q b (c.e x))):=by
  have he:zcM (c.zed δ q b)=
      (zfi c.e c.smoothForward (zad K) c.supportChart (c.zc1 δ q b):SM.Field 4):=by
    funext y
    change (zfi c.e c.smoothForward (zad K) c.supportChart (c.zc1 δ q b))
      (pI (pI.symm y))=_
    rw [pI.apply_symm_apply]
  rw [he,ZIV c.e c.smoothForward (zad K) c.supportChart c.phase τ _ hx,
    c.Zzx hδ hτ q b (c.e.map_source hx),map_smul,map_add]
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE
lemma zMI {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (_hG:ContDiff ℝ ∞ G) (_hφ:ContDiff ℝ ∞ φ) (K:Compacts Base)
      (H J:zah (F:=Fin 4→ ℂ) K) (s:ℝ≥0) (δ τ ε A D:ℝ) (p:ℕ),
      0 < δ→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ 0≤ A→ 0≤ D→ loss P≤ p→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      zal K s (m + order P) H≤ A * (δ * τ)→
      zal K s (m + order P) J≤ A * (δ * τ)→
      zal K s (m + order P) (H - J)≤ D * (δ * τ)→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m ((τ / s + ε / τ ^ p) * E * A ^ 2)
          (zfo P δ ε G φ H τ t)∧
        WB U s m ((τ / s + ε / τ ^ p) * (2 * E) * A * D)
          (fun x=>zfo P δ ε G φ H τ t x -
            zfo P δ ε G φ J τ t x):=by
  obtain ⟨Ev,hEv,hv⟩:=ZgX hU hO hQ hQO P hP m B F hB hF
  obtain ⟨Ed,hEd,hd⟩:=ZTa hU hO hQ hQO P hP m B F hB hF
  let E:=max Ev Ed
  have hE:0≤ E:=hEv.trans (le_max_left _ _)
  refine ⟨E,hE,?_⟩
  intro G φ hG hφ K H J s δ τ ε A D p hδ hτ hs hτs hs1 hε hε1 hA hD hp hGQ hGb hφb hH hJ hHJ t ht
  have hτ1:τ≤ 1:=hτs.trans hs1
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hsH:=zF8 hO hP hG hφ H.contDiff
    (fun _ hx=>hQO (hGQ hx)) ε τ t
  have hsJ:=zF8 hO hP hG hφ J.contDiff
    (fun _ hx=>hQO (hGQ hx)) ε τ t
  constructor
  · have hh:=hv G φ hG hφ K H H s τ ε hτ hs hτs hs1 hε hε1 hGQ hGb hφb t ht
    have hb:=hh.mono_const (show Ev * ε * zal K s _ H *
        zal K s _ H / τ ^ loss P≤
        Ev * ε * (A * (δ * τ)) * (A * (δ * τ)) / τ ^ loss P by gcongr)
    have heq:ze8 P ε G φ H H τ t=zeK P ε G φ H τ t:=by
      funext x
      exact zA9 P ε G hφ H.contDiff τ t x
    rw [heq] at hb
    have hscaled:=hb.const_smul hU.uniqueDiffOn hsH (δ⁻¹ ^ 2)
    change WB U s m _ (zfo P δ ε G φ H τ t) at hscaled
    rw [abs_of_nonneg (sq_nonneg δ⁻¹)] at hscaled
    apply hscaled.mono_const
    calc
      _≤ (τ / s + ε / τ ^ p) * Ev * A * A:=
        zMM hδ hτ hs hτ1 hε hEv hA hA hp
      _≤ (τ / s + ε / τ ^ p) * E * A * A:=by gcongr; exact le_max_left _ _
      _=_:=by ring
  · have hh:=hd G φ hG hφ K H J s τ ε (A * (δ * τ)) (D * (δ * τ))
      hτ hs hτs hs1 hε hε1 (by positivity) (by positivity) hGQ hGb hφb hH hJ hHJ t ht
    have hscaled:=hh.const_smul hU.uniqueDiffOn (hsH.sub hsJ) (δ⁻¹ ^ 2)
    have heq:(fun x=>δ⁻¹ ^ 2 • (zeK P ε G φ H τ t x -
        zeK P ε G φ J τ t x))=
        fun x=>zfo P δ ε G φ H τ t x -
          zfo P δ ε G φ J τ t x:=by
      funext x
      simp only [zfo,smul_eq_mul,mul_sub]
    rw [heq,abs_of_nonneg (sq_nonneg δ⁻¹)] at hscaled
    apply hscaled.mono_const
    calc
      _≤ (τ / s + ε / τ ^ p) * (2 * Ed) * A * D:=
        zMM hδ hτ hs hτ1 hε (by positivity) hA hD hp
      _≤ _:=by gcongr; exact le_max_right _ _
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE
lemma zAt {n:ℕ} (P:Fin n→ Expression) (δ ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (τ t:ℝ):
    tsupport (zfo P δ ε G φ H τ t) ⊆ tsupport H:=
  tsupport_mul_subset_right.trans (ZdF P ε G hφ hH τ t)
lemma zFd {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (hP: ∀ l,(P l).zam O) {G:Base→ Space} {φ:Base→ ℝ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (H:zah (F:=Fin 4→ ℂ) K) (δ ε τ t:ℝ):
    ContDiff ℝ ∞ (zfo P δ ε G φ H τ t):=by
  exact ((zeI hU hO hP hG hφ hQ K hKU H ε τ t).contDiff).const_smul (δ⁻¹ ^ 2)
lemma zMK {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} (hU:IsOpen U) {G:Base→ Space} {φ:Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (H:zah (F:=Fin 4→ ℂ) K) (δ ε τ t:ℝ)
    {s C:ℝ} {m:ℕ} (hC:0≤ C)
    (hb:WB U s m C (zfo P δ ε G φ H τ t)):
    SR.WE.WB Set.univ s m C (zfo P δ ε G φ H τ t):=
  hb.zeO hU
    (((zAt P δ ε G hφ H.contDiff τ t).trans H.tsupport_subset).trans hKU) hC
lemma zMJ {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} (hU:IsOpen U) {G:Base→ Space} {φ:Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (H J:zah (F:=Fin 4→ ℂ) K) (δ ε τ t:ℝ)
    {s C:ℝ} {m:ℕ} (hC:0≤ C)
    (hb:WB U s m C (fun x=>zfo P δ ε G φ H τ t x -
      zfo P δ ε G φ J τ t x)):
    SR.WE.WB Set.univ s m C (fun x=>zfo P δ ε G φ H τ t x -
      zfo P δ ε G φ J τ t x):=by
  apply hb.zeO hU _ hC
  apply (tsupport_sub _ _).trans
  apply Set.union_subset
  · exact ((zAt P δ ε G hφ H.contDiff τ t).trans H.tsupport_subset).trans hKU
  · exact ((zAt P δ ε G hφ J.contDiff τ t).trans J.tsupport_subset).trans hKU
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma zLk (n L:ℕ) (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (q m:ℕ):
    0≤ zoX n L B D q m:=by
  have hA:=zzK n L B D hB q (m + 1)
  unfold zoX
  positivity
lemma zXC (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z) (q m:ℕ):
    let N:=m + 1 + (q + 1) * (L + 1)
    let η:=τ / s + ε / τ ^ p
    let T:=zfL τ hG h K hKU R q
    ∀ (V W:zah (F:=Ambient n) K),
      zgA G U V→ zgA G U W→
      ∀ v w:Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m
        (zoX n L B D q m * zal K s N V * zal K s N W * η / τ ^ 2)
        (zfx τ T V W v w):=by
  dsimp only
  let A:=zmN n L B D q (m + 1)
  have hA:0≤ A:=zzK n L B D hB q (m + 1)
  let η:=τ / s + ε / τ ^ p
  let N:=m + 1 + (q + 1) * (L + 1)
  let T:=zfL τ hG h K hKU R q
  have hη:0≤ η:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hratio:τ / s≤ η:=le_add_of_nonneg_right (div_nonneg hε (pow_nonneg hτ.le _))
  have hw (V:zah (F:=Ambient n) K) (hV:zgA G U V):
      SR.WE.WB Set.univ s (m + 1) ((1 + A) * zal K s N V) (T V)∧
      SR.WE.WB Set.univ s m (η * (A * zal K s N V)) (fun x=>T V x - V x)∧
      SR.WE.WB Set.univ s m (zal K s N V) V:=by
    have he:=zXD hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q (m + 1) V hV
    have hz:=zXF hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q (m + 1) V hV
    refine ⟨(zdl s (m + 1) (T V)).mono_const hz,?_,?_⟩
    · have he':=((zdl s (m + 1) (T V - V)).mono_const he).zaH
        (show m≤ m + 1 by omega)
      exact (he'.congr (fun _ _=>rfl):SR.WE.WB Set.univ s m _ (fun x=>T V x - V x)).mono_const (by dsimp [η]; linarith)
    · exact (zdl s N V).zaH (by dsimp [N]; omega)
  intro V W hV hW v w hv hw'
  obtain ⟨hZ,hE,hVb⟩:=hw V hV
  obtain ⟨hZ',hE',hWb⟩:=hw W hW
  have hVN:0≤ zal K s N V:=apply_nonneg _ _
  have hWN:0≤ zal K s N W:=apply_nonneg _ _
  have hm:=Zi4 isOpen_univ hτ hs hη hsmall hratio
    (mul_nonneg (by linarith:0≤ 1 + A) hVN) (mul_nonneg hA hVN) hVN
    (mul_nonneg (by linarith:0≤ 1 + A) hWN) (mul_nonneg hA hWN) hWN
    (T V).contDiff.contDiffOn V.contDiff.contDiffOn (T W).contDiff.contDiffOn W.contDiff.contDiffOn
    hZ hE hVb hZ' hE' hWb v w hv hw'
  change SR.WE.WB Set.univ s m _ (zfx τ T V W v w) at hm
  convert hm using 1
  dsimp [zoX,A]
  ring
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma Zzp (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z) (q m:ℕ):
    let N:=m + 1 + (q + 1) * (L + 1)
    let η:=τ / s + ε / τ ^ p
    let T:=zfL τ hG h K hKU R q
    ∀ (V W:zah (F:=Ambient n) K),
      zgA G U V→ zgA G U W→
      ∀ a d:ℝ,0≤ a→ 0≤ d→
      zal K s N V≤ a→ zal K s N W≤ a→
      zal K s N (V - W)≤ d→
      ∀ v w:Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m (2 * zoX n L B D q m * a * d * η / τ ^ 2)
        (fun x=>zfx τ T V V v w x - zfx τ T W W v w x):=by
  dsimp only
  let C:=zoX n L B D q m
  have hC:0≤ C:=zLk n L B D hB q m
  have hcmean:=zXC τ hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  intro V W hV hW a d ha hd hVa hWa hDiff v w hv hw
  have hsub:zgA G U (V - W:zah (F:=Ambient n) K):=hV.sub hW
  have h1:=hcmean (V - W) V hsub hV v w hv hw
  have h2:=hcmean W (V - W) hW hsub v w hv hw
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have h1':=h1.mono_const (show C * zal K s _ (V - W) *
      zal K s _ V * (τ / s + ε / τ ^ p) / τ ^ 2≤
      C * d * a * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have h2':=h2.mono_const (show C * zal K s _ W *
      zal K s _ (V - W) * (τ / s + ε / τ ^ p) / τ ^ 2≤
      C * a * d * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have hadd:=h1'.add isOpen_univ.uniqueDiffOn hs.le
    (zni τ _ (V - W) V v w).contDiffOn
    (zni τ _ W (V - W) v w).contDiffOn h2'
  have he:=hadd.congr (fun x _=>Zfw τ _ V W v w x)
  convert he using 1
  ring
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
public def zl5 (L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ) (N:ℝ):ℝ:=
  zoX 4 L B D q m *
    (Real.sqrt 2 * 2 ^ (m + 1 + (q + 1) * (L + 1)) * N) ^ 2
lemma zAs (L:ℕ) (B D:ℕ→ ℝ)
    (hB: ∀ m,0≤ B m) (q m:ℕ) (N:ℝ):
    0≤ zl5 L B D q m N:=
  mul_nonneg (zLk 4 L B D hB q m) (sq_nonneg _)
lemma Za5 (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX (fun p=>complexify (F p)) U s (m + 1) (B m))
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N)
    (hbN:WB U s (m + 1 + (q + 1) * (L + 1)) N (zdb F)):
    ∀ b:zah (F:=ℝ) K,
      zal K s (m + 1 + (q + 1) * (L + 1)) b≤ A→
      ∀ v w:Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ p) * (zl5 L B D q m N * A ^ 2))
        (zh4 δ τ hF h K hKU R q b v w):=by
  let C:=zoX 4 L B D q m
  have hC:0≤ C:=zLk 4 L B D hB q m
  have hm:=zXC τ (zfV hF) (h.zet hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  let r:=m + 1 + (q + 1) * (L + 1)
  let S:=Real.sqrt 2 * 2 ^ r * A * N
  have hS:0≤ S:=by dsimp [S]; positivity
  intro b hb v w hv hw
  let V:=zfP δ τ hF h K hKU b
  have hV:=zs0 δ τ hF h K hKU b
  have hn:=zps hF h K hKU b hδ.le hτ.le hs hA hN r hb hbN
  have hh:=hm V V hV hV v w hv hw
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hh':=hh.mono_const (show C * zal K s r V *
      zal K s r V * (τ / s + ε / τ ^ p) / τ ^ 2≤
      C * (S * (δ * τ)) * (S * (δ * τ)) * (τ / s + ε / τ ^ p) / τ ^ 2 by
    gcongr)
  have hsm:=zni τ
    (zfL τ (zfV hF) (h.zet hF) K hKU R q) V V v w
  have hscaled:=hh'.const_smul isOpen_univ.uniqueDiffOn hsm.contDiffOn (δ⁻¹ ^ 2)
  change SR.WE.WB Set.univ s m _ (zh4 δ τ hF h K hKU R q b v w) at hscaled
  convert hscaled using 1
  rw [abs_of_nonneg (sq_nonneg δ⁻¹)]
  dsimp [zl5,C,S,r]
  field_simp [hδ.ne',hτ.ne']
lemma Za6 (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX (fun p=>complexify (F p)) U s (m + 1) (B m))
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N)
    (hbN:WB U s (m + 1 + (q + 1) * (L + 1)) N (zdb F)):
    ∀ (b c:zah (F:=ℝ) K) (d:ℝ),0≤ d→
      zal K s (m + 1 + (q + 1) * (L + 1)) b≤ A→
      zal K s (m + 1 + (q + 1) * (L + 1)) c≤ A→
      zal K s (m + 1 + (q + 1) * (L + 1)) (b - c)≤ d→
      ∀ v w:Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m (2 * zl5 L B D q m N * A * (τ / s + ε / τ ^ p) * d)
        (fun x=>zh4 δ τ hF h K hKU R q b v w x -
          zh4 δ τ hF h K hKU R q c v w x):=by
  let C:=2 * zoX 4 L B D q m
  have hm:=Zzp τ (zfV hF) (h.zet hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
  let r:=m + 1 + (q + 1) * (L + 1)
  let S:=Real.sqrt 2 * 2 ^ r * N
  have hS:0≤ S:=by dsimp [S]; positivity
  intro b c d hd hb hc' hbc v w hv hw
  let V:=zfP δ τ hF h K hKU b
  let W:=zfP δ τ hF h K hKU c
  have hV:=zs0 δ τ hF h K hKU b
  have hW:=zs0 δ τ hF h K hKU c
  have hvn:=zps hF h K hKU b hδ.le hτ.le hs hA hN r hb hbN
  have hwn:=zps hF h K hKU c hδ.le hτ.le hs hA hN r hc' hbN
  have hdn:=zps hF h K hKU (b - c) hδ.le hτ.le hs hd hN r hbc hbN
  rw [zPf] at hdn
  have hva:zal K s r V≤ S * A * (δ * τ):=by
    convert hvn using 1
    dsimp [S]
    ring
  have hwa:zal K s r W≤ S * A * (δ * τ):=by
    convert hwn using 1
    dsimp [S]
    ring
  have hda:zal K s r (V - W)≤ S * d * (δ * τ):=by
    convert hdn using 1
    dsimp [S]
    ring
  have hh:=hm V W hV hW (S * A * (δ * τ)) (S * d * (δ * τ))
    (by positivity) (by positivity) hva hwa hda v w hv hw
  let T:=zfL τ (zfV hF) (h.zet hF) K hKU R q
  have hsm:=(zni τ T V V v w).sub (zni τ T W W v w)
  have hh':=hh.const_smul isOpen_univ.uniqueDiffOn hsm.contDiffOn (δ⁻¹ ^ 2)
  have hcongr:=hh'.congr (fun x _=>show
      zh4 δ τ hF h K hKU R q b v w x -
        zh4 δ τ hF h K hKU R q c v w x=
      δ⁻¹ ^ 2 • (zfx τ T V V v w x - zfx τ T W W v w x) by
    change δ⁻¹ ^ 2 * _ - δ⁻¹ ^ 2 * _=δ⁻¹ ^ 2 * (_ - _)
    ring)
  convert hcongr using 1
  rw [abs_of_nonneg (sq_nonneg δ⁻¹)]
  dsimp [zl5,C,S,r]
  field_simp [hδ.ne',hτ.ne']
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP
lemma Zfx {n:ℕ} (τ:ℝ) (K:Compacts Base)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w p:Base) (hp:p ∉ (K:Set Base)):
    zfx τ T V W v w p=0:=by
  have hV:p ∉ tsupport V:=fun hx=>hp (V.tsupport_subset hx)
  have hTV:p ∉ tsupport (T V):=fun hx=>hp ((T V).tsupport_subset hx)
  have hd:zcv τ (T V) v p=0:=by
    simp only [zcv,zaa,fderiv_of_notMem_tsupport ℝ hTV,
      zero_apply,image_eq_zero_of_notMem_tsupport hTV,smul_zero,add_zero]
  have hl:zfm τ V v p=0:=by
    simp only [zfm,image_eq_zero_of_notMem_tsupport hV,smul_zero]
  simp only [zfx,hd,hl,zav.zca,zero_dotProduct,Complex.zero_re,
    zero_div,sub_self]
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM JP
lemma ZGv {F:RField 4} {U:Set SM.Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts SM.Base)
    (hKU:(K:Set SM.Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (δ τ:ℝ) (q:ℕ) (b:zah (F:=ℝ) K) (v w:SM.Base):
    ContDiff ℝ ∞ (zh4 δ τ hF h K hKU R q b v w):=
  (zni τ (zfL τ (zfV hF) (h.zet hF) K hKU R q)
    (zfP δ τ hF h K hKU b) (zfP δ τ hF h K hKU b) v w).const_smul (δ⁻¹ ^ 2)
end RM
end SR
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def zuv (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) c.zbG:=
  ⟨c.zw1 δ q b,
    contDiff_pi.mpr (fun k=>ZGv c.smoothMap c.zmd
      c.zbG (zgG c.e (zad K) c.supportChart) c.operator δ τ q b
      (zbV k) (zbW k)),
    fun y hy=>by
      ext k
      change δ⁻¹ ^ 2 * SM.zfx τ _ _ _ (zbV k) (zbW k) y=0
      rw [SM.Zfx τ c.zbG _ _ _ _ _ _ hy,mul_zero]⟩
public def zhk (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) (zad K):=
  zqJ c.e c.smoothForward (zad K) c.supportChart (c.zuv δ q b)
lemma zMl (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG)
    (x:SM.Base):
    c.zhk δ q b x=c.e.source.indicator
      (fun x=>zcS c.e x (c.zw1 δ q b (c.e x))) x:=rfl
lemma Zab {δ:ℝ} (hδ:0 < δ)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q m:ℕ) {A N:ℝ}
    (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (m + 1 + (q + 1) * (zat P + 1)) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (m + 1 + (q + 1) * (zat P + 1)) b≤ A):
    SR.WE.WB Set.univ s m
      (zd6 m (c.J m) (c.J (m + 1)) *
        ((τ / s + ε / τ ^ zaK P) * (zl5 (zat P) c.C c.D q m N * A ^ 2)))
      (c.zhk δ q b):=by
  let C:=(τ / s + ε / τ ^ zaK P) * (zl5 (zat P) c.C c.D q m N * A ^ 2)
  have hC:0≤ C:=mul_nonneg
    (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _)))
    (mul_nonneg (zAs (zat P) c.C c.D c.nonnegC q m N) (sq_nonneg A))
  have hv:=Za5 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b hb
  have hfield:SR.WE.WB Set.univ s m C (c.zuv δ q b):=
    WB.pi isOpen_univ.uniqueDiffOn hs hC
      (contDiffOn_pi.mp (c.zuv δ q b).contDiff.contDiffOn)
      (fun k=>hv (zbV k) (zbW k) (zr2 k) (zsT k))
  have hf:=zdL hs hC (c.zuv δ q b) hfield
  have hD:=zero_le_one.trans (c.oneLEJ (m + 1))
  have hcoords:=RM.zvt c.e.open_source c.smoothForward s.coe_nonneg hs1
    hD (c.coordinates (m + 1))
  have ht:=Zee c.e c.smoothForward (zad K) c.supportChart
    hs hs1 (c.oneLEJ m) hD (c.coordinates m) hcoords (c.zuv δ q b)
  have hT:=zjc m (zero_le_one.trans (c.oneLEJ m)) hD
  have hbound:zal (zad K) s m (c.zhk δ q b)≤
      zd6 m (c.J m) (c.J (m + 1)) * C:=
    ht.trans (mul_le_mul_of_nonneg_left hf hT)
  exact (zdl s m (c.zhk δ q b)).mono_const hbound
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
lemma Zac {δ:ℝ} (hδ:0 < δ)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q m:ℕ) {A N d:ℝ}
    (hA:0≤ A) (hN:0≤ N) (hd:0≤ d)
    (hn:WB c.e.target s (m + 1 + (q + 1) * (zat P + 1)) N (zdb c.realMap))
    (b b':zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (m + 1 + (q + 1) * (zat P + 1)) b≤ A)
    (hb':zal c.zbG s (m + 1 + (q + 1) * (zat P + 1)) b'≤ A)
    (hbb':zal c.zbG s (m + 1 + (q + 1) * (zat P + 1)) (b - b')≤ d):
    SR.WE.WB Set.univ s m
      (zd6 m (c.J m) (c.J (m + 1)) *
        (2 * zl5 (zat P) c.C c.D q m N * A *
          (τ / s + ε / τ ^ zaK P) * d))
      (fun x=>c.zhk δ q b x - c.zhk δ q b' x):=by
  let C:=2 * zl5 (zat P) c.C c.D q m N * A *
    (τ / s + ε / τ ^ zaK P) * d
  have hM:=zAs (zat P) c.C c.D c.nonnegC q m N
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hC:0≤ C:=by dsimp only [C]; positivity
  have hv:=Za6 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b b' d hd hb hb' hbb'
  let f:=c.zuv δ q b - c.zuv δ q b'
  have hfield:SR.WE.WB Set.univ s m C f:=
    WB.pi isOpen_univ.uniqueDiffOn hs hC (contDiffOn_pi.mp f.contDiff.contDiffOn)
      (fun k=>hv (zbV k) (zbW k) (zr2 k) (zsT k))
  have hf:=zdL hs hC f hfield
  have hD:=zero_le_one.trans (c.oneLEJ (m + 1))
  have hcoords:=RM.zvt c.e.open_source c.smoothForward s.coe_nonneg hs1
    hD (c.coordinates (m + 1))
  have ht:=Zee c.e c.smoothForward (zad K) c.supportChart
    hs hs1 (c.oneLEJ m) hD (c.coordinates m) hcoords f
  have hT:=zjc m (zero_le_one.trans (c.oneLEJ m)) hD
  have hbound:zal (zad K) s m
      (zqJ c.e c.smoothForward (zad K) c.supportChart f)≤
      zd6 m (c.J m) (c.J (m + 1)) * C:=
    ht.trans (mul_le_mul_of_nonneg_left hf hT)
  have hout:=(zdl s m
    (zqJ c.e c.smoothForward (zad K) c.supportChart f)).mono_const hbound
  dsimp only [f] at hout
  rw [ZNN] at hout
  exact hout
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae
lemma zUi {K:Compacts Base}
    (H:zah (F:=Fin 4→ ℂ) K):
    tsupport (zcM H) ⊆ (zad K:Set SM.Base):=
  (zuV pI K H).tsupport_subset
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def zeI (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) K:=
  ⟨(fun x k=>zfo (P k) δ ε G φ (c.zed δ q b) τ 0 x),
    contDiff_pi.mpr (fun k=>zFd c.openU c.openO (c.smoothP k)
      hG c.smoothPhase c.mapsG K c.supportU (c.zed δ q b) δ ε τ 0),
    fun x hx=>by
      ext k
      exact image_eq_zero_of_notMem_tsupport (fun hz=>hx
        ((c.zed δ q b).tsupport_subset
          (zAt (P k) δ ε G c.smoothPhase
            (c.zed δ q b).contDiff τ 0 hz)))⟩
public def zh0 (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) (zad K):=
  c.zhk δ q b + zuV pI K (c.zeI δ q b)
public def ZCW (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) c.zbG:=
  ⟨c.zLX b,
    contDiff_pi.mpr (fun k=>((b.contDiff.pow 2).mul contDiff_const).mul contDiff_const),
    fun x hx=>by
      ext k
      change b x ^ 2 * _ * _=0
      have hb:b x=(0:ℝ):=b.zero_on_compl hx
      simp only [hb,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]⟩
public def zqo (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) (zad K):=
  zqJ c.e c.smoothForward (zad K) c.supportChart (c.ZCW b)
lemma ZFj {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) (x:SM.Base):
    zcz τ (zaB φ) (zcM (c.zed δ q b)) x=
      δ ^ 2 • (c.zqo b x + c.zhk δ q b x):=by
  by_cases hx:x∈ c.e.source
  · rw [c.ZHw hδ hτ q b hx]
    simp only [zqo,zBk,zMl,Set.indicator_of_mem hx]
    rfl
  · have hn:x ∉ tsupport (zcM (c.zed δ q b)):=
      fun hs=>hx (c.supportChart (zUi (c.zed δ q b) hs))
    have hz:=RM.Zcj (φ:=zaB φ) (ψ:=zaB φ)
      Filter.EventuallyEq.rfl (notMem_tsupport_iff_eventuallyEq.mp hn) τ
    rw [hz]
    change zcz τ (zaB φ) (fun _=>(0:SM.Ambient 4)) x=_
    rw [RM.zFx]
    simp only [zqo,zBk,zMl,
      Set.indicator_of_notMem hx,zero_add,smul_zero]
lemma Zn8 {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) (x:SM.Base):
    zcz τ (zaB φ) (zcM (c.zed δ q b)) x +
      (fun k=>zeK (P k) ε G φ (c.zed δ q b) τ 0
        (pI.symm x))=
      δ ^ 2 • (c.zqo b x + c.zh0 δ q b x):=by
  rw [c.ZFj hδ hτ q b x]
  funext k
  change δ ^ 2 * (_ + _) + _=δ ^ 2 * (_ + (_ +
    zfo (P k) δ ε G φ (c.zed δ q b) τ 0 (pI.symm x)))
  unfold zfo
  field_simp [hδ]
  ring
end zau
end Perturbation
end JP
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbx
open SR.WE
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zXh {r0 r1:ℝ} (hgap:r0 < r1) {L:ℕ}
    {B K:ℕ→ ℝ→ ℝ}
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (n:ℕ):
    ∃ η0:ℝ,0 < η0∧η0≤ 1∧
      ∀ (U:Set E),UniqueDiffOn ℝ U→ ∀ s:ℝ,0≤ s→ ∀ reference H:E→ F,
      ContDiffOn ℝ ∞ H U→ (∀ p∈ U,‖H p - reference p‖ ≤ r0)→
      (∀ m,WB U s m (C m) H)→
      ∀ (T:ℝ→ (E→ F)→ E→ F),zdd U s reference r1 L T B K→
      ∀ η,0 < η→ η≤ η0→
      ∀ j≤ n,ContDiffOn ℝ ∞ (trial H T η j) U∧
        zaW U reference r1 (trial H T η j)∧
        (∀ m,WB U s m (zdy L C B j m) (trial H T η j))∧
        (∀ m,WB U s m (zdR L C B K j m * η ^ (j + 1))
          (trial H T η j + T η (trial H T η j) - H)):=by
  obtain ⟨D,hD,hbD⟩:=zXj (fun j=>B 0 (zdy L C B j L)) n
  let η0:=min 1 ((r1 - r0) / (2 * D))
  have hη0:0 < η0:=lt_min (by norm_num) (div_pos (sub_pos.mpr hgap) (by linarith))
  refine ⟨η0,hη0,min_le_left _ _,?_⟩
  intro U hU s hs reference H hH hH0 hbH T hT η hη hsmall
  have hη1:η≤ 1:=hsmall.trans (min_le_left _ _)
  have hηD:r0 + η * D < r1:=by
    have hh:η≤ (r1 - r0) / (2 * D):=hsmall.trans (min_le_right _ _)
    have hh':=(le_div_iff₀ (by linarith:0 < 2 * D)).mp hh
    nlinarith
  have hstates: ∀ j≤ n + 1,
      ContDiffOn ℝ ∞ (trial H T η j) U∧zaW U reference r1 (trial H T η j)∧
      ∀ m,WB U s m (zdy L C B j m) (trial H T η j):=by
    intro j
    induction j with
    | zero=>
      intro hj
      exact ⟨hH,fun p hp=>(hH0 p hp).trans_lt hgap,hbH⟩
    | succ j ih=>
      intro hj
      obtain ⟨hjS,hjBall,hjB⟩:=ih (by omega)
      have hTS:=hT.smooth η hη hη1 _ hjS hjBall
      have hVal (m:ℕ):=hT.value η hη hη1 m (zdy L C B j (m + L))
        (trial H T η j) (znk hC hT.B_pos _ _) hjS hjBall (hjB (m + L))
      refine ⟨hH.sub hTS,?_,?_⟩
      · intro p hp
        calc
          ‖trial H T η (j + 1) p - reference p‖ =
              ‖(H p - reference p) - T η (trial H T η j) p‖ :=by
            congr 1
            dsimp [trial]
            abel
          _≤ ‖H p - reference p‖ + ‖T η (trial H T η j) p‖ :=norm_sub_le _ _
          _≤ r0 + η * D:=by
            apply add_le_add (hH0 p hp)
            exact ((hVal 0).norm_le hp).trans (mul_le_mul_of_nonneg_left (by simpa using hbD j (by omega)) hη.le)
          _ < r1:=hηD
      · intro m
        have hh:=(hbH m).sub hU hs hH hTS (hVal m)
        apply hh.mono_const
        dsimp only [zdy]
        have hp:0≤ B m (zdy L C B j (m + L)):=
          le_trans zero_le_one (hT.B_pos m _ (znk hC hT.B_pos j (m + L)))
        nlinarith
  have hdiff: ∀ j≤ n,∀ m,
      WB U s m (zdR L C B K j m * η ^ (j + 1))
        (trial H T η (j + 1) - trial H T η j):=by
    intro j
    induction j with
    | zero=>
      intro hj m
      have hBall:zaW U reference r1 H:=fun p hp=>(hH0 p hp).trans_lt hgap
      have hTS:=hT.smooth η hη hη1 H hH hBall
      have hh:=(hT.value η hη hη1 m (C (m + L)) H (hC _) hH hBall (hbH _)).neg hU hTS
      have he:trial H T η (0 + 1) - trial H T η 0= -(T η H):=by
        funext p; simp only [trial,Pi.sub_apply,Pi.neg_apply]; abel
      rw [he]
      have hh':WB U s m (η * B m (C (m + L))) (-(T η H)):=
        hh.congr (by intro p hp; rfl)
      convert hh' using 1
      try rfl
      dsimp only [zdR]
      simp only [Nat.zero_add,pow_one]
      ring
    | succ j ih=>
      intro hj m
      obtain ⟨hf,hfBall,hbf⟩:=hstates (j + 1) (by omega)
      obtain ⟨hg,hgBall,hbg⟩:=hstates j (by omega)
      let C':=max (zdy L C B (j + 1) (m + L)) (zdy L C B j (m + L))
      have hC':1≤ C':=(znk hC hT.B_pos _ _).trans (le_max_left _ _)
      have hD':0≤ zdR L C B K j (m + L) * η ^ (j + 1):=
        mul_nonneg (zzr hC hT.B_pos hT.K_pos _ _) (pow_nonneg hη.le _)
      have hh:=hT.difference η hη hη1 m C' _ _ _ hC' hD' hf hg hfBall hgBall
        ((hbf (m + L)).mono_const (le_max_left _ _))
        ((hbg (m + L)).mono_const (le_max_right _ _)) (ih (by omega) (m + L))
      have hTF:=hT.smooth η hη hη1 _ hf hfBall
      have hTG:=hT.smooth η hη hη1 _ hg hgBall
      have hn:=hh.neg hU (hTF.sub hTG)
      rw [show j + 1 + 1=j + 2 by omega,zP3]
      have hn':WB U s m
          (K m C' * η * (zdR L C B K j (m + L) * η ^ (j + 1)))
          (-(T η (trial H T η (j + 1)) - T η (trial H T η j))):=
        hn.congr (fun _ _=>rfl)
      convert hn' using 1
      dsimp only [zdR,C']
      rw [pow_succ]
      ring
  intro j hj
  obtain ⟨hjS,hjBall,hjB⟩:=hstates j (by omega)
  refine ⟨hjS,hjBall,hjB,?_⟩
  intro m
  rw [zP4]
  have hnext:=(hstates (j + 1) (by omega)).1
  exact (hdiff j hj m).neg hU (hnext.sub hjS)
end zbx
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbx
open WE
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def zee (η:ℝ) (A:(E→ F)→ E→ F) (θ:ℝ) (f:E→ F):E→ F:=
  (θ / η) • A f
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma zlw {η:ℝ} (hη:η≠ 0) (A:(E→ F)→ E→ F):
    zee η A η=A:=by
  funext f
  simp only [zee,div_self hη,one_smul]
lemma zxz {U:Set E} (hU:UniqueDiffOn ℝ U) {s:ℝ}
    {reference:E→ F} {r η:ℝ} {L:ℕ} (hη:0 < η)
    (A:(E→ F)→ E→ F) (B K:ℕ→ ℝ→ ℝ)
    (hB: ∀ m C,1≤ C→ 1≤ B m C) (hK: ∀ m C,1≤ C→ 1≤ K m C)
    (hsm: ∀ f,ContDiffOn ℝ ∞ f U→ zaW U reference r f→ ContDiffOn ℝ ∞ (A f) U)
    (hv: ∀ m C f,1≤ C→ ContDiffOn ℝ ∞ f U→ zaW U reference r f→
      WB U s (m + L) C f→ WB U s m (η * B m C) (A f))
    (hd: ∀ m C D f g,1≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ f U→ ContDiffOn ℝ ∞ g U→
      zaW U reference r f→ zaW U reference r g→
      WB U s (m + L) C f→ WB U s (m + L) C g→
      WB U s (m + L) D (f - g)→
      WB U s m (K m C * η * D) (A f - A g)):
    zdd U s reference r L (zee η A) B K:=by
  refine ⟨hB,hK,?_,?_,?_⟩
  · intro θ _ _ f hf hb
    exact (hsm f hf hb).const_smul (θ / η)
  · intro θ hθ _ m C f hC hf hb hbf
    have hh:=(hv m C f hC hf hb hbf).const_smul hU (hsm f hf hb) (θ / η)
    change WB U s m _ (zee η A θ f) at hh
    convert hh using 1
    rw [abs_of_pos (div_pos hθ hη)]
    field_simp
  · intro θ hθ _ m C D f g hC hD hf hg hb hc hbf hbg hbd
    have hh:=(hd m C D f g hC hD hf hg hb hc hbf hbg hbd).const_smul hU
      ((hsm f hf hb).sub (hsm g hg hc)) (θ / η)
    have he:(θ / η) • (A f - A g)=zee η A θ f - zee η A θ g:=
      smul_sub _ _ _
    change WB U s m _ ((θ / η) • (A f - A g)) at hh
    rw [he] at hh
    convert hh using 1
    rw [abs_of_pos (div_pos hθ hη)]
    field_simp
public def zfc (H:E→ F) (A:(E→ F)→ E→ F) (j:ℕ):E→ F:=
  trial H (fun _=>A) 1 j
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma znt {η:ℝ} (hη:η≠ 0)
    (H:E→ F) (A:(E→ F)→ E→ F) (j:ℕ):
    trial H (zee η A) η j=zfc H A j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change H - zee η A η (trial H (zee η A) η j)=
      H - A (zfc H A j)
    rw [zlw hη,ih]
end zbx
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zbM c r ρ R reference)
public def mean (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):SM.Base→ Tensor:=
  c.zh0 δ q (d.amplitude hρ A)
public def leading (hρ:0 < ρ) (A:SM.Base→ Tensor):SM.Base→ Tensor:=
  c.zqo (d.amplitude hρ A)
lemma ZYk (hρ:0 < ρ) {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (A:SM.Base→ Tensor) (x:SM.Base):
    zcz τ (zaB φ) (zcM (d.zcj hρ δ q A)) x +
      (fun k=>zeK (P k) ε G φ (d.zcj hρ δ q A) τ 0
        (pI.symm x))=
      δ ^ 2 • (d.leading hρ A x + d.mean hρ δ q A x):=
  c.Zn8 hδ hτ q (d.amplitude hρ A) x
end zbM
end Perturbation
end JP
end SR
end
section
open TopologicalSpace Set
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Manifold Bundle zae WE
open JP JP.Perturbation
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zch (i:A.centers)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e.symm e.target)
    (hK:(zad (A.zan i):Set SM.Base) ⊆ e.source)
    (w:ℝ) {x:SM.Base} (hx:x∈ e.source):
    A.zNm i e he hK w (e x)=A.zaY i x / w:=by
  change w⁻¹ * zla e he (zad (A.zan i)) hK
    (A.zer i) (e x)=_
  rw [zIG e he _ hK _ hx,A.ZgN]
  exact (div_eq_inv_mul _ _).symm
lemma ZcE (i:A.centers)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (hK:(zad (A.zan i):Set SM.Base) ⊆ e.source):
    tsupport (A.zaY i) ⊆ e.source:=by
  have hh:=(A.zer i).tsupport_subset
  have hsub:tsupport (A.zaY i) ⊆ (zad (A.zan i):Set SM.Base):=hh
  exact hsub.trans hK
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
local instance (p:M):NormedAddCommGroup (TangentSpace pM p):=
  inferInstanceAs (NormedAddCommGroup Plane)
local instance (p:M):NormedSpace ℝ (TangentSpace pM p):=
  inferInstanceAs (NormedSpace ℝ Plane)
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma zzT (F:M→ Space) (p:M) (v w:TangentSpace pM p):
    zaA F p v w=zaA F p w v:=by
  change inner ℝ (zbB F p v) (zbB F p w)=
    inner ℝ (zbB F p w) (zbB F p v)
  exact real_inner_comm _ _
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zKJ (f:A.centers→ SM.Base→ RM.RVec 4):
    sC.symm ∘ A.zff f=
      A.zff (fun i=>sC.symm ∘ f i):=by
  funext p
  simp only [zff,Function.comp_apply,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp:p∈ (chart (i:M)).source
  · simp only [restore,indicator_of_mem hp,Function.comp_apply,map_smul]
  · simp only [restore,indicator_of_notMem hp,map_zero]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
lemma Zvi (F U:SM.Base→ Space)
    {y:SM.Base} (hF:DifferentiableAt ℝ F y) (hU:DifferentiableAt ℝ U y)
    (v w:SM.Base):
    zae.evaluate (RM.zbA (sC ∘ F) (sC ∘ U) y) v w=
      inner ℝ (fderiv ℝ F y v) (fderiv ℝ U y w) +
        inner ℝ (fderiv ℝ U y v) (fderiv ℝ F y w):=by
  rw [RM.zWk]
  simp only [RM.zgR,SM.zaa]
  rw [(sC.hasFDerivAt.comp y hF.hasFDerivAt).fderiv,
    (sC.hasFDerivAt.comp y hU.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change sC (fderiv ℝ F y v) ⬝ᵥ sC (fderiv ℝ U y w) +
    sC (fderiv ℝ F y w) ⬝ᵥ sC (fderiv ℝ U y v)=_
  rw [zeQ,zeQ]
  congr 1
  exact real_inner_comm _ _
namespace FS
open JP JP.Perturbation
local instance XCR:NormedAddCommGroup TF:=inferInstance
local instance XCS:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCP: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZeN (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (f:SM.Base→ Space)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zbN F (restore (i:M) (A.outer i) (f ∘ pI))=
      A.zaL A.zap i (fun y=>zaU
        (RM.zbA (sC ∘ A.zab i F)
          (sC ∘ f) (pI y))):=by
  funext p
  ext v w
  by_cases hp:p∈ (chart (i:M)).source
  · rw [zLZ,A.zoq i _ hp,zlY]
    have hd:=A.zFH i hp
    have hv:=congrArg (fun L=>L v) hd
    have hw:=congrArg (fun L=>L w) hd
    change pI (zbB (chart (i:M)) p v)=_ at hv
    change pI (zbB (chart (i:M)) p w)=_ at hw
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    change pI.toContinuousLinearEquiv.toContinuousLinearMap
      (zbB (chart (i:M)) p v)=_ at hv
    change pI.toContinuousLinearEquiv.toContinuousLinearMap
      (zbB (chart (i:M)) p w)=_ at hw
    rw [Zvi _ _
      ((A.zbl i hF).differentiable (by simp) _) (hf.differentiable (by simp) _)]
    have hu:=A.ZeK i f hsp hp (hf.differentiable (by simp) _)
    change zbB (restore (i:M) (A.outer i) (f ∘ pI)) p=
      (fderiv ℝ f (pI (chart (i:M) p))).comp
        (pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (zbB (chart (i:M)) p)) at hu
    unfold zg3
    rw [hu]
    by_cases hs:p∈ tsupport (A.weight i)
    · rw [A.zB3 i hF hs,A.outer_one i p hs,one_mul]
      simp only [ContinuousLinearMap.comp_apply,hv,hw]
      rfl
    · have hn:pI (chart (i:M) p) ∉ tsupport f:=by
        intro hh
        exact hs (A.zw0 i hp (hsp hh))
      rw [fderiv_of_notMem_tsupport ℝ hn]
      simp only [ContinuousLinearMap.zero_comp,zero_apply,inner_zero_left,inner_zero_right,add_zero,mul_zero]
  · have hs:p ∉ tsupport (A.weight i):=fun h=>hp (A.weight_support i h)
    have hu:=zGY
      (restore (i:M) (A.outer i) (f ∘ pI))
      (fun h=>hs (A.zqN i f hsp h))
    have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp only [zLZ,zg3,hu,zero_apply,inner_zero_left,
      inner_zero_right,add_zero,zaL,ho,zero_smul]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZW9 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (f:A.centers→ SM.Base→ Space) (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (hsp: ∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base)):
    zbN F (A.zff f)=
      A.zba (fun i=>RM.zbA
        (sC ∘ A.zab i F) (sC ∘ f i)):=by
  unfold zff
  rw [zZD F
    (fun i:A.centers=>restore (i:M) (A.outer i) (f i ∘ pI))
    (fun i=>ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
      ((hf i).comp pI.contDiff))]
  funext p
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.ZeN i hF (f i) (hf i) (hsp i)) p
lemma zD4 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (f:A.centers→ SM.Base→ RM.RVec 4) (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (hsp: ∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base)):
    zbN F (sC.symm ∘ A.zff f)=
      A.zba (fun i=>RM.zbA
        (sC ∘ A.zab i F) (f i)):=by
  rw [A.zKJ]
  have hh:=A.ZW9 hF (fun i=>sC.symm ∘ f i)
    (fun i=>sC.symm.contDiff.comp (hf i))
    (fun i=>(tsupport_comp_subset (g:=sC.symm) (map_zero _) (f i)).trans (hsp i))
  have he (i:A.centers):sC ∘ (sC.symm ∘ f i)=f i:=by
    funext x
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  simpa only [he] using hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE RM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zb2 (i:A.centers)
    {T:SM.Base→ SM.Base} (hT:ContDiff ℝ ∞ T)
    (K:Compacts SM.Base) {U:Set SM.Base}
    (hU:IsOpen U) (hUK:U ⊆ K) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (F:M→ Space) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM sM ∞ F→
      A.za1 2 m s C F→
      WE.WB U s m (D*C)
        (zbY ((sC ∘ A.zab i F) ∘ T)):=by
  obtain ⟨B,hB,hb⟩:=A.zpx (V:=Space) i 2 m
  obtain ⟨E,hE,he⟩:=zJg hT K hU hUK m
  let L:ℝ:=‖sC.toContinuousLinearMap‖*B
  let D:ℝ:=1+E*L
  have hL:0≤ L:=mul_nonneg (norm_nonneg _) hB
  have hD:1≤ D:=le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hE) hL)
  refine ⟨D,hD,?_⟩
  intro F s C hs hs1 hC hF hp
  have hlocal:=A.zbl i hF
  have hprefix (j:ℕ) (hj:j≤ m+2):
      WE.WB univ 1 j (L*C/s^(j-2))
        (sC ∘ A.zab i F):=by
    have hh:=(hb F s C hs hs1 hC hF hp j (by omega)).linear
      uniqueDiffOn_univ zero_le_one hlocal.contDiffOn sC.toContinuousLinearMap
    simpa only [L,mul_div_assoc,mul_assoc,ContinuousLinearEquiv.coe_coe] using hh
  have hh:=he (sC ∘ A.zab i F)
    (sC.contDiff.comp hlocal) s (L*C) hs hs1 (mul_nonneg hL hC) hprefix
  apply hh.mono_const
  calc
    E*(L*C)=(E*L)*C:=(mul_assoc _ _ _).symm
    _≤ D*C:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hC
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE RM
lemma ZVJ {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (C D J:ℕ→ ℝ) (hC: ∀ m,0≤ C m) (hJ: ∀ m,1≤ J m)
    (k:Fin 3) (q m:ℕ) (B F A N:ℝ) (hB:1≤ B) (hF:0≤ F)
    (hA:0≤ A) (hN:0≤ N):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G)
      (φ:Base→ ℝ) (K:Compacts Base) (ε τ:ℝ) (s:ℝ≥0)
      (c:zau P ε G hG φ K τ s),
      c.U=U→ c.C=C→ c.D=D→ c.J=J→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      τ / s + ε / τ ^ zaK P≤ 1→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order (P k)) B (lowJet G)→
      (∀ v,WB U s (m + order (P k)) F
        (fun x=>fderiv ℝ φ x (cvV v)))→
      WB c.e.target s
        (m + order (P k) + (q + 1) * (zat P + 1)) N (zdb c.realMap)→
      ∀ δ:ℝ,0 < δ→ ∀ (b d:zah (F:=ℝ) c.zbG) (z:ℝ),
      0≤ z→
      zal c.zbG s
        (m + order (P k) + (q + 1) * (zat P + 1)) b≤ A→
      zal c.zbG s
        (m + order (P k) + (q + 1) * (zat P + 1)) d≤ A→
      zal c.zbG s
        (m + order (P k) + (q + 1) * (zat P + 1)) (b - d)≤ A * z→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ zaK P) * E)
        (zfo (P k) δ ε G φ (c.zed δ q b) τ 0)∧
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ zaK P) * (2 * E) * z)
        (fun x=>zfo (P k) δ ε G φ (c.zed δ q b) τ 0 x -
          zfo (P k) δ ε G φ (c.zed δ q d) τ 0 x):=by
  obtain ⟨E₀,hE₀,he⟩:=zMI hU hO hQ hQO
    (P k) (hP k) m B F hB hF
  let r:=m + order (P k)
  let S:=(r.factorial:ℝ) * J r ^ r * zi1 (zat P) C D q r N
  have hS:0≤ S:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (zero_le_one.trans (hJ r)) _))
    (zwi (zat P) C D hC q r hN)
  refine ⟨E₀ * (S * A) ^ 2,mul_nonneg hE₀ (sq_nonneg _),?_⟩
  intro G hG φ K ε τ s c hUeq hCeq hDeq hJeq hτ hs hτs hs1 hε hε1 hsmall hGQ hGb hφb hn
    δ hδ b d z hz hb hd hbd
  have hzb:zal K s r (c.zed δ q b)≤ S * A * (δ * τ):=by
    simpa only [S,hCeq,hDeq,hJeq] using
      c.zsz hδ.le hτ hs hτs hs1 hε hsmall q r hA hN hn b hb
  have hzd:zal K s r (c.zed δ q d)≤ S * A * (δ * τ):=by
    simpa only [S,hCeq,hDeq,hJeq] using
      c.zsz hδ.le hτ hs hτs hs1 hε hsmall q r hA hN hn d hd
  have hdiff:zal K s r
      (c.zed δ q b - c.zed δ q d)≤ S * (A * z) * (δ * τ):=by
    simpa only [S,hCeq,hDeq,hJeq,c.Zbq] using
      c.zsz hδ.le hτ hs hτs hs1 hε hsmall q r
        (mul_nonneg hA hz) hN hn (b - d) hbd
  have hp:loss (P k)≤ zaK P:=
    Finset.le_sup (f:=fun i=>loss (P i)) (Finset.mem_univ k)
  have hh:=he G φ hG c.smoothPhase K (c.zed δ q b) (c.zed δ q d)
    s δ τ ε (S * A) (S * (A * z)) (zaK P) hδ hτ hs hτs hs1 hε hε1
    (mul_nonneg hS hA) (mul_nonneg hS (mul_nonneg hA hz)) hp hGQ hGb hφb hzb hzd hdiff 0 (by simp)
  rw [← hUeq] at hh
  constructor
  · convert zMK c.openU c.smoothPhase K c.supportU
      (c.zed δ q b) δ ε τ 0 (by positivity) hh.1 using 1
    ring
  · convert zMJ c.openU c.smoothPhase K c.supportU
      (c.zed δ q b) (c.zed δ q d) δ ε τ 0 (by positivity) hh.2 using 1
    ring
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM WE
lemma ZVH {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (C D J:ℕ→ ℝ) (hC: ∀ m,0≤ C m) (hJ: ∀ m,1≤ J m)
    (q m:ℕ) (B F A N:ℝ) (hB:1≤ B) (hF:0≤ F) (hA:0≤ A) (hN:0≤ N):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G)
      (φ:Base→ ℝ) (K:Compacts Base) (ε τ:ℝ) (s:ℝ≥0)
      (c:zau P ε G hG φ K τ s),
      c.U=U→ c.C=C→ c.D=D→ c.J=J→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      τ / s + ε / τ ^ zaK P≤ 1→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + zat P) B (lowJet G)→
      (∀ v,WB U s (m + zat P) F
        (fun x=>fderiv ℝ φ x (cvV v)))→
      WB c.e.target s
        (m + zat P + 1 + (q + 1) * (zat P + 1)) N (zdb c.realMap)→
      ∀ δ:ℝ,0 < δ→ ∀ (b d:zah (F:=ℝ) c.zbG) (z:ℝ),
      0≤ z→
      zal c.zbG s
        (m + zat P + 1 + (q + 1) * (zat P + 1)) b≤ A→
      zal c.zbG s
        (m + zat P + 1 + (q + 1) * (zat P + 1)) d≤ A→
      zal c.zbG s
        (m + zat P + 1 + (q + 1) * (zat P + 1)) (b - d)≤ A * z→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ zaK P) * E)
        (c.zh0 δ q b)∧
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ zaK P) * (2 * E) * z)
        (fun x=>c.zh0 δ q b x - c.zh0 δ q d x):=by
  have ho (k:Fin 3):order (P k)≤ zat P:=
    Finset.le_sup (f:=fun i=>order (P i)) (Finset.mem_univ k)
  have hi (k:Fin 3):m + order (P k) + (q + 1) * (zat P + 1)≤
      m + zat P + 1 + (q + 1) * (zat P + 1):=by have:=ho k; omega
  have hm:m + 1 + (q + 1) * (zat P + 1)≤
      m + zat P + 1 + (q + 1) * (zat P + 1):=by omega
  have hex (k:Fin 3):=ZVJ hU hO hQ hQO
    P hP C D J hC hJ k q m B F A N hB hF hA hN
  choose E hE he using hex
  let T:=zd6 m (J m) (J (m + 1))
  let M:=zl5 (zat P) C D q m N
  have hT:0≤ T:=zjc m (zero_le_one.trans (hJ m))
    (zero_le_one.trans (hJ (m + 1)))
  have hM:0≤ M:=zAs (zat P) C D hC q m N
  have hsum:0≤ ∑ k,E k:=Finset.sum_nonneg (fun k _=>hE k)
  refine ⟨T * M * A ^ 2 + ∑ k,E k,by positivity,?_⟩
  intro G hG φ K ε τ s c hUeq hCeq hDeq hJeq hτ hs hτs hs1 hε hε1 hsmall hGQ hGb hφb hn
    δ hδ b d z hz hb hd hbd
  let η:=τ / s + ε / τ ^ zaK P
  have hη:0≤ η:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hp (k:Fin 3):=he k G hG φ K ε τ s c hUeq hCeq hDeq hJeq
    hτ hs hτs hs1 hε hε1 hsmall hGQ (hGb.zaH (Nat.add_le_add_left (ho k) m))
    (fun v=>(hφb v).zaH (Nat.add_le_add_left (ho k) m)) (hn.zaH (hi k))
    δ hδ b d z hz
    ((zfq s (hi k) b).trans hb)
    ((zfq s (hi k) d).trans hd)
    ((zfq s (hi k) (b - d)).trans hbd)
  have hle (k:Fin 3):E k≤ ∑ j,E j:=
    Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ k)
  have hpv:SR.WE.WB Set.univ s m (η * ∑ k,E k) (c.zeI δ q b):=
    WB.pi isOpen_univ.uniqueDiffOn hs (mul_nonneg hη hsum)
      (contDiffOn_pi.mp (c.zeI δ q b).contDiff.contDiffOn)
      (fun k=>(hp k).1.mono_const (mul_le_mul_of_nonneg_left (hle k) hη))
  have hpd:SR.WE.WB Set.univ s m (η * (2 * ∑ k,E k) * z)
      ((c.zeI δ q b) - (c.zeI δ q d)):=by
    apply WB.pi isOpen_univ.uniqueDiffOn hs (by positivity)
      (contDiffOn_pi.mp ((c.zeI δ q b).contDiff.sub
        (c.zeI δ q d).contDiff).contDiffOn)
    intro k
    exact (hp k).2.mono_const (by gcongr; exact hle k)
  have hpvc:=zeF pI.symm
    (c.zeI δ q b).contDiff hpv
  have hpdc:=zeF pI.symm
    ((c.zeI δ q b).contDiff.sub (c.zeI δ q d).contDiff) hpd
  have hmv:=c.Zab hδ hτ hs hτs hs1 hε hsmall q m hA hN (hn.zaH hm)
    b ((zfq s hm b).trans hb)
  have hmd:=c.Zac hδ hτ hs hτs hs1 hε hsmall q m hA hN
    (mul_nonneg hA hz) (hn.zaH hm) b d
    ((zfq s hm b).trans hb)
    ((zfq s hm d).trans hd)
    ((zfq s hm (b - d)).trans hbd)
  simp only [hCeq,hDeq,hJeq] at hmv hmd
  constructor
  · have hh:=hmv.add isOpen_univ.uniqueDiffOn s.coe_nonneg
      (c.zhk δ q b).contDiff.contDiffOn
      ((c.zeI δ q b).contDiff.comp pI.symm.contDiff).contDiffOn hpvc
    convert hh using 1 <;> first | rfl | (dsimp only [T,M,η]; ring)
  · have hh:=hmd.add isOpen_univ.uniqueDiffOn s.coe_nonneg
      ((c.zhk δ q b).contDiff.sub (c.zhk δ q d).contDiff).contDiffOn
      (((c.zeI δ q b).contDiff.sub (c.zeI δ q d).contDiff).comp
        pI.symm.contDiff).contDiffOn hpdc
    apply (hh.congr (fun x _=>show
      c.zh0 δ q b x - c.zh0 δ q d x=_ by
        change (c.zhk δ q b x + c.zeI δ q b (pI.symm x)) -
          (c.zhk δ q d x + c.zeI δ q d (pI.symm x))=
          (c.zhk δ q b x - c.zhk δ q d x) +
          (c.zeI δ q b (pI.symm x) -
            c.zeI δ q d (pI.symm x))
        abel)).mono_const
    apply le_of_eq
    dsimp only [T,M,η]
    ring
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
lemma ZVK {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:zc7 P) {ρ R:ℝ} (hρ:0 < ρ) (q m:ℕ) (C:ℝ):
    let L:=zat P + 1 + (q + 1) * (zat P + 1)
    ∃ β κ:ℝ,1≤ β∧1≤ κ∧ ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:Base→ ℝ} {K:Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c:zau P ε G hG φ K τ s}
      {r:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),p.Fits d→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      τ / s + ε / τ ^ zaK P≤ 1→
      ∀ δ:ℝ,0 < δ→ ∀ (A B:SM.Base→ Tensor) (D:ℝ),0≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ A c.e.source→ ContDiffOn ℝ ∞ B c.e.source→
      zaW c.e.source reference r A→ zaW c.e.source reference r B→
      WB c.e.source s (m + L) C A→ WB c.e.source s (m + L) C B→
      WB c.e.source s (m + L) D (A - B)→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ zaK P) * β) (d.mean hρ δ q A)∧
      SR.WE.WB Set.univ s m (κ * (τ / s + ε / τ ^ zaK P) * D)
        (d.mean hρ δ q A - d.mean hρ δ q B):=by
  let j:=m + zat P + 1 + (q + 1) * (zat P + 1)
  let I:=2 ^ j * p.forms j * (j.factorial:ℝ) * p.inv j ^ j
  have hI:0≤ I:=by
    have:=p.oneLEForms j
    have:=p.oneLEInv j
    dsimp [I]
    positivity
  obtain ⟨A₀,hA₀,ha⟩:=zP8 (R:=R) p.openV hρ j C
    (p.inv j) (p.forms j) (p.psi j) (p.oneLEInv j) (p.oneLEForms j) (p.oneLEPsi j)
  have hA0:0≤ A₀:=zero_le_one.trans hA₀
  obtain ⟨E,hE,he⟩:=ZVH p.openU p.openO p.compact p.subsetDomain
    P p.smoothP p.C p.D p.J p.nonnegC p.oneLEJ q m (p.B m) (p.F m) A₀ (p.normal j)
    (p.oneLEB m) (p.nonnegF m) hA0 (zero_le_one.trans (p.oneLENormal j))
  refine ⟨max 1 E,max 1 (2 * E * I),le_max_left _ _,le_max_left _ _,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ A B D hC hD hA hB
    hballA hballB hbA hbB hbD
  have hj:m + (zat P + 1 + (q + 1) * (zat P + 1))=j:=by dsimp [j]; omega
  rw [hj] at hbA hbB hbD
  have hi:d.budgets.inv j=p.inv j:=congrFun hd.inverse j
  have hq:d.budgets.forms j=p.forms j:=congrFun hd.forms j
  have hp:d.budgets.psi j=p.psi j:=congrFun hd.cutoff j
  obtain ⟨hu,hv,hbd⟩:=ha c d.cutoff d.form d.localBounds d.budgets hd.target hi hq hp hs hs1
    A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hmaps:Set.MapsTo (lowJet G) p.U p.Q:=by
    simpa only [hd.domain,hd.range] using d.mapsJets
  have hgb:WB p.U s (m + zat P) (p.B m) (lowJet G):=by
    simpa only [hd.domain,hd.jets] using d.jetsBound m
  have hfb: ∀ v,WB p.U s (m + zat P) (p.F m)
      (fun x=>fderiv ℝ φ x (cvV v)):=by
    intro v
    simpa only [hd.domain,hd.phase] using d.phaseBound m v
  have hn:WB c.e.target s j (p.normal j) (zdb c.realMap):=by
    simpa only [hd.normal] using d.budgets.normal_bound j
  have hdiff:zal c.zbG s j
      (d.amplitude hρ A - d.amplitude hρ B)≤ A₀ * (I * D):=by
    simpa only [zbM.amplitude,I,mul_assoc] using hbd
  have hh:=he G hG φ K ε τ s c hd.domain hd.coefficients hd.perturbation hd.coordinates
    hτ hs hτs hs1 hε hε1 hsmall hmaps hgb hfb hn δ hδ (d.amplitude hρ A) (d.amplitude hρ B)
    (I * D) (mul_nonneg hI hD) hu hv hdiff
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  constructor
  · exact hh.1.mono_const (mul_le_mul_of_nonneg_left (le_max_right _ _) hη)
  · apply hh.2.mono_const
    calc
      _=(2 * E * I) * (τ / s + ε / τ ^ zaK P) * D:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη) hD
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
lemma ZVI {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:zc7 P) {ρ R:ℝ} (hρ:0 < ρ) (q:ℕ):
    let L:=zat P + 1 + (q + 1) * (zat P + 1)
    ∃ β κ:ℕ→ ℝ→ ℝ,∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:Base→ ℝ} {K:Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c:zau P ε G hG φ K τ s}
      {r:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),p.Fits d→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0 < δ→
      zdd Set.univ s reference r L
        (zee (τ / s + ε / τ ^ zaK P) (d.mean hρ δ q)) β κ:=by
  have hex (m:ℕ) (C:ℝ):=ZVK (R:=R) p hρ q m C
  choose β κ hβ hκ he using hex
  refine ⟨β,κ,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  have hη:0 < τ / s + ε / τ ^ zaK P:=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  apply zxz isOpen_univ.uniqueDiffOn hη _ β κ
    (fun m C _=>hβ m C) (fun m C _=>hκ m C)
  · intro A _ _
    exact (c.zh0 δ q (d.amplitude hρ A)).contDiff.contDiffOn
  · intro m C A hC hA hball hb
    have hz:WB c.e.source s
        (m + (zat P + 1 + (q + 1) * (zat P + 1))) 0 (A - A):=by
      apply (zdF c.e.source s _ (F:=Tensor)).congr
      intro x _
      exact sub_self (A x)
    exact (he m C d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ A A 0
      (zero_le_one.trans hC) le_rfl
      (hA.mono (Set.subset_univ _)) (hA.mono (Set.subset_univ _))
      (fun x _=>hball x (Set.mem_univ x)) (fun x _=>hball x (Set.mem_univ x))
      (hb.zcr c.e.open_source) (hb.zcr c.e.open_source) hz).1
  · intro m C D A B hC hD hA hB hballA hballB hbA hbB hbD
    exact (he m C d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ A B D
      (zero_le_one.trans hC) hD (hA.mono (Set.subset_univ _)) (hB.mono (Set.subset_univ _))
      (fun x _=>hballA x (Set.mem_univ x)) (fun x _=>hballB x (Set.mem_univ x))
      (hbA.zcr c.e.open_source) (hbB.zcr c.e.open_source)
      (hbD.zcr c.e.open_source)).2
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace zbx
open WE
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zdd.ZFv {U:Set E} {s:ℝ} {reference:E→ F} {r:ℝ}
    {L L':ℕ} {T:ℝ→ (E→ F)→ E→ F} {B K:ℕ→ ℝ→ ℝ}
    (hT:zdd U s reference r L T B K) (hL:L≤ L'):
    zdd U s reference r L' T B K:=by
  refine ⟨hT.B_pos,hT.K_pos,hT.smooth,?_,?_⟩
  · intro η hη hη1 m C f hC hf hb hbf
    exact hT.value η hη hη1 m C f hC hf hb (hbf.zaH (Nat.add_le_add_left hL m))
  · intro η hη hη1 m C D f g hC hD hf hg hbf hbg hF hG hFG
    exact hT.difference η hη hη1 m C D f g hC hD hf hg hbf hbg
      (hF.zaH (Nat.add_le_add_left hL m)) (hG.zaH (Nat.add_le_add_left hL m))
      (hFG.zaH (Nat.add_le_add_left hL m))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma ZO3 {ι:Type} (a:Finset ι) (η:ℝ)
    (A:ι→ (E→ F)→ E→ F):
    zee η (fun f x=> ∑ i∈ a,A i f x)=
      fun θ f x=> ∑ i∈ a,zee η (A i) θ f x:=by
  funext θ f x
  simp only [zee,Pi.smul_apply,Finset.smul_sum]
lemma zdd.zLa {ι:Type} {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} (hs:0≤ s) {reference:E→ F} {r η:ℝ}
    (a:Finset ι) (A:ι→ (E→ F)→ E→ F) (L:ι→ ℕ) (L':ℕ)
    (B K:ι→ ℕ→ ℝ→ ℝ)
    (hL: ∀ i∈ a,L i≤ L')
    (hA: ∀ i∈ a,zdd U s reference r (L i) (zee η (A i)) (B i) (K i)):
    zdd U s reference r L' (zee η (fun f x=> ∑ i∈ a,A i f x))
      (fun m C=>1 + ∑ i∈ a,B i m C) (fun m C=>1 + ∑ i∈ a,K i m C):=by
  rw [ZO3]
  exact zdd.finset_sum hU hs a (fun i=>zee η (A i)) B K
    (fun i hi=>(hA i hi).ZFv (hL i hi))
end zbx
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
variable {n:ℕ} {ι:Type} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ i,zbM (c i) r ρ R reference)
public def zez (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    SM.Base→ Tensor:=fun x=> ∑ i,(d i).mean hρ δ q A x
public def zlb (hρ:0 < ρ) (A:SM.Base→ Tensor):
    SM.Base→ Tensor:=fun x=> ∑ i,(d i).leading hρ A x
lemma zIK (hρ:0 < ρ) {δ:ℝ}
    (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ) (A:SM.Base→ Tensor):
    zhe P ε G φ (fun i=>(d i).zcj hρ δ q A) τ 0=
      δ ^ 2 • (zlb d hρ A + zez d hρ δ q A):=by
  funext x k
  simp only [zhe,zfC,znK,Pi.add_apply,
    Finset.sum_apply]
  change (∑ i,zcz τ (zaB (φ i))
      (zcM ((d i).zcj hρ δ q A)) x k) +
      (∑ i,zeK (P k) ε G (φ i) ((d i).zcj hρ δ q A) τ 0
        (pI.symm x))=_
  rw [← Finset.sum_add_distrib]
  simp_rw [show ∀ i,zcz τ (zaB (φ i))
      (zcM ((d i).zcj hρ δ q A)) x k +
      zeK (P k) ε G (φ i) ((d i).zcj hρ δ q A) τ 0
        (pI.symm x)=
      δ ^ 2 * ((d i).leading hρ A x k + (d i).mean hρ δ q A x k) from
    fun i=>congrFun ((d i).ZYk hρ hδ hτ q A x) k]
  simp only [Finset.mul_sum,Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul,
    Pi.add_apply,zlb,zez,Finset.sum_apply,mul_add]
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
variable {n:ℕ} {ι:Type} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ i,zbM (c i) r ρ R reference)
lemma zIJ (hρ:0 < ρ) (δ:ℝ) (q:ℕ)
    (A:SM.Base→ Tensor):ContDiff ℝ ∞ (zez d hρ δ q A):=
  ContDiff.sum (fun i _=>((c i).zh0 δ q ((d i).amplitude hρ A)).contDiff)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
lemma Zh2 {n:ℕ} {ι:Type} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} (p:ι→ zc7 P)
    {ρ R:ℝ} (hρ:0 < ρ) (q:ℕ):
    let L:=zat P + 1 + (q + 1) * (zat P + 1)
    ∃ β κ:ℕ→ ℝ→ ℝ,∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:ι→ Base→ ℝ} {K:ι→ Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
      {r:ℝ} {reference:SM.Base→ Tensor}
      (d: ∀ i,zbM (c i) r ρ R reference),(∀ i,(p i).Fits (d i))→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0 < δ→
      zdd Set.univ s reference r L
        (zee (τ / s + ε / τ ^ zaK P) (zez d hρ δ q)) β κ:=by
  classical
  choose β κ hm using fun i=>ZVI (R:=R) (p i) hρ q
  refine ⟨(fun m C=>1 + ∑ i,β i m C),(fun m C=>1 + ∑ i,κ i m C),?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  exact zdd.zLa isOpen_univ.uniqueDiffOn s.coe_nonneg Finset.univ
    (fun i=>(d i).mean hρ δ q) (fun _=>zat P + 1 + (q + 1) * (zat P + 1))
    (zat P + 1 + (q + 1) * (zat P + 1)) β κ (fun _ _=>le_rfl)
    (fun i _=>hm i (d i) (hd i) hτ hs hτs hs1 hε hε1 hsmall δ hδ)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
namespace zcs
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ} {s:ℝ≥0}
  {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def mean (d:zcs P ε τ s r ρ R reference) (hρ:0 < ρ)
    (δ:ℝ) (q:ℕ):(SM.Base→ Tensor)→ SM.Base→ Tensor:=
  zez d.data hρ δ q
lemma zAi (d:zcs P ε τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):
    ContDiff ℝ ∞ (d.mean hρ δ q f):=zIJ d.data hρ δ q f
end zcs
lemma ZVG {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:Fin 3→ zc7 P) {ρ R:ℝ} (hρ:0 < ρ) (q:ℕ):
    ∃ β κ:ℕ→ ℝ→ ℝ,∀ {ε τ:ℝ} {s:ℝ≥0} {r:ℝ}
      {reference:SM.Base→ Tensor} (d:zcs P ε τ s r ρ R reference),
      d.Fits p→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0 < δ→
      zdd Set.univ s reference r
        (zat P + 1 + (q+1)*(zat P+1))
        (zee (τ / s + ε / τ ^ zaK P) (d.mean hρ δ q)) β κ:=by
  obtain ⟨β,κ,h⟩:=Zh2 (R:=R) p hρ q
  refine ⟨β,κ,?_⟩
  intro ε τ s r reference d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  exact h d.data hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
end Perturbation
end JP
end SR
end
section
open TopologicalSpace Set
open scoped ContDiff NNReal
namespace SR
namespace zae
open RM
lemma zdu.zpF {U V:Set SM.Base} {s r r' ρ R:ℝ}
    {reference:SM.Base→ Tensor} {F:RField 4} {ψ:SM.Base→ ℝ}
    {Q:SM.Base→ Tensor→L[ℝ] ℝ} {χ e:SM.Base→ SM.Base}
    (h:zdu U V s r ρ R reference F ψ Q χ e) (hr:r'≤ r):
    zdu U V s r' ρ R reference F ψ Q χ e:=by
  refine { h with margin:= ?_ }
  intro x hx
  have hm:=h.margin x hx
  have hn:‖Q x‖*r'≤ ‖Q x‖*r:=mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  constructor <;> linarith
end zae
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM RM zae
lemma zA2 {ξ:Base} (hξ:ξ≠ 0) {U:Set Base} (hU:IsOpen U)
    (x:Base):zcS (zby ξ hξ U hU) x=
      pullback (zbf ξ hξ).toContinuousLinearMap:=by
  change pullback (fderiv ℝ (zbf ξ hξ) x)=_
  rw [ContinuousLinearEquiv.fderiv]
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zae
open SM RM
public structure zou where
  inv:ℕ→ ℝ
  chi:ℕ→ ℝ
  psi:ℕ→ ℝ
  forms:ℕ→ ℝ
  pull:ℕ→ ℝ
  normal:ℕ→ ℝ
  mode:ℕ→ ℝ
  inv_pos: ∀ m,1≤ inv m
  chi_pos: ∀ m,1≤ chi m
  psi_pos: ∀ m,1≤ psi m
  forms_pos: ∀ m,1≤ forms m
  pull_pos: ∀ m,1≤ pull m
  normal_pos: ∀ m,1≤ normal m
  mode_pos: ∀ m,1≤ mode m
public def Budgets.profiles {U V:Set Base} {s:ℝ} {F:RField 4}
    {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
    (d:Budgets U V s F ψ Q χ e):zou where
  inv:=d.inv
  chi:=d.chi
  psi:=d.psi
  forms:=d.forms
  pull:=d.pull
  normal:=d.normal
  mode:=d.mode
  inv_pos:=d.inv_pos
  chi_pos:=d.chi_pos
  psi_pos:=d.psi_pos
  forms_pos:=d.forms_pos
  pull_pos:=d.pull_pos
  normal_pos:=d.normal_pos
  mode_pos:=d.mode_pos
end zae
end SR
namespace SR
namespace zai
open SM RM zae WE
lemma Zic {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {Ω U K:Set Base} (hΩ:IsOpen Ω) (hU:IsOpen U) (hK:IsCompact K)
    (hUK:U ⊆ K) (hKΩ:K ⊆ Ω) {ξ:Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ Ω,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ Ω,Good (zak F x) ξ)
    {ψ:Base→ ℝ} (hψ:ContDiff ℝ ∞ ψ) (Q:zae.Tensor→L[ℝ] ℝ)
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (H:ℕ→ ℝ),(∀ m,1≤ H m)→
    ∃ b:zou,
      ∀ (G:RField 4),ContDiff ℝ ∞ G→ ∀ C₀:ℝ,0≤ C₀→ C₀ < ρ→
      SR.WE.WB univ 1 2 C₀ (G-F)→
      ∀ s:ℝ,0 < s→ s≤ 1→
      (∀ m,WB (zby ξ hξ U hU).target s m (H m)
        (zbY (G ∘ (zby ξ hξ U hU).symm)))→
      zb6 (G ∘ (zby ξ hξ U hU).symm)
        (zby ξ hξ U hU).target∧
      ∃ d:Budgets U (zby ξ hξ U hU).target s
        (G ∘ (zby ξ hξ U hU).symm) ψ (fun _=>Q)
        (zby ξ hξ U hU) (zby ξ hξ U hU).symm,
        d.profiles=b:=by
  let L:=zbf ξ hξ
  let V:=(zby ξ hξ U hU).target
  let KV:=L '' K
  let ΩV:=L '' Ω
  have hV:IsOpen V:=(zby ξ hξ U hU).open_target
  have hKV:IsCompact KV:=hK.image L.continuous
  have hVK:V ⊆ KV:=image_mono hUK
  have hsm:=zh3 ξ hξ U hU
  let c:zhX F (za5 ξ):={
    chart:=zby ξ hξ U hU
    phase:=zZG ξ hξ U hU
    smooth:=hsm.1
    smoothInverse:=hsm.2
    sourceCompact:=⟨K,hK⟩
    targetCompact:=⟨KV,hKV⟩
    domain:=ΩV
    sourceBound:=hUK
    targetBound:=hVK
    targetInside:=image_mono hKΩ
    good:=zBf hF hΩ hξ hImm hgood
  }
  obtain ⟨ρ,D,E,hρ,hD,hE,hnear⟩:=c.zQc hF
  have hpull:ContDiffOn ℝ ∞ (zcS (zby ξ hξ U hU)) univ:=by
    have hh:zcS (zby ξ hξ U hU)=
        fun _=>pullback (zbf ξ hξ).toContinuousLinearMap:=
      funext (zA2 hξ hU)
    rw [hh]
    exact contDiffOn_const
  choose I hI hbI using fun m=>zeX hV isOpen_univ hKV
    hVK (subset_univ KV) hsm.2.contDiffOn m
  choose J hJ hbJ using fun m=>zeX hU isOpen_univ hK
    hUK (subset_univ K) hsm.1.contDiffOn m
  choose P hP hbP using fun m=>zeX hV isOpen_univ hKV
    hVK (subset_univ KV) hψ.contDiffOn m
  choose Qb hQb hbQ using fun m=>zeX hV isOpen_univ hKV
    hVK (subset_univ KV) (show ContDiffOn ℝ ∞ (fun _:Base=>Q) univ from
      contDiffOn_const) m
  choose T hT hbT using fun m=>zeX hU isOpen_univ hK
    hUK (subset_univ K) hpull m
  refine ⟨ρ,hρ,?_⟩
  intro H hH
  have hfactor (A:ℕ→ ℝ) (hA: ∀ m,1≤ A m) (m:ℕ):
      1≤ (m.factorial:ℝ) * A m * H m ^ m:=by
    have hf:(1:ℝ)≤ (m.factorial:ℝ):=by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hf (hA m)) (one_le_pow₀ (hH m))
  let b:zou:={
    inv:=I
    chi:=J
    psi:=P
    forms:=Qb
    pull:=T
    normal:=fun m=>(m.factorial:ℝ) * E m * H m ^ m
    mode:=fun m=>(m.factorial:ℝ) * D m * H m ^ m
    inv_pos:=hI
    chi_pos:=hJ
    psi_pos:=hP
    forms_pos:=hQb
    pull_pos:=hT
    normal_pos:=hfactor E hE
    mode_pos:=hfactor D hD
  }
  refine ⟨b,?_⟩
  intro G hG C₀ hC₀ hCρ hb s hs hs1 hjet
  obtain ⟨hdom,hmodes⟩:=hnear G hG C₀ hC₀ hCρ hb
  refine ⟨hdom,{
    inv:=b.inv
    chi:=b.chi
    psi:=b.psi
    forms:=b.forms
    pull:=b.pull
    normal:=b.normal
    mode:=b.mode
    inv_pos:=b.inv_pos
    chi_pos:=b.chi_pos
    psi_pos:=b.psi_pos
    forms_pos:=b.forms_pos
    pull_pos:=b.pull_pos
    normal_pos:=b.normal_pos
    mode_pos:=b.mode_pos
    inv_bound:= ?_
    chi_bound:= ?_
    psi_bound:=fun m=>hbP m s hs.le hs1
    forms_bound:=fun m=>hbQ m s hs.le hs1
    pull_bound:=fun m=>hbT m s hs.le hs1
    normal_bound:=fun m=>(hmodes m s (H m) hs (hH m) (hjet m)).2
    mode_bound:=fun m=>(hmodes m s (H m) hs (hH m) (hjet m)).1
  },rfl⟩
  · intro m j _ hj x hx
    simpa only [one_pow,one_mul] using hbI m 1 zero_le_one le_rfl j hj x hx
  · intro m j _ hj x hx
    simpa only [one_pow,one_mul] using hbJ m 1 zero_le_one le_rfl j hj x hx
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE zae RM
public def za8:Fin 3→ Fin 0→ Expression:=fun _=>Fin.elim0
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE RM zae zai
@[simp] lemma zk2:zat za8=0:=by
  simp [zat,order,za8]
lemma zQb
    {F:Base→ Space} (hF:ContDiff ℝ ∞ F)
    {Ω U K:Set SM.Base} (hΩ:IsOpen Ω) (hU:IsOpen U) (hK:IsCompact K)
    (hUK:U ⊆ K) (hKΩ:K ⊆ Ω)
    {ξ:SM.Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ Ω,Function.Injective
      (fderiv ℝ (F ∘ pI.symm) x))
    (hgood: ∀ x∈ Ω,Good (zak (F ∘ pI.symm) x) ξ)
    (S:Compacts Base) (hS:(zad S:Set SM.Base) ⊆ U)
    {U₀:Set Base} (hU₀:IsOpen U₀) (K₀:Compacts Base)
    (hU₀K:U₀ ⊆ K₀) (hSU₀:(S:Set Base) ⊆ U₀)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (hphase:zaB φ=za5 ξ)
    (ψ:zah (F:=ℝ)
      (zbv (zby ξ hξ U hU) (zad S) hS))
    (Q:Tensor→L[ℝ] ℝ) {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (hmargin: ∀ x∈ U,ρ + ‖Q‖*r≤ Q (reference x)∧
      Q (reference x)≤ R - ‖Q‖*r)
    : ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (H Pjet:ℕ→ ℝ),
      (∀ m,1≤ H m)→ (∀ m,0≤ Pjet m)→
      ∃ p:zc7 za8,
      p.U=U₀∧p.O=univ∧(∀ m,p.D m=0)∧
      ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G) (C₀:ℝ),
        0≤ C₀→ C₀ < ρ₀→
        SR.WE.WB univ 1 2 C₀
          ((G ∘ pI.symm) - (F ∘ pI.symm))→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,WB (zby ξ hξ U hU).target s m (H m)
          (zbY ((G ∘ pI.symm) ∘
            (zby ξ hξ U hU).symm)))→
        (∀ m j,j≤ m+2→ WB U₀ 1 j
          (Pjet m / (s:ℝ)^(j-2)) G)→
        ∀ τ:ℝ,∃ c:zau za8 0 G hG φ S τ s,
          ∃ d:zbM c r ρ R reference,
            p.Fits d∧c.e=zby ξ hξ U hU∧
              (∀ x,d.cutoff x=ψ x)∧d.form=fun _=>Q:=by
  classical
  have hFc:ContDiff ℝ ∞ (F ∘ pI.symm):=
    hF.comp pI.symm.contDiff
  obtain ⟨ρ₀,hρ₀,hall⟩:=Zic hFc hΩ hU hK hUK hKΩ
    hξ hImm hgood ψ.contDiff Q
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  obtain ⟨b,hb⟩:=hall H hH
  choose D hD hd using fun m=>zts hU₀ K₀ hU₀K m
  obtain ⟨Qjet,hQjet,hQrange⟩:=zyD hU₀ K₀ hU₀K (hPjet 0)
  have hφderiv (v:Fin 2):ContDiff ℝ ∞ (fun x=>fderiv ℝ φ x (cvV v)):=
    (hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
  choose A hA ha using fun (m:ℕ) (v:Fin 2)=>zeX
    hU₀ isOpen_univ K₀.isCompact hU₀K (subset_univ _) (hφderiv v).contDiffOn m
  let B:ℕ→ ℝ:=fun m=>D m + Pjet m
  let Ph:ℕ→ ℝ:=fun m=> ∑ v:Fin 2,A m v
  have hB (m:ℕ):1≤ B m:=(hD m).trans (le_add_of_nonneg_right (hPjet m))
  have hPh (m:ℕ):0≤ Ph m:=
    Finset.sum_nonneg (fun v _=>zero_le_one.trans (hA m v))
  have hP: ∀ k l,(za8 k l).zam univ:=
    fun _ l=>Fin.elim0 l
  let e:=zby ξ hξ U hU
  have he:=zh3 ξ hξ U hU
  let p:zc7 za8:={
    U:=U₀
    O:=univ
    Q:=Qjet
    V:=e.target
    openU:=hU₀
    openO:=isOpen_univ
    openV:=e.open_target
    compact:=hQjet
    subsetDomain:=subset_univ _
    smoothP:=hP
    C:=fun m=>b.mode (m+1)
    D:=fun _=>0
    J:=b.chi
    inv:=b.inv
    forms:=b.forms
    psi:=b.psi
    normal:=b.normal
    B:=B
    F:=Ph
    nonnegC:=fun m=>zero_le_one.trans (b.mode_pos (m+1))
    oneLEJ:=b.chi_pos
    oneLEInv:=b.inv_pos
    oneLEForms:=b.forms_pos
    oneLEPsi:=b.psi_pos
    oneLENormal:=b.normal_pos
    oneLEB:=hB
    nonnegF:=hPh
  }
  refine ⟨p,rfl,rfl,(fun _=>rfl),?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ
  have hGc:ContDiff ℝ ∞ (G ∘ pI.symm):=
    hG.comp pI.symm.contDiff
  obtain ⟨hdom,d₀,hprofiles⟩:=hb (G ∘ pI.symm) hGc C₀
    hC₀ hCρ hclose s hs hs1 hjet
  have hmode:d₀.mode=b.mode:=congrArg zou.mode hprofiles
  have hchi:d₀.chi=b.chi:=congrArg zou.chi hprofiles
  have hinv:d₀.inv=b.inv:=congrArg zou.inv hprofiles
  have hforms:d₀.forms=b.forms:=congrArg zou.forms hprofiles
  have hpsi:d₀.psi=b.psi:=congrArg zou.psi hprofiles
  have hnormal:d₀.normal=b.normal:=congrArg zou.normal hprofiles
  have hmap:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm):=
    hGc.comp he.2
  let c:zau za8 0 G hG φ S τ s:={
    U:=U₀
    O:=univ
    openU:=hU₀
    openO:=isOpen_univ
    smoothP:=hP
    mapsG:=mapsTo_univ _ _
    supportU:=hSU₀
    smoothPhase:=hφ
    e:=e
    smoothForward:=he.1.contDiffOn
    smoothInverse:=he.2.contDiffOn
    supportChart:=hS
    phase:=by
      intro x _
      rw [hphase]
      exact zZG ξ hξ U hU x
    smoothMap:=hmap
    domain:=hdom.zet hmap
    C:=fun m=>b.mode (m+1)
    D:=fun _=>0
    J:=b.chi
    nonnegC:=fun m=>zero_le_one.trans (b.mode_pos (m+1))
    nonnegD:=fun _=>le_rfl
    oneLEJ:=b.chi_pos
    coordinates:=by
      intro m j hj hjm x hx
      have hxU:x∈ U:=by simpa only [e,zAa] using hx
      simpa only [e,zAa,hchi] using d₀.chi_bound m j hj hjm x hxU
    coefficients:=by
      intro m
      simpa only [e,hmode,Function.comp_def] using d₀.mode_bound (m+1)
    polynomial:=by
      intro m Z
      have hsS:(zad S:Set SM.Base) ⊆ e.source:=hS
      have hz:=zuH isOpen_univ hU₀ za8 hP hG
        (mapsTo_univ _ _) S hSU₀ hφ τ e he.1.contDiffOn he.2.contDiffOn hsS
      rw [hz]
      simp
  }
  have hpull:ContDiffOn ℝ ∞ (zcS e) U:=by
    have hh:zcS e=fun _=>pullback (zbf ξ hξ).toContinuousLinearMap:=
      funext (zA2 hξ hU)
    rw [hh]
    exact contDiffOn_const
  let loc:zdu U e.target s r ρ R reference c.realMap ψ (fun _=>Q) e e.symm:={
    openU:=hU
    smoothF:=hmap
    domain:=hdom
    smoothPsi:=ψ.contDiff.contDiffOn
    smoothQ:=contDiffOn_const
    smoothChi:=he.1.contDiffOn
    smoothInv:=he.2.contDiffOn
    chiInto:=fun x hx=>e.map_source hx
    invInto:=fun x hx=>e.map_target hx
    smoothPullback:=hpull
    margin:=fun x hx=>hmargin _ (e.map_target hx)
  }
  have hjetRange:MapsTo (lowJet G) U₀ Qjet:=by
    apply hQrange G hG
    simpa only [Nat.sub_self,pow_zero,div_one] using hpref 0 2 (by omega)
  let d:zbM c r ρ R reference:={
    cutoff:=ψ
    form:=fun _=>Q
    localBounds:=loc
    budgets:=d₀
    compactJets:=Qjet
    compact:=hQjet
    subsetDomain:=subset_univ _
    mapsJets:=hjetRange
    B:=B
    F:=Ph
    oneLEB:=hB
    nonnegF:=hPh
    jetsBound:=by
      intro m
      simpa only [zk2,Nat.add_zero] using
        hd m G hG s (Pjet m) hs hs1 (hPjet m) (hpref m)
    phaseBound:=by
      intro m v
      have hv:A m v≤ Ph m:=Finset.single_le_sum
        (fun w _=>zero_le_one.trans (hA m w)) (Finset.mem_univ v)
      simpa only [zk2,Nat.add_zero] using
        (ha m v s s.coe_nonneg hs1).mono_const hv
  }
  refine ⟨c,d,?_,rfl,(fun _=>rfl),rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,hinv,hforms,hpsi,hnormal,rfl,rfl,rfl⟩
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE RM zae zai
public def zbM.zpF {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {ε τ:ℝ} {s:ℝ≥0} {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
    {φ:Base→ ℝ} {S:Compacts Base}
    {c:zau P ε G hG φ S τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zbM c r ρ R reference) (r':ℝ) (hr:r'≤ r):
    zbM c r' ρ R reference where
  cutoff:=d.cutoff
  form:=d.form
  localBounds:=d.localBounds.zpF hr
  budgets:=d.budgets
  compactJets:=d.compactJets
  compact:=d.compact
  subsetDomain:=d.subsetDomain
  mapsJets:=d.mapsJets
  B:=d.B
  F:=d.F
  oneLEB:=d.oneLEB
  nonnegF:=d.nonnegF
  jetsBound:=d.jetsBound
  phaseBound:=d.phaseBound
lemma zc7.Fits.zpF {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {ε τ:ℝ} {s:ℝ≥0} {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
    {φ:Base→ ℝ} {S:Compacts Base}
    {c:zau P ε G hG φ S τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    {p:zc7 P} {d:zbM c r ρ R reference}
    (h:p.Fits d) (r':ℝ) (hr:r'≤ r):p.Fits (d.zpF r' hr):=by
  exact ⟨h.domain,h.coefficients,h.perturbation,h.coordinates,h.target,h.inverse,
    h.forms,h.cutoff,h.normal,h.jets,h.phase,h.range⟩
end Perturbation
end JP
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
  {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
  {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
  {reference:A.centers→ SM.Base→ Tensor}
omit [CompactSpace M] in
lemma zEm
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (i:A.centers) (j:Fin 3):ContMDiff pM 𝓘(ℝ) ∞ (A.zdX d i j):=
  ze2 (i:M) (A.outer_smooth i) (A.outer_support i) ((d i).solver j).smoothPhase
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM zdV WE zbx
lemma ZmH (b:SM.Base→ ℝ) (e:SM.Base→ SM.Base)
    (x:SM.Base) (k:Fin 3):
    zpM b e x k=b (e x) ^ 2 *
      (fderiv ℝ e x (zbV k)).1 * (fderiv ℝ e x (zbW k)).1:=by
  change evaluate (fun i=>b (e x) ^ 2 * (zbV i).1 * (zbW i).1)
    (fderiv ℝ e x (zbV k)) (fderiv ℝ e x (zbW k))=_
  simp [evaluate,zbV,zbW,SM.dx,SM.dy]
namespace zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
lemma Zcr {x:SM.Base} (hx:x∈ c.e.source) (v:SM.Base):
    (fderiv ℝ c.e x v).1=fderiv ℝ (zaB φ) x v:=by
  have he:(fun y=>(c.e y).1)=ᶠ[nhds x] zaB φ:=by
    filter_upwards [c.e.open_source.mem_nhds hx] with y hy using c.phase y hy
  have hd:=(c.smoothForward.contDiffAt (c.e.open_source.mem_nhds hx)).differentiableAt (by simp)
  rw [← he.fderiv_eq,fderiv.fst hd]
  rfl
lemma ZCX (b:zah (F:=ℝ) c.zbG) (x:SM.Base):
    c.zqo b x=c.e.source.indicator (fun y k=>b (c.e y) ^ 2 *
      fderiv ℝ (zaB φ) y (zbV k) *
      fderiv ℝ (zaB φ) y (zbW k)) x:=by
  by_cases hx:x∈ c.e.source
  · simp only [zqo,zBk,Set.indicator_of_mem hx]
    change zpM b c.e x=_
    ext k
    rw [ZmH,c.Zcr hx,c.Zcr hx]
  · simp only [zqo,zBk,Set.indicator_of_notMem hx]
end zau
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zbM c r ρ R reference)
lemma ZC3 (hρ:0 < ρ) {A:SM.Base→ Tensor}
    (hA:ContDiff ℝ ∞ A) (hball:zaW Set.univ reference r A) (x:SM.Base):
    d.leading hρ A x=c.e.source.indicator (fun y k=>d.cutoff (c.e y) ^ 2 *
      d.form (c.e y) (A y) * fderiv ℝ (zaB φ) y (zbV k) *
      fderiv ℝ (zaB φ) y (zbW k)) x:=by
  change c.zqo (d.amplitude hρ A) x=_
  rw [c.ZCX]
  by_cases hx:x∈ c.e.source
  · simp only [Set.indicator_of_mem hx]
    have ha:=c.zs7 d.cutoff d.form d.localBounds hρ hA.contDiffOn
      (fun y _=>hball y (Set.mem_univ y)) (c.e x)
    have hpos:=zoG d.localBounds.invInto d.localBounds.margin
      (fun y _=>hball y (Set.mem_univ y)) (c.e.map_source hx)
    have hn:0≤ coefficient d.form c.e.symm A (c.e x):=hρ.le.trans hpos.1
    have hn':0≤ d.form (c.e x) (A x):=by
      simpa only [coefficient,c.e.left_inv hx] using hn
    ext k
    change c.ziA d.cutoff d.form d.localBounds hρ A (c.e x) ^ 2 * _ * _=_
    rw [ha]
    simp only [zb0,mul_pow,coefficient,c.e.left_inv hx,Real.sq_sqrt hn']
  · simp only [Set.indicator_of_notMem hx]
end zbM
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM zdV WE zbx zai
lemma ZsI (ξ:SM.Base) (k:Fin 3):
    zdC ξ k=za5 ξ (zbV k) * za5 ξ (zbW k):=by
  fin_cases k <;> simp [zdC,zbV,zbW,zg6,
    SM.dx,SM.dy] <;> ring
lemma ZmV {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {ε τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zbM c r ρ R reference) (hρ:0 < ρ)
    (χ:SM.Base→ ℝ) (Q:Tensor→L[ℝ] ℝ) (ξ:SM.Base) (w:ℝ)
    (hw:w≠ 0) (hphase:zaB φ=za5 (w • ξ))
    (hcutoff: ∀ x∈ c.e.source,d.cutoff (c.e x)=χ x / w)
    (hform: ∀ x∈ c.e.source,d.form (c.e x)=Q)
    (hsupport:tsupport χ ⊆ c.e.source) {A:SM.Base→ Tensor}
    (hA:ContDiff ℝ ∞ A) (hball:zaW Set.univ reference r A) (x:SM.Base):
    d.leading hρ A x=(χ x)^2 • (Q (A x) • zdC ξ):=by
  rw [d.ZC3 hρ hA hball]
  by_cases hx:x∈ c.e.source
  · rw [Set.indicator_of_mem hx]
    have hd (v:SM.Base):fderiv ℝ (zaB φ) x v=w * za5 ξ v:=by
      rw [hphase,(za5 (w • ξ)).fderiv]
      simp only [zg6,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    ext k
    simp only [hcutoff x hx,hform x hx,hd,Pi.smul_apply,smul_eq_mul,
      ZsI]
    field_simp [hw]
  · have hz:χ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hsupport h))
    simp only [Set.indicator_of_notMem hx,hz,zero_pow (by decide:2≠ 0),zero_smul]
lemma zR8 {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {ε τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Fin 3→ Base→ ℝ}
    {K:Fin 3→ Compacts Base} {s:ℝ≥0}
    {c: ∀ j,zau P ε G hG (φ j) (K j) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ j,zbM (c j) r ρ R reference) (hρ:0 < ρ)
    (χ:SM.Base→ ℝ) (Q:zaT) (w:Fin 3→ ℝ)
    (hw: ∀ j,w j≠ 0) (hphase: ∀ j,zaB (φ j)=za5 (w j • Q.ξ j))
    (hcutoff: ∀ j x,x∈ (c j).e.source→ (d j).cutoff ((c j).e x)=χ x / w j)
    (hform: ∀ j x,x∈ (c j).e.source→ (d j).form ((c j).e x)=Q.Q j)
    (hsupport: ∀ j,tsupport χ ⊆ (c j).e.source) {A:SM.Base→ Tensor}
    (hA:ContDiff ℝ ∞ A) (hball:zaW Set.univ reference r A):
    zlb d hρ A=fun x=>(χ x)^2 • A x:=by
  funext x
  change (∑ j:Fin 3,(d j).leading hρ A x)=_
  simp_rw [ZmV _ hρ χ _ _ _ (hw _) (hphase _) (hcutoff _) (hform _)
    (hsupport _) hA hball]
  rw [← Finset.smul_sum,Q.decomposition]
end Perturbation
end JP
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE zbx
open JP (Base)
local instance Xp9:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def ZUb:(Base→ A.centers→ TF)→ₗ[ℝ] (∀ x:M,CT x) where
  toFun:=A.zdt
  map_add':=A.ZUc
  map_smul':=A.ZUe
public def zBN:(Base→ A.centers→ TF)→ₗ[ℝ] (Base→ A.centers→ TF):=
  A.ZUg.comp A.ZUb
public def zfy
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x)
    (f:Base→ A.centers→ TF):Base→ A.centers→ TF:=
  A.zaC (T (A.zdt f))
lemma ZUq
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x)
    (f:Base→ A.centers→ TF):
    A.zBN (A.zfy T f)=A.zfy T f:=
  A.zHl _
lemma ZUt (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    A.zBN (zfc (A.zaC H) (A.zfy T) j)=
      zfc (A.zaC H) (A.zfy T) j:=by
  induction j with
  | zero=>exact A.zHl H
  | succ j _=>
    change A.zBN (A.zaC H - A.zfy T
      (zfc (A.zaC H) (A.zfy T) j))=_
    rw [(A.zBN).map_sub,show A.zBN (A.zaC H)=A.zaC H from
      A.zHl H,A.ZUq]
    rfl
public def zfz (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    ∀ x:M,CT x:=
  A.zdt (zfc (A.zaC H) (A.zfy T) j)
lemma zvk (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    A.zaC (A.zfz H T j)=
      zfc (A.zaC H) (A.zfy T) j:=
  A.ZUt H T j
lemma ZUs (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x):
    A.zfz H T 0=H:=A.zlC H
lemma ZUr (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    A.zfz H T (j + 1)=H - T (A.zfz H T j):=by
  change A.zdt (A.zaC H - A.zfy T
    (zfc (A.zaC H) (A.zfy T) j))=_
  rw [A.Zhv,A.zlC]
  change H - A.zdt (A.zaC (T (A.zfz H T j)))=_
  rw [A.zlC]
lemma zHa (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    A.zaC (A.zfz H T j + T (A.zfz H T j) - H)=
      zfc (A.zaC H) (A.zfy T) j +
        A.zfy T (zfc (A.zaC H) (A.zfy T) j) -
        A.zaC H:=by
  rw [A.zq4,A.zPH,A.zvk]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
local instance Xa0:NormedAddCommGroup TF:=inferInstance
local instance Xa1:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XaY: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XaZ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zgj (μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor)
    (u: ∀ x:M,CT x): ∀ x:M,CT x:=
  A.zba (fun i=>μ i (A.zaw i u))
omit [CompactSpace M] in
lemma zH7
    (μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor)
    (u: ∀ x:M,CT x): ∀ p v w,A.zgj μ u p v w=A.zgj μ u p w v:=
  A.zvm _
omit [CompactSpace M] in
lemma zRm
    (μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor)
    (u v: ∀ x:M,CT x):
    A.zgj μ u - A.zgj μ v=A.zba
      (fun i=>μ i (A.zaw i u) - μ i (A.zaw i v)):=
  (A.zPP _ _).symm
lemma zw8:1≤ A.zeR:=
  (Classical.choose_spec A.zPL).1
lemma zPR
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (f:Base→ A.centers→ TF) (r:ℝ) (hr:0≤ r)
    (hf:ContDiff ℝ ∞ f) (hb:zaW univ (A.zaC reference) r f)
    (i:A.centers):
    zaW univ (A.zaw i reference) (A.zeR*r)
      (A.zaw i (A.zdt f)):=
  (Classical.choose_spec A.zPL).2 reference href f r hr hf hb i
lemma zRl
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (L:ℕ) (B K:ℕ→ ℝ→ ℝ)
    (hB: ∀ m C,1≤ C→ 1≤ B m C) (hK: ∀ m C,1≤ C→ 1≤ K m C):
    ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (A.zeR*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ {s:ℝ},0 < s→ s≤ 1→ ∀ η:ℝ,0 < η→
      ∀ μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor,
      (∀ i f,ContDiff ℝ ∞ f→ zaW univ (A.zaw i reference) (A.zeR*r) f→
        ContDiff ℝ ∞ (μ i f))→
      (∀ i m C f,1≤ C→ ContDiff ℝ ∞ f→
        zaW univ (A.zaw i reference) (A.zeR*r) f→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s m (η * B m C) (μ i f))→
      (∀ i m C D f g,1≤ C→ 0≤ D→ ContDiff ℝ ∞ f→ ContDiff ℝ ∞ g→
        zaW univ (A.zaw i reference) (A.zeR*r) f→
        zaW univ (A.zaw i reference) (A.zeR*r) g→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s (m+L) C g→
        SR.WE.WB univ s (m+L) D (f-g)→
        SR.WE.WB univ s m (K m C * η * D) (μ i f - μ i g))→
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy (A.zgj μ))) β κ:=by
  classical
  have hball:=A.zPR
  intro r hr
  choose D hD hd using A.zHh
  choose E hE he using A.zk3
  let β:ℕ→ ℝ→ ℝ:=fun m C=>max 1 (E m * B m (D (m+L)*C))
  let κ:ℕ→ ℝ→ ℝ:=fun m C=>max 1 (E m * K m (D (m+L)*C) * D (m+L))
  refine ⟨(fun f hf hb i=>hball reference href f r hr hf hb i),β,κ,?_⟩
  intro s hs hs1 η hη μ hsm hv hdiff
  have hb0 (f:Base→ A.centers→ TF) (hf:ContDiff ℝ ∞ f)
      (hb:zaW univ (A.zaC reference) r f) (i:A.centers):=
    hball reference href f r hr hf hb i
  have hf0 (f:Base→ A.centers→ TF) (hf:ContDiff ℝ ∞ f) (i:A.centers):=
    A.zkg i (A.zxX hf)
  have hms (f:Base→ A.centers→ TF) (hf:ContDiff ℝ ∞ f)
      (hb:zaW univ (A.zaC reference) r f):
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (A.zgj μ (A.zdt f) x)):=
    A.zmn (fun i=>hsm i _ (hf0 f hf i) (hb0 f hf hb i))
  apply zxz uniqueDiffOn_univ hη
  · exact fun m C _=>le_max_left _ _
  · exact fun m C _=>le_max_left _ _
  · intro f hf hb
    exact (A.zop (hms f (contDiffOn_univ.mp hf) hb)).contDiffOn
  · intro m C f hC hf hb hbf
    have hfs:=contDiffOn_univ.mp hf
    have hDC:1≤ D (m+L)*C:=one_le_mul_of_one_le_of_one_le (hD _) hC
    have hl (i:A.centers):=hv i m (D (m+L)*C) _ hDC (hf0 f hfs i) (hb0 f hfs hb i)
      (hd (m+L) i f s C hs hs1 (zero_le_one.trans hC) hfs hbf)
    have hg:=he m (fun i=>μ i (A.zaw i (A.zdt f))) s
      (η * B m (D (m+L)*C)) hs hs1 (mul_nonneg hη.le (zero_le_one.trans (hB _ _ hDC)))
      (fun i=>hsm i _ (hf0 f hfs i) (hb0 f hfs hb i)) hl
    have henc:=A.zk1 (hms f hfs hb) hs
      (mul_nonneg (hE m) (mul_nonneg hη.le (zero_le_one.trans (hB _ _ hDC)))) hg
    apply henc.mono_const
    calc
      _=η * (E m * B m (D (m+L)*C)):=by ring
      _≤ η * β m C:=mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
  · intro m C D' f g hC hD' hf hg hbf hbg hbf' hbg' hfg
    have hfs:=contDiffOn_univ.mp hf
    have hgs:=contDiffOn_univ.mp hg
    have hDC:1≤ D (m+L)*C:=one_le_mul_of_one_le_of_one_le (hD _) hC
    have hl (i:A.centers):=hdiff i m (D (m+L)*C) (D (m+L)*D') _ _ hDC
      (mul_nonneg (zero_le_one.trans (hD _)) hD') (hf0 f hfs i) (hf0 g hgs i)
      (hb0 f hfs hbf i) (hb0 g hgs hbg i)
      (hd (m+L) i f s C hs hs1 (zero_le_one.trans hC) hfs hbf')
      (hd (m+L) i g s C hs hs1 (zero_le_one.trans hC) hgs hbg')
      (by rw [← A.zPM]; exact
        hd (m+L) i (f-g) s D' hs hs1 hD' (hfs.sub hgs) hfg)
    have hnon:0≤ K m (D (m+L)*C) * η * (D (m+L)*D'):=
      mul_nonneg (mul_nonneg (zero_le_one.trans (hK _ _ hDC)) hη.le)
        (mul_nonneg (zero_le_one.trans (hD _)) hD')
    have hb:=he m (fun i=>μ i (A.zaw i (A.zdt f)) -
      μ i (A.zaw i (A.zdt g))) s _ hs hs1 hnon
      (fun i=>(hsm i _ (hf0 f hfs i) (hb0 f hfs hbf i)).sub
        (hsm i _ (hf0 g hgs i) (hb0 g hgs hbg i))) hl
    rw [← A.zRm μ] at hb
    have hsec:=(hms f hfs hbf).sub_section (hms g hgs hbg)
    have henc:=A.zk1 hsec hs (mul_nonneg (hE m) hnon) hb
    rw [A.zq4] at henc
    apply henc.mono_const
    calc
      _=(E m * K m (D (m+L)*C) * D (m+L)) * η * D':=by ring
      _≤ κ m C * η * D':=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le) hD'
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open Set Manifold Bundle zae zai
open JP (Base)
open JP.Perturbation
local instance Xc3:NormedAddCommGroup TF:=inferInstance
local instance Xc4:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xc1: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xc2: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZmU
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {G:A.centers→ Base→ JP.Space}
    {hG: ∀ i,ContDiff ℝ ∞ (G i)} {φ:A.centers→ Fin 3→ Base→ ℝ}
    {K:A.centers→ Fin 3→ TopologicalSpace.Compacts Base}
    {c: ∀ i j,zau (P i) ε (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hphase: ∀ i j,zaB (φ i j)=za5 (w i j • (Q i).ξ j))
    (hcutoff: ∀ i j x,x∈ (c i j).e.source→
      (d i j).cutoff ((c i j).e x)=A.zaY i x / w i j)
    (hform: ∀ i j x,x∈ (c i j).e.source→ (d i j).form ((c i j).e x)=(Q i).Q j)
    (hsupport: ∀ i j,tsupport (A.zaY i) ⊆ (c i j).e.source)
    (u: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hsym: ∀ p v v',u p v v'=u p v' v)
    (hball: ∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))
    {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ):
    A.zba (fun i=>zhe (P i) ε (G i) (φ i)
      (fun j=>(d i j).zcj hρ δ q (A.zaw i u)) τ 0)=
        δ^2 • (u + A.zgj (fun i=>zez (n:=n i) (ι:=Fin 3) (P:=P i) (ε:=ε) (τ:=τ) (s:=s) (G:=G i) (hG:=hG i) (φ:=φ i) (K:=K i) (c:=c i) (r:=r i) (ρ:=ρ) (R:=R) (reference:=reference i) (d i) hρ δ q) u):=by
  have hleading (i:A.centers):
      zlb (n:=n i) (ι:=Fin 3) (P:=P i) (ε:=ε) (τ:=τ) (s:=s) (G:=G i) (hG:=hG i) (φ:=φ i) (K:=K i) (c:=c i) (r:=r i) (ρ:=ρ) (R:=R) (reference:=reference i) (d i) hρ (A.zaw i u)=A.zq5 u i:=by
    rw [zR8 (d i) hρ (A.zaY i) (Q i) (w i)
      (hw i) (hphase i) (hcutoff i) (hform i) (hsupport i)
      (A.zkg i hu) (hball i)]
    funext x
    exact (A.zHg i u x).symm
  have he:(fun i=>zhe (P i) ε (G i) (φ i)
      (fun j=>(d i j).zcj hρ δ q (A.zaw i u)) τ 0)=
      δ^2 • (A.zq5 u +
        (fun i=>zez (n:=n i) (ι:=Fin 3) (P:=P i) (ε:=ε) (τ:=τ) (s:=s) (G:=G i) (hG:=hG i) (φ:=φ i) (K:=K i) (c:=c i) (r:=r i) (ρ:=ρ) (R:=R) (reference:=reference i) (d i) hρ δ q (A.zaw i u))):=by
    funext i
    rw [zIK (d i) hρ hδ hτ q,hleading i]
    rfl
  rw [he,A.zx0,A.zh9,A.zHj u hsym]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open Set Manifold Bundle zae zai WE zbx
open JP (Base)
open JP.Perturbation
local instance XBc:NormedAddCommGroup TF:=inferInstance
local instance XBd:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XBb: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XBe (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ziV
    {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    {s C:ℝ} {m:ℕ}
    (hb:A.TW s m C u) (a:ℝ):
    A.TW s m (|a| * C) (a • u):=by
  intro i
  have hb':=(hb i).const_smul uniqueDiffOn_univ
    (A.zgW A.zap A.zb1 i hu).contDiffOn a
  change SR.WE.WB univ s m (|a| * C) (A.zcd A.zap i (a • u))
  rw [A.zIu]
  exact hb'
lemma ZmW
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hphase: ∀ i j,zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j))
    (hcutoff: ∀ i j x,x∈ ((d i).solver j).e.source→
      ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)
    (hform: ∀ i j x,x∈ ((d i).solver j).e.source→
      ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)
    (hsupport: ∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source)
    (u: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hsym: ∀ x v v',u x v v'=u x v' v)
    (hball: ∀ i,zaW univ (reference i) (r i) (A.zaw i u))
    {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ):
    A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u))=
      δ^2 • (u + A.zgj (fun i=>(d i).mean hρ δ q) u):=
  A.ZmU (fun i=>(d i).data) hρ Q w hw hphase hcutoff hform hsupport
    u hu hsym hball hδ hτ q
lemma zR7
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hphase: ∀ i j,zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j))
    (hcutoff: ∀ i j x,x∈ ((d i).solver j).e.source→
      ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)
    (hform: ∀ i j x,x∈ ((d i).solver j).e.source→
      ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)
    (hsupport: ∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source)
    (u H: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hH:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (H x)))
    (hsym: ∀ x v v',u x v v'=u x v' v)
    (hball: ∀ i,zaW univ (reference i) (r i) (A.zaw i u))
    {δ C:ℝ} {m:ℕ} (hδ:δ≠ 0) (hτ:τ≠ 0)
    (q:ℕ)
    (hb:A.TW s m C
      (u + A.zgj (fun i=>(d i).mean hρ δ q) u - H)):
    A.TW s m (δ^2*C)
      (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H):=by
  have hm:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zgj (fun i=>(d i).mean hρ δ q) u x)):=
    A.zmn (fun i=>(d i).zAi hρ δ q _)
  have hr:=(hu.add_section hm).sub_section hH
  rw [A.ZmW d hρ Q w hw hphase hcutoff hform hsupport
    u hu hsym hball hδ hτ q,← smul_sub]
  have hh:=A.ziV hr hb (δ^2)
  rw [abs_of_nonneg (sq_nonneg δ)] at hh
  exact hh
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE zbx
open JP (Base)
local instance Xjz:NormedAddCommGroup TF:=inferInstance
local instance XjA:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xjx: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xjy: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zPV {r₀ r:ℝ} (hgap:r₀ < r)
    {L:ℕ} {B K:ℕ→ ℝ→ ℝ} {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m)
    (steps:ℕ):
    ∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧ ∀ s:ℝ,0 < s→
      ∀ reference H: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r₀)→
      (∀ m,A.TW s m (C m) H)→
      ∀ η:ℝ,0 < η→ η≤ η₀→
      ∀ T:(∀ x:M,CT x)→ ∀ x:M,CT x,
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy T)) B K→
      ∀ j≤ steps,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (A.zfz H T j x))∧
        zaW univ (A.zaC reference) r (A.zaC (A.zfz H T j))∧
        (∀ m,A.TW s m (zdy L C B j m) (A.zfz H T j))∧
        (∀ m,A.TW s m (zdR L C B K j m * η ^ (j + 1))
          (A.zfz H T j + T (A.zfz H T j) - H)):=by
  obtain ⟨η₀,hη₀,hη₁,ht⟩:=zXh
    (E:=Base) (F:=A.centers→ TF) (B:=B) (K:=K) hgap hC steps
  refine ⟨η₀,hη₀,hη₁,?_⟩
  intro s hs reference H hH hH0 hbH η hη hsmall T hm j hj
  have henc:=A.zop hH
  obtain ⟨ha,hb,hc,hd⟩:=ht univ uniqueDiffOn_univ s hs.le
    (A.zaC reference) (A.zaC H) henc.contDiffOn (fun x _=>hH0 x)
    (fun m=>A.zk1 hH hs (zero_le_one.trans (hC m)) (hbH m))
    _ hm η hη hsmall j hj
  rw [znt hη.ne'] at ha hb hc hd
  rw [zlw hη.ne'] at hd
  have htrial:ContDiff ℝ ∞ (zfc (A.zaC H) (A.zfy T) j):=
    contDiffOn_univ.mp ha
  have hmean:ContDiff ℝ ∞ (A.zfy T
      (zfc (A.zaC H) (A.zfy T) j)):=by
    have hh:=hm.smooth η hη (hsmall.trans hη₁) _ ha hb
    rw [zlw hη.ne'] at hh
    exact contDiffOn_univ.mp hh
  have hres:ContDiff ℝ ∞ (A.zaC
      (A.zfz H T j + T (A.zfz H T j) - H)):=by
    rw [A.zHa]
    exact (htrial.add hmean).sub henc
  refine ⟨A.zxX htrial,?_,?_,?_⟩
  · rw [A.zvk]
    exact hb
  · intro m
    apply A.zG9 (by rw [A.zvk]; exact htrial) hs.le
      (zero_le_one.trans (znk hC hm.B_pos j m))
    rw [A.zvk]
    exact hc m
  · intro m
    apply A.zG9 hres hs.le
      (mul_nonneg (zzr hC hm.B_pos hm.K_pos j m) (pow_nonneg hη.le _))
    rw [A.zHa]
    exact hd m
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zPK (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x)
    (hH: ∀ p v w,H p v w=H p w v)
    (hT: ∀ u,(∀ p v w,u p v w=u p w v)→ ∀ p v w,T u p v w=T u p w v)
    (j:ℕ): ∀ p v w,A.zfz H T j p v w=A.zfz H T j p w v:=by
  induction j with
  | zero=>simpa only [A.ZUs] using hH
  | succ j ih=>
    rw [A.ZUr]
    intro p v w
    change H p v w - T (A.zfz H T j) p v w=
      H p w v - T (A.zfz H T j) p w v
    rw [hH p v w,hT _ ih p v w]
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
open JP.Perturbation
local instance XG1:NormedAddCommGroup TF:=inferInstance
local instance XG2:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XG0: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zh0
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x))) (q:ℕ):
    let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (A.zeR*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ {ε τ:ℝ} {s:ℝ≥0}
        (d: ∀ i,zcs (P i) ε τ s (A.zeR*r) ρ R (A.zaw i reference)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ / s + ε / τ ^ loss≤ 1→ ∀ δ:ℝ,0 < δ→
      zdd univ s (A.zaC reference) r L
        (zee (τ / s + ε / τ ^ loss)
          (A.zfy (A.zgj (fun i=>(d i).mean hρ δ q)))) β κ:=by
  classical
  dsimp only
  let Ls:=fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1)
  let L:=Finset.univ.sup Ls
  let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
  choose B K hlocal using fun i:A.centers=>ZVG (R:=R) (p i) hρ q
  let B':=fun m C=>1 + ∑ i:A.centers,max 1 (B i m C)
  let K':=fun m C=>1 + ∑ i:A.centers,max 1 (K i m C)
  have hB (m:ℕ) (C:ℝ) (_:1≤ C):1≤ B' m C:=by
    have hn:0≤ ∑ i:A.centers,max 1 (B i m C):=
      Finset.sum_nonneg (fun _ _=>zero_le_one.trans (le_max_left _ _))
    change 1≤ 1 + ∑ i:A.centers,max 1 (B i m C)
    linarith
  have hK (m:ℕ) (C:ℝ) (_:1≤ C):1≤ K' m C:=by
    have hn:0≤ ∑ i:A.centers,max 1 (K i m C):=
      Finset.sum_nonneg (fun _ _=>zero_le_one.trans (le_max_left _ _))
    change 1≤ 1 + ∑ i:A.centers,max 1 (K i m C)
    linarith
  have hBle (i:A.centers) (m:ℕ) (C:ℝ):B i m C≤ B' m C:=by
    have h:=Finset.single_le_sum (s:=(Finset.univ:Finset A.centers))
      (f:=fun j=>max 1 (B j m C)) (fun _ _=>zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ i)
    change B i m C≤ 1 + ∑ j:A.centers,max 1 (B j m C)
    linarith [le_max_right 1 (B i m C)]
  have hKle (i:A.centers) (m:ℕ) (C:ℝ):K i m C≤ K' m C:=by
    have h:=Finset.single_le_sum (s:=(Finset.univ:Finset A.centers))
      (f:=fun j=>max 1 (K j m C)) (fun _ _=>zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ i)
    change K i m C≤ 1 + ∑ j:A.centers,max 1 (K j m C)
    linarith [le_max_right 1 (K i m C)]
  have hall:=A.zRl reference href L B' K' hB hK
  intro r hr
  obtain ⟨hball,β,κ,hm⟩:=hall r hr
  refine ⟨hball,β,κ,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  let η:=τ / s + ε / τ ^ loss
  have hη:0 < η:=add_pos_of_pos_of_nonneg (div_pos hτ hs)
    (div_nonneg hε (pow_nonneg hτ.le _))
  have hηle (i:A.centers):τ / s + ε / τ ^ zaK (P i)≤ η:=by
    change τ / s + ε / τ ^ zaK (P i)≤ τ / s + ε / τ ^ loss
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    apply pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
    exact Finset.le_sup (f:=fun i:A.centers=>zaK (P i)) (Finset.mem_univ i)
  have hηi (i:A.centers):0 < τ / s + ε / τ ^ zaK (P i):=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  have hL (i:A.centers):Ls i≤ L:=Finset.le_sup (Finset.mem_univ i)
  have hmi (i:A.centers):=hlocal i (d i) (hd i) hτ hs hτs hs1 hε hε1
    ((hηle i).trans hsmall) δ hδ
  apply hm hs hs1 η hη (fun i=>(d i).mean hρ δ q)
  · intro i f _ _
    exact (d i).zAi hρ δ q f
  · intro i m C f hC hf hb hbf
    have hh:=(hmi i).value _ (hηi i) ((hηle i).trans hsmall) m C f hC hf.contDiffOn hb
      (hbf.zaH (Nat.add_le_add_left (hL i) m))
    rw [zlw (hηi i).ne'] at hh
    apply hh.mono_const
    calc
      _≤ η * B i m C:=mul_le_mul_of_nonneg_right (hηle i)
        (zero_le_one.trans ((hmi i).B_pos m C hC))
      _≤ _:=mul_le_mul_of_nonneg_left (hBle i m C) hη.le
  · intro i m C D f g hC hD hf hg hbf hbg hbf' hbg' hdiff
    have hh:=(hmi i).difference _ (hηi i) ((hηle i).trans hsmall) m C D f g hC hD
      hf.contDiffOn hg.contDiffOn hbf hbg
      (hbf'.zaH (Nat.add_le_add_left (hL i) m))
      (hbg'.zaH (Nat.add_le_add_left (hL i) m))
      (hdiff.zaH (Nat.add_le_add_left (hL i) m))
    rw [zlw (hηi i).ne'] at hh
    apply hh.mono_const
    apply mul_le_mul_of_nonneg_right _ hD
    exact mul_le_mul (hKle i m C) (hηle i)
      (hηi i).le (zero_le_one.trans (hK m C hC))
lemma ZhZ
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x))) (q:ℕ):
    let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    ∃ D₀:ℝ,1≤ D₀∧ ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (D₀*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ {ε τ:ℝ} {s:ℝ≥0}
        (d: ∀ i,zcs (P i) ε τ s (D₀*r) ρ R (A.zaw i reference)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ / s + ε / τ ^ loss≤ 1→ ∀ δ:ℝ,0 < δ→
      zdd univ s (A.zaC reference) r L
        (zee (τ / s + ε / τ ^ loss)
          (A.zfy (A.zgj (fun i=>(d i).mean hρ δ q)))) β κ:=by
  exact ⟨A.zeR,A.zw8,
    A.Zh0 (R:=R) p hρ reference href q⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open zae zai WE zbx
open JP (Base)
open JP.Perturbation
local instance XAx:NormedAddCommGroup TF:=inferInstance
local instance XAy:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAw: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zdq
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i))
    {r₁ ρ R:ℝ} (hr₁:0 < r₁) (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0) (q:ℕ):
    let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    ∃ r D₀:ℝ,0 < r∧1≤ D₀∧D₀*r≤ r₁∧
      ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→ ∀ steps:ℕ,
      ∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ (ε τ:ℝ),0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→ τ/s + ε/τ^loss≤ η₀→
      ∀ d: ∀ i,zcs (P i) ε τ s (D₀*r) ρ R (A.zaw i reference),
        (∀ i,(d i).Fits (p i))→
        (∀ i j,zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j))→
        (∀ i j x,x∈ ((d i).solver j).e.source→
          ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)→
        (∀ i j x,x∈ ((d i).solver j).e.source→
          ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)→
        (∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source)→
      ∀ δ:ℝ,0 < δ→ ∀ j≤ steps,∃ u: ∀ x:M,CT x,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (u x))∧
        (∀ x v v',u x v v'=u x v' v)∧
        zaW univ (A.zaC reference) r (A.zaC u)∧
        (∀ i,zaW univ (A.zaw i reference) (D₀*r) (A.zaw i u))∧
        (∀ m,A.TW s m (zdy L C β j m) u)∧
        (∀ m,A.TW s m
          (δ^2 * (zdR L C β κ j m * (τ/s + ε/τ^loss)^(j+1)))
          (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H)):=by
  obtain ⟨D₀,hD₀,hall⟩:=A.ZhZ (R:=R) p hρ reference href q
  have hDpos:0 < D₀:=zero_lt_one.trans_le hD₀
  let r:=r₁/(2*D₀)
  have hr:0 < r:=div_pos hr₁ (mul_pos (by norm_num) hDpos)
  have hDr:D₀*r=r₁/2:=by dsimp [r]; field_simp
  obtain ⟨hball,β,κ,hm⟩:=hall r hr.le
  refine ⟨r,D₀,hr,hD₀,?_,β,κ,?_⟩
  · rw [hDr]
    linarith
  · intro C hC steps
    obtain ⟨η₀,hη₀,hη₁,htall⟩:=A.zPV
      (by linarith:r/2 < r) hC steps (B:=β) (K:=κ)
    refine ⟨η₀,hη₀,hη₁,?_⟩
    intro s hs hs1 H hH hsym hH0 hHC ε τ hτ hτs hε hε1 hsmall d hfit hphase hcut hform hsup δ hδ j hj
    have hη:0 < τ/s + ε/τ^(Finset.univ.sup (fun i:A.centers=>zaK (P i))):=
      add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
    obtain ⟨hu,hb,hsize,herror⟩:=htall s hs reference H hH hH0 hHC _ hη hsmall _
      (hm d hfit hτ hs hτs hs1 hε hε1 (hsmall.trans hη₁) δ hδ) j hj
    have hsymu:=A.zPK H (A.zgj (fun i=>(d i).mean hρ δ q)) hsym
      (fun u _=>A.zH7 _ u) j
    have hlocal (i:A.centers):=hball _ (A.zop hu) hb i
    simp only [A.zlC] at hlocal
    refine ⟨_,hu,hsymu,hb,hlocal,hsize,?_⟩
    intro m
    exact A.zR7 d hρ Q w hw hphase hcut hform hsup
      _ H hu hH hsymu hlocal hδ.ne' hτ.ne' q (herror m)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zs4 (i j:A.centers) (x:Base):ℝ:=
  (A.outer j ((chart (i:M)).symm x)) ^ 2
lemma ZU4 (i j:A.centers):
    ContDiffOn ℝ ∞ (A.zs4 i j) (chart (i:M)).target:=by
  exact ((A.outer_smooth j).comp_contMDiffOn
    (zd1 (i:M))).contDiffOn.pow 2
lemma zxa (i:A.centers) {p:M}
    (hp:A.weight i p≠ 0):
    A.outer i=ᶠ[𝓝 p] (fun _=>1):=by
  have hn: ∀ᶠ q in 𝓝 p,A.weight i q≠ 0:=
    (isOpen_ne.preimage (A.weight_smooth i).continuous).mem_nhds hp
  filter_upwards [hn] with q hq
  exact A.outer_one i q (subset_tsupport (A.weight i) hq)
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ZiC (i j:A.centers) (G:M→ V)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    A.zay j G (transition (i:M) (j:M) x)=
      A.zs4 i j x • A.zay i G x:=by
  have hi:x∈ (chart (i:M)).target:=hx.1
  have hj:transition (i:M) (j:M) x∈ (chart (j:M)).target:=
    (chart (j:M)).map_source hx.2
  have he:(chart (j:M)).symm (transition (i:M) (j:M) x)=
      (chart (i:M)).symm x:=
    (chart (j:M)).left_inv hx.2
  simp only [zay,localize,indicator_of_mem hi,indicator_of_mem hj,
    he,ho,one_pow,one_smul,zs4]
lemma ZW1 (i j:A.centers) (G:M→ V)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (hw:A.weight i ((chart (i:M)).symm x)≠ 0):
    (fun y=>A.zay j G (transition (i:M) (j:M) y))=ᶠ[𝓝 x]
      (fun y=>A.zs4 i j y • A.zay i G y):=by
  have ho:=(A.zxa i hw).comp_tendsto
    ((chart (i:M)).continuousAt_symm hx.1)
  filter_upwards [(transition (i:M) (j:M)).open_source.mem_nhds hx,ho]
    with y hy hoy
  exact A.ZiC i j G hy hoy
lemma ZCr (i j:A.centers) (G:M→ Space)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    A.zaj j G (transition (i:M) (j:M) x)=
      A.zs4 i j x • A.zaj i G x:=by
  change sC (A.zay j G (transition (i:M) (j:M) x))=_
  rw [A.ZiC i j G hx ho]
  exact map_smul sC _ _
lemma ZCs (i j:A.centers) (G:M→ Space)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (hw:A.weight i ((chart (i:M)).symm x)≠ 0):
    (fun y=>A.zaj j G (transition (i:M) (j:M) y))=ᶠ[𝓝 x]
      (fun y=>A.zs4 i j y • A.zaj i G y):=by
  filter_upwards [A.ZW1 i j G hx hw] with y hy
  change sC (A.zay j G (transition (i:M) (j:M) y))=_
  rw [hy]
  exact map_smul sC _ _
lemma ZXI (i j:A.centers) (G:M→ Space)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source):
    (A.weight i ((chart (i:M)).symm x)) ^ 2 •
        A.zaj j G (transition (i:M) (j:M) x)=
      (A.weight i ((chart (i:M)).symm x)) ^ 2 •
        (A.zs4 i j x • A.zaj i G x):=by
  by_cases hw:A.weight i ((chart (i:M)).symm x)=0
  · simp only [hw,zero_pow (by decide:2≠ 0),zero_smul]
  · rw [A.ZCr i j G hx
      (A.outer_one i _ (subset_tsupport (A.weight i) hw))]
lemma Zo4 (i j:A.centers) {K:Set Base}
    (hK:IsCompact K) (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ a:Base→ ℝ,ContDiff ℝ ∞ a∧EqOn a (A.zs4 i j) U∧
        (∀ (G:M→ Space) (x:Base),x∈ U→
          (A.weight i ((chart (i:M)).symm x)) ^ 2 •
              A.zaj j G (transition (i:M) (j:M) x)=
            (A.weight i ((chart (i:M)).symm x)) ^ 2 • (a x • A.zaj i G x))∧
        (∀ (G:M→ Space) (x:Base),x∈ U→
          A.weight i ((chart (i:M)).symm x)≠ 0→
            (fun y=>A.zaj j G (transition (i:M) (j:M) y))=ᶠ[𝓝 x]
              (fun y=>a y • A.zaj i G y)):=by
  obtain ⟨U,hU,hKU,hUe,a,ha,he⟩:=zax.zfT hK
    (transition (i:M) (j:M)).open_source hKe
    ((A.ZU4 i j).mono (fun _ hx=>hx.1))
  refine ⟨U,hU,hKU,hUe,a,ha,he,?_,?_⟩
  · intro G x hx
    rw [he hx]
    exact A.ZXI i j G (hUe hx)
  · intro G x hx hw
    filter_upwards [A.ZCs i j G (hUe hx) hw,
      hU.mem_nhds hx] with y hy hyU
    rw [he hyU]
    exact hy
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base)
open zae
local instance XGM:NormedAddCommGroup TF:=inferInstance
local instance XGN:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XGL: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zPC (i j:A.centers) (f:Base→ TF)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    A.zbw i (A.zaL A.zap j f) x=
      A.outer j ((chart (i:M)).symm x) •
        zdx (A.zpK A.zap i j x
          (f (transition (i:M) (j:M) x))):=by
  have hi:x∈ (chart (i:M)).target:=hx.1
  have hread:=congrFun
    (A.zRK A.zap A.zb1 i j (A.outer i) f) x
  have hcut:localize (i:M) (A.outer i) (A.outer j) x=
      A.outer j ((chart (i:M)).symm x):=by
    simp only [localize,indicator_of_mem hi,ho,one_pow,one_smul]
  change zdx (A.zhr A.zap i (A.outer i)
    (A.zaL A.zap j f) x)=_
  rw [hread,hcut,map_smul]
public def zx1 (i j:A.centers) (x:Base):Tensor→L[ℝ] Tensor:=
  A.outer j ((chart (i:M)).symm x) •
    zdx.comp ((A.zpK A.zap i j x).comp zaU)
lemma ZUC (i j:A.centers):
    ContDiffOn ℝ ∞ (A.zx1 i j)
      (transition (i:M) (j:M)).source:=by
  have hB:=A.zIw A.zap A.zb1 i j
  have hleft:ContDiffOn ℝ ∞ (fun _:Base=>zdx)
      (transition (i:M) (j:M)).source:=contDiffOn_const
  have hright:ContDiffOn ℝ ∞ (fun _:Base=>zaU)
      (transition (i:M) (j:M)).source:=contDiffOn_const
  have ha:ContDiffOn ℝ ∞ (fun x:Base=>A.outer j ((chart (i:M)).symm x))
      (chart (i:M)).target:=
    ((A.outer_smooth j).comp_contMDiffOn (zd1 (i:M))).contDiffOn
  exact (ha.mono (fun _ hx=>hx.1)).smul (hleft.clm_comp (hB.clm_comp hright))
lemma Zhq (i j:A.centers) (f:Base→ Tensor)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    A.zbw i
        (A.zaL A.zap j (fun y=>zaU (f y))) x=
      A.zx1 i j x (f (transition (i:M) (j:M) x)):=by
  rw [A.zPC i j _ hx ho]
  rfl
lemma ZX5 (i j:A.centers) (f:Base→ Tensor)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source):
    (A.weight i ((chart (i:M)).symm x)) ^ 2 •
        A.zbw i
          (A.zaL A.zap j (fun y=>zaU (f y))) x=
      (A.weight i ((chart (i:M)).symm x)) ^ 2 •
        A.zx1 i j x (f (transition (i:M) (j:M) x)):=by
  by_cases hw:A.weight i ((chart (i:M)).symm x)=0
  · simp only [hw,zero_pow (by decide:2≠ 0),zero_smul]
  · rw [A.Zhq i j f hx
      (A.outer_one i _ (subset_tsupport (A.weight i) hw))]
lemma zTk (i j:A.centers) {K:Set Base}
    (hK:IsCompact K) (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ L:Base→ Tensor→L[ℝ] Tensor,ContDiff ℝ ∞ L∧
        EqOn L (A.zx1 i j) U∧
        (∀ (f:Base→ Tensor) (x:Base),x∈ U→
          (A.weight i ((chart (i:M)).symm x)) ^ 2 •
              A.zbw i
                (A.zaL A.zap j (fun y=>zaU (f y))) x=
            (A.weight i ((chart (i:M)).symm x)) ^ 2 •
              L x (f (transition (i:M) (j:M) x))):=by
  obtain ⟨U,hU,hKU,hUe,L,hL,he⟩:=zax.zfT hK
    (transition (i:M) (j:M)).open_source hKe
    (A.ZUC i j)
  refine ⟨U,hU,hKU,hUe,L,hL,he,?_⟩
  intro f x hx
  rw [he hx]
  exact A.ZX5 i j f (hUe hx)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
public def zrN (i:A.centers) (j:B.centers) (x:Base):ℝ:=
  (B.outer j ((chart (i:M)).symm x)) ^ 2
lemma Zs0 (i:A.centers) (j:B.centers):
    ContDiffOn ℝ ∞ (A.zrN B i j) (chart (i:M)).target:=by
  exact ((B.outer_smooth j).comp_contMDiffOn
    (zd1 (i:M))).contDiffOn.pow 2
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zUU (i:A.centers) (j:B.centers) (G:M→ V)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    B.zay j G (transition (i:M) (j:M) x)=
      A.zrN B i j x • A.zay i G x:=by
  have hi:x∈ (chart (i:M)).target:=hx.1
  have hj:transition (i:M) (j:M) x∈ (chart (j:M)).target:=
    (chart (j:M)).map_source hx.2
  have he:(chart (j:M)).symm (transition (i:M) (j:M) x)=
      (chart (i:M)).symm x:=
    (chart (j:M)).left_inv hx.2
  simp only [zay,localize,indicator_of_mem hi,indicator_of_mem hj,
    he,ho,one_pow,one_smul,zrN]
lemma Zs1 (i:A.centers) (j:B.centers) (G:M→ V)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (hw:A.weight i ((chart (i:M)).symm x)≠ 0):
    (fun y=>B.zay j G (transition (i:M) (j:M) y))=ᶠ[𝓝 x]
      (fun y=>A.zrN B i j y • A.zay i G y):=by
  have ho:=(A.zxa i hw).comp_tendsto
    ((chart (i:M)).continuousAt_symm hx.1)
  filter_upwards [(transition (i:M) (j:M)).open_source.mem_nhds hx,ho]
    with y hy hoy
  exact A.zUU B i j G hy hoy
lemma ZsR (i:A.centers) (j:B.centers) (G:M→ Space)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    B.zaj j G (transition (i:M) (j:M) x)=
      A.zrN B i j x • A.zaj i G x:=by
  change sC (B.zay j G (transition (i:M) (j:M) x))=_
  rw [A.zUU B i j G hx ho]
  exact map_smul sC _ _
lemma ZsS (i:A.centers) (j:B.centers) (G:M→ Space)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (hw:A.weight i ((chart (i:M)).symm x)≠ 0):
    (fun y=>B.zaj j G (transition (i:M) (j:M) y))=ᶠ[𝓝 x]
      (fun y=>A.zrN B i j y • A.zaj i G y):=by
  filter_upwards [A.Zs1 B i j G hx hw] with y hy
  change sC (B.zay j G (transition (i:M) (j:M) y))=_
  rw [hy]
  exact map_smul sC _ _
lemma Zs2 (i:A.centers) (j:B.centers) (G:M→ Space)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source):
    (A.weight i ((chart (i:M)).symm x)) ^ 2 •
        B.zaj j G (transition (i:M) (j:M) x)=
      (A.weight i ((chart (i:M)).symm x)) ^ 2 •
        (A.zrN B i j x • A.zaj i G x):=by
  by_cases hw:A.weight i ((chart (i:M)).symm x)=0
  · simp only [hw,zero_pow (by decide:2≠ 0),zero_smul]
  · rw [A.ZsR B i j G hx
      (A.outer_one i _ (subset_tsupport (A.weight i) hw))]
lemma ZsN (i:A.centers) (j:B.centers) {K:Set Base}
    (hK:IsCompact K) (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ a:Base→ ℝ,ContDiff ℝ ∞ a∧EqOn a (A.zrN B i j) U∧
        (∀ (G:M→ Space) (x:Base),x∈ U→
          (A.weight i ((chart (i:M)).symm x)) ^ 2 •
              B.zaj j G (transition (i:M) (j:M) x)=
            (A.weight i ((chart (i:M)).symm x)) ^ 2 • (a x • A.zaj i G x))∧
        (∀ (G:M→ Space) (x:Base),x∈ U→
          A.weight i ((chart (i:M)).symm x)≠ 0→
            (fun y=>B.zaj j G (transition (i:M) (j:M) y))=ᶠ[𝓝 x]
              (fun y=>a y • A.zaj i G y)):=by
  obtain ⟨U,hU,hKU,hUe,a,ha,he⟩:=zax.zfT hK
    (transition (i:M) (j:M)).open_source hKe
    ((A.Zs0 B i j).mono (fun _ hx=>hx.1))
  refine ⟨U,hU,hKU,hUe,a,ha,he,?_,?_⟩
  · intro G x hx
    rw [he hx]
    exact A.Zs2 B i j G (hUe hx)
  · intro G x hx hw
    filter_upwards [A.ZsS B i j G (hUe hx) hw,
      hU.mem_nhds hx] with y hy hyU
    rw [he hyU]
    exact hy
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base)
open zae
local instance Xgq:NormedAddCommGroup TF:=inferInstance
local instance Xgr:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xgo: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
public def zDF (i:A.centers) (j:B.centers) (x:Base):Tensor→L[ℝ] Tensor:=
  B.outer j ((chart (i:M)).symm x) •
    zdx.comp ((((B.zap j).coordChangeL ℝ (A.zap i)
      ((chart (i:M)).symm x)):TF→L[ℝ] TF).comp zaU)
lemma ZsY (i:A.centers) (j:B.centers):
    ContDiffOn ℝ ∞ (A.zDF B i j)
      (transition (i:M) (j:M)).source:=by
  have hB:ContDiffOn ℝ ∞
      (fun x=>((B.zap j).coordChangeL ℝ (A.zap i) ((chart (i:M)).symm x):TF→L[ℝ] TF))
      (transition (i:M) (j:M)).source:=by
    apply ContMDiffOn.contDiffOn
    apply (contMDiffOn_coordChangeL (B.zap j) (A.zap i)).comp
      ((zd1 (i:M)).mono (fun _ hx=>hx.1))
    intro x hx
    exact ⟨B.zb1 j hx.2,A.zb1 i ((chart (i:M)).map_target hx.1)⟩
  have ha:ContDiffOn ℝ ∞ (fun x:Base=>B.outer j ((chart (i:M)).symm x))
      (chart (i:M)).target:=
    ((B.outer_smooth j).comp_contMDiffOn (zd1 (i:M))).contDiffOn
  have hl:ContDiffOn ℝ ∞ (fun _:Base=>zdx)
      (transition (i:M) (j:M)).source:=contDiffOn_const
  have hr:ContDiffOn ℝ ∞ (fun _:Base=>zaU)
      (transition (i:M) (j:M)).source:=contDiffOn_const
  exact (ha.mono (fun _ hx=>hx.1)).smul (hl.clm_comp (hB.clm_comp hr))
lemma ZsW (i:A.centers) (j:B.centers) (f:Base→ Tensor)
    {x:Base} (hx:x∈ (transition (i:M) (j:M)).source)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    A.zbw i (B.zaL B.zap j (fun y=>zaU (f y))) x=
      A.zDF B i j x (f (transition (i:M) (j:M) x)):=by
  have hxt:x∈ (chart (i:M)).target:=hx.1
  have hbi:=A.zb1 i ((chart (i:M)).map_target hx.1)
  have hj:(chart (i:M)).symm x∈ (chart (j:M)).source:=hx.2
  have hbj:=B.zb1 j hj
  simp only [zbw,Function.comp_apply,zhr,zdm,localize,
    indicator_of_mem hxt,zaL,map_smul,ho,one_pow,one_smul]
  rw [(A.zap i).continuousLinearMapAt_apply_of_mem ℝ hbi,
    (B.zap j).symmL_apply (R:=ℝ) hbj,
    ← (B.zap j).coordChangeL_apply (R:=ℝ) (A.zap i) ⟨hbj,hbi⟩]
  rfl
lemma ZsX (i:A.centers) (j:B.centers) (f:Base→ TF)
    {x:Base} (hx:x∈ (chart (i:M)).target)
    (hz:B.outer j ((chart (i:M)).symm x)=0):
    A.zbw i (B.zaL B.zap j f) x=0:=by
  simp only [zbw,Function.comp_apply,zhr,localize,
    indicator_of_mem hx,zdm,zaL,hz,zero_smul,map_zero,smul_zero]
lemma ZsQ (i:A.centers) (j:B.centers) {K:Set Base}
    (hK:IsCompact K) (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ L:Base→ Tensor→L[ℝ] Tensor,ContDiff ℝ ∞ L∧
        EqOn L (A.zDF B i j) U:=
  zax.zfT hK (transition (i:M) (j:M)).open_source hKe
    (A.ZsY B i j)
public def zJ9 (i:A.centers) (j:B.centers):Set Base:=
  (chart (i:M)) '' (tsupport (A.weight i) ∩ tsupport (B.outer j))
variable [CompactSpace M]
lemma zKa (i:A.centers) (j:B.centers):
    IsCompact (A.zJ9 B i j):=
  ((isClosed_tsupport (A.weight i)).inter (isClosed_tsupport (B.outer j))).isCompact.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (fun _ hx=>A.weight_support i hx.1))
omit [CompactSpace M] in
lemma zUT (i:A.centers) (j:B.centers):
    A.zJ9 B i j ⊆ (transition (i:M) (j:M)).source:=by
  rintro x ⟨p,⟨hp,hq⟩,rfl⟩
  have hp':=A.weight_support i hp
  refine ⟨(chart (i:M)).map_source hp',?_⟩
  change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
  rw [(chart (i:M)).left_inv hp']
  exact B.outer_support j hq
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance Xgk:NormedAddCommGroup TF:=inferInstance
local instance Xgl:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xgi: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xgj: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsZ (i:B.centers) (j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ TF) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→
      WE.WB univ s m C h→
      WE.WB univ s m (D*C)
        (B.zcd B.zap i (A.zaL A.zap j h)):=by
  let L:Base→ TF→L[ℝ] TF:=fun x=>
    (A.zap j).coordChangeL ℝ (B.zap i) ((chart (i:M)).symm x)
  have hL:ContDiffOn ℝ ∞ L (transition (i:M) (j:M)).source:=by
    apply ContMDiffOn.contDiffOn
    apply (contMDiffOn_coordChangeL (A.zap j) (B.zap i)).comp
      ((zd1 (i:M)).mono (fun _ hx=>hx.1))
    intro x hx
    have hj:(chart (i:M)).symm x∈ (chart (j:M)).source:=hx.2
    exact ⟨A.zb1 j hj,B.zb1 i ((chart (i:M)).map_target hx.1)⟩
  have heq (h:Base→ TF):
      B.zcd B.zap i (A.zaL A.zap j h)=
        fun x=>localize (i:M) (B.weight i) (A.outer j) x •
          L x (h (transition (i:M) (j:M) x)):=by
    funext x
    by_cases hi:x∈ (chart (i:M)).target
    · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
      · have hbi:=B.zb1 i ((chart (i:M)).map_target hi)
        have hbj:=A.zb1 j hj
        simp only [zcd,zdm,localize,indicator_of_mem hi,
          zaL,map_smul]
        rw [(B.zap i).continuousLinearMapAt_apply_of_mem ℝ hbi,
          (A.zap j).symmL_apply (R:=ℝ) hbj,
          ← (A.zap j).coordChangeL_apply (R:=ℝ) (B.zap i) ⟨hbj,hbi⟩,smul_smul]
        rfl
      · have hz:A.outer j ((chart (i:M)).symm x)=0:=
          image_eq_zero_of_notMem_tsupport (fun hh=>hj (A.outer_support j hh))
        simp only [zcd,zdm,localize,indicator_of_mem hi,
          zaL,hz,zero_smul,map_zero,smul_zero]
    · simp only [zcd,localize,indicator_of_notMem hi,zero_smul]
  obtain ⟨D,hD,hd⟩:=zJb
    (transition (i:M) (j:M)).open_source (B.zKa A i j)
    (B.zUT A i j)
    (zdf (i:M) (B.weight_smooth i) (B.weight_support i) (A.outer_smooth j))
    (zsi (i:M) (B.weight_support i) (A.outer j))
    hL (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hb
  rw [heq]
  exact hd h s C hs hs1 hC hh hb
lemma zx2 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ p:M,CT p) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (u p))→
      A.TW s m C u→ B.TW s m (D*C) u:=by
  classical
  choose D hD hd using fun (i:B.centers) (j:A.centers)=>
    A.ZsZ B i j m
  refine ⟨∑ i:B.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro u s C hs hs1 hC hu hb i
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j*C)
    (fun j=>B.zcd B.zap i
      (A.zaL A.zap j (A.zcd A.zap j u)))
    (fun j _=>(B.zgW B.zap B.zb1 i
      (A.zmy A.zap A.zb1 j
        (A.zgW A.zap A.zb1 j hu))).contDiffOn)
    (fun j _=>hd i j _ s C hs hs1 hC
      (A.zgW A.zap A.zb1 j hu) (hb j))
  have he:B.zcd B.zap i u=fun x=> ∑ j:A.centers,
      B.zcd B.zap i
        (A.zaL A.zap j (A.zcd A.zap j u)) x:=by
    have hu':u=(fun p=> ∑ j:A.centers,
        A.zaL A.zap j (A.zcd A.zap j u) p):=
      (funext (A.zyF A.zap A.zb1 u)).symm
    conv_lhs=>rw [hu']
    exact B.zIv B.zap Finset.univ i _
  change WE.WB univ s m _ (B.zcd B.zap i u)
  rw [he]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun j _=>hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE
local instance XFi:NormedAddCommGroup TF:=inferInstance
local instance XFj:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XFg: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XFh: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XFk (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zx3 {T S: ∀ p:M,CT p}
    (hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p)))
    (hS:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (S p)))
    {s C D:ℝ} {m:ℕ} (hs:0≤ s)
    (hbT:A.TW s m C T) (hbS:A.TW s m D S):
    A.TW s m (C+D) (T-S):=by
  intro i
  have he:A.zcd A.zap i (T-S)=
      A.zcd A.zap i T - A.zcd A.zap i S:=by
    funext x
    by_cases hx:x∈ (chart (i:M)).target <;>
      simp [zcd,localize,zdm,hx,smul_sub]
  change WE.WB univ s m (C+D) (A.zcd A.zap i (T-S))
  rw [he]
  exact (hbT i).sub uniqueDiffOn_univ hs
    (A.zgW A.zap A.zb1 i hT).contDiffOn
    (A.zgW A.zap A.zb1 i hS).contDiffOn (hbS i)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma zr9 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (a:ℝ):
    zaA (a • F)=a^2 • zaA F:=by
  funext p
  ext v w
  have hd:(mfderiv pM sM (a • F) p:Plane→L[ℝ] Space)=
      a • (mfderiv pM sM F p:Plane→L[ℝ] Space):=
    const_smul_mfderiv ((hF p).mdifferentiableAt (by simp)) a
  change inner ℝ ((mfderiv pM sM (a • F) p:Plane→L[ℝ] Space) v)
    ((mfderiv pM sM (a • F) p:Plane→L[ℝ] Space) w)=
    a^2*inner ℝ (mfderiv pM sM F p v) (mfderiv pM sM F p w)
  have hv:=congrArg (fun L:Plane→L[ℝ] Space=>L (show Plane from v)) hd
  have hw:=congrArg (fun L:Plane→L[ℝ] Space=>L (show Plane from w)) hd
  change (mfderiv pM sM (a • F) p v:Space)=
    a • (mfderiv pM sM F p v:Space) at hv
  change (mfderiv pM sM (a • F) p w:Space)=
    a • (mfderiv pM sM F p w:Space) at hw
  calc
    _=inner ℝ (a • (mfderiv pM sM F p v:Space))
        (a • (mfderiv pM sM F p w:Space)):=
      congrArg₂ (fun x y:Space=>inner ℝ x y) hv hw
    _=_:=by rw [real_inner_smul_left,real_inner_smul_right]; ring
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi
lemma Zvt (e:Expression) (j:Fin 3)
    (G:Fin 4→ Base→ Space) (z:Base × ℝ):
    ((zdS e).differentiate j).eval G z=e.variation (G 0) (G j.succ) z:=by
  induction e with
  | coeff c=>exact zVI c j G z
  | atom w a e ih=>
    simp only [zdS,differentiate,↓reduceIte,eval,zMO,
      Expression.variation,ih]
  | add e f ihe ihf=>simp only [zdS,differentiate,eval,Expression.variation,ihe,ihf]
namespace Expression
lemma ZQB {O:Set LowJet} (hO:IsOpen O)
    {e:Expression} (he:e.zam O) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (z:Base × ℝ) (hQ:lowJet (G 0) z.1∈ O):
    HasDerivAt (fun s:ℝ=>e.variation (fun p=>G 0 p + s • G 2 p) (G 1) z)
      ((e.variations 1).eval G z) 0:=by
  have hd:=zDS hO hG
    (e.zmr hO he 0) 1 z hQ
  simp only [show (1:Fin 3).succ=(2:Fin 4) by decide] at hd
  have heq:(fun s:ℝ=>(e.variations 0).eval (zeS G (G 2) s) z)=
      (fun s:ℝ=>e.variation (fun p=>G 0 p + s • G 2 p) (G 1) z):=by
    funext s
    change ((zdS e).differentiate 0).eval (zeS G (G 2) s) z=_
    rw [Zvt,ztd,Fin.succ_zero_eq_one,
      zyd _ _ _ (by decide:(1:Fin 4)≠ 0)]
  rw [heq] at hd
  exact hd
end Expression
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
variable {n:ℕ}
public def variation (P:Fin n→ Expression) (ε:ℝ) (G H:Base→ Space) (z:Base × ℝ):ℝ:=
  ∑ l,ε ^ (l.val + 1) * (P l).variation G H z
lemma zBZ {O:Set LowJet} (hO:IsOpen O)
    {P:Fin n→ Expression} (hP: ∀ l,(P l).zam O) (ε:ℝ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (z:Base × ℝ) (hQ:lowJet G z.1∈ O):
    HasDerivAt (fun s:ℝ=>eval P ε (fun p=>G p + s • H p) z)
      (variation P ε G H z) 0:=by
  have h:=HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>
    ((P l).zBZ hO hG hH (hP l) z hQ).const_mul (ε ^ (l.val + 1)))
  simpa only [eval,variation] using h
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zha
namespace Expression
public def sumList {ι:Type}:List ι→ (ι→ Expression)→ Expression
  | [],_=> .coeff (fun _=>0)
  | i::l,f=> .add (f i) (sumList l f)
lemma ztX {ι:Type} (l:List ι) (f:ι→ Expression) (G:Base→ Space)
    (z:Base × ℝ):(sumList l f).eval G z=(l.map (fun i=>(f i).eval G z)).sum:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>simp only [sumList,eval,List.map_cons,List.sum_cons,ih]
lemma zxP {ι:Type} {O:Set LowJet} (l:List ι) (f:ι→ Expression)
    (hf: ∀ i∈ l,(f i).zam O):(sumList l f).zam O:=by
  induction l with
  | nil=>exact contDiffOn_const
  | cons i l ih=>exact ⟨hf i (List.mem_cons_self ..),
      ih (fun j hj=>hf j (List.mem_cons_of_mem _ hj))⟩
public def zo5 (v:Fin 2):zlI→ Expression
  | .inl i=> .coeff (fun _=>cvV v i)
  | .inr (w,a)=> .atom (v::lowWord w) a (.coeff (fun _=>1))
lemma Zvx (v:Fin 2) (i:zlI) (G:Base→ Space) (z:Base × ℝ):
    (zo5 v i).eval G z=zgM G v z.1 i:=by
  cases i with
  | inl i=>rfl
  | inr i=>simp [zo5,eval,zgM]
lemma ZRv (O:Set LowJet) (v:Fin 2) (i:zlI):
    (zo5 v i).zam O:=by
  cases i with
  | inl i=>exact contDiffOn_const
  | inr i=>exact contDiffOn_const
public def slow (v:Fin 2):Expression→ Expression
  | .coeff c=>sumList Finset.univ.toList (fun i:zlI=>
      (zo5 v i).mul (.coeff (ziT c (zn9 i))))
  | .atom w a e=> .add (.atom (v::w) a e) (.atom w a (slow v e))
  | .add e f=> .add (slow v e) (slow v f)
lemma zlB {O:Set LowJet} (hO:IsOpen O) (v:Fin 2)
    {e:Expression} (he:e.zam O):(e.slow v).zam O:=by
  induction e with
  | coeff c=>
    apply zxP
    intro i _
    exact zlA (ZRv O v i)
      (zeT.ZfX hO he (zn9 i))
  | atom w a e ih=>exact ⟨he,ih he⟩
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
lemma ZnW {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) {c:LowJet × ℝ→ ℝ}
    (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)) (v:Fin 2) (p:Base)
    (hp:lowJet G p∈ O) (t:ℝ):
    fderiv ℝ (fun q=>c (lowJet G q,t)) p (cvV v)=
      ∑ i:zlI,zgM G v p i * ziT c (zn9 i) (lowJet G p,t):=by
  have hs:DifferentiableAt ℝ (fun Q:LowJet=>c (Q,t)) (lowJet G p):=
    ((hc.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp _
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  simpa only [smul_eq_mul,zeT.ziL hO hc hp] using
    ZnV hG v p hs
lemma zD7 {O:Set LowJet} {S:Set Base} (hO:IsOpen O) (hS:IsOpen S)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (v:Fin 2) {e:Expression} (he:e.zam O) {p:Base} (hp:p∈ S) (t:ℝ):
    (e.slow v).eval G (p,t)=fderiv ℝ (fun q=>e.eval G (q,t)) p (cvV v):=by
  induction e with
  | coeff c=>
    rw [slow,ztX,← List.sum_toFinset _ Finset.univ.nodup_toList,
      Finset.toList_toFinset]
    simp only [eval_mul,Zvx,eval]
    exact (ZnW hO hG he v p (hQ hp) t).symm
  | atom w a e ih=>
    have hj:=(zim hG w a).differentiable (by simp) p
    have he':DifferentiableAt ℝ (fun q=>e.eval G (q,t)) p:=
      (((zmJ hG hQ (e:=e) he).contDiffAt
        ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
    simp only [slow,eval,ih he]
    rw [fderiv_fun_mul hj he']
    simp only [add_apply,smul_apply,smul_eq_mul,
      ZCF]
    ring
  | add e f ihe ihf=>
    have hd (g:Expression) (hg:g.zam O):
        DifferentiableAt ℝ (fun q=>g.eval G (q,t)) p:=
      (((zmJ hG hQ hg).contDiffAt
        ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
    simpa only [slow,eval,fderiv_fun_add (hd e he.1) (hd f he.2),
      add_apply] using congrArg₂ (· + ·) (ihe he.1) (ihf he.2)
end Expression
end JP
end SR
end
section
open scoped BigOperators
namespace SR
namespace JP
namespace Expression
public def ziy {ι:Type} (s:Finset ι) (f:ι→ Expression):Expression:=
  sumList s.toList f
lemma zsW {ι:Type} {O:Set LowJet} (a:Finset ι) (e:ι→ Expression)
    (he: ∀ i∈ a,(e i).zam O):(ziy a e).zam O:=by
  apply zxP
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma ZXN {U:Set Base} (hU:IsOpen U)
    {Q:Base→ LowJet} {t:Base→ ℝ} (hQ:ContDiffOn ℝ ∞ Q U)
    (ht:ContDiffOn ℝ ∞ t U) {s B P:ℝ} {m:ℕ} (hs:0 < s)
    (hb:WB U s m B Q) (hp:WB U s m P t):
    WB U s m (B + P) (fun p=>(Q p,t p)):=by
  have hleft:=hb.linear hU.uniqueDiffOn hs.le hQ (ContinuousLinearMap.inl ℝ LowJet ℝ)
  have hright:=hp.linear hU.uniqueDiffOn hs.le ht (ContinuousLinearMap.inr ℝ LowJet ℝ)
  simp only [ContinuousLinearMap.norm_inl,ContinuousLinearMap.norm_inr,one_mul,
    Function.comp_def,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply] at hleft hright
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using
    hleft.add hU.uniqueDiffOn hs.le (hQ.prodMk contDiffOn_const)
      (contDiffOn_const.prodMk ht) hright
namespace Expression
lemma zS1 {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ)
    (B P:ℝ) (hB:1≤ B) (hP:1≤ P):
    ∃ D:ℝ,0≤ D∧ ∀ (U:Set Base),IsOpen U→
      ∀ (G:Base→ Space) (t:Base→ ℝ) (s τ:ℝ),
      0 < τ→ τ≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      ContDiffOn ℝ ∞ t U→ Set.MapsTo (lowJet G) U K→
      Set.MapsTo t U (Set.Icc (-1) 2)→
      WB U s (m + e.order) B (lowJet G)→
      WB U τ m P t→
      WB U τ m (D / s ^ e.loss) (fun p=>e.eval G (p,t p)):=by
  induction e with
  | coeff c=>
    have hcompact:IsCompact (K ×ˢ Set.Icc (-1:ℝ) 2):=hK.prod isCompact_Icc
    have hsub:K ×ˢ Set.Icc (-1:ℝ) 2 ⊆ O ×ˢ Set.univ:=
      fun _ hz=>⟨hKO hz.1,Set.mem_univ _⟩
    obtain ⟨D,hD,hd⟩:=zjm
      (hO.prod isOpen_univ).uniqueDiffOn hcompact hsub he m
    refine ⟨(m.factorial:ℝ) * D * (B + P) ^ m,by positivity,?_⟩
    intro U hU G t s τ hτ hτs _ hG ht hGK htk hb hp
    have hb':=(hb.zaH (by simp [order]:m≤ m + (Expression.coeff c).order)).zdg hτ.le hτs
    have hpq:=ZXN hU (zep hG).contDiffOn ht hτ hb' hp
    have hh:=hpq.comp hU.uniqueDiffOn (hO.prod isOpen_univ).uniqueDiffOn
      hτ (by linarith:1≤ B + P) (zero_le_one.trans hD)
      ((zep hG).contDiffOn.prodMk ht) he
      (fun x hx=>⟨hKO (hGK hx),Set.mem_univ _⟩)
      (fun j hj x hx=>hd j hj _ ⟨hGK hx,htk hx⟩)
    simpa only [loss,pow_zero,div_one,eval,Function.comp_def] using hh
  | atom w a e ih=>
    obtain ⟨D,hD,hd⟩:=ih he
    refine ⟨2 ^ m * B * D,by positivity,?_⟩
    intro U hU G t s τ hτ hτs hs1 hG ht hGK htk hb hp
    have hs:0 < s:=hτ.trans_le hτs
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hx=>hKO (hGK hx)
    have hj:=(zB5 hU hG hs (zero_le_one.trans hB) m w a
      (hb.zaH (by simp only [order]; omega))).zdg hτ.le hτs
    have hb':=hd U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.zaH (by simp only [order]; omega)) hp
    have hh:=hj.mul_real hU.uniqueDiffOn hτ.le (by positivity) (by positivity)
      (zim hG w a).contDiffOn (zgP hG hQ ht (e:=e) he) hb'
    convert hh using 1 <;> first | rfl | simp only [loss,pow_add]; ring
  | add e f ihe ihf=>
    obtain ⟨D,hD,hd⟩:=ihe he.1
    obtain ⟨C,hC,hc⟩:=ihf he.2
    refine ⟨D + C,add_nonneg hD hC,?_⟩
    intro U hU G t s τ hτ hτs hs1 hG ht hGK htk hb hp
    have hs:0 < s:=hτ.trans_le hτs
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hx=>hKO (hGK hx)
    have hd':=hd U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.zaH (by simp only [order]; omega)) hp
    have hc':=hc U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.zaH (by simp only [order]; omega)) hp
    have hd'':WB U τ m (D / s ^ max e.loss f.loss) (fun p=>e.eval G (p,t p)):=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_left _ _)))
    have hc'':WB U τ m (C / s ^ max e.loss f.loss) (fun p=>f.eval G (p,t p)):=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_right _ _)))
    simpa only [loss,add_div,eval] using hd''.add hU.uniqueDiffOn hτ.le
      (zgP hG hQ ht (e:=e) he.1) (zgP hG hQ ht (e:=f) he.2) hc''
end Expression
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE
lemma zwf {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k l,(P k l).zam Set.univ) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (ε:ℝ):
    ContDiff ℝ ∞ (zb5 P ε G 0):=by
  apply contDiff_pi.mpr
  intro k
  have hs:ContDiff ℝ ∞ (fun p:Base=>eval (P k) ε G (p,0)):=by
    have he:ContDiff ℝ ∞ (eval (P k) ε G):=contDiffOn_univ.mp (by
      simpa only [Set.univ_prod_univ] using
        (zmJ (U:=Set.univ) (hP k) ε hG (fun _ _=>Set.mem_univ _)))
    exact he.comp (contDiff_id.prodMk contDiff_const)
  change ContDiff ℝ ∞ ((fun p:Base=>eval (P k) ε G (p,0)) ∘ pI.symm)
  exact hs.comp pI.symm.contDiff
lemma zUv {n:ℕ} {Q:Set LowJet}
    (hQ:IsCompact Q) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam Set.univ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (U:Set Base),IsOpen U→
      ∀ {G:Base→ Space},ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) U Q→
      ∀ (s ε:ℝ),0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      WB U s (m + zat P) B (lowJet G)→
      WB (pI.symm ⁻¹' U) s m
        (D * ε / s ^ zaK P) (zb5 P ε G 0):=by
  classical
  choose D hD hd using fun k l=>Expression.zS1 isOpen_univ hQ
    (Set.subset_univ _) (P k l) (hP k l) m B 1 hB le_rfl
  let E:ℝ:= ∑ k,∑ l,D k l
  have hE:0≤ E:=Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun l _=>hD k l
  refine ⟨E,hE,?_⟩
  intro U hU G hG hGQ s ε hs hs1 hε hε1 hGb
  have ho (k:Fin 3) (l:Fin n):(P k l).order≤ zat P:=
    (Finset.le_sup (f:=fun l=>(P k l).order) (Finset.mem_univ l)).trans
      (Finset.le_sup (f:=fun k=>order (P k)) (Finset.mem_univ k))
  have hl (k:Fin 3) (l:Fin n):(P k l).loss≤ zaK P:=by
    have h₁:=Finset.le_sup (f:=fun l=>(P k l).loss + 6) (Finset.mem_univ l)
    change (P k l).loss + 6≤ loss (P k) at h₁
    have h₂:=Finset.le_sup (f:=fun k=>loss (P k)) (Finset.mem_univ k)
    change _≤ zaK P at h₂
    exact (by omega:(P k l).loss≤ loss (P k)).trans h₂
  have hsmooth (k:Fin 3) (l:Fin n):
      ContDiff ℝ ∞ (fun p:Base=>(P k l).eval G (p,0)):=by
    have hh:=(P k l).zmJ (S:=Set.univ) hG
      (fun _ _=>Set.mem_univ _) (hP k l)
    have hh':ContDiff ℝ ∞ ((P k l).eval G):=
      contDiffOn_univ.mp (by simpa only [Set.univ_prod_univ] using hh)
    exact hh'.comp (contDiff_id.prodMk contDiff_const)
  have hb (k:Fin 3) (l:Fin n):WB U s m
      (D k l * ε / s ^ zaK P) (fun x=>ε^(l.val+1) * (P k l).eval G (x,0)):=by
    have he:=hd k l U hU G (fun _=>0) s s hs le_rfl hs1 hG contDiffOn_const hGQ
      (fun _ _=>by constructor <;> norm_num)
      (hGb.zaH (Nat.add_le_add_left (ho k l) m))
      ((zdF U s m (F:=ℝ)).mono_const zero_le_one)
    have he':=he.const_smul hU.uniqueDiffOn (hsmooth k l).contDiffOn (ε^(l.val+1))
    apply (he'.congr (fun _ _=>by simp only [smul_eq_mul])).mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have hp:ε^(l.val+1)≤ ε:=by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hε hε1 (by omega:1≤ l.val+1)
    calc
      _≤ ε * (D k l / s^(P k l).loss):=mul_le_mul_of_nonneg_right hp
        (div_nonneg (hD k l) (pow_nonneg hs.le _))
      _≤ ε * (D k l / s^zaK P):=mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (hD k l) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 (hl k l))) hε
      _=_:=by ring
  have hsum (k:Fin 3):WB U s m
      ((∑ l,D k l) * ε / s^zaK P) (fun x=>eval (P k) ε G (x,0)):=by
    have hh:=WB.finset_sum hU.uniqueDiffOn hs.le Finset.univ
      (fun l=>D k l * ε / s^zaK P)
      (fun l x=>ε^(l.val+1) * (P k l).eval G (x,0))
      (fun l _=>((hsmooth k l).const_smul (ε^(l.val+1))).contDiffOn)
      (fun l _=>hb k l)
    simpa only [eval,← Finset.sum_mul,← Finset.sum_div] using hh
  have hsource:WB U s m (E*ε/s^zaK P)
      (fun x k=>eval (P k) ε G (x,0)):=by
    apply WB.pi hU.uniqueDiffOn hs (by positivity)
    · intro k
      exact (ContDiff.sum (fun l _=>(hsmooth k l).const_smul (ε^(l.val+1)))).contDiffOn
    · intro k
      apply (hsum k).mono_const
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun l _=>hD k l)
            (Finset.mem_univ k)) hε) (pow_nonneg hs.le _)
  have hsourceSmooth:ContDiff ℝ ∞ (fun x k=>eval (P k) ε G (x,0)):=by
    apply contDiff_pi.mpr
    intro k
    exact ContDiff.sum (fun l _=>(hsmooth k l).const_smul (ε^(l.val+1)))
  exact zyh pI.symm hU hsourceSmooth hsource
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance XxJ:NormedAddCommGroup TF:=inferInstance
local instance XxK:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XxI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
omit [CompactSpace M] in
lemma zRp
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε:ℝ) (G:M→ Space):
    ∀ x v w,A.zen P ε G x v w=A.zen P ε G x w v:=
  A.zvm _
omit [CompactSpace M] in
lemma ZkS
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε:ℝ) (G:M→ Space):
    ∀ x v w,A.zcK P ε G x v w=A.zcK P ε G x w v:=by
  intro x v w
  change zaA G x v w+A.zen P ε G x v w=
    zaA G x w v+A.zen P ε G x w v
  rw [zzT G x v w,A.zRp P ε G x v w]
lemma zIa
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (ε:ℝ):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zen P ε G x)):=
  A.zmn (fun i=>zwf (hP i)
    (A.za3 i hG) ε)
lemma zrk
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (ε:ℝ):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zcK P ε G x)):=
  (A.zgL hG).add_section (A.zIa hP hG ε)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zae
open JP (pI)
open JP.Perturbation (zad)
local instance:NormedAddCommGroup TF:=inferInstance
local instance XsI:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XsG: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XsJ (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XsK (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base pI)
open zae
local instance XF4:NormedAddCommGroup TF:=inferInstance
local instance XF5:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XF2: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XF3: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XF6 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XF7 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZhB
    {f:ℝ→ A.centers→ SM.Base→ Tensor}
    {f':A.centers→ SM.Base→ Tensor} {s:ℝ} (p:M)
    (hf: ∀ i,HasDerivAt (fun r=>f r i (pI (chart (i:M) p)))
      (f' i (pI (chart (i:M) p))) s):
    HasDerivAt (fun r=>A.zba (f r) p) (A.zba f' p) s:=by
  have hi (i:A.centers):=
    (((A.zap i).symmL ℝ p).hasFDerivAt.comp_hasDerivAt s
      (zaU.hasFDerivAt.comp_hasDerivAt s (hf i))).const_smul (A.outer i p)
  exact HasDerivAt.fun_sum (fun i _=>hi i)
lemma Zhp
    {f:ℝ→ ∀ p:M,CT p}
    {f': ∀ p:M,CT p} {s:ℝ} (i:A.centers) (x:Base)
    (hf:HasDerivAt (fun r=>f r ((chart (i:M)).symm x))
      (f' ((chart (i:M)).symm x)) s):
    HasDerivAt (fun r=>A.zbw i (f r) x) (A.zbw i f' x) s:=by
  by_cases hx:x∈ (chart (i:M)).target
  · have hc:=(((A.zap i).continuousLinearMapAt ℝ ((chart (i:M)).symm x)).hasFDerivAt).comp_hasDerivAt s hf
    have h:=zdx.hasFDerivAt.comp_hasDerivAt s
      (hc.const_smul ((A.outer i ((chart (i:M)).symm x))^2))
    simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_mem hx,zdm]
    exact h
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_notMem hx,map_zero]
    exact hasDerivAt_const s 0
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
lemma zUw {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k l,(P k l).zam univ)
    (ε t:ℝ) {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (x:Base):
    HasDerivAt (fun s:ℝ=>zb5 P ε (G+s • H) t
        (pI x))
      (zeY P ε G (H ∘ pI.symm) t
        (pI x)) 0:=by
  have hcomp:(H ∘ pI.symm) ∘ pI=H:=by
    funext y
    simp only [Function.comp_apply,pI.symm_apply_apply]
  apply hasDerivAt_pi.mpr
  intro k
  have hd:=zBZ isOpen_univ (hP k) ε hG hH (x,t) (mem_univ _)
  simp only [zb5,zeY,linearized,variation,
    eval,hcomp,pI.symm_apply_apply] at hd ⊢
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have hts:=hasDerivAt_iff_tendsto_slope.mp hd
  refine hts.congr (fun s=> ?_)
  simp only [slope_def_module,smul_eq_mul]
  rfl
lemma zUz {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k l,(P k l).zam univ)
    (ε t:ℝ) {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (x:Base):
    HasDerivAt (fun s:ℝ=>zeY P ε (G+s • H)
        (H ∘ pI.symm) t (pI x))
      ((2:ℝ) • zc5 P ε G (H ∘ pI.symm) t
        (pI x)) 0:=by
  have hf: ∀ i:Fin 4,ContDiff ℝ ∞ (![G,H,H,0] i):=by
    intro i
    fin_cases i
    · exact hG
    · exact hH
    · exact hH
    · exact contDiff_const
  apply hasDerivAt_pi.mpr
  intro k
  have hd:=HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>
    ((P k l).ZQB isOpen_univ (hP k l) hf
      (x,t) (mem_univ _)).const_mul (ε^(l.val+1)))
  change HasDerivAt (fun s:ℝ=> ∑ l,ε^(l.val+1) *
    (P k l).variation (G+s • H) H (x,t))
    (∑ l,ε^(l.val+1) * ((P k l).variations 1).eval ![G,H,H,0] (x,t)) 0 at hd
  have hcomp:(H ∘ pI.symm) ∘ pI=H:=by
    funext y
    simp only [Function.comp_apply,pI.symm_apply_apply]
  have hsecond:((2:ℝ) • zc5 P ε G
      (H ∘ pI.symm) t (pI x)) k=
      ∑ l,ε^(l.val+1) * ((P k l).variations 1).eval ![G,H,H,0] (x,t):=by
    simp only [zc5,hcomp,
      pI.symm_apply_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hsecond]
  simpa only [zeY,linearized,hcomp,
    pI.symm_apply_apply] using hd
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xw2: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zEH (i:A.centers) (F X:M→ Space) (s:ℝ):
    A.zaj i (F+s • X)=A.zaj i F+s • A.zaj i X:=by
  rw [A.zql]
  congr 1
  funext x
  change sC (localize (i:M) (A.outer i) (s • X) x)=
    s • sC (localize (i:M) (A.outer i) X x)
  rw [zuk]
  exact map_smul sC s _
lemma ZkW {n:A.centers→ ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) (ε:ℝ)
    {F X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hX:ContMDiff pM sM ∞ X) (p:M):
    HasDerivAt (fun s:ℝ=>A.zen P ε (F+s • X) p)
      (A.zdP P ε F X p) 0:=by
  unfold zen zdP
  apply A.ZhB
  intro i
  simp only [A.zEH]
  exact zUw (hP i) ε 0
    (A.za3 i hF) (A.za3 i hX) (chart (i:M) p)
lemma ZkX {n:A.centers→ ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) (ε:ℝ)
    {F X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hX:ContMDiff pM sM ∞ X) (p:M):
    HasDerivAt (fun s:ℝ=>A.zdP P ε (F+s • X) X p)
      ((2:ℝ) • A.zdq P ε F X p) 0:=by
  have hd:=A.ZhB
    (f:=fun s i=>zeY (P i) ε
      (A.zaj i F+s • A.zaj i X)
      (A.zaj i X ∘ pI.symm) 0)
    (f':=fun i=>(2:ℝ) • zc5 (P i) ε (A.zaj i F)
      (A.zaj i X ∘ pI.symm) 0) p (fun i=>
    zUz (hP i) ε 0
      (A.za3 i hF) (A.za3 i hX) (chart (i:M) p))
  change HasDerivAt _ (A.zba ((2:ℝ) • fun i=>
    zc5 (P i) ε (A.zaj i F)
      (A.zaj i X ∘ pI.symm) 0) p) 0 at hd
  rw [A.zx0] at hd
  simpa only [zdP,zdq,A.zEH,
    Pi.smul_apply] using hd
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
public def zcA (f:Base→ ℝ) (v:Fin 2):Base→ ℝ:=
  fun x=>fderiv ℝ f x (cvV v)
lemma zjs {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f) (v:Fin 2):
    ContDiff ℝ ∞ (zcA f v):=
  (hf.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
private lemma Zr6 (v:Base):
    v= ∑ i:Fin 2,v i • cvV i:=by
  ext i
  simp [cvV,Pi.single_apply]
private lemma ZrP {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v i:Fin 2) (x:Base):
    zcA (fun y=>T y i) v x=(fderiv ℝ T x (cvV v)) i:=by
  have h:=congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV v))
    (fderiv_apply (hT.differentiable (by simp) x) i)
  simpa only [zcA,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] using h
lemma zJT {f:Base→ ℝ} {T:Base→ Base}
    (hf:ContDiff ℝ ∞ f) (hT:ContDiff ℝ ∞ T) (v:Fin 2) (x:Base):
    zcA (f ∘ T) v x=
      ∑ i:Fin 2,zcA (fun y=>T y i) v x * zcA f i (T x):=by
  change fderiv ℝ (f ∘ T) x (cvV v)=_
  rw [fderiv_comp x (hf.differentiable (by simp) _) (hT.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
  conv_lhs=>arg 2; rw [Zr6 (fderiv ℝ T x (cvV v))]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ZrP hT]
  rfl
lemma ZrQ {f:Base→ ℝ} {T:Base→ Base}
    (hf:ContDiff ℝ ∞ f) (hT:ContDiff ℝ ∞ T) (v w:Fin 2) (x:Base):
    zcA (zcA (f ∘ T) w) v x=
      ∑ i:Fin 2,
        (zcA (fun y=>T y i) w x *
          (∑ j:Fin 2,zcA (fun y=>T y j) v x *
            zcA (zcA f i) j (T x)) +
        zcA (zcA (fun y=>T y i) w) v x *
          zcA f i (T x)):=by
  have he:zcA (f ∘ T) w=fun y=>
      ∑ i:Fin 2,zcA (fun z=>T z i) w y * zcA f i (T y):=
    funext (zJT hf hT w)
  have hTi (i:Fin 2):ContDiff ℝ ∞ (zcA (fun y=>T y i) w):=
    zjs (contDiff_pi.mp hT i) w
  have hfi (i:Fin 2):ContDiff ℝ ∞ (fun y=>zcA f i (T y)):=
    (zjs hf i).comp hT
  change fderiv ℝ (zcA (f ∘ T) w) x (cvV v)=_
  rw [he,fderiv_fun_sum (fun i _=>((hTi i).mul (hfi i)).differentiable (by simp) x)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul ((hTi i).differentiable (by simp) x) ((hfi i).differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change zcA (fun y=>T y i) w x *
      zcA (zcA f i ∘ T) v x +
      zcA f i (T x) *
        zcA (zcA (fun y=>T y i) w) v x=_
  rw [zJT (zjs hf i) hT]
  ring
public def znW:Fin 2→ Fin 7:= ![1,2]
public def zBy:Fin 2→ Fin 2→ Fin 7:= ![![3,4],![5,6]]
lemma zEV (G:Base→ Space) (v:Fin 2) (a:Fin 4) (x:Base):
    lowJet G x (.inr (znW v,a))=zcA (fun y=>G y a) v x:=by
  fin_cases v <;> rfl
lemma zZZ (G:Base→ Space) (v w:Fin 2) (a:Fin 4) (x:Base):
    lowJet G x (.inr (zBy v w,a))=
      zcA (zcA (fun y=>G y a) w) v x:=by
  fin_cases v <;> fin_cases w <;> rfl
public def zzc (T:Base→ Base) (x:Base) (J:LowJet)
    (v:Fin 2) (a:Fin 4):ℝ:=
  ∑ i:Fin 2,zcA (fun y=>T y i) v x * J (.inr (znW i,a))
public def ztI (T:Base→ Base) (x:Base) (J:LowJet)
    (v w:Fin 2) (a:Fin 4):ℝ:=
  ∑ i:Fin 2,
    (zcA (fun y=>T y i) w x *
      (∑ j:Fin 2,zcA (fun y=>T y j) v x * J (.inr (zBy j i,a))) +
    zcA (zcA (fun y=>T y i) w) v x * J (.inr (znW i,a)))
public def zAd (T:Base→ Base) (p:Base × LowJet):LowJet
  | .inl i=>p.1 i
  | .inr (w,a)=> ![p.2 (.inr (0,a)),
      zzc T p.1 p.2 0 a,
      zzc T p.1 p.2 1 a,
      ztI T p.1 p.2 0 0 a,
      ztI T p.1 p.2 0 1 a,
      ztI T p.1 p.2 1 0 a,
      ztI T p.1 p.2 1 1 a] w
lemma zUj {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v:Fin 2) (a:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>zzc T p.1 p.2 v a):=by
  apply ContDiff.sum
  intro i _
  exact ((zjs (contDiff_pi.mp hT i) v).comp contDiff_fst).mul
    ((ContinuousLinearMap.proj (.inr (znW i,a)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd)
lemma zDn {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v w:Fin 2) (a:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>ztI T p.1 p.2 v w a):=by
  apply ContDiff.sum
  intro i _
  apply ContDiff.add
  · apply ContDiff.mul
    · exact (zjs (contDiff_pi.mp hT i) w).comp contDiff_fst
    · apply ContDiff.sum
      intro j _
      exact ((zjs (contDiff_pi.mp hT j) v).comp contDiff_fst).mul
        ((ContinuousLinearMap.proj (.inr (zBy j i,a)):LowJet→L[ℝ] ℝ).contDiff.comp
          contDiff_snd)
  · exact ((zjs
      (zjs (contDiff_pi.mp hT i) w) v).comp contDiff_fst).mul
      ((ContinuousLinearMap.proj (.inr (znW i,a)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd)
lemma ZEi {T:Base→ Base} (hT:ContDiff ℝ ∞ T):
    ContDiff ℝ ∞ (zAd T):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>
    exact (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).contDiff.comp
      (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Base × LowJet→ Base))
  | inr i=>
    rcases i with ⟨w,a⟩
    fin_cases w
    · exact (ContinuousLinearMap.proj (.inr (0,a)):LowJet→L[ℝ] ℝ).contDiff.comp
        (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Base × LowJet→ LowJet))
    · exact zUj hT 0 a
    · exact zUj hT 1 a
    · exact zDn hT 0 0 a
    · exact zDn hT 0 1 a
    · exact zDn hT 1 0 a
    · exact zDn hT 1 1 a
lemma ZEf {G:Base→ Space} {T:Base→ Base}
    (hG:ContDiff ℝ ∞ G) (hT:ContDiff ℝ ∞ T) (x:Base):
    zAd T (x,lowJet G (T x))=lowJet (G ∘ T) x:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    rcases i with ⟨w,a⟩
    have hfirst (v:Fin 2):zzc T x (lowJet G (T x)) v a=
        zcA ((fun y=>G y a) ∘ T) v x:=by
      rw [zJT (contDiff_pi.mp hG a) hT]
      simp only [zzc,zEV]
    have hsecond (v w:Fin 2):ztI T x (lowJet G (T x)) v w a=
        zcA (zcA ((fun y=>G y a) ∘ T) w) v x:=by
      rw [ZrQ (contDiff_pi.mp hG a) hT]
      simp only [ztI,zEV,zZZ]
    fin_cases w
    · rfl
    · exact hfirst 0
    · exact hfirst 1
    · exact hsecond 0 0
    · exact hsecond 0 1
    · exact hsecond 1 0
    · exact hsecond 1 1
lemma ZEg {G H:Base→ Space} {T S:Base→ Base}
    (hH:ContDiff ℝ ∞ H) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hrel:(H ∘ S)=ᶠ[𝓝 (T x)] G):
    zAd S (T x,lowJet H x)=lowJet G (T x):=by
  have h:=ZEf hH hS (T x)
  rw [hST] at h
  exact h.trans (zMa hrel)
lemma ZEh {G H:Base→ Space} {T S:Base→ Base}
    (hH:ContDiff ℝ ∞ H) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hTS:(T ∘ S)=ᶠ[𝓝 (T x)] id)
    (hrel:H=ᶠ[𝓝 x] (G ∘ T)):
    zAd S (T x,lowJet H x)=lowJet G (T x):=by
  apply ZEg hH hS x hST
  have ht:Filter.Tendsto S (𝓝 (T x)) (𝓝 x):=by
    have hc:ContinuousAt S (T x):=hS.continuous.continuousAt
    change Filter.Tendsto S (𝓝 (T x)) (𝓝 (S (T x))) at hc
    rw [hST] at hc
    exact hc
  filter_upwards [hrel.comp_tendsto ht,hTS] with y hy hz
  change H (S y)=G y
  change H (S y)=G (T (S y)) at hy
  change T (S y)=y at hz
  simpa only [hz] using hy
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
public def zjX:LowJet→L[ℝ] Base:=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (.inl i))
@[simp] lemma zwY (G:Base→ Space) (x:Base):
    zjX (lowJet G x)=x:=rfl
public def zLO (T S:Base→ Base) (i k:Fin 2):LowJet × ℝ→ ℝ:=
  fun z=>(fderiv ℝ S (T (zjX z.1)) (cvV i)) k
lemma ZBV {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (i k:Fin 2):
    ContDiff ℝ ∞ (zLO T S i k):=by
  have hs:ContDiff ℝ ∞ (fun x=>(fderiv ℝ S x (cvV i)) k):=
    contDiff_pi.mp ((hS.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const) k
  exact hs.comp (hT.comp (zjX.contDiff.comp contDiff_fst))
public def zqm (T S:Base→ Base):List (Fin 2)→ Fin 4→ Expression
  | [],a=> .coeff (fun z=>z.1 (.inr (0,a)))
  | i::w,a=>Expression.sumList Finset.univ.toList (fun k:Fin 2=>
      (Expression.coeff (zLO T S i k)).mul ((zqm T S w a).slow k))
lemma zZg {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (w:List (Fin 2)) (a:Fin 4):
    (zqm T S w a).zam univ:=by
  induction w with
  | nil=>
    change ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>z.1 (.inr (0,a))) (univ ×ˢ univ)
    exact ((ContinuousLinearMap.proj (.inr (0,a)):LowJet→L[ℝ] ℝ).contDiff.comp
      (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:LowJet × ℝ→ LowJet))).contDiffOn
  | cons i w ih=>
    apply Expression.zxP
    intro k _
    exact Expression.zlA (ZBV hT hS i k).contDiffOn
      (Expression.zlB isOpen_univ k ih)
lemma Zr8 (v:Base):
    (∑ k:Fin 2,v k • cvV k)=v:=by
  ext i
  simp [cvV,Pi.single_apply]
lemma ZCz {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hinv: ∀ x∈ U,(fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (w:List (Fin 2)) (a:Fin 4) (t:ℝ):
    ∀ x∈ U,(zqm T S w a).eval H (x,t)=jet G w a (T x):=by
  induction w with
  | nil=>
    intro x hx
    change H x a=G (T x) a
    exact congrFun (hrel x hx) a
  | cons i w ih=>
    intro x hx
    have heq:(fun y=>(zqm T S w a).eval H (y,t))=ᶠ[𝓝 x]
        (fun y=>jet G w a (T y)):=by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    have hs:=zim hG w a
    have hd:fderiv ℝ (fun y=>(zqm T S w a).eval H (y,t)) x=
        (fderiv ℝ (jet G w a) (T x)).comp (fderiv ℝ T x):=by
      rw [heq.fderiv_eq]
      exact fderiv_comp x (hs.differentiable (by simp) _) (hT.differentiable (by simp) x)
    rw [zqm,Expression.ztX,← List.sum_toFinset _ Finset.univ.nodup_toList,
      Finset.toList_toFinset]
    simp only [Expression.eval_mul,Expression.eval,zLO,zwY]
    simp_rw [Expression.zD7 isOpen_univ hU hH (mapsTo_univ _ _) _
      (zZg hT hS w a) hx,hd,ContinuousLinearMap.comp_apply]
    have hsum:(∑ k:Fin 2,(fderiv ℝ S (T x) (cvV i)) k *
        fderiv ℝ (jet G w a) (T x) (fderiv ℝ T x (cvV k)))=
        fderiv ℝ (jet G w a) (T x)
          (fderiv ℝ T x (fderiv ℝ S (T x) (cvV i))):=by
      conv_rhs=>rw [← Zr8 (fderiv ℝ S (T x) (cvV i))]
      simp only [map_sum,map_smul,smul_eq_mul]
    rw [hsum]
    have hi:=congrArg (fun L:Base→L[ℝ] Base=>L (cvV i)) (hinv x hx)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hi
    rw [hi]
    rfl
namespace Expression
public def zjQ (T S:Base→ Base) (K:LowJet→ LowJet):Expression→ Expression
  | .coeff c=> .coeff (fun z=>c (K z.1,z.2))
  | .atom w a e=>(zqm T S w a).mul (zjQ T S K e)
  | .add e f=> .add (zjQ T S K e) (zjQ T S K f)
lemma zJV {T S:Base→ Base} {K:LowJet→ LowJet}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (hK:ContDiff ℝ ∞ K)
    {e:Expression} (he:e.zam univ):
    (e.zjQ T S K).zam univ:=by
  induction e with
  | coeff c=>
    have hc:ContDiff ℝ ∞ c:=contDiffOn_univ.mp (by simpa only [zam,univ_prod_univ] using he)
    exact (hc.comp ((hK.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  | atom w a e ih=>exact zlA (zZg hT hS w a) (ih he)
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
lemma zJU {T S:Base→ Base} {K:LowJet→ LowJet}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hinv: ∀ x∈ U,(fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (hjet: ∀ x∈ U,lowJet G (T x)=K (lowJet H x))
    (e:Expression) (t:ℝ) {x:Base} (hx:x∈ U):
    (e.zjQ T S K).eval H (x,t)=e.eval G (T x,t):=by
  induction e with
  | coeff c=>
    change c (K (lowJet H x),t)=c (lowJet G (T x),t)
    rw [hjet x hx]
  | atom w a e ih=>
    rw [zjQ,eval_mul,ZCz hT hS hU hinv hG hH hrel w a t x hx,ih]
    rfl
  | add e f ihe ihf=>
    change (e.zjQ T S K).eval H (x,t)+
      (f.zjQ T S K).eval H (x,t)=_
    rw [ihe,ihf]
    rfl
end Expression
end JP
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace JP
public def zUs (T S:Base→ Base) (J:LowJet):LowJet:=
  zAd S (T (zjX J),J)
lemma ZrD {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S):
    ContDiff ℝ ∞ (zUs T S):=
  (ZEi hS).comp
    ((hT.comp zjX.contDiff).prodMk contDiff_id)
lemma ZBZ {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hTS:(T ∘ S)=ᶠ[𝓝 (T x)] id):
    (fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base:=by
  have hd:=hTS.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp (T x) (hT.differentiable (by simp) _) (hS.differentiable (by simp) _),
    hST,fderiv_id] at hd
  exact hd
namespace Expression
public def zwR (e:Expression) (T S:Base→ Base):Expression:=
  e.zjQ T S (zUs T S)
lemma zZL {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {e:Expression} (he:e.zam univ):
    (e.zwR T S).zam univ:=
  zJV hT hS (ZrD hT hS) he
lemma zZK {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (e:Expression) (t:ℝ) {x:Base} (hx:x∈ U):
    (e.zwR T S).eval H (x,t)=e.eval G (T x,t):=by
  apply zJU hT hS hU
    (fun y hy=>ZBZ hT hS y (hST y hy) (hTS y hy))
    hG hH hrel _ e t hx
  intro y hy
  have hgerm:H=ᶠ[𝓝 y] (G ∘ T):=by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hrel z hz
  exact (ZEh hH hS y (hST y hy) (hTS y hy) hgerm).symm
lemma ZDs {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {x:Base} (hx:x∈ U) (hrel:H=ᶠ[𝓝 x] (G ∘ T))
    (e:Expression) (t:ℝ):
    (e.zwR T S).eval H (x,t)=e.eval G (T x,t):=by
  have hn:{y | H y=G (T y)} ∩ U∈ 𝓝 x:=
    Filter.inter_mem hrel (hU.mem_nhds hx)
  obtain ⟨V,hVsub,hV,hxV⟩:=mem_nhds_iff.mp hn
  exact zZK hT hS hV
    (fun y hy=>hST y (hVsub hy).2) (fun y hy=>hTS y (hVsub hy).2)
    hG hH (fun y hy=>(hVsub hy).1) e t hxV
end Expression
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators Matrix Topology
namespace SR
namespace JP
public abbrev zhY:=Fin 3→ Expression
namespace zhY
public def eval (E:zhY) (G:Base→ Space) (z:Base × ℝ):zae.Tensor:=
  fun k=>(E k).eval G z
end zhY
namespace Perturbation
lemma zDt {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space) (t:ℝ) (x:Base):
    zb5 P ε G t (pI x)=
      ∑ r:Fin n,ε ^ (r.val+1) • zhY.eval (fun k=>P k r) G (x,t):=by
  funext k
  simp only [zb5,LinearIsometryEquiv.symm_apply_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zhY.eval]
end Perturbation
end JP
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace JP
lemma zI9
    (e:OpenPartialHomeomorph Base Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {K:Set Base} (hK:IsCompact K) (hKe:K ⊆ e.source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧U ⊆ e.source∧
      ∃ T S:Base→ Base,ContDiff ℝ ∞ T∧ContDiff ℝ ∞ S∧EqOn T e U∧
        (∀ x∈ U,S (T x)=x)∧
        (∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id):=by
  obtain ⟨W,hW,hKW,hWe,T,hT,hTe⟩:=
    zax.zfT hK e.open_source hKe he
  have himage:IsCompact (e '' K):=hK.image_of_continuousOn (e.continuousOn.mono hKe)
  obtain ⟨V,hV,hKV,hVe,S,hS,hSe⟩:=
    zax.zfT himage e.open_target
      (by rintro y ⟨x,hx,rfl⟩; exact e.map_source (hKe hx)) hi
  let U:=W ∩ T ⁻¹' V
  have hU:IsOpen U:=hW.inter (hV.preimage hT.continuous)
  have hUK:K ⊆ U:=by
    intro x hx
    refine ⟨hKW hx,?_⟩
    change T x∈ V
    rw [hTe (hKW hx)]
    exact hKV (mem_image_of_mem e hx)
  have hST: ∀ x∈ U,S (T x)=x:=by
    intro x hx
    rw [hSe hx.2,hTe hx.1,e.left_inv (hWe hx.1)]
  refine ⟨U,hU,hUK,fun _ hx=>hWe hx.1,T,S,hT,hS,
    fun _ hx=>hTe hx.1,hST,?_⟩
  intro x hx
  have hn:T x∈ S ⁻¹' W:=by
    change S (T x)∈ W
    rw [hST x hx]
    exact hx.1
  filter_upwards [hV.mem_nhds hx.2,(hW.preimage hS.continuous).mem_nhds hn] with y hy hsy
  change T (S y)=y
  rw [hTe hsy,hSe hy,e.right_inv (hVe hy)]
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace JP
lemma zDs {a f:Base→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hf:ContDiff ℝ ∞ f) (v:Fin 2) (x:Base):
    zcA (fun y=>a y * f y) v x=
      a x * zcA f v x + f x * zcA a v x:=by
  change fderiv ℝ (fun y=>a y * f y) x (cvV v)=_
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rfl
lemma ZrR {a f:Base→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hf:ContDiff ℝ ∞ f) (v w:Fin 2) (x:Base):
    zcA (zcA (fun y=>a y * f y) w) v x=
      a x * zcA (zcA f w) v x +
      zcA f w x * zcA a v x +
      zcA a w x * zcA f v x +
      f x * zcA (zcA a w) v x:=by
  have he:zcA (fun y=>a y * f y) w=
      fun y=>a y * zcA f w y + f y * zcA a w y:=
    funext (zDs ha hf w)
  change fderiv ℝ (zcA (fun y=>a y * f y) w) x (cvV v)=_
  rw [he,fderiv_fun_add
    ((ha.mul (zjs hf w)).differentiable (by simp) x)
    ((hf.mul (zjs ha w)).differentiable (by simp) x)]
  simp only [add_apply]
  change zcA (fun y=>a y * zcA f w y) v x +
      zcA (fun y=>f y * zcA a w y) v x=_
  rw [zDs ha (zjs hf w),
    zDs hf (zjs ha w)]
  ring
public def zBu (a:Base→ ℝ) (x:Base) (J:LowJet) (v:Fin 2) (k:Fin 4):ℝ:=
  a x * J (.inr (znW v,k)) + J (.inr (0,k)) * zcA a v x
public def zu2 (a:Base→ ℝ) (x:Base) (J:LowJet)
    (v w:Fin 2) (k:Fin 4):ℝ:=
  a x * J (.inr (zBy v w,k)) +
    J (.inr (znW w,k)) * zcA a v x +
    zcA a w x * J (.inr (znW v,k)) +
    J (.inr (0,k)) * zcA (zcA a w) v x
public def zL8 (a:Base→ ℝ) (p:Base × LowJet):LowJet
  | .inl i=>p.1 i
  | .inr (w,k)=> ![a p.1 * p.2 (.inr (0,k)),
      zBu a p.1 p.2 0 k,
      zBu a p.1 p.2 1 k,
      zu2 a p.1 p.2 0 0 k,
      zu2 a p.1 p.2 0 1 k,
      zu2 a p.1 p.2 1 0 k,
      zu2 a p.1 p.2 1 1 k] w
lemma Zfa {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (v:Fin 2) (k:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>zBu a p.1 p.2 v k):=by
  exact ((ha.comp contDiff_fst).mul
    ((ContinuousLinearMap.proj (.inr (znW v,k)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd)).add
    (((ContinuousLinearMap.proj (.inr (0,k)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd).mul
      ((zjs ha v).comp contDiff_fst))
lemma zGw {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (v w:Fin 2) (k:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>zu2 a p.1 p.2 v w k):=by
  have hp (i:Fin 7):ContDiff ℝ ∞ (fun p:Base × LowJet=>p.2 (.inr (i,k))):=
    (ContinuousLinearMap.proj (.inr (i,k)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact ((((ha.comp contDiff_fst).mul (hp (zBy v w))).add
    ((hp (znW w)).mul ((zjs ha v).comp contDiff_fst))).add
    (((zjs ha w).comp contDiff_fst).mul (hp (znW v)))).add
    ((hp 0).mul ((zjs (zjs ha w) v).comp contDiff_fst))
lemma ZEl {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a):
    ContDiff ℝ ∞ (zL8 a):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>
    exact (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).contDiff.comp
      (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Base × LowJet→ Base))
  | inr i=>
    rcases i with ⟨w,k⟩
    fin_cases w
    · have hp:ContDiff ℝ ∞
          (fun p:Base × LowJet=>p.2 (Sum.inr ((0:Fin 7),k))):=
        (ContinuousLinearMap.proj (Sum.inr ((0:Fin 7),k):zlI):LowJet→L[ℝ] ℝ).contDiff.comp
          (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Base × LowJet→ LowJet))
      exact (ha.comp
        (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Base × LowJet→ Base))).mul hp
    · exact Zfa ha 0 k
    · exact Zfa ha 1 k
    · exact zGw ha 0 0 k
    · exact zGw ha 0 1 k
    · exact zGw ha 1 0 k
    · exact zGw ha 1 1 k
lemma ZEk {a:Base→ ℝ} {G:Base→ Space}
    (ha:ContDiff ℝ ∞ a) (hG:ContDiff ℝ ∞ G) (x:Base):
    zL8 a (x,lowJet G x)=lowJet (fun y=>a y • G y) x:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    rcases i with ⟨w,k⟩
    have hfirst (v:Fin 2):zBu a x (lowJet G x) v k=
        zcA (fun y=>a y * G y k) v x:=by
      rw [zDs ha (contDiff_pi.mp hG k)]
      simp only [zBu,zEV]
      rfl
    have hsecond (v w:Fin 2):zu2 a x (lowJet G x) v w k=
        zcA (zcA (fun y=>a y * G y k) w) v x:=by
      rw [ZrR ha (contDiff_pi.mp hG k)]
      simp only [zu2,zEV,zZZ]
      rfl
    fin_cases w
    · rfl
    · exact hfirst 0
    · exact hfirst 1
    · exact hsecond 0 0
    · exact hsecond 0 1
    · exact hsecond 1 0
    · exact hsecond 1 1
public def zBv (a:Base→ ℝ) (J:LowJet):LowJet:=
  zL8 a (zjX J,J)
lemma ZPU {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a):
    ContDiff ℝ ∞ (zBv a):=
  (ZEl ha).comp (zjX.contDiff.prodMk contDiff_id)
@[simp] lemma ZPT {a:Base→ ℝ} {G:Base→ Space}
    (ha:ContDiff ℝ ∞ a) (hG:ContDiff ℝ ∞ G) (x:Base):
    zBv a (lowJet G x)=lowJet (fun y=>a y • G y) x:=by
  simpa only [zBv,zwY] using ZEk ha hG x
public def zxD (a:Base→ ℝ):List (Fin 2)→ Fin 4→ Expression
  | [],k=> .atom [] k (.coeff (fun z=>a (zjX z.1)))
  | v::w,k=>(zxD a w k).slow v
lemma Zfb {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (w:List (Fin 2)) (k:Fin 4):(zxD a w k).zam univ:=by
  induction w with
  | nil=>exact (ha.comp (zjX.contDiff.comp contDiff_fst)).contDiffOn
  | cons v w ih=>exact Expression.zlB isOpen_univ v ih
lemma ZPV {a:Base→ ℝ} {G:Base→ Space}
    (ha:ContDiff ℝ ∞ a) (hG:ContDiff ℝ ∞ G)
    (w:List (Fin 2)) (k:Fin 4) (t:ℝ) (x:Base):
    (zxD a w k).eval G (x,t)=jet (fun y=>a y • G y) w k x:=by
  induction w generalizing x with
  | nil=>
    change G x k * a (zjX (lowJet G x))=a x * G x k
    rw [zwY]
    ring
  | cons v w ih=>
    rw [zxD,Expression.zD7 isOpen_univ isOpen_univ hG
      (mapsTo_univ _ _) v (Zfb ha w k) (mem_univ x) t]
    have he:(fun y=>(zxD a w k).eval G (y,t))=
        jet (fun y=>a y • G y) w k:=funext ih
    rw [he]
    rfl
namespace Expression
public def zqQ (a:Base→ ℝ):Expression→ Expression
  | .coeff c=> .coeff (fun z=>c (zBv a z.1,z.2))
  | .atom w k e=>(zxD a w k).mul (zqQ a e)
  | .add e f=> .add (zqQ a e) (zqQ a f)
lemma ZPX {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {e:Expression} (he:e.zam univ):
    (zqQ a e).zam univ:=by
  induction e with
  | coeff c=>
    have hc:ContDiff ℝ ∞ c:=
      contDiffOn_univ.mp (by simpa only [zam,univ_prod_univ] using he)
    exact (hc.comp (((ZPU ha).comp contDiff_fst).prodMk
      contDiff_snd)).contDiffOn
  | atom w k e ih=>exact zlA (Zfb ha w k) (ih he)
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
lemma ZPW {a:Base→ ℝ} {G:Base→ Space}
    (ha:ContDiff ℝ ∞ a) (hG:ContDiff ℝ ∞ G) (e:Expression) (t:ℝ) (x:Base):
    (zqQ a e).eval G (x,t)=e.eval (fun y=>a y • G y) (x,t):=by
  induction e with
  | coeff c=>
    change c (zBv a (lowJet G x),t)=_
    rw [ZPT ha hG]
    rfl
  | atom w k e ih=>
    rw [zqQ,eval_mul,ZPV ha hG,ih]
    rfl
  | add e f ihe ihf=>
    change (zqQ a e).eval G (x,t) +
      (zqQ a f).eval G (x,t)=_
    rw [ihe,ihf]
    rfl
end Expression
end JP
end SR
end
section
open Set
open scoped ContDiff Topology BigOperators
namespace SR
namespace JP
namespace Expression
public def zET (e:Expression) (T S:Base→ Base)
    (a:Base→ ℝ):Expression:=
  (e.zwR T S).zqQ a
lemma ZDN {T S:Base→ Base} {a:Base→ ℝ}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (ha:ContDiff ℝ ∞ a)
    {e:Expression} (he:e.zam univ):
    (e.zET T S a).zam univ:=
  ZPX ha (zZL hT hS he)
lemma ZDM {T S:Base→ Base} {a:Base→ ℝ}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (ha:ContDiff ℝ ∞ a)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {x:Base} (hx:x∈ U)
    (hrel:(fun y=>a y • H y)=ᶠ[𝓝 x] (G ∘ T))
    (e:Expression) (t:ℝ):
    (e.zET T S a).eval H (x,t)=e.eval G (T x,t):=by
  rw [zET,ZPW ha hH]
  exact ZDs hT hS hU hST hTS hG (ha.smul hH) hx hrel e t
end Expression
namespace Perturbation
public def zAc {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (T S:Base→ Base) (a:Base→ ℝ):Fin 3→ Fin n→ Expression:=
  fun k r=>(P k r).zET T S a
lemma zZT {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k r,(P k r).zam univ)
    {T S:Base→ Base} {a:Base→ ℝ}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (ha:ContDiff ℝ ∞ a)
    (k:Fin 3) (r:Fin n):
    (zAc P T S a k r).zam univ:=
  Expression.ZDN hT hS ha (hP k r)
lemma zZS {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    {T S:Base→ Base} {a:Base→ ℝ}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (ha:ContDiff ℝ ∞ a)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {x:Base} (hx:x∈ U)
    (hrel:(fun y=>a y • H y)=ᶠ[𝓝 x] (G ∘ T)) (ε t:ℝ):
    zb5 (zAc P T S a) ε H t
        (pI x)=
      zb5 P ε G t (pI (T x)):=by
  funext k
  simp only [zb5,LinearIsometryEquiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [zAc,
    Expression.ZDM hT hS ha hU hST hTS hG hH hx hrel]
end Perturbation
end JP
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zpt (i j:A.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ)
    {K:Set Base} (hK:IsCompact K)
    (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
        ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
          ∀ (x:Base),x∈ U→ A.weight i ((chart (i:M)).symm x)≠ 0→
            ∀ ε t:ℝ,
              zb5 P' ε (A.zaj i F) t (JP.pI x)=
                zb5 P ε (A.zaj j F) t
                  (JP.pI (transition (i:M) (j:M) x)):=by
  let e:=transition (i:M) (j:M)
  have hei:ContDiffOn ℝ ∞ e.symm e.target:=by
    have hs:e.symm=transition (j:M) (i:M):=by
      simp [e,transition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    rw [hs]
    exact zjd (j:M) (i:M)
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,T,S,hT,hS,hTe,hST,hTS⟩:=
    JP.zI9 e (zjd (i:M) (j:M)) hei hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,a,ha,hae,_,hrel⟩:=A.Zo4 i j hK hKe
  let U:=U₁ ∩ U₂
  refine ⟨U,hU₁.inter hU₂,fun x hx=>⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx=>hU₁e hx.1,zAc P T S a,
    zZT hP hT hS ha,?_⟩
  intro F hF x hx hw ε t
  have hgerm:(fun y=>a y • A.zaj i F y)=ᶠ[𝓝 x]
      (A.zaj j F ∘ T):=by
    filter_upwards [hrel F x hx.2 hw,hU₁.mem_nhds hx.1] with y hy hyU
    change a y • A.zaj i F y=A.zaj j F (T y)
    rw [hTe hyU]
    exact hy.symm
  have hv:=zZS P hT hS ha hU₁ hST hTS
    (A.za3 j hF) (A.za3 i hF) hx.1 hgerm ε t
  simpa only [hTe hx.1] using hv
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace JP
public def zHf (L:Base→ zae.Tensor→L[ℝ] zae.Tensor)
    (k l:Fin 3):LowJet × ℝ→ ℝ:=
  fun z=>L (zjX z.1) (Pi.single l 1) k
lemma ZUp
    {L:Base→ zae.Tensor→L[ℝ] zae.Tensor}
    (hL:ContDiff ℝ ∞ L) (k l:Fin 3):
    ContDiff ℝ ∞ (zHf L k l):=by
  have hs:ContDiff ℝ ∞ (fun x=>L x (Pi.single l 1) k):=
    contDiff_pi.mp (hL.clm_apply contDiff_const) k
  exact hs.comp (zjX.contDiff.comp contDiff_fst)
namespace zhY
public def zMb (L:Base→ zae.Tensor→L[ℝ] zae.Tensor)
    (E:zhY):zhY:=fun k=>
  Expression.ziy Finset.univ (fun l:Fin 3=>
    (Expression.coeff (zHf L k l)).mul (E l))
lemma ZEs {L:Base→ zae.Tensor→L[ℝ] zae.Tensor}
    (hL:ContDiff ℝ ∞ L) {E:zhY}
    (hE: ∀ k,(E k).zam univ) (k:Fin 3):
    (zMb L E k).zam univ:=by
  apply Expression.zsW
  intro l _
  exact Expression.zlA (ZUp hL k l).contDiffOn (hE l)
lemma ZEr (L:Base→ zae.Tensor→L[ℝ] zae.Tensor)
    (E:zhY) (G:Base→ Space) (x:Base) (t:ℝ):
    eval (zMb L E) G (x,t)=L x (eval E G (x,t)):=by
  have hb:(∑ l:Fin 3,(eval E G (x,t)) l • Pi.single l (1:ℝ))=eval E G (x,t):=by
    ext k
    simp [Pi.single_apply]
  rw [← hb,map_sum]
  funext k
  change (Expression.ziy Finset.univ (fun l:Fin 3=>
    (Expression.coeff (zHf L k l)).mul (E l))).eval G (x,t)=_
  rw [Expression.ziy,Expression.ztX,
    ← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  simp only [Expression.eval_mul,Expression.eval,zHf,zwY,
    map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _
end zhY
namespace Perturbation
public def zup {n:ℕ} (L:Base→ zae.Tensor→L[ℝ] zae.Tensor)
    (P:Fin 3→ Fin n→ Expression):Fin 3→ Fin n→ Expression:=
  fun k r=>zhY.zMb L (fun l=>P l r) k
lemma zAf {n:ℕ}
    {L:Base→ zae.Tensor→L[ℝ] zae.Tensor} (hL:ContDiff ℝ ∞ L)
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k r,(P k r).zam univ)
    (k:Fin 3) (r:Fin n):(zup L P k r).zam univ:=
  zhY.ZEs hL (fun l=>hP l r) k
lemma zAe {n:ℕ}
    (L:Base→ zae.Tensor→L[ℝ] zae.Tensor) (P:Fin 3→ Fin n→ Expression)
    (ε:ℝ) (G:Base→ Space) (t:ℝ) (x:Base):
    zb5 (zup L P) ε G t (pI x)=
      L x (zb5 P ε G t (pI x)):=by
  rw [zDt,zDt,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  congr 1
  exact zhY.ZEr L (fun l=>P l r) G x t
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance XDl:NormedAddCommGroup TF:=inferInstance
local instance XDm:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XDj: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZpJ (i j:A.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ)
    {K:Set Base} (hK:IsCompact K)
    (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
        ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
          ∀ (x:Base),x∈ U→ A.weight i ((chart (i:M)).symm x)≠ 0→
            ∀ ε t:ℝ,
              zb5 P' ε (A.zaj i F) t
                  (JP.pI x)=
                A.zbw i (A.zaL A.zap j
                  (fun y=>zaU (zb5 P ε
                    (A.zaj j F) t (JP.pI y)))) x:=by
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,Q,hQ,hvalue⟩:=
    A.Zpt i j P hP hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,L,hL,hLe,_⟩:=
    A.zTk i j hK hKe
  refine ⟨U₁ ∩ U₂,hU₁.inter hU₂,fun x hx=>⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx=>hU₁e hx.1,zup L Q,
    zAf hL hQ,?_⟩
  intro F hF x hx hw ε t
  have hq:=hvalue F hF x hx.1 hw ε t
  have hr:=A.Zhq i j
    (fun y=>zb5 P ε (A.zaj j F) t
      (JP.pI y)) (hU₁e hx.1)
    (A.outer_one i _ (subset_tsupport (A.weight i) hw))
  calc
    _=L x (zb5 Q ε (A.zaj i F) t
        (JP.pI x)):=
      zAe L Q ε (A.zaj i F) t x
    _=L x (zb5 P ε (A.zaj j F) t
        (JP.pI (transition (i:M) (j:M) x))):=
      congrArg (L x) hq
    _=A.zx1 i j x
        (zb5 P ε (A.zaj j F) t
          (JP.pI (transition (i:M) (j:M) x))):=
      congrArg (fun C:zae.Tensor→L[ℝ] zae.Tensor=>C
        (zb5 P ε (A.zaj j F) t
          (JP.pI (transition (i:M) (j:M) x)))) (hLe hx.2)
    _=_:=hr.symm
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance XC9:NormedAddCommGroup TF:=inferInstance
local instance XDa:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XC7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZT6 (i j:A.centers) (f:Base→ TF)
    {x:Base} (hx:x∈ (chart (i:M)).target)
    (hz:A.outer j ((chart (i:M)).symm x)=0):
    A.zbw i (A.zaL A.zap j f) x=0:=by
  simp only [zbw,Function.comp_apply,zhr,localize,
    indicator_of_mem hx,zdm,zaL,hz,zero_smul,map_zero,smul_zero]
lemma ZPq (i j:A.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ):
    ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ (x:Base),A.zbk i x≠ 0→ ∀ ε t:ℝ,
          zb5 P' ε (A.zaj i F) t (JP.pI x)=
            A.zbw i (A.zaL A.zap j
              (fun y=>zaU (zb5 P ε
                (A.zaj j F) t (JP.pI y)))) x:=by
  obtain ⟨U,hU,hKU,hUe,Q,hQ,hread⟩:=A.ZpJ i j P hP
    (A.zxb i j) (A.zxc i j)
  obtain ⟨χ,hχ,_,_,hχU,hχone⟩:=
    zax.zky (A.zxb i j) hU hKU
  let L:Base→ zae.Tensor→L[ℝ] zae.Tensor:=
    fun x=>χ x • ContinuousLinearMap.id ℝ zae.Tensor
  have hL:ContDiff ℝ ∞ L:=hχ.smul contDiff_const
  refine ⟨zup L Q,zAf hL hQ,?_⟩
  intro F hF x hx ε t
  have hxt:x∈ (chart (i:M)).target:=by
    by_contra hn
    exact hx (by simp only [zbk,indicator_of_notMem hn])
  have hw:A.weight i ((chart (i:M)).symm x)≠ 0:=by
    simpa only [zbk,indicator_of_mem hxt] using hx
  have hvalue:=zAe L Q ε (A.zaj i F) t x
  rw [hvalue]
  change χ x • zb5 Q ε (A.zaj i F) t
    (JP.pI x)=_
  by_cases hz:A.outer j ((chart (i:M)).symm x)=0
  · have hzero:=A.ZT6 i j
      (fun y=>zaU (zb5 P ε (A.zaj j F) t
        (JP.pI y))) hxt hz
    by_cases hxU:x∈ U
    · rw [hread F hF x hxU hw ε t,hzero,smul_zero]
    · have hχx:χ x=0:=
        image_eq_zero_of_notMem_tsupport (fun h=>hxU (hχU h))
      rw [hχx,zero_smul,hzero]
  · have hxK:x∈ A.zAC i j:=by
      refine ⟨(chart (i:M)).symm x,⟨subset_tsupport _ hw,subset_tsupport _ hz⟩,?_⟩
      exact (chart (i:M)).right_inv hxt
    rw [hχone x hxK,one_smul,hread F hF x (hKU hxK) hw ε t]
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Expression
lemma ZvD {ι:Type} (s:Finset ι) (e:ι→ Expression)
    (G:Base→ Space) (z:Base × ℝ):
    (ziy s e).eval G z= ∑ i∈ s,(e i).eval G z:=by
  classical
  rw [ziy,ztX,← List.sum_toFinset _ s.nodup_toList,
    Finset.toList_toFinset]
end Expression
namespace Perturbation
private lemma ZSV {α:Type} [AddCommMonoid α]
    {n N:ℕ} (hnN:n≤ N) (f:Fin n→ α):
    (∑ r:Fin N,if h:r.val < n then f ⟨r.val,h⟩ else 0)= ∑ r:Fin n,f r:=by
  classical
  let g:ℕ→ α:=fun r=>if h:r < n then f ⟨r,h⟩ else 0
  calc
    (∑ r:Fin N,if h:r.val < n then f ⟨r.val,h⟩ else 0)=
        ∑ r∈ Finset.range N,g r:=Fin.sum_univ_eq_sum_range g N
    _= ∑ r∈ Finset.range n,g r:=by
      symm
      apply Finset.sum_subset (Finset.range_mono hnN)
      intro r _ hr
      have hn: ¬ r < n:=fun h=>hr (Finset.mem_range.mpr h)
      simp only [g,dif_neg hn]
    _= ∑ r:Fin n,f r:=by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      change (if h:r.val < n then f ⟨r.val,h⟩ else 0)=f r
      rw [dif_pos r.isLt]
public def zsA {n N:ℕ} (P:Fin 3→ Fin n→ Expression):
    Fin 3→ Fin N→ Expression:=
  fun k r=>if h:r.val < n then P k ⟨r.val,h⟩ else .coeff (fun _=>0)
lemma ZHB {n N:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k r,(P k r).zam univ) (k:Fin 3) (r:Fin N):
    (zsA P k r).zam univ:=by
  unfold zsA
  split
  · exact hP _ _
  · exact contDiffOn_const
lemma ZHC {n N:ℕ} (P:Fin 3→ Fin n→ Expression)
    (hnN:n≤ N) (ε:ℝ) (G:Base→ Space) (t:ℝ):
    zb5 (zsA (N:=N) P) ε G t=
      zb5 P ε G t:=by
  classical
  funext p k
  change (∑ r:Fin N,ε ^ (r.val+1) * (zsA P k r).eval G
      (pI.symm p,t))=
    ∑ r:Fin n,ε ^ (r.val+1) * (P k r).eval G (pI.symm p,t)
  calc
    _= ∑ r:Fin N,if h:r.val < n then
        ε ^ (r.val+1) * (P k ⟨r.val,h⟩).eval G (pI.symm p,t)
        else 0:=by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr:r.val < n
      · simp only [zsA,dif_pos hr]
      · simp only [zsA,dif_neg hr,Expression.eval,mul_zero]
    _=_:=ZSV hnN
      (fun r=>ε ^ (r.val+1) * (P k r).eval G (pI.symm p,t))
public def zl9 {ι:Type} [Fintype ι] (n:ι→ ℕ):ℕ:=
  Finset.univ.sup n
lemma ZCU {ι:Type} [Fintype ι] (n:ι→ ℕ) (i:ι):
    n i≤ zl9 n:=
  Finset.le_sup (f:=n) (Finset.mem_univ i)
public def zGS {ι:Type} [Fintype ι] {n:ι→ ℕ}
    (P:(i:ι)→ Fin 3→ Fin (n i)→ Expression):
    Fin 3→ Fin (zl9 n)→ Expression:=
  fun k r=>Expression.ziy Finset.univ (fun i=>zsA (P i) k r)
lemma ZgH {ι:Type} [Fintype ι] {n:ι→ ℕ}
    {P:(i:ι)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k r,(P i k r).zam univ) (k:Fin 3)
    (r:Fin (zl9 n)):
    (zGS P k r).zam univ:=by
  apply Expression.zsW
  intro i _
  exact ZHB (hP i) k r
lemma ZgI {ι:Type} [Fintype ι] {n:ι→ ℕ}
    (P:(i:ι)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G:Base→ Space) (t:ℝ):
    zb5 (zGS P) ε G t=
      ∑ i,zb5 (P i) ε G t:=by
  classical
  funext p k
  simp only [Finset.sum_apply]
  change (∑ r:Fin (zl9 n),ε ^ (r.val+1) *
      (Expression.ziy Finset.univ (fun i=>zsA (P i) k r)).eval G
        (pI.symm p,t))=
    ∑ i,zb5 (P i) ε G t p k
  simp_rw [Expression.ZvD,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun (ZHC (P i)
    (ZCU n i) ε G t) p) k
end Perturbation
end JP
end SR
end
section
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance Xwi:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zlg {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ (x:Base),A.zbk i x≠ 0→ ∀ ε:ℝ,
          zb5 Q ε (A.zaj i F) 0 (JP.pI x)=
            A.zbw i (A.zen P ε F) x:=by
  classical
  choose Q hQ hvalue using fun j:A.centers=>
    A.ZPq i j (P j) (hP j)
  refine ⟨zGS Q,ZgH hQ,?_⟩
  intro F hF x hx ε
  have hrestore:A.zen P ε F=
      ∑ j:A.centers,A.zaL A.zap j
        (fun y=>zaU (zb5 (P j) ε (A.zaj j F) 0
          (JP.pI y))):=by
    funext p
    simp only [zen,zba,Finset.sum_apply]
  rw [ZgI,hrestore,A.zPD]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact hvalue j F hF x hx ε 0
end SmoothingAtlas
end FS
end SR
end
end
section
namespace SR
namespace zbr
lemma zGx {t:ℝ} (ht:0 < t) (a b c:ℝ):
    (t ^ a * t ^ b) / t ^ c=t ^ (a + b - c):=by
  rw [← Real.rpow_add ht,Real.rpow_sub ht]
lemma zGy {t:ℝ} (ht:0 < t) (a b c d e:ℝ):
    (t ^ a * (t ^ b / t ^ c) ^ d) / (t ^ e) ^ (2:ℕ)=
      t ^ (a + (b - c) * d - 2 * e):=by
  rw [← Real.rpow_sub ht,← Real.rpow_mul ht.le]
  rw [← Real.rpow_natCast (t ^ e) 2,← Real.rpow_mul ht.le]
  rw [zGx ht]
  congr 1
  ring
lemma zOJ {t:ℝ} (ht:0 < t) (a b c:ℝ):
    ((t ^ a) ^ (3:ℕ) / t ^ b) / (t ^ c) ^ (2:ℕ)=
      t ^ (3 * a - b - 2 * c):=by
  rw [← Real.rpow_natCast (t ^ a) 3,← Real.rpow_mul ht.le]
  rw [← Real.rpow_natCast (t ^ c) 2,← Real.rpow_mul ht.le]
  rw [← Real.rpow_sub ht,← Real.rpow_sub ht]
  congr 1
  ring
end zbr
end SR
end
section
open Set Filter
open scoped Topology BigOperators
namespace SR
namespace zbr
lemma zdK (c p b:ℝ) (hp:0 < p) (hb:0 < b):
    ∃ ε:ℝ,0 < ε∧ε≤ 1∧ ∀ t:ℝ,0 < t→ t < ε→ c*t^p < b:=by
  have hf:ContinuousAt (fun t:ℝ=>c*t^p) 0:=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 p (Or.inr hp.le))
  have he: ∀ᶠ t in 𝓝 (0:ℝ),c*t^p < b:=
    hf.eventually (gt_mem_nhds (by simpa only [Real.zero_rpow hp.ne',mul_zero] using hb))
  obtain ⟨ε,hε,heε⟩:=Metric.eventually_nhds_iff.mp he
  refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,?_⟩
  intro t ht hsmall
  apply heε
  simpa only [Real.dist_eq,sub_zero,abs_of_pos ht] using hsmall.trans_le (min_le_left ε 1)
end zbr
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma za1.ZQX {q m:ℕ} {t τ A C:ℝ} {f:Base→ V}
    (hb:za1 q 0 t A f) (hc:za1 q m t C f)
    (ht:0 < t) (hτ:0≤ τ) (hτt:τ≤ t) (hA:0≤ A) (hC:0≤ C):
    za1 q m τ (A + (τ / t) * C) f:=by
  intro j hj x
  by_cases hjq:j≤ q
  · have h:=hb j (by omega) x
    simp only [Nat.sub_eq_zero_of_le hjq,pow_zero,one_mul] at h ⊢
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hτ ht.le) hC))
  · have hp:(τ / t) ^ (j - q)≤ τ / t:=by
      simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hτ ht.le)
        ((div_le_one ht).mpr hτt) (show 1≤ j - q by omega)
    calc
      _≤ τ ^ (j - q) * (C / t ^ (j - q)):=
        mul_le_mul_of_nonneg_left (hc.zgn ht hj x) (pow_nonneg hτ _)
      _=(τ / t) ^ (j - q) * C:=by rw [div_pow]; ring
      _≤ (τ / t) * C:=mul_le_mul_of_nonneg_right hp hC
      _≤ _:=le_add_of_nonneg_left hA
lemma za1.add {q m:ℕ} {s A B:ℝ} {f g:Base→ V}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (hs:0≤ s)
    (hb:za1 q m s A f) (hc:za1 q m s B g):
    za1 q m s (A + B) (f + g):=by
  intro j hj x
  rw [iteratedFDeriv_add_apply (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  calc
    _≤ s ^ (j - q) * (‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hs _)
    _=s ^ (j - q) * ‖iteratedFDeriv ℝ j f x‖ +
        s ^ (j - q) * ‖iteratedFDeriv ℝ j g x‖ :=by ring
    _≤ _:=add_le_add (hb j hj x) (hc j hj x)
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZfF {q m:ℕ} {t τ P C:ℝ} {f:M→ V}
    (hb:A.za1 q 0 t P f) (hc:A.za1 q m t C f)
    (ht:0 < t) (hτ:0≤ τ) (hτt:τ≤ t) (hP:0≤ P) (hC:0≤ C):
    A.za1 q m τ (P + (τ / t) * C) f:=
  fun i=>(hb i).ZQX (hc i) ht hτ hτt hP hC
lemma zxK {q m:ℕ} {t τ P C D:ℝ} {f u:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f)
    (hu:ContMDiff pM 𝓘(ℝ,V) ∞ u)
    (hb:A.za1 q 0 t P f) (hc:A.za1 q m t C f)
    (hd:A.za1 q m τ D u)
    (ht:0 < t) (hτ:0≤ τ) (hτt:τ≤ t) (hP:0≤ P) (hC:0≤ C):
    A.za1 q m τ (P + (τ / t) * C + D) (f + u):=by
  have hsh:=A.ZfF hb hc ht hτ hτt hP hC
  intro i
  rw [zwS]
  exact (hsh i).add
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hu) hτ (hd i)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE JP
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ZQP {f:Base→ V} {s C:ℝ} {q m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb:WE.WB univ s (q+m) C f):
    za1 q m s (C/s^q) f:=by
  intro j hj x
  have hh:=hb.zgn hs hj (mem_univ x)
  rw [iteratedFDerivWithin_univ] at hh
  by_cases hq:q≤ j
  · have he:s^j=s^(j-q)*s^q:=by rw [← pow_add,Nat.sub_add_cancel hq]
    calc
      _≤ s^(j-q)*(C/s^j):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _=_:=by rw [he]; field_simp
  · have hjq:j≤ q:=by omega
    simp only [Nat.sub_eq_zero_of_le hjq,pow_zero,one_mul]
    exact hh.trans (div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 hjq))
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zym {F:M→ V} {s C:ℝ} {q m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb:A.WB s (q+m) C F):A.za1 q m s (C/s^q) F:=
  fun i=>ZQP hs hs1 hC (hb i)
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped Topology
namespace SR
namespace zae
open SM (Base)
lemma Zoy {K Ω:Set Base} (hK:IsCompact K)
    (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω) {reference:Base→ Tensor}
    (href:ContinuousOn reference Ω) (Q:Tensor→L[ℝ] ℝ)
    (hpos: ∀ x∈ K,0 < Q (reference x)):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧IsCompact (closure U)∧closure U ⊆ Ω∧
      ∃ r ρ R:ℝ,0 < r∧0 < ρ∧0 < R∧
        ∀ x∈ closure U,ρ + ‖Q‖*r≤ Q (reference x)∧
          Q (reference x)≤ R - ‖Q‖*r:=by
  have hf:ContinuousOn (fun x=>Q (reference x)) Ω:=Q.continuous.comp_continuousOn href
  obtain ⟨a,ha,hab⟩:=hK.exists_forall_le' (hf.mono hKΩ) hpos
  let O:=Ω ∩ (fun x=>Q (reference x)) ⁻¹' Ioi (a/2)
  have hO:IsOpen O:=hf.isOpen_inter_preimage hΩ isOpen_Ioi
  have hKO:K ⊆ O:=by
    intro x hx
    exact ⟨hKΩ hx,lt_of_lt_of_le (by linarith) (hab x hx)⟩
  obtain ⟨U,hU,hKU,hUc,hUO⟩:=zax.zjM hK hO hKO
  have hUΩ:closure U ⊆ Ω:=fun x hx=>(hUO hx).1
  obtain ⟨C,hC⟩:=hUc.exists_bound_of_continuousOn (hf.mono hUΩ)
  let r:=(a/8)/(‖Q‖+1)
  have hr:0 < r:=div_pos (by linarith) (by positivity)
  have heq:(‖Q‖+1)*r=a/8:=by
    dsimp [r]
    field_simp
  have hnr:‖Q‖*r≤ a/8:=by nlinarith [norm_nonneg Q]
  refine ⟨U,hU,hKU,hUc,hUΩ,r,a/8,|C|+‖Q‖*r+1,hr,by linarith,by positivity,?_⟩
  intro x hx
  have hl:a/2 < Q (reference x):=(hUO hx).2
  have hu:Q (reference x)≤ |C| :=
    (le_abs_self _).trans ((hC x hx).trans (le_abs_self C))
  constructor <;> linarith
end zae
end SR
end
section
open Set Filter TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace SR
namespace zai
open SM RM zae
lemma ZoY {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (K:Compacts Base) (hImm: ∀ x∈ (K:Set Base),Function.Injective (fderiv ℝ F x))
    (ξ:Base) (hgood: ∀ x∈ (K:Set Base),Good (zak F x) ξ):
    ∃ Ω:Set Base,IsOpen Ω∧(K:Set Base) ⊆ Ω∧
      ∀ x∈ Ω,Function.Injective (fderiv ℝ F x)∧Good (zak F x) ξ:=by
  let Ω:Set Base:={x | NF.gramDet (zaa dx F x) (zaa dy F x)≠ 0∧
    Good (zak F x) ξ}
  have hΩ:IsOpen Ω:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hd:=(zy7 hF).continuousAt.eventually_ne hx.1
    have hg:=zua (zv4 hF x hx.1).continuousAt
      continuousAt_const hx.2
    exact hd.and hg
  refine ⟨Ω,hΩ,?_,?_⟩
  · intro x hx
    exact ⟨zfX _ (hImm x hx),hgood x hx⟩
  · intro x hx
    exact ⟨zmP _ hx.1,hx.2⟩
lemma Zpq {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (K:Compacts Base) (hImm: ∀ x∈ (K:Set Base),Function.Injective (fderiv ℝ F x))
    (ξ:Fin 3→ Base)
    (hgood: ∀ j x,x∈ (K:Set Base)→ Good (zak F x) (ξ j))
    (Q:Fin 3→ zae.Tensor→L[ℝ] ℝ) (H:Base→ zae.Tensor) (hH:Continuous H)
    (hpos: ∀ j x,x∈ (K:Set Base)→ 0 < Q j (H x)):
    ∃ r ρ R:ℝ,0 < r∧0 < ρ∧0 < R∧
      ∃ U K₁ Ω:Fin 3→ Set Base,
        (∀ j,IsOpen (U j))∧(∀ j,IsCompact (K₁ j))∧(∀ j,IsOpen (Ω j))∧
        (∀ j,(K:Set Base) ⊆ U j)∧(∀ j,U j ⊆ K₁ j)∧(∀ j,K₁ j ⊆ Ω j)∧
        (∀ j x,x∈ Ω j→ Function.Injective (fderiv ℝ F x)∧
          Good (zak F x) (ξ j))∧
        (∀ j x,x∈ K₁ j→ ρ + ‖Q j‖*r≤ Q j (H x)∧
          Q j (H x)≤ R - ‖Q j‖*r):=by
  classical
  choose Ω hΩ hKΩ hgeom using fun j=>
    ZoY hF K hImm (ξ j) (hgood j)
  choose U hU hKU hUc hUΩ a b c ha hb hc hmargin using fun j=>
    Zoy K.isCompact (hΩ j) (hKΩ j) hH.continuousOn (Q j) (hpos j)
  let r:=min (a 0) (min (a 1) (a 2))
  let ρ:=min (b 0) (min (b 1) (b 2))
  let R:= ∑ j:Fin 3,c j
  have hr:0 < r:=lt_min (ha 0) (lt_min (ha 1) (ha 2))
  have hρ:0 < ρ:=lt_min (hb 0) (lt_min (hb 1) (hb 2))
  have hra (j:Fin 3):r≤ a j:=by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hρb (j:Fin 3):ρ≤ b j:=by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hcR (j:Fin 3):c j≤ R:=
    Finset.single_le_sum (fun k _=>(hc k).le) (Finset.mem_univ j)
  have hR:0 < R:=(hc 0).trans_le (hcR 0)
  refine ⟨r,ρ,R,hr,hρ,hR,U,(fun j=>closure (U j)),Ω,
    hU,hUc,hΩ,hKU,(fun _=>subset_closure),hUΩ,hgeom,?_⟩
  intro j x hx
  have hm:=hmargin j x hx
  have hn:‖Q j‖*r≤ ‖Q j‖*a j:=
    mul_le_mul_of_nonneg_left (hra j) (norm_nonneg _)
  have hl:=hρb j
  have hu:=hcR j
  constructor <;> linarith
end zai
end SR
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae zai WE RM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public structure Zjx (F:M→ Space) (Q:A.centers→ zaT)
    (reference:A.centers→ SM.Base→ Tensor) where
  r:ℝ
  ρ:ℝ
  R:ℝ
  r_pos:0 < r
  ρ_pos:0 < ρ
  R_pos:0 < R
  Ω:A.centers→ Fin 3→ Set SM.Base
  U:A.centers→ Fin 3→ Set SM.Base
  K:A.centers→ Fin 3→ Set SM.Base
  openΩ: ∀ i j,IsOpen (Ω i j)
  openU: ∀ i j,IsOpen (U i j)
  compactK: ∀ i j,IsCompact (K i j)
  UK: ∀ i j,U i j ⊆ K i j
  KΩ: ∀ i j,K i j ⊆ Ω i j
  support: ∀ i j,(zad (A.zan i):Set SM.Base) ⊆ U i j
  immersion: ∀ i j x,x∈ Ω i j→
    Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)
  good: ∀ i j x,x∈ Ω i j→
    Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j)
  U₀:A.centers→ Set JP.Base
  K₀:A.centers→ Compacts JP.Base
  openU₀: ∀ i,IsOpen (U₀ i)
  U₀K₀: ∀ i,U₀ i ⊆ K₀ i
  supportU₀: ∀ i,(A.zan i:Set JP.Base) ⊆ U₀ i
  margin: ∀ i j x,x∈ U i j→
    ρ + ‖(Q i).Q j‖*r≤ (Q i).Q j (reference i x)∧
      (Q i).Q j (reference i x)≤ R - ‖(Q i).Q j‖*r
lemma zKV (F:M→ Space)
    (hF:ContMDiff pM sM ∞ F) (Q:A.centers→ zaT)
    (hImm: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (reference:A.centers→ SM.Base→ Tensor)
    (href: ∀ i,Continuous (reference i))
    (hpos: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      0 < (Q i).Q j (reference i x)):Nonempty (A.Zjx F Q reference):=by
  classical
  choose r ρ R hr hρ hR U K Ω hU hK hΩ hs hUK hKΩ hg hm using fun i:A.centers=>
    Zpq
      (sC.contDiff.comp (A.zbl i hF))
      (zad (A.zan i)) (hImm i) (Q i).ξ (hgood i)
      (Q i).Q (reference i) (href i) (hpos i)
  obtain ⟨r₀,hr₀,_,hrr⟩:=zgo r hr
  obtain ⟨ρ₀,hρ₀,_,hρρ⟩:=zgo ρ hρ
  let R₀:ℝ:=1 + ∑ i:A.centers,R i
  have hR₀:0 < R₀:=by
    have hsum:0≤ ∑ i:A.centers,R i:=Finset.sum_nonneg (fun i _=>(hR i).le)
    exact add_pos_of_pos_of_nonneg zero_lt_one hsum
  have hRR (i:A.centers):R i≤ R₀:=by
    have hh:=Finset.single_le_sum (fun j _=>(hR j).le) (Finset.mem_univ i)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  choose U₀ hU₀ hKU₀ hUc₀ _ using fun i:A.centers=>
    zax.zjM (A.zan i).isCompact
      isOpen_univ (subset_univ _)
  refine ⟨{
    r:=r₀,ρ:=ρ₀,R:=R₀,r_pos:=hr₀,ρ_pos:=hρ₀,R_pos:=hR₀
    Ω:=Ω,U:=U,K:=K,openΩ:=hΩ,openU:=hU,compactK:=hK
    UK:=hUK,KΩ:=hKΩ,support:=hs
    immersion:=fun i j x hx=>(hg i j x hx).1
    good:=fun i j x hx=>(hg i j x hx).2
    U₀:=U₀,K₀:=fun i=>⟨closure (U₀ i),hUc₀ i⟩
    openU₀:=hU₀,U₀K₀:=fun _=>subset_closure,supportU₀:=hKU₀
    margin:= ?_
  }⟩
  intro i j x hx
  have hh:=hm i j x (hUK i j hx)
  have hn:=mul_le_mul_of_nonneg_left (hrr i) (norm_nonneg ((Q i).Q j))
  have hl:=hρρ i
  have hu:=hRR i
  constructor <;> linarith
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zqU {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (a:ℝ):
    ContMDiff pM sM ∞ (a • F):=
  (a • ContinuousLinearMap.id ℝ Space).contDiff.contMDiff.comp hF
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zB4 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {s C:ℝ} {m:ℕ}
    (hb:A.WB s m C F) (a:ℝ):
    A.WB s m (|a| * C) (a • F):=by
  intro i
  rw [zuk]
  exact (hb i).const_smul uniqueDiffOn_univ
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn a
lemma ZfC {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {s C a:ℝ} {q m:ℕ}
    (_hs:0≤ s) (hC:0≤ C) (ha: |a| ≤ 1)
    (hb:A.za1 q m s C F):A.za1 q m s C (a • F):=by
  intro i j hj x
  have hf:=zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF
  change s^(j-q)*‖iteratedFDeriv ℝ j (localize (i:M) (A.weight i) (a • F)) x‖ ≤ C
  rw [zuk,iteratedFDeriv_const_smul_apply (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    norm_smul,Real.norm_eq_abs]
  calc
    _= |a| * (s^(j-q)*‖iteratedFDeriv ℝ j (localize (i:M) (A.weight i) F) x‖):=by ring
    _≤ |a| * C:=mul_le_mul_of_nonneg_left (hb i j hj x) (abs_nonneg a)
    _≤ C:=by nlinarith
omit [CompactSpace M] in
lemma zOP {F:M→ Space} {P:ℝ} {q:ℕ}
    (hb:A.za1 q 0 1 P F):A.WB 1 q P F:=by
  intro i j hj x _
  have hh:=hb i j (by omega) x
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZT7 (i:A.centers) (c:ℝ) (u: ∀ p:M,CT p):
    A.zbw i (c • u)=c • A.zbw i u:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_mem hx,zdm,Pi.smul_apply,map_smul]
    rw [smul_comm]
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_notMem hx,map_zero,Pi.smul_apply,smul_zero]
lemma ZcP {n:A.centers→ ℕ} {m:ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ)
    (i:A.centers) {Q:Fin 3→ Fin m→ Expression}
    (hQ: ∀ k l,(Q k l).zam univ)
    (x:Base)
    (hrep: ∀ (F:M→ Space),ContMDiff pM sM ∞ F→ ∀ ε:ℝ,
      zb5 Q ε (A.zaj i F) 0 (pI x)=
        A.zbw i (A.zen P ε F) x)
    {F X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hX:ContMDiff pM sM ∞ X) (ε:ℝ):
    zeY Q ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0 (pI x)=
      A.zbw i (A.zdP P ε F X) x:=by
  have hl:=zUw hQ ε 0
    (A.za3 i hF) (A.za3 i hX) x
  have hr:=A.Zhp i x
    (A.ZkW hP ε hF hX ((chart (i:M)).symm x))
  have he:(fun s:ℝ=>zb5 Q ε
      (A.zaj i F+s • A.zaj i X) 0 (pI x))=
      (fun s:ℝ=>A.zbw i (A.zen P ε (F+s • X)) x):=by
    funext s
    rw [← A.zEH]
    exact hrep (F+s • X) (hF.add (zqU hX s)) ε
  rw [he] at hl
  exact hl.unique hr
lemma ZKt {n:A.centers→ ℕ} {m:ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ)
    (i:A.centers) {Q:Fin 3→ Fin m→ Expression}
    (hQ: ∀ k l,(Q k l).zam univ)
    (x:Base)
    (hrep: ∀ (F:M→ Space),ContMDiff pM sM ∞ F→ ∀ ε:ℝ,
      zb5 Q ε (A.zaj i F) 0 (pI x)=
        A.zbw i (A.zen P ε F) x)
    {F X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hX:ContMDiff pM sM ∞ X) (ε:ℝ):
    zc5 Q ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0 (pI x)=
      A.zbw i (A.zdq P ε F X) x:=by
  have hl:=zUz hQ ε 0
    (A.za3 i hF) (A.za3 i hX) x
  have hr:=A.Zhp
    (f:=fun s=>A.zdP P ε (F+s • X) X)
    (f':=(2:ℝ) • A.zdq P ε F X) i x
    (A.ZkX hP ε hF hX ((chart (i:M)).symm x))
  have he:(fun s:ℝ=>zeY Q ε
      (A.zaj i F+s • A.zaj i X)
      (A.zaj i X ∘ pI.symm) 0 (pI x))=
      (fun s:ℝ=>A.zbw i (A.zdP P ε (F+s • X) X) x):=by
    funext s
    rw [← A.zEH]
    exact A.ZcP hP i hQ x hrep
      (hF.add (zqU hX s)) hX ε
  rw [he] at hl
  have hh:=hl.unique hr
  have hs:=congrFun (A.ZT7 i (2:ℝ)
    (A.zdq P ε F X)) x
  rw [hs] at hh
  have hc:=congrArg (fun t:Tensor=>(1/2:ℝ) • t) hh
  simpa only [Pi.smul_apply,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] using hc
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zRw {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zb5 Q ε (A.zaj i F) 0 (pI x)=
            A.zbw i (A.zen P ε F) x:=by
  obtain ⟨Q,hQ,hrep⟩:=A.Zlg P hP i
  refine ⟨Q,hQ,?_⟩
  intro F hF x hx ε
  have hc:=isClosed_eq
    ((zwf hQ (A.za3 i hF) ε).continuous.comp
      pI.continuous)
    (A.zq3 i (A.zIa hP hF ε)).continuous
  have hd:Function.support (A.zbk i) ⊆
      {x | zb5 Q ε (A.zaj i F) 0 (pI x)=
        A.zbw i (A.zen P ε F) x}:=
    fun y hy=>hrep F hF y hy ε
  exact closure_minimal hd hc (by rwa [← A.zlN i] at hx)
lemma Zlb {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      (∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zb5 Q ε (A.zaj i F) 0 (pI x)=
            A.zbw i (A.zen P ε F) x)∧
      (∀ (F X:M→ Space),ContMDiff pM sM ∞ F→
        ContMDiff pM sM ∞ X→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zeY Q ε (A.zaj i F)
              (A.zaj i X ∘ pI.symm) 0 (pI x)=
            A.zbw i (A.zdP P ε F X) x)∧
      (∀ (F X:M→ Space),ContMDiff pM sM ∞ F→
        ContMDiff pM sM ∞ X→
        ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
          zc5 Q ε (A.zaj i F)
              (A.zaj i X ∘ pI.symm) 0 (pI x)=
            A.zbw i (A.zdq P ε F X) x):=by
  obtain ⟨Q,hQ,hvalue⟩:=A.zRw P hP i
  refine ⟨Q,hQ,hvalue,?_,?_⟩
  · intro F X hF hX x hx ε
    exact A.ZcP hP i hQ x
      (fun G hG ε=>hvalue G hG x hx ε) hF hX ε
  · intro F X hF hX x hx ε
    exact A.ZKt hP i hQ x
      (fun G hG ε=>hvalue G hG x hx ε) hF hX ε
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZsT (i:B.centers) (j:A.centers) (h:Base→ V):
    localize (i:M) (B.weight i) (restore (j:M) (A.outer j) h)=
      fun x=>localize (i:M) (B.weight i) (A.outer j) x •
        h (transition (i:M) (j:M) x):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · simp only [localize,restore,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [localize,restore,indicator_of_mem hi,indicator_of_notMem hj,hz,smul_zero,zero_smul]
  · simp only [localize,indicator_of_notMem hi,zero_smul]
lemma ZsU (i:B.centers) (j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→
      WE.WB univ s m C h→
      WE.WB univ s m (D*C)
        (localize (i:M) (B.weight i) (restore (j:M) (A.outer j) h)):=by
  let K:=(chart (i:M)) '' (tsupport (B.weight i) ∩ tsupport (A.outer j))
  have hK:IsCompact K:=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono (fun _ h=>B.weight_support i h.1))
  have hKO:K ⊆ (transition (i:M) (j:M)).source:=by
    rintro x ⟨p,hp,rfl⟩
    refine ⟨(chart (i:M)).map_source (B.weight_support i hp.1),?_⟩
    change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
    rw [(chart (i:M)).left_inv (B.weight_support i hp.1)]
    exact A.outer_support j hp.2
  obtain ⟨D,hD,hd⟩:=zC3 (V:=V)
    (transition (i:M) (j:M)).open_source hK hKO
    (zdf (i:M) (B.weight_smooth i) (B.weight_support i) (A.outer_smooth j))
    (zsi (i:M) (B.weight_support i) (A.outer j))
    (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hb
  rw [A.ZsT B]
  exact hd h s C hs hs1 hC hh hb
lemma zti (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.WB s m C F→ B.WB s m (D*C) F:=by
  classical
  choose D hD hd using fun (i:B.centers) (j:A.centers)=>
    A.ZsU (V:=V) B i j m
  refine ⟨∑ i:B.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro F s C hs hs1 hC hF hb i
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j*C)
    (fun j=>localize (i:M) (B.weight i)
      (restore (j:M) (A.outer j) (localize (j:M) (A.weight j) F)))
    (fun j _=>(zdf (i:M) (B.weight_smooth i) (B.weight_support i)
      (ze2 (j:M) (A.outer_smooth j) (A.outer_support j)
        (zdf (j:M) (A.weight_smooth j) (A.weight_support j) hF))).contDiffOn)
    (fun j _=>hd i j _ s C hs hs1 hC
      (zdf (j:M) (A.weight_smooth j) (A.weight_support j) hF) (hb j))
  have he:localize (i:M) (B.weight i) F=fun x=> ∑ j:A.centers,
      localize (i:M) (B.weight i)
        (restore (j:M) (A.outer j) (localize (j:M) (A.weight j) F)) x:=by
    conv_lhs=>rw [← A.zGT F]
    exact zul Finset.univ _ _ _
  rw [he]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum
    (fun k _=>Finset.sum_nonneg (fun j _=>hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zRs {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    (F X:M→ Space) {p:M} (hp:p ∉ tsupport X):
    A.zdP P ε F X p=0:=by
  classical
  unfold zdP zba
  apply Finset.sum_eq_zero
  intro i _
  by_cases ho:A.outer i p=0
  · simp only [zaL,ho,zero_smul]
  · have hps:=A.outer_support i (subset_tsupport (A.outer i) ho)
    have hz:=A.zz3 i hps (notMem_tsupport_iff_eventuallyEq.mp hp)
    have hn:chart (i:M) p ∉ tsupport (A.zaj i X):=
      notMem_tsupport_iff_eventuallyEq.mpr hz
    have hcomp:(A.zaj i X ∘ pI.symm) ∘
        pI=A.zaj i X:=by
      funext y
      simp only [Function.comp_apply,pI.symm_apply_apply]
    have he:zeY (P i) ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0
        (pI (chart (i:M) p))=0:=by
      funext k
      simp only [zeY,linearized,hcomp,
        pI.symm_apply_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [(P i k l).zB0 (A.zaj i F) hn 0,mul_zero]
    simp only [zaL,he,map_zero,smul_zero]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZS8 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (i:A.centers) (Q:Fin 3→ Fin m→ Expression)
    (F X:M→ Space)
    (hsp:tsupport X ⊆ tsupport (A.weight i)) (ε:ℝ)
    (hread: ∀ x∈ (A.zan i:Set Base),
      zeY Q ε (A.zaj i F)
          (A.zaj i X ∘ pI.symm) 0 (pI x)=
        A.zbw i (A.zdP P ε F X) x):
    A.zdP P ε F X=A.zaL A.zap i
      (fun x=>zaU (zeY Q ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0 (pI x))):=by
  funext p
  by_cases hp:p∈ tsupport (A.weight i)
  · have he:=A.ZeJ i (A.zdP P ε F X) hp
      (A.zvm _ p)
    have hr:=hread (chart (i:M) p) ⟨p,hp,rfl⟩
    change _=A.outer i p • (A.zap i).symmL ℝ p (zaU _)
    rw [hr]
    exact he.symm
  · have hX:p ∉ tsupport X:=fun hx=>hp (hsp hx)
    rw [A.zRs P ε F X hX]
    by_cases ho:A.outer i p=0
    · simp only [zaL,ho,zero_smul]
    · have hsource:=A.outer_support i (subset_tsupport (A.outer i) ho)
      have hn:chart (i:M) p ∉ tsupport (A.zaj i X):=
        notMem_tsupport_iff_eventuallyEq.mpr
          (A.zz3 i hsource (notMem_tsupport_iff_eventuallyEq.mp hX))
      have hcomp:(A.zaj i X ∘ pI.symm) ∘
          pI=A.zaj i X:=by
        funext y
        simp only [Function.comp_apply,pI.symm_apply_apply]
      have hz:zeY Q ε (A.zaj i F)
          (A.zaj i X ∘ pI.symm) 0
          (pI (chart (i:M) p))=0:=by
        funext k
        simp only [zeY,linearized,hcomp,
          pI.symm_apply_apply,Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro l _
        rw [(Q k l).zB0 (A.zaj i F) hn 0,mul_zero]
      simp only [zaL,hz,map_zero,smul_zero]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance XCL:NormedAddCommGroup TF:=inferInstance
local instance XCM:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCJ: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZPn {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (i:A.centers) (Q:Fin 3→ Fin m→ Expression)
    (F:M→ Space) (X:RM.RField 4)
    (hsp:tsupport X ⊆ (zad (A.zan i):Set SM.Base)) (ε:ℝ)
    (hread: ∀ x∈ (A.zan i:Set Base),
      zeY Q ε (A.zaj i F) X 0 (pI x)=
        A.zbw i (A.zdP P ε F
          (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI))) x):
    A.zdP P ε F
      (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI))=
      A.zaL A.zap i (fun x=>zaU
        (zeY Q ε (A.zaj i F) X 0 (pI x))):=by
  have hs:=A.zqN i (sC.symm ∘ X)
    ((tsupport_comp_subset (g:=sC.symm) (map_zero _) X).trans hsp)
  have he:A.zaj i (restore (i:M) (A.outer i)
      ((sC.symm ∘ X) ∘ pI)) ∘ pI.symm=X:=by
    rw [A.zz4 i X hsp]
    funext y
    simp only [Function.comp_apply,pI.apply_symm_apply]
  have hh:=A.ZS8 P i Q F
    (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI)) hs ε
  simpa only [he] using hh (by simpa only [he] using hread)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zKU:
    ∃ (U:A.centers→ Set JP.Base) (K:A.centers→ Compacts JP.Base),
      (∀ i,IsOpen (U i))∧(∀ i,U i ⊆ K i)∧
      (∀ i,(A.zan i:Set JP.Base) ⊆ U i)∧
      (∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i):=by
  classical
  have hc (i:A.centers):IsCompact ((chart (i:M)) '' tsupport (A.outer i)):=
    (isClosed_tsupport (A.outer i)).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono (A.outer_support i))
  choose U hU hKU hUc _ using fun i=>zax.zjM
    (hc i) isOpen_univ (subset_univ _)
  refine ⟨U,fun i=>⟨closure (U i),hUc i⟩,hU,fun _=>subset_closure,?_,hKU⟩
  intro i x hx
  obtain ⟨p,hp,rfl⟩:=hx
  apply hKU i
  refine ⟨p,subset_tsupport (A.outer i) ?_,rfl⟩
  change A.outer i p≠ 0
  rw [A.outer_one i p hp]
  exact one_ne_zero
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZkZ {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression) (ε:ℝ) (F:M→ Space):
    A.zdP P ε F 0=0:=by
  funext p
  exact A.zRs P ε F 0 (by simp)
lemma ZkY {n:A.centers→ ℕ} {ι:Type}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression) (ε:ℝ) (F:M→ Space)
    (S:Finset ι) (X:ι→ M→ Space) (hX: ∀ i,ContMDiff pM sM ∞ (X i)):
    A.zdP P ε F (∑ i∈ S,X i)=
      ∑ i∈ S,A.zdP P ε F (X i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty,A.ZkZ]
  | @insert i S hi ih=>
    have hs:ContMDiff pM sM ∞ (∑ j∈ S,X j):=by
      convert ContMDiff.sum (t:=S) (fun j _=>hX j) using 1
      funext p
      simp only [Finset.sum_apply]
    rw [Finset.sum_insert hi,A.zRq P ε F (hX i) hs,ih,
      Finset.sum_insert hi]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance Xwz:NormedAddCommGroup TF:=inferInstance
local instance XwA:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZKf {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ):
    ∃ Q:A.centers→ Fin 3→ Fin (zl9 n)→ Expression,
      (∀ i k r,(Q i k r).zam univ)∧
      A.zk6 P Q∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ (X:A.centers→ RM.RField 4),(∀ i,ContDiff ℝ ∞ (X i))→
      (∀ i,tsupport (X i) ⊆ (zad (A.zan i):Set SM.Base))→
      ∀ ε:ℝ,
        A.zdP P ε F (sC.symm ∘ A.zff X)=
          A.zba (fun i=>zeY (Q i) ε (A.zaj i F) (X i) 0):=by
  classical
  choose Q hQ _ hfirst hsecond using fun i=>A.Zlb P hP i
  refine ⟨Q,hQ,?_,?_⟩
  · intro F X hF hX i x hx ε
    exact hsecond i F X hF hX x hx ε
  · intro F hF X hX hsp ε
    let Y:A.centers→ M→ Space:=fun i=>restore (i:M) (A.outer i)
      ((sC.symm ∘ X i) ∘ pI)
    have hY (i:A.centers):ContMDiff pM sM ∞ (Y i):=
      ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
        ((sC.symm.contDiff.comp (hX i)).comp pI.contDiff)
    have hdir (i:A.centers):A.zdP P ε F (Y i)=
        A.zaL A.zap i (fun x=>zaU
          (zeY (Q i) ε (A.zaj i F) (X i) 0 (pI x))):=by
      apply A.ZPn P i (Q i) F (X i) (hsp i) ε
      intro x hx
      have hh:=hfirst i F (Y i) hF (hY i) x hx ε
      have he:A.zaj i (Y i) ∘ pI.symm=X i:=by
        rw [show Y i=restore (i:M) (A.outer i)
          ((sC.symm ∘ X i) ∘ pI) from rfl,
          A.zz4 i (X i) (hsp i)]
        funext y
        simp only [Function.comp_apply,pI.apply_symm_apply]
      rwa [he] at hh
    have he:sC.symm ∘ A.zff X= ∑ i:A.centers,Y i:=
      A.zKJ X
    rw [he,A.ZkY P ε F Finset.univ Y hY]
    funext p
    simp only [zba,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (hdir i) p
lemma zXO {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ):
    ∃ Q:A.centers→ Fin 3→ Fin (zl9 n)→ Expression,
      (∀ i k r,(Q i k r).zam univ)∧
      A.zk6 P Q∧
      A.zow P Q:=by
  obtain ⟨Q,hQ,hquad,hpoly⟩:=A.ZKf P hP
  refine ⟨Q,hQ,hquad,?_⟩
  intro F hF X hX hsp ε
  rw [A.zD4 hF X hX hsp,hpoly F hF X hX hsp ε,
    ← A.zh9]
  congr 1
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XyE:NormedAddCommGroup TF:=inferInstance
local instance XyF:NormedSpace ℝ TF:=inferInstance
local instance XyC: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zlj {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i)
    (Q:A.centers→ Set LowJet) (hQ: ∀ i,IsCompact (Q i))
    (m:ℕ) (B:A.centers→ ℝ) (hB: ∀ i,1≤ B i):
    ∃ D:ℝ,0≤ D∧ ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
      (∀ i,MapsTo (lowJet (A.zaj i G)) (U i) (Q i))→
      ∀ (s ε:ℝ),0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ i,WE.WB (U i) s (m + zat (P i)) (B i)
        (lowJet (A.zaj i G)))→
      A.TW s m
        (D * ε / s ^ (Finset.univ.sup fun i:A.centers=>zaK (P i)))
        (A.zen P ε G):=by
  classical
  choose K χ hχU hχone using fun i=>A.ZcT i (hU i) (houter i)
  choose C hC hc using fun i=>zUv (hQ i) (P i) (hP i)
    m (B i) (hB i)
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let N:A.centers→ ℝ:=fun i=>zal (K i) 1 m (χ i)
  have hN (i):0≤ N i:=apply_nonneg _ _
  let E:A.centers→ ℝ:=fun i=>2 ^ m * N i * C i
  have hE (i):0≤ E i:=mul_nonneg (mul_nonneg (by positivity) (hN i)) (hC i)
  let E₀:ℝ:= ∑ i,E i
  have hE₀:0≤ E₀:=Finset.sum_nonneg (fun i _=>hE i)
  let loss:ℕ:=Finset.univ.sup fun i:A.centers=>zaK (P i)
  refine ⟨D * E₀,mul_nonneg hD hE₀,?_⟩
  intro G hG hGQ s ε hs hs1 hε hε1 hb
  let f:A.centers→ SM.Base→ Tensor:=
    fun i=>zb5 (P i) ε (A.zaj i G) 0
  let ψ:A.centers→ SM.Base→ ℝ:=
    fun i=>(χ i) ∘ pI.symm
  let g:A.centers→ SM.Base→ Tensor:=fun i x=>ψ i x • f i x
  have hf (i):ContDiff ℝ ∞ (f i):=
    zwf (hP i) (A.za3 i hG) ε
  have hψ (i):ContDiff ℝ ∞ (ψ i):=(χ i).contDiff.comp pI.symm.contDiff
  have hg (i):ContDiff ℝ ∞ (g i):=(hψ i).smul (hf i)
  have hψsp (i):tsupport (ψ i) ⊆ pI.symm ⁻¹' U i:=by
    apply (show tsupport (ψ i) ⊆
      pI.symm ⁻¹' tsupport (χ i) from ?_).trans (preimage_mono (hχU i))
    apply closure_minimal _ ((isClosed_tsupport (χ i)).preimage
      pI.symm.continuous)
    intro x hx
    exact subset_tsupport (χ i) hx
  have hψb (i):WE.WB univ s m (N i) (ψ i):=
    zeF pI.symm (χ i).contDiff
      ((zdl (1:ℝ≥0) m (χ i)).zdg hs.le hs1)
  have hgb (i):WE.WB univ s m (E i * ε / s ^ zaK (P i)) (g i):=by
    let V:=pI.symm ⁻¹' U i
    have hV:IsOpen V:=(hU i).preimage pI.symm.continuous
    have hlocal:=(hψb i).zcr hV
    have hpoly:=hc i (U i) (hU i) (A.za3 i hG) (hGQ i)
      s ε hs hs1 hε hε1 (hb i)
    have hprod:=hlocal.smul_real hV.uniqueDiffOn hs.le (hN i)
      (div_nonneg (mul_nonneg (hC i) hε) (pow_nonneg hs.le _))
      (hψ i).contDiffOn (hf i).contDiffOn hpoly
    have heq:2 ^ m * N i * (C i * ε / s ^ zaK (P i))=
        E i * ε / s ^ zaK (P i):=by dsimp [E]; ring
    rw [heq] at hprod
    exact hprod.zeO hV
      ((tsupport_smul_subset_left (ψ i) (f i)).trans (hψsp i))
      (div_nonneg (mul_nonneg (hE i) hε) (pow_nonneg hs.le _))
  have hglobal (i):WE.WB univ s m (E₀ * ε / s ^ loss) (g i):=by
    apply (hgb i).mono_const
    have hEi:E i≤ E₀:=Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ i)
    calc
      E i * ε / s ^ zaK (P i)≤ E₀ * ε / s ^ zaK (P i):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEi hε) (pow_nonneg hs.le _)
      _≤ E₀ * ε / s ^ loss:=div_le_div_of_nonneg_left (mul_nonneg hE₀ hε)
        (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1
          (Finset.le_sup (f:=fun i:A.centers=>zaK (P i)) (Finset.mem_univ i)))
  have hout:=hd g s (E₀ * ε / s ^ loss) hs hs1
    (div_nonneg (mul_nonneg hE₀ hε) (pow_nonneg hs.le _)) hg hglobal
  have heq:A.zba g=A.zen P ε G:=by
    funext p
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp:p∈ tsupport (A.outer i)
    · have hχp:=hχone i p hp
      change A.outer i p • (A.zap i).symmL ℝ p
          (zaU ((χ i) (pI.symm
            (pI (chart (i:M) p))) • f i
              (pI (chart (i:M) p))))=_
      simp only [LinearIsometryEquiv.symm_apply_apply,hχp,one_smul]
      rfl
    · have hz:A.outer i p=0:=image_eq_zero_of_notMem_tsupport hp
      simp only [zaL,hz,zero_smul]
  rw [heq] at hout
  convert hout using 1
  dsimp [loss]
  ring
lemma Zlk {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i)
    (Q:A.centers→ Set LowJet) (hQ: ∀ i,IsCompact (Q i))
    (B:A.centers→ ℕ→ ℝ) (hB: ∀ i m,1≤ B i m):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
      (∀ i,MapsTo (lowJet (A.zaj i G)) (U i) (Q i))→
      ∀ (s ε:ℝ),0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ i m,WE.WB (U i) s (m + zat (P i)) (B i m)
        (lowJet (A.zaj i G)))→
      ∀ m,A.TW s m
        (D m * ε / s ^ (Finset.univ.sup fun i:A.centers=>zaK (P i)))
        (A.zen P ε G):=by
  choose D hD hb using fun m=>A.Zlj P hP U hU houter Q hQ
    m (fun i=>B i m) (fun i=>hB i m)
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s ε hs hs1 hε hε1 hjet m
  exact hb m G hG hGQ s ε hs hs1 hε hε1 (fun i=>hjet i m)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xtl (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zai WE zbx
local instance XAP:NormedAddCommGroup TF:=inferInstance
local instance XAQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAO: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLZ
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (P:A.centers→ Fin 3→ Fin nq→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (hquad:A.zk6 Pol P)
    (hlin:A.zow Pol P)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    {r₁ ρ R:ℝ} (hr₁:0 < r₁) (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (p: ∀ i,Fin 3→ zc7 (P i))
    (d₀: ∀ i,zcs (P i) 0 1 1 r₁ ρ R (A.zaw i reference))
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hphase₀: ∀ i j,zaB ((d₀ i).phase j)=za5 (w i j • (Q i).ξ j))
    (hImm: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8
          (fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2) k l)) x))
    (Ω:A.centers→ Set JP.Base) (hΩ: ∀ i,IsOpen (Ω i))
    (KΩ:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩK: ∀ i,Ω i ⊆ KΩ i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ Ω i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ω i)
    (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (q:ℕ):
    ∃ r D₀:ℝ,0 < r∧1≤ D₀∧D₀*r≤ r₁∧
      ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (ρ₀ η₀:ℝ) (B T:ℕ→ ℝ),0 < ρ₀∧0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (D m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ τ δ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
      τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (P i)))
        (Finset.univ.sup (fun i:A.centers=>zaK (Pol i))))≤ η₀→ 0 < δ→ δ≤ τ→
      ∀ d: ∀ i,zcs (P i) ε τ s (D₀*r) ρ R (A.zaw i reference),
        (∀ i,(d i).Fits (p i))→
        (∀ i,(d i).phase=(d₀ i).phase)→
        (∀ i,(d i).G=A.zaj i G)→
        (∀ i j x,x∈ ((d i).solver j).e.source→
          ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)→
        (∀ i j x,x∈ ((d i).solver j).e.source→
          ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)→
        (∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source)→
        (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
          (zad (A.zan i):Set SM.Base))→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (P i)))
            (Finset.univ.sup (fun i:A.centers=>zaK (Pol i)))))^(q+1)+δ^3/τ))
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)):=by
  obtain ⟨r,D₀,hr,hD₀,hDr,β,κ,hmean⟩:=A.Zdq
    p hr₁ hρ reference href Q w hw q
  refine ⟨r,D₀,hr,hD₀,hDr,?_⟩
  intro C hC
  let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
  let Cu:=fun m=>max 1 (zdy L C β q m)
  let E:=fun m=>max 1 (zdR L C β κ q m)
  have hCu (m):0≤ Cu m:=zero_le_one.trans (le_max_left _ _)
  have hE (m):0≤ E m:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.ZBJ Pol hPol P hP hquad hlin F hF
    (fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2)
    (fun a=>A.zEm d₀ a.1 a.2) hImm hgood Ω hΩ KΩ hΩK hweight houter
  obtain ⟨B,T,hB,hT,hsmall⟩:=hall p hρ (fun _=>D₀*r)
    (fun i=>A.zaw i reference) D hD Cu E hCu hE q
  obtain ⟨η₀,hη₀,hη₁,hmeanUniform⟩:=hmean C hC q
  refine ⟨ρ₀,η₀,B,T,hρ₀,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbρ hclose s hs hs1 hd H hH hsym hnear hbC τ δ ε hτ hτs hε hε1 hη hδ hδτ d hfit hphase hmap hcut hform hsup hK
  have hbuild:=hmeanUniform s hs hs1 H hH hsym hnear hbC
  have hphase' (i j):zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j):=by
    rw [hphase i]
    exact hphase₀ i j
  let lossP:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
  let loss:=max lossP (Finset.univ.sup (fun i:A.centers=>zaK (Pol i)))
  let η:=τ/s+ε/τ^loss
  have hηP:τ/s+ε/τ^lossP≤ η:=by
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    exact pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (le_max_left _ _)
  have hη0:0≤ η:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hηP0:0≤ τ/s+ε/τ^lossP:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  obtain ⟨u,hu,_,_,hball,hsize,herror⟩:=hbuild ε τ hτ hτs hε hε1 (hηP.trans hη)
    d hfit hphase' hcut hform hsup δ hδ q le_rfl
  have hbu (m):A.TW s m (Cu m) u:=
    fun k=>(hsize m k).mono_const (le_max_right _ _)
  have hmu (m):A.TW τ m (E m*δ^2*η^(q+1))
      (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H):=by
    intro k
    have hh:=(herror m k).zdg hτ.le hτs
    apply hh.mono_const
    have hp:=pow_le_pow_left₀ hηP0 hηP (q+1)
    calc
      δ^2*(zdR L C β κ q m*(τ/s+ε/τ^lossP)^(q+1))≤
          δ^2*(E m*η^(q+1)):=mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hηP0 _)).trans
              (mul_le_mul_of_nonneg_left hp (hE m))) (sq_nonneg δ)
      _=_:=by ring
  apply hsmall G hG b hb hbρ hclose d hfit _ hmap hτ hs hτs hs1 hε hε1 η hη0 (hη.trans hη₁)
    le_rfl hd hK δ hδ hδτ u H hu hH hball hbu hmu
  intro a
  unfold zdX
  rw [hphase a.1]
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE
namespace zau
public def zkk {n:ℕ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
    {φ:Base→ ℝ} {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
    (c₀:zau za8 0 G hG φ K τ s)
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {O:Set LowJet}
    (hO:IsOpen O) (hP: ∀ k j,(P k j).zam O)
    (hGO:Set.MapsTo (lowJet G) c₀.U O) (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z):
    zau P ε G hG φ K τ s where
  U:=c₀.U
  O:=O
  openU:=c₀.openU
  openO:=hO
  smoothP:=hP
  mapsG:=hGO
  supportU:=c₀.supportU
  smoothPhase:=c₀.smoothPhase
  e:=c₀.e
  smoothForward:=c₀.smoothForward
  smoothInverse:=c₀.smoothInverse
  supportChart:=c₀.supportChart
  phase:=c₀.phase
  smoothMap:=c₀.smoothMap
  domain:=c₀.domain
  C:=c₀.C
  D:=D
  J:=c₀.J
  nonnegC:=c₀.nonnegC
  nonnegD:=hD
  oneLEJ:=c₀.oneLEJ
  coordinates:=c₀.coordinates
  coefficients:=c₀.coefficients
  polynomial:=hpoly
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE
private lemma zDX:zat za8=0:=by
  simp [zat,order,za8]
public def zc7.zkk {n:ℕ}
    (p₀:zc7 za8)
    (P:Fin 3→ Fin n→ Expression) {O:Set LowJet} (hO:IsOpen O)
    (hP: ∀ k j,(P k j).zam O) (hQO:p₀.Q ⊆ O) (D:ℕ→ ℝ):
    zc7 P where
  U:=p₀.U
  O:=O
  Q:=p₀.Q
  V:=p₀.V
  openU:=p₀.openU
  openO:=hO
  openV:=p₀.openV
  compact:=p₀.compact
  subsetDomain:=hQO
  smoothP:=hP
  C:=p₀.C
  D:=D
  J:=p₀.J
  inv:=p₀.inv
  forms:=p₀.forms
  psi:=p₀.psi
  normal:=p₀.normal
  B:=fun m=>p₀.B (m + zat P)
  F:=fun m=>p₀.F (m + zat P)
  nonnegC:=p₀.nonnegC
  oneLEJ:=p₀.oneLEJ
  oneLEInv:=p₀.oneLEInv
  oneLEForms:=p₀.oneLEForms
  oneLEPsi:=p₀.oneLEPsi
  oneLENormal:=p₀.oneLENormal
  oneLEB:=fun m=>p₀.oneLEB (m + zat P)
  nonnegF:=fun m=>p₀.nonnegF (m + zat P)
namespace zbM
variable {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
    {c₀:zau za8 0 G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def zkk {n:ℕ} (d₀:zbM c₀ r ρ R reference)
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {O:Set LowJet}
    (hO:IsOpen O) (hP: ∀ k j,(P k j).zam O)
    (hGO:Set.MapsTo (lowJet G) c₀.U O) (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z)
    (hQO:d₀.compactJets ⊆ O):
    zbM (c₀.zkk P ε hO hP hGO D hD hpoly) r ρ R reference where
  cutoff:=d₀.cutoff
  form:=d₀.form
  localBounds:=d₀.localBounds
  budgets:=d₀.budgets
  compactJets:=d₀.compactJets
  compact:=d₀.compact
  subsetDomain:=hQO
  mapsJets:=d₀.mapsJets
  B:=fun m=>d₀.B (m + zat P)
  F:=fun m=>d₀.F (m + zat P)
  oneLEB:=fun m=>d₀.oneLEB (m + zat P)
  nonnegF:=fun m=>d₀.nonnegF (m + zat P)
  jetsBound:=by
    intro m
    change WB c₀.U s (m + zat P)
      (d₀.B (m + zat P)) (lowJet G)
    simpa only [zDX,Nat.add_zero] using d₀.jetsBound (m + zat P)
  phaseBound:=by
    intro m v
    change WB c₀.U s (m + zat P)
      (d₀.F (m + zat P)) (fun x=>fderiv ℝ φ x (cvV v))
    simpa only [zDX,Nat.add_zero] using d₀.phaseBound (m + zat P) v
end zbM
lemma zc7.Fits.zkk {n:ℕ}
    {p₀:zc7 za8}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
    {c₀:zau za8 0 G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    {d₀:zbM c₀ r ρ R reference} (hf:p₀.Fits d₀)
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {O:Set LowJet}
    (hO:IsOpen O) (hP: ∀ k j,(P k j).zam O)
    (hGO:Set.MapsTo (lowJet G) c₀.U O) (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z)
    (hQO:p₀.Q ⊆ O):
    (p₀.zkk P hO hP hQO D).Fits
      (d₀.zkk P ε hO hP hGO D hD hpoly
        (fun _ hx=>hQO (by simpa only [hf.range] using hx))):=by
  refine ⟨hf.domain,hf.coefficients,rfl,hf.coordinates,hf.target,
    hf.inverse,hf.forms,hf.cutoff,hf.normal,?_,?_,hf.range⟩
  · funext m
    exact congrFun hf.jets (m + zat P)
  · funext m
    exact congrFun hf.phase (m + zat P)
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE RM zae zai
lemma ZV1 {n:ℕ}
    (p₀:zc7 za8)
    (P:Fin 3→ Fin n→ Expression) {O:Set LowJet} (hO:IsOpen O)
    (hP: ∀ k j,(P k j).zam O) (hQO:p₀.Q ⊆ O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ p₀.U)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (J I:ℕ→ ℝ) (hJ: ∀ m,1≤ J m) (hI: ∀ m,1≤ I m)
    (hebound: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hibound: ∀ m j,1≤ j→ j≤ m + 1→ ∀ x∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧
      ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G) (φ:Base→ ℝ)
        (τ ε:ℝ) (s:ℝ≥0),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      ∀ (c₀:zau za8 0 G hG φ K τ s),
      c₀.e=e→ ∀ {r ρ R:ℝ} {reference:SM.Base→ Tensor}
        (d₀:zbM c₀ r ρ R reference),p₀.Fits d₀→
      ∃ c:zau P ε G hG φ K τ s,
      ∃ d:zbM c r ρ R reference,
        (p₀.zkk P hO hP hQO D).Fits d∧c.e=e∧
        (∀ x,d.cutoff x=d₀.cutoff x)∧d.form=d₀.form:=by
  obtain ⟨D,hD,hd⟩:=zAF
    p₀.openU hO p₀.compact hQO P hP K hKU e he hi hKe
    (fun m=>p₀.B (m + zat P)) (fun m=>p₀.F (m + zat P))
    J I (fun m=>p₀.oneLEB (m + zat P))
    (fun m=>p₀.nonnegF (m + zat P)) hJ hI hebound hibound
  refine ⟨D,hD,?_⟩
  intro G hG φ τ ε s hτ hs hτs hs1 hε hε1 c₀ he₀ r ρ R reference d₀ hf
  subst e
  have hGQ:Set.MapsTo (lowJet G) p₀.U p₀.Q:=by
    simpa only [hf.domain,hf.range] using d₀.mapsJets
  have hGb (m:ℕ):WB p₀.U s (m + zat P)
      (p₀.B (m + zat P)) (lowJet G):=by
    simpa only [zk2,Nat.add_zero,hf.domain,hf.jets] using
      d₀.jetsBound (m + zat P)
  have hφb (m:ℕ) (v:Fin 2):WB p₀.U s (m + zat P)
      (p₀.F (m + zat P)) (fun x=>fderiv ℝ φ x (cvV v)):=by
    simpa only [zk2,Nat.add_zero,hf.domain,hf.phase] using
      d₀.phaseBound (m + zat P) v
  have hGO:Set.MapsTo (lowJet G) c₀.U O:=by
    intro x hx
    exact hQO (hGQ (by simpa only [hf.domain] using hx))
  have hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z:=by
    simpa only [← hf.domain] using
      hd G φ hG c₀.smoothPhase hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb
  let c:=c₀.zkk P ε hO hP hGO D hD hpoly
  let d:=d₀.zkk P ε hO hP hGO D hD hpoly
    (fun _ hx=>hQO (by simpa only [hf.range] using hx))
  exact ⟨c,d,hf.zkk P ε hO hP hGO D hD hpoly hQO,rfl,
    (fun _=>rfl),rfl⟩
lemma ZVU {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:Base→ Space} (hF:ContDiff ℝ ∞ F)
    {Ω U K:Set SM.Base} (hΩ:IsOpen Ω) (hU:IsOpen U) (hK:IsCompact K)
    (hUK:U ⊆ K) (hKΩ:K ⊆ Ω) {ξ:SM.Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ Ω,Function.Injective
      (fderiv ℝ (F ∘ pI.symm) x))
    (hgood: ∀ x∈ Ω,Good (zak (F ∘ pI.symm) x) ξ)
    (S:Compacts Base) (hS:(zad S:Set SM.Base) ⊆ U)
    {U₀:Set Base} (hU₀:IsOpen U₀) (K₀:Compacts Base)
    (hU₀K:U₀ ⊆ K₀) (hSU₀:(S:Set Base) ⊆ U₀)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (hphase:zaB φ=za5 ξ)
    (ψ:zah (F:=ℝ)
      (zbv (zby ξ hξ U hU) (zad S) hS))
    (Q:Tensor→L[ℝ] ℝ) {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (hmargin: ∀ x∈ U,ρ + ‖Q‖ * r≤ Q (reference x)∧
      Q (reference x)≤ R - ‖Q‖ * r):
    ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (H Pjet:ℕ→ ℝ),
      (∀ m,1≤ H m)→ (∀ m,0≤ Pjet m)→
      ∃ p:zc7 P,
      p.U=U₀∧p.O=univ∧(∀ m,0≤ p.D m)∧
      ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G) (C₀:ℝ),
        0≤ C₀→ C₀ < ρ₀→
        SR.WE.WB univ 1 2 C₀
          ((G ∘ pI.symm) - (F ∘ pI.symm))→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,WB (zby ξ hξ U hU).target s m (H m)
          (zbY ((G ∘ pI.symm) ∘
            (zby ξ hξ U hU).symm)))→
        (∀ m j,j≤ m + 2→ WB U₀ 1 j
          (Pjet m / (s:ℝ) ^ (j - 2)) G)→
        ∀ τ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
        ∃ c:zau P ε G hG φ S τ s,
        ∃ d:zbM c r ρ R reference,
          p.Fits d∧c.e=zby ξ hξ U hU∧
          (∀ x,d.cutoff x=ψ x)∧d.form=fun _=>Q:=by
  classical
  obtain ⟨ρ₀,hρ₀,hbase⟩:=zQb
    hF hΩ hU hK hUK hKΩ hξ hImm hgood S hS hU₀ K₀ hU₀K hSU₀ hφ hphase ψ Q hmargin
  let e:=zby ξ hξ U hU
  have hsm:=zh3 ξ hξ U hU
  have hsource:e.source ⊆ K:=hUK
  let KV:=(zbf ξ hξ) '' K
  have hKV:IsCompact KV:=hK.image (zbf ξ hξ).continuous
  have htarget:e.target ⊆ KV:=image_mono hUK
  choose J hJ hj using fun m=>zeX e.open_source isOpen_univ
    hK hsource (subset_univ K) hsm.1.contDiffOn m
  choose I hI hi using fun m=>zeX e.open_target isOpen_univ
    hKV htarget (subset_univ KV) hsm.2.contDiffOn (m + 1)
  have hJb (m j:ℕ) (_:1≤ j) (hjm:j≤ m)
      (x:SM.Base) (hx:x∈ e.source):
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m:=by
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  have hIb (m j:ℕ) (_:1≤ j) (hjm:j≤ m + 1)
      (x:SM.Base) (hx:x∈ e.target):
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m:=by
    simpa only [one_pow,one_mul] using hi m 1 zero_le_one le_rfl j hjm x hx
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  obtain ⟨p₀,hpU,_hpO,_hpD,hdata⟩:=hbase H Pjet hH hPjet
  have hSp:(S:Set Base) ⊆ p₀.U:=by simpa only [hpU] using hSU₀
  obtain ⟨D,hD,ht⟩:=ZV1
    p₀ P isOpen_univ hP (subset_univ _) S hSp e hsm.1.contDiffOn hsm.2.contDiffOn
    hS J I hJ hI hJb hIb
  let p:=p₀.zkk P isOpen_univ hP (subset_univ _) D
  refine ⟨p,hpU,rfl,hD,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  obtain ⟨c₀,d₀,hfit,hce,hcut,hform⟩:=hdata G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ
  obtain ⟨c,d,hfit',hce',hcut',hform'⟩:=
    ht G hG φ τ ε s hτ hs hτs hs1 hε hε1 c₀ hce d₀ hfit
  exact ⟨c,d,hfit',hce',(fun x=>(hcut' x).trans (hcut x)),hform'.trans hform⟩
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE RM zae zai
lemma ZVV {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:Base→ Space} (hF:ContDiff ℝ ∞ F)
    (Ω U K:Fin 3→ Set SM.Base)
    (hΩ: ∀ j,IsOpen (Ω j)) (hU: ∀ j,IsOpen (U j))
    (hK: ∀ j,IsCompact (K j)) (hUK: ∀ j,U j ⊆ K j) (hKΩ: ∀ j,K j ⊆ Ω j)
    (ξ:Fin 3→ SM.Base) (hξ: ∀ j,ξ j≠ 0)
    (hImm: ∀ j x,x∈ Ω j→ Function.Injective
      (fderiv ℝ (F ∘ pI.symm) x))
    (hgood: ∀ j x,x∈ Ω j→
      Good (zak (F ∘ pI.symm) x) (ξ j))
    (S:Fin 3→ Compacts Base)
    (hS: ∀ j,(zad (S j):Set SM.Base) ⊆ U j)
    {U₀:Set Base} (hU₀:IsOpen U₀) (K₀:Compacts Base)
    (hU₀K:U₀ ⊆ K₀) (hSU₀: ∀ j,(S j:Set Base) ⊆ U₀)
    (φ:Fin 3→ Base→ ℝ) (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hphase: ∀ j,zaB (φ j)=za5 (ξ j))
    (ψ: ∀ j,zah (F:=ℝ)
      (zbv (zby (ξ j) (hξ j) (U j) (hU j))
        (zad (S j)) (hS j)))
    (Q:Fin 3→ Tensor→L[ℝ] ℝ) {r ρ R:ℝ}
    {reference:SM.Base→ Tensor}
    (hmargin: ∀ j x,x∈ U j→ ρ + ‖Q j‖ * r≤ Q j (reference x)∧
      Q j (reference x)≤ R - ‖Q j‖ * r):
    ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (H:Fin 3→ ℕ→ ℝ) (Pjet:ℕ→ ℝ),
      (∀ j m,1≤ H j m)→ (∀ m,0≤ Pjet m)→
      ∃ p:Fin 3→ zc7 P,
        (∀ j,(p j).U=U₀)∧(∀ j,(p j).O=univ)∧
        (∀ j m,0≤ (p j).D m)∧
      ∀ (G:Base→ Space) (_hG:ContDiff ℝ ∞ G) (C₀:ℝ),
      0≤ C₀→ C₀ < ρ₀→
      SR.WE.WB univ 1 2 C₀
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
      (∀ j m,WB (zby (ξ j) (hξ j) (U j) (hU j)).target
        s m (H j m) (zbY ((G ∘ pI.symm) ∘
          (zby (ξ j) (hξ j) (U j) (hU j)).symm)))→
      (∀ m j,j≤ m + 2→ WB U₀ 1 j
        (Pjet m / (s:ℝ) ^ (j - 2)) G)→
      ∀ (τ ε r':ℝ),r'≤ r→ 0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
      ∃ d:zcs P ε τ s r' ρ R reference,
        d.Fits p∧d.G=G∧d.phase=φ∧d.support=S∧
        (∀ j,(d.solver j).e=zby (ξ j) (hξ j) (U j) (hU j))∧
        (∀ j x,(d.data j).cutoff x=ψ j x)∧
        (∀ j,(d.data j).form=fun _=>Q j):=by
  classical
  choose a ha hall using fun j=>ZVU
    P hP hF (hΩ j) (hU j) (hK j) (hUK j) (hKΩ j) (hξ j) (hImm j) (hgood j)
    (S j) (hS j) hU₀ K₀ hU₀K (hSU₀ j) (hφ j) (hphase j) (ψ j) (Q j) (hmargin j)
  let ρ₀:=min (a 0) (min (a 1) (a 2))
  have hρ₀:0 < ρ₀:=lt_min (ha 0) (lt_min (ha 1) (ha 2))
  have hρa (j:Fin 3):ρ₀≤ a j:=by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  choose p hpU hpO hpD hdata using fun j=>hall j (H j) Pjet (hH j) hPjet
  refine ⟨p,hpU,hpO,hpD,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε r' hr hτ hτs hε hε1
  choose c d hfit he hcut hform using fun j=>hdata j G hG C₀ hC₀
    (hCρ.trans_le (hρa j)) hclose s hs hs1 (hjet j) hpref τ ε hτ hτs hε hε1
  refine ⟨{
    G:=G
    smoothG:=hG
    phase:=φ
    support:=S
    solver:=c
    data:=fun j=>(d j).zpF r' hr
  },?_,rfl,rfl,rfl,he,hcut,hform⟩
  exact fun j=>(hfit j).zpF r' hr
end Perturbation
end JP
end SR
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zai WE RM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZV5 {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k j,(P i k j).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (Ω U K:A.centers→ Fin 3→ Set SM.Base)
    (hΩ: ∀ i j,IsOpen (Ω i j)) (hU: ∀ i j,IsOpen (U i j))
    (hK: ∀ i j,IsCompact (K i j))
    (hUK: ∀ i j,U i j ⊆ K i j) (hKΩ: ∀ i j,K i j ⊆ Ω i j)
    (ξ:A.centers→ Fin 3→ SM.Base) (hξ: ∀ i j,ξ i j≠ 0)
    (hImm: ∀ i j x,x∈ Ω i j→ Function.Injective
      (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ Ω i j→
      Good (zak (sC ∘ A.zab i F) x) (ξ i j))
    (S:A.centers→ Fin 3→ Compacts JP.Base)
    (hS: ∀ i j,(zad (S i j):Set SM.Base) ⊆ U i j)
    (U₀:A.centers→ Set JP.Base) (hU₀: ∀ i,IsOpen (U₀ i))
    (K₀:A.centers→ Compacts JP.Base)
    (hU₀K: ∀ i,U₀ i ⊆ K₀ i) (hSU₀: ∀ i j,(S i j:Set JP.Base) ⊆ U₀ i)
    (φ:A.centers→ Fin 3→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (hphase: ∀ i j,zaB (φ i j)=za5 (ξ i j))
    (ψ: ∀ i j,zah (F:=ℝ)
      (JP.zbv (zby (ξ i j) (hξ i j) (U i j) (hU i j))
        (zad (S i j)) (hS i j)))
    (Q:A.centers→ Fin 3→ Tensor→L[ℝ] ℝ) {r ρ R:ℝ}
    (reference:A.centers→ SM.Base→ Tensor)
    (hmargin: ∀ i j x,x∈ U i j→ ρ + ‖Q i j‖*r≤ Q i j (reference i x)∧
      Q i j (reference i x)≤ R - ‖Q i j‖*r)
    : ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (Pinput:ℕ→ ℝ),(∀ m,0≤ Pinput m)→
    ∃ p: ∀ i:A.centers,Fin 3→ zc7 (P i),
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (Pinput m) G)→
        ∀ (τ ε r':ℝ),r'≤ r→ 0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
        ∃ d: ∀ i,zcs (P i) ε τ s r' ρ R (reference i),
          (∀ i,(d i).Fits (p i))∧
          (∀ i,(d i).G=A.zaj i G)∧
          (∀ i,(d i).phase=φ i)∧(∀ i,(d i).support=S i)∧
          (∀ i j,((d i).solver j).e=
            zby (ξ i j) (hξ i j) (U i j) (hU i j))∧
          (∀ i j x,((d i).data j).cutoff x=ψ i j x)∧
          (∀ i j,((d i).data j).form=fun _=>Q i j):=by
  classical
  let e:=fun i j=>zby (ξ i j) (hξ i j) (U i j) (hU i j)
  let KV:A.centers→ Fin 3→ Compacts SM.Base:=fun i j=>
    ⟨(zbf (ξ i j) (hξ i j)) '' K i j,
      (hK i j).image (zbf (ξ i j) (hξ i j)).continuous⟩
  have htarget (i j):(e i j).target ⊆ KV i j:=image_mono (hUK i j)
  choose E hE he using fun (i:A.centers) (j:Fin 3) (m:ℕ)=>
    A.Zb2 i (zh3 (ξ i j) (hξ i j) (U i j) (hU i j)).2
      (KV i j) (e i j).open_target (htarget i j) m
  choose V hV hv using fun (i:A.centers) (m:ℕ)=>
    A.zpx (V:=Space) i 2 m
  choose V₀ hV₀ hv₀ using fun i:A.centers=>A.ziW (V:=Space) i 2
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  choose a ha hall using fun i:A.centers=>ZVV
    (P i) (hP i) (A.za3 i hF) (Ω i) (U i) (K i) (hΩ i) (hU i) (hK i) (hUK i) (hKΩ i)
    (ξ i) (hξ i)
    (by simpa only [A.zei] using hImm i)
    (by simpa only [A.zei] using hgood i)
    (S i) (hS i) (hU₀ i) (K₀ i) (hU₀K i) (hSU₀ i) (φ i) (hφ i) (hphase i)
    (ψ i) (Q i) (hmargin i)
  have hL₀ (i):0≤ L * V₀ i:=mul_nonneg (norm_nonneg _) (hV₀ i)
  obtain ⟨ρ₀,hρ₀,_,hρa⟩:=zgo
    (fun i:A.centers=>a i / (1 + L * V₀ i))
    (fun i=>div_pos (ha i) (by linarith [hL₀ i]))
  refine ⟨ρ₀,hρ₀,?_⟩
  intro Pinput hPinput
  let H:A.centers→ Fin 3→ ℕ→ ℝ:=fun i j m=>1 + E i j m * Pinput m
  let Pjet:A.centers→ ℕ→ ℝ:=fun i m=>L * V i m * Pinput m
  have hH (i j m):1≤ H i j m:=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hE i j m)) (hPinput m))
  have hPjet (i m):0≤ Pjet i m:=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hV i m)) (hPinput m)
  choose p _ _ _ hdata using fun i=>hall i (H i) (Pjet i) (hH i) (hPjet i)
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  have hsmall (i):L * V₀ i * B < a i:=by
    have hh:=(lt_div_iff₀ (show 0 < 1 + L * V₀ i by linarith [hL₀ i])).mp
      (hBρ.trans_le (hρa i))
    nlinarith
  have hlocalClose (i):WE.WB univ 1 2 (L * V₀ i * B)
      ((A.zaj i G ∘ pI.symm) -
        (A.zaj i F ∘ pI.symm)):=by
    have hh:=(hv₀ i (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hclose).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i (hG.sub hF)).contDiffOn
      sC.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe] at hh
    change WE.WB univ 1 2 _
      (sC ∘ A.zab i (G-F)) at hh
    have hsub:sC ∘ A.zab i (G-F)=
        (sC ∘ A.zab i G) -
          (sC ∘ A.zab i F):=by
      rw [A.zor]
      funext x
      exact map_sub sC _ _
    rw [hsub] at hh
    simpa only [A.zei,L,mul_assoc] using hh
  have hlocalJets (i j m):WE.WB (e i j).target s m (H i j m)
      (zbY ((A.zaj i G ∘ pI.symm) ∘ (e i j).symm)):=by
    have hh:=he i j m G s (Pinput m) hs hs1 (hPinput m) hG (hp m)
    apply (show WE.WB (e i j).target s m (E i j m * Pinput m)
      (zbY ((A.zaj i G ∘ pI.symm) ∘ (e i j).symm)) from
      by simpa only [A.zei] using hh).mono_const
    exact le_add_of_nonneg_left zero_le_one
  have hprefix (i m j) (hj:j≤ m+2):WE.WB (U₀ i) 1 j
      (Pjet i m / (s:ℝ)^(j-2)) (A.zaj i G):=by
    have hread:=(hv i m G s (Pinput m) hs hs1 (hPinput m) hG (hp m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i hG).contDiffOn
      sC.toContinuousLinearMap
    have hcoordinate:=zeF pI
      (sC.contDiff.comp (A.zbl i hG)) hread
    have heq:(sC ∘ A.zab i G) ∘ pI=
        A.zaj i G:=by
      funext x
      have hx:=congrFun (A.zei i G) (pI x)
      simpa only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hx.symm
    rw [heq] at hcoordinate
    have hjet:WE.WB univ 1 j
        (Pjet i m / (s:ℝ)^(j-2)) (A.zaj i G):=by
      simpa only [Pjet,L,mul_div_assoc,mul_assoc] using hcoordinate
    exact hjet.zcr (hU₀ i)
  choose d hfit hmap hphase' hsupp he' hcut hform using fun i:A.centers=>
    hdata i (A.zaj i G) (A.za3 i hG) (L * V₀ i * B)
      (mul_nonneg (hL₀ i) hB) (hsmall i) (hlocalClose i) s hs hs1 (hlocalJets i)
      (hprefix i) τ ε r' hr hτ hτs hε hε1
  exact ⟨d,hfit,hmap,hphase',hsupp,he',hcut,hform⟩
lemma ZV3 {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k j,(P i k j).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (Ω U K:A.centers→ Fin 3→ Set SM.Base)
    (hΩ: ∀ i j,IsOpen (Ω i j)) (hU: ∀ i j,IsOpen (U i j))
    (hK: ∀ i j,IsCompact (K i j))
    (hUK: ∀ i j,U i j ⊆ K i j) (hKΩ: ∀ i j,K i j ⊆ Ω i j)
    (hImm: ∀ i j x,x∈ Ω i j→ Function.Injective
      (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ Ω i j→
      Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (hsupport: ∀ i j,(zad (A.zan i):Set SM.Base) ⊆ U i j)
    (U₀:A.centers→ Set JP.Base) (hU₀: ∀ i,IsOpen (U₀ i))
    (K₀:A.centers→ Compacts JP.Base)
    (hU₀K: ∀ i,U₀ i ⊆ K₀ i)
    (hSU₀: ∀ i,(A.zan i:Set JP.Base) ⊆ U₀ i)
    {r ρ R:ℝ} (reference:A.centers→ SM.Base→ Tensor)
    (hmargin: ∀ i j x,x∈ U i j→
      ρ + ‖(Q i).Q j‖*r≤ (Q i).Q j (reference i x)∧
      (Q i).Q j (reference i x)≤ R - ‖(Q i).Q j‖*r)
    : ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (Pinput:ℕ→ ℝ),(∀ m,0≤ Pinput m)→
    ∃ p: ∀ i:A.centers,Fin 3→ zc7 (P i),
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (Pinput m) G)→
        ∀ (τ ε r':ℝ),r'≤ r→ 0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
        ∃ d: ∀ i,zcs (P i) ε τ s r' ρ R (reference i),
          (∀ i,(d i).Fits (p i))∧
          (∀ i,(d i).G=A.zaj i G)∧
          (∀ i,(d i).phase=fun j=>
            za5 (w i j • (Q i).ξ j) ∘ pI)∧
          (∀ i,(d i).support=fun _=>A.zan i)∧
          (∀ i j,zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j))∧
          (∀ i j x,x∈ ((d i).solver j).e.source→
            ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)∧
          (∀ i j x,x∈ ((d i).solver j).e.source→
            ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)∧
          (∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source):=by
  classical
  let ξ:=fun i j=>w i j • (Q i).ξ j
  have hξ (i j):ξ i j≠ 0:=smul_ne_zero (hw i j) ((Q i).nonzero j)
  let e:=fun i j=>zby (ξ i j) (hξ i j) (U i j) (hU i j)
  let φ:A.centers→ Fin 3→ JP.Base→ ℝ:=
    fun i j=>za5 (ξ i j) ∘ pI
  have hφ (i j):ContDiff ℝ ∞ (φ i j):=
    (za5 (ξ i j)).contDiff.comp pI.contDiff
  have hphase (i j):zaB (φ i j)=za5 (ξ i j):=by
    funext x
    change za5 (ξ i j) (pI (pI.symm x))=_
    rw [LinearIsometryEquiv.apply_symm_apply]
  let ψ:=fun i j=>A.zNm i (e i j)
    (zh3 (ξ i j) (hξ i j) (U i j) (hU i j)).2.contDiffOn
    (hsupport i j) (w i j)
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.ZV5 P hP F hF Ω U K hΩ hU hK hUK hKΩ
    ξ hξ hImm (fun i j x hx=>zqg (hw i j) (hgood i j x hx))
    (fun i _=>A.zan i) hsupport U₀ hU₀ K₀ hU₀K (fun i _=>hSU₀ i)
    φ hφ hphase ψ (fun i j=>(Q i).Q j) reference hmargin
  refine ⟨ρ₀,hρ₀,?_⟩
  intro Pinput hPinput
  obtain ⟨p,hdata⟩:=hall Pinput hPinput
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  obtain ⟨d,hfit,hmap,hphases,hsupp,he,hcut,hform⟩:=
    hdata G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  refine ⟨d,hfit,hmap,hphases,hsupp,?_,?_,?_,?_⟩
  · intro i j
    rw [hphases i]
    exact hphase i j
  · intro i j x hx
    have hx':x∈ (e i j).source:=by simpa only [he i j] using hx
    calc
      ((d i).data j).cutoff (((d i).solver j).e x)=ψ i j (((d i).solver j).e x):=
        hcut i j _
      _=ψ i j (e i j x):=congrArg (ψ i j)
        (congrArg (fun e:OpenPartialHomeomorph SM.Base SM.Base=>e x) (he i j))
      _=A.zaY i x / w i j:=A.Zch i (e i j)
        (zh3 (ξ i j) (hξ i j) (U i j) (hU i j)).2.contDiffOn
        (hsupport i j) (w i j) hx'
  · intro i j x _
    rw [hform i j]
  · intro i j x hx
    have hx':x∈ (e i j).source:=
      A.ZcE i (e i j) (hsupport i j) hx
    simpa only [he i j] using hx'
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zai WE zbx
local instance XHv:NormedAddCommGroup TF:=inferInstance
local instance XHw:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHu: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZV4
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (Ql:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQl: ∀ i k l,(Ql i k l).zam univ)
    (hquad:A.zk6 Pol Ql)
    (hlin:A.zow Pol Ql)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (Ω U K:A.centers→ Fin 3→ Set SM.Base)
    (hΩ: ∀ i j,IsOpen (Ω i j)) (hU: ∀ i j,IsOpen (U i j))
    (hK: ∀ i j,IsCompact (K i j))
    (hUK: ∀ i j,U i j ⊆ K i j) (hKΩ: ∀ i j,K i j ⊆ Ω i j)
    (hImm: ∀ i j x,x∈ Ω i j→ Function.Injective
      (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ Ω i j→
      Good (RM.zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (hsupport: ∀ i j,(zad (A.zan i):Set SM.Base) ⊆ U i j)
    (U₀:A.centers→ Set JP.Base) (hU₀: ∀ i,IsOpen (U₀ i))
    (K₀:A.centers→ TopologicalSpace.Compacts JP.Base)
    (hU₀K: ∀ i,U₀ i ⊆ K₀ i)
    (hSU₀: ∀ i,(A.zan i:Set JP.Base) ⊆ U₀ i)
    {r₁ ρ R:ℝ} (hr₁:0 < r₁) (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (hmargin: ∀ i j x,x∈ U i j→
      ρ + ‖(Q i).Q j‖*r₁≤ (Q i).Q j (A.zaw i reference x)∧
      (Q i).Q j (A.zaw i reference x)≤ R - ‖(Q i).Q j‖*r₁)
    (hImmQ: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgoodQ: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 (A.zej Q w) k l)) x))
    (Ωp:A.centers→ Set JP.Base) (hΩp: ∀ i,IsOpen (Ωp i))
    (KΩp:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩpK: ∀ i,Ωp i ⊆ KΩp i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ Ωp i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ωp i)
    (P:ℕ→ ℝ) (hP: ∀ m,0≤ P m)
    (hPF: ∀ m,A.za1 2 m 1 (P m) F) (q:ℕ):
    ∃ r:ℝ,0 < r∧ ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (ρ₀ η₀:ℝ) (B T:ℕ→ ℝ),0 < ρ₀∧0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ τ δ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
      τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (Ql i)))
        (Finset.univ.sup (fun i:A.centers=>zaK (Pol i))))≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (Ql i)))
            (Finset.univ.sup (fun i:A.centers=>zaK (Pol i)))))^(q+1)+δ^3/τ))
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)):=by
  classical
  obtain ⟨ρd,hρd,halldata⟩:=A.ZV3 Ql hQl F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀
    (fun i=>A.zaw i reference) hmargin
  obtain ⟨p,hdata⟩:=halldata P hP
  have hzero:A.WB 1 2 0 (F-F):=by
    simp only [sub_self]
    intro i
    have he:localize (i:M) (A.weight i) (0:M→ Space)=
        (fun _:JP.Base=>(0:Space)):=by
      funext x
      simp [localize]
    rw [he]
    exact zdF (univ:Set JP.Base) 1 2
  obtain ⟨d₀,_,_,hphase₀,_,hlinear₀,_,_,_⟩:=hdata F hF 0 le_rfl hρd hzero
    1 zero_lt_one le_rfl hPF 1 0 r₁ le_rfl zero_lt_one le_rfl le_rfl zero_le_one
  have hφ₀:(fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2)=
      A.zej Q w:=by
    funext a
    unfold zdX zej
    rw [hphase₀ a.1]
  have hgoodQ': ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8
          (fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2) k l)) x):=by
    simpa only [hφ₀] using hgoodQ
  obtain ⟨r,D₀,hr,hD₀,hDr,hsmall⟩:=A.ZLZ Pol hPol Ql hQl hquad hlin
    F hF hr₁ hρ reference href p d₀ Q w hw hlinear₀ hImmQ hgoodQ' Ωp hΩp KΩp hΩpK hweight houter P hP q
  refine ⟨r,hr,?_⟩
  intro C hC
  obtain ⟨ρs,η₀,B,T,hρs,hη₀,hη₁,hB,hT,hstep⟩:=hsmall C hC
  refine ⟨min ρd ρs,η₀,B,T,lt_min hρd hρs,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbr hclose s hs hs1 hp H hH hsym hnear hHC τ δ ε hτ hτs hε hε1 hη hδ hδτ
  have hrealize:=hstep G hG b hb (hbr.trans_le (min_le_right _ _)) hclose
    s hs hs1 hp H hH hsym hnear hHC
  obtain ⟨d,hfit,hmap,hphase,hsupport',_,hcut,hform,hsup⟩:=
    hdata G hG b hb (hbr.trans_le (min_le_left _ _)) hclose s hs hs1 hp τ ε (D₀*r) hDr hτ hτs hε hε1
  have hph (i):(d i).phase=(d₀ i).phase:=(hphase i).trans (hphase₀ i).symm
  have hK' (i j):(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base):=by
    rw [hsupport' i]
  exact hrealize τ δ ε hτ hτs hε hε1 hη hδ hδτ d hfit hph hmap hcut hform hsup hK'
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zai WE zbx
local instance XdM:NormedAddCommGroup TF:=inferInstance
local instance XdN:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XdL: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZoV
    {n:A.centers→ ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hImm: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (hpos: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
      0 < (Q i).Q j (A.zaw i reference x))
    (hgoodQ: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 (A.zej Q w) k l)) x))
    : ∃ loss:ℕ,∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→
    (∀ m,A.za1 2 m 1 (P m) F)→ ∀ q:ℕ,
    ∃ r:ℝ,0 < r∧ ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (ρ₀ η₀:ℝ) (B T:ℕ→ ℝ),0 < ρ₀∧0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ τ δ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→ τ/s+ε/τ^loss≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s+ε/τ^loss)^(q+1)+δ^3/τ))
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)):=by
  obtain ⟨Ql,hQl,hquad,hlin⟩:=A.zXO Pol hPol
  obtain ⟨Ωp,KΩp,hΩp,hΩpK,hweight,houter⟩:=A.zKU
  refine ⟨max (Finset.univ.sup (fun i:A.centers=>zaK (Ql i)))
    (Finset.univ.sup (fun i:A.centers=>zaK (Pol i))),?_⟩
  intro P hP hPF q
  obtain ⟨d⟩:=A.zKV F hF Q hImm hgood
    (fun i=>A.zaw i reference)
    (fun i=>(A.zkg i href).continuous) hpos
  apply A.ZV4 Pol hPol Ql hQl hquad hlin F hF Q w hw d.Ω d.U d.K
    d.openΩ d.openU d.compactK d.UK d.KΩ d.immersion d.good d.support
    d.U₀ d.openU₀ d.K₀ d.U₀K₀ d.supportU₀ d.r_pos d.ρ_pos reference href d.margin
    ?_ hgoodQ Ωp hΩp KΩp hΩpK hweight houter P hP hPF q
  intro k l x hx
  apply hImm k x
  exact Set.image_mono (A.zph
    (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
    (fun a=>isClosed_tsupport (A.weight a.1)) k l) hx
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zai WE zbx
local instance Xr6:NormedAddCommGroup TF:=inferInstance
local instance Xr7:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xr5: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZKz (d:zaI g F)
    {n:d.A.centers→ ℕ}
    (Pol: ∀ i:d.A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F):
    ∃ loss:ℕ,∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→
    (∀ m,d.A.za1 2 m 1 (P m) F)→ ∀ q:ℕ,
    ∃ r:ℝ,0 < r∧ ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (ρ₀ η₀:ℝ) (B T:ℕ→ ℝ),0 < ρ₀∧0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ d.A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,d.A.za1 2 m s (P m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖d.A.zaC H x - d.A.zaC g.inner x‖ ≤ r/2)→
      (∀ m,d.A.TW s m (C m) H)→
      ∀ τ δ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→ τ/s+ε/τ^loss≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,d.A.TW τ m (T m*(δ*(τ/s+ε/τ^loss)^(q+1)+δ^3/τ))
          (d.A.zcK Pol ε (G+X)-d.A.zcK Pol ε G-δ^2 • H)):=by
  exact d.A.ZoV Pol hPol F hF d.Q d.w
    (fun i j=>(d.weight_pos i j).ne') d.immersion d.pure_good g.inner
    g.contMDiff d.metric_positive d.quadratic_good
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation
local instance Xbl:NormedAddCommGroup TF:=inferInstance
local instance Xbm:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xbj: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xbk: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) {n:A.centers→ ℕ}
public def zh5
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε δ:ℝ)
    (γ: ∀ x:M,CT x) (G:M→ Space): ∀ x:M,CT x:=
  (δ^2)⁻¹ • (γ-A.zcK P ε G)-γ
public def zsJ
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε δ δ':ℝ)
    (γ: ∀ x:M,CT x) (G:M→ Space): ∀ x:M,CT x:=
  (δ^2)⁻¹ • (γ-A.zcK P ε G-δ'^2 • γ)
omit [CompactSpace M] in
lemma ZcL
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε δ δ':ℝ)
    (γ: ∀ x:M,CT x) (G:M→ Space):
    A.zsJ P ε δ δ' γ G=
      γ+A.zh5 P ε δ γ G-(δ'^2/δ^2) • γ:=by
  funext x
  ext v w
  change (δ^2)⁻¹*(γ x v w-A.zcK P ε G x v w-δ'^2*γ x v w)=
    γ x v w+((δ^2)⁻¹*(γ x v w-A.zcK P ε G x v w)-γ x v w)-
      (δ'^2/δ^2)*γ x v w
  ring
lemma zMH
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {ε δ:ℝ}
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G:M→ Space} (hG:ContMDiff pM sM ∞ G):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zh5 P ε δ γ G x)):=
  (((hγ.sub_section (A.zrk hP hG ε)).const_smul_section).sub_section hγ)
lemma ZcM
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {ε δ δ':ℝ}
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G:M→ Space} (hG:ContMDiff pM sM ∞ G):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zsJ P ε δ δ' γ G x)):=
  ((hγ.sub_section (A.zrk hP hG ε)).sub_section
    (hγ.const_smul_section (a:=δ'^2))).const_smul_section
omit [CompactSpace M] in
lemma ZGy
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    {δ:ℝ} (hδ:δ≠ 0) (hδ1:δ^2≤ 1):
    A.zh5 P ε δ (zaA F) (Real.sqrt (1-δ^2) • F)=
      (-(δ^2)⁻¹) • A.zen P ε (Real.sqrt (1-δ^2) • F):=by
  unfold zh5 zcK
  rw [zr9 hF,Real.sq_sqrt (sub_nonneg.mpr hδ1)]
  funext x
  ext v w
  change (δ^2)⁻¹*(zaA F x v w-
    ((1-δ^2)*zaA F x v w+
      A.zen P ε (Real.sqrt (1-δ^2) • F) x v w))-zaA F x v w=
        -(δ^2)⁻¹*A.zen P ε (Real.sqrt (1-δ^2) • F) x v w
  field_simp
  ring
lemma ZGx
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ)
    {ε δ δ' s C:ℝ} {m:ℕ} (hδ:δ≠ 0) (hδ':δ'≠ 0)
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G G':M→ Space} (hG:ContMDiff pM sM ∞ G)
    (hG':ContMDiff pM sM ∞ G')
    (hb:A.TW s m C
      (A.zcK P ε G'-A.zcK P ε G-
        δ^2 • A.zsJ P ε δ δ' γ G)):
    A.TW s m (C/δ'^2) (A.zh5 P ε δ' γ G'):=by
  have he:A.zh5 P ε δ' γ G'=
      (-(δ'^2)⁻¹) • (A.zcK P ε G'-A.zcK P ε G-
        δ^2 • A.zsJ P ε δ δ' γ G):=by
    funext x
    ext v w
    change (δ'^2)⁻¹*(γ x v w-A.zcK P ε G' x v w)-γ x v w=
      -(δ'^2)⁻¹*(A.zcK P ε G' x v w-A.zcK P ε G x v w-
        δ^2*((δ^2)⁻¹*(γ x v w-A.zcK P ε G x v w-δ'^2*γ x v w)))
    field_simp
    ring
  have hT:=A.ZcM (ε:=ε) (δ:=δ) (δ':=δ') hP hγ hG
  have hsmooth:=((A.zrk hP hG' ε).sub_section
    (A.zrk hP hG ε)).sub_section
      (hT.const_smul_section (a:=δ^2))
  have hh:=A.ziV hsmooth hb (-(δ'^2)⁻¹)
  rw [← he] at hh
  convert hh using 1
  rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ'))]
  ring
lemma ZJO
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ)
    {ε δ δ' s A₀ B₀:ℝ} {m:ℕ} (hδ:0 < δ) (hδ':0≤ δ')
    (hδδ:δ'≤ δ) (hs:0≤ s) (hA₀:0≤ A₀)
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G:M→ Space} (hG:ContMDiff pM sM ∞ G)
    (hγb:A.TW s m A₀ γ)
    (hDb:A.TW s m B₀ (A.zh5 P ε δ γ G)):
    A.TW s m (2*A₀+B₀) (A.zsJ P ε δ δ' γ G):=by
  have hr:0≤ δ'^2/δ^2:=div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr1:δ'^2/δ^2≤ 1:=(div_le_one (sq_pos_of_pos hδ)).2 (by nlinarith)
  have hscaled:=A.ziV hγ hγb (δ'^2/δ^2)
  have hscaled':A.TW s m A₀ ((δ'^2/δ^2) • γ):=by
    intro i
    apply (hscaled i).mono_const
    rw [abs_of_nonneg hr]
    exact mul_le_of_le_one_left hA₀ hr1
  have hD:=A.zMH (ε:=ε) (δ:=δ) hP hγ hG
  have hsum:=A.zia hγ hD hs hγb hDb
  have hsub:=A.zx3 (hγ.add_section hD)
    (hγ.const_smul_section (a:=δ'^2/δ^2)) hs hsum hscaled'
  rw [A.ZcL]
  convert hsub using 1
  ring
omit [CompactSpace M] in
lemma ZJP
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε δ δ':ℝ)
    (γ: ∀ x:M,CT x) (G:M→ Space)
    (x:JP.Base) {a b:ℝ}
    (hD:‖A.zaC (A.zh5 P ε δ γ G) x‖ ≤ a)
    (hγ:‖A.zaC γ x‖ ≤ b):
    ‖A.zaC (A.zsJ P ε δ δ' γ G) x-A.zaC γ x‖ ≤
      a+(δ'^2/δ^2)*b:=by
  rw [A.ZcL,A.zq4,A.zPH,A.zHc]
  change ‖(A.zaC γ x+A.zaC (A.zh5 P ε δ γ G) x-
    (δ'^2/δ^2) • A.zaC γ x)-A.zaC γ x‖ ≤ _
  have he:(A.zaC γ x+A.zaC (A.zh5 P ε δ γ G) x-
    (δ'^2/δ^2) • A.zaC γ x)-A.zaC γ x=
    A.zaC (A.zh5 P ε δ γ G) x-
      (δ'^2/δ^2) • A.zaC γ x:=by abel
  rw [he]
  calc
    _≤ ‖A.zaC (A.zh5 P ε δ γ G) x‖+
        ‖(δ'^2/δ^2) • A.zaC γ x‖ :=norm_sub_le _ _
    _=‖A.zaC (A.zh5 P ε δ γ G) x‖+
        (δ'^2/δ^2)*‖A.zaC γ x‖ :=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    _≤ _:=add_le_add hD (mul_le_mul_of_nonneg_left hγ
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZiX {X:M→ Space} {τ C:ℝ} {m:ℕ}
    (hτ:0 < τ) (hτ1:τ≤ 1) (hC:0≤ C)
    (hX:A.WB τ m C X):A.WB 1 m (C/τ^m) X:=by
  intro i j hj x hx
  simp only [one_pow,one_mul]
  exact ((hX i).zgn hτ hj hx).trans
    (div_le_div_of_nonneg_left hC (pow_pos hτ _)
      (pow_le_pow_of_le_one hτ.le hτ1 hj))
lemma ZJ9 {n:A.centers→ ℕ}
    {Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {F G X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hG:ContMDiff pM sM ∞ G) (hX:ContMDiff pM sM ∞ X)
    {s τ δ δ' ε c:ℝ} (hs:0 < s) (hτ:0 < τ) (hτs:τ≤ s) (hτ1:τ≤ 1)
    (hδ:0 < δ) (hδ':0 < δ')
    (P B E:ℕ→ ℝ) (hP: ∀ m,0≤ P m) (hB: ∀ m,0≤ B m)
    (hclose:A.WB 1 2 c (G-F))
    (hmap: ∀ m,A.za1 2 m s (P m) G)
    (hinc: ∀ m,A.WB τ m (B m*(δ*τ)) X)
    (herr: ∀ m,A.TW τ m (E m)
      (A.zcK Pol ε (G+X)-A.zcK Pol ε G-
        δ^2 • A.zsJ Pol ε δ δ' γ G)):
    A.WB 1 2 (c+B 2*δ/τ) (G+X-F)∧
    (∀ m,A.za1 2 m τ (P 0+P m+B (2+m)*δ/τ) (G+X))∧
    (∀ m,A.TW τ m (E m/δ'^2)
      (A.zh5 Pol ε δ' γ (G+X))):=by
  have htC (m:ℕ):0≤ B m*(δ*τ):=mul_nonneg (hB m) (mul_nonneg hδ.le hτ.le)
  have hcX:=A.ZiX hτ hτ1 (htC 2) (hinc 2)
  have hcX':A.WB 1 2 (B 2*δ/τ) X:=by
    convert hcX using 1
    field_simp
  have hc:=A.zhE (hG.sub hF) hX zero_le_one hclose hcX'
  have heq:G+X-F=(G-F)+X:=by abel
  rw [heq]
  refine ⟨hc,?_,?_⟩
  · intro m
    have hx:=A.zym hτ hτ1 (htC (2+m)) (hinc (2+m))
    have hx':A.za1 2 m τ (B (2+m)*δ/τ) X:=by
      convert hx using 1
      field_simp
    have hm:=A.zxK hG hX (hmap 0) (hmap m) hx'
      hs hτ.le hτs (hP 0) (hP m)
    intro i j hj x
    exact (hm i j hj x).trans (by
      have hr:τ/s≤ 1:=(div_le_one hs).2 hτs
      have hh:=mul_le_of_le_one_left (hP m) hr
      linarith)
  · intro m
    exact A.ZGx hPol hδ.ne' hδ'.ne'
      hγ hG (hG.add hX) (herr m)
end SmoothingAtlas
end FS
end SR
end
section
namespace SR
namespace zgC
public def zfS (j:ℕ):ℝ:=(1/4)*(6/5:ℝ)^j
public def zhz (σ:ℝ) (steps j:ℕ):ℝ:=(j:ℝ)*σ/(steps:ℝ)
lemma Zkd (j:ℕ):0 < zfS j:=by
  unfold zfS
  positivity
lemma zRd:zfS 0=1/4:=by
  simp [zfS]
lemma zCr (j:ℕ):
    zfS (j+1)=(6/5)*zfS j:=by
  simp only [zfS,pow_succ]
  ring
lemma zRc (j:ℕ):1/4≤ zfS j:=by
  induction j with
  | zero=>rw [zRd]
  | succ j ih=>rw [zCr]; linarith
lemma ZvV (R N:ℕ):
    ∃ steps:ℕ,1≤ steps∧(N:ℝ)+R+1 < 2*zfS steps:=by
  obtain ⟨j,hj⟩:=exists_nat_gt (10*((N:ℝ)+R+1))
  have hpow:1+(j:ℝ)/5≤ (6/5:ℝ)^j:=by
    have h:=one_add_mul_le_pow (a:=(1/5:ℝ)) (by norm_num) j
    rw [show 1 + (j:ℝ) / 5=1 + (j:ℝ) * (1 / 5) by ring,
        show (6 / 5:ℝ) ^ j=(1 + 1 / 5) ^ j by norm_num]
    exact h
  refine ⟨j+1,by omega,?_⟩
  rw [zCr]
  have hp:0 < (6/5:ℝ)^j:=by positivity
  dsimp [zfS]
  nlinarith
lemma ZwX (R N L:ℕ) (hL:N+R < L) (p p₁:ℝ):
    ∃ σ:ℝ,0 < σ∧σ < 1∧σ*(p₁+2) < 1∧σ*p < 1/2∧
      σ < 1/16∧(L:ℝ)-R-σ*p₁ > N:=by
  have hgap:0 < (L:ℝ)-R-N:=by
    have hh:(N:ℝ)+R < L:=by exact_mod_cast hL
    linarith
  obtain ⟨η₁,hη₁,_,hb₁⟩:=zbr.zdK (p₁+2) 1 1
    zero_lt_one zero_lt_one
  obtain ⟨η₂,hη₂,_,hb₂⟩:=zbr.zdK p 1 (1/2)
    zero_lt_one (by norm_num)
  obtain ⟨η₃,hη₃,_,hb₃⟩:=zbr.zdK p₁ 1
    ((L:ℝ)-R-N) zero_lt_one hgap
  let η:=min (1/32) (min η₁ (min η₂ η₃))
  have hη:0 < η:=lt_min (by norm_num) (lt_min hη₁ (lt_min hη₂ hη₃))
  let σ:=η/2
  have hσ:0 < σ:=half_pos hη
  have hση:σ < η:=half_lt_self hη
  have hσ32:σ < 1/32:=hση.trans_le (min_le_left _ _)
  have hσ₁:σ < η₁:=hση.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσ₂:σ < η₂:=hση.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ₃:σ < η₃:=hση.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h₁:=hb₁ σ hσ hσ₁
  have h₂:=hb₂ σ hσ hσ₂
  have h₃:=hb₃ σ hσ hσ₃
  simp only [Real.rpow_one] at h₁ h₂ h₃
  refine ⟨σ,hσ,by linarith,by linarith,by linarith,by linarith,by linarith⟩
lemma zxG {σ:ℝ} (hσ:0 < σ) {steps j:ℕ}
    (hs:1≤ steps) (hj:j≤ steps):
    0≤ zhz σ steps j∧zhz σ steps j≤ σ:=by
  have hs':0 < (steps:ℝ):=by exact_mod_cast (by omega:0 < steps)
  have hj':(j:ℝ)≤ steps:=by exact_mod_cast hj
  unfold zhz
  constructor
  · positivity
  · apply (div_le_iff₀ hs').mpr
    nlinarith
lemma Zfe {σ:ℝ} {steps j:ℕ}:
    zhz σ steps (j+1)-zhz σ steps j=σ/(steps:ℝ):=by
  simp only [zhz,Nat.cast_add,Nat.cast_one]
  ring
lemma ZRo {σ:ℝ} (hσ:0 < σ) (hσsmall:σ < 1/16)
    {steps j:ℕ} (hs:1≤ steps) (hj:j < steps):
    0 < 3*zfS j-zhz σ steps (j+1)-2*zfS (j+1)∧
    0 < zfS j-2*zhz σ steps (j+1)∧
    0 < min (σ/(steps:ℝ)) (1/2):=by
  have he:=(zxG hσ hs (Nat.succ_le_of_lt hj)).2
  have hd:=zRc j
  have hs':0 < (steps:ℝ):=by exact_mod_cast (by omega:0 < steps)
  rw [zCr]
  refine ⟨by linarith,by linarith,lt_min (div_pos hσ hs') (by norm_num)⟩
end zgC
end SR
end
section
namespace SR
namespace zgC
lemma ZGK {z d d' b κ a η C:ℝ} {q:ℕ}
    (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C) (hη:0≤ η)
    (hηb:η≤ 2*z^κ)
    (ha:a≤ d+κ*q-2*d') (hb:a≤ 3*d-b-2*d'):
    (C*(z^d*η^q+(z^d)^3/z^b))/(z^d')^2≤ C*(2^q+1)*z^a:=by
  have hpa:z^d*(z^κ)^q/(z^d')^2=z^(d+κ*q-2*d'):=by
    simpa only [Real.rpow_zero,div_one,Real.rpow_natCast,sub_zero] using
      zbr.zGy hz d κ 0 (q:ℝ) d'
  have hpb:=zbr.zOJ hz d b d'
  calc
    _≤ (C*(z^d*(2*z^κ)^q+(z^d)^3/z^b))/(z^d')^2:=by gcongr
    _=C*2^q*z^(d+κ*q-2*d')+C*z^(3*d-b-2*d'):=by
      rw [mul_pow]
      calc
        _=(C*2^q)*(z^d*(z^κ)^q/(z^d')^2)+C*(((z^d)^3/z^b)/(z^d')^2):=by ring
        _=_:=by rw [hpa,hpb]
    _≤ C*2^q*z^a+C*z^a:=add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz hz1 ha)
        (mul_nonneg hC (pow_nonneg (by norm_num) _)))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz hz1 hb) hC)
    _=_:=by ring
lemma ZRn {z b b':ℝ} {loss:ℕ}
    (hz:0 < z) (hz1:z≤ 1):
    z^b'/z^b+z/(z^b')^loss≤ 2*z^(min (b'-b) (1-b'*loss)):=by
  have hfirst:z^b'/z^b=z^(b'-b):=(Real.rpow_sub hz _ _).symm
  have hsecond:z/(z^b')^loss=z^(1-b'*(loss:ℝ)):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hz.le,Real.rpow_sub hz,Real.rpow_one]
  rw [hfirst,hsecond]
  have h₁:=Real.rpow_le_rpow_of_exponent_ge hz hz1
    (min_le_left (b'-b) (1-b'*loss))
  have h₂:=Real.rpow_le_rpow_of_exponent_ge hz hz1
    (min_le_right (b'-b) (1-b'*loss))
  linarith
end zgC
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation WE zgC
local instance XEn:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XEl: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZKy (data:zaI g F)
    {n:data.A.centers→ ℕ}
    (Pol: ∀ i:data.A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F):
    ∃ loss:ℕ,∀ (b b' d d' a u:ℝ),0≤ b→ b < b'→ b'*(loss:ℝ) < 1→
      2*b' < d→ d < d'→ 2*d' < 3*d-b'→ 0 < a→ 0 < u→
    ∀ (P D:ℕ→ ℝ) (L:ℝ),(∀ m,0≤ P m)→ (∀ m,0≤ D m)→ 0≤ L→
      (∀ m,data.A.za1 2 m 1 (P m) F)→
    ∃ (a' η L':ℝ) (P' D':ℕ→ ℝ),0 < a'∧0 < η∧η≤ 1∧0≤ L'∧
      (∀ m,0≤ P' m)∧(∀ m,0≤ D' m)∧
    ∀ z:ℝ,0 < z→ z < η→ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→
      data.A.WB 1 3 (L*z^u) (G-F)→
      (∀ m,data.A.za1 2 m (z^b) (P m) G)→
      (∀ m,data.A.TW (z^b) m (D m*z^a)
        (data.A.zh5 Pol z (z^d) g.inner G))→
      ∃ G':M→ Space,ContMDiff pM sM ∞ G'∧
        data.A.WB 1 3 (L'*z^(min u (d-2*b'))) (G'-F)∧
        (∀ m,data.A.za1 2 m (z^b') (P' m) G')∧
        (∀ m,data.A.TW (z^b') m (D' m*z^a')
          (data.A.zh5 Pol z (z^d') g.inner G')):=by
  classical
  obtain ⟨loss,hstep⟩:=data.ZKz Pol hPol hF
  refine ⟨loss,?_⟩
  intro b b' d d' a u hb hbb hloss hbd2 hdd hcubic ha hu P D L hP hD hL hPF
  have hbd:b' < d:=by linarith
  let κ:ℝ:=min (b'-b) (1-b'*(loss:ℝ))
  have hκ:0 < κ:=lt_min (sub_pos.mpr hbb) (sub_pos.mpr hloss)
  obtain ⟨q,hq⟩:=exists_nat_gt ((2*d'-d)/κ)
  have hlinear:0 < d+κ*(q+1)-2*d':=by
    have hh:=(div_lt_iff₀ hκ).mp hq
    nlinarith
  let a':=min (d+κ*(q+1)-2*d') (3*d-b'-2*d')
  have ha':0 < a':=lt_min hlinear (by linarith)
  choose K hK hKg using fun m=>data.A.zlW data.A.zap
    data.A.zb1 m g.contMDiff
  let C:ℕ→ ℝ:=fun m=>1+2*K m+D m
  have hC (m:ℕ):1≤ C m:=by
    dsimp [C]
    linarith [hK m,hD m]
  obtain ⟨r,hr,hprof⟩:=hstep P hP hPF q
  obtain ⟨ρ,η₀,B,T,hρ,hη₀,hη₀1,hB,hT,hsolve⟩:=hprof C hC
  obtain ⟨η₁,hη₁,_,h₁⟩:=zbr.zdK L u ρ hu hρ
  obtain ⟨η₂,hη₂,_,h₂⟩:=zbr.zdK (D 0) a (r/4) ha (by positivity)
  obtain ⟨η₃,hη₃,_,h₃⟩:=zbr.zdK (K 0) (2*d'-2*d)
    (r/4) (by linarith) (by positivity)
  obtain ⟨η₄,hη₄,_,h₄⟩:=zbr.zdK 2 κ η₀ hκ hη₀
  let η:=min 1 (min η₁ (min η₂ (min η₃ η₄)))
  have hη:0 < η:=lt_min zero_lt_one (lt_min hη₁ (lt_min hη₂ (lt_min hη₃ hη₄)))
  let P':ℕ→ ℝ:=fun m=>P 0+P m+B (2+m)
  let D':ℕ→ ℝ:=fun m=>T m*(2^(q+1)+1)
  refine ⟨a',η,L+B 3,P',D',ha',hη,min_le_left _ _,add_nonneg hL (hB 3),
    fun m=>add_nonneg (add_nonneg (hP 0) (hP m)) (hB (2+m)),
    fun m=>mul_nonneg (hT m) (by positivity),?_⟩
  intro z hz hzη G hG hclose hmap hdefect
  have hclose2:data.A.WB 1 2 (L*z^u) (G-F):=
    fun i=>(hclose i).zaH (by omega)
  have hz1:z≤ 1:=hzη.le.trans (min_le_left _ _)
  have hzη₁:z < η₁:=hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzη₂:z < η₂:=hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hzη₃:z < η₃:=hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hzη₄:z < η₄:=hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hs:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hτ:0 < z^b':=Real.rpow_pos_of_pos hz _
  have hδ:0 < z^d:=Real.rpow_pos_of_pos hz _
  have hδ':0 < z^d':=Real.rpow_pos_of_pos hz _
  have hs1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  have hτs:z^b'≤ z^b:=Real.rpow_le_rpow_of_exponent_ge hz hz1 hbb.le
  have hτ1:z^b'≤ 1:=hτs.trans hs1
  have hδτ:z^d≤ z^b':=Real.rpow_le_rpow_of_exponent_ge hz hz1 hbd.le
  have hδδ:z^d'≤ z^d:=Real.rpow_le_rpow_of_exponent_ge hz hz1 hdd.le
  have hza:z^a≤ 1:=Real.rpow_le_one hz.le hz1 ha.le
  let H:=data.A.zsJ Pol z (z^d) (z^d') g.inner G
  have hH:=data.A.ZcM (ε:=z) (δ:=z^d) (δ':=z^d') hPol g.contMDiff hG
  have hHs: ∀ x v w,H x v w=H x w v:=by
    intro x v w
    change ((z^d)^2)⁻¹*(g.inner x v w-data.A.zcK Pol z G x v w-
      (z^d')^2*g.inner x v w)=
      ((z^d)^2)⁻¹*(g.inner x w v-data.A.zcK Pol z G x w v-
        (z^d')^2*g.inner x w v)
    rw [g.symm x v w,data.A.ZkS Pol z G x v w]
  have hHbound (m:ℕ):data.A.TW (z^b) m (C m) H:=by
    have hbase:data.A.TW (z^b) m (K m) g.inner:=
      fun i=>(hKg m i).zdg hs.le hs1
    have hd:=data.A.ZJO hPol hδ hδ'.le hδδ hs.le (hK m)
      g.contMDiff hG hbase (hdefect m)
    intro i
    apply (hd i).mono_const
    dsimp [C]
    have hh:=mul_le_of_le_one_right (hD m) hza
    linarith
  have hratio:(z^d')^2/(z^d)^2=z^(2*d'-2*d):=by
    rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hz.le,← Real.rpow_sub hz]
    congr 1
    ring
  have hHnear (x:JP.Base):
      ‖data.A.zaC H x-data.A.zaC g.inner x‖ ≤ r/2:=by
    have hnorm:=(data.A.zk1
      (data.A.zMH (ε:=z) (δ:=z^d) hPol g.contMDiff hG)
      hs (mul_nonneg (hD 0) (Real.rpow_nonneg hz.le _)) (hdefect 0)).norm_le (mem_univ x)
    have hnormg:=(data.A.zk1 g.contMDiff zero_lt_one (hK 0) (hKg 0)).norm_le (mem_univ x)
    have hh:=data.A.ZJP Pol z (z^d) (z^d') g.inner G x hnorm hnormg
    rw [hratio] at hh
    dsimp [H]
    exact hh.trans (by
      have hd:=h₂ z hz hzη₂
      have hg:=h₃ z hz hzη₃
      nlinarith)
  let ratio:=z^b'/z^b+z/(z^b')^loss
  have hratio0:0≤ ratio:=add_nonneg (div_nonneg hτ.le hs.le)
    (div_nonneg hz.le (pow_nonneg hτ.le _))
  have hratioB:ratio≤ 2*z^κ:=ZRn hz hz1
  have hratioη:ratio≤ η₀:=hratioB.trans (h₄ z hz hzη₄).le
  obtain ⟨X,hX,hXb,hXe⟩:=hsolve G hG (L*z^u)
    (mul_nonneg hL (Real.rpow_nonneg hz.le _)) (h₁ z hz hzη₁) hclose2
    ⟨z^b,hs.le⟩ hs hs1 hmap H hH hHs hHnear hHbound
    (z^b') (z^d) z hτ hτs hz.le hz1 hratioη hδ hδτ
  have hprop:=data.A.ZJ9 hPol g.contMDiff hF hG hX
    hs hτ hτs hτ1 hδ hδ' P B
    (fun m=>T m*(z^d*ratio^(q+1)+(z^d)^3/z^b')) hP hB hclose2 hmap hXb hXe
  have hX3:=data.A.ZiX hτ hτ1
    (mul_nonneg (hB 3) (mul_nonneg hδ.le hτ.le)) (hXb 3)
  have hX3':data.A.WB 1 3 (B 3*z^(d-2*b')) X:=by
    have heq:B 3*(z^d*z^b')/(z^b')^3=B 3*z^(d-2*b'):=by
      rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_add hz,mul_div_assoc,← Real.rpow_sub hz]
      congr 2
      ring
    simpa only [heq] using hX3
  have hclose3:=data.A.zhE (hG.sub hF) hX zero_le_one hclose hX3'
  change data.A.WB 1 3 (L*z^u+B 3*z^(d-2*b')) ((G-F)+X) at hclose3
  have hadd:(G-F)+X=G+X-F:=by abel
  rw [hadd] at hclose3
  refine ⟨G+X,hG.add hX,?_,?_,?_⟩
  · intro i
    apply (hclose3 i).mono_const
    have hu':=Real.rpow_le_rpow_of_exponent_ge hz hz1 (min_le_left u (d-2*b'))
    have hd':=Real.rpow_le_rpow_of_exponent_ge hz hz1 (min_le_right u (d-2*b'))
    exact (add_le_add (mul_le_mul_of_nonneg_left hu' hL)
      (mul_le_mul_of_nonneg_left hd' (hB 3))).trans_eq (by ring)
  · intro m i j hj x
    apply (hprop.2.1 m i j hj x).trans
    change P 0+P m+B (2+m)*z^d/z^b'≤ P 0+P m+B (2+m)
    rw [mul_div_assoc,← Real.rpow_sub hz]
    have hh:=Real.rpow_le_one hz.le hz1 (sub_nonneg.mpr hbd.le)
    linarith [mul_le_of_le_one_right (hB (2+m)) hh]
  · intro m i
    apply (hprop.2.2 m i).mono_const
    exact ZGK hz hz1 (hT m) hratio0 hratioB
      (by simpa only [Nat.cast_add,Nat.cast_one] using
        (min_le_left (d+κ*(q+1)-2*d') (3*d-b'-2*d')))
      (min_le_right _ _)
end zaI
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace zgC
open JP JP.Perturbation WE zae
public def zi9 (δ:ℝ) (F:JP.Base→ JP.Space):
    JP.Base→ JP.Space:=fun x=>Real.sqrt (1-δ^2) • F x
lemma zFU (δ:ℝ) {F:JP.Base→ JP.Space}
    (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (zi9 δ F):=hF.const_smul _
end zgC
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace zgC
open JP WE
lemma Zdj {δ:ℝ} (hδ:δ^2≤ 1):
    |Real.sqrt (1-δ^2)| ≤ 1∧ |Real.sqrt (1-δ^2)-1| ≤ δ^2:=by
  have hs:=Real.sq_sqrt (sub_nonneg.mpr hδ)
  have hn:=Real.sqrt_nonneg (1-δ^2)
  have hu:Real.sqrt (1-δ^2)≤ 1:=by nlinarith [sq_nonneg δ]
  rw [abs_of_nonneg hn,abs_of_nonpos (sub_nonpos.mpr hu)]
  exact ⟨hu,by nlinarith⟩
lemma zS5 {U:Set Base} (hU:IsOpen U)
    (K:Compacts Base) (hUK:U ⊆ K) {F:JP.Base→ JP.Space}
    (hF:ContDiff ℝ ∞ F):
    ∃ Q:Set LowJet,IsCompact Q∧ ∃ A B:ℕ→ ℝ,
      (∀ m,1≤ A m)∧(∀ m,1≤ B m)∧
      ∀ δ:ℝ,δ^2≤ 1→ Set.MapsTo (lowJet (zi9 δ F)) U Q∧
        (∀ m,WB U 1 m (B m) (lowJet (zi9 δ F)))∧
        (∀ m,WB U 1 (m+2) (A m) (zi9 δ F))∧
        (∀ m,WB U 1 m (A m * δ^2) (zi9 δ F-F)):=by
  choose A hA ha using fun m=>zeX hU isOpen_univ K.isCompact
    hUK (Set.subset_univ _) hF.contDiffOn (m+2)
  choose D hD hd using fun m=>zts hU K hUK m
  obtain ⟨Q,hQ,hQG⟩:=zyD hU K hUK (zero_le_one.trans (hA 0))
  refine ⟨Q,hQ,A,(fun m=>D m+A m),hA,?_,?_⟩
  · intro m
    exact (hD m).trans (le_add_of_nonneg_right (zero_le_one.trans (hA m)))
  · intro δ hδ
    have hfactor:=Zdj hδ
    have hseed (m:ℕ):WB U 1 (m+2) (A m) (zi9 δ F):=by
      apply ((ha m 1 zero_le_one le_rfl).const_smul hU.uniqueDiffOn hF.contDiffOn
        (Real.sqrt (1-δ^2))).mono_const
      exact mul_le_of_le_one_left (zero_le_one.trans (hA m)) hfactor.1
    refine ⟨hQG _ (zFU δ hF) (hseed 0),?_,hseed,?_⟩
    · intro m
      apply hd m _ (zFU δ hF) 1 (A m) zero_lt_one le_rfl
        (zero_le_one.trans (hA m))
      intro j hj
      simpa only [one_pow,div_one] using (hseed m).zaH hj
    · intro m
      have hb:=((ha m 1 zero_le_one le_rfl).zaH (by omega:m≤ m+2)).const_smul
        hU.uniqueDiffOn hF.contDiffOn (Real.sqrt (1-δ^2)-1)
      apply (hb.mono_const (by
        calc
          |Real.sqrt (1-δ^2)-1| * A m≤ δ^2 * A m:=
            mul_le_mul_of_nonneg_right hfactor.2 (zero_le_one.trans (hA m))
          _=A m * δ^2:=mul_comm _ _)).congr
      intro x _
      ext k
      simp only [zi9,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
end zgC
end SR
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation WE zgC
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZCo (i:A.centers) (c:ℝ) (F:M→ Space):
    A.zaj i (c • F)=c • A.zaj i F:=by
  funext x
  change sC (localize (i:M) (A.outer i) (c • F) x)=
    c • sC (localize (i:M) (A.outer i) F x)
  rw [zuk]
  exact map_smul sC c _
omit [CompactSpace M] in
lemma ZCq (i:A.centers) (δ:ℝ) (F:M→ Space):
    A.zaj i (Real.sqrt (1-δ^2) • F)=zi9 δ (A.zaj i F):=by
  rw [A.ZCo]
  rfl
lemma Zll
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (K:A.centers→ Compacts JP.Base) (hUK: ∀ i,U i ⊆ K i):
    ∃ Q:Set LowJet,IsCompact Q∧
    ∃ J B:A.centers→ ℕ→ ℝ,∃ D:ℕ→ ℝ,
      (∀ i m,1≤ J i m)∧(∀ i m,1≤ B i m)∧(∀ m,0≤ D m)∧
      ∀ δ:ℝ,δ^2≤ 1→
        ContMDiff pM sM ∞ (Real.sqrt (1-δ^2) • F)∧
        (∀ i,MapsTo (lowJet (A.zaj i (Real.sqrt (1-δ^2) • F))) (U i) Q)∧
        (∀ i m,WE.WB (U i) 1 m (B i m)
          (lowJet (A.zaj i (Real.sqrt (1-δ^2) • F))))∧
        (∀ i m,WE.WB (U i) 1 (m+2) (J i m)
          (A.zaj i (Real.sqrt (1-δ^2) • F)))∧
        (∀ m,A.WB 1 m (D m * δ^2) (Real.sqrt (1-δ^2) • F-F)):=by
  classical
  choose Q hQ J B hJ hB hlocal using fun i=>
    zS5 (hU i) (K i) (hUK i) (A.za3 i hF)
  choose D hD hglobal using fun m=>A.zp7 m 0 hF
  let Q₀:Set LowJet:= ⋃ i,Q i
  refine ⟨Q₀,isCompact_iUnion hQ,J,B,D,hJ,hB,hD,?_⟩
  intro δ hδ
  have hseed (i):=hlocal i δ hδ
  have hid (i):=A.ZCq i δ F
  refine ⟨zqU hF _,?_,?_,?_,?_⟩
  · intro i x hx
    rw [hid i]
    exact mem_iUnion.mpr ⟨i,(hseed i).1 hx⟩
  · intro i m
    rw [hid i]
    exact (hseed i).2.1 m
  · intro i m
    rw [hid i]
    exact (hseed i).2.2.1 m
  · intro m
    have hb:A.WB 1 m (D m) F:=A.zOP (hglobal m)
    have hh:=A.zB4 hF hb (Real.sqrt (1-δ^2)-1)
    have heq:Real.sqrt (1-δ^2) • F-F=(Real.sqrt (1-δ^2)-1) • F:=by
      rw [sub_smul,one_smul]
    rw [heq]
    intro i
    apply (hh i).mono_const
    calc
      |Real.sqrt (1-δ^2)-1| * D m≤ δ^2 * D m:=
        mul_le_mul_of_nonneg_right (Zdj hδ).2 (hD m)
      _=D m * δ^2:=mul_comm _ _
lemma Zlm {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (K:A.centers→ Compacts JP.Base) (hUK: ∀ i,U i ⊆ K i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i):
    ∃ D E:ℕ→ ℝ,(∀ m,0≤ D m)∧(∀ m,0≤ E m)∧
      ∀ (δ ε:ℝ),δ≠ 0→ δ^2≤ 1→ 0≤ ε→ ε≤ 1→
        (∀ m,A.WB 1 m (D m * δ^2) (Real.sqrt (1-δ^2) • F-F))∧
        (∀ m,A.TW 1 m (E m * ε / δ^2)
          (A.zh5 P ε δ (zaA F)
            (Real.sqrt (1-δ^2) • F))):=by
  obtain ⟨Q,hQ,J,B,D,hJ,hB,hD,hseed⟩:=A.Zll F hF U hU K hUK
  obtain ⟨E,hE,hvalue⟩:=A.Zlk P hP U hU houter (fun _=>Q)
    (fun _=>hQ) (fun i m=>B i (m+zat (P i)))
    (fun i m=>hB i (m+zat (P i)))
  refine ⟨D,E,hD,hE,?_⟩
  intro δ ε hδ hδ1 hε hε1
  obtain ⟨hG,hGQ,hGb,_,hdisp⟩:=hseed δ hδ1
  refine ⟨hdisp,?_⟩
  intro m
  have hv:=hvalue (Real.sqrt (1-δ^2) • F) hG hGQ 1 ε zero_lt_one le_rfl hε hε1
    (fun i m=>hGb i (m+zat (P i))) m
  have hh:=A.ziV (A.zIa hP hG ε) hv
    (-(δ^2)⁻¹)
  rw [← A.ZGy P ε hF hδ hδ1] at hh
  convert hh using 1
  rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ))]
  simp only [one_pow,div_one]
  ring
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace zgC
open JP JP.Perturbation WE
lemma zzU {z:ℝ} (hz:0 < z):
    (z^(1/4:ℝ))^2=z^(1/2:ℝ):=by
  rw [← Real.rpow_mul_natCast hz.le]
  norm_num
lemma zYH {z:ℝ} (hz:0 < z):
    z/(z^(1/4:ℝ))^2=z^(1/2:ℝ):=by
  rw [zzU hz]
  calc
    z / z^(1/2:ℝ)=z^(1:ℝ)/z^(1/2:ℝ):=by rw [Real.rpow_one]
    _=z^((1:ℝ)-1/2):=(Real.rpow_sub hz _ _).symm
    _=z^(1/2:ℝ):=by norm_num
end zgC
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zgC
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zQQ {n:A.centers→ ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (γ: ∀ x:M,CT x) (F:M→ Space) (d b:ℝ):Prop:=
  ∃ (a u η L:ℝ) (P D:ℕ→ ℝ),0 < a∧0 < u∧0 < η∧η≤ 1∧0≤ L∧
    (∀ m,0≤ P m)∧(∀ m,0≤ D m)∧
    (∀ m,A.za1 2 m 1 (P m) F)∧
    ∀ z:ℝ,0 < z→ z < η→ ∃ G:M→ Space,
      ContMDiff pM sM ∞ G∧
      A.WB 1 3 (L*z^u) (G-F)∧
      (∀ m,A.za1 2 m (z^b) (P m) G)∧
      (∀ m,A.TW (z^b) m (D m*z^a)
        (A.zh5 Pol z (z^d) γ G))
lemma ZKx {n:A.centers→ ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F):
    A.zQQ Pol (zaA F) F (1/4) 0:=by
  classical
  obtain ⟨U,K,hU,hUK,_,houter⟩:=A.zKU
  obtain ⟨L,D,hL,hD,hseed⟩:=A.Zlm Pol hPol F hF U hU K hUK houter
  choose P hP hPF using fun m=>A.zp7 2 m hF
  refine ⟨1/2,1/2,1,L 3,P,D,by norm_num,by norm_num,zero_lt_one,le_rfl,
    hL 3,hP,hD,hPF,?_⟩
  intro z hz hz1
  have hδ:0 < z^(1/4:ℝ):=Real.rpow_pos_of_pos hz _
  have hδ1:(z^(1/4:ℝ))^2≤ 1:=by
    rw [zzU hz]
    exact Real.rpow_le_one hz.le hz1.le (by norm_num)
  obtain ⟨hclose,hdefect⟩:=hseed (z^(1/4:ℝ)) z hδ.ne' hδ1 hz.le hz1.le
  have hsqrt: |Real.sqrt (1-(z^(1/4:ℝ))^2)| ≤ 1:=by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hδ1),Real.sqrt_nonneg (1-(z^(1/4:ℝ))^2)]
  refine ⟨Real.sqrt (1-(z^(1/4:ℝ))^2) • F,zqU hF _,?_,?_,?_⟩
  · simpa only [zzU hz] using hclose 3
  · intro m
    simpa only [Real.rpow_zero] using
      A.ZfC hF zero_le_one (hP m) hsqrt (hPF m)
  · intro m
    have he:D m*z/(z^(1/4:ℝ))^2=D m*z^(1/2:ℝ):=by
      rw [mul_div_assoc,zYH hz]
    simpa only [Real.rpow_zero,he] using hdefect m
end SmoothingAtlas
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZJ6 (data:zaI g F)
    {n:data.A.centers→ ℕ}
    (Pol: ∀ i:data.A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (steps:ℕ) (hsteps:1≤ steps) (σmax:ℝ) (hσmax:0 < σmax):
    ∃ σ:ℝ,0 < σ∧σ < 1/16∧σ < σmax∧ ∀ j:ℕ,j≤ steps→
      data.A.zQQ Pol g.inner F (zfS j) (zhz σ steps j):=by
  obtain ⟨loss,hstep⟩:=data.ZKy Pol hPol hF
  obtain ⟨σ₀,hσ₀,_,_,hσ₀loss,hσ₀16,_⟩:=ZwX 0 0 1 (by norm_num) (loss:ℝ) 0
  let σ:=min σ₀ (σmax/2)
  have hσ:0 < σ:=lt_min hσ₀ (half_pos hσmax)
  have hσ16:σ < 1/16:=(min_le_left _ _).trans_lt hσ₀16
  have hσσmax:σ < σmax:=(min_le_right _ _).trans_lt (half_lt_self hσmax)
  have hσloss:σ*(loss:ℝ) < 1/2:=(mul_le_mul_of_nonneg_right
    (min_le_left σ₀ (σmax/2)) (Nat.cast_nonneg loss:(0:ℝ)≤ loss)).trans_lt hσ₀loss
  refine ⟨σ,hσ,hσ16,hσσmax,?_⟩
  intro j hj
  induction j with
  | zero=>
      simpa only [zRd,zhz,Nat.cast_zero,zero_mul,zero_div,hmetric] using
        data.A.ZKx Pol hPol F hF
  | succ j ih=>
      have hjlt:j < steps:=by omega
      obtain ⟨a,u,η,L,P,D,ha,hu,hη,hη1,hL,hP,hD,hPF,hfamily⟩:=ih (by omega)
      have hb:=(zxG hσ hsteps (by omega:j≤ steps)).1
      have hb':=(zxG hσ hsteps (by omega:j+1≤ steps)).2
      have hscale:zhz σ steps j < zhz σ steps (j+1):=by
        have hdiff:=Zfe (σ:=σ) (steps:=steps) (j:=j)
        have hd:0 < σ/(steps:ℝ):=div_pos hσ (by exact_mod_cast (by omega:0 < steps))
        linarith
      have hloss:zhz σ steps (j+1)*(loss:ℝ) < 1:=by
        have hh:=mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg loss:(0:ℝ)≤ loss)
        linarith
      have hpositives:=ZRo hσ hσ16 hsteps hjlt
      have hbd:2*zhz σ steps (j+1) < zfS j:=by
        have hd:=zRc j
        linarith
      have hdd:zfS j < zfS (j+1):=by
        rw [zCr]
        linarith [Zkd j]
      obtain ⟨a',η',L',P',D',ha',hη',hη'1,hL',hP',hD',hnext⟩:=
        hstep (zhz σ steps j) (zhz σ steps (j+1))
          (zfS j) (zfS (j+1)) a u hb hscale hloss hbd hdd
          (by linarith [hpositives.1]) ha hu P D L hP hD hL hPF
      let R:ℕ→ ℝ:=fun m=>max (P' m) (P m)
      refine ⟨a',min u (zfS j-2*zhz σ steps (j+1)),min η η',L',R,D',
        ha',lt_min hu (sub_pos.mpr hbd),lt_min hη hη',
        (min_le_left _ _).trans hη1,hL',?_,hD',?_,?_⟩
      · intro m
        exact (hP' m).trans (le_max_left _ _)
      · intro m i k hk x
        exact (hPF m i k hk x).trans (le_max_right _ _)
      · intro z hz hzmin
        obtain ⟨G,hG,hclose,hmap,hdefect⟩:=hfamily z hz (hzmin.trans_le (min_le_left _ _))
        obtain ⟨G',hG',hclose',hmap',hdefect'⟩:=hnext z hz
          (hzmin.trans_le (min_le_right _ _)) G hG hclose hmap hdefect
        refine ⟨G',hG',hclose',?_,hdefect'⟩
        intro m i k hk x
        exact (hmap' m i k hk x).trans (le_max_left _ _)
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zgC WE
local instance Xrj:NormedAddCommGroup TF:=inferInstance
local instance Xrk:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xrh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xri: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zBR {H: ∀ x:M,CT x}
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hH:A.TW s m C H):A.TW 1 m (C/s^m) H:=by
  intro i j hj x hx
  simp only [one_pow,one_mul]
  exact ((hH i).zgn hs hj hx).trans (div_le_div_of_nonneg_left hC (pow_pos hs _)
    (pow_le_pow_of_le_one hs.le hs1 hj))
lemma ZKl {n:A.centers→ ℕ}
    {Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G:M→ Space} (hG:ContMDiff pM sM ∞ G)
    {ε δ s C D:ℝ} {m:ℕ} (hs:0≤ s) (hδ:δ≠ 0)
    (hbase:A.TW s m C γ)
    (hdefect:A.TW s m D (A.zh5 Pol ε δ γ G)):
    A.TW s m (δ^2*(C+D)) (A.zcK Pol ε G-γ):=by
  have hd:=A.zMH (ε:=ε) (δ:=δ) hPol hγ hG
  have hh:=A.ziV (hγ.add_section hd)
    (A.zia hγ hd hs hbase hdefect) (-(δ^2))
  have heq:A.zcK Pol ε G-γ=
      (-(δ^2)) • (γ+A.zh5 Pol ε δ γ G):=by
    funext x
    ext v w
    change A.zcK Pol ε G x v w-γ x v w=
      -(δ^2)*(γ x v w+((δ^2)⁻¹*(γ x v w-A.zcK Pol ε G x v w)-γ x v w))
    field_simp
    ring
  rw [heq]
  simpa only [abs_neg,abs_of_nonneg (sq_nonneg δ)] using hh
end SmoothingAtlas
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma zFL (data:zaI g F)
    {n:data.A.centers→ ℕ}
    (Pol: ∀ i:data.A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (R N:ℕ) (σmax:ℝ) (hσmax:0 < σmax):
    ∃ (b u η L C:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧b < σmax∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧(∀ m,0≤ P m)∧
    ∀ z:ℝ,0 < z→ z < η→ ∃ G:M→ Space,
      ContMDiff pM sM ∞ G∧
      data.A.WB 1 3 (L*z^u) (G-F)∧
      (∀ m,data.A.za1 2 m (z^b) (P m) G)∧
      data.A.TW 1 R (C*z^N) (data.A.zcK Pol z G-g.inner):=by
  obtain ⟨steps,hsteps,horder⟩:=ZvV R N
  obtain ⟨σ,hσ,hσ16,hσσmax,hfamily⟩:=
    data.ZJ6 Pol hPol hF hmetric steps hsteps σmax hσmax
  obtain ⟨a,u,η,L,P,D,ha,hu,hη,hη1,hL,hP,hD,_,hfamily⟩:=hfamily steps le_rfl
  obtain ⟨K,hK,hbase⟩:=data.A.zlW data.A.zap data.A.zb1 R g.contMDiff
  let b:=zhz σ steps steps
  have hb:=(zxG hσ hsteps (le_refl steps)).1
  have hbσ:=(zxG hσ hsteps (le_refl steps)).2
  have hpow:(N:ℝ)≤ 2*zfS steps-b*(R:ℝ):=by
    have hR:0≤ (R:ℝ):=Nat.cast_nonneg R
    have hb1:b≤ 1:=by dsimp [b]; linarith
    have hh:b*(R:ℝ)≤ R:=by nlinarith
    linarith
  refine ⟨b,u,η,L,K+D R,P,hb,hbσ.trans_lt hσ16,hbσ.trans_lt hσσmax,hu,hη,hη1,hL,add_nonneg hK (hD R),hP,?_⟩
  intro z hz hzη
  have hz1:=hzη.le.trans hη1
  have hs:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hs1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  obtain ⟨G,hG,hclose,hmap,hdefect⟩:=hfamily z hz hzη
  have hδ:0 < z^zfS steps:=Real.rpow_pos_of_pos hz _
  have hDb:data.A.TW (z^b) R (D R)
      (data.A.zh5 Pol z (z^zfS steps) g.inner G):=by
    intro i
    apply (hdefect R i).mono_const
    exact mul_le_of_le_one_right (hD R) (Real.rpow_le_one hz.le hz1 ha.le)
  have herror:=data.A.ZKl hPol g.contMDiff hG hs.le hδ.ne'
    (fun i=>(hbase i).zdg hs.le hs1) hDb
  have he:=data.A.zBR hs hs1
    (mul_nonneg (sq_nonneg _) (add_nonneg hK (hD R))) herror
  refine ⟨G,hG,hclose,hmap,fun i=>(he i).mono_const ?_⟩
  have heq:(z^zfS steps)^2*(K+D R)/(z^b)^R=
      (K+D R)*z^(2*zfS steps-b*R):=by
    rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hz.le]
    rw [mul_comm (z^_) _,mul_div_assoc,← Real.rpow_sub hz]
    congr 2
    ring
  rw [heq]
  simpa only [Real.rpow_natCast] using mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hz hz1 hpow) (add_nonneg hK (hD R))
end zaI
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZfB (q m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.za1 q m s C F→ B.za1 q m s (D*C) F:=by
  classical
  choose D hD hd using fun j:ℕ=>A.zti (V:=V) B j
  refine ⟨∑ j∈ Finset.range (q+m+1),D j,Finset.sum_nonneg (fun j _=>hD j),?_⟩
  intro F s C hs hs1 hC hF hb i j hj x
  have hpow:0 < s^(j-q):=pow_pos hs _
  have hh:=hd j F 1 (C/s^(j-q)) zero_lt_one le_rfl (div_nonneg hC hpow.le) hF
    (fun k=>(hb k).pfx hs hs1 hC hj)
  have hi:=hh i j le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ] at hi
  calc
    _≤ s^(j-q)*(D j*(C/s^(j-q))):=mul_le_mul_of_nonneg_left hi hpow.le
    _=D j*C:=by field_simp
    _≤ (∑ k∈ Finset.range (q+m+1),D k)*C:=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _=>hD k) (Finset.mem_range.mpr (by omega))) hC
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base pI)
local instance XBu:NormedAddCommGroup TF:=inferInstance
local instance XBv:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XBs: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZUh (i:A.centers) (u: ∀ x:M,CT x) (x:Base):
    zdx (A.zaC u x i)=
      (A.zbk i x)^2 • A.zbw i u x:=by
  by_cases hx:x∈ (chart (i:M)).target
  · have hp:(chart (i:M)).symm x∈ (chart (i:M)).source:=(chart (i:M)).map_target hx
    have hh:=A.zHb i u hp
    simpa only [(chart (i:M)).right_inv hx,zbk,indicator_of_mem hx] using hh
  · simp only [zaC,zcd,localize,indicator_of_notMem hx,
      map_zero,zbk,zero_pow (by decide:2≠ 0),zero_smul]
lemma ZUA (u: ∀ x:M,CT x)
    (hu: ∀ p v w,u p v w=u p w v):
    A.zba (fun i x=>(A.zaY i x)^2 • A.zaw i u x)=u:=by
  have heq (i:A.centers) (y:Base):
      zaU ((A.zbk i y)^2 • A.zbw i u y)=A.zaC u y i:=by
    rw [← A.ZUh i u y]
    exact ztZ _ (A.zHd hu y i)
  have hrestore:A.zba
      (fun i x=>(A.zaY i x)^2 • A.zaw i u x)=
      A.zdt (A.zaC u):=by
    funext p
    apply Finset.sum_congr rfl
    intro i _
    have hf:(fun y=>zaU ((A.zaY i (pI y))^2 •
        A.zaw i u (pI y)))=(fun y=>A.zaC u y i):=by
      funext y
      simpa only [zaY,zaw,Function.comp_apply,
        pI.symm_apply_apply] using heq i y
    change A.zaL A.zap i _ p=A.zaL A.zap i _ p
    rw [hf]
  rw [hrestore,A.zlC]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsO (i:A.centers) (j:B.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ)
    {K:Set Base} (hK:IsCompact K)
    (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
        ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
          ∀ (x:Base),x∈ U→ A.weight i ((chart (i:M)).symm x)≠ 0→
            ∀ ε t:ℝ,
              zb5 P' ε (A.zaj i F) t (JP.pI x)=
                zb5 P ε (B.zaj j F) t
                  (JP.pI (transition (i:M) (j:M) x)):=by
  let e:=transition (i:M) (j:M)
  have hei:ContDiffOn ℝ ∞ e.symm e.target:=by
    have hs:e.symm=transition (j:M) (i:M):=by
      simp [e,transition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    rw [hs]
    exact zjd (j:M) (i:M)
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,T,S,hT,hS,hTe,hST,hTS⟩:=
    JP.zI9 e (zjd (i:M) (j:M)) hei hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,a,ha,hae,_,hrel⟩:=A.ZsN B i j hK hKe
  let U:=U₁ ∩ U₂
  refine ⟨U,hU₁.inter hU₂,fun x hx=>⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx=>hU₁e hx.1,zAc P T S a,
    zZT hP hT hS ha,?_⟩
  intro F hF x hx hw ε t
  have hgerm:(fun y=>a y • A.zaj i F y)=ᶠ[𝓝 x]
      (B.zaj j F ∘ T):=by
    filter_upwards [hrel F x hx.2 hw,hU₁.mem_nhds hx.1] with y hy hyU
    change a y • A.zaj i F y=B.zaj j F (T y)
    rw [hTe hyU]
    exact hy.symm
  have hv:=zZS P hT hS ha hU₁ hST hTS
    (B.za3 j hF) (A.za3 i hF) hx.1 hgerm ε t
  simpa only [hTe hx.1] using hv
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance Xge:NormedAddCommGroup TF:=inferInstance
local instance Xgf:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xgc: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsP (i:A.centers) (j:B.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ)
    {K:Set Base} (hK:IsCompact K)
    (hKe:K ⊆ (transition (i:M) (j:M)).source):
    ∃ U:Set Base,IsOpen U∧K ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
        ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
          ∀ (x:Base),x∈ U→ A.weight i ((chart (i:M)).symm x)≠ 0→
            ∀ ε t:ℝ,
              zb5 P' ε (A.zaj i F) t
                  (JP.pI x)=
                A.zbw i (B.zaL B.zap j
                  (fun y=>zaU (zb5 P ε
                    (B.zaj j F) t (JP.pI y)))) x:=by
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,Q,hQ,hvalue⟩:=
    A.ZsO B i j P hP hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,L,hL,hLe⟩:=
    A.ZsQ B i j hK hKe
  refine ⟨U₁ ∩ U₂,hU₁.inter hU₂,fun x hx=>⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx=>hU₁e hx.1,zup L Q,
    zAf hL hQ,?_⟩
  intro F hF x hx hw ε t
  have hq:=hvalue F hF x hx.1 hw ε t
  have hr:=A.ZsW B i j
    (fun y=>zb5 P ε (B.zaj j F) t
      (JP.pI y)) (hU₁e hx.1)
    (A.outer_one i _ (subset_tsupport (A.weight i) hw))
  calc
    _=L x (zb5 Q ε (A.zaj i F) t
        (JP.pI x)):=
      zAe L Q ε (A.zaj i F) t x
    _=L x (zb5 P ε (B.zaj j F) t
        (JP.pI (transition (i:M) (j:M) x))):=
      congrArg (L x) hq
    _=A.zDF B i j x
        (zb5 P ε (B.zaj j F) t
          (JP.pI (transition (i:M) (j:M) x))):=
      congrArg (fun C:zae.Tensor→L[ℝ] zae.Tensor=>C
        (zb5 P ε (B.zaj j F) t
          (JP.pI (transition (i:M) (j:M) x)))) (hLe hx.2)
    _=_:=hr.symm
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance Xf8:NormedAddCommGroup TF:=inferInstance
local instance Xf9:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xf6: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsV (i:A.centers) (j:B.centers) {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k r,(P k r).zam univ):
    ∃ P':Fin 3→ Fin n→ Expression,(∀ k r,(P' k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ (x:Base),A.zbk i x≠ 0→ ∀ ε t:ℝ,
          zb5 P' ε (A.zaj i F) t (JP.pI x)=
            A.zbw i (B.zaL B.zap j
              (fun y=>zaU (zb5 P ε
                (B.zaj j F) t (JP.pI y)))) x:=by
  obtain ⟨U,hU,hKU,hUe,Q,hQ,hread⟩:=A.ZsP B i j P hP
    (A.zKa B i j) (A.zUT B i j)
  obtain ⟨χ,hχ,_,_,hχU,hχone⟩:=
    zax.zky (A.zKa B i j) hU hKU
  let L:Base→ zae.Tensor→L[ℝ] zae.Tensor:=
    fun x=>χ x • ContinuousLinearMap.id ℝ zae.Tensor
  have hL:ContDiff ℝ ∞ L:=hχ.smul contDiff_const
  refine ⟨zup L Q,zAf hL hQ,?_⟩
  intro F hF x hx ε t
  have hxt:x∈ (chart (i:M)).target:=by
    by_contra hn
    exact hx (by simp only [zbk,indicator_of_notMem hn])
  have hw:A.weight i ((chart (i:M)).symm x)≠ 0:=by
    simpa only [zbk,indicator_of_mem hxt] using hx
  have hvalue:=zAe L Q ε (A.zaj i F) t x
  rw [hvalue]
  change χ x • zb5 Q ε (A.zaj i F) t
    (JP.pI x)=_
  by_cases hz:B.outer j ((chart (i:M)).symm x)=0
  · have hzero:=A.ZsX B i j
      (fun y=>zaU (zb5 P ε (B.zaj j F) t
        (JP.pI y))) hxt hz
    by_cases hxU:x∈ U
    · rw [hread F hF x hxU hw ε t,hzero,smul_zero]
    · have hχx:χ x=0:=
        image_eq_zero_of_notMem_tsupport (fun h=>hxU (hχU h))
      rw [hχx,zero_smul,hzero]
  · have hxK:x∈ A.zJ9 B i j:=by
      refine ⟨(chart (i:M)).symm x,⟨subset_tsupport _ hw,subset_tsupport _ hz⟩,?_⟩
      exact (chart (i:M)).right_inv hxt
    rw [hχone x hxK,one_smul,hread F hF x (hKU hxK) hw ε t]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance Xf2:NormedAddCommGroup TF:=inferInstance
local instance Xf3:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xf0: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsL {n:B.centers→ ℕ}
    (P: ∀ j:B.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ) (i:A.centers):
    ∃ Q:Fin 3→ Fin (zl9 n)→ Expression,
      (∀ k r,(Q k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
        ∀ (x:Base),A.zbk i x≠ 0→ ∀ ε:ℝ,
          zb5 Q ε (A.zaj i F) 0 (JP.pI x)=
            A.zbw i (B.zen P ε F) x:=by
  classical
  choose Q hQ hvalue using fun j:B.centers=>
    A.ZsV B i j (P j) (hP j)
  refine ⟨zGS Q,ZgH hQ,?_⟩
  intro F hF x hx ε
  have hrestore:B.zen P ε F=
      ∑ j:B.centers,B.zaL B.zap j
        (fun y=>zaU (zb5 (P j) ε (B.zaj j F) 0
          (JP.pI y))):=by
    funext p
    simp only [zen,zba,Finset.sum_apply]
  rw [ZgI,hrestore,A.zPD]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact hvalue j F hF x hx ε 0
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base Expression pI)
open JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xwr: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsM {n:B.centers→ ℕ}
    (P: ∀ j:B.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ):
    ∃ Q:A.centers→ Fin 3→ Fin (zl9 n)→ Expression,
      (∀ i k r,(Q i k r).zam univ)∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→ ∀ ε:ℝ,
        A.zcK Q ε F=B.zcK P ε F:=by
  classical
  choose R hR hrep using fun i:A.centers=>A.ZsL B P hP i
  let L:A.centers→ Base→ zae.Tensor→L[ℝ] zae.Tensor:=
    fun i x=>(A.zbk i x)^2 • ContinuousLinearMap.id ℝ zae.Tensor
  have hL (i:A.centers):ContDiff ℝ ∞ (L i):=(A.zjk i).pow 2 |>.smul contDiff_const
  let Q:=fun i=>zup (L i) (R i)
  refine ⟨Q,fun i=>zAf (hL i) (hR i),?_⟩
  intro F hF ε
  have hvalue:A.zen Q ε F=B.zen P ε F:=by
    have heq:(fun i=>zb5 (Q i) ε (A.zaj i F) 0)=
        (fun i x=>(A.zaY i x)^2 • A.zaw i (B.zen P ε F) x):=by
      funext i x
      let y:=pI.symm x
      have hxy:pI y=x:=pI.apply_symm_apply x
      rw [← hxy,zAe]
      change (A.zbk i y)^2 • zb5 (R i) ε (A.zaj i F) 0
          (pI y)=
        (A.zaY i (pI y))^2 •
          A.zaw i (B.zen P ε F) (pI y)
      simp only [zaY,zaw,Function.comp_apply,pI.symm_apply_apply]
      by_cases hy:A.zbk i y=0
      · simp only [hy,zero_pow (by decide:2≠ 0),zero_smul]
      · rw [hrep i F hF y hy ε]
    change A.zba _=B.zen P ε F
    rw [heq,A.ZUA _ (B.zRp P ε F)]
  exact congrArg (fun T=>zaA F+T) hvalue
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zgC WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xna: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZKi (data:zaI g F)
    (B:SmoothingAtlas M) {n:B.centers→ ℕ}
    (Pol: ∀ i:B.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (R N:ℕ) (σmax:ℝ) (hσmax:0 < σmax):
    ∃ (b u η L C:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧b < σmax∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧(∀ m,0≤ P m)∧
    ∀ z:ℝ,0 < z→ z < η→ ∃ G:M→ Space,
      ContMDiff pM sM ∞ G∧
      B.WB 1 3 (L*z^u) (G-F)∧
      (∀ m,B.za1 2 m (z^b) (P m) G)∧
      B.TW 1 R (C*z^N) (B.zcK Pol z G-g.inner):=by
  obtain ⟨Q,hQ,hrep⟩:=data.A.ZsM B Pol hPol
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbσ,hu,hη,hη1,hL,hC,hP,hfamily⟩:=
    data.zFL Q hQ hF hmetric R N σmax hσmax
  obtain ⟨Dv,hDv,hv⟩:=data.A.zti (V:=Space) B 3
  obtain ⟨Dt,hDt,ht⟩:=data.A.zx2 B R
  choose Ds hDs hs using fun m:ℕ=>data.A.ZfB (V:=Space) B 2 m
  refine ⟨b,u,η,Dv*L,Dt*C,(fun m=>Ds m*P m),hb,hb16,hbσ,hu,hη,hη1,
    mul_nonneg hDv hL,mul_nonneg hDt hC,fun m=>mul_nonneg (hDs m) (hP m),?_⟩
  intro z hz hzη
  obtain ⟨G,hG,hclose,hshift,herror⟩:=hfamily z hz hzη
  have hz1:=hzη.le.trans hη1
  have hbz:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hbz1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  have herr:data.A.TW 1 R (C*z^N)
      (B.zcK Pol z G-g.inner):=by
    rw [← hrep G hG z]
    exact herror
  refine ⟨G,hG,?_,?_,?_⟩
  · have hh:=hv (G-F) 1 (L*z^u) zero_lt_one le_rfl
      (mul_nonneg hL (Real.rpow_nonneg hz.le _)) (hG.sub hF) hclose
    simpa only [mul_assoc] using hh
  · intro m
    exact hs m G (z^b) (P m) hbz hbz1 (hP m) hG (hshift m)
  · have hh:=ht _ 1 (C*z^N) zero_lt_one le_rfl
      (mul_nonneg hC (pow_nonneg hz.le _))
      ((B.zrk hPol hG z).sub_section g.contMDiff) herr
    simpa only [mul_assoc] using hh
end zaI
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.zaI
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
open JP JP.Perturbation WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
include _hfact0 in
lemma prove_R3Prop_PolyMean : R3Prop_PolyMean := by
  intro M _ _ _ _ g F data B n Pol hPol hF hmetric R N σmax hσmax
  exact ZKi data B Pol hPol hF hmetric R N σmax hσmax
end OAI.SR.FS.zaI
end

end R3WithFacts
end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H2_R1.H2 :=
  fun h1 =>
    @OAI.SR.FS.zaI.prove_R3Prop_PolyMean ⟨h1⟩
