import OMAReductions.R_mo_78026_R2_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
open SM
lemma zb6.ZGT {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zbD (fun p=>complexify (F p)) U):
    zb6 F U:=by
  refine ⟨h.isOpen,?_,?_⟩
  · intro p hp hz
    have hd:=h.determinant p hp
    rw [znJ (hF.differentiable (by simp) p),
      znJ (hF.differentiable (by simp) p),zrA,hz,
      Complex.ofReal_zero] at hd
    exact hd rfl
  · intro p hp hz
    have hg:=h.good p hp
    rw [← zC7 hF,hz] at hg
    simp only [complexify,map_zero,dotProduct,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hg
    exact hg rfl
end SR.RM
namespace SR.JP.Perturbation.zau
open WE RM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public abbrev zbG:Compacts SM.Base:=zbv c.e (zad K) c.supportChart
public abbrev realMap:RM.RField 4:=(G ∘ pI.symm) ∘ c.e.symm
lemma zmd:zb6 c.realMap c.e.target:=zb6.ZGT c.smoothMap c.domain
public def operator:zah (F:=SM.Ambient 4) c.zbG→ₗ[ℝ]
    zah (F:=zae.zbg) c.zbG:=
  zkR c.openO c.openU P c.smoothP hG c.mapsG K c.supportU c.smoothPhase
    τ ε c.e c.smoothForward c.smoothInverse c.supportChart
public def zc1 (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=SM.Ambient 4) c.zbG:=
  zpZ δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) c.operator q b
public def zed (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Fin 4→ ℂ) K:=
  (zke pI K).symm
    ((zRY c.e c.smoothForward c.smoothInverse (zad K) c.supportChart).symm
      (c.zc1 δ q b))
lemma Zbq (δ:ℝ) (q:ℕ)
    (b d:zah (F:=ℝ) c.zbG):
    c.zed δ q (b - d)=c.zed δ q b - c.zed δ q d:=by
  simp only [zed,zc1,zUI,map_sub]
lemma zsz {δ:ℝ} (hδ:0≤ δ)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q m:ℕ) {A N:ℝ}
    (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (m + (q + 1) * (zat P + 1)) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (m + (q + 1) * (zat P + 1)) b≤ A):
    zal K s m (c.zed δ q b)≤
      ((m.factorial:ℝ) * c.J m ^ m * zi1 (zat P) c.C c.D q m N) * A * (δ * τ):=by
  have hz:=zJ2 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b hb
  unfold zed
  rw [zY5 _ _ hs]
  have hp:=zRZ c.e c.smoothForward (zad K) c.supportChart hs hs1
    (c.oneLEJ m) (c.coordinates m) (c.zc1 δ q b)
  apply hp.trans
  calc
    _≤ (m.factorial:ℝ) *
        (zi1 (zat P) c.C c.D q m N * A * (δ * τ)) * c.J m ^ m:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
        (pow_nonneg (zero_le_one.trans (c.oneLEJ m)) _)
    _=_:=by ring
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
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
end SR.RM
namespace SR.JP.Perturbation.zau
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
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE
public def zfo {n:ℕ} (P:Fin n→ Expression) (δ ε:ℝ)
    (G:Base→ Space) (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ t:ℝ):Base→ ℝ:=
  fun p=>δ⁻¹ ^ 2 * zeK P ε G φ H τ t p
lemma zMM {δ τ s ε E A D:ℝ} {r p:ℕ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτ1:τ≤ 1)
    (hε:0≤ ε) (hE:0≤ E) (hA:0≤ A) (hD:0≤ D) (hp:r≤ p):
    δ⁻¹ ^ 2 * (E * ε * (A * (δ * τ)) * (D * (δ * τ)) / τ ^ r)≤
      (τ / s + ε / τ ^ p) * E * A * D:=by
  have hfrac:ε / τ ^ r≤ ε / τ ^ p:=
    div_le_div_of_nonneg_left hε (pow_pos hτ p) (pow_le_pow_of_le_one hτ.le hτ1 hp)
  have hsmall:ε * τ ^ 2 / τ ^ r≤ τ / s + ε / τ ^ p:=by
    calc
      _=(ε / τ ^ r) * τ ^ 2:=by ring
      _≤ ε / τ ^ r:=mul_le_of_le_one_right (div_nonneg hε (pow_nonneg hτ.le _))
        (pow_le_one₀ hτ.le hτ1)
      _≤ ε / τ ^ p:=hfrac
      _≤ _:=le_add_of_nonneg_left (div_nonneg hτ.le hs.le)
  calc
    _=(ε * τ ^ 2 / τ ^ r) * (E * A * D):=by
      field_simp [hδ.ne']
    _≤ (τ / s + ε / τ ^ p) * (E * A * D):=
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg (mul_nonneg hE hA) hD)
    _=_:=by ring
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
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE RM
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet}
variable {F:RField 4} {V:Set SM.Base}
lemma Zsl
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B₀ F₀:ℝ) (hB₀:1≤ B₀) (hF₀:0≤ F₀)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V) {L:ℕ}
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (q:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (_hG:ContDiff ℝ ∞ G) (_hφ:ContDiff ℝ ∞ φ)
      (s:ℝ≥0) (δ τ ε:ℝ) (p:ℕ),
      0 < δ→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      loss P≤ p→ τ / s + ε / τ ^ p≤ 1→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B₀ (lowJet G)→
      (∀ v,WB U s (m + order P) F₀ (fun x=>fderiv ℝ φ x (cvV v)))→
      (∀ m,SM.zbX (fun x=>complexify (F x)) V s (m + 1) (B m))→
      ∀ (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
        zah (F:=Fin 3→ ℂ) (zad K)),
      (∀ m Z,zal (zad K) s m (R Z)≤
        ε / τ ^ p * D m * zal (zad K) s (m + L) Z)→
      WB V s (m + order P + (q + 1) * (L + 1)) N (zdb F)→
      ∀ (b c:zah (F:=ℝ) (zad K)) (d:ℝ),0≤ d→
      zal (zad K) s (m + order P + (q + 1) * (L + 1)) b≤ A→
      zal (zad K) s (m + order P + (q + 1) * (L + 1)) c≤ A→
      zal (zad K) s (m + order P + (q + 1) * (L + 1)) (b - c)≤ A * d→
      ∀ t∈ Set.Icc (0:ℝ) 1,
      let Zb:=zjP δ τ hF h K hKV R q b
      let Zc:=zjP δ τ hF h K hKV R q c
      WB U s m ((τ / s + ε / τ ^ p) * E)
        (zfo P δ ε G φ Zb τ t)∧
      WB U s m ((τ / s + ε / τ ^ p) * (2 * E) * d)
        (fun x=>zfo P δ ε G φ Zb τ t x -
          zfo P δ ε G φ Zc τ t x):=by
  obtain ⟨E₀,hE₀,he⟩:=zMI hU hO hQ hQO P hP m B₀ F₀ hB₀ hF₀
  let S:=zi1 L B D q (m + order P) N
  have hS:0≤ S:=zwi L B D hB q (m + order P) hN
  refine ⟨E₀ * (S * A) ^ 2,mul_nonneg hE₀ (sq_nonneg _),?_⟩
  intro G φ hG hφ s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hφb hc R hR hbN b c d hd hb hcb hbc t ht
  let Zb:=zjP δ τ hF h K hKV R q b
  let Zc:=zjP δ τ hF h K hKV R q c
  have hzb:zal K s (m + order P) Zb≤ S * A * (δ * τ):=
    zJK δ τ hF h K hKV hδ.le hτ hs hτs hs1 hε hsmall
      B D hB hD hc R hR q (m + order P) A N hA hN hbN b hb
  have hzc:zal K s (m + order P) Zc≤ S * A * (δ * τ):=
    zJK δ τ hF h K hKV hδ.le hτ hs hτs hs1 hε hsmall
      B D hB hD hc R hR q (m + order P) A N hA hN hbN c hcb
  have hzd:zal K s (m + order P) (Zb - Zc)≤ S * (A * d) * (δ * τ):=by
    have hh:=zJK δ τ hF h K hKV hδ.le hτ hs hτs hs1 hε hsmall
      B D hB hD hc R hR q (m + order P) (A * d) N (mul_nonneg hA hd) hN hbN (b - c) hbc
    rw [Zru] at hh
    exact hh
  have hh:=he G φ hG hφ K Zb Zc s δ τ ε (S * A) (S * (A * d)) p
    hδ hτ hs hτs hs1 hε hε1 (mul_nonneg hS hA) (mul_nonneg hS (mul_nonneg hA hd))
    hp hGQ hGb hφb hzb hzc hzd t ht
  dsimp only
  constructor
  · convert hh.1 using 1
    ring
  · convert hh.2 using 1
    ring
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
public def zoX (n L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ):ℝ:=
  let A:=zmN n L B D q (m + 1)
  (n:ℝ) * 2 ^ m * ((1 + 2 * A) * (2 + 2 * A) + (1 + 2 * A))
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
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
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
end SR.SM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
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
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE RM
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet}
variable {F:RField 4} {V:Set SM.Base}
public def zjL (P:Fin n→ Expression) (δ τ ε:ℝ) (G:Base→ Space)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)) (v w:SM.Base) (x:Base):ℝ:=
  zh4 δ τ hF h (zad K) hKV R q b v w (pI x) +
    zfo P δ ε G zqb (zjP δ τ hF h K hKV R q b) τ 0 x
lemma zMG (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)) (v w:SM.Base):
    ContDiff ℝ ∞ (zh4 δ τ hF h (zad K) hKV R q b v w):=
  (SM.zni τ
    (SM.zfL τ (zfV hF) (h.zet hF) (zad K) hKV R q)
    (zfP δ τ hF h (zad K) hKV b)
    (zfP δ τ hF h (zad K) hKV b) v w).const_smul (δ⁻¹ ^ 2)
lemma Zn5
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B₀:ℝ) (hB₀:1≤ B₀)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (hKV:(zad K:Set SM.Base) ⊆ V) {L:ℕ}
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (q:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (_hG:ContDiff ℝ ∞ G)
      (s:ℝ≥0) (δ τ ε:ℝ) (p:ℕ),
      0 < δ→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      loss P≤ p→ τ / s + ε / τ ^ p≤ 1→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B₀ (lowJet G)→
      (∀ m,SM.zbX (fun x=>complexify (F x)) V s (m + 1) (B m))→
      ∀ (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
        zah (F:=Fin 3→ ℂ) (zad K)),
      (∀ m Z,zal (zad K) s m (R Z)≤
        ε / τ ^ p * D m * zal (zad K) s (m + L) Z)→
      WB V s (m + order P + 1 + (q + 1) * (L + 1)) N (zdb F)→
      ∀ (b c:zah (F:=ℝ) (zad K)) (d:ℝ),0≤ d→
      zal (zad K) s (m + order P + 1 + (q + 1) * (L + 1)) b≤ A→
      zal (zad K) s (m + order P + 1 + (q + 1) * (L + 1)) c≤ A→
      zal (zad K) s (m + order P + 1 + (q + 1) * (L + 1)) (b - c)≤ A * d→
      ∀ v w:SM.Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ p) * E)
        (zjL P δ τ ε G hF h K hKV R q b v w)∧
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ p) * (2 * E) * d)
        (fun x=>zjL P δ τ ε G hF h K hKV R q b v w x -
          zjL P δ τ ε G hF h K hKV R q c v w x):=by
  obtain ⟨Ep,hEp,hpoly⟩:=Zsl hU hO hQ hQO P hP m B₀ 1 hB₀ zero_le_one
    hF h K hKV B D hB hD q A N hA hN
  let M:=zl5 L B D q m N
  have hM:0≤ M:=zAs L B D hB q m N
  refine ⟨M * A ^ 2 + Ep,add_nonneg (mul_nonneg hM (sq_nonneg A)) hEp,?_⟩
  intro G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hc R hR hbN b c d hd hb hcb hbc v w hv hw
  have hmOrder:m + 1 + (q + 1) * (L + 1)≤ m + order P + 1 + (q + 1) * (L + 1):=by omega
  have hpOrder:m + order P + (q + 1) * (L + 1)≤ m + order P + 1 + (q + 1) * (L + 1):=by omega
  have hbm:=(zfq s hmOrder b).trans hb
  have hcm:=(zfq s hmOrder c).trans hcb
  have hdm:=(zfq s hmOrder (b - c)).trans hbc
  have hnm:=hbN.zaH hmOrder
  have hmv:=Za5 δ τ hF h (zad K) hKV hδ hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q m A N hA hN hnm b hbm v w hv hw
  have hmd:=Za6 δ τ hF h (zad K) hKV hδ hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR q m A N hA hN hnm b c (A * d) (mul_nonneg hA hd) hbm hcm hdm v w hv hw
  have hsmb:=zMG δ τ hF h K hKV R q b v w
  have hsmc:=zMG δ τ hF h K hKV R q c v w
  have hmvc:=zeF pI hsmb hmv
  have hmdc:=zeF pI (hsmb.sub hsmc) hmd
  have hh:=hpoly G zqb hG zmM s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall
    hGQ hGb (zXm U s (m + order P)) hc R hR (hbN.zaH hpOrder)
    b c d hd ((zfq s hpOrder b).trans hb)
    ((zfq s hpOrder c).trans hcb)
    ((zfq s hpOrder (b - c)).trans hbc) 0 (by simp)
  let Zb:=zjP δ τ hF h K hKV R q b
  let Zc:=zjP δ τ hF h K hKV R q c
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hpv:=zMK hU zmM K hKU Zb δ ε τ 0
    (mul_nonneg hη hEp) hh.1
  have hpd:=zMJ hU zmM K hKU Zb Zc δ ε τ 0
    (by positivity) hh.2
  have hpmb:=zFd hU hO hP hG zmM
    (fun _ hx=>hQO (hGQ hx)) K hKU Zb δ ε τ 0
  have hpmc:=zFd hU hO hP hG zmM
    (fun _ hx=>hQO (hGQ hx)) K hKU Zc δ ε τ 0
  constructor
  · have hh:=hmvc.add isOpen_univ.uniqueDiffOn hs.le
      (hsmb.comp pI.contDiff).contDiffOn hpmb.contDiffOn hpv
    change SR.WE.WB Set.univ s m _ (zjL P δ τ ε G hF h K hKV R q b v w) at hh
    convert hh using 1
    dsimp only [M]
    ring
  · have hh:=hmdc.add isOpen_univ.uniqueDiffOn hs.le
      ((hsmb.sub hsmc).comp pI.contDiff).contDiffOn (hpmb.sub hpmc).contDiffOn hpd
    have he:=hh.congr (fun x _=>show
        zjL P δ τ ε G hF h K hKV R q b v w x -
          zjL P δ τ ε G hF h K hKV R q c v w x=_ by
      dsimp only [zjL,Function.comp_apply,Pi.sub_apply]
      ring)
    convert he using 1
    dsimp only [M]
    ring
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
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
end SR.SM
namespace SR.JP.Perturbation
open WE RM
variable {n:ℕ} {F:RField 4} {V:Set SM.Base}
lemma XdB (P:Fin n→ Expression) (δ τ ε:ℝ) (G:Base→ Space)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)) (v w:SM.Base):
    tsupport (zjL P δ τ ε G hF h K hKV R q b v w) ⊆ K:=by
  apply closure_minimal _ K.isCompact.isClosed
  intro x hx
  by_contra hn
  have he:pI x ∉ (zad K:Set SM.Base):=by
    rintro ⟨y,hy,hey⟩
    exact hn (pI.injective hey ▸ hy)
  have hm:zh4 δ τ hF h (zad K) hKV R q b v w
      (pI x)=0:=by
    dsimp only [zh4]
    rw [SM.Zfx τ (zad K) _ _ _ v w _ he,mul_zero]
  let Z:=zjP δ τ hF h K hKV R q b
  have hZ:x ∉ tsupport Z:=fun hz=>hn (Z.tsupport_subset hz)
  have hp:zfo P δ ε G zqb Z τ 0 x=0:=
    image_eq_zero_of_notMem_tsupport (fun hz=>hZ
      (zAt P δ ε G zmM Z.contDiff τ 0 hz))
  exact hx (by change _ + _=0; rw [hm,hp,zero_add])
lemma Zn6 {P:Fin n→ Expression} {U:Set Base} {O:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hP: ∀ l,(P l).zam O)
    (δ τ ε:ℝ) {G:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hGQ:Set.MapsTo (lowJet G) U O)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)) (v w:SM.Base):
    ContDiff ℝ ∞ (zjL P δ τ ε G hF h K hKV R q b v w):=
  ((zMG δ τ hF h K hKV R q b v w).comp pI.contDiff).add
    (zFd hU hO hP hG zmM hGQ K hKU
      (zjP δ τ hF h K hKV R q b) δ ε τ 0)
lemma XdC (P:Fin n→ Expression) (δ τ ε:ℝ)
    (hδ:δ≠ 0) (hτ:τ≠ 0) (G:Base→ Space)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)) (v w:SM.Base)
    (x:Base) (hx:pI x∈ V):
    let Z:=zpZ δ τ hF h (zad K) hKV R q b
    let H:=zjP δ τ hF h K hKV R q b
    zav.zca (SM.zcv τ Z v (pI x))
        (SM.zcv τ Z w (pI x)) +
      zeK P ε G zqb H τ 0 x=
        δ ^ 2 * (b (pI x) ^ 2 * v.1 * w.1 +
          zjL P δ τ ε G hF h K hKV R q b v w x):=by
  dsimp only
  rw [show zpZ δ τ hF h (zad K) hKV R q b=
      SM.zfL τ (zfV hF) (h.zet hF) (zad K) hKV R q
        (zfP δ τ hF h (zad K) hKV b) from rfl,
    ZbU δ τ hδ hτ hF h (zad K) hKV R q b v w _ hx]
  dsimp only [zjL,zfo]
  field_simp [hδ]
  ring
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
open SM JP
lemma ZGv {F:RField 4} {U:Set SM.Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts SM.Base)
    (hKU:(K:Set SM.Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (δ τ:ℝ) (q:ℕ) (b:zah (F:=ℝ) K) (v w:SM.Base):
    ContDiff ℝ ∞ (zh4 δ τ hF h K hKU R q b v w):=
  (zni τ (zfL τ (zfV hF) (h.zet hF) K hKU R q)
    (zfP δ τ hF h K hKU b) (zfP δ τ hF h K hKU b) v w).const_smul (δ⁻¹ ^ 2)
end SR.RM
namespace SR.JP.Perturbation.zau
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
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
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
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
open WE RM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
lemma ZKj {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ c.O)
    (k:Fin 3) (q m:ℕ) (B F A N:ℝ) (hB:1≤ B) (hF:0≤ F)
    (hA:0≤ A) (hN:0≤ N)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hε1:ε≤ 1) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (hGQ:Set.MapsTo (lowJet G) c.U Q)
    (hGb:WB c.U s (m + order (P k)) B (lowJet G))
    (hφb: ∀ v,WB c.U s (m + order (P k)) F
      (fun x=>fderiv ℝ φ x (cvV v)))
    (hn:WB c.e.target s
      (m + order (P k) + (q + 1) * (zat P + 1)) N (zdb c.realMap)):
    ∃ E:ℝ,0≤ E∧ ∀ δ:ℝ,0 < δ→
      ∀ (b d:zah (F:=ℝ) c.zbG) (z:ℝ),0≤ z→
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
  obtain ⟨E₀,hE₀,he⟩:=zMI c.openU c.openO hQ hQO
    (P k) (c.smoothP k) m B F hB hF
  let r:=m + order (P k)
  let S:=(r.factorial:ℝ) * c.J r ^ r * zi1 (zat P) c.C c.D q r N
  have hS:0≤ S:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (zero_le_one.trans (c.oneLEJ r)) _))
    (zwi (zat P) c.C c.D c.nonnegC q r hN)
  refine ⟨E₀ * (S * A) ^ 2,mul_nonneg hE₀ (sq_nonneg _),?_⟩
  intro δ hδ b d z hz hb hd hbd
  have hzb:=c.zsz hδ.le hτ hs hτs hs1 hε hsmall q r hA hN hn b hb
  have hzd:=c.zsz hδ.le hτ hs hτs hs1 hε hsmall q r hA hN hn d hd
  have hdiff:=c.zsz hδ.le hτ hs hτs hs1 hε hsmall q r
    (mul_nonneg hA hz) hN hn (b - d) hbd
  rw [c.Zbq] at hdiff
  have hp:loss (P k)≤ zaK P:=
    Finset.le_sup (f:=fun i=>loss (P i)) (Finset.mem_univ k)
  have hh:=he G φ hG c.smoothPhase K (c.zed δ q b) (c.zed δ q d)
    s δ τ ε (S * A) (S * (A * z)) (zaK P) hδ hτ hs hτs hs1 hε hε1
    (mul_nonneg hS hA) (mul_nonneg hS (mul_nonneg hA hz)) hp hGQ hGb hφb hzb hzd hdiff 0 (by simp)
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  constructor
  · convert zMK c.openU c.smoothPhase K c.supportU
      (c.zed δ q b) δ ε τ 0 (by positivity) hh.1 using 1
    ring
  · have hdif:=zMJ c.openU c.smoothPhase K c.supportU
      (c.zed δ q b) (c.zed δ q d) δ ε τ 0 (by positivity) hh.2
    convert hdif using 1
    ring
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE
lemma XBh {ι:Type*} {φ:ι→ Base→ ℝ}
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (l:RM.zb4 ι):
    ContDiff ℝ ∞ (zxr φ l):=by
  rcases l with i | ⟨i,j,b⟩
  · exact (contDiff_const (c:=(2:ℝ))).mul (hφ i)
  · cases b
    · exact (hφ i).add (hφ j)
    · exact (hφ i).sub (hφ j)
lemma zF7 {n:ℕ} {ι:Type*}
    {P:Fin n→ Expression} {U:Set Base} {O:Set LowJet}
    (hO:IsOpen O) (hP: ∀ j,(P j).zam O) {G:Base→ Space}
    {φ:ι→ Base→ ℝ} {H:ι→ Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (hH: ∀ i,ContDiff ℝ ∞ (H i)) (hQ:Set.MapsTo (lowJet G) U O)
    (ε τ t:ℝ) (l:RM.zb4 ι):
    ContDiffOn ℝ ∞ (zmc P ε G φ H τ t l) U:=by
  rcases l with i | ⟨i,j,b⟩
  · exact zGa hO hP hG (hφ i) (hφ i) (hH i) (hH i) hQ ε τ t
  · cases b
    · exact zGa hO hP hG (hφ i) (hφ j) (hH i) (hH j) hQ ε τ t
    · exact zGa hO hP hG (hφ i) (hφ j).neg
        (hH i) (zsZ (hH j)) hQ ε τ t
public def zA8 {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    (l:RM.zb4 ι):Base→ Fin 3→ ℂ:=
  fun x k=>zmc (P k) ε G φ H τ t l x
lemma ZdE {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    {S:ι→ Set Base} (hS: ∀ i,IsClosed (S i)) (hH: ∀ i,tsupport (H i) ⊆ S i)
    (l:RM.zb4 ι):
    tsupport (zA8 P ε G φ H τ t l) ⊆ zA7 S l:=by
  have hclosed:IsClosed (zA7 S l):=by
    rcases l with i | ⟨i,j,b⟩
    · exact hS i
    · exact (hS i).inter (hS j)
  apply closure_minimal _ hclosed
  intro x hx
  by_contra hn
  apply hx
  funext k
  change zmc (P k) ε G φ H τ t l x=0
  exact image_eq_zero_of_notMem_tsupport (fun hp=>hn
    (ZMx (P k) ε G φ H τ t hH l hp))
public def ZJQ {n:ℕ} {ι:Type*}
    {P:Fin 3→ Fin n→ Expression} {U:Set Base} {O:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hP: ∀ k j,(P k j).zam O)
    {G:Base→ Space} {φ:ι→ Base→ ℝ} {H:ι→ Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (hH: ∀ i,ContDiff ℝ ∞ (H i)) (hQ:Set.MapsTo (lowJet G) U O)
    {S:ι→ Set Base} (hS: ∀ i,IsClosed (S i)) (hHS: ∀ i,tsupport (H i) ⊆ S i)
    (l:RM.zb4 ι) (C:Compacts Base) (hCU:(C:Set Base) ⊆ U)
    (hSC:zA7 S l ⊆ C) (ε τ t:ℝ):
    zah (F:=Fin 3→ ℂ) C:=
  let ht:=(ZdE P ε G φ H τ t hS hHS l).trans hSC
  ContDiffMapSupportedIn.of_support_subset
    (zoM hU (ht.trans hCU)
      (contDiffOn_pi.mpr fun k=>zF7 hO (hP k) hG hφ hH hQ ε τ t l))
    (subset_closure.trans ht)
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
public def zhe {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ):
    SM.Base→ zae.Tensor:=
  RM.zfC τ (fun i=>zaB (φ i))
    (fun i=>zcM (H i)) + znK P ε G φ H τ t
public def zry {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    (l:RM.zb4 ι):SM.Tensor:=
  RM.zeD τ (fun i=>zaB (φ i))
    (fun i=>zcM (H i)) l + zoQ P ε G φ H τ t l
lemma zVT (τ:ℝ) (φ:SM.Base→ ℝ) (A B:SM.Tensor):
    zav.displacement τ φ (A + B)=
      zav.displacement τ φ A + zav.displacement τ φ B:=by
  funext p i
  simp only [zav.displacement,zav.zcV,zav.realPart,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Complex.add_re]
lemma zI4 {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i)) (τ t:ℝ):
    let X:=zav.zew τ (fun i=>zaB (φ i))
      (fun i=>zcM (H i))
    RM.za7 X + zc5 P ε G X t=
      zhe P ε G φ H τ t +
        fun p=> ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun i=>zaB (φ i)) l)
            (zry P ε G φ H τ t l) p:=by
  dsimp only
  have hp:=zUG P ε G φ H hφ hH τ t
  dsimp only at hp
  rw [hp]
  funext p
  have hm:=RM.zN6
    (fun i=>((hφ i).comp pI.symm.contDiff).differentiable (by simp) p)
    (fun i=>((hH i).comp pI.symm.contDiff).differentiable (by simp) p) τ
  change RM.za7 _ p + _=_
  rw [hm,RM.zAo]
  simp only [zhe,zry,zVT,
    Pi.add_apply,Finset.sum_add_distrib]
  abel
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open zae
public def zsK {ι:Type*} (K:ι→ Compacts Base):
    RM.zb4 ι→ Compacts Base
  | .inl i=>K i
  | .inr ⟨i,j,_⟩=>K i ⊓ K j
lemma ZMn {ι:Type*} (K:ι→ Compacts Base)
    (l:RM.zb4 ι):
    (zsK K l:Set Base)=zA7 (fun i=>(K i:Set Base)) l:=by
  rcases l with i | ⟨i,j,b⟩ <;> rfl
lemma ZFs {ι:Type*} (K:ι→ Compacts Base)
    (l:RM.zb4 ι):
    (zad (zsK K l):Set SM.Base)=
      RM.zpi (fun i=>(zad (K i):Set SM.Base)) l:=by
  rcases l with i | ⟨i,j,b⟩
  · rfl
  · exact Set.image_inter pI.injective
lemma zUi {K:Compacts Base}
    (H:zah (F:=Fin 4→ ℂ) K):
    tsupport (zcM H) ⊆ (zad K:Set SM.Base):=
  (zuV pI K H).tsupport_subset
public def Zaf {ι:Type*} {K:ι→ Compacts Base}
    (φ:ι→ Base→ ℝ) (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (H: ∀ i,zah (F:=Fin 4→ ℂ) (K i)) (τ:ℝ)
    (l:RM.zb4 ι):
    zah (F:=zbg) (zad (zsK K l)):=by
  have ht:=RM.zF3 τ (fun i=>zaB (φ i))
    (fun i=>zcM (H i)) (fun i=>zUi (H i)) l
  rw [← ZFs] at ht
  exact ContDiffMapSupportedIn.of_support_subset
    (RM.zqH
      (fun i=>(hφ i).comp pI.symm.contDiff)
      (fun i=>(H i).contDiff.comp pI.symm.contDiff) τ l)
    (subset_closure.trans ht)
lemma Xsa {ι:Type*} {K:ι→ Compacts Base}
    (φ:ι→ Base→ ℝ) (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (H: ∀ i,zah (F:=Fin 4→ ℂ) (K i)) (τ:ℝ)
    (l:RM.zb4 ι) (x:SM.Base):
    Zaf φ hφ H τ l x=
      RM.zeD τ (fun i=>zaB (φ i))
        (fun i=>zcM (H i)) l x:=rfl
public def Zn3 {n:ℕ} {ι:Type*} {K:ι→ Compacts Base}
    {U:Set Base} {O:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (φ:ι→ Base→ ℝ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (H: ∀ i,zah (F:=Fin 4→ ℂ) (K i))
    (hQ:Set.MapsTo (lowJet G) U O) (l:RM.zb4 ι)
    (hKU:(zsK K l:Set Base) ⊆ U) (ε τ t:ℝ):
    zah (F:=zbg) (zad (zsK K l)):=
  Zaf φ hφ H τ l + zuV pI (zsK K l)
    (ZJQ hU hO hP hG hφ (fun i=>(H i).contDiff) hQ
      (fun i=>(K i).isCompact.isClosed) (fun i=>(H i).tsupport_subset)
      l (zsK K l) hKU (ZMn K l).symm.subset ε τ t)
lemma Xdz {n:ℕ} {ι:Type*} {K:ι→ Compacts Base}
    {U:Set Base} {O:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (φ:ι→ Base→ ℝ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (H: ∀ i,zah (F:=Fin 4→ ℂ) (K i))
    (hQ:Set.MapsTo (lowJet G) U O) (l:RM.zb4 ι)
    (hKU:(zsK K l:Set Base) ⊆ U) (ε τ t:ℝ) (x:SM.Base):
    Zn3 hU hO P hP hG φ hφ H hQ l hKU ε τ t x=
      zry P ε G φ (fun i=>H i) τ t l x:=rfl
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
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
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation.zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
lemma Zn7 {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ c.O)
    (q m:ℕ) (B F A N:ℝ) (hB:1≤ B) (hF:0≤ F) (hA:0≤ A) (hN:0≤ N)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hε1:ε≤ 1) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (hGQ:Set.MapsTo (lowJet G) c.U Q)
    (hGb:WB c.U s (m + zat P) B (lowJet G))
    (hφb: ∀ v,WB c.U s (m + zat P) F
      (fun x=>fderiv ℝ φ x (cvV v)))
    (hn:WB c.e.target s
      (m + zat P + 1 + (q + 1) * (zat P + 1)) N (zdb c.realMap)):
    ∃ E:ℝ,0≤ E∧ ∀ δ:ℝ,0 < δ→
      ∀ (b d:zah (F:=ℝ) c.zbG) (z:ℝ),0≤ z→
      zal c.zbG s
        (m + zat P + 1 + (q + 1) * (zat P + 1)) b≤ A→
      zal c.zbG s
        (m + zat P + 1 + (q + 1) * (zat P + 1)) d≤ A→
      zal c.zbG s
        (m + zat P + 1 + (q + 1) * (zat P + 1)) (b - d)≤ A * z→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ zaK P) * E) (c.zh0 δ q b)∧
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ zaK P) * (2 * E) * z)
        (fun x=>c.zh0 δ q b x - c.zh0 δ q d x):=by
  have ho (k:Fin 3):order (P k)≤ zat P:=
    Finset.le_sup (f:=fun i=>order (P i)) (Finset.mem_univ k)
  have hi (k:Fin 3):m + order (P k) + (q + 1) * (zat P + 1)≤
      m + zat P + 1 + (q + 1) * (zat P + 1):=by have:=ho k; omega
  have hm:m + 1 + (q + 1) * (zat P + 1)≤
      m + zat P + 1 + (q + 1) * (zat P + 1):=by omega
  have hex (k:Fin 3):=c.ZKj hQ hQO k q m B F A N hB hF hA hN
    hτ hs hτs hs1 hε hε1 hsmall hGQ (hGb.zaH (Nat.add_le_add_left (ho k) m))
    (fun v=>(hφb v).zaH (Nat.add_le_add_left (ho k) m)) (hn.zaH (hi k))
  choose E hE he using hex
  let T:=zd6 m (c.J m) (c.J (m + 1))
  let M:=zl5 (zat P) c.C c.D q m N
  have hT:0≤ T:=zjc m (zero_le_one.trans (c.oneLEJ m))
    (zero_le_one.trans (c.oneLEJ (m + 1)))
  have hM:0≤ M:=zAs (zat P) c.C c.D c.nonnegC q m N
  have hsum:0≤ ∑ k,E k:=Finset.sum_nonneg (fun k _=>hE k)
  refine ⟨T * M * A ^ 2 + ∑ k,E k,by positivity,?_⟩
  intro δ hδ b d z hz hb hd hbd
  let η:=τ / s + ε / τ ^ zaK P
  have hη:0≤ η:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hp (k:Fin 3):=he k δ hδ b d z hz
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
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.RM
open SM WE zdV
open JP (zah zal zdl
  zdL)
lemma ZId (ψ u:Base→ ℝ):
    tsupport (zb0 ψ u) ⊆ tsupport ψ:=by
  apply closure_mono
  intro p hp
  by_contra hn
  have hψ:ψ p=0:=by simpa only [Function.mem_support,not_not] using hn
  exact hp (by simp only [zb0,hψ,zero_mul])
public def znp {U:Set Base} (hU:IsOpen U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (ψ:zah (F:=ℝ) K)
    (u:Base→ ℝ) (hu:ContDiffOn ℝ ∞ u U) (hpos: ∀ p∈ U,0 < u p):
    zah (F:=ℝ) K:=
  let hs:=(ZId ψ u).trans ψ.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (zoM hU (hs.trans hKU)
      (zy3 ψ.contDiff.contDiffOn hu hpos))
    (subset_closure.trans hs)
lemma ZS0 {U:Set Base} (hU:IsOpen U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {r R C P:ℝ}
    (hr:0 < r) (hC:1≤ C) (hP:0≤ P) (m:ℕ):
    ∃ A:ℝ,1≤ A∧ ∀ (s:ℝ≥0) (ψ:zah (F:=ℝ) K)
      (u v:Base→ ℝ) (hu:ContDiffOn ℝ ∞ u U) (hv:ContDiffOn ℝ ∞ v U)
      (hru:Set.MapsTo u U (Set.Icc r R)) (hrv:Set.MapsTo v U (Set.Icc r R)) (D:ℝ),
      0 < (s:ℝ)→ 0≤ D→ zal K s m ψ≤ P→
      WB U s m C u→ WB U s m C v→
      WB U s m D (fun p=>u p - v p)→
      let bu:=znp hU K hKU ψ u hu (fun _ hp=>hr.trans_le (hru hp).1)
      let bv:=znp hU K hKU ψ v hv (fun _ hp=>hr.trans_le (hrv hp).1)
      zal K s m bu≤ A∧zal K s m bv≤ A∧
        zal K s m (bu - bv)≤ A * D:=by
  obtain ⟨A,hA,ha⟩:=zC1 (R:=R) hU.uniqueDiffOn hr hC hP m
  refine ⟨A,hA,?_⟩
  intro s ψ u v hu hv hru hrv D hs hD hψ hbu hbv hd
  have hψ':=((zdl s m ψ).mono_const hψ).zcr hU
  obtain ⟨haU,haV,haD⟩:=ha s D ψ u v hs hD ψ.contDiff.contDiffOn hu hv hru hrv hψ' hbu hbv hd
  let bu:=znp hU K hKU ψ u hu (fun _ hp=>hr.trans_le (hru hp).1)
  let bv:=znp hU K hKU ψ v hv (fun _ hp=>hr.trans_le (hrv hp).1)
  have hA0:0≤ A:=zero_le_one.trans hA
  refine ⟨?_,?_,?_⟩
  · exact zdL hs hA0 bu
      (haU.zeO hU (bu.tsupport_subset.trans hKU) hA0)
  · exact zdL hs hA0 bv
      (haV.zeO hU (bv.tsupport_subset.trans hKU) hA0)
  · have hd':WB U s m (A * D) (bu - bv):=haD
    exact zdL hs (mul_nonneg hA0 hD) (bu - bv)
      (hd'.zeO hU ((bu - bv).tsupport_subset.trans hKU) (mul_nonneg hA0 hD))
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE RM
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet}
variable {F:RField 4} {V:Set SM.Base}
lemma Zn4
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B₀:ℝ) (hB₀:1≤ B₀)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (hKV:(zad K:Set SM.Base) ⊆ V) {L:ℕ}
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (q:ℕ) {r R₀ C P₀ N:ℝ} (hr:0 < r) (hC:1≤ C) (hP₀:0≤ P₀) (hN:0≤ N):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (_hG:ContDiff ℝ ∞ G)
      (s:ℝ≥0) (δ τ ε:ℝ) (p:ℕ),
      0 < δ→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      loss P≤ p→ τ / s + ε / τ ^ p≤ 1→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B₀ (lowJet G)→
      (∀ m,SM.zbX (fun x=>complexify (F x)) V s (m + 1) (B m))→
      ∀ (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
        zah (F:=Fin 3→ ℂ) (zad K)),
      (∀ m Z,zal (zad K) s m (R Z)≤
        ε / τ ^ p * D m * zal (zad K) s (m + L) Z)→
      WB V s (m + order P + 1 + (q + 1) * (L + 1)) N (zdb F)→
      ∀ (ψ:zah (F:=ℝ) (zad K))
        (u v:SM.Base→ ℝ) (hu:ContDiffOn ℝ ∞ u V) (hv:ContDiffOn ℝ ∞ v V)
        (hru:Set.MapsTo u V (Set.Icc r R₀)) (hrv:Set.MapsTo v V (Set.Icc r R₀))
        (d:ℝ),0≤ d→
      zal (zad K) s (m + order P + 1 + (q + 1) * (L + 1)) ψ≤ P₀→
      WB V s (m + order P + 1 + (q + 1) * (L + 1)) C u→
      WB V s (m + order P + 1 + (q + 1) * (L + 1)) C v→
      WB V s (m + order P + 1 + (q + 1) * (L + 1)) d (fun x=>u x - v x)→
      let b:=znp h.isOpen (zad K) hKV ψ u hu (fun _ hx=>hr.trans_le (hru hx).1)
      let c:=znp h.isOpen (zad K) hKV ψ v hv (fun _ hx=>hr.trans_le (hrv hx).1)
      ∀ v w:SM.Base,‖v‖ ≤ 1→ ‖w‖ ≤ 1→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ p) * E)
        (zjL P δ τ ε G hF h K hKV R q b v w)∧
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ p) * (2 * E) * d)
        (fun x=>zjL P δ τ ε G hF h K hKV R q b v w x -
          zjL P δ τ ε G hF h K hKV R q c v w x):=by
  obtain ⟨A,hA,ha⟩:=ZS0 h.isOpen (zad K) hKV
    (R:=R₀) hr hC hP₀ (m + order P + 1 + (q + 1) * (L + 1))
  obtain ⟨E,hE,he⟩:=Zn5 hU hO hQ hQO P hP m B₀ hB₀
    hF h K hKU hKV B D hB hD q A N (zero_le_one.trans hA) hN
  refine ⟨E,hE,?_⟩
  intro G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hc R hR hbN
    ψ u v hu hv hru hrv d hd hψ hbu hbv hdu
  obtain ⟨hbu',hbv',hdu'⟩:=ha s ψ u v hu hv hru hrv d hs hd hψ hbu hbv hdu
  dsimp only
  exact he G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hc R hR hbN
    _ _ d hd hbu' hbv' hdu'
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open WE RM
open zae (zbV zbW zr2 zsT)
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet}
variable {F:RField 4} {V:Set SM.Base}
public def zI3 (P:Fin 3→ Fin n→ Expression) (δ τ ε:ℝ) (G:Base→ Space)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)) (x:Base):Fin 3→ ℝ:=
  fun i=>zjL (P i) δ τ ε G hF h K hKV R q b (zbV i) (zbW i) x
lemma XdA
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ i l,(P i l).zam O)
    (m:ℕ) (B₀:ℝ) (hB₀:1≤ B₀)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (hKV:(zad K:Set SM.Base) ⊆ V) {L:ℕ}
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (q:ℕ) {r R₀ C P₀ N:ℝ} (hr:0 < r) (hC:1≤ C) (hP₀:0≤ P₀) (hN:0≤ N):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (_hG:ContDiff ℝ ∞ G)
      (s:ℝ≥0) (δ τ ε:ℝ) (p:ℕ),
      0 < δ→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      zaK P≤ p→ τ / s + ε / τ ^ p≤ 1→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + zat P) B₀ (lowJet G)→
      (∀ m,SM.zbX (fun x=>complexify (F x)) V s (m + 1) (B m))→
      ∀ (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
        zah (F:=Fin 3→ ℂ) (zad K)),
      (∀ m Z,zal (zad K) s m (R Z)≤
        ε / τ ^ p * D m * zal (zad K) s (m + L) Z)→
      WB V s (m + zat P + 1 + (q + 1) * (L + 1)) N (zdb F)→
      ∀ (ψ:zah (F:=ℝ) (zad K))
        (u v:SM.Base→ ℝ) (hu:ContDiffOn ℝ ∞ u V) (hv:ContDiffOn ℝ ∞ v V)
        (hru:Set.MapsTo u V (Set.Icc r R₀)) (hrv:Set.MapsTo v V (Set.Icc r R₀))
        (d:ℝ),0≤ d→
      zal (zad K) s (m + zat P + 1 + (q + 1) * (L + 1)) ψ≤ P₀→
      WB V s (m + zat P + 1 + (q + 1) * (L + 1)) C u→
      WB V s (m + zat P + 1 + (q + 1) * (L + 1)) C v→
      WB V s (m + zat P + 1 + (q + 1) * (L + 1)) d (fun x=>u x - v x)→
      let b:=znp h.isOpen (zad K) hKV ψ u hu (fun _ hx=>hr.trans_le (hru hx).1)
      let c:=znp h.isOpen (zad K) hKV ψ v hv (fun _ hx=>hr.trans_le (hrv hx).1)
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ p) * E)
        (zI3 P δ τ ε G hF h K hKV R q b)∧
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ p) * (2 * E) * d)
        (fun x=>zI3 P δ τ ε G hF h K hKV R q b x -
          zI3 P δ τ ε G hF h K hKV R q c x):=by
  classical
  have hex (i:Fin 3):=Zn4 (L:=L) hU hO hQ hQO (P i) (hP i) m B₀ hB₀
    hF h K hKU hKV B D hB hD q (R₀:=R₀) hr hC hP₀ hN
  choose E hE he using hex
  refine ⟨∑ i,E i,Finset.sum_nonneg (fun i _=>hE i),?_⟩
  intro G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 hp hsmall hGQ hGb hc R hR hbN
    ψ u v hu hv hru hrv d hd hψ hbu hbv hdu
  let b:=znp h.isOpen (zad K) hKV ψ u hu (fun _ hx=>hr.trans_le (hru hx).1)
  let c:=znp h.isOpen (zad K) hKV ψ v hv (fun _ hx=>hr.trans_le (hrv hx).1)
  have ho (i:Fin 3):order (P i)≤ zat P:=
    Finset.le_sup (f:=fun j=>order (P j)) (Finset.mem_univ i)
  have hl (i:Fin 3):loss (P i)≤ zaK P:=
    Finset.le_sup (f:=fun j=>loss (P j)) (Finset.mem_univ i)
  have hi (i:Fin 3):m + order (P i) + 1 + (q + 1) * (L + 1)≤
      m + zat P + 1 + (q + 1) * (L + 1):=by have:=ho i; omega
  have hb (i:Fin 3):=he i G hG s δ τ ε p hδ hτ hs hτs hs1 hε hε1 ((hl i).trans hp)
    hsmall hGQ (hGb.zaH (Nat.add_le_add_left (ho i) m)) hc R hR
    (hbN.zaH (hi i)) ψ u v hu hv hru hrv d hd
    ((zfq s (hi i) ψ).trans hψ)
    (hbu.zaH (hi i)) (hbv.zaH (hi i)) (hdu.zaH (hi i))
    (zbV i) (zbW i) (zr2 i) (zsT i)
  have hEsum:0≤ ∑ i,E i:=Finset.sum_nonneg (fun i _=>hE i)
  have hsum (i:Fin 3):E i≤ ∑ j,E j:=
    Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ i)
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hsm (a:zah (F:=ℝ) (zad K)) (i:Fin 3):
      ContDiff ℝ ∞ (zjL (P i) δ τ ε G hF h K hKV R q a (zbV i) (zbW i)):=
    Zn6 hU hO (hP i) δ τ ε hG (fun _ hx=>hQO (hGQ hx))
      hF h K hKU hKV R q a (zbV i) (zbW i)
  dsimp only
  constructor
  · apply WB.pi isOpen_univ.uniqueDiffOn hs (by positivity)
    · intro i
      exact (hsm b i).contDiffOn
    · intro i
      exact (hb i).1.mono_const (mul_le_mul_of_nonneg_left (hsum i) hη)
  · apply WB.pi isOpen_univ.uniqueDiffOn hs (by positivity)
    · intro i
      exact ((hsm b i).sub (hsm c i)).contDiffOn
    · intro i
      apply (hb i).2.mono_const
      gcongr
      exact hsum i
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.zae
open SM RM zdV WE zbx
open JP (zah zal zdL)
variable {U V:Set Base} {s r ρ R₀:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {K:Compacts JP.Base}
  {ψ:zah (F:=ℝ) (JP.Perturbation.zad K)}
  {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
public def zqW (h:zdu U V s r ρ R₀ reference F ψ Q χ e)
    (hρ:0 < ρ) (hKV:(JP.Perturbation.zad K:Set Base) ⊆ V)
    (A:Base→ Tensor):zah (F:=ℝ) (JP.Perturbation.zad K):=
  by
  classical
  exact if ha:ContDiffOn ℝ ∞ A U∧zaW U reference r A then
    znp h.domain.isOpen _ hKV ψ (coefficient Q e A)
      (zpU h.smoothQ h.smoothInv h.invInto ha.1)
      (fun _ hp=>hρ.trans_le (zoG h.invInto h.margin ha.2 hp).1)
  else 0
lemma ZS1 (h:zdu U V s r ρ R₀ reference F ψ Q χ e)
    (hρ:0 < ρ) (hKV:(JP.Perturbation.zad K:Set Base) ⊆ V)
    {A:Base→ Tensor} (hA:ContDiffOn ℝ ∞ A U) (hball:zaW U reference r A) (x:Base):
    zqW h hρ hKV A x=zb0 ψ (coefficient Q e A) x:=by
  classical
  simp only [zqW,dif_pos (show ContDiffOn ℝ ∞ A U∧
    zaW U reference r A from ⟨hA,hball⟩)]
  rfl
lemma ZgO (h:zdu U V s r ρ R₀ reference F ψ Q χ e)
    (hρ:0 < ρ) (hKV:(JP.Perturbation.zad K:Set Base) ⊆ V)
    {A:Base→ Tensor} (hA:ContDiffOn ℝ ∞ A U) (hball:zaW U reference r A):
    (zqW h hρ hKV A:Base→ ℝ)=zb0 ψ (coefficient Q e A):=by
  funext x
  exact ZS1 h hρ hKV hA hball x
lemma XFA (h:zdu U V s r ρ R₀ reference F ψ Q χ e)
    (d:Budgets U V s F ψ Q χ e) (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ)
    (hKV:(JP.Perturbation.zad K:Set Base) ⊆ V) (n:ℕ) (C:ℝ):
    ∃ A₀:ℝ,1≤ A₀∧ ∀ (A B:Base→ Tensor) (D:ℝ),0≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ A U→ ContDiffOn ℝ ∞ B U→
      zaW U reference r A→ zaW U reference r B→
      WB U s n C A→ WB U s n C B→ WB U s n D (A - B)→
      zal (JP.Perturbation.zad K) ⟨s,hs.le⟩ n
        (zqW h hρ hKV A)≤ A₀∧
      zal (JP.Perturbation.zad K) ⟨s,hs.le⟩ n
        (zqW h hρ hKV B)≤ A₀∧
      zal (JP.Perturbation.zad K) ⟨s,hs.le⟩ n
        (zqW h hρ hKV A - zqW h hρ hKV B)≤
          A₀ * zfY d n * D:=by
  obtain ⟨A₀,hA₀,ha⟩:=h.zCu d hs hs1 hρ n C
  refine ⟨A₀,hA₀,?_⟩
  intro A B D hC hD hA hB hballA hballB hbA hbB hbD
  obtain ⟨hu,hv,hd⟩:=ha A B D hC hD hA hB hballA hballB hbA hbB hbD
  let a:=zqW h hρ hKV A
  let b:=zqW h hρ hKV B
  have heA:=ZgO h hρ hKV hA hballA
  have heB:=ZgO h hρ hKV hB hballB
  have hA0:0≤ A₀:=zero_le_one.trans hA₀
  have hD0:0≤ A₀ * zfY d n * D:=mul_nonneg (mul_nonneg hA0 (zwL d n)) hD
  have hau:WB V s n A₀ a:=by simpa only [a,heA] using hu
  have hav:WB V s n A₀ b:=by simpa only [b,heB] using hv
  have had:WB V s n (A₀ * zfY d n * D) (a - b):=by
    change WB V s n (A₀ * zfY d n * D) (fun p=>a p - b p)
    simpa only [a,b,heA,heB] using hd
  exact ⟨zdL (s:=⟨s,hs.le⟩) hs hA0 a
      (hau.zeO h.domain.isOpen (a.tsupport_subset.trans hKV) hA0),
    zdL (s:=⟨s,hs.le⟩) hs hA0 b
      (hav.zeO h.domain.isOpen (b.tsupport_subset.trans hKV) hA0),
    zdL (s:=⟨s,hs.le⟩) hs hD0 (a - b)
      (had.zeO h.domain.isOpen ((a - b).tsupport_subset.trans hKV) hD0)⟩
end SR.zae
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
open zae RM zdV WE zbx
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (ψ:zah (F:=ℝ) c.zbG)
    (Q:SM.Base→ Tensor→L[ℝ] ℝ)
    (h:zdu c.e.source c.e.target s r ρ R reference c.realMap ψ Q c.e c.e.symm)
public def ziA (hρ:0 < ρ) (A:SM.Base→ Tensor):
    zah (F:=ℝ) c.zbG:=by
  classical
  exact if ha:ContDiffOn ℝ ∞ A c.e.source∧zaW c.e.source reference r A then
    znp h.domain.isOpen c.zbG
      (zgG c.e (zad K) c.supportChart) ψ (coefficient Q c.e.symm A)
      (zpU h.smoothQ h.smoothInv h.invInto ha.1)
      (fun _ hp=>hρ.trans_le (zoG h.invInto h.margin ha.2 hp).1)
    else 0
lemma zs7 (hρ:0 < ρ) {A:SM.Base→ Tensor}
    (hA:ContDiffOn ℝ ∞ A c.e.source) (hball:zaW c.e.source reference r A)
    (y:SM.Base):
    c.ziA ψ Q h hρ A y=zb0 ψ (coefficient Q c.e.symm A) y:=by
  classical
  simp only [ziA,dif_pos (show ContDiffOn ℝ ∞ A c.e.source∧
    zaW c.e.source reference r A from ⟨hA,hball⟩)]
  rfl
lemma ZVi
    (d:Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hρ:0 < ρ) (m:ℕ) (C:ℝ):
    ∃ A₀:ℝ,1≤ A₀∧ ∀ (A B:SM.Base→ Tensor) (D:ℝ),0≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ A c.e.source→ ContDiffOn ℝ ∞ B c.e.source→
      zaW c.e.source reference r A→ zaW c.e.source reference r B→
      WB c.e.source s m C A→ WB c.e.source s m C B→
      WB c.e.source s m D (A - B)→
      zal c.zbG s m (c.ziA ψ Q h hρ A)≤ A₀∧
      zal c.zbG s m (c.ziA ψ Q h hρ B)≤ A₀∧
      zal c.zbG s m
        (c.ziA ψ Q h hρ A - c.ziA ψ Q h hρ B)≤ A₀ * zfY d m * D:=by
  obtain ⟨A₀,hA₀,ha⟩:=h.zCu d hs hs1 hρ m C
  refine ⟨A₀,hA₀,?_⟩
  intro A B D hC hD hA hB hballA hballB hbA hbB hbD
  obtain ⟨hu,hv,hd⟩:=ha A B D hC hD hA hB hballA hballB hbA hbB hbD
  let a:=c.ziA ψ Q h hρ A
  let b:=c.ziA ψ Q h hρ B
  have heA:(a:SM.Base→ ℝ)=zb0 ψ (coefficient Q c.e.symm A):=
    funext (c.zs7 ψ Q h hρ hA hballA)
  have heB:(b:SM.Base→ ℝ)=zb0 ψ (coefficient Q c.e.symm B):=
    funext (c.zs7 ψ Q h hρ hB hballB)
  have hA0:0≤ A₀:=zero_le_one.trans hA₀
  have hD0:0≤ A₀ * zfY d m * D:=mul_nonneg (mul_nonneg hA0 (zwL d m)) hD
  have hau:WB c.e.target s m A₀ a:=by simpa only [heA] using hu
  have hav:WB c.e.target s m A₀ b:=by simpa only [heB] using hv
  have had:WB c.e.target s m (A₀ * zfY d m * D) (a - b):=by
    change WB c.e.target s m _ (fun x=>a x - b x)
    simpa only [heA,heB] using hd
  have hsp:=zgG c.e (zad K) c.supportChart
  exact ⟨zdL hs hA0 a
      (hau.zeO c.e.open_target (a.tsupport_subset.trans hsp) hA0),
    zdL hs hA0 b
      (hav.zeO c.e.open_target (b.tsupport_subset.trans hsp) hA0),
    zdL hs hD0 (a - b)
      (had.zeO c.e.open_target ((a - b).tsupport_subset.trans hsp) hD0)⟩
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
open zae RM WE zbx
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (ψ:zah (F:=ℝ) c.zbG)
    (Q:SM.Base→ Tensor→L[ℝ] ℝ)
    (h:zdu c.e.source c.e.target s r ρ R reference c.realMap ψ Q c.e c.e.symm)
public def zHv (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    SM.Base→ Tensor:=c.zh0 δ q (c.ziA ψ Q h hρ A)
lemma ZVj
    (d:Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (hρ:0 < ρ) {Q₀:Set LowJet} (hQ:IsCompact Q₀) (hQO:Q₀ ⊆ c.O)
    (q m:ℕ) (C B F:ℝ) (hB:1≤ B) (hF:0≤ F)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hε1:ε≤ 1) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (hGQ:Set.MapsTo (lowJet G) c.U Q₀)
    (hGb:WB c.U s (m + zat P) B (lowJet G))
    (hφb: ∀ v,WB c.U s (m + zat P) F
      (fun x=>fderiv ℝ φ x (cvV v))):
    let L:=zat P + 1 + (q + 1) * (zat P + 1)
    ∃ β κ:ℝ,1≤ β∧1≤ κ∧ ∀ δ:ℝ,0 < δ→
      ∀ (A B:SM.Base→ Tensor) (D:ℝ),0≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ A c.e.source→ ContDiffOn ℝ ∞ B c.e.source→
      zaW c.e.source reference r A→ zaW c.e.source reference r B→
      WB c.e.source s (m + L) C A→ WB c.e.source s (m + L) C B→
      WB c.e.source s (m + L) D (A - B)→
      SR.WE.WB Set.univ s m ((τ / s + ε / τ ^ zaK P) * β)
        (c.zHv ψ Q h hρ δ q A)∧
      SR.WE.WB Set.univ s m (κ * (τ / s + ε / τ ^ zaK P) * D)
        (c.zHv ψ Q h hρ δ q A - c.zHv ψ Q h hρ δ q B):=by
  let j:=m + zat P + 1 + (q + 1) * (zat P + 1)
  obtain ⟨A₀,hA₀,ha⟩:=c.ZVi ψ Q h d hs hs1 hρ j C
  have hA0:0≤ A₀:=zero_le_one.trans hA₀
  have hN:0≤ d.normal j:=zero_le_one.trans (d.normal_pos j)
  obtain ⟨E,hE,he⟩:=c.Zn7 hQ hQO q m B F A₀ (d.normal j) hB hF hA0 hN
    hτ hs hτs hs1 hε hε1 hsmall hGQ hGb hφb (d.normal_bound j)
  refine ⟨max 1 E,max 1 (2 * E * zfY d j),le_max_left _ _,le_max_left _ _,?_⟩
  intro δ hδ A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hj:m + (zat P + 1 + (q + 1) * (zat P + 1))=j:=by dsimp [j]; omega
  rw [hj] at hbA hbB hbD
  obtain ⟨hu,hv,hd⟩:=ha A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hz:0≤ zfY d j * D:=mul_nonneg (zwL d j) hD
  have hdiff:zal c.zbG s j
      (c.ziA ψ Q h hρ A - c.ziA ψ Q h hρ B)≤ A₀ * (zfY d j * D):=by
    simpa only [mul_assoc] using hd
  have hh:=he δ hδ _ _ (zfY d j * D) hz hu hv hdiff
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  constructor
  · exact hh.1.mono_const (mul_le_mul_of_nonneg_left (le_max_right _ _) hη)
  · apply hh.2.mono_const
    calc
      _=(2 * E * zfY d j) * (τ / s + ε / τ ^ zaK P) * D:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη) hD
end SR.JP.Perturbation.zau
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zbx
open SR.WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
lemma zEg {U:Set E} (hU:UniqueDiffOn ℝ U) {s:ℝ} (hs:0≤ s)
    {reference H:E→ F} {r0 r1:ℝ} (hgap:r0 < r1) {L:ℕ}
    {B K:ℕ→ ℝ→ ℝ}
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiffOn ℝ ∞ H U)
    (hH0: ∀ p∈ U,‖H p - reference p‖ ≤ r0)
    (hbH: ∀ m,WB U s m (C m) H) (n:ℕ):
    ∃ η0:ℝ,0 < η0∧η0≤ 1∧
      ∀ (T:ℝ→ (E→ F)→ E→ F),zdd U s reference r1 L T B K→
      ∀ η,0 < η→ η≤ η0→
      ∀ j≤ n,ContDiffOn ℝ ∞ (trial H T η j) U∧
        zaW U reference r1 (trial H T η j)∧
        (∀ m,WB U s m (zdy L C B j m) (trial H T η j))∧
        (∀ m,WB U s m (zdR L C B K j m * η ^ (j + 1))
          (trial H T η j + T η (trial H T η j) - H)):=by
  obtain ⟨η0,hη0,hη1,ht⟩:=zXh (E:=E) (F:=F)
    (B:=B) (K:=K) hgap hC n
  exact ⟨η0,hη0,hη1,ht U hU s hs reference H hH hH0 hbH⟩
end SR.zbx
end
section
open scoped ContDiff
namespace SR.zbx
open WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
lemma Xj5 {U:Set E} (hU:UniqueDiffOn ℝ U) {s:ℝ} (hs:0≤ s)
    {reference H:E→ F} {r0 r1:ℝ} (hgap:r0 < r1) {L:ℕ}
    {B K:ℕ→ ℝ→ ℝ} (hB: ∀ m C,1≤ C→ 1≤ B m C)
    (hK: ∀ m C,1≤ C→ 1≤ K m C)
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiffOn ℝ ∞ H U)
    (hH0: ∀ p∈ U,‖H p - reference p‖ ≤ r0)
    (hbH: ∀ m,WB U s m (C m) H) (n:ℕ):
    ∃ η0:ℝ,0 < η0∧η0≤ 1∧ ∀ η,0 < η→ η≤ η0→
      ∀ A:(E→ F)→ E→ F,
      (∀ f,ContDiffOn ℝ ∞ f U→ zaW U reference r1 f→ ContDiffOn ℝ ∞ (A f) U)→
      (∀ m C f,1≤ C→ ContDiffOn ℝ ∞ f U→ zaW U reference r1 f→
        WB U s (m + L) C f→ WB U s m (η * B m C) (A f))→
      (∀ m C D f g,1≤ C→ 0≤ D→
        ContDiffOn ℝ ∞ f U→ ContDiffOn ℝ ∞ g U→
        zaW U reference r1 f→ zaW U reference r1 g→
        WB U s (m + L) C f→ WB U s (m + L) C g→
        WB U s (m + L) D (f - g)→
        WB U s m (K m C * η * D) (A f - A g))→
      ∀ j≤ n,ContDiffOn ℝ ∞ (zfc H A j) U∧
        zaW U reference r1 (zfc H A j)∧
        (∀ m,WB U s m (zdy L C B j m) (zfc H A j))∧
        (∀ m,WB U s m (zdR L C B K j m * η ^ (j + 1))
          (zfc H A j + A (zfc H A j) - H)):=by
  obtain ⟨η0,h0,h1,hh⟩:=zEg hU hs hgap hC hH hH0 hbH n
  refine ⟨η0,h0,h1,?_⟩
  intro η hη hsmall A hsm hv hd j hj
  have hm:=zxz hU hη A B K hB hK hsm hv hd
  have hout:=hh (zee η A) hm η hη hsmall j hj
  simpa only [znt hη.ne',zlw hη.ne'] using hout
end SR.zbx
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
open zae RM WE zbx
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (ψ:zah (F:=ℝ) c.zbG)
    (Q:SM.Base→ Tensor→L[ℝ] ℝ)
    (h:zdu c.e.source c.e.target s r ρ R reference c.realMap ψ Q c.e c.e.symm)
lemma ZVk
    (d:Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (hρ:0 < ρ) {Q₀:Set LowJet} (hQ:IsCompact Q₀) (hQO:Q₀ ⊆ c.O)
    (q:ℕ) (B F:ℕ→ ℝ) (hB: ∀ m,1≤ B m) (hF: ∀ m,0≤ F m)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hε1:ε≤ 1) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (hGQ:Set.MapsTo (lowJet G) c.U Q₀)
    (hGb: ∀ m,WB c.U s (m + zat P) (B m) (lowJet G))
    (hφb: ∀ m v,WB c.U s (m + zat P) (F m)
      (fun x=>fderiv ℝ φ x (cvV v))):
    let L:=zat P + 1 + (q + 1) * (zat P + 1)
    ∃ β κ:ℕ→ ℝ→ ℝ,∀ δ:ℝ,0 < δ→
      zdd Set.univ s reference r L
        (zee (τ / s + ε / τ ^ zaK P) (c.zHv ψ Q h hρ δ q)) β κ:=by
  have hex (m:ℕ) (C:ℝ):=c.ZVj ψ Q h d hρ hQ hQO q m C (B m) (F m)
    (hB m) (hF m) hτ hs hτs hs1 hε hε1 hsmall hGQ (hGb m) (hφb m)
  choose β κ hβ hκ he using hex
  refine ⟨β,κ,?_⟩
  intro δ hδ
  have hη:0 < τ / s + ε / τ ^ zaK P:=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  apply zxz isOpen_univ.uniqueDiffOn hη _ β κ
    (fun m C _=>hβ m C) (fun m C _=>hκ m C)
  · intro A _ _
    exact (c.zh0 δ q (c.ziA ψ Q h hρ A)).contDiff.contDiffOn
  · intro m C A hC hA hball hb
    have hz:WB c.e.source s
        (m + (zat P + 1 + (q + 1) * (zat P + 1))) 0 (A - A):=by
      apply (zdF c.e.source s _ (F:=Tensor)).congr
      intro x _
      exact sub_self (A x)
    exact (he m C δ hδ A A 0 (zero_le_one.trans hC) le_rfl
      (hA.mono (Set.subset_univ _)) (hA.mono (Set.subset_univ _))
      (fun x _=>hball x (Set.mem_univ x)) (fun x _=>hball x (Set.mem_univ x))
      (hb.zcr c.e.open_source) (hb.zcr c.e.open_source) hz).1
  · intro m C D A B hC hD hA hB hballA hballB hbA hbB hbD
    exact (he m C δ hδ A B D (zero_le_one.trans hC) hD
      (hA.mono (Set.subset_univ _)) (hB.mono (Set.subset_univ _))
      (fun x _=>hballA x (Set.mem_univ x)) (fun x _=>hballB x (Set.mem_univ x))
      (hbA.zcr c.e.open_source) (hbB.zcr c.e.open_source)
      (hbD.zcr c.e.open_source)).2
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE zbx
public structure zbM {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
    (r ρ R:ℝ) (reference:SM.Base→ Tensor) where
  cutoff:zah (F:=ℝ) c.zbG
  form:SM.Base→ Tensor→L[ℝ] ℝ
  localBounds:zdu c.e.source c.e.target s r ρ R reference c.realMap cutoff form c.e c.e.symm
  budgets:Budgets c.e.source c.e.target s c.realMap cutoff form c.e c.e.symm
  compactJets:Set LowJet
  compact:IsCompact compactJets
  subsetDomain:compactJets ⊆ c.O
  mapsJets:Set.MapsTo (lowJet G) c.U compactJets
  B:ℕ→ ℝ
  F:ℕ→ ℝ
  oneLEB: ∀ m,1≤ B m
  nonnegF: ∀ m,0≤ F m
  jetsBound: ∀ m,WB c.U s (m + zat P) (B m) (lowJet G)
  phaseBound: ∀ m v,WB c.U s (m + zat P) (F m)
    (fun x=>fderiv ℝ φ x (cvV v))
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zbM c r ρ R reference)
public def amplitude (hρ:0 < ρ) (A:SM.Base→ Tensor):zah (F:=ℝ) c.zbG:=
  c.ziA d.cutoff d.form d.localBounds hρ A
public def mean (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):SM.Base→ Tensor:=
  c.zh0 δ q (d.amplitude hρ A)
public def leading (hρ:0 < ρ) (A:SM.Base→ Tensor):SM.Base→ Tensor:=
  c.zqo (d.amplitude hρ A)
public def zcj (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    zah (F:=Fin 4→ ℂ) K:=c.zed δ q (d.amplitude hρ A)
lemma majorants (hρ:0 < ρ) (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hε1:ε≤ 1) (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q:ℕ):
    ∃ β κ:ℕ→ ℝ→ ℝ,∀ δ:ℝ,0 < δ→
      zdd Set.univ s reference r
        (zat P + 1 + (q + 1) * (zat P + 1))
        (zee (τ / s + ε / τ ^ zaK P) (d.mean hρ δ q)) β κ:=
  c.ZVk d.cutoff d.form d.localBounds d.budgets hρ d.compact d.subsetDomain
    q d.B d.F d.oneLEB d.nonnegF hτ hs hτs hs1 hε hε1 hsmall d.mapsJets d.jetsBound d.phaseBound
lemma ZYk (hρ:0 < ρ) {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (A:SM.Base→ Tensor) (x:SM.Base):
    zcz τ (zaB φ) (zcM (d.zcj hρ δ q A)) x +
      (fun k=>zeK (P k) ε G φ (d.zcj hρ δ q A) τ 0
        (pI.symm x))=
      δ ^ 2 • (d.leading hρ A x + d.mean hρ δ q A x):=
  c.Zn8 hδ hτ q (d.amplitude hρ A) x
end zbM
end SR.JP.Perturbation
end
section
open TopologicalSpace Set
open scoped ContDiff Manifold Topology
namespace SR.FS
open Manifold Bundle zae WE
open JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zan (i:A.centers):Compacts JP.Base:=
  ⟨(chart (i:M)) '' tsupport (A.weight i),
    (isClosed_tsupport (A.weight i)).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono (A.weight_support i))⟩
public def zGW (i:A.centers):zah (F:=ℝ) (A.zan i):=
  ⟨A.zbk i,A.zjk i,by
    intro x hx
    by_cases hxt:x∈ (chart (i:M)).target
    · change (chart (i:M)).target.indicator
        (fun y=>A.weight i ((chart (i:M)).symm y)) x=0
      rw [indicator_of_mem hxt]
      by_contra hn
      exact hx ⟨(chart (i:M)).symm x,subset_tsupport (A.weight i) hn,(chart (i:M)).right_inv hxt⟩
    · exact indicator_of_notMem hxt _⟩
public def zer (i:A.centers):
    zah (F:=ℝ) (zad (A.zan i)):=
  zuV pI (A.zan i) (A.zGW i)
@[simp] lemma ZgN (i:A.centers) (x:SM.Base):
    A.zer i x=A.zaY i x:=rfl
public def zNm (i:A.centers)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e.symm e.target)
    (hK:(zad (A.zan i):Set SM.Base) ⊆ e.source)
    (w:ℝ):zah (F:=ℝ) (SR.JP.zbv e (zad (A.zan i)) hK):=
  w⁻¹ • zla e he (zad (A.zan i)) hK (A.zer i)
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
end SR.FS
end
section
open Set
open scoped ContDiff Manifold Topology
namespace SR.FS
open Manifold
open JP JP.Perturbation
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zw0 (i:A.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (h:pI (chart (i:M) p)∈
      (zad (A.zan i):Set SM.Base)):p∈ tsupport (A.weight i):=by
  obtain ⟨y,hy,he⟩:=h
  have hyEq:y=chart (i:M) p:=pI.injective he
  subst y
  obtain ⟨q,hq,hqp⟩:=hy
  have hqEq:q=p:=(chart (i:M)).injOn (A.weight_support i hq) hp hqp
  rwa [hqEq] at hq
lemma zOy (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {p:M} (hp:p∈ (chart (i:M)).source):
    restore (i:M) (A.outer i) (f ∘ pI) p=
      f (pI (chart (i:M) p)):=by
  rw [restore,indicator_of_mem hp]
  change A.outer i p • f (pI (chart (i:M) p))=_
  by_cases hz:f (pI (chart (i:M) p))=0
  · rw [hz,smul_zero]
  · rw [A.outer_one i p (A.zw0 i hp (hf (subset_tsupport f hz))),one_smul]
lemma zOx (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {x:JP.Base} (hx:x∈ (chart (i:M)).target):
    restore (i:M) (A.outer i) (f ∘ pI) ((chart (i:M)).symm x)=
      f (pI x):=by
  rw [A.zOy i f hf ((chart (i:M)).map_target hx),(chart (i:M)).right_inv hx]
lemma XCH (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {x:JP.Base} (hx:x∈ (chart (i:M)).target):
    fderiv ℝ (fun y=>restore (i:M) (A.outer i) (f ∘ pI)
      ((chart (i:M)).symm y)) x=fderiv ℝ (f ∘ pI) x:=by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chart (i:M)).open_target.mem_nhds hx] with y hy
  exact A.zOx i f hf hy
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP JP.Perturbation
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zqN (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    tsupport (restore (i:M) (A.outer i) (f ∘ pI)) ⊆
      tsupport (A.weight i):=by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_cases hs:p∈ (chart (i:M)).source
  · apply A.zw0 i hs
    apply hf
    apply subset_tsupport f
    intro hz
    apply hp
    rw [A.zOy i f hf hs,hz]
  · exfalso
    apply hp
    simp only [restore,indicator_of_notMem hs]
lemma ZeK (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {p:M} (hp:p∈ (chart (i:M)).source)
    (hd:DifferentiableAt ℝ f (pI (chart (i:M) p))):
    mfderiv pM 𝓘(ℝ,V)
      (restore (i:M) (A.outer i) (f ∘ pI)) p=
    (fderiv ℝ f (pI (chart (i:M) p))).comp
      (pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mfderiv pM 𝓘(ℝ,JP.Base) (chart (i:M)) p)):=by
  have he:restore (i:M) (A.outer i) (f ∘ pI)=ᶠ[𝓝 p]
      (f ∘ pI) ∘ chart (i:M):=by
    filter_upwards [(chart (i:M)).open_source.mem_nhds hp] with x hx
    exact A.zOy i f hf hx
  have hc:=((chart_smooth (i:M)) p hp).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hp)
  have hfc:DifferentiableAt ℝ (f ∘ pI) (chart (i:M) p):=
    hd.comp _ pI.differentiableAt
  rw [he.mfderiv_eq]
  change mfderiv pM 𝓘(ℝ,V) ((f ∘ pI) ∘ chart (i:M)) p=_
  rw [mfderiv_comp p hfc.mdifferentiableAt (hc.mdifferentiableAt (by simp))]
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (f ∘ pI) (chart (i:M) p)).comp
    (mfderiv pM 𝓘(ℝ,JP.Base) (chart (i:M)) p)=_
  have heq:fderiv ℝ (f ∘ pI) (chart (i:M) p)=
      (fderiv ℝ f (pI (chart (i:M) p))).comp
        pI.toContinuousLinearEquiv.toContinuousLinearMap:=by
    exact (hd.hasFDerivAt.comp _ pI.toContinuousLinearEquiv.hasFDerivAt).fderiv
  rw [heq]
  exact ContinuousLinearMap.comp_assoc _ _ _
lemma XCI (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {x:JP.Base} (hx:x∈ (chart (i:M)).target) (m:ℕ):
    iteratedFDeriv ℝ m (fun y=>
      restore (i:M) (A.outer i) (f ∘ pI) ((chart (i:M)).symm y)) x=
      iteratedFDeriv ℝ m (f ∘ pI) x:=by
  have he:(fun y=>restore (i:M) (A.outer i) (f ∘ pI)
      ((chart (i:M)).symm y))=ᶠ[𝓝 x] f ∘ pI:=by
    filter_upwards [(chart (i:M)).open_target.mem_nhds hx] with y hy
    exact A.zOx i f hf hy
  exact (he.iteratedFDeriv ℝ m).self_of_nhds
end SmoothingAtlas
end SR.FS
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma ZrC (p:M) {q:M}
    (hq:q∈ (ccV p).source):
    (mfderiv 𝓘(ℝ,SM.Base) pM (zdn p) (ccV p q)).comp
      (mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q)=
    ContinuousLinearMap.id ℝ (TangentSpace pM q):=by
  have hx:ccV p q∈ zeA p:=by
    rw [← zjr]
    exact (ccV p).map_source hq
  have hi:=((zrJ p) _ hx).contMDiffAt
    ((zhJ p).mem_nhds hx)
  have hc:=((zoO p) q hq).contMDiffAt
    ((ccV p).open_source.mem_nhds hq)
  have he:zdn p ∘ ccV p=ᶠ[𝓝 q] id:=by
    filter_upwards [(ccV p).open_source.mem_nhds hq] with a ha
    change zdn p (ccV p a)=a
    rw [← zoP]
    exact (ccV p).left_inv ha
  rw [← mfderiv_comp q (hi.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    he.mfderiv_eq,mfderiv_id]
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma zDr (g:SmoothMetric M) (p:M) {q:M}
    (hq:q∈ (ccV p).source) (v w:TangentSpace pM q):
    zae.evaluate (zbP g p (ccV p q))
      (mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q v)
      (mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q w)=g.inner q v w:=by
  let D:TangentSpace pM q→L[ℝ] SM.Base:=
    mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q
  change zae.evaluate (zbP g p (ccV p q)) (D v) (D w)=
    g.inner q v w
  rw [zwe]
  have hinv:zdn p (ccV p q)=q:=by
    rw [← zoP]
    exact (ccV p).left_inv hq
  let I:SM.Base→L[ℝ] TangentSpace pM q:=
    mfderiv 𝓘(ℝ,SM.Base) pM (zdn p) (ccV p q)
  have hcomp:I.comp D=ContinuousLinearMap.id ℝ (TangentSpace pM q):=
    ZrC p hq
  have hv:I (D v)=v:=congrArg (fun L=>L v) hcomp
  have hw:I (D w)=w:=congrArg (fun L=>L w) hcomp
  change g.inner (zdn p (ccV p q)) (I (D v)) (I (D w))=
    g.inner q v w
  calc
    _=g.inner (zdn p (ccV p q)) v w:=
      congrArg₂ (fun a b:TangentSpace pM q=>
        g.inner (zdn p (ccV p q)) a b) hv hw
    _=g.inner q v w:=congrArg (fun r=>g.inner r v w) hinv
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma Zap (p:M) (ξ:SM.Base) {q:M}
    (hq:q∈ (ccV p).source):
    mfderiv pM 𝓘(ℝ) (zdH p ξ) q=
      (za5 ξ).comp (mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q):=by
  have hc:=((zoO p) q hq).contMDiffAt
    ((ccV p).open_source.mem_nhds hq)
  rw [zdH,mfderiv_comp q
    (((za5 ξ).contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    (za5 ξ).hasFDerivAt.fderiv]
  rfl
lemma zzn (ξ v w:SM.Base):
    zae.evaluate (zdC ξ) v w=za5 ξ v * za5 ξ w:=by
  simp [zae.evaluate,zdC,zg6]
  ring
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae zai
open JP (Base)
local instance XDs:NormedAddCommGroup TF:=inferInstance
local instance XDt:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XDq: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XDr: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDu (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDv (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zqO (i:A.centers) (Q:Tensor→L[ℝ] ℝ) (w:ℝ)
    (u: ∀ x:M,CT x):M→ ℝ:=
  fun p=>A.weight i p * (Real.sqrt (Q (A.zbw i u (chart (i:M) p))) / w)
lemma ZeZ (i:A.centers) (Q:Tensor→L[ℝ] ℝ) (w:ℝ)
    (u: ∀ x:M,CT x):
    tsupport (A.zqO i Q w u) ⊆ tsupport (A.weight i):=tsupport_mul_subset_left
variable [CompactSpace M]
lemma ZPA (i:A.centers) (Q:Tensor→L[ℝ] ℝ) (w:ℝ)
    {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hpos: ∀ p∈ tsupport (A.weight i),0 < Q (A.zbw i u (chart (i:M) p))):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zqO i Q w u):=by
  apply contMDiff_of_tsupport
  intro p hp
  have hpw:=A.ZeZ i Q w u hp
  have hc:=((chart_smooth (i:M)) p (A.weight_support i hpw)).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds (A.weight_support i hpw))
  have hr:=(A.zq3 i hu).contMDiff.contMDiffAt.comp p hc
  have hQ:=Q.contDiff.contMDiff.contMDiffAt.comp p hr
  have hroot:=(Real.contDiffAt_sqrt (ne_of_gt (hpos p hpw))).contMDiffAt.comp p hQ
  exact (A.weight_smooth i p).mul (hroot.div_const w)
omit [CompactSpace M] in
lemma ZPB (P:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (u: ∀ x:M,CT x) (i:A.centers) (j:Fin 3)
    (hw:w i j≠ 0)
    (hpos: ∀ p∈ tsupport (A.weight i),0≤ (P i).Q j (A.zbw i u (chart (i:M) p)))
    {p:M} (hp:p∈ (chart (i:M)).source):
    (A.zqO i ((P i).Q j) (w i j) u p)^2 * (w i j)^2=
      A.zM8 P u i j (chart (i:M) p):=by
  unfold zM8
  rw [A.zHb i u hp,map_smul]
  by_cases hz:A.weight i p=0
  · simp [zqO,hz]
  · dsimp only [zqO]
    rw [mul_pow,div_pow,Real.sq_sqrt (hpos p (subset_tsupport _ hz))]
    simp only [smul_eq_mul]
    field_simp [hw]
omit [CompactSpace M] in
lemma ZPs (P:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (u: ∀ x:M,CT x) (i:A.centers) (j:Fin 3)
    (hw:w i j≠ 0)
    (hpos: ∀ p∈ tsupport (A.weight i),0≤ (P i).Q j (A.zbw i u (chart (i:M) p)))
    (p:M):
    ((A.zqO i ((P i).Q j) (w i j) u p)^2 * (w i j)^2) •
      A.zaL A.zap i (fun _=>zaU (zdC ((P i).ξ j))) p=
      A.zaL A.zap i (A.zAO P u i j) p:=by
  by_cases hp:p∈ (chart (i:M)).source
  · rw [A.ZPB P w u i j hw hpos hp]
    simp only [zaL,zAO,map_smul,smul_smul]
    rw [mul_comm]
  · have ho:A.outer i p=0:=
      image_eq_zero_of_notMem_tsupport (fun h=>hp (A.outer_support i h))
    simp only [zaL,ho,zero_smul,smul_zero]
omit [CompactSpace M] in
lemma Zz7 (P:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (u: ∀ x:M,CT x) (hu: ∀ p v v',u p v v'=u p v' v)
    (hw: ∀ i j,w i j≠ 0)
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0≤ (P i).Q j (A.zbw i u (chart (i:M) p))) (p:M):
    (∑ i:A.centers,∑ j:Fin 3,
      ((A.zqO i ((P i).Q j) (w i j) u p)^2 * (w i j)^2) •
        A.zaL A.zap i (fun _=>zaU (zdC ((P i).ξ j))) p)=
      u p:=by
  simp_rw [A.ZPs P w u _ _ (hw _ _) (hpos _ _)]
  exact A.Zz6 P hu p
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae zai
local instance Xvx:NormedAddCommGroup TF:=inferInstance
local instance Xvy:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xvv: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xvw: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xvz (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XvA (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zoo (i:A.centers) (u: ∀ p:M,CT p)
    {p:M} (hp:p∈ (chart (i:M)).source) (v w:Plane):
    A.zdm A.zap i u p v w=
      u p ((trivializationAt Plane (TangentSpace pM) (i:M)).symm p v)
        ((trivializationAt Plane (TangentSpace pM) (i:M)).symm p w):=by
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  unfold zdm
  rw [(A.zap i).continuousLinearMapAt_apply_of_mem ℝ (A.zb1 i hp)]
  unfold zap
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ ht ht (mem_univ p)]
  simp
lemma zPE (i:A.centers) (u: ∀ p:M,CT p)
    {p:M} (hp:p∈ (chart (i:M)).source) (v w:TangentSpace pM p):
    A.zdm A.zap i u p
      ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)
      ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p w)=
      u p v w:=by
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  rw [A.zoo i u hp]
  rw [← Trivialization.symmL_apply (R:=ℝ) _ ht,← Trivialization.symmL_apply (R:=ℝ) _ ht,
    Trivialization.symmL_continuousLinearMapAt _ ht,Trivialization.symmL_continuousLinearMapAt _ ht]
lemma zoq (i:A.centers) (f:JP.Base→ TF)
    {p:M} (hp:p∈ (chart (i:M)).source) (v w:TangentSpace pM p):
    A.zaL A.zap i f p v w=A.outer i p *
      f (chart (i:M) p)
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p w):=by
  rw [← A.zPE i (A.zaL A.zap i f) hp]
  have hc:A.zdm A.zap i (A.zaL A.zap i f) p=
      A.outer i p • f (chart (i:M) p):=by
    change (A.zap i).continuousLinearMapAt ℝ p
      (A.outer i p • (A.zap i).symmL ℝ p (f (chart (i:M) p)))=_
    rw [map_smul,(A.zap i).continuousLinearMapAt_symmL (A.zb1 i hp)]
  rw [hc]
  rfl
lemma zze (i:A.centers) {p:M}
    (hp:p∈ (chart (i:M)).source):
    mfderiv pM 𝓘(ℝ,SM.Base) (ccV (i:M)) p=
      za9.toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p):=by
  have hp':p∈ (chartAt Plane (i:M)).source:=by simpa only [chart_source] using hp
  have hcs:ContMDiffOn pM pM ∞ (chartAt Plane (i:M))
      (chartAt Plane (i:M)).source:=contMDiffOn_chart
  have hc:=(hcs p hp').contMDiffAt ((chartAt Plane (i:M)).open_source.mem_nhds hp')
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp']
  change mfderiv pM 𝓘(ℝ,SM.Base) (za9 ∘ chartAt Plane (i:M)) p=
    za9.toContinuousLinearMap.comp (mfderiv pM pM (chartAt Plane (i:M)) p)
  rw [mfderiv_comp p
    (((za9.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,za9.fderiv]
  rfl
lemma ZUD (i:A.centers) (ξ:SM.Base)
    {p:M} (hp:p∈ (chart (i:M)).source) (v w:TangentSpace pM p):
    A.zaL A.zap i (fun _=>zaU (zdC ξ)) p v w=
      A.outer i p * (show ℝ from mfderiv pM 𝓘(ℝ) (zdH (i:M) ξ) p v) *
        (show ℝ from mfderiv pM 𝓘(ℝ) (zdH (i:M) ξ) p w):=by
  have hp':p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using hp
  rw [A.zoq i _ hp,zlY,zzn,
    Zap _ _ hp',A.zze i hp]
  exact (mul_assoc _ _ _).symm
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
section
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
public abbrev zbB (F:M→ V) (p:M):TangentSpace pM p→L[ℝ] V:=
  mfderiv pM 𝓘(ℝ,V) F p
end
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
public def zcy (F:M→ V) (p:M) (v w:TangentSpace pM p):ℝ:=
  inner ℝ (zbB F p v) (zbB F p w)
public def zg3 (F U:M→ V) (p:M) (v w:TangentSpace pM p):ℝ:=
  inner ℝ (zbB F p v) (zbB U p w) +
  inner ℝ (zbB U p v) (zbB F p w)
lemma zPi {F U:M→ V} {p:M}
    (hF:MDifferentiableAt pM 𝓘(ℝ,V) F p)
    (hU:MDifferentiableAt pM 𝓘(ℝ,V) U p):
    zbB (F+U) p=zbB F p + zbB U p:=
  mfderiv_add hF hU
lemma ZBi {F U:M→ V} {p:M}
    (hF:MDifferentiableAt pM 𝓘(ℝ,V) F p)
    (hU:MDifferentiableAt pM 𝓘(ℝ,V) U p) (v w:TangentSpace pM p):
    zcy (F+U) p v w - zcy F p v w=
      zg3 F U p v w + zcy U p v w:=by
  unfold zcy zg3
  rw [zPi hF hU]
  simp only [add_apply,inner_add_left,inner_add_right]
  ring
lemma Zar {ι:Type*} (s:Finset ι) (f:ι→ M→ V) {p:M}
    (hf: ∀ i∈ s,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p):
    zbB (∑ i∈ s,f i) p=
      ∑ i∈ s,zbB (f i) p:=by
  have hsum: ∀ (t:Finset ι),(∀ i∈ t,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p)→
      zbB (∑ i∈ t,f i) p= ∑ i∈ t,zbB (f i) p:=fun t=>by
    induction t using Finset.cons_induction with
    | empty=>
      intro _
      simp only [Finset.sum_empty,zbB]
      have:mfderiv pM 𝓘(ℝ,V) (0:M→ V) p=0:=mfderiv_const
      rw [this]; ext v; rfl
    | cons a t ha ih=>
      intro ht
      rw [Finset.sum_cons,Finset.sum_cons]
      have ha':=ht a (Finset.mem_cons_self a t)
      have ht': ∀ i∈ t,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p:=
        fun i hi=>ht i (Finset.mem_cons_of_mem hi)
      have hst:MDifferentiableAt pM 𝓘(ℝ,V) (∑ i∈ t,f i) p:=by
        clear ih ha' ha ht
        induction t using Finset.cons_induction with
        | empty=>
          rw [Finset.sum_empty]
          exact mdifferentiableAt_const (I:=pM) (I':=𝓘(ℝ,V)) (c:=(0:V))
        | cons b u hb ihu=>
          rw [Finset.sum_cons]
          exact (ht' b (Finset.mem_cons_self b u)).add (ihu (fun i hi=>ht' i (Finset.mem_cons_of_mem hi)))
      have hadd:zbB (f a + ∑ i∈ t,f i) p=
          zbB (f a) p + zbB (∑ i∈ t,f i) p:=by
        unfold zbB
        rw [(ha'.hasMFDerivAt.add hst.hasMFDerivAt).mfderiv]
      exact hadd.trans (congrArg _ (ih ht'))
  exact hsum s hf
lemma ZBj {ι:Type*} [Fintype ι] [DecidableEq ι]
    (f:ι→ M→ V) {p:M}
    (hf: ∀ i,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p)
    (v w:TangentSpace pM p):
    zcy (∑ i,f i) p v w=(∑ i,zcy (f i) p v w) +
      ∑ i,∑ j∈ Finset.univ.erase i,
        inner ℝ (zbB (f i) p v)
          (zbB (f j) p w):=by
  unfold zcy
  rw [Zar Finset.univ f (fun i _=>hf i)]
  simp only [sum_apply]
  rw [sum_inner]
  simp_rw [inner_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (add_comm _ _).trans (Finset.sum_erase_add _ _ (Finset.mem_univ i)) |>.symm
lemma ZDj {ι:Type*} [Fintype ι]
    (F:M→ V) (f:ι→ M→ V) {p:M}
    (hf: ∀ i,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p)
    (v w:TangentSpace pM p):
    zg3 F (∑ i,f i) p v w= ∑ i,zg3 F (f i) p v w:=by
  unfold zg3
  rw [Zar Finset.univ f (fun i _=>hf i)]
  simp only [sum_apply,inner_sum,sum_inner,Finset.sum_add_distrib]
lemma zYA {F U V':M→ V} {p:M}
    (hF:MDifferentiableAt pM 𝓘(ℝ,V) F p)
    (hU:MDifferentiableAt pM 𝓘(ℝ,V) U p)
    (hV:MDifferentiableAt pM 𝓘(ℝ,V) V' p)
    (v w:TangentSpace pM p) (T:ℝ):
    zcy (F+(U+V')) p v w - zcy F p v w - T=
      zg3 F U p v w + zg3 F V' p v w +
      (zcy U p v w - T) + zg3 U V' p v w +
      zcy V' p v w:=by
  unfold zcy zg3
  rw [zPi hF (hU.add hV),zPi hU hV]
  simp only [add_apply,inner_add_left,inner_add_right]
  ring
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
open FS JP
lemma zGY
    {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F:M→ V) {p:M}
    (hp:p ∉ tsupport F):zbB F p=0:=by
  have he:F=ᶠ[𝓝 p] (fun _=>(0:V)):=notMem_tsupport_iff_eventuallyEq.mp hp
  unfold zbB
  rw [he.mfderiv_eq,mfderiv_const]
  ext v; rfl
lemma zzv (f:SM.Base→ Space)
    {y:SM.Base} (hf:DifferentiableAt ℝ f y) (v w:SM.Base):
    zae.evaluate (RM.za7 (sC ∘ f) y) v w=
      inner ℝ (fderiv ℝ f y v) (fderiv ℝ f y w):=by
  rw [RM.zKO]
  simp only [RM.zaq,SM.zaa]
  rw [(sC.hasFDerivAt.comp y hf.hasFDerivAt).fderiv]
  exact zeQ _ _
namespace FS.SmoothingAtlas
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable (A:SmoothingAtlas M)
lemma ZPj (i:A.centers) (f:SM.Base→ Space)
    (hf:tsupport f ⊆ (Perturbation.zad (A.zan i):Set SM.Base))
    {p:M} (hp:p∈ (chart (i:M)).source)
    (hd:DifferentiableAt ℝ f (pI (chart (i:M) p)))
    (v w:TangentSpace pM p):
    zcy (restore (i:M) (A.outer i) (f ∘ pI)) p v w=
      zae.evaluate
        (RM.za7 (sC ∘ f)
          (pI (chart (i:M) p)))
        (pI (zbB (chart (i:M)) p v))
        (pI (zbB (chart (i:M)) p w)):=by
  rw [zzv f hd]
  unfold zcy
  have he:=A.ZeK i f hf hp hd
  change zbB (restore (i:M) (A.outer i) (f ∘ pI)) p=_ at he
  rw [he]
  rfl
lemma ZPi (i:A.centers) (f:SM.Base→ Space)
    (hf:tsupport f ⊆ (Perturbation.zad (A.zan i):Set SM.Base))
    {p:M} (hp:p ∉ tsupport (A.weight i)) (v w:TangentSpace pM p):
    zcy (restore (i:M) (A.outer i) (f ∘ pI)) p v w=0:=by
  have hzero:=zGY
    (restore (i:M) (A.outer i) (f ∘ pI))
    (fun h=>hp (A.zqN i f hf h))
  simp only [zcy,hzero,zero_apply,inner_zero_right]
end FS.SmoothingAtlas
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
local instance Xs1:NormedAddCommGroup TF:=inferInstance
local instance Xs2:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance XsX (p:M):NormedAddCommGroup (TangentSpace pM p):=
  inferInstanceAs (NormedAddCommGroup Plane)
local instance XsY (p:M):NormedSpace ℝ (TangentSpace pM p):=
  inferInstanceAs (NormedSpace ℝ Plane)
local instance XsZ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xs0: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xs3 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xs4 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public def zmZ (F U:M→ Space) (p:M):CT p:=
  (innerSL ℝ:Space→L[ℝ] Space→L[ℝ] ℝ).bilinearComp
    (E':=TangentSpace pM p) (F':=TangentSpace pM p)
    (σ₁':=RingHom.id ℝ) (σ₂':=RingHom.id ℝ)
    (σ₁₃':=RingHom.id ℝ) (σ₂₃':=RingHom.id ℝ)
    (zbB F p) (zbB U p)
public def zaA (F:M→ Space) (p:M):CT p:=zmZ F F p
public def zbN (F U:M→ Space) (p:M):CT p:=
  zmZ F U p + zmZ U F p
lemma ZEX (F U:M→ Space) (p:M) (v w:TangentSpace pM p):
    zmZ F U p v w=inner ℝ (zbB F p v) (zbB U p w):=rfl
lemma zEz (F:M→ Space) (p:M) (v w:TangentSpace pM p):
    zaA F p v w=zcy F p v w:=rfl
lemma zLZ (F U:M→ Space) (p:M) (v w:TangentSpace pM p):
    zbN F U p v w=zg3 F U p v w:=rfl
lemma zzT (F:M→ Space) (p:M) (v w:TangentSpace pM p):
    zaA F p v w=zaA F p w v:=by
  change inner ℝ (zbB F p v) (zbB F p w)=
    inner ℝ (zbB F p w) (zbB F p v)
  exact real_inner_comm _ _
lemma zwI {F U:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hU:ContMDiff pM sM ∞ U):
    zaA (F+U)=zaA F + zbN F U + zaA U:=by
  funext p
  ext v w
  have h:=ZBi ((hF p).mdifferentiableAt (by simp))
    ((hU p).mdifferentiableAt (by simp)) v w
  change zcy (F+U) p v w=zcy F p v w +
    zg3 F U p v w + zcy U p v w
  linarith
lemma ZBk {ι:Type*} [Fintype ι] [DecidableEq ι]
    (f:ι→ M→ Space) (hf: ∀ i,ContMDiff pM sM ∞ (f i)):
    zaA (∑ i,f i)=(fun p=> ∑ i,zaA (f i) p) +
      (fun p=> ∑ i,∑ j∈ Finset.univ.erase i,zmZ (f i) (f j) p):=by
  funext p
  ext v w
  simpa only [Pi.add_apply,add_apply,sum_apply,zEz,ZEX] using
    ZBj f (fun i=>((hf i) p).mdifferentiableAt (by simp)) v w
lemma ZEZ (F U:M→ Space) {p:M} (hp:p ∉ tsupport F):
    zmZ F U p=0:=by
  unfold zmZ
  rw [zGY F hp]
  exact ContinuousLinearMap.bilinearComp_zero_left
lemma ZE0 (F U:M→ Space) {p:M} (hp:p ∉ tsupport U):
    zmZ F U p=0:=by
  unfold zmZ
  rw [zGY U hp]
  exact ContinuousLinearMap.bilinearComp_zero_right
lemma ZEY (F U:M→ Space) {p:M}
    (hp:p ∉ tsupport F ∩ tsupport U):zmZ F U p=0:=by
  by_cases hF:p∈ tsupport F
  · exact ZE0 F U (fun hU=>hp ⟨hF,hU⟩)
  · exact ZEZ F U hF
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation
local instance XC3:NormedAddCommGroup TF:=inferInstance
local instance XC4:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XC1: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XC2: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XC5 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XC6 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zFH (i:A.centers) {p:M} (hp:p∈ (chart (i:M)).source):
    pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (zbB (chart (i:M)) p)=
      za9.toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p):=by
  have hc:=((chart_smooth (i:M)) p hp).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hp)
  have he:(pI:JP.Base→ SM.Base) ∘ chart (i:M)=
      ccV (i:M):=by
    funext x
    rfl
  have hd:=mfderiv_comp p
    ((pI.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp))
  rw [he,mfderiv_eq_fderiv] at hd
  change zbB (ccV (i:M)) p=
    (fderiv ℝ pI (chart (i:M) p)).comp
      (zbB (chart (i:M)) p) at hd
  have hi:fderiv ℝ (pI:JP.Base→ SM.Base)
      (chart (i:M) p)=pI.toContinuousLinearEquiv.toContinuousLinearMap:=
    pI.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [hi] at hd
  exact hd.symm.trans (A.zze i hp)
lemma zOA (i:A.centers) (f:SM.Base→ Space)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (restore (i:M) (A.outer i) (f ∘ pI))=
      A.zaL A.zap i (fun y=>
        zaU (RM.za7 (sC ∘ f) (pI y))):=by
  funext p
  ext v w
  by_cases hp:p∈ (chart (i:M)).source
  · rw [zEz,A.ZPj i f hsp hp
      (hf.differentiable (by simp) _),A.zoq i _ hp,
      zlY]
    have hd:=A.zFH i hp
    have hv:=congrArg (fun L=>L v) hd
    have hw:=congrArg (fun L=>L w) hd
    change pI (zbB (chart (i:M)) p v)=_ at hv
    change pI (zbB (chart (i:M)) p w)=_ at hw
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv,hw]
    by_cases hs:p∈ tsupport (A.weight i)
    · rw [A.outer_one i p hs,one_mul]
      rfl
    · have hn:pI (chart (i:M) p) ∉ tsupport f:=by
        intro hh
        exact hs (A.zw0 i hp (hsp hh))
      simp only [zzv f (hf.differentiable (by simp) _),
        fderiv_of_notMem_tsupport ℝ hn,zero_apply,inner_zero_right,mul_zero]
  · have hs:p ∉ tsupport (A.weight i):=fun h=>hp (A.weight_support i h)
    rw [zEz,A.ZPi i f hsp hs]
    have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp only [zaL,ho,zero_smul,zero_apply]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation
local instance Xa8:NormedAddCommGroup TF:=inferInstance
local instance Xa9:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xa6: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xa7: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xba (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xbb (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zH8 (f:A.centers→ SM.Base→ Space): ∀ p:M,CT p:=by
  classical
  exact fun p=> ∑ i:A.centers,∑ j∈ Finset.univ.erase i,
    zmZ (restore (i:M) (A.outer i) (f i ∘ pI))
      (restore (j:M) (A.outer j) (f j ∘ pI)) p
lemma ZXa (f:A.centers→ SM.Base→ Space)
    (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (hsp: ∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (A.zff f)=
      A.zba (fun i=>RM.za7 (sC ∘ f i)) +
        A.zH8 f:=by
  classical
  unfold zff
  rw [ZBk (fun i:A.centers=>
    restore (i:M) (A.outer i) (f i ∘ pI)) (fun i=>ze2 (i:M)
    (A.outer_smooth i) (A.outer_support i) ((hf i).comp pI.contDiff))]
  apply congrArg₂ (·+·) _ rfl
  funext p
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.zOA i (f i) (hf i) (hsp i)) p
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
lemma Zvk
    (f:A.centers→ SM.Base→ RM.RVec 4)
    (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (hsp: ∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (sC.symm ∘ A.zff f)=
      A.zba (fun i=>RM.za7 (f i)) +
        A.zH8 (fun i=>sC.symm ∘ f i):=by
  rw [A.zKJ]
  have hh:=A.ZXa (fun i=>sC.symm ∘ f i)
    (fun i=>sC.symm.contDiff.comp (hf i))
    (fun i=>(tsupport_comp_subset (g:=sC.symm) (map_zero _) (f i)).trans (hsp i))
  have he (i:A.centers):sC ∘ (sC.symm ∘ f i)=f i:=by
    funext x
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  simpa only [he] using hh
lemma Xa5 (f:A.centers→ SM.Base→ Space)
    (hsp: ∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base))
    (i j:A.centers) {p:M} (hp:p ∉ tsupport (A.weight i) ∩ tsupport (A.weight j)):
    zmZ (restore (i:M) (A.outer i) (f i ∘ pI))
      (restore (j:M) (A.outer j) (f j ∘ pI)) p=0:=by
  apply ZEY
  intro h
  exact hp ⟨A.zqN i (f i) (hsp i) h.1,
    A.zqN j (f j) (hsp j) h.2⟩
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff Topology
namespace SR
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zLR {χ:E→ ℝ} (hχ:Continuous χ)
    {U:Set E} (hU:IsOpen U) (hK:tsupport χ ⊆ U)
    {f g:E→ F} (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (he:EqOn f g (tsupport χ)) (m:ℕ):
    EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) (tsupport χ):=by
  have hfc:ContinuousOn (iteratedFDeriv ℝ m f) U:=by
    apply (hf.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen m hU hx).symm
  have hgc:ContinuousOn (iteratedFDeriv ℝ m g) U:=by
    apply (hg.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen m hU hx).symm
  have ho:EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) (Function.support χ):=by
    intro x hx
    have hh:f=ᶠ[𝓝 x] g:=by
      filter_upwards [hχ.isOpen_support.mem_nhds hx] with y hy
      exact he (subset_tsupport χ hy)
    exact (hh.iteratedFDeriv ℝ m).self_of_nhds
  exact ho.of_subset_closure (hfc.mono hK) (hgc.mono hK) subset_closure Subset.rfl
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zlN (i:A.centers):
    tsupport (A.zbk i)=(A.zan i:Set JP.Base):=by
  apply Subset.antisymm (A.zGW i).tsupport_subset
  rintro x ⟨p,hp,rfl⟩
  have hc:ContinuousAt (chart (i:M)) p:=
    ((chart (i:M)).continuousOn p (A.weight_support i hp)).continuousAt
      ((chart (i:M)).open_source.mem_nhds (A.weight_support i hp))
  have hh:=mem_closure_image hc hp
  apply closure_mono _ hh
  rintro y ⟨q,hq,rfl⟩
  change A.weight i q≠ 0 at hq
  have hs:=A.weight_support i (subset_tsupport (A.weight i) hq)
  change A.zbk i (chart (i:M) q)≠ 0
  simpa only [zbk,indicator_of_mem ((chart (i:M)).map_source hs),
    (chart (i:M)).left_inv hs] using hq
public def zay (i:A.centers) (F:M→ V):JP.Base→ V:=
  localize (i:M) (A.outer i) F
public def zab (i:A.centers) (F:M→ V):SM.Base→ V:=
  A.zay i F ∘ pI.symm
lemma zcx (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F):ContDiff ℝ ∞ (A.zay i F):=
  zdf (i:M) (A.outer_smooth i) (A.outer_support i) hF
lemma zbl (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F):ContDiff ℝ ∞ (A.zab i F):=
  (A.zcx i hF).comp pI.symm.contDiff
lemma zB2 (i:A.centers) (F:M→ V)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    A.zay i F x=F ((chart (i:M)).symm x):=by
  obtain ⟨p,hp,rfl⟩:=hx
  rw [zay,zsh _ _ _ (A.weight_support i hp),A.outer_one i p hp,
    (chart (i:M)).left_inv (A.weight_support i hp),one_pow,one_smul]
lemma ZWY (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) (m:ℕ)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    iteratedFDeriv ℝ m (A.zay i F) x=
      iteratedFDeriv ℝ m (F ∘ (chart (i:M)).symm) x:=by
  have hk:tsupport (A.zbk i) ⊆ (chart (i:M)).target:=by
    rw [A.zlN]
    rintro y ⟨p,hp,rfl⟩
    exact (chart (i:M)).map_source (A.weight_support i hp)
  have hg:ContDiffOn ℝ ∞ (F ∘ (chart (i:M)).symm) (chart (i:M)).target:=
    (hF.comp_contMDiffOn (zd1 (i:M))).contDiffOn
  apply zLR (A.zjk i).continuous
    (chart (i:M)).open_target hk (A.zcx i hF).contDiffOn hg
    (fun y hy=>A.zB2 i F (A.zlN i ▸ hy)) m
  rwa [A.zlN]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP WE
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZDI (i j:A.centers) (f:JP.Base→ V):
    localize (i:M) (A.outer i) (restore (j:M) (A.outer j) f)=
      fun x=>localize (i:M) (A.outer i) (A.outer j) x •
        f (transition (i:M) (j:M) x):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · simp only [localize,restore,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun h=>hj (A.outer_support j h))
      simp only [localize,restore,indicator_of_mem hi,indicator_of_notMem hj,hz,smul_zero,zero_smul]
  · simp only [localize,indicator_of_notMem hi,zero_smul]
lemma zES (i j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:JP.Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WE.WB univ s m C f→
      WE.WB univ s m (D*C)
        (localize (i:M) (A.outer i) (restore (j:M) (A.outer j) f)):=by
  let K:=(chart (i:M)) '' (tsupport (A.outer i) ∩ tsupport (A.outer j))
  have hK:IsCompact K:=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono (fun _ h=>A.outer_support i h.1))
  have hKO:K ⊆ (transition (i:M) (j:M)).source:=by
    rintro x ⟨p,hp,rfl⟩
    refine ⟨(chart (i:M)).map_source (A.outer_support i hp.1),?_⟩
    change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
    rw [(chart (i:M)).left_inv (A.outer_support i hp.1)]
    exact A.outer_support j hp.2
  obtain ⟨D,hD,hd⟩:=zC3 (V:=V)
    (transition (i:M) (j:M)).open_source hK hKO
    (zdf (i:M) (A.outer_smooth i) (A.outer_support i) (A.outer_smooth j))
    (zsi (i:M) (A.outer_support i) (A.outer j))
    (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  rw [A.ZDI]
  exact hd f s C hs hs1 hC hf hb
lemma zrb (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.WB s m C F→
      WE.WB univ s m (D*C) (A.zay i F):=by
  classical
  choose D hD hd using fun j:A.centers=>A.zES (V:=V) i j m
  refine ⟨∑ j:A.centers,D j,Finset.sum_nonneg (fun j _=>hD j),?_⟩
  intro F s C hs hs1 hC hF hb
  have he:A.zay i F=fun x=> ∑ j:A.centers,
      localize (i:M) (A.outer i)
        (restore (j:M) (A.outer j) (localize (j:M) (A.weight j) F)) x:=by
    unfold zay
    conv_lhs=>rw [← A.zGT F]
    exact zul Finset.univ _ _ _
  rw [he,Finset.sum_mul]
  apply WE.WB.finset_sum uniqueDiffOn_univ hs.le
  · intro j _
    exact (zdf (i:M) (A.outer_smooth i) (A.outer_support i)
      (ze2 (j:M) (A.outer_smooth j) (A.outer_support j)
        (zdf (j:M) (A.weight_smooth j) (A.weight_support j) hF))).contDiffOn
  · intro j _
    exact hd j _ s C hs hs1 hC
      (zdf (j:M) (A.weight_smooth j) (A.weight_support j) hF) (hb j)
lemma ziW (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.WB s m C F→
      WE.WB univ s m (D*C) (A.zab i F):=by
  obtain ⟨D,hD,hd⟩:=A.zrb (V:=V) i m
  refine ⟨D,hD,?_⟩
  intro F s C hs hs1 hC hF hb
  exact zeF pI.symm
    (A.zcx i hF) (hd F s C hs hs1 hC hF hb)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zHE (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    fderiv ℝ (A.zay i F) x=fderiv ℝ (F ∘ (chart (i:M)).symm) x:=by
  ext v
  have hh:=congrArg (fun T=>T (fun _:Fin 1=>v)) (A.ZWY i hF 1 hx)
  simpa only [iteratedFDeriv_one_apply] using hh
lemma zHD (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) {p:M} (hp:p∈ tsupport (A.weight i)):
    zbB F p=(fderiv ℝ (A.zay i F) (chart (i:M) p)).comp
      (zbB (chart (i:M)) p):=by
  have hs:=A.weight_support i hp
  have hx:=(chart (i:M)).map_source hs
  have hc:=((chart_smooth (i:M)) p hs).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hs)
  have hi:DifferentiableAt ℝ (F ∘ (chart (i:M)).symm) (chart (i:M) p):=
    (((hF.comp_contMDiffOn (zd1 (i:M))).contDiffOn).contDiffAt
      ((chart (i:M)).open_target.mem_nhds hx)).differentiableAt (by simp)
  rw [A.zHE i hF ⟨p,hp,rfl⟩]
  have he:F=ᶠ[𝓝 p] (F ∘ (chart (i:M)).symm) ∘ chart (i:M):=by
    filter_upwards [(chart (i:M)).open_source.mem_nhds hs] with q hq
    simp only [Function.comp_apply,(chart (i:M)).left_inv hq]
  unfold zbB
  rw [he.mfderiv_eq]
  change zbB ((F ∘ (chart (i:M)).symm) ∘ chart (i:M)) p=_
  have hm:=mfderiv_comp p hi.mdifferentiableAt (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  exact hm
lemma ZW2 (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) (x:JP.Base):
    (fderiv ℝ (A.zab i F) (pI x)).comp
      pI.toContinuousLinearEquiv.toContinuousLinearMap=
        fderiv ℝ (A.zay i F) x:=by
  have hh:=(((A.zcx i hF).differentiable (by simp)
    (pI.symm (pI x))).hasFDerivAt.comp (pI x)
      pI.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  simp only [LinearIsometryEquiv.symm_apply_apply] at hh
  change fderiv ℝ (A.zab i F) (pI x)=_ at hh
  rw [hh]
  ext v
  simp only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.symm_apply_apply]
lemma zB3 (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) {p:M} (hp:p∈ tsupport (A.weight i)):
    zbB F p=
      (fderiv ℝ (A.zab i F) (pI (chart (i:M) p))).comp
        (pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (zbB (chart (i:M)) p)):=by
  rw [← ContinuousLinearMap.comp_assoc,A.ZW2 i hF]
  exact A.zHD i hF hp
end SmoothingAtlas
end SR.FS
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCP: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XCQ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XCT (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XCU (p:M):NormedSpace ℝ (CT p):=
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
namespace SR.FS
open JP JP.Perturbation zae
local instance XaU:NormedAddCommGroup TF:=inferInstance
local instance XaV:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XaS: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XaT: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XaW (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XaX (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zZD {ι:Type*} [Fintype ι]
    (F:M→ Space) (f:ι→ M→ Space) (hf: ∀ i,ContMDiff pM sM ∞ (f i)):
    zbN F (∑ i,f i)=fun p=> ∑ i,zbN F (f i) p:=by
  funext p
  ext v w
  simpa only [sum_apply,zLZ] using
    ZDj F f (fun i=>((hf i) p).mdifferentiableAt (by simp)) v w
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
lemma zEq (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ (f:A.centers→ SM.Base→ RM.RVec 4),
      (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base))→
      ∀ (T:A.centers→ SM.Base→ Tensor),(∀ i,ContDiff ℝ ∞ (T i))→
      ∀ s C:ℝ,0 < s→ s≤ 1→ 0≤ C→
      (∀ i,WE.WB univ s m C
        (RM.zbA (sC ∘ A.zab i F) (f i) + T i))→
      A.TW s m (D*C)
        (zbN F (sC.symm ∘ A.zff f) + A.zba T):=by
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  refine ⟨D,hD,?_⟩
  intro F hF f hf hsp T hT s C hs hs1 hC hb
  rw [A.zD4 hF f hf hsp,← A.zh9]
  apply hd _ s C hs hs1 hC _ hb
  intro i
  apply ContDiff.add _ (hT i)
  exact contDiffOn_univ.mp (RM.zgJ isOpen_univ
    (sC.contDiff.comp (A.zbl i hF)).contDiffOn (hf i).contDiffOn)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xsv:NormedAddCommGroup TF:=inferInstance
local instance Xsw:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xsn: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xso: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XsD (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XsE (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zsp {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    A.zba (fun i y=>(A.zaY i y)^2 •
      RM.za7 (sC ∘ A.zab i F) y)=zaA F:=by
  funext p
  have he (i:A.centers):
      A.zaL A.zap i (fun y=>
        zaU ((A.zaY i (pI y))^2 •
          RM.za7 (sC ∘ A.zab i F)
            (pI y))) p=(A.weight i p)^2 • zaA F p:=by
    ext v w
    by_cases hp:p∈ (chart (i:M)).source
    · rw [A.zoq i _ hp]
      have hwgt:A.zaY i (pI (chart (i:M) p))=A.weight i p:=by
        simp only [zaY,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply,
          zbk,indicator_of_mem ((chart (i:M)).map_source hp),
          (chart (i:M)).left_inv hp]
      rw [hwgt,map_smul]
      change A.outer i p * ((A.weight i p)^2 * _)=(A.weight i p)^2 * _
      by_cases hw:A.weight i p=0
      · simp only [hw,zero_pow (by decide:2≠ 0),zero_mul,mul_zero]
      · have hsp:=subset_tsupport (A.weight i) hw
        rw [A.outer_one i p hsp,one_mul]
        congr 1
        change zaU
          (RM.za7 (sC ∘ A.zab i F)
            (pI (chart (i:M) p)))
          ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)
          ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p w)=
          zcy F p v w
        rw [zlY]
        have hd:=A.zB3 i hF hsp
        rw [A.zFH i hp] at hd
        have hv:=congrArg (fun L=>L v) hd
        have hw':=congrArg (fun L=>L w) hd
        simp only [ContinuousLinearMap.comp_apply] at hv hw'
        rw [zzv (A.zab i F)
          ((A.zbl i hF).differentiable (by simp) _)]
        exact congrArg₂ (inner ℝ) hv.symm hw'.symm
    · have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
        (fun h=>hp (A.outer_support i h))
      have hw:A.weight i p=0:=image_eq_zero_of_notMem_tsupport
        (fun h=>hp (A.weight_support i h))
      simp only [zaL,ho,hw,zero_pow (by decide:2≠ 0),zero_smul,zero_apply]
  change (∑ i:A.centers,A.zaL A.zap i _ p)=_
  simp_rw [he]
  rw [← Finset.sum_smul,A.partition,one_smul]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xqs:NormedAddCommGroup TF:=inferInstance
local instance Xqt:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xqq: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xqr: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xqu (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xqv (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZiE {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i:A.centers) (F G:M→ V):
    A.zab i (F+G)=A.zab i F + A.zab i G:=by
  funext x
  by_cases hx:pI.symm x∈ (chart (i:M)).target <;>
    simp [zab,zay,localize,hx,smul_add]
lemma zz9 {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G):
    A.zba (fun i y=>(A.zaY i y)^2 •
      RM.zbA (sC ∘ A.zab i F)
        (sC ∘ A.zab i G) y)=zbN F G:=by
  have he:=A.zsp (hF.add hG)
  rw [zwI hF hG] at he
  have hlocal:(fun i y=>(A.zaY i y)^2 •
      RM.za7 (sC ∘ A.zab i (F+G)) y)=
      (fun i y=>(A.zaY i y)^2 •
        RM.za7 (sC ∘ A.zab i F) y) +
      (fun i y=>(A.zaY i y)^2 •
        RM.zbA (sC ∘ A.zab i F)
          (sC ∘ A.zab i G) y) +
      (fun i y=>(A.zaY i y)^2 •
        RM.za7 (sC ∘ A.zab i G) y):=by
    funext i y
    rw [A.ZiE]
    have hc:sC ∘ (A.zab i F + A.zab i G)=
        fun x=>(sC ∘ A.zab i F) x +
          (sC ∘ A.zab i G) x:=by
      funext x
      exact map_add sC _ _
    rw [hc,RM.zqI
      ((sC.contDiff.comp (A.zbl i hF)).differentiable (by simp) y)
      ((sC.contDiff.comp (A.zbl i hG)).differentiable (by simp) y)]
    simp only [smul_add,Pi.add_apply]
  rw [hlocal,A.zh9,A.zh9,
    A.zsp hF,A.zsp hG] at he
  exact add_left_cancel (add_right_cancel he)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae WE
local instance XgD:NormedAddCommGroup TF:=inferInstance
local instance XgE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XgB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XgC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XgF (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XgG (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zAU (i:A.centers) (m:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ s:ℝ,0 < s→ s≤ 1→
      WE.WB univ s m C (fun x=>(A.zaY i x)^2):=by
  let C:=zal (zad (A.zan i)) 1 m
    (A.zer i)
  have hC:0≤ C:=apply_nonneg _ _
  refine ⟨2^m*C*C,by positivity,?_⟩
  intro s hs hs1
  have hb:WE.WB univ s m C (A.zaY i):=
    (zdl 1 m (A.zer i)).zdg hs.le hs1
  have hh:=hb.mul_real uniqueDiffOn_univ hs.le hC hC
    (A.zjy i).contDiffOn (A.zjy i).contDiffOn hb
  simpa only [pow_two] using hh
lemma zLt (m:ℕ) (A₀ B₀:ℝ) (hA:0≤ A₀) (hB:0≤ B₀):
    ∃ D:ℝ,0≤ D∧ ∀ (τ δ:ℝ),0 < τ→ τ≤ 1→ 0≤ δ→ δ≤ τ→
      ∀ (U V:M→ Space),ContMDiff pM sM ∞ U→
      ContMDiff pM sM ∞ V→
      A.WB τ (m+1) (A₀*(δ*τ)) U→
      A.WB τ (m+1) (B₀*δ^2) V→
      A.TW τ m (D*(δ^3/τ)) (zbN U V + zaA V):=by
  classical
  choose E hE he using fun i:A.centers=>A.ziW (V:=Space) i (m+1)
  choose Q hQ hq using fun i:A.centers=>A.zAU i m
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  let C:=fun i:A.centers=>L*E i
  let B:=fun i:A.centers=>4*2^m*(2*(C i*A₀)*(C i*B₀)+(C i*B₀)^2)
  let K:=fun i:A.centers=>2^m*Q i*B i
  have hC (i):0≤ C i:=mul_nonneg (norm_nonneg _) (hE i)
  have hB' (i):0≤ B i:=by
    have hc:=hC i
    dsimp [B]
    positivity
  have hK (i):0≤ K i:=by
    have hb:=hB' i
    have hqi:=hQ i
    dsimp [K]
    positivity
  have hsum:0≤ ∑ i,K i:=Finset.sum_nonneg (fun i _=>hK i)
  refine ⟨D*∑ i,K i,mul_nonneg hD (Finset.sum_nonneg (fun i _=>hK i)),?_⟩
  intro τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV
  have hreadU (i):=sC.contDiff.comp (A.zbl i hU)
  have hreadV (i):=sC.contDiff.comp (A.zbl i hV)
  have hbu (i):WE.WB univ τ (m+1) ((C i*A₀)*δ*τ)
      (sC ∘ A.zab i U):=by
    have hh:=(he i U τ (A₀*(δ*τ)) hτ hτ1 (by positivity) hU hbU).linear
      uniqueDiffOn_univ hτ.le (A.zbl i hU).contDiffOn
      sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  have hbv (i):WE.WB univ τ (m+1) ((C i*B₀)*δ^2)
      (sC ∘ A.zab i V):=by
    have hh:=(he i V τ (B₀*δ^2) hτ hτ1 (by positivity) hV hbV).linear
      uniqueDiffOn_univ hτ.le (A.zbl i hV).contDiffOn
      sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T:=fun i x=>RM.zbA
      (sC ∘ A.zab i U) (sC ∘ A.zab i V) x +
      RM.za7 (sC ∘ A.zab i V) x
  have hT (i):ContDiff ℝ ∞ (T i):=contDiffOn_univ.mp
    ((RM.zgJ isOpen_univ (hreadU i).contDiffOn
      (hreadV i).contDiffOn).add (RM.zlg isOpen_univ (hreadV i).contDiffOn))
  have hbT (i):WE.WB univ τ m (B i*(δ^3/τ)) (T i):=by
    exact RM.zB9 isOpen_univ hτ hδ hδτ
      (mul_nonneg (hC i) hA) (mul_nonneg (hC i) hB)
      (hreadU i).contDiffOn (hreadV i).contDiffOn (hbu i) (hbv i)
  have hprod (i):WE.WB univ τ m
      ((∑ j,K j)*(δ^3/τ)) (fun x=>(A.zaY i x)^2 • T i x):=by
    have hh:=(hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (hB' i) (by positivity))
      ((A.zjy i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*(δ^3/τ))=K i*(δ^3/τ):=by dsimp [K]; ring
      _≤ (∑ j,K j)*(δ^3/τ):=mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i)) (by positivity)
  have hout:=hd (fun i x=>(A.zaY i x)^2 • T i x) τ
    ((∑ i,K i)*(δ^3/τ)) hτ hτ1 (by positivity)
    (fun i=>((A.zjy i).pow 2).smul (hT i)) hprod
  have heq:A.zba (fun i x=>(A.zaY i x)^2 • T i x)=
      zbN U V + zaA V:=by
    have ht:(fun i x=>(A.zaY i x)^2 • T i x)=
        (fun i x=>(A.zaY i x)^2 • RM.zbA
          (sC ∘ A.zab i U) (sC ∘ A.zab i V) x) +
        (fun i x=>(A.zaY i x)^2 •
          RM.za7 (sC ∘ A.zab i V) x):=by
      funext i x
      exact smul_add _ _ _
    rw [ht,A.zh9,A.zz9 hU hV,A.zsp hV]
  rw [heq] at hout
  convert hout using 1
  ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xrw:NormedAddCommGroup TF:=inferInstance
local instance Xrx:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xru: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xrv: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xry (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xrz (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
include A
lemma zgL {F:M→ Space} (hF:ContMDiff pM sM ∞ F):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zaA F p)):=by
  rw [← A.zsp hF]
  apply A.zmn
  intro i
  apply ((A.zjy i).pow 2).smul
  exact contDiffOn_univ.mp (RM.zlg isOpen_univ
    (sC.contDiff.comp (A.zbl i hF)).contDiffOn)
lemma zn7 {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zbN F G p)):=by
  rw [← A.zz9 hF hG]
  apply A.zmn
  intro i
  apply ((A.zjy i).pow 2).smul
  exact contDiffOn_univ.mp (RM.zgJ isOpen_univ
    (sC.contDiff.comp (A.zbl i hF)).contDiffOn
    (sC.contDiff.comp (A.zbl i hG)).contDiffOn)
lemma zia {T S: ∀ p:M,CT p}
    (hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p)))
    (hS:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (S p)))
    {s C D:ℝ} {m:ℕ} (hs:0≤ s)
    (hbT:A.TW s m C T) (hbS:A.TW s m D S):
    A.TW s m (C+D) (T+S):=by
  intro i
  change WE.WB univ s m (C+D) (A.zcd A.zap i (T+S))
  rw [A.zIt]
  exact (hbT i).add uniqueDiffOn_univ hs
    (A.zgW A.zap A.zb1 i hT).contDiffOn
    (A.zgW A.zap A.zb1 i hS).contDiffOn (hbS i)
end SmoothingAtlas
end SR.FS
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zM9 {f g:SM.Base→ ℝ} {x:SM.Base}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    zaz (f+g) x=zaz f x + zaz g x:=by
  unfold zaz
  rw [fderiv_add hf hg]
  rfl
lemma zNb {f g:SM.Base→ ℝ} {x:SM.Base}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    zaz (f-g) x=zaz f x - zaz g x:=by
  unfold zaz
  rw [fderiv_sub hf hg]
  rfl
lemma zqB {f:SM.Base→ ℝ} {x:SM.Base}
    (hf:DifferentiableAt ℝ f x) (c:ℝ):
    zaz (c • f) x=c • zaz f x:=by
  unfold zaz
  rw [fderiv_const_smul hf]
  rfl
lemma zvF (q p:M) (ξ:SM.Base)
    {a:M} (hap:a∈ (ccV p).source) (haq:a∈ (ccV q).source):
    DifferentiableAt ℝ (zdH q ξ ∘ (ccV p).symm) (ccV p a):=by
  have hx:=znM q p hap haq
  have ht:=((zi0 q p) _ hx).contDiffAt
    ((zbL q p).open_source.mem_nhds hx)
  exact (za5 ξ).differentiableAt.comp _ (ht.differentiableAt (by simp))
lemma ZkP (q r p:M) (ξ υ:SM.Base) (c d:ℝ)
    {a:M} (hap:a∈ (ccV p).source)
    (haq:a∈ (ccV q).source) (har:a∈ (ccV r).source):
    zaz (((c • zdH q ξ) + (d • zdH r υ)) ∘ (ccV p).symm)
      (ccV p a)=
      c • zcE q p ξ a + d • zcE r p υ a:=by
  have hq:=zvF q p ξ hap haq
  have hr:=zvF r p υ hap har
  change zaz ((c • (zdH q ξ ∘ (ccV p).symm)) +
    (d • (zdH r υ ∘ (ccV p).symm))) (ccV p a)=_
  rw [zM9 (hq.const_smul c) (hr.const_smul d),
    zqB hq c,zqB hr d]
  rfl
lemma ZkQ (q r p:M) (ξ υ:SM.Base) (c d:ℝ)
    {a:M} (hap:a∈ (ccV p).source)
    (haq:a∈ (ccV q).source) (har:a∈ (ccV r).source):
    zaz (((c • zdH q ξ) - (d • zdH r υ)) ∘ (ccV p).symm)
      (ccV p a)=
      c • zcE q p ξ a - d • zcE r p υ a:=by
  have hq:=zvF q p ξ hap haq
  have hr:=zvF r p υ hap har
  change zaz ((c • (zdH q ξ ∘ (ccV p).symm)) -
    (d • (zdH r υ ∘ (ccV p).symm))) (ccV p a)=_
  rw [zNb (hq.const_smul c) (hr.const_smul d),
    zqB hq c,zqB hr d]
  rfl
end SR
end
section
open scoped ContDiff
namespace SR.JP
open zbi
lemma ZCD {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (w:List (Fin 2)) (a:Fin 4):
    ContDiff ℝ ∞ (fun z:Base × ℝ=>jet (fun p=>G p + z.2 • H p) w a z.1):=by
  have he:(fun z:Base × ℝ=>jet (fun p=>G p + z.2 • H p) w a z.1)=
      fun z=>jet G w a z.1 + z.2 * jet H w a z.1:=by
    funext z
    rw [jet_add hG (hH.const_smul z.2),zui hH]
  rw [he]
  exact ((zim hG w a).comp contDiff_fst).add
    (contDiff_snd.mul ((zim hH w a).comp contDiff_fst))
lemma ZEn {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (fun z:Base × ℝ=>lowJet (fun p=>G p + z.2 • H p) z.1):=by
  have he:(fun z:Base × ℝ=>lowJet (fun p=>G p + z.2 • H p) z.1)=
      fun z=>lowJet G z.1 + z.2 • zeE H z.1:=by
    funext z
    exact zwX hG hH z.2 z.1
  rw [he]
  exact ((zep hG).comp contDiff_fst).add
    (contDiff_snd.smul ((ztb hH).comp contDiff_fst))
namespace zbi
lemma ZCH {G:Fin 4→ Base→ Space} {H:Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hH:ContDiff ℝ ∞ H)
    (i:Fin 4) (w:List (Fin 2)) (a:Fin 4):
    ContDiff ℝ ∞ (fun z:Base × ℝ=>jet (zeS G H z.2 i) w a z.1):=by
  by_cases hi:i=0
  · subst i
    simpa only [ztd] using ZCD (hG 0) hH w a
  · simpa only [zyd G H _ hi,Function.comp_def] using (zim (hG i) w a).comp contDiff_fst
lemma zKN {G:Fin 4→ Base→ Space} {H:Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hH:ContDiff ℝ ∞ H)
    {e:zbi} (he:e.zam Set.univ) (θ:ℝ):
    ContDiff ℝ ∞ (fun z:Base × ℝ=>e.eval (zeS G H z.2) (z.1,θ)):=by
  induction e with
  | coeff c=>
    have hc:ContDiff ℝ ∞ c:=contDiffOn_univ.mp (by simpa only [zam,Set.univ_prod_univ] using he)
    have hh:=hc.comp ((ZEn (hG 0) hH).prodMk (contDiff_const (c:=θ)))
    simpa only [eval,ztd,Function.comp_def] using hh
  | atom i w a e ih=>
    exact (ZCH hG hH i w a).mul (ih he)
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
end zbi
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.zbi
lemma ZiA {G:Fin 4→ Base→ Space} {H:Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hH:ContDiff ℝ ∞ H) (t:ℝ):
    ∀ i,ContDiff ℝ ∞ (zeS G H t i):=by
  intro i
  by_cases hi:i=0
  · subst i
    rw [ztd]
    exact (hG 0).add (hH.const_smul t)
  · rw [zyd G H t hi]
    exact hG i
lemma ZWV (G:Fin 4→ Base→ Space) (H:Base→ Space) (t s:ℝ):
    zeS (zeS G H t) H s=zeS G H (t + s):=by
  funext i p
  by_cases hi:i=0
  · simp only [zeS,hi,↓reduceIte,add_smul]
    abel
  · simp only [zeS,hi,↓reduceIte]
lemma Zux {O:Set LowJet} (hO:IsOpen O)
    {G:Fin 4→ Base→ Space} (hG: ∀ i,ContDiff ℝ ∞ (G i))
    {e:zbi} (he:e.zam O) (j:Fin 3) (t:ℝ) (z:Base × ℝ)
    (hQ:lowJet (zeS G (G j.succ) t 0) z.1∈ O):
    HasDerivAt (fun s:ℝ=>e.eval (zeS G (G j.succ) s) z)
      ((e.differentiate j).eval (zeS G (G j.succ) t) z) t:=by
  have hd:=zDS hO (ZiA hG (hG j.succ) t) he j z hQ
  rw [zyd G (G j.succ) t (Fin.succ_ne_zero j)] at hd
  have hd':HasDerivAt
      (fun s:ℝ=>e.eval (zeS (zeS G (G j.succ) t) (G j.succ) s) z)
      ((e.differentiate j).eval (zeS G (G j.succ) t) z) (t - t):=by
    simpa only [sub_self] using hd
  have hs:=hd'.comp_sub_const t t
  have heq:(fun s=>e.eval (zeS (zeS G (G j.succ) t) (G j.succ) (s - t)) z)=
      (fun s=>e.eval (zeS G (G j.succ) s) z):=by
    funext s
    rw [ZWV]
    congr 2
    ring
  rw [← heq]
  exact hs
end SR.JP.zbi
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma ZMP {f:ℝ→ E} (hf:ContDiff ℝ ∞ f):
    taylorWithinEval f 2 (uIcc (0:ℝ) 1) 0 1=
      f 0 + deriv f 0 + (1 / 2:ℝ) • iteratedDeriv 2 f 0:=by
  have hi (k:ℕ):iteratedDerivWithin k f (uIcc (0:ℝ) 1) 0=iteratedDeriv k f 0:=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
      ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (by simp)
  rw [show 2=1 + 1 from rfl,taylorWithinEval_succ,taylorWithinEval_succ,
    taylor_within_zero_eval,hi 1,hi 2]
  norm_num
lemma zVc {f:ℝ→ E} (hf:ContDiff ℝ ∞ f):
    f 1 - f 0 - deriv f 0 - (1 / 2:ℝ) • iteratedDeriv 2 f 0=
      ∫ t in (0:ℝ)..1,((1 - t) ^ 2 / 2) • iteratedDeriv 3 f t:=by
  have ht:=taylor_integral_remainder (f:=f) (n:=2) (x₀:=0) (x:=1)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  rw [ZMP hf] at ht
  have hi:(∫ t in (0:ℝ)..1,((1 - t) ^ 2 / (Nat.factorial 2:ℝ)) •
      iteratedDerivWithin 3 f (uIcc (0:ℝ) 1) t)=
      ∫ t in (0:ℝ)..1,((1 - t) ^ 2 / 2) • iteratedDeriv 3 f t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
      ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ht]
    norm_num
  rw [hi] at ht
  convert ht using 1
  abel
lemma XgH {f:ℝ→ E} (hf:ContDiff ℝ ∞ f) {M:ℝ} (hM:0≤ M)
    (hderiv: ∀ t∈ Icc (0:ℝ) 1,‖iteratedDeriv 3 f t‖ ≤ M):
    ‖f 1 - f 0 - deriv f 0 - (1 / 2:ℝ) • iteratedDeriv 2 f 0‖ ≤ M / 2:=by
  rw [zVc hf]
  have hbound:‖∫ t in (0:ℝ)..1,((1 - t) ^ 2 / 2) • iteratedDeriv 3 f t‖ ≤
      (M / 2) * |1 - 0| :=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht':t∈ Icc (0:ℝ) 1:=by
      simpa using uIoc_subset_uIcc ht
    have hweight:(1 - t) ^ 2 / 2≤ (1 / 2:ℝ):=by nlinarith [ht'.1,ht'.2]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤ (1 - t) ^ 2 / 2)]
    calc
      _≤ ((1 - t) ^ 2 / 2) * M:=mul_le_mul_of_nonneg_left (hderiv t ht') (by positivity)
      _≤ (1 / 2:ℝ) * M:=mul_le_mul_of_nonneg_right hweight hM
      _=M / 2:=by ring
  simpa using hbound
end SR
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR.zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def zj3 (n:ℕ) (F:P × ℝ→ E) (z:P × ℝ):P [×n]→L[ℝ] E:=
  iteratedFDeriv ℝ n (fun p=>F (p,z.2)) z.1
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma ZbD {F:P × ℝ→ E} (n:ℕ)
    (h:ContDiff ℝ ∞ (zj3 n F)):
    zj3 (n + 1) F=fun z=>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n + 1)=>P) E).symm
        (zkO (zj3 n F) z):=by
  funext z
  change (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n + 1)=>P) E).symm
    (fderiv ℝ (fun p=>zj3 n F (p,z.2)) z.1)=_
  rw [(zM1 h z.1 z.2).fderiv]
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma Zq8 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (n:ℕ):
    ContDiff ℝ ∞ (zj3 n F):=by
  induction n with
  | zero=>
    exact (continuousMultilinearCurryFin0 ℝ P E).symm.contDiff.comp hF
  | succ n ih=>
    rw [ZbD n ih]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n + 1)=>P) E).symm.contDiff.comp
      (zy6 ih)
lemma ZCh {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (a b:ℝ) (n:ℕ) (p:P):
    iteratedFDeriv ℝ n (fun q=> ∫ t in a..b,F (q,t)) p=
      ∫ t in a..b,zj3 n F (p,t):=by
  induction n generalizing p with
  | zero=>
    let L:E→L[ℝ] (P [×0]→L[ℝ] E):=
      (continuousMultilinearCurryFin0 ℝ P E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    change L (∫ t in a..b,F (p,t))= ∫ t in a..b,L (F (p,t))
    exact (L.intervalIntegral_comp_comm
      ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)).symm
  | succ n ih=>
    let L:(P→L[ℝ] P [×n]→L[ℝ] E)→L[ℝ] (P [×(n + 1)]→L[ℝ] E):=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n + 1)=>P) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hFn:=Zq8 hF n
    have he:iteratedFDeriv ℝ n (fun q=> ∫ t in a..b,F (q,t))=
        fun q=> ∫ t in a..b,zj3 n F (q,t):=funext ih
    change L (fderiv ℝ (iteratedFDeriv ℝ n (fun q=> ∫ t in a..b,F (q,t))) p)=_
    rw [he,(zzQ hFn a b p).fderiv]
    have hInt:IntervalIntegrable (fun t=>zkO (zj3 n F) (p,t))
        volume a b:=((zy6 hFn).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    rw [← L.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr
    intro t _
    exact (congrFun (ZbD n hFn) (p,t)).symm
end SR.zfg
namespace SR.WE
open zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma ZXO {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    {U:Set P} (hU:IsOpen U) {s C:ℝ} (hs:0 < s) (m:ℕ) (a b:ℝ)
    (hb: ∀ j≤ m,∀ p∈ U,∀ t∈ Set.uIcc a b,
      s ^ j * ‖zj3 j F (p,t)‖ ≤ C):
    WB U s m (C * |b - a|) (fun p=> ∫ t in a..b,F (p,t)):=by
  have hI:=zoL hF a b
  intro j hj p hp
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((hI.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hp,
    ZCh hF]
  have hn:‖∫ t in a..b,zj3 j F (p,t)‖ ≤ C / s ^ j * |b - a| :=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    exact (le_div_iff₀ (pow_pos hs j)).mpr (by
      simpa only [mul_comm] using hb j hj p hp t (Set.uIoc_subset_uIcc ht))
  calc
    s ^ j * ‖∫ t in a..b,zj3 j F (p,t)‖ ≤
        s ^ j * (C / s ^ j * |b - a|):=
      mul_le_mul_of_nonneg_left hn (pow_nonneg hs.le j)
    _=C * |b - a| :=by field_simp [hs.ne']
end SR.WE
end
section
open Set MeasureTheory
open scoped ContDiff
universe u
namespace SR.zyt
open zha zfg WE
variable {A E:Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zi7:ℕ→ (A × ℝ→ E)→ A × ℝ→ E
  | 0,F=>F
  | j + 1,F=>zhZ (zi7 j F)
lemma zFo {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (j:ℕ):
    ContDiff ℝ ∞ (zi7 j F):=by
  induction j with
  | zero=>exact hF
  | succ j ih=>exact zJD ih
lemma ZHQ {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (j:ℕ) (p:A) (t:ℝ):
    zi7 j F (p,t)=iteratedDeriv j (fun r=>F (p,r)) t:=by
  induction j generalizing t with
  | zero=>rfl
  | succ j ih=>
    change zhZ (zi7 j F) (p,t)=_
    rw [← (zji (zFo hF j) p t).deriv]
    have he:(fun r=>zi7 j F (p,r))=iteratedDeriv j (fun r=>F (p,r)):=funext ih
    rw [he,← iteratedDeriv_succ]
public def ztR (F:A × ℝ→ E) (p:A):E:=
  F (p,1) - F (p,0) - zi7 1 F (p,0) - (1 / 2:ℝ) • zi7 2 F (p,0)
lemma Zts {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (ztR F):=
  (((hF.comp (contDiff_id.prodMk contDiff_const)).sub
    (hF.comp (contDiff_id.prodMk contDiff_const))).sub
    ((zFo hF 1).comp (contDiff_id.prodMk contDiff_const))).sub
    (((zFo hF 2).comp (contDiff_id.prodMk contDiff_const)).const_smul (1 / 2:ℝ))
variable [CompleteSpace E]
lemma zVb {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p:A):
    ztR F p= ∫ t in (0:ℝ)..1,((1 - t) ^ 2 / 2) • zi7 3 F (p,t):=by
  have hslice:ContDiff ℝ ∞ (fun t=>F (p,t)):=hF.comp (contDiff_const.prodMk contDiff_id)
  simp only [ztR,ZHQ hF,iteratedDeriv_one]
  exact zVc hslice
variable [FiniteDimensional ℝ A]
lemma ZXu {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    {U:Set A} (hU:IsOpen U) {s M:ℝ} (hs:0 < s) (hM:0≤ M) (m:ℕ)
    (hb: ∀ j≤ m,∀ p∈ U,∀ t∈ Icc (0:ℝ) 1,
      s ^ j * ‖zj3 j (zi7 3 F) (p,t)‖ ≤ M):
    WB U s m (M / 2) (ztR F):=by
  let R:A × ℝ→ E:=fun z=>((1 - z.2) ^ 2 / 2) • zi7 3 F z
  have hJ:=zFo hF 3
  have hR:ContDiff ℝ ∞ R:=
    (((contDiff_const.sub contDiff_snd).pow 2).div_const 2).smul hJ
  have hi:=ZXO (C:=M / 2) hR hU hs m 0 1
  have hbound:WB U s m ((M / 2) * |1 - 0|) (fun p=> ∫ t in (0:ℝ)..1,R (p,t)):=by
    apply hi
    intro j hj p hp t ht
    have htp:t∈ Icc (0:ℝ) 1:=by simpa using ht
    have hpart:zj3 j R (p,t)=
        ((1 - t) ^ 2 / 2) • zj3 j (zi7 3 F) (p,t):=by
      change iteratedFDeriv ℝ j (fun q=>((1 - t) ^ 2 / 2) • zi7 3 F (q,t)) p=_
      exact iteratedFDeriv_const_smul_apply'
        (((hJ.comp (contDiff_id.prodMk contDiff_const)).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    rw [hpart,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤ (1 - t) ^ 2 / 2)]
    have hw:(1 - t) ^ 2 / 2≤ (1 / 2:ℝ):=by nlinarith [htp.1,htp.2]
    calc
      _=((1 - t) ^ 2 / 2) * (s ^ j * ‖zj3 j (zi7 3 F) (p,t)‖):=by ring
      _≤ ((1 - t) ^ 2 / 2) * M:=mul_le_mul_of_nonneg_left (hb j hj p hp t htp) (by positivity)
      _≤ (1 / 2:ℝ) * M:=mul_le_mul_of_nonneg_right hw hM
      _=M / 2:=by ring
  have he:(fun p=> ∫ t in (0:ℝ)..1,R (p,t))=ztR F:=by
    funext p
    exact (zVb hF p).symm
  simpa only [he,sub_zero,abs_one,mul_one] using hbound
end SR.zyt
end
section
open scoped ContDiff
namespace SR.JP
open zbi zyt zha
public def zkC (G H:Base→ Space):Fin 4→ Base→ Space:=
  Fin.cases G (fun _=>H)
lemma ztU {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H):
    ∀ i,ContDiff ℝ ∞ (zkC G H i):=by
  intro i
  refine Fin.cases hG (fun _=>hH) i
lemma zVH (G H:Base→ Space) (j:Fin 3):zkC G H j.succ=H:=rfl
lemma zKp {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {e:zbi} (he:e.zam Set.univ) (j:Fin 3) (θ:ℝ) (z:Base × ℝ):
    zhZ (fun x:Base × ℝ=>e.eval (zeS (zkC G H) H x.2) (x.1,θ)) z=
      (e.differentiate j).eval (zeS (zkC G H) H z.2) (z.1,θ):=by
  have hs:=zKN (ztU hG hH) hH he θ
  have hd:=Zux isOpen_univ (ztU hG hH) he j z.2
    (z.1,θ) (Set.mem_univ _)
  simp only [zVH] at hd
  exact (zji hs z.1 z.2).unique hd
namespace Expression
public def zpD (e:Expression) (G H:Base→ Space) (θ:ℝ):Base × ℝ→ ℝ:=
  fun z=>(zdS e).eval (zeS (zkC G H) H z.2) (z.1,θ)
lemma zHY {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    ContDiff ℝ ∞ (e.zpD G H θ):=
  zKN (ztU hG hH) hH (zGI he) θ
lemma zQ8 {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    zi7 1 (e.zpD G H θ)=
      fun z=>(e.variations 0).eval (zeS (zkC G H) H z.2) (z.1,θ):=by
  funext z
  exact zKp hG hH (zGI he) 0 θ z
lemma zQ9 {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    zi7 2 (e.zpD G H θ)=
      fun z=>(e.variations 1).eval (zeS (zkC G H) H z.2) (z.1,θ):=by
  change zhZ (zi7 1 (e.zpD G H θ))=_
  rw [zQ8 he hG hH]
  funext z
  exact zKp hG hH (e.zmr isOpen_univ he 0) 1 θ z
lemma zRa {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    zi7 3 (e.zpD G H θ)=
      fun z=>(e.variations 2).eval (zeS (zkC G H) H z.2) (z.1,θ):=by
  change zhZ (zi7 2 (e.zpD G H θ))=_
  rw [zQ9 he hG hH]
  funext z
  exact zKp hG hH (e.zmr isOpen_univ he 1) 2 θ z
end Expression
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.Expression
open zbi zyt zfg WE
lemma Zj4 (e:Expression) (G H:Base→ Space) (θ:ℝ) (z:Base × ℝ):
    e.zpD G H θ z=e.eval (fun p=>G p + z.2 • H p) (z.1,θ):=by
  rw [zpD,zMO,ztd]
  rfl
public def zh8 (e:Expression) (G H:Base→ Space) (θ:ℝ) (p:Base):ℝ:=
  e.eval (fun q=>G q + H q) (p,θ) - e.eval G (p,θ) - e.variation G H (p,θ) -
    (1 / 2:ℝ) * (e.variations 1).eval (zkC G H) (p,θ)
lemma zKf {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    ztR (e.zpD G H θ)=e.zh8 G H θ:=by
  funext p
  unfold ztR zh8
  rw [zQ8 he hG hH,zQ9 he hG hH]
  simp only [Zj4,one_smul,zero_smul,add_zero,zQn]
  rw [e.ZyZ isOpen_univ he (ztU hG hH) (p,θ) (Set.mem_univ _)]
  rfl
lemma XFX {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ) (p:Base):
    e.zh8 G H θ p=
      ∫ t in (0:ℝ)..1,((1 - t) ^ 2 / 2) *
        (e.variations 2).eval (zeS (zkC G H) H t) (p,θ):=by
  rw [← zKf he hG hH θ]
  rw [zVb (zHY he hG hH θ),zRa he hG hH]
  rfl
lemma ZX4 {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ)
    {U:Set Base} (hU:IsOpen U) {s M:ℝ} (hs:0 < s) (hM:0≤ M) (m:ℕ)
    (hb: ∀ j≤ m,∀ p∈ U,∀ t∈ Set.Icc (0:ℝ) 1,
      s ^ j * ‖zj3 j
        (fun z:Base × ℝ=>(e.variations 2).eval (zeS (zkC G H) H z.2) (z.1,θ))
        (p,t)‖ ≤ M):
    WB U s m (M / 2) (e.zh8 G H θ):=by
  rw [← zKf he hG hH θ]
  apply ZXu (zHY he hG hH θ) hU hs hM m
  simpa only [zRa he hG hH] using hb
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP
open zbi
lemma Zfu (e:Expression) {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (z:Base × ℝ):
    (e.variations 1).eval (zkC G H) z=
      (e.variations 1).eval ![G,H,H,0] z:=by
  have hd:zc9 2 (e.variations 1) 0:=by simpa using e.ztc 1 2
  have hh:=hd.zD6 (ztU hG hH) 0 z
  have hf:zj9 (zkC G H) 2 0= ![G,H,H,0]:=by
    funext i p
    fin_cases i
    · rfl
    · rfl
    · rfl
    · simp [zj9]
  rw [hf,pow_zero,one_mul] at hh
  exact hh.symm
lemma ZNV (e:Expression) (G:Base→ Space)
    {H K:Base→ Space} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (J:Base→ Space) (z:Base × ℝ):
    (e.variations 1).eval ![G,(fun x=>H x + K x),J,0] z=
      (e.variations 1).eval ![G,H,J,0] z + (e.variations 1).eval ![G,K,J,0] z:=by
  have hj:(fun w a p=>(jet (fun x=>H x + K x) w a p:ℂ))=
      (fun w a p=>(jet H w a p:ℂ)) + (fun w a p=>(jet K w a p:ℂ)):=by
    funext w a p
    simp only [jet_add hH hK,Complex.ofReal_add,Pi.add_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← zsL,← zsL,
    ← zsL,hj,zF4]
lemma ZNW (e:Expression) (G:Base→ Space)
    (J:Base→ Space) {H K:Base→ Space} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (z:Base × ℝ):
    (e.variations 1).eval ![G,J,(fun x=>H x + K x),0] z=
      (e.variations 1).eval ![G,J,H,0] z + (e.variations 1).eval ![G,J,K,0] z:=by
  have hj:(fun w a p=>(jet (fun x=>H x + K x) w a p:ℂ))=
      (fun w a p=>(jet H w a p:ℂ)) + (fun w a p=>(jet K w a p:ℂ)):=by
    funext w a p
    simp only [jet_add hH hK,Complex.ofReal_add,Pi.add_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← zsL,← zsL,
    ← zsL,hj,zA4]
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
public def zb5 {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (t:ℝ):SM.Base→ zae.Tensor:=
  fun p k=> ∑ l,ε ^ (l.val + 1) * (P k l).eval G (pI.symm p,t)
public def zfk {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space):SM.Base→ zae.Tensor:=
  RM.za7 (G ∘ pI.symm) + zb5 P ε G 0
public def zwd {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4):SM.Base→ zae.Tensor:=
  RM.za7 X + zc5 P ε G X 0
public def zmF {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4):SM.Base→ zae.Tensor:=
  fun p k=> ∑ l,ε ^ (l.val + 1) *
    (P k l).zh8 G (X ∘ pI) 0 (pI.symm p)
lemma Zsb {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (ε:ℝ) {G:Base→ Space} {X:RM.RField 4}
    (hG:ContDiff ℝ ∞ G) (hX:ContDiff ℝ ∞ X):
    zfk P ε (fun x=>G x + X (pI x)) -
      zfk P ε G=
      zcU P ε G X + zwd P ε G X +
        zmF P ε G X:=by
  have hf:(fun x=>G x + X (pI x)) ∘ pI.symm=
      fun p=>(G ∘ pI.symm) p + X p:=by
    funext p
    simp only [Function.comp_apply,pI.apply_symm_apply]
  funext p k
  simp only [zfk,Pi.sub_apply,Pi.add_apply,hf]
  rw [RM.zqI
    ((hG.comp pI.symm.contDiff).differentiable (by simp) p)
    (hX.differentiable (by simp) p)]
  simp only [zcU,zeY,zwd,
    zc5,zb5,zmF,
    linearized,Pi.add_apply,Expression.zh8]
  simp only [Zfu _ hG (hX.comp pI.contDiff),
    mul_sub,Finset.sum_sub_distrib,Function.comp_apply]
  ring
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
public def zrL {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X Y:RM.RField 4):SM.Base→ zae.Tensor:=
  fun p k=>RM.zbA X Y p k + RM.za7 Y p k +
    (∑ l,ε ^ (l.val + 1) * (1 / 2:ℝ) *
      (((P k l).variations 1).eval ![G,X ∘ pI,Y ∘ pI,0]
        (pI.symm p,0) +
       ((P k l).variations 1).eval ![G,Y ∘ pI,X ∘ pI,0]
        (pI.symm p,0))) +
    zc5 P ε G Y 0 p k
lemma zUm {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {X Y:RM.RField 4}
    (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y):
    zcU P ε G (X + Y)=
      zcU P ε G X + zcU P ε G Y:=by
  have ha:X + Y=(fun x=>X x + Y x):=rfl
  have hc:(X + Y) ∘ pI=
      (fun x=>(X ∘ pI) x + (Y ∘ pI) x):=rfl
  funext p k
  simp only [zcU,Pi.add_apply,zeY,
    RM.zme]
  rw [hc,zZJ _ ε G (hX.comp pI.contDiff)
    (hY.comp pI.contDiff),ha,
    RM.zN3 (hX.differentiable (by simp) p) (hY.differentiable (by simp) p)]
  ring
lemma zUn {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {X Y:RM.RField 4}
    (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y):
    zwd P ε G (X + Y)=
      zwd P ε G X + zrL P ε G X Y:=by
  have hx:=hX.comp pI.contDiff
  have hy:=hY.comp pI.contDiff
  have ha:X + Y=(fun x=>X x + Y x):=rfl
  have hc:(X + Y) ∘ pI=
      (fun x=>(X ∘ pI) x + (Y ∘ pI) x):=rfl
  funext p k
  simp only [zwd,Pi.add_apply,zrL]
  rw [ha,RM.zqI (hX.differentiable (by simp) p) (hY.differentiable (by simp) p)]
  simp only [Pi.add_apply,zc5]
  rw [← ha,hc]
  simp_rw [ZNV _ G hx hy,
    ZNW _ G _ hx hy]
  simp only [mul_add,Finset.sum_add_distrib]
  ring_nf
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
lemma Zrx {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space):
    zcU P ε G 0=0:=by
  funext p
  exact zJM P ε G (by simp)
lemma ztK {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (a:Finset ι) (X:ι→ RM.RField 4) (hX: ∀ i,ContDiff ℝ ∞ (X i)):
    zcU P ε G (fun p=> ∑ i∈ a,X i p)=
      fun p=> ∑ i∈ a,zcU P ε G (X i) p:=by
  classical
  induction a using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    change zcU P ε G 0=0
    exact Zrx P ε G
  | @insert i a hi ih=>
    have hs:ContDiff ℝ ∞ (fun p=> ∑ j∈ a,X j p):=ContDiff.sum fun j _=>hX j
    simp only [Finset.sum_insert hi]
    change zcU P ε G (X i + fun p=> ∑ j∈ a,X j p)=_
    rw [zUm P ε G (hX i) hs,ih]
    rfl
lemma ztJ {n:ℕ} {O:Set LowJet} {U:Set Base}
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {X:RM.RField 4} (hX:ContDiff ℝ ∞ X)
    (hXs:tsupport X ⊆ (zad K:Set SM.Base)) (ε:ℝ):
    ContDiff ℝ ∞ (zcU P ε G X):=by
  let Xs:zah (F:=Fin 4→ ℝ) (zad K):=
    ContDiffMapSupportedIn.of_support_subset hX (subset_closure.trans hXs)
  let Xp:=Zdu pI K Xs
  have hp:ContDiff ℝ ∞ (zeY P ε G X 0):=by
    apply contDiff_pi.mpr
    intro k
    have hs:ContDiff ℝ ∞ (fun x=> ∑ l,ε ^ (l.val + 1) * (P k l).variation G Xp (x,0)):=
      ContDiff.sum (s:=Finset.univ) (fun l _=>
      contDiff_const.mul ((P k l).Ziy hO hU K.isCompact.isClosed hKU
        (hP k l) hG Xp.contDiff hQ Xp.tsupport_subset 0))
    exact hs.comp pI.symm.contDiff
  exact (contDiffOn_univ.mp (RM.zgJ isOpen_univ
    (hG.comp pI.symm.contDiff).contDiffOn hX.contDiffOn)).add hp
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.JP.Perturbation
open WE zae
lemma zt3 {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (φ:ι→ Base→ ℝ) (K:ι→ Compacts Base)
    {τ:ℝ} {s:ℝ≥0} (c: ∀ i,zau P ε G hG (φ i) (K i) τ s)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (f: ∀ i,zah (F:=zbg) (zad (K i))) (q:ℕ):
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧
      tsupport X ⊆ ⋃ i,(zad (K i):Set SM.Base)∧
      (∀ m,SR.WE.WB Set.univ τ m (∑ i,(c i).size (f i) q m) X)∧
      (∀ m,SR.WE.WB Set.univ τ m (∑ i,(c i).residual (f i) q m)
        (fun x=>zcU P ε G X x +
          ∑ i,zav.displacement τ (zaB (φ i)) (f i) x)):=by
  classical
  choose X hsm hsp hb hr using fun i=>(c i).Zw6 hτ hs hτs hs1 hε hsmall (f i) q
  refine ⟨(fun p=> ∑ i,X i p),ContDiff.sum (fun i _=>hsm i),?_,?_,?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i=>(zad (K i)).isCompact.isClosed)
    intro p hp
    by_contra hn
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport (fun hx=>hn (Set.mem_iUnion.mpr ⟨i,hsp i hx⟩))
  · intro m
    exact WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _=>(hsm i).contDiffOn) (fun i _=>hb i m)
  · intro m
    have he:(fun x=>zcU P ε G (fun p=> ∑ i,X i p) x +
        ∑ i,zav.displacement τ (zaB (φ i)) (f i) x)=
        (fun x=> ∑ i,(zcU P ε G (X i) x +
          zav.displacement τ (zaB (φ i)) (f i) x)):=by
      rw [ztK P ε G Finset.univ X hsm]
      funext x
      exact Finset.sum_add_distrib.symm
    rw [he]
    apply WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _=> ?_) (fun i _=>hr i m)
    exact ((ztJ (c i).openO (c i).openU P (c i).smoothP hG
      (c i).mapsG (K i) (c i).supportU (hsm i) (hsp i) ε).add
      (contDiffOn_univ.mp (RM.zjq
        (((c i).smoothPhase.comp pI.symm.contDiff).contDiffOn)
        (f i).contDiff.contDiffOn τ))).contDiffOn
end SR.JP.Perturbation
end
section
open scoped NNReal ContDiff
namespace SR.JP.Perturbation.zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:TopologicalSpace.Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def za0 (q m:ℕ):ℕ:=m + (q + 1) * (zat P + 1)
public def zfO (q m:ℕ):ℝ:=
  (m.factorial:ℝ) * 2 ^ m * SM.zoW 4 (zat P) c.C c.D q m * c.J m ^ m
public def zjE (q m:ℕ):ℝ:=
  zd6 m (c.J m) (c.J (m + 1)) * 2 ^ m *
    zch.zdi (zat P + 1) c.κ c.κ q m
lemma zsV (q m:ℕ):0≤ c.zfO q m:=by
  have hj:0≤ c.J m:=zero_le_one.trans (c.oneLEJ m)
  exact mul_nonneg (mul_nonneg (by positivity)
    (SM.zLe 4 (zat P) c.C c.D c.nonnegC q m)) (pow_nonneg hj _)
lemma zQM (m:ℕ):0≤ c.κ m:=
  (SM.zhv m (c.nonnegC m)).trans (le_max_left _ _)
lemma zBr (q m:ℕ):0≤ c.zjE q m:=by
  exact mul_nonneg (mul_nonneg (zjc m
    (zero_le_one.trans (c.oneLEJ m)) (zero_le_one.trans (c.oneLEJ (m + 1)))) (by positivity))
    (zch.zoy c.zQM c.zQM q m)
lemma zxM (f:zah (F:=zae.zbg) (zad K)) (q m:ℕ):
    c.size f q m=c.zfO q m * c.norm f (za0 (P:=P) q m):=by
  unfold size zfO za0
  ring
lemma zxA (f:zah (F:=zae.zbg) (zad K)) (q m:ℕ):
    c.residual f q m=(τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      c.zjE q m * c.norm f (za0 (P:=P) q m):=by
  unfold residual zjE za0
  rw [zch.zIm]
  ring
lemma ZRe {a A:ℝ} (_ha:0≤ a)
    (f:zah (F:=zae.zbg) (zad K)) (q m:ℕ)
    (hb:c.norm f (za0 (P:=P) q m)≤ a * A):
    c.size f q m≤ a * (c.zfO q m * A):=by
  rw [c.zxM]
  calc
    _≤ c.zfO q m * (a * A):=mul_le_mul_of_nonneg_left hb (c.zsV q m)
    _=_:=by ring
lemma ZO7 {a A:ℝ} (hη:0≤ τ / s + ε / τ ^ zaK P)
    (f:zah (F:=zae.zbg) (zad K)) (q m:ℕ)
    (hb:c.norm f (za0 (P:=P) q m)≤ a * A):
    c.residual f q m≤ a * (τ / s + ε / τ ^ zaK P) ^ (q + 1) * (c.zjE q m * A):=by
  rw [c.zxA]
  calc
    _≤ (τ / s + ε / τ ^ zaK P) ^ (q + 1) * c.zjE q m * (a * A):=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (pow_nonneg hη _) (c.zBr q m))
    _=_:=by ring
end SR.JP.Perturbation.zau
end
section
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae
lemma zpW {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (G:Base→ Space) (X:RM.RField 4):
    zcU P 0 G X=
      RM.zbA (G ∘ pI.symm) X:=by
  funext x k
  simp [zcU,zeY,linearized]
namespace zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:TopologicalSpace.Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
lemma zxN (f:zah (F:=zbg) (zad K)) (q m:ℕ):
    0≤ c.size f q m:=by
  rw [c.zxM]
  exact mul_nonneg (c.zsV q m) (apply_nonneg _ _)
lemma zOt (hη:0≤ τ/s + ε/τ^zaK P)
    (f:zah (F:=zbg) (zad K)) (q m:ℕ):
    0≤ c.residual f q m:=by
  rw [c.zxA]
  exact mul_nonneg (mul_nonneg (pow_nonneg hη _) (c.zBr q m)) (apply_nonneg _ _)
end zau
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XbJ:NormedAddCommGroup TF:=inferInstance
local instance XbK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XbH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XbI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XbL (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XbM (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zaj (i:A.centers) (F:M→ Space):JP.Base→ JP.Space:=
  sC ∘ A.zay i F
lemma za3 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):ContDiff ℝ ∞ (A.zaj i F):=
  sC.contDiff.comp (A.zcx i hF)
omit [CompactSpace M] in
lemma zei (i:A.centers) (F:M→ Space):
    A.zaj i F ∘ pI.symm=sC ∘ A.zab i F:=rfl
lemma Zk1
    {n:A.centers→ ℕ} {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression):
    ∃ Dv Dt:ℕ→ ℝ,(∀ m,0≤ Dv m)∧(∀ m,0≤ Dt m)∧
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
        (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
        (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
        {τ:ℝ} {s:ℝ≥0}
        (c: ∀ i j,zau (P i) 0 (A.zaj i F)
          (A.za3 i hF) (φ i j) (K i j) τ s),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ i j,(zad (K i j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),∀ q:ℕ,
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (Dv m * ∑ i:A.centers,∑ j,(c i j).size (target i j) q m) W)∧
        (∀ m,A.TW τ m
          (Dt m * ∑ i:A.centers,∑ j,(c i j).residual (target i j) q m)
          (zbN F (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  choose Dv hDv hv using fun m=>A.ztf (V:=RM.RVec 4) m
  choose Dt hDt ht using fun m=>A.zEq m
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro F hF φ K τ s c hτ hs hτs hs1 hK target q
  have hsmall (i:A.centers):τ/s + (0:ℝ)/τ^zaK (P i)≤ 1:=by
    simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
  choose X hX hsupport hsize hres using fun i:A.centers=>
    zt3 (P i) 0 (A.za3 i hF) (φ i) (K i) (c i)
      hτ hs hτs hs1 (le_refl 0) (hsmall i) (target i) q
  have hsp (i:A.centers):tsupport (X i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hsupport i hx)
    exact hK i j hj
  let T:A.centers→ SM.Base→ Tensor:=fun i x=> ∑ j,
    zav.displacement τ (zaB (φ i j)) (target i j) x
  have hT (i:A.centers):ContDiff ℝ ∞ (T i):=by
    apply ContDiff.sum
    intro j _
    exact contDiffOn_univ.mp (RM.zjq
      ((c i j).smoothPhase.comp pI.symm.contDiff).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hsz (i:A.centers) (m:ℕ):0≤ ∑ j,(c i j).size (target i j) q m:=
    Finset.sum_nonneg (fun j _=>(c i j).zxN (target i j) q m)
  have hrr (i:A.centers) (m:ℕ):0≤ ∑ j,(c i j).residual (target i j) q m:=
    Finset.sum_nonneg (fun j _=>(c i j).zOt
      (by simpa only [zero_div,add_zero] using (div_nonneg hτ.le hs.le)) (target i j) q m)
  refine ⟨A.zff X,A.ztg X hX,?_,?_⟩
  · intro m
    apply hv m X τ (∑ i:A.centers,∑ j,(c i j).size (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _=>hsz i m)) hX
    intro i
    exact (hsize i m).mono_const (Finset.single_le_sum (fun k _=>hsz k m) (Finset.mem_univ i))
  · intro m
    apply ht m F hF X hX hsp T hT τ (∑ i:A.centers,∑ j,(c i j).residual (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _=>hrr i m))
    intro i
    have hr:=hres i m
    simp_rw [zpW,A.zei] at hr
    exact hr.mono_const (Finset.single_le_sum (fun k _=>hrr k m) (Finset.mem_univ i))
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM
lemma Zxi (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {p:Base} (hp:p∈ e.source):
    ∃ d:OpenPartialHomeomorph Base Base,p∈ d.source∧
      (d:Base→ Base)=e∧d.source ⊆ e.source∧d.target ⊆ e.target∧
      ContDiff ℝ ∞ d∧ContDiff ℝ ∞ d.symm:=by
  obtain ⟨B,hB,_,_,hEq⟩:=znl e.open_target hi.contMDiffOn (e.map_source hp)
  have hN:{y:Base | B y=e.symm y} ∩ e.target∈ 𝓝 (e p):=
    inter_mem hEq (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨V,hV,hVo,hVp⟩:=mem_nhds_iff.mp hN
  have hvEq {y:Base} (hy:y∈ V):B y=e.symm y:=(hV hy).1
  let d:OpenPartialHomeomorph Base Base:={
    toFun:=e
    invFun:=B
    source:=e.source ∩ e ⁻¹' V
    target:=e.target ∩ V
    map_source':=fun x hx=>⟨e.map_source hx.1,hx.2⟩
    map_target':=by
      intro y hy
      rw [hvEq hy.2]
      refine ⟨e.map_target hy.1,?_⟩
      change e (e.symm y)∈ V
      simpa only [e.right_inv hy.1] using hy.2
    left_inv':=by
      intro x hx
      rw [hvEq hx.2]
      exact e.left_inv hx.1
    right_inv':=by
      intro y hy
      rw [hvEq hy.2]
      exact e.right_inv hy.1
    open_source:=e.open_source.inter (hVo.preimage he.continuous)
    open_target:=e.open_target.inter hVo
    continuousOn_toFun:=he.continuous.continuousOn
    continuousOn_invFun:=hB.contDiff.continuous.continuousOn
  }
  exact ⟨d,⟨hp,hVp⟩,rfl,fun _ h=>h.1,fun _ h=>h.1,he,hB.contDiff⟩
lemma zWt {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {p:Base} (hp:zaz φ p≠ 0):
    ∃ e:OpenPartialHomeomorph Base Base,p∈ e.source∧
      (∀ x,(e x).1=φ x)∧ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm:=by
  obtain ⟨e,hep,hphase,he,hi⟩:=zKZ hφ hp
  obtain ⟨d,hdp,hde,_,_,hd,hdi⟩:=Zxi e he hi hep
  exact ⟨d,hdp,fun x=>by rw [hde]; exact hphase x,hd,hdi⟩
end SR.zai
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM RM
lemma zNa {φ:Base→ ℝ} {f:Base→ Base}
    (hφ:ContDiff ℝ ∞ φ) (hf:ContDiff ℝ ∞ f) (p:Base):
    zaz (φ ∘ f) p=zc6 (fderiv ℝ f p) (zaz φ (f p)):=by
  unfold zaz
  rw [fderiv_comp p (hφ.differentiable (by simp) _) (hf.differentiable (by simp) _)]
  change ((fderiv ℝ φ (f p)) ((fderiv ℝ f p) dx),
    (fderiv ℝ φ (f p)) ((fderiv ℝ f p) dy))=_
  conv_lhs=>rw [← zuJ φ (f p)]
  rfl
lemma zLP (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target):
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)=ContinuousLinearMap.id ℝ Base:=by
  have hh:e ∘ e.symm=ᶠ[𝓝 y] id:=by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  rw [← fderiv_comp y (he.differentiable (by simp) _) (hi.differentiable (by simp) _),
    hh.fderiv_eq,fderiv_id]
lemma zsd (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target):
    Function.Injective (fderiv ℝ e.symm y):=by
  have hh:=zLP e he hi hy
  intro u v huv
  have h:=congrArg (fderiv ℝ e (e.symm y)) huv
  change ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) u=
    ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) v at h
  simpa only [hh,ContinuousLinearMap.id_apply] using h
lemma zY3 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=φ x) {y:Base} (hy:y∈ e.target):
    zc6 (fderiv ℝ e.symm y) (zaz φ (e.symm y))=dx:=by
  have hh:φ ∘ e.symm=ᶠ[𝓝 y] Prod.fst:=by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    change φ (e.symm z)=z.1
    rw [← hphase,e.right_inv hz]
  rw [← zNa hφ hi]
  unfold zaz
  rw [hh.fderiv_eq,fderiv_fst]
  rfl
lemma zN7 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=φ x)
    (hImm: ∀ x∈ e.source,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ e.source,Good (zak F x) (zaz φ x)):
    zb6 (F ∘ e.symm) e.target:=by
  refine ⟨e.open_target,?_,?_⟩
  · intro y hy
    apply zfX
    rw [fderiv_comp y (hF.differentiable (by simp) _) (hi.differentiable (by simp) _)]
    exact (hImm _ (e.map_target hy)).comp (zsd e he hi hy)
  · intro y hy
    have hD:=zfX (fderiv ℝ F (e.symm y)) (hImm _ (e.map_target hy))
    have hdet:zbJ (fderiv ℝ e.symm y)≠ 0:=
      zkz e.open_target e.open_source
        hi.contDiffOn he.contDiffOn (fun _ hz=>e.map_target hz) (fun z hz=>e.right_inv hz) hy
    have hq:=zNn hF hi (zaz φ (e.symm y)) y hD hdet
    rw [zY3 hφ e hi hphase hy] at hq
    have hn:zaF (zak (F ∘ e.symm) y) dy≠ 0:=by
      simp only [dx,neg_zero] at hq
      change zaF (zak (F ∘ e.symm) y) (0,1)≠ 0
      rw [hq]
      exact smul_ne_zero (pow_ne_zero 2 hdet) (hgood _ (e.map_target hy)).2
    change zaf (F ∘ e.symm) dy dy y≠ 0
    rw [zsP (hF.comp hi)]
    exact hn
end SR.zai
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM RM
lemma zv7 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ):
    Continuous (zaz φ):=by
  exact ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous.prodMk
    ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
lemma Zws {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) {p:Base}
    (hImm:Function.Injective (fderiv ℝ F p))
    (hgood:Good (zak F p) (zaz φ p)):
    ∃ (d:OpenPartialHomeomorph Base Base) (KE KV Ω:Set Base),
      p∈ d.source∧(∀ x,(d x).1=φ x)∧
      ContDiff ℝ ∞ d∧ContDiff ℝ ∞ d.symm∧
      IsCompact KE∧IsCompact KV∧d.source ⊆ KE∧d.target ⊆ KV∧KV ⊆ Ω∧
      zb6 (F ∘ d.symm) Ω:=by
  have hD:=zfX (fderiv ℝ F p) hImm
  have hde: ∀ᶠ x in 𝓝 p,
      NF.gramDet (zaa dx F x) (zaa dy F x)≠ 0:=
    (zy7 hF).continuousAt.eventually_ne hD
  have hge:=zua (zv4 hF p hD).continuousAt
    (zv7 hφ).continuousAt hgood
  obtain ⟨U,hUs,hU,hpU⟩:=mem_nhds_iff.mp (hde.and hge)
  obtain ⟨e₀,hep,hphase,he₀,hi₀⟩:=zWt hφ hgood.1
  let e:=e₀.restrOpen U hU
  have hep':p∈ e.source:=⟨hep,hpU⟩
  have he:ContDiff ℝ ∞ e:=he₀
  have hi:ContDiff ℝ ∞ e.symm:=hi₀
  have hdom:zb6 (F ∘ e.symm) e.target:=
    zN7 hF hφ e he hi hphase
      (fun x hx=>zmP _ (hUs hx.2).1)
      (fun x hx=>(hUs hx.2).2)
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp e.open_source p hep'
  let V:=Metric.ball p (r/2)
  let KE:=Metric.closedBall p (r/2)
  have hKE:IsCompact KE:=isCompact_closedBall p (r/2)
  have hKEe:KE ⊆ e.source:=
    (Metric.closedBall_subset_ball (by linarith:r/2 < r)).trans hball
  let d:=e.restrOpen V Metric.isOpen_ball
  let KV:=e '' KE
  have hKV:IsCompact KV:=hKE.image he.continuous
  refine ⟨d,KE,KV,e.target,?_,hphase,he,hi,hKE,hKV,?_,?_,?_,hdom⟩
  · exact ⟨hep',Metric.mem_ball_self (by linarith)⟩
  · intro x hx
    exact Metric.ball_subset_closedBall hx.2
  · intro y hy
    refine ⟨d.symm y,?_,?_⟩
    · exact Metric.ball_subset_closedBall (d.map_target hy).2
    · exact d.right_inv hy
  · rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hKEe hx)
end SR.zai
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.RM
open SM zai
public def zqS (J:zeL):Fin 3→ RVec 4:=
  ![zaQ (J 0) (J 1) (J 2),zaQ (J 0) (J 1) (J 3),
    zaQ (J 0) (J 1) (J 4)]
@[simp] lemma XDJ (F:RField 4) (p:Base):
    zqS (zbY F p)=zak F p:=rfl
lemma zJw {J:zeL}
    (hJ:NF.gramDet (J 0) (J 1)≠ 0):
    ContDiffAt ℝ ∞ zqS J:=by
  have hslot (i:Fin 5):ContDiffAt ℝ ∞ (fun K:zeL=>K i) J:=
    (ContinuousLinearMap.proj i:zeL→L[ℝ] RVec 4).contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact zgI (hslot 0) (hslot 1) (hslot 2) hJ
  · exact zgI (hslot 0) (hslot 1) (hslot 3) hJ
  · exact zgI (hslot 0) (hslot 1) (hslot 4) hJ
public def zLv:Set (zeL × Base):=
  {z | NF.gramDet (z.1 0) (z.1 1)≠ 0∧Good (zqS z.1) z.2}
lemma ZCa:IsOpen zLv:=by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hd:Continuous (fun w:zeL × Base=>
      NF.gramDet (w.1 0) (w.1 1)):=by
    unfold NF.gramDet dotProduct
    fun_prop
  have hb:ContinuousAt (fun w:zeL × Base=>zqS w.1) z:=
    (zJw hz.1).continuousAt.comp continuous_fst.continuousAt
  exact (hd.continuousAt.eventually_ne hz.1).and
    (zua hb continuous_snd.continuousAt hz.2)
lemma ZoZ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:TopologicalSpace.Compacts Base)
    (hImm: ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ (K:Set Base),Good (zak F p) (zaz φ p)):
    ∃ ε:ℝ,0 < ε∧ ∀ G:RField 4,
      (∀ p∈ (K:Set Base),‖zbY G p - zbY F p‖ < ε)→
      ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ G p)∧
        Good (zak G p) (zaz φ p):=by
  let J:Base→ zeL × Base:=fun p=>(zbY F p,zaz φ p)
  have hJ:Continuous J:=(zrG hF).continuous.prodMk (zv7 hφ)
  have hc:IsCompact (J '' (K:Set Base)):=K.isCompact.image hJ
  have hj:J '' (K:Set Base) ⊆ zLv:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨zfX _ (hImm p hp),hgood p hp⟩
  obtain ⟨ε,hε,he⟩:=hc.exists_thickening_subset_open ZCa hj
  refine ⟨ε,hε,?_⟩
  intro G hGF p hp
  have hdist:dist (zbY G p,zaz φ p) (J p) < ε:=by
    dsimp only [J]
    rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg)]
    simpa only [dist_eq_norm] using hGF p hp
  have hmem:(zbY G p,zaz φ p)∈ zLv:=
    he (Metric.mem_thickening_iff.mpr ⟨J p,mem_image_of_mem J hp,hdist⟩)
  exact ⟨zmP _ hmem.1,hmem.2⟩
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM zai WE
lemma zy9 {F G:RField 4} (hF:ContDiff ℝ ∞ F)
    (hG:ContDiff ℝ ∞ G) (v:Base):
    zaa v (F-G)=zaa v F - zaa v G:=by
  funext p
  simp only [zaa,fderiv_sub (hF.differentiable (by simp) p)
    (hG.differentiable (by simp) p),sub_apply,Pi.sub_apply]
lemma zGm {F G:RField 4} (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
    zbY (F-G)=zbY F - zbY G:=by
  have hx:=zy9 hF hG dx
  have hy:=zy9 hF hG dy
  have hxx:=zy9 (zbK hF dx)
    (zbK hG dx) dx
  have hxy:=zy9 (zbK hF dy)
    (zbK hG dy) dx
  have hyy:=zy9 (zbK hF dy)
    (zbK hG dy) dy
  funext p i
  fin_cases i <;> simp [zbY,hx,hy,hxx,hxy,hyy]
lemma zMA {F:RField 4} (hF:ContDiff ℝ ∞ F) {C:ℝ} (hC:0≤ C)
    (hb:SR.WE.WB univ 1 2 C F) (p:Base):‖zbY F p‖ ≤ C:=by
  have h1 (v:Base) (hv:‖v‖ =1):SR.WE.WB univ 1 1 C (zaa v F):=by
    change SR.WE.WB univ 1 1 C (fun x=>fderiv ℝ F x v)
    simpa only [hv,div_one,one_mul] using hb.directional isOpen_univ zero_lt_one hF.contDiffOn v
  have h2 (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      ‖zaa v (zaa w F) p‖ ≤ C:=by
    have hd:=(h1 w hw).directional isOpen_univ zero_lt_one
      (zbK hF w).contDiffOn v
    simpa only [zaa,hv,div_one,one_mul] using hd.norm_le (mem_univ p)
  have hx:‖dx‖ =1:=by simp [dx]
  have hy:‖dy‖ =1:=by simp [dy]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact (h1 dx hx).norm_le (mem_univ p)
  · exact (h1 dy hy).norm_le (mem_univ p)
  · exact h2 dx dx hx hx
  · exact h2 dx dy hx hy
  · exact h2 dy dy hy hy
lemma ZoX {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:TopologicalSpace.Compacts Base)
    (hImm: ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ (K:Set Base),Good (zak F p) (zaz φ p)):
    ∃ ε:ℝ,0 < ε∧ ∀ (G:RField 4),ContDiff ℝ ∞ G→
      ∀ C:ℝ,0≤ C→ C < ε→ SR.WE.WB univ 1 2 C (G-F)→
      ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ G p)∧
        Good (zak G p) (zaz φ p):=by
  obtain ⟨ε,hε,he⟩:=ZoZ hF hφ K hImm hgood
  refine ⟨ε,hε,?_⟩
  intro G hG C hC hCε hb
  apply he G
  intro p _
  have hp:=zMA (hG.sub hF) hC hb p
  change ‖zbY (G-F) p‖ ≤ C at hp
  rw [zGm hG hF] at hp
  exact hp.trans_lt hCε
end SR.RM
end
section
open Set Filter TopologicalSpace
open scoped ContDiff Topology
namespace SR.zai
open SM RM
public structure zhX (F:RField 4) (φ:Base→ ℝ) where
  chart:OpenPartialHomeomorph Base Base
  phase: ∀ x,(chart x).1=φ x
  smooth:ContDiff ℝ ∞ chart
  smoothInverse:ContDiff ℝ ∞ chart.symm
  sourceCompact:Compacts Base
  targetCompact:Compacts Base
  domain:Set Base
  sourceBound:chart.source ⊆ sourceCompact
  targetBound:chart.target ⊆ targetCompact
  targetInside:(targetCompact:Set Base) ⊆ domain
  good:zb6 (F ∘ chart.symm) domain
lemma Zwr {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) {p:Base}
    (hImm:Function.Injective (fderiv ℝ F p))
    (hgood:Good (zak F p) (zaz φ p)):
    ∃ c:zhX F φ,p∈ c.chart.source:=by
  obtain ⟨d,KE,KV,Ω,hp,hphase,he,hi,hKE,hKV,hsource,htarget,hinside,hdom⟩:=
    Zws hF hφ hImm hgood
  exact ⟨⟨d,hphase,he,hi,⟨KE,hKE⟩,⟨KV,hKV⟩,Ω,hsource,htarget,hinside,hdom⟩,hp⟩
lemma Zyo {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Compacts Base)
    (hImm: ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ (K:Set Base),Good (zak F p) (zaz φ p)):
    ∃ (t:Finset K) (c:t→ zhX F φ),
      (K:Set Base) ⊆ ⋃ i:t,(c i).chart.source:=by
  classical
  choose c hc using fun p:K=>Zwr hF hφ (hImm p p.property) (hgood p p.property)
  have hcover:(K:Set Base) ⊆ ⋃ p:K,(c p).chart.source:=by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hc ⟨p,hp⟩⟩
  obtain ⟨t,ht⟩:=K.isCompact.elim_finite_subcover (fun p:K=>(c p).chart.source)
    (fun p=>(c p).chart.open_source) hcover
  refine ⟨t,fun i=>c i.val,?_⟩
  intro p hp
  obtain ⟨i,hit,hi⟩:=mem_iUnion₂.mp (ht hp)
  exact mem_iUnion.mpr ⟨⟨i,hit⟩,hi⟩
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zeX {V Ω K:Set E}
    (hV:IsOpen V) (hΩ:IsOpen Ω) (hK:IsCompact K)
    (hVK:V ⊆ K) (hKΩ:K ⊆ Ω) {f:E→ F}
    (hf:ContDiffOn ℝ ∞ f Ω) (m:ℕ):
    ∃ C:ℝ,1≤ C∧ ∀ s:ℝ,0≤ s→ s≤ 1→ WB V s m C f:=by
  obtain ⟨C,hC,hb⟩:=zjm hΩ.uniqueDiffOn hK hKΩ hf m
  refine ⟨C,hC,?_⟩
  intro s hs hs1 j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j hV hx]
  have hh:=hb j hj x (hVK hx)
  rw [iteratedFDerivWithin_of_isOpen j hΩ (hKΩ (hVK hx))] at hh
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs hs1)).trans hh
end SR.WE
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SM
open RM WE
public def zCm:Set (TwoJet 4):=
  {J | gramDet (J 0) (J 1)≠ 0∧
    zf0 (J 0) (J 1) (J 4) ⬝ᵥ zf0 (J 0) (J 1) (J 4)≠ 0}
lemma zQ4:LowJet.Domain zCm:=by
  refine ⟨?_,fun _ h=>h.1,fun _ h=>h.2⟩
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hs (i:Fin 5):ContDiffAt ℝ ∞ (fun K:TwoJet 4=>K i) J:=
    (ContinuousLinearMap.proj i:TwoJet 4→L[ℝ] Ambient 4).contDiff.contDiffAt
  have hd:=LowJet.zv2 (hs 0) (hs 1)
  have hn:=LowJet.zv3 (hs 0) (hs 1) (hs 4) hJ.1
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((LowJet.zd2 hn hn).continuousAt.eventually_ne hJ.2)
public def zjo:zeL→L[ℝ] TwoJet 4:=
  ContinuousLinearMap.pi fun i=>(zlQ 4).comp (ContinuousLinearMap.proj i)
public def Zqm:zeL→ₗᵢ[ℝ] TwoJet 4 where
  toLinearMap:=zjo.toLinearMap
  norm_map' J:=by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg J)).mpr
      intro i
      exact (zMx (J i)).trans_le (norm_le_pi_norm J i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (zjo J))).mpr
      intro i
      exact (zMx (J i)).symm.trans_le (norm_le_pi_norm (zjo J) i)
lemma zTu {J:zeL}
    (hD:NF.gramDet (J 0) (J 1)≠ 0)
    (hB:zaQ (J 0) (J 1) (J 4)≠ 0):
    zjo J∈ zCm:=by
  constructor
  · change gramDet (complexify (J 0)) (complexify (J 1))≠ 0
    rw [zrA]
    exact Complex.ofReal_ne_zero.mpr hD
  · change zf0 (complexify (J 0)) (complexify (J 1)) (complexify (J 4)) ⬝ᵥ
      zf0 (complexify (J 0)) (complexify (J 1)) (complexify (J 4))≠ 0
    rw [← ztB,znG]
    exact Complex.ofReal_ne_zero.mpr ((dotProduct_self_eq_zero).not.mpr hB)
lemma zHx {F:RField 4} (hF:ContDiff ℝ ∞ F):
    twoJet (fun p=>complexify (F p))=zjo ∘ zbY F:=by
  have hfirst (v:Base):zaa v (fun p=>complexify (F p))=
      fun p=>complexify (zaa v F p):=by
    funext p
    exact znJ (hF.differentiable (by simp) p) v
  have hsecond (v w:Base):zaa v (fun p=>complexify (zaa w F p))=
      fun p=>complexify (zaa v (zaa w F) p):=by
    funext p
    exact znJ ((zbK hF w).differentiable (by simp) p) v
  funext p i
  fin_cases i
  · change zaa dx (fun p=>complexify (F p)) p=complexify (zaa dx F p)
    exact congrFun (hfirst dx) p
  · change zaa dy (fun p=>complexify (F p)) p=complexify (zaa dy F p)
    exact congrFun (hfirst dy) p
  · change zaa dx (zaa dx (fun p=>complexify (F p))) p=
      complexify (zaa dx (zaa dx F) p)
    rw [hfirst dx]
    exact congrFun (hsecond dx dx) p
  · change zaa dx (zaa dy (fun p=>complexify (F p))) p=
      complexify (zaa dx (zaa dy F) p)
    rw [hfirst dy]
    exact congrFun (hsecond dx dy) p
  · change zaa dy (zaa dy (fun p=>complexify (F p))) p=
      complexify (zaa dy (zaa dy F) p)
    rw [hfirst dy]
    exact congrFun (hsecond dy dy) p
lemma zS8 {U:Set Base} (hU:IsOpen U)
    {Ω K:Set zeL} (hΩ:zyu Ω) (hK:IsCompact K) (hKΩ:K ⊆ Ω)
    (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (F:RField 4) (s C:ℝ),0 < s→ 1≤ C→
      ContDiff ℝ ∞ F→ MapsTo (zbY F) U K→
      WB U s m C (zbY F)→
      zbX (fun p=>complexify (F p)) U s m
        ((m.factorial:ℝ) * D * C^m):=by
  have hKc:IsCompact (zjo '' K):=hK.image zjo.continuous
  have hKo:zjo '' K ⊆ zCm:=by
    rintro _ ⟨J,hJ,rfl⟩
    exact zTu (hΩ.determinant J (hKΩ hJ)) (hΩ.good J (hKΩ hJ))
  obtain ⟨D,hD,hd⟩:=ZpD hU
    zQ4 hKc hKo m
  refine ⟨D,hD,?_⟩
  intro F s C hs hC hF hFK hb
  apply hd (fun p=>complexify (F p)) s C hs hC (zfV hF).contDiffOn
  · intro p hp
    rw [zHx hF]
    exact mem_image_of_mem zjo (hFK hp)
  · rw [zHx hF]
    exact zCb hU.uniqueDiffOn (zrG hF).contDiffOn hb Zqm
end SR.SM
end
section
open Set
open scoped ContDiff
namespace SR.RM
open SM WE
public def zCn:Set zeL:=
  {J | NF.gramDet (J 0) (J 1)≠ 0∧zaQ (J 0) (J 1) (J 4)≠ 0}
lemma zCo:zyu zCn:=by
  refine ⟨?_,fun _ h=>h.1,fun _ h=>h.2⟩
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hs (i:Fin 5):ContDiffAt ℝ ∞ (fun K:zeL=>K i) J:=
    (ContinuousLinearMap.proj i:zeL→L[ℝ] RVec 4).contDiff.contDiffAt
  have hd:Continuous (fun K:zeL=>NF.gramDet (K 0) (K 1)):=by
    unfold NF.gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((zgI (hs 0) (hs 1) (hs 4) hJ.1).continuousAt.eventually_ne hJ.2)
lemma zS7 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (K:TopologicalSpace.Compacts Base)
    (hD: ∀ p∈ (K:Set Base),
      NF.gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ p∈ (K:Set Base),zgw F p≠ 0):
    ∃ (ε:ℝ) (Q:Set zeL),0 < ε∧IsCompact Q∧Q ⊆ zCn∧
      ∀ G:RField 4,(∀ p∈ (K:Set Base),‖zbY G p - zbY F p‖ < ε)→
        MapsTo (zbY G) K Q:=by
  let J:=zbY F '' (K:Set Base)
  have hJ:IsCompact J:=K.isCompact.image (zrG hF).continuous
  have hJa:J ⊆ zCn:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hD p hp,hB p hp⟩
  obtain ⟨ε,hε,he⟩:=hJ.exists_cthickening_subset_open zCo.isOpen hJa
  refine ⟨ε,Metric.cthickening ε J,hε,hJ.cthickening,he,?_⟩
  intro G hGF p hp
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  exact ⟨zbY F p,mem_image_of_mem _ hp,by simpa only [dist_eq_norm] using hGF p hp⟩
lemma zb6.XH8 {F:RField 4}
    (hF:ContDiff ℝ ∞ F) {Ω U:Set Base} (h:zb6 F Ω)
    (hU:IsOpen U) (K:TopologicalSpace.Compacts Base)
    (hUK:U ⊆ K) (hKΩ:(K:Set Base) ⊆ Ω) (m:ℕ):
    ∃ ε D:ℝ,0 < ε∧1≤ D∧ ∀ (G:RField 4) (s C:ℝ),
      ContDiff ℝ ∞ G→
      (∀ p∈ (K:Set Base),‖zbY G p - zbY F p‖ < ε)→
      0 < s→ 1≤ C→ WB U s m C (zbY G)→
      zbX (fun p=>complexify (G p)) U s m
        ((m.factorial:ℝ) * D * C^m):=by
  obtain ⟨ε,Q,hε,hQ,hQa,hclose⟩:=zS7 hF K
    (fun p hp=>h.determinant p (hKΩ hp)) (fun p hp=>h.good p (hKΩ hp))
  obtain ⟨D,hD,hd⟩:=zS8 hU zCo hQ hQa m
  refine ⟨ε,D,hε,hD,?_⟩
  intro G s C hG hGF hs hC hb
  exact hd G s C hs hC hG (fun p hp=>hclose G hGF (hUK hp)) hb
end SR.RM
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR.RM
open SM WE
lemma ZFS {U:Set Base} (hU:IsOpen U) {F:RField 4}
    (hF:ContDiff ℝ ∞ F) {C:ℝ} (hC:0≤ C)
    (hb:WB U 1 2 C F) {p:Base} (hp:p∈ U):
    ‖zbY F p‖ ≤ C:=by
  have h1 (v:Base) (hv:‖v‖ =1):WB U 1 1 C (zaa v F):=by
    change WB U 1 1 C (fun x=>fderiv ℝ F x v)
    simpa only [hv,div_one,one_mul] using hb.directional hU zero_lt_one hF.contDiffOn v
  have h2 (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      ‖zaa v (zaa w F) p‖ ≤ C:=by
    have hd:=(h1 w hw).directional hU zero_lt_one (zbK hF w).contDiffOn v
    simpa only [zaa,hv,div_one,one_mul] using hd.norm_le hp
  have hx:‖dx‖ =1:=by simp [dx]
  have hy:‖dy‖ =1:=by simp [dy]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact (h1 dx hx).norm_le hp
  · exact (h1 dy hy).norm_le hp
  · exact h2 dx dx hx hx
  · exact h2 dx dy hx hy
  · exact h2 dy dy hy hy
lemma Zp3 {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (K:Compacts Base):
    ∃ D:ℝ,1≤ D∧ ∀ (F:RField 4),ContDiff ℝ ∞ F→ ∀ C:ℝ,
      0≤ C→ SR.WE.WB univ 1 2 C F→
      ∀ p∈ (K:Set Base),‖zbY (F ∘ T) p‖ ≤ D*C:=by
  obtain ⟨r,hr⟩:=K.isCompact.isBounded.subset_ball (0:Base)
  obtain ⟨B,hB,hb⟩:=zeX Metric.isOpen_ball isOpen_univ
    (isCompact_closedBall (0:Base) r) Metric.ball_subset_closedBall (subset_univ _)
    hT.contDiffOn 2
  let D:ℝ:=((2:ℕ).factorial:ℝ)*B^2
  have hD:1≤ D:=by dsimp [D]; nlinarith [sq_nonneg (B-1)]
  refine ⟨D,hD,?_⟩
  intro F hF C hC hFC p hp
  have hcoord (j:ℕ) (_:1≤ j) (hj:j≤ 2) (x:Base)
      (hx:x∈ Metric.ball (0:Base) r):
      ‖iteratedFDerivWithin ℝ j T (Metric.ball (0:Base) r) x‖ ≤ B:=by
    simpa only [one_pow,one_mul] using hb 1 zero_le_one le_rfl j hj x hx
  have hc:=hFC.zgY Metric.isOpen_ball.uniqueDiffOn uniqueDiffOn_univ
    zero_lt_one le_rfl hB hC hT.contDiffOn hF.contDiffOn (mapsTo_univ _ _) hcoord
  have hn:=ZFS Metric.isOpen_ball (hF.comp hT) (by positivity) hc (hr hp)
  simpa only [D,mul_assoc,mul_left_comm,mul_comm] using hn
end SR.RM
namespace SR.zai
open SM RM WE
lemma zhX.Zia {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (c:zhX F φ):
    ∃ (ρ:ℝ) (Q:Set zeL),0 < ρ∧IsCompact Q∧Q ⊆ zCn∧
      ∀ (G:RField 4),ContDiff ℝ ∞ G→ ∀ C:ℝ,0≤ C→ C < ρ→
      SR.WE.WB univ 1 2 C (G-F)→
      MapsTo (zbY (G ∘ c.chart.symm)) c.chart.target Q∧
        zb6 (G ∘ c.chart.symm) c.chart.target:=by
  obtain ⟨ε,Q,hε,hQ,hQa,hclose⟩:=zS7 (hF.comp c.smoothInverse)
    c.targetCompact (fun p hp=>c.good.determinant p (c.targetInside hp))
    (fun p hp=>c.good.good p (c.targetInside hp))
  obtain ⟨D,hD,hd⟩:=Zp3 c.smoothInverse c.targetCompact
  have hDp:0 < D:=zero_lt_one.trans_le hD
  refine ⟨ε/D,Q,div_pos hε hDp,hQ,hQa,?_⟩
  intro G hG C hC hCρ hb
  have hDC:D*C < ε:=by
    simpa only [mul_comm] using (lt_div_iff₀ hDp).mp hCρ
  have hsmall (p:Base) (hp:p∈ (c.targetCompact:Set Base)):
      ‖zbY (G ∘ c.chart.symm) p - zbY (F ∘ c.chart.symm) p‖ < ε:=by
    have hj:=hd (G-F) (hG.sub hF) C hC hb p hp
    have he:(G-F) ∘ c.chart.symm=(G ∘ c.chart.symm) - (F ∘ c.chart.symm):=rfl
    rw [he,zGm (hG.comp c.smoothInverse) (hF.comp c.smoothInverse)] at hj
    exact hj.trans_lt hDC
  have hmaps:MapsTo (zbY (G ∘ c.chart.symm)) c.chart.target Q:=
    fun p hp=>hclose (G ∘ c.chart.symm) hsmall (c.targetBound hp)
  refine ⟨hmaps,c.chart.open_target,?_,?_⟩
  · intro p hp
    exact (hQa (hmaps hp)).1
  · intro p hp
    exact (hQa (hmaps hp)).2
end SR.zai
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP WE
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zFP {f:SM.Base→ V} (hf:ContDiff ℝ ∞ f)
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C)
    (hb: ∀ j≤ m+1,WE.WB univ 1 j (C/s^(j-1)) f)
    (v:SM.Base) (hv:‖v‖ ≤ 1):
    WE.WB univ s m C (SM.zaa v f):=by
  intro j hj x _
  have hh:=((hb (j+1) (by omega)).directional isOpen_univ zero_lt_one hf.contDiffOn v) j le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,div_one,Nat.add_sub_cancel] at hh
  calc
    _≤ s^j*(‖v‖*(C/s^j)):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _=‖v‖*C:=by field_simp
    _≤ C:=mul_le_of_le_one_left hC hv
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZQO {q q' m m':ℕ} {s C:ℝ} {F:M→ V}
    (hb:A.za1 q m s C F) (hs:0≤ s) (hs1:s≤ 1)
    (hq:q'≤ q) (hm:q'+m'≤ q+m):A.za1 q' m' s C F:=by
  intro i j hj x
  apply le_trans _ (hb i j (hj.trans hm) x)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hs hs1 (Nat.sub_le_sub_left hq j)) (norm_nonneg _)
lemma zpx (i:A.centers) (q m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.za1 q m s C F→ ∀ j≤ q+m,
      WE.WB univ 1 j (D*C/s^(j-q)) (A.zab i F):=by
  classical
  choose D hD hd using fun j=>A.ziW (V:=V) i j
  let T:= ∑ j∈ Finset.range (q+m+1),D j
  have hT:0≤ T:=Finset.sum_nonneg (fun j _=>hD j)
  refine ⟨T,hT,?_⟩
  intro F s C hs hs1 hC hF hb j hj
  have hp:A.WB 1 j (C/s^(j-q)) F:=fun k=>(hb k).pfx hs hs1 hC hj
  have hh:=hd j F 1 (C/s^(j-q)) zero_lt_one le_rfl (by positivity) hF hp
  apply hh.mono_const
  calc
    D j*(C/s^(j-q))=D j*C/s^(j-q):=by ring
    _≤ T*C/s^(j-q):=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _=>hD k) (Finset.mem_range.mpr (by omega))) hC)
      (pow_nonneg hs.le _)
lemma ZW3 (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.za1 1 m s C F→ ∀ v:SM.Base,‖v‖ ≤ 1→
      WE.WB univ s m (D*C) (SM.zaa v (A.zab i F)):=by
  obtain ⟨D,hD,hd⟩:=A.zpx (V:=V) i 1 m
  refine ⟨D,hD,?_⟩
  intro F s C hs hs1 hC hF hb v hv
  exact zFP (A.zbl i hF) hs (mul_nonneg hD hC)
    (fun j hj=>hd F s C hs hs1 hC hF hb j (by omega)) v hv
end SmoothingAtlas
end SR.FS
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR.RM
open SM WE FS
lemma XBP {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb: ∀ j≤ m+2,SR.WE.WB univ 1 j (C/s^(j-2)) F):
    SR.WE.WB univ s m C (zbY F):=by
  have hfirst (v:Base) (hv:‖v‖ =1) (j:ℕ) (hj:j≤ m+1):
      SR.WE.WB univ 1 j (C/s^(j-1)) (zaa v F):=by
    have hh:=(hb (j+1) (by omega)).directional isOpen_univ zero_lt_one hF.contDiffOn v
    change SR.WE.WB univ 1 j (C/s^(j-1)) (fun x=>fderiv ℝ F x v)
    have he:j+1-2=j-1:=by omega
    simpa only [hv,one_mul,div_one,he] using hh
  have hfirst' (v:Base) (hv:‖v‖ =1):
      SR.WE.WB univ s m C (zaa v F):=by
    apply zFP hF hs hC _ v hv.le
    intro j hj
    apply (hb j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hsecond (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      SR.WE.WB univ s m C (zaa v (zaa w F)):=
    zFP (zbK hF w) hs hC (hfirst w hw) v hv.le
  have hx:‖dx‖ =1:=by simp [dx]
  have hy:‖dy‖ =1:=by simp [dy]
  change SR.WE.WB univ s m C (fun x i=>zbY F x i)
  apply WB.pi uniqueDiffOn_univ hs hC
  · intro i
    fin_cases i <;> first
      | exact (zbK hF _).contDiffOn
      | exact (zbK (zbK hF _) _).contDiffOn
  · intro i
    fin_cases i
    · exact hfirst' dx hx
    · exact hfirst' dy hy
    · exact hsecond dx dx hx hx
    · exact hsecond dx dy hx hy
    · exact hsecond dy dy hy hy
lemma zJg {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (K:Compacts Base) {U:Set Base} (hU:IsOpen U) (hUK:U ⊆ K) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (F:RField 4),ContDiff ℝ ∞ F→ ∀ s C:ℝ,
      0 < s→ s≤ 1→ 0≤ C→
      (∀ j≤ m+2,SR.WE.WB univ 1 j (C/s^(j-2)) F)→
      WB U s m (D*C) (zbY (F ∘ T)):=by
  obtain ⟨B,hB,hb⟩:=zeX hU isOpen_univ K.isCompact hUK
    (subset_univ _) hT.contDiffOn (m+2)
  let D:ℝ:=((m+2).factorial:ℝ)*B^(m+2)
  have hD:1≤ D:=one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m+2))) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro F hF s C hs hs1 hC hp
  have hcomp (j:ℕ) (hj:j≤ m+2):
      WB U 1 j (D*C/s^(j-2)) (F ∘ T):=by
    have hc (k:ℕ) (_:1≤ k) (hk:k≤ j) (x:Base) (hx:x∈ U):
        ‖iteratedFDerivWithin ℝ k T U x‖ ≤ B:=by
      simpa only [one_pow,one_mul] using hb 1 zero_le_one le_rfl k (hk.trans hj) x hx
    have hh:=(hp j hj).zgY hU.uniqueDiffOn uniqueDiffOn_univ
      zero_lt_one le_rfl hB (div_nonneg hC (pow_nonneg hs.le _))
      hT.contDiffOn hF.contDiffOn (mapsTo_univ _ _) hc
    apply hh.mono_const
    calc
      (j.factorial:ℝ)*(C/s^(j-2))*B^j=((j.factorial:ℝ)*B^j)*C/s^(j-2):=by ring
      _≤ D*C/s^(j-2):=by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
        apply mul_le_mul_of_nonneg_right _ hC
        dsimp [D]
        gcongr
  have hfirst (v:Base) (hv:‖v‖ =1) (j:ℕ) (hj:j≤ m+1):
      WB U 1 j (D*C/s^(j-1)) (zaa v (F ∘ T)):=by
    have hh:=(hcomp (j+1) (by omega)).directional hU zero_lt_one (hF.comp hT).contDiffOn v
    change WB U 1 j (D*C/s^(j-1)) (fun x=>fderiv ℝ (F ∘ T) x v)
    have he:j+1-2=j-1:=by omega
    simpa only [hv,one_mul,div_one,he] using hh
  have hC':0≤ D*C:=mul_nonneg (zero_le_one.trans hD) hC
  have hd (f:RField 4) (hf:ContDiff ℝ ∞ f)
      (hf': ∀ j≤ m+1,WB U 1 j (D*C/s^(j-1)) f)
      (v:Base) (hv:‖v‖ =1):WB U s m (D*C) (zaa v f):=by
    intro j hj x hx
    have hh:=((hf' (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn v)
      j le_rfl x hx
    simp only [one_pow,one_mul,div_one,hv,Nat.add_sub_cancel] at hh
    calc
      _≤ s^j*(D*C/s^j):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _=D*C:=by field_simp
  have hf (v:Base) (hv:‖v‖ =1):
      WB U s m (D*C) (zaa v (F ∘ T)):=by
    apply hd (F ∘ T) (hF.comp hT) _ v hv
    intro j hj
    apply (hcomp j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC' (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hdd (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      WB U s m (D*C) (zaa v (zaa w (F ∘ T))):=
    hd _ (zbK (hF.comp hT) w) (hfirst w hw) v hv
  have hx:‖dx‖ =1:=by simp [dx]
  have hy:‖dy‖ =1:=by simp [dy]
  change WB U s m (D*C) (fun x i=>zbY (F ∘ T) x i)
  apply WB.pi hU.uniqueDiffOn hs hC'
  · intro i
    fin_cases i <;> first
      | exact (zbK (hF.comp hT) _).contDiffOn
      | exact (zbK (zbK (hF.comp hT) _) _).contDiffOn
  · intro i
    fin_cases i
    · exact hf dx hx
    · exact hf dy hy
    · exact hdd dx dx hx hx
    · exact hdd dx dy hx hy
    · exact hdd dy dy hy hy
end SR.RM
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP WE RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zai WE RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zor {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i:A.centers) (F G:M→ V):
    A.zab i (F-G)=A.zab i F - A.zab i G:=by
  funext x
  by_cases hx:pI.symm x∈ (chart (i:M)).target <;>
    simp [zab,zay,localize,hx,smul_sub]
lemma Xvo (i:A.centers)
    {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    {φ:SM.Base→ ℝ}
    (e:zhX (sC ∘ A.zab i F) φ):
    ∃ ρ:ℝ,0 < ρ∧ ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
      ∀ B:ℝ,0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      zb6 ((sC ∘ A.zab i G) ∘ e.chart.symm)
        e.chart.target:=by
  obtain ⟨r,Q,hr,_,_,hnear⟩:=e.Zia
    (sC.contDiff.comp (A.zbl i hF))
  obtain ⟨D,hD,hd⟩:=A.ziW (V:=Space) i 2
  let L:=‖sC.toContinuousLinearMap‖*D
  have hL:0≤ L:=mul_nonneg (norm_nonneg _) hD
  have hLp:0 < 1+L:=by linarith
  refine ⟨r/(1+L),div_pos hr hLp,?_⟩
  intro G hG B hB hBr hb
  have hread:=hd (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hb
  have hlocal:=hread.linear uniqueDiffOn_univ zero_le_one
    (A.zbl i (hG.sub hF)).contDiffOn sC.toContinuousLinearMap
  simp only [ContinuousLinearEquiv.coe_coe] at hlocal
  change WE.WB univ 1 2 _
    (sC ∘ A.zab i (G-F)) at hlocal
  have he:sC ∘ A.zab i (G-F)=
      (sC ∘ A.zab i G) -
        (sC ∘ A.zab i F):=by
    rw [A.zor]
    funext x
    exact map_sub sC _ _
  rw [he] at hlocal
  have hsize:L*B < r:=by
    have hh:B*(1+L) < r:=(lt_div_iff₀ hLp).mp hBr
    nlinarith
  exact (hnear (sC ∘ A.zab i G)
    (sC.contDiff.comp (A.zbl i hG))
    (L*B) (mul_nonneg hL hB) hsize (by simpa only [L,mul_assoc] using hlocal)).2
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.zae
open SM RM zdV WE zbx
lemma ZVW {V:Set Base} (hV:IsOpen V)
    {ρ R:ℝ} (hρ:0 < ρ) (m:ℕ) (C I Q Ψ:ℝ)
    (hI:1≤ I) (hQ:1≤ Q) (hΨ:1≤ Ψ):
    let J:=2 ^ m * Q * (m.factorial:ℝ) * I ^ m
    ∃ A₀:ℝ,1≤ A₀∧ ∀ (U:Set Base) (s r:ℝ)
      (reference:Base→ Tensor) (F:RField 4) (ψ:Base→ ℝ)
      (forms:Base→ Tensor→L[ℝ] ℝ) (χ e:Base→ Base)
      (_h:zdu U V s r ρ R reference F ψ forms χ e)
      (d:Budgets U V s F ψ forms χ e),
      d.inv m=I→ d.forms m=Q→ d.psi m=Ψ→ 0 < s→ s≤ 1→
      ∀ (A B:Base→ Tensor) (D:ℝ),0≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ A U→ ContDiffOn ℝ ∞ B U→
      zaW U reference r A→ zaW U reference r B→
      WB U s m C A→ WB U s m C B→
      WB U s m D (A - B)→
      WB V s m A₀ (zb0 ψ (coefficient forms e A))∧
      WB V s m A₀ (zb0 ψ (coefficient forms e B))∧
      WB V s m (A₀ * J * D)
        (fun x=>zb0 ψ (coefficient forms e A) x -
          zb0 ψ (coefficient forms e B) x):=by
  dsimp only
  let J:=2 ^ m * Q * (m.factorial:ℝ) * I ^ m
  let C':=max 1 (J * C)
  obtain ⟨A₀,hA₀,ha⟩:=zC1 (R:=R) hV.uniqueDiffOn hρ
    (show 1≤ C' from le_max_left _ _) (zero_le_one.trans hΨ) m
  refine ⟨A₀,hA₀,?_⟩
  intro U s r reference F ψ forms χ e h d hi hq hψ hs hs1 A B D hC hD hA hB hballA hballB hbA hbB hbD
  have heq:zfY d m=J:=by simp only [zfY,hi,hq,J]
  have hcoeff (X:Base→ Tensor) (hX:ContDiffOn ℝ ∞ X U)
      (hbX:WB U s m C X):WB V s m C' (coefficient forms e X):=by
    have hh:=zHI h.openU.uniqueDiffOn hV.uniqueDiffOn hs hs1
      (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hC h.smoothQ h.smoothInv
      h.invInto hX (d.inv_bound m) (d.forms_bound m) hbX
    change WB V s m (zfY d m * C) _ at hh
    rw [heq] at hh
    exact hh.mono_const (le_max_right _ _)
  have hdiff:=zQr h.openU.uniqueDiffOn hV.uniqueDiffOn
    hs hs1 (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hD h.smoothQ h.smoothInv
    h.invInto hA hB (d.inv_bound m) (d.forms_bound m) hbD
  change WB V s m (zfY d m * D) _ at hdiff
  rw [heq] at hdiff
  have hJ:0≤ J:=by dsimp [J]; positivity
  have hcut:WB V s m Ψ ψ:=by simpa only [hψ] using d.psi_bound m
  have hh:=ha s (J * D) ψ (coefficient forms e A) (coefficient forms e B) hs
    (mul_nonneg hJ hD) h.smoothPsi
    (zpU h.smoothQ h.smoothInv h.invInto hA)
    (zpU h.smoothQ h.smoothInv h.invInto hB)
    (zoG h.invInto h.margin hballA)
    (zoG h.invInto h.margin hballB) hcut (hcoeff A hA hbA)
    (hcoeff B hB hbB) hdiff
  exact ⟨hh.1,hh.2.1,by simpa only [J,mul_assoc] using hh.2.2⟩
end SR.zae
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE zbx
lemma zP8 {V:Set SM.Base} (hV:IsOpen V)
    {ρ R:ℝ} (hρ:0 < ρ) (m:ℕ) (A I Q Ψ:ℝ)
    (hI:1≤ I) (hQ:1≤ Q) (hΨ:1≤ Ψ):
    let J:=2 ^ m * Q * (m.factorial:ℝ) * I ^ m
    ∃ A₀:ℝ,1≤ A₀∧ ∀ {n:ℕ} {P:Fin 3→ Fin n→ Expression}
      {ε τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
      {r:ℝ} {reference:SM.Base→ Tensor}
      (ψ:zah (F:=ℝ) c.zbG)
      (Qf:SM.Base→ Tensor→L[ℝ] ℝ)
      (h:zdu c.e.source c.e.target s r ρ R reference c.realMap ψ Qf c.e c.e.symm)
      (d:Budgets c.e.source c.e.target s c.realMap ψ Qf c.e c.e.symm),
      c.e.target=V→ d.inv m=I→ d.forms m=Q→ d.psi m=Ψ→
      0 < (s:ℝ)→ s≤ 1→
      ∀ (B C:SM.Base→ Tensor) (D:ℝ),0≤ A→ 0≤ D→
      ContDiffOn ℝ ∞ B c.e.source→ ContDiffOn ℝ ∞ C c.e.source→
      zaW c.e.source reference r B→ zaW c.e.source reference r C→
      WB c.e.source s m A B→ WB c.e.source s m A C→
      WB c.e.source s m D (B - C)→
      zal c.zbG s m (c.ziA ψ Qf h hρ B)≤ A₀∧
      zal c.zbG s m (c.ziA ψ Qf h hρ C)≤ A₀∧
      zal c.zbG s m
        (c.ziA ψ Qf h hρ B - c.ziA ψ Qf h hρ C)≤ A₀ * J * D:=by
  obtain ⟨A₀,hA₀,ha⟩:=ZVW (R:=R) hV hρ m A I Q Ψ hI hQ hΨ
  refine ⟨A₀,hA₀,?_⟩
  intro n P ε τ G hG φ K s c r reference ψ Qf h d hv hi hq hψ hs hs1 B C D hA hD hB hC
    hballB hballC hbB hbC hbD
  rw [← hv] at ha
  obtain ⟨hu,hv',hd⟩:=ha c.e.source s r reference c.realMap ψ Qf c.e c.e.symm h d
    hi hq hψ hs hs1 B C D hA hD hB hC hballB hballC hbB hbC hbD
  let b:=c.ziA ψ Qf h hρ B
  let e:=c.ziA ψ Qf h hρ C
  have heb:(b:SM.Base→ ℝ)=zdV.zb0 ψ (coefficient Qf c.e.symm B):=
    funext (c.zs7 ψ Qf h hρ hB hballB)
  have hec:(e:SM.Base→ ℝ)=zdV.zb0 ψ (coefficient Qf c.e.symm C):=
    funext (c.zs7 ψ Qf h hρ hC hballC)
  let J:=2 ^ m * Q * (m.factorial:ℝ) * I ^ m
  have hJ:0≤ J:=by dsimp [J]; positivity
  have hA0:0≤ A₀:=zero_le_one.trans hA₀
  have hD0:0≤ A₀ * J * D:=mul_nonneg (mul_nonneg hA0 hJ) hD
  have hb:WB c.e.target s m A₀ b:=by simpa only [heb] using hu
  have he:WB c.e.target s m A₀ e:=by simpa only [hec] using hv'
  have hdiff:WB c.e.target s m (A₀ * J * D) (b - e):=by
    change WB c.e.target s m _ (fun x=>b x - e x)
    simpa only [heb,hec] using hd
  have hsp:=zgG c.e (zad K) c.supportChart
  exact ⟨zdL hs hA0 b
      (hb.zeO c.e.open_target (b.tsupport_subset.trans hsp) hA0),
    zdL hs hA0 e
      (he.zeO c.e.open_target (e.tsupport_subset.trans hsp) hA0),
    zdL hs hD0 (b - e)
      (hdiff.zeO c.e.open_target ((b - e).tsupport_subset.trans hsp) hD0)⟩
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE
public structure zc7 {n:ℕ} (P:Fin 3→ Fin n→ Expression) where
  U:Set Base
  O:Set LowJet
  Q:Set LowJet
  V:Set SM.Base
  openU:IsOpen U
  openO:IsOpen O
  openV:IsOpen V
  compact:IsCompact Q
  subsetDomain:Q ⊆ O
  smoothP: ∀ k l,(P k l).zam O
  C:ℕ→ ℝ
  D:ℕ→ ℝ
  J:ℕ→ ℝ
  inv:ℕ→ ℝ
  forms:ℕ→ ℝ
  psi:ℕ→ ℝ
  normal:ℕ→ ℝ
  B:ℕ→ ℝ
  F:ℕ→ ℝ
  nonnegC: ∀ m,0≤ C m
  oneLEJ: ∀ m,1≤ J m
  oneLEInv: ∀ m,1≤ inv m
  oneLEForms: ∀ m,1≤ forms m
  oneLEPsi: ∀ m,1≤ psi m
  oneLENormal: ∀ m,1≤ normal m
  oneLEB: ∀ m,1≤ B m
  nonnegF: ∀ m,0≤ F m
namespace zc7
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:zc7 P) {ε τ:ℝ} {s:ℝ≥0}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ} {K:Compacts Base}
    {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public structure Fits (d:zbM c r ρ R reference):Prop where
  domain:c.U=p.U
  coefficients:c.C=p.C
  perturbation:c.D=p.D
  coordinates:c.J=p.J
  target:c.e.target=p.V
  inverse:d.budgets.inv=p.inv
  forms:d.budgets.forms=p.forms
  cutoff:d.budgets.psi=p.psi
  normal:d.budgets.normal=p.normal
  jets:d.B=p.B
  phase:d.F=p.F
  range:d.compactJets=p.Q
end zc7
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.zbx
open WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
lemma ZO3 {ι:Type*} (a:Finset ι) (η:ℝ)
    (A:ι→ (E→ F)→ E→ F):
    zee η (fun f x=> ∑ i∈ a,A i f x)=
      fun θ f x=> ∑ i∈ a,zee η (A i) θ f x:=by
  funext θ f x
  simp only [zee,Pi.smul_apply,Finset.smul_sum]
lemma zdd.zLa {ι:Type*} {U:Set E} (hU:UniqueDiffOn ℝ U)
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
end SR.zbx
end
section
open scoped ContDiff BigOperators
namespace SR.zbx
open WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma XjK {ι:Type*} {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} (hs:0≤ s) {reference H:E→ F} {r0 r1:ℝ} (hgap:r0 < r1)
    (a:Finset ι) (L:ι→ ℕ) (L':ℕ) (hL: ∀ i∈ a,L i≤ L')
    (B K:ι→ ℕ→ ℝ→ ℝ) {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m)
    (hH:ContDiffOn ℝ ∞ H U) (hH0: ∀ x∈ U,‖H x - reference x‖ ≤ r0)
    (hbH: ∀ m,WB U s m (C m) H) (n:ℕ):
    let B':=fun m C=>1 + ∑ i∈ a,B i m C
    let K':=fun m C=>1 + ∑ i∈ a,K i m C
    ∃ η0:ℝ,0 < η0∧η0≤ 1∧ ∀ η,0 < η→ η≤ η0→
      ∀ A:ι→ (E→ F)→ E→ F,
      (∀ i∈ a,zdd U s reference r1 (L i) (zee η (A i)) (B i) (K i))→
      let T:=fun f x=> ∑ i∈ a,A i f x
      ∀ j≤ n,ContDiffOn ℝ ∞ (zfc H T j) U∧
        zaW U reference r1 (zfc H T j)∧
        (∀ m,WB U s m (zdy L' C B' j m) (zfc H T j))∧
        (∀ m,WB U s m (zdR L' C B' K' j m * η ^ (j + 1))
          (zfc H T j + T (zfc H T j) - H)):=by
  obtain ⟨η0,h0,h1,hh⟩:=zEg
    (B:=fun m C=>1 + ∑ i∈ a,B i m C)
    (K:=fun m C=>1 + ∑ i∈ a,K i m C) hU hs hgap hC hH hH0 hbH n
  refine ⟨η0,h0,h1,?_⟩
  intro η hη hsmall A hA
  have hm:=zdd.zLa hU hs a A L L' B K hL hA
  dsimp only
  intro j hj
  simpa only [znt hη.ne',zlw hη.ne'] using
    hh _ hm η hη hsmall j hj
end SR.zbx
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open zae RM WE zbx
variable {n:ℕ} {ι:Type*} [Fintype ι]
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
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open zae RM WE zbx
variable {n:ℕ} {ι:Type*} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ i,zbM (c i) r ρ R reference)
lemma ZmX (hρ:0 < ρ) (hτ:0 < τ) (hs:0 < (s:ℝ))
    (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε) (hε1:ε≤ 1)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q:ℕ):
    ∃ β κ:ℕ→ ℝ→ ℝ,∀ δ:ℝ,0 < δ→
      zdd Set.univ s reference r
        (zat P + 1 + (q + 1) * (zat P + 1))
        (zee (τ / s + ε / τ ^ zaK P) (zez d hρ δ q)) β κ:=by
  classical
  choose β κ hm using fun i=>(d i).majorants hρ hτ hs hτs hs1 hε hε1 hsmall q
  refine ⟨(fun m C=>1 + ∑ i,β i m C),(fun m C=>1 + ∑ i,κ i m C),?_⟩
  intro δ hδ
  exact zdd.zLa isOpen_univ.uniqueDiffOn s.coe_nonneg Finset.univ
    (fun i=>(d i).mean hρ δ q) (fun _=>zat P + 1 + (q + 1) * (zat P + 1))
    (zat P + 1 + (q + 1) * (zat P + 1)) β κ (fun _ _=>le_rfl)
    (fun i _=>hm i δ hδ)
lemma Zx2 (hρ:0 < ρ) (hτ:0 < τ) (hs:0 < (s:ℝ))
    (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε) (hε1:ε≤ 1)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q steps:ℕ)
    {H:SM.Base→ Tensor} {r₀:ℝ} (hgap:r₀ < r)
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiff ℝ ∞ H)
    (hH0: ∀ x,‖H x - reference x‖ ≤ r₀)
    (hbH: ∀ m,SR.WE.WB Set.univ s m (C m) H):
    let L:=zat P + 1 + (q + 1) * (zat P + 1)
    ∃ β κ:ℕ→ ℝ→ ℝ,∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧
      ∀ δ:ℝ,0 < δ→ τ / s + ε / τ ^ zaK P≤ η₀→
      ∀ j≤ steps,
        ContDiff ℝ ∞ (zfc H (zez d hρ δ q) j)∧
        zaW Set.univ reference r (zfc H (zez d hρ δ q) j)∧
        (∀ m,SR.WE.WB Set.univ s m (zdy L C β j m)
          (zfc H (zez d hρ δ q) j))∧
        (∀ m,SR.WE.WB Set.univ s m
          (zdR L C β κ j m * (τ / s + ε / τ ^ zaK P) ^ (j + 1))
          (zfc H (zez d hρ δ q) j +
            zez d hρ δ q (zfc H (zez d hρ δ q) j) - H)):=by
  obtain ⟨β,κ,hm⟩:=ZmX d hρ hτ hs hτs hs1 hε hε1 hsmall q
  obtain ⟨η₀,hη₀,hη₁,ht⟩:=zEg (B:=β) (K:=κ)
    isOpen_univ.uniqueDiffOn s.coe_nonneg hgap hC hH.contDiffOn (fun x _=>hH0 x) hbH steps
  refine ⟨β,κ,η₀,hη₀,hη₁,?_⟩
  intro δ hδ hsmall' j hj
  have hη:0 < τ / s + ε / τ ^ zaK P:=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  obtain ⟨ha,hb,hc,hd⟩:=ht _ (hm δ hδ) _ hη hsmall' j hj
  exact ⟨contDiffOn_univ.mp (by simpa only [znt hη.ne'] using ha),
    by simpa only [znt hη.ne'] using hb,
    by simpa only [znt hη.ne'] using hc,
    by simpa only [znt hη.ne',zlw hη.ne'] using hd⟩
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open zae RM WE zbx
variable {n:ℕ} {ι:Type*} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ i,zbM (c i) r ρ R reference)
lemma zIJ (hρ:0 < ρ) (δ:ℝ) (q:ℕ)
    (A:SM.Base→ Tensor):ContDiff ℝ ∞ (zez d hρ δ q A):=
  ContDiff.sum (fun i _=>((c i).zh0 δ q ((d i).amplitude hρ A)).contDiff)
lemma zR9 (hρ:0 < ρ) {δ:ℝ}
    (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ) {A H:SM.Base→ Tensor}
    (hA:ContDiff ℝ ∞ A) (hH:ContDiff ℝ ∞ H)
    (hdecomp:zlb d hρ A=A) {m:ℕ} {C:ℝ}
    (hb:SR.WE.WB Set.univ s m C (A + zez d hρ δ q A - H)):
    SR.WE.WB Set.univ s m (δ ^ 2 * C)
      (zhe P ε G φ (fun i=>(d i).zcj hρ δ q A) τ 0 - δ ^ 2 • H):=by
  have hh:=hb.const_smul isOpen_univ.uniqueDiffOn
    ((hA.add (zIJ d hρ δ q A)).sub hH).contDiffOn (δ ^ 2)
  rw [abs_of_nonneg (sq_nonneg δ)] at hh
  apply hh.congr
  intro x _
  rw [zIK d hρ hδ hτ q A,hdecomp]
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_sub]
lemma XjF (hρ:0 < ρ) (hτ:0 < τ)
    (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε) (hε1:ε≤ 1)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q steps:ℕ)
    {H:SM.Base→ Tensor} {r₀:ℝ} (hgap:r₀ < r)
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiff ℝ ∞ H)
    (hH0: ∀ x,‖H x - reference x‖ ≤ r₀)
    (hbH: ∀ m,SR.WE.WB Set.univ s m (C m) H)
    (hdecomp: ∀ A,ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
      zlb d hρ A=A):
    let L:=zat P + 1 + (q + 1) * (zat P + 1)
    ∃ β κ:ℕ→ ℝ→ ℝ,∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧
      ∀ δ:ℝ,0 < δ→ τ / s + ε / τ ^ zaK P≤ η₀→
      ∀ j≤ steps,∃ A:SM.Base→ Tensor,ContDiff ℝ ∞ A∧
        zaW Set.univ reference r A∧
        (∀ m,SR.WE.WB Set.univ s m (zdy L C β j m) A)∧
        (∀ m,SR.WE.WB Set.univ s m
          (δ ^ 2 * (zdR L C β κ j m *
            (τ / s + ε / τ ^ zaK P) ^ (j + 1)))
          (zhe P ε G φ (fun i=>(d i).zcj hρ δ q A) τ 0 - δ ^ 2 • H)):=by
  obtain ⟨β,κ,η₀,hη₀,hη₁,ht⟩:=Zx2 d hρ hτ hs hτs hs1
    hε hε1 hsmall q steps hgap hC hH hH0 hbH
  refine ⟨β,κ,η₀,hη₀,hη₁,?_⟩
  intro δ hδ hη j hj
  obtain ⟨ha,hb,hc,hd⟩:=ht δ hδ hη j hj
  refine ⟨zfc H (zez d hρ δ q) j,ha,hb,hc,?_⟩
  intro m
  exact zR9 d hρ hδ.ne' hτ.ne' q ha hH (hdecomp _ ha hb) (hd m)
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open zae RM WE zbx
lemma Zh2 {n:ℕ} {ι:Type*} [Fintype ι]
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
lemma XH9 {n:ℕ} {ι:Type*} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} (p:ι→ zc7 P)
    {s:ℝ≥0} (hs:0 < (s:ℝ)) (hs1:s≤ 1) {ρ R r r₀:ℝ}
    (hρ:0 < ρ) (hgap:r₀ < r) (q steps:ℕ)
    {reference H:SM.Base→ Tensor} {C:ℕ→ ℝ}
    (hC: ∀ m,1≤ C m) (hH:ContDiff ℝ ∞ H)
    (hH0: ∀ x,‖H x - reference x‖ ≤ r₀)
    (hbH: ∀ m,SR.WE.WB Set.univ s m (C m) H):
    let L:=zat P + 1 + (q + 1) * (zat P + 1)
    ∃ β κ:ℕ→ ℝ→ ℝ,∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧
      ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
      {K:ι→ Compacts Base} {ε τ:ℝ}
      {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
      (d: ∀ i,zbM (c i) r ρ R reference),(∀ i,(p i).Fits (d i))→
      0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→ τ / s + ε / τ ^ zaK P≤ η₀→
      (∀ A,ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
        zlb d hρ A=A)→
      ∀ δ:ℝ,0 < δ→ ∀ j≤ steps,∃ A:SM.Base→ Tensor,
        ContDiff ℝ ∞ A∧zaW Set.univ reference r A∧
        (∀ m,SR.WE.WB Set.univ s m (zdy L C β j m) A)∧
        (∀ m,SR.WE.WB Set.univ s m
          (δ ^ 2 * (zdR L C β κ j m *
            (τ / s + ε / τ ^ zaK P) ^ (j + 1)))
          (zhe P ε G φ (fun i=>(d i).zcj hρ δ q A) τ 0 - δ ^ 2 • H)):=by
  obtain ⟨β,κ,hm⟩:=Zh2 (R:=R) p hρ q
  obtain ⟨η₀,hη₀,hη₁,ht⟩:=zEg (B:=β) (K:=κ)
    isOpen_univ.uniqueDiffOn s.coe_nonneg hgap hC hH.contDiffOn (fun x _=>hH0 x) hbH steps
  refine ⟨β,κ,η₀,hη₀,hη₁,?_⟩
  intro G hG φ K ε τ c d hd hτ hτs hε hε1 hsmall hdecomp δ hδ j hj
  have hη:0 < τ / s + ε / τ ^ zaK P:=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  obtain ⟨ha,hb,hc,he⟩:=ht _
    (hm d hd hτ hs hτs hs1 hε hε1 (hsmall.trans hη₁) δ hδ) _ hη hsmall j hj
  have ha':ContDiff ℝ ∞ (zfc H (zez d hρ δ q) j):=
    contDiffOn_univ.mp (by simpa only [znt hη.ne'] using ha)
  have hb':zaW Set.univ reference r (zfc H (zez d hρ δ q) j):=by
    simpa only [znt hη.ne'] using hb
  refine ⟨zfc H (zez d hρ δ q) j,ha',hb',?_,?_⟩
  · simpa only [znt hη.ne'] using hc
  · intro m
    apply zR9 d hρ hδ.ne' hτ.ne' q ha' hH (hdecomp _ ha' hb')
    simpa only [znt hη.ne',zlw hη.ne'] using he m
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE zbx
public structure zcs {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (ε τ:ℝ) (s:ℝ≥0) (r ρ R:ℝ) (reference:SM.Base→ Tensor) where
  G:Base→ Space
  smoothG:ContDiff ℝ ∞ G
  phase:Fin 3→ Base→ ℝ
  support:Fin 3→ Compacts Base
  solver: ∀ j,zau P ε G smoothG (phase j) (support j) τ s
  data: ∀ j,zbM (solver j) r ρ R reference
namespace zcs
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ} {s:ℝ≥0}
  {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def mean (d:zcs P ε τ s r ρ R reference) (hρ:0 < ρ)
    (δ:ℝ) (q:ℕ):(SM.Base→ Tensor)→ SM.Base→ Tensor:=
  zez d.data hρ δ q
public def Fits (d:zcs P ε τ s r ρ R reference)
    (p:Fin 3→ zc7 P):Prop:= ∀ j,(p j).Fits (d.data j)
lemma zAi (d:zcs P ε τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):
    ContDiff ℝ ∞ (d.mean hρ δ q f):=zIJ d.data hρ δ q f
public def zf1 (d:zcs P ε τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):SM.Base→ Tensor:=
  zhe P ε d.G d.phase
    (fun j=>(d.data j).zcj hρ δ q f) τ 0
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
end SR.JP.Perturbation
end
section
open Set
open scoped ContDiff
namespace SR.SM
open WE
lemma zbD.zS9 {G:Field 4} {Ω V K:Set Base}
    (h:zbD G Ω) (hV:IsOpen V) (hK:IsCompact K)
    (hVK:V ⊆ K) (hKΩ:K ⊆ Ω) (m:ℕ):
    ∃ C:ℝ,1≤ C∧ ∀ s:ℝ,0 < s→ s≤ 1→
      zbX G V s m C:=by
  let S:Base→ Fin 8→ ℂ:=fun x=>
    ![SR.SM.zig G dx dx x,SR.SM.zih G dx dx x,
      SR.SM.zig G dx dy x,SR.SM.zih G dx dy x,
      SR.SM.zig G dy dy x,SR.SM.zih G dy dy x,
      SR.SM.zfN G dx dx x,SR.SM.zfN G dx dy x]
  let T:Base→ Fin 5→ Ambient 4:=fun x=>
    ![SR.SM.zdc G dx dx x,SR.SM.zdc G dx dy x,
      SR.SM.znq G x,SR.SM.znr G x,SR.SM.ziQ G x]
  have hS:ContDiffOn ℝ ∞ S Ω:=by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact h.zig dx dx
    · exact h.zih dx dx
    · exact h.zig dx dy
    · exact h.zih dx dy
    · exact h.zig dy dy
    · exact h.zih dy dy
    · exact h.zfN dx dx
    · exact h.zfN dx dy
  have hT:ContDiffOn ℝ ∞ T Ω:=by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact h.zdc dx dx
    · exact h.zdc dx dy
    · exact h.znq
    · exact h.znr
    · exact h.ziQ
  obtain ⟨B,hB,hb⟩:=zeX hV h.isOpen hK hVK hKΩ hS m
  obtain ⟨D,hD,hd⟩:=zeX hV h.isOpen hK hVK hKΩ hT m
  refine ⟨max B D,hB.trans (le_max_left _ _),?_⟩
  intro s hs hs1
  have hnonneg:0≤ max B D:=zero_le_one.trans (hB.trans (le_max_left _ _))
  have hb':=(hb s hs.le hs1).mono_const (le_max_left B D)
  have hd':=(hd s hs.le hs1).mono_const (le_max_right B D)
  have hscalar (i:Fin 8):=hb'.component hV.uniqueDiffOn hs.le hnonneg
    (hS.mono (hVK.trans hKΩ)) i
  have hvector (i:Fin 5):=hd'.component hV.uniqueDiffOn hs.le hnonneg
    (hT.mono (hVK.trans hKΩ)) i
  exact ⟨⟨⟨hscalar 0,hscalar 1,hscalar 2,hscalar 3,hscalar 4,hscalar 5,hscalar 6,hscalar 7⟩,
    hvector 0,hvector 1⟩,hvector 2,hvector 3,hvector 4⟩
end SR.SM
end
section
open Set
open scoped ContDiff
namespace SR.zae
open SM RM WE
lemma zOf {G:Field 4} {U:Set SM.Base}
    {s t C:ℝ} {m:ℕ} (h:zbX G U s m C)
    (ht:0≤ t) (hts:t≤ s):zbX G U t m C:=
  ⟨⟨⟨h.xxX.zdg ht hts,h.xxY.zdg ht hts,
    h.xyX.zdg ht hts,h.xyY.zdg ht hts,
    h.yyX.zdg ht hts,h.yyY.zdg ht hts,
    h.ratioxx.zdg ht hts,h.ratioxy.zdg ht hts⟩,
    h.secondxx.zdg ht hts,h.secondxy.zdg ht hts⟩,
    h.dualx.zdg ht hts,h.dualy.zdg ht hts,h.dualn.zdg ht hts⟩
public def Budgets.atScale {U V:Set SM.Base} {F:RField 4}
    {ψ:SM.Base→ ℝ} {Q:SM.Base→ Tensor→L[ℝ] ℝ}
    {χ e:SM.Base→ SM.Base}
    (d:Budgets U V 1 F ψ Q χ e) (s:ℝ) (hs:0≤ s) (hs1:s≤ 1):
    Budgets U V s F ψ Q χ e where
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
  inv_bound:=d.inv_bound
  chi_bound:=d.chi_bound
  psi_bound:=fun m=>(d.psi_bound m).zdg hs hs1
  forms_bound:=fun m=>(d.forms_bound m).zdg hs hs1
  pull_bound:=fun m=>(d.pull_bound m).zdg hs hs1
  normal_bound:=fun m=>(d.normal_bound m).zdg hs hs1
  mode_bound:=fun m=>zOf (d.mode_bound m) hs hs1
lemma Zo9 {U V ΩU ΩV KU KV:Set SM.Base}
    (hU:IsOpen U) (hV:IsOpen V) (hΩU:IsOpen ΩU)
    (hKU:IsCompact KU) (hKV:IsCompact KV)
    (hUK:U ⊆ KU) (hVK:V ⊆ KV) (hKUΩ:KU ⊆ ΩU) (hKVΩ:KV ⊆ ΩV)
    {F:RField 4} (hF:ContDiff ℝ ∞ F) (hdom:zb6 F ΩV)
    {ψ:SM.Base→ ℝ} {Q:SM.Base→ Tensor→L[ℝ] ℝ}
    {χ e:SM.Base→ SM.Base}
    (hψ:ContDiffOn ℝ ∞ ψ ΩV) (hQ:ContDiffOn ℝ ∞ Q ΩV)
    (hχ:ContDiffOn ℝ ∞ χ ΩU) (he:ContDiffOn ℝ ∞ e ΩV)
    (hpull:ContDiffOn ℝ ∞ (zcS χ) ΩU):
    Nonempty (Budgets U V 1 F ψ Q χ e):=by
  choose I hI hbI using fun m=>zeX hV hdom.isOpen hKV hVK hKVΩ he m
  choose J hJ hbJ using fun m=>zeX hU hΩU hKU hUK hKUΩ hχ m
  choose P hP hbP using fun m=>zeX hV hdom.isOpen hKV hVK hKVΩ hψ m
  choose Qb hQb hbQ using fun m=>zeX hV hdom.isOpen hKV hVK hKVΩ hQ m
  choose T hT hbT using fun m=>zeX hU hΩU hKU hUK hKUΩ hpull m
  choose N hN hbN using fun m=>zeX hV hdom.isOpen hKV hVK hKVΩ
    (zDg hF hdom) m
  choose C hC hbC using fun m=>(hdom.zet hF).zS9 hV hKV hVK hKVΩ m
  refine ⟨{
    inv:=I
    chi:=J
    psi:=P
    forms:=Qb
    pull:=T
    normal:=N
    mode:=C
    inv_pos:=hI
    chi_pos:=hJ
    psi_pos:=hP
    forms_pos:=hQb
    pull_pos:=hT
    normal_pos:=hN
    mode_pos:=hC
    inv_bound:= ?_
    chi_bound:= ?_
    psi_bound:= ?_
    forms_bound:= ?_
    pull_bound:= ?_
    normal_bound:= ?_
    mode_bound:= ?_
  }⟩
  · intro m j _ hj x hx
    simpa only [one_pow,one_mul] using hbI m 1 zero_le_one le_rfl j hj x hx
  · intro m j _ hj x hx
    simpa only [one_pow,one_mul] using hbJ m 1 zero_le_one le_rfl j hj x hx
  · exact fun m=>hbP m 1 zero_le_one le_rfl
  · exact fun m=>hbQ m 1 zero_le_one le_rfl
  · exact fun m=>hbT m 1 zero_le_one le_rfl
  · exact fun m=>hbN m 1 zero_le_one le_rfl
  · exact fun m=>hbC m 1 zero_lt_one le_rfl
end SR.zae
end
section
open TopologicalSpace Set
open scoped ContDiff NNReal
namespace SR.zae
open RM
lemma zdu.atScale {U V:Set SM.Base} {s r ρ R:ℝ}
    {reference:SM.Base→ Tensor} {F:RField 4} {ψ:SM.Base→ ℝ}
    {Q:SM.Base→ Tensor→L[ℝ] ℝ} {χ e:SM.Base→ SM.Base}
    (h:zdu U V s r ρ R reference F ψ Q χ e) (t:ℝ):
    zdu U V t r ρ R reference F ψ Q χ e where
  openU:=h.openU
  smoothF:=h.smoothF
  domain:=h.domain
  smoothPsi:=h.smoothPsi
  smoothQ:=h.smoothQ
  smoothChi:=h.smoothChi
  smoothInv:=h.smoothInv
  chiInto:=h.chiInto
  invInto:=h.invInto
  smoothPullback:=h.smoothPullback
  margin:=h.margin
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
end SR.zae
namespace SR.JP.Perturbation
open zae RM WE
lemma XIp {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ} {K:Compacts Base}
    (c₀:zau P 0 G hG φ K 1 1)
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d₀:zbM c₀ r ρ R reference):
    ∃ p:zc7 P,∀ (ε τ:ℝ) (s:ℝ≥0) (r':ℝ),r'≤ r→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      ∃ c:zau P ε G hG φ K τ s,
      ∃ d:zbM c r' ρ R reference,
        p.Fits d∧c.e=c₀.e∧(∀ x,d.cutoff x=d₀.cutoff x)∧d.form=d₀.form:=by
  let I:ℕ→ ℝ:=fun m=>d₀.budgets.inv (m+1)
  have hI (m:ℕ):1≤ I m:=d₀.budgets.inv_pos (m+1)
  have hIb (m j:ℕ) (hj:1≤ j) (hjm:j≤ m+1) (x:SM.Base) (hx:x∈ c₀.e.target):
      ‖iteratedFDerivWithin ℝ j c₀.e.symm c₀.e.target x‖ ≤ I m:=
    d₀.budgets.inv_bound (m+1) j hj hjm x hx
  obtain ⟨D,hD,hd⟩:=zAF c₀.openU c₀.openO d₀.compact d₀.subsetDomain
    P c₀.smoothP K c₀.supportU c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart
    d₀.B d₀.F c₀.J I d₀.oneLEB d₀.nonnegF c₀.oneLEJ hI c₀.coordinates hIb
  let p:zc7 P:={
    U:=c₀.U
    O:=c₀.O
    Q:=d₀.compactJets
    V:=c₀.e.target
    openU:=c₀.openU
    openO:=c₀.openO
    openV:=c₀.e.open_target
    compact:=d₀.compact
    subsetDomain:=d₀.subsetDomain
    smoothP:=c₀.smoothP
    C:=c₀.C
    D:=D
    J:=c₀.J
    inv:=d₀.budgets.inv
    forms:=d₀.budgets.forms
    psi:=d₀.budgets.psi
    normal:=d₀.budgets.normal
    B:=d₀.B
    F:=d₀.F
    nonnegC:=c₀.nonnegC
    oneLEJ:=c₀.oneLEJ
    oneLEInv:=d₀.budgets.inv_pos
    oneLEForms:=d₀.budgets.forms_pos
    oneLEPsi:=d₀.budgets.psi_pos
    oneLENormal:=d₀.budgets.normal_pos
    oneLEB:=d₀.oneLEB
    nonnegF:=d₀.nonnegF
  }
  refine ⟨p,?_⟩
  intro ε τ s r' hr hτ hs hτs hs1 hε hε1
  have hBj (m:ℕ):=(d₀.jetsBound m).zdg s.coe_nonneg hs1
  have hFj (m:ℕ) (v:Fin 2):=(d₀.phaseBound m v).zdg s.coe_nonneg hs1
  let c:zau P ε G hG φ K τ s:={
    U:=c₀.U
    O:=c₀.O
    openU:=c₀.openU
    openO:=c₀.openO
    smoothP:=c₀.smoothP
    mapsG:=c₀.mapsG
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
    coefficients:=fun m=>zOf (c₀.coefficients m) s.coe_nonneg hs1
    polynomial:=hd G φ hG c₀.smoothPhase d₀.mapsJets s τ ε hτ hs hτs hs1 hε hε1 hBj hFj
  }
  let d:zbM c r' ρ R reference:={
    cutoff:=d₀.cutoff
    form:=d₀.form
    localBounds:=(d₀.localBounds.atScale s).zpF hr
    budgets:=d₀.budgets.atScale s s.coe_nonneg hs1
    compactJets:=d₀.compactJets
    compact:=d₀.compact
    subsetDomain:=d₀.subsetDomain
    mapsJets:=d₀.mapsJets
    B:=d₀.B
    F:=d₀.F
    oneLEB:=d₀.oneLEB
    nonnegF:=d₀.nonnegF
    jetsBound:=hBj
    phaseBound:=hFj
  }
  refine ⟨c,d,?_,rfl,(fun _=>rfl),rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end SR.JP.Perturbation
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM RM zae
lemma zA2 {ξ:Base} (hξ:ξ≠ 0) {U:Set Base} (hU:IsOpen U)
    (x:Base):zcS (zby ξ hξ U hU) x=
      pullback (zbf ξ hξ).toContinuousLinearMap:=by
  change pullback (fderiv ℝ (zbf ξ hξ) x)=_
  rw [ContinuousLinearEquiv.fderiv]
lemma ZDm {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base} (hU:IsOpen U) {ξ:Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ U,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ U,Good (zak F x) ξ)
    {ψ:Base→ ℝ} (hψ:ContDiff ℝ ∞ ψ) (Q:zae.Tensor→L[ℝ] ℝ)
    {s r ρ R:ℝ} {reference:Base→ zae.Tensor}
    (hmargin: ∀ x∈ U,ρ + ‖Q‖*r≤ Q (reference x)∧Q (reference x)≤ R - ‖Q‖*r):
    zdu U (zby ξ hξ U hU).target s r ρ R reference
      (F ∘ (zby ξ hξ U hU).symm) ψ (fun _=>Q)
      (zby ξ hξ U hU) (zby ξ hξ U hU).symm:=by
  have hsm:=zh3 ξ hξ U hU
  refine {
    openU:=hU
    smoothF:=hF.comp hsm.2
    domain:=zZF hF hU hξ hImm hgood
    smoothPsi:=hψ.contDiffOn
    smoothQ:=contDiffOn_const
    smoothChi:=hsm.1.contDiffOn
    smoothInv:=hsm.2.contDiffOn
    chiInto:=fun x hx=>(zby ξ hξ U hU).map_source hx
    invInto:=fun x hx=>(zby ξ hξ U hU).map_target hx
    smoothPullback:= ?_
    margin:= ?_
  }
  · have he:zcS (zby ξ hξ U hU)=
        fun _=>pullback (zbf ξ hξ).toContinuousLinearMap:=
      funext (zA2 hξ hU)
    rw [he]
    exact contDiffOn_const
  · intro x hx
    exact hmargin _ ((zby ξ hξ U hU).map_target hx)
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM RM zae
lemma Xqy {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {Ω U K:Set Base} (hΩ:IsOpen Ω) (hU:IsOpen U) (hK:IsCompact K)
    (hUK:U ⊆ K) (hKΩ:K ⊆ Ω) {ξ:Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ Ω,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ Ω,Good (zak F x) ξ)
    {ψ:Base→ ℝ} (hψ:ContDiff ℝ ∞ ψ) (Q:zae.Tensor→L[ℝ] ℝ):
    Nonempty (Budgets U (zby ξ hξ U hU).target 1
      (F ∘ (zby ξ hξ U hU).symm) ψ (fun _=>Q)
      (zby ξ hξ U hU) (zby ξ hξ U hU).symm):=by
  let L:=zbf ξ hξ
  let V:=L '' U
  let KV:=L '' K
  let ΩV:=L '' Ω
  have hV:IsOpen V:=L.isOpenMap U hU
  have hKV:IsCompact KV:=hK.image L.continuous
  have hVK:V ⊆ KV:=image_mono hUK
  have hKVΩ:KV ⊆ ΩV:=image_mono hKΩ
  have hmap:ContDiff ℝ ∞ (F ∘ L.symm):=hF.comp L.symm.contDiff
  have hdom:zb6 (F ∘ L.symm) ΩV:=
    zBf hF hΩ hξ hImm hgood
  have hpull:ContDiffOn ℝ ∞ (zcS (zby ξ hξ U hU)) univ:=by
    have hh:zcS (zby ξ hξ U hU)=
        fun _=>pullback (zbf ξ hξ).toContinuousLinearMap:=
      funext (zA2 hξ hU)
    rw [hh]
    exact contDiffOn_const
  exact Zo9 hU hV isOpen_univ hK hKV hUK hVK (subset_univ K) hKVΩ
    hmap hdom hψ.contDiffOn contDiffOn_const
    (zh3 ξ hξ U hU).1.contDiffOn
    (zh3 ξ hξ U hU).2.contDiffOn hpull
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM RM WE
lemma zhX.zQc {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (c:zhX F φ):
    ∃ (ρ:ℝ) (D E:ℕ→ ℝ),0 < ρ∧(∀ m,1≤ D m)∧(∀ m,1≤ E m)∧
      ∀ (G:RField 4),ContDiff ℝ ∞ G→ ∀ C₀:ℝ,0≤ C₀→ C₀ < ρ→
      SR.WE.WB univ 1 2 C₀ (G-F)→
      zb6 (G ∘ c.chart.symm) c.chart.target∧
      ∀ (m:ℕ) (s C:ℝ),0 < s→ 1≤ C→
        WB c.chart.target s m C (zbY (G ∘ c.chart.symm))→
        zbX (fun p=>complexify ((G ∘ c.chart.symm) p))
          c.chart.target s m ((m.factorial:ℝ) * D m * C^m)∧
        WB c.chart.target s m ((m.factorial:ℝ) * E m * C^m)
          (zdb (G ∘ c.chart.symm)):=by
  obtain ⟨ρ,Q,hρ,hQ,hQa,hnear⟩:=c.Zia hF
  choose D hD hd using fun m=>zS8 c.chart.open_target
    zCo hQ hQa m
  choose E hE he using fun m=>ZoT c.chart.open_target
    zCo hQ hQa m
  refine ⟨ρ,D,E,hρ,hD,hE,?_⟩
  intro G hG C₀ hC₀ hCρ hb
  obtain ⟨hmap,hdom⟩:=hnear G hG C₀ hC₀ hCρ hb
  refine ⟨hdom,?_⟩
  intro m s C hs hC hj
  exact ⟨hd m (G ∘ c.chart.symm) s C hs hC (hG.comp c.smoothInverse) hmap hj,
    he m (G ∘ c.chart.symm) s C hs hC (hG.comp c.smoothInverse) hmap hj⟩
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zae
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
end SR.zae
namespace SR.zai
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
lemma XId {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {Ω U K:Set Base} (hΩ:IsOpen Ω) (hU:IsOpen U) (hK:IsCompact K)
    (hUK:U ⊆ K) (hKΩ:K ⊆ Ω) {ξ:Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ Ω,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ Ω,Good (zak F x) ξ)
    {ψ:Base→ ℝ} (hψ:ContDiff ℝ ∞ ψ) (Q:zae.Tensor→L[ℝ] ℝ)
    (H:ℕ→ ℝ) (hH: ∀ m,1≤ H m):
    ∃ (ρ:ℝ) (b:zou),0 < ρ∧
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
  obtain ⟨ρ,hρ,hall⟩:=Zic hF hΩ hU hK hUK hKΩ
    hξ hImm hgood hψ Q
  obtain ⟨b,hb⟩:=hall H hH
  exact ⟨ρ,b,hρ,hb⟩
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR.WE
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zDU {U:Set E} (hU:IsOpen U)
    {f:E→ V} (hf:ContDiff ℝ ∞ f) {s C:ℝ} {m:ℕ}
    (hs:0 < s) (hC:0≤ C)
    (hb: ∀ j≤ m+1,WB U 1 j (C/s^(j-1)) f)
    (v:E) (hv:‖v‖ ≤ 1):
    WB U s m C (fun x=>fderiv ℝ f x v):=by
  intro j hj x hx
  have hh:=((hb (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn v)
    j le_rfl x hx
  simp only [one_pow,one_mul,div_one,Nat.add_sub_cancel] at hh
  calc
    _≤ s^j*(‖v‖*(C/s^j)):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _=‖v‖*C:=by field_simp
    _≤ C:=mul_le_of_le_one_left hC hv
end SR.WE
namespace SR.JP
open WE
lemma ZCG {U:Set Base} (hU:IsOpen U)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) {s C:ℝ} {m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb: ∀ j≤ m+2,WB U 1 j (C/s^(j-2)) G)
    (w:Fin 7) (a:Fin 4):
    WB U s m C (fun p=>jet G (lowWord w) a p):=by
  let f:Base→ ℝ:=fun p=>G p a
  have hf:ContDiff ℝ ∞ f:=contDiff_pi.mp hG a
  have hp (j:ℕ) (hj:j≤ m+2):WB U 1 j (C/s^(j-2)) f:=
    (hb j hj).component hU.uniqueDiffOn zero_le_one
      (div_nonneg hC (pow_nonneg hs.le _)) hG.contDiffOn a
  have hzero:WB U s m C f:=by
    intro j hj x hx
    have hh:=hp j (by omega) j le_rfl x hx
    simp only [one_pow,one_mul] at hh
    calc
      _≤ s^j*(C/s^(j-2)):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _≤ s^j*(C/s^j):=mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hC (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _))) (pow_nonneg hs.le _)
      _=C:=by field_simp
  have hunit (v:Fin 2):‖cvV v‖ =1:=by
    simp only [cvV,Pi.norm_single,norm_one]
  have hfirst (v:Fin 2) (j:ℕ) (hj:j≤ m+1):
      WB U 1 j (C/s^(j-1)) (fun x=>fderiv ℝ f x (cvV v)):=by
    have hh:=(hp (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn (cvV v)
    have he:j+1-2=j-1:=by omega
    simpa only [hunit,one_mul,div_one,he] using hh
  have hone (v:Fin 2):
      WB U s m C (fun x=>fderiv ℝ f x (cvV v)):=by
    apply zDU hU hf hs hC _ (cvV v) (hunit v).le
    intro j hj
    apply (hp j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have htwo (v v':Fin 2):WB U s m C
      (fun x=>fderiv ℝ (fun y=>fderiv ℝ f y (cvV v')) x (cvV v)):=
    zDU hU
      ((hf.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const)
      hs hC (hfirst v') (cvV v) (hunit v).le
  fin_cases w
  · exact hzero
  · exact hone 0
  · exact hone 1
  · exact htwo 0 0
  · exact htwo 0 1
  · exact htwo 1 0
  · exact htwo 1 1
lemma zts {U:Set Base} (hU:IsOpen U)
    (K:Compacts Base) (hUK:U ⊆ K) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (G:Base→ Space),ContDiff ℝ ∞ G→ ∀ s C:ℝ,
      0 < s→ s≤ 1→ 0≤ C→
      (∀ j≤ m+2,WB U 1 j (C/s^(j-2)) G)→
      WB U s m (D+C) (lowJet G):=by
  obtain ⟨D,hD,hd⟩:=zeX hU isOpen_univ K.isCompact hUK
    (subset_univ _) (contDiff_id:ContDiff ℝ ∞ (id:Base→ Base)).contDiffOn m
  refine ⟨D,hD,?_⟩
  intro G hG s C hs hs1 hC hb
  apply WB.pi hU.uniqueDiffOn hs (by linarith)
  · intro i
    exact (contDiff_pi.mp (zep hG) i).contDiffOn
  · intro i
    cases i with
    | inl i=>
      exact ((hd s hs.le hs1).component hU.uniqueDiffOn hs.le
        (zero_le_one.trans hD) contDiff_id.contDiffOn i).mono_const (by linarith)
    | inr i=>
      exact (ZCG hU hG hs hs1 hC hb i.1 i.2).mono_const (by linarith)
end SR.JP
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR.JP
open WE
lemma zyD {U:Set Base} (hU:IsOpen U)
    (K:Compacts Base) (hUK:U ⊆ K) {C:ℝ} (hC:0≤ C):
    ∃ Q:Set LowJet,IsCompact Q∧ ∀ (G:Base→ Space),ContDiff ℝ ∞ G→
      WB U 1 2 C G→ MapsTo (lowJet G) U Q:=by
  obtain ⟨D,_,hd⟩:=zts hU K hUK 0
  refine ⟨Metric.closedBall 0 (D+C),isCompact_closedBall _ _,?_⟩
  intro G hG hb p hp
  have hj:=hd G hG 1 C zero_lt_one le_rfl hC (fun j hj=>by
    simpa only [one_pow,div_one] using hb.zaH (by omega:j≤ 2))
  simpa only [Metric.mem_closedBall,dist_zero_right] using hj.norm_le hp
end SR.JP
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open WE zae SM
lemma zuH {n:ℕ} {U:Set Base} {O:Set LowJet}
    {G:Base→ Space} (hO:IsOpen O) (hU:IsOpen U)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source):
    zkR hO hU P hP hG hQ K hKU hφ τ 0 e he hi hKe=0:=by
  have hz:zvj hO hU P hP hG hQ K hKU hφ τ 0 0=0:=by
    ext Z x k
    simp [zvj,zHw,zmC]
    rfl
  simp only [zkR,zuI,hz,
    zx7,zCS,LinearMap.zero_comp,LinearMap.comp_zero]
namespace zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ} {K:Compacts Base}
public def zyz (c:zau P 0 G hG φ K 1 1)
    (τ:ℝ) (s:ℝ≥0) (hs:s≤ 1):zau P 0 G hG φ K τ s where
  U:=c.U
  O:=c.O
  openU:=c.openU
  openO:=c.openO
  smoothP:=c.smoothP
  mapsG:=c.mapsG
  supportU:=c.supportU
  smoothPhase:=c.smoothPhase
  e:=c.e
  smoothForward:=c.smoothForward
  smoothInverse:=c.smoothInverse
  supportChart:=c.supportChart
  phase:=c.phase
  smoothMap:=c.smoothMap
  domain:=c.domain
  C:=c.C
  D:=fun _=>0
  J:=c.J
  nonnegC:=c.nonnegC
  nonnegD:=fun _=>le_rfl
  oneLEJ:=c.oneLEJ
  coordinates:=c.coordinates
  coefficients:=fun m=>zOf (c.coefficients m) s.coe_nonneg hs
  polynomial:=by
    intro m Z
    rw [zuH]
    simp only [LinearMap.zero_apply,map_zero,zero_div,zero_mul,le_refl]
@[simp] lemma XaF (c:zau P 0 G hG φ K 1 1)
    (τ:ℝ) (s:ℝ≥0) (hs:s≤ 1):(c.zyz τ s hs).e=c.e:=rfl
@[simp] lemma XaD (c:zau P 0 G hG φ K 1 1)
    (τ:ℝ) (s:ℝ≥0) (hs:s≤ 1):(c.zyz τ s hs).C=c.C:=rfl
@[simp] lemma XaE (c:zau P 0 G hG φ K 1 1)
    (τ:ℝ) (s:ℝ≥0) (hs:s≤ 1):(c.zyz τ s hs).J=c.J:=rfl
end zau
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae RM
public def za8:Fin 3→ Fin 0→ Expression:=fun _=>Fin.elim0
lemma XkX
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    {KE KV Ω:Set SM.Base}
    (hKE:IsCompact KE) (hKV:IsCompact KV)
    (hEK:e.source ⊆ KE) (hVK:e.target ⊆ KV) (hKVΩ:KV ⊆ Ω)
    (hdom:zb6 ((G ∘ pI.symm) ∘ e.symm) Ω):
    ∃ c:zau za8 0 G hG φ K 1 1,
      c.e=e∧(∀ m,c.D m=0):=by
  have hmap:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm):=
    (hG.comp pI.symm.contDiff).comp hi
  choose J hJ hj using fun m=>zeX e.open_source isOpen_univ
    hKE hEK (subset_univ KE) he.contDiffOn m
  choose C hC hc using fun m=>(hdom.zet hmap).zS9
    e.open_target hKV hVK hKVΩ (m+1)
  have hdomain:zb6 ((G ∘ pI.symm) ∘ e.symm) e.target:=
    ⟨e.open_target,fun x hx=>hdom.determinant x (hKVΩ (hVK hx)),
      fun x hx=>hdom.good x (hKVΩ (hVK hx))⟩
  have hP: ∀ k l,(za8 k l).zam univ:=fun _ l=>Fin.elim0 l
  refine ⟨{
    U:=univ
    O:=univ
    openU:=isOpen_univ
    openO:=isOpen_univ
    smoothP:=hP
    mapsG:=mapsTo_univ _ _
    supportU:=subset_univ _
    smoothPhase:=hφ
    e:=e
    smoothForward:=he.contDiffOn
    smoothInverse:=hi.contDiffOn
    supportChart:=hKe
    phase:=hphase
    smoothMap:=hmap
    domain:=hdomain.zet hmap
    C:=C
    D:=fun _=>0
    J:=J
    nonnegC:=fun m=>zero_le_one.trans (hC m)
    nonnegD:=fun _=>le_rfl
    oneLEJ:=hJ
    coordinates:= ?_
    coefficients:=fun m=>hc m 1 zero_lt_one le_rfl
    polynomial:= ?_
  },rfl,fun _=>rfl⟩
  · intro m j _ hjm x hx
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  · intro m Z
    rw [zuH]
    simp
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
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
lemma XIb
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
    (H Pjet:ℕ→ ℝ) (hH: ∀ m,1≤ H m) (hPjet: ∀ m,0≤ Pjet m):
    ∃ (ρ₀:ℝ) (p:zc7 za8),
      0 < ρ₀∧p.U=U₀∧p.O=univ∧(∀ m,p.D m=0)∧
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
  obtain ⟨ρ₀,hρ₀,hall⟩:=zQb hF hΩ hU hK hUK hKΩ
    hξ hImm hgood S hS hU₀ K₀ hU₀K hSU₀ hφ hphase ψ Q hmargin
  obtain ⟨p,hU,hO,hD,hdata⟩:=hall H Pjet hH hPjet
  exact ⟨ρ₀,p,hρ₀,hU,hO,hD,hdata⟩
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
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
lemma Zib
    {F:Base→ Space} (hF:ContDiff ℝ ∞ F)
    (Ω U K:Fin 3→ Set SM.Base)
    (hΩ: ∀ j,IsOpen (Ω j)) (hU: ∀ j,IsOpen (U j))
    (hK: ∀ j,IsCompact (K j))
    (hUK: ∀ j,U j ⊆ K j) (hKΩ: ∀ j,K j ⊆ Ω j)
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
    (hmargin: ∀ j x,x∈ U j→ ρ + ‖Q j‖*r≤ Q j (reference x)∧
      Q j (reference x)≤ R - ‖Q j‖*r)
    : ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (H:Fin 3→ ℕ→ ℝ) (Pjet:ℕ→ ℝ),
      (∀ j m,1≤ H j m)→ (∀ m,0≤ Pjet m)→
      ∃ p:Fin 3→ zc7 za8,
      (∀ j,(p j).U=U₀)∧(∀ j,(p j).O=univ)∧
      (∀ j m,(p j).D m=0)∧
      ∀ (G:Base→ Space) (_hG:ContDiff ℝ ∞ G) (C₀:ℝ),
        0≤ C₀→ C₀ < ρ₀→
        SR.WE.WB univ 1 2 C₀
          ((G ∘ pI.symm) - (F ∘ pI.symm))→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ j m,WB (zby (ξ j) (hξ j) (U j) (hU j)).target
          s m (H j m) (zbY ((G ∘ pI.symm) ∘
            (zby (ξ j) (hξ j) (U j) (hU j)).symm)))→
        (∀ m j,j≤ m+2→ WB U₀ 1 j
          (Pjet m / (s:ℝ)^(j-2)) G)→
        ∀ (τ r':ℝ),r'≤ r→
        ∃ d:zcs za8 0 τ s r' ρ R reference,
          d.Fits p∧d.G=G∧d.phase=φ∧d.support=S∧
          (∀ j,(d.solver j).e=zby (ξ j) (hξ j) (U j) (hU j))∧
          (∀ j x,(d.data j).cutoff x=ψ j x)∧
          (∀ j,(d.data j).form=fun _=>Q j):=by
  classical
  choose a ha hall using fun j=>zQb
    hF (hΩ j) (hU j) (hK j) (hUK j) (hKΩ j) (hξ j) (hImm j) (hgood j)
    (S j) (hS j) hU₀ K₀ hU₀K (hSU₀ j) (hφ j) (hphase j) (ψ j) (Q j)
    (hmargin j)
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
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ r' hr
  choose c d hfit he hcut hform using fun j=>hdata j G hG C₀ hC₀
    (hCρ.trans_le (hρa j)) hclose s hs hs1 (hjet j) hpref τ
  refine ⟨{
    G:=G
    smoothG:=hG
    phase:=φ
    support:=S
    solver:=c
    data:=fun j=>(d j).zpF r' hr
  },?_,rfl,rfl,rfl,he,hcut,hform⟩
  exact fun j=>(hfit j).zpF r' hr
lemma XIc
    {F:Base→ Space} (hF:ContDiff ℝ ∞ F)
    (Ω U K:Fin 3→ Set SM.Base)
    (hΩ: ∀ j,IsOpen (Ω j)) (hU: ∀ j,IsOpen (U j))
    (hK: ∀ j,IsCompact (K j))
    (hUK: ∀ j,U j ⊆ K j) (hKΩ: ∀ j,K j ⊆ Ω j)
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
    (hmargin: ∀ j x,x∈ U j→ ρ + ‖Q j‖*r≤ Q j (reference x)∧
      Q j (reference x)≤ R - ‖Q j‖*r)
    (H:Fin 3→ ℕ→ ℝ) (Pjet:ℕ→ ℝ)
    (hH: ∀ j m,1≤ H j m) (hPjet: ∀ m,0≤ Pjet m):
    ∃ (ρ₀:ℝ) (p:Fin 3→ zc7 za8),
      0 < ρ₀∧(∀ j,(p j).U=U₀)∧(∀ j,(p j).O=univ)∧
      (∀ j m,(p j).D m=0)∧
      ∀ (G:Base→ Space) (_hG:ContDiff ℝ ∞ G) (C₀:ℝ),
        0≤ C₀→ C₀ < ρ₀→
        SR.WE.WB univ 1 2 C₀
          ((G ∘ pI.symm) - (F ∘ pI.symm))→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ j m,WB (zby (ξ j) (hξ j) (U j) (hU j)).target
          s m (H j m) (zbY ((G ∘ pI.symm) ∘
            (zby (ξ j) (hξ j) (U j) (hU j)).symm)))→
        (∀ m j,j≤ m+2→ WB U₀ 1 j
          (Pjet m / (s:ℝ)^(j-2)) G)→
        ∀ (τ r':ℝ),r'≤ r→
        ∃ d:zcs za8 0 τ s r' ρ R reference,
          d.Fits p∧d.G=G∧d.phase=φ∧d.support=S∧
          (∀ j,(d.solver j).e=zby (ξ j) (hξ j) (U j) (hU j))∧
          (∀ j x,(d.data j).cutoff x=ψ j x)∧
          (∀ j,(d.data j).form=fun _=>Q j):=by
  obtain ⟨ρ₀,hρ₀,hall⟩:=Zib hF Ω U K hΩ hU hK
    hUK hKΩ ξ hξ hImm hgood S hS hU₀ K₀ hU₀K hSU₀ φ hφ hphase ψ Q hmargin
  obtain ⟨p,hU,hO,hD,hdata⟩:=hall H Pjet hH hPjet
  exact ⟨ρ₀,p,hρ₀,hU,hO,hD,hdata⟩
end SR.JP.Perturbation
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zh9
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
    : ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→
    ∃ p:A.centers→ Fin 3→ zc7 za8,
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
        ∀ (τ r':ℝ),r'≤ r→
        ∃ d: ∀ i,zcs za8 0 τ s r' ρ R (reference i),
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
  choose a ha hall using fun i:A.centers=>Zib
    (A.za3 i hF) (Ω i) (U i) (K i) (hΩ i) (hU i) (hK i) (hUK i) (hKΩ i)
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
  intro P hP
  let H:A.centers→ Fin 3→ ℕ→ ℝ:=fun i j m=>1 + E i j m * P m
  let Pjet:A.centers→ ℕ→ ℝ:=fun i m=>L * V i m * P m
  have hH (i j m):1≤ H i j m:=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hE i j m)) (hP m))
  have hPjet (i m):0≤ Pjet i m:=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hV i m)) (hP m)
  choose p _ _ _ hdata using fun i=>hall i (H i) (Pjet i) (hH i) (hPjet i)
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ r' hr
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
    have hh:=he i j m G s (P m) hs hs1 (hP m) hG (hp m)
    apply (show WE.WB (e i j).target s m (E i j m * P m)
      (zbY ((A.zaj i G ∘ pI.symm) ∘ (e i j).symm)) from
      by simpa only [A.zei] using hh).mono_const
    exact le_add_of_nonneg_left zero_le_one
  have hprefix (i m j) (hj:j≤ m+2):WE.WB (U₀ i) 1 j
      (Pjet i m / (s:ℝ)^(j-2)) (A.zaj i G):=by
    have hread:=(hv i m G s (P m) hs hs1 (hP m) hG (hp m) j (by omega)).linear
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
      (hprefix i) τ r' hr
  exact ⟨d,hfit,hmap,hphase',hsupp,he',hcut,hform⟩
lemma XIa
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
    (P:ℕ→ ℝ) (hP: ∀ m,0≤ P m):
    ∃ (ρ₀:ℝ) (p:A.centers→ Fin 3→ zc7 za8),
      0 < ρ₀∧ ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
        ∀ (τ r':ℝ),r'≤ r→
        ∃ d: ∀ i,zcs za8 0 τ s r' ρ R (reference i),
          (∀ i,(d i).Fits (p i))∧
          (∀ i,(d i).G=A.zaj i G)∧
          (∀ i,(d i).phase=φ i)∧(∀ i,(d i).support=S i)∧
          (∀ i j,((d i).solver j).e=
            zby (ξ i j) (hξ i j) (U i j) (hU i j))∧
          (∀ i j x,((d i).data j).cutoff x=ψ i j x)∧
          (∀ i j,((d i).data j).form=fun _=>Q i j):=by
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.Zh9 F hF Ω U K hΩ hU hK
    hUK hKΩ ξ hξ hImm hgood S hS U₀ hU₀ K₀ hU₀K hSU₀ φ hφ hphase ψ Q reference hmargin
  obtain ⟨p,hdata⟩:=hall P hP
  exact ⟨ρ₀,p,hρ₀,hdata⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zh1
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
    : ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→
    ∃ p:A.centers→ Fin 3→ zc7 za8,
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
        ∀ (τ r':ℝ),r'≤ r→
        ∃ d: ∀ i,zcs za8 0 τ s r' ρ R (reference i),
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
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.Zh9 F hF Ω U K hΩ hU hK hUK hKΩ
    ξ hξ hImm (fun i j x hx=>zqg (hw i j) (hgood i j x hx))
    (fun i _=>A.zan i) hsupport U₀ hU₀ K₀ hU₀K (fun i _=>hSU₀ i)
    φ hφ hphase ψ (fun i j=>(Q i).Q j) reference hmargin
  refine ⟨ρ₀,hρ₀,?_⟩
  intro P hP
  obtain ⟨p,hdata⟩:=hall P hP
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ r' hr
  obtain ⟨d,hfit,hmap,hphases,hsupp,he,hcut,hform⟩:=
    hdata G hG B hB hBρ hclose s hs hs1 hp τ r' hr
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
lemma ZVD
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
    (P:ℕ→ ℝ) (hP: ∀ m,0≤ P m):
    ∃ (ρ₀:ℝ) (p:A.centers→ Fin 3→ zc7 za8),
      0 < ρ₀∧ ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
        ∀ (τ r':ℝ),r'≤ r→
        ∃ d: ∀ i,zcs za8 0 τ s r' ρ R (reference i),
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
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.Zh1 F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀ reference hmargin
  obtain ⟨p,hdata⟩:=hall P hP
  exact ⟨ρ₀,p,hρ₀,hdata⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zdV Set Filter
lemma zcJ.ZfW {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):0≤ b.zka:=by
  have hc:=znY 4 m q b.nonnegK
  have hc':=b.nonnegC
  have hn:=b.nonnegN
  have hj:=zero_le_one.trans b.oneLEJ
  unfold zcJ.zka zcJ.zkX
  positivity
lemma zcJ.zxN {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):0≤ b.size:=by
  have hc:=znY 4 m q b.nonnegK
  have hc':=b.nonnegC
  have hn:=b.nonnegN
  have hj:=zero_le_one.trans b.oneLEJ
  unfold zcJ.size zcJ.zkX
  positivity
lemma ZXS {n:ℕ} {ι:Type*} {φ:ι→ Base→ ℝ}
    {Z:ι→ Field n} {τ s C P:ℝ} {m:ℕ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hC:0≤ C) (hP:0≤ P)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hZ: ∀ i,ContDiff ℝ ∞ (Z i))
    (hbZ: ∀ i,SR.WE.WB univ s (m + 1) C (Z i))
    (hpφ: ∀ i v,‖v‖ ≤ 1→ SR.WE.WB univ s m P (zaa v (φ i))):
    ∀ l,SR.WE.WB univ s m
      ((n:ℝ) * (2 ^ m * ((1 + 2 ^ m * P) * C / τ) * ((1 + 2 ^ m * P) * C / τ)))
      (zeD τ φ Z l):=by
  have hh (i j):=Zi7 isOpen_univ hτ hs hτs hC hC hP
    (hφ i).contDiffOn (hφ j).contDiffOn (hZ i).contDiffOn (hZ j).contDiffOn
    (hbZ i) (hbZ j) (hpφ i) (hpφ j)
  intro l
  rcases l with i | ⟨i,j,b⟩
  · exact (hh i i).1
  · cases b
    · exact (hh i j).1
    · exact (hh i j).2
lemma ZiU {ι:Type*} [Fintype ι]
    {F:RField 4} {φ ψ u:ι→ Base→ ℝ} {S:ι→ Set Base}
    (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    {δ τ s P:ℝ} (hδ:0≤ δ) (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s)
    (hs1:s≤ 1) (hP:0≤ P) (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) {q m:ℕ}
    (b: ∀ i,zcJ (c i) (u i) τ s q (m + 1))
    (hpφ: ∀ i v,‖v‖ ≤ 1→ SR.WE.WB univ s m P (zaa v (φ i))):
    let C:= ∑ i,(b i).zka
    ∀ l,SR.WE.WB univ s m
      ((4 * 2 ^ m * ((1 + 2 ^ m * P) * C) ^ 2) * δ ^ 2)
      (zeD τ φ (fun i=>(c i).amplitude (u i) δ τ q) l):=by
  classical
  dsimp only
  have hsum:0≤ ∑ i,(b i).zka:=Finset.sum_nonneg fun i _=>(b i).ZfW
  have hb (i):=(c i).Zkg hδ hτ hs hτs hs1 (b i)
  have hb' (i):SR.WE.WB univ s (m + 1)
      ((∑ i,(b i).zka) * (δ * τ)) ((c i).amplitude (u i) δ τ q):=by
    exact (hb i).mono_const (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _=>(b j).ZfW) (Finset.mem_univ i))
      (mul_nonneg hδ hτ.le))
  have hsm i:=((c i).zgh (b i).smoothAmplitude δ τ q).1
  have hh:=ZXS hτ hs hτs (mul_nonneg hsum (mul_nonneg hδ hτ.le))
    hP hφ hsm hb' hpφ
  intro l
  convert hh l using 1
  field_simp
  ring
public structure zd8 {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    (c:zgg F φ S) (τ s:ℝ) (q m:ℕ) where
  K:ℝ
  J:ℝ
  D:ℝ
  E:ℝ
  T:ℝ
  nonnegK:0≤ K
  oneLEJ:1≤ J
  nonnegD:0≤ D
  oneLEE:1≤ E
  nonnegT:0≤ T
  coefficients:zbX (fun p=>complexify (F (c.e p)))
    c.V s (m + q + 1) K
  coordinate: ∀ j,1≤ j→ j≤ m→ ∀ p∈ c.U,
    ‖iteratedFDerivWithin ℝ j c.χ c.U p‖ ≤ J
  coordinateDerivative: ∀ v,‖v‖ ≤ 1→ WB c.U τ m D (zaa v c.χ)
  inverseCoordinate: ∀ j,1≤ j→ j≤ m + q + 1→ ∀ p∈ c.V,
    ‖iteratedFDerivWithin ℝ j c.e c.V p‖ ≤ E
  inverseDerivative: ∀ v,‖v‖ ≤ 1→ WB c.V s (m + q + 1) T (zaa v c.e)
public def zd8.zt5 {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):ℝ:=
  4 * (2 ^ (m + q + 1) * (2 ^ (m + q + 1) *
    ((m + q + 1).factorial:ℝ) * b.E ^ (m + q + 1) * b.T) * b.T)
lemma zd8.zLg {n:ℕ} {F:RField n}
    {φ:Base→ ℝ} {S:Set Base} {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):0≤ b.zt5:=by
  have he:=zero_le_one.trans b.oneLEE
  have ht:=b.nonnegT
  unfold zd8.zt5
  positivity
public def zd8.toznw {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {τ s C:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m) (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    {A:Base→ zbg} (hA:ContDiff ℝ ∞ A)
    (hbA:SR.WE.WB univ s (m + q + 1) C A):znw c A τ s q m where
  K:=b.K
  C:=b.zt5 * C
  J:=b.J
  D:=b.D
  nonnegK:=b.nonnegK
  nonnegC:=mul_nonneg b.zLg hC
  oneLEJ:=b.oneLEJ
  nonnegD:=b.nonnegD
  smoothA:=zDe c.domain.isOpen hA.contDiffOn c.smoothe (mapsTo_univ _ _)
  coefficients:=b.coefficients
  coordinate:=b.coordinate
  coordinateDerivative:=b.coordinateDerivative
  forcing:=by
    have hc:=hbA.zgY c.domain.isOpen.uniqueDiffOn isOpen_univ.uniqueDiffOn hs hs1
      b.oneLEE hC c.smoothe hA.contDiffOn (mapsTo_univ _ _) b.inverseCoordinate
    have hC':0≤ ((m + q + 1).factorial:ℝ) * C * b.E ^ (m + q + 1):=by
      have he:=zero_le_one.trans b.oneLEE
      positivity
    have hh:=zB7 c.domain.isOpen hs hC' b.nonnegT
      (hA.contDiffOn.comp c.smoothe (mapsTo_univ _ _)) c.smoothe hc b.inverseDerivative
    convert hh using 1 <;> first | rfl | unfold zd8.zt5; ring
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open Set
public def zcJ.zaH {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m r:ℕ}
    (b:zcJ c u τ s q m) (hr:r≤ m):zcJ c u τ s q r where
  K:=b.K
  C:=b.C
  N:=b.N
  J:=b.J
  D:=b.D
  nonnegK:=b.nonnegK
  nonnegC:=b.nonnegC
  nonnegN:=b.nonnegN
  oneLEJ:=b.oneLEJ
  nonnegD:=b.nonnegD
  smoothAmplitude:=b.smoothAmplitude
  coefficients:=b.coefficients.zaH (by omega)
  amplitude:=b.amplitude.zaH (by omega)
  normal:=b.normal.zaH (by omega)
  coordinate:=fun j hj hle=>b.coordinate j hj (hle.trans hr)
  coordinateDerivative:=fun v hv=>(b.coordinateDerivative v hv).zaH hr
public def zd8.zfO {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):ℝ:=
  (m.factorial:ℝ) * (2 ^ m * (zll n m b.K q * b.zt5)) * b.J ^ m
public def zd8.zhg {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):ℝ:=
  4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) *
    (2 ^ m * (zck n (m + q) b.K ^ (q + 1) * b.zt5)) *
    b.J ^ m) * b.D) * b.D)
lemma zd8.zsV {n:ℕ} {F:RField n}
    {φ:Base→ ℝ} {S:Set Base} {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):0≤ b.zfO:=by
  have hc:=zzI n m q b.nonnegK
  have hj:=zero_le_one.trans b.oneLEJ
  have hf:=b.zLg
  unfold zd8.zfO
  positivity
lemma zd8.zzt {n:ℕ} {F:RField n}
    {φ:Base→ ℝ} {S:Set Base} {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):0≤ b.zhg:=by
  have hc:=zf7 n (m + q) b.nonnegK
  have hj:=zero_le_one.trans b.oneLEJ
  have hf:=b.zLg
  have hd:=b.nonnegD
  unfold zd8.zhg
  positivity
lemma zd8.ZhS {n:ℕ} {F:RField n}
    {φ:Base→ ℝ} {S:Set Base} {c:zgg F φ S} {τ s C:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m) (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    {A:Base→ zbg} (hA:ContDiff ℝ ∞ A)
    (hbA:SR.WE.WB univ s (m + q + 1) C A):
    (b.toznw hs hs1 hC hA hbA).size=b.zfO * C:=by
  dsimp [znw.size,zd8.toznw,zd8.zfO]
  ring
lemma zd8.ZhR {n:ℕ} {F:RField n}
    {φ:Base→ ℝ} {S:Set Base} {c:zgg F φ S} {τ s C:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m) (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    {A:Base→ zbg} (hA:ContDiff ℝ ∞ A)
    (hbA:SR.WE.WB univ s (m + q + 1) C A):
    (b.toznw hs hs1 hC hA hbA).residual=
      b.zhg * (τ / s) ^ (q + 1) * C:=by
  dsimp [znw.residual,zd8.toznw,zd8.zhg]
  ring
lemma ZqH {ι:Type*} [Fintype ι] [DecidableEq ι]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {φ ψ u:ι→ Base→ ℝ} {S:ι→ Set Base}
    (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    (d: ∀ l:zb4 ι,zgg F (zgv φ l) (zpi S l))
    {τ s P:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hP:0≤ P) (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (q r m:ℕ)
    (b: ∀ i,zcJ (c i) (u i) τ s q (m + r + 1 + 1))
    (g: ∀ l,zd8 (d l) τ s r m)
    (hpφ: ∀ i v,‖v‖ ≤ 1→ SR.WE.WB univ s (m + r + 1) P (zaa v (φ i))):
    ∃ B R:ℝ,0≤ B∧0≤ R∧ ∀ δ:ℝ,0≤ δ→
      let Z:=fun i=>(c i).amplitude (u i) δ τ q
      let V:=fun p=> ∑ l,(d l).solve τ (zeD τ φ Z l) r p
      ContDiff ℝ ∞ V∧tsupport V ⊆ ⋃ i,S i∧
      SR.WE.WB univ τ m (B * δ ^ 2) V∧
      SR.WE.WB univ τ m (R * (τ / s) ^ (r + 1) * δ ^ 2)
        (fun p=>zbA F V p + zgO τ φ Z p):=by
  classical
  let Q:ℝ:=4 * 2 ^ (m + r + 1) * ((1 + 2 ^ (m + r + 1) * P) * ∑ i,(b i).zka) ^ 2
  have hQ:0≤ Q:=by dsimp [Q]; positivity
  refine ⟨(∑ l,(g l).zfO) * Q,(∑ l,(g l).zhg) * Q,
    mul_nonneg (Finset.sum_nonneg fun l _=>(g l).zsV) hQ,
    mul_nonneg (Finset.sum_nonneg fun l _=>(g l).zzt) hQ,?_⟩
  intro δ hδ
  dsimp only
  let Z:=fun i=>(c i).amplitude (u i) δ τ q
  have hZ (i):=(c i).zgh (b i).smoothAmplitude δ τ q
  have hbA:=ZiU c hδ hτ hs hτs hs1 hP hφ b hpφ
  have hA:=zqH hφ (fun i=>(hZ i).1) τ
  let budget:=fun l=>(g l).toznw hs hs1 (mul_nonneg hQ (sq_nonneg δ)) (hA l) (hbA l)
  obtain ⟨hsm,hsp,hsize,hres⟩:=zXg hF hφ
    (fun i=>(hZ i).1) (fun i=>(hZ i).2) d hτ hs hτs hs1 r m budget
  refine ⟨hsm,hsp,?_,?_⟩
  · have he:(∑ l,(budget l).size)=((∑ l,(g l).zfO) * Q) * δ ^ 2:=by
      simp only [budget,zd8.ZhS,← Finset.sum_mul]
      ring
    rwa [he] at hsize
  · have he:(∑ l,(budget l).residual)=
        ((∑ l,(g l).zhg) * Q) * (τ / s) ^ (r + 1) * δ ^ 2:=by
      simp only [budget,zd8.ZhR,← Finset.sum_mul]
      ring
    rwa [he] at hres
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open Set
open SR.zav (zew displacement)
public def zcJ.zhg {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):ℝ:=
  4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) *
    (2 ^ m * (zck 4 (m + q) b.K ^ (q + 1) * b.zkX)) *
    b.J ^ m) * b.D) * b.D)
lemma zcJ.zzt {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):0≤ b.zhg:=by
  have hc:=zf7 4 (m + q) b.nonnegK
  have hn:=b.nonnegN
  have hC:=b.nonnegC
  have hj:=zero_le_one.trans b.oneLEJ
  have hd:=b.nonnegD
  unfold zcJ.zhg zcJ.zkX
  positivity
lemma zcJ.ZeE {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):b.residual=b.zhg * (τ / s) ^ (q + 1):=by
  unfold zcJ.residual zcJ.zhg
  ring
lemma zJE {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {φ:ι→ Base→ ℝ} {Z:ι→ Field n} (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (hZ: ∀ i,ContDiff ℝ ∞ (Z i)) (τ:ℝ):ContDiff ℝ ∞ (zgO τ φ Z):=by
  rw [zAo]
  exact ContDiff.sum fun l _=>
    contDiffOn_univ.mp (zjq ((zNW hφ) l).contDiffOn
      ((zqH hφ hZ τ) l).contDiffOn τ)
lemma zT5 {n:ℕ} {ι:Type*} [Fintype ι]
    {φ:ι→ Base→ ℝ} {Z:ι→ Field n} (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (hZ: ∀ i,ContDiff ℝ ∞ (Z i)) (τ:ℝ):ContDiff ℝ ∞ (zfC τ φ Z):=by
  apply contDiffOn_univ.mp
  apply ContDiffOn.sum
  intro i hi
  apply contDiffOn_pi.mpr
  intro k
  exact zav.zrE
    (zav.zoK isOpen_univ (hφ i).contDiffOn (hZ i).contDiffOn τ _)
    (zav.zoK isOpen_univ (hφ i).contDiffOn (hZ i).contDiffOn τ _)
lemma XeG {ι:Type*} [Fintype ι] [DecidableEq ι]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {φ ψ u:ι→ Base→ ℝ} {S:ι→ Set Base}
    (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    (d: ∀ l:zb4 ι,zgg F (zgv φ l) (zpi S l))
    {τ s P:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hP:0≤ P) (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (q m:ℕ)
    (b: ∀ i,zcJ (c i) (u i) τ s q (m + 1 + q + 1 + 1))
    (g: ∀ l,zd8 (d l) τ s q (m + 1))
    (hpφ: ∀ i v,‖v‖ ≤ 1→ SR.WE.WB univ s (m + 1 + q + 1) P (zaa v (φ i))):
    ∃ C E T:ℝ,0≤ C∧0≤ E∧0≤ T∧ ∀ δ:ℝ,0≤ δ→ δ≤ τ→
      let Z:=fun i=>(c i).amplitude (u i) δ τ q
      let X:=zew τ φ Z
      let V:=fun p=> ∑ l,(d l).solve τ (zeD τ φ Z l) q p
      let U:=fun p=>X p + V p
      ContDiff ℝ ∞ U∧tsupport U ⊆ ⋃ i,S i∧
      SR.WE.WB univ τ m (C * (δ * τ)) U∧
      SR.WE.WB univ τ m (E * δ * (τ / s) ^ (q + 1) + T * (δ ^ 3 / τ))
        (fun p=>za7 (fun x=>F x + U x) p - za7 F p - zfC τ φ Z p):=by
  classical
  let low:=fun i=>(b i).zaH (r:=m + 1) (by omega)
  let A:ℝ:= ∑ i,(low i).size
  let L:ℝ:= ∑ i,(low i).zhg
  have hA:0≤ A:=Finset.sum_nonneg fun i _=>(low i).zxN
  have hL:0≤ L:=Finset.sum_nonneg fun i _=>(low i).zzt
  obtain ⟨B,R,hB,hR,hv⟩:=ZqH hF c d hτ hs hτs hs1
    hP hφ q q (m + 1) b g hpφ
  refine ⟨A + B,L + R,4 * 2 ^ m * (2 * A * B + B ^ 2),add_nonneg hA hB,
    add_nonneg hL hR,by positivity,?_⟩
  intro δ hδ hδτ
  dsimp only
  let Z:=fun i=>(c i).amplitude (u i) δ τ q
  let X:=zew τ φ Z
  let V:=fun p=> ∑ l,(d l).solve τ (zeD τ φ Z l) q p
  obtain ⟨hZ,hX,hXsp,hXb,hXr⟩:=zXb hF c hδ hτ hs hτs hs1 q (m + 1) low
  obtain ⟨hV,hVsp,hVb,hVr⟩:=hv δ hδ
  have hXS:ContDiffOn ℝ ∞ X univ:=hX.contDiffOn
  have hVS:ContDiffOn ℝ ∞ V univ:=hV.contDiffOn
  have hXb':SR.WE.WB univ τ (m + 1) (A * δ * τ) X:=by
    convert hXb using 1
    first | rfl | ring
  have hc:=zB9 isOpen_univ hτ hδ hδτ hA hB hXS hVS hXb' hVb
  have hXS0:=zgJ isOpen_univ hF.contDiffOn hXS
  have hVS0:=(zgJ isOpen_univ hF.contDiffOn hVS).add
    (zJE hφ (fun i=>(hZ i).1) τ).contDiffOn
  have hCS0:=(zgJ isOpen_univ hXS hVS).add
    (zlg isOpen_univ hVS)
  have hη:0≤ (τ / s) ^ (q + 1):=by positivity
  have hτ1:=hτs.trans hs1
  have hδ1:=hδτ.trans hτ1
  have hXR:SR.WE.WB univ τ m (L * δ * (τ / s) ^ (q + 1)) (zbA F X):=by
    apply (hXr.zaH (Nat.le_succ m)).mono_const
    have he:(∑ i,(low i).residual) * (δ * τ)=L * δ * (τ / s) ^ (q + 1) * τ:=by
      simp only [zcJ.ZeE,← Finset.sum_mul,L]
      ring
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hτ1
  have hVR:SR.WE.WB univ τ m (R * δ * (τ / s) ^ (q + 1))
      (fun p=>zbA F V p + zgO τ φ Z p):=by
    apply (hVr.zaH (Nat.le_succ m)).mono_const
    have hd2:δ ^ 2≤ δ:=by nlinarith
    calc
      R * (τ / s) ^ (q + 1) * δ ^ 2≤ R * (τ / s) ^ (q + 1) * δ:=
        mul_le_mul_of_nonneg_left hd2 (mul_nonneg hR hη)
      _=_:=by ring
  refine ⟨hX.add hV,?_,?_,?_⟩
  · intro p hp
    by_contra hn
    have hx:p ∉ tsupport X:=fun hh=>hn (hXsp hh)
    have hy:p ∉ tsupport V:=fun hh=>hn (hVsp hh)
    have he:(fun p=>X p + V p)=ᶠ[nhds p] fun _=>0:=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx,
        notMem_tsupport_iff_eventuallyEq.mp hy] with x hx hy
      simp [hx,hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hp
  · have hb:=(hXb.zaH (Nat.le_succ m)).add isOpen_univ.uniqueDiffOn hτ.le hXS hVS
      (hVb.zaH (Nat.le_succ m))
    apply hb.mono_const
    change A * (δ * τ) + B * δ ^ 2≤ (A + B) * (δ * τ)
    nlinarith [mul_le_mul_of_nonneg_left hδτ (mul_nonneg hB hδ)]
  · have hb:=((hXR.add isOpen_univ.uniqueDiffOn hτ.le hXS0 hVS0 hVR).add
      isOpen_univ.uniqueDiffOn hτ.le (hXS0.add hVS0) hCS0 hc)
    have he:L * δ * (τ / s) ^ (q + 1) + R * δ * (τ / s) ^ (q + 1) +
        (4:ℝ) * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ)=
        (L + R) * δ * (τ / s) ^ (q + 1) +
        4 * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ):=by ring
    norm_num only [Nat.cast_ofNat] at hb
    rw [he] at hb
    apply hb.congr
    intro p hp
    have hh:=zXf (hF.differentiable (by simp) p)
      (hV.differentiable (by simp) p) (fun i=>(hφ i).differentiable (by simp) p)
      (fun i=>(hZ i).1.differentiable (by simp) p) τ (zfC τ φ Z)
    simpa only [Z,X,V,sub_self,add_zero] using hh
end SR.RM
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
lemma zJ1 (δ:ℝ) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG):
    zcM (c.zed δ q b)=
      (zfi c.e c.smoothForward (zad K) c.supportChart (c.zc1 δ q b):
        SM.Field 4):=by
  funext x
  change (zfi c.e c.smoothForward (zad K) c.supportChart (c.zc1 δ q b))
    (pI (pI.symm x))=_
  rw [pI.apply_symm_apply]
public def zl0 (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):RField 4:=
  zav.displacement τ (zaB φ) (zcM (c.zed δ q b))
lemma zXA (δ:ℝ) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG):
    ContDiff ℝ ∞ (c.zl0 δ q b)∧
      tsupport (c.zl0 δ q b) ⊆ (zad K:Set SM.Base):=by
  unfold zl0
  rw [c.zJ1]
  exact zR5 c.e c.smoothForward (zad K) c.supportChart
    (zaB φ) (c.smoothPhase.comp pI.symm.contDiff) τ (c.zc1 δ q b)
public def zt7 (q m:ℕ) (N:ℝ):ℝ:=
  (m.factorial:ℝ) * 2 ^ m * zi1 (zat P) c.C c.D q m N * c.J m ^ m
lemma zXy {δ A N:ℝ} (hδ:0≤ δ) (hτ:0 < τ)
    (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q m:ℕ) (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (za0 (P:=P) q m) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (za0 (P:=P) q m) b≤ A):
    SR.WE.WB Set.univ τ m (c.zt7 q m N * A * (δ * τ)) (c.zl0 δ q b):=by
  have hz:=zJ2 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b hb
  have hbudget:=zwi (zat P) c.C c.D c.nonnegC q m hN
  have hh:=zR3 c.e c.smoothForward (zad K) c.supportChart
    (zaB φ) c.phase hs hτ hτs (hτs.trans (show (s:ℝ)≤ 1 from hs1))
    (show 0≤ zi1 (zat P) c.C c.D q m N * A * (δ * τ) by positivity)
    (c.oneLEJ m) (c.coordinates m) (c.zc1 δ q b) hz
  unfold zl0
  rw [c.zJ1]
  convert hh using 1
  unfold zt7
  ring
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
public def zwB (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=zbg) c.zbG:=
  ((SM.zgl τ (zfV c.smoothMap) c.zbG).restrictScalars ℝ +
    c.operator) (c.zc1 δ q b)
public def zqd (m:ℕ):ℝ:=max (SM.zck 4 m (c.C m))
  (c.D m * SM.zb7 4 (m + zat P) (c.C (m + zat P)))
public def zwA (q m:ℕ) (N:ℝ):ℝ:=
  zch.zdi (zat P + 1) c.κ c.zqd q m *
    (Real.sqrt 2 * 2 ^ (za0 (P:=P) q m) * N)
public def zwC (q m:ℕ) (N:ℝ):ℝ:=
  zd6 m (c.J m) (c.J (m + 1)) * 2 ^ m * c.zwA q m N
lemma Zzu {δ A N:ℝ} (hδ:0≤ δ) (hτ:0 < τ)
    (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (q m:ℕ) (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (za0 (P:=P) q m) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (za0 (P:=P) q m) b≤ A):
    zal c.zbG s m (c.zwB δ q b)≤
      (τ / s + ε / τ ^ zaK P) ^ (q + 1) * c.zwA q m N * A * (δ * τ):=by
  let V:=zfP δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) b
  have hv:=zs0 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) b
  have hr:=SM.ZH9 τ (zfV c.smoothMap)
    (c.zmd.zet c.smoothMap) c.zbG
    (zgG c.e (zad K) c.supportChart) hτ hs hτs hs1 hε
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial V
    hv.perpX hv.perpY hv.perpSecond q m
  rw [← SM.zFq] at hr
  change zal c.zbG s m (c.zwB δ q b)≤
    (τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      zch.zdi (zat P + 1) c.κ
        (fun r=>c.zqd r * zal c.zbG s
          (r + (zat P + 1)) V) q m at hr
  rw [zch.zIm (zat P + 1) c.κ c.zqd
    (fun r=>zal c.zbG s r V) q m] at hr
  have hseed:=zps c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) b hδ hτ.le hs hA hN
    (za0 (P:=P) q m) hb hn
  have hγ (j:ℕ):0≤ c.zqd j:=
    (SM.zf7 4 j (c.nonnegC j)).trans (le_max_left _ _)
  have hp:=zch.zoy (L:=zat P + 1) c.zQM hγ q m
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  apply hr.trans
  calc
    _≤ (τ / s + ε / τ ^ zaK P) ^ (q + 1) *
        (zch.zdi (zat P + 1) c.κ c.zqd q m *
          ((Real.sqrt 2 * 2 ^ (za0 (P:=P) q m) * A * N) * (δ * τ))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hseed hp) (pow_nonneg hη _)
    _=_:=by unfold zwA; ring
lemma zXH (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG)
    {y:SM.Base} (hy:y∈ c.e.target):
    zcS c.e.symm y (zcU P ε G (c.zl0 δ q b) (c.e.symm y))=
      realOsc τ (c.zwB δ q b) y:=by
  unfold zl0
  rw [c.zJ1,
    Zb1 c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
      c.smoothPhase τ ε c.e c.smoothForward c.smoothInverse c.supportChart c.phase (c.zc1 δ q b) hy]
  rfl
lemma zXz {δ A N:ℝ} (hδ:0≤ δ) (hτ:0 < τ)
    (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (q m:ℕ) (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (za0 (P:=P) q m) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (za0 (P:=P) q m) b≤ A):
    SR.WE.WB Set.univ τ m
      ((τ / s + ε / τ ^ zaK P) ^ (q + 1) * c.zwC q m N * A * (δ * τ))
      (zcU P ε G (c.zl0 δ q b)):=by
  let E:=(τ / s + ε / τ ^ zaK P) ^ (q + 1) * c.zwA q m N * A * (δ * τ)
  have hb':=c.Zzu hδ hτ hs hτs hs1 hε q m hA hN hn b hb
  have hE:0≤ E:=(apply_nonneg _ _).trans hb'
  have hw:=RM.zvw isOpen_univ hτ hτs hE (c.zwB δ q b).contDiff.contDiffOn
    ((zdl s m (c.zwB δ q b)).mono_const hb')
  have hr:WB c.e.target τ m (2 ^ m * E)
      (fun y=>zcS c.e.symm y
        (zcU P ε G (c.zl0 δ q b) (c.e.symm y))):=
    (hw.zcr c.e.open_target).congr (fun y hy=>c.zXH δ q b hy)
  have hsm:ContDiffOn ℝ ∞ (fun y=>zcS c.e.symm y
      (zcU P ε G (c.zl0 δ q b) (c.e.symm y))) c.e.target:=
    (RM.zrD (c.zwB δ q b).contDiff.contDiffOn τ).congr
      (fun y hy=>c.zXH δ q b hy)
  have hsupport:=((Zrw P ε G (c.zl0 δ q b)).trans
    (c.zXA δ q b).2).trans c.supportChart
  have hτ1:τ≤ 1:=hτs.trans (show (s:ℝ)≤ 1 from hs1)
  have hfield:=RM.zvt c.e.open_source c.smoothForward hτ.le hτ1
    (zero_le_one.trans (c.oneLEJ (m + 1))) (c.coordinates (m + 1))
  have hh:=Zjf c.e c.smoothForward c.smoothInverse hsupport hτ hτ1
    (show 0≤ 2 ^ m * E by positivity) (c.oneLEJ m)
    (zero_le_one.trans (c.oneLEJ (m + 1))) (c.coordinates m) hfield hsm hr
  convert hh using 1
  unfold zwC E
  ring
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE zbx
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def displacement (d:zbM c r ρ R reference) (hρ:0 < ρ)
    (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):RField 4:=
  c.zl0 δ q (d.amplitude hρ A)
lemma zlk (d:zbM c r ρ R reference) (hρ:0 < ρ)
    (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    ContDiff ℝ ∞ (d.displacement hρ δ q A)∧
      tsupport (d.displacement hρ δ q A) ⊆ (zad K:Set SM.Base):=
  c.zXA δ q (d.amplitude hρ A)
end zbM
lemma Zh3 {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:zc7 P) {ρ R:ℝ} (hρ:0 < ρ) (q m:ℕ) (C:ℝ):
    ∃ B E:ℝ,1≤ B∧1≤ E∧ ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:Base→ ℝ} {K:Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c:zau P ε G hG φ K τ s}
      {r:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),p.Fits d→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ A:SM.Base→ Tensor,0≤ C→ ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
      SR.WE.WB Set.univ s (zau.za0 (P:=P) q m) C A→
      SR.WE.WB Set.univ τ m (B * (δ * τ)) (d.displacement hρ δ q A)∧
      SR.WE.WB Set.univ τ m (E * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1))
        (zcU P ε G (d.displacement hρ δ q A)):=by
  let j:=zau.za0 (P:=P) q m
  obtain ⟨A₀,hA₀,ha⟩:=zP8 (R:=R) p.openV hρ j C
    (p.inv j) (p.forms j) (p.psi j) (p.oneLEInv j) (p.oneLEForms j) (p.oneLEPsi j)
  let B₀:=(m.factorial:ℝ) * 2 ^ m * zi1 (zat P) p.C p.D q m (p.normal j) *
    p.J m ^ m
  let κ:=fun k=>max (SM.zcO k (p.C k))
    (p.D k * SM.zb7 4 (k + zat P) (p.C (k + zat P)))
  let γ:=fun k=>max (SM.zck 4 k (p.C k))
    (p.D k * SM.zb7 4 (k + zat P) (p.C (k + zat P)))
  let E₀:=zd6 m (p.J m) (p.J (m + 1)) * 2 ^ m *
    (zch.zdi (zat P + 1) κ γ q m * (Real.sqrt 2 * 2 ^ j * p.normal j))
  refine ⟨max 1 (B₀ * A₀),max 1 (E₀ * A₀),le_max_left _ _,le_max_left _ _,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hi:d.budgets.inv j=p.inv j:=congrFun hd.inverse j
  have hq:d.budgets.forms j=p.forms j:=congrFun hd.forms j
  have hp:d.budgets.psi j=p.psi j:=congrFun hd.cutoff j
  have hz:WB c.e.source s j 0 (A - A):=by
    apply (zdF c.e.source s j (F:=Tensor)).congr
    intro x _
    exact sub_self (A x)
  obtain ⟨hu,_,_⟩:=ha c d.cutoff d.form d.localBounds d.budgets hd.target hi hq hp hs hs1
    A A 0 hC le_rfl hA.contDiffOn hA.contDiffOn
    (fun x _=>hball x (Set.mem_univ x)) (fun x _=>hball x (Set.mem_univ x))
    (hbA.zcr c.e.open_source) (hbA.zcr c.e.open_source) hz
  have hn:WB c.e.target s j (p.normal j) (zdb c.realMap):=by
    simpa only [hd.normal] using d.budgets.normal_bound j
  have hsize:=c.zXy hδ hτ hs hτs hs1 hε hsmall q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have hres:=c.zXz hδ hτ hs hτs hs1 hε q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have heqB:c.zt7 q m (p.normal j)=B₀:=by
    simp only [zau.zt7,hd.coefficients,hd.perturbation,hd.coordinates,B₀]
  have heqE:c.zwC q m (p.normal j)=E₀:=by
    have hk:c.κ=κ:=by
      funext k
      simp only [zau.κ,hd.coefficients,hd.perturbation,κ]
    have hg:c.zqd=γ:=by
      funext k
      simp only [zau.zqd,hd.coefficients,hd.perturbation,γ]
    simp only [zau.zwC,zau.zwA,
      hk,hg,hd.coordinates,E₀,j]
  rw [heqB] at hsize
  rw [heqE] at hres
  constructor
  · apply hsize.mono_const
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right 1 (B₀ * A₀))
      (mul_nonneg hδ hτ.le)
  · apply hres.mono_const
    have hη:0≤ (τ / s + ε / τ ^ zaK P) ^ (q + 1):=
      pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _
    calc
      _=(E₀ * A₀) * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1):=by ring
      _≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le)) hη
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open zae RM WE zbx
variable {n:ℕ} {ι:Type*} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def zgX (d: ∀ i,zbM (c i) r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):RField 4:=
  zav.zew τ (fun i=>zaB (φ i))
    (fun i=>zcM ((d i).zcj hρ δ q A))
lemma zyL (d: ∀ i,zbM (c i) r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    zgX d hρ δ q A=fun x=> ∑ i,(d i).displacement hρ δ q A x:=rfl
lemma zoA (d: ∀ i,zbM (c i) r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    ContDiff ℝ ∞ (zgX d hρ δ q A)∧
      tsupport (zgX d hρ δ q A) ⊆ ⋃ i,(zad (K i):Set SM.Base):=by
  rw [zyL]
  refine ⟨ContDiff.sum (fun i _=>((d i).zlk hρ δ q A).1),?_⟩
  apply closure_minimal _ (isClosed_iUnion_of_finite fun i=>(zad (K i)).isCompact.isClosed)
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport (fun hz=>hn (Set.mem_iUnion.mpr
    ⟨i,((d i).zlk hρ δ q A).2 hz⟩))
lemma zP7 (p:ι→ zc7 P)
    (hρ:0 < ρ) (q m:ℕ) (C:ℝ):
    ∃ B E:ℝ,1≤ B∧1≤ E∧ ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:ι→ Base→ ℝ} {K:ι→ Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
      (d: ∀ i,zbM (c i) r ρ R reference),(∀ i,(p i).Fits (d i))→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ A:SM.Base→ Tensor,0≤ C→ ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
      SR.WE.WB Set.univ s (zau.za0 (P:=P) q m) C A→
      SR.WE.WB Set.univ τ m (B * (δ * τ)) (zgX d hρ δ q A)∧
      SR.WE.WB Set.univ τ m (E * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1))
        (zcU P ε G (zgX d hρ δ q A)):=by
  classical
  choose B E hB hE he using fun i=>Zh3 (R:=R) (p i) hρ q m C
  refine ⟨1 + ∑ i,B i,1 + ∑ i,E i,?_,?_,?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>zero_le_one.trans (hB i))
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>zero_le_one.trans (hE i))
  intro G hG φ K ε τ s c d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hm (i:ι):=he i (d i) (hd i) hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  rw [zyL]
  constructor
  · have hh:=WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i=>B i * (δ * τ)) (fun i=>(d i).displacement hρ δ q A)
      (fun i _=>((d i).zlk hρ δ q A).1.contDiffOn)
      (fun i _=>(hm i).1)
    apply hh.mono_const
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le)
  · rw [ztK P ε G Finset.univ _
      (fun i=>((d i).zlk hρ δ q A).1)]
    have hh:=WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i=>E i * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1))
      (fun i=>zcU P ε G ((d i).displacement hρ δ q A))
      (fun i _=>(ztJ (c i).openO (c i).openU P (c i).smoothP hG
        (c i).mapsG (K i) (c i).supportU ((d i).zlk hρ δ q A).1
        ((d i).zlk hρ δ q A).2 ε).contDiffOn)
      (fun i _=>(hm i).2)
    apply hh.mono_const
    rw [← Finset.sum_mul,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le))
      (pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _)
lemma XH7 (p:ι→ zc7 P)
    (hρ:0 < ρ) (q m:ℕ) (C:ℝ):
    ∃ B E:ℝ,1≤ B∧1≤ E∧ ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:ι→ Base→ ℝ} {K:ι→ Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
      {r:ℝ} {reference:SM.Base→ Tensor}
      (d: ∀ i,zbM (c i) r ρ R reference),(∀ i,(p i).Fits (d i))→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ A:SM.Base→ Tensor,0≤ C→ ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
      SR.WE.WB Set.univ s (zau.za0 (P:=P) q m) C A→
      SR.WE.WB Set.univ τ m (B * (δ * τ)) (zgX d hρ δ q A)∧
      SR.WE.WB Set.univ τ m (E * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1))
        (zcU P ε G (zgX d hρ δ q A)):=by
  classical
  choose B E hB hE he using fun i=>Zh3 (R:=R) (p i) hρ q m C
  refine ⟨1 + ∑ i,B i,1 + ∑ i,E i,?_,?_,?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>zero_le_one.trans (hB i))
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>zero_le_one.trans (hE i))
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hm (i:ι):=he i (d i) (hd i) hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  rw [zyL]
  constructor
  · have hh:=WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i=>B i * (δ * τ)) (fun i=>(d i).displacement hρ δ q A)
      (fun i _=>((d i).zlk hρ δ q A).1.contDiffOn)
      (fun i _=>(hm i).1)
    apply hh.mono_const
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le)
  · rw [ztK P ε G Finset.univ _
      (fun i=>((d i).zlk hρ δ q A).1)]
    have hh:=WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i=>E i * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1))
      (fun i=>zcU P ε G ((d i).displacement hρ δ q A))
      (fun i _=>(ztJ (c i).openO (c i).openU P (c i).smoothP hG
        (c i).mapsG (K i) (c i).supportU ((d i).zlk hρ δ q A).1
        ((d i).zlk hρ δ q A).2 ε).contDiffOn)
      (fun i _=>(hm i).2)
    apply hh.mono_const
    rw [← Finset.sum_mul,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le))
      (pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _)
end SR.JP.Perturbation
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
open JP.Perturbation
local instance XaI:NormedAddCommGroup TF:=inferInstance
local instance XaJ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XaG: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XaH: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XaK (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XaL (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zid
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):M→ RM.RVec 4:=
  A.zff (fun i=>zgX (d i).data hρ δ q (A.zaw i u))
omit [CompactSpace M] in
lemma zCy
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ (A.zid d hρ δ q u):=
  A.ztg _ (fun i=>(zoA
    (d i).data hρ δ q (A.zaw i u)).1)
lemma ZhY
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (q m:ℕ) (C:ℝ) (hC:0≤ C):
    let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    ∃ B:ℝ,1≤ B∧ ∀ {ε τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ τ/s + ε/τ^loss≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zaW univ (reference i) (r i) (A.zaw i u))→
      A.TW s N C u→
      A.WB τ m (B*(δ*τ)) (A.zid d hρ δ q u):=by
  classical
  dsimp only
  let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
  choose D hD hread using fun i:A.centers=>A.zq6 i
    (zau.za0 (P:=P i) q m)
  let C':=fun i=>max 1 (D i*C)
  choose B E hB hE hfree using fun i:A.centers=>
    zP7 (R:=R) (r:=r i) (reference:=reference i) (p i) hρ q m (C' i)
  let S:=1 + ∑ i:A.centers,B i
  have hS (i:A.centers):B i≤ S:=by
    have hh:=Finset.single_le_sum (s:=(Finset.univ:Finset A.centers))
      (f:=B) (fun i _=>zero_le_one.trans (hB i)) (Finset.mem_univ i)
    change B i≤ 1 + ∑ i:A.centers,B i
    linarith
  have hS0:0≤ S:=by
    have hh:0≤ ∑ i:A.centers,B i:=Finset.sum_nonneg (fun i _=>zero_le_one.trans (hB i))
    change 0≤ 1 + ∑ i:A.centers,B i
    linarith
  obtain ⟨D₀,hD₀,hrestore⟩:=A.ztf (V:=RM.RVec 4) m
  refine ⟨max 1 (D₀*S),le_max_left _ _,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hsmall δ hδ u hu hball hbu
  have hη (i:A.centers):τ/s + ε/τ^zaK (P i)≤ 1:=by
    apply le_trans _ hsmall
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    apply pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
    exact Finset.le_sup (f:=fun i:A.centers=>zaK (P i)) (Finset.mem_univ i)
  have hlocal (i:A.centers):WE.WB univ s
      (zau.za0 (P:=P i) q m) (C' i) (A.zaw i u):=by
    have horder:zau.za0 (P:=P i) q m≤ N:=Finset.le_sup
      (f:=fun i:A.centers=>zau.za0 (P:=P i) q m)
      (Finset.mem_univ i)
    have hbu':A.TW s (zau.za0 (P:=P i) q m) C u:=
      fun k=>(hbu k).zaH horder
    exact (hread i u s C hs hs1 hC hu hbu').mono_const (le_max_right _ _)
  have hsize (i:A.centers):WE.WB univ τ m (S*(δ*τ))
      (zgX (d i).data hρ δ q (A.zaw i u)):=by
    have hh:=(hfree i (d i).data (hd i) hτ hs hτs hs1 hε (hη i) δ hδ
      (A.zaw i u) (zero_le_one.trans (le_max_left _ _))
      (A.zkg i hu) (hball i) (hlocal i)).1
    exact hh.mono_const (mul_le_mul_of_nonneg_right (hS i) (mul_nonneg hδ hτ.le))
  have hh:=hrestore _ τ (S*(δ*τ)) hτ (hτs.trans hs1)
    (mul_nonneg hS0 (mul_nonneg hδ hτ.le))
    (fun i=>(zoA (d i).data hρ δ q (A.zaw i u)).1) hsize
  intro i
  apply (hh i).mono_const
  calc
    D₀*(S*(δ*τ))=(D₀*S)*(δ*τ):=by ring
    _≤ _:=mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
public def zrx {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ:ℝ):
    SM.Base→ zae.Tensor:=
  fun p=> ∑ l:RM.zb4 ι,
    zav.displacement τ
      (RM.zgv (fun i=>zaB (φ i)) l)
      (zry P ε G φ H τ 0 l) p
lemma Zzy {n:ℕ} {ι:Type*}
    [Fintype ι] [DecidableEq ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i)) (τ:ℝ)
    {V:RM.RField 4} (hV:ContDiff ℝ ∞ V) (T:SM.Base→ zae.Tensor):
    let U:=zav.zew τ (fun i=>zaB (φ i))
      (fun i=>zcM (H i))
    zfk P ε (fun x=>G x + (U + V) (pI x)) -
      zfk P ε G - T=
      zcU P ε G U +
      (zcU P ε G V + zrx P ε G φ H τ) +
      (zhe P ε G φ H τ 0 - T) +
      zrL P ε G U V + zmF P ε G (U + V):=by
  let U:=zav.zew τ (fun i=>zaB (φ i))
    (fun i=>zcM (H i))
  have hU:ContDiff ℝ ∞ U:=by
    apply ContDiff.sum
    intro i hi
    exact contDiffOn_univ.mp (RM.zjq
      ((hφ i).comp pI.symm.contDiff).contDiffOn
      ((hH i).comp pI.symm.contDiff).contDiffOn τ)
  have hquad:zwd P ε G U=
      zhe P ε G φ H τ 0 + zrx P ε G φ H τ:=
    zI4 P ε G φ H hφ hH τ 0
  have hUV:ContDiff ℝ ∞ (U + V):=hU.add hV
  dsimp only
  rw [Zsb P ε hG hUV,
    zUm P ε G hU hV,
    zUn P ε G hU hV,hquad]
  funext p k
  simp only [Pi.add_apply,Pi.sub_apply]
  ring
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators NNReal
namespace SR.JP.Perturbation
open zae RM
namespace zcs
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ} {s:ℝ≥0}
  {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def zsM (d:zcs P ε τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):SM.Base→ Tensor:=
  zrx P ε d.G d.phase
    (fun j=>(d.data j).zcj hρ δ q f) τ
lemma Zzz (d:zcs P 0 τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):
    za7 (zgX d.data hρ δ q f)=
      d.zf1 hρ δ q f + d.zsM hρ δ q f:=by
  have he:=zI4 P 0 d.G d.phase
    (fun j=>(d.data j).zcj hρ δ q f)
    (fun j=>(d.solver j).smoothPhase)
    (fun j=>((d.data j).zcj hρ δ q f).contDiff) τ 0
  dsimp only at he
  have hz:zc5 P 0 d.G
      (zgX d.data hρ δ q f) 0=0:=by
    ext x k
    simp [zc5]
  change za7 (zgX d.data hρ δ q f) +
    zc5 P 0 d.G (zgX d.data hρ δ q f) 0=_ at he
  rw [hz,add_zero] at he
  exact he
end zcs
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open zae JP.Perturbation
local instance XkD:NormedAddCommGroup TF:=inferInstance
local instance XkE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XkB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XkC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XkF (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XkG (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
  {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
  {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
  {reference:A.centers→ SM.Base→ Tensor}
public def zlL
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ∀ x:M,CT x:=
  A.zba (fun i=>(d i).zsM hρ δ q (A.zaw i u)) +
    A.zH8 (fun i=>sC.symm ∘
      zgX (d i).data hρ δ q (A.zaw i u))
lemma zIb
    (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    zaA (sC.symm ∘ A.zid d hρ δ q u)=
      A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) +
        A.zlL d hρ δ q u:=by
  have hsp (i:A.centers):
      tsupport (zgX (d i).data hρ δ q (A.zaw i u)) ⊆
        (zad (A.zan i):Set SM.Base):=by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp
      ((zoA (d i).data hρ δ q (A.zaw i u)).2 hx)
    exact hK i j hj
  rw [zid,A.Zvk _
    (fun i=>(zoA (d i).data hρ δ q (A.zaw i u)).1) hsp]
  have he:(fun i=>RM.za7
      (zgX (d i).data hρ δ q (A.zaw i u)))=
      (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) +
        (fun i=>(d i).zsM hρ δ q (A.zaw i u)):=by
    funext i
    exact (d i).Zzz hρ δ q (A.zaw i u)
  rw [he,A.zh9]
  change (_ + _) + _=_ + (_ + _)
  exact add_assoc _ _ _
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open zae JP.Perturbation
local instance XmL:NormedAddCommGroup TF:=inferInstance
local instance XmM:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XmJ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XmK: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XmN (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XmO (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
  {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
  {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
  {reference:A.centers→ SM.Base→ Tensor}
lemma Zk2
    (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    {F V:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hV:ContMDiff pM sM ∞ V) (H: ∀ x:M,CT x):
    let U:=sC.symm ∘ A.zid d hρ δ q u
    zaA (F+(U+V)) - zaA F - δ^2 • H=
      zbN F U +
        (zbN F V + A.zlL d hρ δ q u) +
        (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H) +
        zbN U V + zaA V:=by
  let U:=sC.symm ∘ A.zid d hρ δ q u
  have hU:ContMDiff pM sM ∞ U:=
    sC.symm.contDiff.contMDiff.comp (A.zCy d hρ δ q u)
  have hm:=A.zIb d hρ δ q u hK
  dsimp only
  funext p
  ext v w
  have hmean:=congrArg (fun t: ∀ x:M,CT x=>t p v w) hm
  have he:=zYA ((hF p).mdifferentiableAt (by simp))
    ((hU p).mdifferentiableAt (by simp)) ((hV p).mdifferentiableAt (by simp)) v w (δ^2 * H p v w)
  change zcy U p v w=
    A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) p v w +
      A.zlL d hρ δ q u p v w at hmean
  change zcy (F+(U+V)) p v w - zcy F p v w - δ^2 * H p v w=
    zg3 F U p v w +
      (zg3 F V p v w + A.zlL d hρ δ q u p v w) +
      (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) p v w - δ^2 * H p v w) +
      zg3 U V p v w + zcy V p v w
  linarith only [he,hmean]
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff BigOperators NNReal
namespace SR.JP.Perturbation
open zae
namespace zcs
lemma ZdK {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {τ:ℝ} {s:ℝ≥0} {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zcs P 0 τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):
    d.zf1 hρ δ q f=RM.zfC τ
      (fun j=>zaB (d.phase j))
      (fun j=>zcM ((d.data j).zcj hρ δ q f)):=by
  ext x k
  simp [zf1,zhe,znK,
    zeK,conjugated]
end zcs
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.JP.Perturbation.zcs
open zae
lemma ZWO {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {τ:ℝ} {s:ℝ≥0} {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zcs P 0 τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):
    ContDiff ℝ ∞ (d.zf1 hρ δ q f):=by
  rw [d.ZdK]
  exact RM.zT5
    (fun j=>(d.solver j).smoothPhase.comp pI.symm.contDiff)
    (fun j=>((d.data j).zcj hρ δ q f).contDiff.comp pI.symm.contDiff) τ
end SR.JP.Perturbation.zcs
namespace SR.FS
open JP JP.Perturbation zae WE
local instance XmF:NormedAddCommGroup TF:=inferInstance
local instance XmG:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XmD: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XmE: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XmH (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XmI (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zk3 (m:ℕ) (A₀ B₀:ℝ) (hA:0≤ A₀) (hB:0≤ B₀):
    ∃ D:ℝ,0≤ D∧ ∀ {n:A.centers→ ℕ}
      {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
      {τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
      {reference:A.centers→ SM.Base→ Tensor}
      (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i))
      (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
      (_hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))
      (F V:M→ Space) (_hF:ContMDiff pM sM ∞ F)
      (_hV:ContMDiff pM sM ∞ V) (H: ∀ x:M,CT x)
      (_hH:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (H p))),
      0 < τ→ τ≤ 1→ 0≤ δ→ δ≤ τ→ ∀ C₁ C₂ C₃:ℝ,
      let U:=sC.symm ∘ A.zid d hρ δ q u
      A.WB τ (m+1) (A₀*(δ*τ)) U→
      A.WB τ (m+1) (B₀*δ^2) V→
      A.TW τ m C₁ (zbN F U)→
      A.TW τ m C₂ (zbN F V + A.zlL d hρ δ q u)→
      A.TW τ m C₃
        (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H)→
      A.TW τ m (C₁+C₂+C₃+D*(δ^3/τ))
        (zaA (F+(U+V)) - zaA F - δ^2 • H):=by
  obtain ⟨D,hD,hd⟩:=A.zLt m A₀ B₀ hA hB
  refine ⟨D,hD,?_⟩
  intro n P τ s r ρ R reference d hρ δ q u hK F V hF hV H hH hτ hτ1 hδ hδτ C₁ C₂ C₃
  dsimp only
  intro hbU hbV h₁ h₂ h₃
  let U:=sC.symm ∘ A.zid d hρ δ q u
  have hU:ContMDiff pM sM ∞ U:=
    sC.symm.contDiff.contMDiff.comp (A.zCy d hρ δ q u)
  let T:=A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u))
  have hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p)):=
    A.zmn (fun i=>(d i).ZWO hρ δ q _)
  have hosceq:A.zlL d hρ δ q u=zaA U - T:=by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact (A.zIb d hρ δ q u hK).symm
  have hosc:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zlL d hρ δ q u p)):=by
    rw [hosceq]
    exact (A.zgL hU).sub_section hT
  have hs₁:=A.zn7 hF hU
  have hs₂:=(A.zn7 hF hV).add_section hosc
  have hs₃:=hT.sub_section (hH.const_smul_section (a:=δ^2))
  have hs₄:=(A.zn7 hU hV).add_section (A.zgL hV)
  have hh:=A.zia ((hs₁.add_section hs₂).add_section hs₃) hs₄ hτ.le
    (A.zia (hs₁.add_section hs₂) hs₃ hτ.le
      (A.zia hs₁ hs₂ hτ.le h₁ h₂) h₃)
    (hd τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV)
  have herr:zaA (F+(U+V)) - zaA F - δ^2 • H=
      (zbN F U +
        (zbN F V + A.zlL d hρ δ q u) +
        (T - δ^2 • H)) + (zbN U V + zaA V):=by
    calc
      _=zbN F U +
          (zbN F V + A.zlL d hρ δ q u) +
          (T - δ^2 • H) + zbN U V + zaA V:=
        A.Zk2 d hρ δ q u hK hF hV H
      _=_:=by rw [add_assoc]
  change A.TW τ m _ (zaA (F+(U+V)) - zaA F - δ^2 • H)
  rw [herr]
  exact hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP WE
variable {M V W:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zER (p:M) (χ:M→ ℝ) (L:V→L[ℝ] W) (F:M→ V):
    localize p χ (L ∘ F)=L ∘ localize p χ F:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,map_smul]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zyg (L:V→L[ℝ] W) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) {s C:ℝ} {m:ℕ}
    (hs:0≤ s) (hb:A.WB s m C F):
    A.WB s m (‖L‖*C) (L ∘ F):=by
  intro i
  rw [zER]
  exact (hb i).linear uniqueDiffOn_univ hs
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn L
lemma zhE {F G:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) (hG:ContMDiff pM 𝓘(ℝ,V) ∞ G)
    {s C D:ℝ} {m:ℕ} (hs:0≤ s)
    (hbF:A.WB s m C F) (hbG:A.WB s m D G):
    A.WB s m (C+D) (F+G):=by
  intro i
  have he:localize (i:M) (A.weight i) (F+G)=
      localize (i:M) (A.weight i) F + localize (i:M) (A.weight i) G:=by
    funext x
    by_cases hx:x∈ (chart (i:M)).target <;> simp [localize,hx,smul_add]
  change WE.WB univ s m (C+D) (localize (i:M) (A.weight i) (F+G))
  rw [he]
  exact (hbF i).add uniqueDiffOn_univ hs
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hG).contDiffOn (hbG i)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XkJ:NormedAddCommGroup TF:=inferInstance
local instance XkK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XkH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XkI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XkL (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XkM (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVC
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (q m:ℕ) (C:ℝ) (hC:0≤ C):
    let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
    ∃ B:ℝ,1≤ B∧ ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F)
      {τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i,(d i).G=A.zaj i F)→
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      A.TW s N C u→
      A.TW τ m (B*(δ*τ)*(τ/s)^(q+1))
        (zbN F (sC.symm ∘ A.zid d hρ δ q u)):=by
  classical
  dsimp only
  let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
  choose D hD hread using fun i:A.centers=>A.zq6 i
    (zau.za0 (P:=P i) q m)
  let C':=fun i=>max 1 (D i*C)
  choose B E hB hE hfree using fun i:A.centers=>
    zP7 (R:=R) (r:=r i) (reference:=reference i) (p i) hρ q m (C' i)
  let S:=1 + ∑ i:A.centers,E i
  have hS (i:A.centers):E i≤ S:=by
    have hh:=Finset.single_le_sum (s:=(Finset.univ:Finset A.centers))
      (f:=E) (fun i _=>zero_le_one.trans (hE i)) (Finset.mem_univ i)
    change E i≤ 1 + ∑ i:A.centers,E i
    linarith
  have hS0:0≤ S:=by
    have hh:0≤ ∑ i:A.centers,E i:=Finset.sum_nonneg (fun i _=>zero_le_one.trans (hE i))
    change 0≤ 1 + ∑ i:A.centers,E i
    linarith
  obtain ⟨D₀,hD₀,hrestore⟩:=A.zk3 m
  refine ⟨max 1 (D₀*S),le_max_left _ _,?_⟩
  intro F hF τ s d hG hd hτ hs hτs hs1 hK δ hδ u hu hball hbu
  have hη:τ/s≤ 1:=(div_le_one₀ hs).mpr hτs
  have hlocal (i:A.centers):WE.WB univ s
      (zau.za0 (P:=P i) q m) (C' i) (A.zaw i u):=by
    have horder:zau.za0 (P:=P i) q m≤ N:=Finset.le_sup
      (f:=fun i:A.centers=>zau.za0 (P:=P i) q m)
      (Finset.mem_univ i)
    have hbu':A.TW s (zau.za0 (P:=P i) q m) C u:=
      fun k=>(hbu k).zaH horder
    exact (hread i u s C hs hs1 hC hu hbu').mono_const (le_max_right _ _)
  let f:=fun i=>zgX (d i).data hρ δ q (A.zaw i u)
  have hf (i:A.centers):ContDiff ℝ ∞ (f i):=
    (zoA (d i).data hρ δ q (A.zaw i u)).1
  have hsp (i:A.centers):tsupport (f i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp
      ((zoA (d i).data hρ δ q (A.zaw i u)).2 hx)
    exact hK i j hj
  have hres (i:A.centers):WE.WB univ τ m
      (S*(δ*τ)*(τ/s)^(q+1))
      (RM.zbA (sC ∘ A.zab i F) (f i)):=by
    have hh:=(hfree i (d i).data (hd i) hτ hs hτs hs1 (le_refl 0)
      (by simpa only [zero_div,add_zero] using hη) δ hδ
      (A.zaw i u) (zero_le_one.trans (le_max_left _ _))
      (A.zkg i hu) (hball i) (hlocal i)).2
    simp only [zpW,zero_div,add_zero,hG i,A.zei] at hh
    exact hh.mono_const (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hS i) (mul_nonneg hδ hτ.le))
      (pow_nonneg (div_nonneg hτ.le hs.le) _))
  change A.TW τ m _
    (zbN F (sC.symm ∘ A.zff f))
  rw [A.zD4 hF f hf hsp]
  have hh:=hrestore _ τ (S*(δ*τ)*(τ/s)^(q+1)) hτ (hτs.trans hs1)
    (by positivity) (fun i=>contDiffOn_univ.mp
      (RM.zgJ isOpen_univ
        (sC.contDiff.comp (A.zbl i hF)).contDiffOn
        (hf i).contDiffOn)) hres
  intro i
  apply (hh i).mono_const
  calc
    D₀*(S*(δ*τ)*(τ/s)^(q+1))=(D₀*S)*(δ*τ)*(τ/s)^(q+1):=by ring
    _≤ _:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le))
      (pow_nonneg (div_nonneg hτ.le hs.le) _)
end SmoothingAtlas
end SR.FS
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE zbx
lemma Zh4 {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:zc7 P) {ρ R:ℝ} (hρ:0 < ρ) (q m:ℕ) (C:ℝ):
    ∃ B:ℝ,1≤ B∧ ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:Base→ ℝ} {K:Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c:zau P ε G hG φ K τ s}
      {r:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),p.Fits d→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ A:SM.Base→ Tensor,0≤ C→ ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
      SR.WE.WB Set.univ s (zau.za0 (P:=P) q m) C A→
      SR.WE.WB Set.univ s m (B * (δ * τ)) (d.zcj hρ δ q A):=by
  let j:=zau.za0 (P:=P) q m
  obtain ⟨A₀,hA₀,ha⟩:=zP8 (R:=R) p.openV hρ j C
    (p.inv j) (p.forms j) (p.psi j) (p.oneLEInv j) (p.oneLEForms j) (p.oneLEPsi j)
  let B₀:=(m.factorial:ℝ) * p.J m ^ m *
    zi1 (zat P) p.C p.D q m (p.normal j)
  refine ⟨max 1 (B₀ * A₀),le_max_left _ _,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hz:WB c.e.source s j 0 (A - A):=by
    apply (zdF c.e.source s j (F:=Tensor)).congr
    intro x _
    exact sub_self (A x)
  obtain ⟨hu,_,_⟩:=ha c d.cutoff d.form d.localBounds d.budgets hd.target
    (congrFun hd.inverse j) (congrFun hd.forms j) (congrFun hd.cutoff j) hs hs1
    A A 0 hC le_rfl hA.contDiffOn hA.contDiffOn
    (fun x _=>hball x (Set.mem_univ x)) (fun x _=>hball x (Set.mem_univ x))
    (hbA.zcr c.e.open_source) (hbA.zcr c.e.open_source) hz
  have hn:WB c.e.target s j (p.normal j) (zdb c.realMap):=by
    simpa only [hd.normal] using d.budgets.normal_bound j
  have hb:=c.zsz hδ hτ hs hτs hs1 hε hsmall q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have hb':zal K s m (d.zcj hρ δ q A)≤
      B₀ * A₀ * (δ * τ):=by
    simpa only [zbM.zcj,hd.coefficients,hd.perturbation,hd.coordinates,B₀] using hb
  exact ((zdl s m (d.zcj hρ δ q A)).mono_const hb').mono_const
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le))
end SR.JP.Perturbation
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (pI)
open zav (zcV zh6)
lemma Zd2 {n:ℕ} (θ a:ℝ) (Z:Fin n→ ℂ):
    zcV θ (a • Z)=a • zcV θ Z:=by
  change zh6 n (zav.phase θ • (a • Z))=
    a • zh6 n (zav.phase θ • Z)
  rw [smul_comm,map_smul]
lemma zN9 {n:ℕ} (θ:ℝ):zcV θ (0:Fin n→ ℂ)=0:=by
  change zh6 n (zav.phase θ • (0:Fin n→ ℂ))=0
  rw [smul_zero,map_zero]
lemma zGe {n:ℕ} (τ:ℝ):
    ContDiff ℝ ∞ (fun p:ℝ × (Fin n→ ℂ)=>zcV (p.1/τ) p.2):=by
  change ContDiff ℝ ∞ (fun p:ℝ × (Fin n→ ℂ)=>
    zh6 n (zav.phase (p.1/τ) • p.2))
  apply (zh6 n).contDiff.comp
  apply ContDiff.smul (f:=fun p:ℝ × (Fin n→ ℂ)=>zav.phase (p.1/τ))
    (g:=fun p:ℝ × (Fin n→ ℂ)=>p.2)
  · have ha:ContDiff ℝ ∞ (fun p:ℝ × (Fin n→ ℂ)=>((p.1/τ:ℝ):ℂ)):=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const τ)
    exact Complex.contDiff_exp.comp (ha.mul contDiff_const)
  · exact contDiff_snd
public def zdh {X:Type*} {n:ℕ} (τ:ℝ) (φ:X→ ℝ) (Z:X→ Fin n→ ℂ):
    X→ Fin n→ ℝ:=fun p=>zcV (φ p/τ) (Z p)
lemma zGZ {X:Type*} [TopologicalSpace X] {n:ℕ}
    (τ:ℝ) (φ:X→ ℝ) (Z:X→ Fin n→ ℂ):
    tsupport (zdh τ φ Z) ⊆ tsupport Z:=by
  apply closure_mono
  intro x hx
  change Z x≠ 0
  intro hz
  exact hx (by simp only [zdh,hz,zN9])
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zqY {n:ℕ} (τ:ℝ) {φ:M→ ℝ} {Z:M→ Fin n→ ℂ}
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin n→ ℂ) ∞ Z):
    ContMDiff pM 𝓘(ℝ,Fin n→ ℝ) ∞ (zdh τ φ Z):=
  (zGe τ).contMDiff.comp (hφ.prodMk_space hZ)
variable [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zxC {n:ℕ} (i:A.centers) (τ:ℝ)
    (φ:SM.Base→ ℝ) (Z:SM.Base→ Fin n→ ℂ)
    (hZ:tsupport Z ⊆ (JP.Perturbation.zad (A.zan i):Set SM.Base)):
    restore (i:M) (A.outer i) (zav.displacement τ φ Z ∘ pI)=
      zdh τ (restore (i:M) (A.outer i) (φ ∘ pI))
        (restore (i:M) (A.outer i) (Z ∘ pI)):=by
  funext p
  by_cases hp:p∈ (chart (i:M)).source
  · simp only [restore,indicator_of_mem hp,Function.comp_apply,zdh,
      zav.displacement]
    by_cases hz:Z (pI (chart (i:M) p))=0
    · simp only [hz,zN9,smul_zero]
    · rw [A.outer_one i p (A.zw0 i hp (hZ (subset_tsupport Z hz))),
        one_smul,one_smul,one_smul]
  · simp only [restore,indicator_of_notMem hp,zdh,zN9]
lemma ZiB {n:ℕ} (i:A.centers) (τ:ℝ)
    (φ:M→ ℝ) (Z:M→ Fin n→ ℂ) {x:JP.Base}
    (hx:x∈ (A.zan i:Set JP.Base)):
    A.zay i (zdh τ φ Z) x=
      zcV (A.zay i φ x/τ) (A.zay i Z x):=by
  rw [A.zB2 i _ hx,A.zB2 i _ hx,
    A.zB2 i _ hx]
  rfl
lemma ZW0 {n:ℕ} (i:A.centers) (τ:ℝ)
    {φ:M→ ℝ} {Z:M→ Fin n→ ℂ}
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin n→ ℂ) ∞ Z) (m:ℕ)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    iteratedFDeriv ℝ m (A.zay i (zdh τ φ Z)) x=
      iteratedFDeriv ℝ m (fun y=>
        zcV (A.zay i φ y/τ) (A.zay i Z y)) x:=by
  apply zLR (A.zjk i).continuous
    isOpen_univ (subset_univ _) (A.zcx i (zqY τ hφ hZ)).contDiffOn
    ((zGe τ).comp ((A.zcx i hφ).prodMk
      (A.zcx i hZ))).contDiffOn
    (fun y hy=>A.ZiB i τ φ Z (A.zlN i ▸ hy)) m
  rwa [A.zlN]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zwb {K:TopologicalSpace.Compacts JP.Base}
    (Z:zah (F:=Fin 4→ ℂ) K):
    tsupport (zcM Z) ⊆ (zad K:Set SM.Base):=
  (zuV pI K Z).tsupport_subset
variable {n:A.centers→ ℕ}
  {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
  {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
  {reference:A.centers→ SM.Base→ Tensor}
public def zdX
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (i:A.centers) (j:Fin 3):M→ ℝ:=
  restore (i:M) (A.outer i) ((d i).phase j)
public def zf6
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (i:A.centers) (j:Fin 3):M→ Fin 4→ ℂ:=
  restore (i:M) (A.outer i) ((d i).data j |>.zcj hρ δ q (A.zaw i u))
omit [CompactSpace M] in
lemma zEm
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (i:A.centers) (j:Fin 3):ContMDiff pM 𝓘(ℝ) ∞ (A.zdX d i j):=
  ze2 (i:M) (A.outer_smooth i) (A.outer_support i) ((d i).solver j).smoothPhase
omit [CompactSpace M] in
lemma zzJ
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (i:A.centers) (j:Fin 3):
    ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (A.zf6 d hρ δ q u i j):=
  ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    ((d i).data j |>.zcj hρ δ q (A.zaw i u)).contDiff
lemma zRt
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zid d hρ δ q u= ∑ i:A.centers,∑ j:Fin 3,
      zdh τ (A.zdX d i j) (A.zf6 d hρ δ q u i j):=by
  classical
  unfold zid zff
  apply Finset.sum_congr rfl
  intro i _
  have he:(zgX (d i).data hρ δ q (A.zaw i u)) ∘ pI=
      ∑ j:Fin 3,(zav.displacement τ (zaB ((d i).phase j))
        (zcM ((d i).data j |>.zcj hρ δ q (A.zaw i u)))) ∘
          pI:=by
    funext x
    simp only [zgX,zav.zew,Function.comp_apply,Finset.sum_apply]
  rw [he]
  have hsum (f:Fin 3→ JP.Base→ RM.RVec 4):
      restore (i:M) (A.outer i) (∑ j,f j)= ∑ j,restore (i:M) (A.outer i) (f j):=by
    funext p
    by_cases hp:p∈ (chart (i:M)).source <;>
      simp [restore,hp,Finset.smul_sum]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  have hs:=(zwb
    ((d i).data j |>.zcj hρ δ q (A.zaw i u))).trans (hK i j)
  simpa only [zdX,zf6,zaB,zcM,
    Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using A.zxC i τ (zaB ((d i).phase j))
      (zcM ((d i).data j |>.zcj hρ δ q (A.zaw i u))) hs
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance ZZz:NormedAddCommGroup TF:=inferInstance
local instance ZZA:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZZx: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZy: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZZH (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZZI (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVA
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (q m:ℕ) (C:ℝ) (hC:0≤ C):
    let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
    ∃ B:ℝ,1≤ B∧ ∀ {τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      A.TW s N C u→
      ∀ k i j,WE.WB univ s m (B*(δ*τ))
        (A.zab k (A.zf6 d hρ δ q u i j)):=by
  classical
  dsimp only
  let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
  choose D hD hread using fun i:A.centers=>A.zq6 i
    (zau.za0 (P:=P i) q m)
  let C':=fun i=>max 1 (D i*C)
  choose B hB hb using fun (i:A.centers) (j:Fin 3)=>
    Zh4 (R:=R) (p i j) hρ q m (C' i)
  choose E hE he using fun k i:A.centers=>
    A.zES (V:=Fin 4→ ℂ) k i m
  let Q:=fun a:A.centers × A.centers × Fin 3=>E a.1 a.2.1 * B a.2.1 a.2.2
  have hQ (a):0≤ Q a:=mul_nonneg (hE a.1 a.2.1) (zero_le_one.trans (hB a.2.1 a.2.2))
  have htotal:0≤ ∑ a,Q a:=Finset.sum_nonneg (fun a _=>hQ a)
  refine ⟨1+∑ a,Q a,by linarith,?_⟩
  intro τ s d hd hτ hs hτs hs1 δ hδ u hu hball hbu k i j
  have horder:zau.za0 (P:=P i) q m≤ N:=Finset.le_sup
    (f:=fun i:A.centers=>zau.za0 (P:=P i) q m) (Finset.mem_univ i)
  have hlocal:=(hread i u s C hs hs1 hC hu (fun k=>(hbu k).zaH horder)).mono_const
    (le_max_right 1 (D i*C))
  have hseed:=hb i j ((d i).data j) (hd i j) hτ hs hτs hs1 (le_refl 0)
    (by simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs) δ hδ
    (A.zaw i u) (zero_le_one.trans (le_max_left _ _))
    (A.zkg i hu) (hball i) hlocal
  have hout:=he k i ((d i).data j |>.zcj hρ δ q (A.zaw i u)) s
    (B i j*(δ*τ)) hs hs1 (mul_nonneg (zero_le_one.trans (hB i j)) (mul_nonneg hδ hτ.le))
    (((d i).data j).zcj hρ δ q (A.zaw i u)).contDiff hseed
  have hplane:=zeF pI.symm
    (A.zcx k (A.zzJ d hρ δ q u i j)) hout
  change WE.WB univ s m (E k i*(B i j*(δ*τ)))
    (A.zab k (A.zf6 d hρ δ q u i j)) at hplane
  apply hplane.mono_const
  have ht:E k i*B i j≤ ∑ a,Q a:=
    Finset.single_le_sum (fun a _=>hQ a) (Finset.mem_univ (k,i,j))
  calc
    E k i*(B i j*(δ*τ))=(E k i*B i j)*(δ*τ):=by ring
    _≤ (1+∑ a,Q a)*(δ*τ):=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ hτ.le)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zXB
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (i:A.centers) (j:Fin 3):
    tsupport (A.zf6 d hρ δ q u i j) ⊆ tsupport (A.weight i):=by
  have hs:=(zwb
    ((d i).data j |>.zcj hρ δ q (A.zaw i u))).trans (hK i j)
  have hh:=A.zqN i
    (zcM ((d i).data j |>.zcj hρ δ q (A.zaw i u))) hs
  simpa only [zf6,zcM,Function.comp_def,
    LinearIsometryEquiv.symm_apply_apply] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.JP.Perturbation
public def zmS (K:Compacts SM.Base):Compacts Base:=
  K.map pI.symm pI.symm.continuous
@[simp] lemma zAn (K:Compacts SM.Base):
    zad (zmS K)=K:=by
  apply SetLike.coe_injective
  change pI '' (pI.symm '' (K:Set SM.Base))=K
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    simpa only [pI.apply_symm_apply] using hz
  · intro hx
    exact ⟨pI.symm x,⟨x,hx,rfl⟩,
      pI.apply_symm_apply x⟩
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuC (K:Compacts SM.Base) (f:zah (F:=E) K):
    zah (F:=E) (zad (zmS K)):=
  ⟨f,f.contDiff,fun x hx=>f.zero_on_compl (by simpa only [zAn] using hx)⟩
@[simp] lemma Xt7 (K:Compacts SM.Base)
    (f:zah (F:=E) K) (x:SM.Base):zuC K f x=f x:=rfl
public def Zbe (K:Compacts SM.Base):
    zah (F:=E) K→ₗ[ℝ] zah (F:=E) (zad (zmS K)) where
  toFun:=zuC K
  map_add' _ _:=by apply DFunLike.ext; intro x; rfl
  map_smul' _ _:=by apply DFunLike.ext; intro x; rfl
lemma Zbf (K:Compacts SM.Base) (s:ℝ≥0)
    (hs:0 < (s:ℝ)) (m:ℕ) (f:zah (F:=E) K):
    zal (zad (zmS K)) s m (zuC K f)=
      zal K s m f:=by
  apply le_antisymm
  · exact zdL hs (apply_nonneg _ _)
      (zuC K f) (zdl s m f)
  · exact zdL hs (apply_nonneg _ _)
      f (zdl s m (zuC K f))
end SR.JP.Perturbation
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace SR.zlK
open SM (Base)
public structure zes (ι:Type*) [Fintype ι]
    (K:Set Base) (U:ι→ Set Base) where
  weight:ι→ Base→ ℝ
  smooth: ∀ i,ContDiff ℝ ∞ (weight i)
  nonneg: ∀ i x,0≤ weight i x
  le_one: ∀ i x,weight i x≤ 1
  compact_support: ∀ i,HasCompactSupport (weight i)
  subordinate: ∀ i,tsupport (weight i) ⊆ U i
  sum_eq_one: ∀ x∈ K,∑ i,weight i x=1
namespace zes
variable {ι:Type*} [Fintype ι] {K:Set Base} {U:ι→ Set Base}
public def zGV (P:zes ι K U) (i:ι):Compacts Base:=
  ⟨tsupport (P.weight i),P.compact_support i⟩
@[simp] theorem Xdh (P:zes ι K U) (i:ι):
    (P.zGV i:Set Base)=tsupport (P.weight i):=rfl
lemma XFq (P:zes ι K U) (i:ι):
    (P.zGV i:Set Base) ⊆ U i:=P.subordinate i
end zes
lemma zzz {ι:Type*} [Fintype ι]
    {K:Set Base} (hK:IsCompact K) (U:ι→ Set Base)
    (hU: ∀ i,IsOpen (U i)) (hcover:K ⊆ ⋃ i,U i):
    Nonempty (zes ι K U):=by
  classical
  obtain ⟨r,hr⟩:=hK.isBounded.subset_ball (0:Base)
  let V:ι→ Set Base:=fun i=>U i ∩ Metric.ball 0 r
  have hV: ∀ i,IsOpen (V i):=fun i=>(hU i).inter Metric.isOpen_ball
  have hcoverV:K ⊆ ⋃ i,V i:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i,hi,hr hx⟩
  obtain ⟨ρ,hρ⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,Base))
    hK.isClosed V hV hcoverV
  refine ⟨{
    weight:=fun i=>ρ i
    smooth:=fun i=>(ρ i).contMDiff.contDiff
    nonneg:=ρ.nonneg
    le_one:=ρ.le_one
    compact_support:= ?_
    subordinate:=fun i x hx=>(hρ i hx).1
    sum_eq_one:= ?_ }⟩
  · intro i
    apply (isCompact_closedBall (0:Base) r).of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact Metric.ball_subset_closedBall ((hρ i hx).2)
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
lemma Xiu {ι:Type*}
    {K:Set Base} (hK:IsCompact K) (U:ι→ Set Base)
    (hU: ∀ i,IsOpen (U i)) (hcover:K ⊆ ⋃ i,U i):
    ∃ s:Finset ι,Nonempty (zes s K (fun i=>U i)):=by
  classical
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover U hU hcover
  refine ⟨s,zzz hK (fun i:s=>U i)
    (fun i=>hU i) ?_⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
end SR.zlK
end
section
open Set TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace SR.zlK
open SM (Base)
open JP (zah)
open zae (zbg)
namespace zes
variable {ι:Type*} [Fintype ι] {K:Compacts Base} {U:ι→ Set Base}
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
public def zj7 (P:zes ι (K:Set Base) U) (i:ι):
    Compacts Base:=
  ⟨(K:Set Base) ∩ tsupport (P.weight i),
    K.isCompact.inter_right (isClosed_tsupport _)⟩
@[simp] theorem Xdg (P:zes ι (K:Set Base) U) (i:ι):
    (P.zj7 i:Set Base)=(K:Set Base) ∩ tsupport (P.weight i):=rfl
lemma zNq (P:zes ι (K:Set Base) U) (i:ι):
    (P.zj7 i:Set Base) ⊆ K:=fun _ hx=>hx.1
lemma zFC (P:zes ι (K:Set Base) U) (i:ι):
    (P.zj7 i:Set Base) ⊆ U i:=fun _ hx=>P.subordinate i hx.2
public def znm (P:zes ι (K:Set Base) U)
    (A:zah (F:=F) K) (i:ι):zah (F:=F) (P.zj7 i):=
  ContDiffMapSupportedIn.of_support_subset ((P.smooth i).smul A.contDiff)
    (subset_closure.trans (fun _x hx=>
      ⟨A.tsupport_subset (tsupport_smul_subset_right (P.weight i) A hx),
        tsupport_smul_subset_left (P.weight i) A hx⟩))
@[simp] theorem ZSy (P:zes ι (K:Set Base) U)
    (A:zah (F:=F) K) (i:ι) (x:Base):
    P.znm A i x=P.weight i x • A x:=rfl
public def Zgy (P:zes ι (K:Set Base) U) (i:ι):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) (P.zj7 i) where
  toFun:=fun A=>P.znm A i
  map_add' A B:=by
    apply DFunLike.ext
    intro x
    change P.weight i x • (A x + B x)=P.weight i x • A x + P.weight i x • B x
    exact smul_add _ _ _
  map_smul' c A:=by
    apply DFunLike.ext
    intro x
    change P.weight i x • (c • A x)=c • (P.weight i x • A x)
    exact smul_comm _ _ _
lemma XFa (P:zes ι (K:Set Base) U)
    (A:zah (F:=F) K) (i:ι):
    tsupport (P.znm A i) ⊆ U i:=
  (P.znm A i).tsupport_subset.trans (P.zFC i)
lemma zGU (P:zes ι (K:Set Base) U)
    (A:zah (F:=F) K) (x:Base):
    ∑ i,P.znm A i x=A x:=by
  classical
  simp only [ZSy,← Finset.sum_smul]
  by_cases hx:x∈ (K:Set Base)
  · rw [P.sum_eq_one x hx,one_smul]
  · simp only [A.zero_on_compl hx,Pi.zero_apply,smul_zero]
lemma XFp (P:zes ι (K:Set Base) U)
    (A:zah (F:=F) K):
    (fun x=> ∑ i,P.znm A i x)=A:=by
  funext x
  exact P.zGU A x
end zes
lemma XiI {ι:Type*} [Fintype ι]
    (K:Compacts Base) (U:ι→ Set Base) (hU: ∀ i,IsOpen (U i))
    (hcover:(K:Set Base) ⊆ ⋃ i,U i)
    (A:zah (F:=zbg) K):
    ∃ (L:ι→ Compacts Base) (B:(i:ι)→ zah (F:=zbg) (L i)),
      (∀ i,(L i:Set Base) ⊆ K)∧(∀ i,(L i:Set Base) ⊆ U i)∧
      (∀ x,∑ i,B i x=A x):=by
  obtain ⟨P⟩:=zzz K.isCompact U hU hcover
  exact ⟨P.zj7,P.znm A,P.zNq,
    P.zFC,P.zGU A⟩
end SR.zlK
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.zlK.zes
open SM (Base)
open JP (zah zal
  zdl zdL)
open WE
variable {ι:Type*} [Fintype ι] {K:Compacts Base} {U:ι→ Set Base}
public def zPh (P:zes ι (K:Set Base) U) (i:ι):
    zah (F:=ℝ) (P.zGV i):=
  ContDiffMapSupportedIn.of_support_subset (P.smooth i) subset_closure
@[simp] theorem XFH (P:zes ι (K:Set Base) U)
    (i:ι) (x:Base):P.zPh i x=P.weight i x:=rfl
public def zos (P:zes ι (K:Set Base) U) (m:ℕ) (i:ι):ℝ:=
  zal (P.zGV i) 1 m (P.zPh i)
lemma zHH (P:zes ι (K:Set Base) U) (m:ℕ) (i:ι):
    0≤ P.zos m i:=apply_nonneg _ _
lemma ZXf (P:zes ι (K:Set Base) U)
    (m:ℕ) (i:ι) (s:ℝ≥0) (hs:(s:ℝ)≤ 1):
    SR.WE.WB univ s m (P.zos m i) (P.weight i):=by
  exact (zdl (1:ℝ≥0) m
    (P.zPh i)).zdg s.coe_nonneg hs
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ZSz (P:zes ι (K:Set Base) U)
    (m:ℕ) (i:ι) (s:ℝ≥0) (hs:0 < (s:ℝ)) (hs1:(s:ℝ)≤ 1)
    (A:zah (F:=F) K):
    zal (P.zj7 i) s m (P.znm A i)≤
      (2 ^ m * P.zos m i) * zal K s m A:=by
  have hA:=zdl s m A
  have hprod:=(P.ZXf m i s hs1).smul_real uniqueDiffOn_univ
    s.coe_nonneg (P.zHH m i) (apply_nonneg _ _)
    (P.smooth i).contDiffOn A.contDiff.contDiffOn hA
  exact zdL hs
    (mul_nonneg (mul_nonneg (by positivity) (P.zHH m i))
      (apply_nonneg _ _)) (P.znm A i) hprod
public def zqV (P:zes ι (K:Set Base) U) (m:ℕ):ℝ:=
  1 + ∑ i,2 ^ m * P.zos m i
lemma zMP (P:zes ι (K:Set Base) U) (m:ℕ):
    1≤ P.zqV m:=by
  have hsum:0≤ ∑ i,2 ^ m * P.zos m i:=
    Finset.sum_nonneg (fun i _=>mul_nonneg (by positivity) (P.zHH m i))
  change 1≤ 1 + ∑ i,2 ^ m * P.zos m i
  linarith
lemma ZnX (P:zes ι (K:Set Base) U)
    (m:ℕ) (i:ι):2 ^ m * P.zos m i≤ P.zqV m:=by
  classical
  have hi:2 ^ m * P.zos m i≤ ∑ j,2 ^ m * P.zos m j:=
    Finset.single_le_sum (fun j _=>mul_nonneg (by positivity) (P.zHH m j))
      (Finset.mem_univ i)
  change 2 ^ m * P.zos m i≤ 1 + ∑ j,2 ^ m * P.zos m j
  linarith
lemma Zgz (P:zes ι (K:Set Base) U)
    (m:ℕ) (i:ι) (s:ℝ≥0) (hs:0 < (s:ℝ)) (hs1:(s:ℝ)≤ 1)
    (A:zah (F:=F) K):
    zal (P.zj7 i) s m (P.znm A i)≤
      P.zqV m * zal K s m A:=
  (P.ZSz m i s hs hs1 A).trans
    (mul_le_mul_of_nonneg_right (P.ZnX m i) (apply_nonneg _ _))
end SR.zlK.zes
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
public structure zov (F:JP.Base→ JP.Space)
    (φ:JP.Base→ ℝ) (K:Compacts SM.Base) where
  centers:Finset K
  charts:centers→ zhX (F ∘ pI.symm) (zaB φ)
  partition:zlK.zes centers K (fun i=>(charts i).chart.source)
lemma zWr
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Compacts SM.Base)
    (hImm: ∀ p∈ (K:Set SM.Base),
      Function.Injective (fderiv ℝ (F ∘ pI.symm) p))
    (hgood: ∀ p∈ (K:Set SM.Base),
      Good (RM.zak (F ∘ pI.symm) p)
        (zaz (zaB φ) p)):Nonempty (zov F φ K):=by
  obtain ⟨t,e,hcover⟩:=Zyo
    (hF.comp pI.symm.contDiff)
    (hφ.comp pI.symm.contDiff) K hImm hgood
  obtain ⟨P⟩:=zlK.zzz K.isCompact
    (fun i:t=>(e i).chart.source) (fun i=>(e i).chart.open_source) hcover
  exact ⟨⟨t,e,P⟩⟩
namespace zov
variable {F:JP.Base→ JP.Space} {φ:JP.Base→ ℝ}
  {K:Compacts SM.Base} (a:zov F φ K)
public def support (i:a.centers):Compacts JP.Base:=
  zmS (a.partition.zj7 i)
public def split (i:a.centers):zah (F:=zbg) K→ₗ[ℝ]
    zah (F:=zbg) (zad (a.support i)):=
  (Zbe (a.partition.zj7 i)).comp (a.partition.Zgy i)
lemma support_subset (i:a.centers):(zad (a.support i):Set SM.Base) ⊆ K:=by
  simpa only [support,zAn] using a.partition.zNq i
lemma ZgJ (i:a.centers):
    (zad (a.support i):Set SM.Base) ⊆ (a.charts i).chart.source:=by
  simpa only [support,zAn] using a.partition.zFC i
lemma ZgB (f:zah (F:=zbg) K) (x:SM.Base):
    ∑ i,a.split i f x=f x:=a.partition.zGU f x
lemma ZgA (s:ℝ≥0) (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (m:ℕ) (i:a.centers) (f:zah (F:=zbg) K):
    zal (zad (a.support i)) s m (a.split i f)≤
      a.partition.zqV m * zal K s m f:=by
  change zal (zad (zmS (a.partition.zj7 i))) s m
    (zuC (a.partition.zj7 i) (a.partition.znm f i))≤ _
  rw [Zbf _ s hs]
  exact a.partition.Zgz m i s hs hs1 f
end zov
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.zai
open JP JP.Perturbation zae WE RM
lemma zhX.Zil
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:zhX (F ∘ pI.symm) (zaB φ))
    (K:Compacts JP.Base)
    (hK:(zad K:Set SM.Base) ⊆ e.chart.source)
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (A:ℕ→ ℝ),(∀ m,1≤ A m)→
    ∃ C J:ℕ→ ℝ,(∀ m,0≤ C m)∧(∀ m,1≤ J m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (B:ℝ),0≤ B→ B < ρ→
      SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      (∀ m,WB e.chart.target s (m+1) (A (m+1))
        (zbY ((G ∘ pI.symm) ∘ e.chart.symm)))→
      ∃ c:zau za8 0 G hG φ K τ s,
        c.e=e.chart∧c.C=C∧(∀ m,c.D m=0)∧c.J=J:=by
  obtain ⟨ρ,D,E,hρ,hD,_,hnear⟩:=e.zQc (hF.comp pI.symm.contDiff)
  refine ⟨ρ,hρ,?_⟩
  intro A hA
  choose J hJ hj using fun m=>zeX e.chart.open_source isOpen_univ
    e.sourceCompact.isCompact e.sourceBound (subset_univ _) e.smooth.contDiffOn m
  let C:=fun m=>((m+1).factorial:ℝ) * D (m+1) * A (m+1)^(m+1)
  have hC (m:ℕ):0≤ C m:=mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hD _)))
    (pow_nonneg (zero_le_one.trans (hA _)) _)
  refine ⟨C,J,hC,hJ,?_⟩
  intro G hG B hB hBρ hb τ s hs hs1 hjet
  have hGp:=hG.comp pI.symm.contDiff
  obtain ⟨hdom,hbounds⟩:=hnear (G ∘ pI.symm) hGp B hB hBρ hb
  have hmap:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.chart.symm):=
    hGp.comp e.smoothInverse
  have hP: ∀ k l,(za8 k l).zam univ:=fun _ l=>Fin.elim0 l
  refine ⟨{
    U:=univ
    O:=univ
    openU:=isOpen_univ
    openO:=isOpen_univ
    smoothP:=hP
    mapsG:=mapsTo_univ _ _
    supportU:=subset_univ _
    smoothPhase:=hφ
    e:=e.chart
    smoothForward:=e.smooth.contDiffOn
    smoothInverse:=e.smoothInverse.contDiffOn
    supportChart:=hK
    phase:=fun x _=>e.phase x
    smoothMap:=hmap
    domain:=hdom.zet hmap
    C:=C
    D:=fun _=>0
    J:=J
    nonnegC:=hC
    nonnegD:=fun _=>le_rfl
    oneLEJ:=hJ
    coordinates:= ?_
    coefficients:=fun m=>(hbounds (m+1) s (A (m+1)) hs (hA _) (hjet m)).1
    polynomial:= ?_
  },rfl,rfl,fun _=>rfl,rfl⟩
  · intro m j _ hjm x hx
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  · intro m Z
    rw [zuH]
    simp
lemma zhX.XIn
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:zhX (F ∘ pI.symm) (zaB φ))
    (K:Compacts JP.Base)
    (hK:(zad K:Set SM.Base) ⊆ e.chart.source)
    (A:ℕ→ ℝ) (hA: ∀ m,1≤ A m):
    ∃ (ρ:ℝ) (C J:ℕ→ ℝ),0 < ρ∧(∀ m,0≤ C m)∧(∀ m,1≤ J m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (B:ℝ),0≤ B→ B < ρ→
      SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      (∀ m,WB e.chart.target s (m+1) (A (m+1))
        (zbY ((G ∘ pI.symm) ∘ e.chart.symm)))→
      ∃ c:zau za8 0 G hG φ K τ s,
        c.e=e.chart∧c.C=C∧(∀ m,c.D m=0)∧c.J=J:=by
  obtain ⟨ρ,hρ,hall⟩:=e.Zil hF hφ K hK
  obtain ⟨C,J,hC,hJ,hsolve⟩:=hall A hA
  exact ⟨ρ,C,J,hρ,hC,hJ,hsolve⟩
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.zai
open JP JP.Perturbation zae WE RM
lemma zhX.Zij
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:zhX (F ∘ pI.symm) (zaB φ))
    (K:Compacts JP.Base)
    (hK:(zad K:Set SM.Base) ⊆ e.chart.source)
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (R:ℕ→ ℝ),(∀ m,0≤ R m)→
    ∃ C J:ℕ→ ℝ,(∀ m,0≤ C m)∧(∀ m,1≤ J m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (B:ℝ),0≤ B→ B < ρ→
      SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∃ c:zau za8 0 G hG φ K τ s,
        c.e=e.chart∧c.C=C∧(∀ m,c.D m=0)∧c.J=J:=by
  obtain ⟨ρ,hρ,hall⟩:=e.Zil hF hφ K hK
  refine ⟨ρ,hρ,?_⟩
  intro R hR
  choose D hD hd using fun m=>zJg e.smoothInverse
    e.targetCompact e.chart.open_target e.targetBound m
  let A:=fun m=>1+D m*R m
  have hA (m:ℕ):1≤ A m:=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hD m)) (hR m))
  obtain ⟨C,J,hC,hJ,hsolve⟩:=hall A hA
  refine ⟨C,J,hC,hJ,?_⟩
  intro G hG B hB hBρ hb τ s hs hs1 hp
  apply hsolve G hG B hB hBρ hb τ s hs hs1
  intro m
  apply (hd (m+1) (G ∘ pI.symm)
    (hG.comp pI.symm.contDiff) s (R (m+1)) hs hs1 (hR _)
    (hp (m+1))).mono_const
  exact le_add_of_nonneg_left zero_le_one
lemma zhX.XIl
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:zhX (F ∘ pI.symm) (zaB φ))
    (K:Compacts JP.Base)
    (hK:(zad K:Set SM.Base) ⊆ e.chart.source)
    (R:ℕ→ ℝ) (hR: ∀ m,0≤ R m):
    ∃ (ρ:ℝ) (C J:ℕ→ ℝ),0 < ρ∧(∀ m,0≤ C m)∧(∀ m,1≤ J m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (B:ℝ),0≤ B→ B < ρ→
      SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∃ c:zau za8 0 G hG φ K τ s,
        c.e=e.chart∧c.C=C∧(∀ m,c.D m=0)∧c.J=J:=by
  obtain ⟨ρ,hρ,hall⟩:=e.Zij hF hφ K hK
  obtain ⟨C,J,hC,hJ,hsolve⟩:=hall R hR
  exact ⟨ρ,C,J,hρ,hC,hJ,hsolve⟩
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
lemma zov.Zii
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {K:Compacts SM.Base} (a:zov F φ K)
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (R:ℕ→ ℝ),(∀ m,0≤ R m)→
    ∃ C J I:a.centers→ ℕ→ ℝ,
      (∀ i m,0≤ C i m)∧(∀ i m,1≤ J i m)∧(∀ i m,1≤ I i m)∧
      (∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (a.charts i).chart.target,
        ‖iteratedFDerivWithin ℝ j (a.charts i).chart.symm (a.charts i).chart.target x‖ ≤ I i m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (B:ℝ),0≤ B→ B < ρ→
      SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∃ c:(i:a.centers)→ zau za8 0 G hG φ
          (a.support i) τ s,
        (∀ i,(c i).e=(a.charts i).chart)∧(∀ i,(c i).C=C i)∧
        (∀ i m,(c i).D m=0)∧(∀ i,(c i).J=J i):=by
  classical
  choose ρ hρ hall using fun i=>
    (a.charts i).Zij hF hφ (a.support i) (a.ZgJ i)
  obtain ⟨r,hr,_,hrρ⟩:=zgo ρ hρ
  refine ⟨r,hr,?_⟩
  intro R hR
  choose C J hC hJ hsolve using fun i=>hall i R hR
  choose I hI hi using fun (i:a.centers) m=>zeX
    (a.charts i).chart.open_target isOpen_univ (a.charts i).targetCompact.isCompact
    (a.charts i).targetBound (subset_univ _) (a.charts i).smoothInverse.contDiffOn m
  refine ⟨C,J,I,hC,hJ,hI,?_,?_⟩
  · intro i m j _ hj x hx
    simpa only [one_pow,one_mul] using hi i m 1 zero_le_one le_rfl j hj x hx
  · intro G hG B hB hBr hb τ s hs hs1 hp
    choose c he hc hd hj using fun i=>hsolve i G hG B hB (hBr.trans_le (hrρ i))
      hb τ s hs hs1 hp
    exact ⟨c,he,hc,hd,hj⟩
lemma zov.XIk
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {K:Compacts SM.Base} (a:zov F φ K)
    (R:ℕ→ ℝ) (hR: ∀ m,0≤ R m):
    ∃ (ρ:ℝ) (C J I:a.centers→ ℕ→ ℝ),0 < ρ∧
      (∀ i m,0≤ C i m)∧(∀ i m,1≤ J i m)∧(∀ i m,1≤ I i m)∧
      (∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (a.charts i).chart.target,
        ‖iteratedFDerivWithin ℝ j (a.charts i).chart.symm (a.charts i).chart.target x‖ ≤ I i m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (B:ℝ),0≤ B→ B < ρ→
      SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∃ c:(i:a.centers)→ zau za8 0 G hG φ
          (a.support i) τ s,
        (∀ i,(c i).e=(a.charts i).chart)∧(∀ i,(c i).C=C i)∧
        (∀ i m,(c i).D m=0)∧(∀ i,(c i).J=J i):=by
  obtain ⟨ρ,hρ,hall⟩:=a.Zii hF hφ
  obtain ⟨C,J,I,hC,hJ,hI,hi,hsolve⟩:=hall R hR
  exact ⟨ρ,C,J,I,hρ,hC,hJ,hI,hi,hsolve⟩
end SR.zai
end
section
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
variable {n:ℕ}
public def zCh (P:Fin 3→ Fin n→ Expression) (C D:ℕ→ ℝ) (m:ℕ):ℝ:=
  max (SM.zcO m (C m))
    (D m * SM.zb7 4 (m + zat P) (C (m + zat P)))
public def zBA (P:Fin 3→ Fin n→ Expression) (C D J:ℕ→ ℝ) (q m:ℕ):ℝ:=
  (m.factorial:ℝ) * 2 ^ m *
    SM.zoW 4 (zat P) C D q m * J m ^ m
public def zBs (P:Fin 3→ Fin n→ Expression) (C D J:ℕ→ ℝ) (q m:ℕ):ℝ:=
  zd6 m (J m) (J (m + 1)) * 2 ^ m *
    zch.zdi (zat P + 1)
      (zCh P C D) (zCh P C D) q m
lemma Zjv (P:Fin 3→ Fin n→ Expression) (C D:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (m:ℕ):0≤ zCh P C D m:=
  (SM.zhv m (hC m)).trans (le_max_left _ _)
lemma ZfQ (P:Fin 3→ Fin n→ Expression) (C D J:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (hJ: ∀ m,0≤ J m) (q m:ℕ):
    0≤ zBA P C D J q m:=
  mul_nonneg (mul_nonneg (by positivity)
    (SM.zLe 4 (zat P) C D hC q m))
    (pow_nonneg (hJ m) _)
lemma ZeB (P:Fin 3→ Fin n→ Expression) (C D J:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (hJ: ∀ m,0≤ J m) (q m:ℕ):
    0≤ zBs P C D J q m:=
  mul_nonneg (mul_nonneg (zjc m (hJ m) (hJ (m + 1))) (by positivity))
    (zch.zoy (Zjv P C D hC)
      (Zjv P C D hC) q m)
variable {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:TopologicalSpace.Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
lemma ZYl {C D:ℕ→ ℝ} (hC:c.C=C) (hD:c.D=D):
    c.κ=zCh P C D:=by
  funext m
  simp only [κ,zCh,hC,hD]
lemma zGF {C D J:ℕ→ ℝ}
    (hC:c.C=C) (hD:c.D=D) (hJ:c.J=J) (q m:ℕ):
    c.zfO q m=zBA P C D J q m:=by
  simp only [zfO,zBA,hC,hD,hJ]
lemma zGt {C D J:ℕ→ ℝ}
    (hC:c.C=C) (hD:c.D=D) (hJ:c.J=J) (q m:ℕ):
    c.zjE q m=zBs P C D J q m:=by
  simp only [zjE,zBs,hJ,c.ZYl hC hD]
lemma XiV
    {ε' τ':ℝ} {H:Base→ Space} {hH:ContDiff ℝ ∞ H} {ψ:Base→ ℝ}
    {L:TopologicalSpace.Compacts Base} {s':ℝ≥0}
    (d:zau P ε' H hH ψ L τ' s')
    (hC:c.C=d.C) (hD:c.D=d.D) (hJ:c.J=d.J) (q m:ℕ):
    c.zfO q m=d.zfO q m∧
      c.zjE q m=d.zjE q m:=by
  constructor
  · exact (c.zGF hC hD hJ q m).trans
      (d.zGF rfl rfl rfl q m).symm
  · exact (c.zGt hC hD hJ q m).trans
      (d.zGt rfl rfl rfl q m).symm
end SR.JP.Perturbation.zau
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation.zau
open zae WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
lemma zAp (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (I:ℕ→ ℝ) (hI: ∀ m,1≤ I m)
    (hcoords: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ c.e.target,
      ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m)
    (m:ℕ) {C:ℝ} (hC:0≤ C)
    (f:zah (F:=zbg) (zad K))
    (hb:SR.WE.WB Set.univ s m C f):
    c.norm f m≤ zd6 m (I m) (I (m + 1)) * C:=by
  have hn:=zdL hs hC f hb
  have hfield:=RM.zvt c.e.open_target c.smoothInverse s.coe_nonneg hs1
    (zero_le_one.trans (hI (m + 1))) (hcoords (m + 1))
  have hh:=Zho c.e (zad K) c.supportChart c.smoothInverse hs hs1
    (hI m) (zero_le_one.trans (hI (m + 1))) (hcoords m) hfield f
  exact hh.trans (mul_le_mul_of_nonneg_left hn
    (zjc m (zero_le_one.trans (hI m)) (zero_le_one.trans (hI (m + 1)))))
end SR.JP.Perturbation.zau
end
section
open scoped BigOperators
namespace SR.zav
lemma zBg {n:ℕ} {ι:Type*} [Fintype ι] (θ:ℝ) (A:ι→ CVec n):
    zcV θ (∑ i,A i)= ∑ i,zcV θ (A i):=by
  funext k
  simp [zcV,realPart,Finset.mul_sum]
lemma Xhp {n:ℕ} {ι:Type*} [Fintype ι]
    (τ:ℝ) (φ:Base→ ℝ) (A:ι→ Base→ CVec n):
    displacement τ φ (fun x=> ∑ i,A i x)=fun x=> ∑ i,displacement τ φ (A i) x:=by
  funext x
  exact zBg (φ x / τ) (fun i=>A i x)
end SR.zav
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
lemma XjS {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression)
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (φ:JP.Base→ ℝ) (K:Compacts SM.Base)
    (L:ι→ Compacts JP.Base)
    (T:(i:ι)→ zah (F:=zbg) K→ₗ[ℝ]
      zah (F:=zbg) (zad (L i)))
    (c₀:(i:ι)→ zau P 0 G hG φ (L i) 1 1)
    (hLK: ∀ i,(zad (L i):Set SM.Base) ⊆ K)
    (I:ι→ ℕ→ ℝ) (hI: ∀ i m,1≤ I i m)
    (hi: ∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (c₀ i).e.target,
      ‖iteratedFDerivWithin ℝ j (c₀ i).e.symm (c₀ i).e.target x‖ ≤ I i m)
    (S:ℕ→ ℝ) (hS: ∀ m,1≤ S m)
    (hT: ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→ ∀ m i A,
      zal (zad (L i)) s m (T i A)≤
        S m * zal K s m A)
    (hsum: ∀ A x,∑ i,T i A x=A x) (q:ℕ):
    ∃ C D:ℕ→ ℝ,(∀ m,0≤ C m)∧(∀ m,0≤ D m)∧
      ∀ (A:zah (F:=zbg) K) (τ:ℝ) (s:ℝ≥0),
        0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          (C m * zal K s
            (zau.za0 (P:=P) q m) A) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ / s) ^ (q + 1) * D m * zal K s
            (zau.za0 (P:=P) q m) A)
          (RM.zbA (G ∘ pI.symm) X +
            zav.displacement τ (zaB φ) A)):=by
  classical
  let b:ι→ ℕ→ ℝ:=fun i m=>
    zd6 m (I i m) (I i (m + 1)) * S m
  have hbn (i:ι) (m:ℕ):0≤ b i m:=
    mul_nonneg (zjc m (zero_le_one.trans (hI i m))
      (zero_le_one.trans (hI i (m + 1)))) (zero_le_one.trans (hS m))
  let cbase:=fun i=>(c₀ i).zyz 1 1 le_rfl
  let C:=fun m=> ∑ i,(cbase i).zfO q m *
    b i (zau.za0 (P:=P) q m)
  let D:=fun m=> ∑ i,(cbase i).zjE q m *
    b i (zau.za0 (P:=P) q m)
  refine ⟨C,D,?_,?_,?_⟩
  · intro m
    exact Finset.sum_nonneg (fun i _=>
      mul_nonneg ((cbase i).zsV q m) (hbn i _))
  · intro m
    exact Finset.sum_nonneg (fun i _=>
      mul_nonneg ((cbase i).zBr q m) (hbn i _))
  · intro A τ s hτ hs hτs hs1
    let c:=fun i=>(c₀ i).zyz τ s hs1
    have hsmall:τ / s + (0:ℝ) / τ ^ zaK P≤ 1:=by
      simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
    obtain ⟨X,hX,hsp,hb,hr⟩:=zt3 P 0 hG
      (fun _:ι=>φ) L c hτ hs hτs hs1 le_rfl hsmall (fun i=>T i A) q
    have hn (i:ι) (m:ℕ):(c i).norm (T i A) m≤
        b i m * zal K s m A:=by
      have hbound:=(c i).zAp hs hs1 (I i) (hI i) (hi i) m
        (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
        ((zdl s m (T i A)).mono_const
          (hT s hs hs1 m i A))
      simpa only [b,mul_assoc] using hbound
    have hsz (i:ι) (m:ℕ):(c i).size (T i A) q m≤
        ((cbase i).zfO q m * b i (zau.za0 (P:=P) q m)) *
          zal K s (zau.za0 (P:=P) q m) A:=by
      rw [(c i).zxM]
      exact (mul_le_mul_of_nonneg_left (hn i _) ((cbase i).zsV q m)).trans_eq
        (mul_assoc _ _ _).symm
    have hres (i:ι) (m:ℕ):(c i).residual (T i A) q m≤
        (τ / s) ^ (q + 1) *
          ((cbase i).zjE q m * b i (zau.za0 (P:=P) q m)) *
          zal K s (zau.za0 (P:=P) q m) A:=by
      rw [(c i).zxA]
      simp only [zero_div,add_zero]
      calc
        _≤ ((τ / s) ^ (q + 1) * (cbase i).zjE q m) *
            (b i (zau.za0 (P:=P) q m) *
              zal K s (zau.za0 (P:=P) q m) A):=
          mul_le_mul_of_nonneg_left (hn i _)
            (mul_nonneg (pow_nonneg (div_nonneg hτ.le hs.le) _)
              ((cbase i).zBr q m))
        _=_:=by ring
    have hdisp (x:SM.Base):
        ∑ i,zav.displacement τ (zaB φ) (T i A) x=
          zav.displacement τ (zaB φ) A x:=by
      simp only [zav.displacement]
      rw [← zav.zBg,hsum A x]
    refine ⟨X,hX,?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hsp hx)
      exact hLK i hi
    · intro m
      apply (hb m).mono_const
      calc
        _≤ ∑ i,((cbase i).zfO q m *
            b i (zau.za0 (P:=P) q m)) *
              zal K s (zau.za0 (P:=P) q m) A:=
          Finset.sum_le_sum (fun i _=>hsz i m)
        _=_:=(Finset.sum_mul _ _ _).symm
    · intro m
      have hbound:(∑ i,(c i).residual (T i A) q m)≤
          (τ / s) ^ (q + 1) * D m *
            zal K s (zau.za0 (P:=P) q m) A:=by
        calc
          _≤ ∑ i,(τ / s) ^ (q + 1) *
              ((cbase i).zjE q m * b i (zau.za0 (P:=P) q m)) *
              zal K s (zau.za0 (P:=P) q m) A:=
            Finset.sum_le_sum (fun i _=>hres i m)
          _=_:=by rw [← Finset.sum_mul,← Finset.mul_sum]
      simpa only [zpW,hdisp,Pi.add_def] using
        (hr m).mono_const hbound
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
lemma ZL1 {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (K:Compacts SM.Base)
    (L:ι→ Compacts JP.Base)
    (T:(i:ι)→ zah (F:=zbg) K→ₗ[ℝ]
      zah (F:=zbg) (zad (L i)))
    (hLK: ∀ i,(zad (L i):Set SM.Base) ⊆ K)
    (C J I:ι→ ℕ→ ℝ) (hC: ∀ i m,0≤ C i m)
    (hJ: ∀ i m,1≤ J i m) (hI: ∀ i m,1≤ I i m)
    (S:ℕ→ ℝ) (hS: ∀ m,1≤ S m)
    (hT: ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→ ∀ m i A,
      zal (zad (L i)) s m (T i A)≤
        S m * zal K s m A)
    (hsum: ∀ A x,∑ i,T i A x=A x) (q:ℕ):
    ∃ Cv Ct:ℕ→ ℝ,(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (φ:JP.Base→ ℝ) (τ:ℝ) (s:ℝ≥0),
        0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ (c:(i:ι)→ zau P 0 G hG φ (L i) τ s),
        (∀ i,(c i).C=C i)→ (∀ i,(c i).D=0)→ (∀ i,(c i).J=J i)→
        (∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I i m)→
      ∀ A:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          (Cv m * zal K s
            (zau.za0 (P:=P) q m) A) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ / s) ^ (q + 1) * Ct m * zal K s
            (zau.za0 (P:=P) q m) A)
          (RM.zbA (G ∘ pI.symm) X +
            zav.displacement τ (zaB φ) A)):=by
  classical
  let b:ι→ ℕ→ ℝ:=fun i m=>
    zd6 m (I i m) (I i (m + 1)) * S m
  have hbn (i:ι) (m:ℕ):0≤ b i m:=
    mul_nonneg (zjc m (zero_le_one.trans (hI i m))
      (zero_le_one.trans (hI i (m + 1)))) (zero_le_one.trans (hS m))
  let V:ι→ ℕ→ ℝ:=fun i m=>
    zau.zBA P (C i) 0 (J i) q m
  let R:ι→ ℕ→ ℝ:=fun i m=>
    zau.zBs P (C i) 0 (J i) q m
  have hV (i:ι) (m:ℕ):0≤ V i m:=
    zau.ZfQ P (C i) 0 (J i) (hC i)
      (fun m=>zero_le_one.trans (hJ i m)) q m
  have hR (i:ι) (m:ℕ):0≤ R i m:=
    zau.ZeB P (C i) 0 (J i) (hC i)
      (fun m=>zero_le_one.trans (hJ i m)) q m
  let Cv:=fun m=> ∑ i,V i m * b i (zau.za0 (P:=P) q m)
  let Ct:=fun m=> ∑ i,R i m * b i (zau.za0 (P:=P) q m)
  refine ⟨Cv,Ct,?_,?_,?_⟩
  · intro m
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hV i m) (hbn i _))
  · intro m
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hR i m) (hbn i _))
  · intro G hG φ τ s hτ hs hτs hs1 c hc hd hj hi A
    have hsmall:τ / s + (0:ℝ) / τ ^ zaK P≤ 1:=by
      simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
    obtain ⟨X,hX,hsp,hb,hr⟩:=zt3 P 0 hG
      (fun _:ι=>φ) L c hτ hs hτs hs1 le_rfl hsmall (fun i=>T i A) q
    have hn (i:ι) (m:ℕ):(c i).norm (T i A) m≤
        b i m * zal K s m A:=by
      have hbound:=(c i).zAp hs hs1 (I i) (hI i) (hi i) m
        (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
        ((zdl s m (T i A)).mono_const
          (hT s hs hs1 m i A))
      simpa only [b,mul_assoc] using hbound
    have hsz (i:ι) (m:ℕ):(c i).size (T i A) q m≤
        (V i m * b i (zau.za0 (P:=P) q m)) *
          zal K s (zau.za0 (P:=P) q m) A:=by
      rw [(c i).zxM,(c i).zGF (hc i) (hd i) (hj i)]
      exact (mul_le_mul_of_nonneg_left (hn i _) (hV i m)).trans_eq (mul_assoc _ _ _).symm
    have hres (i:ι) (m:ℕ):(c i).residual (T i A) q m≤
        (τ / s) ^ (q + 1) * (R i m * b i (zau.za0 (P:=P) q m)) *
          zal K s (zau.za0 (P:=P) q m) A:=by
      rw [(c i).zxA,(c i).zGt (hc i) (hd i) (hj i)]
      simp only [zero_div,add_zero]
      calc
        _≤ ((τ / s) ^ (q + 1) * R i m) *
            (b i (zau.za0 (P:=P) q m) *
              zal K s (zau.za0 (P:=P) q m) A):=
          mul_le_mul_of_nonneg_left (hn i _)
            (mul_nonneg (pow_nonneg (div_nonneg hτ.le hs.le) _) (hR i m))
        _=_:=by ring
    have hdisp (x:SM.Base):
        ∑ i,zav.displacement τ (zaB φ) (T i A) x=
          zav.displacement τ (zaB φ) A x:=by
      simp only [zav.displacement]
      rw [← zav.zBg,hsum A x]
    refine ⟨X,hX,?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hsp hx)
      exact hLK i hi
    · intro m
      apply (hb m).mono_const
      calc
        _≤ ∑ i,(V i m * b i (zau.za0 (P:=P) q m)) *
              zal K s (zau.za0 (P:=P) q m) A:=
          Finset.sum_le_sum (fun i _=>hsz i m)
        _=_:=(Finset.sum_mul _ _ _).symm
    · intro m
      have hbound:(∑ i,(c i).residual (T i A) q m)≤
          (τ / s) ^ (q + 1) * Ct m *
            zal K s (zau.za0 (P:=P) q m) A:=by
        calc
          _≤ ∑ i,(τ / s) ^ (q + 1) *
              (R i m * b i (zau.za0 (P:=P) q m)) *
              zal K s (zau.za0 (P:=P) q m) A:=
            Finset.sum_le_sum (fun i _=>hres i m)
          _=_:=by rw [← Finset.sum_mul,← Finset.mul_sum]
      simpa only [zpW,hdisp,Pi.add_def] using
        (hr m).mono_const hbound
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
lemma Zie
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Compacts SM.Base)
    (hImm: ∀ p∈ (K:Set SM.Base),
      Function.Injective (fderiv ℝ (F ∘ pI.symm) p))
    (hgood: ∀ p∈ (K:Set SM.Base),
      Good (RM.zak (F ∘ pI.symm) p)
        (zaz (zaB φ) p))
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (R:ℕ→ ℝ),(∀ m,0≤ R m)→ ∀ q:ℕ,
    ∃ Cv Ct:ℕ→ ℝ,
      (∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G)
        (B:ℝ),0≤ B→ B < ρ→
      SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∀ A:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          (Cv m * zal K s
            (zau.za0 (P:=za8) q m) A) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ/s)^(q+1) * Ct m * zal K s
            (zau.za0 (P:=za8) q m) A)
          (RM.zbA (G ∘ pI.symm) X +
            zav.displacement τ (zaB φ) A)):=by
  classical
  obtain ⟨a⟩:=zWr hF hφ K hImm hgood
  obtain ⟨ρ,hρ,hall⟩:=a.Zii hF hφ
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  obtain ⟨C,J,I,hC,hJ,hI,hi,hsol⟩:=hall R hR
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩:=ZL1 za8 K
    a.support a.split a.support_subset C J I hC hJ hI a.partition.zqV
    a.partition.zMP a.ZgA a.ZgB q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ s hτ hs hτs hs1 hp A
  obtain ⟨c,he,hc,hd,hj⟩:=hsol G hG B hB hBρ hb τ s hs hs1 hp
  apply hcancel G hG φ τ s hτ hs hτs hs1 c hc _ hj _ A
  · intro i
    funext m
    exact hd i m
  · intro i m j hj₁ hjm x hx
    rw [he i] at hx ⊢
    exact hi i m j hj₁ hjm x hx
lemma XIe
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Compacts SM.Base)
    (hImm: ∀ p∈ (K:Set SM.Base),
      Function.Injective (fderiv ℝ (F ∘ pI.symm) p))
    (hgood: ∀ p∈ (K:Set SM.Base),
      Good (RM.zak (F ∘ pI.symm) p)
        (zaz (zaB φ) p))
    (R:ℕ→ ℝ) (hR: ∀ m,0≤ R m) (q:ℕ):
    ∃ (ρ:ℝ) (Cv Ct:ℕ→ ℝ),0 < ρ∧
      (∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G)
        (B:ℝ),0≤ B→ B < ρ→
      SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∀ A:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          (Cv m * zal K s
            (zau.za0 (P:=za8) q m) A) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ/s)^(q+1) * Ct m * zal K s
            (zau.za0 (P:=za8) q m) A)
          (RM.zbA (G ∘ pI.symm) X +
            zav.displacement τ (zaB φ) A)):=by
  obtain ⟨ρ,hρ,hall⟩:=Zie hF hφ K hImm hgood
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩:=hall R hR q
  exact ⟨ρ,Cv,Ct,hρ,hCv,hCt,hcancel⟩
end SR.zai
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xtq:NormedAddCommGroup TF:=inferInstance
local instance Xtr:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xto: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xtp: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xty (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xtz (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zRv
    {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (hImm: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) p))
    (hgood: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab i F) p)
        (zaz (zaB (φ i j)) p))
    : ∃ ρ:(i:A.centers)→ ι i→ ℝ,(∀ i j,0 < ρ i j)∧
      ∀ (R:A.centers→ ℕ→ ℝ),(∀ i m,0≤ R i m)→ ∀ q:ℕ,
      ∃ C D:(i:A.centers)→ ι i→ ℕ→ ℝ,
      (∀ i j m,0≤ C i j m)∧(∀ i j m,0≤ D i j m)∧
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G)
        (B:(i:A.centers)→ ι i→ ℝ),
        (∀ i j,0≤ B i j)→ (∀ i j,B i j < ρ i j)→
        (∀ i j,WE.WB univ 1 2 (B i j)
          ((sC ∘ A.zab i G) -
            (sC ∘ A.zab i F)))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
        (∀ i m l,l≤ m + 2→ WE.WB univ 1 l
          (R i m / (s:ℝ) ^ (l - 2)) (sC ∘ A.zab i G))→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (∑ i:A.centers,∑ j,C i j m * zal (zad (K i j))
            s (zau.za0 (P:=za8) q m) (target i j)) W)∧
        (∀ m,A.TW τ m
          ((τ / s) ^ (q + 1) * ∑ i:A.centers,∑ j,D i j m *
            zal (zad (K i j)) s
              (zau.za0 (P:=za8) q m) (target i j))
          (zbN G (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  have hlocal (i:A.centers) (j:ι i):=
    zai.Zie (A.za3 i hF)
      (hφ i j) (zad (K i j))
      (by simpa only [A.zei] using hImm i j)
      (by simpa only [A.zei] using hgood i j)
  choose ρ hρ hall using hlocal
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  choose Cv Ct hCv hCt solve using fun i j=>hall i j (R i) (hR i) q
  choose Dv hDv hv using fun m=>A.ztf (V:=RM.RVec 4) m
  choose Dt hDt ht using fun m=>A.zEq m
  refine ⟨fun i j m=>Dv m * Cv i j m,fun i j m=>Dt m * Ct i j m,
    fun i j m=>mul_nonneg (hDv m) (hCv i j m),
    fun i j m=>mul_nonneg (hDt m) (hCt i j m),?_⟩
  intro G hG B hB hBρ hnear τ s hτ hs hτs hs1 hprefix target
  choose X hX hsp hb hr using fun i j=>solve i j (A.zaj i G)
    (A.za3 i hG) (B i j) (hB i j) (hBρ i j)
    (by simpa only [A.zei] using hnear i j) τ s hτ hs hτs hs1
    (by simpa only [A.zei] using hprefix i) (target i j)
  let Y:A.centers→ RM.RField 4:=fun i x=> ∑ j,X i j x
  have hY (i:A.centers):ContDiff ℝ ∞ (Y i):=
    ContDiff.sum (fun j _=>hX i j)
  have hYs (i:A.centers):tsupport (Y i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    apply closure_minimal _ (zad (A.zan i)).isCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hxj=>hn (hK i j (hsp i j hxj)))
  let T:A.centers→ SM.Base→ Tensor:=fun i x=> ∑ j,
    zav.displacement τ (zaB (φ i j)) (target i j) x
  have hd (i:A.centers) (j:ι i):ContDiff ℝ ∞
      (zav.displacement τ (zaB (φ i j)) (target i j)):=
    contDiffOn_univ.mp (RM.zjq
      ((hφ i j).comp pI.symm.contDiff).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hT (i:A.centers):ContDiff ℝ ∞ (T i):=ContDiff.sum (fun j _=>hd i j)
  let v:A.centers→ ℕ→ ℝ:=fun i m=> ∑ j,Cv i j m *
    zal (zad (K i j)) s
      (zau.za0 (P:=za8) q m) (target i j)
  let t:A.centers→ ℕ→ ℝ:=fun i m=> ∑ j,Ct i j m *
    zal (zad (K i j)) s
      (zau.za0 (P:=za8) q m) (target i j)
  have hvn (i:A.centers) (m:ℕ):0≤ v i m:=
    Finset.sum_nonneg (fun j _=>mul_nonneg (hCv i j m) (apply_nonneg _ _))
  have htn (i:A.centers) (m:ℕ):0≤ t i m:=
    Finset.sum_nonneg (fun j _=>mul_nonneg (hCt i j m) (apply_nonneg _ _))
  have hsize (i:A.centers) (m:ℕ):WE.WB univ τ m (v i m) (Y i):=
    WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _=>(hX i j).contDiffOn) (fun j _=>hb i j m)
  have hlin (i:A.centers):
      RM.zbA (sC ∘ A.zab i G) (Y i)=
        fun x=> ∑ j,RM.zbA
          (sC ∘ A.zab i G) (X i j) x:=by
    simpa only [zpW,A.zei] using
      ztK za8 0 (A.zaj i G)
        Finset.univ (X i) (hX i)
  have hres (i:A.centers) (m:ℕ):WE.WB univ τ m
      ((τ / s) ^ (q + 1) * t i m)
      (RM.zbA (sC ∘ A.zab i G) (Y i) + T i):=by
    have he:(RM.zbA (sC ∘ A.zab i G) (Y i) + T i)=
        fun x=> ∑ j,(RM.zbA
          (sC ∘ A.zab i G) (X i j) x +
            zav.displacement τ (zaB (φ i j)) (target i j) x):=by
      funext x
      rw [Pi.add_apply,hlin]
      exact Finset.sum_add_distrib.symm
    rw [he]
    have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun j=>(τ / s) ^ (q + 1) * Ct i j m *
        zal (zad (K i j)) s
          (zau.za0 (P:=za8) q m) (target i j))
      (fun j=>RM.zbA (sC ∘ A.zab i G) (X i j) +
        zav.displacement τ (zaB (φ i j)) (target i j))
      (fun j _=>(RM.zgJ isOpen_univ
        (sC.contDiff.comp (A.zbl i hG)).contDiffOn
        (hX i j).contDiffOn).add (hd i j).contDiffOn)
      (fun j _=>by simpa only [A.zei] using hr i j m)
    simpa only [t,Finset.mul_sum,mul_assoc,Pi.add_apply] using hsum
  refine ⟨A.zff Y,A.ztg Y hY,?_,?_⟩
  · intro m
    have hh:=hv m Y τ (∑ i,v i m) hτ (hτs.trans hs1)
      (Finset.sum_nonneg (fun i _=>hvn i m)) hY
      (fun i=>(hsize i m).mono_const
        (Finset.single_le_sum (fun k _=>hvn k m) (Finset.mem_univ i)))
    simpa only [v,Finset.mul_sum,mul_assoc] using hh
  · intro m
    have hη:0≤ (τ / s) ^ (q + 1):=pow_nonneg (div_nonneg hτ.le hs.le) _
    have hh:=ht m G hG Y hY hYs T hT τ ((τ / s) ^ (q + 1) * ∑ i,t i m)
      hτ (hτs.trans hs1) (mul_nonneg hη (Finset.sum_nonneg (fun i _=>htn i m)))
      (fun i=>(hres i m).mono_const (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _=>htn k m) (Finset.mem_univ i)) hη))
    have he:Dt m * ((τ / s) ^ (q + 1) * ∑ i,t i m)=
        (τ / s) ^ (q + 1) * ∑ i:A.centers,∑ j,(Dt m * Ct i j m) *
          zal (zad (K i j)) s
            (zau.za0 (P:=za8) q m) (target i j):=by
      calc
        _=(τ / s) ^ (q + 1) * (Dt m * ∑ i,t i m):=by ring
        _=_:=by simp only [t,Finset.mul_sum,mul_assoc]
    rw [he] at hh
    exact hh
lemma XbP
    {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (hImm: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) p))
    (hgood: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab i F) p)
        (zaz (zaB (φ i j)) p))
    (R:A.centers→ ℕ→ ℝ) (hR: ∀ i m,0≤ R i m) (q:ℕ):
    ∃ (ρ:(i:A.centers)→ ι i→ ℝ)
      (C D:(i:A.centers)→ ι i→ ℕ→ ℝ),
      (∀ i j,0 < ρ i j)∧(∀ i j m,0≤ C i j m)∧(∀ i j m,0≤ D i j m)∧
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G)
        (B:(i:A.centers)→ ι i→ ℝ),
        (∀ i j,0≤ B i j)→ (∀ i j,B i j < ρ i j)→
        (∀ i j,WE.WB univ 1 2 (B i j)
          ((sC ∘ A.zab i G) -
            (sC ∘ A.zab i F)))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
        (∀ i m l,l≤ m + 2→ WE.WB univ 1 l
          (R i m / (s:ℝ) ^ (l - 2)) (sC ∘ A.zab i G))→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (∑ i:A.centers,∑ j,C i j m * zal (zad (K i j))
            s (zau.za0 (P:=za8) q m) (target i j)) W)∧
        (∀ m,A.TW τ m
          ((τ / s) ^ (q + 1) * ∑ i:A.centers,∑ j,D i j m *
            zal (zad (K i j)) s
              (zau.za0 (P:=za8) q m) (target i j))
          (zbN G (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  obtain ⟨ρ,hρ,hall⟩:=A.zRv F hF φ hφ K hK hImm hgood
  obtain ⟨C,D,hC,hD,hcancel⟩:=hall R hR q
  exact ⟨ρ,C,D,hρ,hC,hD,hcancel⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xo3:NormedAddCommGroup TF:=inferInstance
local instance Xo4:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xo1: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xo2: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xpb (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xpc (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zRu
    {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (hImm: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) p))
    (hgood: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab i F) p)
        (zaz (zaB (φ i j)) p))
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→ ∀ q:ℕ,
    ∃ C D:(i:A.centers)→ ι i→ ℕ→ ℝ,
      (∀ i j m,0≤ C i j m)∧(∀ i j m,0≤ D i j m)∧
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (∑ i:A.centers,∑ j,C i j m * zal (zad (K i j))
            s (zau.za0 (P:=za8) q m) (target i j)) W)∧
        (∀ m,A.TW τ m
          ((τ/s)^(q+1) * ∑ i:A.centers,∑ j,D i j m *
            zal (zad (K i j)) s
              (zau.za0 (P:=za8) q m) (target i j))
          (zbN G (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  choose E hE he using fun (i:A.centers) m=>A.zpx (V:=Space) i 2 m
  choose E₀ hE₀ he₀ using fun i:A.centers=>A.ziW (V:=Space) i 2
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  obtain ⟨r,hr,hall⟩:=A.zRv F hF φ hφ K hK
    hImm hgood
  have hL₀ (i):0≤ L*E₀ i:=mul_nonneg (norm_nonneg _) (hE₀ i)
  obtain ⟨ρ,hρ,_,hρr⟩:=zgo
    (fun a:(i:A.centers) × ι i=>r a.1 a.2/(1+L*E₀ a.1))
    (fun a=>div_pos (hr a.1 a.2) (by linarith [hL₀ a.1]))
  refine ⟨ρ,hρ,?_⟩
  intro P hP q
  let R:=fun i m=>L*E i m*P m
  have hR (i m):0≤ R i m:=mul_nonneg (mul_nonneg (norm_nonneg _) (hE i m)) (hP m)
  obtain ⟨C,D,hC,hD,hsolve⟩:=hall R hR q
  refine ⟨C,D,hC,hD,?_⟩
  intro G hG B hB hBρ hb τ s hτ hs hτs hs1 hp target
  have hbnd (i j):L*E₀ i*B < r i j:=by
    have hh:=(lt_div_iff₀ (show 0 < 1+L*E₀ i by linarith [hL₀ i])).mp
      (hBρ.trans_le (hρr ⟨i,j⟩))
    nlinarith
  apply hsolve G hG (fun i _=>L*E₀ i*B)
    (fun i _=>mul_nonneg (hL₀ i) hB) hbnd _ τ s hτ hs hτs hs1 _ target
  · intro i _
    have hh:=(he₀ i (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hb).linear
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
    simpa only [L,mul_assoc] using hh
  · intro i m j hj
    have hh:=(he i m G s (P m) hs hs1 (hP m) hG (hp m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i hG).contDiffOn
      sC.toContinuousLinearMap
    simpa only [R,L,mul_assoc,mul_div_assoc,ContinuousLinearEquiv.coe_coe] using hh
lemma XbN
    {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (hImm: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) p))
    (hgood: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab i F) p)
        (zaz (zaB (φ i j)) p))
    (P:ℕ→ ℝ) (hP: ∀ m,0≤ P m) (q:ℕ):
    ∃ (ρ:ℝ) (C D:(i:A.centers)→ ι i→ ℕ→ ℝ),
      0 < ρ∧(∀ i j m,0≤ C i j m)∧(∀ i j m,0≤ D i j m)∧
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (∑ i:A.centers,∑ j,C i j m * zal (zad (K i j))
            s (zau.za0 (P:=za8) q m) (target i j)) W)∧
        (∀ m,A.TW τ m
          ((τ/s)^(q+1) * ∑ i:A.centers,∑ j,D i j m *
            zal (zad (K i j)) s
              (zau.za0 (P:=za8) q m) (target i j))
          (zbN G (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  obtain ⟨ρ,hρ,hall⟩:=A.zRu F hF φ hφ K hK hImm hgood
  obtain ⟨C,D,hC,hD,hcancel⟩:=hall P hP q
  exact ⟨ρ,C,D,hρ,hC,hD,hcancel⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XvN:NormedAddCommGroup TF:=inferInstance
local instance XvO:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XvL: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XvM: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XvP (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XvQ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zcz {ι:Type*} [Fintype ι]
    (φ:ι→ M→ ℝ) (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a)) (m:ℕ):
    ∃ P:ℝ,0≤ P∧ ∀ k a (s:ℝ),0≤ s→ s≤ 1→
      ∀ v:SM.Base,‖v‖ ≤ 1→ WE.WB univ s m P
        (SM.zaa v (A.zab k (φ a))):=by
  classical
  choose C hC hc using fun (k:A.centers) (a:ι)=>zoH
    (A.zcx k (hφ a))
    (zjW (k:M) (A.outer_support k) (φ a)) (m+1)
  let P:= ∑ k:A.centers,∑ a:ι,C k a
  have hP:0≤ P:=Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun a _=>hC k a))
  refine ⟨P,hP,?_⟩
  intro k a s hs hs1 v hv
  have hb:=zeF pI.symm
    (A.zcx k (hφ a)) (hc k a)
  change WE.WB univ 1 (m+1) (C k a) (A.zab k (φ a)) at hb
  have hd:=hb.directional isOpen_univ (by norm_num:(0:ℝ)<1)
    (A.zbl k (hφ a)).contDiffOn v
  have hsize:‖v‖*(C k a/1)≤ C k a:=by
    simpa only [div_one] using mul_le_of_le_one_left (hC k a) hv
  have hd':=(hd.mono_const hsize).zdg hs hs1
  apply hd'.mono_const
  have h₁:C k a≤ ∑ b:ι,C k b:=Finset.single_le_sum
    (fun b _=>hC k b) (Finset.mem_univ a)
  have h₂:(∑ b:ι,C k b)≤ P:=Finset.single_le_sum
    (fun j _=>Finset.sum_nonneg (fun b _=>hC j b)) (Finset.mem_univ k)
  exact h₁.trans h₂
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (pI)
open zav (zcV zh6)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZWZ {n:ℕ} (i:A.centers) (τ:ℝ)
    {φ:M→ ℝ} {Z:M→ Fin n→ ℂ}
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin n→ ℂ) ∞ Z)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    fderiv ℝ (A.zay i (zdh τ φ Z)) x=
      fderiv ℝ (fun y=>zcV (A.zay i φ y/τ) (A.zay i Z y)) x:=by
  ext v:1
  have hh:=congrArg (fun T=>T (fun _:Fin 1=>v)) (A.ZW0 i τ hφ hZ 1 hx)
  simpa only [iteratedFDeriv_one_apply] using hh
lemma ZiJ {n:ℕ} (i:A.centers) (τ:ℝ)
    {φ:M→ ℝ} {Z:M→ Fin n→ ℂ}
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin n→ ℂ) ∞ Z)
    {x:SM.Base}
    (hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base)):
    fderiv ℝ (A.zab i (zdh τ φ Z)) x=
      fderiv ℝ (zav.displacement τ (A.zab i φ) (A.zab i Z)) x:=by
  obtain ⟨y,hy,rfl⟩:=hx
  let f:=fun y=>zcV (A.zay i φ y/τ) (A.zay i Z y)
  have hf:ContDiff ℝ ∞ f:=(zGe τ).comp
    ((A.zcx i hφ).prodMk (A.zcx i hZ))
  change fderiv ℝ (A.zay i (zdh τ φ Z) ∘ pI.symm) _=
    fderiv ℝ (f ∘ pI.symm) _
  rw [fderiv_comp _ ((A.zcx i (zqY τ hφ hZ)).differentiable
      (by simp) _) (pI.symm.differentiableAt),
    fderiv_comp _ (hf.differentiable (by simp) _) (pI.symm.differentiableAt),
    LinearIsometryEquiv.symm_apply_apply,A.ZWZ i τ hφ hZ hy]
omit [CompactSpace M] in
lemma ZiF {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (i:A.centers)
    (L:V→L[ℝ] W) (F:M→ V):
    A.zab i (L ∘ F)=L ∘ A.zab i F:=by
  funext x
  change localize (i:M) (A.outer i) (L ∘ F) (pI.symm x)=
    L (localize (i:M) (A.outer i) F (pI.symm x))
  by_cases hx:pI.symm x∈ (chart (i:M)).target <;>
    simp [localize,hx,map_smul]
omit [CompactSpace M] in
lemma ZW8 {V ι:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] (i:A.centers) (F:ι→ M→ V):
    A.zab i (∑ j,F j)= ∑ j,A.zab i (F j):=by
  funext x
  simpa only [zab,zay,Function.comp_apply,Finset.sum_apply] using
    congrFun (zul Finset.univ (i:M) (A.outer i) F) (pI.symm x)
omit [CompactSpace M] in
lemma ZiG {n:ℕ} (i:A.centers) (c:ℂ) (Z:M→ Fin n→ ℂ):
    A.zab i (fun p=>c • Z p)=fun x=>c • A.zab i Z x:=by
  funext x
  by_cases hx:pI.symm x∈ (chart (i:M)).target
  · simp only [zab,zay,localize,Function.comp_apply,indicator_of_mem hx]
    exact smul_comm _ _ _
  · simp only [zab,zay,localize,Function.comp_apply,indicator_of_notMem hx,
      smul_zero]
lemma ZW5 {ι:Type*} [Fintype ι] (i:A.centers) (τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j))
    {x:SM.Base}
    (hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base)):
    fderiv ℝ (A.zab i (∑ j,zdh τ (φ j) (Z j))) x=
      fderiv ℝ (zav.zew τ
        (fun j=>A.zab i (φ j)) (fun j=>A.zab i (Z j))) x:=by
  classical
  rw [A.ZW8]
  change fderiv ℝ (∑ j,A.zab i (zdh τ (φ j) (Z j))) x=
    fderiv ℝ (fun y=> ∑ j,zav.displacement τ (A.zab i (φ j))
      (A.zab i (Z j)) y) x
  have he:(∑ j,A.zab i (zdh τ (φ j) (Z j)))=
      fun y=> ∑ j,A.zab i (zdh τ (φ j) (Z j)) y:=by
    funext y
    exact Finset.sum_apply _ _ _
  have hloc (j:ι):DifferentiableAt ℝ (zav.displacement τ
      (A.zab i (φ j)) (A.zab i (Z j))) x:=
    ((zGe τ).comp ((A.zbl i (hφ j)).prodMk
      (A.zbl i (hZ j)))).differentiable (by simp) x
  rw [he,fderiv_fun_sum (fun j _=>
    (A.zbl i (zqY τ (hφ j) (hZ j))).differentiable (by simp) x),
    fderiv_fun_sum (fun j _=>hloc j)]
  apply Finset.sum_congr rfl
  intro j _
  exact A.ZiJ i τ (hφ j) (hZ j) hx
lemma ZW6 {ι:Type*} [Fintype ι] [DecidableEq ι] (i:A.centers) (τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j))
    {x:SM.Base}
    (hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base)):
    RM.za7 (A.zab i (∑ j,zdh τ (φ j) (Z j))) x=
      RM.zfC τ (fun j=>A.zab i (φ j))
        (fun j=>A.zab i (Z j)) x +
      RM.zgO τ (fun j=>A.zab i (φ j))
        (fun j=>A.zab i (Z j)) x:=by
  classical
  have hd:=A.ZW5 i τ φ Z hφ hZ hx
  have he:RM.za7 (A.zab i (∑ j,zdh τ (φ j) (Z j))) x=
      RM.za7 (zav.zew τ
        (fun j=>A.zab i (φ j)) (fun j=>A.zab i (Z j))) x:=by
    ext k
    simp only [RM.zmg,RM.zaq,SM.zaa,hd]
  rw [he]
  exact RM.zN6
    (fun j=>(A.zbl i (hφ j)).differentiable (by simp) x)
    (fun j=>(A.zbl i (hZ j)).differentiable (by simp) x) τ
end SmoothingAtlas
end SR.FS
end
section
open Set Complex
open scoped ContDiff BigOperators
namespace SR.zav
lemma Zqq {n:ℕ} (B:CVec n):
    conjugate (Complex.I • B)=(-Complex.I) • conjugate B:=by
  ext k
  simp [conjugate,Pi.smul_apply,smul_eq_mul]
lemma ZYf {n:ℕ} (θ:ℝ) (A B:CVec n):
    2 * zca A B=zcV θ A ⬝ᵥ zcV θ B +
      zcV θ (Complex.I • A) ⬝ᵥ zcV θ (Complex.I • B):=by
  have hc:(Complex.I • A) ⬝ᵥ conjugate (Complex.I • B)=A ⬝ᵥ conjugate B:=by
    rw [Zqq,smul_dotProduct,dotProduct_smul]
    simp [smul_eq_mul,← mul_assoc]
  have hd:(Complex.I • A) ⬝ᵥ (Complex.I • B)= -(A ⬝ᵥ B):=by
    rw [smul_dotProduct,dotProduct_smul]
    simp [smul_eq_mul,← mul_assoc]
  rw [zGf,zGf,hc,hd]
  simp only [zca,mul_neg,neg_re]
  ring
lemma zVD {n:ℕ} {φ:Base→ ℝ} {Z:Base→ CVec n}
    {p:Base} (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (c:ℂ) (v:Base):
    zdo τ φ (fun x=>c • Z x) v p=c • zdo τ φ Z v p:=by
  unfold zdo
  have hd:fderiv ℝ (fun x=>c • Z x) p=c • fderiv ℝ Z p:=
    (hZ.hasFDerivAt.const_smul c).fderiv
  rw [hd]
  simp only [smul_apply,smul_add,smul_smul]
  congr 1
  rw [mul_comm]
end SR.zav
namespace SR.RM
open zav zae
lemma Zcl {n:ℕ} {φ:SM.Base→ ℝ}
    {Z:SM.Base→ zav.CVec n} {p:SM.Base}
    (hφ:DifferentiableAt ℝ φ p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ):
    (2:ℝ) • zcz τ φ Z p=
      za7 (displacement τ φ Z) p +
      za7 (displacement τ φ (fun x=>Complex.I • Z x)) p:=by
  ext k
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,zcz,zmg,
    zaq,SM.zaa]
  have hi:DifferentiableAt ℝ (fun x=>Complex.I • Z x) p:=hZ.const_smul Complex.I
  rw [zwo hφ hZ,zwo hφ hZ,
    zwo hφ hi,
    zwo hφ hi,
    zVD hZ,zVD hZ]
  exact ZYf _ _ _
end SR.RM
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xlc:NormedAddCommGroup TF:=inferInstance
local instance Xld:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xla: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xlb: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xle (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xlf (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zXZ (τ:ℝ) (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ)
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ Z):
    zaA (sC.symm ∘ zdh τ φ Z)=
      A.zba (fun i x=>(A.zaY i x)^2 •
        RM.za7 (zav.displacement τ
          (A.zab i φ) (A.zab i Z)) x):=by
  have he (i:A.centers):
      sC ∘ A.zab i (sC.symm ∘ zdh τ φ Z)=
        A.zab i (zdh τ φ Z):=by
    have hr:A.zab i (sC.symm ∘ zdh τ φ Z)=
        sC.symm ∘ A.zab i (zdh τ φ Z):=
      A.ZiF i sC.symm.toContinuousLinearMap (zdh τ φ Z)
    rw [hr]
    funext x
    exact sC.apply_symm_apply _
  rw [← A.zsp
    (sC.symm.contDiff.contMDiff.comp (zqY τ hφ hZ))]
  simp_rw [he]
  congr 1
  funext i x
  by_cases hw:A.zaY i x=0
  · simp only [hw,zero_pow (by decide:2≠ 0),zero_smul]
  · have hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base):=
      (A.zer i).tsupport_subset (subset_tsupport (A.zaY i) hw)
    have hd:=A.ZiJ i τ hφ hZ hx
    congr 1
    ext k
    simp only [RM.zmg,RM.zaq,SM.zaa,hd]
lemma Zz9 (τ:ℝ) (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ)
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ Z):
    (2:ℝ) • A.zba (fun i x=>(A.zaY i x)^2 •
      RM.zcz τ (A.zab i φ) (A.zab i Z) x)=
      zaA (sC.symm ∘ zdh τ φ Z) +
      zaA (sC.symm ∘ zdh τ φ (fun p=>Complex.I • Z p)):=by
  have hIc:ContDiff ℝ ∞ (fun z:Fin 4→ ℂ=>Complex.I • z):=
    (contDiff_const (c:=Complex.I)).smul contDiff_id
  have hi:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (fun p=>Complex.I • Z p):=
    hIc.contMDiff.comp hZ
  rw [A.zXZ τ φ Z hφ hZ,A.zXZ τ φ _ hφ hi,
    ← A.zh9,← A.zx0]
  congr 1
  funext i x
  simp only [Pi.smul_apply,Pi.add_apply,A.ZiG]
  rw [smul_comm (2:ℝ) ((A.zaY i x)^2),
    RM.Zcl
      ((A.zbl i hφ).differentiable (by simp) x)
      ((A.zbl i hZ).differentiable (by simp) x),smul_add]
lemma zLu {ι:Type*} [Fintype ι] [DecidableEq ι] (τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j)):
    zaA (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j))=
      A.zba (fun i x=>(A.zaY i x)^2 •
        RM.zfC τ (fun j=>A.zab i (φ j))
          (fun j=>A.zab i (Z j)) x) +
      A.zba (fun i x=>(A.zaY i x)^2 •
        RM.zgO τ (fun j=>A.zab i (φ j))
          (fun j=>A.zab i (Z j)) x):=by
  classical
  let U:M→ RM.RVec 4:= ∑ j,zdh τ (φ j) (Z j)
  have hU:ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ U:=by
    have hh:=ContMDiff.sum (t:=Finset.univ) (fun j _=>zqY τ (hφ j) (hZ j))
    have heq:U=fun x=> ∑ i,zdh τ (φ i) (Z i) x:=by
      funext x
      simp only [U,Finset.sum_apply]
    rw [heq]
    exact hh
  have he (i:A.centers):
      sC ∘ A.zab i (sC.symm ∘ U)=A.zab i U:=by
    have hr:A.zab i (sC.symm ∘ U)=
        sC.symm ∘ A.zab i U:=
      A.ZiF i sC.symm.toContinuousLinearMap U
    rw [hr]
    funext x
    exact sC.apply_symm_apply _
  rw [← A.zsp (sC.symm.contDiff.contMDiff.comp hU)]
  simp_rw [he]
  rw [← A.zh9]
  congr 1
  funext i x
  by_cases hw:A.zaY i x=0
  · simp only [hw,zero_pow (by decide:2≠ 0),zero_smul,Pi.add_apply,zero_add]
  · have hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base):=
      (A.zer i).tsupport_subset (subset_tsupport (A.zaY i) hw)
    rw [A.ZW6 i τ φ Z hφ hZ hx,smul_add]
    rfl
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation
local instance XBL:NormedAddCommGroup TF:=inferInstance
local instance XBM:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBJ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XBK: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XBN (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XBO (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zeh (i:A.centers) (f:SM.Base→ RM.RVec 4)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (sC.symm ∘ restore (i:M) (A.outer i) (f ∘ pI))=
      A.zaL A.zap i (fun y=>
        zaU (RM.za7 f (pI y))):=by
  have hrest:=A.zOA i (sC.symm ∘ f)
    (sC.symm.contDiff.comp hf)
    ((tsupport_comp_subset (g:=sC.symm) (map_zero _) f).trans hsp)
  have he:restore (i:M) (A.outer i) ((sC.symm ∘ f) ∘ pI)=
      sC.symm ∘ restore (i:M) (A.outer i) (f ∘ pI):=by
    funext p
    by_cases hp:p∈ (chart (i:M)).source <;>
      simp [restore,hp,Function.comp_apply,map_smul]
  have hcoord:sC ∘ (sC.symm ∘ f)=f:=by
    funext x
    exact sC.apply_symm_apply _
  rw [he,hcoord] at hrest
  exact hrest
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation
local instance XCX:NormedAddCommGroup TF:=inferInstance
local instance XCY:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XCW: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XCZ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XC0 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zOB (i:A.centers) (τ:ℝ)
    (φ:SM.Base→ ℝ) (Z:SM.Base→ Fin 4→ ℂ)
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z)
    (hs:tsupport Z ⊆ (zad (A.zan i):Set SM.Base)):
    let Φ:=restore (i:M) (A.outer i) (φ ∘ pI)
    let W:=restore (i:M) (A.outer i) (Z ∘ pI)
    A.zba (fun j x=>(A.zaY j x)^2 •
      RM.zcz τ (A.zab j Φ) (A.zab j W) x)=
    A.zaL A.zap i (fun y=>
      zaU (RM.zcz τ φ Z (pI y))):=by
  dsimp only
  let Φ:=restore (i:M) (A.outer i) (φ ∘ pI)
  let W:=restore (i:M) (A.outer i) (Z ∘ pI)
  let ZI:=fun x=>Complex.I • Z x
  have hΦ:ContMDiff pM 𝓘(ℝ) ∞ Φ:=ze2 (i:M)
    (A.outer_smooth i) (A.outer_support i) (hφ.comp pI.contDiff)
  have hW:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ W:=ze2 (i:M)
    (A.outer_smooth i) (A.outer_support i) (hZ.comp pI.contDiff)
  have hZI:ContDiff ℝ ∞ ZI:=(contDiff_const (c:=Complex.I)).smul hZ
  have hsI:tsupport ZI ⊆ (zad (A.zan i):Set SM.Base):=
    (tsupport_smul_subset_right (fun _=>Complex.I) Z).trans hs
  have hWI:(fun p=>Complex.I • W p)=
      restore (i:M) (A.outer i) (ZI ∘ pI):=by
    funext p
    by_cases hp:p∈ (chart (i:M)).source
    · simp only [W,ZI,restore,indicator_of_mem hp,Function.comp_apply]
      exact smul_comm _ _ _
    · simp only [W,restore,indicator_of_notMem hp,smul_zero]
  have hdisp:=contDiffOn_univ.mp (RM.zjq hφ.contDiffOn hZ.contDiffOn τ)
  have hdispI:=contDiffOn_univ.mp (RM.zjq hφ.contDiffOn hZI.contDiffOn τ)
  have hsdisp:tsupport (zav.displacement τ φ Z) ⊆
      (zad (A.zan i):Set SM.Base):=
    (zGZ τ φ Z).trans hs
  have hsdispI:tsupport (zav.displacement τ φ ZI) ⊆
      (zad (A.zan i):Set SM.Base):=
    (zGZ τ φ ZI).trans hsI
  have he:=A.Zz9 τ Φ W hΦ hW
  rw [hWI,← A.zxC i τ φ Z hs,← A.zxC i τ φ ZI hsI,
    A.Zeh i _ hdisp hsdisp,A.Zeh i _ hdispI hsdispI] at he
  have hc:
      (fun y=>zaU (RM.za7 (zav.displacement τ φ Z)
        (pI y))) +
      (fun y=>zaU (RM.za7 (zav.displacement τ φ ZI)
        (pI y)))=
      (2:ℝ) • (fun y=>zaU (RM.zcz τ φ Z (pI y))):=by
    funext y
    change zaU _ + zaU _=(2:ℝ) • zaU _
    rw [← map_add,← RM.Zcl
      (hφ.differentiable (by simp) _) (hZ.differentiable (by simp) _) τ,map_smul]
  rw [← A.zvJ,hc,A.zCM] at he
  funext p
  ext v w
  have hv:=congrArg (fun T=>T p v w) he
  change (2:ℝ) * _=2 * _ at hv
  exact mul_left_cancel₀ (by norm_num:(2:ℝ)≠ 0) hv
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP
local instance XGt:NormedAddCommGroup TF:=inferInstance
local instance XGu:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XGr: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XGs: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XGv (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XGw (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def ZUz:(A.centers→ SM.Base→ zae.Tensor)→ₗ[ℝ]
    ((p:M)→ CT p) where
  toFun:=A.zba
  map_add':=A.zh9
  map_smul':=A.zx0
omit [CompactSpace M] in
lemma zPQ {ι:Type*} [Fintype ι]
    (f:ι→ A.centers→ SM.Base→ zae.Tensor):
    A.zba (∑ j,f j)= ∑ j,A.zba (f j):=
  map_sum A.ZUz f Finset.univ
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xk6:NormedAddCommGroup TF:=inferInstance
local instance Xk7:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xk4: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xk5: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xk8 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xk9 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
  {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
  {τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
  {reference:A.centers→ SM.Base→ Tensor}
lemma Zk6
    (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zba (fun k x=>(A.zaY k x)^2 •
      RM.zfC τ
        (fun a:A.centers × Fin 3=>A.zab k (A.zdX d a.1 a.2))
        (fun a:A.centers × Fin 3=>A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x)=
      A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)):=by
  classical
  let Z₀:=fun (a:A.centers × Fin 3)=>RM.zcz τ
    (zaB ((d a.1).phase a.2))
    (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)))
  let T:=fun (a:A.centers × Fin 3) (k:A.centers) (x:SM.Base)=>
    (A.zaY k x)^2 • RM.zcz τ
      (A.zab k (A.zdX d a.1 a.2))
      (A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x
  have ht (a:A.centers × Fin 3):A.zba (T a)=
      A.zaL A.zap a.1 (fun y=>zaU (Z₀ a (pI y))):=by
    have hs:=(zwb
      ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u))).trans (hK a.1 a.2)
    have hh:=A.zOB a.1 τ (zaB ((d a.1).phase a.2))
      (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)))
      (((d a.1).solver a.2).smoothPhase.comp pI.symm.contDiff)
      ((((d a.1).data a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff.comp
        pI.symm.contDiff) hs
    simpa only [T,Z₀,zdX,zf6,zaB,zcM,
      Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using hh
  have he:(fun k x=>(A.zaY k x)^2 •
      RM.zfC τ
        (fun a:A.centers × Fin 3=>A.zab k (A.zdX d a.1 a.2))
        (fun a:A.centers × Fin 3=>A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x)=
      ∑ a:A.centers × Fin 3,T a:=by
    funext k x
    simp only [T,RM.zfC,Finset.smul_sum,Finset.sum_apply]
  rw [he,A.zPQ]
  simp_rw [ht]
  rw [Fintype.sum_prod_type]
  funext p
  simp only [zba,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zcs.ZdK,RM.zfC,Z₀,
    zaL,map_sum,Finset.smul_sum]
public def zH6
    (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ∀ x:M,CT x:=by
  classical
  exact A.zba (fun k x=>(A.zaY k x)^2 •
    RM.zgO τ
      (fun a:A.centers × Fin 3=>A.zab k (A.zdX d a.1 a.2))
      (fun a:A.centers × Fin 3=>A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x)
lemma Zk4
    (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    zaA (sC.symm ∘ A.zid d hρ δ q u)=
      A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) +
        A.zH6 d hρ δ q u:=by
  classical
  have hh:=A.zLu τ
    (fun a:A.centers × Fin 3=>A.zdX d a.1 a.2)
    (fun a:A.centers × Fin 3=>A.zf6 d hρ δ q u a.1 a.2)
    (fun a=>A.zEm d a.1 a.2)
    (fun a=>A.zzJ d hρ δ q u a.1 a.2)
  have he:(∑ a:A.centers × Fin 3,
      zdh τ (A.zdX d a.1 a.2) (A.zf6 d hρ δ q u a.1 a.2))=
      A.zid d hρ δ q u:=by
    rw [Fintype.sum_prod_type]
    exact (A.zRt d hρ δ q u hK).symm
  rw [he,A.Zk6 d hρ δ q u hK] at hh
  exact hh
lemma Zln
    (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zlL d hρ δ q u=A.zH6 d hρ δ q u:=by
  exact add_left_cancel ((A.zIb d hρ δ q u hK).symm.trans
    (A.Zk4 d hρ δ q u hK))
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xbx:NormedAddCommGroup TF:=inferInstance
local instance Xby:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xbv: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xbw: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xbz (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XbA (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
public def zc8 (φ:ι→ M→ ℝ) (k:A.centers) (l:RM.zb4 ι):
    JP.Base→ ℝ:=
  RM.zgv (fun a=>A.zab k (φ a)) l ∘ pI
omit [Fintype ι] [DecidableEq ι] in
lemma zLr (φ:ι→ M→ ℝ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (k:A.centers) (l:RM.zb4 ι):
    ContDiff ℝ ∞ (A.zc8 φ k l):=
  (RM.zNW (fun a=>A.zbl k (hφ a)) l).comp
    pI.contDiff
public def zn0 (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (k:A.centers) (l:RM.zb4 ι):
    zah (F:=zbg) (zad (A.zan k)) where
  toFun:=fun x=>(A.zaY k x)^2 • RM.zeD τ
    (fun a=>A.zab k (φ a)) (fun a=>A.zab k (Z a)) l x
  contDiff':=((A.zjy k).pow 2).smul
    (RM.zqH (fun a=>A.zbl k (hφ a))
      (fun a=>A.zbl k (hZ a)) τ l)
  zero_on_compl':=by
    intro x hx
    have hw:=(A.zer k).zero_on_compl hx
    change A.zaY k x=0 at hw
    simp only [hw,zero_pow (by decide:2≠ 0),zero_smul,Pi.zero_apply]
lemma zEp (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a)):
    A.zba (fun k x=>(A.zaY k x)^2 • RM.zgO τ
      (fun a=>A.zab k (φ a)) (fun a=>A.zab k (Z a)) x)=
    A.zba (fun k x=> ∑ l:RM.zb4 ι,
      zav.displacement τ (zaB (A.zc8 φ k l))
        (A.zn0 τ φ Z hφ hZ k l) x):=by
  congr 1
  funext k x
  rw [RM.zAo]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change (A.zaY k x)^2 • zav.zcV
    (RM.zgv (fun a=>A.zab k (φ a)) l x / τ)
    (RM.zeD τ (fun a=>A.zab k (φ a))
      (fun a=>A.zab k (Z a)) l x)=_
  simp only [zav.displacement,zaB,zc8,
    Function.comp_apply,LinearIsometryEquiv.apply_symm_apply,zn0]
  exact (Zd2 _ _ _).symm
lemma Xlu
    {n:A.centers→ ℕ}
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression):
    ∃ Dv Dt:ℕ→ ℝ,(∀ m,0≤ Dv m)∧(∀ m,0≤ Dt m)∧
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
        (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
        (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
        (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
        {τ:ℝ} {s:ℝ≥0}
        (c: ∀ k l,zau (P k) 0 (A.zaj k F)
          (A.za3 k hF) (A.zc8 φ k l)
          (A.zan k) τ s),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ ∀ q:ℕ,
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (Dv m * ∑ k:A.centers,∑ l,(c k l).size (A.zn0 τ φ Z hφ hZ k l) q m) W)∧
        (∀ m,A.TW τ m
          (Dt m * ∑ k:A.centers,∑ l,(c k l).residual (A.zn0 τ φ Z hφ hZ k l) q m)
          (zbN F (sC.symm ∘ W) +
            A.zba (fun k x=>(A.zaY k x)^2 •
              RM.zgO τ (fun a=>A.zab k (φ a))
                (fun a=>A.zab k (Z a)) x))):=by
  classical
  obtain ⟨Dv,Dt,hDv,hDt,h⟩:=A.Zk1
    (ι:=fun _=>RM.zb4 ι) P
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro F hF φ Z hφ hZ τ s c hτ hs hτs hs1 q
  obtain ⟨W,hW,hsize,hres⟩:=h F hF (A.zc8 φ)
    (fun k _=>A.zan k) c hτ hs hτs hs1 (fun _ _=>Subset.rfl)
    (A.zn0 τ φ Z hφ hZ) q
  refine ⟨W,hW,hsize,?_⟩
  intro m
  rw [A.zEp τ φ Z hφ hZ]
  exact hres m
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.RM
open SM WE
lemma Zfl {n:ℕ} {ι:Type*} {U:Set Base}
    (hU:IsOpen U) {φ:ι→ Base→ ℝ} {Z:ι→ Field n}
    (hφ: ∀ i,ContDiffOn ℝ ∞ (φ i) U) (hZ: ∀ i,ContDiffOn ℝ ∞ (Z i) U)
    {s τ δ A P:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s)
    (hδ:0≤ δ) (hA:0≤ A) (hP:0≤ P) (m:ℕ)
    (hb: ∀ i,WB U s (m + 1) (A * (δ * τ)) (Z i))
    (hp: ∀ i v,‖v‖ ≤ 1→ WB U s m P (zaa v (φ i)))
    (l:zb4 ι):
    WB U s m (δ ^ 2 * ((n:ℝ) * 2 ^ m * ((1 + 2 ^ m * P) * A) ^ 2))
      (zeD τ φ Z l):=by
  have hh (i j:ι):=Zi7 hU hτ hs hτs
    (show 0≤ A * (δ * τ) by positivity) (show 0≤ A * (δ * τ) by positivity) hP
    (hφ i) (hφ j) (hZ i) (hZ j) (hb i) (hb j) (hp i) (hp j)
  have he:(n:ℝ) * (2 ^ m * ((1 + 2 ^ m * P) * (A * (δ * τ)) / τ) *
      ((1 + 2 ^ m * P) * (A * (δ * τ)) / τ))=
      δ ^ 2 * ((n:ℝ) * 2 ^ m * ((1 + 2 ^ m * P) * A) ^ 2):=by
    field_simp [hτ.ne']
  rcases l with i | ⟨i,j,b⟩
  · change WB U s m _ (zm8 τ (φ i) (φ i) (Z i) (Z i))
    simpa only [he] using (hh i i).1
  · cases b
    · simpa only [zeD,Bool.false_eq_true,↓reduceIte,he] using (hh i j).1
    · simpa only [zeD,↓reduceIte,he] using (hh i j).2
end SR.RM
end
section
open Set
open scoped ContDiff NNReal
namespace SR.JP
open WE
lemma zVu {K:TopologicalSpace.Compacts SM.Base}
    (χ:zah (F:=ℝ) K) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ s:ℝ,0 < s→ s≤ 1→
      SR.WE.WB univ s m D (fun x=>((χ x * χ x:ℝ):ℂ)):=by
  let C:=zal K 1 m χ
  have hC:0≤ C:=apply_nonneg _ _
  refine ⟨2^m*C*C,by positivity,?_⟩
  intro s hs hs1
  have hb:SR.WE.WB univ s m C χ:=
    (zdl 1 m χ).zdg hs.le hs1
  have hχc:ContDiffOn ℝ ∞ (fun x=>(χ x:ℂ)) univ:=
    Complex.ofRealCLM.contDiff.comp_contDiffOn χ.contDiff.contDiffOn
  have hbc:=zav.ztk isOpen_univ.uniqueDiffOn hs.le hC χ.contDiff.contDiffOn hb
  have hm:SR.WE.WB univ s m (2^m*C*C) (fun x=>(χ x:ℂ)*(χ x:ℂ)):=
    WB.mul isOpen_univ.uniqueDiffOn hs.le hC hC hχc hχc hbc hbc
  simpa only [Complex.ofReal_mul] using hm
lemma ZtX {ι:Type*} {K:TopologicalSpace.Compacts SM.Base}
    (χ:zah (F:=ℝ) K) (m:ℕ) (A P:ℝ):
    ∃ B:ℝ,0≤ B∧ ∀ (τ s δ:ℝ)
      (φ:ι→ SM.Base→ ℝ) (Z:ι→ SM.Field 4),
      (∀ a,ContDiff ℝ ∞ (φ a))→ (∀ a,ContDiff ℝ ∞ (Z a))→
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ δ→ 0≤ A→ 0≤ P→
      (∀ a,SR.WE.WB univ s (m+1) (A*(δ*τ)) (Z a))→
      (∀ a v,‖v‖ ≤ 1→ SR.WE.WB univ s m P (SM.zaa v (φ a)))→
      ∀ l:RM.zb4 ι,
      SR.WE.WB univ s m (B*δ^2)
        (fun x=>(χ x)^2 • RM.zeD τ φ Z l x):=by
  obtain ⟨D,hD,hd⟩:=zVu χ m
  let C:=4 * 2^m * ((1+2^m*P)*A)^2
  refine ⟨2^m*D*C,by dsimp [C]; positivity,?_⟩
  intro τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hb hp l
  have hquad:SR.WE.WB univ s m (δ^2*C) (RM.zeD τ φ Z l):=
    RM.Zfl isOpen_univ (fun a=>(hφ a).contDiffOn)
      (fun a=>(hZ a).contDiffOn) hτ hs hτs hδ hA hP m hb hp l
  have hcs:ContDiffOn ℝ ∞ (fun x=>((χ x * χ x:ℝ):ℂ)) univ:=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (χ.contDiff.contDiffOn.mul χ.contDiff.contDiffOn)
  have hqs:ContDiffOn ℝ ∞ (RM.zeD τ φ Z l) univ:=
    (RM.zqH hφ hZ τ l).contDiffOn
  have hout:SR.WE.WB univ s m (2^m*D*(δ^2*C))
      (fun x=>((χ x * χ x:ℝ):ℂ) • RM.zeD τ φ Z l x):=
    SM.zvx isOpen_univ.uniqueDiffOn hs hD
      (by dsimp [C]; positivity) hcs hqs (hd s hs hs1) hquad
  have he:(fun x=>(χ x)^2 • RM.zeD τ φ Z l x)=
      (fun x=>((χ x * χ x:ℝ):ℂ) • RM.zeD τ φ Z l x):=by
    funext x j
    rw [Pi.smul_apply,Pi.smul_apply,pow_two]
    rfl
  rw [he]
  convert hout using 1
  ring
end SR.JP
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xbr:NormedAddCommGroup TF:=inferInstance
local instance Xbs:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xbp: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xbq: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xbt (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xbu (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma zLs (k:A.centers) (m:ℕ) (A₀ P₀:ℝ):
    ∃ B:ℝ,0≤ B∧ ∀ (τ s δ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
      (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
      (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a)),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ δ→ 0≤ A₀→ 0≤ P₀→
      (∀ a,WE.WB univ s (m+1) (A₀*(δ*τ)) (A.zab k (Z a)))→
      (∀ a v,‖v‖ ≤ 1→ WE.WB univ s m P₀
        (SM.zaa v (A.zab k (φ a))))→
      ∀ l:RM.zb4 ι,WE.WB univ s m (B*δ^2)
        (A.zn0 τ φ Z hφ hZ k l):=by
  obtain ⟨B,hB,hb⟩:=ZtX (ι:=ι) (A.zer k) m A₀ P₀
  refine ⟨B,hB,?_⟩
  intro τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hz hp l
  exact hb τ s δ (fun a=>A.zab k (φ a)) (fun a=>A.zab k (Z a))
    (fun a=>A.zbl k (hφ a)) (fun a=>A.zbl k (hZ a))
    hτ hs hτs hs1 hδ hA hP hz hp l
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation
lemma zs8 {X Y V:Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero V]
    (f:X→ V) (g:Y→ X) (hg:Continuous g):tsupport (f ∘ g) ⊆ g ⁻¹' tsupport f:=by
  apply closure_minimal _ ((isClosed_tsupport f).preimage hg)
  intro y hy
  exact subset_tsupport f hy
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zvq (k:A.centers) (F:M→ V)
    {x:SM.Base} (hx:x∈ (zad (A.zan k):Set SM.Base))
    (hF:x∈ tsupport (A.zab k F)):
    (chart (k:M)).symm (pI.symm x)∈ tsupport F:=by
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hx
  have hr:=zs8 (A.zay k F) pI.symm
    pI.symm.continuous hF
  change pI.symm (pI (chart (k:M) p))∈
    tsupport (localize (k:M) (A.outer k) F) at hr
  rw [LinearIsometryEquiv.symm_apply_apply] at hr
  obtain ⟨q,⟨hq,hqF⟩,he⟩:=zsi (k:M) (A.outer_support k) F hr
  have hqp:q=p:=(chart (k:M)).injOn (A.outer_support k hq) (A.weight_support k hp) he
  subst q
  simpa only [LinearIsometryEquiv.symm_apply_apply,(chart (k:M)).left_inv (A.weight_support k hp)]
    using hqF
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xuw:NormedAddCommGroup TF:=inferInstance
local instance Xux:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xuu: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xuv: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xuy (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xuz (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public def zr6 {ι:Type*} (S:ι→ Set M):RM.zb4 ι→ Set M
  | .inl a=>S a
  | .inr ⟨a,b,_⟩=>S a ∩ S b
omit [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] in
lemma ZzV {ι:Type*} (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)):
    ∀ l:RM.zb4 ι,IsClosed (zr6 S l):=by
  intro l
  rcases l with a | ⟨a,b,c⟩
  · exact hS a
  · exact (hS a).inter (hS b)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
public def zcT (S:ι→ Set M) (hS: ∀ a,IsClosed (S a))
    (k:A.centers) (l:RM.zb4 ι):TopologicalSpace.Compacts JP.Base:=
  ⟨(chart (k:M)) '' (tsupport (A.weight k) ∩ zr6 S l),
    ((isClosed_tsupport _).inter (ZzV S hS l)).isCompact.image_of_continuousOn
      ((chart (k:M)).continuousOn.mono (fun _ h=>A.weight_support k h.1))⟩
omit [Fintype ι] [DecidableEq ι] in
lemma zph (S:ι→ Set M) (hS: ∀ a,IsClosed (S a))
    (k:A.centers) (l:RM.zb4 ι):
    (A.zcT S hS k l:Set JP.Base) ⊆ A.zan k:=by
  rintro x ⟨p,hp,rfl⟩
  exact ⟨p,hp.1,rfl⟩
omit [Fintype ι] [DecidableEq ι] in
lemma ZzW (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
    (k:A.centers) (l:RM.zb4 ι):
    tsupport (A.zn0 τ φ Z hφ hZ k l) ⊆
      (zad (A.zcT S hS k l):Set SM.Base):=by
  intro x hx
  let Q:=RM.zeD τ (fun a=>A.zab k (φ a))
    (fun a=>A.zab k (Z a)) l
  have hw:x∈ tsupport (fun y=>(A.zaY k y)^2):=
    tsupport_smul_subset_left (fun y=>(A.zaY k y)^2) Q hx
  have hw':x∈ tsupport (A.zaY k):=by
    have hs:tsupport (fun y=>(A.zaY k y)^2) ⊆ tsupport (A.zaY k):=by
      simpa only [pow_two] using (tsupport_mul_subset_left (f:=A.zaY k) (g:=A.zaY k))
    exact hs hw
  have hkx:x∈ (zad (A.zan k):Set SM.Base):=
    (A.zer k).tsupport_subset hw'
  have hq:x∈ tsupport Q:=tsupport_smul_subset_right (fun y=>(A.zaY k y)^2) Q hx
  have hqq:=RM.zF3 τ (fun a=>A.zab k (φ a))
    (fun a=>A.zab k (Z a)) (fun _=>Subset.rfl) l hq
  have hpx:(chart (k:M)).symm (pI.symm x)∈ zr6 S l:=by
    rcases l with a | ⟨a,b,c⟩
    · exact hSZ a (A.zvq k (Z a) hkx hqq)
    · exact ⟨hSZ a (A.zvq k (Z a) hkx hqq.1),
        hSZ b (A.zvq k (Z b) hkx hqq.2)⟩
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hkx
  have hpS:p∈ zr6 S l:=by
    simpa only [LinearIsometryEquiv.symm_apply_apply,(chart (k:M)).left_inv (A.weight_support k hp)] using hpx
  exact ⟨chart (k:M) p,⟨p,⟨hp,hpS⟩,rfl⟩,rfl⟩
public def zo0 (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
    (k:A.centers) (l:RM.zb4 ι):
    zah (F:=zbg) (zad (A.zcT S hS k l)):=
  ContDiffMapSupportedIn.of_support_subset (A.zn0 τ φ Z hφ hZ k l).contDiff
    (subset_closure.trans (A.ZzW τ φ Z hφ hZ S hS hSZ k l))
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance XE2:NormedAddCommGroup TF:=inferInstance
local instance XE3:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XE0: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XE1: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XE4 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XE5 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) {ι:Type*}
lemma Xlv (k:A.centers) (m:ℕ) (A₀ P₀:ℝ):
    ∃ B:ℝ,0≤ B∧ ∀ (τ δ:ℝ) (s:ℝ≥0)
      (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
      (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
      (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
      (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ δ→ 0≤ A₀→ 0≤ P₀→
      (∀ a,WE.WB univ s (m+1) (A₀*(δ*τ)) (A.zab k (Z a)))→
      (∀ a v,‖v‖ ≤ 1→ WE.WB univ s m P₀
        (SM.zaa v (A.zab k (φ a))))→
      ∀ (l:RM.zb4 ι) {n:ℕ} {P:Fin 3→ Fin n→ JP.Expression}
        {G:JP.Base→ JP.Space} {hG:ContDiff ℝ ∞ G}
        (c:zau P 0 G hG (A.zc8 φ k l)
          (A.zcT S hS k l) τ s)
        (I:ℕ→ ℝ),(∀ j,1≤ I j)→
      (∀ a j,1≤ j→ j≤ a→ ∀ x∈ c.e.target,
        ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I a)→
      c.norm (A.zo0 τ φ Z hφ hZ S hS hSZ k l) m≤
        δ^2 * (zd6 m (I m) (I (m+1)) * B):=by
  obtain ⟨B,hB,hb⟩:=A.zLs (ι:=ι) k m A₀ P₀
  refine ⟨B,hB,?_⟩
  intro τ δ s φ Z hφ hZ S hS hSZ hτ hs hτs hs1 hδ hA hP hz hp l n P G hG c I hI hi
  have ht:WE.WB univ s m (B*δ^2)
      (A.zo0 τ φ Z hφ hZ S hS hSZ k l):=
    hb τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hz hp l
  have hh:=c.zAp hs hs1 I hI hi m
    (mul_nonneg hB (sq_nonneg δ)) _ ht
  calc
    _≤ zd6 m (I m) (I (m+1)) * (B*δ^2):=hh
    _=_:=by ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xpr:NormedAddCommGroup TF:=inferInstance
local instance Xps:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xpp: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xpq: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xpt (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xpu (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma zYW
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:ι→ M→ ℝ) (hφ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (φ i))
    (S:ι→ Set M) (hS: ∀ i,IsClosed (S i))
    (hImm: ∀ k l x,x∈ (zad (A.zcT S hS k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad (A.zcT S hS k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 φ k l)) x))
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (P a:ℕ→ ℝ),
      (∀ m,0≤ P m)→ (∀ m,0≤ a m)→ ∀ q:ℕ,
    ∃ Cv Ct:ℕ→ ℝ,(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ B:ℝ,
        0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      ∀ (τ δ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ δ→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (Z:ι→ M→ Fin 4→ ℂ) (_hZ: ∀ i,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z i)),
        (∀ i,tsupport (Z i) ⊆ S i)→
        (∀ k i m,WE.WB univ s (m+1) (a m*(δ*τ)) (A.zab k (Z i)))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2*Cv m) W)∧
        (∀ m,A.TW τ m (δ^2*(τ/s)^(q+1)*Ct m)
          (zbN G (sC.symm ∘ W) +
            A.zba (fun k x=>(A.zaY k x)^2 •
              RM.zgO τ (fun i=>A.zab k (φ i))
                (fun i=>A.zab k (Z i)) x))):=by
  classical
  choose R hR hr using fun m=>A.Zcz φ hφ m
  obtain ⟨ρ,hρ,hall⟩:=A.zRu F hF
    (A.zc8 φ) (A.zLr φ hφ)
    (A.zcT S hS)
    (fun k l=>Set.image_mono (A.zph S hS k l))
    hImm hgood
  refine ⟨ρ,hρ,?_⟩
  intro P a hP ha q
  choose T hT ht using fun k m=>A.zLs (ι:=ι) k m (a m) (R m)
  obtain ⟨C,D,hC,hD,hcancel⟩:=hall P hP q
  let N:=zau.za0 (P:=za8) q
  let Cv:=fun m=> ∑ k:A.centers,∑ l,C k l m*T k (N m)
  let Ct:=fun m=> ∑ k:A.centers,∑ l,D k l m*T k (N m)
  have hCv (m):0≤ Cv m:=Finset.sum_nonneg fun k _=>
    Finset.sum_nonneg fun l _=>mul_nonneg (hC k l m) (hT k (N m))
  have hCt (m):0≤ Ct m:=Finset.sum_nonneg fun k _=>
    Finset.sum_nonneg fun l _=>mul_nonneg (hD k l m) (hT k (N m))
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ δ s hτ hs hτs hs1 hδ hp Z hZ hSZ hz
  let target:=A.zo0 τ φ Z hφ hZ S hS hSZ
  have htarget (k l m):zal
      (zad (A.zcT S hS k l)) s m (target k l)≤ T k m*δ^2:=by
    apply zdL hs (mul_nonneg (hT k m) (sq_nonneg δ))
    exact ht k m τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ (ha m) (hR m)
      (fun i=>hz k i m) (fun i v hv=>hr m k i s hs.le hs1 v hv) l
  obtain ⟨W,hW,hsize,hres⟩:=hcancel G hG B hB hBρ hb τ s hτ hs hτs hs1 hp target
  have hsum (E:(k:A.centers)→ RM.zb4 ι→ ℝ)
      (hE: ∀ k l,0≤ E k l) (m:ℕ):
      (∑ k:A.centers,∑ l,E k l*zal
        (zad (A.zcT S hS k l)) s m (target k l))≤
      δ^2*∑ k:A.centers,∑ l,E k l*T k m:=by
    calc
      _≤ ∑ k:A.centers,∑ l,E k l*(T k m*δ^2):=
        Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun l _=>
          mul_le_mul_of_nonneg_left (htarget k l m) (hE k l)
      _=_:=by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    exact (hsize m k).mono_const (hsum (fun k l=>C k l m) (fun k l=>hC k l m) (N m))
  · intro m k
    have hh:=(hres m k).mono_const
      (mul_le_mul_of_nonneg_left (hsum (fun k l=>D k l m) (fun k l=>hD k l m) (N m))
        (pow_nonneg (div_nonneg hτ.le hs.le) _))
    have he:(τ/s)^(q+1)*(δ^2*Ct m)=δ^2*(τ/s)^(q+1)*Ct m:=by ring
    rw [he] at hh
    rw [A.zEp τ φ Z hφ hZ]
    exact hh
lemma XpM
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:ι→ M→ ℝ) (hφ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (φ i))
    (S:ι→ Set M) (hS: ∀ i,IsClosed (S i))
    (hImm: ∀ k l x,x∈ (zad (A.zcT S hS k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad (A.zcT S hS k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 φ k l)) x))
    (P a:ℕ→ ℝ) (hP: ∀ m,0≤ P m) (ha: ∀ m,0≤ a m) (q:ℕ):
    ∃ (ρ:ℝ) (Cv Ct:ℕ→ ℝ),0 < ρ∧(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ B:ℝ,
        0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      ∀ (τ δ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ δ→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (Z:ι→ M→ Fin 4→ ℂ) (_hZ: ∀ i,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z i)),
        (∀ i,tsupport (Z i) ⊆ S i)→
        (∀ k i m,WE.WB univ s (m+1) (a m*(δ*τ)) (A.zab k (Z i)))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2*Cv m) W)∧
        (∀ m,A.TW τ m (δ^2*(τ/s)^(q+1)*Ct m)
          (zbN G (sC.symm ∘ W) +
            A.zba (fun k x=>(A.zaY k x)^2 •
              RM.zgO τ (fun i=>A.zab k (φ i))
                (fun i=>A.zab k (Z i)) x))):=by
  obtain ⟨ρ,hρ,hall⟩:=A.zYW F hF φ hφ S hS hImm hgood
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩:=hall P a hP ha q
  exact ⟨ρ,Cv,Ct,hρ,hCv,hCt,hcancel⟩
end SmoothingAtlas
end SR.FS
end
end OAI
end


section
open OAI.SR OAI.SR.FS
open scoped Topology
open Filter
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (I₂ I₄)
namespace OMA.R_mo_78026_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    ∀ (p:M) (w:M → ℝ), ContMDiff I₂ 𝓘(ℝ) ∞ w → ∀ a b : ℝ,
     zbU p a ⊆ (ccV p).target → b^2 < a^2 →
     ContMDiff I₂ 𝓘(ℝ) ∞ (zd5 p w a b)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    (∀ (p:M) (w:M → ℝ), ContMDiff I₂ 𝓘(ℝ) ∞ w → ∀ a b : ℝ,
     zbU p a ⊆ (ccV p).target → b^2 < a^2 →
     ContMDiff I₂ 𝓘(ℝ) ∞ (zd5 p w a b)) →
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2_H2_R1.H2 :=
  fun hp h M _ _ _ _ _ _ g A  => h M g A  (hp M g A)

end OMA.R_mo_78026_R2_H2_R1_H2_R1
end
