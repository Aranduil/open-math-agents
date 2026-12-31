import OMAReductions.R_mo_78026_R3_H3_R1_H3_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
open SR.WE
section Quantitative
variable {n:ℕ}
lemma zy4 (τ:ℝ) {G Z:Field n} {U:Set Base} (h:zbD G U)
    {f:Tensor} (hZ:ContDiffOn ℝ ∞ Z U) (hf:ContDiffOn ℝ ∞ f U):
    ContDiffOn ℝ ∞ (residual τ G f Z) U:=by
  intro p hp
  exact (ztE τ (h.zix hp)
    ((hZ p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))).contDiffWithinAt
public def zhh (n m:ℕ) (K:ℝ):ℕ→ ℝ
  | 0=>zgE n m K
  | q + 1=>zhh n m K q +
      zb7 n m K * zck n (m + 1 + q) K ^ (q + 1)
lemma znY (n m q:ℕ) {K:ℝ} (hK:0≤ K):
    0≤ zhh n m K q:=by
  induction q with
  | zero=>exact znx _ _ hK
  | succ q ih=>exact add_nonneg ih (mul_nonneg (zh2 _ _ hK)
      (pow_nonneg (zf7 _ _ hK) _))
lemma Zi5 {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hVsm:ContDiffOn ℝ ∞ V U)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0) (q m:ℕ)
    (hc:zbX G U s (m + q + 1) K)
    (hbV:WB U s (m + q + 1) C V):
    WB U s m (zhh n m K q * (τ / s) * C)
      (fun p=>zbR τ G V (fun _=>0) q p - V p):=by
  induction q with
  | zero=>
    simpa only [Nat.add_zero,zhh,zbR] using
      ZiY hτ h hs hs1 hK hC hc hVsm hbV
  | succ q ih=>
    have hi:=ih (hc.zaH (by omega)) (hbV.zaH (by omega))
    have hm:m + 1 + q + 1=m + (q + 1) + 1:=by omega
    have hce:zbX G U s (m + 1 + q + 1) K:=hm ▸ hc
    have hbe:WB U s (m + 1 + q + 1) C V:=hm ▸ hbV
    have hzero:WB U s (m + 1 + q + 1) C (fun _:Base=>(0:Fin 3→ ℂ)):=
      (zdF U s _).mono_const hC
    have hr:=zCc hτ hG h hs hs1 hK hC
      contDiffOn_const hVsm hX hY hV q (m + 1) hce.tozpB hzero hbe
    have hrsm:=zy4 τ h (zgZ τ h hVsm (f:=fun _=>0) contDiffOn_const q)
      (f:=fun _=>0) contDiffOn_const
    have hn:0≤ zck n (m + 1 + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C:=
      mul_nonneg (mul_nonneg (pow_nonneg (zf7 _ _ hK) _)
        (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC
    have hp:=zCa hτ h hs hτs hs1 hK hn
      (hc.zaH (by omega)) hrsm (V:=fun _=>0) contDiffOn_const hr
      ((zdF U s (m + 1)).mono_const hn)
    have hp':WB U s m
        (zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * (τ / s) * C)
        (zlH τ G (residual τ G (fun _=>0) (zbR τ G V (fun _=>0) q))):=by
      apply hp.mono_const
      have hpow:(τ / s) ^ (q + 1)≤ τ / s:=by
        simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hτ.le hs.le)
          ((div_le_one hs).2 hτs) (Nat.le_add_left 1 q)
      calc
        _=(zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * C) *
          (τ / s) ^ (q + 1):=by ring
        _≤ (zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * C) *
          (τ / s):=mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (mul_nonneg (zh2 _ _ hK)
              (pow_nonneg (zf7 _ _ hK) _)) hC)
        _=_:=by ring
    have hpSm:=zJz τ h (V:=fun _=>0) contDiffOn_const hrsm
    have hh:=hi.sub h.isOpen.uniqueDiffOn hs.le
      ((zgZ τ h hVsm (f:=fun _=>0) contDiffOn_const q).sub hVsm) hpSm hp'
    have he:zhh n m K q * (τ / s) * C +
        zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * (τ / s) * C=
        zhh n m K (q + 1) * (τ / s) * C:=by
      simp only [zhh]
      ring
    rw [he] at hh
    apply hh.congr
    intro p hp
    simp only [zbR,zlH]
    abel
end Quantitative
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
open SR.WE
lemma zX3 {n:ℕ} (τ:ℝ) (Z V:Field n) (v p:Base):
    zcv τ Z v p - (Complex.I / (τ:ℂ) * (v.1:ℂ)) • V p=
      zaa v Z p + (Complex.I / (τ:ℂ) * (v.1:ℂ)) • (Z p - V p):=by
  simp only [zcv,smul_sub]
  abel
lemma zQv {n:ℕ} {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hVsm:ContDiffOn ℝ ∞ V U)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0) (q m:ℕ)
    (hc:zbX G U s (m + q + 1) K)
    (hbV:WB U s (m + q + 1) C V):
    WB U s m ((1 + zhh n m K q) * C)
      (zbR τ G V (fun _=>0) q):=by
  have he:=Zi5 hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q m hc hbV
  have hz:=zgZ τ h hVsm (f:=fun _=>0) contDiffOn_const q
  have hv:=hbV.zaH (show m≤ m + q + 1 by omega)
  have ha:=hv.add h.isOpen.uniqueDiffOn hs.le hVsm (hz.sub hVsm) he
  have ha':WB U s m (C + zhh n m K q * (τ / s) * C)
      (zbR τ G V (fun _=>0) q):=ha.congr (fun _ _=>by dsimp only; abel)
  apply ha'.mono_const
  have hrat:τ / s≤ 1:=(div_le_one hs).2 hτs
  have hnon:=mul_nonneg (znY n m q hK) hC
  nlinarith [mul_le_mul_of_nonneg_left hrat hnon]
public def zkH (n m:ℕ) (K:ℝ) (q:ℕ):ℝ:=
  1 + zhh n (m + 1) K q + zhh n m K q
lemma zLy (n m q:ℕ) {K:ℝ} (hK:0≤ K):
    0 < zkH n m K q:=by
  have h1:=znY n (m + 1) q hK
  have h0:=znY n m q hK
  unfold zkH
  linarith
lemma zQs {n:ℕ} {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hVsm:ContDiffOn ℝ ∞ V U)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0) (q m:ℕ)
    (hc:zbX G U s (m + q + 2) K)
    (hbV:WB U s (m + q + 2) C V)
    (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m (zkH n m K q * (C / s))
      (fun p=>zcv τ (zbR τ G V (fun _=>0) q) v p -
        (Complex.I / (τ:ℂ) * (v.1:ℂ)) • V p):=by
  have hm:m + 1 + q + 1=m + q + 2:=by omega
  have hc':zbX G U s (m + 1 + q + 1) K:=hm.symm ▸ hc
  have hb':WB U s (m + 1 + q + 1) C V:=hm.symm ▸ hbV
  have hbZ:=zQv hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q (m + 1) hc' hb'
  have hZsm:=zgZ τ h hVsm (f:=fun _=>0) contDiffOn_const q
  have hd:=hbZ.directional h.isOpen hs hZsm v
  have hdn:0≤ (1 + zhh n (m + 1) K q) * C / s:=by
    exact div_nonneg (mul_nonneg (by linarith [znY n (m + 1) q hK]) hC) hs.le
  have hd':WB U s m ((1 + zhh n (m + 1) K q) * C / s)
      (zaa v (zbR τ G V (fun _=>0) q)):=by
    exact hd.mono_const (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hdn)
  have he:=Zi5 hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q m
    (hc.zaH (by omega)) (hbV.zaH (by omega))
  have hen:=mul_nonneg (mul_nonneg (znY n m q hK)
    (div_nonneg hτ.le hs.le)) hC
  have he':=he.zv1 h.isOpen.uniqueDiffOn hs hen (hZsm.sub hVsm)
    (Complex.I / (τ:ℂ) * (v.1:ℂ))
  have hnorm:‖Complex.I / (τ:ℂ) * (v.1:ℂ)‖ ≤ 1 / τ:=by
    rw [norm_mul,norm_div]
    simp only [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    exact mul_le_of_le_one_right (div_nonneg zero_le_one hτ.le)
      (by simpa only [Real.norm_eq_abs] using (norm_fst_le v).trans hv)
  have he'':WB U s m (zhh n m K q * C / s)
      (fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) •
        (zbR τ G V (fun _=>0) q p - V p)):=by
    apply he'.mono_const
    calc
      _≤ (1 / τ) * (zhh n m K q * (τ / s) * C):=
        mul_le_mul_of_nonneg_right hnorm hen
      _=_:=by field_simp [ne_of_gt hτ]
  have hsc:ContDiffOn ℝ ∞ (fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) •
      (zbR τ G V (fun _=>0) q p - V p)) U:=by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c:=Complex.I / (τ:ℂ) * (v.1:ℂ))).smul (hZsm.sub hVsm)
  have ha:=hd'.add h.isOpen.uniqueDiffOn hs.le (zeN h.isOpen hZsm v) hsc he''
  have heq:(1 + zhh n (m + 1) K q) * C / s + zhh n m K q * C / s=
      zkH n m K q * (C / s):=by unfold zkH; ring
  rw [heq] at ha
  exact ha.congr (fun p _=>zX3 τ _ V v p)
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
lemma ZXA {n:ℕ} {τ:ℝ} (hτ:0 < τ) {G V:Field n}
    (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hV:zgA G U V) (q m:ℕ)
    (hc:zbX G U s (m + q + 2) K)
    (hbV:WB U s (m + q + 2) C V) (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m ((1 + zkH n m K q) * (C / τ))
      (zcv τ (zbR τ G V (fun _=>0) q) v):=by
  have he:=zQs hτ hG h hs hτs hs1 hK hC
    hV.smooth hV.perpX hV.perpY hV.perpSecond q m hc hbV v hv
  have hl:=zvv hτ h.isOpen.uniqueDiffOn hs hC hV.smooth
    (hbV.zaH (show m≤ m + q + 2 by omega)) v hv
  have hE:=(zLy n m q hK).le
  have hZ:=zgZ τ h hV.smooth (f:=fun _=>0) contDiffOn_const q
  have hsZ:=ziG h.isOpen hZ τ v
  have hsL:=zjO τ hV.smooth v
  have ha:=he.add h.isOpen.uniqueDiffOn hs.le (hsZ.sub hsL) hsL hl
  have ha':=ha.congr (fun p _=>(sub_add_cancel _ _).symm)
  apply ha'.mono_const
  have hdiv:C / s≤ C / τ:=div_le_div_of_nonneg_left hC hτ hτs
  nlinarith [mul_le_mul_of_nonneg_left hdiv hE]
public def zhQ {n:ℕ} (τ:ℝ) (G V W:Field n) (q:ℕ) (v w:Base):Base→ ℝ:=
  fun p=>SR.zav.zca
      (zcv τ (zbR τ G V (fun _=>0) q) v p)
      (zcv τ (zbR τ G W (fun _=>0) q) w p) -
    SR.zav.zca (zfm τ V v p) (zfm τ W w p)
public def zhO (n m:ℕ) (K:ℝ) (q:ℕ):ℝ:=
  (n:ℝ) * 2 ^ m * zkH n m K q * (2 + zkH n m K q)
lemma zEZ (n m q:ℕ) {K:ℝ} (hK:0≤ K):
    0≤ zhO n m K q:=by
  have hE:=(zLy n m q hK).le
  unfold zhO
  positivity
lemma zQw {n:ℕ} {τ:ℝ} (hτ:0 < τ) {G V W:Field n}
    (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C D:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hD:0≤ D)
    (hV:zgA G U V) (hW:zgA G U W) (q m:ℕ)
    (hc:zbX G U s (m + q + 2) K)
    (hbV:WB U s (m + q + 2) C V)
    (hbW:WB U s (m + q + 2) D W)
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m (zhO n m K q * (C * D / (s * τ)))
      (zhQ τ G V W q v w):=by
  have hE:=(zLy n m q hK).le
  have hZV:=zgZ τ h hV.smooth (f:=fun _=>0) contDiffOn_const q
  have hZW:=zgZ τ h hW.smooth (f:=fun _=>0) contDiffOn_const q
  have hA:=zjO τ hV.smooth v
  have hB:=zjO τ hW.smooth w
  have hZ:=ziG h.isOpen hZV τ v
  have hY:=ziG h.isOpen hZW τ w
  have hbA:=zvv hτ h.isOpen.uniqueDiffOn hs hC hV.smooth
    (hbV.zaH (show m≤ m + q + 2 by omega)) v hv
  have hbY:=ZXA hτ hG h hs hτs hs1 hK hD hW q m hc hbW w hw
  have heZ:=zQs hτ hG h hs hτs hs1 hK hC
    hV.smooth hV.perpX hV.perpY hV.perpSecond q m hc hbV v hv
  have heY:=zQs hτ hG h hs hτs hs1 hK hD
    hW.smooth hW.perpX hW.perpY hW.perpSecond q m hc hbW w hw
  have hnC:0≤ C / τ:=div_nonneg hC hτ.le
  have hnD:0≤ (1 + zkH n m K q) * (D / τ):=by positivity
  have hnE:0≤ zkH n m K q * (C / s):=by positivity
  have hnF:0≤ zkH n m K q * (D / s):=by positivity
  have hh:=SR.zav.zQz h.isOpen.uniqueDiffOn hs
    hnC hnD hnE hnF hA hB hZ hY hbA hbY heZ heY
  have heq:(n:ℝ) * 2 ^ m *
      (zkH n m K q * (C / s) *
        ((1 + zkH n m K q) * (D / τ)) +
        C / τ * (zkH n m K q * (D / s)))=
      zhO n m K q * (C * D / (s * τ)):=by
    unfold zhO
    ring
  rw [heq] at hh
  exact hh
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
lemma ZtV: ∃ C:ℕ→ ℝ,(∀ j,0≤ C j)∧
    ∀ (h:ℝ),0 < h→ ∀ (a:Index) (j:ℕ) (x:Base),
      ‖iteratedFDeriv ℝ j (cutoff h a) x‖ ≤ C j / h^j:=by
  have hbound (j:ℕ): ∃ C:ℝ,0≤ C∧
      ∀ x:Base,‖iteratedFDeriv ℝ j (zlm:Base→ ℝ) x‖ ≤ C:=by
    have hc:=(zlm.contDiff (n:= ⊤)).continuous_iteratedFDeriv (m:=j) (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    obtain ⟨x₀,hx₀⟩:=hc.norm.exists_forall_ge_of_hasCompactSupport
      ((zlm.hasCompactSupport.iteratedFDeriv j).norm)
    exact ⟨_,norm_nonneg _,hx₀⟩
  choose C hC hbound using hbound
  refine ⟨C,hC,fun h hh a j x=> ?_⟩
  let L:Base→L[ℝ] Base:=h⁻¹ • ContinuousLinearMap.id ℝ Base
  let f:Base→ ℝ:=fun x=>zlm (x-center a)
  have hf:ContDiff ℝ ∞ f:=zlm.contDiff.comp (contDiff_id.sub contDiff_const)
  have he:cutoff h a=f ∘ L:=rfl
  rw [he,L.iteratedFDeriv_comp_right hf x (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))]
  have hd:‖iteratedFDeriv ℝ j f (L x)‖ ≤ C j:=by
    simpa [f,iteratedFDeriv_comp_sub] using hbound j (L x-center a)
  have hL:‖L‖ =h⁻¹:=by simp [L,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  calc
    _≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _:Fin j,‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _≤ C j * h⁻¹ ^ j:=by simp only [hL,Finset.prod_const,Finset.card_univ,Fintype.card_fin]; gcongr
    _=C j / h^j:=by rw [inv_pow,div_eq_mul_inv]
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
open scoped Classical
lemma ZjC {h:ℝ} (hh:0 < h) (s:Finset Index) (x:Base):
    (s.filter (fun a=>x∈ tsupport (cutoff h a))).card≤ 36:=by
  classical
  let t:=s.filter (fun a=>x∈ tsupport (cutoff h a))
  have hinj:Set.InjOn (color 6) (t:Set Index):=by
    intro a ha b hb he
    by_contra hne
    exact (Set.disjoint_left.mp (zVt hh hne he))
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have heq:=Finset.card_image_of_injOn hinj
  have hb:=Finset.card_le_univ (t.image (color 6))
  rw [heq] at hb
  simpa using hb
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbx
open SR.WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
lemma ZAd {n:ℕ} (τ:ℝ) {Z W:Field n} {p:Base}
    (he:Z=ᶠ[nhds p] W) (v:Base):zcv τ Z v p=zcv τ W v p:=by
  simp only [zcv,zaa,he.fderiv_eq,he.self_of_nhds]
lemma zLx {n:ℕ} (τ:ℝ) {Z W:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (hW:DifferentiableAt ℝ W p) (v:Base):
    zcv τ (fun p=>Z p - W p) v p=
      zcv τ Z v p - zcv τ W v p:=by
  rw [zcv,zFp hZ hW]
  ext i
  simp only [zcv,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zX2 {n:ℕ} (τ:ℝ) {G V W:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U) (q:ℕ) (v:Base):
    EqOn (zcv τ (zbR τ G (fun p=>V p - W p) (fun _=>0) q) v)
      (fun p=>zcv τ (zbR τ G V (fun _=>0) q) v p -
        zcv τ (zbR τ G W (fun _=>0) q) v p) U:=by
  have he:=zMs τ hG h hV hW (f:=fun _=>0) (g:=fun _=>0)
    contDiffOn_const contDiffOn_const q
  simp only [sub_self] at he
  have hZ:=zgZ τ h hV (f:=fun _=>0) contDiffOn_const q
  have hY:=zgZ τ h hW (f:=fun _=>0) contDiffOn_const q
  intro p hp
  have hee:=Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz=>he hz)
  rw [ZAd τ hee,
    zLx τ (((hZ p hp).contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp))
      (((hY p hp).contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp))]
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
lemma ZFp {n:ℕ} (τ:ℝ) {G V W Z:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U) (q:ℕ) (v w:Base):
    EqOn (zhQ τ G (fun p=>V p - W p) Z q v w)
      (fun p=>zhQ τ G V Z q v w p - zhQ τ G W Z q v w p) U:=by
  intro p hp
  unfold zhQ
  rw [zX2 τ hG h hV hW q v hp,zEK,
    SR.zav.zCf,
    SR.zav.zCf]
  ring
lemma ZFq {n:ℕ} (τ:ℝ) {G V W Z:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U) (q:ℕ) (v w:Base):
    EqOn (zhQ τ G Z (fun p=>V p - W p) q v w)
      (fun p=>zhQ τ G Z V q v w p - zhQ τ G Z W q v w p) U:=by
  intro p hp
  unfold zhQ
  rw [zX2 τ hG h hV hW q w hp,zEK,
    SR.zav.zCg,
    SR.zav.zCg]
  ring
lemma ZFo {n:ℕ} (τ:ℝ) {G V W:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U) (q:ℕ) (v w:Base):
    EqOn (fun p=>zhQ τ G V V q v w p - zhQ τ G W W q v w p)
      (fun p=>zhQ τ G (fun p=>V p - W p) V q v w p +
        zhQ τ G W (fun p=>V p - W p) q v w p) U:=by
  intro p hp
  dsimp only
  rw [ZFp τ hG h hV hW q v w hp,
    ZFq τ hG h hV hW q v w hp]
  ring
lemma ZXK {n:ℕ} {τ:ℝ} (hτ:0 < τ) {G V W:Field n}
    (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C D:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hD:0≤ D)
    (hV:zgA G U V) (hW:zgA G U W) (q m:ℕ)
    (hc:zbX G U s (m + q + 2) K)
    (hbV:WB U s (m + q + 2) C V)
    (hbW:WB U s (m + q + 2) C W)
    (hbDiff:WB U s (m + q + 2) D (fun p=>V p - W p))
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m (2 * zhO n m K q * (C * D / (s * τ)))
      (fun p=>zhQ τ G V V q v w p - zhQ τ G W W q v w p):=by
  have h1:=zQw hτ hG h hs hτs hs1 hK hD hC (hV.sub hW) hV q m
    hc hbDiff hbV v w hv hw
  have h2:=zQw hτ hG h hs hτs hs1 hK hC hD hW (hV.sub hW) q m
    hc hbW hbDiff v w hv hw
  have hh:=h1.add h.isOpen.uniqueDiffOn hs.le
    (zv6 τ h (hV.smooth.sub hW.smooth) hV.smooth q v w)
    (zv6 τ h hW.smooth (hV.smooth.sub hW.smooth) q v w) h2
  have he:zhO n m K q * (D * C / (s * τ)) +
      zhO n m K q * (C * D / (s * τ))=
      2 * zhO n m K q * (C * D / (s * τ)):=by ring
  rw [he] at hh
  exact hh.congr (ZFo τ hG h hV.smooth hW.smooth q v w)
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
public def zob (δ τ:ℝ) (F:RField 4) (b:Base→ ℝ) (q:ℕ) (v w:Base):Base→ ℝ:=
  fun p=>(δ ^ 2)⁻¹ * zhQ τ (fun p=>complexify (F p))
    (zc1 δ τ b F) (zc1 δ τ b F) q v w p
lemma ZXL {F:RField 4} {U:Set Base} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F U) {δ τ s K C D:ℝ} (hδ:0 < δ) (hτ:0 < τ)
    (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C) (hD:0≤ D)
    {b:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b U) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) U s (m + q + 2) K)
    (hbb:WB U s (m + q + 2) C b)
    (hbN:WB U s (m + q + 2) D (zdb F))
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m (zhO 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) ^ 2 * (τ / s))
      (zob δ τ F b q v w):=by
  have hbV:=zvu hF h hδ.le hτ.le hs hC hD hb hbb hbN
  have hV:=zmO hF h δ τ hb
  have hh:=zQw hτ (zfV hF) (h.zet hF)
    hs hτs hs1 hK (by positivity) (by positivity) hV hV q m hc hbV hbV v w hv hw
  have hsm:=zv6 τ (h.zet hF) hV.smooth hV.smooth q v w
  have hn:=hh.const_smul h.isOpen.uniqueDiffOn hsm ((δ ^ 2)⁻¹)
  have he: |(δ ^ 2)⁻¹| * (zhO 4 m K q *
      (((Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) * (δ * τ)) *
        ((Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) * (δ * τ)) / (s * τ)))=
      zhO 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) ^ 2 * (τ / s):=by
    rw [abs_of_nonneg (by positivity)]
    field_simp
  rw [he] at hn
  exact hn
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
lemma Zi6 {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) {δ τ s K C D B:ℝ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hD:0≤ D) (hB:0≤ B)
    {b c:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b U) (hcs:ContDiffOn ℝ ∞ c U) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) U s (m + q + 2) K)
    (hbb:WB U s (m + q + 2) C b)
    (hbc:WB U s (m + q + 2) C c)
    (hbDiff:WB U s (m + q + 2) D (fun p=>b p - c p))
    (hbN:WB U s (m + q + 2) B (zdb F))
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m (2 * zhO 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s))
      (fun p=>zob δ τ F b q v w p - zob δ τ F c q v w p):=by
  have hbV:=zvu hF h hδ.le hτ.le hs hC hB hb hbb hbN
  have hbW:=zvu hF h hδ.le hτ.le hs hC hB hcs hbc hbN
  have hbD:=zvu hF h hδ.le hτ.le hs hD hB (hb.sub hcs) hbDiff hbN
  rw [zXI] at hbD
  have hV:=zmO hF h δ τ hb
  have hW:=zmO hF h δ τ hcs
  have hh:=ZXK hτ (zfV hF) (h.zet hF)
    hs hτs hs1 hK (by positivity) (by positivity) hV hW q m hc hbV hbW hbD v w hv hw
  have hsm:=(zv6 τ (h.zet hF) hV.smooth hV.smooth q v w).sub
    (zv6 τ (h.zet hF) hW.smooth hW.smooth q v w)
  have hn:=hh.const_smul h.isOpen.uniqueDiffOn hsm ((δ ^ 2)⁻¹)
  have he: |(δ ^ 2)⁻¹| * (2 * zhO 4 m K q *
      (((Real.sqrt 2 * 2 ^ (m + q + 2) * C * B) * (δ * τ)) *
        ((Real.sqrt 2 * 2 ^ (m + q + 2) * D * B) * (δ * τ)) / (s * τ)))=
      2 * zhO 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s):=by
    rw [abs_of_nonneg (by positivity)]
    field_simp
  rw [he] at hn
  apply hn.congr
  intro p hp
  dsimp only [zob,smul_eq_mul]
  ring
end RM
end SR
namespace SR
namespace WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WB.zuZ {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f g:E→ ℝ} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2 ^ m * C * D) (fun x=>f x * g x):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact norm_iteratedFDerivWithin_mul_le (n:=j) (N:= ∞) hf hg hU hx
        (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _≤ 2 ^ j * C * D:=zB6 hs hC hD j _ _
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
      (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
end WE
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
lemma Zi2 {V:Set Base} {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F V) {b:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b V)
    {δ τ s K C B:ℝ} (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s)
    (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C) (hB:0≤ B) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) V s (m + q + 2) K)
    (hbb:WB V s (m + q + 2) C b)
    (hbN:WB V s (m + q + 2) B (zdb F)):
    WB V s m
      (zhO 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * C * B) ^ 2 * (τ / s))
      (zhP δ τ F b q):=by
  have hm:=znI hF h hb δ τ q
  have hM:=zEZ 4 m q hK
  apply WB.pi h.isOpen.uniqueDiffOn hs (by positivity)
    (fun i=>contDiffOn_pi.mp hm i)
  intro i
  exact ZXL hF h hδ hτ hs hτs hs1 hK hC hB hb q m hc hbb hbN
    (zbV i) (zbW i) (zr2 i) (zsT i)
lemma Zi3 {V:Set Base} {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F V) {b c:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b V)
    (hcs:ContDiffOn ℝ ∞ c V) {δ τ s K C D B:ℝ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hD:0≤ D) (hB:0≤ B) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) V s (m + q + 2) K)
    (hbb:WB V s (m + q + 2) C b)
    (hbc:WB V s (m + q + 2) C c)
    (hbD:WB V s (m + q + 2) D (fun p=>b p - c p))
    (hbN:WB V s (m + q + 2) B (zdb F)):
    WB V s m (2 * zhO 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s))
      (fun p=>zhP δ τ F b q p - zhP δ τ F c q p):=by
  have hM:=zEZ 4 m q hK
  have hm:=(znI hF h hb δ τ q).sub
    (znI hF h hcs δ τ q)
  apply WB.pi h.isOpen.uniqueDiffOn hs (by positivity)
    (fun i=>contDiffOn_pi.mp hm i)
  intro i
  exact Zi6 hF h hδ hτ hs hτs hs1 hK hC hD hB hb hcs q m
    hc hbb hbc hbD hbN (zbV i) (zbW i)
    (zr2 i) (zsT i)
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
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zdd.finset_sum {ι:Type*} {U:Set E} (hU:UniqueDiffOn ℝ U)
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
namespace zbj
open Set Function WE
open scoped Classical
lemma zVv: ∃ C:ℕ→ ℝ,(∀ m,1≤ C m)∧
    ∀ (h:ℝ),0 < h→ ∀ (a:Index) (m:ℕ),
      WB univ h m (C m) (cutoff h a):=by
  obtain ⟨c,hc,hbound⟩:=ZtV
  let C (m:ℕ):=1 + ∑ j∈ Finset.range (m+1),c j
  have hC (m:ℕ):1≤ C m:=by
    have hs:0≤ ∑ j∈ Finset.range (m+1),c j:=Finset.sum_nonneg (fun j _=>hc j)
    dsimp [C]; linarith
  refine ⟨C,hC,fun h hh a m j hj x _=> ?_⟩
  rw [iteratedFDerivWithin_univ]
  have hmul:=mul_le_mul_of_nonneg_left (hbound h hh a j x) (pow_nonneg hh.le j)
  have hle:c j≤ C m:=by
    have hs:=Finset.single_le_sum (fun i (_:i∈ Finset.range (m+1))=>hc i)
      (show j∈ Finset.range (m+1) by simp; omega)
    dsimp [C]; linarith
  apply le_trans _ hle
  convert hmul using 1
  field_simp
lemma ZX3 {h C:ℝ} (hh:0 < h) (hC:0≤ C)
    {m:ℕ} (s:Finset Index) (f:Index→ Base→ ℝ)
    (hf: ∀ a∈ s,ContDiff ℝ ∞ (f a))
    (hsupp: ∀ a∈ s,tsupport (f a) ⊆ tsupport (cutoff h a))
    (hb: ∀ a∈ s,WB univ h m C (f a)):
    WB univ h m (36*C) (fun x=> ∑ a∈ s,f a x):=by
  intro j hj x _
  rw [iteratedFDerivWithin_univ,iteratedFDeriv_sum (fun a ha=>
    (hf a ha).of_le (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤)))]
  let t:=s.filter (fun a=>x∈ tsupport (cutoff h a))
  have ht:t ⊆ s:=Finset.filter_subset _ _
  have hz (a:Index) (ha:a∈ s) (hat:a ∉ t):
      iteratedFDeriv ℝ j (f a) x=0:=by
    apply notMem_support.mp
    intro hmem
    have hx:=hsupp a ha (support_iteratedFDeriv_subset j hmem)
    exact hat (Finset.mem_filter.mpr ⟨ha,hx⟩)
  have he:(∑ a∈ t,iteratedFDeriv ℝ j (f a) x)=
      ∑ a∈ s,iteratedFDeriv ℝ j (f a) x:=
    Finset.sum_subset ht (fun a ha hat=>hz a ha hat)
  simp only [Finset.sum_apply]
  rw [← he]
  calc
    _≤ h^j * ∑ a∈ t,‖iteratedFDeriv ℝ j (f a) x‖ :=by
      gcongr; exact norm_sum_le _ _
    _= ∑ a∈ t,h^j * ‖iteratedFDeriv ℝ j (f a) x‖ :=Finset.mul_sum _ _ _
    _≤ ∑ _a∈ t,C:=Finset.sum_le_sum (fun a ha=>by
      simpa only [iteratedFDerivWithin_univ] using hb a (ht ha) j hj x (mem_univ x))
    _=(t.card:ℝ)*C:=by simp
    _≤ 36*C:=by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast ZjC hh s x
lemma ZSD: ∃ D:ℕ→ ℝ,(∀ m,1≤ D m)∧
    ∀ (h:ℝ),0 < h→ ∀ (s:Finset Index) (m:ℕ),
      WB univ h m (D m) (zjH s h):=by
  obtain ⟨C,hC,hbound⟩:=zVv
  let D (m:ℕ):=1 + 36 * (2^m * C m * C m)
  have hD (m:ℕ):1≤ D m:=by
    have hc0:0≤ C m:=zero_le_one.trans (hC m)
    have hp:0≤ 36 * (2^m * C m * C m):=by positivity
    dsimp [D]; linarith
  refine ⟨D,hD,fun h hh s m=> ?_⟩
  have hc0:0≤ C m:=zero_le_one.trans (hC m)
  have hb:WB univ h m (36 * (2^m * C m * C m))
      (fun x=> ∑ a∈ s,cutoff h a x * cutoff h a x):=
    ZX3 hh (by positivity) s _
      (fun a _=>(zoR h a).mul (zoR h a))
      (fun a _=>tsupport_mul_subset_left)
      (fun a _=>(hbound h hh a m).zuZ uniqueDiffOn_univ hh.le hc0 hc0
        (zoR h a).contDiffOn (zoR h a).contDiffOn (hbound h hh a m))
  exact (hb.mono_const (by dsimp [D]; linarith)).congr (fun x _=>by simp [zjH,pow_two])
end zbj
end SR
namespace SR
namespace zbj
open Set Function WE
lemma Za2: ∃ C:ℕ→ ℝ,(∀ m,1≤ C m)∧
    ∀ (h:ℝ),0 < h→ ∀ (s:Finset Index) (U:Set Base),IsOpen U→
      (∀ x∈ U,∃ a∈ s,x∈ cell h 1 a)→ ∀ (a:Index) (m:ℕ),
      WB U h m (C m) (zd4 s h a):=by
  obtain ⟨c,hc,hcb⟩:=zVv
  obtain ⟨d,hd,hdb⟩:=ZSD
  have hcoeff (m:ℕ): ∃ e:ℝ,1≤ e∧ ∀ j≤ m,∀ r∈ Icc (1:ℝ) (d m),
      ‖iteratedFDerivWithin ℝ j (fun r:ℝ=>(Real.sqrt r)⁻¹) (Ioi 0) r‖ ≤ e:=
    zjm isOpen_Ioi.uniqueDiffOn isCompact_Icc
      (fun r hr=>zero_lt_one.trans_le hr.1) zEF m
  choose e he heb using hcoeff
  let C (m:ℕ):=1 + 2^m * c m * ((m.factorial:ℝ) * e m * (d m)^m)
  have hc0 (m:ℕ):0≤ c m:=zero_le_one.trans (hc m)
  have hd0 (m:ℕ):0≤ d m:=zero_le_one.trans (hd m)
  have he0 (m:ℕ):0≤ e m:=zero_le_one.trans (he m)
  have hC (m:ℕ):1≤ C m:=by
    have hcm:=hc0 m
    have hdm:=hd0 m
    have hem:=he0 m
    have hnonneg:0≤ 2^m * c m * ((m.factorial:ℝ) * e m * (d m)^m):=by positivity
    dsimp [C]; linarith
  refine ⟨C,hC,fun h hh s U hU hcover a m=> ?_⟩
  have hb:=(hdb h hh s m).zcr hU
  have hmap:MapsTo (zjH s h) U (Icc 1 (d m)):=by
    intro x hx
    refine ⟨zBH hh (hcover x hx),?_⟩
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb.norm_le hx)
  have hpos:MapsTo (zjH s h) U (Ioi 0):=fun x hx=>
    zero_lt_one.trans_le (hmap hx).1
  have hs:ContDiffOn ℝ ∞ (zjH s h) U:=(ZgE s h).contDiffOn
  have hi:ContDiffOn ℝ ∞ (fun x=>(Real.sqrt (zjH s h x))⁻¹) U:=
    zEF.comp hs hpos
  have hbi:=hb.comp hU.uniqueDiffOn isOpen_Ioi.uniqueDiffOn hh (hd m) (he0 m)
    hs zEF hpos (fun j hj x hx=>heb m j hj _ (hmap hx))
  have hcm:=hc0 m
  have hdm:=hd0 m
  have hem:=he0 m
  have hp:=((hcb h hh a m).zcr hU).zuZ hU.uniqueDiffOn hh.le
    (hc0 m) (by positivity) (zoR h a).contDiffOn hi hbi
  have hp':=hp.mono_const (show 2^m*c m*((m.factorial:ℝ)*e m*(d m)^m)≤ C m by
    dsimp [C]; linarith)
  exact hp'.congr (fun x _=>by simp only [zd4,div_eq_mul_inv])
end zbj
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
lemma ZAe {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (e:Base→L[ℝ] Base) (p:Base):
    NF.gramDet (zaa dx (F ∘ e) p) (zaa dy (F ∘ e) p)=
    ((e dx).1 * (e dy).2 - (e dx).2 * (e dy).1)^2 *
      NF.gramDet (zaa dx F (e p)) (zaa dy F (e p)):=by
  rw [zv9 hF,zv9 hF,
    zh1 F (e dx),zh1 F (e dy),zuc]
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
namespace zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
variable {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
public def zi6 (d:Budgets U V s F ψ Q χ e) (m:ℕ):ℝ:=
  2 ^ m * d.pull m * (m.factorial:ℝ) * d.chi m ^ m
lemma zdu.zHs (h:zdu U V s r ρ R reference F ψ Q χ e)
    (d:Budgets U V s F ψ Q χ e) (hs:0 < s) (hs1:s≤ 1)
    {m:ℕ} {D:ℝ} {g:Base→ Tensor} (hD:0≤ D) (hg:ContDiffOn ℝ ∞ g V)
    (hb:WB V s m D g):WB U s m (zi6 d m * D)
      (fun p=>zcS χ p (g (χ p))):=by
  have hc:=hb.zgY h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
    (d.chi_pos m) hD h.smoothChi hg h.chiInto (d.chi_bound m)
  have hchi:=le_trans zero_le_one (d.chi_pos m)
  have hh:=(d.pull_bound m).clm_apply h.openU.uniqueDiffOn hs.le
    (le_trans zero_le_one (d.pull_pos m)) (by positivity) h.smoothPullback
    (hg.comp h.smoothChi h.chiInto) hc
  convert hh using 1 <;> try rfl
  dsimp [zi6]
  ring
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
lemma zZF {F:RM.RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base} (hU:IsOpen U) {ξ:Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ U,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ U,Good (RM.zak F x) ξ):
    RM.zb6 (F ∘ (zby ξ hξ U hU).symm)
      (zby ξ hξ U hU).target:=
  RM.zBf hF hU hξ hImm hgood
end zai
end SR
end
section
namespace SR
namespace FS
open zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance:AddCommGroup (Plane→L[ℝ] Plane→L[ℝ] ℝ):=
  Zrv.toAddCommGroup
lemma zWI (H:Tensor) (v w:Plane):
    zaU H v w=zaU H w v:=by
  rw [zlY,zlY]
  simp only [evaluate]
  ring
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
public def zBM (f:Base→ A.centers→ TF):Base→ A.centers→ TF:=
  A.zaC (A.zdt f)
lemma zHl (u: ∀ x:M,CT x):
    A.zBM (A.zaC u)=A.zaC u:=by
  unfold zBM
  rw [A.zlC]
variable [CompactSpace M]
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae zai
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma ZUf {f:Base→ A.centers→ TF}
    (hf: ∀ x i v w,f x i v w=f x i w v):
    ∀ p v w,A.zdt f p v w=A.zdt f p w v:=by
  have ht (i:A.centers):(fun x=>(f x i).flip)=(fun x=>f x i):=by
    funext x
    ext v w
    exact hf x i w v
  intro p v w
  simp only [zdt,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hh:=A.ZhF i (fun x=>f x i)
  rw [ht] at hh
  exact congrArg (fun b:CT p=>b v w) (congrFun hh p)
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE RM
open JP (Base pI zeF)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma zPP (f g:A.centers→ SM.Base→ Tensor):
    A.zba (f-g)=A.zba f - A.zba g:=by
  funext p
  simp only [zba,Pi.sub_apply,map_sub,zaL,smul_sub,
    Finset.sum_sub_distrib]
lemma zvm (f:A.centers→ SM.Base→ Tensor):
    ∀ p v w,A.zba f p v w=A.zba f p w v:=by
  apply A.ZUf
  intro x i v w
  exact zWI _ _ _
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
variable {A B F:Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ZmJ (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) {s:ℝ≥0} {J:ℝ} {m:ℕ}
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hJ:1≤ J)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ y∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J)
    (f:zah (F:=F) K):
    zal (zbv e K hK) s m (zla e he K hK f)≤
      (m.factorial:ℝ) * zal K s m f * J ^ m:=by
  have hf:=(zdl s m f).zcr e.open_source
  have hb:=hf.zgY e.open_target.uniqueDiffOn e.open_source.uniqueDiffOn hs hs1 hJ
    (apply_nonneg _ _) he f.contDiff.contDiffOn (fun _ hy=>e.map_target hy) hderiv
  apply zdL hs (by positivity)
  exact hb.zl1 e.open_target (zbv e K hK).isCompact.isClosed
    (zgG e K hK) (by positivity) (zCR e K hK f)
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbx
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
end zbx
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM RM zae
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
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR
namespace JP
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XaZ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set
open scoped ContDiff
namespace SR
namespace zbx
open WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ZyD {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} (hs:0≤ s) {reference H:E→ F} {r0 r1:ℝ} (hgap:r0 < r1)
    {L:ℕ} {T:ℝ→ (E→ F)→ E→ F} {B K:ℕ→ ℝ→ ℝ}
    (hT:zdd U s reference r1 L T B K)
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiffOn ℝ ∞ H U)
    (hH0: ∀ p∈ U,‖H p-reference p‖ ≤ r0)
    (hbH: ∀ m,WB U s m (C m) H) (n:ℕ) (D:ℝ)
    (hbD: ∀ j≤ n,B 0 (zdy L C B j L)≤ D)
    {η:ℝ} (hη:0 < η) (hη1:η≤ 1) (hηD:r0+η*D < r1):
    ∀ j≤ n,ContDiffOn ℝ ∞ (trial H T η j) U∧
      zaW U reference r1 (trial H T η j)∧
      (∀ m,WB U s m (zdy L C B j m) (trial H T η j))∧
      (∀ m,WB U s m (zdR L C B K j m*η^(j+1))
        (trial H T η j+T η (trial H T η j)-H)):=by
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
lemma zXi {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} (hs:0≤ s) {reference H:E→ F} {r0 r1:ℝ} (hgap:r0 < r1)
    {L:ℕ} {T:ℝ→ (E→ F)→ E→ F} {B K:ℕ→ ℝ→ ℝ}
    (hT:zdd U s reference r1 L T B K)
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiffOn ℝ ∞ H U)
    (hH0: ∀ p∈ U,‖H p-reference p‖ ≤ r0)
    (hbH: ∀ m,WB U s m (C m) H) (n:ℕ) {D:ℝ} (hD:0 < D)
    (hbD: ∀ j≤ n,B 0 (zdy L C B j L)≤ D):
    0 < min 1 ((r1-r0)/(2*D))∧
    ∀ η:ℝ,0 < η→ η≤ min 1 ((r1-r0)/(2*D))→
    ∀ j≤ n,ContDiffOn ℝ ∞ (trial H T η j) U∧
      zaW U reference r1 (trial H T η j)∧
      (∀ m,WB U s m (zdy L C B j m) (trial H T η j))∧
      (∀ m,WB U s m (zdR L C B K j m*η^(j+1))
        (trial H T η j+T η (trial H T η j)-H)):=by
  refine ⟨lt_min zero_lt_one (div_pos (sub_pos.mpr hgap) (by positivity)),?_⟩
  intro η hη hsmall
  have hη1:η≤ 1:=hsmall.trans (min_le_left _ _)
  have hηD:r0+η*D < r1:=by
    have hh:=(le_div_iff₀ (by positivity:0 < 2*D)).mp
      (hsmall.trans (min_le_right _ _))
    nlinarith
  exact ZyD hU hs hgap hT hC hH hH0 hbH n D hbD hη hη1 hηD
end zbx
end SR
end
section
namespace SR
namespace SM
open RM
lemma zXG (n m q:ℕ):
    zar (fun x=>zhh n m x q):=by
  induction q with
  | zero=>exact zH1 n m
  | succ q ih=>
    exact ih.add ((zwJ n m).mul
      ((zLo n (m+1+q)).pow (q+1)))
lemma zX5 (n m q:ℕ):
    zar (fun x=>zkH n m x q):=
  ((za4 zero_le_one).add (zXG n (m+1) q)).add
    (zXG n m q)
lemma ZEw (n m q:ℕ):
    zar (fun x=>zhO n m x q):=by
  unfold zhO
  exact (((za4 (Nat.cast_nonneg n)).mul
    (za4 (by positivity))).mul
      (zX5 n m q)).mul
        ((za4 (by positivity)).add (zX5 n m q))
end SM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zae
open SM RM zdV WE zbx
variable {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
lemma ZHA (d:Budgets U V s F ψ Q χ e)
    (m:ℕ) {B:ℝ} (hB:1≤ B) (hc:d.chi m≤ B) (hp:d.pull m≤ B):
    zi6 d m≤ ziF m B:=by
  have hχ:=d.chi_pos m
  have hP:=d.pull_pos m
  unfold zi6 ziF
  gcongr
lemma ZKg (q m:ℕ):
    ∃ p:ℕ,∃ C:ℝ,1≤ C∧
    ∀ {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
      {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base},
      ∀ (_h:zdu U V s r ρ R reference F ψ Q χ e)
        (d:Budgets U V s F ψ Q χ e),
      0 < s→ s≤ 1→ 0 < ρ→ ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      d.inv (m+q+2)≤ B→ d.forms (m+q+2)≤ B→ d.psi (m+q+2)≤ B→
      d.mode (m+q+2)≤ B→ d.normal (m+q+2)≤ B→ d.chi m≤ B→ d.pull m≤ B→
    ∀ δ η:ℝ,0 < δ→ 0 < η→ η≤ 1→
    ∀ (A A':Base→ Tensor) (D:ℝ),0≤ D→
      ContDiffOn ℝ ∞ A U→ ContDiffOn ℝ ∞ A' U→
      zaW U reference r A→ zaW U reference r A'→
      WB U s (m+q+2) B A→ WB U s (m+q+2) B A'→
      WB U s (m+q+2) D (A-A')→
      WB U s m (η*(C*B^p)) (zj0 δ s F ψ Q χ e q η A)∧
      WB U s m ((C*B^p)*η*D)
        (zj0 δ s F ψ Q χ e q η A-zj0 δ s F ψ Q χ e q η A'):=by
  obtain ⟨a,C₀,hC₀,hamp⟩:=ZcR (m+q+2)
  let Z:=fun B:ℝ=>zhO 4 m B q *
    (Real.sqrt 2 * 2^(m+q+2)*B)^2*(C₀*B^a)^2
  have hZ:zar Z:=
    ((ZEw 4 m q).mul
      ((((za4 (by positivity)).mul (za4 (by positivity))).mul
        zga).pow 2)).mul
      (((za4 (zero_le_one.trans hC₀)).mul (zga.pow a)).pow 2)
  obtain ⟨p,C,hC,hpoly⟩:=(za4 zero_le_one).add
    (((za4 (show (0:ℝ)≤ 2 by norm_num)).mul (zIW m)).mul hZ)
  refine ⟨p,C,hC,?_⟩
  intro U V s r ρ R reference F ψ Q χ e h d hs hs1 hρ B hB hρB hi hf hψ hm hn hχ hp δ η hδ hη hη1 A A' D hD hA hA' hball hball' hbA hbA' hbD
  obtain ⟨ha,ha',had⟩:=hamp h d hs hs1 hρ B hB hρB hi hf hψ A A' D hD hA hA' hball hball' hbA hbA' hbD
  have hB0:=zero_le_one.trans hB
  have hAB:0≤ C₀*B^a:=by positivity
  have hsa:=h.zgh hρ hA hball
  have hsb:=h.zgh hρ hA' hball'
  have hτs:η*s≤ s:=mul_le_of_le_one_left hs.le hη1
  have hcancel:η*s/s=η:=mul_div_cancel_right₀ _ hs.ne'
  have hcoeff:=(d.mode_bound (m+q+2)).mono_const hm
  have hnormal:=(d.normal_bound (m+q+2)).mono_const hn
  have hval:=Zi2 h.smoothF h.domain hsa hδ (mul_pos hη hs) hs hτs hs1
    hB0 hAB hB0 q m hcoeff ha hnormal
  have hval':WB V s m (Z B*η)
      (zhP δ (η*s) F (zb0 ψ (coefficient Q e A)) q):=by
    convert hval using 1
    rw [hcancel]
    dsimp [Z]
    ring
  have hz:0≤ Z B:=by
    have hh:=zEZ 4 m q hB0
    dsimp [Z]
    positivity
  have hv:=h.zHs d hs hs1 (mul_nonneg hz hη.le)
    (znI h.smoothF h.domain hsa δ (η*s) q) hval'
  have hdiff:=Zi3 h.smoothF h.domain hsa hsb hδ
    (mul_pos hη hs) hs hτs hs1 hB0 hAB (mul_nonneg hAB hD) hB0 q m hcoeff ha ha' had hnormal
  have hdiff':WB V s m (2*Z B*D*η)
      (fun x=>zhP δ (η*s) F (zb0 ψ (coefficient Q e A)) q x-
        zhP δ (η*s) F (zb0 ψ (coefficient Q e A')) q x):=by
    convert hdiff using 1
    rw [hcancel]
    dsimp [Z]
    ring
  have hd:=h.zHs d hs hs1 (by positivity)
    ((znI h.smoothF h.domain hsa δ (η*s) q).sub
      (znI h.smoothF h.domain hsb δ (η*s) q)) hdiff'
  have hout:=ZHA d m hB hχ hp
  have hbudget:1+2*ziF m B*Z B≤ C*B^p:=(hpoly B hB).2
  have hb0:0≤ ziF m B:=by unfold ziF; positivity
  have hvalue:zi6 d m*Z B≤ C*B^p:=
    (mul_le_mul_of_nonneg_right hout hz).trans (by nlinarith [mul_nonneg hb0 hz])
  have hdifference:2*zi6 d m*Z B≤ C*B^p:=by
    have hh:=mul_le_mul_of_nonneg_right hout (mul_nonneg (by norm_num:(0:ℝ)≤ 2) hz)
    nlinarith
  constructor
  · apply hv.mono_const
    calc
      _=η*(zi6 d m*Z B):=by ring
      _≤ _:=mul_le_mul_of_nonneg_left hvalue hη.le
  · apply (hd.mono_const (show zi6 d m*(2*Z B*D*η)≤ C*B^p*η*D from by
      calc
        _=(2*zi6 d m*Z B)*(η*D):=by ring
        _≤ _:=by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right hdifference (mul_nonneg hη.le hD))).congr
    intro x hx
    exact (map_sub (zcS χ x) _ _).symm
end zae
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zae
open SM RM zdV WE zbx
public def zek (p:ℕ→ ℕ) (C G:ℕ→ ℝ) (m:ℕ) (A:ℝ):ℝ:=
  C m*(G m+max 1 A)^(p m)
lemma ZKh (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C:ℕ→ ℝ),(∀ m,1≤ C m)∧
    ∀ {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
      {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base},
      ∀ (_h:zdu U V s r ρ R reference F ψ Q χ e)
        (d:Budgets U V s F ψ Q χ e),
      0 < s→ s≤ 1→ 0 < ρ→ ∀ G:ℕ→ ℝ,(∀ m,1≤ G m)→
      (∀ m,ρ⁻¹≤ G m∧d.inv (m+q+2)≤ G m∧d.forms (m+q+2)≤ G m∧
        d.psi (m+q+2)≤ G m∧d.mode (m+q+2)≤ G m∧d.normal (m+q+2)≤ G m∧
        d.chi m≤ G m∧d.pull m≤ G m)→
      ∀ δ:ℝ,0 < δ→ zdd U s reference r (q+2)
        (zj0 δ s F ψ Q χ e q) (zek p C G) (zek p C G):=by
  classical
  choose p C hC hmean using fun m=>ZKg q m
  refine ⟨p,C,hC,?_⟩
  intro U V s r ρ R reference F ψ Q χ e h d hs hs1 hρ G hG hbounds δ hδ
  have hmajor (m:ℕ) (A:ℝ) (_hA:1≤ A):1≤ zek p C G m A:=by
    apply one_le_mul_of_one_le_of_one_le (hC m)
    apply one_le_pow₀
    exact (hG m).trans (le_add_of_nonneg_right ((zero_le_one.trans (le_max_left 1 A))))
  have happly (m:ℕ) (A:ℝ) (hA:1≤ A) (η:ℝ) (hη:0 < η) (hη1:η≤ 1)
      (f g:Base→ Tensor) (D:ℝ) (hD:0≤ D)
      (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
      (hfball:zaW U reference r f) (hgball:zaW U reference r g)
      (hfb:WB U s (m+(q+2)) A f) (hgb:WB U s (m+(q+2)) A g)
      (hdb:WB U s (m+(q+2)) D (f-g)):=by
    let B:=G m+max 1 A
    have hBG:G m≤ B:=le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A))
    have hBA:A≤ B:=(le_max_right 1 A).trans
      (le_add_of_nonneg_left (zero_le_one.trans (hG m)))
    have hB:1≤ B:=(hG m).trans hBG
    obtain ⟨hρG,hi,hforms,hψ,hmode,hnormal,hχ,hpull⟩:=hbounds m
    have horders:m+(q+2)=m+q+2:=by omega
    rw [horders] at hfb hgb hdb
    exact hmean m h d hs hs1 hρ B hB (hρG.trans hBG) (hi.trans hBG) (hforms.trans hBG)
      (hψ.trans hBG) (hmode.trans hBG) (hnormal.trans hBG) (hχ.trans hBG) (hpull.trans hBG)
      δ η hδ hη hη1 f g D hD hf hg hfball hgball (hfb.mono_const hBA) (hgb.mono_const hBA) hdb
  refine ⟨hmajor,hmajor,?_,?_,?_⟩
  · intro η hη hη1 f hf hfball
    exact h.zAi hρ hf hfball δ q η
  · intro η hη hη1 m A f hA hf hfball hb
    have hz:WB U s (m+(q+2)) 0 (f-f):=by
      apply (zdF U s (m+(q+2)) (F:=Tensor)).congr
      intro x hx
      simp
    exact (happly m A hA η hη hη1 f f 0 le_rfl hf hf hfball hfball hb hb hz).1
  · intro η hη hη1 m A D f g hA hD hf hg hfball hgball hfb hgb hdb
    exact (happly m A hA η hη hη1 f g D hD hf hg hfball hgball hfb hgb hdb).2
end zae
end SR
end
section
namespace SR
namespace zae
open RM zbx
lemma zFJ (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m) (hG: ∀ m,zar (G m))
    (m:ℕ) {H:ℝ→ ℝ} (hH:zar H):
    zar (fun x=>zek p C (fun r=>G r x) m (H x)):=
  (za4 (hC m)).mul
    (((hG m).add ((za4 zero_le_one).max hH)).pow (p m))
public def zxn (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (j m:ℕ) (x:ℝ):ℝ:=
  zdy L (fun r=>H r x) (zek p C (fun r=>G r x)) j m
public def zFI (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (j m:ℕ) (x:ℝ):ℝ:=
  zdR L (fun r=>H r x)
    (zek p C (fun r=>G r x)) (zek p C (fun r=>G r x)) j m
lemma zFK (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m))
    (j m:ℕ):zar (zxn L p C G H j m):=by
  induction j generalizing m with
  | zero=>exact hH m
  | succ j ih=>
    exact (hH m).add (zFJ p C G hC hG m (ih (m+L)))
lemma ZJM (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m))
    (j m:ℕ):zar (zFI L p C G H j m):=by
  induction j generalizing m with
  | zero=>exact zFJ p C G hC hG m (hH (m+L))
  | succ j ih=>
    exact (zFJ p C G hC hG m
      ((zFK L p C G H hC hG hH (j+1) (m+L)).max
        (zFK L p C G H hC hG hH j (m+L)))).mul (ih (m+L))
lemma ZcN (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m)) (n:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧ ∀ x:ℝ,1≤ x→ ∀ j≤ n,
      zek p C (fun r=>G r x) 0 (zxn L p C G H j L x)≤ A*x^d:=by
  let f:=fun j x=>zek p C (fun r=>G r x) 0
    (zxn L p C G H j L x)
  have hf (j:ℕ):zar (f j):=
    zFJ p C G hC hG 0 (zFK L p C G H hC hG hH j L)
  obtain ⟨d,A,hA,hsum⟩:=zar.sum (Finset.range (n+1)) f (fun j _=>hf j)
  refine ⟨d,A,hA,?_⟩
  intro x hx j hj
  exact (Finset.single_le_sum (fun i _=>(hf i).nonneg hx)
    (Finset.mem_range.mpr (by omega:j < n+1))).trans (hsum x hx).2
end zae
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace WE
lemma WB.ZU3 {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U:Set E} {s C:ℝ} {m:ℕ}
    {f:E→ F} (hb:WB U s m C f) (hs:0 < s) (hs1:s≤ 1)
    (hC:0≤ C):WB U 1 m (C/s^m) f:=by
  intro j hj x hx
  simp only [one_pow,one_mul]
  exact (hb.zgn hs hj hx).trans (div_le_div_of_nonneg_left hC
    (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hj))
end WE
end SR
namespace SR
namespace zbj
open WE JP
@[simp] lemma XFy {K:Compacts Base}
    (f:zah (F:=ℝ) K) {a:Finset Index} {h:ℝ}
    (hh:0 < h) (hK:(K:Set Base) ⊆ zcN a h) (k:Index) (x:Base):
    zvf f hh hK k x=f x * zd4 a h k x:=rfl
lemma ZgS:
    ∃ C:ℕ→ ℝ,(∀ m,1≤ C m)∧
    ∀ {K:Compacts Base} (f:zah (F:=ℝ) K)
      {a:Finset Index} {h:ℝ} (hh:0 < h) (_hh1:h≤ 1)
      (hK:(K:Set Base) ⊆ zcN a h) (P:ℕ→ ℝ),
      (∀ m,0≤ P m)→ (∀ m,SR.WE.WB univ 1 m (P m) f)→
      ∀ k m,SR.WE.WB univ 1 m (C m*P m/h^m)
        (zvf f hh hK k):=by
  obtain ⟨C,hC,hb⟩:=Za2
  refine ⟨fun m=>2^m*C m,fun m=>one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (hC m),?_⟩
  intro K f a h hh hh1 hK P hP hf k m
  let U:=zcN a h
  have hU:IsOpen U:=zDD a h
  have hnorm:=hb h hh a U hU (fun x hx=>znO a h hx) k m
  have hsm:=zFb hh (fun x hx=>znO a h hx) k
  have hprod:=((hf m).zdg hh.le hh1).zcr hU
  have hmul:=hprod.zuZ hU.uniqueDiffOn hh.le (hP m)
    (zero_le_one.trans (hC m)) f.contDiff.contDiffOn hsm hnorm
  have hd:WB U h m (2^m*P m*C m) (zvf f hh hK k):=
    hmul
  have hprod:0≤ 2^m*P m*C m:=
    mul_nonneg (mul_nonneg (by positivity) (hP m)) (zero_le_one.trans (hC m))
  have hall:=hd.zeO hU
    ((zvf f hh hK k).tsupport_subset.trans hK) hprod
  convert hall.ZU3 hh hh1 hprod using 1
  ring
end zbj
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM zai
lemma zNo {ξ:Base} {C:ℝ} (hC:0≤ C) (hξ:‖ξ‖ ≤ C):
    ξ.1^2+ξ.2^2≤ 2*C^2:=by
  have h1: |ξ.1| ≤ C:=by
    exact (show |ξ.1| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_fst_le ξ).trans hξ
  have h2: |ξ.2| ≤ C:=by
    exact (show |ξ.2| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_snd_le ξ).trans hξ
  have hs1:=(sq_le_sq₀ (abs_nonneg ξ.1) hC).mpr h1
  have hs2:=(sq_le_sq₀ (abs_nonneg ξ.2) hC).mpr h2
  rw [sq_abs] at hs1 hs2
  linarith
lemma ZAh {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {ξ:Base} (hξ:ξ≠ 0) (p:Base):
    NF.gramDet (zaa dx (F ∘ (zbf ξ hξ).symm) p)
      (zaa dy (F ∘ (zbf ξ hξ).symm) p)=
      ((ξ.1^2+ξ.2^2)⁻¹)^2 * NF.gramDet
        (zaa dx F ((zbf ξ hξ).symm p))
        (zaa dy F ((zbf ξ hξ).symm p)):=by
  have hdet:((zbf ξ hξ).symm dx).1 * ((zbf ξ hξ).symm dy).2 -
      ((zbf ξ hξ).symm dx).2 * ((zbf ξ hξ).symm dy).1=
      (ξ.1^2+ξ.2^2)⁻¹:=by
    have hn:=(ztP hξ).ne'
    simp only [zNc,dx,dy]
    field_simp
    ring
  have hh:=ZAe hF (zbf ξ hξ).symm.toContinuousLinearMap p
  simp only [ContinuousLinearEquiv.coe_coe] at hh
  exact hh.trans (by rw [hdet])
lemma ZB1 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {ξ:Base} (hξ:ξ≠ 0) {C K:ℝ} (hC:0≤ C) (hK:0≤ K)
    (hξC:‖ξ‖ ≤ C) (p:Base)
    (hG:‖(NF.gramDet (zaa dx F ((zbf ξ hξ).symm p))
      (zaa dy F ((zbf ξ hξ).symm p)))⁻¹‖ ≤ K):
    ‖(NF.gramDet (zaa dx (F ∘ (zbf ξ hξ).symm) p)
      (zaa dy (F ∘ (zbf ξ hξ).symm) p))⁻¹‖ ≤ 4*C^4*K:=by
  rw [ZAh hF hξ,mul_inv_rev,inv_pow,inv_inv,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _≤ K*(2*C^2)^2:=mul_le_mul hG
      (pow_le_pow_left₀ (by positivity) (zNo hC hξC) 2) (sq_nonneg _) hK
    _=_:=by ring
lemma ZB4 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {ξ:Base} (hξ:ξ≠ 0) {C K:ℝ} (hC:0≤ C) (_hK:0≤ K)
    (hξC:‖ξ‖ ≤ C) (p:Base)
    (hImm:Function.Injective (fderiv ℝ F ((zbf ξ hξ).symm p)))
    (hS:zaF (zak F ((zbf ξ hξ).symm p)) (-ξ.2,ξ.1)≠ 0)
    (hN:‖zaF (zak F ((zbf ξ hξ).symm p)) (-ξ.2,ξ.1)‖⁻¹≤ K):
    ‖(zgw (F ∘ (zbf ξ hξ).symm) p ⬝ᵥ
      zgw (F ∘ (zbf ξ hξ).symm) p)⁻¹‖ ≤ 16*C^8*K^2:=by
  let S:=zaF (zak F ((zbf ξ hξ).symm p)) (-ξ.2,ξ.1)
  have hSn:0 < ‖S‖ :=norm_pos_iff.mpr hS
  have hSi:‖(S ⬝ᵥ S)⁻¹‖ ≤ K^2:=by
    have hh:=zMy hSn le_rfl
    rw [← inv_pow] at hh
    exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr hSn.le) hN 2)
  rw [Zed hF hξ p hImm,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,mul_inv_rev,inv_pow,inv_inv,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _≤ K^2*((2*C^2)^2)*((2*C^2)^2):=by
      gcongr
      · exact zNo hC hξC
      · exact zNo hC hξC
    _=_:=by ring
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace WE
open SM
lemma WB.Zob {E:Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {f:Base→ E} {s C D:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    (L:Base ≃L[ℝ] Base) (hD:1≤ D) (hL:‖L.toContinuousLinearMap‖ ≤ D)
    (hb:WB U s m C f):
    WB (L ⁻¹' U) s m (C*D^m) (f ∘ L):=by
  intro j hj x hx
  rw [L.iteratedFDerivWithin_comp_right f hU hx j]
  have hn:=(iteratedFDerivWithin ℝ j f U (L x)).norm_compContinuousLinearMap_le
    (fun _=>L.toContinuousLinearMap)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hn
  calc
    _≤ s^j*(‖iteratedFDerivWithin ℝ j f U (L x)‖*‖L.toContinuousLinearMap‖^j):=
      mul_le_mul_of_nonneg_left hn (pow_nonneg hs _)
    _=(s^j*‖iteratedFDerivWithin ℝ j f U (L x)‖)*‖L.toContinuousLinearMap‖^j:=by ring
    _≤ C*D^m:=mul_le_mul (hb j hj (L x) hx)
      ((pow_le_pow_left₀ (norm_nonneg _) hL j).trans (pow_le_pow_right₀ hD hj))
      (pow_nonneg (norm_nonneg _) _) hC
end WE
namespace RM
open SM WE
lemma ZNP {U:Set Base} (hU:IsOpen U)
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {s C D:ℝ} {m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (L:Base ≃L[ℝ] Base) (hD:1≤ D) (hL:‖L.toContinuousLinearMap‖ ≤ D)
    (hb: ∀ j≤ m+2,WB U 1 j (C/s^(j-2)) F):
    WB (L ⁻¹' U) s m (C*D^(m+2)) (zbY (F ∘ L)):=by
  apply zOe (hU.preimage L.continuous) (hF.comp L.contDiff) hs hs1
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) _))
  intro j hj
  have hh:=(hb j hj).Zob hU.uniqueDiffOn zero_le_one
    (div_nonneg hC (pow_nonneg hs.le _)) L hD hL
  apply hh.mono_const
  calc
    C/s^(j-2)*D^j=(C*D^j)/s^(j-2):=by ring
    _≤ (C*D^(m+2))/s^(j-2):=by
      gcongr
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM zai WE
lemma ZIz (m:ℕ):
    zar (zFu m):=by
  unfold zFu
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma ZcU (m:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧
    ∀ {F:RField 4} {U:Set Base},ContDiff ℝ ∞ F→ IsOpen U→
    ∀ {ξ:Base} (hξ:ξ≠ 0) {s B:ℝ},0 < s→ s≤ 1→ 1≤ B→
      ‖ξ‖ ≤ B→ ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B→
      (∀ j≤ m+2,WB U 1 j (B/s^(j-2)) F)→
      (∀ x∈ U,Function.Injective (fderiv ℝ F x))→
      (∀ x∈ U,Good (zak F x) ξ)→
      (∀ x∈ U,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B)→
      (∀ x∈ U,‖zaF (zak F x) (-ξ.2,ξ.1)‖⁻¹≤ B)→
      zbX
        (fun x=>complexify ((F ∘ (zbf ξ hξ).symm) x))
        ((zbf ξ hξ).symm ⁻¹' U) s m (A*B^d)∧
      WB ((zbf ξ hξ).symm ⁻¹' U) s m (A*B^d)
        (zdb (F ∘ (zbf ξ hξ).symm)):=by
  obtain ⟨q,C,hC,hframe⟩:=zNw m
  obtain ⟨d,A,hA,hpoly⟩:=(za4 (zero_le_one.trans hC)).mul
    ((ZIz m).pow q)
  refine ⟨d,A,hA,?_⟩
  intro F U hF hU ξ hξ s B hs hs1 hB hξB heB hprefix hImm hgood hG hN
  have hB0:=zero_le_one.trans hB
  let S:=zFu m B
  have hterms:1≤ S∧B*B^(m+2)≤ S∧4*B^5≤ S∧16*B^10≤ S:=by
    have h1:0≤ B*B^(m+2):=by positivity
    have h2:0≤ 4*B^5:=by positivity
    have h3:0≤ 16*B^10:=by positivity
    dsimp [S,zFu]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hjet:=(ZNP hU hF hs hs1 hB0
    (zbf ξ hξ).symm hB heB hprefix).mono_const hterms.2.1
  have hset:(zbf ξ hξ) '' U=(zbf ξ hξ).symm ⁻¹' U:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(zbf ξ hξ).symm x,hx,(zbf ξ hξ).apply_symm_apply x⟩
  have hdomain:=zBf hF hU hξ hImm hgood
  rw [hset] at hdomain
  obtain ⟨hcoeff,hfree⟩:=hframe (hF.comp (zbf ξ hξ).symm.contDiff)
    hdomain hs hterms.1 hjet
    (fun x hx=>(ZB1 hF hξ hB0 hB0 hξB x (hG _ hx)).trans
      (by linarith [hterms.2.2.1]))
    (fun x hx=>(ZB4 hF hξ hB0 hB0 hξB x (hImm _ hx)
      (hgood _ hx).2 (hN _ hx)).trans
      (by linarith [hterms.2.2.2]))
  have hout:C*S^q≤ A*B^d:=(hpoly B hB).2
  exact ⟨hcoeff.mono_const hout,hfree.mono_const hout⟩
end RM
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE zai RM
lemma zZI {U:Set SM.Base} (hU:IsOpen U)
    {ξ:SM.Base} (hξ:ξ≠ 0) (K:Compacts SM.Base)
    (hK:(K:Set SM.Base) ⊆ U) {s:ℝ≥0} {C J W w:ℝ} {m:ℕ}
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hC:0≤ C) (hJ:1≤ J)
    (hi:‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ J) (hw: |w⁻¹| ≤ W)
    (f:zah (F:=ℝ) K) (hf:SR.WE.WB univ s m C f):
    SR.WE.WB univ s m (zm6 m C J W)
      (w⁻¹ • zla (zby ξ hξ U hU)
        (zh3 ξ hξ U hU).2.contDiffOn K hK f):=by
  let e:=zby ξ hξ U hU
  let g:=zla e (zh3 ξ hξ U hU).2.contDiffOn K hK f
  have hj (j:ℕ) (hj:1≤ j) (_hjm:j≤ m) (y:SM.Base) (hy:y∈ e.target):
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J:=
    (zNB (zbf ξ hξ).symm.toContinuousLinearMap
      e.open_target hj hy).trans hi
  have hseminorm:=ZmJ e
    (zh3 ξ hξ U hU).2.contDiffOn K hK hs hs1 hJ hj f
  have hpush:SR.WE.WB univ s m ((m.factorial:ℝ)*C*J^m) g:=by
    apply (zdl s m g).mono_const
    exact hseminorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (zdL hs hC f hf)
        (Nat.cast_nonneg _)) (pow_nonneg (zero_le_one.trans hJ) _))
  have hscale:=hpush.const_smul uniqueDiffOn_univ g.contDiff.contDiffOn (w⁻¹)
  apply hscale.mono_const
  exact mul_le_mul_of_nonneg_right hw
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (pow_nonneg (zero_le_one.trans hJ) _))
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace zbx
open WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zdd.Zaz {U:Set E} {s r:ℝ} {reference:E→ F}
    {L:ℕ} {T:ℝ→ (E→ F)→ E→ F} {B K B' K':ℕ→ ℝ→ ℝ}
    (h:zdd U s reference r L T B K)
    (hB: ∀ m C,1≤ C→ B m C≤ B' m C)
    (hK: ∀ m C,1≤ C→ K m C≤ K' m C):
    zdd U s reference r L T B' K':=by
  refine ⟨fun m C hC=>(h.B_pos m C hC).trans (hB m C hC),
    fun m C hC=>(h.K_pos m C hC).trans (hK m C hC),h.smooth,?_,?_⟩
  · intro η hη hη1 m C f hC hf hb hnorm
    exact (h.value η hη hη1 m C f hC hf hb hnorm).mono_const
      (mul_le_mul_of_nonneg_left (hB m C hC) hη.le)
  · intro η hη hη1 m C D f g hC hD hf hg hbf hbg hnf hng hnd
    exact (h.difference η hη hη1 m C D f g hC hD hf hg hbf hbg hnf hng hnd).mono_const
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hK m C hC) hη.le) hD)
end zbx
end SR
namespace SR
namespace zae
open WE zbx
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ZcJ {ι:Type*} (a:Finset ι)
    (p:ℕ→ ℕ) (C G:ℕ→ ℝ) (m:ℕ) (A:ℝ)
    (hC:0≤ C m) (hG:1≤ G m) (ha:(a.card:ℝ)≤ G m):
    1 + ∑ _i∈ a,zek p C G m A≤
      zek (fun m=>p m+1) (fun m=>1+C m) G m A:=by
  classical
  let u:=G m+max 1 A
  have hu:1≤ u:=hG.trans
    (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A)))
  have hau:(a.card:ℝ)≤ u:=ha.trans
    (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A)))
  have hp:0≤ C m*u^(p m):=mul_nonneg hC (pow_nonneg (zero_le_one.trans hu) _)
  have hone:1≤ u^(p m+1):=one_le_pow₀ hu
  simp only [zek,Finset.sum_const,nsmul_eq_mul]
  change 1+(a.card:ℝ)*(C m*u^(p m))≤ (1+C m)*u^(p m+1)
  calc
    _≤ 1+u*(C m*u^(p m)):=by linarith [mul_le_mul_of_nonneg_right hau hp]
    _=1+C m*u^(p m+1):=by rw [pow_succ]; ring
    _≤ u^(p m+1)+C m*u^(p m+1):=by linarith
    _=_:=by ring
lemma ZJ5 {ι:Type*} {U:Set E}
    (hU:UniqueDiffOn ℝ U) {s:ℝ} (hs:0≤ s)
    {reference:E→ F} {r:ℝ} {L:ℕ} (a:Finset ι)
    (T:ι→ ℝ→ (E→ F)→ E→ F) (p:ℕ→ ℕ) (C G:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (hG: ∀ m,1≤ G m)
    (ha: ∀ m,(a.card:ℝ)≤ G m)
    (hT: ∀ i∈ a,zdd U s reference r L (T i)
      (zek p C G) (zek p C G)):
    zdd U s reference r L (fun η f x=> ∑ i∈ a,T i η f x)
      (zek (fun m=>p m+1) (fun m=>1+C m) G)
      (zek (fun m=>p m+1) (fun m=>1+C m) G):=by
  apply (zdd.finset_sum hU hs a T (fun _=>zek p C G)
    (fun _=>zek p C G) hT).Zaz
  · intro m A _
    exact ZcJ a p C G m A (hC m) (hG m) (ha m)
  · intro m A _
    exact ZcJ a p C G m A (hC m) (hG m) (ha m)
end zae
end SR
end
section
namespace SR
namespace zae
open RM
public def zs5 (L:ℕ) (G D E:ℕ→ ℝ) (m:ℕ):ℝ:=
  1+G m+D (m+L)+E m
lemma ZcK (p:ℕ) {C G D E A:ℝ}
    (hC:0≤ C) (hG:1≤ G) (hD:1≤ D) (hE:0≤ E) (hA:1≤ A):
    max 1 (E*(C*(G+max 1 (D*A))^p)*D)≤
      (1+C)*(1+G+D+E+max 1 A)^(2*p+2):=by
  let u:=1+G+D+E+max 1 A
  have hG0:0≤ G:=zero_le_one.trans hG
  have hD0:0≤ D:=zero_le_one.trans hD
  have hA0:0≤ A:=zero_le_one.trans hA
  have hDA:1≤ D*A:=one_le_mul_of_one_le_of_one_le hD hA
  have hu:1≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hGD:G+D≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hDu:D≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hEu:E≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hAu:A≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hbase:G+max 1 (D*A)≤ u^2:=by
    rw [max_eq_right hDA]
    calc
      G+D*A≤ (G+D)*A:=by nlinarith
      _≤ u*u:=mul_le_mul hGD hAu hA0 (zero_le_one.trans hu)
      _=u^2:=by ring
  have hp:(G+max 1 (D*A))^p≤ (u^2)^p:=
    pow_le_pow_left₀ (by positivity) hbase p
  have hED:E*D≤ u^2:=by
    simpa only [pow_two] using mul_le_mul hEu hDu hD0 (zero_le_one.trans hu)
  have hb:E*(C*(G+max 1 (D*A))^p)*D≤ C*u^(2*p+2):=by
    calc
      _=C*(E*D)*(G+max 1 (D*A))^p:=by ring
      _≤ C*(u^2)*(u^2)^p:=mul_le_mul
        (mul_le_mul_of_nonneg_left hED hC) hp (by positivity) (by positivity)
      _=C*u^(2*p+2):=by rw [← pow_mul,mul_assoc,← pow_add,Nat.add_comm 2 (2*p)]
  have hone:1≤ u^(2*p+2):=one_le_pow₀ hu
  apply max_le
  · nlinarith [pow_nonneg (zero_le_one.trans hu) (2*p+2)]
  · exact hb.trans (by nlinarith [pow_nonneg (zero_le_one.trans hu) (2*p+2)])
lemma ZJN (p:ℕ) {C G D E A:ℝ}
    (hC:0≤ C) (hG:1≤ G) (hD:1≤ D) (hE:0≤ E) (hA:1≤ A):
    max 1 (E*(C*(G+max 1 (D*A))^p))≤
      (1+C)*(1+G+D+E+max 1 A)^(2*p+2):=by
  have h:E*(C*(G+max 1 (D*A))^p)≤ E*(C*(G+max 1 (D*A))^p)*D:=by
    exact le_mul_of_one_le_right (by positivity) hD
  exact (max_le_max_left 1 h).trans
    (ZcK p hC hG hD hE hA)
lemma ZVa (L:ℕ) (G D E:ℕ→ ℝ→ ℝ)
    (hG: ∀ m,zar (G m)) (hD: ∀ m,zar (D m))
    (hE: ∀ m,zar (E m)) (m:ℕ):
    zar (fun x=>zs5 L
      (fun r=>G r x) (fun r=>D r x) (fun r=>E r x) m):=
  (((za4 zero_le_one).add (hG m)).add (hD (m+L))).add (hE m)
end zae
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
local instance XiO:NormedAddCommGroup TF:=inferInstance
local instance XiP:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XiM: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XiN: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZkM
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (L:ℕ) (B K:ℕ→ ℝ→ ℝ)
    (hB: ∀ m C,1≤ C→ 1≤ B m C) (hK: ∀ m C,1≤ C→ 1≤ K m C)
    (D E:ℕ→ ℝ) (hD: ∀ m,1≤ D m) (hE: ∀ m,0≤ E m)
    (hd: ∀ m (i:A.centers) (f:Base→ A.centers→ TF) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      SR.WE.WB univ s m (D m*C) (A.zaw i (A.zdt f)))
    (he: ∀ m (f:A.centers→ SM.Base→ Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,SR.WE.WB univ s m C (f i))→
      A.TW s m (E m*C) (A.zba f)):
    ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (A.zeR*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      β=(fun m C=>max 1 (E m * B m (D (m+L)*C)))∧
      κ=(fun m C=>max 1 (E m * K m (D (m+L)*C) * D (m+L)))∧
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
  let β:ℕ→ ℝ→ ℝ:=fun m C=>max 1 (E m * B m (D (m+L)*C))
  let κ:ℕ→ ℝ→ ℝ:=fun m C=>max 1 (E m * K m (D (m+L)*C) * D (m+L))
  refine ⟨(fun f hf hb i=>hball reference href f r hr hf hb i),β,κ,rfl,rfl,?_⟩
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
local instance XwL:NormedAddCommGroup TF:=inferInstance
local instance XwM:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XwK: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZkN
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (L:ℕ) (p:ℕ→ ℕ) (c G:ℕ→ ℝ)
    (hc: ∀ m,1≤ c m) (hG: ∀ m,1≤ G m)
    (D E:ℕ→ ℝ) (hD: ∀ m,1≤ D m) (hE: ∀ m,0≤ E m)
    (hd: ∀ m (i:A.centers) (f:Base→ A.centers→ TF) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      SR.WE.WB univ s m (D m*C) (A.zaw i (A.zdt f)))
    (he: ∀ m (f:A.centers→ SM.Base→ Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,SR.WE.WB univ s m C (f i))→
      A.TW s m (E m*C) (A.zba f)):
    ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (A.zeR*r)
          (A.zaw i (A.zdt f)))∧
      ∀ {s:ℝ},0 < s→ s≤ 1→ ∀ η:ℝ,0 < η→
      ∀ μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor,
      (∀ i f,ContDiff ℝ ∞ f→ zaW univ (A.zaw i reference) (A.zeR*r) f→
        ContDiff ℝ ∞ (μ i f))→
      (∀ i m C f,1≤ C→ ContDiff ℝ ∞ f→
        zaW univ (A.zaw i reference) (A.zeR*r) f→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s m (η * zek p c G m C) (μ i f))→
      (∀ i m C D f g,1≤ C→ 0≤ D→ ContDiff ℝ ∞ f→ ContDiff ℝ ∞ g→
        zaW univ (A.zaw i reference) (A.zeR*r) f→
        zaW univ (A.zaw i reference) (A.zeR*r) g→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s (m+L) C g→
        SR.WE.WB univ s (m+L) D (f-g)→
        SR.WE.WB univ s m (zek p c G m C * η * D) (μ i f - μ i g))→
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy (A.zgj μ)))
        (zek (fun m=>2*p m+2) (fun m=>1+c m)
          (zs5 L G D E))
        (zek (fun m=>2*p m+2) (fun m=>1+c m)
          (zs5 L G D E)):=by
  have hB (m:ℕ) (C:ℝ) (_hC:1≤ C):1≤ zek p c G m C:=by
    apply one_le_mul_of_one_le_of_one_le (hc m)
    apply one_le_pow₀
    exact (hG m).trans (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 C)))
  intro r hr
  obtain ⟨hball,β,κ,hβ,hκ,hm⟩:=A.ZkM reference href L
    (zek p c G) (zek p c G) hB hB D E hD hE hd he r hr
  subst β κ
  refine ⟨hball,?_⟩
  intro s hs hs1 η hη μ hsm hv hdiff
  apply (hm hs hs1 η hη μ hsm hv hdiff).Zaz
  · intro m C hC
    simpa only [zek,zs5] using
      ZJN (p m) (zero_le_one.trans (hc m))
        (hG m) (hD (m+L)) (hE m) hC
  · intro m C hC
    simpa only [zek,zs5] using
      ZcK (p m) (zero_le_one.trans (hc m))
        (hG m) (hD (m+L)) (hE m) hC
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZIa (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (V:zah (F:=Ambient n) K) (q:ℕ):
    (zkP τ hG h K hKU 0 V q:Field n)=zbR τ G V (fun _=>0) q:=by
  induction q with
  | zero=>rfl
  | succ q ih=>
    have he:(fun p=>zfj τ G
        (zkP τ hG h K hKU 0 V q) p)=
        residual τ G (fun _=>0) (zbR τ G V (fun _=>0) q):=by
      rw [ih]
      funext p
      simp only [residual,sub_zero]
    funext p
    change (zkP τ hG h K hKU 0 V q) p -
      zeu τ G (fun _=>0)
        (fun y=>zfj τ G (zkP τ hG h K hKU 0 V q) y + 0 - 0) p=_
    simp only [add_zero,sub_zero,he]
    rw [show (zkP τ hG h K hKU 0 V q) p=
      zbR τ G V (fun _=>0) q p from congrFun ih p]
    rfl
lemma ZH7 (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (V:zah (F:=Ambient n) K) (q:ℕ):
    (zfL τ hG h K hKU 0 q V:Field n)=zbR τ G V (fun _=>0) q:=by
  rw [zFq]
  exact ZIa τ hG h K hKU V q
end SM
end SR
namespace SR
namespace RM
open SM
open JP (zah)
variable {F:RField 4} {U:Set Base}
lemma ZGw (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (q:ℕ) (b:zah (F:=ℝ) K) (v w p:Base):
    zh4 δ τ hF h K hKU 0 q b v w p=
      zob δ τ F b q v w p:=by
  have he:=ZH7 τ (zfV hF) (h.zet hF)
    K hKU (zfP δ τ hF h K hKU b) q
  change δ⁻¹ ^ 2 *
    (zav.zca
      (zcv τ (zfL τ (zfV hF) (h.zet hF)
        K hKU 0 q (zfP δ τ hF h K hKU b)) v p)
      (zcv τ (zfL τ (zfV hF) (h.zet hF)
        K hKU 0 q (zfP δ τ hF h K hKU b)) w p) -
      zav.zca (zfm τ (zc1 δ τ b F) v p)
        (zfm τ (zc1 δ τ b F) w p))=_
  rw [he]
  simp only [zob,zhQ,inv_pow]
  rfl
end RM
end SR
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P 0 G hG φ K τ s)
lemma ZG5:c.operator=0:=
  zuH c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
    c.smoothPhase τ c.e c.smoothForward c.smoothInverse c.supportChart
lemma ZEW (δ:ℝ) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG):
    c.zw1 δ q b=zhP δ τ c.realMap b q:=by
  funext y k
  unfold zw1
  rw [c.ZG5]
  exact ZGw δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) q b (zbV k) (zbW k) y
lemma Zn2 (δ:ℝ) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) (x:SM.Base):
    c.zh0 δ q b x=c.e.source.indicator
      (fun p=>zcS c.e p (zhP δ τ c.realMap b q (c.e p))) x:=by
  have hz:c.zeI δ q b=0:=by
    ext y k
    change zfo (P k) δ 0 G φ (c.zed δ q b) τ 0 y=0
    simp [zfo,zeK,conjugated]
  change c.zhk δ q b x + (zuV pI K (c.zeI δ q b)) x=_
  rw [hz]
  change c.zhk δ q b x + (0:Tensor)=_
  rw [add_zero,zMl,c.ZEW]
end zau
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
open zae RM zdV WE zbx
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    {c:zau P 0 G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
lemma zMk (d:zbM c r ρ R reference) (hρ:0 < ρ)
    (hs:0 < (s:ℝ)) (δ:ℝ) (q:ℕ) {f:SM.Base→ Tensor}
    (hf:ContDiffOn ℝ ∞ f c.e.source) (hball:zaW c.e.source reference r f):
    d.mean hρ δ q f=c.e.source.indicator
      (zj0 δ s c.realMap d.cutoff d.form c.e c.e.symm q (τ/s) f):=by
  have hamp:(d.amplitude hρ f:SM.Base→ ℝ)=
      zb0 d.cutoff (coefficient d.form c.e.symm f):=
    funext (c.zs7 d.cutoff d.form d.localBounds hρ hf hball)
  funext x
  rw [mean,c.Zn2]
  simp only [hamp]
  apply congrArg (fun a:SM.Base→ Tensor=>c.e.source.indicator a x)
  funext y
  simp only [zj0,div_mul_cancel₀ τ hs.ne']
end zbM
lemma ZJX (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C:ℕ→ ℝ),(∀ m,1≤ C m)∧
    ∀ {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
      {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {s:ℝ≥0} (c:zau P 0 G hG φ K τ s)
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ J:ℕ→ ℝ,(∀ m,1≤ J m)→
      (∀ m,ρ⁻¹≤ J m∧d.budgets.inv (m+q+2)≤ J m∧
        d.budgets.forms (m+q+2)≤ J m∧d.budgets.psi (m+q+2)≤ J m∧
        d.budgets.mode (m+q+2)≤ J m∧d.budgets.normal (m+q+2)≤ J m∧
        d.budgets.chi m≤ J m∧d.budgets.pull m≤ J m)→
      ∀ δ:ℝ,0 < δ→
      zdd univ s reference r (q+2) (zee (τ/s) (d.mean hρ δ q))
        (zek p C J) (zek p C J):=by
  obtain ⟨p,C,hC,hm⟩:=ZKh q
  refine ⟨p,C,hC,?_⟩
  intro n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 J hJ hbounds δ hδ
  have hη:0 < τ/(s:ℝ):=div_pos hτ hs
  have hη1:τ/(s:ℝ)≤ 1:=(div_le_one₀ hs).mpr hτs
  have hl:=hm d.localBounds d.budgets hs hs1 hρ J hJ hbounds δ hδ
  apply zxz uniqueDiffOn_univ hη _ _ _ hl.B_pos hl.K_pos
  · intro f _ _
    exact (c.zh0 δ q (d.amplitude hρ f)).contDiff.contDiffOn
  · intro m A f hA hf hball hbf
    have hfs:=hf.mono (subset_univ c.e.source)
    have hb:=fun x (_hx:x∈ c.e.source)=>hball x (mem_univ x)
    have hv:=hl.value _ hη hη1 m A f hA hfs hb (hbf.zcr c.e.open_source)
    have heq:=d.zMk hρ hs δ q hfs hb
    have hv':WB c.e.source s m ((τ/s)*zek p C J m A)
        (d.mean hρ δ q f):=by
      rw [heq]
      exact hv.congr (fun x hx=>indicator_of_mem hx _)
    apply hv'.zeO c.e.open_source
      ((c.zh0 δ q (d.amplitude hρ f)).tsupport_subset.trans c.supportChart)
    exact mul_nonneg hη.le (zero_le_one.trans (hl.B_pos m A hA))
  · intro m A D f g hA hD hf hg hballf hballg hbf hbg hbd
    have hfs:=hf.mono (subset_univ c.e.source)
    have hgs:=hg.mono (subset_univ c.e.source)
    have hballf':=fun x (_hx:x∈ c.e.source)=>hballf x (mem_univ x)
    have hballg':=fun x (_hx:x∈ c.e.source)=>hballg x (mem_univ x)
    have hv:=hl.difference _ hη hη1 m A D f g hA hD hfs hgs hballf' hballg'
      (hbf.zcr c.e.open_source) (hbg.zcr c.e.open_source)
      (hbd.zcr c.e.open_source)
    have heqf:=d.zMk hρ hs δ q hfs hballf'
    have heqg:=d.zMk hρ hs δ q hgs hballg'
    have hv':WB c.e.source s m (zek p C J m A*(τ/s)*D)
        (d.mean hρ δ q f-d.mean hρ δ q g):=by
      rw [heqf,heqg]
      exact hv.congr (fun x hx=>by simp only [Pi.sub_apply,indicator_of_mem hx])
    have hsupport:tsupport (d.mean hρ δ q f-d.mean hρ δ q g) ⊆ c.e.source:=
      (tsupport_sub _ _).trans (union_subset
        ((c.zh0 δ q (d.amplitude hρ f)).tsupport_subset.trans c.supportChart)
        ((c.zh0 δ q (d.amplitude hρ g)).tsupport_subset.trans c.supportChart))
    exact hv'.zeO c.e.open_source hsupport
      (mul_nonneg (mul_nonneg (zero_le_one.trans (hl.K_pos m A hA)) hη.le) hD)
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
open zae RM zdV WE zbx
lemma ZJY (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C:ℕ→ ℝ),(∀ m,1≤ C m)∧
    ∀ {ι:Type*} [Fintype ι] {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
      {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
      {K:ι→ Compacts Base} {s:ℝ≥0}
      (c: ∀ i,zau P 0 G hG (φ i) (K i) τ s)
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d: ∀ i,zbM (c i) r ρ R reference),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ J:ℕ→ ℝ,(∀ m,1≤ J m)→ (∀ m,(Fintype.card ι:ℝ)≤ J m)→
      (∀ i m,ρ⁻¹≤ J m∧(d i).budgets.inv (m+q+2)≤ J m∧
        (d i).budgets.forms (m+q+2)≤ J m∧(d i).budgets.psi (m+q+2)≤ J m∧
        (d i).budgets.mode (m+q+2)≤ J m∧(d i).budgets.normal (m+q+2)≤ J m∧
        (d i).budgets.chi m≤ J m∧(d i).budgets.pull m≤ J m)→
      ∀ δ:ℝ,0 < δ→
      zdd univ s reference r (q+2)
        (zee (τ/s) (zez d hρ δ q))
        (zek p C J) (zek p C J):=by
  classical
  obtain ⟨p,C,hC,hm⟩:=ZJX q
  refine ⟨fun m=>p m+1,fun m=>1+C m,fun m=>by linarith [hC m],?_⟩
  intro ι _ n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 J hJ hcard hb δ hδ
  have hlocal (i:ι):=hm (c i) (d i) hρ hτ hs hτs hs1 J hJ (hb i) δ hδ
  have hfamily:=ZJ5 uniqueDiffOn_univ hs.le
    (reference:=reference) (r:=r) (L:=q+2) (Finset.univ:Finset ι)
    (fun i=>zee (τ/s) ((d i).mean hρ δ q)) p C J
    (fun m=>zero_le_one.trans (hC m)) hJ (by simpa using hcard)
    (fun i _=>hlocal i)
  have he:zee (τ/s) (zez d hρ δ q)=
      (fun θ f x=> ∑ i∈ (Finset.univ:Finset ι),
        zee (τ/s) ((d i).mean hρ δ q) θ f x):=by
    funext θ f x k
    simp [zee,zez,Finset.mul_sum]
  rw [he]
  exact hfamily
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
open zae RM WE zbx
public def zjZ (q:ℕ) (H B:ℕ→ ℝ) (m:ℕ):ℝ:=
  1+H m+B (m+q+2)+B m
lemma ZEy (q:ℕ) (H B:ℕ→ ℝ→ ℝ)
    (hH: ∀ m,zar (H m)) (hB: ∀ m,zar (B m))
    (m:ℕ):zar (fun x=>
      zjZ q (fun k=>H k x) (fun k=>B k x) m):=
  (((za4 zero_le_one).add (hH m)).add (hB (m+q+2))).add (hB m)
lemma ZKk (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C:ℕ→ ℝ),(∀ m,1≤ C m)∧
    ∀ {ι:Type*} [Fintype ι] {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
      {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
      {K:ι→ Compacts Base} {s:ℝ≥0}
      (c: ∀ i,zau P 0 G hG (φ i) (K i) τ s)
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d: ∀ i,zbM (c i) r ρ R reference),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ H B:ℕ→ ℝ,(∀ m,1≤ H m)→ (∀ m,0≤ B m)→
      (∀ m,(Fintype.card ι:ℝ)≤ H m∧ρ⁻¹≤ H m)→
      (∀ i m,(d i).budgets.inv m≤ B m∧(d i).budgets.chi m≤ B m∧
        (d i).budgets.forms m≤ B m∧(d i).budgets.pull m≤ B m∧
        (d i).budgets.psi m≤ B m∧(d i).budgets.normal m≤ B m∧
        (d i).budgets.mode m≤ B m)→
      ∀ δ:ℝ,0 < δ→ zdd univ s reference r (q+2)
        (zee (τ/s) (zez d hρ δ q))
        (zek p C (zjZ q H B))
        (zek p C (zjZ q H B)):=by
  obtain ⟨p,C,hC,hmean⟩:=ZJY q
  refine ⟨p,C,hC,?_⟩
  intro ι _ n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 H B hH hB hHB hb δ hδ
  have henv (m:ℕ):1≤ zjZ q H B m∧
      H m≤ zjZ q H B m∧
      B (m+q+2)≤ zjZ q H B m∧
      B m≤ zjZ q H B m:=by
    dsimp [zjZ]
    have h₀:=hB m
    have h₁:=hB (m+q+2)
    have h₂:=hH m
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  apply hmean c d hρ hτ hs hτs hs1 (zjZ q H B)
    (fun m=>(henv m).1) (fun m=>(hHB m).1.trans (henv m).2.1) _ δ hδ
  intro i m
  obtain ⟨hi,hχ,hQ,hpull,hψ,hn,hm⟩:=hb i (m+q+2)
  obtain ⟨_,hχ₀,_,hpull₀,_,_,_⟩:=hb i m
  exact ⟨(hHB m).2.trans (henv m).2.1,
    hi.trans (henv m).2.2.1,hQ.trans (henv m).2.2.1,
    hψ.trans (henv m).2.2.1,hm.trans (henv m).2.2.1,
    hn.trans (henv m).2.2.1,hχ₀.trans (henv m).2.2.2,hpull₀.trans (henv m).2.2.2⟩
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE zbx
local instance Xw9:NormedAddCommGroup TF:=inferInstance
local instance Xxa:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xw8: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZJ2 (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C D E:ℕ→ ℝ),
      (∀ m,1≤ C m)∧(∀ m,1≤ D m)∧(∀ m,0≤ E m)∧
    ∀ (reference: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (reference x))→
    ∀ r:ℝ,0≤ r→ ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
      {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
      {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {ρ R:ℝ}
      (d: ∀ i j,zbM (c i j) (A.zeR*r) ρ R (A.zaw i reference)),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ H B:ℕ→ ℝ,(∀ m,1≤ H m)→ (∀ m,0≤ B m)→
      (∀ i m,(Fintype.card (ι i):ℝ)≤ H m∧ρ⁻¹≤ H m)→
      (∀ i j m,(d i j).budgets.inv m≤ B m∧(d i j).budgets.chi m≤ B m∧
        (d i j).budgets.forms m≤ B m∧(d i j).budgets.pull m≤ B m∧
        (d i j).budgets.psi m≤ B m∧(d i j).budgets.normal m≤ B m∧
        (d i j).budgets.mode m≤ B m)→
      ∀ δ:ℝ,0 < δ→ zdd univ s (A.zaC reference) r (q+2)
        (zee (τ/s) (A.zfy
          (A.zgj (fun i=>zez (d i) hρ δ q))))
        (zek (fun m=>2*p m+2) (fun m=>1+C m)
          (zs5 (q+2) (zjZ q H B) D E))
        (zek (fun m=>2*p m+2) (fun m=>1+C m)
          (zs5 (q+2) (zjZ q H B) D E)):=by
  classical
  obtain ⟨p,C,hC,hmean⟩:=ZKk q
  choose D hD hd using A.zHh
  choose E hE he using A.zk3
  refine ⟨p,C,D,E,hC,hD,hE,?_⟩
  intro reference href r hr ι _ n P G hG φ K τ s c ρ R d hρ hτ hs hτs hs1 H B hH hB hHB hb δ hδ
  have henv (m:ℕ):1≤ zjZ q H B m:=by
    dsimp [zjZ]
    linarith [hH m,hB m,hB (m+q+2)]
  have hlocal (i:A.centers):=hmean (c i) (d i) hρ hτ hs hτs hs1 H B hH hB (hHB i) (hb i) δ hδ
  have hg:=(A.ZkN reference href (q+2) p C
    (zjZ q H B) hC henv D E hD hE hd he r hr).2 (s:=(s:ℝ))
  have hη:0 < τ/(s:ℝ):=div_pos hτ hs
  have hη1:τ/(s:ℝ)≤ 1:=(div_le_one₀ hs).mpr hτs
  apply hg hs hs1 (τ/s) hη (fun i=>zez (d i) hρ δ q)
  · intro i f hf hball
    have hh:=(hlocal i).smooth (τ/s) hη hη1 f hf.contDiffOn hball
    rw [zlw hη.ne'] at hh
    exact contDiffOn_univ.mp hh
  · intro i m C₀ f hC₀ hf hball hbf
    have hh:=(hlocal i).value (τ/s) hη hη1 m C₀ f hC₀ hf.contDiffOn hball hbf
    rwa [zlw hη.ne'] at hh
  · intro i m C₀ D₀ f g hC₀ hD₀ hf hg hballf hballg hbf hbg hdiff
    have hh:=(hlocal i).difference (τ/s) hη hη1 m C₀ D₀ f g hC₀ hD₀
      hf.contDiffOn hg.contDiffOn hballf hballg hbf hbg hdiff
    rwa [zlw hη.ne'] at hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zae RM WE zbx
open JP (Base)
local instance Xys:NormedAddCommGroup TF:=inferInstance
local instance Xyt:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xyq: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xyr: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZKD (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m)) (steps:ℕ):
    ∃ d:ℕ,∃ E:ℝ,1≤ E∧ ∀ x:ℝ,1≤ x→
      ∀ {s:ℝ},0 < s→ ∀ reference f: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (f y))→
      ∀ r₀ r:ℝ,r₀ < r→
      (∀ y,‖A.zaC f y-A.zaC reference y‖ ≤ r₀)→
      (∀ m,1≤ H m x)→ (∀ m,A.TW s m (H m x) f)→
      ∀ η:ℝ,0 < η→ η≤ min 1 ((r-r₀)/(2*(E*x^d)))→
      ∀ T:(∀ y:M,CT y)→ ∀ y:M,CT y,
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy T))
        (zek p C (fun m=>G m x))
        (zek p C (fun m=>G m x))→
      ∀ j≤ steps,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun y=>TotalSpace.mk' TF y (A.zfz f T j y))∧
        zaW univ (A.zaC reference) r (A.zaC (A.zfz f T j))∧
        (∀ m,A.TW s m (zxn L p C G H j m x)
          (A.zfz f T j))∧
        (∀ m,A.TW s m (zFI L p C G H j m x*η^(j+1))
          (A.zfz f T j+T (A.zfz f T j)-f)):=by
  obtain ⟨d,E,hE,hvalue⟩:=ZcN L p C G H hC hG hH steps
  refine ⟨d,E,hE,?_⟩
  intro x hx s hs reference f hf r₀ r hgap hnear hH1 hbound η hη hsmall T hT j hj
  have henc:=A.zop hf
  have hh:=zXi uniqueDiffOn_univ hs.le hgap hT hH1 henc.contDiffOn
    (fun y _=>hnear y)
    (fun m=>A.zk1 hf hs (zero_le_one.trans (hH1 m)) (hbound m)) steps
    (mul_pos (zero_lt_one.trans_le hE) (pow_pos (zero_lt_one.trans_le hx) d)) (hvalue x hx)
  obtain ⟨ha,hb,hc,hd⟩:=hh.2 η hη hsmall j hj
  rw [znt hη.ne'] at ha hb hc hd
  rw [zlw hη.ne'] at hd
  have htrial:ContDiff ℝ ∞ (zfc (A.zaC f) (A.zfy T) j):=
    contDiffOn_univ.mp ha
  have hη1:η≤ 1:=hsmall.trans (min_le_left _ _)
  have hmean:ContDiff ℝ ∞ (A.zfy T
      (zfc (A.zaC f) (A.zfy T) j)):=by
    have h:=hT.smooth η hη hη1 _ ha hb
    rw [zlw hη.ne'] at h
    exact contDiffOn_univ.mp h
  have hres:ContDiff ℝ ∞ (A.zaC
      (A.zfz f T j+T (A.zfz f T j)-f)):=by
    rw [A.zHa]
    exact (htrial.add hmean).sub henc
  refine ⟨A.zxX htrial,?_,?_,?_⟩
  · rw [A.zvk]
    exact hb
  · intro m
    apply A.zG9 (by rw [A.zvk]; exact htrial) hs.le
      (zero_le_one.trans (znk hH1 hT.B_pos j m))
    rw [A.zvk]
    exact hc m
  · intro m
    apply A.zG9 hres hs.le
      (mul_nonneg (zzr hH1 hT.B_pos hT.K_pos j m) (pow_nonneg hη.le _))
    rw [A.zHa]
    exact hd m
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae RM
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma ZJ4 (q:ℕ) (B H Y:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hH: ∀ m,zar (H m))
    (hY: ∀ m,zar (Y m)):
    ∃ e:ℕ,∃ E:ℝ,∃ S T:ℕ→ ℝ→ ℝ,1≤ E∧
      (∀ m,zar (S m))∧(∀ m,zar (T m))∧
    ∀ x:ℝ,1≤ x→
    ∀ (reference: ∀ y:M,CT y),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (reference y))→
    ∀ r:ℝ,0 < r→ ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
      {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
      {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {ρ R:ℝ}
      (d: ∀ i j,zbM (c i j) (A.zeR*r) ρ R
        (A.zaw i reference)),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,1≤ H m x)→ (∀ m,1≤ Y m x)→
      (∀ i m,(Fintype.card (ι i):ℝ)≤ H m x∧ρ⁻¹≤ H m x)→
      (∀ i j m,(d i j).budgets.inv m≤ B m x∧(d i j).budgets.chi m≤ B m x∧
        (d i j).budgets.forms m≤ B m x∧(d i j).budgets.pull m≤ B m x∧
        (d i j).budgets.psi m≤ B m x∧(d i j).budgets.normal m≤ B m x∧
        (d i j).budgets.mode m≤ B m x)→
      (τ/s)≤ min 1 ((r-r/2)/(2*(E*x^e)))→
      ∀ f: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (f y))→
      (∀ y v w,f y v w=f y w v)→
      (∀ y,‖A.zaC f y-A.zaC reference y‖ ≤ r/2)→
      (∀ m,A.TW s m (Y m x) f)→
      ∀ δ:ℝ,0 < δ→ ∃ u: ∀ y:M,CT y,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun y=>TotalSpace.mk' TF y (u y))∧
        (∀ y v w,u y v w=u y w v)∧
        zbx.zaW univ (A.zaC reference) r (A.zaC u)∧
        (∀ i,zbx.zaW univ (A.zaw i reference)
          (A.zeR*r) (A.zaw i u))∧
        (∀ m,A.TW s m (S m x) u)∧
        (∀ m,A.TW s m (T m x*(τ/s)^(q+1))
          (u+A.zgj (fun i=>zez (d i) hρ δ q) u-f)):=by
  classical
  obtain ⟨p,C,D,E,hC,hD,hE,hmean⟩:=A.ZJ2 q
  let p':=fun m=>2*p m+2
  let C':=fun m=>1+C m
  let Z:=fun m x=>zs5 (q+2)
    (zjZ q (fun j=>H j x) (fun j=>B j x)) D E m
  have hC' (m:ℕ):0≤ C' m:=by dsimp [C']; linarith [hC m]
  have hZ (m:ℕ):zar (Z m):=
    ZVa (q+2)
      (fun m x=>zjZ q (fun j=>H j x) (fun j=>B j x) m)
      (fun m _=>D m) (fun m _=>E m)
      (ZEy q H B hH hB)
      (fun m=>za4 (zero_le_one.trans (hD m)))
      (fun m=>za4 (hE m)) m
  obtain ⟨e,A₀,hA₀,htrial⟩:=A.ZKD (q+2) p' C' Z Y hC' hZ hY q
  let S:=zxn (q+2) p' C' Z Y q
  let T:=zFI (q+2) p' C' Z Y q
  have hS (m:ℕ):zar (S m):=
    zFK (q+2) p' C' Z Y hC' hZ hY q m
  have hT (m:ℕ):zar (T m):=
    ZJM (q+2) p' C' Z Y hC' hZ hY q m
  refine ⟨e,A₀,S,T,hA₀,hS,hT,?_⟩
  intro x hx reference href r hr ι _ n P G hG φ K τ s c ρ R d hρ hτ hs hτs hs1
    hHx hYx hcard hbud hsmall f hf hsym hnear hsize δ hδ
  have hBx (m:ℕ):0≤ B m x:=by
    obtain ⟨_,_,_,hh⟩:=hB m
    exact (hh x hx).1
  let μ:=A.zgj (fun i=>zez (d i) hρ δ q)
  have hm:=hmean reference href r hr.le d hρ hτ hs hτs hs1
    (fun m=>H m x) (fun m=>B m x) hHx hBx hcard hbud δ hδ
  have ht:=htrial x hx hs reference f hf (r/2) r (by linarith)
    hnear hYx hsize (τ/s) (div_pos hτ hs) hsmall μ hm q le_rfl
  let u:=A.zfz f μ q
  have hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun y=>TotalSpace.mk' TF y (u y)):=ht.1
  have hb:=ht.2.1
  have hlocal (i:A.centers):=A.zPR reference href
    (A.zaC u) r hr.le (A.zop hu) hb i
  simp only [A.zlC] at hlocal
  exact ⟨u,hu,A.zPK f μ hsym
    (fun v _=>A.zH7 _ v) q,hb,hlocal,ht.2.2.1,ht.2.2.2⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zae
open SM RM zai WE
lemma ZKd:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {F:RField 4} {U:Set Base},ContDiff ℝ ∞ F→ ∀ hU:IsOpen U,
    ∀ {ξ:Base} (hξ:ξ≠ 0) {s:ℝ},0 < s→ s≤ 1→
    ∀ (ψ:Base→ ℝ) (Q:Tensor→L[ℝ] ℝ) (B P:ℕ→ ℝ),
      (∀ m,1≤ B m)→ (∀ m,1≤ P m)→
      (∀ m,‖ξ‖ ≤ B m∧‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B m∧
        ‖Q‖ ≤ B m∧
        (∀ j≤ m+2,WB U 1 j (B m/s^(j-2)) F)∧
        (∀ x∈ U,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B m)∧
        (∀ x∈ U,‖zaF (zak F x) (-ξ.2,ξ.1)‖⁻¹≤ B m))→
      (∀ x∈ U,Function.Injective (fderiv ℝ F x))→
      (∀ x∈ U,Good (zak F x) ξ)→
      (∀ m,WB (zby ξ hξ U hU).target s m (P m) ψ)→
      ∃ d:Budgets U (zby ξ hξ U hU).target s
        (F ∘ (zby ξ hξ U hU).symm) ψ (fun _=>Q)
        (zby ξ hξ U hU) (zby ξ hξ U hU).symm,
        ∀ m,d.inv m≤ zhN p A B P m∧
          d.chi m≤ zhN p A B P m∧
          d.forms m≤ zhN p A B P m∧
          d.pull m≤ zhN p A B P m∧
          d.psi m≤ zhN p A B P m∧
          d.normal m≤ zhN p A B P m∧
          d.mode m≤ zhN p A B P m:=by
  classical
  choose p A hA hframe using fun m=>ZcU m
  refine ⟨p,A,hA,?_⟩
  intro F U hF hU ξ hξ s hs hs1 ψ Q B P hB hP hb hImm hgood hψ
  have hset:(zbf ξ hξ) '' U=(zbf ξ hξ).symm ⁻¹' U:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(zbf ξ hξ).symm x,hx,(zbf ξ hξ).apply_symm_apply x⟩
  let C:=fun m=>A m*(B m)^(p m)
  have hC (m:ℕ):1≤ C m:=
    one_le_mul_of_one_le_of_one_le (hA m) (one_le_pow₀ (hB m))
  have hf (m:ℕ):=hframe m hF hU hξ hs hs1 (hB m)
    (hb m).1 (hb m).2.1 (hb m).2.2.2.1 hImm hgood (hb m).2.2.2.2.1 (hb m).2.2.2.2.2
  have hc: ∀ m,zbX
      (fun x=>complexify ((F ∘ (zby ξ hξ U hU).symm) x))
      (zby ξ hξ U hU).target s m (C m):=by
    intro m
    simpa only [zL1,zL0,hset,Function.comp_def] using (hf m).1
  have hn: ∀ m,WB (zby ξ hξ U hU).target s m (C m)
      (zdb (F ∘ (zby ξ hξ U hU).symm)):=by
    intro m
    simpa only [zL1,zL0,hset,Function.comp_def] using (hf m).2
  let d:=ZDh hU hξ s (F ∘ (zby ξ hξ U hU).symm)
    ψ Q C C P hC hC hP hc hn hψ
  refine ⟨d,?_⟩
  intro m
  have hB0:0≤ B m:=zero_le_one.trans (hB m)
  have hP0:0≤ P m:=zero_le_one.trans (hP m)
  have hC0:0≤ C m:=zero_le_one.trans (hC m)
  have hξB:=(hb m).1
  have hiB:=(hb m).2.1
  have hQB:=(hb m).2.2.1
  have hsq:‖ξ‖^2≤ (B m)^2:=pow_le_pow_left₀ (norm_nonneg ξ) hξB 2
  change max 1 ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ _∧
    max 1 (2*‖ξ‖)≤ _∧max 1 ‖Q‖ ≤ _∧max 1 (16*‖ξ‖^2)≤ _∧
    P m≤ _∧C m≤ _∧C m≤ _
  unfold zhN
  change _≤ 1+3*B m+16*(B m)^2+P m+C m∧_
  refine ⟨max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),by nlinarith [sq_nonneg (B m)],by nlinarith [sq_nonneg (B m)],by nlinarith [sq_nonneg (B m)]⟩
end zae
end SR
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Manifold
open scoped ContDiff Manifold Topology NNReal BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zbj WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZAw:
    ∃ P:ℕ→ ℝ,(∀ m,1≤ P m)∧ ∀ (i:A.centers)
      {a:Finset Index} {z:ℝ} (hz:0 < z),z≤ 1→
      ∀ hcover:(zad (A.zan i):Set SM.Base) ⊆
        zcN a (z^6),
      ∀ (k:Index) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ w:ℝ,1≤ w→ ∀ m,
      WE.WB univ s m (P m/z^(6*m))
        (w⁻¹ • A.ztY i (pow_pos hz 6) hcover k):=by
  classical
  obtain ⟨C,hC,hcut⟩:=ZgS
  let B:=fun m=>1+∑ i:A.centers,
    zal (zad (A.zan i)) 1 m (A.zer i)
  have hB (m:ℕ):1≤ B m:=le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _=>apply_nonneg _ _)
  have hb (i:A.centers) (m:ℕ):
      WE.WB univ 1 m (B m) (A.zer i):=by
    apply (zdl 1 m (A.zer i)).mono_const
    have hh:zal (zad (A.zan i)) 1 m
        (A.zer i)≤ ∑ j:A.centers,
          zal (zad (A.zan j)) 1 m
            (A.zer j):=
      Finset.single_le_sum (fun j _=>show 0≤
        zal (zad (A.zan j)) 1 m
          (A.zer j) from apply_nonneg _ _) (Finset.mem_univ i)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨fun m=>C m*B m,fun m=>one_le_mul_of_one_le_of_one_le (hC m) (hB m),?_⟩
  intro i a z hz hz1 hcover k s hs hs1 w hw m
  have hraw:=(hcut (A.zer i) (pow_pos hz 6)
    (pow_le_one₀ hz.le hz1) hcover B (fun m=>zero_le_one.trans (hB m)) (hb i) k m).zdg
      s.coe_nonneg hs1
  have he:(A.ztY i (pow_pos hz 6) hcover k:SM.Base→ ℝ)=
      zvf (A.zer i) (pow_pos hz 6) hcover k:=rfl
  have hraw':WE.WB univ s m (C m*B m/z^(6*m))
      (A.ztY i (pow_pos hz 6) hcover k):=by
    simpa only [he,pow_mul] using hraw
  have hbound: |w⁻¹| ≤ 1:=by
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw))]
    exact inv_le_one_of_one_le₀ hw
  have hh:=hraw'.const_smul uniqueDiffOn_univ
    (A.ztY i (pow_pos hz 6) hcover k).contDiff.contDiffOn w⁻¹
  apply hh.mono_const
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hbound
    (div_nonneg (mul_nonneg (zero_le_one.trans (hC m)) (zero_le_one.trans (hB m)))
      (pow_nonneg hz.le _))
end SmoothingAtlas
end FS
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
namespace zau
variable {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
public def zFf (c:zau za8 0 G hG φ K τ s)
    (U:Set Base) (hU:IsOpen U) (hKU:(K:Set Base) ⊆ U):
    zau za8 0 G hG φ K τ s where
  U:=U
  O:=univ
  openU:=hU
  openO:=isOpen_univ
  smoothP:=fun _ j=>Fin.elim0 j
  mapsG:=mapsTo_univ _ _
  supportU:=hKU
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
  coefficients:=c.coefficients
  polynomial:=by
    intro m Z
    rw [zuH]
    simp
end zau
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
open WE zae
lemma ZWN
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
    (c:zau za8 0 G hG φ K τ s)
    {U:Set Base} (hU:IsOpen U) (K₀:Compacts Base)
    (hUK:U ⊆ K₀) (hKU:(K:Set Base) ⊆ U)
    (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (ψ:zah (F:=ℝ) c.zbG)
    (Q:SM.Base→ Tensor→L[ℝ] ℝ)
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (loc:zdu c.e.source c.e.target s r ρ R reference
      c.realMap ψ Q c.e c.e.symm)
    (b:Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (Pjet:ℕ→ ℝ) (hPjet: ∀ m,0≤ Pjet m)
    (hpref: ∀ m j,j≤ m+2→ WB U 1 j
      (Pjet m/(s:ℝ)^(j-2)) G):
    ∃ d:zbM (c.zFf U hU hKU) r ρ R reference,
      d.cutoff=ψ∧d.form=Q∧
      d.budgets.inv=b.inv∧d.budgets.chi=b.chi∧
      d.budgets.forms=b.forms∧d.budgets.pull=b.pull∧
      d.budgets.psi=b.psi∧d.budgets.normal=b.normal∧d.budgets.mode=b.mode:=by
  classical
  choose D hD hd using fun m=>zts hU K₀ hUK m
  have hφ (v:Fin 2):ContDiff ℝ ∞ (fun x=>fderiv ℝ φ x (cvV v)):=
    (c.smoothPhase.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
  choose A hA ha using fun (m:ℕ) (v:Fin 2)=>zeX
    hU isOpen_univ K₀.isCompact hUK (subset_univ _) (hφ v).contDiffOn m
  let B:=fun m=>D m+Pjet m
  let F:=fun m=> ∑ v:Fin 2,A m v
  refine ⟨{
    cutoff:=ψ
    form:=Q
    localBounds:=loc
    budgets:=b
    compactJets:=lowJet G '' (K₀:Set Base)
    compact:=K₀.isCompact.image (zep hG).continuous
    subsetDomain:=subset_univ _
    mapsJets:=fun x hx=>⟨x,hUK hx,rfl⟩
    B:=B
    F:=F
    oneLEB:=fun m=>(hD m).trans (le_add_of_nonneg_right (hPjet m))
    nonnegF:=fun m=>Finset.sum_nonneg (fun v _=>zero_le_one.trans (hA m v))
    jetsBound:= ?_
    phaseBound:= ?_
  },rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro m
    change WB U s (m+zat za8) (B m) (lowJet G)
    simpa only [zk2,Nat.add_zero] using
      hd m G hG s (Pjet m) hs hs1 (hPjet m) (hpref m)
  · intro m v
    change WB U s (m+zat za8) (F m)
      (fun x=>fderiv ℝ φ x (cvV v))
    have hv:A m v≤ F m:=Finset.single_le_sum
      (fun w _=>zero_le_one.trans (hA m w)) (Finset.mem_univ v)
    simpa only [zk2,Nat.add_zero] using
      (ha m v s s.coe_nonneg hs1).mono_const hv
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
open WE zae RM zai
lemma ZKc:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
      (c:zau za8 0 G hG φ K τ s)
      {U:Set SM.Base} (hU:IsOpen U) {ξ:SM.Base} (hξ:ξ≠ 0),
      c.e=zby ξ hξ U hU→
      ∀ {U₀:Set Base} (hU₀:IsOpen U₀) (K₀:Compacts Base),
      U₀ ⊆ K₀→ ∀ hKU₀:(K:Set Base) ⊆ U₀,0 < (s:ℝ)→ s≤ 1→
      ∀ (ψ:zah (F:=ℝ) c.zbG) (Q:Tensor→L[ℝ] ℝ)
        {r ρ R:ℝ} {reference:SM.Base→ Tensor},
      (∀ x∈ U,ρ+‖Q‖*r≤ Q (reference x)∧Q (reference x)≤ R-‖Q‖*r)→
      (∀ x∈ U,Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ U,Good (zak (G ∘ pI.symm) x) ξ)→
      ∀ B P Pjet:ℕ→ ℝ,(∀ m,1≤ B m)→ (∀ m,1≤ P m)→
      (∀ m,0≤ Pjet m)→
      (∀ m,‖ξ‖ ≤ B m∧‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B m∧
        ‖Q‖ ≤ B m∧
        (∀ j≤ m+2,WB U 1 j (B m/(s:ℝ)^(j-2))
          (G ∘ pI.symm))∧
        (∀ x∈ U,‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ B m)∧
        (∀ x∈ U,‖zaF (zak (G ∘ pI.symm) x)
          (-ξ.2,ξ.1)‖⁻¹≤ B m))→
      (∀ m,WB c.e.target s m (P m) ψ)→
      (∀ m j,j≤ m+2→ WB U₀ 1 j (Pjet m/(s:ℝ)^(j-2)) G)→
      ∃ d:zbM (c.zFf U₀ hU₀ hKU₀)
          r ρ R reference,
        d.cutoff=ψ∧d.form=(fun _=>Q)∧
        ∀ m,d.budgets.inv m≤ zhN p A B P m∧
          d.budgets.chi m≤ zhN p A B P m∧
          d.budgets.forms m≤ zhN p A B P m∧
          d.budgets.pull m≤ zhN p A B P m∧
          d.budgets.psi m≤ zhN p A B P m∧
          d.budgets.normal m≤ zhN p A B P m∧
          d.budgets.mode m≤ zhN p A B P m:=by
  obtain ⟨p,A,hA,hbudgets⟩:=ZKd
  refine ⟨p,A,hA,?_⟩
  intro G hG φ K τ s c U hU ξ hξ hce U₀ hU₀ K₀ hU₀K hKU₀ hs hs1
    ψ Q r ρ R reference hmargin hImm hgood B P Pjet hB hP hPjet hb hψ hpref
  have hGc:ContDiff ℝ ∞ (G ∘ pI.symm):=
    hG.comp pI.symm.contDiff
  have hψ': ∀ m,WB (zby ξ hξ U hU).target s m (P m) ψ:=by
    simpa only [hce] using hψ
  obtain ⟨b,hb⟩:=hbudgets hGc hU hξ hs hs1 ψ Q B P hB hP hb hImm hgood hψ'
  have loc:zdu c.e.source c.e.target s r ρ R reference
      c.realMap ψ (fun _=>Q) c.e c.e.symm:=by
    simpa only [hce,zAa,zau.realMap] using
      ZDm hGc hU hξ hImm hgood ψ.contDiff Q hmargin
  let b':Budgets c.e.source c.e.target s c.realMap ψ (fun _=>Q) c.e c.e.symm:={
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
    inv_bound:=by simpa only [hce] using b.inv_bound
    chi_bound:=by simpa only [hce,zAa] using b.chi_bound
    psi_bound:=by simpa only [hce] using b.psi_bound
    normal_bound:=by simpa only [hce,zau.realMap] using b.normal_bound
    mode_bound:=by simpa only [hce,zau.realMap] using b.mode_bound
    forms_bound:=by simpa only [hce] using b.forms_bound
    pull_bound:=by simpa only [hce,zAa] using b.pull_bound
  }
  obtain ⟨d,hcut,hform,hi,hχ,hQ,hpull,hpsi,hn,hm⟩:=
    ZWN c hU₀ K₀ hU₀K hKU₀ hs hs1 ψ (fun _=>Q)
      loc b' Pjet hPjet hpref
  refine ⟨d,hcut,hform,?_⟩
  intro m
  rw [hi,hχ,hQ,hpull,hpsi,hn,hm]
  exact hb m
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
open WE zae RM zai
lemma ZKe:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
      {U:Set SM.Base} (hU:IsOpen U)
      {ξ:SM.Base} (hξ:ξ≠ 0)
      {φ:Base→ ℝ} (_hφ:ContDiff ℝ ∞ φ)
      (_hphase:zaB φ=za5 ξ),
      (zad K:Set SM.Base) ⊆ U→
      (∀ x∈ U,Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ U,Good (zak (G ∘ pI.symm) x) ξ)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m,‖ξ‖ ≤ B m∧‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B m∧
        (∀ j≤ m+3,WB U 1 j (B m/(s:ℝ)^(j-2))
          (G ∘ pI.symm))∧
        (∀ x∈ U,‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ B m)∧
        (∀ x∈ U,‖zaF (zak (G ∘ pI.symm) x)
          (-ξ.2,ξ.1)‖⁻¹≤ B m))→
      ∃ c:zau za8 0 G hG φ K τ s,
        c.e=zby ξ hξ U hU∧
        (∀ m,c.C m=A m*(B m)^(p m))∧
        (∀ m,c.D m=0)∧(∀ m,c.J m=1+2*B m):=by
  classical
  choose p A hA hframe using fun m=>ZcU (m+1)
  refine ⟨p,A,hA,?_⟩
  intro G hG K U hU ξ hξ φ hφ hphase hKU hImm hgood τ s hs hs1 B hB hb
  let e:=zby ξ hξ U hU
  have hsmooth:=zh3 ξ hξ U hU
  have hF:ContDiff ℝ ∞ (G ∘ pI.symm):=
    hG.comp pI.symm.contDiff
  have hdom:=zZF hF hU hξ hImm hgood
  have hset:(zbf ξ hξ) '' U=(zbf ξ hξ).symm ⁻¹' U:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(zbf ξ hξ).symm x,hx,(zbf ξ hξ).apply_symm_apply x⟩
  have hc (m:ℕ):SM.zbX
      (fun x=>complexify (G (pI.symm (e.symm x))))
      e.target s (m+1) (A m*(B m)^(p m)):=by
    obtain ⟨hξB,hiB,hpref,hgram,hnormal⟩:=hb m
    have hpref': ∀ j≤ (m+1)+2,WB U 1 j (B m/(s:ℝ)^(j-2))
        (G ∘ pI.symm):=by
      intro j hj
      exact hpref j (by omega)
    have hh:=(hframe m hF hU hξ hs hs1 (hB m) hξB hiB hpref' hImm hgood hgram hnormal).1
    simpa only [e,zL1,zL0,hset,Function.comp_def] using hh
  have hC (m:ℕ):0≤ A m*(B m)^(p m):=
    mul_nonneg (zero_le_one.trans (hA m)) (pow_nonneg (zero_le_one.trans (hB m)) _)
  have hJ (m:ℕ):1≤ 1+2*B m:=by linarith [hB m]
  have hj (m j:ℕ) (hj:1≤ j) (_hjm:j≤ m) (x:SM.Base)
      (hx:x∈ e.source):‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ 1+2*B m:=by
    exact (zZE hξ hU hj hx).trans (by linarith [(hb m).1])
  let c:=Zix hG K hφ e hsmooth.1 hsmooth.2 hKU
    (fun x _=>by rw [hphase]; rfl) hdom τ s (fun m=>A m*(B m)^(p m))
      (fun m=>1+2*B m) hC hJ hc hj
  exact ⟨c,rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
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
open WE zae RM zai
private lemma zL2 (ξ x:SM.Base):
    zaz (za5 ξ) x=ξ:=by
  unfold zaz
  rw [(za5 ξ).hasFDerivAt.fderiv]
  ext <;> simp [zg6,SM.dx,SM.dy]
lemma ZKC:
    ∃ (p p':ℕ→ ℕ) (C C':ℕ→ ℝ),(∀ m,1≤ C m)∧(∀ m,1≤ C' m)∧
    ∀ {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
      {ξ:SM.Base} (hξ:ξ≠ 0)
      {W:Set SM.Base} (_hW:IsOpen W)
      (_hKW:(zad K:Set SM.Base) ⊆ W)
      {U₀:Set Base} (_hU₀:IsOpen U₀) (K₀:Compacts Base)
      (_hU₀K:U₀ ⊆ K₀) (_hKU₀:(K:Set Base) ⊆ U₀)
      {D:ℝ} (_hD:0 < D),
      (∀ x∈ (zad K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (zad K:Set SM.Base),
        Good (zak (G ∘ pI.symm) x) ξ)→
      (∀ x∈ (zad K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      (∀ x∈ (zad K:Set SM.Base),
        ‖zaF (zak (G ∘ pI.symm) x)
          (-ξ.2,ξ.1)‖⁻¹≤ D)→
      ∀ (Q:Tensor→L[ℝ] ℝ) {r ρ R:ℝ} {reference:SM.Base→ Tensor},
      (∀ x∈ W,ρ+‖Q‖*r≤ Q (reference x)∧Q (reference x)≤ R-‖Q‖*r)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B P:ℕ→ ℝ,(∀ m,1≤ B m)→ (∀ m,1≤ P m)→
      (∀ m,2*D≤ B m∧‖ξ‖ ≤ B m∧
        ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B m∧‖Q‖ ≤ B m)→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j (B m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∀ f:zah (F:=ℝ) (zad K),
      (∀ m,SR.WE.WB univ s m (P m) f)→
      ∃ (U:Set SM.Base) (hU:IsOpen U),
      ∃ c:zau za8 0 G hG
          (za5 ξ ∘ pI) K τ s,
      ∃ d:zbM c r ρ R reference,
        c.e=zby ξ hξ U hU∧
        (∀ m,c.C m=C m*(B m)^(p m))∧(∀ m,c.J m=1+2*B m)∧
        (∀ m,c.D m=0)∧
        (∀ x∈ c.e.source,d.cutoff (c.e x)=f x)∧d.form=(fun _=>Q)∧
        ∀ m,let b:=zhN p' C' B (fun j=>1+zm6 j (P j) (B j) 1) m;
          d.budgets.inv m≤ b∧d.budgets.chi m≤ b∧d.budgets.forms m≤ b∧
          d.budgets.pull m≤ b∧d.budgets.psi m≤ b∧d.budgets.normal m≤ b∧
          d.budgets.mode m≤ b:=by
  obtain ⟨p,C,hC,hsolver⟩:=ZKe
  obtain ⟨p',C',hC',hmean⟩:=ZKc
  refine ⟨p,p',C,C',hC,hC',?_⟩
  intro G hG K ξ hξ W hW hKW U₀ hU₀ K₀ hU₀K hKU₀ D hD hImm hgood hgram hnormal
    Q r ρ R reference hmargin τ s hs hs1 B P hB hP hb hjets f hf
  have hGc:=hG.comp pI.symm.contDiff
  obtain ⟨V,hV,hKV,hVdata⟩:=Zcq hGc
    (za5 ξ).contDiff (zad K) hD hImm
    (by simpa only [zL2] using hgood) hgram
    (by simpa only [zL2] using hnormal)
  let U:=V ∩ W
  have hU:IsOpen U:=hV.inter hW
  have hKU:(zad K:Set SM.Base) ⊆ U:=fun x hx=>⟨hKV hx,hKW hx⟩
  have hdata (x:SM.Base) (hx:x∈ U):
      Function.Injective (fderiv ℝ (G ∘ pI.symm) x)∧
      Good (zak (G ∘ pI.symm) x) ξ∧
      ‖(NF.gramDet
        (SM.zaa SM.dx (G ∘ pI.symm) x)
        (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ 2*D∧
      ‖zaF (zak (G ∘ pI.symm) x)
        (-ξ.2,ξ.1)‖⁻¹≤ 2*D:=by
    simpa only [zL2] using hVdata x hx.1
  have hphase:zaB (za5 ξ ∘ pI)=za5 ξ:=by
    funext x
    simp only [zaB,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  have hsb (m:ℕ):=(hb m).1
  obtain ⟨c,hce,hcC,hcD,hcJ⟩:=hsolver hG K hU hξ
    ((za5 ξ).contDiff.comp pI.contDiff) hphase hKU
    (fun x hx=>(hdata x hx).1) (fun x hx=>(hdata x hx).2.1) τ s hs hs1 B hB
    (fun m=>⟨(hb m).2.1,(hb m).2.2.1,
      fun j hj=>(hjets m j hj).zcr hU,
      fun x hx=>(hdata x hx).2.2.1.trans (hsb m),
      fun x hx=>(hdata x hx).2.2.2.trans (hsb m)⟩)
  let e:=zby ξ hξ U hU
  let ψ:zah (F:=ℝ) c.zbG:=
    zla c.e c.smoothInverse (zad K) c.supportChart f
  have hψeq:(ψ:SM.Base→ ℝ)=
      zla e (zh3 ξ hξ U hU).2.contDiffOn (zad K) hKU f:=by
    funext x
    simp only [ψ,zvQ]
    rw [hce]
    rfl
  let P':=fun m=>1+zm6 m (P m) (B m) 1
  have hP' (m:ℕ):1≤ P' m:=by
    apply le_add_of_nonneg_right
    have hPm:=zero_le_one.trans (hP m)
    have hBm:=zero_le_one.trans (hB m)
    dsimp [zm6]
    positivity
  have hψ (m:ℕ):WB c.e.target s m (P' m) ψ:=by
    have hh:=zZI hU hξ (zad K) hKU hs hs1
      (zero_le_one.trans (hP m)) (hB m) (hb m).2.2.1
      (show |(1:ℝ)⁻¹| ≤ 1 by norm_num) f (hf m)
    simp only [inv_one,one_smul] at hh
    have hh':SR.WE.WB univ s m (zm6 m (P m) (B m) 1) ψ:=by
      exact hh.congr (fun x _=>congrFun hψeq x)
    exact (hh'.mono_const (le_add_of_nonneg_left zero_le_one)).zcr c.e.open_target
  have hpref (m j:ℕ) (hj:j≤ m+2):
      WB U₀ 1 j (B m/(s:ℝ)^(j-2)) G:=by
    have hh:=zeF pI hGc (hjets m j (by omega))
    have he:(G ∘ pI.symm) ∘ pI=G:=by
      funext x
      simp only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply]
    rw [he] at hh
    exact hh.zcr hU₀
  obtain ⟨d,hdψ,hdQ,hbd⟩:=hmean c hU hξ hce hU₀ K₀ hU₀K hKU₀ hs hs1 ψ Q
    (fun x hx=>hmargin x hx.2) (fun x hx=>(hdata x hx).1)
    (fun x hx=>(hdata x hx).2.1) B P' B hB hP'
    (fun m=>zero_le_one.trans (hB m))
    (fun m=>⟨(hb m).2.1,(hb m).2.2.1,(hb m).2.2.2,
      fun j hj=>(hjets m j (by omega)).zcr hU,
      fun x hx=>(hdata x hx).2.2.1.trans (hsb m),
      fun x hx=>(hdata x hx).2.2.2.trans (hsb m)⟩) hψ hpref
  refine ⟨U,hU,c.zFf U₀ hU₀ hKU₀,d,hce,hcC,hcJ,fun _=>rfl,?_,hdQ,hbd⟩
  intro x hx
  rw [hdψ]
  have hx':x∈ e.source:=by simpa only [zau.zFf,hce,e] using hx
  change ψ (c.e x)=f x
  rw [hce,congrFun hψeq (e x)]
  exact zIG e (zh3 ξ hξ U hU).2.contDiffOn
    (zad K) hKU f hx'
end Perturbation
end JP
end SR
end
section
open Set
namespace SR
namespace zae
open SM (Base)
lemma ZVL {a C H:ℝ}
    (ha:0 < a) (hC:0≤ C) (hH:0≤ H):
    ∃ r ρ R:ℝ,0 < r∧0 < ρ∧0 < R∧
      ∀ (Q:Tensor→L[ℝ] ℝ),‖Q‖ ≤ C→
      ∀ reference:Base→ Tensor,Continuous reference→
      (∀ x,Q (reference x)≤ H)→ ∀ K:Set Base,
      (∀ x∈ K,a≤ Q (reference x))→
      ∃ W:Set Base,IsOpen W∧K ⊆ W∧
        ∀ x∈ W,ρ+‖Q‖*r≤ Q (reference x)∧
          Q (reference x)≤ R-‖Q‖*r:=by
  let r:ℝ:=(a/8)/(C+1)
  have hr:0 < r:=div_pos (by linarith) (by linarith)
  have hCr:(C+1)*r=a/8:=by
    dsimp [r]
    field_simp
  refine ⟨r,a/8,H+a/8+1,hr,by linarith,by linarith,?_⟩
  intro Q hQ reference href hu K hl
  let W:Set Base:={x | a/2 < Q (reference x)}
  have hW:IsOpen W:=isOpen_lt continuous_const (Q.continuous.comp href)
  have hKW:K ⊆ W:=fun x hx=>lt_of_lt_of_le (by linarith) (hl x hx)
  have hnr:‖Q‖*r≤ a/8:=
    (mul_le_mul_of_nonneg_right hQ hr.le).trans (by nlinarith)
  refine ⟨W,hW,hKW,?_⟩
  intro x hx
  have hlx:a/2 < Q (reference x):=hx
  have hux:=hu x
  constructor <;> linarith
end zae
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zbj zai RM
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma ZJ8 (g:SmoothMetric M) {a₀ C₀ H:ℝ}
    (ha₀:0 < a₀) (hC₀:0≤ C₀) (hH:0≤ H):
    ∃ (p p':ℕ→ ℕ) (C C' L:ℕ→ ℝ),
      (∀ m,1≤ C m)∧(∀ m,1≤ C' m)∧(∀ m,1≤ L m)∧
    ∃ r ρ R:ℝ,0 < r∧0 < ρ∧0 < R∧
    ∀ (z:ℝ) (hz:0 < z),z≤ 1→ ∀ a:A.centers→ Finset Index,
      (hcover: ∀ i,(zad (A.zan i):Set SM.Base) ⊆ zcN (a i) (z^6))→
    ∀ (Q: ∀ i,(a i)→ zaT) (w: ∀ i,(a i)→ Fin 3→ ℝ),
      (∀ i k j,1≤ w i k j)→ (∀ i k j,‖(Q i k).Q j‖ ≤ C₀)→
      (∀ i k j x,(Q i k).Q j (A.zaw i g.inner x)≤ H)→
      (∀ i k j x,x∈ (zad (A.zif i (a i) (z^6) k.val):Set SM.Base)→
        a₀≤ (Q i k).Q j (A.zaw i g.inner x))→
    ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→ ∀ D:ℝ,0 < D→
    ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→ (∀ m,2*D≤ B m∧C₀≤ B m)→
      (∀ i k j m,‖w i k j • (Q i k).ξ j‖ ≤ B m∧
        ∀ hξ:w i k j • (Q i k).ξ j≠ 0,
          ‖(zbf (w i k j • (Q i k).ξ j) hξ).symm.toContinuousLinearMap‖ ≤ B m)→
      (∀ i m l,l≤ m+3→ WE.WB univ 1 l
        (B m/(s:ℝ)^(l-2)) (sC ∘ A.zab i F))→
      (∀ i k j x,x∈ (zad (A.zif i (a i) (z^6) k.val):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)∧
        Good (zak (sC ∘ A.zab i F) x)
          (w i k j • (Q i k).ξ j)∧
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab i F) x)
          (SM.zaa SM.dy (sC ∘ A.zab i F) x))⁻¹‖ ≤ D∧
        ‖zaF (zak (sC ∘ A.zab i F) x)
          (-(w i k j • (Q i k).ξ j).2,(w i k j • (Q i k).ξ j).1)‖⁻¹≤ D)→
      ∃ c: ∀ i (j:(a i) × Fin 3),zau za8 0
        (A.zaj i F) (A.za3 i hF)
        (za5 (w i j.1 j.2 • (Q i j.1).ξ j.2) ∘ pI)
        (A.zif i (a i) (z^6) j.1.val) τ s,
      ∃ d: ∀ i j,zbM (c i j) (A.zeR*r) ρ R (A.zaw i g.inner),
        (∀ i j m,(c i j).C m=C m*(B m)^(p m)∧
          (c i j).J m=1+2*B m∧(c i j).D m=0)∧
        (∀ i j x,x∈ (c i j).e.source→ (d i j).cutoff ((c i j).e x)=
          zhB (A.zer i) (pow_pos hz 6)
            (hcover i) j.1.val x / w i j.1 j.2)∧
        (∀ i j,(d i j).form=fun _=>(Q i j.1).Q j.2)∧
        (∀ i j,tsupport (fun x=>A.zaY i x * zd4 (a i) (z^6) j.1.val x) ⊆
          (c i j).e.source)∧
        ∀ i j m,let b:=zhN p' C' B (fun l=>
          1+zm6 l (L l/z^(6*l)) (B l) 1) m;
          (d i j).budgets.inv m≤ b∧(d i j).budgets.chi m≤ b∧
          (d i j).budgets.forms m≤ b∧(d i j).budgets.pull m≤ b∧
          (d i j).budgets.psi m≤ b∧(d i j).budgets.normal m≤ b∧(d i j).budgets.mode m≤ b:=by
  classical
  obtain ⟨p,p',C,C',hC,hC',hmean⟩:=ZKC
  obtain ⟨L,hL,hcut⟩:=A.ZAw
  obtain ⟨r,ρ,R,hr,hρ,hR,hmargin⟩:=ZVL ha₀ hC₀ hH
  obtain ⟨U₀,K₀,hU₀,hUK,hKU,_⟩:=A.zKU
  have hball:=zero_lt_one.trans_le A.zw8
  have hballr:A.zeR*(r/A.zeR)=r:=
    mul_div_cancel₀ r hball.ne'
  refine ⟨p,p',C,C',L,hC,hC',hL,r/A.zeR,ρ,R,div_pos hr hball,hρ,hR,?_⟩
  intro z hz hz1 a hcover Q w hw hQ hup hlow F hF τ s hs hs1 D hD B hB hBD hphase hjets hgeom
  rw [hballr]
  let K:=fun i (j:(a i) × Fin 3)=>A.zif i (a i) (z^6) j.1.val
  let φ:=fun i (j:(a i) × Fin 3)=>
    za5 (w i j.1 j.2 • (Q i j.1).ξ j.2) ∘ pI
  have local_data (i:A.centers) (j:(a i) × Fin 3):
      ∃ c:zau za8 0 (A.zaj i F)
          (A.za3 i hF) (φ i j) (K i j) τ s,
      ∃ d:zbM c r ρ R (A.zaw i g.inner),
        (∀ m,c.C m=C m*(B m)^(p m))∧(∀ m,c.J m=1+2*B m)∧
        (∀ m,c.D m=0)∧
        (∀ x∈ c.e.source,d.cutoff (c.e x)=
          (w i j.1 j.2)⁻¹ * A.ztY i (pow_pos hz 6) (hcover i) j.1.val x)∧
        d.form=(fun _=>(Q i j.1).Q j.2)∧
        ∀ m,let b:=zhN p' C' B (fun l=>
          1+zm6 l (L l/z^(6*l)) (B l) 1) m;
          d.budgets.inv m≤ b∧d.budgets.chi m≤ b∧d.budgets.forms m≤ b∧
          d.budgets.pull m≤ b∧d.budgets.psi m≤ b∧d.budgets.normal m≤ b∧d.budgets.mode m≤ b:=by
    let ξ:=w i j.1 j.2 • (Q i j.1).ξ j.2
    have hξ:ξ≠ 0:=smul_ne_zero (ne_of_gt (zero_lt_one.trans_le (hw i j.1 j.2)))
      ((Q i j.1).nonzero j.2)
    obtain ⟨W,hW,hKW,hWmargin⟩:=hmargin ((Q i j.1).Q j.2) (hQ i j.1 j.2)
      (A.zaw i g.inner) (A.zPN g i).continuous
      (hup i j.1 j.2) (zad (K i j)) (hlow i j.1 j.2)
    let f:zah (F:=ℝ) (zad (K i j)):=
      (w i j.1 j.2)⁻¹ • A.ztY i (pow_pos hz 6) (hcover i) j.1.val
    have hP (m:ℕ):1≤ L m/z^(6*m):=
      (one_le_div (pow_pos hz _)).mpr ((pow_le_one₀ hz.le hz1).trans (hL m))
    obtain ⟨V,hV,c,d,_,hcC,hcJ,hcD,hψ,hform,hbudget⟩:=hmean
      (A.za3 i hF) (K i j) hξ hW hKW (hU₀ i) (K₀ i) (hUK i)
      ((A.zyG i (a i) (z^6) j.1.val).trans (hKU i)) hD
      (by simpa only [A.zei] using fun x hx=>(hgeom i j.1 j.2 x hx).1)
      (by simpa only [A.zei] using fun x hx=>(hgeom i j.1 j.2 x hx).2.1)
      (by simpa only [A.zei] using fun x hx=>(hgeom i j.1 j.2 x hx).2.2.1)
      (by simpa only [A.zei] using fun x hx=>(hgeom i j.1 j.2 x hx).2.2.2)
      ((Q i j.1).Q j.2) hWmargin τ s hs hs1 B (fun m=>L m/z^(6*m)) hB hP
      (fun m=>⟨(hBD m).1,(hphase i j.1 j.2 m).1,(hphase i j.1 j.2 m).2 hξ,
        (hQ i j.1 j.2).trans (hBD m).2⟩)
      (by simpa only [A.zei] using hjets i) f
      (hcut i hz hz1 (hcover i) j.1.val s hs hs1 (w i j.1 j.2) (hw i j.1 j.2))
    exact ⟨c,d,hcC,hcJ,hcD,hψ,hform,hbudget⟩
  choose c d hcC hcJ hcD hψ hform hbudget using local_data
  refine ⟨c,d,fun i j m=>⟨hcC i j m,hcJ i j m,hcD i j m⟩,?_,hform,?_,hbudget⟩
  · intro i j x hx
    rw [hψ i j x hx]
    change (w i j.1 j.2)⁻¹ *
      (A.zaY i x * zd4 (a i) (z^6) j.1.val x)=_
    simp only [zPd,ZgN,div_eq_mul_inv]
    ring
  · intro i j
    exact (A.zRL i (pow_pos hz 6) (hcover i) j.1.val).trans (c i j).supportChart
end SmoothingAtlas
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
open JP JP.Perturbation zae RM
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
lemma prove_R3Prop_PFT : R3Prop_PFT := by
  intro M _ _ _ _ A q B H Y hB hH hY
  exact ZJ4 A q B H Y hB hH hY
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
open JP JP.Perturbation zae zbj zai RM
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
lemma prove_R3Prop_PGM : R3Prop_PGM := by
  intro M _ _ _ _ A g a₀ C₀ H ha₀ hC₀ hH
  exact ZJ8 A g ha₀ hC₀ hH
end OAI.SR.FS.SmoothingAtlas
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H3_R1_H2_R1.H1 :=
  ⟨OAI.SR.FS.SmoothingAtlas.prove_R3Prop_PFT, OAI.SR.FS.SmoothingAtlas.prove_R3Prop_PGM⟩
