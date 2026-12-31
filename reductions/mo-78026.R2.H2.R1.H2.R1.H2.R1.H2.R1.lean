import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
section
open Set
open scoped ContDiff
namespace SR.zax
open RM zf4
public abbrev JetBase:=Base × zeL
public def zaZ (F:RField 4) (x:Base):JetBase:=(x,zbY F x)
lemma zjU {F:RField 4} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zaZ F):=contDiff_id.prodMk (zrG hF)
public def zmR (ρ:JetBase × ℝ→ ℝ) (a A s h:JetBase→ ℝ):JetBase × ℝ→ ℝ:=
  zcm.zel ρ
    (fun z=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2)
lemma zY9 (F:RField 4) (ρ:JetBase × ℝ→ ℝ)
    (a A s:JetBase→ ℝ) (h:Base→ ℝ) (x:Base) (t:ℝ):
    zmR ρ a A s (fun z=>h z.1) (zaZ F x,t)=
      ziR (zcm.zxp ρ (zaZ F))
        (a ∘ zaZ F) (A ∘ zaZ F) (s ∘ zaZ F) h (x,t):=rfl
lemma zT8 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {K O P:Set Base} {L U C:Set JetBase}
    (hK:IsCompact K) (hL:IsCompact L) (hKL:MapsTo (zaZ F) K L)
    (hO:IsOpen O) (hKO:K ⊆ O)
    (hOU: ∀ j∈ U,j.1 ∉ O)
    (hU:IsOpen U) (hC:IsClosed C) (hCU:C ⊆ U)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {a A s:JetBase→ ℝ} {c:JetBase→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    (hapos: ∀ x∈ K,0 < a (zaZ F x))
    (hcollar: ∀ j∈ U,s j=0∧c j= ![(1 - a j ^ 2 / 2) / (1 + a j ^ 2 / 2),0])
    (hshape: ∀ j∈ L \ U,
      (0 < a j∧2 * Real.arctan (a j)≤ A j∧s j∈ Icc (0:ℝ) 1∧
        c j= ![(1 - a j ^ 2 / 2) / (1 + a j ^ 2 / 2),0]) ∨
      (s j=1∧Real.pi < A j∧c j 0 ^ 2 + c j 1 ^ 2 < 1))
    (T:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ h:Base→ ℝ,ContDiff ℝ ∞ h∧HasCompactSupport h∧tsupport h ⊆ O∧
      (∀ x,|h x| < ε)∧ ∃ W:Set JetBase,IsOpen W∧L ⊆ W∧
      ∃ ρ:JetBase × ℝ→ ℝ,ContDiffOn ℝ ∞ ρ (W ×ˢ univ)∧
        (∀ j∈ W,∀ t,0 < ρ (j,t))∧
        (∀ j,Function.Periodic (fun t=>ρ (j,t)) 1)∧
        (∀ j∈ W,(∫ t in 0..1,ρ (j,t))=1)∧
        (∀ j∈ W ∩ C,∀ t,ρ (j,t)=ziB (a j) t)∧
        ContDiffOn ℝ ∞ (zmR ρ a A s (fun j=>h j.1)) (W ×ˢ univ)∧
        (∀ j∈ W,Function.Periodic (fun t=>zmR ρ a A s (fun j=>h j.1) (j,t)) 1)∧
        (∀ j∈ W,(∫ t in 0..1,
          ![Real.cos (zmR ρ a A s (fun j=>h j.1) (j,t)),
            Real.sin (zmR ρ a A s (fun j=>h j.1) (j,t))])=c j)∧
        (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
          deriv (fun t=>zmR ρ a A s (fun j=>h j.1) (zaZ F x,t)) θ=0↔
            θ=0 ∨ θ=zcm.clock ρ (zaZ F x) (1 / 2))∧
        ∀ x∈ K,
          T < fderiv ℝ (fun y=>zmR ρ a A s (fun j=>h j.1) (zaZ F y,0)) x (0,1)∧
          T < fderiv ℝ (fun y=>zmR ρ a A s (fun j=>h j.1)
            (zaZ F y,zcm.clock ρ (zaZ F x) (1 / 2))) x (0,1):=by
  have hσ:=zjU hF
  have haσ:=ha.comp hσ
  have hAσ:=hA.comp hσ
  have hsσ:=hs.comp hσ
  obtain ⟨δ,hδ,hdensity⟩:=ZfZ ha hA hs hc hU hC hCU hL hcollar hshape
  obtain ⟨h,hh,hhc,hhs,hhb,hlarge⟩:=zKX
    hK hO hKO hP hPK hlocal haσ hAσ hsσ T (lt_min hε hδ)
  let H:JetBase→ ℝ:=fun j=>h j.1
  have hH:ContDiff ℝ ∞ H:=hh.comp contDiff_fst
  have hHδ: ∀ j,|H j| < δ:=fun j=>lt_of_lt_of_le (hhb j.1) (min_le_right _ _)
  have hHz: ∀ j∈ U,H j=0:=by
    intro j hj
    by_contra hn
    exact hOU j hj (hhs (subset_tsupport h (Function.mem_support.mpr hn)))
  obtain ⟨W,hW,hLW,ρ,hρ,hpos,hper,hmom,hfixed⟩:=hdensity H hH hHδ hHz
  have hboth (j:JetBase) (hj:j∈ W):=zb2.zMc
    (zeT.zjb hW hρ hj).continuous
    ((znC ha hA hs hH).continuous.comp
      (continuous_const.prodMk continuous_id)) (hmom j hj)
  have hmass: ∀ j∈ W,(∫ t in 0..1,ρ (j,t))=1:=fun j hj=>(hboth j hj).1
  have hα:=zcm.zGq hW hρ hpos
    (fun j _=>hper j) hmass (zya ha hA hs hH).contDiffOn
  let Wσ:=(zaZ F) ⁻¹' W
  have hWσ:IsOpen Wσ:=hW.preimage hσ.continuous
  have hKWσ:K ⊆ Wσ:=fun x hx=>hLW (hKL hx)
  let ρσ:=zcm.zxp ρ (zaZ F)
  have hρσ:ContDiffOn ℝ ∞ ρσ (Wσ ×ˢ univ):=
    zcm.ZMe hρ hσ.contDiffOn (fun _ hx=>hx)
  have hposσ: ∀ x∈ Wσ,∀ t,0 < ρσ (x,t):=fun x hx t=>hpos _ hx t
  have hperσ: ∀ x∈ Wσ,Function.Periodic (fun t=>ρσ (x,t)) 1:=
    fun x _=>hper (zaZ F x)
  have hmassσ: ∀ x∈ Wσ,(∫ t in 0..1,ρσ (x,t))=1:=fun x hx=>hmass _ hx
  refine ⟨h,hh,hhc,hhs,(fun x=>lt_of_lt_of_le (hhb x) (min_le_left _ _)),
    W,hW,hLW,ρ,hρ,hpos,hper,hmass,hfixed,hα,?_,?_,?_,?_⟩
  · exact fun j hj=>zcm.zOl hW hρ hpos
      (fun j _=>hper j) hmass (fun j _=>zQg (a j) (A j) (s j) (H j)) hj
  · intro j hj
    exact (zcm.zOk hW hρ hpos (fun j _=>hper j) hmass
      (znC ha hA hs hH).contDiffOn hj).trans (hboth j hj).2
  · intro x hx θ hθ
    have hnotU:zaZ F x ∉ U:=fun hj=>hOU _ hj (hKO hx)
    have hAb:0 < A (zaZ F x):=by
      rcases hshape _ ⟨hKL hx,hnotU⟩ with hbase | hinterior
      · exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.arctan_pos.mpr hbase.1)) hbase.2.1
      · exact Real.pi_pos.trans hinterior.2.1
    have hsb:s (zaZ F x)∈ Icc (0:ℝ) 1:=by
      rcases hshape _ ⟨hKL hx,hnotU⟩ with hbase | hinterior
      · exact hbase.2.2.1
      · rw [hinterior.1]; exact ⟨zero_le_one,le_rfl⟩
    simpa only [zY9,ρσ,ziR,zcm.zSA] using zOm
      haσ hAσ hsσ hh hWσ hρσ hposσ hperσ hmassσ (hKWσ hx) (hapos x hx) hAb hsb hθ
  · simpa only [zY9,ρσ,ziR,zcm.zSA] using zLW
      haσ hAσ hsσ hh hWσ hKWσ hρσ hposσ hperσ hmassσ hlarge
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma ZPY {C L U:Set E} (hC:IsCompact C)
    (hU:IsOpen U) (hCU:C ⊆ U)
    {β:E→ ℝ} {c:E→ zb2.Plane}
    (hβ:ContDiffOn ℝ ∞ β U)
    (hβpos: ∀ x∈ (L \ C) ∩ U,0 < β x)
    (hcal: ∀ x∈ U,c x= ![(1 - β x ^ 2 / 2) / (1 + β x ^ 2 / 2),0])
    (hinterior: ∀ x∈ L \ C,c x 0 ^ 2 + c x 1 ^ 2 < 1):
    ∃ W:Set E,IsOpen W∧C ⊆ W∧W ⊆ U∧
      ∃ b s:E→ ℝ,ContDiff ℝ ∞ b∧ContDiff ℝ ∞ s∧
        (∀ x,s x∈ Icc (0:ℝ) 1)∧
        (∀ x∈ L \ W,0 < b x)∧
        (∀ x∈ W,b x=β x∧s x=0∧
          c x= ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2),0])∧
        (∀ x∈ L \ W,
          (0 < b x∧2 * Real.arctan (b x)≤ Real.pi + 1∧
            s x∈ Icc (0:ℝ) 1∧
            c x= ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2),0]) ∨
          (s x=1∧Real.pi < Real.pi + 1∧c x 0 ^ 2 + c x 1 ^ 2 < 1)):=by
  obtain ⟨W,hW,hCW,hWU,φ,χ,hφ,hχ,_,_,hφr,hχr,
    hχs,hφs,hφone,hχone⟩:=zE3 hC hU hCU
  let b:E→ ℝ:=fun x=>χ x * β x + (1 - χ x)
  let s:E→ ℝ:=fun x=>1 - φ x
  have hb:ContDiff ℝ ∞ b:=
    (ZgQ hU hχ hβ hχs).add (contDiff_const.sub hχ)
  have hs:ContDiff ℝ ∞ s:=contDiff_const.sub hφ
  have hsr (x:E):s x∈ Icc (0:ℝ) 1:=by
    obtain ⟨hl,hu⟩:=hφr x
    exact ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
  have hnc (x:E) (hx:x∈ L \ W):x∈ L \ C:=
    ⟨hx.1,fun hc=>hx.2 (hCW hc)⟩
  have hbp (x:E) (hx:x∈ L \ W):0 < b x:=by
    obtain ⟨hl,hu⟩:=hχr x
    by_cases hz:χ x=0
    · simp [b,hz]
    · have hxp:x∈ U:=hχs (subset_tsupport χ (Function.mem_support.mpr hz))
      have hp:=hβpos x ⟨hnc x hx,hxp⟩
      have hχp:0 < χ x:=lt_of_le_of_ne hl (Ne.symm hz)
      dsimp [b]
      exact add_pos_of_pos_of_nonneg (mul_pos hχp hp) (sub_nonneg.mpr hu)
  have hwb (x:E) (hx:x∈ W):b x=β x:=by
    have hφnz:φ x≠ 0:=by rw [hφone x hx]; norm_num
    have hχx:=hχone x (subset_tsupport φ (Function.mem_support.mpr hφnz))
    simp [b,hχx]
  refine ⟨W,hW,hCW,hWU,b,s,hb,hs,hsr,hbp,?_,?_⟩
  · intro x hx
    exact ⟨hwb x hx,by simp [s,hφone x hx],by rw [hwb x hx]; exact hcal x (hWU hx)⟩
  · intro x hx
    by_cases hfull:s x=1
    · exact Or.inr ⟨hfull,by linarith,hinterior x (hnc x hx)⟩
    · have hφnz:φ x≠ 0:=by intro hz; exact hfull (by simp [s,hz])
      have hxs:=subset_tsupport φ (Function.mem_support.mpr hφnz)
      have hbx:b x=β x:=by simp [b,hχone x hxs]
      refine Or.inl ⟨hbp x hx,?_,hsr x,?_⟩
      · linarith [Real.arctan_lt_pi_div_two (b x)]
      · rw [hbx]
        exact hcal x (hφs hxs)
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
lemma Zmd {R v a:ℝ} (hR:0 < R) (hv:0 < v)
    (hquad:R ^ 2=v ^ 2 + a ^ 2):
    (1 - amplitude R v a ^ 2 / 2) / (1 + amplitude R v a ^ 2 / 2)=v / R:=by
  rw [← zAh]
  exact zCO hR hv hquad
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zIy {C L U Ω:Set E}
    (hC:IsCompact C) (hL:IsCompact L) (hCL:C ⊆ L)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    {R u v a:E→ ℝ} (hR:ContDiffOn ℝ ∞ R Ω)
    (hu:ContDiffOn ℝ ∞ u Ω) (hv:ContDiffOn ℝ ∞ v Ω)
    (ha:ContDiffOn ℝ ∞ a Ω)
    (hRp: ∀ x∈ Ω,0 < R x)
    (hquad: ∀ x∈ Ω,R x ^ 2=u x ^ 2 + v x ^ 2 + a x ^ 2)
    (hup: ∀ x∈ U,0 < u x) (hvz: ∀ x∈ U,v x=0)
    (hap: ∀ x∈ L \ C,0 < a x):
    ∃ c:E→ zb2.Plane,ContDiff ℝ ∞ c∧
      ∃ V:Set E,IsOpen V∧L ⊆ V∧V ⊆ Ω∧
      (∀ x∈ V,c x= ![u x / R x,v x / R x])∧
      ∃ W:Set E,IsOpen W∧C ⊆ W∧W ⊆ U∧
        ∃ b s:E→ ℝ,ContDiff ℝ ∞ b∧ContDiff ℝ ∞ s∧
          (∀ x,s x∈ Icc (0:ℝ) 1)∧
          (∀ x∈ L \ W,0 < b x)∧
          (∀ x∈ W,b x=amplitude (R x) (u x) (a x)∧s x=0∧
            c x= ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2),0])∧
          (∀ x∈ L \ W,
            (0 < b x∧2 * Real.arctan (b x)≤ Real.pi + 1∧
              s x∈ Icc (0:ℝ) 1∧
              c x= ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2),0]) ∨
            (s x=1∧Real.pi < Real.pi + 1∧c x 0 ^ 2 + c x 1 ^ 2 < 1)):=by
  let target:E→ zb2.Plane:=fun x=> ![u x / R x,v x / R x]
  have htarget:ContDiffOn ℝ ∞ target Ω:=by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact hu.div hR (fun x hx=>(hRp x hx).ne')
    · exact hv.div hR (fun x hx=>(hRp x hx).ne')
  obtain ⟨V,hV,hLV,hVΩ,c,hc,hct⟩:=zfT hL hΩ hLΩ htarget
  let U':=U ∩ V
  have hU':IsOpen U':=hU.inter hV
  have hCU':C ⊆ U':=fun x hx=>⟨hCU hx,hLV (hCL hx)⟩
  have hβ:ContDiffOn ℝ ∞ (fun x=>amplitude (R x) (u x) (a x)) U':=by
    exact (contDiffOn_const.mul (ha.mono (inter_subset_left.trans hUΩ))).div
      ((hR.add hu).mono (inter_subset_left.trans hUΩ))
      (fun x hx=>(add_pos (hRp x (hUΩ hx.1)) (hup x hx.1)).ne')
  have hβp: ∀ x∈ (L \ C) ∩ U',0 < amplitude (R x) (u x) (a x):=by
    intro x hx
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hap x hx.1))
      (add_pos (hRp x (hUΩ hx.2.1)) (hup x hx.2.1))
  have hcal: ∀ x∈ U',c x=
      ![(1 - amplitude (R x) (u x) (a x) ^ 2 / 2) /
        (1 + amplitude (R x) (u x) (a x) ^ 2 / 2),0]:=by
    intro x hx
    rw [hct hx.2]
    have hq:R x ^ 2=u x ^ 2 + a x ^ 2:=by
      simpa [hvz x hx.1] using hquad x (hUΩ hx.1)
    rw [Zmd (hRp x (hUΩ hx.1)) (hup x hx.1) hq]
    simp [target,hvz x hx.1]
  have hi: ∀ x∈ L \ C,c x 0 ^ 2 + c x 1 ^ 2 < 1:=by
    intro x hx
    rw [hct (hLV hx.1)]
    change (u x / R x) ^ 2 + (v x / R x) ^ 2 < 1
    have hr:=hRp x (hLΩ hx.1)
    have hq:=hquad x (hLΩ hx.1)
    have ha':=hap x hx
    rw [div_pow,div_pow,← add_div,div_lt_one (sq_pos_of_pos hr)]
    nlinarith [sq_pos_of_pos ha']
  obtain ⟨W,hW,hCW,hWU',b,s,hb,hs,hsr,hbp,hw,hshape⟩:=
    ZPY hC hU' hCU' hβ hβp hcal hi
  exact ⟨c,hc,V,hV,hLV,hVΩ,hct,W,hW,hCW,
    hWU'.trans inter_subset_left,b,s,hb,hs,hsr,hbp,hw,hshape⟩
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
open RM zf4
lemma Zmb {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {K O P:Set Base} {C L U Ω:Set JetBase}
    (hK:IsCompact K) (hC:IsCompact C) (hL:IsCompact L)
    (hCL:C ⊆ L) (hKL:MapsTo (zaZ F) K L)
    (hO:IsOpen O) (hKO:K ⊆ O) (hOU: ∀ j∈ U,j.1 ∉ O)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {R u v a:JetBase→ ℝ} (hR:ContDiffOn ℝ ∞ R Ω)
    (hu:ContDiffOn ℝ ∞ u Ω) (hv:ContDiffOn ℝ ∞ v Ω)
    (ha:ContDiffOn ℝ ∞ a Ω) (hRp: ∀ j∈ Ω,0 < R j)
    (hquad: ∀ j∈ Ω,R j ^ 2=u j ^ 2 + v j ^ 2 + a j ^ 2)
    (hup: ∀ j∈ U,0 < u j) (hvz: ∀ j∈ U,v j=0)
    (hap: ∀ j∈ L \ C,0 < a j) (T:ℝ):
    ∃ Z:Set JetBase,IsOpen Z∧L ⊆ Z∧Z ⊆ Ω∧
      ∃ α:JetBase × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
        (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
        (∀ j∈ Z,(∫ t in 0..1,![Real.cos (α (j,t)),Real.sin (α (j,t))])=
          ![u j / R j,v j / R j])∧
        (∃ W:Set JetBase,IsOpen W∧C ⊆ W∧W ⊆ U∧
          ∀ j∈ W,a j=0→ ∀ t,α (j,t)=0)∧
        ∃ τ:Base→ ℝ,
          (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
            deriv (fun t=>α (zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
          ∀ x∈ K,
            T < fderiv ℝ (fun y=>α (zaZ F y,0)) x (0,1)∧
            T < fderiv ℝ (fun y=>α (zaZ F y,τ x)) x (0,1):=by
  obtain ⟨c,hc,V₀,hV₀,hLV₀,hV₀Ω,hcL,W,hW,hCW,hWU,b,s,hb,hs,
    _,hbp,hw,hshape⟩:=zIy hC hL hCL hU hΩ hCU hUΩ hLΩ
      hR hu hv ha hRp hquad hup hvz hap
  have hOW: ∀ j∈ W,j.1 ∉ O:=fun j hj=>hOU j (hWU hj)
  have hbK: ∀ x∈ K,0 < b (zaZ F x):=by
    intro x hx
    exact hbp _ ⟨hKL hx,fun hj=>hOW _ hj (hKO hx)⟩
  obtain ⟨h,_,_,hhs,_,V,hV,hLV,ρ,_,_,_,_,_,hα,hper,hmean,
    hturn,hlarge⟩:=zT8 hF hK hL hKL hO hKO hOW hW hC.isClosed hCW
      hP hPK hlocal hb (A:=fun _=>Real.pi + 1) contDiff_const hs hc hbK
      (fun j hj=>⟨(hw j hj).2.1,(hw j hj).2.2⟩) hshape T (by norm_num:(0:ℝ) < 1)
  let α:=zmR ρ b (fun _=>Real.pi + 1) s (fun j=>h j.1)
  have hz (j:JetBase) (hj:j∈ W):h j.1=0:=by
    by_contra hn
    exact hOW j hj (hhs (subset_tsupport h (Function.mem_support.mpr hn)))
  refine ⟨V ∩ V₀,hV.inter hV₀,subset_inter hLV hLV₀,
    inter_subset_right.trans hV₀Ω,α,
    hα.mono (prod_mono inter_subset_left (Subset.rfl)),?_,?_,?_,
    (fun x=>zcm.clock ρ (zaZ F x) (1 / 2)),hturn,hlarge⟩
  · exact fun j hj=>hper j hj.1
  · intro j hj
    exact (hmean j hj.1).trans (hcL j hj.2)
  · refine ⟨W,hW,hCW,hWU,?_⟩
    intro j hj haz t
    have hbz:b j=0:=by rw [(hw j hj).1]; simp [amplitude,haz]
    simp [α,zmR,zcm.zel,zhp,
      zfF,zfE,hbz,(hw j hj).2.1,hz j hj]
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
open zf4
lemma Zma {C K L U Ω P:Set Base}
    (hC:IsCompact C) (hK:IsCompact K) (hL:IsCompact L)
    (hCL:C ⊆ L) (hKL:K ⊆ L) (hKU:Disjoint K (closure U))
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {R u v a:Base→ ℝ} (hR:ContDiffOn ℝ ∞ R Ω)
    (hu:ContDiffOn ℝ ∞ u Ω) (hv:ContDiffOn ℝ ∞ v Ω)
    (ha:ContDiffOn ℝ ∞ a Ω)
    (hRp: ∀ x∈ Ω,0 < R x)
    (hquad: ∀ x∈ Ω,R x ^ 2=u x ^ 2 + v x ^ 2 + a x ^ 2)
    (hup: ∀ x∈ U,0 < u x) (hvz: ∀ x∈ U,v x=0)
    (hap: ∀ x∈ L \ C,0 < a x) (T:ℝ):
    ∃ Z:Set Base,IsOpen Z∧L ⊆ Z∧Z ⊆ Ω∧
      ∃ α:Base × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
        (∀ x∈ Z,Function.Periodic (fun t=>α (x,t)) 1)∧
        (∀ x∈ Z,(∫ t in 0..1,![Real.cos (α (x,t)),Real.sin (α (x,t))])=
          ![u x / R x,v x / R x])∧
        (∃ W:Set Base,IsOpen W∧C ⊆ W∧W ⊆ U∧
          ∀ x∈ W,a x=0→ ∀ t,α (x,t)=0)∧
        ∃ τ:Base→ ℝ,
          (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
            deriv (fun t=>α (x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
          ∀ x∈ K,T < fderiv ℝ (fun y=>α (y,0)) x (0,1)∧
            T < fderiv ℝ (fun y=>α (y,τ x)) x (0,1):=by
  obtain ⟨c,hc,V₀,hV₀,hLV₀,hV₀Ω,hcL,W,hW,hCW,hWU,b,s,hb,hs,_,hbp,hw,hshape⟩:=
    zIy hC hL hCL hU hΩ hCU hUΩ hLΩ hR hu hv ha hRp hquad hup hvz hap
  let O:=Ω \ closure W
  have hO:IsOpen O:=hΩ.sdiff isClosed_closure
  have hKO:K ⊆ O:=by
    intro x hx
    exact ⟨hLΩ (hKL hx),fun hxw=>Set.disjoint_left.mp hKU hx (closure_mono hWU hxw)⟩
  have hOW:Disjoint O W:=by
    apply Set.disjoint_left.mpr
    exact fun _ hx hw'=>hx.2 (subset_closure hw')
  have hpos: ∀ x∈ K,0 < b x:=by
    intro x hx
    exact hbp x ⟨hKL hx,fun hw'=>Set.disjoint_left.mp hOW (hKO hx) hw'⟩
  obtain ⟨h,hh,_,hhs,_,V,hV,hLV,ρ,hρ,_,_,_,_,hα,hper,hmean,
    hturn,hlarge⟩:=Zrf hK hL hKL hO hKO hOW hW hC.isClosed hCW
      hP hPK hlocal hb (a:=b) (A:=fun _=>Real.pi + 1) contDiff_const hs hc hpos
      (fun x hx=>⟨(hw x hx).2.1,(hw x hx).2.2⟩) hshape T (by norm_num:(0:ℝ) < 1)
  let α:=ziR ρ b (fun _=>Real.pi + 1) s h
  have hz (x:Base) (hx:x∈ W):h x=0:=by
    by_contra hn
    exact Set.disjoint_left.mp hOW
      (hhs (subset_tsupport h (Function.mem_support.mpr hn))) hx
  refine ⟨V ∩ V₀,hV.inter hV₀,subset_inter hLV hLV₀,inter_subset_right.trans hV₀Ω,
    α,hα.mono (prod_mono inter_subset_left (Subset.rfl)),?_,?_,?_,
    (fun x=>zcm.clock ρ x (1 / 2)),hturn,hlarge⟩
  · exact fun x hx=>hper x hx.1
  · intro x hx
    exact (hmean x hx.1).trans (hcL x hx.2)
  · refine ⟨W,hW,hCW,hWU,?_⟩
    intro x hx haz t
    have hbz:b x=0:=by rw [(hw x hx).1]; simp [amplitude,haz]
    simp [α,ziR,zcm.zel,zhp,
      zfF,zfE,hbz,(hw x hx).2.1,hz x hx]
end SR.zax
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF RM zf4
lemma zOK {e₁ e₂ v:Vec} {R:ℝ} (hR:R≠ 0)
    (hr:zjx e₁ e₂ (za9 e₁ e₂ v)=v):
    R • zjx e₁ e₂ ![(v ⬝ᵥ e₁) / R,(v ⬝ᵥ e₂) / R]=v:=by
  calc
    _=zjx e₁ e₂ (za9 e₁ e₂ v):=by
      ext i
      simp only [zuM,za9,Matrix.cons_val_zero,Matrix.cons_val_one,
        Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      field_simp
    _=v:=hr
lemma XkW {C₀ K L U Ω P:Set Base}
    (hC₀:IsCompact C₀) (hK:IsCompact K) (hL:IsCompact L)
    (hCL:C₀ ⊆ L) (hKL:K ⊆ L) (hKU:Disjoint K (closure U))
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C₀ ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {X Y C v e₁ e₂:Base→ Vec} {a:Base→ ℝ}
    (hv:ContDiffOn ℝ ∞ v Ω) (he₁:ContDiffOn ℝ ∞ e₁ Ω)
    (he₂:ContDiffOn ℝ ∞ e₂ Ω) (ha:ContDiffOn ℝ ∞ a Ω)
    (hD: ∀ x∈ Ω,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ Ω,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hvproj: ∀ x∈ Ω,v x=zaQ (Y x) (C x) (X x))
    (hcollar: ∀ x∈ U,v x≠ 0∧e₁ x=normalize (v x))
    (hn: ∀ x∈ Ω,v x≠ 0 ∨ a x≠ 0)
    (hap: ∀ x∈ L \ C₀,0 < a x) (T:ℝ):
    ∃ Z:Set Base,IsOpen Z∧L ⊆ Z∧Z ⊆ Ω∧
      ∃ α:Base × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
        (∀ x∈ Z,Function.Periodic (fun t=>α (x,t)) 1)∧
        ∃ V:Base × ℝ→ Vec,ContDiffOn ℝ ∞ V (Z ×ˢ univ)∧
          (∀ z,V z=zcY (v z.1) (a z.1) • direction (e₁ z.1) (e₂ z.1) (α z))∧
          (∀ x∈ Z,(∫ t in 0..1,V (x,t))=v x)∧
          (∀ x∈ Z,∀ t,V (x,t) ⬝ᵥ V (x,t)=v x ⬝ᵥ v x + a x ^ 2)∧
          (∀ x∈ Z,∀ t,
            (X x - v x + V (x,t)) ⬝ᵥ (X x - v x + V (x,t))=X x ⬝ᵥ X x + a x ^ 2∧
            (X x - v x + V (x,t)) ⬝ᵥ Y x=X x ⬝ᵥ Y x)∧
          (∃ W:Set Base,IsOpen W∧C₀ ⊆ W∧W ⊆ U∧
            ∀ x∈ W,a x=0→ ∀ t,V (x,t)=v x)∧
          ∃ τ:Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,T < fderiv ℝ (fun y=>α (y,0)) x (0,1)∧
              T < fderiv ℝ (fun y=>α (y,τ x)) x (0,1):=by
  let R:=fun x=>zcY (v x) (a x)
  let u:=fun x=>v x ⬝ᵥ e₁ x
  let w:=fun x=>v x ⬝ᵥ e₂ x
  have hR:=zth hv ha hn
  have hRp: ∀ x∈ Ω,0 < R x:=fun x hx=>zrd (hn x hx)
  have hvperp (x:Base) (hx:x∈ Ω):Y x ⬝ᵥ v x=0∧C x ⬝ᵥ v x=0:=by
    rw [hvproj x hx]
    exact zgb (Y x) (C x) (X x) (hD x hx)
  have hreconstruct (x:Base) (hx:x∈ Ω):
      zjx (e₁ x) (e₂ x) (za9 (e₁ x) (e₂ x) (v x))=v x:=by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩:=hframe x hx
    exact zxl (hD x hx) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp x hx).1 (hvperp x hx).2
  have hquad (x:Base) (hx:x∈ Ω):R x ^ 2=u x ^ 2 + w x ^ 2 + a x ^ 2:=by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩:=hframe x hx
    have hlen:=zAV (hD x hx) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp x hx).1 (hvperp x hx).2
    change zcY (v x) (a x) ^ 2=_
    rw [zye,← hlen]
  have huc (x:Base) (hx:x∈ U):0 < u x∧w x=0:=by
    exact zI2 (hcollar x hx).1 (hcollar x hx).2 (hframe x (hUΩ hx)).2.2.1
  obtain ⟨Z,hZ,hLZ,hZΩ,α,hα,hper,hmean,⟨W,hW,hCW,hWU,hzero⟩,τ,ht,hlarge⟩:=
    zax.Zma hC₀ hK hL hCL hKL hKU hU hΩ hCU hUΩ hLΩ
      hP hPK hlocal hR (zjS hv he₁) (zjS hv he₂) ha hRp hquad
      (fun x hx=>(huc x hx).1) (fun x hx=>(huc x hx).2) hap T
  let V:Base × ℝ→ Vec:=fun z=>R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)
  have hVs:ContDiffOn ℝ ∞ V (Z ×ˢ univ):=
    ((hR.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1)).smul
      ((hα.cos.smul ((he₁.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1))).add
        (hα.sin.smul ((he₂.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1))))
  have hVl (x:Base) (hx:x∈ Z) (t:ℝ):
      V (x,t) ⬝ᵥ V (x,t)=v x ⬝ᵥ v x + a x ^ 2:=by
    obtain ⟨h1,h2,h12,_,_,_,_⟩:=hframe x (hZΩ hx)
    exact (zNt (p:= ![Real.cos (α (x,t)),Real.sin (α (x,t))])
      h1 h2 h12 (Real.cos_sq_add_sin_sq (α (x,t))) (R x)).trans
      (zye (v x) (a x))
  refine ⟨Z,hZ,hLZ,hZΩ,α,hα,hper,V,hVs,(fun _=>rfl),?_,hVl,?_,
    ⟨W,hW,hCW,hWU,?_⟩,τ,ht,hlarge⟩
  · intro x hx
    have hcont:=(zeT.zjb hZ hα hx).continuous
    have hp:Continuous (fun t=> ![Real.cos (α (x,t)),Real.sin (α (x,t))]):=by
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.comp hcont
      · exact Real.continuous_sin.comp hcont
    exact (zNs (e₁ x) (e₂ x) (R x) hp (hmean x hx)).trans
      (zOK (hRp x (hZΩ hx)).ne' (hreconstruct x (hZΩ hx)))
  · intro x hx t
    have hf:=hframe x (hZΩ hx)
    have hpY:Y x ⬝ᵥ V (x,t)=0:=by
      dsimp [V]
      rw [dotProduct_smul]
      simp [direction,dotProduct_add,dotProduct_smul,hf.2.2.2.1,hf.2.2.2.2.2.1]
    have hpC:C x ⬝ᵥ V (x,t)=0:=by
      dsimp [V]
      rw [dotProduct_smul]
      simp [direction,dotProduct_add,dotProduct_smul,hf.2.2.2.2.1,hf.2.2.2.2.2.2]
    have hq:=Zeg (hD x (hZΩ hx)) hpY hpC (by rw [← hvproj x (hZΩ hx)]; exact hVl x hx t)
    simpa only [zg2,← hvproj x (hZΩ hx)] using hq
  · intro x hx haz t
    change R x • direction (e₁ x) (e₂ x) (α (x,t))=v x
    rw [hzero x hx haz t]
    simp only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
    change zcY (v x) (a x) • e₁ x=v x
    rw [haz,(hcollar x (hWU hx)).2]
    simpa only [zcY,zero_pow (by decide:2≠ 0),add_zero] using
      norm_smul_normalize (hcollar x (hWU hx)).1
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF RM zf4
lemma ZzN {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {K O P:Set Base} {C₀ L U Ω:Set zax.JetBase}
    (hC₀:IsCompact C₀) (hK:IsCompact K) (hL:IsCompact L)
    (hCL:C₀ ⊆ L) (hKL:MapsTo (zax.zaZ F) K L)
    (hO:IsOpen O) (hKO:K ⊆ O) (hOU: ∀ j∈ U,j.1 ∉ O)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C₀ ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {X Y C v e₁ e₂:zax.JetBase→ Vec} {a:zax.JetBase→ ℝ}
    (hv:ContDiffOn ℝ ∞ v Ω) (he₁:ContDiffOn ℝ ∞ e₁ Ω)
    (he₂:ContDiffOn ℝ ∞ e₂ Ω) (ha:ContDiffOn ℝ ∞ a Ω)
    (hD: ∀ x∈ Ω,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ Ω,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hvproj: ∀ x∈ Ω,v x=zaQ (Y x) (C x) (X x))
    (hcollar: ∀ x∈ U,v x≠ 0∧e₁ x=normalize (v x))
    (hn: ∀ x∈ Ω,v x≠ 0 ∨ a x≠ 0)
    (hap: ∀ x∈ L \ C₀,0 < a x) (T:ℝ):
    ∃ Z:Set zax.JetBase,IsOpen Z∧L ⊆ Z∧Z ⊆ Ω∧
      ∃ α:zax.JetBase × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
        (∀ x∈ Z,Function.Periodic (fun t=>α (x,t)) 1)∧
        ∃ V:zax.JetBase × ℝ→ Vec,ContDiffOn ℝ ∞ V (Z ×ˢ univ)∧
          (∀ z,V z=zcY (v z.1) (a z.1) • direction (e₁ z.1) (e₂ z.1) (α z))∧
          (∀ x∈ Z,(∫ t in 0..1,V (x,t))=v x)∧
          (∀ x∈ Z,∀ t,V (x,t) ⬝ᵥ V (x,t)=v x ⬝ᵥ v x + a x ^ 2)∧
          (∀ x∈ Z,∀ t,
            (X x - v x + V (x,t)) ⬝ᵥ (X x - v x + V (x,t))=X x ⬝ᵥ X x + a x ^ 2∧
            (X x - v x + V (x,t)) ⬝ᵥ Y x=X x ⬝ᵥ Y x)∧
          (∃ W:Set zax.JetBase,IsOpen W∧C₀ ⊆ W∧W ⊆ U∧
            ∀ x∈ W,a x=0→ ∀ t,V (x,t)=v x)∧
          ∃ τ:Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (zax.zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,T < fderiv ℝ (fun y=>α (zax.zaZ F y,0)) x (0,1)∧
              T < fderiv ℝ (fun y=>α (zax.zaZ F y,τ x)) x (0,1):=by
  let R:=fun x=>zcY (v x) (a x)
  let u:=fun x=>v x ⬝ᵥ e₁ x
  let w:=fun x=>v x ⬝ᵥ e₂ x
  have hR:=zth hv ha hn
  have hRp: ∀ x∈ Ω,0 < R x:=fun x hx=>zrd (hn x hx)
  have hvperp (x:zax.JetBase) (hx:x∈ Ω):Y x ⬝ᵥ v x=0∧C x ⬝ᵥ v x=0:=by
    rw [hvproj x hx]
    exact zgb (Y x) (C x) (X x) (hD x hx)
  have hreconstruct (x:zax.JetBase) (hx:x∈ Ω):
      zjx (e₁ x) (e₂ x) (za9 (e₁ x) (e₂ x) (v x))=v x:=by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩:=hframe x hx
    exact zxl (hD x hx) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp x hx).1 (hvperp x hx).2
  have hquad (x:zax.JetBase) (hx:x∈ Ω):R x ^ 2=u x ^ 2 + w x ^ 2 + a x ^ 2:=by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩:=hframe x hx
    have hlen:=zAV (hD x hx) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp x hx).1 (hvperp x hx).2
    change zcY (v x) (a x) ^ 2=_
    rw [zye,← hlen]
  have huc (x:zax.JetBase) (hx:x∈ U):0 < u x∧w x=0:=by
    exact zI2 (hcollar x hx).1 (hcollar x hx).2 (hframe x (hUΩ hx)).2.2.1
  obtain ⟨Z,hZ,hLZ,hZΩ,α,hα,hper,hmean,⟨W,hW,hCW,hWU,hzero⟩,τ,ht,hlarge⟩:=
    zax.Zmb hF hK hC₀ hL hCL hKL hO hKO hOU hU hΩ hCU hUΩ hLΩ
      hP hPK hlocal hR (zjS hv he₁) (zjS hv he₂) ha hRp hquad
      (fun x hx=>(huc x hx).1) (fun x hx=>(huc x hx).2) hap T
  let V:zax.JetBase × ℝ→ Vec:=fun z=>R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)
  have hVs:ContDiffOn ℝ ∞ V (Z ×ˢ univ):=
    ((hR.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1)).smul
      ((hα.cos.smul ((he₁.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1))).add
        (hα.sin.smul ((he₂.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1))))
  have hVl (x:zax.JetBase) (hx:x∈ Z) (t:ℝ):
      V (x,t) ⬝ᵥ V (x,t)=v x ⬝ᵥ v x + a x ^ 2:=by
    obtain ⟨h1,h2,h12,_,_,_,_⟩:=hframe x (hZΩ hx)
    exact (zNt (p:= ![Real.cos (α (x,t)),Real.sin (α (x,t))])
      h1 h2 h12 (Real.cos_sq_add_sin_sq (α (x,t))) (R x)).trans
      (zye (v x) (a x))
  refine ⟨Z,hZ,hLZ,hZΩ,α,hα,hper,V,hVs,(fun _=>rfl),?_,hVl,?_,
    ⟨W,hW,hCW,hWU,?_⟩,τ,ht,hlarge⟩
  · intro x hx
    have hcont:=(zeT.zjb hZ hα hx).continuous
    have hp:Continuous (fun t=> ![Real.cos (α (x,t)),Real.sin (α (x,t))]):=by
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.comp hcont
      · exact Real.continuous_sin.comp hcont
    exact (zNs (e₁ x) (e₂ x) (R x) hp (hmean x hx)).trans
      (zOK (hRp x (hZΩ hx)).ne' (hreconstruct x (hZΩ hx)))
  · intro x hx t
    have hf:=hframe x (hZΩ hx)
    have hpY:Y x ⬝ᵥ V (x,t)=0:=by
      dsimp [V]
      rw [dotProduct_smul]
      simp [direction,dotProduct_add,dotProduct_smul,hf.2.2.2.1,hf.2.2.2.2.2.1]
    have hpC:C x ⬝ᵥ V (x,t)=0:=by
      dsimp [V]
      rw [dotProduct_smul]
      simp [direction,dotProduct_add,dotProduct_smul,hf.2.2.2.2.1,hf.2.2.2.2.2.2]
    have hq:=Zeg (hD x (hZΩ hx)) hpY hpC (by rw [← hvproj x (hZΩ hx)]; exact hVl x hx t)
    simpa only [zg2,← hvproj x (hZΩ hx)] using hq
  · intro x hx haz t
    change R x • direction (e₁ x) (e₂ x) (α (x,t))=v x
    rw [hzero x hx haz t]
    simp only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
    change zcY (v x) (a x) • e₁ x=v x
    rw [haz,(hcollar x (hWU hx)).2]
    simpa only [zcY,zero_pow (by decide:2≠ 0),add_zero] using
      norm_smul_normalize (hcollar x (hWU hx)).1
end SR.VF
end
section
open scoped ContDiff
namespace SR.zbh
open RM SM WE
public def zac:JP.Base ≃L[ℝ] Base:=
  (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
@[simp] lemma zRB (p:JP.Base):zac p=(p 0,p 1):=rfl
@[simp] lemma zIi:zac (JP.cvV 0)=dx:=by
  simp [zRB,JP.cvV,dx]
@[simp] lemma zCF:zac (JP.cvV 1)=dy:=by
  simp [zRB,JP.cvV,dy]
public def decode (J:JP.LowJet):zax.JetBase:=
  ((J (.inl 0),J (.inl 1)),fun i a=>
    J (.inr (![1,2,3,4,6] i,a)))
lemma zp3:ContDiff ℝ ∞ decode:=by
  apply ContDiff.prodMk
  · exact (ContinuousLinearMap.proj (.inl 0):JP.LowJet→L[ℝ] ℝ).contDiff.prodMk
      (ContinuousLinearMap.proj (.inl 1):JP.LowJet→L[ℝ] ℝ).contDiff
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro a
    exact (ContinuousLinearMap.proj (.inr (![1,2,3,4,6] i,a)):
      JP.LowJet→L[ℝ] ℝ).contDiff
lemma ZuB (f:Base→ ℝ) (hf:ContDiff ℝ ∞ f) (w:List (Fin 2)):
    zcw (w.map JP.cvV) (f ∘ zac)=
      (zcw (w.map (fun i=>zac (JP.cvV i))) f) ∘ zac:=by
  induction w with
  | nil=>rfl
  | cons i w ih=>
    simp only [List.map_cons,zcw]
    rw [ih]
    funext p
    have hs:ContDiff ℝ ∞
        (zcw (w.map (fun i=>zac (JP.cvV i))) f):=
      contDiffOn_univ.mp (znH isOpen_univ hf.contDiffOn _)
    rw [fderiv_comp p (hs.differentiable (by simp) _) zac.differentiableAt,
      zac.fderiv,ContinuousLinearMap.comp_apply]
    rfl
lemma ZuC {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (w:List Base) (a:Fin 4):
    zcw w (fun p=>F p a)=fun p=>zcw w F p a:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    simp only [zcw]
    rw [ih]
    funext p
    have hs:ContDiff ℝ ∞ (zcw w F):=
      contDiffOn_univ.mp (znH isOpen_univ hF.contDiffOn w)
    rw [fderiv_apply (hs.differentiable (by simp) p) a]
    rfl
lemma zkB {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:JP.Base):
    decode (JP.lowJet (F ∘ zac) p)=zax.zaZ F (zac p):=by
  apply Prod.ext
  · rfl
  · funext i a
    change JP.jet (F ∘ zac) (JP.lowWord (![1,2,3,4,6] i)) a p=
      zbY F (zac p) i a
    have he (w:List (Fin 2)):JP.jet (F ∘ zac) w a p=
        zcw (w.map (fun j=>zac (JP.cvV j))) F (zac p) a:=by
      change zcw (w.map JP.cvV)
        ((fun q=>F q a) ∘ zac) p=_
      rw [ZuB _ (contDiff_pi.mp hF a) w,Function.comp_apply,ZuC hF]
    rw [he]
    fin_cases i <;> simp [JP.lowWord,zbY,zcw,zaa,
      JP.cvV,dx,dy] <;> rfl
end SR.zbh
end
section
open scoped ContDiff
namespace SR.zaE
open RM JP
public abbrev Euclidean:=EuclideanSpace ℝ (Fin 4)
public def toEuclidean:RVec 4 ≃L[ℝ] Euclidean:=sC.symm
lemma zsa (v w:RVec 4):
    inner ℝ (toEuclidean v) (toEuclidean w)=v ⬝ᵥ w:=by
  simpa [toEuclidean] using (zeQ (sC.symm v)
    (sC.symm w)).symm
lemma zEu (v w:RVec 4):
    zeH.gramDet (toEuclidean v) (toEuclidean w)=
      NF.gramDet v w:=by
  simp only [zeH.gramDet,NF.gramDet,zsa]
public def slot (i:Fin 7) (J:LowJet):RVec 4:=fun a=>J (.inr (i,a))
lemma zjG (i:Fin 7):ContDiff ℝ ∞ (slot i):=by
  apply contDiff_pi.mpr
  intro a
  exact (ContinuousLinearMap.proj (.inr (i,a)):LowJet→L[ℝ] ℝ).contDiff
lemma XEi (J:LowJet):(zbh.decode J).2 0=slot 1 J:=rfl
lemma XEj (J:LowJet):(zbh.decode J).2 1=slot 2 J:=rfl
lemma XEk (J:LowJet):(zbh.decode J).2 4=slot 6 J:=rfl
lemma ZRk {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (p:JP.Base):
    fderiv ℝ (fun q=>slot 2 (lowJet G q)) p (cvV 1)=slot 6 (lowJet G p):=by
  funext a
  have hs:=(zjG 2).comp (zep hG)
  have he:=congrArg (fun L:JP.Base→L[ℝ] ℝ=>L (cvV 1))
    (fderiv_apply (hs.differentiable (by simp) p) a)
  calc
    _=fderiv ℝ (fun q=>lowJet G q (.inr (2,a))) p (cvV 1):=he.symm
    _=zgM G 1 p (.inr (2,a)):=zL9 G 1 _ p
    _=slot 6 (lowJet G p) a:=rfl
lemma zKK {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (p:JP.Base):
    fderiv ℝ (fun q=>toEuclidean (slot 2 (lowJet G q))) p (cvV 1)=
      toEuclidean (slot 6 (lowJet G p)):=by
  have hs:=(zjG 2).comp (zep hG)
  have hd:=(toEuclidean.hasFDerivAt.comp p
    (hs.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _=toEuclidean (fderiv ℝ (fun q=>slot 2 (lowJet G q)) p (cvV 1)):=
      congrArg (fun L:JP.Base→L[ℝ] Euclidean=>L (cvV 1)) hd
    _=_:=congrArg toEuclidean (ZRk hG p)
lemma Zhk (X Y C w:RVec 4)
    (hY:Y ⬝ᵥ w=0) (hC:C ⬝ᵥ w=0):
    (X - zaQ Y C X) ⬝ᵥ w=0:=by
  simp only [zaQ,sub_dotProduct,smul_dotProduct,hY,hC,
    smul_eq_mul,mul_zero,sub_zero,sub_self]
end SR.zaE
end
section
open Set
open scoped ContDiff
namespace SR.SV
open RM JP zaE zaR
open zbm zeT
public def normal (J:LowJet):RVec 4:=zaQ (slot 2 J) (slot 6 J) (slot 1 J)
public def tangent (J:LowJet):RVec 4:=slot 1 J - normal J
public structure Loop (O:TopologicalSpace.Opens LowJet) where
  amplitude:LowJet→ ℝ
  smoothAmplitude:ContDiffOn ℝ ∞ amplitude O
  velocity:LowJet × ℝ→ RVec 4
  smoothVelocity:ContDiffOn ℝ ∞ velocity (O ×ˢ univ)
  periodic: ∀ J∈ O,Function.Periodic (fun t=>velocity (J,t)) 1
  gram_ne: ∀ J∈ O,NF.gramDet (slot 2 J) (slot 6 J)≠ 0
  nonzero: ∀ J∈ O,normal J≠ 0 ∨ amplitude J≠ 0
  perpY: ∀ J∈ O,∀ t,slot 2 J ⬝ᵥ velocity (J,t)=0
  perpC: ∀ J∈ O,∀ t,slot 6 J ⬝ᵥ velocity (J,t)=0
  length: ∀ J∈ O,∀ t,velocity (J,t) ⬝ᵥ velocity (J,t)=
    normal J ⬝ᵥ normal J + amplitude J ^ 2
  mean: ∀ J∈ O,(∫ t in 0..1,velocity (J,t))=normal J
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
include l in
lemma zxQ:ContDiffOn ℝ ∞ normal O:=by
  intro J hJ
  exact (zgI (zjG 2).contDiffAt
    (zjG 6).contDiffAt (zjG 1).contDiffAt (l.gram_ne J hJ)).contDiffWithinAt
include l in
lemma zGK:ContDiffOn ℝ ∞ tangent O:=(zjG 1).contDiffOn.sub l.zxQ
public def q (J:LowJet):ℝ:=normal J ⬝ᵥ normal J + l.amplitude J ^ 2
lemma smoothQ:ContDiffOn ℝ ∞ l.q O:=
  (VF.zjS l.zxQ l.zxQ).add (l.smoothAmplitude.pow 2)
lemma q_pos {J:LowJet} (hJ:J∈ O):0 < l.q J:=by
  exact Real.sqrt_pos.mp (VF.zrd (l.nonzero J hJ))
public def ziK:LowJet→ C(Period,Euclidean):=
  zpJ (fun z=>zaE.toEuclidean (l.velocity z)) O O.isOpen
    (zaE.toEuclidean.contDiff.comp_contDiffOn l.smoothVelocity)
    (fun J hJ t=>congrArg zaE.toEuclidean (l.periodic J hJ t))
lemma zrX {J:LowJet} (hJ:J∈ O) (t:ℝ):
    l.ziK J (t:Period)=zaE.toEuclidean (l.velocity (J,t)):=
  ztu _ _ _ _ _ hJ t
lemma zp6:
    ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>l.ziK z.1 (z.2:Period))
      (O ×ˢ univ):=zyE _ _ _ _ _
lemma Zvh {J:LowJet} (hJ:J∈ O):
    average (l.ziK J)=zaE.toEuclidean (normal J):=by
  rw [average,← zbT.zfJ]
  simp only [l.zrX hJ]
  have hi:IntervalIntegrable (fun t=>l.velocity (J,t)) MeasureTheory.volume 0 1:=
    (zjb O.isOpen l.smoothVelocity hJ).continuous.intervalIntegrable 0 1
  exact (zaE.toEuclidean.toContinuousLinearMap.intervalIntegral_comp_comm hi).trans
    (congrArg zaE.toEuclidean (l.mean J hJ))
lemma zzu {J:LowJet} (hJ:J∈ O) (t:Period):
    inner ℝ (l.ziK J t) (l.ziK J t)=l.q J:=by
  refine Quotient.inductionOn' t ?_
  intro t
  rw [l.zrX hJ,zsa]
  exact l.length J hJ t
public def plane (J:LowJet):Submodule ℝ Euclidean:=
  LinearMap.ker (innerSL ℝ (zaE.toEuclidean (slot 2 J))).toLinearMap ⊓
    LinearMap.ker (innerSL ℝ (zaE.toEuclidean (slot 6 J))).toLinearMap
lemma zE0 {J:LowJet} {w:Euclidean}:
    w∈ plane J↔inner ℝ (zaE.toEuclidean (slot 2 J)) w=0∧
      inner ℝ (zaE.toEuclidean (slot 6 J)) w=0:=Iff.rfl
lemma ZTX {J:LowJet} {w:Euclidean} (hw:w∈ plane J):
    inner ℝ (zaE.toEuclidean (tangent J)) w=0:=by
  obtain ⟨hy,hc⟩:=zE0.mp hw
  have hw':zaE.toEuclidean (zaE.toEuclidean.symm w)=w:=zaE.toEuclidean.apply_symm_apply w
  rw [← hw',zsa] at hy hc ⊢
  exact Zhk _ _ _ _ hy hc
public def geometry {S:TopologicalSpace.Opens JP.Base}
    (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O):Geometry (E:=Euclidean) S (cvV 1) where
  plane p:=plane (lowJet G p)
  Y p:=zaE.toEuclidean (slot 2 (lowJet G p))
  C p:=zaE.toEuclidean (slot 6 (lowJet G p))
  X₀ p:=zaE.toEuclidean (tangent (lowJet G p))
  smoothY:=(zaE.toEuclidean.contDiff.comp ((zjG 2).comp (zep hG))).contDiffOn
  smoothC:=(zaE.toEuclidean.contDiff.comp ((zjG 6).comp (zep hG))).contDiffOn
  smoothX₀:=zaE.toEuclidean.contDiff.comp_contDiffOn
    (l.zGK.comp (zep hG).contDiffOn hGO)
  derivativeY p _:=zKK hG p
  gram_ne p hp:=by rw [zEu]; exact l.gram_ne _ (hGO hp)
  perpY _ _ _ hw:=(zE0.mp hw).1
  perpC _ _ _ hw:=(zE0.mp hw).2
  perpX₀ _ _ _ hw:=ZTX hw
  V:=Family.ofLocal (fun p=>l.ziK (lowJet G p))
    (l.zp6.comp
      ((zep hG).contDiffOn.comp contDiffOn_fst (fun z _=>mem_univ z.1)
        |>.prodMk contDiffOn_snd) (fun z hz=>⟨hGO hz.1,mem_univ z.2⟩))
  V_mem p hp t:=by
    rw [Family.zj2 _ _ hp]
    refine Quotient.inductionOn' t ?_
    intro t
    rw [l.zrX (hGO hp)]
    apply zE0.mpr
    constructor
    · rw [zsa]; exact l.perpY _ (hGO hp) t
    · rw [zsa]; exact l.perpC _ (hGO hp) t
  q p:=l.q (lowJet G p)
  smoothq:=l.smoothQ.comp (zep hG).contDiffOn hGO
  q_pos _ hp:=l.q_pos (hGO hp)
  circle p hp t:=by
    rw [Family.zj2 _ _ hp]
    exact l.zzu (hGO hp) t
end Loop
end SR.SV
end
section
open Set
open scoped ContDiff
namespace SR.SV
open RM JP zaE zbh
public def zg1 (Ω:TopologicalSpace.Opens zax.JetBase):
    TopologicalSpace.Opens LowJet:=
  ⟨decode ⁻¹' Ω,Ω.isOpen.preimage zp3.continuous⟩
public def Loop.Zbd {Ω:TopologicalSpace.Opens zax.JetBase}
    {a:zax.JetBase→ ℝ} {V:zax.JetBase × ℝ→ RVec 4}
    (ha:ContDiffOn ℝ ∞ a Ω) (hV:ContDiffOn ℝ ∞ V (Ω ×ˢ univ))
    (hper: ∀ j∈ Ω,Function.Periodic (fun t=>V (j,t)) 1)
    (hD: ∀ j∈ Ω,NF.gramDet (j.2 1) (j.2 4)≠ 0)
    (hn: ∀ j∈ Ω,zaQ (j.2 1) (j.2 4) (j.2 0)≠ 0 ∨ a j≠ 0)
    (hy: ∀ j∈ Ω,∀ t,j.2 1 ⬝ᵥ V (j,t)=0)
    (hc: ∀ j∈ Ω,∀ t,j.2 4 ⬝ᵥ V (j,t)=0)
    (hlen: ∀ j∈ Ω,∀ t,V (j,t) ⬝ᵥ V (j,t)=
      zaQ (j.2 1) (j.2 4) (j.2 0) ⬝ᵥ
        zaQ (j.2 1) (j.2 4) (j.2 0) + a j ^ 2)
    (hm: ∀ j∈ Ω,(∫ t in 0..1,V (j,t))=zaQ (j.2 1) (j.2 4) (j.2 0)):
    Loop (zg1 Ω) where
  amplitude:=a ∘ decode
  smoothAmplitude:=ha.comp zp3.contDiffOn (fun _ hJ=>hJ)
  velocity z:=V (decode z.1,z.2)
  smoothVelocity:=hV.comp
    ((zp3.contDiffOn.comp contDiffOn_fst (fun z _=>mem_univ z.1)).prodMk
      contDiffOn_snd) (fun _ hz=>⟨hz.1,hz.2⟩)
  periodic J hJ:=hper (decode J) hJ
  gram_ne J hJ:=hD (decode J) hJ
  nonzero J hJ:=hn (decode J) hJ
  perpY J hJ:=hy (decode J) hJ
  perpC J hJ:=hc (decode J) hJ
  length J hJ:=hlen (decode J) hJ
  mean J hJ:=hm (decode J) hJ
lemma zQY {Ω:TopologicalSpace.Opens zax.JetBase}
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:JP.Base}
    (hp:zax.zaZ F (zac p)∈ Ω):
    lowJet (F ∘ zac) p∈ zg1 Ω:=by
  change decode (lowJet (F ∘ zac) p)∈ Ω
  rwa [zkB hF]
end SR.SV
end
section
open Set
open scoped ContDiff
namespace SR.SV
open RM JP zaE zbh
open VF NF zf4
public def zdj (j:zax.JetBase):Vec:=
  zaQ (j.2 1) (j.2 4) (j.2 0)
lemma zjV (i:Fin 5):
    ContDiff ℝ ∞ (fun j:zax.JetBase=>j.2 i):=
  (ContinuousLinearMap.proj i:zeL→L[ℝ] Vec).contDiff.comp contDiff_snd
lemma zwO {Ω:Set zax.JetBase}
    (hD: ∀ j∈ Ω,gramDet (j.2 1) (j.2 4)≠ 0):
    ContDiffOn ℝ ∞ zdj Ω:=by
  intro j hj
  exact (zgI (zjV 1).contDiffAt
    (zjV 4).contDiffAt (zjV 0).contDiffAt (hD j hj)).contDiffWithinAt
lemma zTG {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {K O P:Set SM.Base} {C₀ L U Ω:Set zax.JetBase}
    (hC₀:IsCompact C₀) (hK:IsCompact K) (hL:IsCompact L)
    (hCL:C₀ ⊆ L) (hKL:MapsTo (zax.zaZ F) K L)
    (hO:IsOpen O) (hKO:K ⊆ O) (hOU: ∀ j∈ U,j.1 ∉ O)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C₀ ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {e₁ e₂:zax.JetBase→ Vec} {a:zax.JetBase→ ℝ}
    (he₁:ContDiffOn ℝ ∞ e₁ Ω) (he₂:ContDiffOn ℝ ∞ e₂ Ω)
    (ha:ContDiffOn ℝ ∞ a Ω) (hD: ∀ j∈ Ω,gramDet (j.2 1) (j.2 4)≠ 0)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    (hcollar: ∀ j∈ U,zdj j≠ 0∧e₁ j=normalize (zdj j))
    (hn: ∀ j∈ Ω,zdj j≠ 0 ∨ a j≠ 0)
    (hap: ∀ j∈ L \ C₀,0 < a j) (T:ℝ):
    ∃ Z:TopologicalSpace.Opens zax.JetBase,L ⊆ Z∧(Z:Set _) ⊆ Ω∧
      ∃ l:Loop (zg1 Z),(∀ J,l.amplitude J=a (decode J))∧
        (∃ W:Set zax.JetBase,IsOpen W∧C₀ ⊆ W∧W ⊆ U∧
          ∀ J,decode J∈ W→ a (decode J)=0→ ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zax.JetBase × ℝ→ ℝ,
          ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J)) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          ∃ τ:SM.Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (zax.zaZ F x,t)) θ=0↔
                θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,
              T < fderiv ℝ (fun y=>α (zax.zaZ F y,0)) x (0,1)∧
              T < fderiv ℝ (fun y=>α (zax.zaZ F y,τ x)) x (0,1):=by
  obtain ⟨Z,hZ,hLZ,hZΩ,α,hα,hper,V,hVs,hV,hm,hlen,_,
    ⟨W,hW,hCW,hWU,hzero⟩,τ,hturn,hlarge⟩:=ZzN (X:=fun j=>j.2 0) (Y:=fun j=>j.2 1)
      (C:=fun j=>j.2 4) (v:=zdj) hF
      hC₀ hK hL hCL hKL hO hKO hOU hU hΩ hCU hUΩ hLΩ hP hPK hlocal
      (zwO hD) he₁ he₂ ha hD hframe (fun _ _=>rfl) hcollar hn hap T
  have hVp: ∀ j∈ Z,Function.Periodic (fun t=>V (j,t)) 1:=by
    intro j hj
    have he:(fun t=>V (j,t))=
        (fun θ=>zcY (zdj j) (a j) • direction (e₁ j) (e₂ j) θ) ∘
          (fun t=>α (j,t)):=funext (fun t=>hV (j,t))
    rw [he]
    exact (hper j hj).comp _
  have hVy: ∀ j∈ Z,∀ t,j.2 1 ⬝ᵥ V (j,t)=0:=by
    intro j hj t
    rw [hV (j,t),dotProduct_smul]
    simp [direction,dotProduct_add,dotProduct_smul,(hframe j (hZΩ hj)).2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.1]
  have hVc: ∀ j∈ Z,∀ t,j.2 4 ⬝ᵥ V (j,t)=0:=by
    intro j hj t
    rw [hV (j,t),dotProduct_smul]
    simp [direction,dotProduct_add,dotProduct_smul,(hframe j (hZΩ hj)).2.2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.2]
  let Z':TopologicalSpace.Opens zax.JetBase:=⟨Z,hZ⟩
  let l:Loop (zg1 Z'):=Loop.Zbd (ha.mono hZΩ) hVs hVp
    (fun j hj=>hD j (hZΩ hj)) (fun j hj=>hn j (hZΩ hj)) hVy hVc hlen hm
  refine ⟨Z',hLZ,hZΩ,l,(fun _=>rfl),⟨W,hW,hCW,hWU,?_⟩,
    α,hα,hper,?_,τ,hturn,hlarge⟩
  · intro J hJ haz t
    exact hzero (decode J) hJ haz t
  · intro J t
    exact hV (decode J,t)
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai
public abbrev zbo:=zax.JetBase
public def zqn (j:zbo):ℝ:=gramDet (j.2 0) (j.2 1)
public def zn4 (j:zbo):Base:=
  (((j.2 1 ⬝ᵥ j.2 1)*(j.2 0 ⬝ᵥ j.2 4)-(j.2 0 ⬝ᵥ j.2 1)*(j.2 1 ⬝ᵥ j.2 4))/zqn j,
   ((j.2 0 ⬝ᵥ j.2 0)*(j.2 1 ⬝ᵥ j.2 4)-(j.2 0 ⬝ᵥ j.2 1)*(j.2 0 ⬝ᵥ j.2 4))/zqn j)
public def zo3 (j:zbo):Vec:=zaQ (j.2 0) (j.2 1) (j.2 4)
public def zz5 (n:Base→ Vec) (j:zbo):Vec:=
  zaQ (j.2 0) (j.2 1) (n j.1)
public def zsf (n:Base→ Vec) (j:zbo):Vec:=
  normalize (zz5 n j)
private lemma zEJ (a b:Fin 5):
    ContDiff ℝ ∞ (fun j:zbo=>j.2 a ⬝ᵥ j.2 b):=by
  unfold dotProduct
  apply ContDiff.sum
  intro k _
  exact ((contDiff_apply ℝ ℝ k).comp (zjV a)).mul
    ((contDiff_apply ℝ ℝ k).comp (zjV b))
lemma zLU:ContDiff ℝ ∞ zqn:=by
  exact ((zEJ 0 0).mul
    (zEJ 1 1)).sub
      ((zEJ 0 1).pow 2)
lemma ZCm {j:zbo}
    (hj:zqn j≠ 0):ContDiffAt ℝ ∞ zn4 j:=by
  have hd (a b:Fin 5):ContDiffAt ℝ ∞ (fun z:zbo=>z.2 a ⬝ᵥ z.2 b) j:=
    (zEJ a b).contDiffAt
  exact (((hd 1 1).mul (hd 0 4)).sub ((hd 0 1).mul (hd 1 4))).div
      zLU.contDiffAt hj |>.prodMk
    ((((hd 0 0).mul (hd 1 4)).sub ((hd 0 1).mul (hd 0 4))).div
      zLU.contDiffAt hj)
lemma ZCB {j:zbo} (hj:zqn j≠ 0):
    ContDiffAt ℝ ∞ zo3 j:=
  zgI (zjV 0).contDiffAt (zjV 1).contDiffAt
    (zjV 4).contDiffAt hj
lemma zZf {n:Base→ Vec} {j:zbo}
    (hn:ContDiffAt ℝ ∞ n j.1) (hj:zqn j≠ 0):
    ContDiffAt ℝ ∞ (zz5 n) j:=
  zgI (zjV 0).contDiffAt (zjV 1).contDiffAt
    (hn.comp j contDiffAt_fst) hj
lemma ZCy {n:Base→ Vec} {j:zbo}
    (hn:ContDiffAt ℝ ∞ n j.1) (hj:zqn j≠ 0)
    (hproj:zz5 n j≠ 0):
    ContDiffAt ℝ ∞ (zsf n) j:=
  zoa (zZf hn hj) hproj
lemma ZCn (j:zbo):
    j.2 4=(zn4 j).1 • j.2 0 +
      (zn4 j).2 • j.2 1 + zo3 j:=by
  unfold zn4 zo3 zaQ zqn
  abel
lemma Zd4 {X Y n:Vec} (hX:X ⬝ᵥ n=0) (hY:Y ⬝ᵥ n=0):
    zaQ X Y n=n:=by
  simp [zaQ,hX,hY]
lemma ZCx {F n:Base→ Vec} {p:Base}
    (hX:zaa dx F p ⬝ᵥ n p=0) (hY:zaa dy F p ⬝ᵥ n p=0)
    (hn:n p ⬝ᵥ n p=1):zsf n (zax.zaZ F p)=n p:=by
  change normalize (zaQ (zaa dx F p) (zaa dy F p) (n p))=n p
  rw [Zd4 hX hY,zFa hn]
lemma ZCl {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base):zn4 (zax.zaZ F p)=
      zgq (zcB F p,fderiv ℝ (zcB F) p) 2:=by
  rw [zYB hF p]
  rfl
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai
public def zpd (U:Set Base) (n:Base→ Vec):Set zbo:=
  {j | j.1∈ U∧zqn j≠ 0∧
    (zn4 j).1 < 0∧zz5 n j≠ 0}
lemma Zc7 {U:Set Base} (hU:IsOpen U) {n:Base→ Vec}
    (hn:ContDiffOn ℝ ∞ n U):IsOpen (zpd U n):=by
  rw [isOpen_iff_mem_nhds]
  intro j hj
  have hp:=hn.contDiffAt (hU.mem_nhds hj.1)
  have hu:=(hU.preimage continuous_fst).mem_nhds hj.1
  have hD:=zLU.continuous.continuousAt.eventually_ne hj.2.1
  have hmu:=(ZCm hj.2.1).fst.continuousAt.eventually
    (gt_mem_nhds hj.2.2.1)
  have hproj:=(zZf hp hj.2.1).continuousAt.eventually_ne hj.2.2.2
  filter_upwards [hu,hD,hmu,hproj] with k hk hd hm hp
  exact ⟨hk,hd,hm,hp⟩
lemma zNE {U:Set Base} {n:Base→ Vec}
    {j:zbo} (hj:j∈ zpd U n):
    gramDet (j.2 0) (j.2 1)≠ 0∧(zn4 j).1 < 0∧
      j.2 0 ⬝ᵥ zo3 j=0∧j.2 1 ⬝ᵥ zo3 j=0∧
      j.2 4=(zn4 j).1 • j.2 0 +
        (zn4 j).2 • j.2 1 + zo3 j∧
      j.2 0 ⬝ᵥ zsf n j=0∧j.2 1 ⬝ᵥ zsf n j=0∧
      zsf n j ⬝ᵥ zsf n j=1:=by
  have hB:=zgb (j.2 0) (j.2 1) (j.2 4) hj.2.1
  have hN:=zgb (j.2 0) (j.2 1) (n j.1) hj.2.1
  exact ⟨hj.2.1,hj.2.2.1,hB.1,hB.2,ZCn j,
    zjR hN.1,zjR hN.2,zo8 hj.2.2.2⟩
lemma zQZ {F n:Base→ Vec}
    (hF:ContDiff ℝ ∞ F) {U:Set Base} {p:Base} (hp:p∈ U)
    (hI:Function.Injective (fderiv ℝ F p))
    (hN:zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess:0 < zcp (zcB F) Prod.fst p dy dy):
    zax.zaZ F p∈ zpd U n:=by
  have hmu:(zn4 (zax.zaZ F p)).1 < 0:=by
    rw [ZCl hF]
    rw [zJR] at hHess
    exact neg_pos.mp hHess
  have hpN:zz5 n (zax.zaZ F p)=n p:=by
    exact Zd4 hN.1 hN.2.1
  refine ⟨hp,zfX _ hI,hmu,?_⟩
  rw [hpN]
  intro hz
  have hh:=hN.2.2
  rw [hz] at hh
  norm_num at hh
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai
lemma zlr {U:Set Base} {n:Base→ Vec}
    {j:zbo} (hj:j∈ zpd U n):
    gramDet (j.2 1) (j.2 4)≠ 0:=by
  obtain ⟨hD,hmu,hXB,hYB,hC,_,_,_⟩:=zNE hj
  exact (zHG hD hmu.ne hXB hYB hC).ne'
lemma zKW {F n:Base→ Vec}
    (hF:ContDiff ℝ ∞ F) {U C₀:Set Base} (hU:IsOpen U)
    (hn:ContDiffOn ℝ ∞ n U) (hC₀:IsCompact C₀) (hCU:C₀ ⊆ U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (hboundary: ∀ p∈ C₀,zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p):
    ∃ W:Set zbo,IsOpen W∧zax.zaZ F '' C₀ ⊆ W∧
      W ⊆ zpd U n∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ (zpd U n)∧
        ContDiffOn ℝ ∞ e₂ (zpd U n)∧
        (∀ j∈ zpd U n,
          e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧
          j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
        (∀ j∈ W,zdj j≠ 0∧e₁ j=normalize (zdj j)):=by
  let Ω:=zpd U n
  have hΩ:IsOpen Ω:=Zc7 hU hn
  have hmem (p:Base) (hp:p∈ U):zax.zaZ F p∈ Ω:=
    zQZ hF hp (hI p hp) (hN p hp) (hHess p hp)
  have hK:IsCompact (zax.zaZ F '' C₀):=
    hC₀.image (zax.zjU hF).continuous
  have hKΩ:zax.zaZ F '' C₀ ⊆ Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    exact hmem p (hCU hp)
  have hBn:ContDiffOn ℝ ∞ zo3 Ω:=
    fun j hj=>(ZCB hj.2.1).contDiffWithinAt
  have hNn:ContDiffOn ℝ ∞ (zsf n) Ω:=by
    intro j hj
    exact (ZCy (hn.contDiffAt (hU.mem_nhds hj.1)) hj.2.1 hj.2.2.2).contDiffWithinAt
  have hb: ∀ j∈ zax.zaZ F '' C₀,
      zo3 j≠ 0∧normalize (zo3 j)≠ -zsf n j:=by
    rintro _ ⟨p,hp,rfl⟩
    have he:zo3 (zax.zaZ F p)=zaf F dy dy p:=rfl
    rw [he,ZCx (hN p (hCU hp)).1 (hN p (hCU hp)).2.1 (hN p (hCU hp)).2.2]
    exact hboundary p hp
  obtain ⟨W,hW,hKW,hWΩ,e₁,e₂,he₁,he₂,hframe,hfirst⟩:=ZwL
    hK hΩ hKΩ (zjV 0).contDiffOn (zjV 1).contDiffOn
    (zjV 4).contDiffOn hBn hNn
    (fun j hj=>zNE hj) hb
  refine ⟨W,hW,hKW,hWΩ,e₁,e₂,he₁,he₂,hframe,?_⟩
  intro j hj
  have he:e₁ j=normalize (zdj j):=hfirst j hj
  refine ⟨?_,he⟩
  intro hz
  have hu:=(hframe j (hWΩ hj)).1
  rw [he,hz] at hu
  norm_num [VF.normalize] at hu
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai
public def zkZ (U:Set Base) (n:Base→ Vec) (a:Base→ ℝ):Set zbo:=
  {j | j∈ zpd U n∧(zdj j≠ 0 ∨ a j.1≠ 0)}
lemma zPg {U:Set Base} (hU:IsOpen U) {n:Base→ Vec}
    (hn:ContDiffOn ℝ ∞ n U) {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a):
    IsOpen (zkZ U n a):=by
  have hΩ:=Zc7 hU hn
  rw [isOpen_iff_mem_nhds]
  intro j hj
  have hjΩ:=hj.1
  have hv:ContDiffAt ℝ ∞ zdj j:=
    zgI (zjV 1).contDiffAt (zjV 4).contDiffAt
      (zjV 0).contDiffAt (zlr hjΩ)
  have hamp:ContinuousAt (fun j:zbo=>a j.1) j:=
    (ha.continuous.comp continuous_fst).continuousAt
  rcases hj.2 with hv0 | ha0
  · filter_upwards [hΩ.mem_nhds hjΩ,hv.continuousAt.eventually_ne hv0] with k hk hvk
    exact ⟨hk,Or.inl hvk⟩
  · filter_upwards [hΩ.mem_nhds hjΩ,hamp.eventually_ne ha0] with k hk hak
    exact ⟨hk,Or.inr hak⟩
lemma zHX {F n:Base→ Vec}
    (hF:ContDiff ℝ ∞ F) {a:Base→ ℝ} {U:Set Base} {p:Base} (hp:p∈ U)
    (hI:Function.Injective (fderiv ℝ F p))
    (hN:zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess:0 < zcp (zcB F) Prod.fst p dy dy)
    (hboundary:a p=0→ zaf F dy dy p≠ 0):
    zax.zaZ F p∈ zkZ U n a:=by
  have hj:=zQZ hF hp hI hN hHess
  refine ⟨hj,?_⟩
  by_cases ha:a p=0
  · left
    have hg:=zlr hj
    have hgeom:=zNE hj
    have hb:=hboundary ha
    have hproj:=zNO hgeom.1 hgeom.2.1.ne hgeom.2.2.1 hgeom.2.2.2.1
      hgeom.2.2.2.2.1 hgeom.2.2.1 hgeom.2.2.2.1 hb
    have he:=zNP hg hgeom.2.2.2.2.1
    intro hv
    apply hproj
    rw [he]
    change -((zn4 (zax.zaZ F p)).1) •
      zdj (zax.zaZ F p)=0
    rw [hv,smul_zero]
  · exact Or.inr ha
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai zbh
lemma ZY6 {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U K P:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    (hK:IsCompact K) (hKT:K ⊆ T) (haK: ∀ p∈ K,0 < a p)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0) (turn:ℝ):
    ∃ Z:TopologicalSpace.Opens zbo,zax.zaZ F '' T ⊆ Z∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ Z∧ContDiffOn ℝ ∞ e₂ Z∧
        (∀ j∈ Z,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
      ∃ l:Loop (zg1 Z),
        (∀ J,l.amplitude J=a (decode J).1)∧
        (∃ W:Set zbo,IsOpen W∧
          zax.zaZ F '' {p∈ T | a p=0} ⊆ W∧
          ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          ∃ τ:Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (zax.zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,
              turn < fderiv ℝ (fun y=>α (zax.zaZ F y,0)) x dy∧
              turn < fderiv ℝ (fun y=>α (zax.zaZ F y,τ x)) x dy:=by
  let C₀:Set Base:={p∈ T | a p=0}
  have hC:IsCompact C₀:=hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hCU:C₀ ⊆ U:=fun _ hp=>hTU hp.1
  obtain ⟨W,hW,hCW,hWΩ,e₁,e₂,he₁,he₂,hframe,hcollar⟩:=zKW
    hF hU hn hC hCU hI hN hHess (fun p hp=>hboundary p hp.1 hp.2)
  let Ω:=zkZ U n a
  have hΩ:IsOpen Ω:=zPg hU hn ha
  let L:=zax.zaZ F '' T
  let Cj:=zax.zaZ F '' C₀
  have hL:IsCompact L:=hT.image (zax.zjU hF).continuous
  have hCj:IsCompact Cj:=hC.image (zax.zjU hF).continuous
  have hLΩ:L ⊆ Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    exact zHX hF (hTU hp) (hI p (hTU hp))
      (hN p (hTU hp)) (hHess p (hTU hp)) (fun h=>(hboundary p hp h).1)
  obtain ⟨O,hO,hKO,_,hOpos⟩:=zax.zjM hK
    (isOpen_lt continuous_const ha.continuous) haK
  let V:Set zbo:=W ∩ ((Prod.fst ⁻¹' closure O)ᶜ ∩ Ω)
  have hV:IsOpen V:=hW.inter ((isClosed_closure.preimage continuous_fst).isOpen_compl.inter hΩ)
  have hCV:Cj ⊆ V:=by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨hCW (mem_image_of_mem _ hp),?_,hLΩ (mem_image_of_mem _ hp.1)⟩
    change p ∉ closure O
    intro hx
    have:=hOpos hx
    change 0 < a p at this
    rw [hp.2] at this
    exact lt_irrefl _ this
  have hAmp: ∀ j∈ L \ Cj,0 < a j.1:=by
    rintro j ⟨⟨p,hp,rfl⟩,hj⟩
    apply lt_of_le_of_ne (haT p hp)
    intro hz
    exact hj (mem_image_of_mem _ ⟨hp,hz.symm⟩)
  have hCL:Cj ⊆ L:=image_mono (fun _ hp=>hp.1)
  have hKL:MapsTo (zax.zaZ F) K L:=
    fun _ hx=>mem_image_of_mem _ (hKT hx)
  have hVΩ:V ⊆ Ω:=fun _ hj=>hj.2.2
  have he1:ContDiffOn ℝ ∞ e₁ Ω:=he₁.mono (fun _ hj=>hj.1)
  have he2:ContDiffOn ℝ ∞ e₂ Ω:=he₂.mono (fun _ hj=>hj.1)
  have hfr:=fun j (hj:j∈ Ω)=>hframe j hj.1
  obtain ⟨Z,hLZ,hZΩ,l,hl,hzero,α,hα,hper,hvel,τ,hturn,hlarge⟩:=zTG
    hF hCj hK hL hCL hKL hO hKO
    (fun j hj hjo=>hj.2.1 (subset_closure hjo))
    hV hΩ hCV hVΩ hLΩ hP hPK hlocal he1 he2
    (ha.comp contDiff_fst).contDiffOn
    (fun j hj=>zlr hj.1) hfr
    (fun j hj=>hcollar j hj.1) (fun j hj=>hj.2) hAmp turn
  refine ⟨Z,hLZ,e₁,e₂,he1.mono hZΩ,he2.mono hZΩ,
    (fun j hj=>hfr j (hZΩ hj)),l,hl,?_,α,hα,hper,hvel,τ,hturn,hlarge⟩
  obtain ⟨W',hW',hCW',_,hzero'⟩:=hzero
  exact ⟨W',hW',hCW',hzero'⟩
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai zbh
lemma ZjT {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U K P:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    (hK:IsCompact K) (hKT:K ⊆ T) (haK: ∀ p∈ K,0 < a p)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0):
    ∃ Ω:TopologicalSpace.Opens zbo,zax.zaZ F '' T ⊆ Ω∧
      (Ω:Set zbo) ⊆ zkZ U n a∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ Ω∧ContDiffOn ℝ ∞ e₂ Ω∧
        (∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
      ∀ turn:ℝ,∃ Z:TopologicalSpace.Opens zbo,
        zax.zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ Ω∧
      ∃ l:Loop (zg1 Z),
        (∀ J,l.amplitude J=a (decode J).1)∧
        (∃ W:Set zbo,IsOpen W∧
          zax.zaZ F '' {p∈ T | a p=0} ⊆ W∧
          ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          ∃ τ:Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (zax.zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,
              turn < fderiv ℝ (fun y=>α (zax.zaZ F y,0)) x dy∧
              turn < fderiv ℝ (fun y=>α (zax.zaZ F y,τ x)) x dy:=by
  let C₀:Set Base:={p∈ T | a p=0}
  have hC:IsCompact C₀:=hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hCU:C₀ ⊆ U:=fun _ hp=>hTU hp.1
  obtain ⟨W,hW,hCW,hWΩ,e₁,e₂,he₁,he₂,hframe,hcollar⟩:=zKW
    hF hU hn hC hCU hI hN hHess (fun p hp=>hboundary p hp.1 hp.2)
  let Ω:=zkZ U n a
  have hΩ:IsOpen Ω:=zPg hU hn ha
  let L:=zax.zaZ F '' T
  let Cj:=zax.zaZ F '' C₀
  have hL:IsCompact L:=hT.image (zax.zjU hF).continuous
  have hCj:IsCompact Cj:=hC.image (zax.zjU hF).continuous
  have hLΩ:L ⊆ Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    exact zHX hF (hTU hp) (hI p (hTU hp))
      (hN p (hTU hp)) (hHess p (hTU hp)) (fun h=>(hboundary p hp h).1)
  obtain ⟨O,hO,hKO,_,hOpos⟩:=zax.zjM hK
    (isOpen_lt continuous_const ha.continuous) haK
  let V:Set zbo:=W ∩ ((Prod.fst ⁻¹' closure O)ᶜ ∩ Ω)
  have hV:IsOpen V:=hW.inter ((isClosed_closure.preimage continuous_fst).isOpen_compl.inter hΩ)
  have hCV:Cj ⊆ V:=by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨hCW (mem_image_of_mem _ hp),?_,hLΩ (mem_image_of_mem _ hp.1)⟩
    change p ∉ closure O
    intro hx
    have:=hOpos hx
    change 0 < a p at this
    rw [hp.2] at this
    exact lt_irrefl _ this
  have hAmp: ∀ j∈ L \ Cj,0 < a j.1:=by
    rintro j ⟨⟨p,hp,rfl⟩,hj⟩
    apply lt_of_le_of_ne (haT p hp)
    intro hz
    exact hj (mem_image_of_mem _ ⟨hp,hz.symm⟩)
  have hCL:Cj ⊆ L:=image_mono (fun _ hp=>hp.1)
  have hKL:MapsTo (zax.zaZ F) K L:=
    fun _ hx=>mem_image_of_mem _ (hKT hx)
  have hVΩ:V ⊆ Ω:=fun _ hj=>hj.2.2
  have he1:ContDiffOn ℝ ∞ e₁ Ω:=he₁.mono (fun _ hj=>hj.1)
  have he2:ContDiffOn ℝ ∞ e₂ Ω:=he₂.mono (fun _ hj=>hj.1)
  have hfr:=fun j (hj:j∈ Ω)=>hframe j hj.1
  refine ⟨⟨Ω,hΩ⟩,hLΩ,Subset.rfl,e₁,e₂,he1,he2,hfr,?_⟩
  intro turn
  obtain ⟨Z,hLZ,hZΩ,l,hl,hzero,α,hα,hper,hvel,τ,hturn,hlarge⟩:=zTG
    hF hCj hK hL hCL hKL hO hKO
    (fun j hj hjo=>hj.2.1 (subset_closure hjo))
    hV hΩ hCV hVΩ hLΩ hP hPK hlocal he1 he2
    (ha.comp contDiff_fst).contDiffOn
    (fun j hj=>zlr hj.1) hfr
    (fun j hj=>hcollar j hj.1) (fun j hj=>hj.2) hAmp turn
  refine ⟨Z,hLZ,hZΩ,l,hl,?_,α,hα,hper,hvel,τ,hturn,hlarge⟩
  obtain ⟨W',hW',hCW',_,hzero'⟩:=hzero
  exact ⟨W',hW',hCW',hzero'⟩
end SR.SV
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zow {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hRpos: ∀ x∈ U,0 < R x) (d:E):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ H:ℝ,0≤ H→ ∃ Λ:ℝ,0 < Λ∧
      ∀ V:Set E,IsOpen V→ K ⊆ V→ V ⊆ U→
      ∀ α:E × ℝ→ ℝ,ContDiffOn ℝ ∞ α (V ×ˢ univ)→
      ∀ x∈ K,∀ t:ℝ,
      let J:=zld Q X Y C R e₁ e₂ α d (x,t)
      J∈ zcG∧
      sLo≤ zbE J 0∧zbE J 0≤ sHi∧
      |zbE J 1| ≤ D∧
      (Λ < fderiv ℝ α (x,t) (d,0)→ H+2 < |zbE J 2|):=by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hbounds⟩:=zSI
    hU hK hKU hQ hX hY hC hR h₁ h₂ hD hframe hRpos d
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hprofile⟩:=hbounds H hH
  refine ⟨Λ,hΛ,?_⟩
  intro V hV hKV _ α hα x hx t
  have hxU:=hKU hx
  have hαat:DifferentiableAt ℝ α (x,t):=
    (hα.contDiffAt ((hV.prod isOpen_univ).mem_nhds
      (show (x,t)∈ V ×ˢ univ from ⟨hKV hx,mem_univ t⟩))).differentiableAt (by simp)
  have hαslice:DifferentiableAt ℝ (fun y=>α (y,t)) x:=
    hαat.comp x (differentiableAt_id.prodMk (differentiableAt_const t))
  have heq:=zIN (X:=X) (Y:=Y) (C:=C)
    ((hQ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((hR.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((h₁.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((h₂.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) hαat d
  dsimp only
  rw [heq]
  obtain ⟨hreg,hlo,hhi,hd,hlarge⟩:=hprofile (fun y=>α (y,t)) x hx hαslice
    (fderiv ℝ α (x,t) (0,1))
  refine ⟨hreg,hlo,hhi,hd,?_⟩
  intro hderiv
  apply hlarge
  rw [zEe hαat]
  exact hderiv
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV
open SM RM VF NF za2
public def zfr (F:Base→ Vec) (a:Base→ ℝ)
    (e₁ e₂:zbo→ Vec) (α:zbo × ℝ→ ℝ):Base × ℝ→ zbI:=
  zld
    (fun x=>zaa dx F x - zdj (zax.zaZ F x))
    (zaa dx F) (zaa dy F) (zaa dy (zaa dy F))
    (fun x=>zcY (zdj (zax.zaZ F x)) (a x))
    (e₁ ∘ zax.zaZ F) (e₂ ∘ zax.zaZ F)
    (fun z=>α (zax.zaZ F z.1,z.2)) dy
lemma zTf {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {U K:Set Base} {Ω:TopologicalSpace.Opens zbo}
    (hΩ:(Ω:Set zbo) ⊆ zkZ U n a)
    (hK:IsCompact K) (hKΩ:zax.zaZ F '' K ⊆ Ω)
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ H:ℝ,0≤ H→ ∃ Λ:ℝ,0 < Λ∧
      ∀ Z:TopologicalSpace.Opens zbo,zax.zaZ F '' K ⊆ Z→
        (Z:Set zbo) ⊆ Ω→
      ∀ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)→
      ∀ x∈ K,∀ t:ℝ,
        let J:=zfr F a e₁ e₂ α (x,t)
        J∈ zcG∧
        sLo≤ zbE J 0∧zbE J 0≤ sHi∧
        |zbE J 1| ≤ D∧
        (Λ < fderiv ℝ (fun z=>α (zax.zaZ F z.1,z.2)) (x,t) (dy,0)→
          H+2 < |zbE J 2|):=by
  let V:Set Base:=zax.zaZ F ⁻¹' Ω
  have hσ:=zax.zjU hF
  have hV:IsOpen V:=Ω.isOpen.preimage hσ.continuous
  have hKV:K ⊆ V:=fun x hx=>hKΩ (mem_image_of_mem _ hx)
  have hmaps:MapsTo (zax.zaZ F) V Ω:=fun _ hx=>hx
  have hD: ∀ x∈ V,gramDet (zaa dy F x) (zaa dy (zaa dy F) x)≠ 0:=
    fun x hx=>zlr (hΩ hx).1
  have hv:ContDiffOn ℝ ∞ (fun x=>zdj (zax.zaZ F x)) V:=
    (zwO (fun j hj=>zlr (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero: ∀ x∈ V,zdj (zax.zaZ F x)≠ 0 ∨ a x≠ 0:=
    fun _ hx=>(hΩ hx).2
  have hR:=zth hv ha.contDiffOn hnonzero
  have hx:=(zbK hF dx).contDiffOn (s:=V)
  have hy:=(zbK hF dy).contDiffOn (s:=V)
  have hc:=(zbK (zbK hF dy) dy).contDiffOn (s:=V)
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hbounds⟩:=Zow
    hV hK hKV (hx.sub hv) hx hy hc hR
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hD
    (fun x hx=>hframe (zax.zaZ F x) hx)
    (fun x hx=>zrd (hnonzero x hx)) dy
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hbound⟩:=hbounds H hH
  refine ⟨Λ,hΛ,?_⟩
  intro Z hKZ hZΩ α hα x hx t
  let W:Set Base:=zax.zaZ F ⁻¹' Z
  have hW:IsOpen W:=Z.isOpen.preimage hσ.continuous
  have hKW:K ⊆ W:=fun x hx=>hKZ (mem_image_of_mem _ hx)
  have hWV:W ⊆ V:=fun _ hx=>hZΩ hx
  have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
      (W ×ˢ univ):=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
  exact hbound W hW hKW hWV _ hα' x hx t
lemma Zg0 {F n:Base→ Vec} {a:Base→ ℝ}
    {U:Set Base} {Ω:Set zbo} (hΩ:Ω ⊆ zkZ U n a)
    {e₁ e₂:zbo→ Vec}
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    (α:zbo × ℝ→ ℝ) {x:Base} (hx:zax.zaZ F x∈ Ω) (t:ℝ):
    zbE (zfr F a e₁ e₂ α (x,t)) 3=0↔
      fderiv ℝ (fun z=>α (zax.zaZ F z.1,z.2)) (x,t) (0,1)=0:=by
  exact Zni _ _ _ _ _ _ _ _ _ _ _
    (zlr (hΩ hx).1)
    (zrd (hΩ hx).2).ne' (hframe _ hx)
end SR.SV
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV
open SM RM VF NF za2
lemma ZgZ {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {U:Set Base} {Ω Z:TopologicalSpace.Opens zbo}
    (hΩ:(Ω:Set zbo) ⊆ zkZ U n a)
    (hZΩ:(Z:Set zbo) ⊆ Ω)
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ)):
    ContDiffOn ℝ ∞ (zfr F a e₁ e₂ α)
      ((zax.zaZ F ⁻¹' Z) ×ˢ univ):=by
  let V:Set Base:=zax.zaZ F ⁻¹' Z
  have hσ:=zax.zjU hF
  have hV:IsOpen V:=Z.isOpen.preimage hσ.continuous
  have hmaps:MapsTo (zax.zaZ F) V Ω:=fun _ hx=>hZΩ hx
  have hD: ∀ x∈ V,gramDet (zaa dy F x) (zaa dy (zaa dy F) x)≠ 0:=
    fun x hx=>zlr (hΩ (hZΩ hx)).1
  have hv:ContDiffOn ℝ ∞ (fun x=>zdj (zax.zaZ F x)) V:=
    (zwO (fun j hj=>zlr (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero: ∀ x∈ V,zdj (zax.zaZ F x)≠ 0 ∨ a x≠ 0:=
    fun _ hx=>(hΩ (hZΩ hx)).2
  have hR:=zth hv ha.contDiffOn hnonzero
  have hx:=(zbK hF dx).contDiffOn (s:=V)
  have hy:=(zbK hF dy).contDiffOn (s:=V)
  have hc:=(zbK (zbK hF dy) dy).contDiffOn (s:=V)
  have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
      (V ×ˢ univ):=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
  exact Znh hV (hx.sub hv) hx hy hc hR
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hα' hD dy
end SR.SV
end
section
open scoped ContDiff Topology
namespace SR
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Xp5 {F:A→ E} (hF:ContDiff ℝ ∞ F)
    {O:Set A} (hO:IsOpen O) (hz: ∀ p∈ O,F p=0) (n:ℕ):
    Set.EqOn (iteratedFDeriv ℝ n F) (fun _=>0) (closure O):=by
  have ho:Set.EqOn (iteratedFDeriv ℝ n F) (fun _=>0) O:=by
    intro p hp
    have he:F=ᶠ[𝓝 p] (fun _:A=>(0:E)):=by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact hz q hq
    have hd:=(he.iteratedFDeriv ℝ n).eq_of_nhds
    simpa only [iteratedFDeriv_fun_zero,Pi.zero_apply] using hd
  exact ho.closure (hF.continuous_iteratedFDeriv (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) continuous_const
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Xp6 {F:A→ E} {O U:Set A}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U)
    (hO:IsOpen O) (hOU:O ⊆ U) (hz: ∀ p∈ O,F p=0) (n:ℕ):
    EqOn (iteratedFDeriv ℝ n F) (fun _=>0) (closure O ∩ U):=by
  have he:EqOn (iteratedFDeriv ℝ n F) (fun _=>0) O:=by
    intro p hp
    have hg:F=ᶠ[𝓝 p] (fun _:A=>(0:E)):=by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact hz q hq
    have hd:=(hg.iteratedFDeriv ℝ n).eq_of_nhds
    simpa only [iteratedFDeriv_fun_zero,Pi.zero_apply] using hd
  have hc:ContinuousOn (iteratedFDeriv ℝ n F) U:=by
    apply (hF.continuousOn_iteratedFDerivWithin (m:=n) (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
    intro p hp
    exact (iteratedFDerivWithin_of_isOpen n hU hp).symm
  exact he.of_subset_closure (hc.mono inter_subset_right) continuousOn_const
    (fun p hp=>⟨subset_closure hp,hOU hp⟩) inter_subset_left
lemma Zxq {F G:A→ E} {O U:Set A}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) (hG:ContDiffOn ℝ ∞ G U)
    (hO:IsOpen O) (hOU:O ⊆ U) (heq:EqOn F G O):
    EqOn (fderiv ℝ F) (fderiv ℝ G) (closure O ∩ U):=by
  have he:EqOn (fderiv ℝ F) (fderiv ℝ G) O:=by
    intro p hp
    have hg:F=ᶠ[𝓝 p] G:=by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact heq hq
    exact hg.fderiv_eq
  have hcF:=(hF.fderiv_of_isOpen hU (m:= ∞) (by simp)).continuousOn
  have hcG:=(hG.fderiv_of_isOpen hU (m:= ∞) (by simp)).continuousOn
  exact he.of_subset_closure (hcF.mono inter_subset_right) (hcG.mono inter_subset_right)
    (fun p hp=>⟨subset_closure hp,hOU hp⟩) inter_subset_left
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF RM
lemma zEL (X Y C:Vec):
    zln X Y C (zaQ Y C X)=zaQ X Y C:=by
  simp only [zln,zg2,sub_add_cancel]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Xb7 {Q X Y C e₁ e₂:E→ Vec} {R α:E→ ℝ} {O U:Set E}
    (hU:IsOpen U) (hO:IsOpen O) (hOU:O ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U)
    (h₂:ContDiffOn ℝ ∞ e₂ U) (hα:ContDiffOn ℝ ∞ α U)
    (hproj: ∀ x∈ U,Q x=X x - zaQ (Y x) (C x) (X x))
    (hext: ∀ x∈ O,Q x + R x • direction (e₁ x) (e₂ x) (α x)=X x)
    {x:E} (hx:x∈ closure O ∩ U) (d:E)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0):
    zkG Q X Y C R e₁ e₂ d (x,α x)=
      fderiv ℝ X x d ⬝ᵥ normalize (zaQ (X x) (Y x) (C x))∧
    zi4 X Y C R e₁ e₂ (x,α x)=
      Real.sqrt (zaQ (X x) (Y x) (C x) ⬝ᵥ
        zaQ (X x) (Y x) (C x)):=by
  let T:E→ Vec:=fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)
  have hT:ContDiffOn ℝ ∞ T U:=
    hQ.add (hR.smul ((hα.cos.smul h₁).add (hα.sin.smul h₂)))
  have hEq:EqOn T X (closure O ∩ U):=
    (show EqOn T X O from hext).of_subset_closure
      (hT.continuousOn.mono inter_subset_right) (hX.continuousOn.mono inter_subset_right)
      (fun y hy=>⟨subset_closure hy,hOU hy⟩) inter_subset_left
  have hV:R x • direction (e₁ x) (e₂ x) (α x)=zaQ (Y x) (C x) (X x):=by
    have he:=hEq hx
    change Q x + R x • direction (e₁ x) (e₂ x) (α x)=X x at he
    rw [hproj x hx.2] at he
    have he':=congrArg (fun z=>z - (X x - zaQ (Y x) (C x) (X x))) he
    simpa only [add_sub_cancel_left,sub_sub_cancel] using he'
  have hN:zwD X Y C R e₁ e₂ (x,α x)=
      normalize (zaQ (X x) (Y x) (C x)):=by
    change normalize (zln (X x) (Y x) (C x) _)=_
    rw [hV,zEL]
  constructor
  · have hd:=zHW (X:=X) (d:=d)
      ((hQ.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp))
      ((hR.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp))
      ((h₁.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp))
      ((h₂.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp))
      ((hα.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by simp)) hframe
    rw [← hd,hN]
    exact congrArg (fun A:E→L[ℝ] Vec=>A d ⬝ᵥ normalize (zaQ (X x) (Y x) (C x)))
      (Zxq hU hT hX hO hOU hext hx)
  · change Real.sqrt (zln (X x) (Y x) (C x) _ ⬝ᵥ
      zln (X x) (Y x) (C x) _)=_
    rw [hV,zEL]
end SR.VF
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZXb {v:E→ Vec} {a:E→ ℝ} {x:E}
    (hv:ContDiffAt ℝ ∞ v x) (ha:ContDiffAt ℝ ∞ a x)
    (hn:v x≠ 0) (hax:a x=0):
    zcY (v x) (a x) • normalize (v x)=v x∧
      fderiv ℝ (fun y=>zcY (v y) (a y) • normalize (v y)) x=fderiv ℝ v x:=by
  have hs:ContDiffAt ℝ ∞ (fun y=>v y ⬝ᵥ v y) x:=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have ha2:HasFDerivAt (fun y=>a y^2) (0:E→L[ℝ] ℝ) x:=by
    simpa [hax] using (ha.differentiableAt (by simp)).hasFDerivAt.pow 2
  have hspos:0 < v x ⬝ᵥ v x:=zhu hn
  have hrad:=(hs.differentiableAt (by simp)).hasFDerivAt.add ha2
  have hrad':=hrad.sqrt (by simpa [hax] using hspos.ne')
  have hnorm:=(hs.differentiableAt (by simp)).hasFDerivAt.sqrt hspos.ne'
  have hunit:=(zoa hv hn).differentiableAt (by simp)
  constructor
  · simpa only [zcY,hax,zero_pow (by decide:2≠ 0),add_zero] using norm_smul_normalize hn
  · have hsame:fderiv ℝ (fun y=>zcY (v y) (a y) • normalize (v y)) x=
        fderiv ℝ (fun y=>Real.sqrt (v y ⬝ᵥ v y) • normalize (v y)) x:=by
      change fderiv ℝ ((fun y=>zcY (v y) (a y)) • (fun y=>normalize (v y))) x=
        fderiv ℝ ((fun y=>Real.sqrt (v y ⬝ᵥ v y)) • (fun y=>normalize (v y))) x
      calc
        _=_:=(hrad'.smul hunit.hasFDerivAt).fderiv
        _=_:=by
          simpa [hax,zcY] using (hnorm.smul hunit.hasFDerivAt).fderiv.symm
    have he:(fun y=>Real.sqrt (v y ⬝ᵥ v y) • normalize (v y))=ᶠ[𝓝 x] v:=by
      filter_upwards [hv.continuousAt.eventually_ne hn] with y hy
      exact norm_smul_normalize hy
    exact hsame.trans he.fderiv_eq
end SR.VF
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.VF
open NF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZYh {X Y C v e₁ e₂:E→ Vec} {a:E→ ℝ} {x:E}
    (hX:ContDiffAt ℝ ∞ X x) (hv:ContDiffAt ℝ ∞ v x) (ha:ContDiffAt ℝ ∞ a x)
    (h₁:ContDiffAt ℝ ∞ e₁ x) (h₂:ContDiffAt ℝ ∞ e₂ x)
    (hn:v x≠ 0) (hax:a x=0)
    (he₁:e₁=ᶠ[𝓝 x] fun y=>normalize (v y))
    (hproj:v x=zaQ (Y x) (C x) (X x))
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (d:E):
    zkG (X-v) X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ d (x,0)=
      fderiv ℝ X x d ⬝ᵥ normalize (zaQ (X x) (Y x) (C x))∧
    zi4 X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ (x,0)=
      Real.sqrt (zaQ (X x) (Y x) (C x) ⬝ᵥ zaQ (X x) (Y x) (C x)):=by
  let R:=fun y=>zcY (v y) (a y)
  have hs:ContDiffAt ℝ ∞ (fun y=>v y ⬝ᵥ v y) x:=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hR:ContDiffAt ℝ ∞ R x:=(hs.add (ha.pow 2)).sqrt (by
    simpa [hax] using (zhu hn).ne')
  have hjet:=ZXb hv ha hn hax
  have hV:R x • direction (e₁ x) (e₂ x) 0=zaQ (Y x) (C x) (X x):=by
    simpa only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,
      he₁.eq_of_nhds,← hproj] using hjet.1
  have hsmall:(fun y=>R y • e₁ y)=ᶠ[𝓝 x] (fun y=>R y • normalize (v y)):=by
    filter_upwards [he₁] with y hy
    rw [hy]
  have hd:fderiv ℝ (fun y=>R y • e₁ y) x=fderiv ℝ v x:=
    hsmall.fderiv_eq.trans hjet.2
  have hT:fderiv ℝ (fun y=>X y-v y + R y • direction (e₁ y) (e₂ y) 0) x=fderiv ℝ X x:=by
    simp only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
    rw [fderiv_fun_add (f:=fun y=>X y-v y) (g:=fun y=>R y • e₁ y) ((hX.sub hv).differentiableAt (by simp))
      ((hR.smul h₁).differentiableAt (by simp)),
      fderiv_fun_sub (hX.differentiableAt (by simp)) (hv.differentiableAt (by simp)),hd,sub_add_cancel]
  have hN:zwD X Y C R e₁ e₂ (x,0)=
      normalize (zaQ (X x) (Y x) (C x)):=by
    change normalize (zln (X x) (Y x) (C x) _)=_
    rw [hV,zEL]
  constructor
  · have hf:=zHW (Q:=X-v) (X:=X) (Y:=Y) (C:=C) (R:=R)
      (e₁:=e₁) (e₂:=e₂) (α:=fun _=>0) (d:=d)
      ((hX.sub hv).differentiableAt (by simp)) (hR.differentiableAt (by simp))
      (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)) (differentiableAt_const 0) hframe
    rw [← hf,hN]
    exact congrArg (fun A:E→L[ℝ] Vec=>A d ⬝ᵥ normalize (zaQ (X x) (Y x) (C x))) hT
  · change Real.sqrt (zln (X x) (Y x) (C x) _ ⬝ᵥ
      zln (X x) (Y x) (C x) _)=_
    rw [hV,zEL]
end SR.VF
end
section
open Set
open scoped Topology
namespace SR.zax
variable {E A:Type*} [TopologicalSpace E] [T2Space E]
  [TopologicalSpace A]
lemma Xd0 {K C Ω:Set E} {J:Set A}
    (hK:IsCompact K) (hC:IsClosed C) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    (hJ:IsCompact J) {F:E × A→ ℝ} (hF:ContinuousOn F (Ω ×ˢ univ))
    (hpos: ∀ x∈ K ∩ C,∀ t∈ J,0 < F (x,t)):
    ∃ W:Set E,IsOpen W∧C ⊆ W∧
      ∀ x∈ K ∩ W,∀ t∈ J,0 < F (x,t):=by
  let O:Set (E × A):=(Ω ×ˢ univ) ∩ F ⁻¹' Ioi 0
  have hO:IsOpen O:=hF.isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_Ioi
  have hKC:IsCompact (K ∩ C):=hK.inter_right hC
  have hsub:(K ∩ C) ×ˢ J ⊆ O:=by
    intro z hz
    exact ⟨⟨hKΩ hz.1.1,mem_univ _⟩,hpos z.1 hz.1 z.2 hz.2⟩
  obtain ⟨N,V,hN,_,hKN,hJV,hNV⟩:=generalized_tube_lemma hKC hJ hO hsub
  let W:=(K \ N)ᶜ
  have hW:IsOpen W:=(hK.isClosed.sdiff hN).isOpen_compl
  refine ⟨W,hW,?_,?_⟩
  · intro x hx hbad
    exact hbad.2 (hKN ⟨hbad.1,hx⟩)
  · intro x hx t ht
    have hxN:x∈ N:=by
      by_contra hn
      exact hx.2 ⟨hx.1,hn⟩
    exact (hNV ⟨hxN,hJV ht⟩).2
lemma ZoA {K C Ω:Set E} {J:Set A}
    (hK:IsCompact K) (hC:IsClosed C) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    (hJ:IsCompact J) {F:E × (A × ℝ)→ ℝ}
    (hF:ContinuousOn F (Ω ×ˢ univ))
    (hpos: ∀ x∈ K ∩ C,∀ t∈ J,0 < F (x,(t,0))):
    ∃ W:Set E,IsOpen W∧C ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ x∈ K ∩ W,∀ t∈ J,∀ h:ℝ,|h| < ε→ 0 < F (x,(t,h)):=by
  let O:Set (E × (A × ℝ)):=(Ω ×ˢ univ) ∩ F ⁻¹' Ioi 0
  have hO:IsOpen O:=hF.isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_Ioi
  have hKC:IsCompact (K ∩ C):=hK.inter_right hC
  have hsub:(K ∩ C) ×ˢ (J ×ˢ ({0}:Set ℝ)) ⊆ O:=by
    intro z hz
    have h0:z.2.2=0:=hz.2.2
    refine ⟨⟨hKΩ hz.1.1,mem_univ _⟩,?_⟩
    rw [show z=(z.1,(z.2.1,0)) from Prod.ext rfl (Prod.ext rfl h0)]
    exact hpos z.1 hz.1 z.2.1 hz.2.1
  obtain ⟨N,V,hN,hV,hKN,hJV,hNV⟩:=
    generalized_tube_lemma hKC (hJ.prod isCompact_singleton) hO hsub
  obtain ⟨A₀,I,_,hI,hJA,h0I,hAI⟩:=
    generalized_tube_lemma hJ isCompact_singleton hV hJV
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hI 0 (h0I (mem_singleton 0))
  let W:=(K \ N)ᶜ
  refine ⟨W,(hK.isClosed.sdiff hN).isOpen_compl,?_,ε,hε,?_⟩
  · intro x hx hbad
    exact hbad.2 (hKN ⟨hbad.1,hx⟩)
  · intro x hx t ht h hh
    have hxN:x∈ N:=by
      by_contra hn
      exact hx.2 ⟨hx.1,hn⟩
    have hhI:h∈ I:=hball (by simpa [Metric.mem_ball,Real.dist_eq] using hh)
    exact (hNV ⟨hxN,hAI ⟨hJA ht,hhI⟩⟩).2
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuz (D S:E × ℝ→ ℝ) (b c k:E→ ℝ) (z:E × ℝ):ℝ:=
  (D z * b z.1 + S z * c z.1) ^ 2 + k z.1 * b z.1 ^ 2
lemma ZF6 {D S:E × ℝ→ ℝ} {b c k:E→ ℝ} {Ω:Set E}
    (hD:ContDiffOn ℝ ∞ D (Ω ×ˢ univ)) (hS:ContDiffOn ℝ ∞ S (Ω ×ˢ univ))
    (hb:ContDiffOn ℝ ∞ b Ω) (hc:ContDiffOn ℝ ∞ c Ω) (hk:ContDiffOn ℝ ∞ k Ω):
    ContDiffOn ℝ ∞ (zuz D S b c k) (Ω ×ˢ univ):=by
  have hbf:ContDiffOn ℝ ∞ (fun z:E × ℝ=>b z.1) (Ω ×ˢ univ):=
    hb.comp contDiffOn_fst (fun z hz=>hz.1)
  have hcf:ContDiffOn ℝ ∞ (fun z:E × ℝ=>c z.1) (Ω ×ˢ univ):=
    hc.comp contDiffOn_fst (fun z hz=>hz.1)
  have hkf:ContDiffOn ℝ ∞ (fun z:E × ℝ=>k z.1) (Ω ×ˢ univ):=
    hk.comp contDiffOn_fst (fun z hz=>hz.1)
  exact (((hD.mul hbf).add (hS.mul hcf)).pow 2).add (hkf.mul (hbf.pow 2))
lemma ZlM {K C Ω:Set E} {J:Set ℝ}
    (hK:IsCompact K) (hC:IsClosed C) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    (hJ:IsCompact J) {D S β:E × ℝ→ ℝ} {b c k:E→ ℝ}
    (hD:ContDiffOn ℝ ∞ D (Ω ×ˢ univ)) (hS:ContDiffOn ℝ ∞ S (Ω ×ˢ univ))
    (hβ:ContDiffOn ℝ ∞ β (Ω ×ˢ univ))
    (hb:ContDiffOn ℝ ∞ b Ω) (hc:ContDiffOn ℝ ∞ c Ω) (hk:ContDiffOn ℝ ∞ k Ω)
    (hzero: ∀ x∈ K ∩ C,∀ t∈ J,β (x,t)=0)
    (hboundary: ∀ x∈ K ∩ C,0 < zuz D S b c k (x,0)):
    ∃ W:Set E,IsOpen W∧C ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ x∈ K ∩ W,∀ t∈ J,∀ h:ℝ,|h| < ε→
        0 < zuz D S b c k (x,β (x,t) + h):=by
  let A:Set (E × (ℝ × ℝ)):=Ω ×ˢ univ
  have hp:ContDiffOn ℝ ∞ (fun z:E × (ℝ × ℝ)=>(z.1,z.2.1)) A:=
    contDiffOn_fst.prodMk (contDiffOn_fst.comp contDiffOn_snd (fun _ _=>mem_univ _))
  have hb':ContDiffOn ℝ ∞ (fun z:E × (ℝ × ℝ)=>β (z.1,z.2.1)) A:=
    hβ.comp hp (fun z hz=>⟨hz.1,mem_univ _⟩)
  have hh:ContDiffOn ℝ ∞ (fun z:E × (ℝ × ℝ)=>z.2.2) A:=
    contDiffOn_snd.comp contDiffOn_snd (fun _ _=>mem_univ _)
  have hshift:ContDiffOn ℝ ∞
      (fun z:E × (ℝ × ℝ)=>(z.1,β (z.1,z.2.1) + z.2.2)) A:=
    contDiffOn_fst.prodMk (hb'.add hh)
  have hF:ContDiffOn ℝ ∞
      (fun z:E × (ℝ × ℝ)=>zuz D S b c k
        (z.1,β (z.1,z.2.1) + z.2.2)) A:=
    (ZF6 hD hS hb hc hk).comp hshift
      (fun z hz=>⟨hz.1,mem_univ _⟩)
  apply ZoA hK hC hΩ hKΩ hJ hF.continuousOn
  intro x hx t ht
  simpa only [hzero x hx t ht,add_zero] using hboundary x hx
end SR.zax
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.VF
open NF RM zax
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZYj {K C₀ Ω:Set E}
    (hK:IsCompact K) (hC₀:IsClosed C₀) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    {X Y C v e₁ e₂:E→ Vec} {a b c k:E→ ℝ}
    (hX:ContDiffOn ℝ ∞ X Ω) (hY:ContDiffOn ℝ ∞ Y Ω) (hC:ContDiffOn ℝ ∞ C Ω)
    (hv:ContDiffOn ℝ ∞ v Ω) (ha:ContDiffOn ℝ ∞ a Ω)
    (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    (hb:ContDiffOn ℝ ∞ b Ω) (hc:ContDiffOn ℝ ∞ c Ω) (hk:ContDiffOn ℝ ∞ k Ω)
    (hD: ∀ x∈ Ω,gramDet (Y x) (C x)≠ 0)
    (hn: ∀ x∈ Ω,v x≠ 0 ∨ a x≠ 0)
    (hproj: ∀ x∈ Ω,v x=zaQ (Y x) (C x) (X x))
    (hframe: ∀ x∈ Ω,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hzero: ∀ x∈ C₀,a x=0)
    (hadapt: ∀ x∈ K ∩ C₀,e₁=ᶠ[𝓝 x] fun y=>normalize (v y))
    (d:E)
    (hboundary: ∀ x∈ K ∩ C₀,
      0 < ((fderiv ℝ X x d ⬝ᵥ normalize (zaQ (X x) (Y x) (C x))) * b x +
        Real.sqrt (zaQ (X x) (Y x) (C x) ⬝ᵥ
          zaQ (X x) (Y x) (C x)) * c x)^2 + k x * b x^2):
    ∃ W:Set E,IsOpen W∧C₀ ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ x∈ K ∩ W,∀ θ:ℝ,|θ| < ε→
        0 < zuz
          (zkG (X-v) X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ d)
          (zi4 X Y C (fun y=>zcY (v y) (a y)) e₁ e₂) b c k (x,θ):=by
  have hR:=zth hv ha hn
  obtain ⟨hfirst,hsize⟩:=zXM hΩ (hX.sub hv) hX hY hC hR h₁ h₂
    hD hframe (fun x hx=>(zrd (hn x hx)).ne') d
  have hbound: ∀ x∈ K ∩ C₀,0 < zuz
      (zkG (X-v) X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ d)
      (zi4 X Y C (fun y=>zcY (v y) (a y)) e₁ e₂) b c k (x,0):=by
    intro x hx
    have hxΩ:=hKΩ hx.1
    have hxnb:=hΩ.mem_nhds hxΩ
    have hn0:v x≠ 0:=(hn x hxΩ).resolve_right (not_not_intro (hzero x hx.2))
    obtain ⟨hf,hs⟩:=ZYh (hX.contDiffAt hxnb)
      (hv.contDiffAt hxnb) (ha.contDiffAt hxnb) (h₁.contDiffAt hxnb) (h₂.contDiffAt hxnb)
      hn0 (hzero x hx.2) (hadapt x hx) (hproj x hxΩ) (hframe x hxΩ) d
    change 0 < (_ * b x + _ * c x)^2 + k x * b x^2
    rw [hf,hs]
    exact hboundary x hx
  obtain ⟨W,hW,hCW,ε,hε,hcol⟩:=ZlM (J:={0})
    (D:=zkG (X-v) X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ d)
    (S:=zi4 X Y C (fun y=>zcY (v y) (a y)) e₁ e₂)
    (β:=fun _=>0) hK hC₀ hΩ hKΩ (isCompact_singleton)
    hfirst hsize contDiffOn_const hb hc hk (fun _ _ _ _=>rfl) hbound
  refine ⟨W,hW,hCW,ε,hε,?_⟩
  intro x hx θ hθ
  simpa only [zero_add] using hcol x hx 0 (mem_singleton 0) θ hθ
end SR.VF
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF za2 zax
public def Zg3 (F:Base→ Vec) (a:Base→ ℝ) (e₁ e₂:zbo→ Vec):Base × ℝ→ ℝ:=
  zkG (fun x=>zaa dx F x-zdj (zaZ F x))
    (zaa dx F) (zaa dy F) (zaa dy (zaa dy F))
    (fun x=>zcY (zdj (zaZ F x)) (a x))
    (e₁ ∘ zaZ F) (e₂ ∘ zaZ F) dy
public def Zg4 (F:Base→ Vec) (a:Base→ ℝ) (e₁ e₂:zbo→ Vec):Base × ℝ→ ℝ:=
  zi4 (zaa dx F) (zaa dy F) (zaa dy (zaa dy F))
    (fun x=>zcY (zdj (zaZ F x)) (a x))
    (e₁ ∘ zaZ F) (e₂ ∘ zaZ F)
lemma ZTP {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {U K C₀:Set Base} {Ω:TopologicalSpace.Opens zbo}
    (hΩ:(Ω:Set zbo) ⊆ zkZ U n a)
    (hK:IsCompact K) (hKΩ:zaZ F '' K ⊆ Ω) (hC₀:IsClosed C₀)
    (hzero: ∀ x∈ C₀,a x=0)
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    {B:Set zbo} (hB:IsOpen B) (hCB:zaZ F '' C₀ ⊆ B)
    (hBadapt: ∀ j∈ B,e₁ j=normalize (zdj j))
    {b c k:Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ b (zaZ F ⁻¹' Ω))
    (hc:ContDiffOn ℝ ∞ c (zaZ F ⁻¹' Ω))
    (hk:ContDiffOn ℝ ∞ k (zaZ F ⁻¹' Ω))
    (hboundary: ∀ x∈ K ∩ C₀,
      0 < ((zaa dy (zaa dx F) x ⬝ᵥ normalize (zaf F dy dy x)) * b x +
        Real.sqrt (zaf F dy dy x ⬝ᵥ zaf F dy dy x) * c x)^2 + k x*b x^2):
    ∃ W:Set Base,IsOpen W∧C₀ ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ x∈ K ∩ W,∀ θ:ℝ,|θ| < ε→
        0 < zuz (Zg3 F a e₁ e₂) (Zg4 F a e₁ e₂) b c k (x,θ):=by
  let V:Set Base:=zaZ F ⁻¹' Ω
  have hσ:=zjU hF
  have hV:IsOpen V:=Ω.isOpen.preimage hσ.continuous
  have hKV:K ⊆ V:=fun x hx=>hKΩ (mem_image_of_mem _ hx)
  have hmaps:MapsTo (zaZ F) V Ω:=fun _ hx=>hx
  have hD: ∀ x∈ V,gramDet (zaa dy F x) (zaa dy (zaa dy F) x)≠ 0:=
    fun x hx=>zlr (hΩ hx).1
  have hv:ContDiffOn ℝ ∞ (fun x=>zdj (zaZ F x)) V:=
    (zwO (fun j hj=>zlr (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero: ∀ x∈ V,zdj (zaZ F x)≠ 0 ∨ a x≠ 0:=
    fun _ hx=>(hΩ hx).2
  have hx:=(zbK hF dx).contDiffOn (s:=V)
  have hy:=(zbK hF dy).contDiffOn (s:=V)
  have hyy:=(zbK (zbK hF dy) dy).contDiffOn (s:=V)
  apply ZYj hK hC₀ hV hKV hx hy hyy hv ha.contDiffOn
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hb hc hk hD hnonzero
    (fun _ _=>rfl) (fun x hx=>hframe (zaZ F x) hx) hzero
  · intro x hxc
    filter_upwards [(hB.preimage hσ.continuous).mem_nhds (hCB (mem_image_of_mem _ hxc.2))] with y hy
    exact hBadapt _ hy
  · exact hboundary
end SR.SV
end
section
namespace SR
lemma zww {ι:Type*} [Finite ι] {f:ι→ ℝ}
    (hf: ∀ i,0 < f i): ∃ δ:ℝ,0 < δ∧ ∀ i,δ≤ f i:=by
  classical
  let:=Fintype.ofFinite ι
  suffices ∀ s:Finset ι,∃ δ:ℝ,0 < δ∧ ∀ i∈ s,δ≤ f i by
    obtain ⟨δ,hδ,h⟩:=this Finset.univ
    exact ⟨δ,hδ,fun i=>h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih=>
    obtain ⟨δ,hδ,h⟩:=ih
    refine ⟨min (f i) δ,lt_min (hf i) hδ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h j hj)
lemma Zyu {ι:Type*} [Finite ι] (f:ι→ ℝ):
    ∃ H:ℝ,0 < H∧ ∀ i,f i≤ H:=by
  classical
  let:=Fintype.ofFinite ι
  suffices ∀ s:Finset ι,∃ H:ℝ,0 < H∧ ∀ i∈ s,f i≤ H by
    obtain ⟨H,hH,h⟩:=this Finset.univ
    exact ⟨H,hH,fun i=>h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih=>
    obtain ⟨H,hH,h⟩:=ih
    refine ⟨max (f i) H,hH.trans_le (le_max_right _ _),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_max_left _ _
    · exact (h j hj).trans (le_max_right _ _)
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR.FS
local instance Xua:NormedAddCommGroup TF:=inferInstance
local instance Xub:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xt8: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xt9: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xuc (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xud (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zlE (i:B.centers) (p:M)
    (T:CT p→L[ℝ] CT p):TF→L[ℝ] TF:=
  ((B.zap i).continuousLinearMapAt ℝ p).comp (T.comp ((B.zap i).symmL ℝ p))
lemma ZUu (i:B.centers) {p:M}
    (hp:p∈ (chart (i:M)).source)
    (T:CT p→L[ℝ] CT p):
    (B.zlE i p T).IsInvertible↔T.IsInvertible:=by
  let e:=(B.zap i).continuousLinearEquivAt ℝ p (B.zb1 i hp)
  have he:B.zlE i p T=
      (e:CT p→L[ℝ] TF).comp
        (T.comp (e.symm:TF→L[ℝ] CT p)):=by
    simp only [e,Trivialization.coe_continuousLinearEquivAt_eq',Trivialization.symm_continuousLinearEquivAt_eq']
    rfl
  rw [he,ContinuousLinearMap.isInvertible_equiv_comp,ContinuousLinearMap.isInvertible_comp_equiv]
lemma Zhy (i:B.centers) {p:M}
    (hp:p∈ (chart (i:M)).source)
    (T:CT p→L[ℝ] CT p) (H:CT p):
    (B.zlE i p T).inverse ((B.zap i).continuousLinearMapAt ℝ p H)=
      (B.zap i).continuousLinearMapAt ℝ p (T.inverse H):=by
  let e:=(B.zap i).continuousLinearEquivAt ℝ p (B.zb1 i hp)
  have he:B.zlE i p T=
      (e:CT p→L[ℝ] TF).comp
        (T.comp (e.symm:TF→L[ℝ] CT p)):=by
    simp only [e,Trivialization.coe_continuousLinearEquivAt_eq',Trivialization.symm_continuousLinearEquivAt_eq']
    rfl
  have hec:(e:CT p→L[ℝ] TF)=
      (B.zap i).continuousLinearMapAt ℝ p:=
    Trivialization.coe_continuousLinearEquivAt_eq' _ _
  rw [he,← hec]
  change ((e:CT p→L[ℝ] TF).comp
    (T.comp (e.symm:TF→L[ℝ] CT p))).inverse (e H)=e (T.inverse H)
  simp only [ContinuousLinearMap.inverse_equiv_comp,ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
lemma ZLn
    (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (T:CT p→L[ℝ] CT p) (H:CT p) (j:Fin 3):
    B.zfw P (i,j) p (T.inverse H)=
      (P i (chart (i:M) p)).Q j (zdx
        ((B.zlE i p T).inverse ((B.zap i).continuousLinearMapAt ℝ p H))):=by
  rw [B.Zhy i hp T H]
  rfl
end SmoothingAtlas
end SR.FS
end
section
open scoped BigOperators
namespace SR.FS
local instance Xep:NormedAddCommGroup TF:=inferInstance
local instance Xeq:NormedSpace ℝ TF:=inferInstance
variable {ι:Type*} [Fintype ι]
lemma Zp8 (e f:TF→L[ℝ] TF)
    (q:ι→ TF→L[ℝ] ℝ) (w:ι→ ℝ)
    (v v':ι→ Plane→L[ℝ] ℝ)
    (hef: ∀ H,e (f H)=H)
    (hf: ∀ H,zfA (f H)=f (zfA H))
    (hv: ∀ a,e ((v a).smulRight (v a))=(v' a).smulRight (v' a)):
    e.comp ((zhI q w v).comp f)=
      zhI (fun a=>(q a).comp f) w v':=by
  apply ContinuousLinearMap.ext
  intro H
  simp only [ContinuousLinearMap.comp_apply,zv0,
    zt1,map_sub,map_add,map_sum,map_smul,hf,hef,hv]
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR.FS
local instance Xko:NormedAddCommGroup TF:=inferInstance
local instance Xkp:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xkm: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xkn: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Zzl (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xkr (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
local instance Xkq (p:M):AddCommGroup (CT p):=
  (Zzl p).toAddCommGroup
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZUK (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (H:TF):
    (B.zap i).continuousLinearMapAt ℝ p (zfA H)=
      zfA ((B.zap i).continuousLinearMapAt ℝ p H):=by
  change B.zdm B.zap i (fun _=>(show TF from zfA H)) p=
    zfA (B.zdm B.zap i (fun _=>(show TF from H)) p)
  ext v w
  erw [B.zoo i _ hp,zBP,zBP,
    B.zoo i _ hp,B.zoo i _ hp]
  rfl
lemma ZUL (i:B.centers) {p:M}
    (hp:p∈ (chart (i:M)).source) (H:TF):
    zfA ((B.zap i).symmL ℝ p H)=
      (B.zap i).symmL ℝ p (zfA H):=by
  have hd:=B.zb1 i hp
  have h:=B.ZUK i hp ((B.zap i).symmL ℝ p H)
  erw [(B.zap i).continuousLinearMapAt_symmL hd] at h
  have hh:=congrArg ((B.zap i).symmL ℝ p) h
  erw [(B.zap i).symmL_continuousLinearMapAt hd] at hh
  exact hh
public def ze5 (i:B.centers) (p:M) (v:Plane→L[ℝ] ℝ):Plane→L[ℝ] ℝ:=
  v.comp ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p)
public def zmz (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) (a:B.centers × Fin 3) (p:M):TF→L[ℝ] ℝ:=
  (B.zfw P a p).comp ((B.zap i).symmL ℝ p)
lemma zPW (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (v:Plane→L[ℝ] ℝ):
    (B.zap i).continuousLinearMapAt ℝ p (v.smulRight v)=
      (B.ze5 i p v).smulRight (B.ze5 i p v):=by
  ext x y
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  have h:=B.zoo i (fun _=>v.smulRight v) hp x y
  change (B.zap i).continuousLinearMapAt ℝ p (v.smulRight v) x y=_ at h
  change (B.zap i).continuousLinearMapAt ℝ p (v.smulRight v) x y=
    v ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p x) *
      v ((trivializationAt Plane (TangentSpace pM) (i:M)).symmL ℝ p y)
  erw [(trivializationAt Plane (TangentSpace pM) (i:M)).symmL_apply (R:=ℝ) ht,
    (trivializationAt Plane (TangentSpace pM) (i:M)).symmL_apply (R:=ℝ) ht]
  exact h
lemma zNH
    (P:B.centers→ JP.Base→ zai.zaT)
    (psi phi:(B.centers × Fin 3)→ M→ ℝ)
    (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source):
    B.zlE i p (B.zhT P psi phi p)=
      zhI (fun a=>B.zmz P i a p)
        (fun a=>psi a p) (fun a=>B.ze5 i p (B.zfd phi a p)):=by
  let e:TF→L[ℝ] TF:=(B.zap i).continuousLinearMapAt ℝ p
  let f:TF→L[ℝ] TF:=(B.zap i).symmL ℝ p
  have hef (H:TF):e (f H)=H:=
    (B.zap i).continuousLinearMapAt_symmL (B.zb1 i hp) H
  have hf (H:TF):zfA (f H)=f (zfA H):=
    B.ZUL i hp H
  have hv (a:B.centers × Fin 3):
      e ((B.zfd phi a p).smulRight (B.zfd phi a p))=
        (B.ze5 i p (B.zfd phi a p)).smulRight
          (B.ze5 i p (B.zfd phi a p)):=
    B.zPW i hp _
  exact Zp8 e f
    (fun a=>B.zfw P a p) (fun a=>psi a p)
    (fun a=>B.zfd phi a p) _ hef hf hv
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR.FS
local instance Xku:NormedAddCommGroup TF:=inferInstance
local instance Xkv:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance Xks: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xkt: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xkw (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xkx (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
omit [CompactSpace M] [T2Space M] in
lemma zIZ
    (P:B.centers→ JP.Base→ zai.zaT)
    (i:B.centers) (a:B.centers × Fin 3) {p:M}
    (hi:p∈ (chart (i:M)).source) (ha:p∈ (chart (a.1:M)).source):
    B.zmz P i a p=
      ((P a.1 (chart (a.1:M) p)).Q a.2).comp (zdx.comp
        ((B.zap i).coordChangeL ℝ (B.zap a.1) p:TF→L[ℝ] TF)):=by
  apply ContinuousLinearMap.ext
  intro H
  change (P a.1 (chart (a.1:M) p)).Q a.2
      (zdx ((B.zap a.1).continuousLinearMapAt ℝ p
        ((B.zap i).symmL ℝ p H)))=_
  rw [(B.zap a.1).continuousLinearMapAt_apply_of_mem ℝ (B.zb1 a.1 ha),
    (B.zap i).symmL_apply (R:=ℝ) (B.zb1 i hi),
    ← (B.zap i).coordChangeL_apply (R:=ℝ) (B.zap a.1)
      ⟨B.zb1 i hi,B.zb1 a.1 ha⟩]
  rfl
omit [T2Space M] in
 theorem coefficientFrame_bound
    (P:B.centers→ JP.Base→ zai.zaT)
    (hQ: ∀ (a:B.centers × Fin 3) p,p∈ tsupport (B.weight a.1)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p)):
    ∃ D:ℝ,1≤ D∧ ∀ i a p,
      p∈ tsupport (B.weight i)→ p∈ tsupport (B.weight a.1)→
      ‖B.zmz P i a p‖ ≤ D:=by
  have hbound (i:B.centers) (a:B.centers × Fin 3):
      ∃ D:ℝ,1≤ D∧ ∀ p∈ tsupport (B.weight i) ∩ tsupport (B.weight a.1),
        ‖B.zmz P i a p‖ ≤ D:=by
    let K:=tsupport (B.weight i) ∩ tsupport (B.weight a.1)
    have hc:ContinuousOn (B.zmz P i a) K:=by
      intro p hp
      have hi:=B.weight_support i hp.1
      have ha:=B.weight_support a.1 hp.2
      have hq:=(hQ a p hp.2).contMDiffAt.comp p
        ((chart_smooth (a.1:M) p ha).contMDiffAt ((chart (a.1:M)).open_source.mem_nhds ha))
      have hT:=(contMDiffOn_coordChangeL (IB:=pM) (n:= ∞) (B.zap i) (B.zap a.1)).contMDiffAt
        ((B.zap i).open_baseSet.inter (B.zap a.1).open_baseSet |>.mem_nhds
          ⟨B.zb1 i hi,B.zb1 a.1 ha⟩)
      have hconst:ContMDiffAt pM 𝓘(ℝ,TF→L[ℝ] zae.Tensor) ∞
          (fun _:M=>zdx) p:=contMDiffAt_const
      have hs:ContinuousWithinAt (fun q=>
          ((P a.1 (chart (a.1:M) q)).Q a.2).comp (zdx.comp
            ((B.zap i).coordChangeL ℝ (B.zap a.1) q:TF→L[ℝ] TF))) K p:=
        (hq.clm_comp (hconst.clm_comp hT)).continuousAt.continuousWithinAt
      apply hs.congr
      · intro q hq
        exact (B.zIZ P i a (B.weight_support i hq.1)
          (B.weight_support a.1 hq.2))
      · exact (B.zIZ P i a hi ha)
    obtain ⟨D,hD⟩:=((isClosed_tsupport (B.weight i)).inter
      (isClosed_tsupport (B.weight a.1))).isCompact.exists_bound_of_continuousOn hc
    exact ⟨max 1 D,le_max_left _ _,fun p hp=>(hD p hp).trans (le_max_right _ _)⟩
  choose D hD hb using fun k:B.centers × (B.centers × Fin 3)=>hbound k.1 k.2
  refine ⟨1+∑ k,D k,?_,?_⟩
  · have:=Finset.sum_nonneg (s:=Finset.univ) (fun k _=>(zero_le_one.trans (hD k)))
    linarith
  · intro i a p hi ha
    exact (hb (i,a) p ⟨hi,ha⟩).trans (by
      have:=Finset.single_le_sum (fun k _=>zero_le_one.trans (hD k)) (Finset.mem_univ (i,a))
      linarith)
omit [CompactSpace M] [T2Space M] in
lemma ZsH (i:B.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (v:Plane→L[ℝ] ℝ):
    ‖B.ze5 i p v‖^2=‖(B.zap i).continuousLinearMapAt ℝ p (v.smulRight v)‖ :=by
  rw [B.zPW i hp,ContinuousLinearMap.norm_smulRight_apply,pow_two]
omit [T2Space M] in
 theorem covectorFrame_bound_at (phi:M→ ℝ) (hphi:ContMDiff pM 𝓘(ℝ) ∞ phi)
    (i:B.centers):
    ∃ D:ℝ,1≤ D∧ ∀ p∈ tsupport (B.weight i),
      ‖B.ze5 i p (mfderiv pM 𝓘(ℝ) phi p)‖ ≤ D:=by
  have hsec:=B.zAJ phi hphi
  have hc:=(B.ztt B.zap B.zb1 i hsec).continuousOn.mono
    (B.weight_support i)
  obtain ⟨C,hC⟩:=(isClosed_tsupport (B.weight i)).isCompact.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by linarith [abs_nonneg C],?_⟩
  intro p hp
  have hh:=hC p hp
  let v:Plane→L[ℝ] ℝ:=mfderiv pM 𝓘(ℝ) phi p
  have he:=B.ZsH i (B.weight_support i hp) v
  change ‖(B.zap i).continuousLinearMapAt ℝ p (v.smulRight v)‖ ≤ C at hh
  rw [← he] at hh
  change ‖B.ze5 i p v‖ ≤ |C|+1
  nlinarith [norm_nonneg (B.ze5 i p v),le_abs_self C,abs_nonneg C]
omit [T2Space M] in
 theorem covectorFrame_bound (phi:M→ ℝ) (hphi:ContMDiff pM 𝓘(ℝ) ∞ phi):
    ∃ D:ℝ,1≤ D∧ ∀ i p,p∈ tsupport (B.weight i)→
      ‖B.ze5 i p (mfderiv pM 𝓘(ℝ) phi p)‖ ≤ D:=by
  choose D hD hb using B.covectorFrame_bound_at phi hphi
  refine ⟨1+∑ i,D i,?_,?_⟩
  · have:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>zero_le_one.trans (hD i)); linarith
  · intro i p hp
    exact (hb i p hp).trans (by
      have:=Finset.single_le_sum (fun i _=>zero_le_one.trans (hD i)) (Finset.mem_univ i)
      linarith)
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped BigOperators
namespace SR.FS
local instance Xrf:NormedAddCommGroup TF:=inferInstance
local instance Xrg:NormedSpace ℝ TF:=inferInstance
variable {ι:Type*} [Fintype ι]
lemma zJi
    (q:ι→ TF→L[ℝ] ℝ) (w:ι→ ℝ)
    (v v₀:ι→ Plane→L[ℝ] ℝ) (S:Set ι) [DecidablePred (· ∈ S)]
    (hz: ∀ a,a ∉ S→ w a=0):
    zhI q w v=
      zhI (fun a=>if a∈ S then q a else 0) w
        (fun a=>if a∈ S then v a else v₀ a):=by
  apply ContinuousLinearMap.ext
  intro H
  simp only [zv0,zt1]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:a∈ S
  · simp only [ha,ite_true]
  · simp only [ha,ite_false,hz a ha,zero_pow (by decide:2≠ 0),zero_mul,zero_smul]
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR.FS
local instance ZYY:NormedAddCommGroup TF:=inferInstance
local instance ZYZ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZYW: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance ZYX: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance ZY0 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZY1 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZLO
    (P:B.centers→ JP.Base→ zai.zaT)
    (hQ: ∀ (a:B.centers × Fin 3) p,p∈ tsupport (B.weight a.1)→
      ContDiffAt ℝ ∞ (fun y=>(P a.1 y).Q a.2) (chart (a.1:M) p))
    (phi₀:(B.centers × Fin 3)→ M→ ℝ)
    (hphi₀: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phi₀ a))
    {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧ ∀ psi phi:(B.centers × Fin 3)→ M→ ℝ,
      (∀ a,tsupport (psi a) ⊆ tsupport (B.weight a.1))→
      (∀ a p,|psi a p-B.weight a.1 p| < eps)→
      (∀ (i:B.centers) (a:B.centers × Fin 3) p,p∈ tsupport (B.weight i)→ p∈ tsupport (B.weight a.1)→
        ‖B.ze5 i p (B.zfd phi a p)-
          B.ze5 i p (B.zfd phi₀ a p)‖ < eps)→
      ∀ i p,p∈ tsupport (B.weight i)→
        ‖B.zlE i p (B.zhT P psi phi p)-
          B.zlE i p
            (B.zhT P (fun a=>B.weight a.1) phi₀ p)‖ < eta:=by
  classical
  obtain ⟨Dq,hDq,hq⟩:=B.coefficientFrame_bound P hQ
  choose Dv hDv hv using fun a=>B.covectorFrame_bound (phi₀ a) (hphi₀ a)
  let D:ℝ:=Dq+1+∑ a,Dv a
  have hDqD:Dq≤ D:=by
    have:=Finset.sum_nonneg (s:=Finset.univ) (fun a _=>zero_le_one.trans (hDv a)); dsimp only [D]; linarith
  have hD1:1≤ D:=by linarith
  have hDvD (a:B.centers × Fin 3):Dv a≤ D:=by
    have:=Finset.single_le_sum (fun a _=>zero_le_one.trans (hDv a)) (Finset.mem_univ a)
    dsimp only [D]; linarith
  obtain ⟨eps,heps,_,hnear⟩:=Zyv (ι:=B.centers × Fin 3) D heta
  refine ⟨eps,heps,?_⟩
  intro psi phi hs hw hd i p hp
  let S:Set (B.centers × Fin 3):={a | p∈ tsupport (B.weight a.1)}
  let q:=fun a=>if a∈ S then B.zmz P i a p else 0
  let v₀:=fun a=>B.ze5 i p (B.zfd phi₀ a p)
  let v:=fun a=>if a∈ S then B.ze5 i p (B.zfd phi a p) else v₀ a
  let z₀:ziC (B.centers × Fin 3):=((q,fun a=>B.weight a.1 p),v₀)
  let z:ziC (B.centers × Fin 3):=((q,fun a=>psi a p),v)
  have hqD:‖q‖ ≤ D:=by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    dsimp [q]
    split_ifs with ha
    · exact (hq i a p hp ha).trans hDqD
    · simpa only [norm_zero] using zero_le_one.trans hD1
  have hwD:‖fun a:B.centers × Fin 3=>B.weight a.1 p‖ ≤ D:=by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    have hh:=Finset.single_le_sum (fun b _=>sq_nonneg (B.weight b p)) (Finset.mem_univ a.1)
    rw [B.partition p] at hh
    have hh': |B.weight a.1 p| ≤ 1:=by nlinarith [sq_abs (B.weight a.1 p),abs_nonneg (B.weight a.1 p)]
    exact (show ‖B.weight a.1 p‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hh').trans hD1
  have hvD:‖v₀‖ ≤ D:=by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD1)).mpr
    intro a
    exact (hv a i p hp).trans (hDvD a)
  have hz₀:‖z₀‖ ≤ D:=by
    exact max_le (max_le hqD hwD) hvD
  have hdist:‖z-z₀‖ < eps:=by
    change max (max ‖q-q‖ ‖(fun a=>psi a p)-(fun a=>B.weight a.1 p)‖) ‖v-v₀‖ < eps
    rw [sub_self,norm_zero]
    apply max_lt
    · apply max_lt heps
      apply (pi_norm_lt_iff heps).mpr
      intro a
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using hw a p
    · apply (pi_norm_lt_iff heps).mpr
      intro a
      dsimp [v]
      split_ifs with ha
      · exact hd i a p hp ha
      · simpa only [sub_self,norm_zero] using heps
  have hz:=hnear z₀ z hz₀ hdist
  have hzero (a:B.centers × Fin 3) (ha:a ∉ S):psi a p=0:=
    image_eq_zero_of_notMem_tsupport (fun hh=>ha (hs a hh))
  have hzero₀ (a:B.centers × Fin 3) (ha:a ∉ S):B.weight a.1 p=0:=
    image_eq_zero_of_notMem_tsupport ha
  rw [B.zNH P psi phi i (B.weight_support i hp),
    B.zNH P (fun a=>B.weight a.1) phi₀ i (B.weight_support i hp)]
  rw [zJi _ _ _ v₀ S hzero,
    zJi _ _ _ v₀ S hzero₀]
  simpa only [zeB,z,z₀,v₀,v,q,ite_self] using hz
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.zcR
public abbrev Plane:=EuclideanSpace ℝ (Fin 2)
public abbrev Space:=EuclideanSpace ℝ (Fin 4)
lemma zNZ {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (x v:Plane):
    inner ℝ (F x) (fderiv ℝ F x v)=0:=by
  have he:(fun y=>inner ℝ (F y) (F y))=fun _=>(1:ℝ):=by
    funext y
    rw [real_inner_self_eq_norm_sq,hunit y]
    norm_num
  have hd:=hF.differentiable (by simp) x
  have hh:=congrArg (fun A:Plane→L[ℝ] ℝ=>A v)
    (congrArg (fun f:Plane→ ℝ=>fderiv ℝ f x) he)
  rw [fderiv_inner_apply ℝ hd hd] at hh
  simp only [fderiv_const_apply,zero_apply,real_inner_comm (F x)] at hh
  linarith
lemma derivative_apply {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (x v w:Plane):
    fderiv ℝ (fun y=>fderiv ℝ F y w) x v=
      fderiv ℝ (fderiv ℝ F) x v w:=by
  have hDF:=(hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply hDF (differentiableAt_const w)]
  simp
lemma ZM9 {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (x v w:Plane):
    inner ℝ (F x) (fderiv ℝ (fderiv ℝ F) x v w)=
      -inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w):=by
  have he:(fun y=>inner ℝ (F y) (fderiv ℝ F y w))=fun _=>(0:ℝ):=by
    funext y
    exact zNZ hF hunit y w
  have hh:=congrArg (fun A:Plane→L[ℝ] ℝ=>A v)
    (congrArg (fun f:Plane→ ℝ=>fderiv ℝ f x) he)
  have hd:=hF.differentiable (by simp) x
  have hDF:=(hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_inner_apply ℝ hd (hDF.clm_apply (differentiableAt_const w)),
    derivative_apply hF] at hh
  simp only [fderiv_const_apply,zero_apply] at hh
  linarith
lemma ZNg {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (x v w:Plane):
    inner ℝ (fderiv ℝ (fderiv ℝ F) x v w) (-F x)=
      inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w):=by
  rw [inner_neg_right,real_inner_comm,ZM9 hF hunit,neg_neg]
public def normalSpace (F:Plane→ Space) (x:Plane):Submodule ℝ Space:=
  (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ
public def zdc (F:Plane→ Space) (x v w:Plane):Space:=
  (normalSpace F x).starProjection (fderiv ℝ (fderiv ℝ F) x v w)
lemma zY6 {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (x:Plane): -F x∈ normalSpace F x:=by
  rw [normalSpace,Submodule.mem_orthogonal]
  rintro _ ⟨v,rfl⟩
  change inner ℝ (fderiv ℝ F x v) (-F x)=0
  rw [inner_neg_right,real_inner_comm,zNZ hF hunit,neg_zero]
lemma Zfo {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (x v w:Plane):
    inner ℝ (zdc F x v w) (-F x)=
      inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w):=by
  rw [zdc,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (zY6 hF hunit x)]
  exact ZNg hF hunit x v w
lemma ZQo {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (x v:Plane)
    (hImm:Function.Injective (fderiv ℝ F x)) (hv:v≠ 0):
    0 < inner ℝ (zdc F x v v) (-F x):=by
  rw [Zfo hF hunit]
  apply real_inner_self_pos.mpr
  intro h
  apply hv
  exact hImm (by simpa only [map_zero] using h)
lemma XDG {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (hunit: ∀ x,‖F x‖ =1) (x v:Plane)
    (hImm:Function.Injective (fderiv ℝ F x)) (hv:v≠ 0):
    zdc F x v v≠ 0:=by
  have hp:=ZQo hF hunit x v hImm hv
  intro h
  rw [h,inner_zero_left] at hp
  exact lt_irrefl 0 hp
public def zdk (F:Plane→ Space) (x v w:Plane):Space:=
  zdc F x v w +
    (inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w)) • F x
lemma ZSq {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (hunit: ∀ x,‖F x‖ =1) (x v w:Plane):
    inner ℝ (zdk F x v w) (F x)=0:=by
  have hp:=Zfo hF hunit x v w
  rw [inner_neg_right] at hp
  have hnorm:inner ℝ (F x) (F x)=1:=by
    rw [real_inner_self_eq_norm_sq,hunit x]
    norm_num
  simp only [zdk,inner_add_left,real_inner_smul_left,hnorm,mul_one]
  linarith
lemma ZNa (F:Plane→ Space) (x v w:Plane):
    zdc F x v w=zdk F x v w +
      (inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w)) • (-F x):=by
  simp only [zdk,smul_neg,add_neg_cancel_right]
lemma zLb {F:Plane→ Space} (hF:ContDiff ℝ ∞ F) (r:ℝ) (x:Plane):
    fderiv ℝ (fun y=>r • F y) x=r • fderiv ℝ F x:=
  fderiv_const_smul (hF.differentiable (by simp) x) r
lemma ZQn {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (r:ℝ) (x v w:Plane):
    fderiv ℝ (fderiv ℝ (fun y=>r • F y)) x v w=
      r • fderiv ℝ (fderiv ℝ F) x v w:=by
  have he:fderiv ℝ (fun y=>r • F y)=fun y=>r • fderiv ℝ F y:=by
    funext y
    exact zLb hF r y
  rw [he]
  change fderiv ℝ (r • fderiv ℝ F) x v w=_
  rw [fderiv_const_smul
    ((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) x) r]
  rfl
lemma ZGd {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {r:ℝ} (hr:r≠ 0) (x:Plane):
    normalSpace (fun y=>r • F y) x=normalSpace F x:=by
  unfold normalSpace
  rw [zLb hF r x]
  change (LinearMap.range (r • (fderiv ℝ F x).toLinearMap))ᗮ=_
  rw [LinearMap.range_smul _ _ hr]
lemma ZQp {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {r:ℝ} (hr:r≠ 0) (x v w:Plane):
    zdc (fun y=>r • F y) x v w=r • zdc F x v w:=by
  unfold zdc
  simp only [ZGd hF hr,ZQn hF,map_smul]
lemma ZQm {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {r:ℝ} (hr:r≠ 0) (x v w:Plane):
    zdc (fun y=>r • F y) x v w=r • zdk F x v w +
      (r⁻¹ * inner ℝ (fderiv ℝ (fun y=>r • F y) x v)
        (fderiv ℝ (fun y=>r • F y) x w)) • (-F x):=by
  rw [ZQp hF hr,ZNa F,
    zLb hF r x]
  simp only [smul_apply,real_inner_smul_left,
    real_inner_smul_right,smul_add,smul_smul]
  congr 1
  congr 1
  field_simp
end SR.zcR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zcR
public def zdr (x:Space):Space:=‖x‖⁻¹ • x
lemma zBa {x:Space} (hx:x≠ 0):
    ContDiffAt ℝ ∞ zdr x:=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
lemma zNY {x:Space} (hx:‖x‖ =1) (v:Space):
    fderiv ℝ zdr x v=v - inner ℝ x v • x:=by
  have hs:=(hasFDerivAt_id x).norm_sq.sqrt (by simp [hx]:‖x‖^2≠ 0)
  have hi:=(hasDerivAt_inv (by simp [hx]:Real.sqrt (‖x‖^2)≠ 0)).comp_hasFDerivAt x hs
  have hd:=hi.smul (hasFDerivAt_id x)
  have he:(fun y:Space=>(Real.sqrt (‖y‖^2))⁻¹ • y)=zdr:=by
    funext y
    simp [zdr]
  change HasFDerivAt (fun y:Space=>(Real.sqrt (‖y‖^2))⁻¹ • y) _ x at hd
  rw [he] at hd
  rw [hd.fderiv]
  simp [hx,ContinuousLinearMap.smulRight_apply,sub_eq_add_neg,neg_smul]
lemma zOL {E H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f:E→ H} {p:E}
    (hf:ContDiffAt ℝ ∞ f p) (v w:E):
    fderiv ℝ (fun q=>fderiv ℝ f q w) p v=fderiv ℝ (fderiv ℝ f) p v w:=by
  rw [fderiv_clm_apply ((hf.fderiv_right (m:= ∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const w)]
  simp
lemma zGD {E H Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f:E→ H} {g:H→ Z} {U:Set H} (hf:ContDiff ℝ ∞ f)
    (hU:IsOpen U) (hg:ContDiffOn ℝ ∞ g U) {p:E} (hp:f p∈ U) (v w:E):
    fderiv ℝ (fderiv ℝ (g ∘ f)) p v w=
      fderiv ℝ (fderiv ℝ g) (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) +
      fderiv ℝ g (f p) (fderiv ℝ (fderiv ℝ f) p v w):=by
  have hgp:=hg.contDiffAt (hU.mem_nhds hp)
  have hDg:=hgp.fderiv_right (m:= ∞) (by simp)
  have hD1:=(hDg.differentiableAt (by simp)).hasFDerivAt.comp p
    (hf.differentiable (by simp) p).hasFDerivAt
  have hD2:=(((hf.fderiv_right (m:= ∞) (by simp)).clm_apply
    (show ContDiff ℝ ∞ (fun _:E=>w) from contDiff_const)).differentiable (by simp) p).hasFDerivAt
  have hd:=hD1.clm_apply hD2
  have he:(fun q=>fderiv ℝ g (f q) (fderiv ℝ f q w))=ᶠ[𝓝 p]
      (fun q=>fderiv ℝ (g ∘ f) q w):=by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with q hq
    rw [fderiv_comp q ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      (hf.differentiable (by simp) q)]
    rfl
  have hev:=congrArg (fun L:E→L[ℝ] Z=>L v) (he.fderiv_eq.symm.trans hd.fderiv)
  rw [zOL (hgp.comp p hf.contDiffAt)] at hev
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply] at hev
  rw [zOL hf.contDiffAt] at hev
  simpa only [add_comm] using hev
lemma ZdP {F G:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (p v w:Plane)
    (hFp:‖F p‖ =1) (hvalue:G p=F p)
    (hfirst:fderiv ℝ G p=fderiv ℝ F p):
    fderiv ℝ (fderiv ℝ (zdr ∘ G)) p v w -
      fderiv ℝ (fderiv ℝ (zdr ∘ F)) p v w=
    (fderiv ℝ (fderiv ℝ G) p v w - fderiv ℝ (fderiv ℝ F) p v w) -
      inner ℝ (F p) (fderiv ℝ (fderiv ℝ G) p v w - fderiv ℝ (fderiv ℝ F) p v w) • F p:=by
  have hne:F p≠ 0:=by intro hz; simp [hz] at hFp
  have hU:IsOpen ({x:Space | x≠ 0}):=isOpen_ne_fun continuous_id continuous_const
  have hn:ContDiffOn ℝ ∞ zdr {x:Space | x≠ 0}:=
    fun x hx=>(zBa hx).contDiffWithinAt
  rw [zGD hG hU hn (by change G p≠ 0; rw [hvalue]; exact hne),
    zGD hF hU hn hne,hvalue,hfirst]
  have he: ∀ a b c:Space,(a+b)-(a+c)=b-c:=fun a b c=>by abel
  rw [he,← map_sub,zNY hFp]
end SR.zcR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR.zcR
public def zuA:ContDiffBump (0:Space) where
  rIn:=1/4
  rOut:=1/2
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
public def zho (x:Space):Space:=
  (1-zuA x) • zdr x
lemma Ze4 {x:Space} (hx:(1/2:ℝ)≤ ‖x‖):
    zho x=zdr x:=by
  have hz:zuA x=0:=zuA.zero_of_le_dist
    (by simpa only [zuA,dist_zero_right] using hx)
  simp [zho,hz]
lemma zpn:ContDiff ℝ ∞ zho:=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x=0
  · subst x
    have hz:ContDiffAt ℝ ∞ (fun _:Space=>(0:Space)) 0:=contDiffAt_const
    apply hz.congr_of_eventuallyEq
    have he:zuA=ᶠ[𝓝 (0:Space)] (fun _=>(1:ℝ)):=
      zuA.eventuallyEq_one
    filter_upwards [he] with y hy
    simp [zho,hy]
  · exact (contDiffAt_const.sub zuA.contDiff.contDiffAt).smul
      (zBa hx)
end SR.zcR
end
section
open Set Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
open zcR WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zML (i:A.centers) (H:M→ Space)
    (hH: ∀ p,(1/2:ℝ)≤ ‖H p‖):
    localize (i:M) (A.weight i) (zdr ∘ H)=
      fun x=>(A.zbk i x)^2 • zho (A.zay i H x):=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target
  · by_cases hw:A.weight i ((chart (i:M)).symm x)=0
    · simp [localize,zbk,hx,hw]
    · have hp:=subset_tsupport (A.weight i) hw
      have ho:=A.outer_one i _ hp
      simp only [zay,localize,zbk,indicator_of_mem hx,ho,one_pow,one_smul,
        Function.comp_apply]
      rw [Ze4 (hH _)]
  · simp [localize,zbk,hx]
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma ZM7 {H:M→ Space}
    (hH:ContMDiff pM sM ∞ H) (hb: ∀ p,(1/2:ℝ)≤ ‖H p‖):
    ContMDiff pM sM ∞ (zdr ∘ H):=by
  have he:zdr ∘ H=zho ∘ H:=by
    funext p
    exact (Ze4 (hb p)).symm
  rw [he]
  exact zpn.contMDiff.comp hH
lemma zR2 (i:A.centers):
    HasCompactSupport (fun x=>(A.zbk i x)^2):=by
  have hw:HasCompactSupport (A.zbk i):=
    (A.zan i).isCompact.of_isClosed_subset (isClosed_tsupport _)
      (A.zGW i).tsupport_subset
  apply hw.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx hz
  exact hx (by simp [hz])
lemma zK1 (m:ℕ) {H:M→ Space}
    (hH:ContMDiff pM sM ∞ H):
    ∃ C:ℝ,0≤ C∧A.WB 1 m C H:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hH)
    (zjW (i:M) (A.weight_support i) H) m
  exact ⟨∑ i,C i,Finset.sum_nonneg (fun i _=>hC i),fun i=>
    (hb i).mono_const (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i))⟩
lemma ZM6 (C:ℝ) (hC:1≤ C):
    ∃ D:ℝ,0≤ D∧ ∀ H:M→ Space,
      ContMDiff pM sM ∞ H→ (∀ p,(1/2:ℝ)≤ ‖H p‖)→
      A.WB 1 2 C H→ A.WB 1 2 D (zdr ∘ H):=by
  classical
  have hlocal (i:A.centers): ∃ D:ℝ,0≤ D∧ ∀ H:M→ Space,
      ContMDiff pM sM ∞ H→ (∀ p,(1/2:ℝ)≤ ‖H p‖)→
      A.WB 1 2 C H→ WE.WB univ 1 2 D
        (localize (i:M) (A.weight i) (zdr ∘ H)):=by
    obtain ⟨R,hR,hr⟩:=A.zrb (V:=Space) i 2
    let E:=max 1 (R*C)
    have hE:1≤ E:=le_max_left _ _
    obtain ⟨B,hB,hb⟩:=zjm uniqueDiffOn_univ
      (isCompact_closedBall (0:Space) E) (subset_univ _)
      zpn.contDiffOn 2
    obtain ⟨W,hW,hw⟩:=zoH ((A.zjk i).pow 2)
      (A.zR2 i) 2
    refine ⟨4*W*(2*B*E^2),by positivity,?_⟩
    intro H hH hnorm hHC
    have hread:WE.WB univ 1 2 E (A.zay i H):=
      (hr H 1 C zero_lt_one le_rfl (zero_le_one.trans hC) hH hHC).mono_const (le_max_right _ _)
    have hcomp:=hread.comp uniqueDiffOn_univ uniqueDiffOn_univ zero_lt_one hE
      (zero_le_one.trans hB) (A.zcx i hH).contDiffOn
      zpn.contDiffOn (fun _ _=>mem_univ _) (by
        intro j hj x hx
        apply hb j hj (A.zay i H x)
        simpa only [mem_closedBall,dist_zero_right] using hread.norm_le (mem_univ x))
    rw [A.zML i H hnorm]
    convert hw.smul_real uniqueDiffOn_univ zero_le_one hW (by positivity)
      ((A.zjk i).pow 2).contDiffOn
      (zpn.comp (A.zcx i hH)).contDiffOn hcomp using 1 <;> norm_num
  choose D hD hd using hlocal
  refine ⟨∑ i,D i,Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro H hH hnorm hb i
  exact (hd i H hH hnorm hb).mono_const
    (Finset.single_le_sum (fun j _=>hD j) (Finset.mem_univ i))
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base)
open zae
local instance XGM:NormedAddCommGroup TF:=inferInstance
local instance XGN:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XGK: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XGL: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XGO (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XGP (p:M):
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
lemma XF1 (i j:A.centers)
    (f:Base→ TF) {x:Base}
    (hx:x∈ (transition (i:M) (j:M)).source)
    (hw:A.weight i ((chart (i:M)).symm x)≠ 0):
    A.zbw i (A.zaL A.zap j f) x=
      A.outer j ((chart (i:M)).symm x) •
        zdx (A.zpK A.zap i j x
          (f (transition (i:M) (j:M) x))):=
  A.zPC i j f hx
    (A.outer_one i _ (subset_tsupport (A.weight i) hw))
lemma XF0 (i j:A.centers)
    (f:Base→ TF) {x:Base}
    (hx:x∈ (transition (i:M) (j:M)).source)
    (hw:A.weight i ((chart (i:M)).symm x)≠ 0):
    A.zbw i (A.zaL A.zap j f)=ᶠ[𝓝 x]
      (fun y=>A.outer j ((chart (i:M)).symm y) •
        zdx (A.zpK A.zap i j y
          (f (transition (i:M) (j:M) y)))):=by
  have ho:=(A.zxa i hw).comp_tendsto
    ((chart (i:M)).continuousAt_symm hx.1)
  filter_upwards [(transition (i:M) (j:M)).open_source.mem_nhds hx,ho]
    with y hy hoy
  exact A.zPC i j f hy hoy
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
variable [CompactSpace M]
lemma XuB (i j:A.centers):
    ∃ U:Set Base,IsOpen U∧A.zAC i j ⊆ U∧
      U ⊆ (transition (i:M) (j:M)).source∧
      ∃ L:Base→ Tensor→L[ℝ] Tensor,ContDiff ℝ ∞ L∧
        EqOn L (A.zx1 i j) U∧
        (∀ (f:Base→ Tensor) (x:Base),x∈ U→
          (A.weight i ((chart (i:M)).symm x)) ^ 2 •
              A.zbw i
                (A.zaL A.zap j (fun y=>zaU (f y))) x=
            (A.weight i ((chart (i:M)).symm x)) ^ 2 •
              L x (f (transition (i:M) (j:M) x))):=
  A.zTk i j (A.zxb i j)
    (A.zxc i j)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
public def zrN (i:A.centers) (j:B.centers) (x:Base):ℝ:=
  (B.outer j ((chart (i:M)).symm x)) ^ 2
lemma Zs0 (i:A.centers) (j:B.centers):
    ContDiffOn ℝ ∞ (A.zrN B i j) (chart (i:M)).target:=by
  exact ((B.outer_smooth j).comp_contMDiffOn
    (zd1 (i:M))).contDiffOn.pow 2
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP (Base)
open zae
local instance Xgq:NormedAddCommGroup TF:=inferInstance
local instance Xgr:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xgo: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xgp: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xgs (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xgt (p:M):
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (Base Expression)
open JP.Perturbation
local instance Xgk:NormedAddCommGroup TF:=inferInstance
local instance Xgl:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xgi: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xgj: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xgm (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xgn (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBA:NormedAddCommGroup TF:=inferInstance
local instance XBB:NormedSpace ℝ TF:=inferInstance
local instance XBy: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XBz: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance XBC (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XBD (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZUO {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧ ∀ u: ∀ p:M,CT p,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (u p))→
      A.TW 1 0 eps u→
      ∀ (i:B.centers) (y:JP.Base),‖B.zbw i u y‖ < eta:=by
  obtain ⟨D,hD,hchange⟩:=A.zx2 B 0
  choose E hE hread using fun i:B.centers=>B.zPB i 0
  obtain ⟨eps,heps,hle⟩:=zww (fun i:B.centers=>
    (show 0 < eta/(2*(E i*D+1)) by have:=hE i; positivity))
  refine ⟨eps,heps,?_⟩
  intro u hu hb i y
  have hB:=hchange u 1 eps zero_lt_one le_rfl heps.le hu hb
  have hh:=(hread i u 1 (D*eps) zero_lt_one le_rfl (mul_nonneg hD heps.le) hu hB).norm_le
    (mem_univ y)
  have hEi:=hE i
  have hd:=(le_div_iff₀ (show 0 < 2*(E i*D+1) by positivity)).mp (hle i)
  have he:0≤ E i*D:=mul_nonneg (hE i) hD
  have hstrict:E i*(D*eps) < eta:=by nlinarith
  exact hh.trans_lt hstrict
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xqk:NormedAddCommGroup TF:=inferInstance
local instance Xql:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xqi: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xqj: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xqm (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xqn (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zz1 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (τ a b:ℝ),0 < τ→ τ≤ 1→ 0≤ a→ 0≤ b→
      ∀ (U V:M→ Space),ContMDiff pM sM ∞ U→
      ContMDiff pM sM ∞ V→
      A.WB τ (m+1) a U→ A.WB τ (m+1) b V→
      A.TW τ m (D*(a*b/τ^2)) (zbN U V):=by
  classical
  choose E hE he using fun i:A.centers=>A.ziW (V:=Space) i (m+1)
  choose Q hQ hq using fun i:A.centers=>A.zAU i m
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  let C:=fun i:A.centers=>L*E i
  let B:=fun i:A.centers=>8*2^m*(C i)^2
  let K:=fun i:A.centers=>2^m*Q i*B i
  have hC (i):0≤ C i:=mul_nonneg (norm_nonneg _) (hE i)
  have hB (i):0≤ B i:=by dsimp [B]; positivity
  have hK (i):0≤ K i:=by
    have hbi:=hB i
    have hqi:=hQ i
    dsimp [K]
    positivity
  have hsum:0≤ ∑ i,K i:=Finset.sum_nonneg (fun i _=>hK i)
  refine ⟨D*∑ i,K i,mul_nonneg hD hsum,?_⟩
  intro τ a b hτ hτ1 ha hb U V hU hV hbU hbV
  have hread (X:M→ Space) (hX:ContMDiff pM sM ∞ X)
      (c:ℝ) (hc:0≤ c) (hx:A.WB τ (m+1) c X) (i:A.centers):
      WE.WB univ τ (m+1) (C i*c) (sC ∘ A.zab i X):=by
    have hh:=(he i X τ c hτ hτ1 hc hX hx).linear uniqueDiffOn_univ hτ.le
      (A.zbl i hX).contDiffOn sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T:=fun i=>RM.zbA
    (sC ∘ A.zab i U) (sC ∘ A.zab i V)
  have hT (i):ContDiff ℝ ∞ (T i):=contDiffOn_univ.mp
    (RM.zgJ isOpen_univ
      (sC.contDiff.comp (A.zbl i hU)).contDiffOn
      (sC.contDiff.comp (A.zbl i hV)).contDiffOn)
  have hbT (i):WE.WB univ τ m (B i*(a*b/τ^2)) (T i):=by
    have hh:=RM.Zi9 isOpen_univ hτ
      (mul_nonneg (hC i) ha) (mul_nonneg (hC i) hb)
      (sC.contDiff.comp (A.zbl i hU)).contDiffOn
      (sC.contDiff.comp (A.zbl i hV)).contDiffOn
      (hread U hU a ha hbU i) (hread V hV b hb hbV i)
    have heq:2*((4:ℕ):ℝ)*(2^m*(C i*a/τ)*(C i*b/τ))=B i*(a*b/τ^2):=by
      dsimp [B]
      field_simp
      ring
    rw [heq] at hh
    exact hh
  have hprod (i):WE.WB univ τ m
      ((∑ j,K j)*(a*b/τ^2)) (fun x=>(A.zaY i x)^2 • T i x):=by
    have hh:=(hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (hB i) (by positivity))
      ((A.zjy i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*(a*b/τ^2))=K i*(a*b/τ^2):=by dsimp [K]; ring
      _≤ (∑ j,K j)*(a*b/τ^2):=mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i)) (by positivity)
  have hout:=hd (fun i x=>(A.zaY i x)^2 • T i x) τ
    ((∑ i,K i)*(a*b/τ^2)) hτ hτ1 (by positivity)
    (fun i=>((A.zjy i).pow 2).smul (hT i)) hprod
  have heq:A.zba (fun i x=>(A.zaY i x)^2 • T i x)=zbN U V:=
    A.zz9 hU hV
  rw [heq] at hout
  convert hout using 1
  ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZBl {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G):
    zaA G-zaA F=(1/2:ℝ) • zbN (G+F) (G-F):=by
  funext p
  ext v w
  have ha:=mfderiv_add ((hG p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp))
  have hs:=mfderiv_sub ((hG p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp))
  change zcy G p v w-zcy F p v w=(1/2:ℝ)*zg3 (G+F) (G-F) p v w
  simp only [zcy,zg3,zbB,ha,hs]
  let DG:TangentSpace pM p→L[ℝ] Space:=mfderiv pM sM G p
  let DF:TangentSpace pM p→L[ℝ] Space:=mfderiv pM sM F p
  change inner ℝ (DG v) (DG w) -
      inner ℝ (DF v) (DF w)=
    (1/2:ℝ)*(inner ℝ
      (DG v+DF v)
      (DG w-DF w) +
      inner ℝ (DG v-DF v)
      (DG w+DF w))
  rw [inner_add_left,inner_sub_right,inner_sub_right,inner_sub_left,inner_add_right,inner_add_right]
  ring
variable [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZBn (m:ℕ):
    ∃ E:ℝ,0≤ E∧ ∀ (D eps:ℝ),0≤ D→ 0≤ eps→
      ∀ F G:M→ Space,ContMDiff pM sM ∞ F→
        ContMDiff pM sM ∞ G→
        A.WB 1 (m+1) D F→ A.WB 1 (m+1) D G→
        A.WB 1 (m+1) eps (G-F)→
        A.TW 1 m (E*D*eps) (zaA G-zaA F):=by
  obtain ⟨E,hE,hbound⟩:=A.Zz1 m
  refine ⟨E,hE,?_⟩
  intro D eps hD heps F G hF hG hbF hbG hbDiff
  have hbSum:=A.zhE hG hF zero_le_one hbG hbF
  have hb:=hbound 1 (D+D) eps zero_lt_one le_rfl (add_nonneg hD hD) heps
    (G+F) (G-F) (hG.add hF) (hG.sub hF) hbSum hbDiff
  rw [ZBl hF hG]
  have hs:A.TW 1 m (|(1/2:ℝ)| * (E * ((D + D) * eps / 1 ^ 2)))
      ((1/2:ℝ) • zbN (G + F) (G - F)):=
    A.ziV (A.zn7 (hG.add hF) (hG.sub hF))
      hb (1/2:ℝ)
  convert hs using 1
  norm_num
  ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
local instance XsT:NormedAddCommGroup TF:=inferInstance
local instance XsU:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance XsR: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XsS: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XsV (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XsW (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma ZDk {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G)
    (U:M→ Space):zbN (F-G) U=zbN F U - zbN G U:=by
  funext p
  ext v w
  change zg3 (F-G) U p v w=zg3 F U p v w - zg3 G U p v w
  have hd:zbB (F-G) p=zbB F p - zbB G p:=
    mfderiv_sub ((hF p).mdifferentiableAt (by simp)) ((hG p).mdifferentiableAt (by simp))
  simp only [zg3,hd,sub_apply,inner_sub_left,inner_sub_right]
  ring
lemma ZFd {F G U:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G)
    (hU:ContMDiff pM sM ∞ U):
    (zaA (F+U)-zaA F) - (zaA (G+U)-zaA G)=
      zbN (F-G) U:=by
  rw [zwI hF hU,zwI hG hU,ZDk hF hG]
  abel
public def zbZ (target: ∀ p:M,CT p) (δ:ℝ) (F:M→ Space):
    ∀ p:M,CT p:=(δ^2)⁻¹ • (target - zaA F)
public def zlt (target Hs: ∀ p:M,CT p)
    (δ δ':ℝ) (G U:M→ Space): ∀ p:M,CT p:=
  zaA (G+U)-zaA G-(δ^2 • Hs-δ'^2 • target)
lemma zO9 (target: ∀ p:M,CT p)
    {δ:ℝ} (hδ:δ≠ 0) (F:M→ Space):
    δ^2 • zbZ target δ F=target - zaA F:=by
  rw [zbZ,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hδ),one_smul]
lemma Zz3
    (target Hs: ∀ p:M,CT p) {δ δ':ℝ} (hδ:δ≠ 0) (hδ':δ'≠ 0)
    {F G U:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hG:ContMDiff pM sM ∞ G) (hU:ContMDiff pM sM ∞ U):
    δ'^2 • (zbZ target δ' (F+U)-target)=
      δ^2 • (zbZ target δ F-Hs) - zlt target Hs δ δ' G U -
        zbN (F-G) U:=by
  rw [smul_sub,smul_sub,zO9 target hδ',
    zO9 target hδ]
  rw [← ZFd hF hG hU]
  unfold zlt
  abel
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open WE
local instance XFi:NormedAddCommGroup TF:=inferInstance
local instance XFj:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XFg: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XFh: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XFk (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XFl (p:M):NormedSpace ℝ (CT p):=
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
include A in
lemma zo9 {target: ∀ p:M,CT p}
    (ht:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    (δ:ℝ) {F:M→ Space} (hF:ContMDiff pM sM ∞ F):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zbZ target δ F p)):=
  (ht.sub_section (A.zgL hF)).const_smul_section
include A in
lemma ZNZ {target Hs: ∀ p:M,CT p}
    (ht:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    (hs:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (Hs p)))
    (δ δ':ℝ) {G U:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (hU:ContMDiff pM sM ∞ U):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zlt target Hs δ δ' G U p)):=
  ((A.zgL (hG.add hU)).sub_section (A.zgL hG)).sub_section
    (hs.const_smul_section.sub_section ht.const_smul_section)
lemma Zz4 {target Hs: ∀ p:M,CT p}
    (ht:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    (hs:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (Hs p)))
    {δ δ' τ BH BE BC:ℝ} (hδ:δ≠ 0) (hδ':δ'≠ 0) (hτ:0≤ τ) (m:ℕ)
    {F G U:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hG:ContMDiff pM sM ∞ G) (hU:ContMDiff pM sM ∞ U)
    (hbH:A.TW τ m BH (zbZ target δ F-Hs))
    (hbE:A.TW τ m BE (zlt target Hs δ δ' G U))
    (hbC:A.TW τ m BC (zbN (F-G) U)):
    A.TW τ m ((δ'^2)⁻¹*(δ^2*BH+BE+BC))
      (zbZ target δ' (F+U)-target):=by
  have hHs:=(A.zo9 ht δ hF).sub_section hs
  have hEs:=A.ZNZ ht hs δ δ' hG hU
  have hCs:=A.zn7 (hF.sub hG) hU
  have h₁:=A.ziV hHs hbH (δ^2)
  rw [abs_of_nonneg (sq_nonneg δ)] at h₁
  have h₂:=A.zx3 hHs.const_smul_section hEs hτ h₁ hbE
  have h₃:=A.zx3 (hHs.const_smul_section.sub_section hEs) hCs hτ h₂ hbC
  have h₄:=A.ziV
    ((hHs.const_smul_section.sub_section hEs).sub_section hCs) h₃ ((δ'^2)⁻¹)
  rw [abs_inv,abs_of_nonneg (sq_nonneg δ')] at h₄
  have heq:zbZ target δ' (F+U)-target=(δ'^2)⁻¹ •
      (δ^2 • (zbZ target δ F-Hs) - zlt target Hs δ δ' G U -
        zbN (F-G) U):=by
    rw [← Zz3 target Hs hδ hδ' hF hG hU,
      smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 hδ'),one_smul]
  rw [heq]
  exact h₄
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
local instance XoB:NormedAddCommGroup TF:=inferInstance
local instance XoC:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance Xoz: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XoA: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XoE (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XoF (p:M):NormedSpace ℝ (CT p):=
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
lemma ZGB {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (target: ∀ p:M,CT p) {δ:ℝ} (hδ:δ≠ 0) (hδ1:δ^2≤ 1):
    zbZ target δ (Real.sqrt (1-δ^2) • F)=
      target+(1-(δ^2)⁻¹) • (zaA F-target):=by
  rw [zbZ,zr9 hF,Real.sq_sqrt (sub_nonneg.mpr hδ1)]
  funext p
  ext v w
  change (δ^2)⁻¹*(target p v w-(1-δ^2)*zaA F p v w)=
    target p v w+(1-(δ^2)⁻¹)*(zaA F p v w-target p v w)
  field_simp
  ring
lemma zYG {δ:ℝ} (hδ1:δ^2≤ 1):
    |Real.sqrt (1-δ^2)-1| ≤ δ^2:=by
  have hsq:=Real.sq_sqrt (sub_nonneg.mpr hδ1)
  have hn:=Real.sqrt_nonneg (1-δ^2)
  have hu:Real.sqrt (1-δ^2)≤ 1:=by nlinarith [sq_nonneg δ]
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  nlinarith
lemma ZBu {δ C:ℝ} (hδ:δ≠ 0)
    (hδ1:δ^2≤ 1) (hC:0≤ C):
    |1-(δ^2)⁻¹| * (δ^2*C)≤ C:=by
  have hinv:1≤ (δ^2)⁻¹:=(one_le_inv₀ (sq_pos_of_ne_zero hδ)).mpr hδ1
  rw [abs_of_nonpos (sub_nonpos.mpr hinv)]
  have he: -(1-(δ^2)⁻¹)*(δ^2*C)=(1-δ^2)*C:=by
    field_simp
    ring
  rw [he]
  nlinarith [sq_nonneg δ]
variable [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
lemma Za9 (A:SmoothingAtlas M)
    {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    {target: ∀ p:M,CT p}
    (htarget:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    {δ C s:ℝ} {m:ℕ} (hδ:δ≠ 0) (hδ1:δ^2≤ 1) (hC:0≤ C)
    (hb:A.TW s m (δ^2*C) (zaA F-target)):
    A.TW s m C
      (zbZ target δ (Real.sqrt (1-δ^2) • F)-target):=by
  have he:zbZ target δ (Real.sqrt (1-δ^2) • F)-target=
      (1-(δ^2)⁻¹) • (zaA F-target):=by
    rw [ZGB hF target hδ hδ1]
    abel
  rw [he]
  have hh:=A.ziV
    ((A.zgL hF).sub_section htarget) hb (1-(δ^2)⁻¹)
  intro i
  exact (hh i).mono_const (ZBu hδ hδ1 hC)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZBo {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (r:ℝ) {eta:ℝ} (heta:0 < eta):
    ∃ eps:ℝ,0 < eps∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ A.WB 1 1 eps (G-F)→
      ∀ (i:B.centers) (y:JP.Base),
        ‖B.zbw i (zaA (r • G)-zaA (r • F)) y‖ < eta:=by
  obtain ⟨C,hC,hFb⟩:=A.zK1 1 hF
  obtain ⟨E,hE,hmetric⟩:=A.ZBn 0
  obtain ⟨delta,hdelta,hread⟩:=A.ZUO B heta
  let K:=r^2*E*(C+1)
  have hK:0≤ K:=by dsimp [K]; positivity
  let eps:=min 1 (delta/(K+1))
  have heps:0 < eps:=lt_min zero_lt_one (div_pos hdelta (by linarith))
  have hKe:K*eps≤ delta:=by
    have hh:=(le_div_iff₀ (by linarith:0 < K+1)).mp (min_le_right 1 (delta/(K+1)))
    nlinarith
  refine ⟨eps,heps,?_⟩
  intro G hG hclose i y
  have hGb:A.WB 1 1 (C+1) G:=by
    have hh:=A.zhE hF (hG.sub hF) zero_le_one hFb hclose
    have heq:F+(G-F)=G:=by abel
    change A.WB 1 1 (C+eps) (F+(G-F)) at hh
    rw [heq] at hh
    exact fun i=>(hh i).mono_const (by have hh:eps≤ 1:=min_le_left _ _; linarith)
  have hFb':A.WB 1 1 (C+1) F:=fun i=>(hFb i).mono_const (by linarith)
  have hb:=hmetric (C+1) eps (by linarith) heps.le F G hF hG hFb' hGb hclose
  have hs:=A.ziV
    ((A.zgL hG).sub_section (A.zgL hF)) hb (r^2)
  have heq:zaA (r • G)-zaA (r • F)=
      r^2 • (zaA G-zaA F):=by
    rw [zr9 hG r,zr9 hF r]
    funext p
    ext v w
    change r^2*zaA G p v w-r^2*zaA F p v w=
      r^2*(zaA G p v w-zaA F p v w)
    ring
  have hb':A.TW 1 0 delta (zaA (r • G)-zaA (r • F)):=by
    rw [heq]
    intro a
    apply (hs a).mono_const
    rw [abs_of_nonneg (sq_nonneg r)]
    calc
      r^2*(E*(C+1)*eps)=K*eps:=by dsimp [K]; ring
      _≤ delta:=hKe
  have hGs:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hFs:ContMDiff pM sM ∞ (r • F):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hF
  exact hread _ ((A.zgL hGs).sub_section (A.zgL hFs)) hb' i y
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.RM
open SM zai
lemma ZFR {F:RField 4} {φ:Base→ Base}
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    (hF:ContDiffOn ℝ ∞ F V) (hφ:ContDiffOn ℝ ∞ φ U)
    {p:Base} (hp:p∈ U) (hφp:φ p∈ V)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0):
    ‖zak (F ∘ φ) p‖ ≤ 4*‖zak F (φ p)‖*‖fderiv ℝ φ p‖^2:=by
  obtain ⟨G,hG,_,_,heG⟩:=znl hV hF.contMDiffOn hφp
  obtain ⟨Φ,hΦ,_,_,heΦ⟩:=znl hU hφ.contMDiffOn hp
  have ep:=heΦ.eq_of_nhds
  have eD:=heΦ.fderiv_eq (𝕜:=ℝ)
  have hc:ContinuousAt φ p:=(hφ p hp).contDiffAt (hU.mem_nhds hp) |>.continuousAt
  have hecomp:G ∘ Φ=ᶠ[𝓝 p] F ∘ φ:=by
    filter_upwards [heΦ,heG.comp_tendsto hc] with q hqΦ hqG
    simpa only [Function.comp_apply,hqΦ] using hqG
  have hDG:NF.gramDet (zaa dx G (Φ p)) (zaa dy G (Φ p))≠ 0:=by
    rw [ep,(zfI heG dx).eq_of_nhds,
      (zfI heG dy).eq_of_nhds]
    exact hD
  have hh:=zMz hG.contDiff hΦ.contDiff p hDG
    (by simpa only [eD] using hdet)
  rw [(zg8 hecomp).eq_of_nhds,eD,ep,
    (zg8 heG).eq_of_nhds] at hh
  exact hh
end SR.RM
namespace SR
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zSX {K:Set M} (hK:IsCompact K) (q p:M)
    (hKp:K ⊆ (ccV p).source) (hKq:K ⊆ (ccV q).source):
    ∃ C:ℝ,0 < C∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ a∈ K,Function.Injective (fderiv ℝ (zaG F q) (ccV q a))→
      ‖zak (zaG F p) (ccV p a)‖ ≤
        C*‖zak (zaG F q) (ccV q a)‖ :=by
  obtain ⟨d,C,hd,hC,hbound⟩:=zDv q p
    (zJI hK p hKp) (zDo q p hKp hKq)
  refine ⟨4 * C ^ 2,by positivity,?_⟩
  intro F hF a ha hI
  have hx:=znM q p (hKp ha) (hKq ha)
  have hy:=zwh q p (hKp ha)
  have hb:=hbound (ccV p a) (mem_image_of_mem _ ha)
  have hdet:zbJ (fderiv ℝ (zbL q p) (ccV p a))≠ 0:=
    abs_pos.mp (hd.trans_le hb.1)
  have htarget:zbL q p (ccV p a)∈ zeA q:=by
    rw [hy,← zjr]
    exact (ccV q).map_source (hKq ha)
  have hh:=ZFR (zbL q p).open_source
    (zhJ q) (zpX hF q) (zi0 q p)
    hx htarget (by simpa only [hy,zaa] using zfX _ hI) hdet
  rw [(zg8 (zJQ F q p hx)).eq_of_nhds,
    hy] at hh
  calc
    _≤ 4*‖zak (zaG F q) (ccV q a)‖*
        ‖fderiv ℝ (zbL q p) (ccV p a)‖^2:=hh
    _≤ 4*‖zak (zaG F q) (ccV q a)‖ * C ^ 2:=by gcongr; exact hb.2
    _=_:=by ring
end SR
end
section
open Set
open scoped Matrix
namespace SR
open RM SM
lemma ZND (L:SM.Base→L[ℝ] Space) (W:Space)
    (hD:NF.gramDet (sC (L dx)) (sC (L dy))≠ 0):
    zaQ (sC (L dx)) (sC (L dy)) (sC W)=
      sC ((LinearMap.range L.toLinearMap)ᗮ.starProjection W):=by
  let X:=sC (L dx)
  let Y:=sC (L dy)
  let Z:=sC W
  let a:=((Y ⬝ᵥ Y)*(X ⬝ᵥ Z)-(X ⬝ᵥ Y)*(Y ⬝ᵥ Z))/NF.gramDet X Y
  let b:=((X ⬝ᵥ X)*(Y ⬝ᵥ Z)-(X ⬝ᵥ Y)*(X ⬝ᵥ Z))/NF.gramDet X Y
  let V:=W-a • L dx-b • L dy
  have hV:sC V=zaQ X Y Z:=by
    simp only [V,map_sub,map_smul,zaQ]
    rfl
  have hperp:=zgb X Y Z hD
  have hinnerx:inner ℝ (L dx) V=0:=by
    rw [← zeQ,hV]
    exact hperp.1
  have hinnery:inner ℝ (L dy) V=0:=by
    rw [← zeQ,hV]
    exact hperp.2
  have hm:V∈ (LinearMap.range L.toLinearMap)ᗮ:=by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v,rfl⟩
    change inner ℝ (L v) V=0
    rw [zpI v,map_add,map_smul,map_smul,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,hinnerx,hinnery]
    ring
  have ht:W-V∈ LinearMap.range L.toLinearMap:=by
    refine ⟨a • dx+b • dy,?_⟩
    change L (a • dx+b • dy)=W-V
    simp only [map_add,map_smul,V]
    module
  have hp:W-V∈ ((LinearMap.range L.toLinearMap)ᗮ)ᗮ:=
    (LinearMap.range L.toLinearMap).le_orthogonal_orthogonal ht
  have he:=Submodule.eq_starProjection_of_mem_orthogonal hm hp
  exact hV.symm.trans (congrArg sC he.symm)
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
open RM SM
lemma ZSv {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (x v w:SM.Base)
    (hD:NF.gramDet
      (sC (fderiv ℝ F (za9.symm x) (za9.symm dx)))
      (sC (fderiv ℝ F (za9.symm x) (za9.symm dy)))≠ 0):
    zaf (sC ∘ F ∘ za9.symm) v w x=
      sC (zcR.zdc F (za9.symm x)
        (za9.symm v) (za9.symm w)):=by
  let e:=za9.symm.toContinuousLinearMap
  let L:=(fderiv ℝ F (e x)).comp e
  have hfirst (z u:SM.Base):
      zaa u (sC ∘ F ∘ za9.symm) z=
        sC (fderiv ℝ F (e z) (e u)):=by
    simp only [zaa,fderiv_comp z sC.differentiableAt
      ((hF.differentiable (by simp) _).comp _ za9.symm.differentiableAt),
      sC.fderiv,fderiv_comp z (hF.differentiable (by simp) _)
        za9.symm.differentiableAt,za9.symm.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  have hsecond:zaa v (zaa w (sC ∘ F ∘ za9.symm)) x=
      sC (fderiv ℝ (fderiv ℝ F) (e x) (e v) (e w)):=by
    have he:zaa w (sC ∘ F ∘ za9.symm)=
        sC ∘ (fun z=>fderiv ℝ F z (e w)) ∘ za9.symm:=by
      funext z
      exact hfirst z w
    rw [he]
    have hd:=((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) (e x))
    rw [zaa,fderiv_comp x sC.differentiableAt,
      sC.fderiv]
    · have hcomp:fderiv ℝ ((fun z=>fderiv ℝ F z (e w)) ∘ za9.symm) x=
          (fderiv ℝ (fun z=>fderiv ℝ F z (e w)) (e x)).comp e:=
        ((hd.clm_apply (differentiableAt_const (e w))).hasFDerivAt.comp x e.hasFDerivAt).fderiv
      rw [hcomp]
      simp only [ContinuousLinearMap.comp_apply]
      rw [zcR.derivative_apply hF]
      rfl
    · exact (hd.clm_apply (differentiableAt_const (e w))).comp x za9.symm.differentiableAt
  have hr:LinearMap.range L.toLinearMap=LinearMap.range (fderiv ℝ F (e x)).toLinearMap:=by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨e u,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨za9 u,?_⟩
      change fderiv ℝ F (e x) (za9.symm (za9 u))=_
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
  rw [zaf,hfirst x dx,hfirst x dy,hsecond]
  have hp:=ZND L
    (fderiv ℝ (fderiv ℝ F) (e x) (e v) (e w)) hD
  simp only [hr] at hp
  exact hp
end SR
end
section
open scoped ContDiff Matrix
namespace SR.VF
open NF RM SM
public def zbs (F:RField 4) (v w p:Base) (κ:ℝ):ℝ:=
  (zaf F v w p ⬝ᵥ normalize (zaf F v v p)) ^ 2 +
    κ * gramDet (zaa v F p) (zaa w F p)
lemma ZHk {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB:zaf F dy dy p≠ 0) (b c κ:ℝ):
    zbs F dy (b,c) p κ=
      (b * (zaa dy (zaa dx F) p ⬝ᵥ normalize (zaf F dy dy p)) +
        c * Real.sqrt (zaf F dy dy p ⬝ᵥ zaf F dy dy p)) ^ 2 +
      (κ * gramDet (zaa dx F p) (zaa dy F p)) * b ^ 2:=by
  let B:=zaf F dy dy p
  let n:=normalize B
  have hp:=zgb (zaa dx F p) (zaa dy F p)
    (zaa dy (zaa dy F) p) hD
  have hXn:n ⬝ᵥ zaa dx F p=0:=
    (dotProduct_comm _ _).trans (zjR hp.1)
  have hYn:n ⬝ᵥ zaa dy F p=0:=
    (dotProduct_comm _ _).trans (zjR hp.2)
  have hm:zaf F dx dy p ⬝ᵥ n=zaa dy (zaa dx F) p ⬝ᵥ n:=by
    rw [zaf,dotProduct_comm,zzs hXn hYn,dotProduct_comm,
      zqK hF p dx dy]
  have hs:B ⬝ᵥ n=Real.sqrt (B ⬝ᵥ B):=zKA hB
  have hBvw:zaf F dy (b,c) p=b • zaf F dx dy p + c • B:=by
    rw [zoi hF]
    simp [dy,zak,B]
  have hW:zaa (b,c) F p=b • zaa dx F p + c • zaa dy F p:=
    zh1 F (b,c) p
  have hg:gramDet (zaa dy F p) (zaa (b,c) F p)=
      b ^ 2 * gramDet (zaa dx F p) (zaa dy F p):=by
    rw [hW]
    convert zuc (zaa dx F p) (zaa dy F p) 0 1 b c using 1 <;>
      simp
  change (zaf F dy (b,c) p ⬝ᵥ n) ^ 2 + _=_
  rw [hBvw,add_dotProduct,smul_dotProduct,smul_dotProduct,hm,hs,hg]
  change (b * _ + c * _) ^ 2 + _=_
  ring
end SR.VF
end
section
open scoped Matrix
namespace SR.VF
open RM SM NF
lemma ZGq {n:Vec} (hn:n ⬝ᵥ n=1) {c:ℝ} (hc:0 < c):
    normalize (c • n)=n:=by
  have hs:Real.sqrt (c*c)=c:=by
    nlinarith [Real.sq_sqrt (show 0≤ c*c by positivity),Real.sqrt_nonneg (c*c)]
  simp only [normalize,smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,mul_one,hs,smul_smul,
    inv_mul_cancel₀ hc.ne',one_smul]
lemma zMV {F:RField 4} (p v w:Base) (n:Vec)
    {r:ℝ} (hr:0 < r) (hn:n ⬝ᵥ n=1)
    (hv:zaa v F p≠ 0) (hw:zaa w F p≠ 0)
    (hvv:zaf F v v p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa v F p)) • n)
    (hvw:zaf F v w p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa w F p)) • n):
    zbs F v w p ((r⁻¹)^2)=
      (r⁻¹)^2*(zaa v F p ⬝ᵥ zaa v F p)*
        (zaa w F p ⬝ᵥ zaa w F p)∧
      0 < zbs F v w p ((r⁻¹)^2):=by
  have hpos:0 < r⁻¹*(zaa v F p ⬝ᵥ zaa v F p):=
    mul_pos (inv_pos.mpr hr) (zhu hv)
  have he:zbs F v w p ((r⁻¹)^2)=
      (r⁻¹)^2*(zaa v F p ⬝ᵥ zaa v F p)*
        (zaa w F p ⬝ᵥ zaa w F p):=by
    simp only [zbs,hvv,hvw,ZGq hn hpos,smul_dotProduct,
      smul_eq_mul,hn,mul_one,NF.gramDet]
    ring
  exact ⟨he,he.symm ▸ mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr hr))
    (zhu hv)) (zhu hw)⟩
end SR.VF
end
section
open scoped ContDiff Matrix
namespace SR
open RM SM zcR
public def ziw (F:Plane→ Space) (r:ℝ):RField 4:=
  sC ∘ (fun y=>r • F y) ∘ za9.symm
lemma ZSk {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (x v:SM.Base):
    zaa v (sC ∘ F ∘ za9.symm) x=
      sC (fderiv ℝ F (za9.symm x) (za9.symm v)):=by
  simp only [zaa,fderiv_comp x sC.differentiableAt
    ((hF.differentiable (by simp) _).comp _ za9.symm.differentiableAt),
    sC.fderiv,fderiv_comp x (hF.differentiable (by simp) _)
      za9.symm.differentiableAt,za9.symm.fderiv,
    ContinuousLinearMap.comp_apply]
  rfl
lemma zGC {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) {r:ℝ} (hr:r≠ 0) (x:SM.Base)
    (hflat: ∀ v w,zdk F (za9.symm x) v w=0)
    (hD:NF.gramDet (zaa dx (ziw F r) x)
      (zaa dy (ziw F r) x)≠ 0) (v w:SM.Base):
    zaf (ziw F r) v w x=
      (r⁻¹*(zaa v (ziw F r) x ⬝ᵥ
        zaa w (ziw F r) x)) •
          sC (-F (za9.symm x)):=by
  have hs:ContDiff ℝ ∞ (fun y=>r • F y):=hF.const_smul r
  have hd: ∀ u,zaa u (ziw F r) x=
      sC (fderiv ℝ (fun y=>r • F y) (za9.symm x) (za9.symm u)):=
    fun u=>ZSk hs x u
  have hD':=hD
  rw [hd dx,hd dy] at hD'
  change zaf (sC ∘ (fun y=>r • F y) ∘ za9.symm) v w x=_
  rw [ZSv hs x v w hD',ZQm hF hr,
    hflat,smul_zero,zero_add,map_smul,hd v,hd w,zeQ]
lemma XDE {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) {r:ℝ} (hr:0 < r) (x:SM.Base)
    (hunit:‖F (za9.symm x)‖ =1)
    (hflat: ∀ v w,zdk F (za9.symm x) v w=0)
    (hI:Function.Injective (fderiv ℝ (ziw F r) x))
    {v w:SM.Base} (hv:v≠ 0) (hw:w≠ 0):
    0 < VF.zbs (ziw F r) v w x ((r⁻¹)^2):=by
  have hn:sC (-F (za9.symm x)) ⬝ᵥ
      sC (-F (za9.symm x))=1:=by
    rw [zeQ,real_inner_self_eq_norm_sq,norm_neg,hunit]
    norm_num
  have hD:=zfX _ hI
  have hnv:zaa v (ziw F r) x≠ 0:=by
    intro hz
    exact hv (hI (by simpa only [zaa,map_zero] using hz))
  have hnw:zaa w (ziw F r) x≠ 0:=by
    intro hz
    exact hw (hI (by simpa only [zaa,map_zero] using hz))
  exact (VF.zMV x v w _ hr hn hnv hnw
    (zGC hF hr.ne' x hflat hD v v)
    (zGC hF hr.ne' x hflat hD v w)).2
end SR
end
section
open scoped ContDiff Matrix
namespace SR.RM
open SM NF VF
public def zcu (E F G:Base→ ℝ) (p:Base):ℝ:=
  zco E F G p/(E p*G p-(F p)^2)
lemma ZrA {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base) (n:RVec 4) {r:ℝ}
    (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ v w,zaf F v w p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa w F p)) • n):
    zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
      (r⁻¹)^2*gramDet (zaa dx F p) (zaa dy F p):=by
  rw [← zwE hF p hD,hB dx dx,hB dy dy,hB dx dy]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,mul_one,NF.gramDet]
  ring
lemma zUp {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base) (n:RVec 4) {r:ℝ} (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ v w,zaf F v w p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa w F p)) • n):
    zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
      (r⁻¹)^2:=by
  rw [zcu,ZrA hF p n hn hD hB]
  change (r⁻¹)^2*gramDet (zaa dx F p) (zaa dy F p)/
    gramDet (zaa dx F p) (zaa dy F p)=_
  exact mul_div_cancel_right₀ _ hD
lemma ZHm {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base) (n:RVec 4) {r:ℝ} (hr:0 < r) (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ a b,zaf F a b p=
      (r⁻¹*(zaa a F p ⬝ᵥ zaa b F p)) • n)
    (hv:zaa v F p≠ 0) (hw:zaa w F p≠ 0):
    0 < zbs F v w p
      (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p):=by
  rw [zUp hF p n hn hD hB]
  exact (zMV p v w n hr hn hv hw (hB v v) (hB v w)).2
end SR.RM
namespace SR
open RM SM zcR
lemma XDF {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) {r:ℝ} (hr:0 < r) (x:SM.Base)
    (hunit:‖F (za9.symm x)‖ =1)
    (hflat: ∀ v w,zdk F (za9.symm x) v w=0)
    (hI:Function.Injective (fderiv ℝ (ziw F r) x))
    {v w:SM.Base} (hv:v≠ 0) (hw:w≠ 0):
    0 < VF.zbs (ziw F r) v w x
      (zcu (zaq (ziw F r) dx dx)
        (zaq (ziw F r) dx dy)
        (zaq (ziw F r) dy dy) x):=by
  have hn:sC (-F (za9.symm x)) ⬝ᵥ
      sC (-F (za9.symm x))=1:=by
    rw [zeQ,real_inner_self_eq_norm_sq,norm_neg,hunit]
    norm_num
  have hs:ContDiff ℝ ∞ (ziw F r):=
    sC.contDiff.comp ((hF.const_smul r).comp za9.symm.contDiff)
  apply ZHm hs x v w _ hr hn
    (zfX _ hI)
    (zGC hF hr.ne' x hflat (zfX _ hI))
  · intro hz
    exact hv (hI (by simpa only [zaa,map_zero] using hz))
  · intro hz
    exact hw (hI (by simpa only [zaa,map_zero] using hz))
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.RM
open SM zai
lemma ZMi {F:RField 4} {φ:Base→ Base}
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    (hF:ContDiffOn ℝ ∞ F V) (hφ:ContDiffOn ℝ ∞ φ U)
    {p:Base} (hp:p∈ U) (hφp:φ p∈ V)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0) (n:RVec 4) (r:ℝ)
    (hB: ∀ v w,zaf F v w (φ p)=
      (r⁻¹*(zaa v F (φ p) ⬝ᵥ zaa w F (φ p))) • n)
    (v w:Base):
    zaf (F ∘ φ) v w p=
      (r⁻¹*(zaa v (F ∘ φ) p ⬝ᵥ zaa w (F ∘ φ) p)) • n:=by
  rw [Zd9 hU hV hF hφ hp hφp v w hD hdet,hB]
  have hf:=((hF _ hφp).contDiffAt (hV.mem_nhds hφp)).differentiableAt (by simp)
  have hg:=((hφ _ hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  simp only [zaa,fderiv_comp p hf hg,ContinuousLinearMap.comp_apply]
end SR.RM
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.RM
open SM NF VF zai
lemma zN5 {F G:RField 4} {p:Base} (h:F=ᶠ[𝓝 p] G)
    (v w:Base):zaq F v w=ᶠ[𝓝 p] zaq G v w:=by
  filter_upwards [zfI h v,zfI h w] with x hv hw
  simp only [zaq,hv,hw]
private lemma znd {f g:Base→ ℝ} {p:Base}
    (h:f=ᶠ[𝓝 p] g) (v:Base):zaa v f=ᶠ[𝓝 p] zaa v g:=
  h.fderiv.mono fun _ hx=>congrArg (fun D:Base→L[ℝ] ℝ=>D v) hx
lemma Zrz {E F G E' F' G':Base→ ℝ} {p:Base}
    (hE:E=ᶠ[𝓝 p] E') (hF:F=ᶠ[𝓝 p] F') (hG:G=ᶠ[𝓝 p] G'):
    zco E F G p=zco E' F' G' p:=by
  simp only [zco,hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds,
    (znd hE dx).eq_of_nhds,
    (znd hE dy).eq_of_nhds,
    (znd hF dx).eq_of_nhds,
    (znd hF dy).eq_of_nhds,
    (znd hG dx).eq_of_nhds,
    (znd hG dy).eq_of_nhds,
    (znd (znd hF dy) dx).eq_of_nhds,
    (znd (znd hE dy) dy).eq_of_nhds,
    (znd (znd hG dx) dx).eq_of_nhds]
lemma zLE {F G:RField 4} {p:Base} (h:F=ᶠ[𝓝 p] G):
    zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
    zcu (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p:=by
  have hE:=zN5 h dx dx
  have hF:=zN5 h dx dy
  have hG:=zN5 h dy dy
  simp only [zcu,Zrz hE hF hG,
    hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds]
lemma zUq {F:RField 4} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) {p:Base} (hp:p∈ U)
    (n:RVec 4) {r:ℝ} (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ v w,zaf F v w p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa w F p)) • n):
    zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
      (r⁻¹)^2:=by
  obtain ⟨G,hG,_,_,he⟩:=znl hU hF.contMDiffOn hp
  have hd:gramDet (zaa dx G p) (zaa dy G p)≠ 0:=by
    simpa only [(zfI he dx).eq_of_nhds,
      (zfI he dy).eq_of_nhds] using hD
  have hb: ∀ v w,zaf G v w p=
      (r⁻¹*(zaa v G p ⬝ᵥ zaa w G p)) • n:=by
    intro v w
    simpa only [(zjC he v w).eq_of_nhds,
      (zfI he v).eq_of_nhds,
      (zfI he w).eq_of_nhds] using hB v w
  rw [← zLE he]
  exact zUp hG.contDiff p n hn hd hb
lemma ZHn {F:RField 4} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) {p:Base} (hp:p∈ U)
    (v w:Base) (n:RVec 4) {r:ℝ} (hr:0 < r) (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ a b,zaf F a b p=
      (r⁻¹*(zaa a F p ⬝ᵥ zaa b F p)) • n)
    (hv:zaa v F p≠ 0) (hw:zaa w F p≠ 0):
    0 < zbs F v w p
      (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p):=by
  rw [zUq hU hF hp n hn hD hB]
  exact (zMV p v w n hr hn hv hw (hB v v) (hB v w)).2
end SR.RM
end
section
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
public def zaO (F:RField 4) (z:ℝ) (p:Base):zbI:=
  ![zaa dx F p,zaa dy F p,zaa dy (zaa dy F) p,
    zaa dx (zaa dy F) p,z • zaa dx (zaa dx F) p]
lemma zOb (X Y W n:Vec)
    (hX:X ⬝ᵥ n=0) (hY:Y ⬝ᵥ n=0):
    zaQ X Y W ⬝ᵥ n=W ⬝ᵥ n:=by
  simp only [zaQ,sub_dotProduct,smul_dotProduct,hX,hY,
    smul_eq_mul,mul_zero,sub_zero]
lemma ZNi {F:RField 4} {p:Base} (z:ℝ)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB:zaf F dy dy p≠ 0):
    zaO F z p∈ zcG:=by
  exact ⟨hD,hB⟩
lemma zD9 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (z:ℝ) (p:Base) (hJ:zaO F z p∈ zcG):
    ∃ d:zkn F p
      (zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p),
      d.n=zbt (zaO F z p)∧
      d.m=zgu (zaO F z p)∧
      zbE (zaO F z p)= ![d.S,d.D,d.N,z*d.L]:=by
  obtain ⟨d,hn,hm,hS,hD,hN,hL⟩:=zWy hF p hJ.1 hJ.2
  have hn':d.n=zbt (zaO F z p):=hn
  have hm':d.m=zgu (zaO F z p):=by
    simpa only [zgu,zaO,Matrix.cons_val_zero,
      Matrix.cons_val_one,hn'] using hm
  refine ⟨d,hn',hm',?_⟩
  have hdn:=zOb (zaa dx F p) (zaa dy F p)
    (zaa dx (zaa dy F) p) d.n d.tangent_n.1 d.tangent_n.2
  have hnm:=zOb (zaa dx F p) (zaa dy F p)
    (zaa dx (zaa dy F) p) d.m d.tangent_m.1 d.tangent_m.2
  have hlm:=zOb (zaa dx F p) (zaa dy F p)
    (zaa dx (zaa dx F) p) d.m d.tangent_m.1 d.tangent_m.2
  ext j
  fin_cases j
  · exact hS.symm
  · change zaa dx (zaa dy F) p ⬝ᵥ
      zbt (zaO F z p)=d.D
    rw [← hn',hD]
    exact hdn.symm
  · change zaa dx (zaa dy F) p ⬝ᵥ
      zgu (zaO F z p)=d.N
    rw [← hm',hN]
    exact hnm.symm
  · change (z • zaa dx (zaa dx F) p) ⬝ᵥ
      zgu (zaO F z p)=z*d.L
    rw [← hm',hL,smul_dotProduct]
    exact congrArg (fun a=>z*a) hlm.symm
end SR.za2
end
section
open scoped ContDiff
namespace SR.zbz
open zaR zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Family
public def zbc (U:Family A E) (ℓ:A→L[ℝ] ℝ) (z:ℝ) (p:A):E:=
  U.val p ((ℓ p / z:ℝ):Period)
lemma zlX (U:Family A E) (ℓ:A→L[ℝ] ℝ) (z:ℝ):
    ContDiff ℝ ∞ (U.zbc ℓ z):=
  U.smooth.comp (contDiff_id.prodMk (ℓ.contDiff.div_const z))
lemma zEb (U:Family A E) (ℓ:A→L[ℝ] ℝ) (z:ℝ) (p v:A):
    fderiv ℝ (U.zbc ℓ z) p v=
      (U.slow v).val p ((ℓ p / z:ℝ):Period) +
        (ℓ v / z) • U.angle.val p ((ℓ p / z:ℝ):Period):=by
  let T:A→L[ℝ] A × ℝ:=(ContinuousLinearMap.id ℝ A).prod (z⁻¹ • ℓ)
  have hT (p:A):T p=(p,ℓ p / z):=by
    simp [T,div_eq_mul_inv,mul_comm]
  have hEq:U.zbc ℓ z=
      (fun w:A × ℝ=>U.val w.1 (w.2:Period)) ∘ T:=by
    funext p
    simp only [Function.comp_apply,hT,zbc]
  rw [hEq,fderiv_comp p (U.smooth.differentiable (by simp) (T p)) T.differentiableAt]
  simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,hT]
  change fderiv ℝ (fun w:A × ℝ=>U.val w.1 (w.2:Period)) (p,ℓ p / z) (v,ℓ v / z)=_
  have hv:(v,ℓ v / z)=(v,0) + (ℓ v / z) • ((0:A),(1:ℝ)):=by
    simp
  rw [hv,map_add,map_smul]
  rfl
end Family
end SR.zbz
end
section
open Set
open scoped ContDiff Topology BigOperators
namespace SR.zbz.Family
open zaR WE
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma zSR (U:Family A E) {Q:Set A}
    (hQ:IsCompact Q) (m:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ j≤ m,∀ p∈ Q,∀ t:ℝ,
      ‖iteratedFDeriv ℝ j (fun y:A × ℝ=>U.val y.1 (y.2:Period)) (p,t)‖ ≤ C:=by
  let H:A × ℝ→ E:=fun y=>U.val y.1 (y.2:Period)
  obtain ⟨C,hC,hb⟩:=zjm uniqueDiffOn_univ
    (hQ.prod (isCompact_Icc:IsCompact (Icc (0:ℝ) 1))) (subset_univ _)
    U.smooth.contDiffOn m
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro j hj p hp t
  let a:ℝ:=AddCircle.equivIco 1 0 (t:Period)
  have ha:a∈ Ico (0:ℝ) 1:=by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (t:Period)).property
  have hca:(a:Period)=(t:Period):=AddCircle.coe_equivIco
  let c:ℝ:=t-a
  have hcz:(c:Period)=0:=by
    rw [show c=t-a from rfl,AddCircle.coe_sub,hca,sub_self]
  have he:(fun y:A × ℝ=>H (y+(0,c)))=H:=by
    funext y
    simp only [H,Prod.fst_add,Prod.snd_add,add_zero,AddCircle.coe_add,hcz]
  have hd:=congrArg (fun f:A × ℝ→ E=>iteratedFDeriv ℝ j f (p,a)) he
  rw [iteratedFDeriv_comp_add_right] at hd
  have hpoint:(p,a)+(0,c)=(p,t):=by
    ext
    · simp
    · dsimp [c]
      ring
  rw [hpoint] at hd
  change ‖iteratedFDeriv ℝ j H (p,t)‖ ≤ C
  rw [hd]
  simpa only [iteratedFDerivWithin_univ] using hb j hj (p,a) ⟨hp,ha.1,ha.2.le⟩
lemma ZoL (U:Family A E) {Q:Set A}
    (hQ:IsCompact Q) (ℓ:A→L[ℝ] ℝ) (m:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ z:ℝ,0 < z→ z≤ 1→ ∀ j≤ m,∀ p∈ Q,
      z^j*‖iteratedFDeriv ℝ j (U.zbc ℓ z) p‖ ≤ C:=by
  obtain ⟨D,hD,hb⟩:=U.zSR hQ m
  refine ⟨D*(1+‖ℓ‖)^m,by positivity,?_⟩
  intro z hz hz1 j hj p hp
  let T:A→L[ℝ] A × ℝ:=(ContinuousLinearMap.id ℝ A).prod (z⁻¹ • ℓ)
  have hT:T p=(p,ℓ p/z):=by simp [T,div_eq_mul_inv,mul_comm]
  have hTnorm:‖T‖ ≤ (1+‖ℓ‖)/z:=by
    calc
      ‖T‖ =max ‖ContinuousLinearMap.id ℝ A‖ ‖z⁻¹ • ℓ‖ :=by
        simp only [T,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
      _≤ 1+‖z⁻¹ • ℓ‖ :=max_le
        (ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg (z⁻¹ • ℓ)]))
        (by linarith)
      _=1+‖ℓ‖/z:=by
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hz]
        ring
      _≤ (1+‖ℓ‖)/z:=by
        apply (le_div_iff₀ hz).mpr
        field_simp
        linarith
  have he:U.zbc ℓ z=(fun y:A × ℝ=>U.val y.1 (y.2:Period)) ∘ T:=by
    funext x
    simp [zbc,T,div_eq_mul_inv,mul_comm]
  rw [he,T.iteratedFDeriv_comp_right U.smooth p (by first | simp | exact WithTop.coe_le_coe.mpr le_top)]
  have hn:=(iteratedFDeriv ℝ j
    (fun y:A × ℝ=>U.val y.1 (y.2:Period)) (T p)).norm_compContinuousLinearMap_le
      (fun _:Fin j=>T)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hn
  calc
    z^j*‖(iteratedFDeriv ℝ j (fun y:A × ℝ=>U.val y.1 (y.2:Period)) (T p)).compContinuousLinearMap
        (fun _=>T)‖ ≤ z^j*(D*‖T‖^j):=by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le _)
      exact hn.trans (mul_le_mul_of_nonneg_right (by simpa only [hT] using hb j hj p hp (ℓ p/z))
        (pow_nonneg (norm_nonneg T) _))
    _≤ z^j*(D*((1+‖ℓ‖)/z)^j):=by
      gcongr
    _=D*(1+‖ℓ‖)^j:=by
      rw [div_pow]
      calc
        z^j*(D*((1+‖ℓ‖)^j/z^j))=D*(1+‖ℓ‖)^j*(z^j/z^j):=by ring
        _=D*(1+‖ℓ‖)^j:=by rw [div_self (pow_ne_zero j (ne_of_gt hz)),mul_one]
    _≤ D*(1+‖ℓ‖)^m:=mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg ℓ]) hj) hD
end SR.zbz.Family
namespace SR.zbm
open zaR WE
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O:TopologicalSpace.Opens A}
lemma Xd7 {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family O E) {K Q:Set A} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzU: ∀ i p,p∈ O→ p ∉ K→ (U i).val p=0)
    (hQ:IsCompact Q) (ℓ:A→L[ℝ] ℝ) (L:ℕ):
    ∃ C:ℕ→ ℝ,(∀ m,0≤ C m)∧
      ∀ z:ℝ,0 < z→ z≤ 1→
        ContDiff ℝ ∞ (zbp F U ℓ L z)∧
        ∀ m p,p∈ Q→ z^m*‖iteratedFDeriv ℝ m (zbp F U ℓ L z) p‖ ≤ C m:=by
  let hcoeff (i:ℕ):=(U i).global hK hKO (hzU i)
  choose D hD hb using fun m i:ℕ=>
    (hcoeff i).ZoL hQ ℓ m
  choose B hB hFbound using fun m=>zjm uniqueDiffOn_univ
    hQ (subset_univ _) hF.contDiffOn m
  refine ⟨fun m=>B m+∑ i∈ Finset.range L,D m i,
    (fun m=>add_nonneg (zero_le_one.trans (hB m)) (Finset.sum_nonneg (fun i _=>hD m i))),?_⟩
  intro z hz hz1
  have hs:=zoT hF U hK hKO hzU ℓ L z
  refine ⟨hs,?_⟩
  intro m p hp
  have hfast (i:ℕ):(hcoeff i).zbc ℓ z=(U i).zbc ℓ z:=by
    funext x
    rfl
  have hsU (i:ℕ):ContDiff ℝ ∞ ((U i).zbc ℓ z):=by
    rw [← hfast i]
    exact (hcoeff i).zlX ℓ z
  have hsTerm (i:ℕ):
      ContDiff ℝ ∞ (fun x:A=>z^(i+1) • (U i).zbc ℓ z x):=
    contDiff_const.smul (hsU i)
  have hsSum:ContDiff ℝ ∞
      (fun x:A=> ∑ i∈ Finset.range L,z^(i+1) • (U i).zbc ℓ z x):=
    ContDiff.sum (fun i _=>hsTerm i)
  have hterm (i:ℕ):z^m*‖iteratedFDeriv ℝ m
      (fun x=>z^(i+1) • (U i).zbc ℓ z x) p‖ ≤ D m i:=by
    rw [iteratedFDeriv_const_smul_apply'
      ((hsU i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.le _)]
    have hbi:=hb m i z hz hz1 m le_rfl p hp
    rw [hfast i] at hbi
    calc
      z^m*(z^(i+1)*‖iteratedFDeriv ℝ m ((U i).zbc ℓ z) p‖)=
          z^(i+1)*(z^m*‖iteratedFDeriv ℝ m ((U i).zbc ℓ z) p‖):=by ring
      _≤ 1*D m i:=mul_le_mul
        (pow_le_one₀ hz.le hz1) hbi
        (mul_nonneg (pow_nonneg hz.le _) (norm_nonneg _)) zero_le_one
      _=D m i:=one_mul _
  change z^m*‖iteratedFDeriv ℝ m
    (F+(fun x=> ∑ i∈ Finset.range L,z^(i+1) • (U i).zbc ℓ z x)) p‖ ≤ _
  rw [iteratedFDeriv_add_apply
    (f:=F) (g:=fun x:A=> ∑ i∈ Finset.range L,z^(i+1) • (U i).zbc ℓ z x)
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (hsSum.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    iteratedFDeriv_fun_sum_apply
      (f:=fun i (x:A)=>z^(i+1) • (U i).zbc ℓ z x)
      (u:=Finset.range L) (fun i _=>
        ((hsTerm i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    z^m*‖iteratedFDeriv ℝ m F p+∑ i∈ Finset.range L,
        iteratedFDeriv ℝ m (fun x=>z^(i+1) • (U i).zbc ℓ z x) p‖
        ≤ z^m*(‖iteratedFDeriv ℝ m F p‖+∑ i∈ Finset.range L,
          ‖iteratedFDeriv ℝ m (fun x=>z^(i+1) • (U i).zbc ℓ z x) p‖):=by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le _)
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _=z^m*‖iteratedFDeriv ℝ m F p‖+∑ i∈ Finset.range L,
        z^m*‖iteratedFDeriv ℝ m (fun x=>z^(i+1) • (U i).zbc ℓ z x) p‖ :=by
      rw [mul_add,Finset.mul_sum]
    _≤ B m+∑ i∈ Finset.range L,D m i:=by
      apply add_le_add _ (Finset.sum_le_sum (fun i _=>hterm i))
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hz.le hz1) (norm_nonneg _)).trans
        (by simpa only [one_mul,iteratedFDerivWithin_univ] using hFbound m m le_rfl p hp)
end SR.zbm
end
section
open scoped ContDiff BigOperators
namespace SR.zbz
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zbp (F:A→ E) (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ) (p:A):E:=
  F p + ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z p
lemma zK5 {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiff ℝ ∞ (zbp F U ℓ L z):=
  hF.add (ContDiff.sum fun i _=>contDiff_const.smul ((U i).zlX ℓ z))
lemma zK4 {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) (p v:A):
    fderiv ℝ (zbp F U ℓ L z) p v=fderiv ℝ F p v +
      ∑ i∈ Finset.range L,z ^ (i + 1) •
        (((U i).slow v).val p ((ℓ p / z:ℝ):Period) +
          (ℓ v / z) • (U i).angle.val p ((ℓ p / z:ℝ):Period)):=by
  have hd (i:ℕ):DifferentiableAt ℝ ((U i).zbc ℓ z) p:=
    ((U i).zlX ℓ z).differentiable (by simp) p
  have hterm (i:ℕ):DifferentiableAt ℝ
      (fun q=>z ^ (i + 1) • (U i).zbc ℓ z q) p:=(hd i).const_smul _
  have hsum:DifferentiableAt ℝ
      (fun q=> ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z q) p:=
    DifferentiableAt.fun_sum (fun i _=>hterm i)
  unfold zbp
  rw [fderiv_fun_add (hF.differentiable (by simp) p) hsum]
  rw [fderiv_fun_sum (fun i _=>hterm i)]
  simp only [add_apply,sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [fderiv_fun_const_smul (hd i),smul_apply,
    Family.zEb]
end SR.zbz
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.zbz
open zaR WE
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zcl (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ) (p:A):E:=
  ∑ i∈ Finset.range L,z^i • (U i).zbc ℓ z p
lemma zAN (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ):ContDiff ℝ ∞ (zcl U ℓ L z):=
  ContDiff.sum fun i _=>contDiff_const.smul ((U i).zlX ℓ z)
lemma zNk (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ) (p v:A):
    fderiv ℝ (zcl U ℓ L z) p v=
      zcl (fun i=>(U i).slow v) ℓ L z p +
        (ℓ v/z) • zcl (fun i=>(U i).angle) ℓ L z p:=by
  have hd (i:ℕ):=((U i).zlX ℓ z).differentiable (by simp) p
  change (fderiv ℝ (fun q:A=> ∑ i∈ Finset.range L,
    z^i • (U i).zbc ℓ z q) p) v=_
  rw [fderiv_fun_sum (A:=fun i (q:A)=>z^i • (U i).zbc ℓ z q)
    (u:=Finset.range L) (fun i _=>(hd i).const_smul (z^i))]
  have hterm (i:ℕ):
      fderiv ℝ (fun q:A=>z^i • (U i).zbc ℓ z q) p v=
        z^i • (((U i).slow v).zbc ℓ z p+
          (ℓ v/z) • (U i).angle.zbc ℓ z p):=by
    rw [fderiv_fun_const_smul (f:=(U i).zbc ℓ z) (hd i) (z^i),
      smul_apply,Family.zEb]
    simp only [Family.zbc]
  simp only [sum_apply,hterm,smul_add,Finset.sum_add_distrib]
  congr 1
  rw [zcl,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change z^i • ((ℓ v/z) • (U i).angle.zbc ℓ z p)=
    (ℓ v/z) • (z^i • (U i).angle.zbc ℓ z p)
  exact smul_comm _ _ _
lemma Zxz (F:A→ E) (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    zbp F U ℓ L z=fun p=>F p+z • zcl U ℓ L z p:=by
  funext p
  simp only [zbp,zcl,Finset.smul_sum,pow_succ,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]
public def zaM (F:A→ E) (v:A):A→ E:=fun p=>fderiv ℝ F p v
lemma ztV {F:A→ E} (hF:ContDiff ℝ ∞ F) (v:A):
    ContDiff ℝ ∞ (zaM F v):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
lemma zwv {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ)
    {z:ℝ} (hz:z≠ 0) (v:A):
    zaM (zbp F U ℓ L z) v=fun p=>
      zaM F v p + z • zcl (fun i=>(U i).slow v) ℓ L z p +
        ℓ v • zcl (fun i=>(U i).angle) ℓ L z p:=by
  funext p
  have hS:=(zAN U ℓ L z).differentiable (by simp) p
  have hderiv:fderiv ℝ (fun q:A=>F q+z • zcl U ℓ L z q) p=
      fderiv ℝ F p+z • fderiv ℝ (zcl U ℓ L z) p:=by
    rw [fderiv_fun_add (f:=F) (g:=fun q:A=>z • zcl U ℓ L z q)
      (hF.differentiable (by simp) p) (hS.const_smul z),
      fderiv_fun_const_smul (f:=zcl U ℓ L z) hS z]
  rw [zaM,Zxz,hderiv]
  simp only [add_apply,smul_apply,zNk,smul_add,smul_smul]
  rw [show z*(ℓ v/z)=ℓ v by field_simp]
  simp only [zaM,add_assoc]
lemma zVR (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {v:A} (hv:ℓ v=0):
    zaM (zcl U ℓ L z) v=
      zcl (fun i=>(U i).slow v) ℓ L z:=by
  funext p
  simp only [zaM,zNk,hv,zero_div,zero_smul,add_zero]
private lemma Zcf (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) {z:ℝ} (hz:z≠ 0) (v p:A):
    z • zaM (zcl U ℓ L z) v p=
      z • zcl (fun i=>(U i).slow v) ℓ L z p +
        ℓ v • zcl (fun i=>(U i).angle) ℓ L z p:=by
  simp only [zaM,zNk,smul_add,smul_smul]
  rw [show z*(ℓ v/z)=ℓ v by field_simp]
private lemma zVL {F G:A→ E}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (v:A):
    zaM (fun p=>F p+G p) v=
      fun p=>zaM F v p+zaM G v p:=by
  funext p
  simp only [zaM,fderiv_fun_add
    (hF.differentiable (by simp) p) (hG.differentiable (by simp) p),add_apply]
private lemma zVM {F:A→ E}
    (hF:ContDiff ℝ ∞ F) (c:ℝ) (v:A):
    zaM (fun p=>c • F p) v=
      fun p=>c • zaM F v p:=by
  funext p
  simp only [zaM,fderiv_fun_const_smul
    (hF.differentiable (by simp) p),smul_apply]
private lemma zVN {F G H:A→ E}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (c d:ℝ) (v:A):
    zaM (fun p=>F p+c • G p+d • H p) v=
      fun p=>zaM F v p+c • zaM G v p+
        d • zaM H v p:=by
  have hc:ContDiff ℝ ∞ (fun p:A=>c • G p):=contDiff_const.smul hG
  have hd:ContDiff ℝ ∞ (fun p:A=>d • H p):=contDiff_const.smul hH
  rw [zVL (F:=fun p:A=>F p+c • G p)
    (G:=fun p:A=>d • H p) (hF.add hc) hd,
    zVL (F:=F) (G:=fun p:A=>c • G p) hF hc,
    zVM hG c v,zVM hH d v]
lemma zEf {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ)
    {z:ℝ} (hz:z≠ 0) (v:A) {w:A} (hw:ℓ w=0):
    zaM (zaM (zbp F U ℓ L z) v) w=fun p=>
      zaM (zaM F v) w p +
        z • zcl (fun i=>((U i).slow v).slow w) ℓ L z p +
        ℓ v • zcl (fun i=>(U i).angle.slow w) ℓ L z p:=by
  rw [zwv hF U ℓ L hz v,
    zVN (ztV hF v)
      (zAN (fun i=>(U i).slow v) ℓ L z)
      (zAN (fun i=>(U i).angle) ℓ L z) z (ℓ v) w,
    zVR _ ℓ L z hw,
    zVR _ ℓ L z hw]
lemma zWQ {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ)
    {z:ℝ} (hz:z≠ 0) {v:A} (hv:ℓ v=1) (p:A):
    z • zaM (zaM (zbp F U ℓ L z) v) v p=
      z • (zaM (zaM F v) v p +
        z • zcl (fun i=>((U i).slow v).slow v) ℓ L z p +
        zcl (fun i=>((U i).slow v).angle) ℓ L z p +
        zcl (fun i=>(U i).angle.slow v) ℓ L z p) +
        zcl (fun i=>(U i).angle.angle) ℓ L z p:=by
  rw [zwv hF U ℓ L hz v,
    zVN (ztV hF v)
      (zAN (fun i=>(U i).slow v) ℓ L z)
      (zAN (fun i=>(U i).angle) ℓ L z) z (ℓ v) v]
  simp only [hv,one_smul,smul_add]
  rw [Zcf _ ℓ L hz v p,
    Zcf _ ℓ L hz v p,hv,one_smul]
  module
lemma Zce (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (n:ℕ) (z:ℝ) (p:A):
    zcl U ℓ (n+1) z p=
      (U 0).zbc ℓ z p+z • zcl (fun i=>U (i+1)) ℓ n z p:=by
  rw [zcl,Finset.sum_range_succ']
  simp only [pow_zero,one_smul,zcl,Finset.smul_sum,pow_succ,smul_smul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]
lemma ztA (U:ℕ→ Family A E) {Q:Set A}
    (hQ:IsCompact Q) (ℓ:A→L[ℝ] ℝ) (L:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ z:ℝ,0≤ z→ z≤ 1→ ∀ p∈ Q,
      ‖zcl U ℓ L z p‖ ≤ C:=by
  choose D hD hb using fun i=>(U i).zSR hQ 0
  refine ⟨∑ i∈ Finset.range L,D i,
    Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro z hz hz1 p hp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=> ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
  have hi:‖(U i).zbc ℓ z p‖ ≤ D i:=by
    simpa only [norm_iteratedFDeriv_zero,Family.zbc] using hb i 0 le_rfl p hp (ℓ p/z)
  exact (mul_le_mul_of_nonneg_left hi (pow_nonneg hz _)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_one₀ hz hz1) (hD i)).trans_eq (one_mul _))
lemma zS0 (U:ℕ→ Family A E) {Q:Set A}
    (hQ:IsCompact Q) (ℓ:A→L[ℝ] ℝ) (n:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ z:ℝ,0≤ z→ z≤ 1→ ∀ p∈ Q,
      ‖zcl U ℓ (n+1) z p-(U 0).zbc ℓ z p‖ ≤ C*z:=by
  obtain ⟨C,hC,hb⟩:=ztA (fun i=>U (i+1)) hQ ℓ n
  refine ⟨C,hC,?_⟩
  intro z hz hz1 p hp
  rw [Zce,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hb z hz hz1 p hp) hz
private lemma ZoI {F:A→ E} (hF:ContDiff ℝ ∞ F)
    {Q:Set A} (hQ:IsCompact Q):
    ∃ C:ℝ,0≤ C∧ ∀ p∈ Q,‖F p‖ ≤ C:=by
  obtain ⟨C,hC,hb⟩:=zjm uniqueDiffOn_univ hQ
    (subset_univ _) hF.contDiffOn 0
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro p hp
  simpa only [iteratedFDerivWithin_univ,norm_iteratedFDeriv_zero] using hb 0 le_rfl p hp
private lemma zTb (U V:ℕ→ Family A E)
    {Q:Set A} (hQ:IsCompact Q) (ℓ:A→L[ℝ] ℝ) (n:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ z:ℝ,0≤ z→ z≤ 1→ ∀ p∈ Q,
      ‖z • zcl U ℓ (n+1) z p +
        (zcl V ℓ (n+1) z p-(V 0).zbc ℓ z p)‖ ≤ C*z:=by
  obtain ⟨C,hC,hb⟩:=ztA U hQ ℓ (n+1)
  obtain ⟨D,hD,hd⟩:=zS0 V hQ ℓ n
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro z hz hz1 p hp
  calc
    _≤ ‖z • zcl U ℓ (n+1) z p‖+
        ‖zcl V ℓ (n+1) z p-(V 0).zbc ℓ z p‖ :=norm_add_le _ _
    _≤ z*C+D*z:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb z hz hz1 p hp) hz)
        (hd z hz hz1 p hp)
    _=(C+D)*z:=by ring
lemma ZoO {F:A→ E}
    (hF:ContDiff ℝ ∞ F) (U:ℕ→ Family A E) {Q:Set A}
    (hQ:IsCompact Q) (ℓ:A→L[ℝ] ℝ) (L:ℕ)
    {dy:A} (hy:ℓ dy=0):
    ∃ C:ℝ,0≤ C∧ ∀ z:ℝ,0 < z→ z≤ 1→ ∀ p∈ Q,
      ‖zaM (zbp F U ℓ L z) dy p-zaM F dy p‖ ≤ C*z∧
      ‖zaM (zaM (zbp F U ℓ L z) dy) dy p-
        zaM (zaM F dy) dy p‖ ≤ C*z:=by
  obtain ⟨C,hC,hc⟩:=ztA (fun i=>(U i).slow dy) hQ ℓ L
  obtain ⟨D,hD,hd⟩:=ztA (fun i=>((U i).slow dy).slow dy) hQ ℓ L
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro z hz hz1 p hp
  constructor
  · rw [zwv hF U ℓ L (ne_of_gt hz) dy]
    simp only [hy,zero_smul,
      add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    calc
      _≤ z*C:=mul_le_mul_of_nonneg_left (hc z hz.le hz1 p hp) hz.le
      _≤ (C+D)*z:=by nlinarith
  · rw [zEf hF U ℓ L (ne_of_gt hz) dy hy]
    simp only [
      hy,zero_smul,add_zero,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hz]
    calc
      _≤ z*D:=mul_le_mul_of_nonneg_left (hd z hz.le hz1 p hp) hz.le
      _≤ (C+D)*z:=by nlinarith
lemma ZoM {F:A→ E}
    (hF:ContDiff ℝ ∞ F) (U:ℕ→ Family A E) {Q:Set A}
    (hQ:IsCompact Q) (ℓ:A→L[ℝ] ℝ) (n:ℕ)
    {dx dy:A} (hx:ℓ dx=1) (hy:ℓ dy=0):
    ∃ C:ℝ,0≤ C∧ ∀ z:ℝ,0 < z→ z≤ 1→ ∀ p∈ Q,
      ‖zaM (zbp F U ℓ (n+1) z) dx p-
        (zaM F dx p+(U 0).angle.zbc ℓ z p)‖ ≤ C*z∧
      ‖zaM (zaM (zbp F U ℓ (n+1) z) dx) dy p-
        (zaM (zaM F dx) dy p+
          ((U 0).angle.slow dy).zbc ℓ z p)‖ ≤ C*z:=by
  obtain ⟨C,hC,hc⟩:=zTb
    (fun i=>(U i).slow dx) (fun i=>(U i).angle) hQ ℓ n
  obtain ⟨D,hD,hd⟩:=zTb
    (fun i=>((U i).slow dx).slow dy) (fun i=>(U i).angle.slow dy) hQ ℓ n
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro z hz hz1 p hp
  constructor
  · have he:zaM (zbp F U ℓ (n+1) z) dx p-
        (zaM F dx p+(U 0).angle.zbc ℓ z p)=
        z • zcl (fun i=>(U i).slow dx) ℓ (n+1) z p+
          (zcl (fun i=>(U i).angle) ℓ (n+1) z p-
            (U 0).angle.zbc ℓ z p):=by
      rw [zwv hF U ℓ (n+1) (ne_of_gt hz) dx]
      simp only [hx,one_smul]
      abel
    rw [he]
    exact (hc z hz.le hz1 p hp).trans (by nlinarith)
  · have he:zaM (zaM (zbp F U ℓ (n+1) z) dx) dy p-
        (zaM (zaM F dx) dy p+
          ((U 0).angle.slow dy).zbc ℓ z p)=
        z • zcl (fun i=>((U i).slow dx).slow dy) ℓ (n+1) z p+
          (zcl (fun i=>(U i).angle.slow dy) ℓ (n+1) z p-
            ((U 0).angle.slow dy).zbc ℓ z p):=by
      rw [zEf hF U ℓ (n+1) (ne_of_gt hz) dx hy]
      simp only [hx,one_smul]
      abel
    rw [he]
    exact (hd z hz.le hz1 p hp).trans (by nlinarith)
lemma ZoN {F:A→ E}
    (hF:ContDiff ℝ ∞ F) (U:ℕ→ Family A E) {Q:Set A}
    (hQ:IsCompact Q) (ℓ:A→L[ℝ] ℝ) (n:ℕ)
    {dx:A} (hx:ℓ dx=1):
    ∃ C:ℝ,0≤ C∧ ∀ z:ℝ,0 < z→ z≤ 1→ ∀ p∈ Q,
      ‖z • zaM (zaM (zbp F U ℓ (n+1) z) dx) dx p-
        (U 0).angle.angle.zbc ℓ z p‖ ≤ C*z:=by
  obtain ⟨B,hB,hb⟩:=ZoI
    (ztV (ztV hF dx) dx) hQ
  obtain ⟨C,hC,hc⟩:=ztA
    (fun i=>((U i).slow dx).slow dx) hQ ℓ (n+1)
  obtain ⟨D,hD,hd⟩:=ztA
    (fun i=>((U i).slow dx).angle) hQ ℓ (n+1)
  obtain ⟨E,hE,he⟩:=ztA
    (fun i=>(U i).angle.slow dx) hQ ℓ (n+1)
  obtain ⟨T,hT,ht⟩:=zS0
    (fun i=>(U i).angle.angle) hQ ℓ n
  refine ⟨B+C+D+E+T,by positivity,?_⟩
  intro z hz hz1 p hp
  have hscaled:‖z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p‖ ≤ C:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (hc z hz.le hz1 p hp) hz.le).trans
      ((mul_le_mul_of_nonneg_right hz1 hC).trans_eq (one_mul _))
  have hinside:‖zaM (zaM F dx) dx p+
      z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
      zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
      zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p‖ ≤ B+C+D+E:=by
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hb p hp) hscaled)) (hd z hz.le hz1 p hp)))
      (he z hz.le hz1 p hp))
  have heq:z • zaM (zaM (zbp F U ℓ (n+1) z) dx) dx p-
      (U 0).angle.angle.zbc ℓ z p=
      z • (zaM (zaM F dx) dx p+
        z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
        zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
        zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p)+
      (zcl (fun i=>(U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.zbc ℓ z p):=by
    rw [zWQ hF U ℓ (n+1) (ne_of_gt hz) hx]
    abel
  rw [heq]
  calc
    _≤ ‖z • (zaM (zaM F dx) dx p+
        z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
        zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
        zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p)‖+
      ‖zcl (fun i=>(U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.zbc ℓ z p‖ :=norm_add_le _ _
    _≤ z*(B+C+D+E)+T*z:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hinside hz.le) (ht z hz.le hz1 p hp)
    _=(B+C+D+E+T)*z:=by ring
end SR.zbz
end
section
open scoped BigOperators
namespace SR.zbz
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zkj (n:ℕ) (a:ℕ→ E) (z:ℝ):E:=
  ∑ i∈ Finset.range (n + 1),z ^ i • a i
public def zio (n:ℕ) (a b:ℕ→ E):Polynomial ℝ:=
  ∑ i∈ Finset.range (n + 1),∑ j∈ Finset.range (n + 1),
    Polynomial.monomial (i + j) (inner ℝ (a i) (b j))
lemma ZE8 (n:ℕ) (a b:ℕ→ E) (z:ℝ):
    (zio n a b).eval z=
      inner ℝ (zkj n a z) (zkj n b z):=by
  simp only [zio,Polynomial.eval_finsetSum,Polynomial.eval_monomial,
    zkj,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring
lemma zuw {n r:ℕ} (hr:r≤ n) (a b:ℕ→ E):
    (zio n a b).coeff r=
      ∑ i∈ Finset.range (r + 1),inner ℝ (a i) (b (r - i)):=by
  simp only [zio,Polynomial.finsetSum_coeff]
  have hrow (i:ℕ):
      (∑ j∈ Finset.range (n + 1),(Polynomial.monomial (i + j) (inner ℝ (a i) (b j))).coeff r)=
        if i≤ r then inner ℝ (a i) (b (r - i)) else 0:=by
    by_cases hi:i≤ r
    · rw [if_pos hi]
      have hc:(Polynomial.monomial (i + (r - i))
          (inner ℝ (a i) (b (r - i)))).coeff r=inner ℝ (a i) (b (r - i)):=by
        simp [Nat.add_sub_of_le hi]
      rw [← hc]
      apply Finset.sum_eq_single (r - i)
      · intro j hj hne
        rw [Polynomial.coeff_monomial]
        split_ifs with he
        · omega
        · rfl
      · intro hn
        exfalso
        apply hn
        exact Finset.mem_range.mpr (by omega)
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Polynomial.coeff_monomial]
      split_ifs with he
      · omega
      · rfl
  simp_rw [hrow]
  have hsub:Finset.range (r + 1) ⊆ Finset.range (n + 1):=Finset.range_mono (by omega)
  calc
    _= ∑ i∈ Finset.range (r + 1),
        if i≤ r then inner ℝ (a i) (b (r - i)) else 0:=by
      symm
      apply Finset.sum_subset hsub
      intro i hin hir
      exact if_neg (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hir)
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
lemma zsn {n r:ℕ} (hr:r≤ n) (hpos:0 < r)
    (a b:ℕ→ E):
    (zio n a b).coeff r=inner ℝ (a 0) (b r) + inner ℝ (a r) (b 0) +
      ∑ i∈ Finset.Ico 1 r,inner ℝ (a i) (b (r - i)):=by
  rw [zuw hr,Finset.sum_range_succ,
    ← Finset.sum_range_add_sum_Ico (fun i=>inner ℝ (a i) (b (r - i))) hpos]
  simp only [Finset.sum_range_one,Nat.sub_zero,Nat.sub_self]
  ring
lemma ZE7 (n:ℕ) (a b:ℕ→ E):
    (zio n a b).natDegree≤ 2 * n:=by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  simp only [zio,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_range] at hi hj
  rw [Polynomial.coeff_monomial]
  exact if_neg (by omega)
lemma zso (n k:ℕ) (hk:k≤ 2 * n + 1)
    (a b:ℕ→ E) (z:ℝ):
    inner ℝ (zkj n a z) (zkj n b z)=
      (∑ i∈ Finset.range k,(zio n a b).coeff i * z ^ i) +
      ∑ i∈ Finset.Ico k (2 * n + 1),(zio n a b).coeff i * z ^ i:=by
  rw [← ZE8]
  conv_lhs=>rw [(zio n a b).as_sum_range' (2 * n + 1)
    (by have h:=ZE7 n a b; omega)]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  exact (Finset.sum_range_add_sum_Ico _ hk).symm
end SR.zbz
end
section
open scoped BigOperators
namespace SR.zbz
variable {E:Type*} [AddCommGroup E] [Module ℝ E]
lemma zxJ (z:ℝ) (a b:ℕ→ E) (n:ℕ):
    (∑ i∈ Finset.range (n + 1),(z ^ (i + 1) • a i + z ^ i • b i))=
      b 0 + (∑ i∈ Finset.Ico 1 (n + 1),z ^ i • (a (i - 1) + b i)) +
        z ^ (n + 1) • a n:=by
  induction n with
  | zero=>simp [add_comm]
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,Finset.sum_Ico_succ_top (by omega:1≤ n + 1)]
    simp only [Nat.add_sub_cancel,smul_add]
    abel
lemma zpy (z:ℝ) (a:ℕ→ E) (n:ℕ):
    (∑ i∈ Finset.range (n + 1),z ^ i • a i)=
      a 0 + ∑ i∈ Finset.Ico 1 (n + 1),z ^ i • a i:=by
  rw [← Finset.sum_range_add_sum_Ico (fun i=>z ^ i • a i) (by omega:1≤ n + 1)]
  simp
lemma zyl (z:ℝ) (a:ℕ→ E) (n:ℕ):
    (∑ i∈ Finset.range (n + 2),z ^ i • a i)=
      a 0 + (∑ i∈ Finset.Ico 1 (n + 1),z ^ i • a i) + z ^ (n + 1) • a (n + 1):=by
  rw [Finset.sum_range_succ,zpy]
end SR.zbz
end
section
open scoped BigOperators
namespace SR.zbm
open zaR
open SR.zbz (zio zsn
  zuw zso zkj
  zyl zpy zxJ)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
public def zge (dx:A) (U:ℕ→ Family O E) (L i:ℕ):Family O E:=
  if i=0 then g.longitudinal else
  if i=L then (U (i - 1)).slow dx else zgd dx U i
public def zgz (U:ℕ→ Family O E) (i:ℕ):Family O E:=
  if i=0 then g.transverse else zeG dy U i
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma zHP (dx:A) (U:ℕ→ Family O E) (L:ℕ):
    g.zge dx U L 0=g.longitudinal:=by simp [zge]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma zHS (U:ℕ→ Family O E):g.zgz U 0=g.transverse:=by
  simp [zgz]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zyn (dx:A) (U:ℕ→ Family O E) {L i:ℕ}
    (hi:0 < i) (hL:i < L):g.zge dx U L i=zgd dx U i:=by
  simp only [zge,ne_of_gt hi,ne_of_lt hL,ite_false]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zyo (U:ℕ→ Family O E) {i:ℕ} (hi:0 < i):
    g.zgz U i=zeG dy U i:=by
  simp only [zgz,ne_of_gt hi,ite_false]
public def zQA (dx:A) (U:ℕ→ Family O E) (L:ℕ) (p:A) (t:Period):Polynomial ℝ:=
  zio L (fun i=>(g.zge dx U L i).val p t)
    (fun i=>(g.zge dx U L i).val p t)
public def zHQ (dx:A) (U:ℕ→ Family O E) (L:ℕ) (p:A) (t:Period):Polynomial ℝ:=
  zio L (fun i=>(g.zge dx U L i).val p t)
    (fun i=>(g.zgz U i).val p t)
public def zQF (U:ℕ→ Family O E) (L:ℕ) (p:A) (t:Period):Polynomial ℝ:=
  zio L (fun i=>(g.zgz U i).val p t)
    (fun i=>(g.zgz U i).val p t)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQB (dx:A) (U:ℕ→ Family O E) {L r:ℕ}
    (hr:0 < r) (hL:r < L) (p:A) (t:Period):
    (g.zQA dx U L p t).coeff r=(g.zfB dx U r).val p t:=by
  unfold zQA
  rw [zsn (Nat.le_of_lt hL) hr,
    g.zHP,g.zyn dx U hr hL]
  have hs:(∑ i∈ Finset.Ico 1 r,
      inner ℝ ((g.zge dx U L i).val p t) ((g.zge dx U L (r - i)).val p t))=
      (zjI dx U r).val p t:=by
    simp only [zjI,Family.sum_apply,Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
    rw [g.zyn dx U (by omega) (by omega),
      g.zyn dx U (by omega) (by omega)]
  rw [hs]
  simp only [zfB,Family.add_apply,Family.smul_apply,Family.inner_apply,smul_eq_mul]
  rw [real_inner_comm ((zgd dx U r).val p t) (g.longitudinal.val p t)]
  ring
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zHR (dx:A) (U:ℕ→ Family O E) {L r:ℕ}
    (hr:0 < r) (hL:r < L) (p:A) (t:Period):
    (g.zHQ dx U L p t).coeff r=(g.zfs dx U r).val p t:=by
  unfold zHQ
  rw [zsn (Nat.le_of_lt hL) hr,
    g.zHP,g.zyn dx U hr hL,g.zHS,g.zyo U hr]
  have hs:(∑ i∈ Finset.Ico 1 r,
      inner ℝ ((g.zge dx U L i).val p t) ((g.zgz U (r - i)).val p t))=
      (zkl dx dy U r).val p t:=by
    simp only [zkl,Family.sum_apply,Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
    rw [g.zyn dx U (by omega) (by omega),g.zyo U (by omega)]
  rw [hs]
  simp only [zfs,Family.add_apply,Family.inner_apply]
  rw [real_inner_comm ((zgd dx U r).val p t) (g.transverse.val p t)]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQG (U:ℕ→ Family O E) {L r:ℕ}
    (hr:0 < r) (hL:r≤ L) (p:A) (t:Period):
    (g.zQF U L p t).coeff r=(g.zdT U r).val p t:=by
  unfold zQF
  rw [zsn hL hr,g.zHS,g.zyo U hr]
  have hs:(∑ i∈ Finset.Ico 1 r,
      inner ℝ ((g.zgz U i).val p t) ((g.zgz U (r - i)).val p t))=
      (zhW dy U r).val p t:=by
    simp only [zhW,Family.sum_apply,Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
    rw [g.zyo U (by omega),g.zyo U (by omega)]
  rw [hs]
  simp only [zdT,Family.add_apply,Family.smul_apply,Family.inner_apply,smul_eq_mul]
  rw [real_inner_comm ((zeG dy U r).val p t) (g.transverse.val p t)]
  ring
end Geometry
end SR.zbm
end
section
open scoped BigOperators ContDiff
namespace SR.zbm
open zaR
open SR.zbz (zio zsn
  zuw zso zkj
  zyl zpy zxJ)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZYc (dx:A) (U:ℕ→ Family O E) (n:ℕ) (p:A) (t:Period) (z:ℝ):
    zkj (n + 1) (fun i=>(g.zge dx U (n + 1) i).val p t) z=
      g.longitudinal.val p t +
        (∑ i∈ Finset.Ico 1 (n + 1),z ^ i • (zgd dx U i).val p t) +
          z ^ (n + 1) • ((U n).slow dx).val p t:=by
  rw [zkj,zyl,g.zHP]
  have he:(∑ i∈ Finset.Ico 1 (n + 1),z ^ i • (g.zge dx U (n + 1) i).val p t)=
      ∑ i∈ Finset.Ico 1 (n + 1),z ^ i • (zgd dx U i).val p t:=by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hil⟩:=Finset.mem_Ico.mp hi
    rw [g.zyn dx U (by omega) hil]
  rw [he]
  simp only [zge,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,
    ite_true,Nat.add_sub_cancel]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZYd (U:ℕ→ Family O E) (L:ℕ) (p:A) (t:Period) (z:ℝ):
    zkj L (fun i=>(g.zgz U i).val p t) z=
      g.transverse.val p t + ∑ i∈ Finset.range L,z ^ (i + 1) • ((U i).slow dy).val p t:=by
  rw [zkj,zpy,g.zHS]
  congr 1
  have he:=Finset.sum_Ico_add' (fun i=>z ^ i • (g.zgz U i).val p t) 0 L 1
  simp only [zero_add,Nat.Ico_zero_eq_range] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [g.zyo U (by omega)]
  simp only [zeG,Nat.add_sub_cancel]
omit [FiniteDimensional ℝ E] in
lemma ZxC {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (hinit:U 0=g.initial)
    (ℓ:A→L[ℝ] ℝ) (dx:A) (hℓ:ℓ dx=1)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p + average (g.V.val p))
    (n:ℕ) (z:ℝ) (hz:z≠ 0) {p:A} (hp:p∈ O):
    fderiv ℝ (zbp F U ℓ (n + 1) z) p dx=
      zkj (n + 1)
        (fun i=>(g.zge dx U (n + 1) i).val p ((ℓ p / z:ℝ):Period)) z:=by
  let t:Period:=((ℓ p / z:ℝ):Period)
  have hs:(∑ i∈ Finset.range (n + 1),z ^ (i + 1) •
      (((U i).slow dx).val p t + (ℓ dx / z) • (U i).angle.val p t))=
      ∑ i∈ Finset.range (n + 1),
        (z ^ (i + 1) • ((U i).slow dx).val p t + z ^ i • (U i).angle.val p t):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_add,smul_smul,hℓ]
    congr 1
    congr 1
    field_simp
    ring
  rw [zK4 hF U ℓ _ _ hp,hs,
    zxJ z (fun i=>((U i).slow dx).val p t)
      (fun i=>(U i).angle.val p t) n,g.ZYc]
  have hlead:fderiv ℝ F p dx + (U 0).angle.val p t=g.longitudinal.val p t:=by
    rw [hinit,g.zYF,hX p hp]
    simp only [Family.sub_apply,Family.zvp,longitudinal,
      Family.add_apply,Family.zjp _ _ hp]
    abel
  simp only [← add_assoc,hlead]
  rfl
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZxD {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (ℓ:A→L[ℝ] ℝ) (hℓ:ℓ dy=0)
    (hY: ∀ p∈ O,fderiv ℝ F p dy=g.Y p) (L:ℕ) (z:ℝ) {p:A} (hp:p∈ O):
    fderiv ℝ (zbp F U ℓ L z) p dy=
      zkj L
        (fun i=>(g.zgz U i).val p ((ℓ p / z:ℝ):Period)) z:=by
  rw [zK4 hF U ℓ _ _ hp,g.ZYd,hY p hp]
  simp only [hℓ,zero_div,zero_smul,add_zero,transverse,Family.zjp _ _ hp]
end Geometry
end SR.zbm
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zbm
open zaR
open zbz (zaM)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O:TopologicalSpace.Opens A}
public def zqf (U:ℕ→ Family O E)
    (hU: ∀ i,ContDiff ℝ ∞ (fun y:A × ℝ=>(U i).val y.1 (y.2:Period))):
    ℕ→ zbz.Family A E:=fun i=>⟨(U i).val,hU i⟩
lemma zzN (F:A→ E) (U:ℕ→ Family O E)
    (hU: ∀ i,ContDiff ℝ ∞ (fun y:A × ℝ=>(U i).val y.1 (y.2:Period)))
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    zbz.zbp F (zqf U hU) ℓ L z=
      zbp F U ℓ L z:=rfl
lemma zwG (W:zbz.Family A E) (U:Family O E)
    (hW:W.val=U.val) {p:A} (hp:p∈ O) (t:Period):
    W.angle.val p t=U.angle.val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [zbz.Family.ztp,Family.ztp U hp,hW]
namespace Geometry
variable [FiniteDimensional ℝ A] [CompleteSpace E]
  {dy:A} (g:Geometry (E:=E) O dy)
lemma zYI (W:zbz.Family A E)
    (hW:W.val=g.initial.val) {p:A} (hp:p∈ O) (t:Period):
    W.angle.val p t=g.V.val p t-average (g.V.val p):=by
  rw [zwG W g.initial hW hp,g.zYF]
  simp only [Family.sub_apply,Family.zvp]
lemma zEB {F:A→ E} (W:zbz.Family A E)
    (hW:W.val=g.initial.val) (dx:A)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p+average (g.V.val p))
    {p:A} (hp:p∈ O) (t:Period):
    zaM F dx p+W.angle.val p t=g.longitudinal.val p t:=by
  rw [g.zYI W hW hp]
  change fderiv ℝ F p dx+(g.V.val p t-average (g.V.val p))=_
  rw [hX p hp]
  simp only [longitudinal,Family.add_apply,Family.zjp _ _ hp]
  abel
lemma zYJ (W:zbz.Family A E)
    (hW:W.val=g.initial.val) {p:A} (hp:p∈ O) (t:Period):
    W.angle.angle.val p t=g.V.angle.val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  have hd:=zha.zzq
    W.angle.val W.angle.smooth p s
  change HasDerivAt (fun r:ℝ=>W.angle.val p (r:Period))
    (W.angle.angle.val p (s:Period)) s at hd
  have he:(fun r:ℝ=>W.angle.val p (r:Period))=
      fun r:ℝ=>g.V.val p (r:Period)-average (g.V.val p):=
    funext (fun r=>g.zYI W hW hp (r:Period))
  rw [he] at hd
  exact hd.unique ((g.V.zji hp s).sub_const _)
lemma zYK {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (W:zbz.Family A E) (hW:W.val=g.initial.val) (dx:A)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p+average (g.V.val p))
    {p:A} (hp:p∈ O) (s:ℝ):
    zaM (zaM F dx) dy p+
      (W.angle.slow dy).val p (s:Period)=
        (g.longitudinal.slow dy).val p (s:Period):=by
  have he:(fun q:A=>zaM F dx q+W.angle.val q (s:Period))=ᶠ[𝓝 p]
      fun q:A=>g.longitudinal.val q (s:Period):=by
    filter_upwards [O.isOpen.mem_nhds hp] with q hq
    exact g.zEB W hW dx hX hq _
  have hd:=congrArg (fun L:A→L[ℝ] E=>L dy) he.fderiv_eq
  have hs:ContDiff ℝ ∞ (fun q:A=>W.angle.val q (s:Period)):=
    W.angle.smooth.comp (contDiff_id.prodMk contDiff_const)
  rw [fderiv_fun_add (f:=zaM F dx)
    (g:=fun q:A=>W.angle.val q (s:Period))
    ((zbz.ztV hF dx).differentiable (by simp) p)
    (hs.differentiable (by simp) p)] at hd
  simp only [add_apply] at hd
  rw [zbz.Family.zmj,Family.zmj _ _ hp,
    ← zha.ziL W.angle.smooth,
    ← zeT.ziL O.isOpen g.longitudinal.smooth hp]
  exact hd
lemma Xea {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family O E)
    (hU: ∀ i,ContDiff ℝ ∞ (fun y:A × ℝ=>(U i).val y.1 (y.2:Period)))
    (hinit:U 0=g.initial) {Q:Set A} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (ℓ:A→L[ℝ] ℝ) (dx:A) (hx:ℓ dx=1) (hy:ℓ dy=0)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p+average (g.V.val p))
    (hY: ∀ p∈ O,fderiv ℝ F p dy=g.Y p) (n:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ z:ℝ,0 < z→ z≤ 1→ ∀ p∈ Q,
      let f:=zbp F U ℓ (n+1) z
      let t:Period:=((ℓ p/z:ℝ):Period)
      ‖zaM f dy p-g.Y p‖ ≤ C*z∧
      ‖zaM (zaM f dy) dy p-g.C p‖ ≤ C*z∧
      ‖zaM f dx p-g.longitudinal.val p t‖ ≤ C*z∧
      ‖zaM (zaM f dx) dy p-(g.longitudinal.slow dy).val p t‖ ≤ C*z∧
      ‖z • zaM (zaM f dx) dx p-g.V.angle.val p t‖ ≤ C*z:=by
  let W:=zqf U hU
  have hW:(W 0).val=g.initial.val:=by
    change (U 0).val=g.initial.val
    rw [hinit]
  obtain ⟨B,hB,hb⟩:=zbz.ZoO
    hF W hQ ℓ (n+1) hy
  obtain ⟨C,hC,hc⟩:=zbz.ZoM
    hF W hQ ℓ n hx hy
  obtain ⟨D,hD,hd⟩:=zbz.ZoN
    hF W hQ ℓ n hx
  refine ⟨B+C+D,by positivity,?_⟩
  intro z hz hz1 p hp
  dsimp only
  have hpO:=hQO hp
  have hb':=hb z hz hz1 p hp
  have hc':=hc z hz hz1 p hp
  have hd':=hd z hz hz1 p hp
  have hf:zbz.zbp F W ℓ (n+1) z=
      zbp F U ℓ (n+1) z:=zzN F U hU ℓ _ z
  rw [hf] at hb' hc' hd'
  have hY':zaM F dy p=g.Y p:=hY p hpO
  have hYY:zaM (zaM F dy) dy p=g.C p:=by
    have he:zaM F dy=ᶠ[𝓝 p] g.Y:=by
      filter_upwards [O.isOpen.mem_nhds hpO] with q hq
      exact hY q hq
    exact (congrArg (fun L:A→L[ℝ] E=>L dy) he.fderiv_eq).trans (g.derivativeY p hpO)
  rw [hY',hYY] at hb'
  have hX':=g.zEB (W 0) hW dx hX hpO ((ℓ p/z:ℝ):Period)
  have hXY:=g.zYK hF (W 0) hW dx hX hpO (ℓ p/z)
  have hXX:=g.zYJ (W 0) hW hpO ((ℓ p/z:ℝ):Period)
  simp only [zbz.Family.zbc,hX',hXY] at hc'
  simp only [zbz.Family.zbc,hXX] at hd'
  have hB':B*z≤ (B+C+D)*z:=by nlinarith
  have hC':C*z≤ (B+C+D)*z:=by nlinarith
  have hD':D*z≤ (B+C+D)*z:=by nlinarith
  exact ⟨hb'.1.trans hB',hb'.2.trans hB',hc'.1.trans hC',hc'.2.trans hC',hd'.trans hD'⟩
end Geometry
end SR.zbm
end
section
open Set
open scoped ContDiff Topology Matrix
namespace SR.VF
open NF RM zaR
variable {A:Type} [TopologicalSpace A]
lemma ZbK {K:Set A} (hK:IsCompact K)
    {X Y C:A→ Vec} (hX:Continuous X) (hY:Continuous Y) (hC:Continuous C)
    (V:A→ C(Period,Vec))
    (hVs:Continuous (fun p:A × ℝ=>V p.1 (p.2:Period)))
    (hD: ∀ p∈ K,gramDet (Y p) (C p)≠ 0)
    (hYV: ∀ p∈ K,∀ θ:Period,Y p ⬝ᵥ V p θ=0)
    (hCV: ∀ p∈ K,∀ θ:Period,C p ⬝ᵥ V p θ=0)
    (hV0: ∀ p∈ K,∀ θ:Period,V p θ≠ 0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ p∈ K,∀ t:ℝ,∀ H:zlJ,
      ‖H-![zg2 (X p) (Y p) (C p) (V p (t:Period)),Y p,C p]‖ < ε→
      gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  obtain ⟨ε,c,hε,hc,hh⟩:=Zo5
    (hK.prod (isCompact_Icc:IsCompact (Icc (0:ℝ) 1)))
    (hX.comp continuous_fst).continuousOn (hY.comp continuous_fst).continuousOn
    (hC.comp continuous_fst).continuousOn hVs.continuousOn
    (fun p hp=>hD p.1 hp.1) (fun p hp=>hYV p.1 hp.1 (p.2:Period))
    (fun p hp=>hCV p.1 hp.1 (p.2:Period))
    (fun p hp=>hV0 p.1 hp.1 (p.2:Period))
  refine ⟨ε,c,hε,hc,?_⟩
  intro p hp t H hH
  let a:ℝ:=AddCircle.equivIco 1 0 (t:Period)
  have ha:a∈ Ico (0:ℝ) 1:=by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (t:Period)).property
  have he:(a:Period)=(t:Period):=AddCircle.coe_equivIco
  apply hh (p,a) ⟨hp,ha.1,ha.2.le⟩ H
  simpa only [he,Function.comp_apply] using hH
lemma Xu9 {K:Set A} (hK:IsCompact K)
    {X Y C:A→ Vec} (hX:Continuous X) (hY:Continuous Y) (hC:Continuous C)
    (V:A→ C(Period,Vec))
    (hVs:Continuous (fun p:A × ℝ=>V p.1 (p.2:Period)))
    (hD: ∀ p∈ K,gramDet (Y p) (C p)≠ 0)
    (hYV: ∀ p∈ K,∀ θ:Period,Y p ⬝ᵥ V p θ=0)
    (hCV: ∀ p∈ K,∀ θ:Period,C p ⬝ᵥ V p θ=0)
    (hV0: ∀ p∈ K,∀ θ:Period,V p θ≠ 0)
    (D:ℝ) (hD0:0≤ D):
    ∃ η c:ℝ,0 < η∧0 < c∧ ∀ z:ℝ,0 < z→ z < η→
      ∀ p∈ K,∀ t:ℝ,∀ x y b:Vec,
      ‖x-zg2 (X p) (Y p) (C p) (V p (t:Period))‖ ≤ D*z→
      ‖y-Y p‖ ≤ D*z→ ‖b-C p‖ ≤ D*z→
      gramDet x y≠ 0∧c < ‖zaQ x y b‖ :=by
  obtain ⟨ε,c,hε,hc,hh⟩:=ZbK hK hX hY hC V hVs hD hYV hCV hV0
  refine ⟨ε/(D+1),c,div_pos hε (by linarith),hc,?_⟩
  intro z hz hzη p hp t x y b hx hy hb
  have hsmall:D*z < ε:=by
    have hh:=(lt_div_iff₀ (show 0 < D+1 by linarith)).mp hzη
    nlinarith
  apply hh p hp t ![x,y,b]
  apply lt_of_le_of_lt _ hsmall
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD0 hz.le)).mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hb
end SR.VF
end
section
open Set
open scoped ContDiff Topology Matrix
namespace SR.SV.Loop
open RM JP zaE zaR NF
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zSV {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ J∈ Q,∀ t:ℝ,∀ H:VF.zlJ,
      ‖H-![VF.zg2 (slot 1 J) (slot 2 J) (slot 6 J)
        (l.velocity (J,t)),slot 2 J,slot 6 J]‖ < ε→
      gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  let:CompactSpace Q:=isCompact_iff_compactSpace.mp hQ
  let X:Q→ NF.Vec:=fun J=>slot 1 J
  let Y:Q→ NF.Vec:=fun J=>slot 2 J
  let C:Q→ NF.Vec:=fun J=>slot 6 J
  let V:Q→ C(Period,NF.Vec):=fun J=>
    ⟨fun t=>sC (l.ziK J t),
      sC.continuous.comp (l.ziK J).continuous⟩
  have hX:Continuous X:=(zjG 1).continuous.comp continuous_subtype_val
  have hY:Continuous Y:=(zjG 2).continuous.comp continuous_subtype_val
  have hC:Continuous C:=(zjG 6).continuous.comp continuous_subtype_val
  have hV:Continuous (fun p:Q × ℝ=>V p.1 (p.2:Period)):=by
    have hi:Continuous (fun p:Q × ℝ=>((p.1:LowJet),p.2)):=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact sC.continuous.comp
      (l.zp6.continuousOn.comp_continuous hi
        (fun p=>⟨hQO p.1.property,mem_univ _⟩))
  have hVeq (J:Q) (t:ℝ):V J (t:Period)=l.velocity (J,t):=by
    change sC (l.ziK J (t:Period))=_
    rw [l.zrX (hQO J.property)]
    exact sC.apply_symm_apply _
  have hYV: ∀ J∈ (univ:Set Q),∀ t:Period,Y J ⬝ᵥ V J t=0:=by
    intro J _ t
    refine Quotient.inductionOn' t ?_
    intro t
    rw [hVeq]
    exact l.perpY J (hQO J.property) t
  have hCV: ∀ J∈ (univ:Set Q),∀ t:Period,C J ⬝ᵥ V J t=0:=by
    intro J _ t
    refine Quotient.inductionOn' t ?_
    intro t
    rw [hVeq]
    exact l.perpC J (hQO J.property) t
  have hV0: ∀ J∈ (univ:Set Q),∀ t:Period,V J t≠ 0:=by
    intro J _ t ht
    change sC (l.ziK J t)=0 at ht
    have he:l.ziK J t=0:=sC.injective
      (by simpa only [map_zero] using ht)
    have hh:=l.zzu (hQO J.property) t
    rw [he,inner_zero_left] at hh
    exact (ne_of_gt (l.q_pos (hQO J.property))) hh.symm
  obtain ⟨ε,c,hε,hc,hh⟩:=VF.ZbK
    (isCompact_univ:IsCompact (univ:Set Q)) hX hY hC V hV
    (fun J _=>l.gram_ne J (hQO J.property)) hYV hCV hV0
  refine ⟨ε,c,hε,hc,?_⟩
  intro J hJ t H hH
  apply hh ⟨J,hJ⟩ (mem_univ _) t H
  simpa only [X,Y,C,hVeq] using hH
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV
open RM JP zaE zaR
open zbm
lemma ZyY {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (i:Fin 2) (p:JP.Base):
    slot (![1,2] i) (lowJet G p)=fderiv ℝ G p (cvV i):=by
  funext a
  have he:=congrArg (fun L:JP.Base→L[ℝ] ℝ=>L (cvV i))
    (fderiv_apply (hG.differentiable (by simp) p) a)
  calc
    _=fderiv ℝ (fun q=>G q a) p (cvV i):=by fin_cases i <;> rfl
    _=_:=he
lemma zrY {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (i:Fin 2) (p:JP.Base):
    fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p (cvV i)=
      zaE.toEuclidean (slot (![1,2] i) (lowJet G p)):=by
  have hd:=(zaE.toEuclidean.hasFDerivAt.comp p
    (hG.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _=zaE.toEuclidean (fderiv ℝ G p (cvV i)):=
      congrArg (fun L:JP.Base→L[ℝ] Euclidean=>L (cvV i)) hd
    _=_:=congrArg zaE.toEuclidean (ZyY hG i p).symm
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
lemma ZC4 {J:LowJet} (hJ:J∈ O):
    inner ℝ (zaE.toEuclidean (tangent J)) (zaE.toEuclidean (tangent J)) + l.q J=
      inner ℝ (zaE.toEuclidean (slot 1 J)) (zaE.toEuclidean (slot 1 J)) + l.amplitude J ^ 2:=by
  have hp:=zgb (slot 2 J) (slot 6 J) (slot 1 J) (l.gram_ne J hJ)
  have ht:tangent J ⬝ᵥ normal J=0:=Zhk _ _ _ _ hp.1 hp.2
  have hx:slot 1 J=tangent J + normal J:=by dsimp [tangent]; abel
  simp only [zsa,q]
  conv_rhs=>rw [hx]
  simp only [add_dotProduct,dotProduct_add,ht,dotProduct_comm (normal J) (tangent J)]
  ring
include l in
lemma zZr {J:LowJet} (hJ:J∈ O):
    inner ℝ (zaE.toEuclidean (tangent J)) (zaE.toEuclidean (slot 2 J))=
      inner ℝ (zaE.toEuclidean (slot 1 J)) (zaE.toEuclidean (slot 2 J)):=by
  have hp:=zgb (slot 2 J) (slot 6 J) (slot 1 J) (l.gram_ne J hJ)
  simp only [zsa,tangent,sub_dotProduct]
  rw [dotProduct_comm (normal J) (slot 2 J),show slot 2 J ⬝ᵥ normal J=0 from hp.1,sub_zero]
variable {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O)
lemma zr4 {p:JP.Base} (hp:p∈ S):
    (l.geometry G hG hGO).V.val p=l.ziK (lowJet G p):=by
  apply ContinuousMap.ext
  intro t
  change (Family.ofLocal (fun q=>l.ziK (lowJet G q)) _).val p t=_
  exact Family.zj2 _ _ hp t
lemma zXV {p:JP.Base} (hp:p∈ S):
    average ((l.geometry G hG hGO).V.val p)=zaE.toEuclidean (normal (lowJet G p)):=by
  rw [l.zr4 hG hGO hp]
  exact l.Zvh (hGO hp)
lemma zEn {p:JP.Base} (hp:p∈ S):
    fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p (cvV 0)=
      (l.geometry G hG hGO).X₀ p + average ((l.geometry G hG hGO).V.val p):=by
  rw [zrY hG,l.zXV hG hGO hp]
  change zaE.toEuclidean (slot 1 (lowJet G p))=zaE.toEuclidean (tangent (lowJet G p)) + zaE.toEuclidean (normal (lowJet G p))
  rw [← map_add]
  congr 1
  dsimp [tangent]
  abel
lemma zXT (p:JP.Base):
    fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p (cvV 1)=(l.geometry G hG hGO).Y p:=
  zrY hG 1 p
lemma ZzO {p:JP.Base} (hp:p∈ S)
    (hz: ∀ t,l.velocity (lowJet G p,t)=normal (lowJet G p)):
    (l.geometry G hG hGO).initial.val p=0:=by
  apply Family.ZLS _ _ hp
  apply ContinuousMap.ext
  intro t
  rw [Family.sub_apply,Family.zvp,l.zXV hG hGO hp,
    l.zr4 hG hGO hp]
  refine Quotient.inductionOn' t ?_
  intro t
  rw [l.zrX (hGO hp),hz,sub_self]
  rfl
end Loop
end SR.SV
end
section
open scoped ContDiff
namespace SR.JP.Expression
public def zKi (e:Expression) (χ:LowJet→ ℝ):Expression:=
  e.mapCoeff (fun c z=>χ z.1 * c z)
lemma ZtS {e:Expression} {O:Set LowJet} (hO:IsOpen O)
    (he:e.zam O) {χ:LowJet→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hs:tsupport χ ⊆ O):(e.zKi χ).zam Set.univ:=by
  induction e with
  | coeff c=>
    have hc:=zfg.zT3 hO he hχ hs
    change ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>χ z.1 * c z) (Set.univ ×ˢ Set.univ)
    exact hc.contDiffOn
  | atom w a e ih=>exact ih he
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
lemma ZtR (e:Expression) (χ:LowJet→ ℝ) (G:Base→ Space) (z:Base × ℝ):
    (e.zKi χ).eval G z=χ (lowJet G z.1) * e.eval G z:=
  e.zKL G (fun x=>χ x.1) z
lemma zWv {e:Expression} {O Q:Set LowJet}
    (hO:IsOpen O) (he:e.zam O) (hQ:IsCompact Q) (hQO:Q ⊆ O):
    ∃ e':Expression,e'.zam Set.univ∧e'.order=e.order∧e'.loss=e.loss∧
      ∀ (G:Base→ Space) (z:Base × ℝ),lowJet G z.1∈ Q→ e'.eval G z=e.eval G z:=by
  obtain ⟨χ,hχ,_,_,hs,hχone⟩:=zax.zky hQ hO hQO
  refine ⟨e.zKi χ,ZtS hO he hχ hs,?_,?_,?_⟩
  · exact e.zsx _
  · exact e.zsl _
  · intro G z hz
    rw [ZtR,hχone _ hz,one_mul]
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP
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
lemma XGJ {O:Set LowJet} (hO:IsOpen O)
    {e:Expression} (he:e.zam O) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (z:Base × ℝ) (hQ:lowJet (G 0) z.1∈ O):
    HasDerivAt (fun s:ℝ=>(e.variations 1).eval (zeS G (G 3) s) z)
      ((e.variations 2).eval G z) 0:=by
  exact zDS hO hG (e.zmr hO he 1) 2 z hQ
end Expression
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
variable {n:ℕ}
public def eval (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space) (z:Base × ℝ):ℝ:=
  ∑ l,ε ^ (l.val + 1) * (P l).eval G z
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
lemma zHC (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {H K:Base→ Space} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K) (z:Base × ℝ):
    variation P ε G (fun p=>H p + K p) z=variation P ε G H z + variation P ε G K z:=by
  simp only [variation,Expression.zHC _ _ hH hK,mul_add,Finset.sum_add_distrib]
lemma variation_smul (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {H:Base→ Space} (hH:ContDiff ℝ ∞ H) (c:ℝ) (z:Base × ℝ):
    variation P ε G (fun p=>c • H p) z=c * variation P ε G H z:=by
  simp only [variation,Expression.variation_smul _ _ hH,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring
lemma zmJ {O:Set LowJet} {U:Set Base} {P:Fin n→ Expression}
    (hP: ∀ l,(P l).zam O) (ε:ℝ) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O):
    ContDiffOn ℝ ∞ (eval P ε G) (U ×ˢ Set.univ):=by
  exact ContDiffOn.sum (fun l _=>contDiffOn_const.mul ((P l).zmJ hG hQ (hP l)))
lemma zra {O:Set LowJet} (hO:IsOpen O) {U:Set Base}
    {P:Fin n→ Expression} (hP: ∀ l,(P l).zam O) (ε:ℝ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hQ:Set.MapsTo (lowJet G) U O):
    ContDiffOn ℝ ∞ (variation P ε G H) (U ×ˢ Set.univ):=by
  exact ContDiffOn.sum (fun l _=>contDiffOn_const.mul
    ((P l).zra hO hG hH hQ (hP l)))
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open zha
namespace Expression
public def sumList {ι:Type*}:List ι→ (ι→ Expression)→ Expression
  | [],_=> .coeff (fun _=>0)
  | i::l,f=> .add (f i) (sumList l f)
lemma ztX {ι:Type*} (l:List ι) (f:ι→ Expression) (G:Base→ Space)
    (z:Base × ℝ):(sumList l f).eval G z=(l.map (fun i=>(f i).eval G z)).sum:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>simp only [sumList,eval,List.map_cons,List.sum_cons,ih]
lemma zw9 {ι:Type*} (l:List ι) (f:ι→ Expression) (N:ℕ)
    (hN:2≤ N) (hf: ∀ i∈ l,(f i).order≤ N):(sumList l f).order≤ N:=by
  induction l with
  | nil=>exact hN
  | cons i l ih=>
    exact max_le (hf i (List.mem_cons_self ..))
      (ih (fun j hj=>hf j (List.mem_cons_of_mem _ hj)))
lemma zwW {ι:Type*} (l:List ι) (f:ι→ Expression) (N:ℕ)
    (hf: ∀ i∈ l,(f i).loss≤ N):(sumList l f).loss≤ N:=by
  induction l with
  | nil=>exact Nat.zero_le _
  | cons i l ih=>
    exact max_le (hf i (List.mem_cons_self ..))
      (ih (fun j hj=>hf j (List.mem_cons_of_mem _ hj)))
lemma zxP {ι:Type*} {O:Set LowJet} (l:List ι) (f:ι→ Expression)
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
lemma ZG9 (v:Fin 2) (i:zlI):(zo5 v i).order≤ 3:=by
  cases i with
  | inl i=>simp [zo5,order]
  | inr i=>
    obtain ⟨w,a⟩:=i
    have h:(lowWord w).length≤ 2:=by fin_cases w <;> simp [lowWord]
    simp only [zo5,order,List.length_cons]
    omega
lemma ZD8 (v:Fin 2) (i:zlI):(zo5 v i).loss≤ 1:=by
  cases i with
  | inl i=>simp [zo5,loss]
  | inr i=>
    obtain ⟨w,a⟩:=i
    have h:(lowWord w).length≤ 2:=by fin_cases w <;> simp [lowWord]
    simp only [zo5,loss,List.length_cons]
    omega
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
lemma zm2 (v:Fin 2) (e:Expression):
    (e.slow v).order≤ max 3 (e.order + 1):=by
  induction e with
  | coeff c=>
    apply zw9 _ _ _ (by simp [order])
    intro i _
    exact (zsy _ _).trans (max_le (ZG9 v i) (by simp [order]))
  | atom w a e ih=>simp only [slow,order,List.length_cons] at *; omega
  | add e f ihe ihf=>simp only [slow,order] at *; omega
lemma zEU (v:Fin 2) (e:Expression):(e.slow v).loss≤ e.loss + 1:=by
  induction e with
  | coeff c=>
    apply zwW
    intro i _
    exact (zun _ _).trans (by simpa only [loss,add_zero] using ZD8 v i)
  | atom w a e ih=>simp only [slow,loss,List.length_cons] at *; omega
  | add e f ihe ihf=>simp only [slow,loss] at *; omega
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
end SR.JP
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.JP
open zha
namespace Expression
lemma zoS {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O):
    ContDiff ℝ ∞ (fun t=>e.eval G (p,t)):=by
  induction e with
  | coeff c=>exact zeT.zjb hO he hp
  | atom w a e ih=>
    change ContDiff ℝ ∞ (fun t=>jet G w a p * e.eval G (p,t))
    exact contDiff_const.mul (ih he)
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
public def angle (e:Expression):Expression:=e.mapCoeff zhZ
public def mean (e:Expression):Expression:=
  e.mapCoeff (fun c z=> ∫ t in 0..1,c (z.1,t))
public def primitive (e:Expression):Expression:=
  e.mapCoeff (fun c z=>zbT.primitive (fun t=>c (z.1,t)) z.2)
lemma zGH {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O):e.angle.zam O:=
  zu7 e _ (fun _ hc=>zeT.zH3 hO hc) he
lemma Zf3 {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O):e.mean.zam O:=by
  apply zu7 e _ _ he
  intro c hc
  exact (zfg.zy2 hO hc 0 1).comp contDiffOn_fst
    (fun _ hz=>hz.1)
lemma zBE {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O):e.primitive.zam O:=
  zu7 e _ (fun _ hc=>zbT.zJC hO hc) he
@[simp] lemma zMQ (e:Expression):e.angle.order=e.order:=zsx _ _
@[simp] lemma ZD2 (e:Expression):e.angle.loss=e.loss:=zsl _ _
@[simp] lemma Zbl (e:Expression):e.mean.order=e.order:=zsx _ _
@[simp] lemma ZD9 (e:Expression):e.mean.loss=e.loss:=zsl _ _
@[simp] lemma zMS (e:Expression):e.primitive.order=e.order:=zsx _ _
@[simp] lemma zZX (e:Expression):e.primitive.loss=e.loss:=zsl _ _
lemma zWf {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    e.angle.eval G (p,t)=deriv (fun s=>e.eval G (p,s)) t:=by
  induction e with
  | coeff c=>exact (zeT.zji hO he hp t).deriv.symm
  | atom w a e ih=>
    change jet G w a p * e.angle.eval G (p,t)=
      deriv (fun s=>jet G w a p * e.eval G (p,s)) t
    rw [deriv_const_mul _ ((zoS hO (e:=e) he G hp).differentiable (by simp) t),
      ih he]
  | add e f ihe ihf=>
    change e.angle.eval G (p,t) + f.angle.eval G (p,t)=
      deriv (fun s=>e.eval G (p,s) + f.eval G (p,s)) t
    rw [deriv_fun_add ((zoS hO he.1 G hp).differentiable (by simp) t)
      ((zoS hO he.2 G hp).differentiable (by simp) t),ihe he.1,ihf he.2]
lemma zKM {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    e.mean.eval G (p,t)= ∫ s in 0..1,e.eval G (p,s):=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>
    change jet G w a p * e.mean.eval G (p,t)= ∫ s in 0..1,jet G w a p * e.eval G (p,s)
    rw [intervalIntegral.integral_const_mul,ih he]
  | add e f ihe ihf=>
    change e.mean.eval G (p,t) + f.mean.eval G (p,t)=
      ∫ s in 0..1,(e.eval G (p,s) + f.eval G (p,s))
    rw [intervalIntegral.integral_add
      ((zoS hO he.1 G hp).continuous.intervalIntegrable 0 1)
      ((zoS hO he.2 G hp).continuous.intervalIntegrable 0 1),ihe he.1,ihf he.2]
lemma ZGA (c:ℝ) (f:ℝ→ ℝ) (t:ℝ):
    zbT.primitive (fun s=>c * f s) t=c * zbT.primitive f t:=by
  simp only [zbT.primitive,zbT.zit,
    intervalIntegral.integral_const_mul,mul_sub]
lemma ZGz {f g:ℝ→ ℝ} (hf:Continuous f) (hg:Continuous g) (t:ℝ):
    zbT.primitive (fun s=>f s + g s) t=
      zbT.primitive f t + zbT.primitive g t:=by
  have hi (s:ℝ):zbT.zit (fun x=>f x + g x) s=
      zbT.zit f s + zbT.zit g s:=
    intervalIntegral.integral_add (hf.intervalIntegrable 0 s) (hg.intervalIntegrable 0 s)
  simp only [zbT.primitive,hi]
  rw [intervalIntegral.integral_add
    ((zbT.zxs hf).intervalIntegrable 0 1)
    ((zbT.zxs hg).intervalIntegrable 0 1)]
  ring
lemma zD5 {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    e.primitive.eval G (p,t)=zbT.primitive (fun s=>e.eval G (p,s)) t:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>
    change jet G w a p * e.primitive.eval G (p,t)=
      zbT.primitive (fun s=>jet G w a p * e.eval G (p,s)) t
    rw [ZGA,ih he]
  | add e f ihe ihf=>
    change e.primitive.eval G (p,t) + f.primitive.eval G (p,t)=
      zbT.primitive (fun s=>e.eval G (p,s) + f.eval G (p,s)) t
    rw [ZGz (zoS hO he.1 G hp).continuous
      (zoS hO he.2 G hp).continuous,ihe he.1,ihf he.2]
end Expression
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.Expression
public def zsg (T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ) (e:Expression):Expression:=
  e.mapCoeff (fun c z=>T z.1 (fun t=>c (z.1,t)) z.2)
lemma ZRu {O:Set LowJet} {T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ}
    (hT: ∀ c:LowJet × ℝ→ ℝ,ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)→
      ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>T z.1 (fun t=>c (z.1,t)) z.2)
        (O ×ˢ Set.univ)) {e:Expression} (he:e.zam O):
    (e.zsg T).zam O:=zu7 e _ hT he
@[simp] lemma ZG8 (T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ) (e:Expression):
    (e.zsg T).order=e.order:=zsx _ _
@[simp] lemma ZD7 (T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ) (e:Expression):
    (e.zsg T).loss=e.loss:=zsl _ _
lemma Zvw {O:Set LowJet} (hO:IsOpen O)
    (T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ)
    (hadd: ∀ Q∈ O,∀ f g:ℝ→ ℝ,Continuous f→ Continuous g→ ∀ t,
      T Q (fun s=>f s + g s) t=T Q f t + T Q g t)
    (hsmul: ∀ Q∈ O,∀ a:ℝ,∀ f:ℝ→ ℝ,∀ t,
      T Q (fun s=>a * f s) t=a * T Q f t)
    {e:Expression} (he:e.zam O) (G:Base→ Space)
    {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    (e.zsg T).eval G (p,t)=T (lowJet G p) (fun s=>e.eval G (p,s)) t:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>
    change jet G w a p * (e.zsg T).eval G (p,t)=
      T (lowJet G p) (fun s=>jet G w a p * e.eval G (p,s)) t
    rw [hsmul _ hp,ih he]
  | add e f ihe ihf=>
    change (e.zsg T).eval G (p,t) + (f.zsg T).eval G (p,t)=
      T (lowJet G p) (fun s=>e.eval G (p,s) + f.eval G (p,s)) t
    rw [hadd _ hp _ _ (zoS hO he.1 G hp).continuous
      (zoS hO he.2 G hp).continuous,ihe he.1,ihf he.2]
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP.Expression
open zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def covariance (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ)
    (e:Expression):Expression:=
  e.zsg (fun Q f t=>L (zls (V Q) (q Q) f t))
lemma Zf2 {O:Set LowJet} (hO:IsOpen O)
    {V:LowJet→ C(Period,E)} {q:LowJet→ ℝ}
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (L:E→L[ℝ] ℝ) {e:Expression} (he:e.zam O):
    (e.covariance V q L).zam O:=by
  apply ZRu _ he
  intro c hc
  exact L.contDiff.comp_contDiffOn (ZqY hO hV hq hqpos hcircle hc)
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma ZG7 (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ)
    (L:E→L[ℝ] ℝ) (e:Expression):(e.covariance V q L).order=e.order:=
  ZG8 _ _
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma ZD4 (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ)
    (L:E→L[ℝ] ℝ) (e:Expression):(e.covariance V q L).loss=e.loss:=
  ZD7 _ _
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zWg {O:Set LowJet} (hO:IsOpen O)
    (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ)
    {e:Expression} (he:e.zam O) (G:Base→ Space)
    {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    (e.covariance V q L).eval G (p,t)=
      L (zls (V (lowJet G p)) (q (lowJet G p)) (fun s=>e.eval G (p,s)) t):=by
  apply Zvw hO _ _ _ he G hp t
  · intro Q _ f g hf hg s
    rw [ZNm _ _ hf hg,map_add]
  · intro Q _ a f s
    rw [ZNo,map_smul,smul_eq_mul]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Xhz {O:Set LowJet} (hO:IsOpen O)
    (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ)
    {e:Expression} (he:e.zam O) (G:Base→ Space)
    (r:Base→ C(Period,ℝ)) {p:Base} (hp:lowJet G p∈ O)
    (hr: ∀ s:ℝ,e.eval G (p,s)=r p (s:Period)) (t:ℝ):
    (e.covariance V q L).eval G (p,t)=
      L (zhS (fun x=>V (lowJet G x)) r (fun x=>q (lowJet G x))
        p (t:Period)):=by
  rw [zWg hO V q L he G hp]
  have heq:(fun s=>e.eval G (p,s))=(fun s:ℝ=>r p (s:Period)):=funext hr
  rw [heq]
  exact congrArg L (ZdY (fun x=>V (lowJet G x))
    (fun x=>q (lowJet G x)) r p t)
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP.Expression
public def neg (e:Expression):Expression:=e.mapCoeff (fun c z=> -c z)
public def sub (e f:Expression):Expression:= .add e f.neg
public def fluct (e:Expression):Expression:=e.sub e.mean
@[simp] lemma eval_neg (e:Expression) (G:Base→ Space) (z:Base × ℝ):
    e.neg.eval G z= -e.eval G z:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [neg,mapCoeff,eval] at *; rw [ih]; ring
  | add e f ihe ihf=>simp only [neg,mapCoeff,eval] at *; rw [ihe,ihf]; ring
@[simp] lemma eval_sub (e f:Expression) (G:Base→ Space) (z:Base × ℝ):
    (e.sub f).eval G z=e.eval G z - f.eval G z:=by
  simp only [sub,eval,eval_neg,sub_eq_add_neg]
@[simp] lemma order_neg (e:Expression):e.neg.order=e.order:=zsx _ _
@[simp] lemma ZEa (e:Expression):e.neg.loss=e.loss:=zsl _ _
@[simp] lemma zMT (e f:Expression):(e.sub f).order=max e.order f.order:=by
  simp only [sub,order,order_neg]
@[simp] lemma zL7 (e f:Expression):(e.sub f).loss=max e.loss f.loss:=by
  simp only [sub,loss,ZEa]
@[simp] lemma zAu (e:Expression):e.fluct.order=e.order:=by
  simp only [fluct,zMT,Zbl,max_self]
@[simp] lemma ZD5 (e:Expression):e.fluct.loss=e.loss:=by
  simp only [fluct,zL7,ZD9,max_self]
lemma ZRw {O:Set LowJet} {e:Expression} (he:e.zam O):
    e.neg.zam O:=zu7 e _ (fun _ hc=>hc.neg) he
lemma zGJ {O:Set LowJet} {e f:Expression}
    (he:e.zam O) (hf:f.zam O):(e.sub f).zam O:=
  ⟨he,ZRw hf⟩
lemma zqT {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O):e.fluct.zam O:=
  zGJ he (Zf3 hO he)
lemma zWi {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    e.fluct.eval G (p,t)=e.eval G (p,t) - ∫ s in (0:ℝ)..1,e.eval G (p,s):=by
  rw [fluct,eval_sub,zKM hO he G hp]
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def zGP (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (b:ℝ × ℝ):LowJet × ℝ→ ℝ:=
  fun z=>L (zeq (Y z.1) (C z.1) b)
public def zmX (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (b:ℝ × ℝ):LowJet × ℝ→ ℝ:=
  fun z=>inner ℝ (X₀ z.1 + V z.1 (z.2:Period)) (zeq (Y z.1) (C z.1) b)
namespace Expression
public def zom (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (H K:Expression):Expression:=
  Expression.add ((Expression.coeff (zGP Y C L (1,0))).mul H)
    ((Expression.coeff (zGP Y C L (0,1))).mul K)
public def zox (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (h K e:Expression):Expression:=
  e.sub (Expression.add ((Expression.coeff (zmX Y C X₀ V (1,0))).mul h)
    ((Expression.coeff (zmX Y C X₀ V (0,1))).mul K.angle)).fluct
public def zt8 (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ) (v:Fin 2) (h j e:Expression):Expression:=
  let H:=h.primitive
  let K:=(H.slow v).sub j
  Expression.add (zom Y C L H K) ((zox Y C X₀ V h K e).covariance V q L).primitive
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZRx {O:Set LowJet} {Y C:LowJet→ E}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O)
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0) (L:E→L[ℝ] ℝ)
    {H K:Expression} (hH:H.zam O) (hK:K.zam O):
    (zom Y C L H K).zam O:=by
  have hb (b:ℝ × ℝ):ContDiffOn ℝ ∞ (zGP Y C L b) (O ×ˢ Set.univ):=
    (L.contDiff.comp_contDiffOn (zy5 hY hC contDiffOn_const hd)).comp
      contDiffOn_fst (fun _ hz=>hz.1)
  exact ⟨zlA (hb (1,0)) hH,zlA (hb (0,1)) hK⟩
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zf1 {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ E} {V:LowJet→ C(Period,E)}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O)
    (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0)
    {h K e:Expression} (hh:h.zam O) (hK:K.zam O)
    (he:e.zam O):(zox Y C X₀ V h K e).zam O:=by
  have hb (b:ℝ × ℝ):ContDiffOn ℝ ∞ (zmX Y C X₀ V b) (O ×ˢ Set.univ):=
    ((hX.comp contDiffOn_fst (fun _ hz=>hz.1)).add hV).inner ℝ
      ((zy5 hY hC contDiffOn_const hd).comp contDiffOn_fst (fun _ hz=>hz.1))
  exact zGJ he (zqT hO
    ⟨zlA (hb (1,0)) hh,zlA (hb (0,1)) (zGH hO hK)⟩)
lemma ZRt {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ E} {V:LowJet→ C(Period,E)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (L:E→L[ℝ] ℝ) (v:Fin 2) {h j e:Expression}
    (hh:h.zam O) (hj:j.zam O) (he:e.zam O):
    (zt8 Y C X₀ V q L v h j e).zam O:=by
  have hH:=zBE hO hh
  have hK:=zGJ (zlB hO v hH) hj
  exact ⟨ZRx hY hC hd L hH hK,
    zBE hO (Zf2 hO hV hq hqp hcircle L
      (Zf1 hO hY hC hX hV hd hh hK he))⟩
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZHc (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (H K:Expression):
    (zom Y C L H K).order≤ max 2 (max H.order K.order):=by
  exact max_le ((zsy _ _).trans (by simp only [order]; omega))
    ((zsy _ _).trans (by simp only [order]; omega))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZEb (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (H K:Expression):
    (zom Y C L H K).loss≤ max H.loss K.loss:=by
  exact max_le ((zun _ _).trans (by simp only [loss,zero_add]; omega))
    ((zun _ _).trans (by simp only [loss,zero_add]; omega))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZG6 (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (h K e:Expression):
    (zox Y C X₀ V h K e).order≤ max 2 (max h.order (max K.order e.order)):=by
  unfold zox
  rw [zMT,zAu]
  exact max_le (by omega) (max_le
    ((zsy _ _).trans (by simp only [order]; omega))
    ((zsy _ _).trans (by simp only [order,zMQ]; omega)))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZD3 (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (h K e:Expression):
    (zox Y C X₀ V h K e).loss≤ max h.loss (max K.loss e.loss):=by
  unfold zox
  rw [zL7,ZD5]
  exact max_le (by omega) (max_le
    ((zun _ _).trans (by simp only [loss,zero_add]; omega))
    ((zun _ _).trans (by simp only [loss,zero_add,ZD2]; omega)))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZzF (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ) (v:Fin 2) (h j e:Expression)
    (N R:ℕ) (hN:2≤ N) (hh:h.order≤ N) (hj:j.order≤ N) (he:e.order≤ N)
    (lh:h.loss≤ R) (lj:j.loss≤ R) (le:e.loss≤ R):
    (zt8 Y C X₀ V q L v h j e).order≤ N + 1∧
      (zt8 Y C X₀ V q L v h j e).loss≤ R + 1:=by
  have ho:=zm2 v h.primitive
  have hl:=zEU v h.primitive
  have hos:=ZHc Y C L h.primitive ((h.primitive.slow v).sub j)
  have hls:=ZEb Y C L h.primitive ((h.primitive.slow v).sub j)
  have hor:=ZG6 Y C X₀ V h ((h.primitive.slow v).sub j) e
  have hlr:=ZD3 Y C X₀ V h ((h.primitive.slow v).sub j) e
  simp only [zMS,zMT,zZX,zL7] at ho hl hos hls hor hlr
  constructor
  · change max (zom Y C L h.primitive ((h.primitive.slow v).sub j)).order _≤ _
    rw [zMS,ZG7]
    omega
  · change max (zom Y C L h.primitive ((h.primitive.slow v).sub j)).loss _≤ _
    rw [zZX,ZD4]
    omega
end Expression
end SR.JP
end
section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace SR.JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Zgs (Y C:E) (a b:ℝ):
    zeq Y C (a,b)=a • zeq Y C (1,0) + b • zeq Y C (0,1):=by
  have hp:(a,b)=a • ((1,0):ℝ × ℝ) + b • ((0,1):ℝ × ℝ):=by
    ext <;> simp
  conv_lhs=>rw [hp,map_add,map_smul,map_smul]
namespace Expression
lemma ZvC (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (H K:Expression)
    (G:Base→ Space) (p:Base) (t:ℝ):
    (zom Y C L H K).eval G (p,t)=
      L (zeq (Y (lowJet G p)) (C (lowJet G p)) (H.eval G (p,t),K.eval G (p,t))):=by
  conv_rhs=>rw [Zgs]
  simp only [zom,eval,eval_mul,zGP,
    map_add,map_smul,smul_eq_mul]
  ring
lemma Zvy (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (h K:Expression) (G:Base→ Space) (p:Base) (t:ℝ):
    (Expression.add ((Expression.coeff (zmX Y C X₀ V (1,0))).mul h)
      ((Expression.coeff (zmX Y C X₀ V (0,1))).mul K)).eval G (p,t)=
    inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (t:Period))
      (zeq (Y (lowJet G p)) (C (lowJet G p)) (h.eval G (p,t),K.eval G (p,t))):=by
  conv_rhs=>rw [Zgs]
  simp only [eval,eval_mul,zmX,
    inner_add_right,inner_smul_right]
  ring
lemma Zvs {O:Set LowJet} (hO:IsOpen O)
    (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    {h K e:Expression} (hh:h.zam O) (hK:K.zam O)
    (hb: ∀ b:ℝ × ℝ,ContDiffOn ℝ ∞ (zmX Y C X₀ V b) (O ×ˢ Set.univ))
    (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    (zox Y C X₀ V h K e).eval G (p,t)=
      let a:=fun s:ℝ=>inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (s:Period))
        (zeq (Y (lowJet G p)) (C (lowJet G p))
          (h.eval G (p,s),deriv (fun u=>K.eval G (p,u)) s))
      e.eval G (p,t) - (a t - ∫ s in 0..1,a s):=by
  let f:Expression:=Expression.add ((Expression.coeff (zmX Y C X₀ V (1,0))).mul h)
    ((Expression.coeff (zmX Y C X₀ V (0,1))).mul K.angle)
  have hf:f.zam O:=
    ⟨zlA (hb (1,0)) hh,zlA (hb (0,1)) (zGH hO hK)⟩
  have ha (s:ℝ):f.eval G (p,s)=
      inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (s:Period))
        (zeq (Y (lowJet G p)) (C (lowJet G p))
          (h.eval G (p,s),deriv (fun u=>K.eval G (p,u)) s)):=by
    rw [show f=Expression.add ((Expression.coeff (zmX Y C X₀ V (1,0))).mul h)
      ((Expression.coeff (zmX Y C X₀ V (0,1))).mul K.angle) from rfl,
      Zvy,zWf hO hK G hp]
  change (e.sub f.fluct).eval G (p,t)=_
  rw [eval_sub]
  rw [zWi hO hf G hp,ha]
  simp only [ha]
lemma ZvE {O:Set LowJet} {S:Set Base} (hO:IsOpen O) (hS:IsOpen S)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (v:Fin 2) {h j:Expression} (hh:h.zam O) {p:Base} (hp:p∈ S) (t:ℝ):
    ((h.primitive.slow v).sub j).eval G (p,t)=
      fderiv ℝ (fun x=>zbT.primitive (fun s=>h.eval G (x,s)) t)
        p (cvV v) - j.eval G (p,t):=by
  rw [eval_sub,zD7 hO hS hG hQ v (zBE hO hh) hp]
  have heq:(fun x=>h.primitive.eval G (x,t))=ᶠ[nhds p]
      (fun x=>zbT.primitive (fun s=>h.eval G (x,s)) t):=by
    filter_upwards [hS.mem_nhds hp] with x hx
    exact zD5 hO hh G (hQ hx) t
  rw [heq.fderiv_eq]
end Expression
end SR.JP
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZNn (V:C(Period,E)) (q:ℝ) {f:ℝ→ ℝ}
    (hf:Continuous f):Continuous (zls V q f):=by
  have hv:Continuous (fun t:ℝ=>V (t:Period)):=
    V.continuous.comp (AddCircle.continuous_mk' 1)
  exact continuous_const.smul ((hf.add (((hv.sub continuous_const).inner continuous_const).div_const q)).smul hv
    |>.sub continuous_const)
variable [CompleteSpace E]
lemma Zdm (L:E→L[ℝ] ℝ) {f:ℝ→ E} (hf:Continuous f) (t:ℝ):
    L (zbT.primitive f t)=zbT.primitive (fun s=>L (f s)) t:=by
  have hr (s:ℝ):L (zbT.zit f s)=
      zbT.zit (fun u=>L (f u)) s:=
    (L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 s)).symm
  simp only [zbT.primitive,map_sub,hr]
  rw [← L.intervalIntegral_comp_comm
    ((zbT.zxs hf).intervalIntegrable 0 1)]
  simp only [hr]
variable [FiniteDimensional ℝ E]
namespace Expression
lemma Zvr {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ E} {V:LowJet→ C(Period,E)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (L:E→L[ℝ] ℝ) {h K e:Expression}
    (hh:h.zam O) (hK:K.zam O) (he:e.zam O)
    (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    (Expression.add (zom Y C L h.primitive K)
      ((zox Y C X₀ V h K e).covariance V q L).primitive).eval G (p,t)=
    L (zyw (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
      (V (lowJet G p)) (q (lowJet G p))
      (fun s=>h.eval G (p,s)) (fun s=>K.eval G (p,s)) (fun s=>e.eval G (p,s)) t):=by
  let r:=zox Y C X₀ V h K e
  have hr:r.zam O:=Zf1 hO hY hC hX hV hd hh hK he
  have hw:=Zf2 hO hV hq hqp hcircle L hr
  have hb (b:ℝ × ℝ):ContDiffOn ℝ ∞ (zmX Y C X₀ V b) (O ×ˢ Set.univ):=
    ((hX.comp contDiffOn_fst (fun _ hz=>hz.1)).add hV).inner ℝ
      ((zy5 hY hC contDiffOn_const hd).comp contDiffOn_fst (fun _ hz=>hz.1))
  have hs (s:ℝ):r.eval G (p,s)=
      zyx (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
        (V (lowJet G p)) (fun u=>h.eval G (p,u)) (fun u=>K.eval G (p,u))
        (fun u=>e.eval G (p,u)) s:=
    Zvs hO Y C X₀ V hh hK hb G hp s
  have hf:Continuous (fun s=>r.eval G (p,s)):=(zoS hO hr G hp).continuous
  have hW:=ZNn (V (lowJet G p)) (q (lowJet G p)) hf
  change (zom Y C L h.primitive K).eval G (p,t) +
    (r.covariance V q L).primitive.eval G (p,t)=_
  rw [ZvC,zD5 hO hh G hp,zD5 hO hw G hp]
  simp only [zyw,map_add]
  have heq:(fun s=>r.eval G (p,s))=
      zyx (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
        (V (lowJet G p)) (fun u=>h.eval G (p,u)) (fun u=>K.eval G (p,u))
        (fun u=>e.eval G (p,u)):=funext hs
  rw [← heq,Zdm L hW]
  congr 1
  congr 1
  funext s
  exact zWg hO V q L hr G hp s
end Expression
end SR.JP
end
section
open scoped ContDiff Topology
namespace SR.JP.Expression
open zaR zeH
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
lemma Zvv {O:Set LowJet} {S:Set Base} (hO:IsOpen O) (hS:IsOpen S)
    {Y C X₀:LowJet→ E} {V:LowJet→ C(Period,E)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (L:E→L[ℝ] ℝ) (v:Fin 2) {h j e:Expression}
    (hh:h.zam O) (hj:j.zam O) (he:e.zam O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hf jf ef:Base→ C(Period,ℝ))
    (hhr: ∀ p∈ S,∀ t:ℝ,h.eval G (p,t)=hf p (t:Period))
    (hjr: ∀ p∈ S,∀ t:ℝ,j.eval G (p,t)=jf p (t:Period))
    (her: ∀ p∈ S,∀ t:ℝ,e.eval G (p,t)=ef p (t:Period))
    {p:Base} (hp:p∈ S) (t:ℝ):
    (zt8 Y C X₀ V q L v h j e).eval G (p,t)=
      L (zzM (cvV v) (fun x=>Y (lowJet G x))
        (fun x=>C (lowJet G x)) (fun x=>X₀ (lowJet G x))
        (fun x=>V (lowJet G x)) (fun x=>q (lowJet G x)) hf jf ef (p,t)):=by
  let K:=(h.primitive.slow v).sub j
  have hK:K.zam O:=
    zGJ (zlB hO v (zBE hO hh)) hj
  have hk:(fun s=>K.eval G (p,s))=fun s:ℝ=>
      fderiv ℝ (fun x=>zbT.primitive (fun u:ℝ=>hf x (u:Period)) s)
        p (cvV v) - jf p (s:Period):=by
    funext s
    rw [show K=(h.primitive.slow v).sub j from rfl,
      ZvE hO hS hG hQ v hh hp,hjr p hp s]
    have heq:(fun x=>zbT.primitive (fun u=>h.eval G (x,u)) s)=ᶠ[𝓝 p]
        (fun x=>zbT.primitive (fun u:ℝ=>hf x (u:Period)) s):=by
      filter_upwards [hS.mem_nhds hp] with x hx
      rw [show (fun u=>h.eval G (x,u))=(fun u:ℝ=>hf x (u:Period)) from
        funext (hhr x hx)]
    rw [heq.fderiv_eq]
  have hhp:(fun s=>h.eval G (p,s))=(fun s:ℝ=>hf p (s:Period)):=
    funext (hhr p hp)
  have hep:(fun s=>e.eval G (p,s))=(fun s:ℝ=>ef p (s:Period)):=
    funext (her p hp)
  change (Expression.add (zom Y C L h.primitive K)
    ((zox Y C X₀ V h K e).covariance V q L).primitive).eval G (p,t)=_
  rw [Zvr hO hY hC hX hV hd hq hqp hcircle L hh hK he G (hQ hp),
    hhp,hep,hk]
  rfl
end SR.JP.Expression
end
section
open scoped ContDiff Topology BigOperators
namespace SR.JP
open zbm zha
public abbrev R4:=EuclideanSpace ℝ (Fin 4)
public abbrev zaD:=Fin 4→ Expression
namespace zaD
public def zam (O:Set LowJet) (R:zaD):Prop:=
  ∀ i,(R i).zam O
public def Represents {S:TopologicalSpace.Opens Base} (G:Base→ Space)
    (R:zaD) (U:Family S R4):Prop:=
  ∀ i p,p∈ S→ ∀ t:ℝ,(R i).eval G (p,t)=U.val p (t:zaR.Period) i
public def add (R T:zaD):zaD:=fun i=> .add (R i) (T i)
public def slow (R:zaD) (v:Fin 2):zaD:=fun i=>(R i).slow v
public def angle (R:zaD):zaD:=fun i=>(R i).angle
public def mean (R:zaD):zaD:=fun i=>(R i).mean
public def primitive (R:zaD):zaD:=fun i=>(R i).primitive
public def dot (R T:zaD):Expression:=
  Expression.sumList Finset.univ.toList (fun i:Fin 4=>(R i).mul (T i))
lemma zu6 {O:Set LowJet} {R T:zaD}
    (hR:R.zam O) (hT:T.zam O):(R.dot T).zam O:=by
  apply Expression.zxP
  intro i _
  exact Expression.zlA (hR i) (hT i)
lemma zuD {R T:zaD} {N:ℕ} (hN:2≤ N)
    (hR: ∀ i,(R i).order≤ N) (hT: ∀ i,(T i).order≤ N):(R.dot T).order≤ N:=by
  apply Expression.zw9 _ _ _ hN
  intro i _
  exact (Expression.zsy _ _).trans (max_le (hR i) (hT i))
lemma Xq0 {R T:zaD} {a b:ℕ}
    (hR: ∀ i,(R i).loss≤ a) (hT: ∀ i,(T i).loss≤ b):(R.dot T).loss≤ a + b:=by
  apply Expression.zwW
  intro i _
  exact (Expression.zun _ _).trans (Nat.add_le_add (hR i) (hT i))
lemma zm2 {R:zaD} {N:ℕ} (hN:2≤ N)
    (hR: ∀ i,(R i).order≤ N) (v:Fin 2): ∀ i,(R.slow v i).order≤ N + 1:=by
  intro i
  have hi:=hR i
  exact (Expression.zm2 v (R i)).trans (by omega)
lemma zEU {R:zaD} {N:ℕ}
    (hR: ∀ i,(R i).loss≤ N) (v:Fin 2): ∀ i,(R.slow v i).loss≤ N + 1:=by
  intro i
  exact (Expression.zEU v (R i)).trans (Nat.add_le_add_right (hR i) 1)
lemma zBn {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {R T:zaD} {U W:Family S R4} (hR:Represents G R U)
    (hT:Represents G T W):Represents G (R.add T) (U + W):=by
  intro i p hp t
  simp only [add,Expression.eval,hR i p hp t,hT i p hp t,Family.add_apply]
  rfl
lemma Zvu {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {R T:zaD} {U W:Family S R4} (hR:Represents G R U)
    (hT:Represents G T W) {p:Base} (hp:p∈ S) (t:ℝ):
    (R.dot T).eval G (p,t)=inner ℝ (U.val p (t:zaR.Period))
      (W.val p (t:zaR.Period)):=by
  rw [dot,Expression.ztX,← List.sum_toFinset _ Finset.univ.nodup_toList,
    Finset.toList_toFinset]
  simp only [Expression.eval_mul,hR _ p hp t,hT _ p hp t]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i:Fin 4,U.val p (t:zaR.Period) i *
    W.val p (t:zaR.Period) i)=
    ∑ i:Fin 4,W.val p (t:zaR.Period) i * U.val p (t:zaR.Period) i
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
lemma zqM {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O)
    (hR:Represents G R U) (v:Fin 2):Represents G (R.slow v) (U.slow (cvV v)):=by
  intro i p hp t
  rw [slow,Expression.zD7 hO S.isOpen hG hQ v (hRs i) hp]
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj i
  have heq:(fun x=>(R i).eval G (x,t))=ᶠ[𝓝 p]
      (fun x=>L (U.val x (t:zaR.Period))):=by
    filter_upwards [S.isOpen.mem_nhds hp] with x hx
    exact hR i x hx t
  rw [heq.fderiv_eq]
  have hU:DifferentiableAt ℝ (fun x=>U.val x (t:zaR.Period)) p:=
    ((U.smooth.contDiffAt ((S.isOpen.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  change fderiv ℝ (L ∘ fun x=>U.val x (t:zaR.Period)) p
    (cvV v)=_
  rw [(L.hasFDerivAt.comp p hU.hasFDerivAt).fderiv]
  rw [Family.zmj U (cvV v) hp t,
    ← zeT.ziL S.isOpen U.smooth hp]
  rfl
lemma Zey {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O)
    (hR:Represents G R U):Represents G R.angle U.angle:=by
  intro i p hp t
  rw [angle,Expression.zWf hO (hRs i) G (hQ hp)]
  have heq:(fun s=>(R i).eval G (p,s))=
      (fun s:ℝ=>U.val p (s:zaR.Period) i):=funext (hR i p hp)
  rw [heq]
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj i
  exact (L.hasFDerivAt.comp_hasDerivAt t (U.zji hp t)).deriv
lemma ZOO {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O)
    (hR:Represents G R U):Represents G R.mean U.zte:=by
  intro i p hp t
  rw [mean,Expression.zKM hO (hRs i) G (hQ hp)]
  simp only [hR i p hp,Family.zvp]
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj i
  change (∫ s in (0:ℝ)..1,L (U.val p (s:zaR.Period)))=
    L (zaR.average (U.val p))
  have hInt:IntervalIntegrable (fun s:ℝ=>U.val p (s:zaR.Period))
      MeasureTheory.volume 0 1:=
    ((U.val p).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
  rw [L.intervalIntegral_comp_comm hInt,zbT.zfJ]
  rfl
lemma ZOQ {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O)
    (hR:Represents G R U) (hm: ∀ p∈ S,zaR.average (U.val p)=0):
    Represents G R.primitive (U.primitive hm):=by
  intro i p hp t
  rw [primitive,Expression.zD5 hO (hRs i) G (hQ hp)]
  have heq:(fun s=>(R i).eval G (p,s))=
      (fun s:ℝ=>U.val p (s:zaR.Period) i):=funext (hR i p hp)
  rw [heq,Family.primitive,Family.zj2 _ _ hp,
    zeT.zog _ _ _ _ _ hp]
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj i
  exact (Zdm L ((U.val p).continuous.comp (AddCircle.continuous_mk' 1)) t).symm
end zaD
end SR.JP
end
section
open scoped ContDiff Topology
namespace SR.zbm
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {v:A} (g:Geometry (E:=E) O v)
lemma Zxa (h j e:Family O ℝ)
    (hh: ∀ p∈ O,average (h.val p)=0) (hj: ∀ p∈ O,average (j.val p)=0)
    (he: ∀ p∈ O,average (e.val p)=0):
    ∃ U:Family O E,(∀ p∈ O,average (U.val p)=0)∧
      g.transverse.inner U.angle=h∧
      g.transverse.inner (U.slow v)=j∧
      (g.longitudinal.inner U.angle).fluct=e∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,h.val p=0)→
        (∀ p∈ Z,j.val p=0)→ (∀ p∈ Z,e.val p=0)→ ∀ p∈ Z,U.val p=0)∧
      (∀ p∈ O,∀ t:ℝ,U.val p (t:Period)=
        zeH.zzM v g.Y g.C g.X₀ g.V.val g.q h.val j.val e.val (p,t)):=by
  obtain ⟨U,D,hUs,_,hU0,hUd,hYd,hYs,hX,hzero,hformula⟩:=
    zeH.Zgp O O.isOpen v g.plane g.Y g.C g.X₀
      g.smoothY g.smoothC g.smoothX₀ g.derivativeY g.gram_ne
      g.perpY g.perpC g.perpX₀ g.V.val g.V_mem g.V.smooth
      g.q g.smoothq g.q_pos g.circle h.val j.val e.val h.smooth j.smooth e.smooth hh hj he
  let U':Family O E:=Family.ofLocal U hUs
  have hval (p:A) (hp:p∈ O):U'.val p=U p:=by
    ext t
    exact Family.zj2 U hUs hp t
  have hangle (p:A) (hp:p∈ O) (t:Period):U'.angle.val p t=D p t:=by
    refine Quotient.inductionOn' t ?_
    intro x
    have hd:=U'.zji hp x
    simp only [hval p hp] at hd
    exact hd.unique (hUd p hp x)
  refine ⟨U',?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [hval p hp]
    exact hU0 p hp
  · apply Family.ext; intro p hp t
    simp only [Family.inner_apply,transverse,Family.zjp _ _ hp,hangle p hp]
    exact hYd p hp t
  · apply Family.ext; intro p hp t
    refine Quotient.inductionOn' t ?_
    intro x
    simp only [Family.inner_apply,transverse,Family.zjp _ _ hp,Family.zmj _ _ hp]
    rw [← ziL O.isOpen U'.smooth hp]
    have hv:(fun q=>U'.val q (x:Period))=ᶠ[𝓝 p] fun q=>U q (x:Period):=by
      filter_upwards [O.isOpen.mem_nhds hp] with q hq
      rw [hval q hq]
    rw [hv.fderiv_eq,ziL O.isOpen hUs hp]
    exact hYs p hp x
  · apply Family.ext; intro p hp t
    have hinner:(g.longitudinal.inner U'.angle).val p=
        ⟨fun t=>inner ℝ (g.X₀ p + g.V.val p t) (D p t),
          (continuous_const.add (g.V.val p).continuous).inner (D p).continuous⟩:=by
      ext s
      simp only [Family.inner_apply,longitudinal,Family.add_apply,Family.zjp _ _ hp,hangle p hp]
      rfl
    simp only [Family.zoV,fluctuation,hinner]
    exact congrFun (hX p hp) t
  · intro Z hZ hZO hhZ hjZ heZ p hp
    rw [hval p (hZO hp)]
    exact hzero Z hZ hZO hhZ hjZ heZ p hp
  · intro p hp t
    rw [hval p hp]
    exact hformula p hp t
end Geometry
end SR.zbm
end
section
open scoped ContDiff Topology
namespace SR.JP
open zaR zbm
lemma ZwH {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) (v:Fin 2) (g:Geometry (E:=R4) S (cvV v))
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hYg: ∀ p∈ S,g.Y p=Y (lowJet G p))
    (hCg: ∀ p∈ S,g.C p=C (lowJet G p))
    (hXg: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p))
    (hVg: ∀ p∈ S,g.V.val p=V (lowJet G p))
    (hqg: ∀ p∈ S,g.q p=q (lowJet G p))
    {h j e:Expression} (hh:h.zam O) (hj:j.zam O) (he:e.zam O)
    (hf jf ef:Family S ℝ)
    (hhr: ∀ p∈ S,∀ t:ℝ,h.eval G (p,t)=hf.val p (t:Period))
    (hjr: ∀ p∈ S,∀ t:ℝ,j.eval G (p,t)=jf.val p (t:Period))
    (her: ∀ p∈ S,∀ t:ℝ,e.eval G (p,t)=ef.val p (t:Period))
    (hh0: ∀ p∈ S,average (hf.val p)=0)
    (hj0: ∀ p∈ S,average (jf.val p)=0)
    (he0: ∀ p∈ S,average (ef.val p)=0):
    ∃ U:Family S R4,
      (∀ p∈ S,average (U.val p)=0)∧
      g.transverse.inner U.angle=hf∧
      g.transverse.inner (U.slow (cvV v))=jf∧
      (g.longitudinal.inner U.angle).fluct=ef∧
      (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ p∈ Z,hf.val p=0)→
        (∀ p∈ Z,jf.val p=0)→ (∀ p∈ Z,ef.val p=0)→ ∀ p∈ Z,U.val p=0)∧
      zaD.Represents G
        (fun i=>Expression.zt8 Y C X₀ V q (EuclideanSpace.proj i) v h j e) U:=by
  obtain ⟨U,hU0,hUa,hUs,hUfl,hUz,hform⟩:=g.Zxa hf jf ef hh0 hj0 he0
  refine ⟨U,hU0,hUa,hUs,hUfl,hUz,?_⟩
  intro i p hp t
  rw [Expression.Zvv hO S.isOpen hY hC hX hV hd hq hqp hcircle
    (EuclideanSpace.proj i) v hh hj he hG hQ hf.val jf.val ef.val hhr hjr her hp]
  change (EuclideanSpace.proj i) (zeH.zzM (cvV v)
    (fun x=>Y (lowJet G x)) (fun x=>C (lowJet G x)) (fun x=>X₀ (lowJet G x))
    (fun x=>V (lowJet G x)) (fun x=>q (lowJet G x)) hf.val jf.val ef.val (p,t))=
      (EuclideanSpace.proj i) (U.val p (t:Period))
  rw [hform p hp t]
  unfold zeH.zzM
  rw [hYg p hp,hCg p hp,hXg p hp,hVg p hp,hqg p hp]
end SR.JP
end
section
open scoped BigOperators
namespace SR.JP.Expression
open zbm zaR
public def Represents {S:TopologicalSpace.Opens Base} (G:Base→ Space)
    (e:Expression) (f:Family S ℝ):Prop:=
  ∀ p∈ S,∀ t:ℝ,e.eval G (p,t)=f.val p (t:Period)
public def scale (a:ℝ) (e:Expression):Expression:=
  e.mapCoeff (fun c z=>a * c z)
public def ziy {ι:Type*} (s:Finset ι) (f:ι→ Expression):Expression:=
  sumList s.toList f
@[simp] lemma ZvB (a:ℝ) (e:Expression) (G:Base→ Space) (z:Base × ℝ):
    (e.scale a).eval G z=a * e.eval G z:=zKL e G (fun _=>a) z
@[simp] lemma zFh (a:ℝ) (e:Expression):(e.scale a).order=e.order:=zsx _ _
@[simp] lemma Xq1 (a:ℝ) (e:Expression):(e.scale a).loss=e.loss:=zsl _ _
lemma zu8 {O:Set LowJet} (a:ℝ) {e:Expression} (he:e.zam O):
    (e.scale a).zam O:=zu7 e _ (fun _ hc=>contDiffOn_const.mul hc) he
lemma zBn {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {e f:Expression} {U W:Family S ℝ} (he:Represents G e U) (hf:Represents G f W):
    Represents G (.add e f) (U + W):=by
  intro p hp t
  simp only [eval,he p hp t,hf p hp t,Family.add_apply]
lemma zGr {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {e:Expression} {U:Family S ℝ} (he:Represents G e U) (a:ℝ):
    Represents G (e.scale a) (a • U):=by
  intro p hp t
  simp only [ZvB,he p hp t,Family.smul_apply,smul_eq_mul]
lemma zOp {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O)
    {e:Expression} {U:Family S ℝ} (hs:e.zam O) (he:Represents G e U):
    Represents G e.fluct U.fluct:=by
  intro p hp t
  rw [zWi hO hs G (hQ hp)]
  simp only [he p hp,Family.zoV,fluctuation]
  rw [zbT.zfJ]
  rfl
lemma zBo {ι:Type*} {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    (a:Finset ι) {e:ι→ Expression} {U:ι→ Family S ℝ}
    (he: ∀ i∈ a,Represents G (e i) (U i)):
    Represents G (ziy a e) (∑ i∈ a,U i):=by
  classical
  intro p hp t
  rw [ziy,ztX,← List.sum_toFinset _ a.nodup_toList,Finset.toList_toFinset,
    Family.sum_apply]
  exact Finset.sum_congr rfl (fun i hi=>he i hi p hp t)
lemma zsW {ι:Type*} {O:Set LowJet} (a:Finset ι) (e:ι→ Expression)
    (he: ∀ i∈ a,(e i).zam O):(ziy a e).zam O:=by
  apply zxP
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
lemma zAv {ι:Type*} (a:Finset ι) (e:ι→ Expression) (N:ℕ)
    (hN:2≤ N) (he: ∀ i∈ a,(e i).order≤ N):(ziy a e).order≤ N:=by
  apply zw9 _ _ _ hN
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
lemma Xq2 {ι:Type*} (a:Finset ι) (e:ι→ Expression) (N:ℕ)
    (he: ∀ i∈ a,(e i).loss≤ N):(ziy a e).loss≤ N:=by
  apply zwW
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
lemma zu1 {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {R T:zaD} {U W:Family S R4} (hR:zaD.Represents G R U)
    (hT:zaD.Represents G T W):Represents G (R.dot T) (U.inner W):=by
  intro p hp t
  rw [zaD.Zvu hR hT hp,Family.inner_apply]
end SR.JP.Expression
end
section
open scoped ContDiff Topology
namespace SR.JP
open zaR zbm
lemma ZwF {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) (v:Fin 2) (g:Geometry (E:=R4) S (cvV v))
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hYg: ∀ p∈ S,g.Y p=Y (lowJet G p))
    (hCg: ∀ p∈ S,g.C p=C (lowJet G p))
    (hXg: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p))
    (hVg: ∀ p∈ S,g.V.val p=V (lowJet G p))
    (hqg: ∀ p∈ S,g.q p=q (lowJet G p))
    {b c d:Expression} (hb:b.zam O) (hc:c.zam O) (hdp:d.zam O)
    (bf cf df:Family S ℝ)
    (hbr:Expression.Represents G b bf) (hcr:Expression.Represents G c cf)
    (hdr:Expression.Represents G d df):
    ∃ U:Family S R4,
      (∀ p∈ S,average (U.val p)=0)∧
      (g.transverse.inner U.angle + bf).fluct=0∧
      (g.longitudinal.inner U.angle + cf).fluct=0∧
      ((2:ℝ) • g.transverse.inner (U.slow (cvV v)) + df).fluct=0∧
      (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ p∈ Z,bf.val p=0)→
        (∀ p∈ Z,cf.val p=0)→ (∀ p∈ Z,df.val p=0)→ ∀ p∈ Z,U.val p=0)∧
      zaD.Represents G
        (fun i=>Expression.zt8 Y C X₀ V q (EuclideanSpace.proj i) v
          (b.fluct.scale (-1)) (d.fluct.scale (-1 / 2)) (c.fluct.scale (-1))) U:=by
  have hmean (a:ℝ) (f:Family S ℝ) (p:Base) (_:p∈ S):
      average ((a • f.fluct).val p)=0:=by
    change average (fun t=>a • f.fluct.val p t)=0
    rw [zpH,f.zzH,smul_zero]
  have hbs:=Expression.zu8 (-1) (Expression.zqT hO hb)
  have hcs:=Expression.zu8 (-1) (Expression.zqT hO hc)
  have hds:=Expression.zu8 (-1 / 2) (Expression.zqT hO hdp)
  have hbr':=Expression.zGr (Expression.zOp hO hQ hb hbr) (-1)
  have hcr':=Expression.zGr (Expression.zOp hO hQ hc hcr) (-1)
  have hdr':=Expression.zGr (Expression.zOp hO hQ hdp hdr) (-1 / 2)
  obtain ⟨U,hU0,hYf,hYs,hXf,hzero,hrep⟩:=ZwH hO v g
    hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg hbs hds hcs
    ((-1:ℝ) • bf.fluct) ((-1 / 2:ℝ) • df.fluct) ((-1:ℝ) • cf.fluct)
    hbr' hdr' hcr' (hmean _ _) (hmean _ _) (hmean _ _)
  refine ⟨U,hU0,?_,?_,?_,?_,hrep⟩
  · rw [Family.zt4,hYf,Family.zqc,Family.zzG]
    module
  · rw [Family.zt4,hXf]
    module
  · rw [Family.zt4,Family.zqc,hYs,Family.zqc,Family.zzG]
    module
  · intro Z hZ hZS hbZ hcZ hdZ
    have hz (a:ℝ) (f:Family S ℝ) (hf: ∀ p∈ Z,f.val p=0):
        ∀ p∈ Z,(a • f.fluct).val p=0:=by
      intro p hp
      change a • f.fluct.val p=0
      rw [f.zXw (hf p hp),smul_zero]
    exact hzero Z hZ hZS (hz _ _ hbZ) (hz _ _ hdZ) (hz _ _ hcZ)
end SR.JP
end
section
open scoped ContDiff BigOperators
namespace SR.JP.zbq
public def zgd (dx:Fin 2) (U:ℕ→ zaD) (i:ℕ):zaD:=
  ((U (i - 1)).slow dx).add (U i).angle
public def zeG (dy:Fin 2) (U:ℕ→ zaD) (i:ℕ):zaD:=
  (U (i - 1)).slow dy
public def zjI (dx:Fin 2) (U:ℕ→ zaD) (r:ℕ):Expression:=
  Expression.ziy (Finset.Ico 1 r) (fun i=>
    (zgd dx U i).dot (zgd dx U (r - i)))
public def zkl (dx dy:Fin 2) (U:ℕ→ zaD) (r:ℕ):Expression:=
  Expression.ziy (Finset.Ico 1 r) (fun i=>
    (zgd dx U i).dot (zeG dy U (r - i)))
public def zhW (dy:Fin 2) (U:ℕ→ zaD) (r:ℕ):Expression:=
  Expression.ziy (Finset.Ico 1 r) (fun i=>
    (zeG dy U i).dot (zeG dy U (r - i)))
lemma zFi {U:ℕ→ zaD} {r i:ℕ}
    (hi:1≤ i) (hir:i < r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dx:Fin 2) (a:Fin 4):
    (zgd dx U i a).order≤ 2 * i + 2:=by
  have hp:=Expression.zm2 dx (U (i - 1) a)
  have hprev:=hU (i - 1) (by omega) a
  have hcur:=hU i hir a
  change max ((U (i - 1) a).slow dx).order ((U i a).angle).order≤ _
  rw [Expression.zMQ]
  omega
lemma zAw {U:ℕ→ zaD} {r i:ℕ}
    (hi:1≤ i) (hir:i≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dy:Fin 2) (a:Fin 4):
    (zeG dy U i a).order≤ 2 * i + 1:=by
  have hp:=Expression.zm2 dy (U (i - 1) a)
  have hprev:=hU (i - 1) (by omega) a
  exact hp.trans (by omega)
lemma ZHg {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dx:Fin 2):
    (zjI dx U r).order≤ 2 * r:=by
  apply Expression.zAv _ _ _ (by omega)
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  apply zaD.zuD (by omega)
  · intro a
    exact (zFi hi hir hU dx a).trans (by omega)
  · intro a
    exact (zFi (by omega) (by omega) hU dx a).trans (by omega)
lemma ZHh {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dx dy:Fin 2):
    (zkl dx dy U r).order≤ 2 * r:=by
  apply Expression.zAv _ _ _ (by omega)
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  apply zaD.zuD (by omega)
  · intro a
    exact (zFi hi hir hU dx a).trans (by omega)
  · intro a
    exact (zAw (by omega) (by omega) hU dy a).trans (by omega)
lemma ZHj {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dy:Fin 2):
    (zhW dy U (r + 1)).order≤ 2 * r + 1:=by
  apply Expression.zAv _ _ _ (by omega)
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  apply zaD.zuD (by omega)
  · intro a
    exact (zAw hi (by omega) hU dy a).trans (by omega)
  · intro a
    exact (zAw (by omega) (by omega) hU dy a).trans (by omega)
lemma zGs {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dx:Fin 2) (i:ℕ):
    zaD.Represents G (zgd dx U i)
      (zbm.zgd (cvV dx) W i):=
  zaD.zBn
    (zaD.zqM hO hG hQ (hUs _) (hU _) dx)
    (zaD.Zey hO hQ (hUs _) (hU _))
lemma zBq {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dy:Fin 2) (i:ℕ):
    zaD.Represents G (zeG dy U i)
      (zbm.zeG (cvV dy) W i):=
  zaD.zqM hO hG hQ (hUs _) (hU _) dy
lemma ZOV {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dx:Fin 2) (r:ℕ):
    Expression.Represents G (zjI dx U r)
      (zbm.zjI (cvV dx) W r):=by
  apply Expression.zBo
  intro i _
  exact Expression.zu1 (zGs hO hG hQ hUs hU dx i)
    (zGs hO hG hQ hUs hU dx (r - i))
lemma ZOW {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dx dy:Fin 2) (r:ℕ):
    Expression.Represents G (zkl dx dy U r)
      (zbm.zkl (cvV dx) (cvV dy) W r):=by
  apply Expression.zBo
  intro i _
  exact Expression.zu1 (zGs hO hG hQ hUs hU dx i)
    (zBq hO hG hQ hUs hU dy (r - i))
lemma ZOY {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dy:Fin 2) (r:ℕ):
    Expression.Represents G (zhW dy U r)
      (zbm.zhW (cvV dy) W r):=by
  apply Expression.zBo
  intro i _
  exact Expression.zu1 (zBq hO hG hQ hUs hU dy i)
    (zBq hO hG hQ hUs hU dy (r - i))
end SR.JP.zbq
end
section
open scoped ContDiff BigOperators
namespace SR.JP.zbq
public def zw2 (X Y:zaD) (dx dy:Fin 2) (U:ℕ→ zaD)
    (r:ℕ):Expression:=
  .add (.add (X.dot (zeG dy U r)) (Y.dot ((U (r - 1)).slow dx)))
    (zkl dx dy U r)
public def zwU (X:zaD) (dx:Fin 2) (U:ℕ→ zaD)
    (r:ℕ):Expression:=
  .add (X.dot ((U (r - 1)).slow dx)) ((zjI dx U r).scale (1 / 2))
public def zBU (dy:Fin 2) (U:ℕ→ zaD) (r:ℕ):Expression:=
  zhW dy U (r + 1)
lemma zGO {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dx:Fin 2) (i:ℕ):
    (zgd dx U i).zam O:=by
  intro a
  exact ⟨Expression.zlB hO dx (hU _ _),
    Expression.zGH hO (hU _ _)⟩
lemma zBG {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dy:Fin 2) (i:ℕ):
    (zeG dy U i).zam O:=by
  intro a
  exact Expression.zlB hO dy (hU _ _)
lemma ZR4 {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dx:Fin 2) (r:ℕ):
    (zjI dx U r).zam O:=by
  apply Expression.zsW
  intro i _
  exact zaD.zu6 (zGO hO hU dx i)
    (zGO hO hU dx (r - i))
lemma ZR5 {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dx dy:Fin 2) (r:ℕ):
    (zkl dx dy U r).zam O:=by
  apply Expression.zsW
  intro i _
  exact zaD.zu6 (zGO hO hU dx i)
    (zBG hO hU dy (r - i))
lemma Zgn {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dy:Fin 2) (r:ℕ):
    (zhW dy U r).zam O:=by
  apply Expression.zsW
  intro i _
  exact zaD.zu6 (zBG hO hU dy i)
    (zBG hO hU dy (r - i))
lemma Zgf {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) {X Y:zaD}
    (hX:X.zam O) (hY:Y.zam O) (dx dy:Fin 2) (r:ℕ):
    (zw2 X Y dx dy U r).zam O:=
  ⟨⟨zaD.zu6 hX (zBG hO hU dy r),
    zaD.zu6 hY (fun a=>Expression.zlB hO dx (hU _ a))⟩,
    ZR5 hO hU dx dy r⟩
lemma Zgd {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) {X:zaD}
    (hX:X.zam O) (dx:Fin 2) (r:ℕ):
    (zwU X dx U r).zam O:=
  ⟨zaD.zu6 hX (fun a=>Expression.zlB hO dx (hU _ a)),
    Expression.zu8 _ (ZR4 hO hU dx r)⟩
lemma Zzj {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2)
    {X Y:zaD} (hX: ∀ a,(X a).order≤ 2) (hY: ∀ a,(Y a).order≤ 2)
    (dx dy:Fin 2):
    (zw2 X Y dx dy U r).order≤ 2 * r + 1∧
      (zwU X dx U r).order≤ 2 * r + 1∧
      (zBU dy U r).order≤ 2 * r + 1:=by
  have hprev: ∀ a,((U (r - 1)).slow dx a).order≤ 2 * r + 1:=by
    intro a
    have hd:=Expression.zm2 dx (U (r - 1) a)
    have hp:=hU (r - 1) (by omega) a
    exact hd.trans (by omega)
  have hXslow:=zaD.zuD (by omega:2≤ 2 * r + 1)
    (fun a=>(hX a).trans (by omega)) hprev
  have hYslow:=zaD.zuD (by omega:2≤ 2 * r + 1)
    (fun a=>(hY a).trans (by omega)) hprev
  have hXy:=zaD.zuD (by omega:2≤ 2 * r + 1)
    (fun a=>(hX a).trans (by omega)) (zAw hr (le_refl r) hU dy)
  have hxy:=ZHh hr hU dx dy
  have hxx:=ZHg hr hU dx
  have hyy:=ZHj hr hU dy
  refine ⟨?_,?_,hyy⟩
  · change max (max _ _) _≤ _
    exact max_le (max_le hXy hYslow) (hxy.trans (by omega))
  · change max _ ((zjI dx U r).scale (1 / 2)).order≤ _
    rw [Expression.zFh]
    exact max_le hXslow (hxx.trans (by omega))
end SR.JP.zbq
end
section
open scoped ContDiff
namespace SR.JP.zbq
open Expression
public def longitudinal (X₀:LowJet→ R4) (V:LowJet→ C(zaR.Period,R4)):
    zaD:=fun a=> .coeff (fun z=>(X₀ z.1 + V z.1 (z.2:zaR.Period)) a)
public def transverse (Y:LowJet→ R4):zaD:=fun a=> .coeff (fun z=>Y z.1 a)
public def initial (V:LowJet→ C(zaR.Period,R4)):zaD:=fun a=>
  (Expression.coeff (fun z=>V z.1 (z.2:zaR.Period) a)).fluct.primitive
public def step (Y C X₀:LowJet→ R4) (V:LowJet→ C(zaR.Period,R4))
    (q:LowJet→ ℝ) (dx dy:Fin 2) (U:ℕ→ zaD) (r:ℕ):zaD:=
  fun a=>zt8 Y C X₀ V q (EuclideanSpace.proj a) dy
    ((zw2 (longitudinal X₀ V) (transverse Y) dx dy U r).fluct.scale (-1))
    ((zBU dy U r).fluct.scale (-1 / 2))
    ((zwU (longitudinal X₀ V) dx U r).fluct.scale (-1))
public def coefficients (Y C X₀:LowJet→ R4) (V:LowJet→ C(zaR.Period,R4))
    (q:LowJet→ ℝ) (dx dy:Fin 2):ℕ→ ℕ→ zaD
  | 0=>fun _=>initial V
  | n + 1=>Function.update (coefficients Y C X₀ V q dx dy n) (n + 1)
      (step Y C X₀ V q dx dy (coefficients Y C X₀ V q dx dy n) (n + 1))
lemma ZHd {Y C X₀:LowJet→ R4} {V:LowJet→ C(zaR.Period,R4)}
    {q:LowJet→ ℝ} {dx dy:Fin 2} {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (a:Fin 4):
    (step Y C X₀ V q dx dy U r a).order≤ 2 * r + 2:=by
  have hs:=Zzj hr hU
    (X:=longitudinal X₀ V) (Y:=transverse Y) (fun _=>le_refl 2) (fun _=>le_refl 2) dx dy
  let h:=(zw2 (longitudinal X₀ V) (transverse Y) dx dy U r).fluct.scale (-1)
  let j:=(zBU dy U r).fluct.scale (-1 / 2)
  let e:=(zwU (longitudinal X₀ V) dx U r).fluct.scale (-1)
  have hh:h.order≤ 2 * r + 1:=by simpa only [h,zFh,zAu] using hs.1
  have hj:j.order≤ 2 * r + 1:=by simpa only [j,zFh,zAu] using hs.2.2
  have he:e.order≤ 2 * r + 1:=by simpa only [e,zFh,zAu] using hs.2.1
  have hb:=ZzF Y C X₀ V q (EuclideanSpace.proj a) dy h j e
    (2 * r + 1) (max h.loss (max j.loss e.loss)) (by omega) hh hj he
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  exact hb.1
lemma ztz (Y C X₀:LowJet→ R4)
    (V:LowJet→ C(zaR.Period,R4)) (q:LowJet→ ℝ)
    (dx dy:Fin 2) (n i:ℕ) (a:Fin 4):
    (coefficients Y C X₀ V q dx dy n i a).order≤ 2 * i + 2:=by
  induction n generalizing i a with
  | zero=>
    change ((Expression.coeff _).fluct.primitive).order≤ _
    simp only [zMS,zAu,order]
    omega
  | succ n ih=>
    by_cases hi:i=n + 1
    · subst i
      rw [coefficients,Function.update_self]
      exact ZHd (by omega) (fun j _ a=>ih j a) a
    · rw [coefficients,Function.update_of_ne hi]
      exact ih i a
end SR.JP.zbq
end
section
open scoped ContDiff
namespace SR.JP.zbq
open zaR
lemma zsX {O:Set LowJet} {X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)}
    (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ)):
    (longitudinal X₀ V).zam O:=by
  intro a
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj a
  exact L.contDiff.comp_contDiffOn
    ((hX.comp contDiffOn_fst (fun _ hz=>hz.1)).add hV)
lemma zxR {O:Set LowJet} {Y:LowJet→ R4} (hY:ContDiffOn ℝ ∞ Y O):
    (transverse Y).zam O:=by
  intro a
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj a
  have hi:ContDiffOn ℝ ∞ (fun Q=>Y Q a) O:=
    L.contDiff.comp_contDiffOn hY
  exact hi.comp contDiffOn_fst (fun _ hz=>hz.1)
lemma ZRR {O:Set LowJet} (hO:IsOpen O) {V:LowJet→ C(Period,R4)}
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ)):
    (initial V).zam O:=by
  intro a
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj a
  have hc:(Expression.coeff (fun z=>V z.1 (z.2:Period) a)).zam O:=
    L.contDiff.comp_contDiffOn hV
  exact Expression.zBE hO (Expression.zqT hO hc)
lemma ZRZ {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {U:ℕ→ zaD} (hU: ∀ j,(U j).zam O) (dx dy:Fin 2) (r:ℕ):
    (step Y C X₀ V q dx dy U r).zam O:=by
  intro a
  apply Expression.ZRt hO hY hC hX hV hd hq hqp hcircle (EuclideanSpace.proj a) dy
  · exact Expression.zu8 _ (Expression.zqT hO
      (Zgf hO hU (zsX hX hV) (zxR hY) dx dy r))
  · exact Expression.zu8 _ (Expression.zqT hO (Zgn hO hU dy (r + 1)))
  · exact Expression.zu8 _ (Expression.zqT hO
      (Zgd hO hU (zsX hX hV) dx r))
lemma zC0 {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (dx dy:Fin 2) (n i:ℕ):
    (coefficients Y C X₀ V q dx dy n i).zam O:=by
  induction n generalizing i with
  | zero=>exact ZRR hO hV
  | succ n ih=>
    by_cases hi:i=n + 1
    · subst i
      rw [coefficients,Function.update_self]
      exact ZRZ hO hY hC hX hV hd hq hqp hcircle ih dx dy (n + 1)
    · rw [coefficients,Function.update_of_ne hi]
      exact ih i
end SR.JP.zbq
end
section
open scoped ContDiff
namespace SR.JP
open zbm zaR
namespace zaD
public def sub (R T:zaD):zaD:=fun i=>(R i).sub (T i)
lemma ZOR {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {R T:zaD} {U W:Family S R4} (hR:Represents G R U)
    (hT:Represents G T W):Represents G (R.sub T) (U - W):=by
  intro i p hp t
  simp only [sub,Expression.eval_sub,hR i p hp t,hT i p hp t,Family.sub_apply]
  rfl
end zaD
namespace zbq
public def velocity (V:LowJet→ C(Period,R4)):zaD:=
  fun a=> .coeff (fun z=>V z.1 (z.2:Period) a)
lemma zOq {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {v:Base} (g:Geometry (E:=R4) S v) (X₀:LowJet→ R4) (V:LowJet→ C(Period,R4))
    (hX: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p)) (hV: ∀ p∈ S,g.V.val p=V (lowJet G p)):
    zaD.Represents G (longitudinal X₀ V) g.longitudinal:=by
  intro i p hp t
  change (X₀ (lowJet G p) + V (lowJet G p) (t:Period)) i=_
  rw [Geometry.longitudinal,Family.add_apply,Family.zjp _ _ hp,
    hX p hp,hV p hp]
lemma zBp {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {v:Base} (g:Geometry (E:=R4) S v) (Y:LowJet→ R4)
    (hY: ∀ p∈ S,g.Y p=Y (lowJet G p)):
    zaD.Represents G (transverse Y) g.transverse:=by
  intro i p hp t
  change Y (lowJet G p) i=_
  rw [Geometry.transverse,Family.zjp _ _ hp,hY p hp]
lemma ZOT {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {v:Base} (g:Geometry (E:=R4) S v) (V:LowJet→ C(Period,R4))
    (hV: ∀ p∈ S,g.V.val p=V (lowJet G p)):
    zaD.Represents G (velocity V) g.V:=by
  intro i p hp t
  change V (lowJet G p) (t:Period) i=_
  rw [hV p hp]
lemma ZR2 {O:Set LowJet} {V:LowJet→ C(Period,R4)}
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ)):
    (velocity V).zam O:=by
  intro a
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj a
  exact L.contDiff.comp_contDiffOn hV
lemma ZOM {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O) {v:Base}
    (g:Geometry (E:=R4) S v) {V:LowJet→ C(Period,R4)}
    (hVs:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hV: ∀ p∈ S,g.V.val p=V (lowJet G p)):
    zaD.Represents G (initial V) g.initial:=by
  have hs:=ZR2 hVs
  have hv:=ZOT g V hV
  have hm:=zaD.ZOO hO hQ hs hv
  have hc:=zaD.ZOR hv hm
  have hcs:((velocity V).sub (velocity V).mean).zam O:=by
    intro a
    exact Expression.zqT hO (hs a)
  exact zaD.ZOQ hO hQ hcs hc (fun p _=>g.V.zRT p)
end zbq
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.zbq
open zbm
lemma ZOP {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {R:ℕ→ zaD} {U:ℕ→ Family S R4}
    (hRs: ∀ i,(R i).zam O) (hR: ∀ i,zaD.Represents G (R i) (U i))
    {X Y:zaD} {Xf Yf:Family S R4}
    (hX:zaD.Represents G X Xf) (hY:zaD.Represents G Y Yf)
    (dx dy:Fin 2) (r:ℕ):
    Expression.Represents G (zw2 X Y dx dy R r)
      (Xf.inner (zbm.zeG (cvV dy) U r) +
        Yf.inner ((U (r - 1)).slow (cvV dx)) +
        zbm.zkl (cvV dx) (cvV dy) U r):=
  Expression.zBn (Expression.zBn
    (Expression.zu1 hX (zBq hO hG hQ hRs hR dy r))
    (Expression.zu1 hY (zaD.zqM hO hG hQ (hRs _) (hR _) dx)))
    (ZOW hO hG hQ hRs hR dx dy r)
lemma ZON {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {R:ℕ→ zaD} {U:ℕ→ Family S R4}
    (hRs: ∀ i,(R i).zam O) (hR: ∀ i,zaD.Represents G (R i) (U i))
    {X:zaD} {Xf:Family S R4}
    (hX:zaD.Represents G X Xf) (dx:Fin 2) (r:ℕ):
    Expression.Represents G (zwU X dx R r)
      (Xf.inner ((U (r - 1)).slow (cvV dx)) +
        (1 / 2:ℝ) • zbm.zjI (cvV dx) U r):=
  Expression.zBn
    (Expression.zu1 hX (zaD.zqM hO hG hQ (hRs _) (hR _) dx))
    (Expression.zGr (ZOV hO hG hQ hRs hR dx r) (1 / 2))
lemma ZOS {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {R:ℕ→ zaD} {U:ℕ→ Family S R4}
    (hRs: ∀ i,(R i).zam O) (hR: ∀ i,zaD.Represents G (R i) (U i))
    (dy:Fin 2) (r:ℕ):
    Expression.Represents G (zBU dy R r)
      (zbm.zhW (cvV dy) U (r + 1)):=
  ZOY hO hG hQ hRs hR dy (r + 1)
end SR.JP.zbq
end
section
open scoped ContDiff Topology
namespace SR.JP
open zaR zbm
lemma ZJS {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) (v:Fin 2) (g:Geometry (E:=R4) S (cvV v))
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hYg: ∀ p∈ S,g.Y p=Y (lowJet G p))
    (hCg: ∀ p∈ S,g.C p=C (lowJet G p))
    (hXg: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p))
    (hVg: ∀ p∈ S,g.V.val p=V (lowJet G p))
    (hqg: ∀ p∈ S,g.q p=q (lowJet G p))
    (dxIndex:Fin 2) (U:ℕ→ Family S R4) (R:ℕ→ zaD) (r:ℕ) (hr:0 < r)
    (hU: ∀ i p,p∈ S→ average ((U i).val p)=0)
    (hRs: ∀ i,(R i).zam O)
    (hR: ∀ i,zaD.Represents G (R i) (U i)):
    ∃ W:ℕ→ Family S R4,
      (∀ i < r,W i=U i)∧(∀ i p,p∈ S→ average ((W i).val p)=0)∧
      (g.zfB (cvV dxIndex) W r).fluct=0∧
      (g.zfs (cvV dxIndex) W r).fluct=0∧
      (g.zdT W (r + 1)).fluct=0∧
      (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ i p,p∈ Z→ (U i).val p=0)→
        ∀ i p,p∈ Z→ (W i).val p=0)∧
      (∀ i,zaD.Represents G
        (Function.update R r (zbq.step Y C X₀ V q dxIndex v R r) i) (W i)):=by
  let dx:Base:=cvV dxIndex
  let dy:Base:=cvV v
  let b:=g.longitudinal.inner (zeG dy U r) +
    g.transverse.inner ((U (r - 1)).slow dx) + zkl dx dy U r
  let c:=g.longitudinal.inner ((U (r - 1)).slow dx) +
    (1 / 2:ℝ) • zjI dx U r
  let d:=zhW dy U (r + 1)
  let pb:=zbq.zw2 (zbq.longitudinal X₀ V)
    (zbq.transverse Y) dxIndex v R r
  let pc:=zbq.zwU (zbq.longitudinal X₀ V) dxIndex R r
  let pd:=zbq.zBU v R r
  have hlong:=zbq.zOq g X₀ V hXg hVg
  have htrans:=zbq.zBp g Y hYg
  have hpbr:Expression.Represents G pb b:=
    zbq.ZOP hO hG hQ hRs hR hlong htrans dxIndex v r
  have hpcr:Expression.Represents G pc c:=
    zbq.ZON hO hG hQ hRs hR hlong dxIndex r
  have hpdr:Expression.Represents G pd d:=
    zbq.ZOS hO hG hQ hRs hR v r
  have hpbs:pb.zam O:=zbq.Zgf hO hRs
    (zbq.zsX hX hV) (zbq.zxR hY) dxIndex v r
  have hpcs:pc.zam O:=zbq.Zgd hO hRs
    (zbq.zsX hX hV) dxIndex r
  have hpds:pd.zam O:=zbq.Zgn hO hRs v (r + 1)
  obtain ⟨u,hu0,hb,hc,hd',hzero,hurep⟩:=ZwF hO v g
    hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg
    hpbs hpcs hpds b c d hpbr hpcr hpdr
  let W:=Function.update U r u
  have hlow (i:ℕ) (hi:i < r):W i=U i:=by
    exact Function.update_of_ne (a:=i) (a':=r) (by omega) u U
  have hprev:W (r - 1)=U (r - 1):=hlow _ (by omega)
  have hcur:W r=u:=Function.update_self r u U
  have hA:zgd dx W r=(U (r - 1)).slow dx + u.angle:=by
    simp only [zgd,hprev,hcur]
  have hB:zeG dy W r=zeG dy U r:=zvz hprev
  have hB':zeG dy W (r + 1)=u.slow dy:=by
    simp only [zeG,Nat.add_sub_cancel,hcur]
  have hxx:=zQC (dx:=dx) hlow
  have hxy:=zQD (dx:=dx) (dy:=dy) hlow
  have hyy:zhW dy W (r + 1)=d:=
    zQH (fun i hi=>hlow i (by omega))
  refine ⟨W,hlow,?_,?_,?_,?_,?_,?_⟩
  · intro i p hp
    by_cases hi:i=r
    · subst i
      rw [hcur]
      exact hu0 p hp
    · rw [show W i=U i from Function.update_of_ne hi u U]
      exact hU i p hp
  · have he:g.zfB dx W r=
        (2:ℝ) • (g.longitudinal.inner u.angle + c):=by
      unfold Geometry.zfB c
      rw [hA,hxx,Family.inner_add_right]
      module
    rw [he,Family.zqc,hc,smul_zero]
  · have he:g.zfs dx W r=g.transverse.inner u.angle + b:=by
      unfold Geometry.zfs b
      rw [hA,hB,hxy,Family.inner_add_right]
      abel
    rw [he,hb]
  · change ((2:ℝ) • g.transverse.inner (zeG dy W (r + 1)) +
      zhW dy W (r + 1)).fluct=0
    rw [hB',hyy]
    exact hd'
  · intro Z hO hZO hUO i p hp
    have huO: ∀ q∈ Z,u.val q=0:=by
      apply hzero Z hO hZO
      · intro q hq
        ext t
        have hs:=(U (r - 1)).zxO hO (hUO (r - 1)) dx (hZO hq) hq
        simp only [b,Family.add_apply,Family.inner_apply,
          zQE hO hZO U hUO dy r hq,hs,
          Zjq hO hZO U hUO dx dy r hq,
          ContinuousMap.zero_apply,inner_zero_right,add_zero]
      · intro q hq
        ext t
        have hs:=(U (r - 1)).zxO hO (hUO (r - 1)) dx (hZO hq) hq
        simp only [c,Family.add_apply,Family.smul_apply,Family.inner_apply,
          hs,Zjo hO hZO U hUO dx r hq,
          ContinuousMap.zero_apply,inner_zero_right,smul_zero,add_zero]
      · intro q hq
        exact Zjr hO hZO U hUO dy (r + 1) hq
    by_cases hi:i=r
    · subst i
      rw [hcur]
      exact huO p hp
    · rw [show W i=U i from Function.update_of_ne hi u U]
      exact hUO i p hp
  · intro i
    by_cases hi:i=r
    · subst i
      rw [Function.update_self,hcur]
      exact hurep
    · rw [Function.update_of_ne hi,show W i=U i from Function.update_of_ne hi u U]
      exact hR i
end SR.JP
end
section
open scoped ContDiff Topology
namespace SR.JP
open zaR zbm
lemma ZwG {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) (v:Fin 2) (g:Geometry (E:=R4) S (cvV v))
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hYg: ∀ p∈ S,g.Y p=Y (lowJet G p))
    (hCg: ∀ p∈ S,g.C p=C (lowJet G p))
    (hXg: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p))
    (hVg: ∀ p∈ S,g.V.val p=V (lowJet G p))
    (hqg: ∀ p∈ S,g.q p=q (lowJet G p))
    (dxIndex:Fin 2) (n:ℕ):
    ∃ U:ℕ→ Family S R4,
      U 0=g.initial∧(∀ i p,p∈ S→ average ((U i).val p)=0)∧
      (g.zdT U 1).fluct=0∧
      (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ p∈ Z,g.initial.val p=0)→
        ∀ i p,p∈ Z→ (U i).val p=0)∧
      (∀ r,1≤ r→ r≤ n→
        (g.zfB (cvV dxIndex) U r).fluct=0∧
        (g.zfs (cvV dxIndex) U r).fluct=0∧
        (g.zdT U (r + 1)).fluct=0)∧
      (∀ i,zaD.Represents G
        (zbq.coefficients Y C X₀ V q dxIndex v n i) (U i)):=by
  induction n with
  | zero=>
    refine ⟨fun _=>g.initial,rfl,fun _ _ hp=>g.zYL hp,?_,?_,?_,?_⟩
    · have hz:g.zdT (fun _=>g.initial) 1=0:=by
        simp only [Geometry.zdT,zeG,zhW,
          Finset.Ico_self,Finset.sum_empty,g.zYQ,smul_zero,add_zero]
      rw [hz]
      apply Family.ext; intro p hp t
      simp only [Family.zoV,zaR.fluctuation,Family.zero_apply]
      change (0:ℝ) - average (fun _=>(0:ℝ))=0
      rw [average_const,sub_self]
    · intro Z hZ hZS hz i p hp
      exact hz p hp
    · intro r hr hn
      omega
    · intro i
      exact zbq.ZOM hO hQ g hV hVg
  | succ n ih=>
    obtain ⟨U,hinit,hU,hy₁,hsupport,hcoeff,hrep⟩:=ih
    have hRs:=zbq.zC0 hO hY hC hX hV hd hq hqp hcircle dxIndex v n
    obtain ⟨W,hlow,hW,hxx,hxy,hyy,hzero,hWrep⟩:=ZJS hO v g
      hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg
      dxIndex U (zbq.coefficients Y C X₀ V q dxIndex v n) (n + 1) (by omega) hU hRs hrep
    refine ⟨W,(hlow 0 (by omega)).trans hinit,hW,?_,?_,?_,?_⟩
    · rw [g.zHT (U:=W) (W:=U) (by omega:0 < 1)
        (fun i hi=>hlow i (by omega))]
      exact hy₁
    · intro Z hZ hZS hz
      exact hzero Z hZ hZS (hsupport Z hZ hZS hz)
    · intro r hr hn
      by_cases heq:r=n + 1
      · subst r
        exact ⟨hxx,hxy,hyy⟩
      · have hrn:r≤ n:=by omega
        obtain ⟨hx,hxy',hy⟩:=hcoeff r hr hrn
        rw [g.Zjn (fun i hi=>hlow i (by omega)),
          g.Zjp (fun i hi=>hlow i (by omega)),
          g.zHT (by omega) (fun i hi=>hlow i (by omega))]
        exact ⟨hx,hxy',hy⟩
    · exact hWrep
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP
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
lemma zgP {O:Set LowJet} {U:Set Base} {G:Base→ Space} {t:Base→ ℝ}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (ht:ContDiffOn ℝ ∞ t U) {e:Expression} (he:e.zam O):
    ContDiffOn ℝ ∞ (fun p=>e.eval G (p,t p)) U:=
  (zmJ hG hQ he).comp (contDiffOn_id.prodMk ht)
    (fun _ hp=>⟨hp,Set.mem_univ _⟩)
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
end SR.JP
end
section
open scoped ContDiff Topology
namespace SR.WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma WB.ZeQ {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    (hVU:V ⊆ U) {s C:ℝ} {m:ℕ} {f:E→ F}
    (hb:WB U s m C f):WB V s m C f:=by
  intro j hj p hp
  rw [iteratedFDerivWithin_of_isOpen j hV hp]
  have h:=hb j hj p (hVU hp)
  rwa [iteratedFDerivWithin_of_isOpen j hU (hVU hp)] at h
lemma ZX1 {U:Set E} (hU:IsOpen U) (ℓ:E→L[ℝ] ℝ)
    (c:ℝ) {z P:ℝ} (hz:0 < z) (hP:2≤ P) (hℓ:‖ℓ‖ ≤ P)
    (ht:Set.MapsTo (fun p=>ℓ p / z - c) U (Set.Icc (-1) 2)) (m:ℕ):
    WB U z m P (fun p=>ℓ p / z - c):=by
  intro j _ p hp
  rw [iteratedFDerivWithin_of_isOpen j hU hp]
  cases j with
  | zero=>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [(ht hp).1],(ht hp).2⟩).trans hP
  | succ n=>
    have hd:fderiv ℝ (fun p=>ℓ p / z - c)=fun _=>z⁻¹ • ℓ:=by
      funext q
      simp only [fderiv_sub_const]
      have he:(fun p=>ℓ p / z)= ⇑(z⁻¹ • ℓ):=by
        funext x
        simp [div_eq_mul_inv,mul_comm]
      rw [he,ContinuousLinearMap.fderiv]
    rw [← norm_iteratedFDeriv_fderiv,hd]
    cases n with
    | zero=>
      rw [norm_iteratedFDeriv_zero,pow_one]
      calc
        z * ‖z⁻¹ • ℓ‖ =‖ℓ‖ :=by
          rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hz]
          field_simp
        _≤ P:=hℓ
    | succ n=>simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,mul_zero]; linarith
end SR.WE
namespace SR.JP.Expression
open WE zaR
lemma zSZ {S:Set Base} (hS:IsOpen S) {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→
      WB S s (m + e.order) B (lowJet G)→
      ∀ (H:Base→ Period→ ℝ),
        (∀ p∈ S,∀ t:ℝ,e.eval G (p,t)=H p (t:Period))→
        WB S z m (D / s ^ e.loss)
          (fun p=>H p ((ℓ p / z:ℝ):Period)):=by
  obtain ⟨D,hD,hd⟩:=Expression.zS1 hO hK hKO
    e he m B (2 + ‖ℓ‖) hB (by linarith [norm_nonneg ℓ])
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGK hb H hR j hj p hp
  let a:ℝ:=AddCircle.equivIco 1 0 ((ℓ p / z:ℝ):Period)
  have ha:a∈ Set.Ico (0:ℝ) 1:=by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 ((ℓ p / z:ℝ):Period)).property
  have hca:(a:Period)=((ℓ p / z:ℝ):Period):=AddCircle.coe_equivIco
  let c:ℝ:=ℓ p / z - a
  let t:Base→ ℝ:=fun q=>ℓ q / z - c
  have hcz:(c:Period)=0:=by
    rw [show c=ℓ p / z - a from rfl,AddCircle.coe_sub,hca,sub_self]
  have hct (q:Base):(t q:Period)=((ℓ q / z:ℝ):Period):=by
    rw [show t q=ℓ q / z - c from rfl,AddCircle.coe_sub,hcz,sub_zero]
  have ht:ContDiff ℝ ∞ t:=(ℓ.contDiff.div_const z).sub contDiff_const
  let V:Set Base:=(S:Set Base) ∩ t ⁻¹' Set.Ioo (-1) 2
  have hV:IsOpen V:=hS.inter (isOpen_Ioo.preimage ht.continuous)
  have hVS:V ⊆ S:=Set.inter_subset_left
  have hpV:p∈ V:=by
    refine ⟨hp,?_⟩
    change -1 < ℓ p / z - (ℓ p / z - a)∧ℓ p / z - (ℓ p / z - a) < 2
    constructor <;> linarith [ha.1,ha.2]
  have htV:Set.MapsTo t V (Set.Icc (-1) 2):=fun _ hx=>⟨hx.2.1.le,hx.2.2.le⟩
  have hbt:=ZX1 hV ℓ c hz (by linarith [norm_nonneg ℓ])
    (by linarith:‖ℓ‖ ≤ 2 + ‖ℓ‖) htV m
  have hh:=hd V hV G t s z hz hzs hs1 hG ht.contDiffOn
    (fun _ hx=>hGK (hVS hx)) htV (hb.ZeQ hS hV hVS) hbt
  have heq:(fun q=>e.eval G (q,t q))=ᶠ[𝓝 p]
      (fun q=>H q ((ℓ q / z:ℝ):Period)):=by
    filter_upwards [hS.mem_nhds hp] with q hq
    rw [hR q hq (t q),hct q]
  have hjet:=(heq.iteratedFDeriv ℝ j).self_of_nhds
  have h:=hh j hj p hpV
  rw [iteratedFDerivWithin_of_isOpen j hV hpV,hjet] at h
  rwa [iteratedFDerivWithin_of_isOpen j hS hp]
end SR.JP.Expression
namespace SR.JP.zaD
open zbm WE zaR
lemma ZoK {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (R:zaD) (hRs:R.zam O) (i:Fin 4)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→
      WB S s (m + (R i).order) B (lowJet G)→
      ∀ (U:Family S R4),Represents G R U→
        WB S z m (D / s ^ (R i).loss)
          (fun p=>U.zbc ℓ z p i):=by
  obtain ⟨D,hD,hd⟩:=Expression.zSZ S.isOpen hO hK hKO
    (R i) (hRs i) ℓ m B hB
  exact ⟨D,hD,fun G s z hz hzs hs1 hG hGK hb U hR=>
    hd G s z hz hzs hs1 hG hGK hb (fun p t=>U.val p t i) (hR i)⟩
end SR.JP.zaD
end
section
open scoped ContDiff BigOperators
namespace SR.JP.zaD
open zbm WE
lemma zJa {ι:Type*} [Fintype ι]
    {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (R:ι→ zaD) (hRs: ∀ a,(R a).zam O)
    (N d:ℕ) (hN: ∀ a i,(R a i).order≤ N) (hd: ∀ a i,(R a i).loss≤ d)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→ WB S s (m + N) B (lowJet G)→
      ∀ (U:ι→ Family S R4),(∀ a,Represents G (R a) (U a))→ ∀ a,
        WB S z m (D / s ^ d) ((U a).zbc ℓ z):=by
  classical
  have hex:=fun a:ι × Fin 4=>ZoK (S:=S) hO hK hKO (R a.1) (hRs a.1) a.2 ℓ m B hB
  choose C hC hc using hex
  let C₀:ℝ:= ∑ a:ι × Fin 4,C a
  let L:(Fin 4→ ℝ)→L[ℝ] R4:=(EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap
  refine ⟨‖L‖ * C₀,mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun a _=>hC a),?_⟩
  intro G s z hz hzs hs1 hG hGK hb U hrep a
  have hs:0 < s:=hz.trans_le hzs
  have hcoord (i:Fin 4):
      WB S z m (C₀ / s ^ d) (fun p=>(U a).zbc ℓ z p i):=by
    have hi:=hc (a,i) G s z hz hzs hs1 hG hGK
      (hb.zaH (Nat.add_le_add_left (hN a i) m)) (U a) (hrep a)
    apply hi.mono_const
    calc
      C (a,i) / s ^ (R a i).loss≤ C (a,i) / s ^ d:=
        div_le_div_of_nonneg_left (hC _) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 (hd a i))
      _≤ C₀ / s ^ d:=div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun b _=>hC b) (Finset.mem_univ (a,i))) (pow_nonneg hs.le _)
  have hsmooth (i:Fin 4):ContDiffOn ℝ ∞ (fun p=>(U a).zbc ℓ z p i) S:=
    (show R4→L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp_contDiffOn ((U a).zlX ℓ z)
  have hp:=WB.pi S.isOpen.uniqueDiffOn hz
    (div_nonneg (Finset.sum_nonneg fun b _=>hC b) (pow_nonneg hs.le _)) hsmooth hcoord
  have hp':=hp.linear S.isOpen.uniqueDiffOn hz.le (contDiffOn_pi.mpr hsmooth) L
  have heq:(L ∘ fun p i=>(U a).zbc ℓ z p i)=(U a).zbc ℓ z:=by
    funext p
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm_apply_apply _
  rw [heq] at hp'
  convert hp' using 1
  ring
lemma ZoP {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (R:ℕ→ zaD) (L N d:ℕ)
    (hRs: ∀ i < L,(R i).zam O)
    (hN: ∀ i < L,∀ a,(R i a).order≤ N)
    (hd: ∀ i < L,∀ a,(R i a).loss≤ d)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→ WB S s (m + N) B (lowJet G)→
      ∀ (F:Base→ R4) (U:ℕ→ Family S R4),
        (∀ i < L,Represents G (R i) (U i))→
        WB S z m (D * z / s ^ d)
          (fun p=>zbp F U ℓ L z p - F p):=by
  obtain ⟨C,hC,hc⟩:=zJa hO hK hKO
    (fun i:Fin L=>R i) (fun i=>hRs i i.isLt) N d
    (fun i=>hN i i.isLt) (fun i=>hd i i.isLt) ℓ m B hB
  refine ⟨L * C,mul_nonneg (Nat.cast_nonneg _) hC,?_⟩
  intro G s z hz hzs hs1 hG hGK hb F U hrep
  have hs:0 < s:=hz.trans_le hzs
  have hz1:z≤ 1:=hzs.trans hs1
  have hbU: ∀ i < L,WB S z m (C / s ^ d) ((U i).zbc ℓ z):=by
    intro i hi
    exact hc G s z hz hzs hs1 hG hGK hb (fun j:Fin L=>U j)
      (fun j=>hrep j j.isLt) ⟨i,hi⟩
  have hterm (i:ℕ) (hi:i∈ Finset.range L):
      WB S z m (z * (C / s ^ d))
        (fun p=>z ^ (i + 1) • (U i).zbc ℓ z p):=by
    have hh:=(hbU i (Finset.mem_range.mp hi)).const_smul S.isOpen.uniqueDiffOn
      ((U i).zlX ℓ z) (z ^ (i + 1))
    apply hh.mono_const
    rw [abs_of_nonneg (pow_nonneg hz.le _)]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg hC (pow_nonneg hs.le _))
    simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 (by omega:1≤ i + 1)
  have hh:=WB.finset_sum S.isOpen.uniqueDiffOn hz.le (Finset.range L)
    (fun _=>z * (C / s ^ d))
    (fun i p=>z ^ (i + 1) • (U i).zbc ℓ z p)
    (fun i _=>(contDiffOn_const (c:=z ^ (i + 1))).smul ((U i).zlX ℓ z)) hterm
  have heq:(fun p=>zbp F U ℓ L z p - F p)=
      (fun p=> ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z p):=by
    funext p
    simp only [zbp,add_sub_cancel_left]
  rw [heq]
  convert hh using 1
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring
end SR.JP.zaD
end
section
open scoped ContDiff
namespace SR.JP
open zbm zaR WE
namespace zaD
public def zWT (R:ℕ→ zaD) (L:ℕ):ℕ:=
  (Finset.range L).sup (fun i=>Finset.univ.sup (fun a=>(R i a).loss))
lemma ZD6 (R:ℕ→ zaD) {i L:ℕ} (hi:i < L) (a:Fin 4):
    (R i a).loss≤ zWT R L:=
  (Finset.le_sup (f:=fun a=>(R i a).loss) (Finset.mem_univ a)).trans
    (Finset.le_sup (f:=fun i=>Finset.univ.sup (fun a=>(R i a).loss)) (Finset.mem_range.mpr hi))
end zaD
lemma ZvX {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (dx dy:Fin 2) (n:ℕ) (ℓ:Base→L[ℝ] ℝ)
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hdet: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (g:Geometry (E:=R4) S (cvV dy)),
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) S K→
      (∀ p∈ S,g.Y p=Y (lowJet G p))→
      (∀ p∈ S,g.C p=C (lowJet G p))→
      (∀ p∈ S,g.X₀ p=X₀ (lowJet G p))→
      (∀ p∈ S,g.V.val p=V (lowJet G p))→
      (∀ p∈ S,g.q p=q (lowJet G p))→
      ∃ U:ℕ→ Family S R4,
        U 0=g.initial∧(∀ i p,p∈ S→ average ((U i).val p)=0)∧
        (g.zdT U 1).fluct=0∧
        (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ p∈ Z,g.initial.val p=0)→
          ∀ i p,p∈ Z→ (U i).val p=0)∧
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV dx) U r).fluct=0∧
          (g.zfs (cvV dx) U r).fluct=0∧
          (g.zdT U (r + 1)).fluct=0)∧
        (∀ i,zaD.Represents G
          (zbq.coefficients Y C X₀ V q dx dy n i) (U i))∧
        ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
          WB S s (m + (2 * n + 2)) B (lowJet G)→ ∀ F:Base→ R4,
          WB S z m (D * z / s ^ d)
            (fun p=>zbp F U ℓ (n + 1) z p - F p):=by
  let R:=zbq.coefficients Y C X₀ V q dx dy n
  let d:=zaD.zWT R (n + 1)
  have hRs: ∀ i,(R i).zam O:=
    zbq.zC0 hO hY hC hX hV hdet hq hqp hcircle dx dy n
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hbound⟩:=zaD.ZoP (S:=S)
    hO hK hKO R (n + 1) (2 * n + 2) d (fun i _=>hRs i)
    (fun i hi a=>(zbq.ztz Y C X₀ V q dx dy n i a).trans (by omega))
    (fun i hi a=>zaD.ZD6 R hi a) ℓ m B hB
  refine ⟨D,hD,?_⟩
  intro G g hG hGK hYg hCg hXg hVg hqg
  have hQ:Set.MapsTo (lowJet G) S O:=fun _ hp=>hKO (hGK hp)
  obtain ⟨U,hinit,hmean,hy,hsupport,hcancel,hrep⟩:=
    ZwG hO dy g hY hC hX hV hdet hq hqp hcircle
      hG hQ hYg hCg hXg hVg hqg dx n
  refine ⟨U,hinit,hmean,hy,hsupport,hcancel,hrep,?_⟩
  intro s z hz hzs hs1 hb F
  exact hbound G s z hz hzs hs1 hG hGK hb F U (fun i _=>hrep i)
end SR.JP
end
section
open Set
open scoped ContDiff
namespace SR.SV
open RM JP zaE zbm
open zaR WE
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
public def yData (J:LowJet):Euclidean:=zaE.toEuclidean (slot 2 J)
public def cData (J:LowJet):Euclidean:=zaE.toEuclidean (slot 6 J)
public def xData (J:LowJet):Euclidean:=zaE.toEuclidean (tangent J)
public def zf5 (n:ℕ):ℕ→ zaD:=
  zbq.coefficients yData cData xData l.ziK l.q 0 1 n
lemma zvA:ContDiffOn ℝ ∞ yData O:=
  (zaE.toEuclidean.contDiff.comp (zjG 2)).contDiffOn
lemma zIx:ContDiffOn ℝ ∞ cData O:=
  (zaE.toEuclidean.contDiff.comp (zjG 6)).contDiffOn
include l in
lemma zvy:ContDiffOn ℝ ∞ xData O:=
  zaE.toEuclidean.contDiff.comp_contDiffOn l.zGK
lemma ZlV {S:TopologicalSpace.Opens JP.Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGK:MapsTo (lowJet G) S K),
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ A:Set JP.Base,IsClosed A→ A ⊆ S→
        (∀ p∈ S,p ∉ A→ ∀ t,l.velocity (lowJet G p,t)=normal (lowJet G p))→
      ∃ U:ℕ→ Family S Euclidean,
        U 0=g.initial∧(∀ i p,p∈ S→ average ((U i).val p)=0)∧
        (∀ i,ContDiff ℝ ∞ (fun z:JP.Base × ℝ=>(U i).val z.1 (z.2:Period)))∧
        (∀ i p,p ∉ A→ (U i).val p=0)∧
        (g.zdT U 1).fluct=0∧
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r + 1)).fluct=0)∧
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))∧
        ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
          WB S s (m + (2 * n + 2)) B (lowJet G)→
          WB S z m (D * z / s ^ d)
            (fun p=>zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n + 1) z p - zaE.toEuclidean (G p)):=by
  obtain ⟨d,hd⟩:=ZvX (S:=S) O.isOpen hK hKO 0 1 n ℓ
    zvA zIx (zvy l) l.zp6
    (fun J hJ=>by rw [yData,cData,zEu]; exact l.gram_ne J hJ)
    l.smoothQ (fun _ hJ=>l.q_pos hJ) (fun _ hJ=>l.zzu hJ)
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hcoeff⟩:=hd m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK g A hA hAS hz
  obtain ⟨U,hinit,hmean,hy,hsupport,hc,hrep,hb⟩:=hcoeff G g hG hGK
    (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    (fun _ hp=>l.zr4 hG (fun _ hp=>hKO (hGK hp)) hp) (fun _ _=>rfl)
  have hzero: ∀ i p,p∈ S→ p ∉ A→ (U i).val p=0:=by
    intro i p hp hpA
    exact hsupport ((S:Set JP.Base) ∩ Aᶜ)
      (S.isOpen.inter hA.isOpen_compl) inter_subset_left
      (fun q hq=>l.ZzO hG (fun _ hp=>hKO (hGK hp)) hq.1 (hz q hq.1 hq.2))
      i p ⟨hp,hpA⟩
  refine ⟨U,hinit,hmean,?_,?_,hy,hc,hrep,?_⟩
  · exact fun i=>(U i).zGL hA hAS (hzero i)
  · intro i p hp
    by_cases hpS:p∈ S
    · exact hzero i p hpS hp
    · exact (U i).outside hpS
  · intro s z hz hzs hs1 hbound
    exact hb s z hz hzs hs1 hbound (fun q=>zaE.toEuclidean (G q))
end Loop
end SR.SV
end
section
open scoped BigOperators
namespace SR.zbm
open zaR
open SR.zbz (zio zsn
  zuw zso zkj
  zyl zpy zxJ)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
public def zkK (n r:ℕ) (a b:ℕ→ Family O E):Family O ℝ:=
  ∑ i∈ Finset.range (n + 1),∑ j∈ Finset.range (n + 1),
    if i + j=r then (a i).inner (b j) else 0
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zAj (n r:ℕ) (a b:ℕ→ Family O E) (p:A) (t:Period):
    (zkK n r a b).val p t=
      (zio n (fun i=>(a i).val p t) (fun i=>(b i).val p t)).coeff r:=by
  simp only [zkK,Family.sum_apply,zio,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with h
  · simp only [h,Family.inner_apply,Polynomial.coeff_monomial_same]
  · simp only [Polynomial.coeff_monomial,h,ite_false,Family.zero_apply]
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
public def zpz (dx:A) (U:ℕ→ Family O E) (L r:ℕ):Family O ℝ:=
  zkK L r (g.zge dx U L) (g.zge dx U L)
public def zot (dx:A) (U:ℕ→ Family O E) (L r:ℕ):Family O ℝ:=
  zkK L r (g.zge dx U L) (g.zgz U)
public def zpA (U:ℕ→ Family O E) (L r:ℕ):Family O ℝ:=
  zkK L r (g.zgz U) (g.zgz U)
lemma ZvW (dx:A) (L:ℕ):
    ∃ U:ℕ→ Family O E,
      U 0=g.initial∧(∀ i p,p∈ O→ average ((U i).val p)=0)∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,g.initial.val p=0)→
        ∀ i p,p∈ Z→ (U i).val p=0)∧
      ∀ r,0 < r→ r < L→ ∀ p t,
        (g.zpz dx U L r).val p t=average ((g.zfB dx U r).val p)∧
        (g.zot dx U L r).val p t=average ((g.zfs dx U r).val p)∧
        (g.zpA U L r).val p t=average ((g.zdT U r).val p):=by
  obtain ⟨U,hinit,hU,hy₁,hsupport,hcoeff⟩:=g.zWq dx L
  refine ⟨U,hinit,hU,hsupport,?_⟩
  intro r hr hL p t
  obtain ⟨hx,hxy,_⟩:=hcoeff r hr (by omega)
  have hy:(g.zdT U r).fluct=0:=by
    by_cases he:r=1
    · simpa only [he] using hy₁
    · have hprev:=(hcoeff (r - 1) (by omega) (by omega)).2.2
      simpa only [Nat.sub_add_cancel (by omega:1≤ r)] using hprev
  have mean_eq (f:Family O ℝ) (hf:f.fluct=0):f.val p t=average (f.val p):=by
    have ht:=congrArg (fun w:Family O ℝ=>w.val p t) hf
    simp only [Family.zoV,fluctuation,Family.zero_apply] at ht
    exact sub_eq_zero.mp ht
  change (zkK L r _ _).val p t=_∧
    (zkK L r _ _).val p t=_∧
    (zkK L r _ _).val p t=_
  simp only [zAj]
  exact ⟨(g.zQB dx U hr hL p t).trans (mean_eq _ hx),
    (g.zHR dx U hr hL p t).trans (mean_eq _ hxy),
    (g.zQG U hr (by omega) p t).trans (mean_eq _ hy)⟩
end Geometry
end SR.zbm
end
section
open scoped ContDiff BigOperators
namespace SR.JP.zbq
open zbm
public def zzC (L r:ℕ) (X Y:ℕ→ zaD):Expression:=
  Expression.ziy (Finset.range (L + 1)) (fun i=>
    Expression.ziy (Finset.range (L + 1)) (fun j=>
      if i + j=r then (X i).dot (Y j) else .coeff (fun _=>0)))
lemma zO1 {O:Set LowJet} {X Y:ℕ→ zaD}
    (hX: ∀ i,(X i).zam O) (hY: ∀ i,(Y i).zam O) (L r:ℕ):
    (zzC L r X Y).zam O:=by
  apply Expression.zsW
  intro i _
  apply Expression.zsW
  intro j _
  split_ifs
  · exact zaD.zu6 (hX i) (hY j)
  · exact contDiffOn_const
lemma Zbj {X Y:ℕ→ zaD} {L N:ℕ} (hN:2≤ N)
    (hX: ∀ i≤ L,∀ a,(X i a).order≤ N)
    (hY: ∀ i≤ L,∀ a,(Y i a).order≤ N) (r:ℕ):
    (zzC L r X Y).order≤ N:=by
  apply Expression.zAv _ _ _ hN
  intro i hi
  apply Expression.zAv _ _ _ hN
  intro j hj
  split_ifs
  · exact zaD.zuD hN
      (hX i (by simpa using Finset.mem_range.mp hi))
      (hY j (by simpa using Finset.mem_range.mp hj))
  · exact hN
lemma Zez {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {X Y:ℕ→ zaD} {A B:ℕ→ Family S R4}
    (hX: ∀ i,zaD.Represents G (X i) (A i))
    (hY: ∀ i,zaD.Represents G (Y i) (B i)) (L r:ℕ):
    Expression.Represents G (zzC L r X Y) (zkK L r A B):=by
  apply Expression.zBo
  intro i _
  apply Expression.zBo
  intro j _
  split_ifs
  · exact Expression.zu1 (hX i) (hY j)
  · intro p _ t
    rfl
public def zge (X:zaD) (dx:Fin 2) (U:ℕ→ zaD) (L i:ℕ):
    zaD:=
  if i=0 then X else if i=L then (U (i - 1)).slow dx else zgd dx U i
public def zgz (Y:zaD) (dy:Fin 2) (U:ℕ→ zaD) (i:ℕ):
    zaD:=if i=0 then Y else zeG dy U i
lemma ZR3 {O:Set LowJet} (hO:IsOpen O) {X:zaD}
    {U:ℕ→ zaD} (hX:X.zam O) (hU: ∀ i,(U i).zam O)
    (dx:Fin 2) (L i:ℕ):(zge X dx U L i).zam O:=by
  unfold zge
  split_ifs
  · exact hX
  · intro a
    exact Expression.zlB hO dx (hU _ a)
  · exact zGO hO hU dx i
lemma ZR6 {O:Set LowJet} (hO:IsOpen O) {Y:zaD}
    {U:ℕ→ zaD} (hY:Y.zam O) (hU: ∀ i,(U i).zam O)
    (dy:Fin 2) (i:ℕ):(zgz Y dy U i).zam O:=by
  unfold zgz
  split_ifs
  · exact hY
  · exact zBG hO hU dy i
lemma ZOU {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) S O) {dy:Base} (g:Geometry (E:=R4) S dy)
    {X:zaD} {U:ℕ→ zaD} {W:ℕ→ Family S R4}
    (hX:zaD.Represents G X g.longitudinal)
    (hUs: ∀ i,(U i).zam O) (hU: ∀ i,zaD.Represents G (U i) (W i))
    (dx:Fin 2) (L i:ℕ):
    zaD.Represents G (zge X dx U L i) (g.zge (cvV dx) W L i):=by
  unfold zge Geometry.zge
  split_ifs
  · exact hX
  · exact zaD.zqM hO hG hQ (hUs _) (hU _) dx
  · exact zGs hO hG hQ hUs hU dx i
lemma ZOX {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) S O) (dy:Fin 2) (g:Geometry (E:=R4) S (cvV dy))
    {Y:zaD} {U:ℕ→ zaD} {W:ℕ→ Family S R4}
    (hY:zaD.Represents G Y g.transverse)
    (hUs: ∀ i,(U i).zam O) (hU: ∀ i,zaD.Represents G (U i) (W i)) (i:ℕ):
    zaD.Represents G (zgz Y dy U i) (g.zgz W i):=by
  unfold zgz Geometry.zgz
  split_ifs
  · exact hY
  · exact zBq hO hG hQ hUs hU dy i
lemma ZHf {X:zaD} {U:ℕ→ zaD} {L:ℕ}
    (hL:1≤ L) (hX: ∀ a,(X a).order≤ 2)
    (hU: ∀ j < L,∀ a,(U j a).order≤ 2 * j + 2) (dx:Fin 2) {i:ℕ} (hi:i≤ L) (a:Fin 4):
    (zge X dx U L i a).order≤ 2 * L + 1:=by
  unfold zge
  split_ifs with hi0 hiL
  · exact (hX a).trans (by omega)
  · have hprev:=hU (i - 1) (by omega) a
    have hh:=Expression.zm2 dx (U (i - 1) a)
    change ((U (i - 1) a).slow dx).order≤ _
    omega
  · exact (zFi (by omega) (by omega) hU dx a).trans (by omega)
lemma ZHi {Y:zaD} {U:ℕ→ zaD} {L:ℕ}
    (hL:1≤ L) (hY: ∀ a,(Y a).order≤ 2)
    (hU: ∀ j < L,∀ a,(U j a).order≤ 2 * j + 2) (dy:Fin 2) {i:ℕ} (hi:i≤ L) (a:Fin 4):
    (zgz Y dy U i a).order≤ 2 * L + 1:=by
  unfold zgz
  split_ifs with hi0
  · exact (hY a).trans (by omega)
  · exact (zAw (by omega) hi hU dy a).trans (by omega)
end SR.JP.zbq
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Expression
open zbm WE
lemma ZpM {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→ WB S s (m + e.order) B (lowJet G)→
      ∀ (U:Family S ℝ),Represents G e U→
        WB S z m (D / s ^ e.loss) (U.zbc ℓ z):=by
  obtain ⟨D,hD,hd⟩:=zSZ S.isOpen hO hK hKO e he ℓ m B hB
  exact ⟨D,hD,fun G s z hz hzs hs1 hG hGK hb U hR=>
    hd G s z hz hzs hs1 hG hGK hb (fun p t=>U.val p t) hR⟩
lemma ZpU {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (R:ℕ→ Expression) (hRs: ∀ r,(R r).zam O) (L T N d:ℕ)
    (hN: ∀ r∈ Finset.Ico L T,(R r).order≤ N)
    (hd: ∀ r∈ Finset.Ico L T,(R r).loss≤ d)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→ WB S s (m + N) B (lowJet G)→
      ∀ (U:ℕ→ Family S ℝ),(∀ r∈ Finset.Ico L T,Represents G (R r) (U r))→
        WB S z m (D * z ^ L / s ^ d)
          (fun p=> ∑ r∈ Finset.Ico L T,z ^ r * (U r).zbc ℓ z p):=by
  classical
  have hex:=fun r=>ZpM (S:=S) hO hK hKO (R r) (hRs r) ℓ m B hB
  choose C hC hc using hex
  refine ⟨∑ r∈ Finset.Ico L T,C r,Finset.sum_nonneg (fun r _=>hC r),?_⟩
  intro G s z hz hzs hs1 hG hGK hb U hrep
  have hs:0 < s:=hz.trans_le hzs
  have hz1:z≤ 1:=hzs.trans hs1
  have hterm (r:ℕ) (hr:r∈ Finset.Ico L T):
      WB S z m (C r * z ^ L / s ^ d)
        (fun p=>z ^ r • (U r).zbc ℓ z p):=by
    have hh:=hc r G s z hz hzs hs1 hG hGK
      (hb.zaH (Nat.add_le_add_left (hN r hr) m)) (U r) (hrep r hr)
    have hh':WB S z m (C r / s ^ d) ((U r).zbc ℓ z):=
      hh.mono_const (div_le_div_of_nonneg_left (hC r) (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (hd r hr)))
    have hmul:=hh'.const_smul S.isOpen.uniqueDiffOn ((U r).zlX ℓ z) (z ^ r)
    apply hmul.mono_const
    rw [abs_of_nonneg (pow_nonneg hz.le _)]
    calc
      z ^ r * (C r / s ^ d)≤ z ^ L * (C r / s ^ d):=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hz.le hz1 (Finset.mem_Ico.mp hr).1)
          (div_nonneg (hC r) (pow_nonneg hs.le _))
      _=C r * z ^ L / s ^ d:=by ring
  have hh:=WB.finset_sum S.isOpen.uniqueDiffOn hz.le (Finset.Ico L T)
    (fun r=>C r * z ^ L / s ^ d) (fun r p=>z ^ r • (U r).zbc ℓ z p)
    (fun r _=>(contDiffOn_const (c:=z ^ r)).smul ((U r).zlX ℓ z)) hterm
  have heq:(∑ r∈ Finset.Ico L T,C r * z ^ L / s ^ d)=
      (∑ r∈ Finset.Ico L T,C r) * z ^ L / s ^ d:=by
    rw [← Finset.sum_div,← Finset.sum_mul]
  rw [heq] at hh
  simpa only [smul_eq_mul] using hh
end SR.JP.Expression
end
section
open scoped ContDiff
namespace SR.JP.zbq
open zbm WE
lemma ZoQ {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (X Y:ℕ→ zaD) (hXs: ∀ i,(X i).zam O)
    (hYs: ∀ i,(Y i).zam O) (L N:ℕ) (hN:2≤ N)
    (hX: ∀ i≤ L,∀ a,(X i a).order≤ N)
    (hY: ∀ i≤ L,∀ a,(Y i a).order≤ N) (ℓ:Base→L[ℝ] ℝ):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) S K→
      WB S s (m + N) B (lowJet G)→
      ∀ (A B:ℕ→ Family S R4),
        (∀ i,zaD.Represents G (X i) (A i))→
        (∀ i,zaD.Represents G (Y i) (B i))→
        WB S z m (D * z ^ L / s ^ d)
          (fun p=> ∑ r∈ Finset.Ico L (2 * L + 1),
            z ^ r * (zkK L r A B).zbc ℓ z p):=by
  let R:=fun r=>zzC L r X Y
  let d:=(Finset.Ico L (2 * L + 1)).sup (fun r=>(R r).loss)
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hb⟩:=Expression.ZpU (S:=S) hO hK hKO R
    (fun r=>zO1 hXs hYs L r) L (2 * L + 1) N d
    (fun r _=>Zbj hN hX hY r)
    (fun r hr=>Finset.le_sup (f:=fun r=>(R r).loss) hr) ℓ m B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGK hGb A B hA hB
  exact hb G s z hz hzs hs1 hG hGK hGb (fun r=>zkK L r A B)
    (fun r _=>Zez hA hB L r)
end SR.JP.zbq
end
section
open scoped ContDiff
namespace SR.JP.zbq
open zbm WE
public def zxV (X Y:zaD) (R:ℕ→ zaD)
    (dx dy:Fin 2) (L:ℕ) (b:Bool):ℕ→ zaD:=
  if b then zge X dx R L else zgz Y dy R
public def zvh {S:TopologicalSpace.Opens Base} {dy:Base}
    (g:Geometry (E:=R4) S dy) (U:ℕ→ Family S R4) (dx:Base) (L:ℕ)
    (b:Bool):ℕ→ Family S R4:=
  if b then g.zge dx U L else g.zgz U
lemma zBF {O:Set LowJet} (hO:IsOpen O)
    {X Y:zaD} {R:ℕ→ zaD}
    (hX:X.zam O) (hY:Y.zam O) (hR: ∀ i,(R i).zam O)
    (dx dy:Fin 2) (L:ℕ) (b:Bool) (i:ℕ):
    (zxV X Y R dx dy L b i).zam O:=by
  cases b
  · exact ZR6 hO hY hR dy i
  · exact ZR3 hO hX hR dx L i
lemma zMU {X Y:zaD} {R:ℕ→ zaD} {L:ℕ}
    (hL:1≤ L) (hX: ∀ a,(X a).order≤ 2) (hY: ∀ a,(Y a).order≤ 2)
    (hR: ∀ j < L,∀ a,(R j a).order≤ 2 * j + 2)
    (dx dy:Fin 2) (b:Bool) {i:ℕ} (hi:i≤ L) (a:Fin 4):
    (zxV X Y R dx dy L b i a).order≤ 2 * L + 1:=by
  cases b
  · exact ZHi hL hY hR dy hi a
  · exact ZHf hL hX hR dx hi a
lemma zOr {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) S O) (dx dy:Fin 2)
    (g:Geometry (E:=R4) S (cvV dy))
    {X Y:zaD} {R:ℕ→ zaD} {U:ℕ→ Family S R4}
    (hX:zaD.Represents G X g.longitudinal)
    (hY:zaD.Represents G Y g.transverse)
    (hRs: ∀ i,(R i).zam O) (hR: ∀ i,zaD.Represents G (R i) (U i))
    (L:ℕ) (b:Bool) (i:ℕ):
    zaD.Represents G (zxV X Y R dx dy L b i)
      (zvh g U (cvV dx) L b i):=by
  cases b
  · exact ZOX hO hG hQ dy g hY hRs hR i
  · exact ZOU hO hG hQ g hX hRs hR dx L i
lemma ZpV {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (X Y:zaD) (R:ℕ→ zaD)
    (hXs:X.zam O) (hYs:Y.zam O) (hRs: ∀ i,(R i).zam O)
    (L:ℕ) (hL:1≤ L) (hX: ∀ a,(X a).order≤ 2) (hY: ∀ a,(Y a).order≤ 2)
    (hR: ∀ j < L,∀ a,(R j a).order≤ 2 * j + 2)
    (dx dy:Fin 2) (b c:Bool) (ℓ:Base→L[ℝ] ℝ):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) S K→
      WB S s (m + (2 * L + 1)) B (lowJet G)→
      ∀ (g:Geometry (E:=R4) S (cvV dy)) (U:ℕ→ Family S R4),
        zaD.Represents G X g.longitudinal→
        zaD.Represents G Y g.transverse→
        (∀ i,zaD.Represents G (R i) (U i))→
        WB S z m (D * z ^ L / s ^ d)
          (fun p=> ∑ r∈ Finset.Ico L (2 * L + 1),z ^ r *
            (zkK L r (zvh g U (cvV dx) L b)
              (zvh g U (cvV dx) L c)).zbc ℓ z p):=by
  obtain ⟨d,hd⟩:=ZoQ (S:=S) hO hK hKO
    (zxV X Y R dx dy L b) (zxV X Y R dx dy L c)
    (zBF hO hXs hYs hRs dx dy L b)
    (zBF hO hXs hYs hRs dx dy L c) L (2 * L + 1) (by omega)
    (fun i hi a=>zMU hL hX hY hR dx dy b hi a)
    (fun i hi a=>zMU hL hX hY hR dx dy c hi a) ℓ
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hb⟩:=hd m B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGK hGb g U hXg hYg hrep
  have hQ:Set.MapsTo (lowJet G) S O:=fun _ hp=>hKO (hGK hp)
  exact hb G s z hz hzs hs1 hG hGK hGb _ _
    (zOr hO hG hQ dx dy g hXg hYg hRs hrep L b)
    (zOr hO hG hQ dx dy g hXg hYg hRs hrep L c)
end SR.JP.zbq
end
section
open scoped BigOperators ContDiff
namespace SR.zbm
open zaR
open SR.zbz (zio zsn
  zuw zso zkj
  zyl zpy zxJ)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZcW (dx:A) (U:ℕ→ Family O E) (L:ℕ)
    {p:A} (hpO:p∈ O) (t:Period):
    (g.zpz dx U L 0).val p t=inner ℝ (g.X₀ p) (g.X₀ p) + g.q p∧
    (g.zot dx U L 0).val p t=inner ℝ (g.X₀ p) (g.Y p)∧
    (g.zpA U L 0).val p t=inner ℝ (g.Y p) (g.Y p):=by
  have hp:=g.perpX₀ p hpO _ (g.V_mem p hpO t)
  have hy:=g.perpY p hpO _ (g.V_mem p hpO t)
  have hp':inner ℝ (g.V.val p t) (g.X₀ p)=0:=by
    rw [real_inner_comm]
    exact hp
  have hy':inner ℝ (g.V.val p t) (g.Y p)=0:=by
    rw [real_inner_comm]
    exact hy
  simp only [zpz,zot,zpA,zAj,
    zuw (Nat.zero_le L),Finset.sum_range_one,Nat.sub_zero,
    zHP,zHS,longitudinal,transverse,Family.add_apply,
    Family.zjp _ _ hpO,inner_add_left,inner_add_right,hp,hp',hy',g.circle p hpO t,add_zero,
    zero_add]
  trivial
omit [FiniteDimensional ℝ E] in
lemma zXe {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (hinit:U 0=g.initial)
    (ℓ:A→L[ℝ] ℝ) (dx:A) (hℓx:ℓ dx=1) (hℓy:ℓ dy=0)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p + average (g.V.val p))
    (hY: ∀ p∈ O,fderiv ℝ F p dy=g.Y p)
    (n:ℕ) (z:ℝ) (hz:z≠ 0) {p:A} (hpO:p∈ O):
    let f:=zbp F U ℓ (n + 1) z
    let t:Period:=((ℓ p / z:ℝ):Period)
    let L:=n + 1
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dx)=
      (∑ r∈ Finset.range L,(g.zpz dx U L r).val p t * z ^ r) +
        ∑ r∈ Finset.Ico L (2 * L + 1),(g.zpz dx U L r).val p t * z ^ r∧
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dy)=
      (∑ r∈ Finset.range L,(g.zot dx U L r).val p t * z ^ r) +
        ∑ r∈ Finset.Ico L (2 * L + 1),(g.zot dx U L r).val p t * z ^ r∧
    inner ℝ (fderiv ℝ f p dy) (fderiv ℝ f p dy)=
      (∑ r∈ Finset.range L,(g.zpA U L r).val p t * z ^ r) +
        ∑ r∈ Finset.Ico L (2 * L + 1),(g.zpA U L r).val p t * z ^ r:=by
  dsimp only
  rw [g.ZxC hF U hinit ℓ dx hℓx hX n z hz hpO,
    g.ZxD hF U ℓ hℓy hY (n + 1) z hpO]
  simp only [zpz,zot,zpA,zAj]
  exact ⟨zso (n + 1) (n + 1) (by omega) _ _ z,
    zso (n + 1) (n + 1) (by omega) _ _ z,
    zso (n + 1) (n + 1) (by omega) _ _ z⟩
end Geometry
end SR.zbm
end
section
open scoped BigOperators ContDiff
namespace SR.zbm
open zaR
open SR.zbz (zio zsn
  zuw zso zkj
  zyl zpy zxJ)
private lemma zOn (n:ℕ) (c e:ℕ→ ℝ) (q z:ℝ)
    (hzero:c 0=q) (h: ∀ r,0 < r→ r < n + 1→ c r=e r):
    (∑ r∈ Finset.range (n + 1),c r * z ^ r)=
      q + ∑ r∈ Finset.Ico 1 (n + 1),e r * z ^ r:=by
  have hs:=zpy z c n
  simp only [smul_eq_mul,mul_comm] at hs
  rw [hs,hzero]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr,hrn⟩:=Finset.mem_Ico.mp hr
  rw [h r (by omega) hrn]
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
lemma XjO {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (ℓ:A→L[ℝ] ℝ) (dx:A) (hℓx:ℓ dx=1) (hℓy:ℓ dy=0)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p + average (g.V.val p))
    (hY: ∀ p∈ O,fderiv ℝ F p dy=g.Y p) (n:ℕ):
    ∃ U:ℕ→ Family O E,
      U 0=g.initial∧(∀ i p,p∈ O→ average ((U i).val p)=0)∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,g.initial.val p=0)→
        ∀ i p,p∈ Z→ (U i).val p=0)∧
      ∀ z:ℝ,z≠ 0→ ∀ p∈ O,
      let L:=n + 1
      let f:=zbp F U ℓ L z
      let t:Period:=((ℓ p / z:ℝ):Period)
      inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dx)=
        (inner ℝ (g.X₀ p) (g.X₀ p) + g.q p) +
        (∑ r∈ Finset.Ico 1 L,average ((g.zfB dx U r).val p) * z ^ r) +
        (∑ r∈ Finset.Ico L (2 * L + 1),(g.zpz dx U L r).val p t * z ^ r)∧
      inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dy)=
        inner ℝ (g.X₀ p) (g.Y p) +
        (∑ r∈ Finset.Ico 1 L,average ((g.zfs dx U r).val p) * z ^ r) +
        (∑ r∈ Finset.Ico L (2 * L + 1),(g.zot dx U L r).val p t * z ^ r)∧
      inner ℝ (fderiv ℝ f p dy) (fderiv ℝ f p dy)=
        inner ℝ (g.Y p) (g.Y p) +
        (∑ r∈ Finset.Ico 1 L,average ((g.zdT U r).val p) * z ^ r) +
        (∑ r∈ Finset.Ico L (2 * L + 1),(g.zpA U L r).val p t * z ^ r):=by
  obtain ⟨U,hinit,hU,hsupport,hcoeff⟩:=g.ZvW dx (n + 1)
  refine ⟨U,hinit,hU,hsupport,?_⟩
  intro z hz p hpO
  dsimp only
  let t:Period:=((ℓ p / z:ℝ):Period)
  obtain ⟨hxx,hxy,hyy⟩:=g.zXe hF U hinit ℓ dx hℓx hℓy hX hY n z hz hpO
  obtain ⟨hxx₀,hxy₀,hyy₀⟩:=g.ZcW dx U (n + 1) hpO t
  rw [zOn n _ _ _ z hxx₀ (fun r hr hn=>(hcoeff r hr hn p t).1)] at hxx
  rw [zOn n _ _ _ z hxy₀ (fun r hr hn=>(hcoeff r hr hn p t).2.1)] at hxy
  rw [zOn n _ _ _ z hyy₀ (fun r hr hn=>(hcoeff r hr hn p t).2.2)] at hyy
  exact ⟨hxx,hxy,hyy⟩
end Geometry
end SR.zbm
end
section
open scoped ContDiff BigOperators
namespace SR.zbm
open zaR
open SR.zbz (zpy)
private lemma zO8 (n:ℕ) (c e:ℕ→ ℝ) (q z:ℝ)
    (hzero:c 0=q) (h: ∀ r,0 < r→ r < n + 1→ c r=e r):
    (∑ r∈ Finset.range (n + 1),c r * z ^ r)=
      q + ∑ r∈ Finset.Ico 1 (n + 1),e r * z ^ r:=by
  have hs:=zpy z c n
  simp only [smul_eq_mul,mul_comm] at hs
  rw [hs,hzero]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr,hrn⟩:=Finset.mem_Ico.mp hr
  rw [h r (by omega) hrn]
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {O:TopologicalSpace.Opens A} {dy:A}
namespace Geometry
omit [CompleteSpace E] in
lemma Zku (g:Geometry (E:=E) O dy)
    (dx:A) (U:ℕ→ Family O E) (n:ℕ)
    (hy₁:(g.zdT U 1).fluct=0)
    (hc: ∀ r,1≤ r→ r≤ n→
      (g.zfB dx U r).fluct=0∧
      (g.zfs dx U r).fluct=0∧(g.zdT U (r + 1)).fluct=0)
    {r:ℕ} (hr:0 < r) (hrn:r < n + 1) (p:A) (t:Period):
    (g.zpz dx U (n + 1) r).val p t=average ((g.zfB dx U r).val p)∧
    (g.zot dx U (n + 1) r).val p t=average ((g.zfs dx U r).val p)∧
    (g.zpA U (n + 1) r).val p t=average ((g.zdT U r).val p):=by
  obtain ⟨hx,hxy,_⟩:=hc r hr (by omega)
  have hy:(g.zdT U r).fluct=0:=by
    by_cases he:r=1
    · simpa only [he] using hy₁
    · simpa only [Nat.sub_add_cancel (by omega:1≤ r)] using
        (hc (r - 1) (by omega) (by omega)).2.2
  have mean_eq (f:Family O ℝ) (hf:f.fluct=0):f.val p t=average (f.val p):=by
    have ht:=congrArg (fun w:Family O ℝ=>w.val p t) hf
    simp only [Family.zoV,fluctuation,Family.zero_apply] at ht
    exact sub_eq_zero.mp ht
  change (zkK (n + 1) r _ _).val p t=_∧
    (zkK (n + 1) r _ _).val p t=_∧
    (zkK (n + 1) r _ _).val p t=_
  simp only [zAj]
  exact ⟨(g.zQB dx U hr hrn p t).trans (mean_eq _ hx),
    (g.zHR dx U hr hrn p t).trans (mean_eq _ hxy),
    (g.zQG U hr (by omega) p t).trans (mean_eq _ hy)⟩
lemma Zyi (g:Geometry (E:=E) O dy)
    {F:A→ E} (hF:ContDiffOn ℝ ∞ F O) (U:ℕ→ Family O E)
    (hinit:U 0=g.initial) (n:ℕ) (dx:A)
    (hy₁:(g.zdT U 1).fluct=0)
    (hc: ∀ r,1≤ r→ r≤ n→
      (g.zfB dx U r).fluct=0∧
      (g.zfs dx U r).fluct=0∧(g.zdT U (r + 1)).fluct=0)
    (ℓ:A→L[ℝ] ℝ) (hℓx:ℓ dx=1) (hℓy:ℓ dy=0)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p + average (g.V.val p))
    (hY: ∀ p∈ O,fderiv ℝ F p dy=g.Y p)
    (z:ℝ) (hz:z≠ 0) {p:A} (hp:p∈ O):
    let f:=zbp F U ℓ (n + 1) z
    let t:Period:=((ℓ p / z:ℝ):Period)
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dx)=
      (inner ℝ (g.X₀ p) (g.X₀ p) + g.q p) +
      (∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfB dx U r).val p) * z ^ r) +
      (∑ r∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.zpz dx U (n + 1) r).val p t * z ^ r)∧
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dy)=
      inner ℝ (g.X₀ p) (g.Y p) +
      (∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfs dx U r).val p) * z ^ r) +
      (∑ r∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.zot dx U (n + 1) r).val p t * z ^ r)∧
    inner ℝ (fderiv ℝ f p dy) (fderiv ℝ f p dy)=
      inner ℝ (g.Y p) (g.Y p) +
      (∑ r∈ Finset.Ico 1 (n + 1),average ((g.zdT U r).val p) * z ^ r) +
      (∑ r∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.zpA U (n + 1) r).val p t * z ^ r):=by
  dsimp only
  let t:Period:=((ℓ p / z:ℝ):Period)
  obtain ⟨hxx,hxy,hyy⟩:=g.zXe hF U hinit ℓ dx hℓx hℓy hX hY n z hz hp
  obtain ⟨hxx₀,hxy₀,hyy₀⟩:=g.ZcW dx U (n + 1) hp t
  have hcoeff:=fun (r:ℕ) (hr:0 < r) (hn:r < n + 1)=>
    g.Zku dx U n hy₁ hc hr hn p t
  rw [zO8 n _ _ _ z hxx₀ (fun r hr hn=>(hcoeff r hr hn).1)] at hxx
  rw [zO8 n _ _ _ z hxy₀ (fun r hr hn=>(hcoeff r hr hn).2.1)] at hxy
  rw [zO8 n _ _ _ z hyy₀ (fun r hr hn=>(hcoeff r hr hn).2.2)] at hyy
  exact ⟨hxx,hxy,hyy⟩
end Geometry
end SR.zbm
end
section
open scoped ContDiff
namespace SR.JP
open zbm WE zaR
namespace zbq
public def zfn (dx dy:Base) (b:Bool):Base:=if b then dx else dy
public def zkI {S:TopologicalSpace.Opens Base} {dy:Base}
    (g:Geometry (E:=R4) S dy) (dx:Base) (U:ℕ→ Family S R4)
    (n:ℕ) (b c:Bool) (z:ℝ) (p:Base):ℝ:=
  if b && c then
    inner ℝ (g.X₀ p) (g.X₀ p) + g.q p +
      ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfB dx U r).val p) * z ^ r
  else if b || c then
    inner ℝ (g.X₀ p) (g.Y p) +
      ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfs dx U r).val p) * z ^ r
  else
    inner ℝ (g.Y p) (g.Y p) +
      ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zdT U r).val p) * z ^ r
lemma Zpa {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (X Y:zaD) (R:ℕ→ zaD)
    (hXs:X.zam O) (hYs:Y.zam O) (hRs: ∀ i,(R i).zam O)
    (n:ℕ) (hX: ∀ a,(X a).order≤ 2) (hY: ∀ a,(Y a).order≤ 2)
    (hR: ∀ j < n + 1,∀ a,(R j a).order≤ 2 * j + 2)
    (dx dy:Fin 2) (b c:Bool) (ℓ:Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV dx)=1) (hℓy:ℓ (cvV dy)=0):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) S K→
      WB S s (m + (2 * (n + 1) + 1)) B (lowJet G)→
      ∀ (g:Geometry (E:=R4) S (cvV dy)) (U:ℕ→ Family S R4)
        (F:Base→ R4),
        zaD.Represents G X g.longitudinal→
        zaD.Represents G Y g.transverse→
        (∀ i,zaD.Represents G (R i) (U i))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV dx) U r).fluct=0∧
          (g.zfs (cvV dx) U r).fluct=0∧
          (g.zdT U (r + 1)).fluct=0)→
        ContDiffOn ℝ ∞ F S→
        (∀ p∈ S,fderiv ℝ F p (cvV dx)=g.X₀ p + average (g.V.val p))→
        (∀ p∈ S,fderiv ℝ F p (cvV dy)=g.Y p)→
        WB S z m (D * z ^ (n + 1) / s ^ d)
          (fun p=>inner ℝ
            (fderiv ℝ (zbp F U ℓ (n + 1) z) p
              (zfn (cvV dx) (cvV dy) b))
            (fderiv ℝ (zbp F U ℓ (n + 1) z) p
              (zfn (cvV dx) (cvV dy) c)) -
            zkI g (cvV dx) U n b c z p):=by
  obtain ⟨d,hd⟩:=ZpV hO hK hKO X Y R hXs hYs hRs
    (n + 1) (by omega) hX hY hR dx dy (b || c) (b && c) ℓ
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hb⟩:=hd m B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGK hGb g U F hXg hYg hrep hinit hy hc hF hDX hDY
  have htail:=hb G s z hz hzs hs1 hG hGK hGb g U hXg hYg hrep
  apply htail.congr
  intro p hp
  obtain ⟨hxx,hxy,hyy⟩:=g.Zyi hF U hinit n
    (cvV dx) hy hc ℓ hℓx hℓy hDX hDY z hz.ne' hp
  cases b <;> cases c
  · simp only [zfn,zkI,zvh,Family.zbc,
      Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
    change _ - _= ∑ r∈ _,z ^ r * (g.zpA U (n + 1) r).val p _
    rw [hyy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  · simp only [zfn,zkI,zvh,Family.zbc,
      Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
    rw [real_inner_comm]
    change _ - _= ∑ r∈ _,z ^ r * (g.zot (cvV dx) U (n + 1) r).val p _
    rw [hxy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  · simp only [zfn,zkI,zvh,Family.zbc,
      Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
    change _ - _= ∑ r∈ _,z ^ r * (g.zot (cvV dx) U (n + 1) r).val p _
    rw [hxy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  · simp only [zfn,zkI,zvh,Family.zbc,
      Bool.and,Bool.or,↓reduceIte]
    change _ - _= ∑ r∈ _,z ^ r * (g.zpz (cvV dx) U (n + 1) r).val p _
    rw [hxx]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
end zbq
end SR.JP
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.SV
open RM JP zaE zbm
open zaR WE
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
public def zEY {S:TopologicalSpace.Opens JP.Base}
    (g:Geometry (E:=Euclidean) S (cvV 1))
    (U:ℕ→ Family S Euclidean) (n:ℕ) (b c:Bool) (z:ℝ)
    (p:JP.Base):ℝ:=
  if b && c then
    ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfB (cvV 0) U r).val p) * z ^ r
  else if b || c then
    ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfs (cvV 0) U r).val p) * z ^ r
  else
    ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zdT U r).val p) * z ^ r
lemma ZEz {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (U:ℕ→ Family S Euclidean)
    (n:ℕ) (b c:Bool) (z:ℝ) {p:JP.Base} (hp:p∈ S):
    let g:=l.geometry G hG hGO
    zbq.zkI g (cvV 0) U n b c z p=
      inner ℝ
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) c)) +
      (if b && c then l.amplitude (lowJet G p) ^ 2 else 0) + zEY g U n b c z p:=by
  dsimp only
  cases b <;> cases c <;>
    simp only [zbq.zkI,zEY,zbq.zfn,
      Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte,
      zrY hG,Matrix.cons_val_zero,Matrix.cons_val_one]
  · simp only [add_zero]; rfl
  · change inner ℝ (zaE.toEuclidean (tangent (lowJet G p))) (zaE.toEuclidean (slot 2 (lowJet G p))) + _=_
    rw [l.zZr (hGO hp),real_inner_comm (zaE.toEuclidean (slot 1 (lowJet G p))) (zaE.toEuclidean (slot 2 (lowJet G p)))]
    simp only [add_zero]
  · change inner ℝ (zaE.toEuclidean (tangent (lowJet G p))) (zaE.toEuclidean (slot 2 (lowJet G p))) + _=_
    rw [l.zZr (hGO hp)]
    simp only [add_zero]
  · change (inner ℝ (zaE.toEuclidean (tangent (lowJet G p))) (zaE.toEuclidean (tangent (lowJet G p))) +
      l.q (lowJet G p)) + _=_
    rw [l.ZC4 (hGO hp)]
lemma ZpS {S:TopologicalSpace.Opens JP.Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (b c:Bool) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGK:MapsTo (lowJet G) S K) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s (m + (2 * (n + 1) + 1)) B (lowJet G)→
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r + 1)).fluct=0)→
        WB S z m (D * z ^ (n + 1) / s ^ d)
          (fun p=>inner ℝ
            (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n + 1) z) p
              (zbq.zfn (cvV 0) (cvV 1) b))
            (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n + 1) z) p
              (zbq.zfn (cvV 0) (cvV 1) c)) -
            zbq.zkI g (cvV 0) U n b c z p):=by
  have hd: ∀ J∈ O,zeH.gramDet (yData J) (cData J)≠ 0:=by
    intro J hJ
    rw [yData,cData,zEu]
    exact l.gram_ne J hJ
  have hRs:=zbq.zC0 O.isOpen zvA zIx
    (zvy l) l.zp6 hd l.smoothQ (fun _ hJ=>l.q_pos hJ)
    (fun _ hJ=>l.zzu hJ) 0 1 n
  obtain ⟨d,hb⟩:=zbq.Zpa (S:=S) O.isOpen hK hKO
    (zbq.longitudinal xData l.ziK) (zbq.transverse yData)
    (l.zf5 n)
    (zbq.zsX (zvy l) l.zp6)
    (zbq.zxR zvA) hRs n (fun _=>le_rfl) (fun _=>le_rfl)
    (fun j _ a=>zbq.ztz _ _ _ _ _ 0 1 n j a)
    0 1 b c ℓ hℓx hℓy
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hbound⟩:=hb m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGs g U hrep hinit hy hc
  exact hbound G s z hz hzs hs1 hG hGK hGs g U (fun q=>zaE.toEuclidean (G q))
    (zbq.zOq g xData l.ziK (fun _ _=>rfl)
      (fun _ hp=>l.zr4 hG (fun _ hp=>hKO (hGK hp)) hp))
    (zbq.zBp g yData (fun _ _=>rfl))
    hrep hinit hy hc (zaE.toEuclidean.contDiff.comp hG).contDiffOn
    (fun _ hp=>l.zEn hG (fun _ hp=>hKO (hGK hp)) hp)
    (fun p _=>l.zXT hG (fun _ hp=>hKO (hGK hp)) p)
end Loop
end SR.SV
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.SV
open RM JP zaE zbm zaR
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
public def zMf (n:ℕ) (b:Bool):ℕ→ zaD:=
  zbq.zxV (zbq.longitudinal xData l.ziK)
    (zbq.transverse yData) (l.zf5 n) 0 1 (n+1) b
public def zkJ (n:ℕ) (b c:Bool):Fin n→ Expression:=fun r=>
  (zbq.zzC (n+1) (r.val+1)
    (l.zMf n (b || c)) (l.zMf n (b && c))).mean
lemma zrw (n i:ℕ):
    (l.zf5 n i).zam O:=
  zbq.zC0 O.isOpen zvA zIx
    (zvy l) l.zp6
    (fun J hJ=>by rw [yData,cData,zEu]; exact l.gram_ne J hJ)
    l.smoothQ (fun _ hJ=>l.q_pos hJ) (fun _ hJ=>l.zzu hJ) 0 1 n i
lemma zMe (n:ℕ) (b c:Bool) (r:Fin n):
    (l.zkJ n b c r).zam O:=by
  apply Expression.Zf3 O.isOpen
  apply zbq.zO1
  all_goals
    intro i
    exact zbq.zBF O.isOpen
      (zbq.zsX (zvy l) l.zp6)
      (zbq.zxR zvA) (l.zrw n)
      0 1 (n+1) _ i
lemma ZEF (n:ℕ) (b c:Bool) (r:Fin n):
    (l.zkJ n b c r).order≤ 2*(n+1)+1:=by
  unfold zkJ
  rw [Expression.Zbl]
  apply zbq.Zbj (by omega)
  all_goals
    intro i hi a
    exact zbq.zMU (by omega)
      (fun _=>le_rfl) (fun _=>le_rfl)
      (fun j _ a=>zbq.ztz _ _ _ _ _ 0 1 n j a)
      0 1 _ hi a
public def zwZ {S:TopologicalSpace.Opens JP.Base}
    (g:Geometry (E:=Euclidean) S (cvV 1))
    (U:ℕ→ Family S Euclidean) (b c:Bool) (r:ℕ) (p:JP.Base):ℝ:=
  if b && c then average ((g.zfB (cvV 0) U r).val p)
  else if b || c then average ((g.zfs (cvV 0) U r).val p)
  else average ((g.zdT U r).val p)
lemma ZED {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool) (r:Fin n)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    {p:JP.Base} (hp:p∈ S) (t:ℝ):
    (l.zkJ n b c r).eval G (p,t)=
      zwZ (l.geometry G hG hGO) U b c (r.val+1) p:=by
  let g:=l.geometry G hG hGO
  have hX:zaD.Represents G
      (zbq.longitudinal xData l.ziK) g.longitudinal:=
    zbq.zOq g xData l.ziK (fun _ _=>rfl)
      (fun _ hp=>l.zr4 hG hGO hp)
  have hY:zaD.Represents G (zbq.transverse yData) g.transverse:=
    zbq.zBp g yData (fun _ _=>rfl)
  have hT (b:Bool) (i:ℕ):=zbq.zOr
    O.isOpen hG hGO 0 1 g hX hY (l.zrw n) hU (n+1) b i
  have hrep:=zbq.Zez (hT (b || c)) (hT (b && c))
    (n+1) (r.val+1)
  have hs:=zbq.zO1
    (fun i=>zbq.zBF O.isOpen
      (zbq.zsX (zvy l) l.zp6)
      (zbq.zxR zvA) (l.zrw n)
      0 1 (n+1) (b || c) i)
    (fun i=>zbq.zBF O.isOpen
      (zbq.zsX (zvy l) l.zp6)
      (zbq.zxR zvA) (l.zrw n)
      0 1 (n+1) (b && c) i) (n+1) (r.val+1)
  unfold zkJ zMf
  rw [Expression.zKM O.isOpen hs G (hGO hp)]
  have hr:0 < r.val+1:=by omega
  have hrn:r.val+1 < n+1:=by omega
  cases b <;> cases c
  all_goals
    simp only [Bool.and,Bool.or,zwZ,Bool.false_eq_true,↓reduceIte]
    simp only [Bool.and,Bool.or] at hrep
    simp_rw [hrep p hp,zAj]
  · change (∫ s in (0:ℝ)..1,(g.zQF U (n+1) p (s:Period)).coeff (r.val+1))=
      average ((g.zdT U (r.val+1)).val p)
    simp_rw [g.zQG U hr hrn.le]
    exact zbT.zfJ _
  · change (∫ s in (0:ℝ)..1,(g.zHQ (cvV 0) U (n+1) p
      (s:Period)).coeff (r.val+1))=average ((g.zfs (cvV 0) U
        (r.val+1)).val p)
    simp_rw [g.zHR (cvV 0) U hr hrn]
    exact zbT.zfJ _
  · change (∫ s in (0:ℝ)..1,(g.zHQ (cvV 0) U (n+1) p
      (s:Period)).coeff (r.val+1))=average ((g.zfs (cvV 0) U
        (r.val+1)).val p)
    simp_rw [g.zHR (cvV 0) U hr hrn]
    exact zbT.zfJ _
  · change (∫ s in (0:ℝ)..1,(g.zQA (cvV 0) U (n+1) p
      (s:Period)).coeff (r.val+1))=average ((g.zfB (cvV 0) U
        (r.val+1)).val p)
    simp_rw [g.zQB (cvV 0) U hr hrn]
    exact zbT.zfJ _
lemma ZEE {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    (z:ℝ) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    Perturbation.eval (l.zkJ n b c) z G (p,t)=
      zEY (l.geometry G hG hGO) U n b c z p:=by
  unfold Perturbation.eval
  simp_rw [l.ZED hG hGO n b c _ U hU hp t]
  change (∑ r:Fin n,(fun j:ℕ=>z^(j+1)*
    zwZ (l.geometry G hG hGO) U b c (j+1) p) r.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>z^(j+1)*
    zwZ (l.geometry G hG hGO) U b c (j+1) p)]
  have he:=Finset.sum_Ico_add'
    (fun r=>z^r*zwZ (l.geometry G hG hGO) U b c r p) 0 n 1
  simp only [zero_add,Nat.Ico_zero_eq_range] at he
  rw [he]
  cases b <;> cases c <;>
    simp only [zwZ,zEY,Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
  all_goals exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
lemma ZEA {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    (z:ℝ) {p:JP.Base} (hp:p∈ S):
    zbq.zkI (l.geometry G hG hGO) (cvV 0) U n b c z p=
      inner ℝ
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) c)) +
      (if b && c then l.amplitude (lowJet G p)^2 else 0) +
        Perturbation.eval (l.zkJ n b c) z G (p,0):=by
  rw [l.ZEE hG hGO n b c U hU z hp 0]
  exact l.ZEz hG hGO U n b c z hp
lemma Xrr {Q:Set LowJet} (hQ:IsCompact Q)
    (hQO:Q ⊆ O) (n:ℕ) (b c:Bool):
    ∃ P:Fin n→ Expression,
      (∀ r,(P r).zam univ)∧
      (∀ r,(P r).order=(l.zkJ n b c r).order)∧
      (∀ r,(P r).loss=(l.zkJ n b c r).loss)∧
      ∀ (G:JP.Base→ JP.Space) (z:ℝ)
        (p:JP.Base) (t:ℝ),lowJet G p∈ Q→
        Perturbation.eval P z G (p,t)=
          Perturbation.eval (l.zkJ n b c) z G (p,t):=by
  choose P hs ho hl he using fun r:Fin n=>
    Expression.zWv O.isOpen (l.zMe n b c r) hQ hQO
  refine ⟨P,hs,ho,hl,?_⟩
  intro G z p t hp
  unfold Perturbation.eval
  apply Finset.sum_congr rfl
  intro r _
  rw [he r G (p,t) hp]
end Loop
end SR.SV
end
section
open Set
open scoped ContDiff Matrix
namespace SR.JP.zaD
open zbm WE
public def zlf (R:zaD) (k:Fin 3):zaD:=
  ![R.slow 0,R.slow 1,R.angle] k
public def zoF {S:TopologicalSpace.Opens Base}
    (U:Family S R4) (k:Fin 3):Family S R4:=
  ![U.slow (cvV 0),U.slow (cvV 1),U.angle] k
lemma zCZ {O:Set LowJet} (hO:IsOpen O) {R:zaD}
    (hR:R.zam O) (k:Fin 3):(R.zlf k).zam O:=by
  fin_cases k
  · exact fun a=>Expression.zlB hO 0 (hR a)
  · exact fun a=>Expression.zlB hO 1 (hR a)
  · exact fun a=>Expression.zGH hO (hR a)
lemma zIX {R:zaD} {N:ℕ} (hN:2≤ N)
    (hR: ∀ a,(R a).order≤ N) (k:Fin 3) (a:Fin 4):
    (R.zlf k a).order≤ N+1:=by
  fin_cases k
  · exact zm2 hN hR 0 a
  · exact zm2 hN hR 1 a
  · change (R a).angle.order≤ N+1
    rw [Expression.zMQ]
    exact (hR a).trans (Nat.le_succ N)
lemma zOo {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hGO:MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O) (hR:Represents G R U)
    (k:Fin 3):Represents G (R.zlf k) (zoF U k):=by
  fin_cases k
  · exact zqM hO hG hGO hRs hR 0
  · exact zqM hO hG hGO hRs hR 1
  · exact Zey hO hGO hRs hR
lemma zI8 {S:TopologicalSpace.Opens Base} {O Q:Set LowJet}
    (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (R:ℕ→ zaD) (L N:ℕ) (hN:2≤ N)
    (hRs: ∀ i < L,(R i).zam O) (hRo: ∀ i < L,∀ a,(R i a).order≤ N)
    (ℓ:Base→L[ℝ] ℝ):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ MapsTo (lowJet G) S Q→
      WB S s (N+2) B (lowJet G)→
      ∀ U:ℕ→ Family S R4,(∀ i < L,Represents G (R i) (U i))→
      ∀ i < L,∀ k j:Fin 3,∀ p∈ S,
        ‖(zoF (U i) k).zbc ℓ z p‖ ≤ D/s^loss∧
        ‖(zoF (zoF (U i) k) j).zbc ℓ z p‖ ≤
          D/s^loss:=by
  classical
  let I:=Bool × Fin 3 × Fin 3 × Fin L
  let R':I→ zaD:=fun a=>if a.1 then
    ((R a.2.2.2).zlf a.2.1).zlf a.2.2.1
    else (R a.2.2.2).zlf a.2.1
  have hR's (a:I):(R' a).zam O:=by
    dsimp only [R']
    split_ifs
    · exact zCZ hO
        (zCZ hO (hRs _ a.2.2.2.isLt) _) _
    · exact zCZ hO (hRs _ a.2.2.2.isLt) _
  have hR'o (a:I) (v:Fin 4):(R' a v).order≤ N+2:=by
    dsimp only [R']
    split_ifs
    · exact zIX (by omega)
        (zIX hN (hRo _ a.2.2.2.isLt) _) _ v
    · exact (zIX hN (hRo _ a.2.2.2.isLt) _ v).trans (by omega)
  let loss:=Finset.univ.sup (fun a:I=>Finset.univ.sup (fun v:Fin 4=>(R' a v).loss))
  have hl (a:I) (v:Fin 4):(R' a v).loss≤ loss:=
    (Finset.le_sup (f:=fun v:Fin 4=>(R' a v).loss) (Finset.mem_univ v)).trans
      (Finset.le_sup (f:=fun a:I=>Finset.univ.sup (fun v:Fin 4=>(R' a v).loss))
        (Finset.mem_univ a))
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=zJa (S:=S) hO hQ hQO R' hR's (N+2) loss hR'o hl ℓ 0 B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGQ hb U hrep i hi k j p hp
  have hGO:MapsTo (lowJet G) S O:=fun _ hx=>hQO (hGQ hx)
  let U':I→ Family S R4:=fun a=>if a.1 then
    zoF (zoF (U a.2.2.2) a.2.1) a.2.2.1
    else zoF (U a.2.2.2) a.2.1
  have hrep' (a:I):Represents G (R' a) (U' a):=by
    dsimp only [R',U']
    split_ifs
    · exact zOo hO hG hGO
        (zCZ hO (hRs _ a.2.2.2.isLt) _)
        (zOo hO hG hGO (hRs _ a.2.2.2.isLt) (hrep _ a.2.2.2.isLt) _) _
    · exact zOo hO hG hGO (hRs _ a.2.2.2.isLt) (hrep _ a.2.2.2.isLt) _
  have hh:=hd G s z hz hzs hs1 hG hGQ (by simpa only [zero_add] using hb) U' hrep'
  exact ⟨(hh (false,k,j,⟨i,hi⟩)).norm_le hp,(hh (true,k,j,⟨i,hi⟩)).norm_le hp⟩
end SR.JP.zaD
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.zbz
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma zsH (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) {z C:ℝ} {p:A}
    (hz:0≤ z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < L,‖(U i).zbc ℓ z p‖ ≤ C):
    ‖zcl U ℓ L z p‖ ≤ L*C:=by
  apply (norm_sum_le _ _).trans
  calc
    ∑ i∈ Finset.range L,‖z^i • (U i).zbc ℓ z p‖ ≤
        ∑ _i∈ Finset.range L,C:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
      exact (mul_le_mul_of_nonneg_left (hU i (Finset.mem_range.mp hi)) (pow_nonneg hz _)).trans
        (mul_le_of_le_one_left hC (pow_le_one₀ hz hz1))
    _=L*C:=by simp
lemma zNl (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (n:ℕ) {z C:ℝ} {p:A}
    (hz:0≤ z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < n+1,‖(U i).zbc ℓ z p‖ ≤ C):
    ‖zcl U ℓ (n+1) z p-(U 0).zbc ℓ z p‖ ≤ (n*C)*z:=by
  rw [Zce,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
  have hh:=zsH (fun i=>U (i+1)) ℓ n hz hz1 hC
    (fun i hi=>hU (i+1) (by omega))
  exact (mul_le_mul_of_nonneg_left hh hz).trans_eq (mul_comm _ _)
lemma ZVg {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) {dy:A} (hy:ℓ dy=0)
    {z C:ℝ} {p:A} (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < L,‖((U i).slow dy).zbc ℓ z p‖ ≤ C)
    (hUU: ∀ i < L,‖(((U i).slow dy).slow dy).zbc ℓ z p‖ ≤ C):
    ‖zaM (zbp F U ℓ L z) dy p-zaM F dy p‖ ≤ (L*C)*z∧
    ‖zaM (zaM (zbp F U ℓ L z) dy) dy p-
      zaM (zaM F dy) dy p‖ ≤ (L*C)*z:=by
  constructor
  · rw [zwv hF U ℓ L hz.ne' dy]
    simp only [hy,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (zsH _ ℓ L hz.le hz1 hC hU) hz.le).trans_eq
      (mul_comm _ _)
  · rw [zEf hF U ℓ L hz.ne' dy hy]
    simp only [hy,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (zsH _ ℓ L hz.le hz1 hC hUU) hz.le).trans_eq
      (mul_comm _ _)
end SR.zbz
namespace SR.zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O:TopologicalSpace.Opens A}
lemma zX0 (W:zbz.Family A E) (U:Family O E)
    (hW:W.val=U.val) (v:A) {p:A} (hp:p∈ O) (t:Period):
    (W.slow v).val p t=(U.slow v).val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [zbz.Family.zmj,Family.zmj U v hp,hW]
lemma zEr (W:zbz.Family A E) (U:Family O E)
    (hW: ∀ p∈ O,∀ t:Period,W.val p t=U.val p t)
    (v:A) {p:A} (hp:p∈ O) (t:Period):
    (W.slow v).val p t=(U.slow v).val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [zbz.Family.zmj,Family.zmj U v hp]
  have he:(fun z:A × ℝ=>W.val z.1 (z.2:Period))=ᶠ[nhds (p,s)]
      (fun z=>U.val z.1 (z.2:Period)):=by
    filter_upwards [(O.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩] with z hz
    exact hW z.1 hz.1 (z.2:Period)
  exact congrArg (fun L:(A × ℝ)→L[ℝ] E=>L (v,0)) he.fderiv_eq
end SR.zbm
end
section
open scoped ContDiff
namespace SR.zbz
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZD0 {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (n:ℕ) {dx:A} (hx:ℓ dx=1)
    {z C:ℝ} {p:A} (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < n+1,‖((U i).slow dx).zbc ℓ z p‖ ≤ C)
    (hA: ∀ i < n+1,‖(U i).angle.zbc ℓ z p‖ ≤ C):
    ‖zaM (zbp F U ℓ (n+1) z) dx p-
      (zaM F dx p+(U 0).angle.zbc ℓ z p)‖ ≤ (2*(n+1)*C)*z:=by
  have he:zaM (zbp F U ℓ (n+1) z) dx p-
      (zaM F dx p+(U 0).angle.zbc ℓ z p)=
      z • zcl (fun i=>(U i).slow dx) ℓ (n+1) z p+
        (zcl (fun i=>(U i).angle) ℓ (n+1) z p-(U 0).angle.zbc ℓ z p):=by
    rw [zwv hF U ℓ (n+1) hz.ne' dx]
    simp only [hx,one_smul]
    abel
  rw [he]
  have hs:=zsH (fun i=>(U i).slow dx) ℓ (n+1) hz.le hz1 hC hU
  have ha:=zNl (fun i=>(U i).angle) ℓ n hz.le hz1 hC hA
  calc
    _≤ ‖z • zcl (fun i=>(U i).slow dx) ℓ (n+1) z p‖+
        ‖zcl (fun i=>(U i).angle) ℓ (n+1) z p-(U 0).angle.zbc ℓ z p‖ :=norm_add_le _ _
    _≤ z*((n+1:ℕ)*C)+(n*C)*z:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hs hz.le) ha
    _≤ (2*(n+1)*C)*z:=by
      push_cast
      nlinarith [mul_nonneg hC hz.le]
end SR.zbz
end
section
open Set
open scoped ContDiff
namespace SR.SV.Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma Zid {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ) (hx:ℓ (cvV 0)=1):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q→ ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
      ∀ p∈ S,
        let F:=fun q=>zaE.toEuclidean (G q)
        let f:=zbp F U ℓ (n+1) z
        ‖zbz.zaM f (cvV 0) p-
          (zbz.zaM F (cvV 0) p+(U 0).angle.zbc ℓ z p)‖ ≤
          D*z/s^loss:=by
  obtain ⟨loss,hb⟩:=zaD.zI8 (S:=S) O.isOpen hQ hQO
    (l.zf5 n) (n+1) (2*n+2) (by omega)
    (fun i _=>l.zrw n i)
    (fun i hi a=>(zbq.ztz _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨2*(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W:=zqf U hU
  have hc:=hd G s z hz hzs hs1 hG hGQ hGb U (fun i _=>hrep i)
  have hC:0≤ D/s^loss:=div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hfirst (i:ℕ) (hi:i < n+1):
      ‖((W i).slow (cvV 0)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖((W i).slow (cvV 0)).val p ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zX0 (W i) (U i) rfl (cvV 0) hp]
    exact (hc i hi 0 0 p hp).1
  have hangle (i:ℕ) (hi:i < n+1):
      ‖(W i).angle.zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖(W i).angle.val p ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zwG (W i) (U i) rfl hp]
    exact (hc i hi 2 0 p hp).1
  have hout:=zbz.ZD0
    (zaE.toEuclidean.contDiff.comp hG) W ℓ n hx hz (hzs.trans hs1) hC hfirst hangle
  have he:(2*((n:ℝ)+1))*(D/s^loss)*z=(2*((n:ℝ)+1))*D*z/s^loss:=by ring
  rw [he] at hout
  have hangle0:(W 0).angle.zbc ℓ z p=(U 0).angle.zbc ℓ z p:=
    zwG (W 0) (U 0) rfl hp _
  rw [hangle0] at hout
  simpa only [W,zzN,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end SR.SV.Loop
end
section
open Set
open scoped ContDiff
namespace SR.JP.zaD
open zbm WE
public def transverse (R:zaD) (second:Bool):zaD:=
  if second then (R.slow 1).slow 1 else R.slow 1
public def zP0 {S:TopologicalSpace.Opens Base} (U:Family S R4) (second:Bool):Family S R4:=
  if second then (U.slow (cvV 1)).slow (cvV 1) else U.slow (cvV 1)
lemma ZVh {O:Set LowJet} (hO:IsOpen O) {R:zaD}
    (hR:R.zam O) (second:Bool):(R.transverse second).zam O:=by
  have h1:(R.slow 1).zam O:=fun a=>Expression.zlB hO 1 (hR a)
  cases second
  · exact h1
  · exact fun a=>Expression.zlB hO 1 (h1 a)
lemma ZVf {R:zaD} {N:ℕ} (hN:2≤ N)
    (hR: ∀ a,(R a).order≤ N) (second:Bool) (a:Fin 4):
    (R.transverse second a).order≤ N+2:=by
  have h1:=zm2 hN hR 1
  cases second
  · exact (h1 a).trans (by omega)
  · exact zm2 (by omega) h1 1 a
lemma zBp {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hGO:MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O) (hR:Represents G R U)
    (second:Bool):Represents G (R.transverse second) (zP0 U second):=by
  have h1:=zqM hO hG hGO hRs hR 1
  cases second
  · exact h1
  · exact zqM hO hG hGO
      (fun a=>Expression.zlB hO 1 (hRs a)) h1 1
lemma Zp0 {S:TopologicalSpace.Opens Base} {O Q:Set LowJet}
    (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (R:ℕ→ zaD) (L N:ℕ) (hN:2≤ N)
    (hRs: ∀ i < L,(R i).zam O) (hRo: ∀ i < L,∀ a,(R i a).order≤ N)
    (ℓ:Base→L[ℝ] ℝ):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ MapsTo (lowJet G) S Q→
      WB S s (N+2) B (lowJet G)→
      ∀ U:ℕ→ Family S R4,(∀ i < L,Represents G (R i) (U i))→
      ∀ i < L,∀ second:Bool,∀ p∈ S,
        ‖(zP0 (U i) second).zbc ℓ z p‖ ≤ D/s^loss:=by
  classical
  let R':Bool × Fin L→ zaD:=fun j=>(R j.2).transverse j.1
  let loss:=Finset.univ.sup (fun j:Bool × Fin L=>Finset.univ.sup (fun a:Fin 4=>(R' j a).loss))
  have hl (j:Bool × Fin L) (a:Fin 4):(R' j a).loss≤ loss:=
    (Finset.le_sup (f:=fun a:Fin 4=>(R' j a).loss) (Finset.mem_univ a)).trans
      (Finset.le_sup (f:=fun j:Bool × Fin L=>Finset.univ.sup (fun a:Fin 4=>(R' j a).loss))
        (Finset.mem_univ j))
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=zJa (S:=S) hO hQ hQO R'
    (fun j=>ZVh hO (hRs j.2 j.2.isLt) j.1) (N+2) loss
    (fun j a=>ZVf hN (hRo j.2 j.2.isLt) j.1 a) hl ℓ 0 B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGQ hb U hrep i hi second p hp
  have hGO:MapsTo (lowJet G) S O:=fun _ hx=>hQO (hGQ hx)
  have hh:=hd G s z hz hzs hs1 hG hGQ (by simpa only [zero_add] using hb)
    (fun j:Bool × Fin L=>zP0 (U j.2) j.1)
    (fun j=>zBp hO hG hGO (hRs j.2 j.2.isLt) (hrep j.2 j.2.isLt) j.1)
    (second,⟨i,hi⟩)
  exact hh.norm_le hp
end SR.JP.zaD
end
section
open Set
open scoped ContDiff
namespace SR.SV.Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma Zik {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q→ ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
      ∀ p∈ S,
        let F:=fun q=>zaE.toEuclidean (G q)
        let f:=zbp F U ℓ (n+1) z
        ‖zbz.zaM f (cvV 1) p-
          zbz.zaM F (cvV 1) p‖ ≤ D*z/s^loss∧
        ‖zbz.zaM (zbz.zaM f (cvV 1))
            (cvV 1) p-
          zbz.zaM (zbz.zaM F (cvV 1))
            (cvV 1) p‖ ≤ D*z/s^loss:=by
  obtain ⟨loss,hb⟩:=zaD.Zp0 (S:=S) O.isOpen hQ hQO
    (l.zf5 n) (n+1) (2*n+2) (by omega)
    (fun i _=>l.zrw n i)
    (fun i hi a=>(zbq.ztz _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W:=zqf U hU
  have hw1 (i:ℕ) (q:JP.Base) (hq:q∈ S) (t:Period):
      ((W i).slow (cvV 1)).val q t=
        ((U i).slow (cvV 1)).val q t:=
    zX0 (W i) (U i) rfl (cvV 1) hq t
  have hw2 (i:ℕ) (q:JP.Base) (hq:q∈ S) (t:Period):
      (((W i).slow (cvV 1)).slow (cvV 1)).val q t=
        (((U i).slow (cvV 1)).slow (cvV 1)).val q t:=
    zEr ((W i).slow (cvV 1))
      ((U i).slow (cvV 1)) (hw1 i) (cvV 1) hq t
  have hc:=hd G s z hz hzs hs1 hG hGQ hGb U (fun i _=>hrep i)
  have hC:0≤ D/s^loss:=div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hfirst (i:ℕ) (hi:i < n+1):
      ‖((W i).slow (cvV 1)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖((W i).slow (cvV 1)).val p ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [hw1 i p hp]
    exact hc i hi false p hp
  have hsecond (i:ℕ) (hi:i < n+1):
      ‖(((W i).slow (cvV 1)).slow (cvV 1)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖(((W i).slow (cvV 1)).slow (cvV 1)).val p
      ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [hw2 i p hp]
    exact hc i hi true p hp
  have hout:=zbz.ZVg
    (zaE.toEuclidean.contDiff.comp hG) W ℓ (n+1) hy hz (hzs.trans hs1) hC hfirst hsecond
  have he:((n+1:ℕ):ℝ)*(D/s^loss)*z=((n+1:ℕ):ℝ)*D*z/s^loss:=by ring
  rw [he] at hout
  simpa only [W,zzN,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV.Loop
open RM JP zaE zbm zaR
open WE NF
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def zeC (f:JP.Base→ Euclidean) (p:JP.Base):
    VF.zlJ:=
  ![sC (fderiv ℝ f p (cvV 0)),
    sC (fderiv ℝ f p (cvV 1)),
    sC (fderiv ℝ (fun q=>fderiv ℝ f q (cvV 1))
      p (cvV 1))]
lemma ZzP {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    sC ((l.geometry G hG hGO).longitudinal.val p (t:Period))=
      VF.zg2 (slot 1 (lowJet G p)) (slot 2 (lowJet G p))
        (slot 6 (lowJet G p)) (l.velocity (lowJet G p,t)):=by
  rw [zbm.Geometry.longitudinal,Family.add_apply,
    Family.zjp _ _ hp,map_add,l.zr4 hG hGO hp,
    l.zrX (hGO hp)]
  change sC (zaE.toEuclidean (tangent (lowJet G p)))+
    l.velocity (lowJet G p,t)=_
  simp only [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply,
    tangent,normal,VF.zg2]
lemma Zif {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGQ:MapsTo (lowJet G) S Q),
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=(l.geometry G hG (fun _ hp=>hQO (hGQ hp))).initial→
      ∀ p∈ S,
        ‖zeC (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p-
          ![VF.zg2 (slot 1 (lowJet G p)) (slot 2 (lowJet G p))
            (slot 6 (lowJet G p)) (l.velocity (lowJet G p,ℓ p/z)),
            slot 2 (lowJet G p),slot 6 (lowJet G p)]‖ ≤ D*z/s^loss:=by
  obtain ⟨lx,hxb⟩:=l.Zid (S:=S) hQ hQO n ℓ hx
  obtain ⟨ly,hyb⟩:=l.Zik (S:=S) hQ hQO n ℓ hy
  refine ⟨max lx ly,?_⟩
  intro B hB
  obtain ⟨Dx,hDx,hxb⟩:=hxb B hB
  obtain ⟨Dy,hDy,hyb⟩:=hyb B hB
  let D:=‖sC.toContinuousLinearMap‖*(Dx+Dy)
  refine ⟨D,mul_nonneg (norm_nonneg _) (add_nonneg hDx hDy),?_⟩
  intro G hG hGQ s z hz hzs hs1 hb U hU hrep hinit p hp
  have hs:0 < s:=hz.trans_le hzs
  have hGO:MapsTo (lowJet G) S O:=fun _ hq=>hQO (hGQ hq)
  let F:=fun q=>zaE.toEuclidean (G q)
  let f:=zbp F U ℓ (n+1) z
  let g:=l.geometry G hG hGO
  have hbound (C:ℝ) (hC:0≤ C) (hC':C≤ Dx+Dy)
      (d:ℕ) (hd:d≤ max lx ly):C*z/s^d≤ (Dx+Dy)*z/s^(max lx ly):=by
    calc
      _≤ C*z/s^(max lx ly):=div_le_div_of_nonneg_left (mul_nonneg hC hz.le)
        (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hd)
      _≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hz.le)
        (pow_nonneg hs.le _)
  have hxerr:=(hxb G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dx hDx (by linarith) lx (le_max_left _ _))
  obtain ⟨hyerr,hyyerr⟩:=hyb G hG hGQ s z hz hzs hs1 hb U hU hrep p hp
  have hdy:=hbound Dy hDy (by linarith) ly (le_max_right _ _)
  replace hyerr:=hyerr.trans hdy
  replace hyyerr:=hyyerr.trans hdy
  let W:=zqf U hU
  have hW:(W 0).val=g.initial.val:=by
    change (U 0).val=g.initial.val
    rw [hinit]
  have hx0:=g.zEB (W 0) hW (cvV 0)
    (fun q hq=>l.zEn hG hGO hq) hp ((ℓ p/z:ℝ):Period)
  rw [zwG (W 0) (U 0) rfl hp] at hx0
  change zbz.zaM F (cvV 0) p+
    (U 0).angle.zbc ℓ z p=g.longitudinal.val p ((ℓ p/z:ℝ):Period) at hx0
  rw [hx0] at hxerr
  have hy0:zbz.zaM F (cvV 1)=
      fun q=>zaE.toEuclidean (slot 2 (lowJet G q)):=by
    funext q
    exact zrY hG 1 q
  rw [hy0] at hyerr hyyerr
  change ‖zbz.zaM f (cvV 1) p-
    zaE.toEuclidean (slot 2 (lowJet G p))‖ ≤ _ at hyerr
  change ‖zbz.zaM (zbz.zaM f (cvV 1))
    (cvV 1) p-fderiv ℝ (fun q=>
      zaE.toEuclidean (slot 2 (lowJet G q))) p (cvV 1)‖ ≤ _ at hyyerr
  rw [zKK hG] at hyyerr
  have hcoord {u v:Euclidean} (he:‖u-v‖ ≤ (Dx+Dy)*z/s^(max lx ly)):
      ‖sC u-sC v‖ ≤ D*z/s^(max lx ly):=by
    calc
      _=‖sC (u-v)‖ :=by rw [map_sub]
      _≤ ‖sC.toContinuousLinearMap‖*‖u-v‖ :=
        sC.toContinuousLinearMap.le_opNorm _
      _≤ ‖sC.toContinuousLinearMap‖*((Dx+Dy)*z/s^(max lx ly)):=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _=_:=by dsimp [D]; ring
  have hxc:=hcoord hxerr
  rw [l.ZzP hG hGO hp] at hxc
  have hyc:=hcoord hyerr
  have hyyc:=hcoord hyyerr
  simp only [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply] at hyc hyyc
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
    (add_nonneg hDx hDy)) hz.le) (pow_nonneg hs.le _))).mpr ?_
  intro k
  fin_cases k
  · exact hxc
  · exact hyc
  · exact hyyc
lemma ZV9 {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∃ ε c:ℝ,0 < ε∧0 < c∧
      ∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGQ:MapsTo (lowJet G) S Q),
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→ D*z/s^loss < ε→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=(l.geometry G hG (fun _ hp=>hQO (hGQ hp))).initial→
      ∀ p∈ S,
        let H:=zeC (zbp (fun q=>zaE.toEuclidean (G q))
          U ℓ (n+1) z) p
        gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  obtain ⟨loss,hb⟩:=l.Zif (S:=S) hQ hQO n ℓ hx hy
  obtain ⟨ε,c,hε,hc,hn⟩:=l.zSV hQ hQO
  refine ⟨loss,ε,c,hε,hc,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hbound hsmall U hU hrep hinit p hp
  exact hn _ (hGQ hp) (ℓ p/z) _
    ((hd G hG hGQ s z hz hzs hs1 hbound U hU hrep hinit p hp).trans_lt hsmall)
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV.Loop
open RM JP zaE zbh
lemma ZLC {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (p:JP.Base):
    zeC (fun q=>zaE.toEuclidean (G q)) p=
      ![slot 1 (lowJet G p),slot 2 (lowJet G p),slot 6 (lowJet G p)]:=by
  have hy:(fun q=>fderiv ℝ (fun r=>zaE.toEuclidean (G r)) q
      (cvV 1))=fun q=>zaE.toEuclidean (slot 2 (lowJet G q)):=
    funext (zrY hG 1)
  ext k a
  fin_cases k
  · change sC (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
      (cvV 0)) a=_
    rw [zrY hG]
    rfl
  · change sC (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
      (cvV 1)) a=_
    rw [zrY hG]
    rfl
  · change sC (fderiv ℝ
      (fun q=>fderiv ℝ (fun r=>zaE.toEuclidean (G r)) q
        (cvV 1)) p (cvV 1)) a=_
    rw [hy,zKK hG]
    rfl
lemma zNI {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:JP.Base):
    zeC (fun q=>zaE.toEuclidean (F (zac q))) p=
      ![zbY F (zac p) 0,zbY F (zac p) 1,
        zbY F (zac p) 4]:=by
  have he:=ZLC (hF.comp zac.contDiff) p
  simp only [Function.comp_apply] at he
  rw [he]
  have hh:=zkB hF p
  ext k a
  fin_cases k
  · exact congrArg (fun J:zax.JetBase=>J.2 0 a) hh
  · exact congrArg (fun J:zax.JetBase=>J.2 1 a) hh
  · exact congrArg (fun J:zax.JetBase=>J.2 4 a) hh
lemma zLw {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:JP.Base)
    (hD:
      let H:=zeC
        (fun q=>zaE.toEuclidean (F (zac q))) p
      NF.gramDet (H 0) (H 1)≠ 0)
    (hB:
      let H:=zeC
        (fun q=>zaE.toEuclidean (F (zac q))) p
      zaQ (H 0) (H 1) (H 2)≠ 0):
    Function.Injective (fderiv ℝ F (zac p))∧
      zai.Good (zak F (zac p)) SM.dx:=by
  dsimp only at hD hB
  rw [zNI hF] at hD hB
  change zaf F SM.dy SM.dy (zac p)≠ 0 at hB
  refine ⟨zmP _ hD,?_,?_⟩
  · intro hz
    exact one_ne_zero (congrArg Prod.fst hz)
  · simpa [zai.zaF,zak,SM.dx,SM.dy] using hB
end SR.SV.Loop
end
section
open scoped ContDiff
namespace SR.zbz
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZFm {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (n:ℕ) {dx dy:A}
    (hx:ℓ dx=1) (hy:ℓ dy=0) {z C:ℝ} {p:A}
    (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < n+1,‖(((U i).slow dx).slow dy).zbc ℓ z p‖ ≤ C)
    (hA: ∀ i < n+1,‖((U i).angle.slow dy).zbc ℓ z p‖ ≤ C):
    ‖zaM (zaM (zbp F U ℓ (n+1) z) dx) dy p-
      (zaM (zaM F dx) dy p+((U 0).angle.slow dy).zbc ℓ z p)‖ ≤
        (2*(n+1)*C)*z:=by
  have he:zaM (zaM (zbp F U ℓ (n+1) z) dx) dy p-
      (zaM (zaM F dx) dy p+((U 0).angle.slow dy).zbc ℓ z p)=
      z • zcl (fun i=>((U i).slow dx).slow dy) ℓ (n+1) z p+
        (zcl (fun i=>(U i).angle.slow dy) ℓ (n+1) z p-
          ((U 0).angle.slow dy).zbc ℓ z p):=by
    rw [zEf hF U ℓ (n+1) hz.ne' dx hy]
    simp only [hx,one_smul]
    abel
  rw [he]
  have hs:=zsH (fun i=>((U i).slow dx).slow dy)
    ℓ (n+1) hz.le hz1 hC hU
  have ha:=zNl (fun i=>(U i).angle.slow dy)
    ℓ n hz.le hz1 hC hA
  calc
    _≤ ‖z • zcl (fun i=>((U i).slow dx).slow dy) ℓ (n+1) z p‖+
        ‖zcl (fun i=>(U i).angle.slow dy) ℓ (n+1) z p-
          ((U 0).angle.slow dy).zbc ℓ z p‖ :=norm_add_le _ _
    _≤ z*((n+1:ℕ)*C)+(n*C)*z:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hs hz.le) ha
    _≤ (2*(n+1)*C)*z:=by
      push_cast
      nlinarith [mul_nonneg hC hz.le]
lemma ZQh {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (n:ℕ) {dx:A}
    (hx:ℓ dx=1) {z C:ℝ} {p:A} (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C)
    (hFxx:‖zaM (zaM F dx) dx p‖ ≤ C)
    (hss: ∀ i < n+1,‖(((U i).slow dx).slow dx).zbc ℓ z p‖ ≤ C)
    (hsa: ∀ i < n+1,‖((U i).slow dx).angle.zbc ℓ z p‖ ≤ C)
    (has: ∀ i < n+1,‖((U i).angle.slow dx).zbc ℓ z p‖ ≤ C)
    (haa: ∀ i < n+1,‖(U i).angle.angle.zbc ℓ z p‖ ≤ C):
    ‖z • zaM (zaM (zbp F U ℓ (n+1) z) dx) dx p-
      (U 0).angle.angle.zbc ℓ z p‖ ≤ (4*(n+1)*C)*z:=by
  have hs:=zsH (fun i=>((U i).slow dx).slow dx)
    ℓ (n+1) hz.le hz1 hC hss
  have ha:=zsH (fun i=>((U i).slow dx).angle)
    ℓ (n+1) hz.le hz1 hC hsa
  have hb:=zsH (fun i=>(U i).angle.slow dx)
    ℓ (n+1) hz.le hz1 hC has
  have ht:=zNl (fun i=>(U i).angle.angle)
    ℓ n hz.le hz1 hC haa
  simp only [Nat.cast_add,Nat.cast_one] at hs ha hb ht
  have hscaled:‖z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p‖ ≤ (n+1)*C:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left hs hz.le).trans
      (mul_le_of_le_one_left (mul_nonneg (show (0:ℝ)≤ (n:ℝ)+1 by positivity) hC) hz1)
  have hi:‖zaM (zaM F dx) dx p+
      z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
      zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
      zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p‖ ≤ C+3*((n+1)*C):=by
    have hh:=(norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hFxx hscaled)) ha)) hb)
    linarith
  have he:z • zaM (zaM (zbp F U ℓ (n+1) z) dx) dx p-
      (U 0).angle.angle.zbc ℓ z p=
      z • (zaM (zaM F dx) dx p+
        z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
        zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
        zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p)+
      (zcl (fun i=>(U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.zbc ℓ z p):=by
    rw [zWQ hF U ℓ (n+1) hz.ne' hx]
    abel
  rw [he]
  calc
    _≤ ‖z • (zaM (zaM F dx) dx p+
        z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
        zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
        zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p)‖+
      ‖zcl (fun i=>(U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.zbc ℓ z p‖ :=norm_add_le _ _
    _≤ z*(C+3*((n+1)*C))+(n*C)*z:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hi hz.le) ht
    _=(4*(n+1)*C)*z:=by ring
end SR.zbz
end
section
open Set
open scoped ContDiff Matrix
namespace SR.zbm
open zaR JP
lemma ZzX {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O:TopologicalSpace.Opens A}
    (W:zbz.Family A E) (U:Family O E)
    (hW: ∀ p∈ O,∀ t:Period,W.val p t=U.val p t)
    {p:A} (hp:p∈ O) (t:Period):W.angle.val p t=U.angle.val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [zbz.Family.ztp,Family.ztp U hp]
  have he:(fun z:A × ℝ=>W.val z.1 (z.2:Period))=ᶠ[nhds (p,s)]
      (fun z=>U.val z.1 (z.2:Period)):=by
    filter_upwards [(O.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩] with z hz
    exact hW z.1 hz.1 (z.2:Period)
  exact congrArg (fun L:(A × ℝ)→L[ℝ] E=>L (0,1)) he.fderiv_eq
public def znZ (W:zbz.Family Base zaE.Euclidean)
    (k:Fin 3):zbz.Family Base zaE.Euclidean:=
  ![W.slow (cvV 0),W.slow (cvV 1),W.angle] k
lemma zXW {S:TopologicalSpace.Opens Base}
    (W:zbz.Family Base zaE.Euclidean)
    (U:Family S zaE.Euclidean)
    (hW: ∀ p∈ S,∀ t:Period,W.val p t=U.val p t)
    (k:Fin 3) {p:Base} (hp:p∈ S) (t:Period):
    (znZ W k).val p t=
      (zaD.zoF U k).val p t:=by
  fin_cases k
  · exact zEr W U hW _ hp t
  · exact zEr W U hW _ hp t
  · exact ZzX W U hW hp t
lemma zwH {S:TopologicalSpace.Opens Base}
    (W:zbz.Family Base zaE.Euclidean)
    (U:Family S zaE.Euclidean) (hW:W.val=U.val)
    (k j:Fin 3) {p:Base} (hp:p∈ S) (t:Period):
    (znZ (znZ W k) j).val p t=
      (zaD.zoF
        (zaD.zoF U k) j).val p t:=by
  apply zXW _ _ _ j hp t
  intro q hq r
  exact zXW W U (by intro q _ t; rw [hW]) k hq r
end SR.zbm
end
section
open Set
open scoped ContDiff
namespace SR.SV.Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZVY {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q→ ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
      ∀ p∈ S,
        let F:=fun q=>zaE.toEuclidean (G q)
        let f:=zbp F U ℓ (n+1) z
        ‖zbz.zaM (zbz.zaM f (cvV 0))
            (cvV 1) p-
          (zbz.zaM (zbz.zaM F (cvV 0))
            (cvV 1) p+((U 0).angle.slow (cvV 1)).zbc ℓ z p)‖ ≤
          D*z/s^loss:=by
  obtain ⟨loss,hb⟩:=zaD.zI8 (S:=S) O.isOpen hQ hQO
    (l.zf5 n) (n+1) (2*n+2) (by omega)
    (fun i _=>l.zrw n i)
    (fun i hi a=>(zbq.ztz _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨2*(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W:=zqf U hU
  have hc:=hd G s z hz hzs hs1 hG hGQ hGb U (fun i _=>hrep i)
  have hC:0≤ D/s^loss:=div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hss (i:ℕ) (hi:i < n+1):
      ‖(((W i).slow (cvV 0)).slow (cvV 1)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖(znZ (znZ (W i) 0) 1).val p
      ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zwH (W i) (U i) rfl 0 1 hp]
    exact (hc i hi 0 1 p hp).2
  have has (i:ℕ) (hi:i < n+1):
      ‖((W i).angle.slow (cvV 1)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖(znZ (znZ (W i) 2) 1).val p
      ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zwH (W i) (U i) rfl 2 1 hp]
    exact (hc i hi 2 1 p hp).2
  have hout:=zbz.ZFm
    (zaE.toEuclidean.contDiff.comp hG) W ℓ n hx hy hz (hzs.trans hs1) hC hss has
  have he:(2*((n:ℝ)+1))*(D/s^loss)*z=(2*((n:ℝ)+1))*D*z/s^loss:=by ring
  rw [he] at hout
  have hlead:((W 0).angle.slow (cvV 1)).zbc ℓ z p=
      ((U 0).angle.slow (cvV 1)).zbc ℓ z p:=
    zwH (W 0) (U 0) rfl 2 1 hp _
  rw [hlead] at hout
  simpa only [W,zzN,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end SR.SV.Loop
end
section
open Set
open scoped ContDiff
namespace SR.zaE
open JP
lemma ZRj {G:Base→ JP.Space} (hG:ContDiff ℝ ∞ G) (p:Base):
    fderiv ℝ (fun q=>slot 1 (lowJet G q)) p (cvV 0)=slot 3 (lowJet G p):=by
  funext a
  have hs:=(zjG 1).comp (zep hG)
  have he:=congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV 0))
    (fderiv_apply (hs.differentiable (by simp) p) a)
  calc
    _=fderiv ℝ (fun q=>lowJet G q (.inr (1,a))) p (cvV 0):=he.symm
    _=zgM G 0 p (.inr (1,a)):=zL9 G 0 _ p
    _=slot 3 (lowJet G p) a:=rfl
lemma Zvl {G:Base→ JP.Space} (hG:ContDiff ℝ ∞ G) (p:Base):
    fderiv ℝ (fun q=>zaE.toEuclidean (slot 1 (lowJet G q))) p
      (cvV 0)=zaE.toEuclidean (slot 3 (lowJet G p)):=by
  have hs:=(zjG 1).comp (zep hG)
  have hd:=(zaE.toEuclidean.hasFDerivAt.comp p
    (hs.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _=zaE.toEuclidean
        (fderiv ℝ (fun q=>slot 1 (lowJet G q)) p (cvV 0)):=
      congrArg (fun L:Base→L[ℝ] Euclidean=>L (cvV 0)) hd
    _=_:=congrArg zaE.toEuclidean (ZRj hG p)
lemma ZFT (j:Fin 7) (J:LowJet):‖slot j J‖ ≤ ‖J‖ :=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg J)).mpr
  intro a
  exact norm_le_pi_norm J (.inr (j,a))
end SR.zaE
namespace SR.SV.Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZWl {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ) (hx:ℓ (cvV 0)=1):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q→ ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
      ∀ p∈ S,
        let F:=fun q=>zaE.toEuclidean (G q)
        let f:=zbp F U ℓ (n+1) z
        ‖z • zbz.zaM (zbz.zaM f (cvV 0))
            (cvV 0) p-(U 0).angle.angle.zbc ℓ z p‖ ≤ D*z/s^loss:=by
  obtain ⟨loss,hb⟩:=zaD.zI8 (S:=S) O.isOpen hQ hQO
    (l.zf5 n) (n+1) (2*n+2) (by omega)
    (fun i _=>l.zrw n i)
    (fun i hi a=>(zbq.ztz _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  let K:=‖zaE.toEuclidean.toContinuousLinearMap‖
  have hB0:0≤ B:=zero_le_one.trans hB
  have hK:0≤ K:=norm_nonneg _
  have hsum:0≤ D+K*B:=add_nonneg hD (mul_nonneg hK hB0)
  refine ⟨4*(n+1)*(D+K*B),mul_nonneg (by positivity) hsum,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W:=zqf U hU
  have hs:0 < s:=hz.trans_le hzs
  have hc:=hd G s z hz hzs hs1 hG hGQ hGb U (fun i _=>hrep i)
  have hC:0≤ (D+K*B)/s^loss:=div_nonneg hsum (pow_nonneg hs.le _)
  have hCD:D/s^loss≤ (D+K*B)/s^loss:=div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hK hB0)) (pow_nonneg hs.le _)
  have hb2 (i:ℕ) (hi:i < n+1) (k j:Fin 3):
      ‖(znZ (znZ (W i) k) j).zbc ℓ z p‖ ≤
        (D+K*B)/s^loss:=by
    change ‖(znZ (znZ (W i) k) j).val p
      ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zwH (W i) (U i) rfl k j hp]
    exact (hc i hi k j p hp).2.trans hCD
  have hfirst:zbz.zaM (fun q=>zaE.toEuclidean (G q))
      (cvV 0)=fun q=>zaE.toEuclidean (slot 1 (lowJet G q)):=
    funext (zrY hG 0)
  have hFxx:‖zbz.zaM
      (zbz.zaM (fun q=>zaE.toEuclidean (G q))
        (cvV 0)) (cvV 0) p‖ ≤ (D+K*B)/s^loss:=by
    rw [hfirst]
    change ‖fderiv ℝ (fun q=>zaE.toEuclidean (slot 1 (lowJet G q))) p
      (cvV 0)‖ ≤ _
    rw [Zvl hG]
    have hv:‖zaE.toEuclidean (slot 3 (lowJet G p))‖ ≤ K*B:=
      (zaE.toEuclidean.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((ZFT 3 _).trans (hGb.norm_le hp)) hK)
    apply hv.trans
    apply (le_div_iff₀ (pow_pos hs _)).mpr
    exact (mul_le_of_le_one_right (mul_nonneg hK hB0) (pow_le_one₀ hs.le hs1)).trans
      (le_add_of_nonneg_left hD)
  have hout:=zbz.ZQh
    (zaE.toEuclidean.contDiff.comp hG) W ℓ n hx hz (hzs.trans hs1) hC hFxx
    (fun i hi=>hb2 i hi 0 0) (fun i hi=>hb2 i hi 0 2)
    (fun i hi=>hb2 i hi 2 0) (fun i hi=>hb2 i hi 2 2)
  have he:(4*((n:ℝ)+1))*((D+K*B)/s^loss)*z=(4*((n:ℝ)+1))*(D+K*B)*z/s^loss:=by ring
  rw [he] at hout
  have hlead:(W 0).angle.angle.zbc ℓ z p=(U 0).angle.angle.zbc ℓ z p:=
    zwH (W 0) (U 0) rfl 2 2 hp _
  rw [hlead] at hout
  simpa only [W,zzN,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix Topology
namespace SR.SV.Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def zdO (f:JP.Base→ Euclidean) (z:ℝ)
    (p:JP.Base):Fin 5→ Euclidean:=
  ![zbz.zaM f (cvV 0) p,
    zbz.zaM f (cvV 1) p,
    zbz.zaM (zbz.zaM f (cvV 1))
      (cvV 1) p,
    zbz.zaM (zbz.zaM f (cvV 0))
      (cvV 1) p,
    z • zbz.zaM (zbz.zaM f (cvV 0))
      (cvV 0) p]
lemma zQe {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGQ:MapsTo (lowJet G) S Q),
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=(l.geometry G hG (fun _ hp=>hQO (hGQ hp))).initial→
      ∀ p∈ S,
        let g:=l.geometry G hG (fun _ hp=>hQO (hGQ hp))
        let t:Period:=((ℓ p/z:ℝ):Period)
        ‖zdO (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) z p-
          ![g.longitudinal.val p t,g.Y p,g.C p,
            (g.longitudinal.slow (cvV 1)).val p t,g.V.angle.val p t]‖ ≤ D*z/s^loss:=by
  obtain ⟨lx,hxb⟩:=l.Zid (S:=S) hQ hQO n ℓ hx
  obtain ⟨ly,hyb⟩:=l.Zik (S:=S) hQ hQO n ℓ hy
  obtain ⟨lm,hmb⟩:=l.ZVY (S:=S) hQ hQO n ℓ hx hy
  obtain ⟨la,hab⟩:=l.ZWl (S:=S) hQ hQO n ℓ hx
  let loss:=max (max lx ly) (max lm la)
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨Dx,hDx,hxbound⟩:=hxb B hB
  obtain ⟨Dy,hDy,hybound⟩:=hyb B hB
  obtain ⟨Dm,hDm,hmbound⟩:=hmb B hB
  obtain ⟨Da,hDa,habound⟩:=hab B hB
  let D:=Dx+Dy+Dm+Da
  have hD:0≤ D:=by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hb U hU hrep hinit p hp
  have hs:0 < s:=hz.trans_le hzs
  have hbound (C:ℝ) (hC:0≤ C) (hCD:C≤ D) (d:ℕ) (hd:d≤ loss):
      C*z/s^d≤ D*z/s^loss:=by
    exact (div_le_div_of_nonneg_left (mul_nonneg hC hz.le) (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 hd)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hz.le) (pow_nonneg hs.le _))
  have hxd:lx≤ loss:=(le_max_left lx ly).trans (le_max_left _ _)
  have hyd:ly≤ loss:=(le_max_right lx ly).trans (le_max_left _ _)
  have hmd:lm≤ loss:=(le_max_left lm la).trans (le_max_right _ _)
  have had:la≤ loss:=(le_max_right lm la).trans (le_max_right _ _)
  have hxerr:=(hxbound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dx hDx (by dsimp [D]; linarith) lx hxd)
  obtain ⟨hyerr,hyyerr⟩:=hybound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp
  have hdy:=hbound Dy hDy (by dsimp [D]; linarith) ly hyd
  replace hyerr:=hyerr.trans hdy
  replace hyyerr:=hyyerr.trans hdy
  have hmerr:=(hmbound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dm hDm (by dsimp [D]; linarith) lm hmd)
  have haerr:=(habound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Da hDa (by dsimp [D]; linarith) la had)
  let F:=fun q=>zaE.toEuclidean (G q)
  have hFs:ContDiff ℝ ∞ F:=zaE.toEuclidean.contDiff.comp hG
  have hGO:MapsTo (lowJet G) S O:=fun _ hq=>hQO (hGQ hq)
  let g:=l.geometry G hG hGO
  let W:=zqf U hU
  have hW:(W 0).val=g.initial.val:=by
    change (U 0).val=g.initial.val
    rw [hinit]
  have hx0:=g.zEB (W 0) hW (cvV 0)
    (fun q hq=>l.zEn hG hGO hq) hp ((ℓ p/z:ℝ):Period)
  rw [zwG (W 0) (U 0) rfl hp] at hx0
  change zbz.zaM F (cvV 0) p+
    (U 0).angle.zbc ℓ z p=g.longitudinal.val p ((ℓ p/z:ℝ):Period) at hx0
  rw [hx0] at hxerr
  have hy0:zbz.zaM F (cvV 1)=ᶠ[𝓝 p] g.Y:=by
    filter_upwards [S.isOpen.mem_nhds hp] with q hq
    exact l.zXT hG hGO q
  have hyy0:zbz.zaM
      (zbz.zaM F (cvV 1)) (cvV 1) p=g.C p:=
    (congrArg (fun L:JP.Base→L[ℝ] Euclidean=>L (cvV 1))
      hy0.fderiv_eq).trans (g.derivativeY p hp)
  rw [hy0.eq_of_nhds] at hyerr
  rw [hyy0] at hyyerr
  have hm0:=g.zYK hFs (W 0) hW (cvV 0)
    (fun q hq=>l.zEn hG hGO hq) hp (ℓ p/z)
  rw [zEr (W 0).angle (U 0).angle
    (fun q hq t=>zwG (W 0) (U 0) rfl hq t) (cvV 1) hp] at hm0
  change zbz.zaM (zbz.zaM F (cvV 0))
    (cvV 1) p+((U 0).angle.slow (cvV 1)).zbc ℓ z p=_ at hm0
  rw [hm0] at hmerr
  have ha0:=g.zYJ (W 0) hW hp ((ℓ p/z:ℝ):Period)
  have haLocal:(W 0).angle.angle.val p ((ℓ p/z:ℝ):Period)=
      (U 0).angle.angle.val p ((ℓ p/z:ℝ):Period):=
    zwH (W 0) (U 0) rfl 2 2 hp _
  rw [haLocal] at ha0
  change (U 0).angle.angle.zbc ℓ z p=_ at ha0
  rw [ha0] at haerr
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hD hz.le) (pow_nonneg hs.le _))).mpr
  intro k
  fin_cases k
  · exact hxerr
  · exact hyerr
  · exact hyyerr
  · exact hmerr
  · exact haerr
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open RM NF zbh zaE
open SV.Loop
public abbrev zrf:=Fin 5→ Euclidean
public def zc0:zrf→L[ℝ] zbI:=
  ContinuousLinearMap.pi fun i=>
    sC.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
@[simp] lemma Xb6 (J:zrf) (i:Fin 5):
    zc0 J i=sC (J i):=rfl
private lemma zVP {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (v:JP.Base):
    zbz.zaM (fun q=>zaE.toEuclidean (F (zac q))) v=
      fun q=>zaE.toEuclidean (SM.zaa (zac v) F (zac q)):=by
  funext q
  change fderiv ℝ ((zaE.toEuclidean ∘ F) ∘ zac) q v=_
  rw [fderiv_comp q ((zaE.toEuclidean.contDiff.comp hF).differentiable (by simp) _)
    zac.differentiableAt,ContinuousLinearMap.comp_apply,zac.fderiv]
  rw [fderiv_comp (zac q) zaE.toEuclidean.differentiableAt
    (hF.differentiable (by simp) _),ContinuousLinearMap.comp_apply,zaE.toEuclidean.fderiv]
  rfl
lemma zRJ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (z:ℝ) (p:JP.Base):
    zc0 (zdO (fun q=>zaE.toEuclidean (F (zac q))) z p)=
      zaO F z (zac p):=by
  have hfirst (v:JP.Base):=zVP hF v
  have hsecond (v w:JP.Base):
      zbz.zaM
        (zbz.zaM (fun q=>zaE.toEuclidean (F (zac q))) v) w=
      fun q=>zaE.toEuclidean (SM.zaa (zac w)
        (SM.zaa (zac v) F) (zac q)):=by
    rw [hfirst]
    exact zVP (zbK hF _) w
  funext j
  fin_cases j
  · change sC (zbz.zaM _ (JP.cvV 0) p)=_
    rw [hfirst]
    simp only [zIi,zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change sC (zbz.zaM _ (JP.cvV 1) p)=_
    rw [hfirst]
    simp only [zCF,zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change sC (zbz.zaM
      (zbz.zaM _ (JP.cvV 1))
      (JP.cvV 1) p)=_
    rw [hsecond]
    simp only [zCF,zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change sC (zbz.zaM
      (zbz.zaM _ (JP.cvV 0))
      (JP.cvV 1) p)=_
    rw [hsecond]
    simp only [zIi,zCF,zaE.toEuclidean,
      ContinuousLinearEquiv.apply_symm_apply]
    exact zqK hF (zac p) SM.dy SM.dx
  · change sC (z • zbz.zaM
      (zbz.zaM _ (JP.cvV 0))
      (JP.cvV 0) p)=_
    rw [hsecond,map_smul]
    simp only [zIi,zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
lemma Xd5 {K:Set zrf}
    (hK:IsCompact K) (hregular: ∀ J∈ K,zc0 J∈ zcG):
    ∀ ε:ℝ,0 < ε→ ∃ δ:ℝ,0 < δ∧
      ∀ J∈ K,∀ H:zrf,‖H-J‖ ≤ δ→
        zc0 H∈ zcG∧
        ‖zjA (zc0 H)-zjA (zc0 J)‖ < ε:=by
  intro ε hε
  obtain ⟨r,hr,hclose⟩:=zvY
    (hK.image zc0.continuous)
    (by rintro _ ⟨J,hJ,rfl⟩; exact hregular J hJ) ε hε
  let C:=‖zc0‖
  have hC:0≤ C:=norm_nonneg _
  refine ⟨r/(2*(C+1)),div_pos hr (by positivity),?_⟩
  intro J hJ H hHJ
  apply hclose (zc0 J) (mem_image_of_mem zc0 hJ)
  rw [← map_sub]
  calc
    ‖zc0 (H-J)‖ ≤ C*‖H-J‖ :=zc0.le_opNorm _
    _≤ C*(r/(2*(C+1))):=mul_le_mul_of_nonneg_left hHJ hC
    _ < r:=by
      have hp:0 < 2*(C+1):=by positivity
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hp).mpr
      nlinarith
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV.Loop
open JP zaE za2
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public abbrev zmt:=(LowJet × ℝ) × LowJet
public def zn6 (z:LowJet × ℝ):RM.RVec 4:=tangent z.1+l.velocity z
public def zqp (z:zmt):zrf:=
  ![zaE.toEuclidean (l.zn6 z.1),
    zaE.toEuclidean (slot 2 z.1.1),
    zaE.toEuclidean (slot 6 z.1.1),
    zaE.toEuclidean (fderiv ℝ l.zn6 z.1 (z.2,0)),
    zaE.toEuclidean (fderiv ℝ l.velocity z.1 (0,1))]
lemma zLY:ContDiffOn ℝ ∞ l.zn6 (O ×ˢ univ):=
  (l.zGK.comp contDiffOn_fst (fun _ hz=>hz.1)).add l.smoothVelocity
lemma zZq:
    ContDiffOn ℝ ∞ l.zqp ((O ×ˢ univ) ×ˢ univ):=by
  have hJ:ContDiffOn ℝ ∞ (fun z:zmt=>z.1.1) ((O ×ˢ univ) ×ˢ univ):=
    contDiffOn_fst.fst
  have hV:ContDiffOn ℝ ∞ (fun z:zmt=>l.zn6 z.1)
      ((O ×ˢ univ) ×ˢ univ):=
    l.zLY.comp contDiffOn_fst (fun _ hz=>hz.1)
  have hdV:ContDiffOn ℝ ∞ (fun z:zmt=>fderiv ℝ l.zn6 z.1)
      ((O ×ˢ univ) ×ˢ univ):=(l.zLY.fderiv_of_isOpen
    (O.isOpen.prod isOpen_univ) (m:= ∞) (by simp)).comp contDiffOn_fst (fun _ hz=>hz.1)
  have hdW:ContDiffOn ℝ ∞ (fun z:zmt=>fderiv ℝ l.velocity z.1)
      ((O ×ˢ univ) ×ˢ univ):=(l.smoothVelocity.fderiv_of_isOpen
    (O.isOpen.prod isOpen_univ) (m:= ∞) (by simp)).comp contDiffOn_fst (fun _ hz=>hz.1)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn hV
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn ((zjG 2).contDiffOn.comp hJ (fun _ _=>mem_univ _))
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn ((zjG 6).contDiffOn.comp hJ (fun _ _=>mem_univ _))
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn
      (hdV.clm_apply (contDiffOn_snd.prodMk contDiffOn_const))
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn
      (hdW.clm_apply contDiffOn_const)
lemma ZCZ {z:zmt} (hz:z.1.1∈ O):
    ContinuousAt l.zqp z:=
  (l.zZq.contDiffAt
    (((O.isOpen.prod isOpen_univ).prod isOpen_univ).mem_nhds
      ⟨⟨hz,mem_univ _⟩,mem_univ _⟩)).continuousAt
end SR.SV.Loop
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zny {R:E→ ℝ} {e₁ e₂:E→ Vec}
    {α:E × ℝ→ ℝ} {x:E} {t:ℝ}
    (hR:DifferentiableAt ℝ R x) (h₁:DifferentiableAt ℝ e₁ x)
    (h₂:DifferentiableAt ℝ e₂ x) (hα:DifferentiableAt ℝ α (x,t)):
    fderiv ℝ (fun z:E × ℝ=>R z.1 • direction (e₁ z.1) (e₂ z.1) (α z))
      (x,t) (0,1)=(R x*fderiv ℝ α (x,t) (0,1)) •
        zgi (e₁ x) (e₂ x) (α (x,t)):=by
  have hf:=hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,t))
  have hd:=(hR.hasFDerivAt.comp (x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (x,t) hf)))
  change HasFDerivAt (fun z:E × ℝ=>
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) _ (x,t) at hd
  rw [hd.fderiv]
  ext i
  simp [zgi,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
    Function.comp_def]
  ring
end za2
namespace SV.Loop
open NF VF RM JP zaE za2
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZnE {R:LowJet→ ℝ} {e₁ e₂:LowJet→ Vec}
    {α:LowJet × ℝ→ ℝ} (hR:ContDiffOn ℝ ∞ R O)
    (h₁:ContDiffOn ℝ ∞ e₁ O) (h₂:ContDiffOn ℝ ∞ e₂ O)
    (hα:ContDiffOn ℝ ∞ α (O ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      R J • direction (e₁ J) (e₂ J) (α (J,t)))
    {J:LowJet} (hJ:J∈ O) (t:ℝ) (D:LowJet):
    zc0 (l.zqp ((J,t),D))=
      zld tangent (slot 1) (slot 2) (slot 6) R e₁ e₂ α D (J,t):=by
  have hnb:(O:Set LowJet) ×ˢ (univ:Set ℝ)∈ 𝓝 (J,t):=
    (O.isOpen.prod isOpen_univ).mem_nhds ⟨hJ,mem_univ t⟩
  have hvgerm:l.velocity=ᶠ[𝓝 (J,t)]
      (fun z:LowJet × ℝ=>R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)):=by
    filter_upwards [hnb] with z hz
    exact hvel z.1 hz.1 z.2
  have hlgerm:l.zn6=ᶠ[𝓝 (J,t)]
      (fun z:LowJet × ℝ=>tangent z.1+
        R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)):=by
    filter_upwards [hvgerm] with z hz
    exact congrArg (fun v=>tangent z.1+v) hz
  have hangle:=Zny
    ((hR.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((h₁.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((h₂.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((hα.contDiffAt hnb).differentiableAt (by simp))
  funext i
  fin_cases i
  · change sC (zaE.toEuclidean (l.zn6 (J,t)))=_
    rw [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    exact hlgerm.eq_of_nhds
  · change sC (zaE.toEuclidean (slot 2 J))=_
    exact sC.apply_symm_apply _
  · change sC (zaE.toEuclidean (slot 6 J))=_
    exact sC.apply_symm_apply _
  · change sC (zaE.toEuclidean
      (fderiv ℝ l.zn6 (J,t) (D,0)))=_
    rw [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (fun L:(LowJet × ℝ)→L[ℝ] Vec=>L (D,0)) hlgerm.fderiv_eq
  · change sC (zaE.toEuclidean
      (fderiv ℝ l.velocity (J,t) (0,1)))=_
    rw [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply,hvgerm.fderiv_eq]
    exact hangle
end SV.Loop
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open NF VF RM
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zSj {φ:E→ F} {Q X Y C e₁ e₂:F→ Vec}
    {R:F→ ℝ} {α:F × ℝ→ ℝ} {x:E} {t:ℝ}
    (hφ:DifferentiableAt ℝ φ x) (hQ:DifferentiableAt ℝ Q (φ x))
    (hR:DifferentiableAt ℝ R (φ x)) (h₁:DifferentiableAt ℝ e₁ (φ x))
    (h₂:DifferentiableAt ℝ e₂ (φ x)) (hα:DifferentiableAt ℝ α (φ x,t)) (d:E):
    zld (Q ∘ φ) (X ∘ φ) (Y ∘ φ) (C ∘ φ) (R ∘ φ)
      (e₁ ∘ φ) (e₂ ∘ φ) (fun z=>α (φ z.1,z.2)) d (x,t)=
    zld Q X Y C R e₁ e₂ α (fderiv ℝ φ x d) (φ x,t):=by
  have hσ:=(hφ.hasFDerivAt.comp (x,t)
    (hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,t)))).prodMk
    (hasFDerivAt_snd (𝕜:=ℝ) (p:=(x,t)))
  have hβ:fderiv ℝ (fun z:E × ℝ=>α (φ z.1,z.2)) (x,t) (0,1)=
      fderiv ℝ α (φ x,t) (0,1):=by
    simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
      ContinuousLinearMap.snd] using
      congrArg (fun L:(E × ℝ)→L[ℝ] ℝ=>L (0,1)) (hα.hasFDerivAt.comp (x,t) hσ).fderiv
  have hf:=hasFDerivAt_fst (𝕜:=ℝ) (p:=(φ x,t))
  have hV:=(hQ.hasFDerivAt.comp (φ x,t) hf).add ((hR.hasFDerivAt.comp (φ x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (φ x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (φ x,t) hf))))
  change HasFDerivAt (fun z:F × ℝ=>Q z.1+
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) _ (φ x,t) at hV
  have hW:
      fderiv ℝ (fun z:E × ℝ=>Q (φ z.1)+
        R (φ z.1) • direction (e₁ (φ z.1)) (e₂ (φ z.1)) (α (φ z.1,z.2))) (x,t) (d,0)=
      fderiv ℝ (fun z:F × ℝ=>Q z.1+
        R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) (φ x,t) (fderiv ℝ φ x d,0):=by
    simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
      ContinuousLinearMap.snd] using
      congrArg (fun L:(E × ℝ)→L[ℝ] Vec=>L (d,0)) (hV.differentiableAt.hasFDerivAt.comp (x,t) hσ).fderiv
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact hW
  · change ((R ∘ φ) x * fderiv ℝ (fun z=>α (φ z.1,z.2)) (x,t) (0,1)) • _=_
    rw [hβ]
    rfl
end SR.za2
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.SV.Loop
open JP zaE za2 zaR
open zbm
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
private lemma zZi {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (c:LowJet × ℝ→ RM.RVec 4)
    (p:JP.Base) (t:ℝ) (hc:DifferentiableAt ℝ c (lowJet G p,t))
    (v:JP.Base) (a:ℝ):
    fderiv ℝ (fun q:JP.Base × ℝ=>
      zaE.toEuclidean (c (lowJet G q.1,q.2))) (p,t) (v,a)=
      zaE.toEuclidean (fderiv ℝ c (lowJet G p,t)
        (fderiv ℝ (lowJet G) p v,a)):=by
  have hlow:HasFDerivAt (lowJet G) (fderiv ℝ (lowJet G) p) p:=
    ((zep hG).differentiable (by simp) p).hasFDerivAt
  have hfirst:HasFDerivAt (fun q:JP.Base × ℝ=>lowJet G q.1)
      ((fderiv ℝ (lowJet G) p).comp (ContinuousLinearMap.fst ℝ JP.Base ℝ)) (p,t):=
    by
      simpa only [Function.comp_def] using
        (hlow.comp (p,t) (hasFDerivAt_fst (𝕜:=ℝ) (p:=(p,t))))
  have hP:HasFDerivAt (fun q:JP.Base × ℝ=>(lowJet G q.1,q.2))
      (((fderiv ℝ (lowJet G) p).comp (ContinuousLinearMap.fst ℝ JP.Base ℝ)).prod
        (ContinuousLinearMap.snd ℝ JP.Base ℝ)) (p,t):=
    hfirst.prodMk (ContinuousLinearMap.snd ℝ JP.Base ℝ).hasFDerivAt
  have hd:=((zaE.toEuclidean.hasFDerivAt.comp (lowJet G p,t)
    hc.hasFDerivAt).comp (p,t) hP).fderiv
  change (fderiv ℝ ((zaE.toEuclidean ∘ c) ∘
    (fun q:JP.Base × ℝ=>(lowJet G q.1,q.2))) (p,t)) (v,a)=_
  rw [hd]
  rfl
lemma zXU {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    (l.geometry G hG hGO).longitudinal.val p (t:Period)=
      zaE.toEuclidean (l.zn6 (lowJet G p,t)):=by
  rw [Geometry.longitudinal,Family.add_apply,Family.zjp _ _ hp,
    l.zr4 hG hGO hp,l.zrX (hGO hp)]
  exact (map_add zaE.toEuclidean _ _).symm
lemma zEM {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    l.zqp ((lowJet G p,t),zgM G 1 p)=
      ![(l.geometry G hG hGO).longitudinal.val p (t:Period),
        (l.geometry G hG hGO).Y p,(l.geometry G hG hGO).C p,
        ((l.geometry G hG hGO).longitudinal.slow (cvV 1)).val p (t:Period),
        (l.geometry G hG hGO).V.angle.val p (t:Period)]:=by
  have hlong:(fun q:JP.Base × ℝ=>
      (l.geometry G hG hGO).longitudinal.val q.1 (q.2:Period))=ᶠ[𝓝 (p,t)]
      (fun q=>zaE.toEuclidean (l.zn6 (lowJet G q.1,q.2))):=by
    filter_upwards [(S.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ t⟩] with q hq
    exact l.zXU hG hGO hq.1 q.2
  have hvel:(fun q:JP.Base × ℝ=>
      (l.geometry G hG hGO).V.val q.1 (q.2:Period))=ᶠ[𝓝 (p,t)]
      (fun q=>zaE.toEuclidean (l.velocity (lowJet G q.1,q.2))):=by
    filter_upwards [(S.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ t⟩] with q hq
    rw [l.zr4 hG hGO hq.1,l.zrX (hGO hq.1)]
  have hmem:(lowJet G p,t)∈ (O:Set LowJet) ×ˢ univ:=⟨hGO hp,mem_univ t⟩
  have hW:=(l.zLY.contDiffAt
    ((O.isOpen.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
  have hV:=(l.smoothVelocity.contDiffAt
    ((O.isOpen.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
  funext i
  fin_cases i
  · exact (l.zXU hG hGO hp t).symm
  · rfl
  · rfl
  · change zaE.toEuclidean
        (fderiv ℝ l.zn6 (lowJet G p,t) (zgM G 1 p,0))=
      ((l.geometry G hG hGO).longitudinal.slow (cvV 1)).val p (t:Period)
    rw [Family.zmj _ _ hp]
    change _=fderiv ℝ _ (p,t) (cvV 1,0)
    rw [hlong.fderiv_eq,zZi hG _ p t hW,
      zuo hG]
  · change zaE.toEuclidean (fderiv ℝ l.velocity (lowJet G p,t) (0,1))=
      (l.geometry G hG hGO).V.angle.val p (t:Period)
    rw [Family.ztp _ hp]
    change _=fderiv ℝ _ (p,t) (0,1)
    rw [hvel.fderiv_eq,zZi hG _ p t hV,map_zero]
end SR.SV.Loop
end
section
open Set
open scoped ContDiff
namespace SR.JP
open WE SV.Loop
lemma zZ1 {F G:Base→ Space}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
    (fun p=>lowJet G p-lowJet F p)=zeE (fun x=>G x-F x):=by
  funext p
  have he:=zwX hF (hG.sub hF) 1 p
  have hf:(fun q=>F q+(1:ℝ) • (G q-F q))=G:=by
    funext q
    simp only [one_smul]
    abel
  rw [hf,one_smul] at he
  rw [he]
  abel
lemma ZEe {F G:Base→ Space}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (i:Fin 2) (p:Base):
    zgM G i p-zgM F i p=
      fderiv ℝ (zeE (fun x=>G x-F x)) p (cvV i):=by
  rw [← zuo hG,← zuo hF]
  have he:=congrArg (fun L:Base→L[ℝ] LowJet=>L (cvV i))
    (fderiv_fun_sub ((zep hG).differentiable (by simp) p)
      ((zep hF).differentiable (by simp) p))
  have hh:(fderiv ℝ (fun q=>lowJet G q-lowJet F q) p) (cvV i)=
      (fderiv ℝ (lowJet G) p) (cvV i)-
        (fderiv ℝ (lowJet F) p) (cvV i):=he
  rw [zZ1 hF hG] at hh
  exact hh.symm
lemma ZCY {F G:Base→ Space} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    {C:ℝ} (hC:0≤ C) (hb:WB U 1 3 C (fun x=>G x-F x))
    {p:Base} (hp:p∈ U) (t:ℝ):
    ‖(((lowJet G p,t),zgM G 1 p):zmt)-
      ((lowJet F p,t),zgM F 1 p)‖ ≤ C:=by
  have hv:WB U 1 1 C (zeE (fun x=>G x-F x)):=by
    simpa using zCd hU (hG.sub hF) zero_lt_one le_rfl hC 1 hb
  have hlow:‖lowJet G p-lowJet F p‖ ≤ C:=by
    rw [show lowJet G p-lowJet F p=zeE (fun x=>G x-F x) p from
      congrFun (zZ1 hF hG) p]
    exact hv.norm_le hp
  have hd:=hv.directional hU zero_lt_one (ztb (hG.sub hF)).contDiffOn
    (cvV 1)
  have hder:‖zgM G 1 p-zgM F 1 p‖ ≤ C:=by
    rw [ZEe hF hG]
    apply (hd.norm_le hp).trans
    simpa only [div_one] using mul_le_of_le_one_left hC (zsq 1)
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero] using
    (max_le (max_le hlow hC) hder)
end SR.JP
end
section
open Set
open scoped ContDiff Topology Matrix
namespace SR.SV.Loop
open JP zaE za2 zaR
open zbm WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZC0 {K:Set zmt} (hK:IsCompact K)
    (hKO: ∀ J∈ K,J.1.1∈ O) (ε:ℝ) (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ J∈ K,∀ H:zmt,
      ‖H-J‖ < δ→ ‖l.zqp H-l.zqp J‖ < ε:=by
  have hh:=hK.uniformContinuousAt_of_continuousAt l.zqp
    (fun J hJ=>l.ZCZ (hKO J hJ)) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hclose⟩:=Metric.mem_uniformity_dist.mp hh
  refine ⟨δ,hδ,?_⟩
  intro J hJ H hHJ
  have hd:dist J H < δ:=by simpa only [dist_eq_norm,norm_sub_rev] using hHJ
  simpa only [Set.mem_ofPred_eq,Prod.fst,Prod.snd,dist_eq_norm,norm_sub_rev] using hclose hd hJ
public def zfv {S:TopologicalSpace.Opens JP.Base}
    (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (p:JP.Base) (t:Period):
    zrf:=
  ![(l.geometry G hG hGO).longitudinal.val p t,(l.geometry G hG hGO).Y p,
    (l.geometry G hG hGO).C p,
    ((l.geometry G hG hGO).longitudinal.slow (cvV 1)).val p t,
    (l.geometry G hG hGO).V.angle.val p t]
lemma zLq {S:TopologicalSpace.Opens JP.Base}
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    (hFO:MapsTo (lowJet F) S O) {K:Set JP.Base}
    (hK:IsCompact K) (hKS:K ⊆ S) (ε:ℝ) (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ G:JP.Base→ JP.Space,
      ∀ hG:ContDiff ℝ ∞ G,∀ hGO:MapsTo (lowJet G) S O,
      WB S 1 3 δ (fun p=>G p-F p)→ ∀ p∈ K,∀ t:Period,
        ‖l.zfv G hG hGO p t-l.zfv F hF hFO p t‖ < ε:=by
  let B:JP.Base × ℝ→ zmt:=fun z=>
    ((lowJet F z.1,z.2),zgM F 1 z.1)
  have hD:Continuous (zgM F 1):=by
    have hh:ContDiff ℝ ∞ (fun p=>fderiv ℝ (lowJet F) p (cvV 1)):=
      ((zep hF).fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
    have he:(fun p=>fderiv ℝ (lowJet F) p (cvV 1))=zgM F 1:=
      funext (zuo hF 1)
    rw [he] at hh
    exact hh.continuous
  have hB:Continuous B:=
    (((zep hF).continuous.comp continuous_fst).prodMk continuous_snd).prodMk
      (hD.comp continuous_fst)
  have hBK:IsCompact (B '' (K ×ˢ Icc (0:ℝ) 1)):=
    (hK.prod isCompact_Icc).image hB
  obtain ⟨r,hr,hclose⟩:=l.ZC0 hBK
    (by rintro _ ⟨z,hz,rfl⟩; exact hFO (hKS hz.1)) ε hε
  refine ⟨r/2,half_pos hr,?_⟩
  intro G hG hGO hb p hp t
  have ht:t∈ ((↑):ℝ→ Period) '' Icc (0:ℝ) (0+1):=by
    rw [AddCircle.coe_image_Icc_eq]
    trivial
  obtain ⟨s,hs,hst⟩:=ht
  have hinput:=ZCY S.isOpen hF hG (half_pos hr).le hb (hKS hp) s
  have hinput':‖(((lowJet G p,s),zgM G 1 p):zmt)-B (p,s)‖ < r:=
    hinput.trans_lt (half_lt_self hr)
  have he:=hclose (B (p,s)) (mem_image_of_mem B ⟨hp,by simpa only [zero_add] using hs⟩)
    ((lowJet G p,s),zgM G 1 p) hinput'
  rw [l.zEM hG hGO (hKS hp) s] at he
  change ‖_ - l.zqp ((lowJet F p,s),zgM F 1 p)‖ < ε at he
  rw [l.zEM hF hFO (hKS hp) s] at he
  simpa only [zfv,hst] using he
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV.Loop
open NF VF RM JP zaE za2
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZnD {R:LowJet→ ℝ} {e₁ e₂:LowJet→ Vec}
    {α:LowJet × ℝ→ ℝ} (hR:ContDiffOn ℝ ∞ R O)
    (h₁:ContDiffOn ℝ ∞ e₁ O) (h₂:ContDiffOn ℝ ∞ e₂ O)
    (hα:ContDiffOn ℝ ∞ α (O ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      R J • direction (e₁ J) (e₂ J) (α (J,t)))
    {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    zc0 (l.zfv G hG hGO p (t:zaR.Period))=
      zld (tangent ∘ lowJet G) ((slot 1) ∘ lowJet G)
        ((slot 2) ∘ lowJet G) ((slot 6) ∘ lowJet G) (R ∘ lowJet G)
        (e₁ ∘ lowJet G) (e₂ ∘ lowJet G) (fun z=>α (lowJet G z.1,z.2))
        (cvV 1) (p,t):=by
  have hj:=hGO hp
  have he:l.zfv G hG hGO p (t:zaR.Period)=
      l.zqp ((lowJet G p,t),zgM G 1 p):=
    (l.zEM hG hGO hp t).symm
  rw [he,l.ZnE hR h₁ h₂ hα hvel hj]
  have hQ:DifferentiableAt ℝ tangent (lowJet G p):=
    (l.zGK.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp)
  have hh:=zSj (t:=t) (X:=slot 1) (Y:=slot 2) (C:=slot 6)
    ((zep hG).differentiable (by simp) p) hQ
    ((hR.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((h₁.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((h₂.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((hα.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds ⟨hj,mem_univ t⟩)).differentiableAt (by simp))
    (cvV 1)
  rw [zuo hG] at hh
  exact hh.symm
end SR.SV.Loop
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR.FS
open JP WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zLT (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ τ C:ℝ,0 < τ→ τ≤ 1→ 0≤ C→ A.WB τ m C F→
      WE.WB univ τ m (D*C)
        (A.zaj i F ∘ pI.symm):=by
  obtain ⟨D,hD,hd⟩:=A.ziW (V:=Space) i m
  refine ⟨‖sC.toContinuousLinearMap‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F hF τ C hτ hτ1 hC hb
  rw [A.zei]
  have hh:=(hd F τ C hτ hτ1 hC hF hb).linear uniqueDiffOn_univ hτ.le
    (A.zbl i hF).contDiffOn sC.toContinuousLinearMap
  simpa only [mul_assoc,ContinuousLinearEquiv.coe_coe] using hh
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.JP.Perturbation
lemma Zsc {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {G:Base→ Space}
    {X:RM.RField 4} (hG:ContDiff ℝ ∞ G) (hX:ContDiff ℝ ∞ X):
    zb5 P ε (fun x=>G x+X (pI x)) 0-
      zb5 P ε G 0=
      zeY P ε G X 0 + zc5 P ε G X 0 +
        zmF P ε G X:=by
  funext p k
  simp only [zeY,zc5,zb5,
    zmF,linearized,Pi.add_apply,Pi.sub_apply,Expression.zh8]
  simp only [Zfu _ hG (hX.comp pI.contDiff),
    mul_sub,Finset.sum_sub_distrib,Function.comp_apply]
  ring
end SR.JP.Perturbation
namespace SR.FS
open JP JP.Perturbation zae
local instance XxJ:NormedAddCommGroup TF:=inferInstance
local instance XxK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XxH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XxI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XxL (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XxM (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
public def zen (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G:M→ Space): ∀ x:M,CT x:=
  A.zba (fun i=>zb5 (P i) ε (A.zaj i G) 0)
public def zcK (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G:M→ Space): ∀ x:M,CT x:=
  zaA G+A.zen P ε G
public def zdP (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G X:M→ Space): ∀ x:M,CT x:=
  A.zba (fun i=>zeY (P i) ε (A.zaj i G)
    (A.zaj i X ∘ pI.symm) 0)
public def zdq (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G X:M→ Space): ∀ x:M,CT x:=
  A.zba (fun i=>zc5 (P i) ε (A.zaj i G)
    (A.zaj i X ∘ pI.symm) 0)
public def zpG (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G X:M→ Space): ∀ x:M,CT x:=
  A.zba (fun i=>zmF (P i) ε (A.zaj i G)
    (A.zaj i X ∘ pI.symm))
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
omit [CompactSpace M] in
lemma zql (i:A.centers) (G X:M→ Space):
    A.zaj i (G+X)=A.zaj i G+A.zaj i X:=by
  have h:=A.ZiE i G X
  funext x
  have hh:=congrFun h (pI x)
  change sC (A.zay i (G+X) x)=
    sC (A.zay i G x)+sC (A.zay i X x)
  simpa only [zab,Function.comp_apply,pI.symm_apply_apply,
    Pi.add_apply,map_add] using congrArg sC hh
lemma Zli
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    {G X:M→ Space} (hG:ContMDiff pM sM ∞ G)
    (hX:ContMDiff pM sM ∞ X):
    A.zen P ε (G+X)-A.zen P ε G=
      A.zdP P ε G X+A.zdq P ε G X+
        A.zpG P ε G X:=by
  unfold zen zdP zdq zpG
  rw [← A.zPP,← A.zh9,← A.zh9]
  congr 1
  funext i
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [A.zql]
  have hh:=Zsc (P i) ε (A.za3 i hG)
    ((A.za3 i hX).comp pI.symm.contDiff)
  change zb5 (P i) ε (fun x=>A.zaj i G x+A.zaj i X x) 0-
    zb5 (P i) ε (A.zaj i G) 0=_
  simpa only [Function.comp_apply,pI.symm_apply_apply] using hh
lemma Zlc
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    {G X:M→ Space} (hG:ContMDiff pM sM ∞ G)
    (hX:ContMDiff pM sM ∞ X):
    A.zcK P ε (G+X)-A.zcK P ε G=
      (zbN G X+A.zdP P ε G X)+
      (zaA X+A.zdq P ε G X)+
        A.zpG P ε G X:=by
  have hp:=A.Zli P ε hG hX
  have hm:=zwI hG hX
  unfold zcK
  rw [hm]
  have hi:(zaA G+zbN G X+zaA X+
      A.zen P ε (G+X))-(zaA G+A.zen P ε G)=
      zbN G X+zaA X+
        (A.zen P ε (G+X)-A.zen P ε G):=by abel
  rw [hi,hp]
  abel
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.JP
open WE
lemma zZ0 {U:Set Base} (hU:IsOpen U)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {s B C:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hGb:WB U s m B (lowJet G))
    (hHb:WB U s (m + 2) C H) {t:ℝ} (ht:t∈ Set.Icc 0 1):
    WB U s m (B + C / s ^ 2) (lowJet (fun p=>G p + t • H p)):=by
  have hv:=zCd hU hH hs hs1 hC m hHb
  have hscl:=hv.const_smul hU.uniqueDiffOn (ztb hH).contDiffOn t
  have ht1: |t| ≤ 1:=by rw [abs_of_nonneg ht.1]; exact ht.2
  have hb:=hscl.mono_const (mul_le_of_le_one_left (div_nonneg hC (sq_nonneg s)) ht1)
  have ha:=hGb.add hU.uniqueDiffOn hs.le (zep hG).contDiffOn
    ((ztb hH).const_smul t).contDiffOn hb
  exact ha.congr (fun p _=>zwX hG hH t p)
lemma ZEo {U:Set Base} (hU:IsOpen U)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {s C:ℝ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hHb:WB U s 2 C H) {t:ℝ} (ht:t∈ Set.Icc 0 1)
    {p:Base} (hp:p∈ U):
    dist (lowJet (fun q=>G q + t • H q) p) (lowJet G p)≤ C / s ^ 2:=by
  have hv:=zCd hU hH hs hs1 hC 0 hHb
  rw [zwX hG hH t p,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have ht1: |t| ≤ 1:=by rw [abs_of_nonneg ht.1]; exact ht.2
  exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (hv.norm_le hp)
lemma zKT {Q O:Set LowJet}
    (hQ:IsCompact Q) (hO:IsOpen O) (hQO:Q ⊆ O):
    ∃ (ρ:ℝ) (Q':Set LowJet),0 < ρ∧IsCompact Q'∧Q ⊆ Q'∧Q' ⊆ O∧
      ∀ {U:Set Base},IsOpen U→ ∀ {G H:Base→ Space},
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→ Set.MapsTo (lowJet G) U Q→
      ∀ {s C:ℝ},0 < s→ s≤ 1→ 0≤ C→ C / s ^ 2≤ ρ→
      WB U s 2 C H→ ∀ t∈ Set.Icc (0:ℝ) 1,
      Set.MapsTo (lowJet (fun p=>G p + t • H p)) U Q':=by
  obtain ⟨ρ,hρ,hsub⟩:=hQ.exists_cthickening_subset_open hO hQO
  refine ⟨ρ,Metric.cthickening ρ Q,hρ,hQ.cthickening,Metric.self_subset_cthickening Q,hsub,?_⟩
  intro U hU G H hG hH hGQ s C hs hs1 hC hsmall hHb t ht p hp
  exact Metric.mem_cthickening_of_dist_le _ (lowJet G p) ρ Q (hGQ hp)
    ((ZEo hU hG hH hs hs1 hC hHb ht hp).trans hsmall)
end SR.JP
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR.FS
open JP WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zZY (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {S:Set JP.Base} (hS:IsOpen S)
    {Q O:Set LowJet} (hQ:IsCompact Q) (hO:IsOpen O) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A.zaj i F)) S Q):
    ∃ (ρ:ℝ) (Q':Set LowJet),0 < ρ∧IsCompact Q'∧Q' ⊆ O∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
        A.WB 1 2 ρ (G-F)→ MapsTo (lowJet (A.zaj i G)) S Q':=by
  obtain ⟨r,Q',hr,hQ',_,hQ'O,hnear⟩:=zKT hQ hO hQO
  obtain ⟨D,hD,hd⟩:=A.zLT i 2
  let ρ:=r/(1+D)
  have hρ:0 < ρ:=div_pos hr (by positivity)
  refine ⟨ρ,Q',hρ,hQ',hQ'O,?_⟩
  intro G hG hclose
  have hdiff:=hd (G-F) (hG.sub hF) 1 ρ zero_lt_one le_rfl hρ.le hclose
  have hc:=zeF pI
    ((A.za3 i (hG.sub hF)).comp pI.symm.contDiff) hdiff
  have he:(A.zaj i (G-F) ∘ pI.symm) ∘
      pI=A.zaj i (G-F):=by
    funext x
    simp
  change WE.WB univ 1 2 (D*ρ)
    ((A.zaj i (G-F) ∘ pI.symm) ∘ pI) at hc
  rw [he] at hc
  have hc':WE.WB S 1 2 (D*ρ) (A.zaj i (G-F)):=
    hc.zcr hS
  have hsmall:D*ρ/1^2≤ r:=by
    dsimp [ρ]
    have hh:r/(1+D)*(1+D)=r:=div_mul_cancel₀ r (by positivity)
    simp only [one_pow,div_one]
    nlinarith [div_nonneg hr.le (show 0≤ 1+D by positivity)]
  have hh:=hnear hS (A.za3 i hF) (A.za3 i (hG.sub hF))
    hFQ zero_lt_one le_rfl (mul_nonneg hD hρ.le) hsmall hc' 1 ⟨by norm_num,le_rfl⟩
  have hsum:(fun p=>A.zaj i F p+(1:ℝ) • A.zaj i (G-F) p)=
      A.zaj i G:=by
    have had:=A.zql i F (G-F)
    have hfg:F+(G-F)=G:=by abel
    rw [hfg] at had
    funext p
    simpa only [one_smul,Pi.add_apply] using congrFun had.symm p
  change MapsTo (lowJet (fun p=>A.zaj i F p+(1:ℝ) • A.zaj i (G-F) p)) S Q' at hh
  exact Eq.mp (congrArg (fun f:JP.Base→ JP.Space=>MapsTo (lowJet f) S Q') hsum) hh
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff
namespace SR.JP
open WE
lemma zSJ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {S:Set Base} (hS:IsOpen S) (hSc:IsCompact (closure S)) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (f:Base→ E) (C:ℝ),
      0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ 1 m C f→
      WB S 1 m (D*C) (f ∘ T):=by
  obtain ⟨B,hB,hTb⟩:=zeX hS isOpen_univ hSc
    subset_closure (subset_univ _) hT.contDiffOn m
  let D:ℝ:=(m.factorial:ℝ)*B^m
  have hD:1≤ D:=one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos m) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro f C hC hf hb
  have hcoord: ∀ k,1≤ k→ k≤ m→ ∀ x∈ S,
      ‖iteratedFDerivWithin ℝ k T S x‖ ≤ B:=by
    intro k _ hk x hx
    simpa only [one_pow,one_mul] using hTb 1 zero_le_one le_rfl k hk x hx
  have hh:=hb.zgY hS.uniqueDiffOn uniqueDiffOn_univ zero_lt_one le_rfl
    hB hC hT.contDiffOn hf.contDiffOn (fun _ _=>mem_univ _) hcoord
  convert hh using 1
  dsimp only [D]
  ring
end SR.JP
end
section
open Set
open scoped ContDiff
namespace SR.SV.Loop
open JP zaE WE zbz
lemma ZLx {f:JP.Base→ Euclidean}
    (hf:ContDiff ℝ ∞ f) {C z:ℝ} (hC:0≤ C) (hz:0≤ z) (hz1:z≤ 1)
    (hb:SR.WE.WB univ 1 2 C f) (p:JP.Base):
    ‖zdO f z p‖ ≤ C:=by
  have hw (vs:List (Fin 2)) (hlen:vs.length≤ 2):
      ‖zcw (vs.map cvV) f p‖ ≤ C:=by
    have hv: ∀ v∈ vs.map cvV,‖v‖ ≤ 1:=by
      intro v hv
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hv
      exact zsq j
    have hb':SR.WE.WB univ 1 (0+(vs.map cvV).length) C f:=
      hb.zaH (by simpa only [zero_add,List.length_map] using hlen)
    have hh:=hb'.zcw isOpen_univ zero_lt_one hC hf.contDiffOn
      (vs.map cvV) hv 0
    simpa only [one_pow,div_one] using hh.norm_le (mem_univ p)
  have hx:‖zaM f (cvV 0) p‖ ≤ C:=by
    dsimp only [zaM]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [0] (by decide)
  have hy:‖zaM f (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1] (by decide)
  have hdir (v:JP.Base):zaM f v=(fun q=>fderiv ℝ f q v):=rfl
  have hxx:‖zaM (zaM f (cvV 0)) (cvV 0) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [0,0] (by decide)
  have hxy:‖zaM (zaM f (cvV 0)) (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1,0] (by decide)
  have hyy:‖zaM (zaM f (cvV 1)) (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1,1] (by decide)
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hyy
  · exact hxy
  · change ‖z • zaM (zaM f (cvV 0)) (cvV 0) p‖ ≤ C
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left hxx hz).trans (mul_le_of_le_one_left hC hz1)
private lemma zKu {f g:JP.Base→ Euclidean}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (v:JP.Base):
    zaM (f-g) v=zaM f v-zaM g v:=by
  funext p
  change (fderiv ℝ (fun q=>f q-g q) p) v=(fderiv ℝ f p) v-(fderiv ℝ g p) v
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl
lemma Zde {f g:JP.Base→ Euclidean}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (z:ℝ) (p:JP.Base):
    zdO (f-g) z p=zdO f z p-zdO g z p:=by
  have hsecond (v w:JP.Base):
      zaM (zaM (f-g) v) w=
        zaM (zaM f v) w-zaM (zaM g v) w:=by
    rw [zKu hf hg,zKu (ztV hf v) (ztV hg v)]
  unfold zdO
  simp only [hsecond]
  simp only [zKu hf hg]
  ext i
  fin_cases i <;> simp [smul_sub]
end SR.SV.Loop
namespace SR.FS
open JP SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zQp (i:A.centers) (F G:M→ Space):
    A.zay i (G-F)=A.zay i G-A.zay i F:=by
  funext x
  unfold zay localize
  by_cases hx:x∈ (chart (i:M)).target <;> simp [hx,smul_sub]
lemma XAt (i:A.centers):
    ∃ D:ℝ,0≤ D∧ ∀ F G:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ∀ C z:ℝ,0≤ C→ 0≤ z→ z≤ 1→ A.WB 1 2 C (G-F)→
      ∀ p:JP.Base,
      ‖zdO (A.zay i G) z p-
        zdO (A.zay i F) z p‖ ≤ D*C:=by
  obtain ⟨D,hD,hd⟩:=A.zrb (V:=Space) i 2
  refine ⟨D,hD,?_⟩
  intro F G hF hG C z hC hz hz1 hdiff p
  have hb:=hd (G-F) 1 C zero_lt_one le_rfl hC (hG.sub hF) hdiff
  rw [A.zQp] at hb
  rw [← Zde (A.zcx i hG) (A.zcx i hF)]
  exact ZLx ((A.zcx i hG).sub
    (A.zcx i hF)) (mul_nonneg hD hC) hz hz1 hb p
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zaE WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zLS (i:A.centers) (F G:M→ Space):
    A.zaj i (G-F)=fun p=>A.zaj i G p-A.zaj i F p:=by
  unfold zaj
  rw [A.zQp]
  funext p
  exact map_sub sC _ _
lemma zZa (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ C:ℝ,0≤ C→ A.WB 1 m C F→
      WE.WB univ 1 m (D*C) (A.zaj i F):=by
  obtain ⟨D,hD,hd⟩:=A.zrb (V:=Space) i m
  refine ⟨‖sC.toContinuousLinearMap‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F hF C hC hb
  have hh:=(hd F 1 C zero_lt_one le_rfl hC hF hb).linear uniqueDiffOn_univ zero_le_one
    (A.zcx i hF).contDiffOn sC.toContinuousLinearMap
  simpa only [zaj,Function.comp_def,mul_assoc,ContinuousLinearEquiv.coe_coe] using hh
lemma zLq (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {S:TopologicalSpace.Opens JP.Base}
    (hFO:MapsTo (lowJet (A.zaj i F)) S O) {K:Set JP.Base}
    (hK:IsCompact K) (hKS:K ⊆ S) (ε:ℝ) (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G:M→ Space,∀ hG:ContMDiff pM sM ∞ G,
      ∀ hGO:MapsTo (lowJet (A.zaj i G)) S O,
      A.WB 1 3 ρ (G-F)→ ∀ p∈ K,∀ t:zaR.Period,
      ‖l.zfv (A.zaj i G) (A.za3 i hG) hGO p t-
        l.zfv (A.zaj i F) (A.za3 i hF) hFO p t‖ < ε:=by
  obtain ⟨δ,hδ,hclose⟩:=l.zLq
    (A.za3 i hF) hFO hK hKS ε hε
  obtain ⟨D,hD,hd⟩:=A.zZa i 3
  let ρ:=δ/(D+1)
  have hρ:0 < ρ:=div_pos hδ (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro G hG hGO hb p hp t
  have hbound:=hd (G-F) (hG.sub hF) ρ hρ.le hb
  rw [A.zLS] at hbound
  apply hclose _ (A.za3 i hG) hGO _ p hp t
  apply (hbound.zcr S.isOpen).mono_const
  have he:ρ*(D+1)=δ:=div_mul_cancel₀ δ (by positivity)
  nlinarith
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP zaE WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zcu (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {S:TopologicalSpace.Opens JP.Base}
    (hSc:IsCompact (closure (S:Set JP.Base)))
    (hFO:MapsTo (lowJet (A.zaj i F ∘ T)) S O) {K:Set JP.Base}
    (hK:IsCompact K) (hKS:K ⊆ S) (ε:ℝ) (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G:M→ Space,∀ hG:ContMDiff pM sM ∞ G,
      ∀ hGO:MapsTo (lowJet (A.zaj i G ∘ T)) S O,
      A.WB 1 3 ρ (G-F)→ ∀ p∈ K,∀ t:zaR.Period,
      ‖l.zfv (A.zaj i G ∘ T) ((A.za3 i hG).comp hT) hGO p t-
        l.zfv (A.zaj i F ∘ T) ((A.za3 i hF).comp hT) hFO p t‖ < ε:=by
  obtain ⟨δ,hδ,hclose⟩:=l.zLq
    ((A.za3 i hF).comp hT) hFO hK hKS ε hε
  obtain ⟨D₀,hD₀,hd⟩:=A.zZa i 3
  obtain ⟨D₁,hD₁,hcomp⟩:=zSJ (E:=JP.Space) hT S.isOpen hSc 3
  let ρ:=δ/(D₁*D₀+1)
  have hD:0≤ D₁*D₀:=mul_nonneg (by linarith) hD₀
  have hρ:0 < ρ:=div_pos hδ (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro G hG hGO hb p hp t
  have hbound:=hd (G-F) (hG.sub hF) ρ hρ.le hb
  have hc:=hcomp (A.zaj i (G-F)) (D₀*ρ)
    (mul_nonneg hD₀ hρ.le) (A.za3 i (hG.sub hF)) hbound
  rw [A.zLS] at hc
  apply hclose _ ((A.za3 i hG).comp hT) hGO _ p hp t
  apply hc.mono_const
  have he:ρ*(D₁*D₀+1)=δ:=div_mul_cancel₀ δ (by positivity)
  nlinarith
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff
namespace SR.FS
open RM zbh za2
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zao (i:A.centers) (T:JP.Base→ JP.Base) (F:M→ Space):RField 4:=
  A.zaj i F ∘ T ∘ zac.symm
lemma zfM (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    ContDiff ℝ ∞ (A.zao i T F):=
  (A.za3 i hF).comp (hT.comp zac.symm.contDiff)
lemma zNi (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (z:ℝ) (p:JP.Base):
    zc0 (SV.Loop.zdO (A.zay i F ∘ T) z p)=
      zaO (A.zao i T F) z (zac p):=by
  have he:(fun q=>zaE.toEuclidean (A.zao i T F (zac q)))=
      A.zay i F ∘ T:=by
    funext q
    change sC.symm
      (A.zaj i F (T (zac.symm (zac q))))=A.zay i F (T q)
    rw [zac.symm_apply_apply]
    exact sC.symm_apply_apply _
  simpa only [he] using zRJ (A.zfM i hT hF) z p
lemma Zcd (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (z:ℝ) (p:JP.Base)
    (J:zrf) {ε:ℝ} (hε:0 < ε)
    (hclose:‖SV.Loop.zdO (A.zay i F ∘ T) z p - J‖ <
      ε / (‖zc0‖ + 1)):
    ‖zaO (A.zao i T F) z (zac p) - zc0 J‖ < ε:=by
  rw [← A.zNi i hT hF z p,← map_sub]
  calc
    ‖zc0 _‖ ≤ ‖zc0‖ *
        ‖SV.Loop.zdO (A.zay i F ∘ T) z p - J‖ :=
      zc0.le_opNorm _
    _ < (‖zc0‖ + 1) * (ε / (‖zc0‖ + 1)):=by
      have hn:=norm_nonneg zc0
      have hd:0 < ‖zc0‖ + 1:=by positivity
      have he:0 < ε / (‖zc0‖ + 1):=div_pos hε hd
      nlinarith [mul_le_mul_of_nonneg_left hclose.le hn]
    _=ε:=mul_div_cancel₀ ε (by positivity)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zas (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base):
    OpenPartialHomeomorph M SM.Base:=
  ((FS.chart q).trans e).transHomeomorph zac.toHomeomorph
omit [IsManifold pM ∞ M] in
lemma zG0 (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (p:M):
    zas q e p=zac (e (FS.chart q p)):=rfl
omit [IsManifold pM ∞ M] in
lemma Zg7 (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (x:SM.Base):
    (zas q e).symm x=
      (FS.chart q).symm (e.symm (zac.symm x)):=rfl
lemma ZTm (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e):
    ContMDiffOn pM 𝓘(ℝ,SM.Base) ∞ (zas q e)
      (zas q e).source:=by
  exact (zac.contDiff.comp he).contMDiff.comp_contMDiffOn
    ((FS.chart_smooth q).mono (fun _ hx=>hx.1))
lemma zBJ (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm):
    ContMDiffOn 𝓘(ℝ,SM.Base) pM ∞ (zas q e).symm
      (zas q e).target:=by
  exact (FS.zd1 q).comp
    (hi.comp zac.symm.contDiff).contMDiff.contMDiffOn (fun _ hx=>hx.2)
public def zbS (p:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (q:M)
    (f:OpenPartialHomeomorph JP.Base JP.Base):
    OpenPartialHomeomorph SM.Base SM.Base:=
  (zas p e).symm.trans (zas q f)
lemma zq0 (p:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) (q:M)
    (f:OpenPartialHomeomorph JP.Base JP.Base)
    (hf:ContDiff ℝ ∞ f):
    ContDiffOn ℝ ∞ (zbS p e q f) (zbS p e q f).source:=by
  apply ContMDiffOn.contDiffOn
  exact (ZTm q f hf).comp
    ((zBJ p e hi).mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
lemma ZTq (p:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) (q:M)
    (f:OpenPartialHomeomorph JP.Base JP.Base)
    (hf:ContDiff ℝ ∞ f) (hfi:ContDiff ℝ ∞ f.symm)
    {x:SM.Base} (hx:x∈ (zbS p e q f).source):
    RM.zbJ (fderiv ℝ (zbS p e q f) x)≠ 0:=by
  let T:=zbS p e q f
  have hs:ContDiffOn ℝ ∞ T T.source:=zq0 p e hi q f hf
  have ht:ContDiffOn ℝ ∞ T.symm T.target:=by
    change ContDiffOn ℝ ∞ (zbS q f p e) (zbS q f p e).source
    exact zq0 q f hfi p e he
  exact RM.zkz T.open_source T.open_target
    hs ht T.mapsTo (fun y hy=>T.left_inv hy) hx
public def zqZ (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space):
    SM.Base→ NF.Vec:=sC ∘ F ∘ (zas q e).symm
omit [IsManifold pM ∞ M] in
lemma ZTo (p q:M)
    (e f:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:SM.Base} (hx:x∈ (zbS p e q f).source):
    zqZ p e F=ᶠ[𝓝 x]
      zqZ q f F ∘ zbS p e q f:=by
  filter_upwards [(zbS p e q f).open_source.mem_nhds hx] with y hy
  change sC (F ((zas p e).symm y))=
    sC (F ((zas q f).symm
      ((zas q f) ((zas p e).symm y))))
  have hyj:(zas p e).symm y∈ (zas q f).source:=hy.2
  rw [(zas q f).left_inv hyj]
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zUr (p:M) {x:SM.Base}
    (hx:x∈ zeA p):
    Function.Injective (mfderiv 𝓘(ℝ,SM.Base) pM (zdn p) x):=by
  have hxt:x∈ (ccV p).target:=by rwa [zjr]
  have hs:zdn p x∈ (ccV p).source:=by
    rw [← zoP]
    exact (ccV p).map_target hxt
  have hi:=((zrJ p) x hx).contMDiffAt
    ((zhJ p).mem_nhds hx)
  have hc:=((zoO p) (zdn p x) hs).contMDiffAt
    ((ccV p).open_source.mem_nhds hs)
  have he:ccV p ∘ zdn p=ᶠ[𝓝 x] id:=by
    filter_upwards [(zhJ p).mem_nhds hx] with y hy
    change ccV p (zdn p y)=y
    rw [← zoP]
    exact (ccV p).right_inv (by rwa [zjr])
  have hd:(mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) (zdn p x)).comp
      (mfderiv 𝓘(ℝ,SM.Base) pM (zdn p) x)=
      ContinuousLinearMap.id ℝ SM.Base:=by
    rw [← mfderiv_comp x (hc.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)),
      he.mfderiv_eq,mfderiv_id]
    rfl
  intro v w hv
  have hvw:=congrArg (mfderiv pM 𝓘(ℝ,SM.Base)
    (ccV p) (zdn p x)) hv
  have hdv:=congrArg (fun L:SM.Base→L[ℝ] SM.Base=>L v) hd
  have hdw:=congrArg (fun L:SM.Base→L[ℝ] SM.Base=>L w) hd
  exact hdv.symm.trans (hvw.trans hdw)
lemma ZrN (g:SmoothMetric M) (p:M):
    ContinuousOn (zbP g p) (zeA p):=by
  apply continuousOn_pi.mpr
  intro i
  exact Zad g (zhJ p) (zrJ p) _ _
lemma zzi (g:SmoothMetric M) (p:M) {x:SM.Base}
    (hx:x∈ zeA p):
    0 < zbP g p x 0∧
      0 < zbP g p x 0 * zbP g p x 2 - (zbP g p x 1)^2:=by
  apply (zvo _).mp
  intro v hv
  rw [zwe]
  exact Zae g (zUr p hx) hv
lemma ZrM (g:SmoothMetric M) (p:M) {K:Set SM.Base}
    (hK:IsCompact K) (hKs:K ⊆ zeA p):
    IsCompact (zbP g p '' K)∧
      (∀ H∈ zbP g p '' K,0 < H 0)∧
      (∀ H∈ zbP g p '' K,0 < H 0*H 2-(H 1)^2):=by
  refine ⟨hK.image_of_continuousOn ((ZrN g p).mono hKs),?_,?_⟩
  · rintro H ⟨x,hx,rfl⟩
    exact (zzi g p (hKs hx)).1
  · rintro H ⟨x,hx,rfl⟩
    exact (zzi g p (hKs hx)).2
end SR
namespace SR
open SM RM zai Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZE9 (g:SmoothMetric M) {φ:Base→ M} {O:Set Base}
    (hO:IsOpen O) (hφ:ContMDiffOn 𝓘(ℝ,Base) pM ∞ φ O) (v w:Base):
    ContDiffOn ℝ ∞ (fun x=>zAk g φ x v w) O:=by
  let:RiemannianBundle (fun p:M=>TangentSpace pM p):=⟨g.toRiemannianMetric⟩
  let:IsContMDiffRiemannianBundle pM ∞ Plane (fun p:M=>TangentSpace pM p):=
    ⟨g.inner,g.contMDiff,fun _ _ _=>rfl⟩
  have htm:=hφ.contMDiffOn_tangentMapWithin (m:=(∞ :ℕ∞ω)) (by simp) hO.uniqueMDiffOn
  have hs (v:Base):ContMDiff 𝓘(ℝ,Base) (𝓘(ℝ,Base)).tangent ∞ (fun x:Base=>
      (⟨x,v⟩:TangentBundle 𝓘(ℝ,Base) Base)):=by
    exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hv (v:Base):ContMDiffOn 𝓘(ℝ,Base) pM.tangent ∞ (fun x:Base=>
      (⟨φ x,mfderiv 𝓘(ℝ,Base) pM φ x v⟩:TangentBundle pM M)) O:=by
    have hh:=htm.comp (hs v).contMDiffOn (fun x hx=>hx)
    apply hh.congr
    intro x hx
    simp only [Function.comp_apply,tangentMapWithin]
    rw [mfderivWithin_of_mem_nhds (hO.mem_nhds hx)]
  exact ((hv v).inner_bundle (hv w)).contDiffOn
lemma zJS (g:SmoothMetric M) (p:M):
    ContDiffOn ℝ ∞ (zbP g p) (zeA p):=by
  apply contDiffOn_pi.mpr
  intro i
  exact ZE9 g (zhJ p) (zrJ p) _ _
end SR
namespace SR
open SM RM zai Set
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZrL (g:SmoothMetric M) (p:M) {r:ℝ}
    (hball:Metric.closedBall (zbd p) r ⊆ zeA p):
    let U:=Metric.ball (zbd p) r
    let T:=zbP g p '' Metric.closedBall (zbd p) r
    IsCompact T∧(∀ H∈ T,0 < H 0)∧(∀ H∈ T,0 < H 0*H 2-(H 1)^2)∧
      (∀ x∈ U,zbP g p x∈ T)∧
      ∃ L:ℝ,0≤ L∧ ∀ x∈ U,∀ y∈ U,
        ‖zbP g p y-zbP g p x‖ ≤ L*‖y-x‖ :=by
  dsimp only
  obtain ⟨hT,hT0,hTd⟩:=ZrM g p
    (isCompact_closedBall (zbd p) r) hball
  refine ⟨hT,hT0,hTd,fun x hx=>⟨x,Metric.ball_subset_closedBall hx,rfl⟩,?_⟩
  have hc:=(zJS g p).continuousOn_fderiv_of_isOpen
    (zhJ p) (by simp)
  obtain ⟨L,hL⟩:=(isCompact_closedBall (zbd p) r).exists_bound_of_continuousOn
    (hc.mono hball)
  refine ⟨max 0 L,le_max_left _ _,fun x hx y hy=> ?_⟩
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) _ _ (convex_ball _ _) hx hy
  · intro a ha
    exact (((zJS g p) a (hball (Metric.ball_subset_closedBall ha))).contDiffAt
      ((zhJ p).mem_nhds (hball (Metric.ball_subset_closedBall ha)))).differentiableAt
      (by simp)
  · intro a ha
    exact (hL a (Metric.ball_subset_closedBall ha)).trans (le_max_right _ _)
end SR
namespace SR
open SM RM zai Set
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZxW {ι:Type*} [Fintype ι]
    (g:SmoothMetric M) (p:ι→ M) (r:ι→ ℝ)
    (hball: ∀ i,Metric.closedBall (zbd (p i)) (r i) ⊆ zeA (p i)):
    ∃ T:Set zae.Tensor,∃ L:ℝ,
      IsCompact T∧(∀ H∈ T,0 < H 0)∧(∀ H∈ T,0 < H 0*H 2-(H 1)^2)∧0≤ L∧
      (∀ i x,x∈ Metric.ball (zbd (p i)) (r i)→ zbP g (p i) x∈ T)∧
      (∀ i x,x∈ Metric.ball (zbd (p i)) (r i)→ ∀ y,
        y∈ Metric.ball (zbd (p i)) (r i)→
        ‖zbP g (p i) y-zbP g (p i) x‖ ≤ L*‖y-x‖):=by
  classical
  have hb (i:ι):=ZrL g (p i) (hball i)
  choose L hL hLip using fun i=>(hb i).2.2.2.2
  let T:Set zae.Tensor:= ⋃ i,zbP g (p i) '' Metric.closedBall (zbd (p i)) (r i)
  refine ⟨T,∑ i,L i,?_,?_,?_,Finset.sum_nonneg (fun i _=>hL i),?_,?_⟩
  · exact isCompact_iUnion (fun i=>(hb i).1)
  · intro H hH
    obtain ⟨i,hi⟩:=mem_iUnion.mp hH
    exact (hb i).2.1 H hi
  · intro H hH
    obtain ⟨i,hi⟩:=mem_iUnion.mp hH
    exact (hb i).2.2.1 H hi
  · intro i x hx
    exact mem_iUnion.mpr ⟨i,(hb i).2.2.2.1 x hx⟩
  · intro i x hx y hy
    apply (hLip i x hx y hy).trans
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _=>hL j) (Finset.mem_univ i)) (norm_nonneg _)
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma zWB (V:M→ Set M)
    (hV: ∀ p,IsOpen (V p)) (hpV: ∀ p,p∈ V p):
    ∃ A:SmoothingAtlas M,
      (∀ i:A.centers,tsupport (A.weight i) ⊆ V (i:M))∧
      ∀ (i:A.centers) (x:M),x∈ tsupport (A.weight i)→
        A.outer i=ᶠ[𝓝 x] (fun _=>1):=by
  classical
  obtain ⟨t,ψ,hψ,hsupp,_,_,hsum⟩:=
    zai.zwr (E:=Plane)
      (fun p:M=>V p ∩ (chart p).source)
      (fun p=>(hV p).inter (chart p).open_source)
      (fun p=>⟨hpV p,by rw [chart_source]; exact mem_chart_source Plane p⟩)
  have hchart (i:t):tsupport (ψ i) ⊆ (chart (i:M)).source:=
    fun x hx=>(hsupp i hx).2
  have hout: ∀ i:t,∃ χ:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ χ∧
      tsupport χ ⊆ (chart (i:M)).source∧
      ∀ x∈ tsupport (ψ i),χ=ᶠ[𝓝 x] (fun _=>1):=by
    intro i
    have hc:IsCompact (tsupport (ψ i)):=(isClosed_tsupport _).isCompact
    obtain ⟨B,hB,hKB,hBc⟩:=hc.exists_isOpen_closure_subset
      (((hV (i:M)).inter (chart (i:M)).open_source).mem_nhdsSet.mpr (hsupp i))
    obtain ⟨O,hO,hKO,hOc⟩:=hc.exists_isOpen_closure_subset (hB.mem_nhdsSet.mpr hKB)
    obtain ⟨χ,hχ,_,hχs,hχone⟩:=
      exists_contMDiff_support_eq_eq_one_iff (I:=pM) (n:=(⊤ :ℕ∞))
        hB isClosed_closure hOc
    refine ⟨χ,hχ,?_,?_⟩
    · change closure (Function.support χ) ⊆ _
      rw [hχs]
      exact fun x hx=>(hBc hx).2
    · intro x hx
      filter_upwards [hO.mem_nhds (hKO hx)] with y hy
      exact (hχone y).mp (subset_closure hy)
  choose χ hχ hχs hχone using hout
  let A:SmoothingAtlas M:=
    ⟨t,ψ,χ,hψ,hchart,hχ,hχs,fun i x hx=>(hχone i x hx).eq_of_nhds,hsum⟩
  exact ⟨A,(fun i x hx=>(hsupp i hx).1),hχone⟩
lemma XiH (V:M→ Set M)
    (hV: ∀ p,IsOpen (V p)) (hpV: ∀ p,p∈ V p):
    ∃ A:SmoothingAtlas M,∀ i:A.centers,tsupport (A.weight i) ⊆ V (i:M):=by
  obtain ⟨A,hA,_⟩:=zWB V hV hpV
  exact ⟨A,hA⟩
end SR.FS
end
section
open Set Manifold Filter TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace SR
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zpC.zuG {F:M→ Space} {H:Base→ zae.Tensor} {p:M}
    (P:zpC F H p):zaT where
  ξ:=P.ξ
  Q:=P.Q
  decomposition:=P.decomposition
  nonzero:=fun j=>((P.admissible _ P.centerO).2.2.1 j).1
namespace FS
open JP JP.Perturbation
omit [IsManifold pM ∞ M] in
lemma zuL (p x:M):
    pI (chart p x)=za9 (chartAt Plane p x):=rfl
omit [IsManifold pM ∞ M] in
lemma ZrF (F:M→ Space) (p:M) (x:SM.Base):
    zaG F p x=sC (F ((chart p).symm (pI.symm x))):=rfl
variable [T2Space M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [T2Space M] [CompactSpace M] in
lemma zki
    (F:M→ Space) (i:A.centers)
    (houter: ∀ x∈ tsupport (A.weight i),A.outer i=ᶠ[𝓝 x] (fun _=>1))
    {p:M} (hp:p∈ tsupport (A.weight i)):
    (sC ∘ A.zab i F)=ᶠ[
      𝓝 (pI (chart (i:M) p))] zaG F (i:M):=by
  let x:=pI (chart (i:M) p)
  let inv:SM.Base→ M:=fun z=>(chart (i:M)).symm (pI.symm z)
  have hpS:=A.weight_support i hp
  have hinv:inv x=p:=by
    dsimp [inv,x]
    rw [LinearIsometryEquiv.symm_apply_apply,(chart (i:M)).left_inv hpS]
  have hc:ContinuousAt inv x:=by
    apply ContinuousAt.comp
    · apply (chart (i:M)).continuousAt_symm
      simpa only [x,LinearIsometryEquiv.symm_apply_apply] using (chart (i:M)).map_source hpS
    · exact pI.symm.continuous.continuousAt
  have ht:Tendsto inv (𝓝 x) (𝓝 p):=by simpa only [ContinuousAt,hinv] using hc
  have ho: ∀ᶠ z in 𝓝 x,A.outer i (inv z)=1:=(houter p hp).comp_tendsto ht
  have htarget: ∀ᶠ z in 𝓝 x,
      pI.symm z∈ (chart (i:M)).target:=
    ((chart (i:M)).open_target.preimage pI.symm.continuous).mem_nhds
      (by simpa only [Set.mem_preimage,x,LinearIsometryEquiv.symm_apply_apply] using
        (chart (i:M)).map_source hpS)
  filter_upwards [ho,htarget] with z hz htgt
  change sC (localize (i:M) (A.outer i) F (pI.symm z))=_
  rw [localize,indicator_of_mem htgt]
  change sC (A.outer i (inv z)^2 • F (inv z))=_
  rw [hz,one_pow,one_smul]
  exact (ZrF F (i:M) z).symm
end SmoothingAtlas
lemma Zwu {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p))
    (hB: ∀ p,∃ v w:SM.Base,
      zaf (zaG F p) v w (zbd p)≠ 0)
    (H:M→ SM.Base→ zae.Tensor)
    (hH: ∀ p,ContinuousAt (H p) (zbd p))
    (hH0: ∀ p,0 < H p (zbd p) 0)
    (hHdet: ∀ p,0 < H p (zbd p) 0 * H p (zbd p) 2 -
      (H p (zbd p) 1)^2):
    ∃ (A:SmoothingAtlas M) (P: ∀ p,zpC F (H p) p),
      (∀ i:A.centers,tsupport (A.weight i) ⊆ (P (i:M)).V)∧
      (∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))∧
      ∀ (i:A.centers) (x:SM.Base),
        x∈ (zad (A.zan i):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)∧
        (∀ j,0 < (P (i:M)).Q j (H (i:M) x))∧
        (∀ j,Good (zak (sC ∘ A.zab i F) x)
          ((P (i:M)).ξ j))∧
        (∀ j k,j≠ k→
          Good (zak (sC ∘ A.zab i F) x)
            ((P (i:M)).ξ j + (P (i:M)).ξ k)∧
          Good (zak (sC ∘ A.zab i F) x)
            ((P (i:M)).ξ j - (P (i:M)).ξ k)):=by
  classical
  let P: ∀ p,zpC F (H p) p:=fun p=>
    Classical.choice (zWw hF p (hImm p) (hB p) (hH p) (hH0 p) (hHdet p))
  obtain ⟨A,hsub,houter⟩:=zWB
    (fun p=>(P p).V) (fun p=>(P p).openV) (fun p=>(P p).centerV)
  refine ⟨A,P,hsub,houter,?_⟩
  intro i x hx
  change x∈ pI '' ((chart (i:M)) '' tsupport (A.weight i)) at hx
  rcases hx with ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hO:pI (chart (i:M) p)∈ (P (i:M)).O:=by
    simpa only [zuL] using (P (i:M)).mapsV p (hsub i hp)
  have he:=A.zki F i (houter i) hp
  have hder:=he.fderiv_eq (𝕜:=ℝ)
  have hsecond:=(zg8 he).eq_of_nhds
  have ha:=(P (i:M)).admissible _ hO
  rw [← hder,← hsecond] at ha
  exact ha
end FS
end SR
end
section
open scoped ContDiff Convolution Topology
namespace SR.FS
open MeasureTheory Set Filter ContinuousLinearMap
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma Zxt (r:ℕ) {s:ℝ} (hs:0 < s) {f:Base→ E}
    (hf:ContDiff ℝ 1 f) (hfc:HasCompactSupport f) (x:Base):
    fderiv ℝ (smooth r s f) x=smooth r s (fderiv ℝ f) x:=by
  let L:ℝ→L[ℝ] E→L[ℝ] E:=lsmul ℝ ℝ
  have hk:LocallyIntegrable (dilate (kernel r) s) volume:=
    (((zpq (zo4 r) s).continuous).integrable_of_hasCompactSupport
      (zmA (zn5 r) hs.ne')).locallyIntegrable
  have h:=hfc.hasFDerivAt_convolution_right L hk hf x
  have heq:((dilate (kernel r) s) ⋆[L.precompR Base,volume] fderiv ℝ f) x=
      smooth r s (fderiv ℝ f) x:=by
    apply integral_congr_ae
    exact Eventually.of_forall (fun y=>by ext v; rfl)
  exact h.fderiv.trans heq
lemma Zgm (r:ℕ) {f:Base→ E}
    (hf:UniformContinuous f) {ε:ℝ} (hε:0 < ε):
    ∃ η:ℝ,0 < η∧ ∀ s:ℝ,0 < s→ s < η→
      ∀ x:Base,‖smooth r s f x-f x‖ ≤ ε:=by
  let C:ℝ:= ∫ y,‖kernel r y‖
  have hC:0≤ C:=integral_nonneg (fun _=>norm_nonneg _)
  have ha:0 < ε/(C+1):=div_pos hε (by linarith)
  obtain ⟨δ,hδ,hδf⟩:=Metric.uniformContinuous_iff.mp hf (ε/(C+1)) ha
  obtain ⟨R,hR,hRK⟩:=(zn5 r).isCompact.isBounded.exists_pos_norm_le
  refine ⟨δ/(R+1),div_pos hδ (by linarith),?_⟩
  intro s hs hsη x
  let k:=dilate (kernel r) s
  have hk:HasCompactSupport k:=zmA (zn5 r) hs.ne'
  have hkc:Continuous k:=(zpq (zo4 r) s).continuous
  have hki:Integrable k volume:=hkc.integrable_of_hasCompactSupport hk
  have hloc:LocallyIntegrable f volume:=hf.continuous.locallyIntegrable
  have hif:=hk.convolutionExists_left (lsmul ℝ ℝ) hkc hloc x
  have hif':Integrable (fun y=>k y • f (x-y)) volume:=hif
  have heq:smooth r s f x-f x= ∫ y,k y • (f (x-y)-f x):=by
    symm
    simp_rw [smul_sub]
    rw [integral_sub hif' (hki.smul_const (f x)),integral_smul_const]
    change smooth r s f x-(∫ y,dilate (kernel r) s y) • f x=_
    rw [zEW _ hs,zLV,one_smul]
  have hbound (y:Base):‖k y • (f (x-y)-f x)‖ ≤ ‖k y‖*(ε/(C+1)):=by
    by_cases hy:k y=0
    · simp [hy]
    have hyn:kernel r (s⁻¹ • y)≠ 0:=(mul_ne_zero_iff.mp hy).2
    have hyR:=hRK (s⁻¹ • y) (subset_tsupport _ hyn)
    have hn:‖y‖ ≤ R*s:=by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs] at hyR
      have hh:‖y‖/s≤ R:=by simpa only [div_eq_mul_inv,mul_comm] using hyR
      exact (div_le_iff₀ hs).mp hh
    have hsR:R*s < δ:=by
      have hh:=(lt_div_iff₀ (show 0 < R+1 by linarith)).mp hsη
      nlinarith
    have hd:dist (x-y) x < δ:=by
      simpa only [dist_eq_norm,sub_sub_cancel_left,norm_neg] using hn.trans_lt hsR
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (le_of_lt (by
      simpa only [dist_eq_norm] using hδf hd)) (norm_nonneg _)
  rw [heq]
  calc
    ‖∫ y,k y • (f (x-y)-f x)‖ ≤ ∫ y,‖k y‖*(ε/(C+1)):=
      norm_integral_le_of_norm_le (hki.norm.mul_const _) (Eventually.of_forall hbound)
    _=C*(ε/(C+1)):=by rw [integral_mul_const,ZaP _ hs]
    _≤ ε:=by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < C+1 by linarith)).mpr
      nlinarith
lemma zO0 (r:ℕ) {f:Base→ E}
    (hf:ContDiff ℝ 1 f) (hfc:HasCompactSupport f) {ε:ℝ} (hε:0 < ε):
    ∃ η:ℝ,0 < η∧ ∀ s:ℝ,0 < s→ s < η→
      ContDiff ℝ ∞ (smooth r s f)∧
      ∀ x,‖smooth r s f x-f x‖ ≤ ε∧
        ‖fderiv ℝ (smooth r s f) x-fderiv ℝ f x‖ ≤ ε:=by
  have hu:=hfc.uniformContinuous_of_continuous hf.continuous
  have hd:UniformContinuous (fderiv ℝ f):=
    (hfc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv one_ne_zero)
  obtain ⟨η₁,hη₁,h₁⟩:=Zgm r hu hε
  obtain ⟨η₂,hη₂,h₂⟩:=Zgm r hd hε
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro s hs hsη
  refine ⟨zol r hs hf.continuous.locallyIntegrable,?_⟩
  intro x
  refine ⟨h₁ s hs (hsη.trans_le (min_le_left _ _)) x,?_⟩
  rw [Zxt r hs hf hfc]
  exact h₂ s hs (hsη.trans_le (min_le_right _ _)) x
end SR.FS
end
section
open scoped ContDiff Topology
namespace SR.FS
open Set Filter WE
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ZDL {O:Set Base} (hO:IsOpen O)
    {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hs:tsupport χ ⊆ O)
    {T:Base→ Base} (hT:ContDiffOn ℝ ∞ T O)
    {f:Base→ V} (hf:ContDiff ℝ 1 f):
    ContDiff ℝ 1 (fun x=>χ x • f (T x)):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport χ
  · have ht:ContDiffAt ℝ 1 T x:=
      (hT.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hs hx))
    exact (hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt.smul (hf.contDiffAt.comp x ht)
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.zero_apply] at hy
    rw [hy,zero_smul]
lemma Zo8 {O K:Set Base}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hχK:tsupport χ ⊆ K)
    {T:Base→ Base} (hT:ContDiffOn ℝ ∞ T O):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ V) (C:ℝ),0≤ C→
      ContDiff ℝ 1 f→ (∀ x,‖f x‖ ≤ C∧‖fderiv ℝ f x‖ ≤ C)→
      ∀ x,‖χ x • f (T x)‖ ≤ D*C∧
        ‖fderiv ℝ (fun y=>χ y • f (T y)) x‖ ≤ D*C:=by
  obtain ⟨A,hA,hAb⟩:=zjm hO.uniqueDiffOn hK hKO hχ.contDiffOn 1
  obtain ⟨B,hB,hBb⟩:=zjm hO.uniqueDiffOn hK hKO hT 1
  refine ⟨A+A*B,by positivity,?_⟩
  intro f C hC hf hb x
  by_cases hx:x∈ tsupport χ
  · have hxO:=hKO (hχK hx)
    have hAx:‖χ x‖ ≤ A:=by
      simpa only [norm_iteratedFDerivWithin_zero] using hAb 0 (by omega) x (hχK hx)
    have hA':‖fderiv ℝ χ x‖ ≤ A:=by
      have hh:=hAb 1 le_rfl x (hχK hx)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
        ((hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt) hxO] at hh
      simpa only [norm_iteratedFDeriv_one] using hh
    have ht:ContDiffAt ℝ 1 T x:=(hT.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds hxO)
    have hB':‖fderiv ℝ T x‖ ≤ B:=by
      have hh:=hBb 1 le_rfl x (hχK hx)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht hxO] at hh
      simpa only [norm_iteratedFDeriv_one] using hh
    refine ⟨?_,?_⟩
    · calc
        ‖χ x • f (T x)‖ =‖χ x‖*‖f (T x)‖ :=norm_smul _ _
        _≤ A*C:=mul_le_mul hAx (hb _).1 (norm_nonneg _) (by linarith)
        _≤ (A+A*B)*C:=by nlinarith [mul_nonneg (mul_nonneg (by linarith:0≤ A) (by linarith:0≤ B)) hC]
    · have htc:=(hf.differentiable one_ne_zero (T x)).comp x
        (ht.differentiableAt one_ne_zero)
      rw [fderiv_fun_smul (f:=fun y=>f (T y)) (hχ.differentiable (by simp) x) htc]
      change ‖χ x • fderiv ℝ (f ∘ T) x + (fderiv ℝ χ x).smulRight (f (T x))‖ ≤ _
      rw [fderiv_comp x (hf.differentiable one_ne_zero (T x)) (ht.differentiableAt one_ne_zero)]
      calc
        _≤ ‖χ x • ((fderiv ℝ f (T x)).comp (fderiv ℝ T x))‖+
            ‖(fderiv ℝ χ x).smulRight (f (T x))‖ :=norm_add_le _ _
        _≤ ‖χ x‖*(‖fderiv ℝ f (T x)‖*‖fderiv ℝ T x‖)+‖fderiv ℝ χ x‖*‖f (T x)‖ :=by
          rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)) le_rfl
        _≤ A*(C*B)+A*C:=by gcongr; exact (hb _).2; exact (hb _).1
        _=(A+A*B)*C:=by ring
  · have hz:=notMem_tsupport_iff_eventuallyEq.mp hx
    have heq:(fun y=>χ y • f (T y))=ᶠ[𝓝 x] (fun _=>(0:V)):=by
      filter_upwards [hz] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy,zero_smul]
    have hval:χ x • f (T x)=0:=heq.self_of_nhds
    have hd:fderiv ℝ (fun y=>χ y • f (T y)) x=0:=by
      rw [heq.fderiv_eq]
      exact fderiv_const_apply (0:V)
    rw [hval,hd,norm_zero,norm_zero]
    constructor <;> positivity
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zEQ (p:M) {ψ:M→ ℝ} (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart p).source) {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f):ContDiff ℝ 1 (localize p ψ f):=by
  have hchart:ContMDiffOn 𝓘(ℝ,Base) pM 1 (chart p).symm (chart p).target:=(zd1 p).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlocal:ContDiffOn ℝ 1
      (fun x=>(ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target:=
    ((((hψ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).comp_contMDiffOn hchart).pow 2).smul
      (hf.comp_contMDiffOn hchart)).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport (localize p ψ f)
  · obtain ⟨y,hy,hxy⟩:=zAb p hsupp f hx
    have hxT:x∈ (chart p).target:=hxy ▸ (chart p).map_source (hsupp hy)
    apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
    filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
    exact indicator_of_mem hz _
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
omit [CompactSpace M] in
lemma XCG (p:M) {χ:M→ ℝ} (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (hs:tsupport χ ⊆ (chart p).source) {h:Base→ V} (hh:ContDiff ℝ 1 h):
    ContMDiff pM 𝓘(ℝ,V) 1 (restore p χ h):=by
  have heq:restore p χ h=fun x=>χ x • h (chart p x):=by
    funext x
    by_cases hx:x∈ (chart p).source
    · simp [restore,hx]
    · have hz:χ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h))
      simp [restore,hx,hz]
  rw [heq]
  apply contMDiff_of_tsupport
  intro x hx
  have hxχ:x∈ tsupport χ:=tsupport_smul_subset_left χ (fun y=>h (chart p y)) hx
  have hxs:=hs hxχ
  have hlocal:ContMDiffOn pM 𝓘(ℝ,V) 1
      (fun x=>χ x • h (chart p x)) (chart p).source:=
    (hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contMDiffOn.smul
      (hh.contMDiff.comp_contMDiffOn ((chart_smooth p).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)))
  exact (hlocal x hxs).contMDiffAt ((chart p).open_source.mem_nhds hxs)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZRy {s:ℝ} (hs:0 < s) {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f):
    ContMDiff pM 𝓘(ℝ,V) ∞ (A.smooth 1 s f):=by
  have heq:A.smooth 1 s f=fun x=> ∑ i:A.centers,
      restore (i:M) (A.outer i) (zd3 1 s (localize (i:M) (A.weight i) f)) x:=by
    funext x
    simp only [smooth,Finset.sum_apply]
  rw [heq]
  apply ContMDiff.sum
  intro i _
  apply ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
  have hi:=zEQ (i:M) (A.weight_smooth i) (A.weight_support i) hf
  simpa only [zd3,Finset.sum_range_one,residual] using
    (FS.zol 0 hs hi.continuous.locallyIntegrable)
public def C1Bound (C:ℝ) (f:M→ V):Prop:=
  ∀ i:A.centers,∀ x:Base,
    ‖localize (i:M) (A.weight i) f x‖ ≤ C∧
    ‖fderiv ℝ (localize (i:M) (A.weight i) f) x‖ ≤ C
lemma ZPe:
    ∃ D:ℝ,0 < D∧ ∀ (h:A.centers→ Base→ V) (C:ℝ),0≤ C→
      (∀ i,ContDiff ℝ 1 (h i))→
      (∀ i x,‖h i x‖ ≤ C∧‖fderiv ℝ (h i) x‖ ≤ C)→
      A.C1Bound (D*C) (∑ i:A.centers,restore (i:M) (A.outer i) (h i)):=by
  classical
  choose D hD hb using fun i j:A.centers=>Zo8 (V:=V)
    (transition (i:M) (j:M)).open_source (A.zxb i j)
    (A.zxc i j) (A.zFl i j) (A.zFm i j)
    (zjd (i:M) (j:M))
  let S:= ∑ i:A.centers,∑ j:A.centers,D i j
  have hS:0≤ S:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j))
  refine ⟨1+S,by linarith,?_⟩
  intro h C hC hh hnorm i x
  let H:A.centers→ Base→ V:=fun j=>
    localize (i:M) (A.weight i) (restore (j:M) (A.outer j) (h j))
  have hH (j:A.centers):ContDiff ℝ 1 (H j):=by
    dsimp [H]
    rw [A.zL6]
    exact ZDL (transition (i:M) (j:M)).open_source
      (A.zFl i j) ((A.zFm i j).trans (A.zxc i j))
      (zjd (i:M) (j:M)) (hh j)
  have hHb (j:A.centers):‖H j x‖ ≤ D i j*C∧‖fderiv ℝ (H j) x‖ ≤ D i j*C:=by
    dsimp [H]
    rw [A.zL6]
    exact hb i j (h j) C hC (hh j) (hnorm j) x
  have hsum:(∑ j:A.centers,D i j)*C≤ (1+S)*C:=by
    apply mul_le_mul_of_nonneg_right _ hC
    have ht:(∑ j:A.centers,D i j)≤ S:=
      Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun j _=>hD k j)) (Finset.mem_univ i)
    linarith
  change ‖localize (i:M) (A.weight i) (∑ j:A.centers,restore (j:M) (A.outer j) (h j)) x‖ ≤ _∧_
  rw [zul]
  constructor
  · exact ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>(hHb j).1))).trans
      (by simpa only [Finset.sum_mul] using hsum)
  · rw [fderiv_fun_sum (fun j _=>(hH j).differentiable one_ne_zero x)]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>(hHb j).2))).trans
      (by simpa only [Finset.sum_mul] using hsum)
variable [CompleteSpace V]
lemma zO0 {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f) {ε:ℝ} (hε:0 < ε):
    ∃ η:ℝ,0 < η∧ ∀ s:ℝ,0 < s→ s < η→
      ContMDiff pM 𝓘(ℝ,V) ∞ (A.smooth 1 s f)∧
      A.C1Bound ε (A.smooth 1 s f-f):=by
  classical
  obtain ⟨D,hD,hrestore⟩:=A.ZPe (V:=V)
  let l:A.centers→ Base→ V:=fun i=>localize (i:M) (A.weight i) f
  have hl (i:A.centers):ContDiff ℝ 1 (l i):=
    zEQ (i:M) (A.weight_smooth i) (A.weight_support i) hf
  have hlc (i:A.centers):HasCompactSupport (l i):=
    zjW (i:M) (A.weight_support i) f
  choose η hη hb using fun i:A.centers=>
    FS.zO0 0 (hl i) (hlc i) (div_pos hε hD)
  have hev: ∀ᶠ s in 𝓝 (0:ℝ),∀ i:A.centers,s < η i:=
    Filter.eventually_all.mpr (fun i=>gt_mem_nhds (hη i))
  obtain ⟨r,hr,hrb⟩:=Metric.eventually_nhds_iff.mp hev
  refine ⟨r,hr,?_⟩
  intro s hs hsr
  have hsi (i:A.centers):s < η i:=
    hrb (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hs] using hsr) i
  let e:A.centers→ Base→ V:=fun i=>FS.smooth 0 s (l i)-l i
  have he (i:A.centers):ContDiff ℝ 1 (e i):=
    ((hb i s hs (hsi i)).1.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).sub (hl i)
  have heb (i:A.centers) (x:Base):
      ‖e i x‖ ≤ ε/D∧‖fderiv ℝ (e i) x‖ ≤ ε/D:=by
    have hh:=(hb i s hs (hsi i)).2 x
    refine ⟨hh.1,?_⟩
    change ‖fderiv ℝ (FS.smooth 0 s (l i)-l i) x‖ ≤ _
    rw [fderiv_sub ((hb i s hs (hsi i)).1.differentiable (by simp) x)
      ((hl i).differentiable one_ne_zero x)]
    exact hh.2
  have hsum:=hrestore e (ε/D) (div_nonneg hε.le hD.le) he heb
  have heq:(∑ i:A.centers,restore (i:M) (A.outer i) (e i))=A.smooth 1 s f-f:=by
    simp only [e,ZeM,Finset.sum_sub_distrib]
    change (∑ i:A.centers,restore (i:M) (A.outer i)
      (FS.smooth 0 s (l i))) -
      (∑ i:A.centers,restore (i:M) (A.outer i)
        (localize (i:M) (A.weight i) f))=_
    rw [A.zGT]
    congr 1
    simp only [l,smooth,zd3,Finset.sum_range_one,residual]
  refine ⟨A.ZRy hs hf,?_⟩
  rw [heq] at hsum
  simpa only [mul_div_cancel₀ _ hD.ne'] using hsum
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def zgU (w:Base→ ℝ) (l:Base→ V) (x:Base):Base→L[ℝ] V:=
  w x • fderiv ℝ l x - (fderiv ℝ w x).smulRight (l x)
lemma Zre {w:Base→ ℝ} {l:Base→ V}
    (hw:ContDiff ℝ 1 w) (hl:ContDiff ℝ 1 l):Continuous (zgU w l):=by
  exact (hw.continuous.smul (hl.continuous_fderiv one_ne_zero)).sub
    ((ContinuousLinearMap.smulRightL ℝ Base V).continuous₂.comp
      ((hw.continuous_fderiv one_ne_zero).prodMk hl.continuous))
lemma ZiK {w:Base→ ℝ} {l h:Base→ V} {x:Base}
    (hw:DifferentiableAt ℝ w x) (hh:DifferentiableAt ℝ h x)
    (he:l=ᶠ[𝓝 x] fun y=>w y • h y):
    zgU w l x=(w x)^2 • fderiv ℝ h x:=by
  unfold zgU
  rw [he.fderiv_eq,fderiv_fun_smul hw hh,he.self_of_nhds]
  ext v
  simp only [sub_apply,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply]
  simp only [smul_add,smul_smul,pow_two,mul_comm (w x) ((fderiv ℝ w x) v)]
  abel
lemma ZXm {w:Base→ ℝ} {f g:Base→ V} {x:Base}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    zgU w (g-f) x=zgU w g x-zgU w f x:=by
  unfold zgU
  rw [fderiv_sub hg hf]
  ext v
  simp only [sub_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Pi.sub_apply,smul_sub]
  abel
lemma ZFZ {w:Base→ ℝ} {l:Base→ V} {x:Base} {C:ℝ}
    (hl:‖l x‖ ≤ C) (hd:‖fderiv ℝ l x‖ ≤ C):
    ‖zgU w l x‖ ≤ (‖w x‖+‖fderiv ℝ w x‖)*C:=by
  calc
    _≤ ‖w x • fderiv ℝ l x‖+‖(fderiv ℝ w x).smulRight (l x)‖ :=norm_sub_le _ _
    _=‖w x‖*‖fderiv ℝ l x‖+‖fderiv ℝ w x‖*‖l x‖ :=by
      rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    _≤ ‖w x‖*C+‖fderiv ℝ w x‖*C:=by gcongr
    _=_:=by ring
lemma zSP {K:Set (Base→L[ℝ] V)}
    (hK:IsCompact K) (hI: ∀ L∈ K,Function.Injective L):
    ∃ ε:ℝ,0 < ε∧ ∀ L∈ K,∀ H:Base→L[ℝ] V,
      ‖H-L‖ < ε→ Function.Injective H:=by
  obtain ⟨ε,hε,he⟩:=hK.exists_thickening_subset_open
    ContinuousLinearMap.isOpen_injective hI
  exact ⟨ε,hε,fun L hL H hH=>he
    (Metric.mem_thickening_iff.mpr ⟨L,hL,by simpa only [dist_eq_norm] using hH⟩)⟩
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
public def ziO (p:M) (ψ:M→ ℝ):Base→ ℝ:=localize p ψ (fun _=>1)
lemma zwT (p:M) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ) (hs:tsupport ψ ⊆ (chart p).source):
    ContDiff ℝ ∞ (ziO p ψ):=zdf p hψ hs contMDiff_const
omit [CompactSpace M] in
lemma zjK (p:M):(chart p).MDifferentiable pM 𝓘(ℝ,Base):=
  ⟨(chart_smooth p).mdifferentiableOn (by simp),
    (zd1 p).mdifferentiableOn (by simp)⟩
omit [CompactSpace M] in
lemma zEc {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f) (p:M) {x:Base}
    (hx:x∈ (chart p).target):
    fderiv ℝ (f ∘ (chart p).symm) x=
      (mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
        (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x):=by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp x (hf.mdifferentiable one_ne_zero).mdifferentiableAt
    ((zjK p).mdifferentiableAt_symm hx)
lemma ZDV {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f) (p:M) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ) (hs:tsupport ψ ⊆ (chart p).source)
    {x:Base} (hx:x∈ (chart p).target):
    zgU (ziO p ψ) (localize p ψ f) x=
      (ψ ((chart p).symm x))^4 •
        ((mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
          (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x)):=by
  have hh:DifferentiableAt ℝ (f ∘ (chart p).symm) x:=
    ((hf.mdifferentiable one_ne_zero).mdifferentiableAt.comp x
      ((zjK p).mdifferentiableAt_symm hx)).differentiableAt
  have he:localize p ψ f=ᶠ[𝓝 x]
      fun y=>ziO p ψ y • (f ∘ (chart p).symm) y:=by
    filter_upwards [(chart p).open_target.mem_nhds hx] with y hy
    simp only [ziO,localize,indicator_of_mem hy,smul_eq_mul,mul_one,
      Function.comp_apply]
  rw [ZiK ((zwT p hψ hs).differentiable (by simp) x) hh he,
    zEc hf p hx]
  have hw:ziO p ψ x=(ψ ((chart p).symm x))^2:=by
    simp only [ziO,localize,indicator_of_mem hx,smul_eq_mul,mul_one]
  rw [hw,← pow_mul]
  norm_num
  rfl
lemma zsj {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f) (p:M) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ) (hs:tsupport ψ ⊆ (chart p).source)
    {x:Base} (hx:x∈ (chart p).target) (hw:ψ ((chart p).symm x)≠ 0):
    Function.Injective (zgU (ziO p ψ) (localize p ψ f) x)↔
      Function.Injective (mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)):=by
  rw [ZDV hf p hψ hs hx]
  constructor
  · intro hi
    have hcomp:Function.Injective
        ((mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
          (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x)):=by
      intro v u h
      apply hi
      change (ψ ((chart p).symm x))^4 •
          ((mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
            (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x)) v=_
      exact congrArg ((ψ ((chart p).symm x))^4 • ·) h
    change Function.Injective
      ((mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)) ∘
        (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x)) at hcomp
    exact hcomp.of_comp_right ((zjK p).symm.mfderiv_surjective hx)
  · intro hi
    exact (smul_right_injective V (pow_ne_zero 4 hw)).comp
      (hi.comp ((zjK p).symm.mfderiv_injective hx))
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
namespace OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    ∀ F:M → Space, ContMDiff I₂ I₄ ∞ F → ∀ r:ℝ, ContMDiff I₂ I₄ ∞ (r • F)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    (∀ (p:M) (w:M → ℝ), ContMDiff I₂ 𝓘(ℝ) ∞ w → ∀ a b : ℝ,
     zbU p a ⊆ (ccV p).target → b^2 < a^2 →
     ContMDiff I₂ 𝓘(ℝ) ∞ (zd5 p w a b)) →
    (∀ F:M → Space, ContMDiff I₂ I₄ ∞ F →
     (∀ p v, zcy F p v v ≤ (1/2:ℝ)*g.inner p v v) →
     ∃ h:SmoothMetric M, ∀ p v w, h.inner p v w = g.inner p v w - zcy F p v w) →
    (∀ F:M → Space, ContMDiff I₂ I₄ ∞ F → ∀ r:ℝ, ContMDiff I₂ I₄ ∞ (r • F)) →
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1.H2 :=
  fun hp h M _ _ _ _ _ _ g A p2 p3 => h M g A p2 p3 (hp M g A)

end OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1
end
