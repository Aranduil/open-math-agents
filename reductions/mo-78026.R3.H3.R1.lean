import OMAReductions.R_mo_78026_R3
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
public abbrev Base:=ℝ × ℝ
public abbrev Ambient (n:ℕ):=Fin n→ ℂ
public abbrev Field (n:ℕ):=Base→ Ambient n
public abbrev Scalar:=Base→ ℂ
public def dx:Base:=(1,0)
public def dy:Base:=(0,1)
public def zaa {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v:Base) (F:Base→ E) (p:Base):E:=fderiv ℝ F p v
section Gram
variable {n:ℕ}
public def gramDet (X Y:Ambient n):ℂ:=(X ⬝ᵥ X) * (Y ⬝ᵥ Y) - (X ⬝ᵥ Y) ^ 2
public def liftX (X Y:Ambient n) (ux uy:ℂ):ℂ:=
  ((Y ⬝ᵥ Y) * ux - (X ⬝ᵥ Y) * uy) / gramDet X Y
public def liftY (X Y:Ambient n) (ux uy:ℂ):ℂ:=
  ((X ⬝ᵥ X) * uy - (X ⬝ᵥ Y) * ux) / gramDet X Y
public def zgT (X Y:Ambient n) (ux uy:ℂ):Ambient n:=
  liftX X Y ux uy • X + liftY X Y ux uy • Y
public def zf0 (X Y W:Ambient n):Ambient n:=
  W - zgT X Y (X ⬝ᵥ W) (Y ⬝ᵥ W)
end Gram
section CoordinateCalculus
variable {n:ℕ}
public def zdc (G:Field n) (v w:Base) (p:Base):Ambient n:=
  zf0 (zaa dx G p) (zaa dy G p) (zaa v (zaa w G) p)
public def zig (G:Field n) (v w:Base) (p:Base):ℂ:=
  liftX (zaa dx G p) (zaa dy G p)
    (zaa dx G p ⬝ᵥ zaa v (zaa w G) p)
    (zaa dy G p ⬝ᵥ zaa v (zaa w G) p)
public def zih (G:Field n) (v w:Base) (p:Base):ℂ:=
  liftY (zaa dx G p) (zaa dy G p)
    (zaa dx G p ⬝ᵥ zaa v (zaa w G) p)
    (zaa dy G p ⬝ᵥ zaa v (zaa w G) p)
end CoordinateCalculus
section Elimination
variable {n:ℕ}
public def reconstruct (G:Field n) (ux uy:Scalar) (V:Field n):Field n:=
  fun p=>zgT (zaa dx G p) (zaa dy G p) (ux p) (uy p) + V p
public def zfU (G:Field n) (ux uy:Scalar) (v w:Base) (p:Base):ℂ:=
  zig G v w p * ux p + zih G v w p * uy p
public def zbQ (G:Field n):Field n:=zdc G dy dy
public def zfN (G:Field n) (v w:Base) (p:Base):ℂ:=
  (zdc G v w p ⬝ᵥ zbQ G p) / (zbQ G p ⬝ᵥ zbQ G p)
public def zi5 (G V₀:Field n) (ux uy hyy:Scalar):Field n:=fun p=>
  V₀ p + ((zaa dy uy p - zfU G ux uy dy dy p - hyy p / 2) /
    (zbQ G p ⬝ᵥ zbQ G p)) • zbQ G p
public def zgx (G V₀:Field n) (hxx hyy:Scalar) (p:Base):ℂ:=
  hxx p / 2 + zdc G dx dx p ⬝ᵥ V₀ p - zfN G dx dx p * hyy p / 2
public def zf2 (G V₀:Field n) (hxy hyy:Scalar) (p:Base):ℂ:=
  hxy p + 2 * (zdc G dx dy p ⬝ᵥ V₀ p) - zfN G dx dy p * hyy p
end Elimination
section Parametrix
variable {n:ℕ}
public def znU (τ:ℝ) (G V₀:Field n) (hxx hyy:Scalar):Scalar:=
  fun p=>((τ:ℂ) / Complex.I) * zgx G V₀ hxx hyy p
public def znV (τ:ℝ) (G V₀:Field n) (hxy hyy:Scalar):Scalar:=
  fun p=>((τ:ℂ) / Complex.I) * zf2 G V₀ hxy hyy p
public def zr3 (τ:ℝ) (G V₀:Field n) (hxx hxy hyy:Scalar):Field n:=
  let ux:=znU τ G V₀ hxx hyy
  let uy:=znV τ G V₀ hxy hyy
  reconstruct G ux uy (zi5 G V₀ ux uy hyy)
end Parametrix
section LinearStructure
variable {n:ℕ}
public abbrev Tensor:=Base→ Fin 3→ ℂ
public def component (h:Tensor) (i:Fin 3):Scalar:=fun p=>h p i
public def zeu (τ:ℝ) (G V:Field n) (h:Tensor):Field n:=
  zr3 τ G V (component h 0) (component h 1) (component h 2)
end LinearStructure
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace WE
variable {E F G H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def WB (U:Set E) (s:ℝ) (m:ℕ) (C:ℝ) (f:E→ F):Prop:=
  ∀ j≤ m,∀ x∈ U,s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖ ≤ C
lemma WB.mono_const {U:Set E} {s C D:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) (hCD:C≤ D):WB U s m D f:=
  fun j hj x hx=>(h j hj x hx).trans hCD
lemma WB.norm_le {U:Set E} {s C:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) {x:E} (hx:x∈ U):‖f x‖ ≤ C:=by
  simpa only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero] using h 0 (Nat.zero_le m) x hx
lemma WB.zgn {U:Set E} {s C:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) (hs:0 < s) {j:ℕ} (hj:j≤ m) {x:E} (hx:x∈ U):
    ‖iteratedFDerivWithin ℝ j f U x‖ ≤ C / s ^ j:=by
  apply (le_div_iff₀ (pow_pos hs j)).2
  simpa only [mul_comm] using h j hj x hx
lemma WB.add {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ} {f g:E→ F}
    (hs:0≤ s) (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (C + D) (fun x=>f x + g x):=by
  intro j hj x hx
  rw [fun_iteratedFDerivWithin_add_apply ((hf.of_le (m:=(j:ℕ∞ω)) (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))).contDiffWithinAt hx)
    ((hg.of_le (m:=(j:ℕ∞ω)) (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))).contDiffWithinAt hx) hU hx]
  calc
    _≤ s ^ j * (‖iteratedFDerivWithin ℝ j f U x‖ + ‖iteratedFDerivWithin ℝ j g U x‖):=by
      gcongr
      exact norm_add_le _ _
    _≤ C + D:=by rw [mul_add]; exact add_le_add (hbf j hj x hx) (hbg j hj x hx)
lemma WB.linear {U:Set E} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ} {f:E→ F}
    (hs:0≤ s) (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (L:F→L[ℝ] G):
    WB U s m (‖L‖ * C) (L ∘ f):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (‖L‖ * ‖iteratedFDerivWithin ℝ j f U x‖):=by
      gcongr
      exact L.norm_iteratedFDerivWithin_comp_left (n:=j) (N:= ∞) (hf.contDiffWithinAt hx) hU hx (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _=‖L‖ * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖):=by ring
    _≤ ‖L‖ * C:=mul_le_mul_of_nonneg_left (hb j hj x hx) (norm_nonneg _)
lemma ZSS (j:ℕ):(∑ i∈ Finset.range (j + 1),(j.choose i:ℝ))=2 ^ j:=by
  simpa only [one_pow,one_mul,show (1:ℝ) + 1=2 by norm_num] using (add_pow (1:ℝ) 1 j).symm
lemma zB6 {s C D:ℝ} (hs:0≤ s) (hC:0≤ C) (_hD:0≤ D)
    (j:ℕ) (a b:ℕ→ ℝ) (_ha: ∀ i,0≤ a i) (hb: ∀ i,0≤ b i)
    (haB: ∀ i≤ j,s ^ i * a i≤ C) (hbB: ∀ i≤ j,s ^ i * b i≤ D):
    s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) * a i * b (j - i))≤
      2 ^ j * C * D:=by
  calc
    _= ∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) * (s ^ i * a i) *
        (s ^ (j - i) * b (j - i)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hij:i≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have he:s ^ j=s ^ i * s ^ (j - i):=by rw [← pow_add,Nat.add_sub_of_le hij]
      rw [he]
      ring
    _≤ ∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) * C * D:=by
      apply Finset.sum_le_sum
      intro i hi
      have hij:i≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hh:=mul_le_mul (haB i hij) (hbB (j - i) (Nat.sub_le j i))
        (mul_nonneg (pow_nonneg hs _) (hb _)) hC
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (j.choose i))
    _=_:=by rw [← Finset.sum_mul,← Finset.sum_mul,ZSS]
lemma WB.bilinear {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f:E→ F} {g:E→ G} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g)
    (B:F→L[ℝ] G→L[ℝ] H):
    WB U s m (‖B‖ * (2 ^ m * C * D)) (fun x=>B (f x) (g x)):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (‖B‖ * ∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact B.norm_iteratedFDerivWithin_le_of_bilinear (n:=j) (N:= ∞) hf hg hU hx (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _=‖B‖ * (s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖)):=by ring
    _≤ ‖B‖ * (2 ^ j * C * D):=by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      exact zB6 hs hC hD j _ _ (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
        (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
lemma WB.clm_apply {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f:E→ F→L[ℝ] G} {g:E→ F} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2 ^ m * C * D) (fun x=>f x (g x)):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact norm_iteratedFDerivWithin_clm_apply (n:=j) (N:= ∞) hf hg hU hx
        (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _≤ 2 ^ j * C * D:=zB6 hs hC hD j _ _
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
      (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
lemma zjm {V K:Set F} (hV:UniqueDiffOn ℝ V) (hK:IsCompact K)
    (hKV:K ⊆ V) {g:F→ G} (hg:ContDiffOn ℝ ∞ g V) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ j≤ m,∀ y∈ K,‖iteratedFDerivWithin ℝ j g V y‖ ≤ D:=by
  have hb (j:ℕ): ∃ C,∀ y∈ K,‖iteratedFDerivWithin ℝ j g V y‖ ≤ C:=
    hK.exists_bound_of_continuousOn ((hg.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤)) hV).mono hKV)
  induction m with
  | zero=>
    obtain ⟨C,hC⟩:=hb 0
    refine ⟨max 1 C,le_max_left _ _,?_⟩
    intro j hj y hy
    have:j=0:=by omega
    subst j
    exact (hC y hy).trans (le_max_right _ _)
  | succ m ih=>
    obtain ⟨D,hD,hd⟩:=ih
    obtain ⟨C,hC⟩:=hb (m + 1)
    refine ⟨max D C,hD.trans (le_max_left _ _),?_⟩
    intro j hj y hy
    by_cases hjm:j≤ m
    · exact (hd j hjm y hy).trans (le_max_left _ _)
    · have:j=m + 1:=by omega
      subst j
      exact (hC y hy).trans (le_max_right _ _)
lemma WB.component {ι:Type*} [Fintype ι] {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} {f:E→ ι→ F} (hs:0≤ s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (i:ι):
    WB U s m C (fun x=>f x i):=by
  have hh:=hb.linear hU hs hf (ContinuousLinearMap.proj i)
  apply hh.mono_const
  apply mul_le_of_le_one_left hC
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul,ContinuousLinearMap.proj_apply] using norm_le_pi_norm x i
lemma zdF (U:Set E) (s:ℝ) (m:ℕ):
    WB U s m 0 (fun _:E=>(0:F)):=by
  intro j hj x hx
  simp
lemma WB.finset_sum {ι:Type*} {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} {m:ℕ} (hs:0≤ s) (a:Finset ι) (C:ι→ ℝ) (f:ι→ E→ F)
    (hf: ∀ i∈ a,ContDiffOn ℝ ∞ (f i) U)
    (hb: ∀ i∈ a,WB U s m (C i) (f i)):
    WB U s m (∑ i∈ a,C i) (fun x=> ∑ i∈ a,f i x):=by
  classical
  induction a using Finset.induction_on with
  | empty=>simpa using zdF U s m
  | @insert i a hi ih=>
    have ha:=ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
      (fun j hj=>hb j (Finset.mem_insert_of_mem hj))
    have hh:=(hb i (Finset.mem_insert_self i a)).add hU hs
      (hf i (Finset.mem_insert_self i a))
      (ContDiffOn.sum (fun j hj=>hf j (Finset.mem_insert_of_mem hj))) ha
    simpa only [Finset.sum_insert hi] using hh
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zav
public abbrev Base:=ℝ × ℝ
public abbrev CVec (n:ℕ):=Fin n→ ℂ
public abbrev RVec (n:ℕ):=Fin n→ ℝ
public def zh6 (n:ℕ):CVec n→L[ℝ] RVec n:=
  ContinuousLinearMap.pi fun i=>Complex.reCLM.comp (ContinuousLinearMap.proj i)
end zav
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace NF
public abbrev Vec:=Fin 4→ ℝ
public def gramDet (X Y:Vec):ℝ:=(X ⬝ᵥ X) * (Y ⬝ᵥ Y) - (X ⬝ᵥ Y) ^ 2
end NF
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
public abbrev Index:=ℤ × ℤ
public abbrev Base:=ℝ × ℝ
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
public def zlm:ContDiffBump (0:Base):=⟨1,2,by norm_num,by norm_num⟩
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace WE
open Set
variable {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma WB.zgY {U:Set E} {V:Set F}
    (hU:UniqueDiffOn ℝ U) (hV:UniqueDiffOn ℝ V) {s C D:ℝ} {m:ℕ}
    {f:E→ F} {g:F→ G} (hs:0 < s) (hs1:s≤ 1) (hC:1≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g V) (hUV:MapsTo f U V)
    (hcoord: ∀ j,1≤ j→ j≤ m→ ∀ x∈ U,‖iteratedFDerivWithin ℝ j f U x‖ ≤ C)
    (hb:WB V s m D g):
    WB U s m ((m.factorial:ℝ) * D * C ^ m) (g ∘ f):=by
  intro j hj x hx
  have hi (i:ℕ) (hi1:1≤ i) (hij:i≤ j):
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ C ^ i:=by
    refine (hcoord i hi1 (hij.trans hj) x hx).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ hC hi1
  have ho (i:ℕ) (hij:i≤ j):
      ‖iteratedFDerivWithin ℝ i g V (f x)‖ ≤ D / s ^ j:=by
    refine (hb.zgn hs (hij.trans hj) (hUV hx)).trans ?_
    exact div_le_div_of_nonneg_left hD (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hij)
  have hn:(j:ℕ∞ω)≤ ∞ :=by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤)
  have hh:=norm_iteratedFDerivWithin_comp_le hg hf hn hV hU hUV hx ho hi
  calc
    _≤ s ^ j * ((j.factorial:ℝ) * (D / s ^ j) * C ^ j):=
      mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _=(j.factorial:ℝ) * D * C ^ j:=by field_simp
    _≤ (m.factorial:ℝ) * D * C ^ m:=by gcongr
end WE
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
public def zaW (U:Set E) (reference:E→ F) (r:ℝ) (f:E→ F):Prop:=
  ∀ x∈ U,‖f x - reference x‖ < r
end zbx
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM
open SR.WE
public abbrev RVec (n:ℕ):=Fin n→ ℝ
public abbrev RField (n:ℕ):=Base→ RVec n
public def zaQ (X Y W:RVec 4):RVec 4:=
  W - (((Y ⬝ᵥ Y) * (X ⬝ᵥ W) - (X ⬝ᵥ Y) * (Y ⬝ᵥ W)) /
    NF.gramDet X Y) • X -
    (((X ⬝ᵥ X) * (Y ⬝ᵥ W) - (X ⬝ᵥ Y) * (X ⬝ᵥ W)) /
    NF.gramDet X Y) • Y
public def zgw (F:RField 4):RField 4:=fun p=>
  zaQ (zaa dx F p) (zaa dy F p) (zaa dy (zaa dy F) p)
public structure zb6 (F:RField 4) (U:Set Base):Prop where
  isOpen:IsOpen U
  determinant: ∀ p∈ U,NF.gramDet (zaa dx F p) (zaa dy F p)≠ 0
  good: ∀ p∈ U,zgw F p≠ 0
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zdV
open SR.WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuN:Set (Fin 2→ ℝ):={p | 0 < p 0∧0 < p 1}
end zdV
end SR
namespace SR
namespace zdV
open SR.WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zb0 (ψ u:E→ ℝ):E→ ℝ:=fun p=>ψ p * Real.sqrt (u p)
lemma zy3 {U:Set E} {ψ u:E→ ℝ}
    (hψ:ContDiffOn ℝ ∞ ψ U) (hu:ContDiffOn ℝ ∞ u U)
    (hpos: ∀ p∈ U,0 < u p):ContDiffOn ℝ ∞ (zb0 ψ u) U:=
  hψ.mul (hu.sqrt (fun p hp=>ne_of_gt (hpos p hp)))
end zdV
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
public abbrev Tensor:=Fin 3→ ℝ
public def zbV:Fin 3→ Base:= ![dx,dx,dy]
public def zbW:Fin 3→ Base:= ![dx,dy,dy]
public def evaluate (A:Tensor) (v w:Base):ℝ:=
  A 0 * v.1 * w.1 + A 1 * (v.1 * w.2 + v.2 * w.1) + A 2 * v.2 * w.2
public def pullback (J:Base→L[ℝ] Base):Tensor→L[ℝ] Tensor:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A i=>evaluate A (J (zbV i)) (J (zbW i))
    map_add':=by intro A B; ext i; simp only [evaluate,Pi.add_apply]; ring
    map_smul':=by intro c A; ext i; simp only [evaluate,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
public def zcS (χ:Base→ Base) (p:Base):Tensor→L[ℝ] Tensor:=
  pullback (fderiv ℝ χ p)
public def coefficient (Q:Base→ Tensor→L[ℝ] ℝ) (e:Base→ Base) (A:Base→ Tensor):Base→ ℝ:=
  fun p=>Q p (A (e p))
end zae
end SR
namespace SR
namespace zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
lemma zpU {U V:Set Base} {Q:Base→ Tensor→L[ℝ] ℝ}
    {e:Base→ Base} {A:Base→ Tensor} (hQ:ContDiffOn ℝ ∞ Q V)
    (he:ContDiffOn ℝ ∞ e V) (heU:MapsTo e V U) (hA:ContDiffOn ℝ ∞ A U):
    ContDiffOn ℝ ∞ (coefficient Q e A) V:=
  hQ.clm_apply (hA.comp he heU)
lemma zoG {U V:Set Base} {Q:Base→ Tensor→L[ℝ] ℝ}
    {e:Base→ Base} {reference A:Base→ Tensor} {r ρ R:ℝ}
    (heU:MapsTo e V U)
    (hmargin: ∀ p∈ V,ρ + ‖Q p‖ * r≤ coefficient Q e reference p∧
      coefficient Q e reference p≤ R - ‖Q p‖ * r)
    (hA:zaW U reference r A):MapsTo (coefficient Q e A) V (Icc ρ R):=by
  intro p hp
  have hnorm:‖coefficient Q e A p - coefficient Q e reference p‖ ≤ ‖Q p‖ * r:=by
    rw [coefficient,coefficient,← map_sub]
    exact (ContinuousLinearMap.le_opNorm (Q p) _).trans
      (mul_le_mul_of_nonneg_left (hA (e p) (heU hp)).le (norm_nonneg _))
  have hb:=abs_le.mp (show |coefficient Q e A p - coefficient Q e reference p| ≤ ‖Q p‖ * r by
    simpa only [Real.norm_eq_abs] using hnorm)
  obtain ⟨hl,hu⟩:=hmargin p hp
  constructor <;> linarith
end zae
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zoM {U:Set E} (hU:IsOpen U) {f:E→ F}
    (hfs:tsupport f ⊆ U) (hf:ContDiffOn ℝ ∞ f U):ContDiff ℝ ∞ f:=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hz:f=ᶠ[nhds x] 0:=notMem_tsupport_iff_eventuallyEq.mp (fun hh=>hx (hfs hh))
    exact contDiffAt_const.congr_of_eventuallyEq hz
end WE
end SR
namespace SR
namespace WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma zlF {U K:Set E} {f:E→ F} (hK:IsClosed K)
    (hf: ∀ x∈ U,x ∉ K→ f x=0):tsupport (U.indicator f) ⊆ K:=by
  classical
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  by_cases hxU:x∈ U
  · exact hx (by rw [indicator_of_mem hxU,hf x hxU hn])
  · exact hx (indicator_of_notMem hxU _)
lemma zmD {U K:Set E} (hU:IsOpen U) (hK:IsClosed K)
    (hKU:K ⊆ U) {f:E→ F} (hf:ContDiffOn ℝ ∞ f U)
    (hz: ∀ x∈ U,x ∉ K→ f x=0):ContDiff ℝ ∞ (U.indicator f):=by
  classical
  apply zoM hU ((zlF hK hz).trans hKU)
  apply hf.congr
  intro x hx
  exact indicator_of_mem hx f
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
public def za9:Plane ≃L[ℝ] Base:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.piFinTwo ℝ (fun _=>ℝ))
public def sC:Space ≃L[ℝ] RVec 4:=EuclideanSpace.equiv (Fin 4) ℝ
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zdn (p:M):Base→ M:=
  (extChartAt pM p).symm ∘ za9.symm
public def zAk (g:SmoothMetric M) (φ:Base→ M) (x v w:Base):ℝ:=
  g.inner (φ x) (mfderiv 𝓘(ℝ,Base) pM φ x v)
    (mfderiv 𝓘(ℝ,Base) pM φ x w)
public def zbP (g:SmoothMetric M) (p:M) (x:Base):zae.Tensor:=
  fun i=>zAk g (zdn p) x
    (zae.zbV i) (zae.zbW i)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.RM
open Set Polynomial
public def zaF {n:ℕ} (B:Fin 3→ RVec n) (v:Base):RVec n:=
  v.1 ^ 2 • B 0 + (2 * v.1 * v.2) • B 1 + v.2 ^ 2 • B 2
public def Good {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base):Prop:=
  ξ≠ 0∧zaF B (-ξ.2,ξ.1)≠ 0
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.RM SR.zae
open Set
public def zdC (ξ:Base):zae.Tensor:= ![ξ.1 ^ 2,ξ.1 * ξ.2,ξ.2 ^ 2]
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set
public def zaf (F:RField 4) (v w:Base) (p:Base):RVec 4:=
  zaQ (zaa dx F p) (zaa dy F p) (zaa v (zaa w F) p)
public def zak (F:RField 4) (p:Base):Fin 3→ RVec 4:=
  ![zaf F dx dx p,zaf F dx dy p,zaf F dy dy p]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def ccV (p:M):OpenPartialHomeomorph M SM.Base:=
  (chartAt Plane p).trans za9.toHomeomorph.toOpenPartialHomeomorph
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zav (zh6)
public def zaq {n:ℕ} (F:RField n) (v w p:Base):ℝ:=
  zaa v F p ⬝ᵥ zaa w F p
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.WE
public abbrev zb4 (ι:Type*):=ι ⊕ (Σ i:ι,{j:ι // j≠ i} × Bool)
public def zgv {ι:Type*} (φ:ι→ Base→ ℝ):zb4 ι→ Base→ ℝ
  | .inl i=>fun p=>2 * φ i p
  | .inr ⟨i,j,b⟩=>if b then (fun p=>φ i p - φ j p) else (fun p=>φ i p + φ j p)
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
public structure zdu (U V:Set Base) (s r ρ R:ℝ) (reference:Base→ Tensor)
    (F:RField 4) (ψ:Base→ ℝ) (Q:Base→ Tensor→L[ℝ] ℝ) (χ e:Base→ Base):Prop where
  openU:IsOpen U
  smoothF:ContDiff ℝ ∞ F
  domain:zb6 F V
  smoothPsi:ContDiffOn ℝ ∞ ψ V
  smoothQ:ContDiffOn ℝ ∞ Q V
  smoothChi:ContDiffOn ℝ ∞ χ U
  smoothInv:ContDiffOn ℝ ∞ e V
  chiInto:MapsTo χ U V
  invInto:MapsTo e V U
  smoothPullback:ContDiffOn ℝ ∞ (zcS χ) U
  margin: ∀ p∈ V,ρ + ‖Q p‖ * r≤ coefficient Q e reference p∧
    coefficient Q e reference p≤ R - ‖Q p‖ * r
variable {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
lemma zdu.zgh (h:zdu U V s r ρ R reference F ψ Q χ e)
    (hρ:0 < ρ) {A:Base→ Tensor} (hA:ContDiffOn ℝ ∞ A U)
    (hball:zaW U reference r A):
    ContDiffOn ℝ ∞ (zb0 ψ (coefficient Q e A)) V:=by
  have hR:=zoG h.invInto h.margin hball
  exact zy3 h.smoothPsi
    (zpU h.smoothQ h.smoothInv h.invInto hA)
    (fun p hp=>hρ.trans_le (hR hp).1)
end zae
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace WE
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WB.smul_real {U:Set A} (hU:UniqueDiffOn ℝ U)
    {s C D:ℝ} {m:ℕ} {c:A→ ℝ} {f:A→ E}
    (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hc:ContDiffOn ℝ ∞ c U) (hf:ContDiffOn ℝ ∞ f U)
    (hbc:WB U s m C c) (hbf:WB U s m D f):
    WB U s m (2 ^ m * C * D) (fun x=>c x • f x):=by
  have h:=hbc.bilinear hU hs hC hD hc hf hbf (ContinuousLinearMap.lsmul ℝ ℝ)
  apply h.mono_const
  exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.opNorm_lsmul_le
end WE
end SR
end
section
open scoped ContDiff
namespace SR
namespace WE
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zcw:List A→ (A→ E)→ A→ E
  | [],f=>f
  | v::vs,f=>fun x=>fderiv ℝ (zcw vs f) x v
lemma znH {U:Set A} (hU:IsOpen U) {f:A→ E}
    (hf:ContDiffOn ℝ ∞ f U) (vs:List A):
    ContDiffOn ℝ ∞ (zcw vs f) U:=by
  induction vs with
  | nil=>exact hf
  | cons v vs ih=>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
end WE
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE
public abbrev Base:=Fin 2→ ℝ
public abbrev Space:=Fin 4→ ℝ
public abbrev zlI:=Fin 2 ⊕ (Fin 7 × Fin 4)
public abbrev LowJet:=zlI→ ℝ
public def cvV (v:Fin 2):Base:=Pi.single v 1
public def lowWord:Fin 7→ List (Fin 2):=
  ![[],[0],[1],[0,0],[0,1],[1,0],[1,1]]
public def jet (G:Base→ Space) (w:List (Fin 2)) (a:Fin 4) (p:Base):ℝ:=
  zcw (w.map cvV) (fun q=>G q a) p
public def lowJet (G:Base→ Space) (p:Base):LowJet
  | Sum.inl i=>p i
  | Sum.inr (w,a)=>jet G (lowWord w) a p
lemma zim {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (w:List (Fin 2)) (a:Fin 4):
    ContDiff ℝ ∞ (jet G w a):=by
  have h:=znH isOpen_univ (contDiff_pi.mp hG a).contDiffOn
    (w.map cvV)
  exact contDiffOn_univ.mp h
lemma zep {G:Base→ Space} (hG:ContDiff ℝ ∞ G):ContDiff ℝ ∞ (lowJet G):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>exact (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).contDiff
  | inr i=>exact zim hG (lowWord i.1) i.2
end JP
end SR
end
section
open scoped BigOperators Matrix
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
lemma Zwd (r:ℕ) (b:Fin (r + 1)→ ℝ)
    (hb:Function.Injective b):
    ∃ c:Fin (r + 1)→ ℝ,∀ j:Fin (r + 1),
      ∑ i,c i * b i ^ j.val=if j=0 then 1 else 0:=by
  let A:Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ:=(Matrix.vandermonde b).transpose
  have hdet:A.det≠ 0:=by
    simpa only [A,Matrix.det_transpose] using Matrix.det_vandermonde_ne_zero_iff.mpr hb
  have hunit:IsUnit A:=(Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨c,hc⟩:=(Matrix.mulVec_surjective_iff_isUnit.mpr hunit) (Pi.single 0 1)
  refine ⟨c,?_⟩
  intro j
  have h:=congrFun hc j
  simpa only [A,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
    Matrix.vandermonde_apply,Pi.single_apply,mul_comm] using h
lemma ZwI (r:ℕ):
    ∃ c:Fin (r + 1)→ ℝ,∀ j:Fin (r + 1),
      ∑ i,c i * ((i.val + 1:ℕ):ℝ) ^ j.val=if j=0 then 1 else 0:=by
  apply Zwd r
  intro i j hij
  apply Fin.ext
  exact Nat.add_right_cancel (Nat.cast_injective hij)
public def monomial (α:Fin 2→ ℕ) (x:Base):ℝ:= ∏ i,x i ^ α i
public def degree (α:Fin 2→ ℕ):ℕ:= ∑ i,α i
lemma ZFw (α:Fin 2→ ℕ) (a:ℝ) (x:Base):
    monomial α (a • x)=a ^ degree α * monomial α x:=by
  simp only [monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    degree,Finset.prod_pow_eq_pow_sum]
public def dilate (K:Base→ ℝ) (a:ℝ) (x:Base):ℝ:=(a ^ 2)⁻¹ * K (a⁻¹ • x)
lemma Zax (K:Base→ ℝ) (α:Fin 2→ ℕ) {a:ℝ} (ha:0 < a):
    (∫ x,monomial α x * dilate K a x)=a ^ degree α * ∫ x,monomial α x * K x:=by
  have hdim:Module.finrank ℝ Base=2:=by simp [Base]
  have hm (x:Base):monomial α x=a ^ degree α * monomial α (a⁻¹ • x):=by
    rw [← ZFw,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have heq:(fun x=>monomial α x * dilate K a x)=
      (fun x=>(a ^ degree α / a ^ 2) *
        ((fun y=>monomial α y * K y) (a⁻¹ • x))):=by
    funext x
    rw [hm x]
    unfold dilate
    ring
  rw [heq,integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x=>monomial α x * K x) ha.le]
  rw [hdim,smul_eq_mul]
  field_simp [ha.ne']
end FS
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
lemma Zrd (α:Fin 2→ ℕ):Continuous (monomial α):=by
  unfold monomial
  fun_prop
lemma zpq {K:Base→ ℝ} (hK:ContDiff ℝ ∞ K) (a:ℝ):
    ContDiff ℝ ∞ (dilate K a):=
  contDiff_const.mul (hK.comp (contDiff_id.const_smul a⁻¹))
lemma zmA {K:Base→ ℝ} (hK:HasCompactSupport K) {a:ℝ} (ha:a≠ 0):
    HasCompactSupport (dilate K a):=by
  let e:Base ≃ₜ Base:=Homeomorph.smul (Units.mk0 a⁻¹ (inv_ne_zero ha))
  have h:=(hK.comp_homeomorph e).mul_left (f:=fun _=>(a ^ 2)⁻¹)
  exact h
lemma ZBK {K:Base→ ℝ} (hK:Continuous K) (hKc:HasCompactSupport K)
    (α:Fin 2→ ℕ) {a:ℝ} (ha:a≠ 0):
    Integrable (fun x=>monomial α x * dilate K a x):=by
  have hd:Continuous (dilate K a):=
    continuous_const.mul (hK.comp (continuous_id.const_smul a⁻¹))
  exact ((Zrd α).mul hd).integrable_of_hasCompactSupport
    (zmA hKc ha).mul_left
lemma Zay {r:ℕ} {K:Base→ ℝ}
    (hK:Continuous K) (hKc:HasCompactSupport K)
    (b c:Fin (r + 1)→ ℝ) (hb: ∀ i,0 < b i) (α:Fin 2→ ℕ):
    (∫ x,monomial α x * (∑ i,c i * dilate K (b i) x))=
      (∑ i,c i * b i ^ degree α) * ∫ x,monomial α x * K x:=by
  have hi (i:Fin (r + 1)):Integrable (fun x=>c i * (monomial α x * dilate K (b i) x)):=
    (ZBK hK hKc α (hb i).ne').const_mul (c i)
  have heq:(fun x=>monomial α x * (∑ i,c i * dilate K (b i) x))=
      (fun x=> ∑ i,c i * (monomial α x * dilate K (b i) x)):=by
    funext x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq,integral_finsetSum _ (fun i _=>hi i)]
  simp_rw [integral_const_mul,Zax K α (hb _)]
  simp only [← mul_assoc,← Finset.sum_mul]
public def zCG:ContDiffBump (0:Base):=⟨1,2,by norm_num,by norm_num⟩
public def zCH:Base→ ℝ:=zCG.normed volume
lemma ZRB:ContDiff ℝ ∞ zCH:=zCG.contDiff_normed
lemma Zoo:HasCompactSupport zCH:=zCG.hasCompactSupport_normed
lemma ZBN:(∫ x,zCH x)=1:=zCG.integral_normed
lemma zzA (r:ℕ):
    ∃ K:Base→ ℝ,ContDiff ℝ ∞ K∧HasCompactSupport K∧
      (∫ x,K x)=1∧ ∀ α:Fin 2→ ℕ,1≤ degree α→ degree α≤ r→
        (∫ x,monomial α x * K x)=0:=by
  let f:Base→ ℝ:=zCH
  have hfs:ContDiff ℝ ∞ f:=ZRB
  have hfc:HasCompactSupport f:=Zoo
  have hfi:(∫ x,f x)=1:=ZBN
  let b:Fin (r + 1)→ ℝ:=fun i=>((i.val + 1:ℕ):ℝ)
  have hb (i:Fin (r + 1)):0 < b i:=by dsimp [b]; positivity
  obtain ⟨c,hc⟩:=ZwI r
  let K:Base→ ℝ:=fun x=> ∑ i,c i * dilate f (b i) x
  have hs:ContDiff ℝ ∞ K:=ContDiff.sum (fun i _=>(contDiff_const (c:=c i)).mul (zpq hfs (b i)))
  have hk:HasCompactSupport K:=by
    have hh:=HasCompactSupport.finset_sum (s:=Finset.univ)
      (f:=fun i x=>c i * dilate f (b i) x)
      (fun i _=>(zmA hfc (hb i).ne').mul_left)
    have heq:(∑ i,fun x=>c i * dilate f (b i) x)=K:=by
      funext x
      simp only [K,Finset.sum_apply]
    exact heq ▸ hh
  refine ⟨K,hs,hk,?_,?_⟩
  · let α:Fin 2→ ℕ:=fun _=>0
    have hm:=Zay hfs.continuous hfc b c hb α
    have hm':(∫ x,K x)=(∑ i,c i) * ∫ x,f x:=by
      simpa only [α,degree,Finset.sum_const_zero,monomial,pow_zero,
        Finset.prod_const_one,one_mul,mul_one] using hm
    rw [hfi,mul_one] at hm'
    exact hm'.trans (by simpa using hc 0)
  · intro α hα hαr
    have hm:=Zay hfs.continuous hfc b c hb α
    let j:Fin (r + 1):=⟨degree α,by omega⟩
    have hj:j≠ 0:=by intro he; have:=congrArg Fin.val he; dsimp [j] at this; omega
    have hcancel:=hc j
    simp only [ite_eq_right_iff.mpr (fun h=>(hj h).elim)] at hcancel
    have heq:(∑ i,c i * b i ^ degree α)=0:=hcancel
    exact hm.trans (by rw [heq,zero_mul])
end FS
end SR
end
section
open scoped ContDiff Convolution
namespace SR
namespace FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
public def kernel (r:ℕ):Base→ ℝ:=Classical.choose (zzA r)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def smooth (r:ℕ) (s:ℝ) (f:Base→ E):Base→ E:=
  (dilate (kernel r) s) ⋆[lsmul ℝ ℝ,volume] f
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def residual (s:ℝ):ℕ→ (Base→ E)→ (Base→ E)
  | 0,f=>f
  | n + 1,f=>residual s n f - smooth 0 s (residual s n f)
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zd3 (n:ℕ) (s:ℝ) (f:Base→ E):Base→ E:=
  ∑ i∈ Finset.range n,smooth 0 s (residual s i f)
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def chart (p:M):OpenPartialHomeomorph M Base:=
  (chartAt Plane p).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toOpenPartialHomeomorph
lemma chart_source (p:M):(chart p).source=(chartAt Plane p).source:=by
  simp [chart]
variable [IsManifold pM ∞ M]
lemma chart_smooth (p:M):
    ContMDiffOn pM 𝓘(ℝ,Base) ∞ (chart p) (chart p).source:=by
  rw [chart_source]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
lemma zd1 (p:M):
    ContMDiffOn 𝓘(ℝ,Base) pM ∞ (chart p).symm (chart p).target:=by
  have h:=(contMDiffOn_chart_symm (I:=pM) (x:=p) (n:= ∞)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contMDiff.contMDiffOn
    (fun x (hx:x∈ (chart p).target)=>by simpa [chart] using hx)
  simpa [chart] using h
public structure SmoothingAtlas (M:Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold pM ∞ M] where
  centers:Finset M
  weight:centers→ M→ ℝ
  outer:centers→ M→ ℝ
  weight_smooth: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (weight i)
  weight_support: ∀ i,tsupport (weight i) ⊆ (chart (i:M)).source
  outer_smooth: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (outer i)
  outer_support: ∀ i,tsupport (outer i) ⊆ (chart (i:M)).source
  outer_one: ∀ i x,x∈ tsupport (weight i)→ outer i x=1
  partition: ∀ x,∑ i,(weight i x) ^ 2=1
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM zae Set
public structure zaT where
  ξ:Fin 3→ Base
  Q:Fin 3→ zae.Tensor→L[ℝ] ℝ
  decomposition: ∀ H,∑ i,Q i H • zdC (ξ i)=H
  nonzero: ∀ i,ξ i≠ 0
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def za5 (ξ:SM.Base):SM.Base→L[ℝ] ℝ:=
  ξ.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + ξ.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
public def zaz (f:SM.Base→ ℝ) (x:SM.Base):SM.Base:=
  (fderiv ℝ f x dx,fderiv ℝ f x dy)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM Set
public def zAG (ξ:Base):Base→ₗ[ℝ] Base where
  toFun p:=(ξ.1 * p.1 + ξ.2 * p.2,-ξ.2 * p.1 + ξ.1 * p.2)
  map_add' p q:=by ext <;> simp <;> ring
  map_smul' c p:=by ext <;> simp <;> ring
public def zAH (ξ:Base):Base→ₗ[ℝ] Base where
  toFun p:=((ξ.1 * p.1 - ξ.2 * p.2) / (ξ.1^2 + ξ.2^2),
    (ξ.2 * p.1 + ξ.1 * p.2) / (ξ.1^2 + ξ.2^2))
  map_add' p q:=by ext <;> simp <;> ring
  map_smul' c p:=by ext <;> simp <;> ring
lemma ztP {ξ:Base} (hξ:ξ≠ 0):0 < ξ.1^2 + ξ.2^2:=by
  by_contra h
  have ha:ξ.1=0:=by nlinarith [sq_nonneg ξ.1,sq_nonneg ξ.2]
  have hb:ξ.2=0:=by nlinarith [sq_nonneg ξ.1,sq_nonneg ξ.2]
  exact hξ (Prod.ext ha hb)
lemma ZIr {ξ:Base} (hξ:ξ≠ 0):
    Function.LeftInverse (zAH ξ) (zAG ξ):=by
  intro p
  have hd:=(ztP hξ).ne'
  ext <;> simp only [zAG,zAH,LinearMap.coe_mk,AddHom.coe_mk] <;>
    field_simp <;> ring
lemma ZIs {ξ:Base} (hξ:ξ≠ 0):
    Function.RightInverse (zAH ξ) (zAG ξ):=by
  intro p
  have hd:=(ztP hξ).ne'
  ext <;> simp only [zAG,zAH,LinearMap.coe_mk,AddHom.coe_mk] <;>
    field_simp <;> ring
public def zbf (ξ:Base) (hξ:ξ≠ 0):Base ≃L[ℝ] Base:=
  (LinearEquiv.ofLinearMap (zAG ξ) (zAH ξ)
    (LinearMap.ext (ZIs hξ))
    (LinearMap.ext (ZIr hξ))).toContinuousLinearEquiv
@[simp] lemma Zb5 (ξ:Base) (hξ:ξ≠ 0) (p:Base):
    zbf ξ hξ p=(ξ.1 * p.1 + ξ.2 * p.2,-ξ.2 * p.1 + ξ.1 * p.2):=rfl
@[simp] lemma zNc (ξ:Base) (hξ:ξ≠ 0) (p:Base):
    (zbf ξ hξ).symm p=((ξ.1 * p.1 - ξ.2 * p.2) / (ξ.1^2 + ξ.2^2),
      (ξ.2 * p.1 + ξ.1 * p.2) / (ξ.1^2 + ξ.2^2)):=rfl
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
public def zby (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U):
    OpenPartialHomeomorph Base Base where
  toFun:=zbf ξ hξ
  invFun:=(zbf ξ hξ).symm
  source:=U
  target:=(zbf ξ hξ) '' U
  map_source':=fun x hx=>⟨x,hx,rfl⟩
  map_target':=by
    rintro y ⟨x,hx,rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  left_inv':=fun x _=>(zbf ξ hξ).symm_apply_apply x
  right_inv':=fun x _=>(zbf ξ hξ).apply_symm_apply x
  open_source:=hU
  open_target:=(zbf ξ hξ).isOpenMap U hU
  continuousOn_toFun:=(zbf ξ hξ).continuous.continuousOn
  continuousOn_invFun:=(zbf ξ hξ).symm.continuous.continuousOn
@[simp] lemma zAa (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U):
    (zby ξ hξ U hU).source=U:=rfl
@[simp] lemma zL1 (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U):
    (zby ξ hξ U hU).target=(zbf ξ hξ) '' U:=rfl
@[simp] lemma Xqp (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U)
    (x:Base):zby ξ hξ U hU x=zbf ξ hξ x:=rfl
@[simp] lemma zL0 (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U)
    (x:Base):(zby ξ hξ U hU).symm x=(zbf ξ hξ).symm x:=rfl
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
public def zec (ell:Base) (L:ℝ) (p:Base):ℝ:=
  za5 ell p + (L / 2) * (p.1^2 + p.2^2)
public abbrev ziY:=zae.Tensor × (Base→L[ℝ] zae.Tensor)
public def zj1 (J:ziY):ℝ:=J.1 0 * J.1 2 - (J.1 1)^2
public def zgq (J:ziY):Fin 3→ Base:=
  let a:Fin 3→ ℝ:= ![J.2 dx 0 / 2,J.2 dy 0 / 2,J.2 dy 1 - J.2 dx 2 / 2]
  let b:Fin 3→ ℝ:= ![J.2 dx 1 - J.2 dy 0 / 2,J.2 dx 2 / 2,J.2 dy 2 / 2]
  fun i=>((J.1 2 * a i - J.1 1 * b i) / zj1 J,
    (J.1 0 * b i - J.1 1 * a i) / zj1 J)
public def zjN (Gamma:Fin 3→ Base) (v w:Base):Base:=
  (v.1*w.1) • Gamma 0 + (v.1*w.2 + v.2*w.1) • Gamma 1 + (v.2*w.2) • Gamma 2
public def zcp (h:Base→ zae.Tensor) (phi:Base→ ℝ)
    (p v w:Base):ℝ:=
  zaa v (zaa w phi) p -
    za5 (zaz phi p) (zjN (zgq (h p,fderiv ℝ h p)) v w)
end zai
end SR
end
section
open Set Function Filter
open scoped Topology
open scoped ContDiff
namespace SR
namespace zai
open SM
public def zcn (c p:Base):ℝ:=(p.1-c.1)^2 + (p.2-c.2)^2
end zai
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zbU (p:M) (r:ℝ):Set SM.Base:=
  {x | zcn (ccV p p) x≤ r^2}
public def zcf (p:M) (r:ℝ):Set M:=
  (ccV p).source ∩
    (ccV p) ⁻¹' {x | zcn (ccV p p) x < r^2}
public def zdW (p:M) (r:ℝ):Set M:=
  (ccV p).symm '' zbU p r
end FS
end SR
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace SR
namespace zax
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zjM {K U:Set E} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ V:Set E,IsOpen V∧K ⊆ V∧IsCompact (closure V)∧closure V ⊆ U:=by
  obtain ⟨r,hr⟩:=hK.isBounded.subset_ball (0:E)
  obtain ⟨V,hV,hKV,hVU⟩:=hK.exists_isOpen_closure_subset
    ((hU.inter isOpen_ball).mem_nhdsSet.mpr (subset_inter hKU hr))
  refine ⟨V,hV,hKV,?_,fun x hx=>(hVU hx).1⟩
  exact (isCompact_closedBall (0:E) r).of_isClosed_subset isClosed_closure
    (fun x hx=>ball_subset_closedBall (hVU hx).2)
lemma zky {K U:Set E} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ χ:E→ ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ∧
      (∀ x,χ x∈ Icc (0:ℝ) 1)∧tsupport χ ⊆ U∧ ∀ x∈ K,χ x=1:=by
  obtain ⟨V,hV,hKV,hVc,hVU⟩:=zjM hK hU hKU
  have hχex: ∃ χ:E→ ℝ,ContDiff ℝ (⊤ :ℕ∞) χ∧range χ ⊆ Icc 0 1∧
      Function.support χ=V∧ ∀ x,χ x=1↔x∈ K:=by
    obtain ⟨f₀,hf₀s,hf₀,hf₀r⟩:=hV.exists_contDiff_support_eq (n:=(⊤ :ℕ∞))
    obtain ⟨g₀,hg₀s,hg₀,hg₀r⟩:=hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n:=(⊤ :ℕ∞))
    have hpos: ∀ x,f₀ x + g₀ x≠ 0:=fun x hx=>by
      have hf0:f₀ x=0:=by linarith [(hf₀r ⟨x,rfl⟩).1,(hg₀r ⟨x,rfl⟩).1]
      have hg0:g₀ x=0:=by linarith [(hf₀r ⟨x,rfl⟩).1,(hg₀r ⟨x,rfl⟩).1]
      have hnv:x ∉ V:=by rw [← hf₀s]; exact not_not.mpr hf0
      have hnk:x ∉ Kᶜ:=by rw [← hg₀s]; exact not_not.mpr hg0
      exact hnv (hKV (not_not.mp hnk))
    refine ⟨fun x=>f₀ x / (f₀ x + g₀ x),hf₀.div (hf₀.add hg₀) hpos,?_,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      have ha:0 < f₀ x + g₀ x:=lt_of_le_of_ne (add_nonneg (hf₀r ⟨x,rfl⟩).1 (hg₀r ⟨x,rfl⟩).1) (Ne.symm (hpos x))
      exact ⟨div_nonneg (hf₀r ⟨x,rfl⟩).1 ha.le,(div_le_one ha).mpr (le_add_of_nonneg_right (hg₀r ⟨x,rfl⟩).1)⟩
    · ext x
      simp only [Function.mem_support,ne_eq,div_eq_zero_iff,hpos x,or_false]
      exact (hf₀s ▸ Iff.rfl:x∈ Function.support f₀↔x∈ V)
    · intro x
      constructor
      · intro h1
        have hfg:f₀ x=f₀ x + g₀ x:=(div_eq_one_iff_eq (hpos x)).mp h1
        have hg0:g₀ x=0:=by linarith
        have hnk:x ∉ Kᶜ:=by rw [← hg₀s]; exact not_not.mpr hg0
        exact not_not.mp hnk
      · intro hx
        have hg0:g₀ x=0:=by by_contra h; exact (hg₀s ▸ h:x∈ Kᶜ) hx
        simp only [hg0,add_zero]
        exact div_self (by simpa [hg0] using hpos x)
  obtain ⟨χ,hχ,hχr,hχs,hχone⟩:=hχex
  have hs:tsupport χ=closure V:=by
    change closure (Function.support χ)=closure V
    rw [hχs]
  refine ⟨χ,hχ,?_,fun x=>hχr (mem_range_self x),?_,?_⟩
  · change IsCompact (tsupport χ)
    rw [hs]
    exact hVc
  · rw [hs]
    exact hVU
  · exact fun x hx=>(hχone x).mpr hx
end zax
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def localize (p:M) (ψ:M→ ℝ) (f:M→ V):Base→ V:=
  (chart p).target.indicator (fun x=>(ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x))
lemma zsh (p:M) (ψ:M→ ℝ) (f:M→ V) {x:M}
    (hx:x∈ (chart p).source):
    localize p ψ f (chart p x)=(ψ x) ^ 2 • f x:=by
  rw [localize,indicator_of_mem ((chart p).map_source hx),(chart p).left_inv hx]
lemma ZDK (p:M) (ψ:M→ ℝ) (f:M→ V) {x:Base}
    (hx:x ∉ (chart p) '' tsupport ψ):localize p ψ f x=0:=by
  by_cases ht:x∈ (chart p).target
  · have hψ:ψ ((chart p).symm x)=0:=by
      apply image_eq_zero_of_notMem_tsupport
      intro hp
      exact hx ⟨(chart p).symm x,hp,(chart p).right_inv ht⟩
    simp only [localize,indicator_of_mem ht,hψ,zero_pow (by decide:2≠ 0),zero_smul]
  · exact indicator_of_notMem ht _
variable [CompactSpace M]
lemma zAb (p:M) {ψ:M→ ℝ} (hψ:tsupport ψ ⊆ (chart p).source)
    (f:M→ V):tsupport (localize p ψ f) ⊆ (chart p) '' tsupport ψ:=by
  have hK:IsCompact ((chart p) '' tsupport ψ):=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn ((chart p).continuousOn.mono hψ)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  exact hx (ZDK p ψ f hn)
lemma zsi (p:M) {ψ:M→ ℝ}
    (hψ:tsupport ψ ⊆ (chart p).source) (f:M→ V):
    tsupport (localize p ψ f) ⊆ (chart p) '' (tsupport ψ ∩ tsupport f):=by
  have hsub:tsupport ψ ∩ tsupport f ⊆ (chart p).source:=fun _ hx=>hψ hx.1
  have hK:IsCompact ((chart p) '' (tsupport ψ ∩ tsupport f)):=
    ((isClosed_tsupport ψ).inter (isClosed_tsupport f)).isCompact.image_of_continuousOn
      ((chart p).continuousOn.mono hsub)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_cases ht:x∈ (chart p).target
  · by_contra hn
    have heq:localize p ψ f x=0:=by
      by_cases ha:ψ ((chart p).symm x)=0
      · simp [localize,ht,ha]
      by_cases hb:f ((chart p).symm x)=0
      · simp [localize,ht,hb]
      exact False.elim (hn ⟨(chart p).symm x,
        ⟨subset_tsupport ψ ha,subset_tsupport f hb⟩,(chart p).right_inv ht⟩)
    exact hx heq
  · exact False.elim (hx (indicator_of_notMem ht _))
variable [IsManifold pM ∞ M]
lemma zdf (p:M) {ψ:M→ ℝ} (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart p).source) {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f):ContDiff ℝ ∞ (localize p ψ f):=by
  have hlocal:ContDiffOn ℝ ∞
      (fun x=>(ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target:=by
    exact (((hψ.comp_contMDiffOn (zd1 p)).pow 2).smul
      (hf.comp_contMDiffOn (zd1 p))).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport (localize p ψ f)
  case neg=>exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hxI:=zAb p hsupp f hx
  obtain ⟨y,hy,hxy⟩:=hxI
  have hxT:x∈ (chart p).target:=hxy ▸ (chart p).map_source (hsupp hy)
  apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
  filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
  exact indicator_of_mem hz _
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def restore (p:M) (χ:M→ ℝ) (h:Base→ V):M→ V:=
  (chart p).source.indicator (fun x=>χ x • h (chart p x))
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zZR (p:M) {ψ:M→ ℝ} (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart p).source) {f:M→ V}
    (hf:ContMDiffOn pM 𝓘(ℝ,V) ∞ f (chart p).source):
    ContDiff ℝ ∞ (localize p ψ f):=by
  have hfc:=hf.comp (zd1 p) (chart p).mapsTo_symm
  have hlocal:ContDiffOn ℝ ∞
      (fun x=>(ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target:=
    (((hψ.comp_contMDiffOn (zd1 p)).pow 2).smul hfc).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport (localize p ψ f)
  case neg=>exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  obtain ⟨y,hy,hxy⟩:=zAb p hsupp f hx
  have hxT:x∈ (chart p).target:=hxy ▸ (chart p).map_source (hsupp hy)
  apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
  filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
  exact indicator_of_mem hz _
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
public def zdm (i:A.centers) (u: ∀ x,E x) (x:M):F:=
  (e i).continuousLinearMapAt ℝ x (u x)
public def zcd (i:A.centers) (u: ∀ x,E x):Base→ F:=
  localize (i:M) (A.weight i) (A.zdm e i u)
public def zaL (i:A.centers) (h:Base→ F) (x:M):E x:=
  A.outer i x • (e i).symmL ℝ x (h (chart (i:M) x))
public def ziZ (r:ℕ) (s:ℝ) (u: ∀ x,E x) (x:M):E x:=
  ∑ i:A.centers,A.zaL e i (zd3 r s (A.zcd e i u)) x
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma ztt (i:A.centers) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ContMDiffOn pM 𝓘(ℝ,F) ∞ (A.zdm e i u) (chart (i:M)).source:=by
  have h:=((e i).contMDiffOn_section_iff (chart (i:M)).open_source (hdomain i)).mp
    hu.contMDiffOn
  apply h.congr
  intro x hx
  exact (e i).continuousLinearMapAt_apply_of_mem ℝ (hdomain i hx) (u x)
variable [CompactSpace M]
lemma zgW (i:A.centers) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ContDiff ℝ ∞ (A.zcd e i u):=
  zZR (i:M) (A.weight_smooth i) (A.weight_support i)
    (A.ztt e hdomain i hu)
omit [CompactSpace M] in
lemma zmy (i:A.centers) {h:Base→ F} (hh:ContDiff ℝ ∞ h):
    ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (A.zaL e i h x)):=by
  have hsec:ContMDiffOn pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x ((e i).symmL ℝ x (h (chart (i:M) x))))
      (chart (i:M)).source:=by
    apply ((e i).contMDiffOn_section_iff (chart (i:M)).open_source (hdomain i)).mpr
    apply (hh.contMDiff.comp_contMDiffOn (chart_smooth (i:M))).congr
    intro x hx
    rw [← (e i).continuousLinearMapAt_apply_of_mem ℝ (hdomain i hx),
      (e i).continuousLinearMapAt_symmL (hdomain i hx)]
    rfl
  exact (A.outer_smooth i).contMDiffOn.smul_section_of_tsupport
    (chart (i:M)).open_source (A.outer_support i) hsec
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma Zl2 (i:A.centers) (u: ∀ x,E x) (x:M):
    A.zaL e i (A.zcd e i u) x=(A.weight i x) ^ 2 • u x:=by
  by_cases hx:x∈ (chart (i:M)).source
  · rw [zaL,zcd,zsh _ _ _ hx,zdm,map_smul,
      (e i).symmL_continuousLinearMapAt (hdomain i hx)]
    by_cases hz:A.weight i x=0
    · simp [hz]
    · rw [A.outer_one i x (subset_tsupport _ hz),one_smul]
  · have ho:A.outer i x=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hx (A.outer_support i h))
    have hw:A.weight i x=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hx (A.weight_support i h))
    simp only [zaL,ho,hw,zero_smul,zero_pow (by decide:2≠ 0)]
lemma zyF (u: ∀ x,E x) (x:M):
    (∑ i:A.centers,A.zaL e i (A.zcd e i u) x)=u x:=by
  simp_rw [A.Zl2 e hdomain]
  rw [← Finset.sum_smul,A.partition x,one_smul]
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def transition (p q:M):OpenPartialHomeomorph Base Base:=(chart p).symm.trans (chart q)
lemma zjd (p q:M):
    ContDiffOn ℝ ∞ (transition p q) (transition p q).source:=by
  apply ContMDiffOn.contDiffOn
  exact (chart_smooth q).comp
    ((zd1 p).mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpa (i j:A.centers):Base→ ℝ:=localize (i:M) (A.weight i) (A.outer j)
public def zAC (i j:A.centers):Set Base:=
  (chart (i:M)) '' (tsupport (A.weight i) ∩ tsupport (A.outer j))
variable [CompactSpace M]
lemma zFl (i j:A.centers):ContDiff ℝ ∞ (A.zpa i j):=
  zdf (i:M) (A.weight_smooth i) (A.weight_support i) (A.outer_smooth j)
lemma zFm (i j:A.centers):tsupport (A.zpa i j) ⊆ A.zAC i j:=
  zsi (i:M) (A.weight_support i) (A.outer j)
lemma zxb (i j:A.centers):IsCompact (A.zAC i j):=
  ((isClosed_tsupport (A.weight i)).inter (isClosed_tsupport (A.outer j))).isCompact.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (fun _ hx=>A.weight_support i hx.1))
omit [CompactSpace M] in
lemma zxc (i j:A.centers):
    A.zAC i j ⊆ (transition (i:M) (j:M)).source:=by
  rintro x ⟨p,⟨hp,hq⟩,rfl⟩
  have hp':=A.weight_support i hp
  refine ⟨(chart (i:M)).map_source hp',?_⟩
  change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
  rw [(chart (i:M)).left_inv hp']
  exact A.outer_support j hq
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace FS
open Set WE
open JP (Base)
variable {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
private lemma ZeS {U O:Set Base} (hU:IsOpen U)
    (hO:IsOpen O) (hUO:closure U ⊆ O) {f:Base→ V}
    (hf:ContDiffOn ℝ ∞ f O) {m:ℕ} {A:ℝ}
    (hb: ∀ j≤ m,∀ x∈ closure U,‖iteratedFDerivWithin ℝ j f O x‖ ≤ A)
    {s:ℝ} (hs:0 < s) (hs1:s≤ 1):WB U s m A f:=by
  intro j hj x hx
  have ht:ContDiffAt ℝ (j:ℕ∞ω) f x:=
    (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hUO (subset_closure hx)))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
  have h:=hb j hj x (subset_closure hx)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht
    (hUO (subset_closure hx))] at h
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs1)).trans h
lemma zJb {O K:Set Base}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hχK:tsupport χ ⊆ K)
    {L:Base→ V→L[ℝ] W} (hL:ContDiffOn ℝ ∞ L O)
    {T:Base→ Base} (hT:ContDiffOn ℝ ∞ T O) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WB Set.univ s m C f→
      WB Set.univ s m (D * C) (fun x=>χ x • L x (f (T x))):=by
  obtain ⟨U,hU,hKU,hUO,hUc⟩:=exists_open_between_and_isCompact_closure hK hO hKO
  have hsub:U ⊆ O:=subset_closure.trans hUO
  obtain ⟨A,hA,hbA⟩:=zjm hO.uniqueDiffOn hUc hUO hχ.contDiffOn m
  obtain ⟨B,hB,hbB⟩:=zjm hO.uniqueDiffOn hUc hUO hL m
  obtain ⟨E,hE,hbE⟩:=zjm hO.uniqueDiffOn hUc hUO hT m
  refine ⟨2 ^ m * A * (2 ^ m * B * ((m.factorial:ℝ) * E ^ m)),by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hTj: ∀ j,1≤ j→ j≤ m→ ∀ x∈ U,
      ‖iteratedFDerivWithin ℝ j T U x‖ ≤ E:=by
    intro j _ hj x hx
    have ht:ContDiffAt ℝ (j:ℕ∞ω) T x:=
      (hT.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hsub hx))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h:=hbE j hj x (subset_closure hx)
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
  have hχb:=ZeS hU hO hUO hχ.contDiffOn hbA hs hs1
  have hLb:=ZeS hU hO hUO hL hbB hs hs1
  have hc:=hb.zgY hU.uniqueDiffOn uniqueDiffOn_univ hs hs1 hE hC
    (hT.mono hsub) hf.contDiffOn (fun _ _=>mem_univ _) hTj
  have hcomp:ContDiffOn ℝ ∞ (fun x=>f (T x)) U:=
    hf.contDiffOn.comp (hT.mono hsub) (fun _ _=>mem_univ _)
  have hlc:=hLb.clm_apply hU.uniqueDiffOn hs.le (zero_le_one.trans hB)
    (by positivity) (hL.mono hsub) hcomp hc
  have hlcs:ContDiffOn ℝ ∞ (fun x=>L x (f (T x))) U:=
    (hL.mono hsub).clm_apply hcomp
  have hp:=hχb.smul_real hU.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (by positivity) hχ.contDiffOn hlcs hlc
  have hlocal:=hχ.contDiffOn.smul hlcs
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx:x∈ U
  · have ht:ContDiffAt ℝ (j:ℕ∞ω) (fun x=>χ x • L x (f (T x))) x:=
      (hlocal.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hU.mem_nhds hx)
    have h:=hp j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx] at h
    convert h using 1
    ring
  · have hxχ:x ∉ tsupport χ:=fun h=>hx (hKU (hχK h))
    have heq:(fun y=>χ y • L y (f (T y)))=ᶠ[𝓝 x] (fun _=>(0:W)):=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy,zero_smul]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
public def zpK (i j:A.centers) (x:Base):F→L[ℝ] F:=
  (e j).coordChangeL ℝ (e i) ((chart (i:M)).symm x)
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma zIw (i j:A.centers):
    ContDiffOn ℝ ∞ (A.zpK e i j) (transition (i:M) (j:M)).source:=by
  apply ContMDiffOn.contDiffOn
  apply (contMDiffOn_coordChangeL (e j) (e i)).comp
    ((zd1 (i:M)).mono (fun _ hx=>hx.1))
  intro x hx
  exact ⟨hdomain j hx.2,hdomain i ((chart (i:M)).map_target hx.1)⟩
omit [ContMDiffVectorBundle ∞ F E pM] in
lemma Zl1 (i j:A.centers) (h:Base→ F):
    A.zcd e i (A.zaL e j h)=
      fun x=>A.zpa i j x • A.zpK e i j x
        (h (transition (i:M) (j:M) x)):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · have hbi:=hdomain i ((chart (i:M)).map_target hi)
      have hbj:=hdomain j hj
      simp only [zcd,zdm,localize,indicator_of_mem hi,
        zaL,map_smul,zpa,zpK]
      rw [(e i).continuousLinearMapAt_apply_of_mem ℝ hbi,
        (e j).symmL_apply (R:=ℝ) hbj,← (e j).coordChangeL_apply (R:=ℝ) (e i) ⟨hbj,hbi⟩,smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [zcd,zdm,localize,indicator_of_mem hi,
        zaL,hz,zero_smul,map_zero,smul_zero,zpa]
  · simp only [zcd,localize,zpa,indicator_of_notMem hi,zero_smul]
variable [CompactSpace M]
lemma Zl6 (i j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ F) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→ WE.WB Set.univ s m C h→
      WE.WB Set.univ s m (D * C)
        (A.zcd e i (A.zaL e j h)):=by
  obtain ⟨D,hD,hb⟩:=zJb
    (transition (i:M) (j:M)).open_source (A.zxb i j)
    (A.zxc i j) (A.zFl i j) (A.zFm i j)
    (A.zIw e hdomain i j) (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hbh
  rw [A.Zl1 e hdomain]
  exact hb h s C hs hs1 hC hh hbh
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
public def znu (s:ℝ) (m:ℕ) (C:ℝ) (u: ∀ x,E x):Prop:=
  ∀ i:A.centers,WE.WB univ s m C (A.zcd e i u)
lemma zIv {ι:Type*} (b:Finset ι) (i:A.centers) (u:ι→ ∀ x,E x):
    A.zcd e i (fun x=> ∑ k∈ b,u k x)=
      fun x=> ∑ k∈ b,A.zcd e i (u k) x:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target <;>
    simp [zcd,localize,zdm,hx,Finset.smul_sum]
variable [ContMDiffVectorBundle ∞ F E pM] [CompactSpace M]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
lemma zCN (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:A.centers→ Base→ F) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (h i))→
      (∀ i,WE.WB univ s m C (h i))→
      A.znu e s m (D * C)
        (fun x=> ∑ i:A.centers,A.zaL e i (h i) x):=by
  classical
  choose D hD hbound using fun i j:A.centers=>A.Zl6 e hdomain i j m
  refine ⟨∑ i:A.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro h s C hs hs1 hC hh hb i
  have hf (j:A.centers):ContDiff ℝ ∞
      (A.zcd e i (A.zaL e j (h j))):=
    A.zgW e hdomain i (A.zmy e hdomain j (hh j))
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j * C)
    (fun j=>A.zcd e i (A.zaL e j (h j)))
    (fun j _=>(hf j).contDiffOn)
    (fun j _=>hbound i j (h j) s C hs hs1 hC (hh j) (hb j))
  rw [A.zIv]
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def WB (t:ℝ) (m:ℕ) (C:ℝ) (f:M→ V):Prop:=
  ∀ i:A.centers,WE.WB Set.univ t m C
    (localize (i:M) (A.weight i) f)
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open WE MeasureTheory
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def za1 (q m:ℕ) (s C:ℝ) (f:Base→ V):Prop:=
  ∀ j≤ q + m,∀ x,s ^ (j - q) * ‖iteratedFDeriv ℝ j f x‖ ≤ C
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold MeasureTheory
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def za1 (q m:ℕ) (s C:ℝ) (f:M→ V):Prop:=
  ∀ i:A.centers,FS.za1 q m s C
    (localize (i:M) (A.weight i) f)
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
variable {A B F:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zeF (e:A ≃ₗᵢ[ℝ] B) {f:B→ F}
    (hf:ContDiff ℝ ∞ f) {s C:ℝ} {m:ℕ}
    (hb:WB Set.univ s m C f):
    WB Set.univ s m C (f ∘ e):=by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  change s ^ j * ‖iteratedFDeriv ℝ j
    (f ∘ (e.toContinuousLinearEquiv.toContinuousLinearMap:A→ B)) x‖ ≤ C
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
  change s ^ j * ‖iteratedFDeriv ℝ j f (e x)‖ ≤ C
  simpa only [iteratedFDerivWithin_univ] using hb j hj (e x) (Set.mem_univ _)
public def pI:(Fin 2→ ℝ) ≃ₗᵢ[ℝ] ℝ × ℝ where
  toLinearEquiv:=LinearEquiv.finTwoArrow ℝ ℝ
  norm_map' x:=by
    change max ‖x 0‖ ‖x 1‖ =‖x‖
    apply le_antisymm
    · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)
    · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
end JP
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
public def zhr (i:A.centers) (ψ:M→ ℝ) (u: ∀ x,E x):Base→ F:=
  localize (i:M) ψ (A.zdm e i u)
include hdomain
omit [ContMDiffVectorBundle ∞ F E pM] in
lemma zRK (i j:A.centers) (ψ:M→ ℝ) (h:Base→ F):
    A.zhr e i ψ (A.zaL e j h)=
      fun x=>localize (i:M) ψ (A.outer j) x • A.zpK e i j x
        (h (transition (i:M) (j:M) x)):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · have hbi:=hdomain i ((chart (i:M)).map_target hi)
      have hbj:=hdomain j hj
      simp only [zhr,zdm,localize,indicator_of_mem hi,
        zaL,map_smul,zpK]
      rw [(e i).continuousLinearMapAt_apply_of_mem ℝ hbi,
        (e j).symmL_apply (R:=ℝ) hbj,
        ← (e j).coordChangeL_apply (R:=ℝ) (e i) ⟨hbj,hbi⟩,smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [zhr,zdm,localize,indicator_of_mem hi,
        zaL,hz,zero_smul,map_zero,smul_zero]
  · simp only [zhr,localize,indicator_of_notMem hi,zero_smul]
variable [CompactSpace M]
lemma zIs (i:A.centers) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart (i:M)).source) {u: ∀ x,E x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
      (fun x=>TotalSpace.mk' F x (u x))):
    ContDiff ℝ ∞ (A.zhr e i ψ u):=
  zZR (i:M) hψ hsupp (A.ztt e hdomain i hu)
lemma Zl0 (i:A.centers) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart (i:M)).source) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ x,E x) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,F)) ∞
        (fun x=>TotalSpace.mk' F x (u x))→ A.znu e s m C u→
      WE.WB univ s m (D * C) (A.zhr e i ψ u):=by
  classical
  have hb (j:A.centers): ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ F) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ WE.WB univ s m C f→
      WE.WB univ s m (D * C) (A.zhr e i ψ (A.zaL e j f)):=by
    let K:Set Base:=(chart (i:M)) '' (tsupport ψ ∩ tsupport (A.outer j))
    have hK:IsCompact K:=
      ((isClosed_tsupport ψ).inter (isClosed_tsupport (A.outer j))).isCompact.image_of_continuousOn
        ((chart (i:M)).continuousOn.mono (fun _ hx=>hsupp hx.1))
    have hKO:K ⊆ (transition (i:M) (j:M)).source:=by
      rintro x ⟨p,⟨hp,hq⟩,rfl⟩
      refine ⟨(chart (i:M)).map_source (hsupp hp),?_⟩
      change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
      rw [(chart (i:M)).left_inv (hsupp hp)]
      exact A.outer_support j hq
    obtain ⟨D,hD,hd⟩:=zJb
      (transition (i:M) (j:M)).open_source hK hKO
      (zdf (i:M) hψ hsupp (A.outer_smooth j))
      (zsi (i:M) hsupp (A.outer j))
      (A.zIw e hdomain i j) (zjd (i:M) (j:M)) m
    refine ⟨D,hD,?_⟩
    intro f s C hs hs1 hC hf hbf
    rw [A.zRK e hdomain]
    exact hd f s C hs hs1 hC hf hbf
  choose D hD hd using hb
  refine ⟨∑ j:A.centers,D j,Finset.sum_nonneg (fun j _=>hD j),?_⟩
  intro u s C hs hs1 hC hu hbu
  have heq:A.zhr e i ψ u=fun x=> ∑ j:A.centers,
      A.zhr e i ψ (A.zaL e j (A.zcd e j u)) x:=by
    have hu':u=(fun p=> ∑ j:A.centers,
        A.zaL e j (A.zcd e j u) p):=
      (funext (A.zyF e hdomain u)).symm
    funext x
    conv_lhs=>rw [hu']
    by_cases hx:x∈ (chart (i:M)).target <;>
      simp [zhr,zdm,localize,hx,Finset.smul_sum]
  rw [heq,Finset.sum_mul]
  apply WB.finset_sum uniqueDiffOn_univ hs.le
  · intro j _
    exact (A.zIs e hdomain i hψ hsupp
      (A.zmy e hdomain j (A.zgW e hdomain j hu))).contDiffOn
  · intro j _
    exact hd j (A.zcd e j u) s C hs hs1 hC
      (A.zgW e hdomain j hu) (hbu j)
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle MeasureTheory
open JP (Base)
public abbrev TF:=Plane→L[ℝ] Plane→L[ℝ] ℝ
local instance XGh:NormedAddCommGroup TF:=inferInstance
local instance XGi:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public abbrev CT (p:M):=
  TangentSpace pM p→L[ℝ] TangentSpace pM p→L[ℝ] ℝ
local instance XF8: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XF9: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zap (i:A.centers):
    Trivialization TF (TotalSpace.proj:TotalSpace TF
      (CT (M:=M))→ M):=
  trivializationAt TF (CT (M:=M)) (i:M)
public instance XGy (i:A.centers):MemTrivializationAtlas (A.zap i):=by
  unfold zap
  infer_instance
lemma zb1 (i:A.centers):
    (chart (i:M)).source ⊆ (A.zap i).baseSet:=by
  intro x hx
  unfold zap CT TF
  rw [hom_trivializationAt_baseSet,hom_trivializationAt_baseSet]
  simp only [TangentBundle.trivializationAt_baseSet,mem_inter_iff]
  exact ⟨by simpa only [chart_source] using hx,
    by simpa only [chart_source] using hx,mem_univ x⟩
public def zdD (r:ℕ) (s:ℝ) (u: ∀ p:M,CT p):
    ∀ p:M,CT p:=A.ziZ (F:=TF) (E:=CT (M:=M)) A.zap r s u
public def TW (s:ℝ) (m:ℕ) (C:ℝ)
    (u: ∀ p:M,CT p):Prop:=
  A.znu (F:=TF) (E:=CT (M:=M)) A.zap s m C u
end SmoothingAtlas
end FS
end SR
end
section
namespace SR
namespace FS
open zae
local instance Zrv:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance Xfn:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance Xfo:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance Xfp:AddCommGroup (Plane→L[ℝ] Plane→L[ℝ] ℝ):=
  Zrv.toAddCommGroup
public def zAR:Plane→L[ℝ] ℝ:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp za9.toContinuousLinearMap
public def zAT:Plane→L[ℝ] ℝ:=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp za9.toContinuousLinearMap
public def zdx:TF→L[ℝ] Tensor:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun B k=>B (za9.symm (zbV k))
      (za9.symm (zbW k))
    map_add':=by intros; rfl
    map_smul':=by intros; rfl }
public def zaU:Tensor→L[ℝ] TF:=
  (ContinuousLinearMap.proj 0).smulRight (zAR.smulRight zAR) +
  (ContinuousLinearMap.proj 1).smulRight
    (zAR.smulRight zAT + zAT.smulRight zAR) +
  (ContinuousLinearMap.proj 2).smulRight (zAT.smulRight zAT)
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
lemma zIt (i:A.centers) (u v: ∀ x,E x):
    A.zcd e i (u + v)=A.zcd e i u + A.zcd e i v:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target <;>
    simp [zcd,localize,zdm,hx,smul_add]
lemma zIu (i:A.centers) (a:ℝ) (u: ∀ x,E x):
    A.zcd e i (a • u)=a • A.zcd e i u:=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target <;>
    simp [zcd,localize,zdm,hx,smul_smul,mul_comm]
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
local instance Xrp:NormedAddCommGroup TF:=inferInstance
local instance Xrq:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xrn: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xro: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDL (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zaC (u: ∀ x:M,CT x):Base→ A.centers→ TF:=
  fun x i=>A.zcd A.zap i u x
public def zdt (f:Base→ A.centers→ TF): ∀ x:M,CT x:=
  fun x=> ∑ i:A.centers,A.zaL A.zap i (fun y=>f y i) x
lemma zlC (u: ∀ x:M,CT x):
    A.zdt (A.zaC u)=u:=by
  funext x
  exact A.zyF A.zap A.zb1 u x
lemma zPH (u v: ∀ x:M,CT x):
    A.zaC (u + v)=A.zaC u + A.zaC v:=by
  funext x i
  exact congrFun (A.zIt A.zap i u v) x
lemma zHc (a:ℝ) (u: ∀ x:M,CT x):
    A.zaC (a • u)=a • A.zaC u:=by
  funext x i
  exact congrFun (A.zIu A.zap i a u) x
lemma Zhv (f g:Base→ A.centers→ TF):
    A.zdt (f - g)=A.zdt f - A.zdt g:=by
  funext x
  simp only [zdt,Pi.sub_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zaL,map_sub,smul_sub]
variable [CompactSpace M]
lemma zop {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x))):ContDiff ℝ ∞ (A.zaC u):=by
  apply contDiff_pi.mpr
  intro i
  exact A.zgW A.zap A.zb1 i hu
omit [CompactSpace M] in
lemma zxX {f:Base→ A.centers→ TF} (hf:ContDiff ℝ ∞ f):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zdt f x)):=by
  apply ContMDiff.sum_section
  intro i _
  exact A.zmy A.zap A.zb1 i (contDiff_pi.mp hf i)
lemma ZUd (m:ℕ): ∃ D:ℝ,0≤ D∧
    ∀ (f:Base→ A.centers→ TF) (s C:ℝ),0 < s→ s≤ 1→ 0≤ C→
      ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      A.TW s m (D * C) (A.zdt f):=by
  obtain ⟨D,hD,hd⟩:=A.zCN A.zap A.zb1 m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  exact hd (fun i x=>f x i) s C hs hs1 hC (fun i=>contDiff_pi.mp hf i)
    (fun i=>hb.component uniqueDiffOn_univ hs.le hC hf.contDiffOn i)
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
public def zmp {p:M} (u:CT p):CT p:=
  (show TF from u).flip
omit [IsManifold pM ∞ M] in
@[simp] lemma ZUI {p:M} (u:CT p)
    (v w:TangentSpace pM p):zmp u v w=u w v:=rfl
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE zae
open JP (Base)
local instance XcV:NormedAddCommGroup TF:=inferInstance
local instance XcW:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XcT: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XcU: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zbw (i:A.centers) (u: ∀ x:M,CT x):Base→ Tensor:=
  zdx ∘ A.zhr A.zap i (A.outer i) u
variable [CompactSpace M]
lemma zq3 (i:A.centers) {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x))):
    ContDiff ℝ ∞ (A.zbw i u):=
  zdx.contDiff.comp (A.zIs A.zap A.zb1 i
    (A.outer_smooth i) (A.outer_support i) hu)
lemma zPB (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ x:M,CT x) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→ A.TW s m C u→
      SR.WE.WB univ s m (D * C) (A.zbw i u):=by
  obtain ⟨D,hD,hd⟩:=A.Zl0 A.zap A.zb1 i
    (A.outer_smooth i) (A.outer_support i) m
  refine ⟨‖zdx‖ * D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro u s C hs hs1 hC hu hbu
  have hh:=(hd u s C hs hs1 hC hu hbu).linear uniqueDiffOn_univ hs.le
    (A.zIs A.zap A.zb1 i
      (A.outer_smooth i) (A.outer_support i) hu).contDiffOn zdx
  simpa only [zbw,mul_assoc] using hh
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
local instance Xv4:NormedAddCommGroup TF:=inferInstance
local instance Xv5:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xv2: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xv3: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xv6 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zaw (i:A.centers) (u: ∀ x:M,CT x):SM.Base→ Tensor:=
  A.zbw i u ∘ pI.symm
public def zba (f:A.centers→ SM.Base→ Tensor): ∀ x:M,CT x:=
  fun p=> ∑ i:A.centers,A.zaL A.zap i
    (fun y=>zaU (f i (pI y))) p
lemma ZhA (i:A.centers) (u v: ∀ x:M,CT x):
    A.zaw i (u - v)=A.zaw i u - A.zaw i v:=by
  funext x
  change zdx (localize (i:M) (A.outer i) (A.zdm A.zap i (u-v))
    (pI.symm x))=_
  by_cases hx:pI.symm x∈ (chart (i:M)).target
  · simp only [zaw,zbw,Function.comp_apply,zhr,localize,
      indicator_of_mem hx,zdm,Pi.sub_apply,map_sub,smul_sub]
  · simp only [zaw,zbw,Function.comp_apply,zhr,localize,
      indicator_of_notMem hx,map_zero,Pi.sub_apply,sub_self]
variable [CompactSpace M]
lemma zq6 (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ x:M,CT x) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→ A.TW s m C u→
      SR.WE.WB univ s m (D * C) (A.zaw i u):=by
  obtain ⟨D,hD,hd⟩:=A.zPB i m
  refine ⟨D,hD,?_⟩
  intro u s C hs hs1 hC hu hb
  exact zeF pI.symm (A.zq3 i hu)
    (hd u s C hs hs1 hC hu hb)
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE
open JP (Base pI)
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
public def zbk (i:A.centers):Base→ ℝ:=
  (chart (i:M)).target.indicator (fun x=>A.weight i ((chart (i:M)).symm x))
variable [CompactSpace M]
lemma zjk (i:A.centers):ContDiff ℝ ∞ (A.zbk i):=by
  let K:Set Base:=(chart (i:M)) '' tsupport (A.weight i)
  have hK:IsCompact K:=(isClosed_tsupport (A.weight i)).isCompact.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (A.weight_support i))
  have hKU:K ⊆ (chart (i:M)).target:=by
    rintro x ⟨p,hp,rfl⟩
    exact (chart (i:M)).map_source (A.weight_support i hp)
  apply zmD (chart (i:M)).open_target hK.isClosed hKU
    ((A.weight_smooth i).comp_contMDiffOn (zd1 (i:M))).contDiffOn
  intro x hx hnot
  by_contra hz
  exact hnot ⟨(chart (i:M)).symm x,subset_tsupport (A.weight i) hz,(chart (i:M)).right_inv hx⟩
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
public inductive Expression where
  | coeff (c:LowJet × ℝ→ ℝ)
  | atom (word:List (Fin 2)) (component:Fin 4) (tail:Expression)
  | add (left right:Expression)
namespace Expression
public def eval:Expression→ (Base→ Space)→ Base × ℝ→ ℝ
  | .coeff c,G,z=>c (lowJet G z.1,z.2)
  | .atom w a e,G,z=>jet G w a z.1 * eval e G z
  | .add e f,G,z=>eval e G z + eval f G z
public def mapCoeff (f:(LowJet × ℝ→ ℝ)→ (LowJet × ℝ→ ℝ)):Expression→ Expression
  | .coeff c=> .coeff (f c)
  | .atom w a e=> .atom w a (mapCoeff f e)
  | .add e g=> .add (mapCoeff f e) (mapCoeff f g)
public def zam (O:Set LowJet):Expression→ Prop
  | .coeff c=>ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)
  | .atom _ _ e=>e.zam O
  | .add e f=>e.zam O∧f.zam O
lemma zmJ {O:Set LowJet} {S:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {e:Expression} (he:e.zam O):
    ContDiffOn ℝ ∞ (e.eval G) (S ×ˢ Set.univ):=by
  induction e with
  | coeff c=>
    exact he.comp (((zep hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz=>⟨hQ hz.1,Set.mem_univ _⟩)
  | atom w a e ih=>
    exact (((zim hG w a).comp contDiff_fst).contDiffOn).mul (ih he)
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zeU
open WE
public def phase (τ:ℝ) (φ:Base→ ℝ) (p:Base):ℂ:=
  Complex.exp (Complex.I / (τ:ℂ) * (φ p:ℂ))
lemma zgP {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ:ℝ):
    ContDiff ℝ ∞ (phase τ φ):=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ)).cexp)
end zeU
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
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet} {G:Base→ Space}
public abbrev zad (K:Compacts Base):Compacts SM.Base:=
  K.map pI pI.continuous
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open zeU
public abbrev zaB (φ:Base→ ℝ):SM.Base→ ℝ:=φ ∘ pI.symm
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
public def zsK {ι:Type*} (K:ι→ Compacts Base):
    RM.zb4 ι→ Compacts Base
  | .inl i=>K i
  | .inr ⟨i,j,_⟩=>K i ⊓ K j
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zan (i:A.centers):Compacts JP.Base:=
  ⟨(chart (i:M)) '' tsupport (A.weight i),
    (isClosed_tsupport (A.weight i)).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono (A.weight_support i))⟩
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
local instance XDs:NormedAddCommGroup TF:=inferInstance
end FS
end SR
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
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance XsX (p:M):NormedAddCommGroup (TangentSpace pM p):=
  inferInstanceAs (NormedAddCommGroup Plane)
local instance XsY (p:M):NormedSpace ℝ (TangentSpace pM p):=
  inferInstanceAs (NormedSpace ℝ Plane)
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public def zmZ (F U:M→ Space) (p:M):CT p:=
  (innerSL ℝ:Space→L[ℝ] Space→L[ℝ] ℝ).bilinearComp
    (E':=TangentSpace pM p) (F':=TangentSpace pM p)
    (σ₁':=RingHom.id ℝ) (σ₂':=RingHom.id ℝ)
    (σ₁₃':=RingHom.id ℝ) (σ₂₃':=RingHom.id ℝ)
    (zbB F p) (zbB U p)
public def zaA (F:M→ Space) (p:M):CT p:=zmZ F F p
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zay (i:A.centers) (F:M→ V):JP.Base→ V:=
  localize (i:M) (A.outer i) F
public def zab (i:A.centers) (F:M→ V):SM.Base→ V:=
  A.zay i F ∘ pI.symm
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
public def zb5 {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (t:ℝ):SM.Base→ zae.Tensor:=
  fun p k=> ∑ l,ε ^ (l.val + 1) * (P k l).eval G (pI.symm p,t)
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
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
public def zaj (i:A.centers) (F:M→ Space):JP.Base→ JP.Space:=
  sC ∘ A.zay i F
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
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
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
public def zc8 (φ:ι→ M→ ℝ) (k:A.centers) (l:RM.zb4 ι):
    JP.Base→ ℝ:=
  RM.zgv (fun a=>A.zab k (φ a)) l ∘ pI
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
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
end SmoothingAtlas
end FS
end SR
end
section
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance XoX:NormedAddCommGroup TF:=inferInstance
local instance XoY:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XoV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XoW: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XoZ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xo0 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE zbx
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xp7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def ZUg:(∀ x:M,CT x)→ₗ[ℝ] (Base→ A.centers→ TF) where
  toFun:=A.zaC
  map_add':=A.zPH
  map_smul':=A.zHc
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
local instance Xhj:NormedAddCommGroup TF:=inferInstance
local instance Xhk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xhi: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zPM (i:A.centers) (f g:Base→ A.centers→ TF):
    A.zaw i (A.zdt (f-g))=
      A.zaw i (A.zdt f) - A.zaw i (A.zdt g):=by
  rw [A.Zhv,A.ZhA]
lemma zHh (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (i:A.centers) (f:Base→ A.centers→ TF) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      SR.WE.WB univ s m (D*C) (A.zaw i (A.zdt f)):=by
  classical
  obtain ⟨E,hE,he⟩:=A.ZUd m
  choose D hD hd using fun i:A.centers=>A.zq6 i m
  let B:ℝ:=(∑ i:A.centers,D i) * E
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro i f s C hs hs1 hC hf hb
  have hh:=hd i (A.zdt f) s (E*C) hs hs1 (mul_nonneg hE hC)
    (A.zxX hf) (he f s C hs hs1 hC hf hb)
  apply hh.mono_const
  have hi:D i≤ ∑ j:A.centers,D j:=
    Finset.single_le_sum (fun j _=>hD j) (Finset.mem_univ i)
  calc
    D i * (E*C)=(D i * E)*C:=by ring
    _≤ B*C:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hE) hC
    _≤ _:=mul_le_mul_of_nonneg_right (le_max_right _ _) hC
lemma zPL: ∃ D:ℝ,1≤ D∧
    ∀ (reference: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (reference x))→
    ∀ (f:Base→ A.centers→ TF) (r:ℝ),0≤ r→ ContDiff ℝ ∞ f→
      zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
      zaW univ (A.zaw i reference) (D*r) (A.zaw i (A.zdt f)):=by
  obtain ⟨D,hD,hd⟩:=A.zHh 0
  refine ⟨D+1,by linarith,?_⟩
  intro reference href f r hr hf hb i x _
  have hdiff:ContDiff ℝ ∞ (f-A.zaC reference):=hf.sub (A.zop href)
  have hbound:SR.WE.WB univ 1 0 r (f-A.zaC reference):=by
    intro j hj y hy
    have hj0:j=0:=Nat.eq_zero_of_le_zero hj
    subst j
    simpa only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Pi.sub_apply] using (hb y hy).le
  have hh:=(hd i (f-A.zaC reference) 1 r zero_lt_one le_rfl hr hdiff hbound).norm_le
    (mem_univ x)
  rw [A.zPM,A.zlC] at hh
  have hrpos:0 < r:=(norm_nonneg (f 0 - A.zaC reference 0)).trans_lt (hb 0 (mem_univ 0))
  exact hh.trans_lt (by nlinarith)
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
public def zeR:ℝ:=Classical.choose A.zPL
public def zvn (r₁:ℝ):ℝ:=r₁/(2*A.zeR)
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
public def zej (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (a:A.centers × Fin 3):M→ ℝ:=
  restore (a.1:M) (A.outer a.1)
    (za5 (w a.1 a.2 • (Q a.1).ξ a.2) ∘ pI)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zae zai
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xug: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance ZG4 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
local instance (p:M):AddCommGroup (CT p):=
  (ZG4 p).toAddCommGroup
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zgt (phi:M→ ℝ) (p:M):CT p:=
  (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) phi p).smulRight
    (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) phi p)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance XiW: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public structure zfh (ι:Type*) [Fintype ι]
    (u: ∀ p:M,CT p) where
  amplitude:ι→ M→ ℝ
  phase:ι→ M→ ℝ
  smoothAmplitude: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (amplitude a)
  smoothPhase: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phase a)
  sum_eq: ∀ p,(∑ a,(amplitude a p)^2 •
    SmoothingAtlas.zgt (phase a) p)=u p
namespace zfh
variable {ι:Type*} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u)
public def term (a:ι) (p:M):CT p:=
  (d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p
end zfh
end FS
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace RM
open SM NF
public def zug (E F G a b c d:ℝ):ℝ:=
  (G*a*c-F*(a*d+b*c)+E*b*d)/(E*G-F^2)
public def zco (E F G:Base→ ℝ) (p:Base):ℝ:=
  (2*zaa dx (zaa dy F) p-
    zaa dy (zaa dy E) p-zaa dx (zaa dx G) p)/2-
  zug (E p) (F p) (G p)
    (zaa dx E p/2) (zaa dx F p-zaa dy E p/2)
    (zaa dy F p-zaa dx G p/2) (zaa dy G p/2)+
  zug (E p) (F p) (G p)
    (zaa dy E p/2) (zaa dx G p/2)
    (zaa dy E p/2) (zaa dx G p/2)
end RM
end SR
end
section
open scoped Matrix ContDiff
namespace SR
namespace VF
open NF
public def normalize (v:Vec):Vec:=(Real.sqrt (v ⬝ᵥ v))⁻¹ • v
end VF
end SR
end
section
open Filter Set Metric
open scoped ContDiff Topology
namespace SR
namespace zf4
public abbrev Base:=ℝ × ℝ
end zf4
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbh
open RM SM WE
public def zac:JP.Base ≃L[ℝ] Base:=
  (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
@[simp] lemma zRB (p:JP.Base):zac p=(p 0,p 1):=rfl
@[simp] lemma zIi:zac (JP.cvV 0)=dx:=by
  simp [zRB,JP.cvV,dx]
@[simp] lemma zCF:zac (JP.cvV 1)=dy:=by
  simp [zRB,JP.cvV,dy]
end zbh
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Xua:NormedAddCommGroup TF:=inferInstance
local instance Xub:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xt8: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance Xuc (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xud (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zlE (i:B.centers) (p:M)
    (T:CT p→L[ℝ] CT p):TF→L[ℝ] TF:=
  ((B.zap i).continuousLinearMapAt ℝ p).comp (T.comp ((B.zap i).symmL ℝ p))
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
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XGK: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
end FS
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF RM SM
public def zbs (F:RField 4) (v w p:Base) (κ:ℝ):ℝ:=
  (zaf F v w p ⬝ᵥ normalize (zaf F v v p)) ^ 2 +
    κ * gramDet (zaa v F p) (zaa w F p)
end VF
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace RM
open SM NF VF
public def zcu (E F G:Base→ ℝ) (p:Base):ℝ:=
  zco E F G p/(E p*G p-(F p)^2)
end RM
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
variable {n:ℕ}
public def eval (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space) (z:Base × ℝ):ℝ:=
  ∑ l,ε ^ (l.val + 1) * (P l).eval G z
lemma zmJ {O:Set LowJet} {U:Set Base} {P:Fin n→ Expression}
    (hP: ∀ l,(P l).zam O) (ε:ℝ) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O):
    ContDiffOn ℝ ∞ (eval P ε G) (U ×ˢ Set.univ):=by
  exact ContDiffOn.sum (fun l _=>contDiffOn_const.mul ((P l).zmJ hG hQ (hP l)))
end Perturbation
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
namespace Expression
lemma zgP {O:Set LowJet} {U:Set Base} {G:Base→ Space} {t:Base→ ℝ}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (ht:ContDiffOn ℝ ∞ t U) {e:Expression} (he:e.zam O):
    ContDiffOn ℝ ∞ (fun p=>e.eval G (p,t p)) U:=
  (zmJ hG hQ he).comp (contDiffOn_id.prodMk ht)
    (fun _ hp=>⟨hp,Set.mem_univ _⟩)
end Expression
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XxH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
namespace FS
open RM zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zao (i:A.centers) (T:JP.Base→ JP.Base) (F:M→ Space):RField 4:=
  A.zaj i F ∘ T ∘ zac.symm
end SmoothingAtlas
end FS
end SR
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
public def zbS (p:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (q:M)
    (f:OpenPartialHomeomorph JP.Base JP.Base):
    OpenPartialHomeomorph SM.Base SM.Base:=
  (zas p e).symm.trans (zas q f)
end SR
end
section
open Manifold Filter
open scoped Topology
open scoped ContDiff
namespace SR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public structure zct (F:M→ Space) where
  vector:M→ Space
  smooth:ContMDiff pM sM ∞ vector
  unit: ∀ p,‖vector p‖ =1
  normal: ∀ p (v:TangentSpace pM p),
    inner ℝ (show Space from mfderiv pM sM F p v) (vector p)=0
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai
open JP JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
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
public structure zaI (g:SmoothMetric M) (F:M→ Space) where
  A:SmoothingAtlas M
  Q:A.centers→ zaT
  w:A.centers→ Fin 3→ ℝ
  weight_pos: ∀ i j,0 < w i j
  outer_locally_one: ∀ i x,x∈ tsupport (A.weight i)→
    A.outer i=ᶠ[𝓝 x] (fun _=>1)
  immersion: ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
    Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)
  pure_good: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
    Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j)
  metric_positive: ∀ i j x,x∈ (zad (A.zan i):Set SM.Base)→
    0 < (Q i).Q j (A.zaw i g.inner x)
  quadratic_good: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
    Good (zak (sC ∘ A.zab k F) x)
      (zaz (zaB (A.zc8 (A.zej Q w) k l)) x)
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai
open JP JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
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
public structure znv (_g:SmoothMetric M) (_F:M→ Space) where
  A:SmoothingAtlas M
  outer_locally_one: ∀ i x,x∈ tsupport (A.weight i)→
    A.outer i=ᶠ[𝓝 x] (fun _=>1)
namespace zaI
public abbrev toznv {g:SmoothMetric M} {F:M→ Space}
    (d:zaI g F):znv g F:=
  ⟨d.A,d.outer_locally_one⟩
end zaI
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SM Set Metric
public abbrev zjh:=RVec 4 × RVec 4
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SM zai Set
public def zaX (F:RField 4) (p:Base):zjh:=
  (zaa dx F p,zaa dy F p)
end RM
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open RM SM NF zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZI7 (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm)
    {K:Set SM.Base} (hK:IsCompact K)
    (hKt: ∀ p∈ K,zac.symm p∈ e.target)
    (hKa: ∀ p∈ K,A.zbk i (e.symm (zac.symm p))≠ 0):
    ∃ β:SM.Base→ ℝ,ContDiff ℝ ∞ β∧HasCompactSupport β∧
      (∀ p∈ K,β p=1)∧ ∀ p∈ tsupport β,
        zac.symm p∈ e.target∧A.zbk i (e.symm (zac.symm p))≠ 0:=by
  let U:Set SM.Base:=zac.symm ⁻¹' e.target ∩
    {p | A.zbk i (e.symm (zac.symm p))≠ 0}
  have hU:IsOpen U:=(e.open_target.preimage zac.symm.continuous).inter
    (isOpen_ne.preimage ((A.zjk i).continuous.comp
      (hi.continuous.comp zac.symm.continuous)))
  obtain ⟨β,hβ,hβc,_,hβs,hβone⟩:=zax.zky hK hU
    (fun p hp=>⟨hKt p hp,hKa p hp⟩)
  exact ⟨β,hβ,hβc,hβone,fun p hp=>hβs hp⟩
public def zxg (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (β:SM.Base→ ℝ) (F:M→ Space) (v w:SM.Base→ SM.Base):M→ Space:=
  restore (i:M) (A.outer i) (fun x=>sC.symm
    (β (zac (e x)) • zaf (A.zao i e.symm F)
      (v (zac (e x))) (w (zac (e x))) (zac (e x))))
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM VF NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
public structure zcb (B:SmoothingAtlas M) where
  index:B.centers
  phase:OpenPartialHomeomorph JP.Base JP.Base
  smooth:ContDiff ℝ ∞ phase
  inverse_smooth:ContDiff ℝ ∞ phase.symm
  carrier:Set M
  compact:IsCompact carrier
  source:carrier ⊆ ((chart (index:M)).trans phase).source
  active: ∀ p∈ carrier,B.weight index p≠ 0
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
public def coordinate (p:M):SM.Base:=zac (c.phase (chart (c.index:M) p))
omit [CompactSpace M] in
lemma zUB:ContinuousOn c.coordinate c.carrier:=
  zac.continuous.comp_continuousOn
    (((chart (c.index:M)).trans c.phase).continuousOn.mono c.source)
omit [CompactSpace M] in
lemma Zr9:IsCompact (c.coordinate '' c.carrier):=
  c.compact.image_of_continuousOn c.zUB
lemma zVs: ∃ β:SM.Base→ ℝ,ContDiff ℝ ∞ β∧HasCompactSupport β∧
    (∀ x∈ c.coordinate '' c.carrier,β x=1)∧
    ∀ x∈ tsupport β,zac.symm x∈ c.phase.target∧
      B.zbk c.index (c.phase.symm (zac.symm x))≠ 0:=by
  apply B.ZI7 c.index c.phase c.inverse_smooth c.Zr9
  · rintro x ⟨p,hp,rfl⟩
    have hs:chart (c.index:M) p∈ c.phase.source:=(c.source hp).2
    simpa only [coordinate,zac.symm_apply_apply] using c.phase.map_source hs
  · rintro x ⟨p,hp,rfl⟩
    have hs:chart (c.index:M) p∈ c.phase.source:=(c.source hp).2
    change B.zbk c.index (c.phase.symm (zac.symm (zac (c.phase (chart (c.index:M) p)))))≠ 0
    rw [zac.symm_apply_apply,c.phase.left_inv hs,SmoothingAtlas.zbk,
      indicator_of_mem ((chart (c.index:M)).map_source (c.source hp).1),
      (chart (c.index:M)).left_inv (c.source hp).1]
    exact c.active p hp
public def cutoff:SM.Base→ ℝ:=Classical.choose c.zVs
public def second (F:M→ Space) (p:M):Vec:=
  sC (B.zxg c.index c.phase c.cutoff F
    (fun _=>dy) (fun _=>dy) p)
end zcb
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c d:zcb B)
public def crossing (F:M→ Space) (p:M):ℝ:=
  let H:=B.zao c.index c.phase.symm F
  let T:=zbS (d.index:M) d.phase (c.index:M) c.phase
  let v:=fderiv ℝ T (d.coordinate p) dy
  zbs H dy v (c.coordinate p)
    (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy)
      (c.coordinate p))
end zcb
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open RM SM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type*}
public structure zgf (curves:ι→ zcb B) (E:Set M)
    (F:M→ Space) (n:zct F):Prop where
  nonzero: ∀ j p,p∈ (curves j).carrier→ (curves j).second F p≠ 0
  avoids: ∀ j p,p∈ (curves j).carrier→
    sC (n.vector p)≠ -normalize ((curves j).second F p)
  positive: ∀ j k,j≠ k→ ∀ p∈ E,p∈ (curves j).carrier→ p∈ (curves k).carrier→
    0 < (curves j).second F p ⬝ᵥ sC (n.vector p)
  crossing: ∀ j k,j≠ k→ ∀ p∈ E,p∈ (curves j).carrier→ p∈ (curves k).carrier→
    0 < (curves j).crossing (curves k) F p
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
public noncomputable def zdB (curves:ι→ zcb B) (s:Set ι):Set M:=
  {p | ∃ i∈ s,∃ j∈ s,i≠ j∧p∈ (curves i).carrier∧p∈ (curves j).carrier}
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
public def zce (ell:Base) (L:ℝ) (c p:Base):ℝ:=
  zec ell L (p-c)
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
public abbrev zaS:=ℝ × ℝ
end zai
end SR
end
section
open Set MeasureTheory
open scoped Topology
namespace SR
namespace zai
local instance:(volume:Measure zaS).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
public def zde (v w:zaS):ℝ:=v.1*w.2-v.2*w.1
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zcL (p:M) (r:ℝ):Set M:=
  (ccV p).source ∩ (ccV p) ⁻¹'
    {x | zcn (ccV p p) x=r^2}
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai zbj JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public abbrev zem (s:A.centers→ Finset Index):=Σ i:A.centers,(s i) × Fin 3
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance XHj:NormedAddCommGroup TF:=inferInstance
local instance XHk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHl (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHm (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open RM JP JP.Perturbation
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
public def zQP (g:SmoothMetric M) (R c b V₀:ℝ):Prop:=
  ∀ N:ℕ,∃ η C Cv:ℝ,0 < η∧0≤ C∧0≤ Cv∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ F:M→ Space,
        ContMDiff pM sM ∞ F∧
        A.WB 1 0 V₀ F∧A.WB z 442 Cv F∧
        A.za1 2 440 z (Cv/z^2) F∧
        A.TW 1 440 (C*z^(N+1)) (zaA F-g.inner)∧
        ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
          ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
          c≤ NF.gramDet
            (zaX (sC ∘ A.zab i F) x).1
            (zaX (sC ∘ A.zab i F) x).2∧
          b≤ ‖zak (sC ∘ A.zab i F) x‖
public def ztn (g:SmoothMetric M) (R c b V₀:ℝ) (property:ℝ→ (M→ Space)→ Prop):Prop:=
  ∀ N:ℕ,∃ η C Cv:ℝ,0 < η∧0≤ C∧0≤ Cv∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ F:M→ Space,
        ContMDiff pM sM ∞ F∧property z F∧
        A.WB 1 0 V₀ F∧A.WB z 442 Cv F∧
        A.za1 2 440 z (Cv/z^2) F∧
        A.TW 1 440 (C*z^(N+1)) (zaA F-g.inner)∧
        ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
          ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
          c≤ NF.gramDet
            (zaX (sC ∘ A.zab i F) x).1
            (zaX (sC ∘ A.zab i F) x).2∧
          b≤ ‖zak (sC ∘ A.zab i F) x‖
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace zai
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {ι α κ:Type*} [Fintype ι] [DecidableEq ι] [Countable α] [Countable κ]
public def zfG (q:M) (ell:zaS) (L:ℝ):M→ ℝ:=
  zce ell L (ccV q q) ∘ ccV q
end zai
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zrs (c x:zaS):zaS:=(-(x.2-c.2),x.1-c.1)
public def zty (q p:M) (ell:zaS) (L:ℝ) (x:M):ℝ:=
  za5 (zaz (zfG q ell L ∘ (ccV p).symm)
    (ccV p x))
    (zrs (ccV p p) (ccV p x))
public def zlO (q p:M) (ell:zaS) (L r R:ℝ):Set M:=
  zcL p r ∩ zdW q R ∩ {x | zty q p ell L x=0}
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
public structure zfD (B:SmoothingAtlas M) (ι:Type*) [Fintype ι] where
  curves:ι→ zcb B
  radius:ι→ ℝ
  outerRadius:ι→ ℝ
  chartRadius:ι→ ℝ
  linearPart:ι→ Base
  convexPart:ι→ ℝ
  radius_pos: ∀ a,0 < radius a
  radius_outer: ∀ a,(radius a)^2 < (outerRadius a)^2
  radius_chart: ∀ a,radius a < chartRadius a
  weight_positive: ∀ a p,0 < B.weight (curves a).index p↔
    p∈ zcf ((curves a).index:M) (outerRadius a)
  region: ∀ a,zbU ((curves a).index:M) (radius a) ⊆
    (ccV ((curves a).index:M)).target
  carrier: ∀ a,(curves a).carrier=zcL ((curves a).index:M) (radius a)
  cover: ∀ a x,x∈ zbU ((curves a).index:M) (radius a)→
    zac.symm x∈ (curves a).phase.source
  first_coordinate: ∀ a x,(zac ((curves a).phase x)).1=
    zce (linearPart a) (convexPart a)
      (ccV ((curves a).index:M) (curves a).index) (zac x)
  pair_finite: ∀ a b,a≠ b→ ((curves a).carrier ∩ (curves b).carrier).Finite
  triple_empty: ∀ a b c,a≠ b→ a≠ c→ b≠ c→
    (curves a).carrier ∩ (curves b).carrier ∩ (curves c).carrier= ∅
  tangencies_finite: ∀ a b,(zlO ((curves a).index:M) ((curves b).index:M)
    (linearPart a) (convexPart a) (radius b) (radius a)).Finite
  independent: ∀ a b,a≠ b→ ∀ p∈ zdB curves univ,
    p∈ (ccV ((curves a).index:M)).source→
    p∈ (ccV ((curves b).index:M)).source→
    zde
      (zaz (zfG ((curves a).index:M) (linearPart a) (convexPart a) ∘
        (ccV ((curves a).index:M)).symm) (ccV ((curves a).index:M) p))
      (zaz (zfG ((curves b).index:M) (linearPart b) (convexPart b) ∘
        (ccV ((curves a).index:M)).symm) (ccV ((curves a).index:M) p))≠ 0
  amplitude:ι→ M→ ℝ
  phase:ι→ M→ ℝ
  zgP: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phase a)
  zgh: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (amplitude a)
  amplitude_nonneg: ∀ a p,0≤ amplitude a p
  amplitude_positive: ∀ a p,0 < amplitude a p↔
    p∈ zcf ((curves a).index:M) (radius a)
  phase_germ: ∀ a p,p∈ zcf ((curves a).index:M) (radius a)→
    phase a=ᶠ[𝓝 p] (fun q=>((curves a).phase (chart ((curves a).index:M) q)) 0)
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
namespace zfh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {ι:Type*} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u)
public def znP (N:ℕ) (a:ι) (p:M):ℝ:=
  d.amplitude a p/Real.sqrt (N:ℝ)
end zfh
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open SM zai
public def R3Prop_IndepCircReal : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] (A:SmoothingAtlas M) (g:SmoothMetric M) (c C:ℝ) (B:SmoothingAtlas M) (r L K:B.centers→ ℝ) (hL: ∀ i,0 < L i) (hreg: ∀ i:B.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target) (hnon: ∀ i p,0≤ B.weight i p) (hpos: ∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (r i)) (hphase: ∀ h:SmoothMetric M,A.TW 1 1 (C+1) h.inner→
      (∀ q v,c*g.inner q v v≤ h.inner q v v)→
      ∀ (i:B.centers) (q:M),q∈ zdW (i:M) (r i)→
        ∀ ell:Base,‖ell‖ ≤ K i→ ∀ v:Base,
          (L i/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
            (zce ell (L i) (ccV (i:M) i))
            (ccV (i:M) q) v v) (m:ℕ) (D:ℝ) (hD:0≤ D),
    ∃ N:ℕ,0 < N∧ ∀ g₀:SmoothMetric M,
      (∀ p v,c*g.inner p v v≤ g₀.inner p v v)→
      ∀ (u: ∀ p:M,CT p)
        (f:Fin N→ zfh (Fin m) u),
      (∀ k a,A.TW 1 1 D ((f k).term a))→
      (∀ k:Fin N,A.TW 1 1 C (g₀.inner+((k.val:ℝ)/(N:ℝ)) • u))→
      ∀ d:zfD B (Fin (N*m)),
      (∀ a p,d.amplitude a p=(f a.divNat).znP N a.modNat p)→
      (∀ a,d.phase a=(f a.divNat).phase a.modNat)→
      (∀ a,d.convexPart a=L (d.curves a).index)→
      (∀ a,‖d.linearPart a‖ ≤ K (d.curves a).index)→
      ∀ h:SmoothMetric M,h.inner=g₀.inner+u→
      ∀ (F:M→ Space) (n:zct F),IsSmoothIsometricImmersion M g₀ F→
        zaI g₀ F→
        zgf d.curves (zdB d.curves univ) F n→
      ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)
end OAI.SR.FS.SmoothingAtlas
end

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
public def R3Prop_PolyMean : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] {g:SmoothMetric M} {F:M→ Space} (data:zaI g F) (B:SmoothingAtlas M) {n:B.centers→ ℕ} (Pol: ∀ i:B.centers,Fin 3→ Fin (n i)→ Expression) (hPol: ∀ i k l,(Pol i k l).zam univ) (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F) (R N:ℕ) (σmax:ℝ) (hσmax:0 < σmax),
    ∃ (b u η L C:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧b < σmax∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧(∀ m,0≤ P m)∧
    ∀ z:ℝ,0 < z→ z < η→ ∃ G:M→ Space,
      ContMDiff pM sM ∞ G∧
      B.WB 1 3 (L*z^u) (G-F)∧
      (∀ m,B.za1 2 m (z^b) (P m) G)∧
      B.TW 1 R (C*z^N) (B.zcK Pol z G-g.inner)
end OAI.SR.FS.zaI
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
open RM JP JP.Perturbation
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
public def R3Prop_ExactMetric : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M) [T2Space M] (B₀:SmoothingAtlas M) (g:SmoothMetric M) (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)) (R c b V₀:ℝ) (hc:0 < c) (hb:0 < b) (hV₀:0≤ V₀) (property:ℝ→ (M→ Space)→ Prop) (hfamily:A.ztn g R c b V₀ property) (ζ:ℝ) (hζ:0 < ζ),
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ F G:M→ Space,
      ContMDiff pM sM ∞ F∧property z F∧
      IsSmoothIsometricImmersion M g G∧Nonempty (zaI g G)∧
      B₀.WB 1 2 (z^8) (G-F)
end OAI.SR.FS.SmoothingAtlas
end

end

section
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (Plane Space I₂ I₄)
namespace OMA.R_mo_78026_R3_H3_R1

def H1 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_IndepCircReal →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)),
    (∃ I : M → Space, ContMDiff I₂ I₄ ∞ I ∧ (∀ x, ‖I x‖ = 1) ∧
      ∀ x, Function.Injective (mfderiv I₂ I₄ I x)) →
    ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
      ∀ p (v w : TangentSpace I₂ p),
        inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w

def H2 : Prop :=
  OAI.SR.FS.zaI.R3Prop_PolyMean

def H3 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_ExactMetric

def H4 : Prop :=
  OAI.SR.FS.zaI.R3Prop_PolyMean → OAI.SR.FS.SmoothingAtlas.R3Prop_ExactMetric → OAI.SR.FS.SmoothingAtlas.R3Prop_IndepCircReal

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_78026_R3.H3 :=
  fun h1 h2 h3 h4 => h1 (h4 h2 h3)

end OMA.R_mo_78026_R3_H3_R1
end
