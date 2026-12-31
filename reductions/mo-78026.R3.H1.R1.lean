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
namespace zae
open SR.SM
open SR.WE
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
end zae
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM Set Bundle Manifold
public def za9:Plane ≃L[ℝ] Base:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.piFinTwo ℝ (fun _=>ℝ))
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.zae
open Set
public def zdC (ξ:Base):zae.Tensor:= ![ξ.1 ^ 2,ξ.1 * ξ.2,ξ.2 ^ 2]
end zai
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
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE
public abbrev Base:=Fin 2→ ℝ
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
open SM zae Set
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
lemma ZgR {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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
lemma zfT {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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
lemma zvJ (i:A.centers) (f g:Base→ F):
    A.zaL e i (f + g)=A.zaL e i f + A.zaL e i g:=by
  funext x
  simp only [zaL,Pi.add_apply,map_add,smul_add]
lemma zCM (i:A.centers) (a:ℝ) (f:Base→ F):
    A.zaL e i (a • f)=a • A.zaL e i f:=by
  funext x
  simp only [zaL,Pi.smul_apply,map_smul,smul_smul]
  rw [mul_comm]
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
open Set Manifold Bundle zae WE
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
open Set Manifold Bundle zae zai
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zqO (i:A.centers) (Q:Tensor→L[ℝ] ℝ) (w:ℝ)
    (u: ∀ x:M,CT x):M→ ℝ:=
  fun p=>A.weight i p * (Real.sqrt (Q (A.zbw i u (chart (i:M) p))) / w)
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
open JP zae WE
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
public def ZUb:(Base→ A.centers→ TF)→ₗ[ℝ] (∀ x:M,CT x) where
  toFun:=A.zdt
  map_add':=A.ZUc
  map_smul':=A.ZUe
public def zBN:(Base→ A.centers→ TF)→ₗ[ℝ] (Base→ A.centers→ TF):=
  A.ZUg.comp A.ZUb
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
local instance XpZ:NormedAddCommGroup TF:=inferInstance
local instance Xp0:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XpW: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XpX: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xp1 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
private def zvl
    (A: ∀ p:M,CT p→L[ℝ] CT p) (p x:M):
    TF→L[ℝ] TF:=
  ContinuousLinearMap.inCoordinates TF (CT (M:=M))
    TF (CT (M:=M)) p x p x (A x)
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpc (p:M):ℝ:=
  ∑ i:A.centers,((A.weight i p)^2)^2
lemma zAY (p:M):0 < A.zpc p:=by
  have hn:0≤ A.zpc p:=
    Finset.sum_nonneg (fun i _=>sq_nonneg ((A.weight i p)^2))
  by_contra hp
  have hz:A.zpc p=0:=le_antisymm (not_lt.mp hp) hn
  have hi: ∀ i:A.centers,A.weight i p=0:=by
    intro i
    have hsum:=(Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_:j∈ Finset.univ)=>sq_nonneg ((A.weight j p)^2))).mp hz
    exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i)))
  have hpart:=A.partition p
  simp only [hi,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hpart
  norm_num at hpart
lemma ZKK:
    ContMDiff pM 𝓘(ℝ) ∞ A.zpc:=
  contMDiff_finsetSum (fun i _=>((A.weight_smooth i).pow 2).pow 2)
public def zof (i:A.centers) (p:M):ℝ:=
  (A.weight i p)^2 / Real.sqrt (A.zpc p)
lemma ZKN (i:A.centers):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zof i):=by
  have hsqrt:ContMDiff pM 𝓘(ℝ) ∞
      (fun p=>Real.sqrt (A.zpc p)):=by
    intro p
    exact (Real.contDiffAt_sqrt (A.zAY p).ne').contMDiffAt.comp p
      (A.ZKK p)
  exact ((A.weight_smooth i).pow 2).div₀ hsqrt
    (fun p=>(Real.sqrt_pos.mpr (A.zAY p)).ne')
lemma Zc2 (i:A.centers) (p:M):
    0 < A.zof i p↔A.weight i p≠ 0:=by
  change 0 < (A.weight i p)^2 / Real.sqrt (A.zpc p)↔_
  rw [div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (A.zAY p))]
  exact sq_pos_iff
lemma ZKL (i:A.centers) (p:M):
    A.zof i p≠ 0↔A.weight i p≠ 0:=by
  constructor
  · intro hp hw
    exact hp (by simp only [zof,hw,zero_pow (by decide:2≠ 0),zero_div])
  · intro hw
    exact (A.Zc2 i p).mpr hw |>.ne'
lemma zNA (i:A.centers):
    tsupport (A.zof i)=tsupport (A.weight i):=by
  change closure (Function.support (A.zof i))=closure (Function.support (A.weight i))
  congr 1
  ext p
  exact A.ZKL i p
lemma ZKM (p:M):
    (∑ i:A.centers,(A.zof i p)^2)=1:=by
  calc
    _=(∑ i:A.centers,((A.weight i p)^2)^2) /
        (Real.sqrt (A.zpc p))^2:=by
      simp only [zof,div_pow,Finset.sum_div]
    _=A.zpc p / A.zpc p:=by
      rw [Real.sq_sqrt (A.zAY p).le]
      rfl
    _=1:=div_self (A.zAY p).ne'
public def zqE:SmoothingAtlas M where
  centers:=A.centers
  weight:=A.zof
  outer:=A.outer
  weight_smooth:=A.ZKN
  weight_support:=fun i=>by
    rw [A.zNA i]
    exact A.weight_support i
  outer_smooth:=A.outer_smooth
  outer_support:=A.outer_support
  outer_one:=fun i p hp=>A.outer_one i p ((A.zNA i) ▸ hp)
  partition:=A.ZKM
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
local instance XyP:NormedAddCommGroup TF:=inferInstance
local instance XyQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XyN: ∀ p:M,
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
variable (A:SmoothingAtlas M) (P:A.centers→ zaT)
  (u: ∀ p:M,CT p)
public def zkT (a:A.centers × Fin 3):M→ ℝ:=
  A.zqE.zqO a.1 ((P a.1).Q a.2) 1 u
public def zuO (a:A.centers × Fin 3) (p:M):CT p:=
  (A.zkT P u a p)^2 •
    A.zaL A.zap a.1
      (fun _=>zaU (zdC ((P a.1).ξ a.2))) p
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable (A:SmoothingAtlas M) (P:A.centers→ JP.Base→ zaT)
  (u: ∀ p:M,CT p)
public def zKh (i:A.centers) (j:Fin 3) (y:JP.Base):ℝ:=
  (P i y).Q j (zdx (A.zaC u y i))
public def zDN (i:A.centers) (j:Fin 3):JP.Base→ TF:=
  fun y=>A.zKh P u i j y • zaU (zdC ((P i y).ξ j))
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance ZLw:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
local instance XzG:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance XzH:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance XzJ:AddCommGroup TF:=
  ZLw.toAddCommGroup
public def zfA:TF→L[ℝ] TF:=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ TF +
    (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearMap)
variable {ι:Type*} [Fintype ι]
public def zlZ (q:ι→ TF→L[ℝ] ℝ)
    (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ):TF→L[ℝ] TF:=
  ∑ i,(psi i)^2 • ((q i).comp zfA).smulRight ((xi i).smulRight (xi i))
public def zhI (q:ι→ TF→L[ℝ] ℝ)
    (psi:ι→ ℝ) (xi:ι→ Plane→L[ℝ] ℝ):TF→L[ℝ] TF:=
  zlZ q psi xi + ContinuousLinearMap.id ℝ TF - zfA
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance Zt9:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
local instance Xhc:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance:AddCommGroup TF:=Zt9.toAddCommGroup
variable {ι:Type*} [Fintype ι]
public abbrev ziC (ι:Type*):=
  ((ι→ TF→L[ℝ] ℝ) × (ι→ ℝ)) × (ι→ Plane→L[ℝ] ℝ)
public def zeB (z:ziC ι):TF→L[ℝ] TF:=
  zhI z.1.1 z.1.2 z.2
end FS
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
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
end FS
end SR
end
section
namespace SR
namespace zex
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
public abbrev Plane:=EuclideanSpace ℝ (Fin 2)
end zex
end SR
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR
namespace zex
local instance XGW:(volume:Measure (Plane × ℝ)).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
lemma Zgl (f:Plane→ Plane × ℝ)
    (hf:ContDiff ℝ ∞ f):volume (Set.range f)=0:=by
  let g:Plane × ℝ→ Plane × ℝ:=fun x=>f x.1
  have hg:ContDiff ℝ ∞ g:=hf.comp contDiff_fst
  have hdet (x:Plane × ℝ):LinearMap.det (fderiv ℝ g x).toLinearMap=0:=by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
    intro hinj
    have hd:fderiv ℝ g x=(fderiv ℝ f x.1).comp (ContinuousLinearMap.fst ℝ Plane ℝ):=by
      change fderiv ℝ (f ∘ (Prod.fst:Plane × ℝ→ Plane)) x=_
      rw [fderiv_comp x (hf.differentiable (by simp) x.1) differentiableAt_fst,fderiv_fst]
    have hzero:fderiv ℝ g x (0,1)=fderiv ℝ g x 0:=by
      rw [hd]
      simp
    have he:=congrArg Prod.snd (hinj hzero)
    exact one_ne_zero he
  have hnull:volume (g '' (univ:Set (Plane × ℝ)))=0:=by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f':=fun x=>fderiv ℝ g x)
    · intro x _
      exact (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    · intro x _
      exact hdet x
  have he:g '' (univ:Set (Plane × ℝ))=Set.range f:=by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x.1,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(x,0),mem_univ _,rfl⟩
  rwa [he] at hnull
end zex
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM zai zbj JP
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
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance Xdo:NormedAddCommGroup TF:=inferInstance
local instance Xdp:NormedSpace ℝ TF:=inferInstance
local instance Xdl:NormedAddCommGroup (TF→L[ℝ] ℝ):=inferInstance
local instance Xdn:NormedSpace ℝ (TF→L[ℝ] ℝ):=inferInstance
local instance Xdi:NormedAddCommGroup
    (JP.Base→L[ℝ] TF→L[ℝ] ℝ):=inferInstance
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zeP (i:B.centers) (phi:M→ ℝ) (y:JP.Base):Plane→L[ℝ] ℝ:=
  (fderiv ℝ (phi ∘ (chart (i:M)).symm) y).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
local instance Zke:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
local instance ZZL:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance ZZO:AddCommGroup TF:=Zke.toAddCommGroup
variable {ι:Type*} [Fintype ι]
public abbrev zdv (ι:Type*):=ziC ι × TF
public def zqF (z:zdv ι):TF→L[ℝ] TF:=
  (zeB z.1).inverse
public def zkV (i:ι) (z:zdv ι):ℝ:=
  z.1.1.1 i (zqF z z.2)
public def zhU (i:ι) (z:zdv ι):ℝ:=
  z.1.1.2 i * Real.sqrt (zkV i z)
private def zjw (i:ι) (z:zdv ι):=
  (zqF z,
    (fderiv ℝ zqF z,
      (zhU i z,fderiv ℝ (zhU i) z)))
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zbb (b:Bool) (t:ℝ):Base:=
  if b then ![t,1] else ![1,t]
lemma zq2 (b:Bool) (t:ℝ):zbb b t≠ 0:=by
  cases b <;> intro h
  · have hh:=congrFun h 0
    norm_num [zbb] at hh
  · have hh:=congrFun h 1
    norm_num [zbb] at hh
lemma zG7 (b:Bool):ContDiff ℝ ∞ (zbb b):=by
  cases b <;> apply contDiff_pi.mpr <;> intro i <;> fin_cases i <;>
    first | exact contDiff_id | exact contDiff_const
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {n:ℕ}
public abbrev PT (n:ℕ):=EuclideanSpace ℝ (Fin n)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zrq (p:M) {q:M} (hq:q∈ (chart p).source)
    {g:M→ PT 3} {G:Base→ PT 3}
    (hG:ContDiff ℝ ∞ G) (he:g=ᶠ[𝓝 q] G ∘ chart p):
    Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g q)↔
      Function.Injective (fderiv ℝ G (chart p q)):=by
  have hGc:ContMDiff 𝓘(ℝ,Base) 𝓘(ℝ,PT 3) ∞ G:=hG.contMDiff
  rw [he.mfderiv_eq,mfderiv_comp q (hGc.mdifferentiable (by simp)).mdifferentiableAt
    ((zjK p).mdifferentiableAt hq),mfderiv_eq_fderiv]
  change Function.Injective (fderiv ℝ G (chart p q) ∘
    mfderiv pM 𝓘(ℝ,Base) (chart p) q)↔_
  constructor
  · intro hi
    exact hi.of_comp_right ((zjK p).mfderiv_surjective hq)
  · intro hi
    exact hi.comp ((zjK p).mfderiv_injective hq)
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zdp (b:Bool):Base:=
  if b then ![1,0] else ![0,1]
lemma Zhj (b:Bool) (t:ℝ):
    HasDerivAt (zbb b) (zdp b) t:=by
  apply hasDerivAt_pi.mpr
  intro i
  cases b <;> fin_cases i <;>
    first | exact hasDerivAt_id t | exact hasDerivAt_const t _
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {n:ℕ}
public def zlU
    (H:Base→ Base→L[ℝ] PT n × ℝ) (b:Bool) (z:Base × ℝ):
    Base × ℝ→L[ℝ] PT n × ℝ:=
  (H z.1).comp ((ContinuousLinearMap.snd ℝ Base ℝ).smulRight (zdp b)) +
    ((fderiv ℝ H z.1).comp (ContinuousLinearMap.fst ℝ Base ℝ)).flip (zbb b z.2)
@[simp] lemma zVJ
    (H:Base→ Base→L[ℝ] PT n × ℝ) (b:Bool) (z w:Base × ℝ):
    zlU H b z w=
      w.2 • H z.1 (zdp b) +
        fderiv ℝ H z.1 w.1 (zbb b z.2):=by
  change H z.1 (w.2 • zdp b) +
    fderiv ℝ H z.1 w.1 (zbb b z.2)=_
  rw [map_smul]
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zbn (f:Base→ PT 3) (b:Bool)
    (z:Base × ℝ):PT 3:=fderiv ℝ f z.1 (zbb b z.2)
public def zs1 (f:Base→ PT 3) (b:Bool)
    (z:Base × ℝ):Base × ℝ→L[ℝ] PT 3:=
  (fderiv ℝ f z.1).comp ((ContinuousLinearMap.snd ℝ Base ℝ).smulRight (zdp b)) +
    ((fderiv ℝ (fderiv ℝ f) z.1).comp (ContinuousLinearMap.fst ℝ Base ℝ)).flip
      (zbb b z.2)
lemma zPj {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (b:Bool):ContDiff ℝ ∞ (zbn f b):=by
  exact ((hf.fderiv_right (m:= ∞) (by simp)).comp contDiff_fst).clm_apply
    ((zG7 b).comp contDiff_snd)
lemma zqX {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (b:Bool) (z:Base × ℝ):
    HasFDerivAt (zbn f b) (zs1 f b z) z:=by
  exact ((((hf.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) z.1).hasFDerivAt.comp z
    hasFDerivAt_fst).clm_apply
      ((Zhj b z.2).hasFDerivAt.comp z hasFDerivAt_snd))
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zXu {R:Base→ PT 3}
    (hR:ContDiff ℝ ∞ R) (hD0:fderiv ℝ R 0=0)
    {r M:ℝ} (hr:0≤ r)
    (hb: ∀ x∈ Metric.closedBall (0:Base) r,‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M)
    {x:Base} (hx:x∈ Metric.closedBall (0:Base) r):
    ‖fderiv ℝ R x‖ ≤ M*‖x‖ :=by
  have hd: ∀ y∈ Metric.closedBall (0:Base) r,DifferentiableAt ℝ (fderiv ℝ R) y:=
    fun y _=>(hR.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) y
  have h:=(convex_closedBall (0:Base) r).norm_image_sub_le_of_norm_fderiv_le
    hd hb (Metric.mem_closedBall_self hr) hx
  simpa only [hD0,sub_zero] using h
lemma Zzg {R:Base→ PT 3}
    (hR:ContDiff ℝ ∞ R) (h0:R 0=0) (hD0:fderiv ℝ R 0=0)
    {r M:ℝ} (hr:0≤ r) (hM:0≤ M)
    (hb: ∀ x∈ Metric.closedBall (0:Base) r,‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M)
    {x:Base} (hx:x∈ Metric.closedBall (0:Base) r):
    ‖R x‖ ≤ M*r*‖x‖ :=by
  have hD: ∀ y∈ Metric.closedBall (0:Base) r,‖fderiv ℝ R y‖ ≤ M*r:=by
    intro y hy
    apply (zXu hR hD0 hr hb hy).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy) hM
  have h:=(convex_closedBall (0:Base) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _=>hR.differentiable (by simp) y) hD (Metric.mem_closedBall_self hr) hx
  simpa only [h0,sub_zero] using h
end FS
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zzf {R:Base→ PT 3}
    (hR:ContDiff ℝ ∞ R) (h0:R 0=0) (hD0:fderiv ℝ R 0=0)
    {r M:ℝ} (hr:0 < r) (hM:0≤ M)
    (hb: ∀ x∈ Metric.closedBall (0:Base) r,‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M):
    WE.WB (Metric.ball (0:Base) r) r 2 (M*r^2) R:=by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
  have hx':x∈ Metric.closedBall (0:Base) r:=Metric.ball_subset_closedBall hx
  have hxr:‖x‖ ≤ r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hx'
  interval_cases j
  · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    apply (Zzg hR h0 hD0 hr.le hM hb hx').trans
    calc
      M*r*‖x‖ ≤ M*r*r:=mul_le_mul_of_nonneg_left hxr (mul_nonneg hM hr.le)
      _=M*r^2:=by ring
  · rw [pow_one,norm_iteratedFDeriv_one]
    have hd:=zXu hR hD0 hr.le hb hx'
    calc
      r*‖fderiv ℝ R x‖ ≤ r*(M*‖x‖):=mul_le_mul_of_nonneg_left hd hr.le
      _=M*r*‖x‖ :=by ring
      _≤ M*r*r:=mul_le_mul_of_nonneg_left hxr (mul_nonneg hM hr.le)
      _=M*r^2:=by ring
  · rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact (mul_le_mul_of_nonneg_left (hb x hx') (sq_nonneg r)).trans_eq (mul_comm _ _)
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zkE:ContDiffBump (0:Base):=⟨1/4,1/2,by norm_num,by norm_num⟩
public def zpp (r:ℝ) (x:Base):ℝ:=zkE (r⁻¹ • x)
lemma zOS (r:ℝ):ContDiff ℝ ∞ (zpp r):=
  zkE.contDiff.comp (contDiff_id.const_smul r⁻¹)
lemma ZQ2 (r:ℝ):zpp r=ᶠ[𝓝 (0:Base)] 1:=by
  have hc0:Continuous (fun x:Base=>r⁻¹ • x):=by fun_prop
  have hc:Tendsto (fun x:Base=>r⁻¹ • x) (𝓝 0) (𝓝 0):=by
    simpa only [smul_zero] using hc0.continuousAt.tendsto (x:=(0:Base))
  exact zkE.eventuallyEq_one.comp_tendsto hc
lemma zOT {r:ℝ} (hr:0 < r):
    tsupport (zpp r) ⊆ closedBall (0:Base) (r/2):=by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hn':r/2 < ‖x‖ :=by
    simpa only [mem_closedBall,dist_zero_right,not_le] using hn
  have hd:zkE.rOut≤ dist (r⁻¹ • x) 0:=by
    change (1/2:ℝ)≤ dist (r⁻¹ • x) 0
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    change (1/2:ℝ)≤ r⁻¹*‖x‖
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hr).mpr
    linarith
  exact hx (zkE.zero_of_le_dist hd)
lemma ZQ3:
    ∃ C:ℝ,0≤ C∧ ∀ r:ℝ,0 < r→
      WE.WB (ball (0:Base) r) r 2 C (zpp r):=by
  have hb_ex: ∀ j:ℕ,∃ C:ℝ,0≤ C∧ ∀ x:Base,
      ‖iteratedFDeriv ℝ j zkE x‖ ≤ C:=fun j=>by
    have hcont:Continuous (fun x=>‖iteratedFDeriv ℝ j zkE x‖):=
      (zkE.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨M,hM⟩:=zkE.hasCompactSupport.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0,le_max_right _ _,fun x=> ?_⟩
    by_cases hx:x∈ tsupport zkE
    · have hm:=hM x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hm
      exact hm.trans (le_max_left _ _)
    · have hzero:iteratedFDeriv ℝ j zkE x=0:=by
        have he:=(notMem_tsupport_iff_eventuallyEq.mp hx).iteratedFDeriv ℝ j
        exact he.eq_of_nhds.trans (by simp [iteratedFDeriv_zero])
      rw [hzero,norm_zero]; exact le_max_right _ _
  choose Cj hCj hbj using hb_ex
  have ⟨C,hC,hb⟩: ∃ C:ℝ,0≤ C∧ ∀ j≤ 2,∀ x:Base,
      ‖iteratedFDeriv ℝ j zkE x‖ ≤ C:=
    ⟨∑ j∈ Finset.range 3,Cj j,Finset.sum_nonneg (fun j _=>hCj j),fun j hj x=>
      (hbj j x).trans (Finset.single_le_sum (fun k _=>hCj k) (Finset.mem_range.mpr (by omega)))⟩
  refine ⟨C,hC,?_⟩
  intro r hr j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
  change r^j*‖iteratedFDeriv ℝ j (fun y:Base=>zkE (r⁻¹ • y)) x‖ ≤ C
  have hjc:ContDiff ℝ j (zkE:Base→ ℝ):=zkE.contDiff
  rw [congrFun (iteratedFDeriv_comp_const_smul r⁻¹ hjc) x,norm_smul]
  simp only [Real.norm_eq_abs,abs_pow,abs_inv,abs_of_pos hr,inv_pow]
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero j (ne_of_gt hr)),one_mul]
  exact hb j hj _
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZtW: ∃ C:ℝ,0≤ C∧
    ∀ (R:Base→ PT 3),ContDiff ℝ ∞ R→ R 0=0→
      fderiv ℝ R 0=0→ ∀ r M:ℝ,0 < r→ r≤ 1→ 0≤ M→
      (∀ x∈ closedBall (0:Base) r,‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M)→
      ∀ j≤ 2,∀ x:Base,
        ‖iteratedFDeriv ℝ j (fun y=>zpp r y • R y) x‖ ≤ C*M:=by
  obtain ⟨C,hC,hcut⟩:=ZQ3
  refine ⟨4*C,by positivity,?_⟩
  intro R hR h0 hD0 r M hr hr1 hM hb j hj x
  let Q:Base→ PT 3:=fun y=>zpp r y • R y
  have hQ:ContDiff ℝ ∞ Q:=(zOS r).smul hR
  have hsupp:tsupport Q ⊆ closedBall (0:Base) (r/2):=
    (tsupport_smul_subset_left _ _).trans (zOT hr)
  by_cases hx:x∈ ball (0:Base) r
  · have hRbound:=Zzf hR h0 hD0 hr hM hb
    have hprod:=(hcut r hr).smul_real isOpen_ball.uniqueDiffOn hr.le hC
      (mul_nonneg hM (sq_nonneg r)) (zOS r).contDiffOn
      hR.contDiffOn hRbound
    have h:=hprod j hj x hx
    rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx] at h
    have hpow:r^2≤ r^j:=pow_le_pow_of_le_one hr.le hr1 hj
    apply (mul_le_mul_iff_right₀ (pow_pos hr j)).mp
    calc
      _≤ (2:ℝ)^2*C*(M*r^2):=h
      _=(4*C*M)*r^2:=by ring
      _≤ (4*C*M)*r^j:=mul_le_mul_of_nonneg_left hpow (by positivity)
      _=_:=by ring
  · have hnot:x ∉ tsupport Q:=by
      intro hm
      have hsmall:=hsupp hm
      apply hx
      rw [mem_ball,dist_zero_right]
      have hnorm:‖x‖ ≤ r/2:=by simpa only [mem_closedBall,dist_zero_right] using hsmall
      linarith
    have he:=((notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedFDeriv ℝ j).eq_of_nhds
    change ‖iteratedFDeriv ℝ j Q x‖ ≤ _
    rw [he]
    simpa only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero] using mul_nonneg (by positivity:0≤ 4*C) hM
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zvg (B:Base→L[ℝ] Base→L[ℝ] PT 3) (x:Base):
    PT 3:=(1/2:ℝ) • B x x
lemma ZTu (B:Base→L[ℝ] Base→L[ℝ] PT 3):
    ContDiff ℝ ∞ (zvg B):=
  (B.contDiff.clm_apply contDiff_id).const_smul _
lemma ZTt (B:Base→L[ℝ] Base→L[ℝ] PT 3)
    (hB: ∀ v w,B v w=B w v) (x:Base):
    HasFDerivAt (zvg B) (B x) x:=by
  have hd:=(B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).const_smul (1/2:ℝ)
  change HasFDerivAt (zvg B) _ x at hd
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change (1/2:ℝ) • (B x v + B v x)=B x v
  rw [hB v x]
  module
public def zgc (f:Base→ PT 3) (x:Base):PT 3:=
  f 0+fderiv ℝ f 0 x+zvg (fderiv ℝ (fderiv ℝ f) 0) x
lemma zPo (f:Base→ PT 3):
    ContDiff ℝ ∞ (zgc f):=
  (contDiff_const.add (fderiv ℝ f 0).contDiff).add (ZTu _)
lemma zBK {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (x:Base):
    fderiv ℝ (zgc f) x=fderiv ℝ f 0+fderiv ℝ (fderiv ℝ f) 0 x:=by
  have hB: ∀ v w,fderiv ℝ (fderiv ℝ f) 0 v w=fderiv ℝ (fderiv ℝ f) 0 w v:=
    fun v w=>hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤ ⊤)) v w
  have hd:=((fderiv ℝ f 0).hasFDerivAt.const_add (f 0)).add
    (ZTt _ hB x)
  exact hd.fderiv
lemma ZTy {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (x:Base):
    fderiv ℝ (fderiv ℝ (zgc f)) x=fderiv ℝ (fderiv ℝ f) 0:=by
  have he:fderiv ℝ (zgc f)=
      fun y=>fderiv ℝ f 0+fderiv ℝ (fderiv ℝ f) 0 y:=funext (zBK hf)
  rw [he]
  exact ((fderiv ℝ (fderiv ℝ f) 0).hasFDerivAt.const_add (fderiv ℝ f 0)).fderiv
lemma ZTx {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f):
    (f-zgc f) 0=0∧fderiv ℝ (f-zgc f) 0=0∧
      fderiv ℝ (fderiv ℝ (f-zgc f)) 0=0:=by
  have hT:=zPo f
  have hfirst:fderiv ℝ (f-zgc f)=
      fderiv ℝ f-fderiv ℝ (zgc f):=by
    funext x
    exact fderiv_sub (hf.differentiable (by simp) x) (hT.differentiable (by simp) x)
  refine ⟨?_,?_,?_⟩
  · simp [zgc,zvg]
  · rw [hfirst]
    simp [zBK hf]
  · rw [hfirst,fderiv_sub
      ((hf.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) 0)
      ((hT.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) 0),
      ZTy hf,sub_self]
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance XjT:NormedAddCommGroup (Base→L[ℝ] PT 3):=inferInstance
local instance XjU:NormedSpace ℝ (Base→L[ℝ] PT 3):=inferInstance
local instance:NormedAddCommGroup (Base→L[ℝ] Base→L[ℝ] PT 3):=inferInstance
local instance:NormedSpace ℝ (Base→L[ℝ] Base→L[ℝ] PT 3):=inferInstance
lemma Zwx {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) {ε ρ:ℝ} (hε:0 < ε) (hρ:0 < ρ):
    ∃ g:Base→ PT 3,ContDiff ℝ ∞ g∧
      g=ᶠ[𝓝 (0:Base)] zgc f∧
      (∀ x,ρ≤ ‖x‖ → g x=f x)∧
      tsupport (g-f) ⊆ closedBall (0:Base) (ρ/2)∧
      ∀ j≤ 2,∀ x,‖iteratedFDeriv ℝ j (g-f) x‖ ≤ ε:=by
  obtain ⟨C,hC,hbound⟩:=ZtW
  let R:=f-zgc f
  have hR:ContDiff ℝ ∞ R:=hf.sub (zPo f)
  obtain ⟨h0,hD0,hD20⟩:=ZTx hf
  let M:=ε/(C+1)
  have hM:0 < M:=by dsimp [M]; positivity
  have hCM:C*M≤ ε:=by
    dsimp [M]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hc:ContinuousAt (fderiv ℝ (fderiv ℝ R)) 0:=
    ((hR.fderiv_right (m:= ∞) (by simp)).continuous_fderiv (by simp)).continuousAt
  have hevent: ∀ᶠ x in 𝓝 (0:Base),‖fderiv ℝ (fderiv ℝ R) x‖ < M:=by
    change fderiv ℝ (fderiv ℝ R) 0=0 at hD20
    have hn:‖fderiv ℝ (fderiv ℝ R) 0‖ < M:=by simpa only [hD20,norm_zero] using hM
    exact hc.norm.eventually (isOpen_Iio.mem_nhds hn)
  obtain ⟨η,hη,hηbound⟩:=Metric.eventually_nhds_iff.mp hevent
  let r:=min ρ (min 1 (η/2))
  have hr:0 < r:=lt_min hρ (lt_min zero_lt_one (half_pos hη))
  have hrρ:r≤ ρ:=min_le_left _ _
  have hr1:r≤ 1:=(min_le_right _ _).trans (min_le_left _ _)
  have hrη:r < η:=by
    have h:=(min_le_right ρ (min 1 (η/2))).trans (min_le_right 1 (η/2))
    linarith
  have hsecond: ∀ x∈ closedBall (0:Base) r,‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M:=by
    intro x hx
    exact (hηbound ((mem_closedBall.mp hx).trans_lt hrη)).le
  let Q:Base→ PT 3:=fun x=>zpp r x • R x
  have hQ:ContDiff ℝ ∞ Q:=(zOS r).smul hR
  have hqbound:=hbound R hR h0 hD0 r M hr hr1 hM.le hsecond
  let g:=f-Q
  refine ⟨g,hf.sub hQ,?_,?_,?_,?_⟩
  · filter_upwards [ZQ2 r] with x hx
    change f x-zpp r x • (f x-zgc f x)=zgc f x
    rw [hx]
    change f x-(1:ℝ) • (f x-zgc f x)=zgc f x
    rw [one_smul]
    abel
  · intro x hx
    have hnot:x ∉ tsupport (zpp r):=by
      intro hs
      have hm:=zOT hr hs
      have hl:‖x‖ ≤ r/2:=by simpa only [mem_closedBall,dist_zero_right] using hm
      linarith
    change f x-zpp r x • R x=f x
    rw [image_eq_zero_of_notMem_tsupport hnot,zero_smul,sub_zero]
  · have he:g-f= -Q:=by
      funext y
      change (f y-Q y)-f y= -Q y
      abel
    rw [he,tsupport_neg]
    exact ((tsupport_smul_subset_left _ _).trans (zOT hr)).trans
      (closedBall_subset_closedBall (div_le_div_of_nonneg_right hrρ (by norm_num)))
  · intro j hj x
    have he:g-f= -Q:=by
      funext y
      change (f y-Q y)-f y= -Q y
      abel
    rw [he,iteratedFDeriv_neg_apply,norm_neg]
    exact (hqbound j hj x).trans hCM
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
lemma ZTO {f g:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (x:Base):
    fderiv ℝ (fderiv ℝ (g-f)) x=
      fderiv ℝ (fderiv ℝ g) x-fderiv ℝ (fderiv ℝ f) x:=by
  have he:fderiv ℝ (g-f)=fderiv ℝ g-fderiv ℝ f:=by
    funext y
    exact fderiv_sub (hg.differentiable (by simp) y) (hf.differentiable (by simp) y)
  rw [he]
  exact fderiv_sub ((hg.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) x)
    ((hf.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) x)
lemma ZTD {f g:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) {ε:ℝ}
    (hbound: ∀ j≤ 2,∀ x,‖iteratedFDeriv ℝ j (g-f) x‖ ≤ ε) (x:Base):
    ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε∧
      ‖fderiv ℝ (fderiv ℝ g) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ ε:=by
  constructor
  · have h:=hbound 1 (by decide) x
    rwa [norm_iteratedFDeriv_one,fderiv_sub (hg.differentiable (by simp) x)
      (hf.differentiable (by simp) x)] at h
  · have h:=hbound 2 (by decide) x
    rwa [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,
      ZTO hf hg] at h
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance:ContinuousSMul ℝ (Base × ℝ):=Prod.continuousSMul
lemma ZaB (L:(Base × ℝ) ≃L[ℝ] PT 3)
    {g:Base × ℝ→ PT 3} {S:Set (Base × ℝ)}
    (hg: ∀ x∈ S,DifferentiableAt ℝ g x) (hS:Convex ℝ S)
    {c:ℝ} (_hc:0≤ c) (hsmall:‖L.symm.toContinuousLinearMap‖*c < 1)
    (hbound: ∀ x∈ S,‖fderiv ℝ g x-L.toContinuousLinearMap‖ ≤ c):
    S.InjOn g:=by
  intro x hx y hy heq
  have hd: ∀ z∈ S,DifferentiableAt ℝ (fun z=>g z-L z) z:=
    fun z hz=>(hg z hz).sub L.differentiableAt
  have hb: ∀ z∈ S,‖fderiv ℝ (fun z=>g z-L z) z‖ ≤ c:=by
    intro z hz
    rw [fderiv_fun_sub (hg z hz) L.differentiableAt,L.fderiv]
    exact hbound z hz
  have herr:=hS.norm_image_sub_le_of_norm_fderiv_le hd hb hx hy
  have hL:‖L (y-x)‖ ≤ c*‖y-x‖ :=by
    have he:(g y-L y)-(g x-L x)= -L (y-x):=by
      rw [← heq,map_sub]
      abel
    rw [he,norm_neg] at herr
    exact herr
  have hback:‖y-x‖ ≤ ‖L.symm.toContinuousLinearMap‖*‖L (y-x)‖ :=by
    simpa only [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply] using
      L.symm.toContinuousLinearMap.le_opNorm (L (y-x))
  have hn:‖y-x‖ =0:=by
    have hh:=hback.trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
    nlinarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
lemma zZO
    {f:Base × ℝ→ PT 3} (hf:ContDiff ℝ ∞ f) (z:Base × ℝ)
    (hreg:Function.Bijective (fderiv ℝ f z)):
    ∃ r ε:ℝ,0 < r∧0 < ε∧
      ∀ S:Set (Base × ℝ),Convex ℝ S→ S ⊆ Metric.ball z r→
      ∀ g:Base × ℝ→ PT 3,ContDiff ℝ ∞ g→
        (∀ x∈ S,‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε)→ S.InjOn g:=by
  let L:=ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hreg.1) (LinearMap.range_eq_top.mpr hreg.2)
  let c:=(2*(‖L.symm.toContinuousLinearMap‖+1))⁻¹
  have hc:0 < c:=by dsimp [c]; positivity
  have hsmall:‖L.symm.toContinuousLinearMap‖*c < 1:=by
    dsimp [c]
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [norm_nonneg L.symm.toContinuousLinearMap]
  have hcont:ContinuousAt (fderiv ℝ f) z:=(hf.continuous_fderiv (by simp)).continuousAt
  have hevent: ∀ᶠ x in 𝓝 z,‖fderiv ℝ f x-fderiv ℝ f z‖ < c/2:=by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hcont.eventually (Metric.ball_mem_nhds _ (half_pos hc))
  obtain ⟨r,hr,hclose⟩:=Metric.eventually_nhds_iff.mp hevent
  refine ⟨r,c/2,hr,half_pos hc,?_⟩
  intro S hS hsub g hg hnear
  apply ZaB L
    (fun x _=>hg.differentiable (by simp) x) hS hc.le hsmall
  intro x hx
  have hx':dist x z < r:=hsub hx
  change ‖fderiv ℝ g x-fderiv ℝ f z‖ ≤ c
  calc
    _≤ ‖fderiv ℝ g x-fderiv ℝ f x‖+‖fderiv ℝ f x-fderiv ℝ f z‖ :=norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤ c/2+c/2:=add_le_add (hnear x hx) (hclose hx').le
    _=c:=by ring
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZTf (f g:Base→ PT 3)
    (b:Bool) (z w:Base × ℝ):
    (zs1 g b z-zs1 f b z) w=
      w.2 • ((fderiv ℝ g z.1-fderiv ℝ f z.1) (zdp b)) +
      (fderiv ℝ (fderiv ℝ g) z.1-fderiv ℝ (fderiv ℝ f) z.1) w.1 (zbb b z.2):=by
  change (fderiv ℝ g z.1 (w.2 • zdp b) +
    fderiv ℝ (fderiv ℝ g) z.1 w.1 (zbb b z.2)) -
      (fderiv ℝ f z.1 (w.2 • zdp b) +
        fderiv ℝ (fderiv ℝ f) z.1 w.1 (zbb b z.2))=_
  simp only [sub_apply,smul_sub,map_smul]
  abel
lemma ZFX
    (A:Base→L[ℝ] PT 3)
    (B:Base→L[ℝ] Base→L[ℝ] PT 3) (u v:Base)
    (L:Base × ℝ→L[ℝ] PT 3)
    (hL: ∀ w:Base × ℝ,L w=w.2 • A v+B w.1 u):
    ‖L‖ ≤ ‖A‖*‖v‖+‖B‖*‖u‖ :=by
  apply L.opNorm_le_bound (by positivity)
  intro w
  rw [hL]
  have hb:‖B w.1 u‖ ≤ ‖B‖*‖w.1‖*‖u‖ :=by
    calc
      _≤ ‖B w.1‖*‖u‖ :=(B w.1).le_opNorm _
      _≤ (‖B‖*‖w.1‖)*‖u‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
  calc
    _≤ ‖w.2 • A v‖+‖B w.1 u‖ :=norm_add_le _ _
    _≤ ‖w.2‖*(‖A‖*‖v‖)+‖B‖*‖w.1‖*‖u‖ :=by
      rw [norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)) hb
    _≤ ‖w‖*(‖A‖*‖v‖)+‖B‖*‖w‖*‖u‖ :=by
      gcongr
      · exact norm_snd_le w
      · exact norm_fst_le w
    _=_:=by ring
lemma ZFW {f g:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (b:Bool) (z:Base × ℝ):
    ‖fderiv ℝ (zbn g b) z-fderiv ℝ (zbn f b) z‖ ≤
      ‖fderiv ℝ g z.1-fderiv ℝ f z.1‖*‖zdp b‖ +
      ‖fderiv ℝ (fderiv ℝ g) z.1-fderiv ℝ (fderiv ℝ f) z.1‖*‖zbb b z.2‖ :=by
  have hdg:=(zqX hg b z).fderiv
  have hdf:=(zqX hf b z).fderiv
  rw [hdg,hdf]
  exact ZFX _ _ _ _ _
    (ZTf f g b z)
lemma ZTT (b:Bool) (t:ℝ):‖zbb b t‖ ≤ |t|+1:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  cases b <;> fin_cases i <;> simp [zbb]
lemma ZTS (b:Bool):‖zdp b‖ =1:=by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    cases b <;> fin_cases i <;> simp [zdp]
  · cases b
    · simpa [zdp] using
        (norm_le_pi_norm (zdp false) (1:Fin 2))
    · simpa [zdp] using
        (norm_le_pi_norm (zdp true) (0:Fin 2))
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zte {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (b:Bool) (z:Base × ℝ)
    (hzero:zbn f b z=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn f b) z)):
    ∃ r δ:ℝ,0 < r∧0 < δ∧
      ∀ g:Base→ PT 3,ContDiff ℝ ∞ g→
        fderiv ℝ g z.1=fderiv ℝ f z.1→
        (∀ x∈ Metric.ball z.1 r,
          ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ δ∧
          ‖fderiv ℝ (fderiv ℝ g) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ δ)→
        ∀ w∈ Metric.ball z r,zbn g b w=0↔w=z:=by
  obtain ⟨r₀,ε,hr₀,hε,hstable⟩:=
    zZO (zPj hf b) z hreg
  let r:=min r₀ 1
  let δ:=ε/(|z.2|+3)
  have hr:0 < r:=lt_min hr₀ zero_lt_one
  have hδ:0 < δ:=by dsimp [δ]; positivity
  refine ⟨r,δ,hr,hδ,?_⟩
  intro g hg hfix hnear
  have hzeroG:zbn g b z=0:=by
    simpa only [zbn,hfix] using hzero
  have hclose: ∀ w∈ Metric.ball z r,
      ‖fderiv ℝ (zbn g b) w-fderiv ℝ (zbn f b) w‖ ≤ ε:=by
    intro w hw
    have hw':‖w-z‖ < r:=by simpa only [Metric.mem_ball,dist_eq_norm] using hw
    have hwbase:w.1∈ Metric.ball z.1 r:=by
      rw [Metric.mem_ball,dist_eq_norm]
      exact (norm_fst_le (w-z)).trans_lt hw'
    have hθ: |w.2| ≤ |z.2|+1:=by
      have hd: |w.2-z.2| ≤ 1:=by
        have hh:=(norm_snd_le (w-z)).trans hw'.le
        change |w.2-z.2| ≤ r at hh
        exact hh.trans (min_le_right _ _)
      calc
        _≤ |w.2-z.2|+|z.2| :=by simpa using abs_add_le (w.2-z.2) z.2
        _≤ |z.2|+1:=by linarith
    obtain ⟨h₁,h₂⟩:=hnear w.1 hwbase
    calc
      _≤ ‖fderiv ℝ g w.1-fderiv ℝ f w.1‖*‖zdp b‖ +
          ‖fderiv ℝ (fderiv ℝ g) w.1-fderiv ℝ (fderiv ℝ f) w.1‖*‖zbb b w.2‖ :=
        ZFW hf hg b w
      _≤ δ*1+δ*(|z.2|+2):=by
        rw [ZTS]
        gcongr
        exact (ZTT b w.2).trans (by linarith)
      _=ε:=by dsimp [δ]; field_simp; ring
  have hinj:(Metric.ball z r).InjOn (zbn g b):=by
    exact hstable _ (convex_ball z r) (Metric.ball_subset_ball (min_le_left _ _))
      _ (zPj hg b) hclose
  intro w hw
  constructor
  · intro h
    exact hinj hw (Metric.mem_ball_self hr) (h.trans hzeroG.symm)
  · rintro rfl
    exact hzeroG
end FS
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZTU (b:Bool) (s t:ℝ):
    zbb b s-zbb b t=(s-t) • zdp b:=by
  cases b <;> ext i <;> fin_cases i <;> simp [zbb,zdp]
lemma Zwi (L:Base→L[ℝ] PT 3)
    (b:Bool) (hL: ¬ Function.Injective L) (hv:L (zdp b)≠ 0):
    ∃ t:ℝ,L (zbb b t)=0:=by
  change ¬ (∀ u v:Base,L u=L v→ u=v) at hL
  push Not at hL
  obtain ⟨u,v,he,hne⟩:=hL
  have hn:u-v≠ 0:=sub_ne_zero.mpr hne
  have hz:L (u-v)=0:=by rw [map_sub,he,sub_self]
  let w:=u-v
  have hw:w≠ 0:=hn
  change L w=0 at hz
  cases b
  · have h0:w 0≠ 0:=by
      intro h0
      have hew:w=w 1 • zdp false:=by
        ext i
        fin_cases i <;> simp [zdp,h0]
      rw [hew,map_smul] at hz
      have h1:=(smul_eq_zero.mp hz).resolve_right hv
      apply hw
      ext i
      fin_cases i <;> simp [h0,h1]
    refine ⟨w 1/w 0,?_⟩
    have hew:w=w 0 • zbb false (w 1/w 0):=by
      ext i
      fin_cases i
      · simp [zbb]
      · change w 1=w 0*(w 1/w 0)
        field_simp
    rw [hew,map_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left h0
  · have h1:w 1≠ 0:=by
      intro h1
      have hew:w=w 0 • zdp true:=by
        ext i
        fin_cases i <;> simp [zdp,h1]
      rw [hew,map_smul] at hz
      have h0:=(smul_eq_zero.mp hz).resolve_right hv
      apply hw
      ext i
      fin_cases i <;> simp [h0,h1]
    refine ⟨w 0/w 1,?_⟩
    have hew:w=w 1 • zbb true (w 0/w 1):=by
      ext i
      fin_cases i
      · change w 0=w 1*(w 0/w 1)
        field_simp
      · simp [zbb]
    rw [hew,map_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left h1
lemma ZwB (L:Base→L[ℝ] PT 3)
    (b:Bool) (t₀ η:ℝ) (hL: ¬ Function.Injective L)
    (hv:L (zdp b)≠ 0)
    (hsmall:‖L (zbb b t₀)‖ < η*‖L (zdp b)‖):
    ∃ t:ℝ,|t-t₀| < η∧L (zbb b t)=0:=by
  obtain ⟨t,ht⟩:=Zwi L b hL hv
  refine ⟨t,?_,ht⟩
  have he:L (zbb b t₀)=(t₀-t) • L (zdp b):=by
    calc
      _=L (zbb b t₀)-L (zbb b t):=by rw [ht,sub_zero]
      _=L (zbb b t₀-zbb b t):=(map_sub L _ _).symm
      _=_:=by rw [ZTU,map_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_sub_comm] at hsmall
  exact (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp hsmall
lemma ZCO (L:Base→L[ℝ] PT 3)
    (b:Bool) (t₀:ℝ) (hzero:L (zbb b t₀)=0)
    (hv:L (zdp b)≠ 0) {η:ℝ} (hη:0 < η):
    ∃ δ:ℝ,0 < δ∧ ∀ H:Base→L[ℝ] PT 3,
      ‖H-L‖ < δ→ ¬ Function.Injective H→
      ∃ t:ℝ,|t-t₀| < η∧H (zbb b t)=0:=by
  let U:={H:Base→L[ℝ] PT 3 |
    ‖H (zbb b t₀)‖ < η*‖H (zdp b)‖}
  have hU:IsOpen U:=isOpen_lt
    (ContinuousLinearMap.apply ℝ (PT 3) (zbb b t₀)).continuous.norm
    (continuous_const.mul
      (ContinuousLinearMap.apply ℝ (PT 3) (zdp b)).continuous.norm)
  have hL:L∈ U:=by
    change ‖L (zbb b t₀)‖ < η*‖L (zdp b)‖
    rw [hzero,norm_zero]
    exact mul_pos hη (norm_pos_iff.mpr hv)
  obtain ⟨δ,hδ,hδU⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hL)
  refine ⟨δ,hδ,?_⟩
  intro H hnear hH
  have hHU:H∈ U:=hδU (by simpa only [mem_ball,dist_eq_norm] using hnear)
  have hHv:H (zdp b)≠ 0:=by
    intro hn
    change ‖H (zbb b t₀)‖ < η*‖H (zdp b)‖ at hHU
    rw [hn,norm_zero,mul_zero] at hHU
    exact (not_lt_of_ge (norm_nonneg _)) hHU
  exact ZwB H b t₀ η hH hHv hHU
lemma zU7 {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (b:Bool) (z:Base × ℝ)
    (hreg:Function.Injective (fderiv ℝ (zbn f b) z)):
    fderiv ℝ f z.1 (zdp b)≠ 0:=by
  intro hn
  rw [(zqX hf b z).fderiv] at hreg
  have hval:zs1 f b z ((0:Base),1)=0:=by
    change fderiv ℝ f z.1 ((1:ℝ) • zdp b)+
      fderiv ℝ (fderiv ℝ f) z.1 0 (zbb b z.2)=0
    simp [hn]
  have he:=hreg (hval.trans (map_zero _).symm)
  have hh:=congrArg Prod.snd he
  exact one_ne_zero hh
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZMV {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (b:Bool) (t₀:ℝ)
    (hzero:zbn f b (0,t₀)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn f b) (0,t₀)))
    {ρ:ℝ} (hρ:0 < ρ):
    ∃ (r:ℝ) (g:Base→ PT 3),0 < r∧r≤ ρ∧
      ContDiff ℝ ∞ g∧g=ᶠ[𝓝 (0:Base)] zgc f∧
      (∀ x,r≤ ‖x‖ → g x=f x)∧
      tsupport (g-f) ⊆ closedBall (0:Base) (r/2)∧
      ∀ x∈ ball (0:Base) r,(¬ Function.Injective (fderiv ℝ g x)↔x=0):=by
  obtain ⟨r₀,δ₀,hr₀,hδ₀,hstable⟩:=Zte hf b (0,t₀) hzero hreg
  have hv:=zU7 hf b (0,t₀) hreg.1
  obtain ⟨δ₁,hδ₁,hcapture⟩:=ZCO (fderiv ℝ f 0) b t₀ hzero hv (half_pos hr₀)
  have hc:ContinuousAt (fderiv ℝ f) 0:=(hf.continuous_fderiv (by simp)).continuousAt
  have hevent: ∀ᶠ x in 𝓝 (0:Base),‖fderiv ℝ f x-fderiv ℝ f 0‖ < δ₁/2:=by
    simpa only [mem_ball,dist_eq_norm] using hc.eventually (ball_mem_nhds _ (half_pos hδ₁))
  obtain ⟨η,hη,hnear⟩:=Metric.eventually_nhds_iff.mp hevent
  let r:=min ρ (min η (r₀/2))
  have hr:0 < r:=lt_min hρ (lt_min hη (half_pos hr₀))
  have hrη:r≤ η:=(min_le_right _ _).trans (min_le_left _ _)
  have hrr₀:r≤ r₀/2:=(min_le_right _ _).trans (min_le_right _ _)
  let ε:=min δ₀ (δ₁/4)
  have hε:0 < ε:=lt_min hδ₀ (by positivity)
  obtain ⟨g,hg,hgerm,houtside,hsupport,hC2⟩:=Zwx hf hε hr
  have hfix:fderiv ℝ g 0=fderiv ℝ f 0:=by
    rw [hgerm.fderiv_eq,zBK hf]
    simp
  have hest:=ZTD hf hg hC2
  have hnear': ∀ x∈ ball (0:Base) r₀,
      ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ δ₀∧
      ‖fderiv ℝ (fderiv ℝ g) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ δ₀:=by
    intro x _
    exact ⟨(hest x).1.trans (min_le_left _ _),(hest x).2.trans (min_le_left _ _)⟩
  have hisolated:=hstable g hg hfix hnear'
  refine ⟨r,g,hr,min_le_left _ _,hg,hgerm,houtside,hsupport,?_⟩
  intro x hx
  constructor
  · intro hbad
    have hxη:dist x 0 < η:=(mem_ball.mp hx).trans_le hrη
    have hclose:‖fderiv ℝ g x-fderiv ℝ f 0‖ < δ₁:=by
      calc
        _≤ ‖fderiv ℝ g x-fderiv ℝ f x‖+‖fderiv ℝ f x-fderiv ℝ f 0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε+δ₁/2:=add_lt_add_of_le_of_lt (hest x).1 (hnear hxη)
        _ < δ₁:=by have he:=min_le_right δ₀ (δ₁/4); dsimp [ε]; linarith
    obtain ⟨t,ht,hker⟩:=hcapture (fderiv ℝ g x) hclose hbad
    have hball:(x,t)∈ ball ((0:Base),t₀) r₀:=by
      rw [mem_ball,dist_eq_norm,Prod.norm_def]
      apply max_lt
      · have hn:‖x‖ < r₀/2:=by simpa only [dist_zero_right] using (mem_ball.mp hx).trans_le hrr₀
        simp only [Prod.fst_sub,sub_zero]
        linarith
      · change |t-t₀| < r₀
        linarith
    exact congrArg Prod.fst ((hisolated (x,t) hball).mp hker)
  · rintro rfl hI
    have hz:fderiv ℝ g 0 (zbb b t₀)=fderiv ℝ g 0 0:=by
      rw [hfix,map_zero]
      exact hzero
    exact zq2 b t₀ (hI hz)
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zib (f:Base→ PT 3) (a:Base):Base→ PT 3:=
  fun x=>f (x+a)
public def zci (f:Base→ PT 3) (a:Base) (x:Base):PT 3:=
  zgc (zib f a) (x-a)
lemma Zg2 (f:Base→ PT 3) (a:Base)
    (b:Bool) (z:Base × ℝ):
    zbn (zib f a) b z=zbn f b (z+(a,0)):=by
  unfold zbn zib
  rw [fderiv_comp_add_right]
  simp only [Prod.fst_add,Prod.snd_add,add_zero]
lemma ZTi (f:Base→ PT 3) (a:Base)
    (b:Bool) (z:Base × ℝ):
    fderiv ℝ (zbn (zib f a) b) z=
      fderiv ℝ (zbn f b) (z+(a,0)):=by
  have he:zbn (zib f a) b=
      fun w=>zbn f b (w+(a,0)):=funext (Zg2 f a b)
  rw [he,fderiv_comp_add_right]
lemma zRU {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (b:Bool) (a:Base) (t₀:ℝ)
    (hzero:zbn f b (a,t₀)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn f b) (a,t₀)))
    {ρ:ℝ} (hρ:0 < ρ):
    ∃ (r:ℝ) (g:Base→ PT 3),0 < r∧r≤ ρ∧
      ContDiff ℝ ∞ g∧g=ᶠ[𝓝 a] zci f a∧
      (∀ x,r≤ ‖x-a‖ → g x=f x)∧
      tsupport (g-f) ⊆ closedBall a (r/2)∧
      ∀ x∈ ball a r,(¬ Function.Injective (fderiv ℝ g x)↔x=a):=by
  have htrans:ContDiff ℝ ∞ (zib f a):=hf.comp (contDiff_id.add contDiff_const)
  have hzero':zbn (zib f a) b (0,t₀)=0:=by
    simpa only [Zg2,Prod.mk_add_mk,zero_add,add_zero] using hzero
  have hreg':Function.Bijective (fderiv ℝ (zbn (zib f a) b) (0,t₀)):=by
    simpa only [ZTi,Prod.mk_add_mk,zero_add,add_zero] using hreg
  obtain ⟨r,g,hr,hrρ,hg,he,hout,hsupp,hlocal⟩:=
    ZMV htrans b t₀ hzero' hreg' hρ
  refine ⟨r,(fun x=>g (x-a)),hr,hrρ,hg.comp (contDiff_id.sub contDiff_const),?_,?_,?_,?_⟩
  · have ht:Tendsto (fun x:Base=>x-a) (𝓝 a) (𝓝 0):=by
        have hc:Continuous (fun x:Base=>x-a):=by fun_prop
        simpa only [sub_self] using hc.tendsto a
    exact he.comp_tendsto ht
  · intro x hx
    have h:=hout (x-a) hx
    simpa only [zib,sub_add_cancel] using h
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hnot:x-a ∉ tsupport (g-zib f a):=by
      intro hm
      apply hn
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hsupp hm
    have hz:=image_eq_zero_of_notMem_tsupport hnot
    change g (x-a)-zib f a (x-a)=0 at hz
    have hx':g (x-a)-f x≠ 0:=hx
    exact hx' (by simpa only [zib,sub_add_cancel] using hz)
  · intro x hx
    rw [fderiv_comp_sub]
    have h:=hlocal (x-a) (by simpa only [mem_ball,dist_eq_norm,sub_zero] using hx)
    exact h.trans sub_eq_zero
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zc3 (f:M→ PT 3) (χ:M→ ℝ)
    (a:PT 3):M→ PT 3:=fun p=>f p + χ p • a
omit [IsManifold pM ∞ M] in
lemma zPr {f:M→ PT 3} {χ:M→ ℝ}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ) (a:PT 3):
    ContMDiff pM 𝓘(ℝ,PT 3) ∞ (zc3 f χ a):=
  hf.add (hχ.smul contMDiff_const)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zcX (f:M→ PT 3) (x y:M):
    (TangentSpace pM x × TangentSpace pM y)→L[ℝ] PT 3:=
  (mfderiv pM 𝓘(ℝ,PT 3) f x).comp (ContinuousLinearMap.fst ℝ _ _) -
    (mfderiv pM 𝓘(ℝ,PT 3) f y).comp (ContinuousLinearMap.snd ℝ _ _)
lemma zR6 (p:M) {x:M} (hx:x∈ (chart p).source)
    {f:M→ PT 3} {F:Base→ PT 3}
    (hF:ContDiff ℝ ∞ F) (he:f=ᶠ[𝓝 x] F ∘ chart p):
    (mfderiv pM 𝓘(ℝ,PT 3) f x:
      TangentSpace pM x→L[ℝ] PT 3)=
      (fderiv ℝ F (chart p x)).comp (mfderiv pM 𝓘(ℝ,Base) (chart p) x):=by
  have hFc:ContMDiff 𝓘(ℝ,Base) 𝓘(ℝ,PT 3) ∞ F:=hF.contMDiff
  apply ContinuousLinearMap.ext
  intro v
  rw [he.mfderiv_eq,mfderiv_comp x (hFc.mdifferentiable (by simp)).mdifferentiableAt
    ((zjK p).mdifferentiableAt hx),mfderiv_eq_fderiv]
  rfl
lemma zq1 (p q:M) {x y:M}
    (hx:x∈ (chart p).source) (hy:y∈ (chart q).source)
    {f:M→ PT 3} {F G:Base→ PT 3}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    (heF:f=ᶠ[𝓝 x] F ∘ chart p) (heG:f=ᶠ[𝓝 y] G ∘ chart q):
    Function.Surjective (zcX f x y)↔
      Function.Surjective (fderiv ℝ (fun z:Base × Base=>F z.1-G z.2)
        (chart p x,chart q y)):=by
  let C₁:TangentSpace pM x→L[ℝ] Base:=mfderiv pM 𝓘(ℝ,Base) (chart p) x
  let C₂:TangentSpace pM y→L[ℝ] Base:=mfderiv pM 𝓘(ℝ,Base) (chart q) y
  let C:(TangentSpace pM x × TangentSpace pM y)→L[ℝ] (Base × Base):=C₁.prodMap C₂
  have hC:Function.Surjective C:=by
    rintro ⟨a,b⟩
    obtain ⟨v,hv⟩:=(zjK p).mfderiv_surjective hx a
    obtain ⟨w,hw⟩:=(zjK q).mfderiv_surjective hy b
    exact ⟨(v,w),Prod.ext hv hw⟩
  have hd:=(((hF.differentiable (by simp) (chart p x)).hasFDerivAt.comp
      (chart p x,chart q y) ((ContinuousLinearMap.fst ℝ Base Base).hasFDerivAt)).sub
    ((hG.differentiable (by simp) (chart q y)).hasFDerivAt.comp
      (chart p x,chart q y) ((ContinuousLinearMap.snd ℝ Base Base).hasFDerivAt))).fderiv
  change fderiv ℝ (fun z:Base × Base=>F z.1-G z.2) (chart p x,chart q y)=_ at hd
  have he:zcX f x y=
      (fderiv ℝ (fun z:Base × Base=>F z.1-G z.2) (chart p x,chart q y)).comp C:=by
    rw [hd]
    apply ContinuousLinearMap.ext
    intro v
    simp only [zcX,sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    rw [zR6 p hx hF heF,zR6 q hy hG heG]
    rfl
  rw [he]
  constructor
  · intro h z
    obtain ⟨v,hv⟩:=h z
    exact ⟨C v,hv⟩
  · exact fun h=>h.comp hC
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zmk {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) (p:M):
    ∃ (U:Set M) (F:Base→ PT 3),IsOpen U∧p∈ U∧
      U ⊆ (chart p).source∧ContDiff ℝ ∞ F∧EqOn f (F ∘ chart p) U:=by
  have hp:p∈ (chart p).source:=by simpa only [chart_source] using mem_chart_source Plane p
  have hlocal:ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target:=
    (hf.comp_contMDiffOn (zd1 p)).contDiffOn
  obtain ⟨W,hW,hpW,hWT,F,hF,hFF⟩:=zax.zfT
    (isCompact_singleton (x:=chart p p)) (chart p).open_target
    (singleton_subset_iff.mpr ((chart p).map_source hp)) hlocal
  let U:=(chart p).source ∩ (chart p) ⁻¹' W
  refine ⟨U,F,(chart p).isOpen_inter_preimage hW,⟨hp,hpW (mem_singleton _)⟩,
    inter_subset_left,hF,?_⟩
  intro x hx
  change f x=F (chart p x)
  rw [hFF hx.2]
  change f x=f ((chart p).symm (chart p x))
  rw [(chart p).left_inv hx.1]
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
public def zml (b:Bool) (x:Base):ℝ:=if b then x 1 else x 0
public def zpt (b:Bool) (t:ℝ) (x:Base):ℝ:=
  if b then x 0-t*x 1 else x 1-t*x 0
lemma zG6 (b:Bool) (t:ℝ) (x:Base):
    x=zpt b t x • zdp b +
      zml b x • zbb b t:=by
  cases b <;> ext i <;> fin_cases i <;>
    simp [zpt,zml,zdp,zbb] <;> ring
lemma ZCP (L:Base→L[ℝ] PT 3)
    (b:Bool) (t:ℝ) (hz:L (zbb b t)=0)
    (hv:L (zdp b)≠ 0) (x:Base):
    L x=0↔x=zml b x • zbb b t:=by
  constructor
  · intro hx
    have h:=congrArg L (zG6 b t x)
    simp only [hx,map_add,map_smul,hz,smul_zero,add_zero] at h
    have ht:zpt b t x=0:=
      (smul_eq_zero.mp h.symm).resolve_right hv
    simpa only [ht,zero_smul,zero_add] using zG6 b t x
  · intro hx
    rw [hx,map_smul,hz,smul_zero]
lemma Ztg {f:Base→ PT 3} (hf:ContDiff ℝ ∞ f)
    (b:Bool) (z:Base × ℝ) (hz:zbn f b z=0)
    (hreg:Function.Injective (fderiv ℝ (zbn f b) z)) (x:Base):
    fderiv ℝ f z.1 x=0↔x=zml b x • zbb b z.2:=
  ZCP _ b z.2 hz (zU7 hf b z hreg) x
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ztw (f:Base→ PT 3) (a:Base):
    ContDiff ℝ ∞ (zci f a):=
  (zPo _).comp (contDiff_id.sub contDiff_const)
lemma zyJ {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a x:Base):
    fderiv ℝ (zci f a) x=
      fderiv ℝ f a + fderiv ℝ (fderiv ℝ f) a (x-a):=by
  have htrans:ContDiff ℝ ∞ (zib f a):=hf.comp (contDiff_id.add contDiff_const)
  change fderiv ℝ (fun y=>zgc (zib f a) (y-a)) x=_
  rw [fderiv_comp_sub,zBK htrans]
  have hfirst:fderiv ℝ (zib f a)=fun y=>fderiv ℝ f (y+a):=by
    funext y
    exact fderiv_comp_add_right a
  rw [hfirst,fderiv_comp_add_right]
  simp only [zero_add]
end FS
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZTw {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (x y:Base):
    fderiv ℝ (zgc f) ((1/2:ℝ) • (x+y)) (x-y)=
      zgc f x-zgc f y:=by
  have hB: ∀ v w,fderiv ℝ (fderiv ℝ f) 0 v w=fderiv ℝ (fderiv ℝ f) 0 w v:=
    fun v w=>hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤ ⊤)) v w
  rw [zBK hf]
  simp only [zgc,zvg,add_apply,
    map_smul,map_add,map_sub,smul_apply]
  rw [hB y x]
  module
lemma zRS {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a x y:Base):
    fderiv ℝ (zci f a) ((1/2:ℝ) • (x+y)) (x-y)=
      zci f a x-zci f a y:=by
  have ht:ContDiff ℝ ∞ (zib f a):=hf.comp (contDiff_id.add contDiff_const)
  change fderiv ℝ (fun z=>zgc (zib f a) (z-a)) _ _=_
  rw [fderiv_comp_sub]
  have hm:(1/2:ℝ) • (x+y)-a=(1/2:ℝ) • ((x-a)+(y-a)):=by module
  have hd:x-y=(x-a)-(y-a):=by abel
  rw [hm,hd,ZTw ht]
  rfl
lemma ZmA {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a x y:Base) (hne:x≠ y)
    (heq:zci f a x=zci f a y):
    ¬ Function.Injective (fderiv ℝ (zci f a) ((1/2:ℝ) • (x+y))):=by
  intro hinj
  have hz:fderiv ℝ (zci f a) ((1/2:ℝ) • (x+y)) (x-y)=
      fderiv ℝ (zci f a) ((1/2:ℝ) • (x+y)) 0:=by
    rw [zRS hf,heq,sub_self,map_zero]
  exact hne (sub_eq_zero.mp (hinj hz))
lemma zRR {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a:Base) {r:ℝ}
    (hsing: ∀ z∈ ball a r,
      ¬ Function.Injective (fderiv ℝ (zci f a) z)→ z=a)
    {x y:Base} (hx:x∈ ball a r) (hy:y∈ ball a r) (hne:x≠ y)
    (heq:zci f a x=zci f a y):
    y=(2:ℝ) • a-x:=by
  have hm:(1/2:ℝ) • (x+y)∈ ball a r:=by
    have h:=(convex_ball a r) hx hy (by norm_num:0≤ (1/2:ℝ))
      (by norm_num:0≤ (1/2:ℝ)) (by norm_num:(1/2:ℝ)+(1/2)=1)
    simpa only [smul_add] using h
  have he:=hsing _ hm (ZmA hf a x y hne heq)
  have hsum:x+y=(2:ℝ) • a:=by
    have hh:=congrArg (fun v:Base=>(2:ℝ) • v) he
    simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using hh
  calc
    y=(x+y)-x:=by abel
    _=(2:ℝ) • a-x:=by rw [hsum]
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zID {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a:Base) (b:Bool) (t:ℝ)
    (hz:zbn f b (a,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn f b) (a,t))):
    ∃ r:ℝ,0 < r∧ ∀ x∈ ball a r,
      (¬ Function.Injective (fderiv ℝ (zci f a) x)↔x=a):=by
  obtain ⟨r,g,hr,_hr1,_hg,he,_hout,_hsupp,hiso⟩:=
    zRU hf b a t hz hreg zero_lt_one
  obtain ⟨s,hs,hsg⟩:=Metric.eventually_nhds_iff.mp he.eventuallyEq_nhds
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro x hx
  have hxr:x∈ ball a r:=ball_subset_ball (min_le_left _ _) hx
  have hxs:dist x a < s:=(mem_ball.mp hx).trans_le (min_le_right _ _)
  rw [← (hsg hxs).fderiv_eq]
  exact hiso x hxr
lemma ZmB {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a v:Base):
    zci f a (a+v)-zci f a (a-v)=
      (2:ℝ) • fderiv ℝ f a v:=by
  have h:=zRS hf a (a+v) (a-v)
  have hm:(1/2:ℝ) • ((a+v)+(a-v))=a:=by module
  have hd:(a+v)-(a-v)=(2:ℝ) • v:=by module
  rw [hm,hd,zyJ hf] at h
  simpa only [sub_self,map_zero,add_zero,map_smul] using h.symm
lemma zCQ {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a v:Base):
    zci f a (a+v)=zci f a (a-v)↔
      fderiv ℝ f a v=0:=by
  rw [← sub_eq_zero,ZmB hf]
  exact smul_eq_zero.trans (or_iff_right (by norm_num:(2:ℝ)≠ 0))
lemma ZMQ {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a:Base) (b:Bool) (t:ℝ)
    (hz:zbn f b (a,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn f b) (a,t))):
    ∃ r:ℝ,0 < r∧ ∀ x∈ ball a r,∀ y∈ ball a r,x≠ y→
      (zci f a x=zci f a y↔
        ∃ s:ℝ,s≠ 0∧x=a+s • zbb b t∧y=a-s • zbb b t):=by
  obtain ⟨r,hr,hiso⟩:=zID hf a b t hz hreg
  refine ⟨r,hr,?_⟩
  intro x hx y hy hne
  constructor
  · intro hxy
    have hreflect:=zRR hf a
      (fun z hz h=>(hiso z hz).mp h) hx hy hne hxy
    have hy':y=a-(x-a):=by rw [hreflect]; module
    have hx':x=a+(x-a):=by abel
    have hker:fderiv ℝ f a (x-a)=0:=by
      apply (zCQ hf a (x-a)).mp
      simpa only [← hx',← hy'] using hxy
    have hline:=(Ztg hf b (a,t) hz hreg.1 (x-a)).mp hker
    let s:=zml b (x-a)
    have hxline:x=a+s • zbb b t:=by
      change x=a+zml b (x-a) • zbb b t
      rw [← hline]
      abel
    have hyline:y=a-s • zbb b t:=by rw [hy',hline]
    refine ⟨s,?_,hxline,hyline⟩
    intro hs
    apply hne
    rw [hxline,hyline,hs,zero_smul,add_zero,sub_zero]
  · rintro ⟨s,_hs,rfl,rfl⟩
    apply (zCQ hf a _).mpr
    rw [map_smul]
    change s • zbn f b (a,t)=0
    rw [hz,smul_zero]
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zA6 (f:Base→ PT 3) (a:Base)
    (z:Base × Base):PT 3:=
  zci f a z.1-zci f a z.2
lemma ZMv (f:Base→ PT 3)
    (a:Base) (z:Base × Base) (v:Base × Base):
    fderiv ℝ (zA6 f a) z v=
      fderiv ℝ (zci f a) z.1 v.1-
        fderiv ℝ (zci f a) z.2 v.2:=by
  have hQ:=(ztw f a).differentiable (by simp)
  exact congrArg (fun L:(Base × Base)→L[ℝ] PT 3=>L v)
    (((hQ z.1).hasFDerivAt.comp z hasFDerivAt_fst).sub
      ((hQ z.2).hasFDerivAt.comp z hasFDerivAt_snd)).fderiv
lemma ZMu {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a w:Base) (s:ℝ) (u v:Base):
    fderiv ℝ (zA6 f a) (a+s • w,a-s • w) (u,v)=
      fderiv ℝ f a (u-v)+fderiv ℝ (fderiv ℝ f) a w (s • (u+v)):=by
  rw [ZMv,zyJ hf,
    zyJ hf]
  simp only [add_sub_cancel_left,sub_sub_cancel_left,
    map_smul,map_neg,add_apply,smul_apply,neg_apply,map_sub,map_add]
  module
lemma ZMR {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (a:Base) (b:Bool) (t:ℝ)
    (hreg:Function.Surjective (fderiv ℝ (zbn f b) (a,t)))
    {s:ℝ} (hs:s≠ 0):
    Function.Surjective (fderiv ℝ (zA6 f a)
      (a+s • zbb b t,a-s • zbb b t)):=by
  intro y
  obtain ⟨z,hz⟩:=hreg y
  let A:Base:=z.2 • zdp b
  let C:Base:=s⁻¹ • z.1
  let u:=(1/2:ℝ) • (A+C)
  let v:=(1/2:ℝ) • (C-A)
  have hd:u-v=A:=by dsimp [u,v]; module
  have ha:s • (u+v)=z.1:=by
    have huv:u+v=C:=by dsimp [u,v]; module
    rw [huv]
    dsimp [C]
    rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  refine ⟨(u,v),?_⟩
  rw [ZMu hf,hd,ha]
  rw [(zqX hf b (a,t)).fderiv] at hz
  have hsym:fderiv ℝ (fderiv ℝ f) a (zbb b t) z.1=
      fderiv ℝ (fderiv ℝ f) a z.1 (zbb b t):=
    hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤ ⊤)) _ _
  rw [hsym]
  exact hz
end FS
end SR
end
section
open Set Metric
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
local instance XDy:NormedAddCommGroup (Base→L[ℝ] ℝ):=inferInstance
local instance XDz:NormedSpace ℝ (Base→L[ℝ] ℝ):=inferInstance
local instance XDA:NormedAddCommGroup (Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
local instance XDB:NormedSpace ℝ (Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
local instance:NormedAddCommGroup (Base→L[ℝ] Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (Base→L[ℝ] Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
lemma ZP0 {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f)
    (x y:Base) (hfirst:fderiv ℝ f x=0)
    (hsecond:fderiv ℝ (fderiv ℝ f) x=0) {M:ℝ} (hM:0≤ M)
    (hthird: ∀ z∈ closedBall x ‖y-x‖,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M):
    ‖f y-f x‖ ≤ M*‖y-x‖^3:=by
  let d:=‖y-x‖
  have hd:0≤ d:=norm_nonneg _
  let B:=closedBall x d
  have hx:x∈ B:=mem_closedBall_self hd
  have hy:y∈ B:=by simp only [B,d,mem_closedBall,dist_eq_norm,le_refl]
  have hD:=hf.fderiv_right (m:= ∞) (by simp)
  have hDD:=hD.fderiv_right (m:= ∞) (by simp)
  have hsecond_bound (z:Base) (hz:z∈ B):
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M*d:=by
    have h:=(convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun w _=>hDD.differentiable (by simp) w) hthird hx hz
    rw [hsecond,sub_zero] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hM
  have hfirst_bound (z:Base) (hz:z∈ B):‖fderiv ℝ f z‖ ≤ (M*d)*d:=by
    have h:=(convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun w _=>hD.differentiable (by simp) w) hsecond_bound hx hz
    rw [hfirst,sub_zero] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (mul_nonneg hM hd)
  have h:=(convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
    (fun w _=>hf.differentiable (by simp) w) hfirst_bound hx hy
  calc
    _≤ (M*d*d)*‖y-x‖ :=h
    _=M*‖y-x‖^3:=by dsimp [d]; ring
end FS
end SR
end
section
open Set Metric
open scoped ContDiff Topology NNReal ENNReal
namespace SR
namespace FS
open JP (Base)
local instance Xmw:NormedAddCommGroup (Base→L[ℝ] ℝ):=inferInstance
local instance Xmx:NormedSpace ℝ (Base→L[ℝ] ℝ):=inferInstance
local instance Xmy:NormedAddCommGroup (Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
local instance Xmz:NormedSpace ℝ (Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
local instance:NormedAddCommGroup (Base→L[ℝ] Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (Base→L[ℝ] Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
public def zpo (f:Base→ ℝ):Set Base:=
  {x | fderiv ℝ f x=0∧fderiv ℝ (fderiv ℝ f) x=0}
lemma ZPS {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f) (p:Base):
    ∃ C:ℝ≥0,HolderOnWith C 3 f (zpo f ∩ ball p (1/4)):=by
  have hD:=hf.fderiv_right (m:= ∞) (by simp)
  have hDD:=hD.fderiv_right (m:= ∞) (by simp)
  have hc:=hDD.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩:=(isCompact_closedBall p 1).exists_bound_of_continuousOn hc.continuousOn
  let C:ℝ≥0:=⟨max M 0,le_max_right _ _⟩
  refine ⟨C,?_⟩
  intro x hx y hy
  have hsub:closedBall y ‖x-y‖ ⊆ closedBall p 1:=by
    intro z hz
    have hzp:=dist_triangle z y p
    have hxy:=dist_triangle x p y
    have hz':dist z y≤ dist x y:=by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hxp:dist x p < 1/4:=hx.2
    have hyp:dist y p < 1/4:=hy.2
    rw [dist_comm p y] at hxy
    change dist z p≤ 1
    linarith
  have hbound:‖f x-f y‖ ≤ (C:ℝ)*‖x-y‖^3:=
    ZP0 hf y x hy.1.1 hy.1.2 C.2 (fun z hz=>
      (hM z (hsub hz)).trans (le_max_left _ _))
  change edist (f x) (f y)≤ (C:ℝ≥0∞)*edist x y ^ (3:ℝ)
  rw [edist_dist,edist_dist,show (3:ℝ)=(3:ℕ) by norm_num,ENNReal.rpow_natCast]
  have he:=ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (p:=(C:ℝ)) C.2,
    ENNReal.ofReal_pow (norm_nonneg (x-y)) 3,ENNReal.ofReal_coe_nnreal] at he
  simpa only [dist_eq_norm] using he
end FS
end SR
end
section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal
namespace SR
namespace FS
open JP (Base)
lemma ZPQ {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f):
    dimH (f '' zpo f)≤ (2:ℝ≥0∞)/3:=by
  have hholder:dimH (f '' zpo f)≤ dimH (zpo f)/(3:ℝ≥0∞):=by
    apply dimH_image_le_of_locally_holder_on (by norm_num:(0:ℝ≥0) < 3)
    intro p hp
    obtain ⟨C,hC⟩:=ZPS hf p
    refine ⟨C,zpo f ∩ ball p (1/4),?_,hC⟩
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ (by norm_num))
  have hdim:dimH (zpo f)≤ (2:ℝ≥0∞):=by
    have h:=dimH_mono (subset_univ (zpo f))
    simpa [Base,Real.dimH_univ_pi_fin] using h
  exact hholder.trans (ENNReal.div_le_div_right hdim _)
lemma ZPR {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f):
    volume (f '' zpo f)=0:=by
  have hd:dimH (f '' zpo f) < (1:ℝ≥0∞):=
    (ZPQ hf).trans_lt (by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num:(3:ℝ≥0∞)≠ 0)) (Or.inl (by simp))]
      norm_num)
  have hm:=hausdorffMeasure_of_dimH_lt (d:=(1:ℝ≥0)) hd
  simpa using hm
end FS
end SR
end
section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance Xkd:NormedAddCommGroup (E→L[ℝ] F):=inferInstance
local instance Xke:NormedSpace ℝ (E→L[ℝ] F):=inferInstance
local instance:NormedAddCommGroup (E→L[ℝ] E→L[ℝ] F):=inferInstance
local instance:NormedSpace ℝ (E→L[ℝ] E→L[ℝ] F):=inferInstance
omit [FiniteDimensional ℝ E] in
lemma Zze {f:E→ F} (hf:ContDiff ℝ ∞ f)
    (x y:E) (hfirst:fderiv ℝ f x=0) {M:ℝ} (hM:0≤ M)
    (hsecond: ∀ z∈ closedBall x ‖y-x‖,‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M):
    ‖f y-f x‖ ≤ M*‖y-x‖^2:=by
  let d:=‖y-x‖
  have hd:0≤ d:=norm_nonneg _
  let B:=closedBall x d
  have hx:x∈ B:=mem_closedBall_self hd
  have hy:y∈ B:=by simp only [B,d,mem_closedBall,dist_eq_norm,le_refl]
  have hD:=hf.fderiv_right (m:= ∞) (by simp)
  have hfirst_bound (z:E) (hz:z∈ B):‖fderiv ℝ f z‖ ≤ M*d:=by
    have h:=(convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
      (fun w _=>hD.differentiable (by simp) w) hsecond hx hz
    rw [hfirst,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (mem_closedBall.mp hz)) hM)
  have h:=(convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
    (fun w _=>hf.differentiable (by simp) w) hfirst_bound hx hy
  calc
    _≤ (M*d)*‖y-x‖ :=h
    _=M*‖y-x‖^2:=by dsimp [d]; ring
lemma Zzd {f:E→ F} (hf:ContDiff ℝ ∞ f) (p:E):
    ∃ C:ℝ≥0,HolderOnWith C 2 f ({x | fderiv ℝ f x=0} ∩ ball p (1/4)):=by
  have hD:=hf.fderiv_right (m:= ∞) (by simp)
  have hc:=hD.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩:=(isCompact_closedBall p 1).exists_bound_of_continuousOn hc.continuousOn
  let C:ℝ≥0:=⟨max M 0,le_max_right _ _⟩
  refine ⟨C,?_⟩
  intro x hx y hy
  have hsub:closedBall y ‖x-y‖ ⊆ closedBall p 1:=by
    intro z hz
    have hzp:=dist_triangle z y p
    have hxy:=dist_triangle x p y
    have hz':dist z y≤ dist x y:=by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hxp:dist x p < 1/4:=hx.2
    have hyp:dist y p < 1/4:=hy.2
    rw [dist_comm p y] at hxy
    change dist z p≤ 1
    linarith
  have hbound:‖f x-f y‖ ≤ (C:ℝ)*‖x-y‖^2:=
    Zze hf y x hy.1 C.2 (fun z hz=>
      (hM z (hsub hz)).trans (le_max_left _ _))
  change edist (f x) (f y)≤ (C:ℝ≥0∞)*edist x y ^ (2:ℝ)
  rw [edist_dist,edist_dist,show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast]
  have he:=ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (p:=(C:ℝ)) C.2,
    ENNReal.ofReal_pow (norm_nonneg (x-y)) 2,ENNReal.ofReal_coe_nnreal] at he
  simpa only [dist_eq_norm] using he
lemma Zzb {f:E→ F} (hf:ContDiff ℝ ∞ f):
    dimH (f '' {x | fderiv ℝ f x=0})≤ (Module.finrank ℝ E:ℝ≥0∞)/2:=by
  have hholder:dimH (f '' {x | fderiv ℝ f x=0})≤
      dimH {x | fderiv ℝ f x=0}/(2:ℝ≥0∞):=by
    apply dimH_image_le_of_locally_holder_on (by norm_num:(0:ℝ≥0) < 2)
    intro p hp
    obtain ⟨C,hC⟩:=Zzd hf p
    exact ⟨C,_,inter_mem_nhdsWithin _ (ball_mem_nhds _ (by norm_num)),hC⟩
  have hdim:dimH {x | fderiv ℝ f x=0}≤ (Module.finrank ℝ E:ℝ≥0∞):=by
    exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E)
  exact hholder.trans (ENNReal.div_le_div_right hdim _)
end FS
end SR
end
section
open Set MeasureTheory
open scoped ContDiff Topology ENNReal NNReal
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
local instance:NormedAddCommGroup (E→L[ℝ] F):=inferInstance
local instance:NormedSpace ℝ (E→L[ℝ] F):=inferInstance
lemma Zzc (μ:Measure F) [Measure.IsAddHaarMeasure μ]
    {f:E→ F} (hf:ContDiff ℝ ∞ f)
    (hdim:(Module.finrank ℝ E:ℝ≥0∞)/2 < Module.finrank ℝ F):
    μ (f '' {x | fderiv ℝ f x=0})=0:=by
  let:SecondCountableTopology F:=inferInstance
  let:LocallyCompactSpace F:=inferInstance
  let:SigmaFinite μ:=inferInstance
  have hd:dimH (f '' {x | fderiv ℝ f x=0}) < Module.finrank ℝ F:=
    (Zzb hf).trans_lt hdim
  have hd':dimH (f '' {x | fderiv ℝ f x=0}) <
      ((Module.finrank ℝ F:ℝ≥0):ℝ≥0∞):=by
    simpa only [ENNReal.coe_natCast] using hd
  have hh':=hausdorffMeasure_of_dimH_lt (d:=(Module.finrank ℝ F:ℝ≥0)) hd'
  have hh:μH[(Module.finrank ℝ F:ℝ)] (f '' {x | fderiv ℝ f x=0})=0:=by
    simpa only [NNReal.coe_natCast] using hh'
  have hμ:μ ≪ (μH[(Module.finrank ℝ F:ℝ)]:Measure F):=
    Measure.absolutelyContinuous_isAddHaarMeasure μ (μH[(Module.finrank ℝ F:ℝ)]:Measure F)
  exact hμ hh
end FS
end SR
end
section
open Set MeasureTheory
open scoped Topology
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]
lemma zZH (e:E ≃L[ℝ] F)
    (μ:Measure E) [Measure.IsAddHaarMeasure μ]
    (ν:Measure F) [Measure.IsAddHaarMeasure ν]
    {s:Set E} (hs:μ s=0):ν (e '' s)=0:=by
  have hm:ν.map e.symm ≪ μ:=
    Measure.absolutelyContinuous_isAddHaarMeasure (ν.map e.symm) μ
  have hz:=hm hs
  have he:MeasurableEmbedding (e.symm:F→ E):=e.symm.toHomeomorph.measurableEmbedding
  rw [he.map_apply] at hz
  simpa only [e.image_eq_preimage_symm] using hz
end FS
end SR
end
section
open Set MeasureTheory Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance:(volume:Measure (Plane × ℝ)).IsAddHaarMeasure:=
  Measure.prod.instIsAddHaarMeasure _ _
lemma zD3 (f:Base→ PT 3) (hf:ContDiff ℝ ∞ f):
    volume (range f)=0:=by
  let L:Plane ≃L[ℝ] Base:=ContinuousLinearEquiv.ofFinrankEq (by simp [Base])
  let T:PT 3 ≃L[ℝ] Plane × ℝ:=ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hnull:=zex.Zgl (T ∘ f ∘ L)
    (T.contDiff.comp (hf.comp L.contDiff))
  have hnull':=zZH T.symm volume volume hnull
  have he:T.symm '' range (T ∘ f ∘ L)=range f:=by
    ext y
    constructor
    · rintro ⟨z,⟨x,rfl⟩,rfl⟩
      exact ⟨L x,by simp⟩
    · rintro ⟨x,rfl⟩
      exact ⟨T (f x),⟨L.symm x,by simp⟩,by simp⟩
  rwa [he] at hnull'
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
public def zrO (b:Bool) (t:ℝ):Base→L[ℝ] Base:=
  (ContinuousLinearMap.proj (0:Fin 2)).smulRight (zdp b) +
    (ContinuousLinearMap.proj (1:Fin 2)).smulRight (zbb b t)
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
public def zxi (v w:Base):Base→L[ℝ] Base:=
  (ContinuousLinearMap.proj (0:Fin 2)).smulRight v +
    (ContinuousLinearMap.proj (1:Fin 2)).smulRight w
lemma ZJw (v w x:Base):
    zxi v w x=x 0 • v+x 1 • w:=rfl
lemma ZwE {w:Base} (hw:w≠ 0):
    ∃ v:Base,Function.Bijective (zxi v w):=by
  obtain ⟨v,hli⟩:=exists_linearIndependent_pair_of_one_lt_finrank
    (R:=ℝ) (M:=Base) (by simp [Base]) hw
  refine ⟨v,?_⟩
  have hz: ∀ x,zxi v w x=0→ x=0:=by
    intro x hx
    have he:x 1 • w+x 0 • v=0:=by
      rw [add_comm]
      exact hx
    obtain ⟨h1,h0⟩:=(LinearIndependent.pair_iff.mp hli) (x 1) (x 0) he
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hi:Function.Injective (zxi v w):=by
    intro x y he
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,he,sub_self]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(zxi v w).toLinearMap) rfl).mp hi⟩
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zxj (c:ℝ→ Base) (v:Base) (x:Base):Base:=c (x 1)+x 0 • v
lemma ZJy {c:ℝ→ Base} (hc:ContDiff ℝ ∞ c) (v:Base):
    ContDiff ℝ ∞ (zxj c v):=
  (hc.comp (contDiff_apply ℝ ℝ 1)).add ((contDiff_apply ℝ ℝ 0).smul contDiff_const)
lemma ZJx {c:ℝ→ Base} (hc:ContDiff ℝ ∞ c) (v:Base) (t:ℝ):
    fderiv ℝ (zxj c v) ![0,t]=zxi v (deriv c t):=by
  have hC:=((hc.differentiable (by simp) t).hasFDerivAt).comp ![0,t]
    (hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) ![0,t])
  have hV:=(hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 2) ![0,t]).smul_const v
  have hd:=hC.add hV
  change HasFDerivAt (zxj c v) _ ![0,t] at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro x
  simp [ZJw,fderiv_eq_smul_deriv,add_comm]
lemma ZJG {c:ℝ→ Base} (hc:ContDiff ℝ ∞ c)
    (t:ℝ) (ht:deriv c t≠ 0):
    ∃ (e:OpenPartialHomeomorph Base Base) (U:Set ℝ),
      IsOpen U∧t∈ U∧ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target∧
      ∀ s∈ U,(![0,s]:Base)∈ e.source∧e ![0,s]=c s:=by
  obtain ⟨v,hbij⟩:=ZwE ht
  let T:=zxj c v
  have hT:ContDiff ℝ ∞ T:=ZJy hc v
  have hD:Function.Bijective (fderiv ℝ T ![0,t]):=by
    rw [ZJx hc]
    exact hbij
  let R:Base ≃L[ℝ] Base:=ContinuousLinearEquiv.ofBijective (fderiv ℝ T ![0,t])
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hd:HasFDerivAt T R.toContinuousLinearMap ![0,t]:=
    (hT.differentiable (by simp) _).hasFDerivAt
  let e₀:=hT.contDiffAt.toOpenPartialHomeomorph T hd (by simp)
  let W:={x:Base | IsUnit (fderiv ℝ T x)}
  have hW:IsOpen W:=Units.isOpen.preimage (hT.continuous_fderiv (by simp))
  let e:=e₀.restrOpen W hW
  have he:(e:Base→ Base)=T:=rfl
  have htE:(![0,t]:Base)∈ e.source:=
    ⟨hT.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
      ContinuousLinearMap.isUnit_iff_bijective.mpr hD⟩
  let U:=(fun s=>(![0,s]:Base)) ⁻¹' e.source
  have hU:IsOpen U:=e.open_source.preimage (by fun_prop)
  refine ⟨e,U,hU,htE,by simpa only [he] using hT,?_,?_⟩
  · intro y hy
    obtain ⟨u,hu⟩:=(e.map_target hy).2
    let D:=ContinuousLinearEquiv.ofUnit u
    have hdy:HasFDerivAt e D.toContinuousLinearMap (e.symm y):=by
      rw [he]
      have hfd:=(hT.differentiable (by simp) (e.symm y)).hasFDerivAt
      rw [← hu] at hfd; exact hfd
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hT.contDiffAt)).contDiffWithinAt
  · intro s hs
    refine ⟨hs,?_⟩
    change zxj c v ![0,s]=c s
    simp [zxj]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zG4 {γ:ℝ→ M} {I:Set ℝ}
    (hI:IsOpen I) (hγ:ContMDiffOn 𝓘(ℝ) pM ∞ γ I) {t:ℝ} (ht:t∈ I)
    (hreg:Function.Injective (mfderiv 𝓘(ℝ) pM γ t)):
    ∃ (c:OpenPartialHomeomorph M Base) (U:Set ℝ),
      IsOpen U∧t∈ U∧U ⊆ I∧
      ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source∧
      ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target∧
      ∀ s∈ U,γ s∈ c.source∧c (γ s)= ![0,s]:=by
  let p:=γ t
  have hp:p∈ (chart p).source:=by
    simpa only [chart_source] using mem_chart_source Plane p
  let W:=I ∩ γ ⁻¹' (chart p).source
  have hW:IsOpen W:=hγ.continuousOn.isOpen_inter_preimage hI (chart p).open_source
  have htW:t∈ W:=⟨ht,hp⟩
  have hγt:=hγ.contMDiffAt (hI.mem_nhds ht)
  let φ:ℝ→ Base:=chart p ∘ γ
  have hφ:ContDiffOn ℝ ∞ φ W:=
    ((chart_smooth p).comp (hγ.mono inter_subset_left) (fun _ hx=>hx.2)).contDiffOn
  have hφI:Function.Injective (fderiv ℝ φ t):=by
    have hc:=((chart_smooth p).contMDiffAt ((chart p).open_source.mem_nhds hp))
    rw [← mfderiv_eq_fderiv,mfderiv_comp t (hc.mdifferentiableAt (by simp))
      (hγt.mdifferentiableAt (by simp))]
    exact ((zjK p).mfderiv_injective hp).comp hreg
  obtain ⟨V,hV,htV,hVW,F,hF,hFφ⟩:=zax.zfT
    (isCompact_singleton (x:=t)) hW (singleton_subset_iff.mpr htW) hφ
  have hFe:F=ᶠ[𝓝 t] φ:=hFφ.eventuallyEq_of_mem (hV.mem_nhds (htV (by simp)))
  have hFI:Function.Injective (fderiv ℝ F t):=by rw [hFe.fderiv_eq]; exact hφI
  have hFt:deriv F t≠ 0:=by
    intro hz
    have he:fderiv ℝ F t 1=fderiv ℝ F t 0:=by
      rw [fderiv_apply_one_eq_deriv,hz,map_zero]
    have hn:=hFI he
    norm_num at hn
  obtain ⟨e,J,hJ,htJ,hes,hei,heaxis⟩:=ZJG hF t hFt
  let c:=(chart p).trans e.symm
  have hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source:=by
    exact hei.contMDiffOn.comp ((chart_smooth p).mono inter_subset_left) (fun _ hx=>hx.2)
  have hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target:=by
    exact (zd1 p).comp hes.contMDiff.contMDiffOn (fun _ hx=>hx.2)
  refine ⟨c,V ∩ J,hV.inter hJ,⟨htV (by simp),htJ⟩,
    inter_subset_left.trans (hVW.trans inter_subset_left),hcs,hci,?_⟩
  intro s hs
  have hsW:=hVW hs.1
  have hmodel:e ![0,s]=chart p (γ s):=(heaxis s hs.2).2.trans (hFφ hs.1)
  have hsource:γ s∈ c.source:=by
    refine ⟨hsW.2,?_⟩
    change chart p (γ s)∈ e.target
    rw [← hmodel]
    exact e.map_source (heaxis s hs.2).1
  refine ⟨hsource,?_⟩
  change e.symm (chart p (γ s))= ![0,s]
  rw [← hmodel]
  exact e.left_inv (heaxis s hs.2).1
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
  (N:Type*) [TopologicalSpace N] [ChartedSpace H N]
public structure zbF where
  curve:ℝ→ N
  start:ℝ
  finish:ℝ
  start_lt_finish:start < finish
  domain:Set ℝ
  domain_open:IsOpen domain
  interval_subset:Icc start finish ⊆ domain
  smooth:ContMDiffOn 𝓘(ℝ) I ∞ curve domain
  regular: ∀ t∈ domain,Function.Injective (mfderiv 𝓘(ℝ) I curve t)
  injective:(Icc start finish).InjOn curve
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance XGU:NormedAddCommGroup (Base × ℝ):=inferInstance
local instance XGV:NormedSpace ℝ (Base × ℝ):=inferInstance
public def zcW (x:Base):Base × ℝ:=(![x 0*x 1,(x 1)^2],x 0)
lemma zve:ContDiff ℝ ∞ zcW:=by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [zcW] <;> fun_prop
  · change ContDiff ℝ ∞ (fun x:Base=>x 0)
    fun_prop
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance XFc:NormedAddCommGroup Base:=inferInstance
local instance XFd:NormedSpace ℝ Base:=inferInstance
local instance XFe:NormedAddCommGroup (Base × ℝ):=inferInstance
local instance XFf:NormedSpace ℝ (Base × ℝ):=inferInstance
public def zf3 (x:Base):Base→L[ℝ] (Base × ℝ):=
  (ContinuousLinearMap.pi ![
    x 1 • ContinuousLinearMap.proj (0:Fin 2) + x 0 • ContinuousLinearMap.proj (1:Fin 2),
    (2*x 1) • ContinuousLinearMap.proj (1:Fin 2)]).prod (ContinuousLinearMap.proj (0:Fin 2))
lemma zno (x:Base):
    HasFDerivAt zcW (zf3 x) x:=by
  have h0:=hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 2) x
  have h1:=hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) x
  have h:=(((h0.mul h1).smul_const ((![1,0],0):Base × ℝ)).add
    ((h1.pow 2).smul_const ((![0,1],0):Base × ℝ))).add
      (h0.smul_const ((0,1):Base × ℝ))
  have he:(fun y:Base=>(y 0*y 1) • ((![1,0],0):Base × ℝ) +
      (y 1)^2 • ((![0,1],0):Base × ℝ) + y 0 • ((0,1):Base × ℝ))=
      zcW:=by
    funext y
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [zcW]
    · simp [zcW]
  change HasFDerivAt (fun y:Base=>(y 0*y 1) • ((![1,0],0):Base × ℝ) +
    (y 1)^2 • ((![0,1],0):Base × ℝ) + y 0 • ((0,1):Base × ℝ)) _ x at h
  rw [he] at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [zf3]
    ring
  · simp [zf3]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zOG {f:M→ ℝ}
    (hf:ContMDiff pM 𝓘(ℝ,ℝ) ∞ f) (p:M):
    ∃ (U:Set M) (F:Base→ ℝ),IsOpen U∧p∈ U∧
      U ⊆ (chart p).source∧ContDiff ℝ ∞ F∧EqOn f (F ∘ chart p) U:=by
  have hp:p∈ (chart p).source:=by simpa only [chart_source] using mem_chart_source Plane p
  have hlocal:ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target:=
    (hf.comp_contMDiffOn (zd1 p)).contDiffOn
  obtain ⟨W,hW,hpW,hWT,F,hF,hFF⟩:=zax.zfT
    (isCompact_singleton (x:=chart p p)) (chart p).open_target
    (singleton_subset_iff.mpr ((chart p).map_source hp)) hlocal
  let U:=(chart p).source ∩ (chart p) ⁻¹' W
  refine ⟨U,F,(chart p).isOpen_inter_preimage hW,⟨hp,hpW (mem_singleton _)⟩,
    inter_subset_left,hF,?_⟩
  intro x hx
  change f x=F (chart p x)
  rw [hFF hx.2]
  change f x=f ((chart p).symm (chart p x))
  rw [(chart p).left_inv hx.1]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zPs (p:M) {x:M}
    {f:M→ PT 3} {χ:M→ ℝ}
    {F:Base→ PT 3} {ρ:Base→ ℝ}
    (hF:f=ᶠ[𝓝 x] F ∘ chart p) (hρ:χ=ᶠ[𝓝 x] ρ ∘ chart p)
    (a:PT 3):
    zc3 f χ a=ᶠ[𝓝 x] (fun z=>F z+ρ z • a) ∘ chart p:=by
  filter_upwards [hF,hρ] with y hy hρy
  change f y+χ y • a=F (chart p y)+ρ (chart p y) • a
  rw [hy,hρy]
  rfl
lemma ZTL (p q:M) {x y:M}
    (hx:x∈ (chart p).source) (hy:y∈ (chart q).source)
    {f:M→ PT 3} {χ:M→ ℝ}
    {F G:Base→ PT 3} {ρ σ:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    (hρ:ContDiff ℝ ∞ ρ) (hσ:ContDiff ℝ ∞ σ)
    (heF:f=ᶠ[𝓝 x] F ∘ chart p) (heG:f=ᶠ[𝓝 y] G ∘ chart q)
    (heρ:χ=ᶠ[𝓝 x] ρ ∘ chart p) (heσ:χ=ᶠ[𝓝 y] σ ∘ chart q)
    (a:PT 3):
    Function.Surjective (zcX (zc3 f χ a) x y)↔
      Function.Surjective (fderiv ℝ
        (fun z:Base × Base=>(F z.1-G z.2)+(ρ z.1-σ z.2) • a)
        (chart p x,chart q y)):=by
  have h:=zq1 p q hx hy
    (hF.add (hρ.smul contDiff_const)) (hG.add (hσ.smul contDiff_const))
    (zPs p heF heρ a) (zPs q heG heσ a)
  have heq:(fun z:Base × Base=>(F z.1+ρ z.1 • a)-(G z.2+σ z.2 • a))=
      (fun z:Base × Base=>(F z.1-G z.2)+(ρ z.1-σ z.2) • a):=by
    funext z
    rw [sub_smul]
    abel
  change Function.Surjective (zcX (zc3 f χ a) x y)↔
    Function.Surjective (fderiv ℝ (fun z:Base × Base=>
      (F z.1+ρ z.1 • a)-(G z.2+σ z.2 • a)) (chart p x,chart q y)) at h
  rwa [heq] at h
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance:NormedAddCommGroup (Base→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (Base→L[ℝ] ℝ):=inferInstance
lemma ZTF (p:M)
    {f:M→ PT 3} {χ:M→ ℝ}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (a:PT 3) {x:Base} (hx:x∈ (chart p).target):
    fderiv ℝ (zc3 f χ a ∘ (chart p).symm) x=
      fderiv ℝ (f ∘ (chart p).symm) x+
        (fderiv ℝ (χ ∘ (chart p).symm) x).smulRight a:=by
  have hF:ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target:=
    (hf.comp_contMDiffOn (zd1 p)).contDiffOn
  have hC:ContDiffOn ℝ ∞ (χ ∘ (chart p).symm) (chart p).target:=
    (hχ.comp_contMDiffOn (zd1 p)).contDiffOn
  exact (((hF.contDiffAt ((chart p).open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.add
    (((hC.contDiffAt ((chart p).open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.smul_const a)).fderiv
lemma Zov (p:M) {χ:M→ ℝ}
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    {S:Set Base} (hS:IsCompact S) (hST:S ⊆ (chart p).target)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ > 0,∀ {f:M→ PT 3},
      ContMDiff pM 𝓘(ℝ,PT 3) ∞ f→
      ∀ a:PT 3,‖a‖ < δ→ ∀ x∈ S,
        ‖fderiv ℝ (zc3 f χ a ∘ (chart p).symm) x-
          fderiv ℝ (f ∘ (chart p).symm) x‖ < ε:=by
  have hC:ContDiffOn ℝ ∞ (χ ∘ (chart p).symm) (chart p).target:=
    (hχ.comp_contMDiffOn (zd1 p)).contDiffOn
  have hD:ContinuousOn (fderiv ℝ (χ ∘ (chart p).symm)) S:=
    (hC.continuousOn_fderiv_of_isOpen (chart p).open_target (by simp)).mono hST
  obtain ⟨C,hC⟩:=hS.exists_bound_of_continuousOn hD
  let B:=max C 0+1
  have hB:0 < B:=by dsimp [B]; linarith [le_max_right C 0]
  refine ⟨ε/B,div_pos hε hB,?_⟩
  intro f hf a ha x hx
  rw [ZTF p hf hχ a (hST hx),add_sub_cancel_left,
    ContinuousLinearMap.norm_smulRight_apply]
  have hb:‖fderiv ℝ (χ ∘ (chart p).symm) x‖ ≤ B:=
    (hC x hx).trans (by dsimp [B]; linarith [le_max_left C 0])
  calc
    _≤ B*‖a‖ :=mul_le_mul_of_nonneg_right hb (norm_nonneg a)
    _ < ε:=by simpa only [mul_comm] using (lt_div_iff₀ hB).mp ha
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
lemma ZGV (hdimEF:Module.finrank ℝ E=Module.finrank ℝ F + 1)
    (K:E→L[ℝ] F)
    (hK:Function.Surjective K):
    ∃ ℓ:E→L[ℝ] ℝ,Function.Bijective (K.prod ℓ):=by
  have hdim:Module.finrank ℝ K.ker=1:=by
    have h:=K.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hK,finrank_top] at h
    omega
  let e:K.ker ≃L[ℝ] ℝ:=ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨P,hP⟩:=K.ker.exists_isCompl
  let π:E→L[ℝ] K.ker:=(K.ker.projectionOnto P hP).toContinuousLinearMap
  let ℓ:E→L[ℝ] ℝ:=e.toContinuousLinearMap.comp π
  have hzero (x:E) (hx:K x=0) (hℓ:ℓ x=0):x=0:=by
    have hmem:x∈ K.ker:=hx
    have hπ:π x=⟨x,hmem⟩:=by
      exact Submodule.projectionOnto_apply_of_mem_left hP hmem
    have he:e (⟨x,hmem⟩:K.ker)=e 0:=by
      simpa only [ℓ,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hπ,map_zero] using hℓ
    exact congrArg Subtype.val (e.injective he)
  have hi:Function.Injective (K.prod ℓ):=by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
  refine ⟨ℓ,hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(K.prod ℓ).toLinearMap) _).mp hi
  simpa using hdimEF
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
lemma ZGW (hdimEF:Module.finrank ℝ E=Module.finrank ℝ F + 1)
    {f:E→ F}
    (hf:ContDiff ℝ ∞ f) (p:E)
    (hsurj:Function.Surjective (fderiv ℝ f p)):
    ∃ e:OpenPartialHomeomorph E (F × ℝ),p∈ e.source∧
      (∀ x,(e x).1=f x)∧ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=by
  obtain ⟨ℓ,hℓ⟩:=ZGV hdimEF (fderiv ℝ f p) hsurj
  let L:=ContinuousLinearEquiv.ofBijective ((fderiv ℝ f p).prod ℓ)
    (LinearMap.ker_eq_bot.mpr hℓ.1) (LinearMap.range_eq_top.mpr hℓ.2)
  let g:E→ F × ℝ:=fun x=>(f x,ℓ x)
  have hg:ContDiff ℝ ∞ g:=hf.prodMk ℓ.contDiff
  have hd:HasFDerivAt g L.toContinuousLinearMap p:=
    (hf.differentiable (by simp) p).hasFDerivAt.prodMk ℓ.hasFDerivAt
  let e₀:=hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  let W:Set E:={x | IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g x))}
  have hcont:Continuous (fun x=>L.symm.toContinuousLinearMap.comp (fderiv ℝ g x)):=
    continuous_const.clm_comp (hg.continuous_fderiv (by simp))
  have hW:IsOpen W:=Units.isOpen.preimage hcont
  have hpW:p∈ W:=by
    change IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g p))
    rw [hd.fderiv]
    have heq:L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=
        ContinuousLinearMap.id ℝ E:=by
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply v
    rw [heq]
    exact isUnit_one
  let e:=e₀.restrOpen W hW
  have he:(e:E→ F × ℝ)=g:=rfl
  refine ⟨e,⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),hpW⟩,
    (fun _=>rfl),?_,?_⟩
  · simpa only [he] using hg
  · intro y hy
    have hunit:IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g (e.symm y))):=
      (e.map_target hy).2
    obtain ⟨u,hu⟩:=hunit
    let D:=(ContinuousLinearEquiv.ofUnit u).trans L
    have heq:D.toContinuousLinearMap=fderiv ℝ g (e.symm y):=by
      apply ContinuousLinearMap.ext
      intro v
      change L ((u:E→L[ℝ] E) v)=_
      rw [hu]
      exact L.apply_symm_apply _
    have hdy:HasFDerivAt e D.toContinuousLinearMap (e.symm y):=by
      rw [he,heq]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hg.contDiffAt)).contDiffWithinAt
end FS
end SR
end
section
open Set MeasureTheory
open scoped Topology
namespace SR
namespace FS
lemma zMN {X Y:Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y] (μ:Measure Y)
    (f:X→ Y) (s:Set X)
    (h: ∀ x∈ s,∃ U:Set X,IsOpen U∧x∈ U∧μ (f '' (s ∩ U))=0):
    μ (f '' s)=0:=by
  choose U ho hm hn using fun x:s=>h x x.property
  have hcover:s ⊆ ⋃ x:s,U x:=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩
  obtain ⟨A,hAc,hA⟩:=(HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover U ho hcover
  have hsub:f '' s ⊆ ⋃ x∈ A,f '' (s ∩ U x):=by
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp (hA hx)
    exact mem_iUnion₂.mpr ⟨i,hi,⟨x,⟨hx,hxi⟩,rfl⟩⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hAc).mpr fun x _=>hn x)
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZPZ {f g:Base→ ℝ}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (p:Base)
    (hdg:fderiv ℝ g p≠ 0):
    ∃ U:Set Base,IsOpen U∧p∈ U∧
      volume (f '' ({x | fderiv ℝ f x=0∧g x=0} ∩ U))=0:=by
  have hs:Function.Surjective (fderiv ℝ g p):=
    surjective_of_nonzero_of_finrank_eq_one (by simp:Module.finrank ℝ ℝ=1)
      (show (fderiv ℝ g p).toLinearMap≠ 0 from fun h=>hdg (by ext x; exact congrArg (fun L=>L x) h))
  obtain ⟨e,hpe,he,hsm,hinv⟩:=ZGW (by simp [Base]) hg p hs
  let τ:ℝ→ ℝ × ℝ:=fun t=>(0,t)
  have hτ:ContDiff ℝ ∞ τ:=contDiff_const.prodMk contDiff_id
  let h:ℝ→ ℝ:=f ∘ e.symm ∘ τ
  let S:Set ℝ:={t | τ t∈ e.target∧fderiv ℝ f (e.symm (τ t))=0}
  have hh (t:ℝ) (ht:t∈ S):HasFDerivAt h (0:ℝ→L[ℝ] ℝ) t:=by
    have hi:DifferentiableAt ℝ e.symm (τ t):=
      (hinv.contDiffAt (e.open_target.mem_nhds ht.1)).differentiableAt (by simp)
    have hf0:HasFDerivAt f (0:Base→L[ℝ] ℝ) (e.symm (τ t)):=by
      simpa only [ht.2] using (hf.differentiable (by simp) (e.symm (τ t))).hasFDerivAt
    simpa only [ContinuousLinearMap.zero_comp] using
      hf0.comp t (hi.hasFDerivAt.comp t (hτ.differentiable (by simp) t).hasFDerivAt)
  have hn:volume (h '' S)=0:=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f':=fun _=>(0:ℝ→L[ℝ] ℝ))
      (fun t ht=>(hh t ht).hasFDerivWithinAt) (by simp)
  refine ⟨e.source,e.open_source,hpe,measure_mono_null ?_ hn⟩
  rintro y ⟨x,⟨hx,hxe⟩,rfl⟩
  have ht:τ ((e x).2)=e x:=by
    apply Prod.ext
    · exact (he x |>.trans hx.2).symm
    · rfl
  refine ⟨(e x).2,?_,?_⟩
  · change τ ((e x).2)∈ e.target∧fderiv ℝ f (e.symm (τ ((e x).2)))=0
    rw [ht,e.left_inv hxe]
    exact ⟨e.map_source hxe,hx.1⟩
  · change f (e.symm (τ ((e x).2)))=f x
    rw [ht,e.left_inv hxe]
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance:NormedAddCommGroup (Base→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (Base→L[ℝ] ℝ):=inferInstance
local instance:NormedAddCommGroup (Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (Base→L[ℝ] Base→L[ℝ] ℝ):=inferInstance
lemma ZP1 {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f):
    volume (f '' {x | fderiv ℝ f x=0∧fderiv ℝ (fderiv ℝ f) x≠ 0})=0:=by
  apply zMN
  intro p hp
  have hD:=hf.fderiv_right (m:= ∞) (by simp)
  obtain ⟨v,hv⟩:=DFunLike.ne_iff.mp hp.2
  obtain ⟨w,hw⟩:=DFunLike.ne_iff.mp (show (fderiv ℝ (fderiv ℝ f) p) v≠ 0 by simpa using hv)
  let g:Base→ ℝ:=fun x=>fderiv ℝ f x w
  have hg:ContDiff ℝ ∞ g:=hD.clm_apply contDiff_const
  have hdg:fderiv ℝ g p≠ 0:=by
    intro hz
    have hd:=((hD.differentiable (by simp) p).hasFDerivAt.clm_apply
      (hasFDerivAt_const w p)).fderiv
    have he:=congrArg (fun L:Base→L[ℝ] ℝ=>L v) (hz.symm.trans hd)
    apply hw
    simpa only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,zero_apply,map_zero,add_zero,zero_add] using he.symm
  obtain ⟨U,hU,hpU,hn⟩:=ZPZ hf hg p hdg
  refine ⟨U,hU,hpU,measure_mono_null (image_mono ?_) hn⟩
  rintro x ⟨hx,hxU⟩
  exact ⟨⟨hx.1,by simp [g,hx.1]⟩,hxU⟩
lemma ZP4 {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f):
    volume (f '' {x | fderiv ℝ f x=0})=0:=by
  have hsub:{x | fderiv ℝ f x=0} ⊆ zpo f ∪
      {x | fderiv ℝ f x=0∧fderiv ℝ (fderiv ℝ f) x≠ 0}:=by
    intro x hx
    by_cases h:fderiv ℝ (fderiv ℝ f) x=0
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  apply measure_mono_null (image_mono hsub)
  rw [image_union]
  exact measure_union_null (ZPR hf)
    (ZP1 hf)
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F]
lemma zL5 (μ:Measure F)
    (hglobal: ∀ f:E→ F,ContDiff ℝ ∞ f→
      μ (f '' {x | ¬ Function.Surjective (fderiv ℝ f x)})=0)
    {f:E→ F} {U:Set E} (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U):
    μ (f '' {x | x∈ U∧ ¬ Function.Surjective (fderiv ℝ f x)})=0:=by
  apply zMN
  intro p hp
  obtain ⟨W,hW,hpW,hWU,g,hg,hgf⟩:=zax.zfT
    (isCompact_singleton (x:=p)) hU (singleton_subset_iff.mpr hp.1) hf
  refine ⟨W,hW,hpW (mem_singleton p),measure_mono_null ?_ (hglobal g hg)⟩
  rintro y ⟨x,⟨hx,hxW⟩,rfl⟩
  have he:g=ᶠ[𝓝 x] f:=Filter.eventuallyEq_iff_exists_mem.mpr ⟨W,hW.mem_nhds hxW,hgf⟩
  refine ⟨x,?_,hgf hxW⟩
  change ¬ Function.Surjective (fderiv ℝ g x)
  rw [he.fderiv_eq (𝕜:=ℝ)]
  exact hx.2
lemma ZP5 {f:JP.Base→ ℝ}
    {U:Set JP.Base} (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U):
    volume (f '' {x | x∈ U∧ ¬ Function.Surjective (fderiv ℝ f x)})=0:=by
  apply zL5 volume ?_ hU hf
  intro g hg
  apply measure_mono_null (image_mono ?_) (ZP4 hg)
  intro x hx
  by_contra hn
  exact hx (surjective_of_nonzero_of_finrank_eq_one
    (by simp:Module.finrank ℝ ℝ=1)
    (show (fderiv ℝ g x).toLinearMap≠ 0 from fun h=>hn (by ext v; exact congrArg (fun L=>L v) h)))
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ZSA {K:(ℝ × E)→L[ℝ] (ℝ × F)}
    (hfirst: ∀ v,(K v).1=v.1)
    (hvert:Function.Surjective (fun v:E=>(K (0,v)).2)):
    Function.Surjective K:=by
  rintro ⟨a,y⟩
  obtain ⟨v,hv⟩:=hvert (y-(K (a,0)).2)
  refine ⟨(a,v),?_⟩
  apply Prod.ext
  · exact hfirst _
  · have h:=congrArg Prod.snd (map_add K (a,0) (0,v))
    simp only [Prod.mk_add_mk,add_zero,zero_add,Prod.snd_add] at h
    dsimp only at hv
    rw [h,hv]
    abel
lemma ZRf {f:(ℝ × E)→ ℝ × F} {U:Set (ℝ × E)}
    (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U)
    (hfirst: ∀ z∈ U,(f z).1=z.1) (a:ℝ) (x:E) (hx:(a,x)∈ U)
    (hcrit: ¬ Function.Surjective (fderiv ℝ f (a,x))):
    ¬ Function.Surjective (fderiv ℝ (fun y:E=>(f (a,y)).2) x):=by
  have hfd:=(hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have he:(fun z=>(f z).1)=ᶠ[𝓝 (a,x)] Prod.fst:=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hx,hfirst⟩
  have he':(ContinuousLinearMap.fst ℝ ℝ F).comp (fderiv ℝ f (a,x))=
      ContinuousLinearMap.fst ℝ ℝ E:=by
    rw [← fderiv.fst hfd,he.fderiv_eq (𝕜:=ℝ),fderiv_fst]
  have hpair:HasFDerivAt (fun y:E=>(a,y)) (ContinuousLinearMap.inr ℝ ℝ E) x:=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  have hv:=((hfd.hasFDerivAt.comp x hpair).snd).fderiv
  dsimp only [Function.comp_def] at hv
  intro hs
  apply hcrit
  apply ZSA (fun v=>congrArg (fun L:(ℝ × E)→L[ℝ] ℝ=>L v) he')
  intro y
  obtain ⟨v,hv'⟩:=hs y
  refine ⟨v,?_⟩
  rw [hv] at hv'
  exact hv'
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasureSpace F] [BorelSpace F] [SFinite (volume:Measure F)]
lemma ZSC
    (hsard: ∀ (g:E→ F) (V:Set E),IsOpen V→ ContDiffOn ℝ ∞ g V→
      volume (g '' {x | x∈ V∧ ¬ Function.Surjective (fderiv ℝ g x)})=0)
    {f:(ℝ × E)→ ℝ × F} {U K:Set (ℝ × E)}
    (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U)
    (hfirst: ∀ z∈ U,(f z).1=z.1)
    (hK:IsCompact K) (hKU:K ⊆ U)
    (hcrit: ∀ z∈ K,¬ Function.Surjective (fderiv ℝ f z)):
    volume (f '' K)=0:=by
  have him:IsCompact (f '' K):=hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  apply Measure.measure_prod_null_of_ae_null him.measurableSet
  filter_upwards [] with a
  let g:E→ F:=fun x=>(f (a,x)).2
  let V:Set E:={x | (a,x)∈ U}
  have hV:IsOpen V:=hU.preimage (continuous_const.prodMk continuous_id)
  have hg:ContDiffOn ℝ ∞ g V:=
    (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx=>hx)).snd
  apply measure_mono_null _ (hsard g V hV hg)
  rintro y ⟨z,hz,heq⟩
  have ha:z.1=a:=(hfirst z (hKU hz)).symm.trans (congrArg Prod.fst heq)
  have hz':z=(a,z.2):=by ext <;> simp [ha]
  refine ⟨z.2,⟨?_,?_⟩,?_⟩
  · change (a,z.2)∈ U
    rw [← hz']
    exact hKU hz
  · apply ZRf hU hf hfirst a z.2
    · rw [← hz']; exact hKU hz
    · rw [← hz']; exact hcrit z hz
  · change (f (a,z.2)).2=y
    rw [← hz']
    exact congrArg Prod.snd heq
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
lemma zPt:IsOpen {K:E→L[ℝ] F | Function.Surjective K}:=by
  rw [isOpen_iff_mem_nhds]
  intro K hK
  obtain ⟨R,hR⟩:=K.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hK)
  let R':F→L[ℝ] E:=R.toContinuousLinearMap
  have hKR:K.comp R'=ContinuousLinearMap.id ℝ F:=by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun L:F→ₗ[ℝ] F=>L x) hR
  have hc:Continuous (fun L:E→L[ℝ] F=>L.comp R'):=continuous_id.clm_comp continuous_const
  have hn: ∀ᶠ L in 𝓝 K,IsUnit (L.comp R'):=by
    change (fun L:E→L[ℝ] F=>L.comp R') ⁻¹' {A | IsUnit A}∈ 𝓝 K
    apply hc.continuousAt.preimage_mem_nhds
    apply Units.isOpen.mem_nhds
    rw [hKR]
    exact isUnit_one
  filter_upwards [hn] with L hL
  obtain ⟨u,hu⟩:=hL
  intro y
  refine ⟨R' ((↑u⁻¹:F→L[ℝ] F) y),?_⟩
  have hval:L (R' ((↑u⁻¹:F→L[ℝ] F) y))=
      (↑u:F→L[ℝ] F) ((↑u⁻¹:F→L[ℝ] F) y):=by rw [hu]; rfl
  rw [hval]
  change ((u:F→L[ℝ] F) * (↑u⁻¹:F→L[ℝ] F)) y=y
  simp
lemma ZRH {f:E→ F} (hf:ContDiff ℝ ∞ f):
    IsClosed {x | ¬ Function.Surjective (fderiv ℝ f x)}:=
  (zPt.preimage (hf.continuous_fderiv (by simp))).isClosed_compl
end FS
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local instance XIQ:NormedAddCommGroup (E→L[ℝ] F):=inferInstance
local instance:NormedSpace ℝ (E→L[ℝ] F):=inferInstance
public def Zes:Set (F × (E→L[ℝ] F)):=
  {z | z.1≠ 0 ∨ Function.Surjective z.2}
lemma ZOh:IsOpen (Zes (E:=E) (F:=F)):=
  (isOpen_compl_singleton.preimage continuous_fst).union
    (zPt.preimage continuous_snd)
lemma ZpF {f:E→ F} (hf:ContDiff ℝ ∞ f)
    {K:Set E} (hK:IsCompact K)
    (hreg: ∀ x∈ K,f x=0→ Function.Surjective (fderiv ℝ f x)):
    ∃ ε > 0,∀ g:E→ F,
      (∀ x∈ K,‖g x-f x‖ < ε)→
      (∀ x∈ K,‖fderiv ℝ g x-fderiv ℝ f x‖ < ε)→
      ∀ x∈ K,g x=0→ Function.Surjective (fderiv ℝ g x):=by
  let J:E→ F × (E→L[ℝ] F):=fun x=>(f x,fderiv ℝ f x)
  have hJ:Continuous J:=hf.continuous.prodMk (hf.continuous_fderiv (by simp))
  have hsub:J '' K ⊆ Zes:=by
    rintro z ⟨x,hx,rfl⟩
    by_cases h:f x=0
    · exact Or.inr (hreg x hx h)
    · exact Or.inl h
  obtain ⟨ε,hε,hεsub⟩:=(hK.image hJ).exists_thickening_subset_open ZOh hsub
  refine ⟨ε,hε,?_⟩
  intro g hv hd x hx hgx
  have hdist:dist (g x,fderiv ℝ g x) (J x) < ε:=by
    rw [Prod.dist_eq]
    exact max_lt (by simpa only [J,dist_eq_norm] using hv x hx)
      (by simpa only [J,dist_eq_norm] using hd x hx)
  have hm:(g x,fderiv ℝ g x)∈ thickening ε (J '' K):=
    mem_thickening_iff.mpr ⟨J x,⟨x,hx,rfl⟩,hdist⟩
  rcases hεsub hm with h | h
  · exact False.elim (h hgx)
  · exact h
end FS
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local instance:NormedAddCommGroup (E→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (E→L[ℝ] ℝ):=inferInstance
local instance:NormedAddCommGroup (E→L[ℝ] F):=inferInstance
local instance:NormedSpace ℝ (E→L[ℝ] F):=inferInstance
lemma ZpZ {f:E→ F} {χ:E→ ℝ}
    (hf:ContDiff ℝ ∞ f) (hχ:ContDiff ℝ ∞ χ)
    {K:Set E} (hK:IsCompact K)
    (hreg: ∀ x∈ K,f x=0→ Function.Surjective (fderiv ℝ f x)):
    ∃ δ > 0,∀ a:F,‖a‖ < δ→ ∀ x∈ K,f x+χ x • a=0→
      Function.Surjective (fderiv ℝ (fun y=>f y+χ y • a) x):=by
  obtain ⟨ε,hε,hεreg⟩:=ZpF hf hK hreg
  obtain ⟨M₀,hM₀⟩:=hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨M₁,hM₁⟩:=hK.exists_bound_of_continuousOn (hχ.continuous_fderiv (by simp)).continuousOn
  let B:=max M₀ (max M₁ 0)+1
  have hB:0 < B:=by dsimp [B]; have:=le_max_right M₀ (max M₁ 0); have:=le_max_right M₁ 0; linarith
  refine ⟨ε/B,div_pos hε hB,?_⟩
  intro a ha
  have hab:B*‖a‖ < ε:=by
    simpa only [mul_comm] using (lt_div_iff₀ hB).mp ha
  apply hεreg (fun y=>f y+χ y • a)
  · intro x hx
    rw [add_sub_cancel_left,norm_smul]
    have hχB:‖χ x‖ ≤ B:=(hM₀ x hx).trans (by dsimp [B]; linarith [le_max_left M₀ (max M₁ 0)])
    exact (mul_le_mul_of_nonneg_right hχB (norm_nonneg a)).trans_lt hab
  · intro x hx
    have hd:=((hf.differentiable (by simp) x).hasFDerivAt.add
      ((hχ.differentiable (by simp) x).hasFDerivAt.smul_const a)).fderiv
    change ‖fderiv ℝ (f + fun y=>χ y • a) x-fderiv ℝ f x‖ < ε
    rw [hd,add_sub_cancel_left,ContinuousLinearMap.norm_smulRight_apply]
    have hχB:‖fderiv ℝ χ x‖ ≤ B:=(hM₁ x hx).trans (by
      dsimp [B]; linarith [le_max_right M₀ (max M₁ 0),le_max_left M₁ 0])
    exact (mul_le_mul_of_nonneg_right hχB (norm_nonneg a)).trans_lt hab
end FS
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance:NormedAddCommGroup (Base→L[ℝ] ℝ):=inferInstance
local instance:NormedSpace ℝ (Base→L[ℝ] ℝ):=inferInstance
lemma ZpY {f:Base→ PT 3} {χ:Base→ ℝ}
    (hf:ContDiff ℝ ∞ f) (hχ:ContDiff ℝ ∞ χ)
    {K:Set Base} (hK:IsCompact K)
    (hI: ∀ x∈ K,Function.Injective (fderiv ℝ f x)):
    ∃ δ > 0,∀ a:PT 3,‖a‖ < δ→ ∀ x∈ K,
      Function.Injective (fderiv ℝ (fun y=>f y+χ y • a) x):=by
  have hD:Continuous (fderiv ℝ f):=hf.continuous_fderiv (by simp)
  obtain ⟨ε,hε,hstable⟩:=zSP (hK.image hD)
    (by rintro L ⟨x,hx,rfl⟩; exact hI x hx)
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn (hχ.continuous_fderiv (by simp)).continuousOn
  let B:=max M 0+1
  have hB:0 < B:=by dsimp [B]; linarith [le_max_right M 0]
  refine ⟨ε/B,div_pos hε hB,?_⟩
  intro a ha x hx
  apply hstable (fderiv ℝ f x) ⟨x,hx,rfl⟩
  have hd:=((hf.differentiable (by simp) x).hasFDerivAt.add
    ((hχ.differentiable (by simp) x).hasFDerivAt.smul_const a)).fderiv
  change ‖fderiv ℝ (f + fun y=>χ y • a) x-fderiv ℝ f x‖ < ε
  rw [hd,add_sub_cancel_left,ContinuousLinearMap.norm_smulRight_apply]
  have hbound:‖fderiv ℝ χ x‖ ≤ B:=(hM x hx).trans (by dsimp [B]; linarith [le_max_left M 0])
  calc
    _≤ B*‖a‖ :=mul_le_mul_of_nonneg_right hbound (norm_nonneg a)
    _ < ε:=by simpa only [mul_comm] using (lt_div_iff₀ hB).mp ha
end FS
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zro
    {f:Base→ PT 3} {L:Base→L[ℝ] PT 3}
    {K:NNReal} (hK:0 < K) (hL:AntilipschitzWith K L)
    {S:Set Base} (hS:Convex ℝ S)
    (hf: ∀ x∈ S,DifferentiableAt ℝ f x)
    (hclose: ∀ x∈ S,‖fderiv ℝ f x-L‖ ≤ 1/(2*(K:ℝ))):
    Set.InjOn f S:=by
  intro x hx y hy he
  have hb:=hS.norm_image_sub_le_of_norm_fderiv_le' hf hclose hx hy
  have hl:=ZeroHomClass.bound_of_antilipschitz L hL (y-x)
  rw [he,sub_self,zero_sub,norm_neg] at hb
  have hKr:0 < (K:ℝ):=hK
  have hnum:(K:ℝ)*(1/(2*(K:ℝ)))=1/2:=by field_simp [ne_of_gt hKr]
  have hnorm:‖y-x‖ ≤ (1/2)*‖y-x‖ :=by
    calc
      ‖y-x‖ ≤ (K:ℝ)*‖L (y-x)‖ :=hl
      _≤ (K:ℝ)*((1/(2*(K:ℝ)))*‖y-x‖):=mul_le_mul_of_nonneg_left hb hKr.le
      _=(1/2)*‖y-x‖ :=by rw [← mul_assoc,hnum]
  have hz:y-x=0:=norm_eq_zero.mp (by linarith [norm_nonneg (y-x)])
  exact (sub_eq_zero.mp hz).symm
end FS
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public structure zkp (f:M→ PT 3) (p:M) where
  radius:ℝ
  radius_pos:0 < radius
  target:closedBall (chart p p) radius ⊆ (chart p).target
  K:NNReal
  K_pos:0 < K
  anti:AntilipschitzWith K (fderiv ℝ (f ∘ (chart p).symm) (chart p p))
  bound: ∀ y∈ closedBall (chart p p) radius,
    ‖fderiv ℝ (f ∘ (chart p).symm) y-fderiv ℝ (f ∘ (chart p).symm) (chart p p)‖ < 1/(4*(K:ℝ))
public def zkp.region {f:M→ PT 3} {p:M}
    (P:zkp f p):Set M:=
  (chart p).source ∩ (chart p) ⁻¹' ball (chart p p) P.radius
omit [IsManifold pM ∞ M] in
lemma zkp.zsQ {f:M→ PT 3} {p:M}
    (P:zkp f p):IsOpen P.region:=
  (chart p).isOpen_inter_preimage isOpen_ball
omit [IsManifold pM ∞ M] in
lemma zkp.ZEP {f:M→ PT 3} {p:M}
    (P:zkp f p):p∈ P.region:=by
  exact ⟨by simpa only [chart_source] using mem_chart_source Plane p,
    mem_ball_self P.radius_pos⟩
lemma Zw8 {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (p:M) (hi:Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)):
    Nonempty (zkp f p):=by
  have hp:p∈ (chart p).source:=by simpa only [chart_source] using mem_chart_source Plane p
  have hxp:=(chart p).map_source hp
  have hI:Function.Injective (fderiv ℝ (f ∘ (chart p).symm) (chart p p)):=by
    rw [zEc (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) p hxp,(chart p).left_inv hp]
    exact hi.comp ((zjK p).symm.mfderiv_injective hxp)
  obtain ⟨K,hK,hL⟩:=(fderiv ℝ (f ∘ (chart p).symm) (chart p p)).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hI)
  have hF:ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target:=
    (hf.comp_contMDiffOn (zd1 p)).contDiffOn
  have hD:=(hF.continuousOn_fderiv_of_isOpen (chart p).open_target (by simp)).continuousAt
    ((chart p).open_target.mem_nhds hxp)
  have hc: ∀ᶠ y in 𝓝 (chart p p),
      ‖fderiv ℝ (f ∘ (chart p).symm) y-fderiv ℝ (f ∘ (chart p).symm) (chart p p)‖ < 1/(4*(K:ℝ)):=by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hD) (1/(4*(K:ℝ))) (by positivity)
  obtain ⟨r,hr,hrb⟩:=Metric.mem_nhds_iff.mp
    (inter_mem ((chart p).open_target.mem_nhds hxp) hc)
  refine ⟨⟨r/2,half_pos hr,?_,K,hK,hL,?_⟩⟩
  · intro y hy
    exact (hrb (closedBall_subset_ball (by linarith:r/2 < r) hy)).1
  · intro y hy
    exact (hrb (closedBall_subset_ball (by linarith:r/2 < r) hy)).2
lemma zkp.zYS {f g:M→ PT 3} {p:M}
    (P:zkp f p)
    (hg:ContMDiff pM 𝓘(ℝ,PT 3) ∞ g)
    (hclose: ∀ y∈ closedBall (chart p p) P.radius,
      ‖fderiv ℝ (g ∘ (chart p).symm) y-fderiv ℝ (f ∘ (chart p).symm) y‖ < 1/(4*(P.K:ℝ))):
    InjOn g P.region:=by
  have hG:ContDiffOn ℝ ∞ (g ∘ (chart p).symm) (chart p).target:=
    (hg.comp_contMDiffOn (zd1 p)).contDiffOn
  have hi:InjOn (g ∘ (chart p).symm) (closedBall (chart p p) P.radius):=by
    apply Zro P.K_pos P.anti (convex_closedBall _ _)
    · intro x hx
      exact (hG.contDiffAt ((chart p).open_target.mem_nhds (P.target hx))).differentiableAt (by simp)
    · intro x hx
      calc
        _≤ ‖fderiv ℝ (g ∘ (chart p).symm) x-fderiv ℝ (f ∘ (chart p).symm) x‖+
            ‖fderiv ℝ (f ∘ (chart p).symm) x-fderiv ℝ (f ∘ (chart p).symm) (chart p p)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _≤ 1/(2*(P.K:ℝ)):=by
          have h1:=hclose x hx
          have h2:=P.bound x hx
          have hK:0 < (P.K:ℝ):=P.K_pos
          have he:1/(4*(P.K:ℝ))+1/(4*(P.K:ℝ))=1/(2*(P.K:ℝ)):=by ring
          linarith
  intro x hx y hy he
  apply (chart p).injOn hx.1 hy.1
  apply hi (ball_subset_closedBall hx.2) (ball_subset_closedBall hy.2)
  simpa only [Function.comp_apply,(chart p).left_inv hx.1,(chart p).left_inv hy.1] using he
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zXd {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {B:Set M} (hB:IsCompact B)
    (hI: ∀ x∈ B,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)):
    ∃ (P: ∀ x:B,zkp f x.val) (s:Finset B),
      B ⊆ ⋃ x∈ s,(P x).region:=by
  classical
  let P: ∀ x:B,zkp f x.val:=fun x=>
    Classical.choice (Zw8 hf x.val (hI x x.property))
  have hcover:B ⊆ ⋃ x:B,(P x).region:=
    fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,(P ⟨x,hx⟩).ZEP⟩
  obtain ⟨s,hs⟩:=hB.elim_finite_subcover (fun x=>(P x).region)
    (fun x=>(P x).zsQ) hcover
  exact ⟨P,s,hs⟩
end FS
end SR
end
section
open Set Filter Manifold Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M]
lemma Zpi {f:M→ PT 3} (hf:Continuous f)
    (χ:M→ ℝ) (hχ: ∀ x,χ x∈ Icc 0 1)
    {K:Set (M × M)} (hK:IsCompact K) (havoid: ∀ z∈ K,f z.1≠ f z.2):
    ∃ δ > 0,∀ a:PT 3,‖a‖ < δ→ ∀ z∈ K,
      zc3 f χ a z.1≠ zc3 f χ a z.2:=by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,by norm_num,by simp⟩
  have hc:Continuous (fun z:M × M=>‖f z.1-f z.2‖):=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).norm
  obtain ⟨z,hz,hmin⟩:=hK.exists_isMinOn hne hc.continuousOn
  have hpos:0 < ‖f z.1-f z.2‖ :=norm_pos_iff.mpr (sub_ne_zero.mpr (havoid z hz))
  refine ⟨_,hpos,?_⟩
  intro a ha w hw heq
  change f w.1+χ w.1 • a=f w.2+χ w.2 • a at heq
  have hd:f w.1-f w.2=(χ w.2-χ w.1) • a:=by
    calc
      f w.1-f w.2=(f w.1+χ w.1 • a)-(f w.2+χ w.1 • a):=by abel
      _=(f w.2+χ w.2 • a)-(f w.2+χ w.1 • a):=by rw [heq]
      _=(χ w.2-χ w.1) • a:=by module
  have hb: |χ w.2-χ w.1| ≤ 1:=abs_le.mpr ⟨by linarith [(hχ w.1).2,(hχ w.2).1],
    by linarith [(hχ w.1).1,(hχ w.2).2]⟩
  have hnorm:‖f w.1-f w.2‖ ≤ ‖a‖ :=by
    rw [hd,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg a)).trans_eq (one_mul _)
  exact (not_lt_of_ge (hmin hw)) (hnorm.trans_lt ha)
variable [T2Space M]
lemma ZoR {f:M→ PT 3} (hf:Continuous f)
    (χ:M→ ℝ) (hχ: ∀ x,χ x∈ Icc 0 1)
    {K:Set (M × M)} (hK:IsCompact K) {S:Set M} (hS:S.Finite)
    (havoid: ∀ z∈ K,z.1∈ S ∨ z.2∈ S→ f z.1≠ f z.2):
    ∃ δ > 0,∀ a:PT 3,‖a‖ < δ→ ∀ z∈ K,
      z.1∈ S ∨ z.2∈ S→ zc3 f χ a z.1≠ zc3 f χ a z.2:=by
  have hclosed:IsClosed {z:M × M | z.1∈ S ∨ z.2∈ S}:=
    (hS.isClosed.preimage continuous_fst).union (hS.isClosed.preimage continuous_snd)
  obtain ⟨δ,hδ,hstable⟩:=Zpi hf χ hχ
    (hK.inter_right hclosed) (fun z hz=>havoid z hz.1 hz.2)
  exact ⟨δ,hδ,fun a ha z hz hS=>hstable a ha z ⟨hz,hS⟩⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma ZnQ {ι:Type*} [Fintype ι]
    (A:ι→ Set M) (hA: ∀ i,IsClosed (A i)) (hdis:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (p q:M) (hpq:p≠ q) (hpair: ∀ i,¬ (p∈ A i∧q∈ A i)):
    ∃ χ:M→ ℝ,ContMDiff pM 𝓘(ℝ) ∞ χ∧
      (∀ x,χ x∈ Icc 0 1)∧χ=ᶠ[𝓝 p] (fun _=>1)∧
      χ=ᶠ[𝓝 q] (fun _=>0)∧ ∀ i,
      (χ=ᶠ[𝓝ˢ (A i)] (fun _=>0)) ∨ (χ=ᶠ[𝓝ˢ (A i)] (fun _=>1)):=by
  classical
  let B₀:Set M:={q} ∪ ⋃ i,if p∈ A i then ∅ else A i
  let B₁:Set M:={p} ∪ ⋃ i,if p∈ A i then A i else ∅
  have hB₀:IsClosed B₀:=isClosed_singleton.union (isClosed_iUnion_of_finite fun i=>by
    split_ifs <;> first | exact isClosed_empty | exact hA i)
  have hB₁:IsClosed B₁:=isClosed_singleton.union (isClosed_iUnion_of_finite fun i=>by
    split_ifs <;> first | exact isClosed_empty | exact hA i)
  have hBdis:Disjoint B₀ B₁:=by
    apply Set.disjoint_left.mpr
    intro x hx₀ hx₁
    rcases hx₀ with hxq | hx₀
    · have hx:x=q:=mem_singleton_iff.mp hxq
      subst x
      rcases hx₁ with hqp | hx₁
      · exact hpq (mem_singleton_iff.mp hqp).symm
      · obtain ⟨i,hi⟩:=mem_iUnion.mp hx₁
        split_ifs at hi with hp
        · exact hpair i ⟨hp,hi⟩
        · exact hi
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx₀
      split_ifs at hi with hpi
      · exact hi
      rcases hx₁ with hxp | hx₁
      · exact hpi ((mem_singleton_iff.mp hxp) ▸ hi)
      · obtain ⟨j,hj⟩:=mem_iUnion.mp hx₁
        split_ifs at hj with hpj
        · by_cases hij:i=j
          · subst j; exact hpi hpj
          · exact Set.disjoint_left.mp (hdis hij) hi hj
        · exact hj
  obtain ⟨χ,hχ0,hχ1,hχr⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
    pM hB₀ hB₁ hBdis (n:=(⊤ :ℕ∞))
  have hpB:p∈ B₁:=Or.inl (mem_singleton p)
  have hqB:q∈ B₀:=Or.inl (mem_singleton q)
  refine ⟨χ,χ.contMDiff,hχr,
    hχ1.filter_mono (nhds_le_nhdsSet hpB),
    hχ0.filter_mono (nhds_le_nhdsSet hqB),?_⟩
  intro i
  by_cases hp:p∈ A i
  · apply Or.inr
    apply hχ1.filter_mono
    apply nhdsSet_mono
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨i,by simpa [hp] using hx⟩)
  · apply Or.inl
    apply hχ0.filter_mono
    apply nhdsSet_mono
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨i,by simpa [hp] using hx⟩)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma zG3 {f:M→ W}
    (hf:ContMDiff pM 𝓘(ℝ,W) ∞ f) (p:M)
    {K:Set M} (hK:IsCompact K) (hKp:K ⊆ (chart p).source):
    ∃ F:Base→ W,ContDiff ℝ ∞ F∧EqOn f (F ∘ chart p) K:=by
  have hlocal:ContDiffOn ℝ ∞ (f ∘ (chart p).symm) (chart p).target:=
    (hf.comp_contMDiffOn (zd1 p)).contDiffOn
  have hKc:IsCompact ((chart p) '' K):=
    hK.image_of_continuousOn ((chart p).continuousOn.mono hKp)
  have hKT:(chart p) '' K ⊆ (chart p).target:=by
    rintro z ⟨x,hx,rfl⟩
    exact (chart p).map_source (hKp hx)
  obtain ⟨U,hU,hKU,hUT,F,hF,hFF⟩:=zax.zfT
    hKc (chart p).open_target hKT hlocal
  refine ⟨F,hF,?_⟩
  intro x hx
  change f x=F (chart p x)
  rw [hFF (hKU ⟨x,hx,rfl⟩)]
  change f x=f ((chart p).symm (chart p x))
  rw [(chart p).left_inv (hKp hx)]
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
lemma Zfc (hdimEF:Module.finrank ℝ E=Module.finrank ℝ F + 1)
    (K:E→L[ℝ] ℝ)
    (hK:Function.Surjective K):
    ∃ ℓ:E→L[ℝ] F,Function.Bijective (K.prod ℓ):=by
  have hdim:Module.finrank ℝ K.ker=Module.finrank ℝ F:=by
    have h:=K.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hK,finrank_top] at h
    simp only [Module.finrank_self] at h
    omega
  let e:K.ker ≃L[ℝ] F:=ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨P,hP⟩:=K.ker.exists_isCompl
  let π:E→L[ℝ] K.ker:=(K.ker.projectionOnto P hP).toContinuousLinearMap
  let ℓ:E→L[ℝ] F:=e.toContinuousLinearMap.comp π
  have hzero (x:E) (hx:K x=0) (hℓ:ℓ x=0):x=0:=by
    have hmem:x∈ K.ker:=hx
    have hπ:π x=⟨x,hmem⟩:=by
      exact Submodule.projectionOnto_apply_of_mem_left hP hmem
    have he:e (⟨x,hmem⟩:K.ker)=e 0:=by
      simpa only [ℓ,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hπ,map_zero] using hℓ
    exact congrArg Subtype.val (e.injective he)
  have hi:Function.Injective (K.prod ℓ):=by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
  refine ⟨ℓ,hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(K.prod ℓ).toLinearMap) _).mp hi
  simpa [add_comm] using hdimEF
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
lemma ZP3 (hdimEF:Module.finrank ℝ E=Module.finrank ℝ F + 1)
    {f:E→ ℝ}
    (hf:ContDiff ℝ ∞ f) (p:E)
    (hsurj:Function.Surjective (fderiv ℝ f p)):
    ∃ e:OpenPartialHomeomorph E (ℝ × F),p∈ e.source∧
      (∀ x,(e x).1=f x)∧ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=by
  obtain ⟨ℓ,hℓ⟩:=Zfc hdimEF (fderiv ℝ f p) hsurj
  let L:=ContinuousLinearEquiv.ofBijective ((fderiv ℝ f p).prod ℓ)
    (LinearMap.ker_eq_bot.mpr hℓ.1) (LinearMap.range_eq_top.mpr hℓ.2)
  let g:E→ ℝ × F:=fun x=>(f x,ℓ x)
  have hg:ContDiff ℝ ∞ g:=hf.prodMk ℓ.contDiff
  have hd:HasFDerivAt g L.toContinuousLinearMap p:=
    (hf.differentiable (by simp) p).hasFDerivAt.prodMk ℓ.hasFDerivAt
  let e₀:=hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  let W:Set E:={x | IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g x))}
  have hcont:Continuous (fun x=>L.symm.toContinuousLinearMap.comp (fderiv ℝ g x)):=
    continuous_const.clm_comp (hg.continuous_fderiv (by simp))
  have hW:IsOpen W:=Units.isOpen.preimage hcont
  have hpW:p∈ W:=by
    change IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g p))
    rw [hd.fderiv]
    have heq:L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=
        ContinuousLinearMap.id ℝ E:=by
      apply ContinuousLinearMap.ext
      intro v
      exact L.symm_apply_apply v
    rw [heq]
    exact isUnit_one
  let e:=e₀.restrOpen W hW
  have he:(e:E→ ℝ × F)=g:=rfl
  refine ⟨e,⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),hpW⟩,
    (fun _=>rfl),?_,?_⟩
  · simpa only [he] using hg
  · intro y hy
    have hunit:IsUnit (L.symm.toContinuousLinearMap.comp (fderiv ℝ g (e.symm y))):=
      (e.map_target hy).2
    obtain ⟨u,hu⟩:=hunit
    let D:=(ContinuousLinearEquiv.ofUnit u).trans L
    have heq:D.toContinuousLinearMap=fderiv ℝ g (e.symm y):=by
      apply ContinuousLinearMap.ext
      intro v
      change L ((u:E→L[ℝ] E) v)=_
      rw [hu]
      exact L.apply_symm_apply _
    have hdy:HasFDerivAt e D.toContinuousLinearMap (e.symm y):=by
      rw [he,heq]
      exact (hg.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hg.contDiffAt)).contDiffWithinAt
end FS
end SR
end
section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E H G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G] [SFinite (volume:Measure G)]
lemma ZOi
    (hdim:Module.finrank ℝ E=Module.finrank ℝ H + 1)
    (hsard: ∀ (g:H→ G) (V:Set H),IsOpen V→ ContDiffOn ℝ ∞ g V→
      volume (g '' {x | x∈ V∧ ¬ Function.Surjective (fderiv ℝ g x)})=0)
    {f:E→ ℝ × G} (hf:ContDiff ℝ ∞ f) (p:E)
    (hn:fderiv ℝ (fun x=>(f x).1) p≠ 0):
    ∃ U:Set E,IsOpen U∧p∈ U∧
      volume (f '' ({x | ¬ Function.Surjective (fderiv ℝ f x)} ∩ U))=0:=by
  have hs:Function.Surjective (fderiv ℝ (fun x=>(f x).1) p):=
    surjective_of_nonzero_of_finrank_eq_one (by simp:Module.finrank ℝ ℝ=1)
      (show (fderiv ℝ (fun x=>(f x).1) p).toLinearMap≠ 0 from
        fun h=>hn (by ext v; exact congrArg (fun L=>L v) h))
  obtain ⟨e,hpe,he,hec,hei⟩:=ZP3 hdim hf.fst p hs
  obtain ⟨r,hr,hrsub⟩:=nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds hpe)
  let C:={x | ¬ Function.Surjective (fderiv ℝ f x)}
  let K:=C ∩ closedBall p r
  have hK:IsCompact K:=(isCompact_closedBall p r).inter_left (ZRH hf)
  let ψ:(ℝ × H)→ ℝ × G:=f ∘ e.symm
  have hψ:ContDiffOn ℝ ∞ ψ e.target:=hf.comp_contDiffOn hei
  have hψfirst (z:ℝ × H) (hz:z∈ e.target):(ψ z).1=z.1:=by
    change (f (e.symm z)).1=z.1
    rw [← he,e.right_inv hz]
  have hKe:IsCompact (e '' K):=hK.image hec.continuous
  have hKeT:e '' K ⊆ e.target:=by
    rintro z ⟨x,hx,rfl⟩
    exact e.map_source (hrsub hx.2)
  have hcrit (z:ℝ × H) (hz:z∈ e '' K):
      ¬ Function.Surjective (fderiv ℝ ψ z):=by
    rcases hz with ⟨x,hx,rfl⟩
    have hxS:=hrsub hx.2
    have heinv:=(hei.contDiffAt (e.open_target.mem_nhds (e.map_source hxS))).differentiableAt (by simp)
    have hd:=((hf.differentiable (by simp) (e.symm (e x))).hasFDerivAt.comp (e x) heinv.hasFDerivAt).fderiv
    rw [e.left_inv hxS] at hd
    intro hsurj
    apply hx.1
    intro y
    obtain ⟨v,hv⟩:=hsurj y
    rw [hd] at hv
    exact ⟨fderiv ℝ e.symm (e x) v,hv⟩
  have hnul:volume (ψ '' (e '' K))=0:=
    ZSC hsard e.open_target hψ hψfirst hKe hKeT hcrit
  have heq:ψ '' (e '' K)=f '' K:=by
    rw [← image_comp]
    apply image_congr
    intro x hx
    exact congrArg f (e.left_inv (hrsub hx.2))
  rw [heq] at hnul
  refine ⟨ball p r,isOpen_ball,mem_ball_self hr,measure_mono_null (image_mono ?_) hnul⟩
  intro x hx
  exact ⟨hx.1,ball_subset_closedBall hx.2⟩
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
lemma ZTY (hdim:Module.finrank ℝ F=Module.finrank ℝ G + 1)
    (D:E→L[ℝ] F) (hD:D≠ 0):
    ∃ e:F ≃L[ℝ] (ℝ × G),(ContinuousLinearMap.fst ℝ ℝ G).comp
      (e.toContinuousLinearMap.comp D)≠ 0:=by
  obtain ⟨v,hv⟩:=DFunLike.ne_iff.mp hD
  obtain ⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_eq_one ℝ (show D v≠ 0 by simpa using hv)
  let L:F→L[ℝ] ℝ:=ℓ.toContinuousLinearMap
  have hL:Function.Surjective L:=by
    intro t
    refine ⟨t • D v,?_⟩
    change ℓ (t • D v)=t
    rw [map_smul,hℓ,smul_eq_mul,mul_one]
  obtain ⟨R,hR⟩:=Zfc hdim L hL
  let e:=ContinuousLinearEquiv.ofBijective (L.prod R)
    (LinearMap.ker_eq_bot.mpr hR.1) (LinearMap.range_eq_top.mpr hR.2)
  refine ⟨e,?_⟩
  intro hzero
  have hh:=congrArg (fun A:E→L[ℝ] ℝ=>A v) hzero
  change L (D v)=0 at hh
  have hh':L (D v)=1:=hℓ
  linarith
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace SR
namespace FS
variable {E H F G:Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume:Measure F)]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume:Measure G)]
lemma Ze8
    (hdomain:Module.finrank ℝ E=Module.finrank ℝ H + 1)
    (htarget:Module.finrank ℝ F=Module.finrank ℝ G + 1)
    (hsmall:(Module.finrank ℝ E:ℝ≥0∞)/2 < Module.finrank ℝ F)
    (hsard: ∀ (g:H→ G) (V:Set H),IsOpen V→ ContDiffOn ℝ ∞ g V→
      volume (g '' {x | x∈ V∧ ¬ Function.Surjective (fderiv ℝ g x)})=0)
    {f:E→ F} (hf:ContDiff ℝ ∞ f):
    volume (f '' {x | ¬ Function.Surjective (fderiv ℝ f x)})=0:=by
  let C:Set E:={x | ¬ Function.Surjective (fderiv ℝ f x)∧fderiv ℝ f x≠ 0}
  have hC:volume (f '' C)=0:=by
    apply zMN
    intro p hp
    obtain ⟨e,he⟩:=ZTY htarget (fderiv ℝ f p) hp.2
    let g:E→ ℝ × G:=e ∘ f
    have hg:ContDiff ℝ ∞ g:=e.contDiff.comp hf
    have hd (x:E):fderiv ℝ g x=e.toContinuousLinearMap.comp (fderiv ℝ f x):=
      (e.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    have hgp:fderiv ℝ (fun x=>(g x).1) p≠ 0:=by
      rw [fderiv.fst (hg.differentiable (by simp) p),hd]
      exact he
    obtain ⟨U,hU,hpU,hnull⟩:=ZOi hdomain hsard hg p hgp
    have hbad (x:E) (hx: ¬ Function.Surjective (fderiv ℝ f x)):
        ¬ Function.Surjective (fderiv ℝ g x):=by
      intro hs
      apply hx
      intro y
      obtain ⟨v,hv⟩:=hs (e y)
      rw [hd] at hv
      exact ⟨v,e.injective hv⟩
    have him:volume (e '' (f '' (C ∩ U)))=0:=by
      apply measure_mono_null _ hnull
      rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,⟨hbad x hx.1.1,hx.2⟩,rfl⟩
    refine ⟨U,hU,hpU,?_⟩
    let:Measure.IsAddHaarMeasure (volume:Measure (ℝ × G)):=by
      change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure G))
      exact Measure.prod.instIsAddHaarMeasure _ _
    have hh:=zZH e.symm (volume:Measure (ℝ × G)) (volume:Measure F) him
    simpa only [e.symm_image_image] using hh
  have hzero:=Zzc volume hf hsmall
  apply measure_mono_null (image_mono (show {x | ¬ Function.Surjective (fderiv ℝ f x)} ⊆
      {x | fderiv ℝ f x=0} ∪ C from ?_))
  · rw [image_union]
    exact measure_union_null hzero hC
  · intro x hx
    by_cases h:fderiv ℝ f x=0
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace SR
namespace FS
open JP (Base)
lemma ZUT {f:(Fin 3→ ℝ)→ ℝ × ℝ}
    (hf:ContDiff ℝ ∞ f):
    volume (f '' {x | ¬ Function.Surjective (fderiv ℝ f x)})=0:=by
  apply Ze8 (H:=Base) (G:=ℝ) (by simp [Base]) (by simp) ?_
    (fun _ _ hV hg=>ZP5 hV hg) hf
  simp only [Module.finrank_fin_fun,Module.finrank_prod,Module.finrank_self]
  norm_num only [Nat.cast_add,Nat.cast_one]
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num:(2:ℝ≥0∞)≠ 0)) (Or.inl (by simp))]
  norm_num
lemma ZUU {f:(Fin 3→ ℝ)→ ℝ × ℝ}
    {U:Set (Fin 3→ ℝ)} (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U):
    volume (f '' {x | x∈ U∧ ¬ Function.Surjective (fderiv ℝ f x)})=0:=
  zL5 volume (fun _ hf=>ZUT hf) hU hf
lemma ZHE {f:(Base × Base)→ PT 3}
    (hf:ContDiff ℝ ∞ f):
    volume (f '' {x | ¬ Function.Surjective (fderiv ℝ f x)})=0:=by
  apply Ze8 (H:=Fin 3→ ℝ) (G:=ℝ × ℝ)
    (by simp [Base]) (by simp [PT]) ?_
    (fun _ _ hV hg=>ZUU hV hg) hf
  have hE:Module.finrank ℝ (Base × Base)=4:=by simp [Base]
  have hF:Module.finrank ℝ (PT 3)=3:=by simp [PT]
  rw [hE,hF]
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num:(2:ℝ≥0∞)≠ 0)) (Or.inl (by simp))]
  norm_num
lemma Zbu {f:(Base × Base)→ PT 3}
    {U:Set (Base × Base)} (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U):
    volume (f '' {x | x∈ U∧ ¬ Function.Surjective (fderiv ℝ f x)})=0:=
  zL5 volume (fun _ hf=>ZHE hf) hU hf
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
public structure zkq (p q:M) where
  χ:M→ ℝ
  smooth:ContMDiff pM 𝓘(ℝ) ∞ χ
  bounds: ∀ x,χ x∈ Icc 0 1
  U:Set M
  V:Set M
  openU:IsOpen U
  openV:IsOpen V
  memU:p∈ U
  memV:q∈ V
  sourceU:closure U ⊆ (chart p).source
  sourceV:closure V ⊆ (chart q).source
  oneOn:EqOn χ 1 U
  zeroOn:EqOn χ 0 V
lemma zKR {ι:Type*} [Fintype ι]
    (A:ι→ Set M) (hA: ∀ i,IsClosed (A i)) (hdis:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (p q:M) (hpq:p≠ q) (hpair: ∀ i,¬ (p∈ A i∧q∈ A i)):
    ∃ P:zkq p q,∀ i,
      (P.χ=ᶠ[𝓝ˢ (A i)] (fun _=>0)) ∨ (P.χ=ᶠ[𝓝ˢ (A i)] (fun _=>1)):=by
  obtain ⟨χ,hχ,hχbounds,hpχ,hqχ,hAχ⟩:=ZnQ A hA hdis p q hpq hpair
  obtain ⟨Wp,hχWp,hWp,hpWp⟩:=_root_.mem_nhds_iff.mp hpχ
  obtain ⟨Wq,hχWq,hWq,hqWq⟩:=_root_.mem_nhds_iff.mp hqχ
  have hpS:p∈ (chart p).source:=by simpa only [chart_source] using mem_chart_source Plane p
  have hqS:q∈ (chart q).source:=by simpa only [chart_source] using mem_chart_source Plane q
  have hpO:({p}:Set M) ⊆ Wp ∩ (chart p).source:=singleton_subset_iff.mpr ⟨hpWp,hpS⟩
  have hqO:({q}:Set M) ⊆ Wq ∩ (chart q).source:=singleton_subset_iff.mpr ⟨hqWq,hqS⟩
  obtain ⟨U,hU,hpU,hclU⟩:=(isCompact_singleton (x:=p)).exists_isOpen_closure_subset
    ((hWp.inter (chart p).open_source).mem_nhdsSet.mpr hpO)
  obtain ⟨V,hV,hqV,hclV⟩:=(isCompact_singleton (x:=q)).exists_isOpen_closure_subset
    ((hWq.inter (chart q).open_source).mem_nhdsSet.mpr hqO)
  refine ⟨{
    χ:=χ
    smooth:=hχ
    bounds:=hχbounds
    U:=U
    V:=V
    openU:=hU
    openV:=hV
    memU:=hpU (mem_singleton p)
    memV:=hqV (mem_singleton q)
    sourceU:=fun x hx=>(hclU hx).2
    sourceV:=fun x hx=>(hclV hx).2
    oneOn:=fun x hx=>hχWp ((hclU (subset_closure hx)).1)
    zeroOn:=fun x hx=>hχWq ((hclV (subset_closure hx)).1)
  },hAχ⟩
end FS
end SR
end
section
open Set Filter
open scoped Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M]
public def zgV (A:ι→ Set M) (f g:M→ PT 3):Prop:=
  ∀ i,∃ c:PT 3,g=ᶠ[𝓝ˢ (A i)] (fun x=>f x+c)
lemma zXK (A:ι→ Set M) (f:M→ PT 3):
    zgV A f f:=by
  intro i
  exact ⟨0,Filter.Eventually.of_forall fun _=>(add_zero _).symm⟩
lemma zgV.trans {A:ι→ Set M} {f g h:M→ PT 3}
    (hfg:zgV A f g) (hgh:zgV A g h):
    zgV A f h:=by
  intro i
  obtain ⟨a,ha⟩:=hfg i
  obtain ⟨b,hb⟩:=hgh i
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with x hax hbx
  rw [hbx,hax,add_assoc]
lemma zXL {A:ι→ Set M} {χ:M→ ℝ}
    (hχ: ∀ i,(χ=ᶠ[𝓝ˢ (A i)] (fun _=>0)) ∨ (χ=ᶠ[𝓝ˢ (A i)] (fun _=>1)))
    (f:M→ PT 3) (a:PT 3):
    zgV A f (zc3 f χ a):=by
  intro i
  rcases hχ i with h0 | h1
  · refine ⟨0,?_⟩
    filter_upwards [h0] with x hx
    simp only [zc3,hx,zero_smul]
  · refine ⟨a,?_⟩
    filter_upwards [h1] with x hx
    simp only [zc3,hx,one_smul]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZFl {f g:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {x:M} {a:PT 3} (he:g=ᶠ[𝓝 x] (fun y=>f y+a)):
    mfderiv pM 𝓘(ℝ,PT 3) g x=
      mfderiv pM 𝓘(ℝ,PT 3) f x:=by
  rw [he.mfderiv_eq]
  apply ContinuousLinearMap.ext
  intro v
  change (mfderiv pM 𝓘(ℝ,PT 3) (f + fun _=>a) x) v=_
  rw [mfderiv_add ((hf x).mdifferentiableAt (by simp)) mdifferentiableAt_const,mfderiv_const]
  change (mfderiv pM 𝓘(ℝ,PT 3) f x) v+0=_
  exact add_zero _
lemma zgV.mfderiv_eq {A:ι→ Set M} {f g:M→ PT 3}
    (h:zgV A f g)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (i:ι) {x:M} (hx:x∈ A i):
    mfderiv pM 𝓘(ℝ,PT 3) g x=
      mfderiv pM 𝓘(ℝ,PT 3) f x:=by
  obtain ⟨a,ha⟩:=h i
  exact ZFl hf (ha.filter_mono (nhds_le_nhdsSet hx))
lemma zXN {A:ι→ Set M} {B:Set M}
    (hcover:B ∪ ⋃ i,A i=univ) {f g:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (h:zgV A f g)
    (hIf: ∀ x∈ B,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))
    (hIg: ∀ x∈ B,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)):
    ∀ x,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)↔
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x):=by
  intro x
  have hx:x∈ B ∪ ⋃ i,A i:=by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact iff_of_true (hIg x hx) (hIf x hx)
  · obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    rw [h.mfderiv_eq hf i hi]
    exact Iff.rfl
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zjD (f:M→ PT 3):Set (M × M):=
  {z | f z.1≠ f z.2 ∨ Function.Surjective (zcX f z.1 z.2)}
lemma Zer {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f):
    IsOpen (zjD f):=by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with hz | hz
  · have ho:IsOpen {w:M × M | f w.1≠ f w.2}:=
      (isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)).isOpen_compl
    exact mem_of_superset (ho.mem_nhds hz) fun w hw=>Or.inl hw
  · obtain ⟨U,F,hU,hzU,hUs,hF,heF⟩:=zmk hf z.1
    obtain ⟨V,G,hV,hzV,hVs,hG,heG⟩:=zmk hf z.2
    let H:Base × Base→ PT 3:=fun w=>F w.1-G w.2
    have hH:ContDiff ℝ ∞ H:=(hF.comp contDiff_fst).sub (hG.comp contDiff_snd)
    have hsurj:Function.Surjective (fderiv ℝ H (chart z.1 z.1,chart z.2 z.2)):=
      (zq1 z.1 z.2 (hUs hzU) (hVs hzV) hF hG
        (heF.eventuallyEq_of_mem (hU.mem_nhds hzU))
        (heG.eventuallyEq_of_mem (hV.mem_nhds hzV))).mp hz
    have hc:ContinuousAt (fun w:M × M=>(chart z.1 w.1,chart z.2 w.2)) z:=
      ((chart z.1).continuousAt (hUs hzU)).comp continuousAt_fst |>.prodMk
        (((chart z.2).continuousAt (hVs hzV)).comp continuousAt_snd)
    have hn: ∀ᶠ w:M × M in 𝓝 z,
        Function.Surjective (fderiv ℝ H (chart z.1 w.1,chart z.2 w.2)):=
      hc.eventually (((zPt).preimage
        (hH.continuous_fderiv (by simp))).mem_nhds hsurj)
    filter_upwards [(hU.prod hV).mem_nhds ⟨hzU,hzV⟩,hn] with w hw hs
    right
    exact (zq1 z.1 z.2 (hUs hw.1) (hVs hw.2) hF hG
      (heF.eventuallyEq_of_mem (hU.mem_nhds hw.1))
      (heG.eventuallyEq_of_mem (hV.mem_nhds hw.2))).mpr hs
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] [ChartedSpace Plane M] in
lemma zgV.zSD {A:ι→ Set M} {f g:M→ PT 3}
    (h:zgV A f g) (i:ι) {x y:M} (hx:x∈ A i) (hy:y∈ A i):
    g x=g y↔f x=f y:=by
  obtain ⟨a,ha⟩:=h i
  have hxg:=(ha.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have hyg:=(ha.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
  change g x=f x+a at hxg
  change g y=f y+a at hyg
  rw [hxg,hyg,add_left_inj]
omit [IsManifold pM ∞ M] in
lemma zgV.Zbt {A:ι→ Set M} {f g:M→ PT 3}
    (h:zgV A f g)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (i:ι) {x y:M} (hx:x∈ A i) (hy:y∈ A i):
    zcX g x y=zcX f x y:=by
  unfold zcX
  rw [h.mfderiv_eq hf i hx,h.mfderiv_eq hf i hy]
  rfl
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZTE (p q:M)
    {f:M→ PT 3} {χ:M→ ℝ}
    {F G:Base→ PT 3} {ρ σ:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    (hρ:ContDiff ℝ ∞ ρ) (hσ:ContDiff ℝ ∞ σ)
    {U V:Set M} (hU:IsOpen U) (hV:IsOpen V)
    (hUp:U ⊆ (chart p).source) (hVq:V ⊆ (chart q).source)
    (heF:EqOn f (F ∘ chart p) U) (heG:EqOn f (G ∘ chart q) V)
    (heρ:EqOn χ (ρ ∘ chart p) U) (heσ:EqOn χ (σ ∘ chart q) V)
    {K:Set (M × M)} (hK:IsCompact K) (hKU:K ⊆ U ×ˢ V)
    (hreg: ∀ z∈ K,f z.1=f z.2→ Function.Surjective (zcX f z.1 z.2)):
    ∃ δ > 0,∀ a:PT 3,‖a‖ < δ→ ∀ z∈ K,
      zc3 f χ a z.1=zc3 f χ a z.2→
      Function.Surjective (zcX (zc3 f χ a) z.1 z.2):=by
  let κ:M × M→ Base × Base:=fun z=>(chart p z.1,chart q z.2)
  let D:Base × Base→ PT 3:=fun z=>F z.1-G z.2
  let c:Base × Base→ ℝ:=fun z=>ρ z.1-σ z.2
  have hDc:ContDiff ℝ ∞ D:=(hF.comp contDiff_fst).sub (hG.comp contDiff_snd)
  have hcc:ContDiff ℝ ∞ c:=(hρ.comp contDiff_fst).sub (hσ.comp contDiff_snd)
  have hκ:ContinuousOn κ K:=by
    intro z hz
    exact (((chart p).continuousAt (hUp (hKU hz).1)).comp continuous_fst.continuousAt).prodMk
      (((chart q).continuousAt (hVq (hKU hz).2)).comp continuous_snd.continuousAt) |>.continuousWithinAt
  have hKc:IsCompact (κ '' K):=hK.image_of_continuousOn hκ
  have hregc: ∀ w∈ κ '' K,D w=0→ Function.Surjective (fderiv ℝ D w):=by
    rintro w ⟨z,hz,rfl⟩ hw
    have hzU:=(hKU hz).1
    have hzV:=(hKU hz).2
    have hv:f z.1=f z.2:=by
      rw [heF hzU,heG hzV]
      exact sub_eq_zero.mp hw
    exact (zq1 p q (hUp hzU) (hVq hzV) hF hG
      (heF.eventuallyEq_of_mem (hU.mem_nhds hzU))
      (heG.eventuallyEq_of_mem (hV.mem_nhds hzV))).mp (hreg z hz hv)
  obtain ⟨δ,hδ,hstable⟩:=ZpZ hDc hcc hKc hregc
  refine ⟨δ,hδ,?_⟩
  intro a ha z hz hval
  have hzU:=(hKU hz).1
  have hzV:=(hKU hz).2
  apply (ZTL p q (hUp hzU) (hVq hzV) hF hG hρ hσ
    (heF.eventuallyEq_of_mem (hU.mem_nhds hzU))
    (heG.eventuallyEq_of_mem (hV.mem_nhds hzV))
    (heρ.eventuallyEq_of_mem (hU.mem_nhds hzU))
    (heσ.eventuallyEq_of_mem (hV.mem_nhds hzV)) a).mpr
  apply hstable a ha (κ z) ⟨z,hz,rfl⟩
  change (F (chart p z.1)-G (chart q z.2))+(ρ (chart p z.1)-σ (chart q z.2)) • a=0
  have hf1:=heF hzU
  have hf2:=heG hzV
  have hχ1:=heρ hzU
  have hχ2:=heσ hzV
  change f z.1+χ z.1 • a=f z.2+χ z.2 • a at hval
  rw [hf1,hf2,hχ1,hχ2] at hval
  rw [sub_smul]
  calc
    _=(F (chart p z.1)+ρ (chart p z.1) • a)-
      (G (chart q z.2)+σ (chart q z.2) • a):=by abel
    _=0:=sub_eq_zero.mpr hval
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma zTi
    {f:M→ PT 3} {χ:M→ ℝ}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    {K:Set (M × M)} (hK:IsCompact K)
    (hreg: ∀ z∈ K,f z.1=f z.2→ Function.Surjective (zcX f z.1 z.2)):
    ∃ δ > 0,∀ a:PT 3,‖a‖ < δ→ ∀ z∈ K,
      zc3 f χ a z.1=zc3 f χ a z.2→
      Function.Surjective (zcX (zc3 f χ a) z.1 z.2):=by
  classical
  have hlocal (z:K): ∃ (W:Set (M × M)) (δ:ℝ),IsOpen W∧(z:M × M)∈ W∧
      0 < δ∧ ∀ a:PT 3,‖a‖ < δ→ ∀ w∈ K ∩ W,
      zc3 f χ a w.1=zc3 f χ a w.2→
      Function.Surjective (zcX (zc3 f χ a) w.1 w.2):=by
    obtain ⟨U₁,F,hU₁,hxU₁,hU₁s,hF,heF⟩:=zmk hf z.val.1
    obtain ⟨U₂,ρ,hU₂,hxU₂,hU₂s,hρ,heρ⟩:=zOG hχ z.val.1
    obtain ⟨V₁,G,hV₁,hyV₁,hV₁s,hG,heG⟩:=zmk hf z.val.2
    obtain ⟨V₂,σ,hV₂,hyV₂,hV₂s,hσ,heσ⟩:=zOG hχ z.val.2
    let U:=U₁ ∩ U₂
    let V:=V₁ ∩ V₂
    have hU:IsOpen U:=hU₁.inter hU₂
    have hV:IsOpen V:=hV₁.inter hV₂
    obtain ⟨T,hT,hzT,hTUV⟩:=exists_compact_subset (hU.prod hV) ⟨⟨hxU₁,hxU₂⟩,hyV₁,hyV₂⟩
    have hKT:IsCompact (K ∩ T):=hK.inter hT
    obtain ⟨δ,hδ,hδreg⟩:=ZTE z.val.1 z.val.2 hF hG hρ hσ hU hV
      (fun x hx=>hU₁s hx.1) (fun x hx=>hV₁s hx.1)
      (heF.mono inter_subset_left) (heG.mono inter_subset_left)
      (heρ.mono inter_subset_right) (heσ.mono inter_subset_right)
      hKT (fun _ hx=>hTUV hx.2) (fun w hw=>hreg w hw.1)
    refine ⟨interior T,δ,isOpen_interior,hzT,hδ,?_⟩
    intro a ha w hw
    exact hδreg a ha w ⟨hw.1,interior_subset hw.2⟩
  choose W δ hW hzW hδ hδreg using hlocal
  have hcover:K ⊆ ⋃ z:K,W z:=fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,hzW ⟨z,hz⟩⟩
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover W hW hcover
  have hsmall: ∃ ε > 0,∀ i∈ s,ε≤ δ i:=by
    clear hs
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih=>
      obtain ⟨ε,hε,hεs⟩:=ih
      refine ⟨min ε (δ i),lt_min hε (hδ i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs j hj)
  obtain ⟨ε,hε,hεs⟩:=hsmall
  refine ⟨ε,hε,?_⟩
  intro a ha z hz
  obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.mp (hs hz)
  exact hδreg i a (ha.trans_le (hεs i hi)) z ⟨hz,hzi⟩
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zhd (f:M→ PT 3) (S:Set M):Set (M × M):=
  zjD f ∩ {z | f z.1≠ f z.2 ∨ (z.1 ∉ S∧z.2 ∉ S)}
lemma zmW {f:M→ PT 3} {S:Set M} {z:M × M}:
    z∈ zhd f S↔
      (f z.1=f z.2→ z.1 ∉ S∧z.2 ∉ S∧Function.Surjective (zcX f z.1 z.2)):=by
  constructor
  · rintro ⟨hr,ha⟩ he
    exact ⟨(ha.resolve_left (not_not.mpr he)).1,(ha.resolve_left (not_not.mpr he)).2,
      hr.resolve_left (not_not.mpr he)⟩
  · intro h
    by_cases he:f z.1=f z.2
    · have hh:=h he
      exact ⟨Or.inr hh.2.2,Or.inr ⟨hh.1,hh.2.1⟩⟩
    · exact ⟨Or.inl he,Or.inl he⟩
variable [IsManifold pM ∞ M] [T2Space M]
lemma ZnJ {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) {S:Set M} (hS:S.Finite):
    IsOpen (zhd f S):=by
  have he:IsOpen {z:M × M | f z.1≠ f z.2}:=
    (isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)).isOpen_compl
  have hs:IsOpen {z:M × M | z.1 ∉ S∧z.2 ∉ S}:=
    (hS.isClosed.isOpen_compl.preimage continuous_fst).inter
      (hS.isClosed.isOpen_compl.preimage continuous_snd)
  exact (Zer hf).inter (he.union hs)
variable [CompactSpace M]
lemma Zox {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {χ:M→ ℝ} (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ) (hb: ∀ x,χ x∈ Icc 0 1)
    {K:Set (M × M)} (hK:IsCompact K) {S:Set M} (hS:S.Finite)
    (hclean:K ⊆ zhd f S):
    ∃ δ > 0,∀ a:PT 3,‖a‖ < δ→ K ⊆ zhd (zc3 f χ a) S:=by
  have hr: ∀ z∈ K,f z.1=f z.2→ Function.Surjective (zcX f z.1 z.2):=
    fun z hz he=>((zmW.mp (hclean hz)) he).2.2
  have ha: ∀ z∈ K,z.1∈ S ∨ z.2∈ S→ f z.1≠ f z.2:=by
    intro z hz hS he
    have hh:=(zmW.mp (hclean hz)) he
    rcases hS with h | h
    · exact hh.1 h
    · exact hh.2.1 h
  obtain ⟨δ,hδ,hδr⟩:=zTi hf hχ hK hr
  obtain ⟨η,hη,hηa⟩:=ZoR hf.continuous χ hb hK hS ha
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro a ha z hz
  apply zmW.mpr
  intro he
  have hn: ¬ (z.1∈ S ∨ z.2∈ S):=
    fun h=>hηa a (ha.trans_le (min_le_right _ _)) z hz h he
  exact ⟨(not_or.mp hn).1,(not_or.mp hn).2,hδr a (ha.trans_le (min_le_left _ _)) z hz he⟩
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zgV.ZnK {A:ι→ Set M} {f g:M→ PT 3}
    (h:zgV A f g)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (S:Set M) (i:ι) {x y:M} (hx:x∈ A i) (hy:y∈ A i)
    (hclean:(x,y)∈ zhd f S):(x,y)∈ zhd g S:=by
  apply zmW.mpr
  intro heq
  have hh:=(zmW.mp hclean) ((h.zSD i hx hy).mp heq)
  refine ⟨hh.1,hh.2.1,?_⟩
  rw [h.Zbt hf i hx hy]
  exact hh.2.2
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] [Fintype ι]
lemma ZVy
    (A:ι→ Set M) (hA: ∀ i,IsClosed (A i))
    (hdis:Pairwise (fun i j=>Disjoint (A i) (A j)))
    {K:Set (M × M)} (hK:IsCompact K) (hne: ∀ z∈ K,z.1≠ z.2)
    (S:Set M) (hS:S.Finite)
    {f:M→ PT 3} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hAreg: ∀ z∈ K,(∃ i,z.1∈ A i∧z.2∈ A i)→ z∈ zhd f S):
    let D:=K \ zhd f S
    ∃ (P: ∀ z:D,zkq z.val.1 z.val.2)
      (T:D→ Set (M × M)) (s:Finset D) (J:Set (M × M)),
      (∀ z,IsCompact (T z)∧T z ⊆ (P z).U ×ˢ (P z).V)∧
      (∀ z i,((P z).χ=ᶠ[𝓝ˢ (A i)] (fun _=>0)) ∨
        ((P z).χ=ᶠ[𝓝ˢ (A i)] (fun _=>1)))∧
      IsCompact J∧J ⊆ zhd f S∧K ⊆ J ∪ ⋃ z∈ s,T z:=by
  classical
  dsimp only
  let D:=K \ zhd f S
  have hD:IsCompact D:=hK.diff (ZnJ hf hS)
  have hex (z:D): ∃ (P:zkq z.val.1 z.val.2)
      (T:Set (M × M)),IsCompact T∧z.val∈ interior T∧
      T ⊆ P.U ×ˢ P.V∧ ∀ i,
      (P.χ=ᶠ[𝓝ˢ (A i)] (fun _=>0)) ∨ (P.χ=ᶠ[𝓝ˢ (A i)] (fun _=>1)):=by
    have hout: ∀ i,¬ (z.val.1∈ A i∧z.val.2∈ A i):=by
      intro i hi
      exact z.property.2 (hAreg z z.property.1 ⟨i,hi⟩)
    obtain ⟨P,hP⟩:=zKR A hA hdis z.val.1 z.val.2
      (hne z z.property.1) hout
    obtain ⟨T,hT,hzT,hTP⟩:=exists_compact_subset (P.openU.prod P.openV) ⟨P.memU,P.memV⟩
    exact ⟨P,T,hT,hzT,hTP,hP⟩
  choose P T hT hzT hTP hP using hex
  have hcover:D ⊆ ⋃ z:D,interior (T z):=
    fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,hzT ⟨z,hz⟩⟩
  obtain ⟨s,hs⟩:=hD.elim_finite_subcover (fun z=>interior (T z)) (fun _=>isOpen_interior) hcover
  let J:=K \ ⋃ z∈ s,interior (T z)
  have hJ:IsCompact J:=hK.diff (isOpen_iUnion fun _=>isOpen_iUnion fun _=>isOpen_interior)
  have hJgood:J ⊆ zhd f S:=by
    intro z hz
    by_contra hbad
    exact hz.2 (hs ⟨hz.1,hbad⟩)
  refine ⟨P,T,s,J,fun z=>⟨hT z,hTP z⟩,hP,hJ,hJgood,?_⟩
  intro z hz
  by_cases hu:z∈ ⋃ i∈ s,interior (T i)
  · obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.mp hu
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,interior_subset hzi⟩)
  · exact Or.inl ⟨hz,hu⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [Fintype ι]
public def zyr (p:ι→ M) (S:ι→ Set Base)
    (f g:M→ PT 3) (ε:ℝ):Prop:=
  ∀ i x,x∈ S i→ ‖fderiv ℝ (g ∘ (chart (p i)).symm) x-
    fderiv ℝ (f ∘ (chart (p i)).symm) x‖ < ε
lemma zW5
    (p:ι→ M) (S:ι→ Set Base) (hS: ∀ i,IsCompact (S i))
    (hST: ∀ i,S i ⊆ (chart (p i)).target) {χ:M→ ℝ}
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ) {ε:ℝ} (hε:0 < ε):
    ∃ δ > 0,∀ {f:M→ PT 3},
      ContMDiff pM 𝓘(ℝ,PT 3) ∞ f→
      ∀ a:PT 3,‖a‖ < δ→
      zyr p S f (zc3 f χ a) ε:=by
  classical
  choose δ hδ hb using fun i=>Zov (p i) hχ (hS i) (hST i) hε
  have hsmall (s:Finset ι): ∃ η > 0,∀ i∈ s,η≤ δ i:=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih=>
      obtain ⟨η,hη,he⟩:=ih
      refine ⟨min η (δ i),lt_min hη (hδ i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (he j hj)
  obtain ⟨η,hη,he⟩:=hsmall Finset.univ
  exact ⟨η,hη,fun hf a ha i x hx=>hb i hf a (ha.trans_le (he i (Finset.mem_univ i))) x hx⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma zTh
    {f:M→ PT 3} {χ:M→ ℝ}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    {K:Set M} (hK:IsCompact K)
    (hI: ∀ x∈ K,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)):
    ∃ δ > 0,∀ a:PT 3,‖a‖ < δ→ ∀ x∈ K,
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) (zc3 f χ a) x):=by
  classical
  have hlocal (z:K): ∃ (V:Set M) (δ:ℝ),IsOpen V∧(z:M)∈ V∧
      0 < δ∧ ∀ a:PT 3,‖a‖ < δ→ ∀ x∈ K ∩ V,
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) (zc3 f χ a) x):=by
    obtain ⟨U₁,F,hU₁,hzU₁,hU₁s,hF,heF⟩:=zmk hf z.val
    obtain ⟨U₂,ρ,hU₂,hzU₂,hU₂s,hρ,heρ⟩:=zOG hχ z.val
    let U:=U₁ ∩ U₂
    have hU:IsOpen U:=hU₁.inter hU₂
    obtain ⟨T,hT,hzT,hTU⟩:=exists_compact_subset hU ⟨hzU₁,hzU₂⟩
    have hKT:IsCompact (K ∩ T):=hK.inter hT
    have hs:K ∩ T ⊆ (chart z.val).source:=fun x hx=>hU₁s (hTU hx.2).1
    have hKc:IsCompact ((chart z.val) '' (K ∩ T)):=
      hKT.image_of_continuousOn ((chart z.val).continuousOn.mono hs)
    have hIc: ∀ y∈ (chart z.val) '' (K ∩ T),Function.Injective (fderiv ℝ F y):=by
      rintro y ⟨x,hx,rfl⟩
      exact (zrq z.val (hs hx) hF
        (heF.eventuallyEq_of_mem (hU₁.mem_nhds (hTU hx.2).1))).mp (hI x hx.1)
    obtain ⟨δ,hδ,hstable⟩:=ZpY hF hρ hKc hIc
    refine ⟨interior T,δ,isOpen_interior,hzT,hδ,?_⟩
    intro a ha x hx
    have hxT:=interior_subset hx.2
    have hxU:=hTU hxT
    apply (zrq z.val (hU₁s hxU.1) (hF.add (hρ.smul contDiff_const))
      (zPs z.val
        (heF.eventuallyEq_of_mem (hU₁.mem_nhds hxU.1))
        (heρ.eventuallyEq_of_mem (hU₂.mem_nhds hxU.2)) a)).mpr
    exact hstable a ha (chart z.val x) ⟨x,⟨hx.1,hxT⟩,rfl⟩
  choose V δ hV hzV hδ hδI using hlocal
  have hcover:K ⊆ ⋃ z:K,V z:=fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,hzV ⟨z,hz⟩⟩
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover V hV hcover
  have hsmall: ∃ ε > 0,∀ i∈ s,ε≤ δ i:=by
    clear hs
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih=>
      obtain ⟨ε,hε,hεs⟩:=ih
      refine ⟨min ε (δ i),lt_min hε (hδ i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs j hj)
  obtain ⟨ε,hε,hεs⟩:=hsmall
  refine ⟨ε,hε,?_⟩
  intro a ha x hx
  obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp (hs hx)
  exact hδI i a (ha.trans_le (hεs i hi)) x ⟨hx,hxi⟩
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZwR {f g:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (U V:Set Base) (hU:IsOpen U) (hV:IsOpen V)
    (A:Set (PT 3)) (hA:IsOpen A) (hAn:A.Nonempty)
    (N:Set (PT 3)) (hN:volume N=0):
    ∃ a∈ A,a ∉ N∧ ∀ x∈ U,∀ y∈ V,f x-g y=a→
      Function.Surjective (fderiv ℝ (fun z:Base × Base=>f z.1-g z.2) (x,y)):=by
  let h:Base × Base→ PT 3:=fun z=>f z.1-g z.2
  let B:=h '' {z | z∈ U ×ˢ V∧ ¬ Function.Surjective (fderiv ℝ h z)}
  have hh:ContDiff ℝ ∞ h:=(hf.comp contDiff_fst).sub (hg.comp contDiff_snd)
  have hB:volume B=0:=Zbu (hU.prod hV) hh.contDiffOn
  have hnull:volume (B ∪ N)=0:=measure_union_null hB hN
  have hae: ∀ᵐ a ∂volume,a ∉ B ∪ N:=by
    simp only [ae_iff,not_not]
    exact hnull
  obtain ⟨a,haA,ha⟩:=(Measure.dense_of_ae hae).inter_open_nonempty A hA hAn
  refine ⟨a,haA,(fun h=>ha (Or.inr h)),?_⟩
  intro x hx y hy he
  by_contra hn
  exact ha (Or.inl ⟨(x,y),⟨⟨hx,hy⟩,hn⟩,he⟩)
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zw0 {f g:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (U V:Set Base) (hU:IsOpen U) (hV:IsOpen V)
    (S T:Set Base) (hS:S.Finite) (hT:T.Finite)
    {ε:ℝ} (hε:0 < ε):
    ∃ a:PT 3,‖a‖ < ε∧
      ∀ x∈ U,∀ y∈ V,f x+a=g y→ x ∉ S∧y ∉ T∧
        Function.Surjective (fderiv ℝ (fun z:Base × Base=>f z.1-g z.2) (x,y)):=by
  let N₁:Set (PT 3):= ⋃ s∈ S,range (fun y=>f s-g y)
  let N₂:Set (PT 3):= ⋃ t∈ T,range (fun x=>f x-g t)
  have hN₁:volume N₁=0:=(measure_biUnion_null_iff hS.countable).mpr
    (fun s _=>zD3 _ (contDiff_const.sub hg))
  have hN₂:volume N₂=0:=(measure_biUnion_null_iff hT.countable).mpr
    (fun t _=>zD3 _ (hf.sub contDiff_const))
  obtain ⟨α,hα,havoid,hreg⟩:=ZwR hf hg U V hU hV
    (Metric.ball 0 ε) Metric.isOpen_ball ⟨0,Metric.mem_ball_self hε⟩
    (N₁ ∪ N₂) (measure_union_null hN₁ hN₂)
  refine ⟨-α,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hα
  · intro x hx y hy heq
    have hval:f x-g y=α:=by
      apply sub_eq_iff_eq_add.mpr
      calc
        f x=(f x + -α) + α:=by abel
        _=g y + α:=by rw [heq]
        _=α + g y:=add_comm _ _
    refine ⟨?_,?_,hreg x hx y hy hval⟩
    · intro hxS
      exact havoid (Or.inl (mem_iUnion₂.mpr ⟨x,hxS,y,hval⟩))
    · intro hyT
      exact havoid (Or.inr (mem_iUnion₂.mpr ⟨y,hyT,x,hval⟩))
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZTK (p q:M)
    {f:M→ PT 3} {χ:M→ ℝ}
    {F G:Base→ PT 3} (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    {U V:Set M} (hU:IsOpen U) (hV:IsOpen V)
    (hUp:U ⊆ (chart p).source) (hVq:V ⊆ (chart q).source)
    (heF:EqOn f (F ∘ chart p) U) (heG:EqOn f (G ∘ chart q) V)
    (hχU:EqOn χ 1 U) (hχV:EqOn χ 0 V)
    (S T:Set M) (hS:S.Finite) (hT:T.Finite)
    {ε:ℝ} (hε:0 < ε):
    ∃ a:PT 3,‖a‖ < ε∧ ∀ x∈ U,∀ y∈ V,
      zc3 f χ a x=zc3 f χ a y→
      x ∉ S∧y ∉ T∧Function.Surjective (zcX (zc3 f χ a) x y):=by
  obtain ⟨a,ha,hreg⟩:=Zw0 hF hG
    ((chart p) '' U) ((chart q) '' V)
    ((chart p).isOpen_image_of_subset_source hU hUp)
    ((chart q).isOpen_image_of_subset_source hV hVq)
    ((chart p) '' S) ((chart q) '' T) (hS.image _) (hT.image _) hε
  refine ⟨a,ha,?_⟩
  intro x hx y hy hxy
  have he₁:zc3 f χ a=ᶠ[𝓝 x] (fun z=>F z+a) ∘ chart p:=by
    filter_upwards [hU.mem_nhds hx] with z hz
    simp only [zc3,hχU hz,Pi.one_apply,one_smul,Function.comp_apply,heF hz]
  have he₂:zc3 f χ a=ᶠ[𝓝 y] G ∘ chart q:=by
    filter_upwards [hV.mem_nhds hy] with z hz
    simp only [zc3,hχV hz,Pi.zero_apply,zero_smul,add_zero,heG hz]
  have hval:F (chart p x)+a=G (chart q y):=by
    exact he₁.self_of_nhds.symm.trans (hxy.trans he₂.self_of_nhds)
  obtain ⟨hxS,hyT,ht⟩:=hreg (chart p x) ⟨x,hx,rfl⟩ (chart q y) ⟨y,hy,rfl⟩ hval
  refine ⟨(fun h=>hxS ⟨x,h,rfl⟩),(fun h=>hyT ⟨y,h,rfl⟩),?_⟩
  apply (zq1 p q (hUp hx) (hVq hy)
    (hF.add contDiff_const) hG he₁ he₂).mpr
  have heq:(fun z:Base × Base=>(F z.1+a)-G z.2)=
      (fun z:Base × Base=>(F z.1-G z.2)+a):=by
    funext z
    abel
  change Function.Surjective (fderiv ℝ (fun z:Base × Base=>(F z.1+a)-G z.2) _)
  rw [heq,fderiv_add_const]
  exact ht
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zkq
lemma ZOx {p q:M} (P:zkq p q)
    {f:M→ PT 3} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (S T:Set M) (hS:S.Finite) (hT:T.Finite) {ε:ℝ} (hε:0 < ε):
    ∃ a:PT 3,‖a‖ < ε∧ ∀ x∈ P.U,∀ y∈ P.V,
      zc3 f P.χ a x=zc3 f P.χ a y→
      x ∉ S∧y ∉ T∧Function.Surjective (zcX (zc3 f P.χ a) x y):=by
  obtain ⟨F,hF,heF⟩:=zG3 hf p isClosed_closure.isCompact P.sourceU
  obtain ⟨G,hG,heG⟩:=zG3 hf q isClosed_closure.isCompact P.sourceV
  exact ZTK p q hF hG P.openU P.openV
    (fun x hx=>P.sourceU (subset_closure hx)) (fun y hy=>P.sourceV (subset_closure hy))
    (heF.mono subset_closure) (heG.mono subset_closure) P.oneOn P.zeroOn S T hS hT hε
end zkq
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι κ ν:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma ZyF
    (p q:ι→ M) (P: ∀ i,zkq (p i) (q i))
    (T:ι→ Set (M × M)) (hT: ∀ i,IsCompact (T i))
    (hTP: ∀ i,T i ⊆ (P i).U ×ˢ (P i).V)
    (A:κ→ Set M)
    (hPA: ∀ i j,((P i).χ=ᶠ[𝓝ˢ (A j)] (fun _=>0)) ∨
      ((P i).χ=ᶠ[𝓝ˢ (A j)] (fun _=>1)))
    (S:Set M) (hS:S.Finite) (J:Set (M × M)) (hJ:IsCompact J)
    [Fintype ν] (c:ν→ M) (Q:ν→ Set JP.Base)
    (hQ: ∀ j,IsCompact (Q j)) (hQT: ∀ j,Q j ⊆ (chart (c j)).target)
    (s:Finset ι) (B:Set M) (hB:IsCompact B) {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hIf: ∀ x∈ B,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))
    (hJreg:J ⊆ zhd f S)
    {ε:ℝ} (hε:0 < ε):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      zgV A f g∧(∀ x,‖g x-f x‖ < ε)∧
      zyr c Q f g ε∧
      (∀ x∈ B,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x))∧
      (J ⊆ zhd g S)∧
      ∀ i∈ s,T i ⊆ zhd g S:=by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty=>
    exact ⟨f,hf,zXK A f,by simpa using fun _:M=>hε,by intro j x hx; simpa using hε,hIf,hJreg,by simp⟩
  | @insert i s hi ih=>
    obtain ⟨g,hg,hfg,hclose,hDc,hIg,hJg,hgood⟩:=ih (half_pos hε)
    let K:=J ∪ ⋃ j∈ s,T j
    have hK:IsCompact K:=hJ.union (s.isCompact_biUnion (fun j _=>hT j))
    have hKreg:K ⊆ zhd g S:=by
      intro z hz
      rcases hz with hz | hz
      · exact hJg hz
      · obtain ⟨j,hj,hzj⟩:=mem_iUnion₂.mp hz
        exact hgood j hj hzj
    obtain ⟨δ,hδ,hstable⟩:=Zox hg (P i).smooth (P i).bounds hK hS hKreg
    obtain ⟨η,hη,hηI⟩:=zTh hg (P i).smooth hB hIg
    obtain ⟨ζ,hζ,hζD⟩:=zW5 c Q hQ hQT (P i).smooth (half_pos hε)
    obtain ⟨a,ha,hnew⟩:=(P i).ZOx hg S S hS hS (lt_min hδ (lt_min hη (lt_min hζ (half_pos hε))))
    let G:=zc3 g (P i).χ a
    have haδ:‖a‖ < δ:=ha.trans_le (min_le_left _ _)
    have haη:‖a‖ < η:=ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have haζ:‖a‖ < ζ:=ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have haε:‖a‖ < ε/2:=ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨G,zPr hg (P i).smooth a,
      hfg.trans (zXL (hPA i) g a),?_,?_,hηI a haη,?_,?_⟩
    · intro x
      have hx:‖G x-g x‖ < ε/2:=by
        change ‖g x+(P i).χ x • a-g x‖ < ε/2
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ((P i).bounds x).1]
        exact (mul_le_mul_of_nonneg_right ((P i).bounds x).2 (norm_nonneg a)).trans_lt (by simpa using haε)
      calc
        ‖G x-f x‖ ≤ ‖G x-g x‖+‖g x-f x‖ :=norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε/2+ε/2:=add_lt_add hx (hclose x)
        _=ε:=by ring
    · intro j x hx
      have hd:=hζD hg a haζ j x hx
      calc
        _≤ ‖fderiv ℝ (G ∘ (chart (c j)).symm) x-fderiv ℝ (g ∘ (chart (c j)).symm) x‖+
            ‖fderiv ℝ (g ∘ (chart (c j)).symm) x-fderiv ℝ (f ∘ (chart (c j)).symm) x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε/2+ε/2:=add_lt_add hd (hDc j x hx)
        _=ε:=by ring
    · intro z hz
      exact hstable a haδ (Or.inl hz)
    · intro j hj z hz
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact zmW.mpr (hnew z.1 (hTP j hz).1 z.2 (hTP j hz).2)
      · exact hstable a haδ (Or.inr (mem_iUnion₂.mpr ⟨j,hj,hz⟩))
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M ι ν:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] [Fintype ι] [Fintype ν]
lemma ZpG
    (A:ι→ Set M) (hA: ∀ i,IsClosed (A i))
    (hdis:Pairwise (fun i j=>Disjoint (A i) (A j)))
    {K:Set (M × M)} (hK:IsCompact K) (hne: ∀ z∈ K,z.1≠ z.2)
    (S:Set M) (hS:S.Finite)
    (c:ν→ M) (Q:ν→ Set Base) (hQ: ∀ j,IsCompact (Q j))
    (hQT: ∀ j,Q j ⊆ (chart (c j)).target)
    (B:Set M) (hB:IsCompact B)
    {f:M→ PT 3} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hIf: ∀ x∈ B,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))
    (hAreg: ∀ z∈ K,(∃ i,z.1∈ A i∧z.2∈ A i)→ z∈ zhd f S)
    {ε:ℝ} (hε:0 < ε):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      zgV A f g∧(∀ x,‖g x-f x‖ < ε)∧
      zyr c Q f g ε∧
      (∀ x∈ B,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x))∧
      K ⊆ zhd g S:=by
  obtain ⟨P,T,s,J,hT,hPA,hJ,hJreg,hcover⟩:=ZVy A hA hdis hK hne S hS hf hAreg
  obtain ⟨g,hg,hfg,hclose,hD,hI,hJg,hgood⟩:=ZyF
    (fun z:{z:M × M // z∈ K∧z ∉ zhd f S}=>z.val.1)
    (fun z:{z:M × M // z∈ K∧z ∉ zhd f S}=>z.val.2) P T
    (fun z=>(hT z).1) (fun z=>(hT z).2) A hPA S hS J hJ c Q hQ hQT s B hB hf hIf
    hJreg hε
  refine ⟨g,hg,hfg,hclose,hD,hI,?_⟩
  intro z hz
  rcases hcover hz with hz | hz
  · exact hJg hz
  · obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.mp hz
    exact hgood i hi hzi
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M ι ν:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] [Fintype ι] [Fintype ν]
lemma ZzZ
    {f:M→ PT 3} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (A U:ι→ Set M) (hA: ∀ i,IsClosed (A i))
    (hdis:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (hU: ∀ i,IsOpen (U i)) (hUA: ∀ i,U i ⊆ A i)
    (hIf: ∀ x,x ∉ ⋃ i,U i→ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))
    (S:Set M) (hS:S.Finite)
    (hAclean: ∀ i,∀ x∈ A i,∀ y∈ A i,x≠ y→ (x,y)∈ zhd f S)
    (c:ν→ M) (P: ∀ j,zkp f (c j))
    (hcover:(⋃ i,U i) ∪ (⋃ j,(P j).region)=univ)
    {ε:ℝ} (hε:0 < ε):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      zgV A f g∧(∀ x,‖g x-f x‖ < ε)∧
      (∀ x,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)↔
        Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))∧
      ∀ x y,x≠ y→ (x,y)∈ zhd g S:=by
  classical
  let B:Set M:=(⋃ i,U i)ᶜ
  have hB:IsCompact B:=(isOpen_iUnion hU).isClosed_compl.isCompact
  let W:Set (M × M):=(⋃ i,U i ×ˢ U i) ∪ (⋃ j,(P j).region ×ˢ (P j).region)
  let K:Set (M × M):=Wᶜ
  have hW:IsOpen W:=(isOpen_iUnion fun i=>(hU i).prod (hU i)).union
    (isOpen_iUnion fun j=>(P j).zsQ.prod (P j).zsQ)
  have hK:IsCompact K:=hW.isClosed_compl.isCompact
  have hne: ∀ z∈ K,z.1≠ z.2:=by
    rintro ⟨x,y⟩ hz hxy
    have hx:x∈ (⋃ i,U i) ∪ ⋃ j,(P j).region:=by rw [hcover]; trivial
    apply hz
    rcases hx with hx | hx
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨i,hi,hxy ▸ hi⟩)
    · obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨j,hj,hxy ▸ hj⟩)
  let Q:ν→ Set Base:=fun j=>Metric.closedBall (chart (c j) (c j)) (P j).radius
  have hsmall (s:Finset ν): ∃ η > 0,η≤ ε∧ ∀ j∈ s,η≤ 1/(4*((P j).K:ℝ)):=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨ε,hε,le_rfl,by simp⟩
    | @insert j s hj ih=>
      obtain ⟨η,hη,hηε,hηs⟩:=ih
      have hp:0 < 1/(4*((P j).K:ℝ)):=by have:=(P j).K_pos; positivity
      refine ⟨min η (1/(4*((P j).K:ℝ))),lt_min hη hp,(min_le_left _ _).trans hηε,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hηs k hk)
  obtain ⟨η,hη,hηε,hηP⟩:=hsmall Finset.univ
  obtain ⟨g,hg,hfg,hclose,hD,hIg,hgood⟩:=ZpG A hA hdis hK hne S hS
    c Q (fun j=>isCompact_closedBall _ _) (fun j=>(P j).target)
    B hB hf hIf
    (by rintro z hz ⟨i,hix,hiy⟩; exact hAclean i z.1 hix z.2 hiy (hne z hz)) hη
  have hIpatch (j:ν):InjOn g (P j).region:=(P j).zYS hg
    (fun y hy=>(hD j y hy).trans_le (hηP j (Finset.mem_univ j)))
  have hBA:B ∪ ⋃ i,A i=univ:=by
    apply eq_univ_of_forall
    intro x
    by_cases hx:x∈ ⋃ i,U i
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨i,hUA i hi⟩)
    · exact Or.inl hx
  refine ⟨g,hg,hfg,fun x=>(hclose x).trans_le hηε,
    zXN hBA hf hfg hIf hIg,?_⟩
  intro x y hxy
  by_cases hxyK:(x,y)∈ K
  · exact hgood hxyK
  have hxyW:(x,y)∈ W:=by simpa only [K,mem_compl_iff,not_not] using hxyK
  rcases hxyW with hu | hp
  · obtain ⟨i,hxi,hyi⟩:=mem_iUnion.mp hu
    exact hfg.ZnK hf S i (hUA i hxi) (hUA i hyi)
      (hAclean i x (hUA i hxi) y (hUA i hyi) hxy)
  · obtain ⟨j,hxj,hyj⟩:=mem_iUnion.mp hp
    apply zmW.mpr
    intro hgeq
    exact False.elim (hxy (hIpatch j hxj hyj hgeq))
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] [Fintype ι]
lemma Zev
    {f:M→ PT 3} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (A U:ι→ Set M) (hA: ∀ i,IsClosed (A i))
    (hdis:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (hU: ∀ i,IsOpen (U i)) (hUA: ∀ i,U i ⊆ A i)
    (hIf: ∀ x,x ∉ ⋃ i,U i→ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))
    (S:Set M) (hS:S.Finite)
    (hAclean: ∀ i,∀ x∈ A i,∀ y∈ A i,x≠ y→ (x,y)∈ zhd f S)
    {ε:ℝ} (hε:0 < ε):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      zgV A f g∧(∀ x,‖g x-f x‖ < ε)∧
      (∀ x,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)↔
        Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))∧
      ∀ x y,x≠ y→ (x,y)∈ zhd g S:=by
  classical
  let B:Set M:=(⋃ i,U i)ᶜ
  have hB:IsCompact B:=(isOpen_iUnion hU).isClosed_compl.isCompact
  obtain ⟨P,s,hs⟩:=zXd hf hB hIf
  let c:s→ M:=fun j=>j.val.val
  let Q: ∀ j:s,zkp f (c j):=fun j=>P j.val
  have hcover:(⋃ i,U i) ∪ (⋃ j:s,(Q j).region)=univ:=by
    apply eq_univ_of_forall
    intro x
    by_cases hx:x∈ ⋃ i,U i
    · exact Or.inl hx
    · obtain ⟨j,hj,hxj⟩:=mem_iUnion₂.mp (hs hx)
      exact Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hxj⟩)
  exact ZzZ hf A U hA hdis hU hUA hIf S hS hAclean c Q hcover hε
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZTv (f:Base→ PT 3) (c:PT 3):
    zgc (fun x=>f x+c)=fun x=>zgc f x+c:=by
  have hd:fderiv ℝ (fun x=>f x+c)=fderiv ℝ f:=funext fun x=>fderiv_add_const c
  funext x
  simp only [zgc,hd]
  abel
lemma zIC (f:Base→ PT 3) (a:Base)
    (c:PT 3):
    zci (fun x=>f x+c) a=fun x=>zci f a x+c:=by
  have ht:zib (fun x=>f x+c) a=fun x=>zib f a x+c:=rfl
  funext x
  simp only [zci,ht,ZTv]
lemma zxU (f:Base→ PT 3) (b:Bool)
    (c:PT 3):zbn (fun x=>f x+c) b=zbn f b:=by
  funext z
  simp only [zbn,fderiv_add_const]
end FS
end SR
end
section
open Set Filter Manifold Topology Metric
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
lemma ZMT {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ) (a:Base) (b:Bool) (t:ℝ)
    (hz:zbn φ b (a,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (a,t))):
    ∃ r:ℝ,0 < r∧ ∀ x∈ ball a r,
      zci φ a x=zci φ a a→ x=a:=by
  obtain ⟨r,hr,hiso⟩:=zID hφ a b t hz hreg
  refine ⟨r,hr,?_⟩
  intro x hx heq
  by_contra hne
  have he:=zRR hφ a
    (fun z hz h=>(hiso z hz).mp h) hx (mem_ball_self hr) hne heq
  apply hne
  calc
    x=(2:ℝ) • a-((2:ℝ) • a-x):=by module
    _=(2:ℝ) • a-a:=by rw [← he]
    _=a:=by module
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZmQ {f:M→ PT 3} (p q:M)
    (hq:p∈ (chart q).source) {F:Base→ PT 3}
    (he:f=ᶠ[𝓝 p] F ∘ chart q)
    {r:ℝ} (hr:0 < r)
    (hiso: ∀ x∈ ball (chart q p) r,F x=F (chart q p)→ x=chart q p):
    ∃ U:Set M,IsOpen U∧p∈ U∧ ∀ x∈ U,f x=f p→ x=p:=by
  have hbase:f p=F (chart q p):=he.self_of_nhds
  have hball:=((chart q).continuousAt hq).preimage_mem_nhds
    (ball_mem_nhds (chart q p) hr)
  have hlocal:{x | f x=f p→ x=p}∈ 𝓝 p:=by
    filter_upwards [he,hball,(chart q).open_source.mem_nhds hq] with x hx hxball hxsrc
    intro hfx
    apply (chart q).injOn hxsrc hq
    apply hiso _ hxball
    exact hx.symm.trans (hfx.trans hbase)
  obtain ⟨U,hU,hopen,hp⟩:=_root_.mem_nhds_iff.mp hlocal
  exact ⟨U,hopen,hp,fun x hx=>hU hx⟩
lemma ZLe {f:M→ PT 3} (p q:M)
    (hq:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∃ U:Set M,IsOpen U∧p∈ U∧ ∀ x∈ U,f x=f p→ x=p:=by
  obtain ⟨r,hr,hiso⟩:=ZMT hφ (chart q p) b t hz hreg
  exact ZmQ p q hq he hr hiso
end FS
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zG5 (F:M→ PT 3) (p q:M)
    (hp:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∃ r:ℝ,0 < r∧closedBall (chart q p) r ⊆ (chart q).target∧
      (∀ y∈ ball (chart q p) r,
        F ((chart q).symm y)=zci φ (chart q p) y)∧
      (∀ y∈ ball (chart q p) r,
        (¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F ((chart q).symm y))
          ↔y=chart q p))∧
      (∀ x∈ ball (chart q p) r,∀ y∈ ball (chart q p) r,x≠ y→
        (F ((chart q).symm x)=F ((chart q).symm y)↔
          ∃ s:ℝ,s≠ 0∧x=chart q p+s • zbb b t∧
            y=chart q p-s • zbb b t)):=by
  let a:=chart q p
  let Q:=zci φ a
  have haT:a∈ (chart q).target:=(chart q).map_source hp
  have ht:Tendsto (chart q).symm (𝓝 a) (𝓝 p):=by
    have hc:=(chart q).symm.continuousAt haT
    simpa only [a,(chart q).left_inv hp] using hc.tendsto
  have hfml: ∀ᶠ y in 𝓝 a,y∈ (chart q).target∧F ((chart q).symm y)=Q y:=by
    filter_upwards [he.comp_tendsto ht,(chart q).open_target.mem_nhds haT] with y hy hyT
    exact ⟨hyT,by simpa only [Function.comp_apply,(chart q).right_inv hyT] using hy⟩
  obtain ⟨s,hs,hsub⟩:=nhds_basis_closedBall.mem_iff.mp hfml
  obtain ⟨r₀,hr₀,hiso⟩:=zID hφ a b t hz hreg
  obtain ⟨r₁,hr₁,hdouble⟩:=ZMQ hφ a b t hz hreg
  let r:=min s (min r₀ r₁)
  have hr:0 < r:=lt_min hs (lt_min hr₀ hr₁)
  have hrs:r≤ s:=min_le_left _ _
  have hrr₀:r≤ r₀:=(min_le_right _ _).trans (min_le_left _ _)
  have hrr₁:r≤ r₁:=(min_le_right _ _).trans (min_le_right _ _)
  have hformula (y:Base) (hy:y∈ ball a r):F ((chart q).symm y)=Q y:=
    (hsub (closedBall_subset_closedBall hrs (ball_subset_closedBall hy))).2
  refine ⟨r,hr,fun y hy=>(hsub (closedBall_subset_closedBall hrs hy)).1,hformula,?_,?_⟩
  · intro y hy
    have hyT:=(hsub (closedBall_subset_closedBall hrs (ball_subset_closedBall hy))).1
    have hsource:=(chart q).map_target hyT
    have hmodel:F=ᶠ[𝓝 ((chart q).symm y)] Q ∘ chart q:=by
      have ho:=(chart q).isOpen_inter_preimage (isOpen_ball:IsOpen (ball a r))
      have hm:(chart q).symm y∈ (chart q).source ∩ (chart q) ⁻¹' ball a r:=by
        exact ⟨hsource,by simpa only [mem_preimage,(chart q).right_inv hyT] using hy⟩
      filter_upwards [ho.mem_nhds hm] with z hz'
      have hh:=hformula (chart q z) hz'.2
      simpa only [Function.comp_apply,(chart q).left_inv hz'.1] using hh
    have hi:=zrq q hsource (ztw φ a) hmodel
    rw [(chart q).right_inv hyT] at hi
    exact hi.not.trans (hiso y (ball_subset_ball hrr₀ hy))
  · intro x hx y hy hne
    rw [hformula x hx,hformula y hy]
    exact hdouble x (ball_subset_ball hrr₁ hx) y (ball_subset_ball hrr₁ hy) hne
end FS
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Ztj (F:M→ PT 3) (p q:M)
    (hp:p∈ (chart q).source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ)
    (he:F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q)
    (b:Bool) (t:ℝ) (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    ∃ U:Set M,IsOpen U∧p∈ U∧
      ∀ x∈ U,∀ y∈ U,x≠ y→ (x,y)∈ zjD F:=by
  obtain ⟨r,hr,hrT,hform,_,hdouble⟩:=zG5 F p q hp hφ he b t hz hreg
  let U:=(chart q).source ∩ (chart q) ⁻¹' ball (chart q p) r
  have hU:IsOpen U:=(chart q).isOpen_inter_preimage isOpen_ball
  have hformula:EqOn F ((zci φ (chart q p)) ∘ chart q) U:=by
    intro x hx
    have h:=hform (chart q x) hx.2
    simpa only [Function.comp_apply,(chart q).left_inv hx.1] using h
  refine ⟨U,hU,⟨hp,mem_ball_self hr⟩,?_⟩
  intro x hx y hy hxy
  by_cases hne:F x≠ F y
  · exact Or.inl hne
  right
  have heq:F x=F y:=not_not.mp hne
  have hcne:chart q x≠ chart q y:=fun h=>hxy ((chart q).injOn hx.1 hy.1 h)
  have hc:F ((chart q).symm (chart q x))=F ((chart q).symm (chart q y)):=by
    simpa only [(chart q).left_inv hx.1,(chart q).left_inv hy.1] using heq
  obtain ⟨s,hs,hxs,hys⟩:=(hdouble (chart q x) hx.2 (chart q y) hy.2 hcne).mp hc
  apply (zq1 q q hx.1 hy.1
    (ztw φ (chart q p)) (ztw φ (chart q p))
    (hformula.eventuallyEq_of_mem (hU.mem_nhds hx))
    (hformula.eventuallyEq_of_mem (hU.mem_nhds hy))).mpr
  change Function.Surjective (fderiv ℝ (zA6 φ (chart q p)) _)
  rw [hxs,hys]
  exact ZMR hφ (chart q p) b t hreg.surjective hs
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma Zdb
    {f:M→ PT 3}
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    let S:={p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}
    ∃ A:S→ Set M,(∀ i,IsCompact (A i)∧i.val∈ interior (A i))∧
      Pairwise (fun i j=>Disjoint (A i) (A j))∧
      ∀ i,∀ x∈ A i,∀ y∈ A i,x≠ y→ (x,y)∈ zjD f:=by
  classical
  dsimp only
  let S:={p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}
  obtain ⟨V,hV,hd⟩:=hfin.t2_separation
  have hex (p:S): ∃ A:Set M,IsCompact A∧p.val∈ interior A∧A ⊆ V p.val∧
      ∀ x∈ A,∀ y∈ A,x≠ y→ (x,y)∈ zjD f:=by
    obtain ⟨q,φ,b,t,hpq,hφ,he,hz,hreg⟩:=hrep p p.property
    obtain ⟨W,hW,hpW,hgood⟩:=Ztj f p q hpq hφ he b t hz hreg
    obtain ⟨A,hA,hpA,hsub⟩:=exists_compact_subset ((hV p.val).2.inter hW) ⟨(hV p.val).1,hpW⟩
    exact ⟨A,hA,hpA,fun _ hx=>(hsub hx).1,
      fun x hx y hy hxy=>hgood x (hsub hx).2 y (hsub hy).2 hxy⟩
  choose A hA hpA hAV hgood using hex
  refine ⟨A,fun p=>⟨hA p,hpA p⟩,?_,hgood⟩
  intro p q hpq
  exact (hd p.property q.property (fun h=>hpq (Subtype.ext h))).mono (hAV p) (hAV q)
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma Zda
    {f:M→ PT 3}
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))):
    let S:={p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}
    ∃ A:S→ Set M,(∀ i,IsCompact (A i)∧i.val∈ interior (A i))∧
      Pairwise (fun i j=>Disjoint (A i) (A j))∧
      ∀ i,∀ x∈ A i,∀ y∈ A i,x≠ y→ (x,y)∈ zhd f S:=by
  classical
  dsimp only
  let S:={p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}
  obtain ⟨A,hA,hdis,hreg⟩:=Zdb hfin hrep
  have hex (i:S): ∃ B:Set M,IsCompact B∧i.val∈ interior B∧B ⊆ A i∧
      ∀ x∈ B,f x=f i.val→ x=i.val:=by
    obtain ⟨q,φ,b,t,hpq,hφ,he,hz,hR⟩:=hrep i.val i.property
    obtain ⟨U,hU,hiU,hiso⟩:=ZLe i.val q hpq hφ he b t hz hR
    obtain ⟨B,hB,hiB,hBU⟩:=exists_compact_subset (isOpen_interior.inter hU) ⟨(hA i).2,hiU⟩
    exact ⟨B,hB,hiB,fun x hx=>interior_subset (hBU hx).1,
      fun x hx=>hiso x (hBU hx).2⟩
  choose B hB hiB hBA hIso using hex
  have honly (i:S) (x:M) (hx:x∈ B i) (hxS:x∈ S):x=i.val:=by
    by_contra hne
    let j:S:=⟨x,hxS⟩
    have hij:i≠ j:=fun h=>hne (congrArg Subtype.val h).symm
    exact (Set.disjoint_left.mp (hdis hij)) (hBA i hx) (interior_subset (hA j).2)
  refine ⟨B,fun i=>⟨hB i,hiB i⟩,?_,?_⟩
  · intro i j hij
    exact (hdis hij).mono (hBA i) (hBA j)
  · intro i x hx y hy hxy
    apply zmW.mpr
    intro heq
    refine ⟨?_,?_,(hreg i x (hBA i hx) y (hBA i hy) hxy).resolve_left (not_not.mpr heq)⟩
    · intro hxS
      have hxi:=honly i x hx hxS
      have hyi:y=i.val:=hIso i y hy (heq.symm.trans (congrArg f hxi))
      exact hxy (hxi.trans hyi.symm)
    · intro hyS
      have hyi:=honly i y hy hyS
      have hxi:x=i.val:=hIso i x hx (heq.trans (congrArg f hyi))
      exact hxy (hxi.trans hyi.symm)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public structure zc2 (f:M→ PT 3) (p:M) where
  source:OpenPartialHomeomorph M Base
  target:OpenPartialHomeomorph (Base × ℝ) (PT 3)
  source_mem:p∈ source.source
  source_center:source p=0
  target_mem:0∈ target.source
  target_center:target 0=f p
  source_smooth:ContMDiffOn pM 𝓘(ℝ,Base) ∞ source source.source
  source_inverse_smooth:ContMDiffOn 𝓘(ℝ,Base) pM ∞ source.symm source.target
  target_smooth:ContDiff ℝ ∞ target
  target_inverse_smooth:ContDiffOn ℝ ∞ target.symm target.target
  model_mem: ∀ x∈ source.source,zcW (source x)∈ target.source
  model_eq: ∀ x∈ source.source,f x=target (zcW (source x))
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zaJ:ℝ→L[ℝ] Base:=
  ContinuousLinearMap.pi ![0,ContinuousLinearMap.id ℝ ℝ]
lemma zdN (t:ℝ):zaJ t= ![0,t]:=by
  ext i
  fin_cases i <;> rfl
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
namespace zc2
public def zd9 (c:zc2 f p):ℝ→ M:=c.source.symm ∘ zaJ
end zc2
end FS
end SR
end
section
open Set Filter Metric Topology
namespace SR
namespace FS
variable (X:Type*) [TopologicalSpace X]
public structure zft where
  left:ℝ
  right:ℝ
  ordered:left < right
  map:Icc left right→ X
  embedding:IsClosedEmbedding map
  interior_open:IsOpen (map '' {t | left < (t:ℝ)∧(t:ℝ) < right})
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {Z:Type*} [TopologicalSpace Z]
public def zft.zgr (A:zft Z) (u v:ℝ):Set Z:=
  A.map '' {t | u < (t:ℝ)∧(t:ℝ) < v}
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X]
public structure zdz (V E:Set X) where
  arc:zft X
  lo:ℝ
  hi:ℝ
  lower:arc.left≤ lo
  upper:hi≤ arc.right
  ordered:lo < hi
  piece_eq:E=arc.zgr lo hi
  left_mem:arc.map ⟨lo,lower,ordered.le.trans upper⟩∈ V
  right_mem:arc.map ⟨hi,lower.trans ordered.le,upper⟩∈ V
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
public def zdz.param {V E:Set X} (w:zdz V E):Icc w.lo w.hi→ X:=
  fun t=>w.arc.map ⟨t.val,w.lower.trans t.property.1,t.property.2.trans w.upper⟩
end FS
end SR
end
section
open Set Topology
namespace SR
namespace FS
variable {X:Type*} [TopologicalSpace X] [T2Space X]
public def zdz.middle {V E:Set X} (w:zdz V E):X:=
  w.param ⟨(w.lo+w.hi)/2,by constructor <;> linarith [w.ordered]⟩
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
public def zNu (a:ℝ):Base→L[ℝ] Base:=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj (0:Fin 2) +
    a • ContinuousLinearMap.proj (1:Fin 2),ContinuousLinearMap.proj (1:Fin 2)]
lemma ZJF (a:ℝ) (v:Base):
    zNu a v= ![v 0+a*v 1,v 1]:=by
  ext i
  fin_cases i <;> rfl
lemma ZcC (a:ℝ):Function.Bijective (zNu a):=by
  constructor
  · intro v w he
    have h0:=congrFun he 0
    have h1:=congrFun he 1
    change v 0+a*v 1=w 0+a*w 1 at h0
    change v 1=w 1 at h1
    ext i
    fin_cases i
    · change v 0=w 0
      rw [h1] at h0
      exact add_right_cancel h0
    · exact h1
  · intro w
    refine ⟨![w 0-a*w 1,w 1],?_⟩
    rw [ZJF]
    ext i
    fin_cases i <;> simp
public def ZJE (a:ℝ):Base ≃L[ℝ] Base:=
  ContinuousLinearEquiv.ofBijective (zNu a)
    (LinearMap.ker_eq_bot.mpr (ZcC a).1)
    (LinearMap.range_eq_top.mpr (ZcC a).2)
end FS
end SR
end
section
open Set Filter Manifold Topology
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zhh {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f):
    IsOpen {p | Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}:=by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,F,hU,hpU,hUs,hF,heF⟩:=zmk hf p
  let V:Set Base:={z | Function.Injective (fderiv ℝ F z)}
  have hV:IsOpen V:=ContinuousLinearMap.isOpen_injective.preimage
    (hF.continuous_fderiv (by simp))
  have hpV:chart p p∈ V:=
    (zrq p (hUs hpU) hF
      (heF.eventuallyEq_of_mem (hU.mem_nhds hpU))).mp hp
  have hW:IsOpen (U ∩ (chart p) ⁻¹' V):=
    ((chart p).continuousOn.mono hUs).isOpen_inter_preimage hU hV
  apply Filter.mem_of_superset (hW.mem_nhds ⟨hpU,hpV⟩)
  rintro x ⟨hxU,hxV⟩
  exact (zrq p (hUs hxU) hF
    (heF.eventuallyEq_of_mem (hU.mem_nhds hxU))).mpr hxV
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
public structure zkm (f:M→ PT 3) (p q:M) where
  left:zc2 f p
  right:zc2 f q
  arc:zbF pM M
  source:arc.curve arc.start=p
  target:arc.curve arc.finish=q
  regular: ∀ t∈ Ioo arc.start arc.finish,
    Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f (arc.curve t))
  leftParameter:ℝ ≃ₜ ℝ
  rightParameter:ℝ ≃ₜ ℝ
  left_smooth:ContDiff ℝ ∞ leftParameter
  left_inverse_smooth:ContDiff ℝ ∞ leftParameter.symm
  right_smooth:ContDiff ℝ ∞ rightParameter
  right_inverse_smooth:ContDiff ℝ ∞ rightParameter.symm
  left_zero:leftParameter arc.start=0
  right_zero:rightParameter arc.finish=0
  left_germ:arc.curve=ᶠ[𝓝 arc.start] left.zd9 ∘ leftParameter
  right_germ:arc.curve=ᶠ[𝓝 arc.finish] right.zd9 ∘ rightParameter
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] in
lemma ztM (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target)
    {f:M→ V} (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f)
    {φ:Base→ V} {U:Set Base} (hU:IsOpen U) (hUt:U ⊆ c.target)
    (hEq:EqOn φ (f ∘ c.symm) U) {x:Base} (hx:x∈ U):
    Function.Injective (fderiv ℝ φ x)↔
      Function.Injective (mfderiv pM 𝓘(ℝ,V) f (c.symm x)):=by
  have hcD:c.symm.MDifferentiable 𝓘(ℝ,Base) pM:=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  have hbij:=hcD.mfderiv_bijective (hUt hx)
  rw [(hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,← mfderiv_eq_fderiv,
    mfderiv_comp x (hf.mdifferentiable (by simp) _) (hcD.mdifferentiableAt (hUt hx))]
  change Function.Injective ((mfderiv pM 𝓘(ℝ,V) f (c.symm x)) ∘
    (mfderiv 𝓘(ℝ,Base) pM c.symm x))↔_
  constructor
  · intro h v w hvw
    obtain ⟨v',rfl⟩:=hbij.2 v
    obtain ⟨w',rfl⟩:=hbij.2 w
    exact congrArg (mfderiv 𝓘(ℝ,Base) pM c.symm x) (h hvw)
  · intro h
    exact h.comp hbij.1
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {f:M→ PT 3} {p q:M}
public structure zfQ (A:zkm f p q) where
  chart:OpenPartialHomeomorph M Base
  width:ℝ
  width_pos:0 < width
  chart_smooth:ContMDiffOn pM 𝓘(ℝ,Base) ∞ chart chart.source
  inverse_smooth:ContMDiffOn 𝓘(ℝ,Base) pM ∞ chart.symm chart.target
  model:Base→ PT 3
  model_smooth:ContDiff ℝ ∞ model
  domain:Set Base
  domain_open:IsOpen domain
  domain_target:domain ⊆ chart.target
  model_eq:EqOn model (f ∘ chart.symm) domain
  axis: ∀ t∈ Icc A.arc.start A.arc.finish,
    A.arc.curve t∈ chart.source∧chart (A.arc.curve t)= ![0,t]
  rectangle: ∀ x∈ Icc (-width) width,
    ∀ t∈ Icc (A.arc.start-width) (A.arc.finish+width),(![x,t]:Base)∈ domain
  transverse: ∀ t∈ Icc A.arc.start A.arc.finish,
    fderiv ℝ model (![0,t]:Base) (![1,0]:Base)≠ 0
  interior_regular: ∀ t∈ Ioo A.arc.start A.arc.finish,
    Function.Injective (fderiv ℝ model (![0,t]:Base))
  left_vertical:fderiv ℝ model (![0,A.arc.start]:Base) (![0,1]:Base)=0
  right_vertical:fderiv ℝ model (![0,A.arc.finish]:Base) (![0,1]:Base)=0
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M]
variable {V:Type*} [NormedAddCommGroup V]
public def zlR (c:OpenPartialHomeomorph M Base) (δ:Base→ V):M→ V:=
  c.source.indicator (δ ∘ c)
lemma zDu (c:OpenPartialHomeomorph M Base)
    (δ:Base→ V) {q:M} (hq:q∈ c.source):
    zlR c δ q=δ (c q):=indicator_of_mem hq _
lemma ZrV (c:OpenPartialHomeomorph M Base)
    (δ:Base→ V) {q:M} (hq:q ∉ c.symm '' tsupport δ):
    zlR c δ q=0:=by
  by_cases hs:q∈ c.source
  · rw [zDu c δ hs]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact hq ⟨c q,hz,c.left_inv hs⟩
  · exact indicator_of_notMem hs _
variable [T2Space M]
lemma zJW (c:OpenPartialHomeomorph M Base)
    {δ:Base→ V} (hc:HasCompactSupport δ) (hs:tsupport δ ⊆ c.target):
    tsupport (zlR c δ) ⊆ c.symm '' tsupport δ:=by
  have hK:IsCompact (c.symm '' tsupport δ):=
    hc.image_of_continuousOn (c.continuousOn_symm.mono hs)
  apply closure_minimal _ hK.isClosed
  intro q hq
  by_contra hn
  exact hq (ZrV c δ hn)
variable [ChartedSpace Plane M] [NormedSpace ℝ V]
lemma zUx (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    {δ:Base→ V} (hd:ContDiff ℝ ∞ δ) (hc:HasCompactSupport δ)
    (hs:tsupport δ ⊆ c.target):
    ContMDiff pM 𝓘(ℝ,V) ∞ (zlR c δ):=by
  intro q
  by_cases hq:q∈ tsupport (zlR c δ)
  · obtain ⟨z,hz,rfl⟩:=zJW c hc hs hq
    have hsource:=c.map_target (hs hz)
    have hlocal:=hd.contMDiff.contMDiffAt.comp _
      (hcs.contMDiffAt (c.open_source.mem_nhds hsource))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hsource] with y hy
    exact zDu c δ hy
  · exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hq)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]
lemma XfE (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target)
    {f:M→ PT 3} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {φ Q:Base→ PT 3} (hQ:ContDiff ℝ ∞ Q)
    (hc:HasCompactSupport Q) {O:Set Base} (hO:IsOpen O) (hOt:O ⊆ c.target)
    (hs:tsupport Q ⊆ O) (hmatch:EqOn φ (f ∘ c.symm) O)
    (hrel: ∀ x∈ tsupport Q,Function.Injective (fderiv ℝ (φ+Q) x)↔
      Function.Injective (fderiv ℝ φ x)):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      (∀ x,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)↔
        Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))∧
      (∀ x ∉ c.symm '' tsupport Q,g=ᶠ[𝓝 x] f)∧
      ∀ x∈ c.source,c x∈ O→ g=ᶠ[𝓝 x] (φ+Q) ∘ c:=by
  let g:=f+zlR c Q
  have hg:ContMDiff pM 𝓘(ℝ,PT 3) ∞ g:=
    hf.add (zUx c hcs hQ hc (hs.trans hOt))
  have hout: ∀ x ∉ c.symm '' tsupport Q,g=ᶠ[𝓝 x] f:=by
    intro x hx
    have hn:x ∉ tsupport (zlR c Q):=
      fun h=>hx (zJW c hc (hs.trans hOt) h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change f y+zlR c Q y=f y
    simp only [Pi.zero_apply] at hy
    rw [hy,add_zero]
  have hmatchG:EqOn (φ+Q) (g ∘ c.symm) O:=by
    intro x hx
    have hxt:=hOt hx
    change φ x+Q x=f (c.symm x)+zlR c Q (c.symm x)
    rw [zDu c Q (c.map_target hxt),c.right_inv hxt,hmatch hx]
    rfl
  refine ⟨g,hg,?_,hout,?_⟩
  · intro x
    by_cases hx:x∈ c.symm '' tsupport Q
    · obtain ⟨z,hz,rfl⟩:=hx
      have hzO:=hs hz
      have hiF:=ztM c hcs hci hf hO hOt hmatch hzO
      have hiG:=ztM c hcs hci hg hO hOt hmatchG hzO
      exact hiG.symm.trans ((hrel z hz).trans hiF)
    · rw [(hout x hx).mfderiv_eq]
      exact Iff.rfl
  · intro x hx hcx
    filter_upwards [c.open_source.mem_nhds hx,
      (c.continuousAt hx).preimage_mem_nhds (hO.mem_nhds hcx)] with y hy hyO
    have he:=hmatchG hyO
    change (φ+Q) (c y)=g (c.symm (c y)) at he
    rw [c.left_inv hy] at he
    exact he.symm
end FS
end SR
end
section
open Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open OAI.SR
open OAI.SR.JP (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
public def QuadraticCrosscapGerms (f : M → PT 3) : Prop :=
  ∀ p, ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p) →
    ∃ (q : M) (φ : Base → PT 3) (b : Bool) (t : ℝ),
      p ∈ (chart q).source ∧ ContDiff ℝ ∞ φ ∧
      f =ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q ∧
      zbn φ b (chart q p,t) = 0 ∧
      Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
public def R3Prop_XMap : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [T2Space M],
    ∃ F:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ F∧
      {p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F p)}.Finite∧
      ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F p)→
        ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
          p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
          F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
          zbn φ b (chart q p,t)=0∧
          Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))
end OAI.SR.FS
end

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
public def R3Prop_ConnArc : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] {f:M→ PT 3} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite) (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y)) (hsimple: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∀ q,f q=f p→ q=p) (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t))) (p:M) (hp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)),
    ∃ q:M,q≠ p∧ ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f q)∧
      Nonempty (zkm f p q)
end OAI.SR.FS
end

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
public def R3Prop_Strip : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] {f:M→ PT 3} {p q:M} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) (A:zkm f p q),
    Nonempty (zfQ A)
end OAI.SR.FS
end

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
public def R3Prop_FormalPair : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] {f:M→ PT 3} {p q:M} {A:zkm f p q} (S:zfQ A) (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f),
    ∃ (V:Set Base) (B:Base→ Base→L[ℝ] PT 3) (K:Set Base),
      IsOpen V∧V ⊆ S.domain∧
      (∀ t∈ Icc A.arc.start A.arc.finish,zaJ t∈ V)∧
      ContDiff ℝ ∞ B∧IsCompact K∧K ⊆ V∧tsupport (B-fderiv ℝ S.model) ⊆ K∧
      (∀ x∈ V,Function.Injective (B x))∧
      ∀ x∈ V,Function.Injective (fderiv ℝ S.model x)↔
        x≠ zaJ A.arc.start∧x≠ zaJ A.arc.finish
end OAI.SR.FS
end

end

section
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (Plane Space I₂ I₄)
namespace OMA.R_mo_78026_R3_H1_R1

def H1 : Prop :=
  OAI.SR.FS.R3Prop_XMap

def H2 : Prop :=
  OAI.SR.FS.R3Prop_ConnArc

def H3 : Prop :=
  OAI.SR.FS.R3Prop_Strip ∧ OAI.SR.FS.R3Prop_FormalPair

def H4 : Prop :=
  OAI.SR.FS.R3Prop_XMap → OAI.SR.FS.R3Prop_ConnArc → OAI.SR.FS.R3Prop_Strip → OAI.SR.FS.R3Prop_FormalPair →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M],
    ∃ f : M → EuclideanSpace ℝ (Fin 3), ContMDiff I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ∀ x, Function.Injective (mfderiv I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_78026_R3.H1 :=
  fun h1 h2 h3 h4 => h4 h1 h2 h3.1 h3.2

end OMA.R_mo_78026_R3_H1_R1
end
