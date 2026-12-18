import OMAStatements.S_mo_466999
import Mathlib

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_466999
namespace DT
abbrev K := ZMod 2
abbrev J := Matrix (Fin 5) (Fin 5) K

def pack (a b c d v₁ v₂ v₃ w₁ w₂ w₃ t : K) : J :=
  !![a, 0, 0, 0, 0; v₁, b, 0, 0, 0; v₂, t, c, 0, 0; v₃, 0, 0, b, 0; d, w₁, w₂, w₃, a]

set_option maxHeartbeats 2000000 in
def alg : Subalgebra K J where
  carrier := {M | ∃ a b c d v₁ v₂ v₃ w₁ w₂ w₃ t, M = pack a b c d v₁ v₂ v₃ w₁ w₂ w₃ t}
  algebraMap_mem' a := by
    refine ⟨a,a,a,0,0,0,0,0,0,0,0,?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [pack, Algebra.algebraMap_eq_smul_one]
  zero_mem' := ⟨0,0,0,0,0,0,0,0,0,0,0,by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  one_mem' := ⟨1,1,1,0,0,0,0,0,0,0,0,by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,d,e,f,g,h,i,j,t,rfl⟩ ⟨a',b',c',d',e',f',g',h',i',j',t',rfl⟩
    exact ⟨a+a',b+b',c+c',d+d',e+e',f+f',g+g',h+h',i+i',j+j',t+t',by ext k l; fin_cases k <;> fin_cases l <;> rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,d,e,f,g,h,i,j,t,rfl⟩ ⟨a',b',c',d',e',f',g',h',i',j',t',rfl⟩
    refine ⟨a*a',b*b',c*c',d*a'+h*e'+i*f'+j*g'+a*d',e*a'+b*e',f*a'+t*e'+c*f',g*a'+b*g',h*b'+i*t'+a*h',i*c'+a*i',j*b'+a*j',t*b'+c*t',?_⟩
    ext k l; fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, pack] <;> ring

abbrev A := ↥alg
abbrev Reg := ModuleCat.of A A
abbrev Mat := ModuleCat.of A J

def el (a b c d e f g h i j t : K) : A := ⟨_,a,b,c,d,e,f,g,h,i,j,t,rfl⟩

def col (x : J) (j : Fin 5) : A := el (x 0 j) 0 0 (x 4 j) (x 1 j) (x 2 j) (x 3 j) 0 0 0 0

set_option maxHeartbeats 2000000 in
def emb : J →ₗ[A] (Fin 5 → A) where
  toFun := col
  map_add' x y := by ext j k l; fin_cases k <;> fin_cases l <;> rfl
  map_smul' := by
    rintro ⟨_,⟨a,b,c,d,e,f,g,h,i,j,t,rfl⟩⟩ x
    ext m k l
    change ((col (pack a b c d e f g h i j t * x) m : A) : J) k l = (pack a b c d e f g h i j t * (col x m : J)) k l
    fin_cases k <;> fin_cases l <;> simp [col, el, pack, Matrix.mul_apply, Fin.sum_univ_succ]

def unemb : (Fin 5 → A) →ₗ[A] J where
  toFun x i j := (x j : J) i 0
  map_add' _ _ := rfl
  map_smul' a x := by ext i j; rfl

instance : Module.Projective A J := by
  apply Module.Projective.of_split emb unemb
  ext x i j; fin_cases i <;> rfl

abbrev rows : Fin 5 → A :=
 ![el 0 0 0 1 0 0 0 0 0 0 0, el 0 0 0 0 0 0 0 1 0 0 0, el 0 0 0 0 0 0 0 0 1 0 0,
   el 0 0 0 0 0 0 0 0 0 1 0, el 1 0 0 0 0 0 0 0 0 0 0]

set_option maxHeartbeats 2000000 in
lemma rows_mul (i : Fin 5) (a : A) : rows i * a = ∑ k, (a : J) i k • rows k := by
  obtain ⟨a',b,c,d,e,f,g,h,i',j,t,ha⟩ := a.2
  apply Subtype.ext
  simp only [Fin.sum_univ_succ, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_smul, ha]
  ext k l; fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [rows,el,pack,Matrix.mul_apply,Fin.sum_univ_succ]

lemma rows_apply (i : Fin 5) (x : J) (j : Fin 5) : ((rows i : J) * x) 4 j = x i j := by
  fin_cases i <;> simp [rows,el,pack,Matrix.mul_apply,Fin.sum_univ_succ]

instance : Module.Injective A J := by
  apply Module.Baer.injective
  intro I f
  let l := I.subtype.restrictScalars K
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective l (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let b := (f.restrictScalars K).comp p
  let g : A →ₗ[A] J := {
    toFun := fun x i j ↦ (b (rows i * x)) 4 j
    map_add' := by intros; ext i j; simp [mul_add]; rfl
    map_smul' := by
      intro a x
      ext i j
      change (b (rows i * (a * x))) 4 j = ∑ k : Fin 5, (a : J) i k * (b (rows k * x)) 4 j
      rw [← mul_assoc, rows_mul, Finset.sum_mul, map_sum]
      simp [Matrix.sum_apply] }
  refine ⟨g,fun x hx ↦ ?_⟩
  ext i j
  have hp' : p (rows i * x) = rows i • (⟨x,hx⟩ : I) := LinearMap.congr_fun hp (rows i • (⟨x,hx⟩ : I))
  change (b (rows i * x)) 4 j = f ⟨x,hx⟩ i j
  simp only [b, LinearMap.comp_apply, hp', LinearMap.restrictScalars_apply, map_smul]
  exact rows_apply i _ j

def inc : A →ₗ[A] J where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev quo := ModuleCat.of A (J ⧸ inc.range)

def seq : ShortComplex (ModuleCat A) := ShortComplex.moduleCatMkOfKerLERange
    (ModuleCat.ofHom inc) (ModuleCat.ofHom inc.range.mkQ) inc.range.ker_mkQ.ge
lemma seq_exact : seq.ShortExact := {
  exact := ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ inc.range.ker_mkQ.symm
  mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr inc.range.mkQ_surjective }

lemma dom_pos : 1 ≤ domDim A := by
  have h : DomDimGE A 1 Reg := ⟨_,ModuleCat.ofHom inc,inferInstance,inferInstance,Subtype.val_injective,trivial⟩
  exact le_iSup₂ (f := fun (n : ℕ) (_ : DomDimGE A n Reg) ↦ (n : ℕ∞)) 1 h

def ix (k : Fin 3) : Fin 5 := k.castLE (by decide)

def chi (k : Fin 3) : A →ₐ[K] K where
  toFun x := (x : J) (ix k) (ix k)
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := by fin_cases k <;> rfl
  commutes' _ := by fin_cases k <;> simp [Algebra.algebraMap_eq_smul_one]
  map_mul' x y := by
    obtain ⟨a,b,c,d,e,f,g,h,i,j,t,hx⟩ := x.2
    obtain ⟨a',b',c',d',e',f',g',h',i',j',t',hy⟩ := y.2
    change ((x : J) * (y : J)) _ _ = _
    rw [hx,hy]; fin_cases k <;> norm_num [ix, pack,Matrix.mul_apply,Fin.sum_univ_succ,Fin.castLE]

abbrev idem (k : Fin 3) : A := el (if k=0 then 1 else 0) (if k=1 then 1 else 0) (if k=2 then 1 else 0) 0 0 0 0 0 0 0 0
lemma id_sum : ∑ k, idem k = 1 := by
  rw [Fin.sum_univ_three]; ext i j; fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 3000000 in
lemma diag_nil (x : A) (hx : ∀ i, chi i x = 0) : IsNilpotent x := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,t,he⟩ := x.2
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  change (x : J) 0 0 = 0 at h0; change (x : J) 1 1 = 0 at h1; change (x : J) 2 2 = 0 at h2
  rw [he] at h0 h1 h2
  change a = 0 at h0; change b = 0 at h1; change c = 0 at h2
  subst a; subst b; subst c
  refine ⟨4,Subtype.ext ?_⟩
  change (x : J)^4 = 0
  rw [he]
  ext k l; fin_cases k <;> fin_cases l <;> simp [pack, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

def charMod (i : Fin 3) : ModuleCat A := @ModuleCat.of A _ K _ (Module.compHom K (chi i).toRingHom)
instance char_simple (i : Fin 3) : IsSimpleModule A (charMod i) := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.2
  refine ⟨?_,?_⟩
  · change Nontrivial K; infer_instance
  · intro x hx y
    change K at x y
    change x ≠ 0 at hx
    refine ⟨algebraMap K A (y / x),?_⟩
    change chi i (algebraMap K A _) * x = y
    rw [AlgHom.commutes]; exact div_mul_cancel₀ y hx

def eigen_map (M : ModuleCat A) (i : Fin 3) (x : M)
    (h : ∀ a : A, a • x = (algebraMap K A (chi i a)) • x) : charMod i →ₗ[A] M where
  toFun s := algebraMap K A (s : K) • x
  map_add' s t := by change K at s t; change algebraMap K A (s+t) • x = _; rw [map_add, add_smul]
  map_smul' a s := by
    change K at s
    change algebraMap K A (chi i a * s) • x = a • (algebraMap K A s • x)
    rw [mul_comm, map_mul, mul_smul, ← h, ← mul_smul, ← mul_smul, Algebra.commutes s a]

lemma hom_eigen (M : ModuleCat A) (i : Fin 3) (x : M) (hx : x ≠ 0)
    (h : ∀ a : A, a • x = (algebraMap K A (chi i a)) • x) : Nontrivial (charMod i ⟶ M) := by
  apply nontrivial_of_ne (ModuleCat.ofHom (eigen_map M i x h)) 0
  intro he
  have he' := congrArg (fun (f : charMod i ⟶ M) ↦ f (1 : K)) he
  change algebraMap K A 1 • x = 0 at he'
  simpa [hx] using he'

lemma nil_kills {M : ModuleCat A} [IsSimpleModule A M] {a : A}
    (h : ∀ b, IsNilpotent (b * a)) (x : M) : a • x = 0 := by
  by_contra hx
  obtain ⟨b,hb⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp (inferInstance : IsSimpleModule A M)).2 _ hx x
  change b • (a • x) = x at hb
  rw [← mul_smul] at hb
  obtain ⟨n, hn⟩ := h b
  have h' (k : ℕ) : (b*a)^k • x = x := by induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hb, ih]
  exact hx (by have h'' := h' n; rw [hn, zero_smul] at h''; simp [← h''])

lemma classify (M : ModuleCat A) [IsSimpleModule A M] : ∃ i, Nonempty (charMod i ≅ M) := by
  have := IsSimpleModule.nontrivial A M
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  obtain ⟨i,hi⟩ : ∃ i, idem i • x ≠ 0 := by
    by_contra! h
    exact hx (by rw [← one_smul A x, ← id_sum, Finset.sum_smul]; simp [h])
  have he (j i : Fin 3) : chi j (idem i) = if j=i then 1 else 0 := by fin_cases j <;> fin_cases i <;> rfl
  have hh (a : A) : a • (idem i • x) = (algebraMap K A (chi i a)) • (idem i • x) := by
    apply sub_eq_zero.mp
    rw [← sub_smul, ← mul_smul]
    apply nil_kills
    intro b; apply diag_nil; intro j
    simp only [map_mul, map_sub, AlgHom.commutes, he]
    split_ifs with h <;> simp_all
  have := hom_eigen M i _ hi hh
  obtain ⟨f,hf⟩ := exists_ne (0 : charMod i ⟶ M)
  exact ⟨i, ⟨(LinearEquiv.ofBijective f.hom (f.hom.bijective_of_ne_zero (fun h ↦ hf (ModuleCat.hom_ext h)))).toModuleIso⟩⟩

lemma soc0 : Nontrivial (charMod 0 ⟶ Reg) := by
  apply hom_eigen Reg 0 (rows 0)
  · intro h; exact one_ne_zero (congrArg (fun b : A ↦ (b : J) 4 0) h)
  · intro a
    obtain ⟨a',b,c,d,e,f,g,h,i',j,t,ha⟩ := a.2
    apply Subtype.ext
    change (a : J) * _ = (algebraMap K J ((a : J) 0 0)) * _
    rw [ha, ← Algebra.smul_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rows,el,pack,Matrix.mul_apply,Fin.sum_univ_succ]

abbrev W1 : J := !![0,0,0,0,0;0,0,0,0,0;0,0,0,0,0;0,1,0,0,0;0,0,0,0,0]
abbrev W2 : J := !![0,0,0,0,0;0,0,0,0,0;0,0,0,1,0;0,0,0,0,0;0,0,0,0,0]

lemma soc12 (k : Fin 3) (hk : k ≠ 0) : Nontrivial (charMod k ⟶ quo) := by
  let W : J := if k = 1 then W1 else W2
  apply hom_eigen quo k (inc.range.mkQ W)
  · intro hz
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    obtain ⟨a,b,c,d,e,f,g,h,i,j,t,he⟩ := x.2
    change (x : J) = W at hx
    rw [hx] at he
    fin_cases k
    · contradiction
    · exact one_ne_zero (congrArg (fun x : J ↦ x 3 1) he)
    · exact one_ne_zero (congrArg (fun x : J ↦ x 2 3) he)
  · intro a
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    suffices hs : (a : J) * W - chi k a • W ∈ alg by
      exact ⟨⟨_,hs⟩, by change (a : J) * W - chi k a • W = (a : J) * W - (algebraMap K J (chi k a)) * W; rw [Algebra.smul_def]⟩
    obtain ⟨a',b,c,d,e,f,g,h,i,j,t,ha⟩ := a.2
    fin_cases k
    · contradiction
    · refine ⟨0,0,0,0,0,0,0,j,0,0,0,?_⟩
      change (a : J) * W1 - (a : J) 1 1 • W1 = _
      rw [ha]; ext k l; fin_cases k <;> fin_cases l <;> simp [W1, pack]
    · refine ⟨0,0,0,0,0,0,0,0,0,i,0,?_⟩
      change (a : J) * W2 - (a : J) 2 2 • W2 = _
      rw [ha]; ext k l; fin_cases k <;> fin_cases l <;> simp [W2, pack]

lemma no_from (k : Fin 3) (hk : k ≠ 0) : Subsingleton (charMod k ⟶ Mat) := by
  have hc (i : Fin 5) : chi k (rows i) = 0 := by fin_cases k <;> first | contradiction | fin_cases i <;> rfl
  apply subsingleton_of_forall_eq 0
  intro f; ext s i j
  have he : rows i • s = (0 : charMod k) := by change K at s; change chi k (rows i) * s = 0; rw [hc,zero_mul]
  have h' := f.hom.map_smul (rows i) s
  rw [he,map_zero] at h'
  exact (rows_apply i _ j).symm.trans (congrArg (fun (x : J) ↦ x 4 j) h'.symm)

lemma ext_one (S : ModuleCat A) (hzero : Subsingleton (S ⟶ Mat)) (hn : Nontrivial (S ⟶ quo)) : Nontrivial (Ext S Reg 1) := by
  obtain ⟨f, hf⟩ := exists_ne (0 : S ⟶ quo)
  apply nontrivial_of_ne ((Ext.mk₀ f).comp seq_exact.extClass (show 0 + 1 = 1 by rfl)) 0
  intro hx
  obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₃ S seq_exact (Ext.mk₀ f) rfl hx
  have h₀ : y = 0 := Ext.homEquiv₀.injective (hzero.elim _ _)
  rw [h₀, Ext.zero_comp] at hy
  exact hf ((Ext.mk₀_bijective S quo).1 (by rw [Ext.mk₀_zero]; exact hy.symm))

lemma hom_zero_projective (S Q : ModuleCat A) [Module.Projective A Q]
    (h : Subsingleton (S ⟶ Reg)) : Subsingleton (S ⟶ Q) := by
  obtain ⟨t, ht⟩ := Module.Projective.out (R := A) (P := Q)
  constructor
  intro f g; ext x; apply ht.injective; apply Finsupp.ext; intro j
  let u := (Finsupp.lapply j (R := A) (M := A)).comp t
  exact congrArg (fun (k : S ⟶ Reg) ↦ k x)
    (h.elim (ModuleCat.ofHom (u.comp f.hom)) (ModuleCat.ofHom (u.comp g.hom)))

lemma dom_le_one (S : ModuleCat A) (h : Subsingleton (S ⟶ Reg)) (hn : Nontrivial (Ext S Reg 1)) : domDim A ≤ 1 := by
  unfold domDim
  refine iSup_le fun n ↦ iSup_le fun hd ↦ ?_
  cases n with
  | zero => simp
  | succ n => cases n with
    | zero => simp
    | succ n =>
      obtain ⟨Q, f, hQp, hQi, hf, hd'⟩ := hd
      obtain ⟨U, g, hUp, _, hg, _⟩ := hd'
      let T := ModuleCat.of A (Q ⧸ f.hom.range)
      let q : Q ⟶ T := ModuleCat.ofHom f.hom.range.mkQ
      have he : f.hom.range = q.hom.ker := f.hom.range.ker_mkQ.symm
      let E := ShortComplex.moduleCatMkOfKerLERange f q he.le
      have hE : E.ShortExact := {
        exact := ShortComplex.Exact.moduleCat_of_range_eq_ker f q he
        mono_f := (ModuleCat.mono_iff_injective _).mpr hf
        epi_g := (ModuleCat.epi_iff_surjective _).mpr f.hom.range.mkQ_surjective }
      have hT : Subsingleton (S ⟶ T) := by
        constructor; intro u v
        have hg' := (hom_zero_projective S U h).elim (u ≫ g) (v ≫ g)
        ext x; exact hg (congrArg (fun (k : S ⟶ U) ↦ k x) hg')
      have hi : Injective Q := Module.injective_object_of_injective_module A Q
      have hi' : Subsingleton (Ext S E.X₂ 1) := Ext.subsingleton_of_injective S Q 0
      obtain ⟨x, hx⟩ := exists_ne (0 : Ext S Reg 1)
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ S hE x (hi'.elim _ _) (n₀ := 0) rfl
      have hy' : y = 0 := Ext.homEquiv₀.injective (hT.elim _ _)
      rw [hy', Ext.zero_comp] at hy
      exact (hx hy.symm).elim

lemma no_reg : Subsingleton (charMod 1 ⟶ Reg) := by
  have : Subsingleton (charMod 1 ⟶ seq.X₂) := no_from 1 (by decide)
  have hm : Mono seq.f := seq_exact.mono_f
  exact (show Function.Injective (fun (k : charMod 1 ⟶ Reg) ↦ k ≫ seq.f) from fun _ _ ↦ (cancel_mono seq.f).1).subsingleton

lemma dims : domDim A = 1 ∧ depth A = 1 := by
  refine ⟨le_antisymm (dom_le_one _ no_reg (ext_one _ (no_from 1 (by decide)) (soc12 1 (by decide)))) dom_pos, le_antisymm ?_ ?_⟩
  · unfold depth
    refine iSup_le fun S ↦ iSup_le fun hs ↦ ?_
    unfold OMA.S_mo_466999.grade
    obtain ⟨i,⟨e⟩⟩ := classify S
    by_cases hi : i = 0
    · subst i
      have := soc0
      have := (show Function.Injective (fun (k : charMod 0 ⟶ Reg) ↦ e.inv ≫ k) from fun _ _ ↦ (cancel_epi e.inv).1).nontrivial
      have h' := (Ext.homEquiv₀ (X := S) (Y := Reg)).symm.injective.nontrivial
      exact (iInf₂_le 0 h').trans (by simp)
    · have := soc12 i hi
      have := no_from i hi
      have h' := (show Function.Injective (fun (k : charMod i ⟶ quo) ↦ e.inv ≫ k) from fun _ _ ↦ (cancel_epi e.inv).1).nontrivial
      have h'' := (show Function.Injective (fun (k : S ⟶ Mat) ↦ e.hom ≫ k) from fun _ _ ↦ (cancel_epi e.hom).1).subsingleton
      simpa using (iInf₂_le (f := fun (i : ℕ) (_ : Nontrivial (Ext S Reg i)) ↦ (i : ℕ∞)) 1 (ext_one S h'' h'))
  · unfold depth
    refine le_trans ?_ (le_iSup₂ (f := fun (S : ModuleCat A) (_ : IsSimpleModule A S) ↦ OMA.S_mo_466999.grade A S) (charMod 1) inferInstance)
    unfold OMA.S_mo_466999.grade
    apply le_iInf₂; intro i hn
    cases i with
    | zero => have := no_reg; exact ((not_nontrivial_iff_subsingleton.mpr (Ext.homEquiv₀.injective.subsingleton)) hn).elim
    | succ i => exact_mod_cast (by omega : 1 ≤ i+1)

def pairing : J →ₗ[A] DualA K A where
  toFun H := {
    toFun := fun x ↦ Matrix.trace ((x : J) * H)
    map_add' := by intros; simp [add_mul]
    map_smul' := by intros; simp }
  map_add' H U := by apply LinearMap.ext; intro x; change Matrix.trace (_ * (H+U)) = _; simp [mul_add]; rfl
  map_smul' a H := by
    apply LinearMap.ext; intro x
    change Matrix.trace ((x : J) * ((a : J) * H)) = Matrix.trace (((x : J) * (a : J)) * H)
    rw [mul_assoc]

lemma pairing_surj : Function.Surjective pairing := by
  classical
  intro f
  change A →ₗ[K] K at f
  obtain ⟨g,hg⟩ := LinearMap.dualMap_surjective_of_injective (f := alg.val.toLinearMap) Subtype.val_injective f
  use fun i j ↦ g (Matrix.single j i 1)
  apply LinearMap.ext; intro x
  change (∑ i, ∑ k, (x : J) i k * g (Matrix.single i k 1)) = f x
  rw [← LinearMap.congr_fun hg x]
  change _ = g (x : J)
  conv_rhs => rw [Matrix.matrix_eq_sum_single (x : J)]
  simp only [map_sum]
  congr 1; funext i; congr 1; funext j
  have he : Matrix.single i j ((x : J) i j) = (x : J) i j • Matrix.single i j 1 := by simp
  rw [he, map_smul, smul_eq_mul]

lemma trace_pack (a b c d e f g h i j t : K) (x : J) :
    Matrix.trace (pack a b c d e f g h i j t * x) = a*(x 0 0+x 4 4)+b*(x 1 1+x 3 3)+c*x 2 2+d*x 0 4+e*x 0 1+f*x 0 2+g*x 0 3+h*x 1 4+i*x 2 4+j*x 3 4+t*x 1 2 := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, pack]; ring

abbrev rowLift (x : J) : J := !![0,0,0,0,0;x 2 0,x 2 1,0,x 2 3,0;0,0,0,0,0;0,0,0,-x 2 1,0;0,0,0,0,0]
abbrev ee := el 0 0 1 0 0 0 0 0 0 0 0
abbrev tt := el 0 0 0 0 0 0 0 0 0 0 1

lemma lift_kernel (x : pairing.ker) : ∃ y : pairing.ker, ee • x = tt • y := by
  have htest (z : A) : Matrix.trace ((z : J) * (x : J)) = 0 := LinearMap.congr_fun (show (pairing x : A →ₗ[K] K) = 0 from x.2) z
  have hz := htest ee
  have hz' := htest (el 0 0 0 0 0 0 0 0 1 0 0)
  simp [ee,el,trace_pack] at hz hz'
  refine ⟨⟨rowLift x,?_⟩,Subtype.ext ?_⟩
  · apply LinearMap.ext; intro z
    change Matrix.trace ((z : J) * rowLift x) = 0
    obtain ⟨a,b,c,d,e,f,g,h,i,j,t,he⟩ := z.2
    rw [he, trace_pack]; simp [rowLift]; right; generalize (x : J) 2 1 = r; fin_cases r <;> rfl
  · change (ee : J) * (x : J) = (tt : J) * rowLift x
    ext i j; fin_cases i <;> fin_cases j <;> simp [ee,tt,el,pack,Matrix.mul_apply,Fin.sum_univ_succ,hz,hz']

lemma lift_all (x : J) : ∃ y : J, ee • x = tt • y := by
  let y : J := fun _ j ↦ x 2 j
  use y
  change (ee : J) * x = (tt : J) * y
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_succ]; fin_cases i <;> simp [ee,tt,el,pack,y]

lemma hom_to_char (M : ModuleCat A) (h : ∀ x : M, ∃ y : M, ee • x = tt • y) : Subsingleton (M ⟶ charMod 2) := by
  apply subsingleton_of_forall_eq 0
  intro f; ext x
  obtain ⟨y,hy⟩ := h x
  have hh := congrArg f.hom hy
  simp only [map_smul] at hh
  let p : K := f x
  let q : K := f y
  change 1 * p = 0 * q at hh
  change p = 0
  simpa using hh

lemma codepth_two : 2 ≤ codepth K A := by
  let M := ModuleCat.of A (DualA K A)
  let S := charMod 2
  let f : Mat ⟶ M := ModuleCat.ofHom pairing
  have : Epi f := (ModuleCat.epi_iff_surjective _).mpr pairing_surj
  let l := ModuleCat.ofHom f.hom.ker.subtype
  have he : l.hom.range = f.hom.ker := f.hom.ker.range_subtype
  let E := ShortComplex.moduleCatMkOfKerLERange l f he.le
  have hE : E.ShortExact := {
    exact := ShortComplex.Exact.moduleCat_of_range_eq_ker l f he
    mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    epi_g := inferInstanceAs (Epi f) }
  have hP : Subsingleton (Mat ⟶ S) := hom_to_char _ lift_all
  have hL : Subsingleton (E.X₁ ⟶ S) := hom_to_char _ lift_kernel
  have h₀ : Subsingleton (M ⟶ S) := (show Function.Injective (fun (k : M ⟶ S) ↦ f ≫ k) from fun _ _ ↦ (cancel_epi f).1).subsingleton
  have h₁ : Subsingleton (Ext M S 1) := by
    apply subsingleton_of_forall_eq 0; intro x
    have h' : Subsingleton (Ext E.X₂ S 1) := Ext.subsingleton_of_projective Mat S 0
    obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₃ hE S x (h'.elim _ _) (n₀ := 0) rfl
    have hy' : y = 0 := Ext.homEquiv₀.injective (hL.elim _ _)
    rw [hy', Ext.comp_zero] at hy
    exact hy.symm
  refine le_trans ?_ (le_iSup₂ (f := fun (S : ModuleCat A) (_ : IsSimpleModule A S) ↦ cograde K A S) S (char_simple 2))
  unfold cograde
  apply le_iInf₂; intro i hn
  cases i with
  | zero => exact ((not_nontrivial_iff_subsingleton.mpr (Ext.homEquiv₀.injective.subsingleton)) hn).elim
  | succ i => cases i with
    | zero => exact ((not_nontrivial_iff_subsingleton.mpr h₁) hn).elim
    | succ i => exact_mod_cast (by omega : 2 ≤ i+1+1)
end DT

open DT in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466999.main) := by
  intro h
  have hd := dims.1
  have hh := h K A (by rw [hd]; decide) (hd.trans dims.2.symm)
  have hbad := codepth_two
  rw [hh,hd] at hbad
  exact (by decide : ¬(2 : ℕ∞) ≤ 1) hbad