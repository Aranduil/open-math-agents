import OMAStatements.S_mo_47071
open OMA.S_mo_47071
namespace N47071
section Analytic
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : StarSubalgebra ℂ (H →L[ℂ] H))
lemma proj_range_mem (hM : IsVonNeumannAlgebra M) {a : H →L[ℂ] H} (ha : a ∈ M) :
    a.toLinearMap.range.topologicalClosure.starProjection ∈ M := by
  let V : VonNeumannAlgebra H := { M with centralizer_centralizer' := hM }
  let K := a.toLinearMap.range.topologicalClosure
  change K.starProjection ∈ V
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (S := V) isStarProjection_starProjection).mpr
  intro x hx
  rw [Submodule.range_starProjection]
  intro y hy
  change x y ∈ K
  have hh := (V.mem_commutant_iff.mp hx) a ha
  have hh' : Set.MapsTo x (a.toLinearMap.range : Set H) a.toLinearMap.range := by
    rintro z ⟨v,rfl⟩
    exact ⟨x v, DFunLike.congr_fun hh v⟩
  exact hh'.closure x.continuous hy
lemma cfc_mem (hM : IsVonNeumannAlgebra M) (f : ℝ → ℝ) {a : H →L[ℂ] H} (ha : a ∈ M) : cfc f a ∈ M := by
  rw [← SetLike.mem_coe, ← hM]
  intro y hy
  have hy' : Commute a y := hy a ha
  exact (hy'.cfc_real f).symm
lemma cut (hM : IsVonNeumannAlgebra M) {b : H →L[ℂ] H} (hb : b ∈ M) (hs : IsSelfAdjoint b) (hn : b ≠ 0) :
    ∃ a ∈ M, ∃ z ∈ M, a ≠ 0 ∧ b * z * a = a := by
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ spectrum ℝ b, r ≠ 0 := by
    by_contra! h
    exact hn (CFC.eq_zero_of_spectrum_subset_zero (R := ℝ) (a := b) (fun x hx => h x hx) hs)
  let f := fun t : ℝ => max 0 (t^2 - r^2/4)
  let g := fun t : ℝ => t / max (r^2/4) (t^2)
  have hrp : 0 < r^2/4 := by positivity
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := continuous_id.div (continuous_const.max (continuous_id.pow 2)) (fun t => ne_of_gt (hrp.trans_le (le_max_left _ _)))
  refine ⟨cfc f b, cfc_mem M hM _ hb, cfc g b, cfc_mem M hM _ hb, ?_, ?_⟩
  · intro h
    rw [← cfc_const_zero ℝ b] at h
    have h0 := (eqOn_of_cfc_eq_cfc h hf.continuousOn continuousOn_const hs) hr
    dsimp [f] at h0
    linarith [le_max_right (0 : ℝ) (r ^ 2 - r ^ 2 / 4)]
  · conv_lhs => lhs; lhs; rw [← cfc_id ℝ b]
    rw [← cfc_mul id g b continuousOn_id hg.continuousOn, ← cfc_mul (fun x => id x * g x) f b (continuous_id.mul hg).continuousOn hf.continuousOn]
    apply cfc_congr
    intro t ht
    dsimp [f,g]
    by_cases h : t^2 ≤ r^2/4
    · rw [max_eq_left (by linarith : t^2 - r^2/4 ≤ 0),mul_zero]
    · rw [max_eq_right (by linarith : r^2/4 ≤ t^2)]
      have hz : t ≠ 0 := by rintro rfl; norm_num at h; linarith
      field_simp
lemma proj_divides (hM : IsVonNeumannAlgebra M) (y : M) (hy : y ≠ 0) :
    ∃ z : M, IsProjection (y*z) ∧ y*z ≠ 0 := by
  let b : H →L[ℂ] H := (y : H →L[ℂ] H) * star (y : H →L[ℂ] H)
  have hb : b ∈ M := M.mul_mem y.property (star y : M).property
  have hbn : b ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    simp [b, CStarRing.norm_self_mul_star] at hnorm
    exact hy (Subtype.ext (by simpa using hnorm))
  obtain ⟨a,ha,z,hz,han,he⟩ := cut M hM hb (IsSelfAdjoint.mul_star_self _) hbn
  let K := a.toLinearMap.range.topologicalClosure
  let p := K.starProjection
  have hp := proj_range_mem M hM ha
  have hfix : ∀ v ∈ K, (b*z) v = v := by
    apply closure_minimal (t := {x | (b*z) x = x}) _ (isClosed_eq (b*z).continuous continuous_id)
    rintro x ⟨w,rfl⟩
    exact DFunLike.congr_fun he w
  have heq : b*z*p = p := by ext1 v; exact hfix _ (Submodule.starProjection_apply_mem ..)
  let t : M := ⟨star (y : H →L[ℂ] H) * z * p, M.mul_mem (M.mul_mem (star y : M).property hz) hp⟩
  have hh : y*t = (⟨p,hp⟩ : M) := Subtype.ext (by change _ * (_ * z * p) = p; simpa only [b,mul_assoc] using heq)
  refine ⟨t, ?_, ?_⟩ <;> rw [hh]
  · exact ⟨Subtype.ext (isStarProjection_starProjection.isIdempotentElem),Subtype.ext isStarProjection_starProjection.isSelfAdjoint⟩
  · intro h
    have h0 : p = 0 := congrArg Subtype.val h
    apply han
    ext1 v
    have hm : a v ∈ K := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ v)
    have hh0 : p (a v) = a v := Submodule.starProjection_eq_self_iff.mpr hm
    simpa only [h0, ContinuousLinearMap.zero_apply] using hh0.symm
lemma sum_normal (hM : IsVonNeumannAlgebra M) {ι : Type} (p : ι → M) (hp : ∀ i, IsProjection (p i)) (hort : ∀ i j, i ≠ j → p i * p j = 0) :
    ∃ e : M, IsProjection e ∧ (∀ x : H, HasSum (fun i => (p i : H →L[ℂ] H) x) ((e : H →L[ℂ] H) x)) ∧ ∀ i, e * p i = p i := by
  classical
  let q (s : Finset ι) : H →L[ℂ] H := ∑ i ∈ s, (p i : H →L[ℂ] H)
  have mul_s {s : Finset ι} {i : ι} (hi : i ∈ s) : q s * (p i : H →L[ℂ] H) = p i := by
    dsimp [q]
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
    · exact congrArg Subtype.val (hp i).1
    · intro j hj hji
      exact congrArg Subtype.val (hort j i hji)
  have mul_sub {s t : Finset ι} (h : s ⊆ t) : q t * q s = q s := by
    change q t * (∑ i ∈ s, _) = ∑ i ∈ s, _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => mul_s (h hi))
  have hq (s) : IsStarProjection (q s) := by
    refine ⟨mul_sub (s := s) le_rfl, ?_⟩
    change star (∑ i ∈ s, _) = ∑ i ∈ s, _
    rw [star_sum]
    exact Finset.sum_congr rfl (fun i _ => congrArg Subtype.val (hp i).2)
  let U := fun s => (q s).toLinearMap.range.topologicalClosure
  let K := (⨆ s, U s).topologicalClosure
  have hpr (s) : (U s).starProjection = q s := by
    apply ContinuousLinearMap.IsStarProjection.ext isStarProjection_starProjection (hq s)
    rw [Submodule.range_starProjection]
    have e : ((q s).toLinearMap.range : Set H) = {x | q s x = x} := by
      ext x
      constructor
      · rintro ⟨v,rfl⟩; exact DFunLike.congr_fun (hq s).1 v
      · exact fun h => ⟨x,h⟩
    apply SetLike.coe_injective
    change closure ((q s).toLinearMap.range : Set H) = _
    rw [e]; exact (isClosed_eq (q s).continuous continuous_id).closure_eq
  have hU : Monotone U := by
    intro s t h
    apply Submodule.topologicalClosure_mono
    rintro v ⟨w,rfl⟩
    exact ⟨(q s) w, DFunLike.congr_fun (mul_sub h) w⟩
  have hlim (x : H) : HasSum (fun i => (p i : H →L[ℂ] H) x) (K.starProjection x) := by
    have h := Submodule.starProjection_tendsto_closure_iSup U hU x
    simpa [HasSum,hpr,q,ContinuousLinearMap.sum_apply] using h
  have heM : K.starProjection ∈ M := by
    rw [← SetLike.mem_coe, ← hM]
    intro y hy
    ext1 x
    change y (K.starProjection x) = K.starProjection (y x)
    apply HasSum.unique (f := fun i => y ((p i : H →L[ℂ] H) x)) (y.hasSum (hlim x))
    have eq : (fun i => y ((p i : H →L[ℂ] H) x)) = (fun i => (p i : H →L[ℂ] H) (y x)) := funext fun i => (DFunLike.congr_fun (hy (p i) (p i).property) x).symm
    rw [eq]; exact hlim _
  refine ⟨⟨_,heM⟩, ⟨Subtype.ext isStarProjection_starProjection.isIdempotentElem,Subtype.ext isStarProjection_starProjection.isSelfAdjoint⟩, hlim, ?_⟩
  intro i
  apply Subtype.ext
  ext1 x
  apply Submodule.starProjection_eq_self_iff.mpr
  apply Submodule.le_topologicalClosure
  apply (le_iSup U {i})
  apply Submodule.le_topologicalClosure
  exact ⟨x,by simp [q]⟩
lemma ideal_proj (hM : IsVonNeumannAlgebra M) (I : Submodule ℂ M) (hr : ∀ a ∈ I, ∀ b, a*b ∈ I)
    (hn : ∀ (ι : Type) (p : ι → M) (s : M), (∀ i, IsProjection (p i)) → (∀ i j, i ≠ j → p i * p j = 0) → (∀ x : H, HasSum (fun i => (p i : H →L[ℂ] H) x) ((s : H →L[ℂ] H) x)) → (∀ i, p i ∈ I) → s ∈ I) :
    ∃ e ∈ I, IsProjection e ∧ ∀ a ∈ I, e*a = a := by
  classical
  let S : Set (Set M) := {s | (∀ a ∈ s, IsProjection a ∧ a ∈ I) ∧ s.Pairwise (fun a b => a*b = 0)}
  obtain ⟨s, hs, hm⟩ := zorn_subset (S := S) (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun a ha => Set.subset_sUnion_of_mem ha⟩
    refine ⟨?_, ?_⟩
    · rintro a ⟨t,ht,ha⟩; exact (hc ht).1 a ha
    · rintro a ⟨t,ht,ha⟩ b ⟨r,hr,hb⟩ hab
      rcases hchain.total ht hr with h|h
      · exact (hc hr).2 (h ha) hb hab
      · exact (hc ht).2 ha (h hb) hab)
  let p : s → M := Subtype.val
  have hp i : IsProjection (p i) := (hs.1 _ i.property).1
  have ho i j : i ≠ j → p i * p j = 0 := fun hij => hs.2 i.property j.property (fun h => hij (Subtype.ext h))
  obtain ⟨e,he,hl,hle⟩ := sum_normal M hM p hp ho
  have hei : e ∈ I := hn s p e hp ho hl fun i => (hs.1 _ i.property).2
  refine ⟨e,hei,he,?_⟩
  intro a ha
  by_contra bad
  let y := a - e*a
  have hy : y ≠ 0 := by simpa [y, sub_eq_zero, eq_comm] using bad
  obtain ⟨z,hz,hnz⟩ := proj_divides M hM y hy
  have hzi := hr y (I.sub_mem ha (hr _ hei _)) z
  have h0 : e*(y*z) = 0 := by simp [y,mul_sub, ←mul_assoc,he.1]
  have h0' : y*z*e = 0 := by simpa only [star_mul, hz.2, he.2,star_zero] using congrArg star h0
  have hx (b) (hb : b ∈ s) : y*z*b = 0 := by
    have eb : e*b=b := hle ⟨b,hb⟩
    calc _ = y*z*(e*b) := congrArg _ eb.symm
         _ = 0 := by rw [←mul_assoc,h0',zero_mul]
  have hx' (b) (hb : b ∈ s) : b*(y*z) = 0 := by simpa only [star_mul, (hs.1 b hb).1.2, hz.2, star_zero] using congrArg star (hx b hb)
  have hins : insert (y*z) s ∈ S := by
    refine ⟨?_, ?_⟩
    · intro b hb; rcases hb with h | h
      · subst b; exact ⟨hz,hzi⟩
      · exact hs.1 b h
    · intro b hb c hc hbc
      rcases hb with rfl|hb <;> rcases hc with rfl|hc
      · exact (hbc rfl).elim
      · exact hx _ hc
      · exact hx' _ hb
      · exact hs.2 hb hc hbc
  have hmem : y*z ∈ s := hm hins (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact hnz (by simpa [hz.1] using hx (y*z) hmem)
lemma bridge (hM : IsVonNeumannAlgebra M) (p : M →⋆ₐ[ℂ] M) (hn : IsNormalEndomorphism M p) (d : M → M) (z q : M) (hq : q ≠ 0)
    (d1 : d 1 = 1) (dm : ∀ x y, d (x*y) = d x * d y) (ds : ∀ x, d (star x) = star (d x))
    (ha : ∀ x, q * p (d x * z) = 0) (hb : ∀ r : M, (∀ x, r * d x = d x * r) → r*z=0 → r=0) : False := by
  let I : Submodule ℂ M := {
    carrier := {a | ∀ x, q*p (d x*a)=0}
    zero_mem' := by simp
    add_mem' := by intro a b ha hb x; simp only [mul_add,map_add,ha x,hb x,zero_add]
    smul_mem' := by intro c a ha x; simp only [mul_smul_comm,map_smul,ha x,smul_zero] }
  obtain ⟨e,he,hpe,hfix⟩ := ideal_proj M hM I (by
    intro a ha b x
    rw [←mul_assoc,map_mul,←mul_assoc,ha x,zero_mul]) (by
    intro ι v s hv ho hl hi x
    let T : H →L[ℂ] H := (q * p (d x) : M)
    have hh (i) : T * (p (v i) : H →L[ℂ] H) = 0 := congrArg Subtype.val (by simpa only [map_mul,mul_assoc] using hi i x : q * p (d x) * p (v i) = 0)
    apply Subtype.ext
    ext1 y
    have hlim := T.hasSum (hn ι v s hv ho hl y)
    have hz : (fun i => T ((p (v i) : H →L[ℂ] H) y)) = fun _ => 0 := funext fun i => DFunLike.congr_fun (hh i) y
    change HasSum (fun i => T ((p (v i) : H →L[ℂ] H) y)) _ at hlim
    rw [hz] at hlim
    rw [map_mul,← mul_assoc]
    exact hlim.unique hasSum_zero)
  have hde (x) : d x * e ∈ I := by intro y; rw [←mul_assoc,←dm]; exact he _
  have hlef (x) := hfix _ (hde x)
  have hcom (x) : e * d x = d x * e := by
    have hh := congrArg star (hlef (star x))
    simp only [ds,star_mul,star_star,hpe.2,mul_assoc] at hh
    exact hh.symm.trans (hlef x)
  have h0 := hb (1-e) (fun x => by simp only [sub_mul,mul_sub,one_mul,mul_one,hcom]) (by simp [sub_mul,hfix _ ha])
  have h1 : (1:M)=e := sub_eq_zero.mp h0
  have hh := he 1
  simp only [←h1,d1,one_mul,map_one,mul_one] at hh
  exact hq hh
end Analytic
section Algebraic
variable {A : Type} [Ring A] [StarRing A]
variable {J : Type} [Fintype J] [DecidableEq J]
structure Fam (s : J → A) : Prop where
  dot : ∀ i j, star (s i)*s j = if i=j then 1 else 0
  tot : ∑ i, s i * star (s i) = 1

def pack (s a : J → A) := ∑ i, s i * a i * star (s i)
lemma pack_r {s : J → A} (hs : Fam s) (a : J → A) (i : J) : pack s a * s i = s i * a i := by simp [pack,Finset.sum_mul,mul_assoc,hs.dot,mul_ite]
lemma pack_l {s : J → A} (hs : Fam s) (a : J → A) (i : J) : star (s i) * pack s a = a i * star (s i) := by simp [pack,Finset.mul_sum,←mul_assoc,hs.dot,ite_mul]
lemma ext_r {s : J → A} (hs : Fam s) {x y : A} (h : ∀ i, x*s i = y*s i) : x = y := by
  calc x = x * (∑ i, s i * star (s i)) := by rw [hs.tot,mul_one]
       _ = y * (∑ i, s i * star (s i)) := by simp only [Finset.mul_sum,← mul_assoc,h]
       _ = y := by rw [hs.tot,mul_one]
lemma pack_mul {s : J → A} (hs : Fam s) (a b : J → A) : pack s a * pack s b = pack s (fun i => a i * b i) := by
  apply ext_r hs; intro i; rw [mul_assoc,pack_r hs,←mul_assoc,pack_r hs,pack_r hs,mul_assoc]
lemma pack_star (s a : J → A) : star (pack s a) = pack s (fun i => star (a i)) := by simp [pack,star_mul,mul_assoc]

def it (f g : A → A) (x : A) := ∀ a, g a * x = x * f a
lemma it_mul {f g h : A → A} {a b : A} (ha : it g h a) (hb : it f g b) : it f h (a*b) := by intro x; rw [←mul_assoc,ha,mul_assoc,hb,←mul_assoc]
variable [Algebra ℂ A]
lemma it_star (f g : A →⋆ₐ[ℂ] A) {a : A} (h : it f g a) : it g f (star a) := by intro x; simpa only [star_mul,map_star,star_star] using (congrArg star (h (star x))).symm
lemma cross_zero (a b : A) (ha : star a * a = 1) (hb : star b * b = 1) (hs : a * star a + b * star b = 1) : star b * a = 0 := by
  have h := congrArg (fun x => star b * (x * a)) hs
  simp only [mul_add, add_mul, mul_one, mul_assoc, ha, one_mul] at h
  rw [← mul_assoc (star b), hb, one_mul] at h
  exact add_left_cancel (h.trans (add_zero _).symm)
lemma normed_pair (p : A →⋆ₐ[ℂ] A) (v w u : A) (hv : star v*v=1) (hw : star w*w=1) (hvw : v*star v+w*star w=1) (hu : star u*u=1) (hu' : u*star u=1)
    (he : ∀ m, p (p m)=u*(v*p m*star v+w*p m*star w)*star u) : ∃ s : Fin 2 → A, Fam s ∧ ∀ i, it p (p.comp p) (s i) := by
  let g : Fin 2 → A := ![v,w]
  have hg : Fam g := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [g,hv,hw,cross_zero v w hv hw hvw,cross_zero w v hw hv (by rw [add_comm,hvw])]
    · exact (Fin.sum_univ_two _).trans hvw
  let s := fun i => u * g i
  have hs : Fam s := by
    constructor
    · intro i j; dsimp [s]; rw [star_mul,mul_assoc,←mul_assoc (star u),hu,one_mul,hg.dot]
    · calc _ = u*(∑ i, g i*star (g i))*star u := by simp only [s,star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
           _ = 1 := by rw [hg.tot,mul_one,hu']
  refine ⟨s,hs,?_⟩
  intro i m
  change p (p m)*(u*g i) = u * g i * p m
  have hh : p (p m)=u * pack g (fun _ => p m) * star u := he m |>.trans (by rw [pack,Fin.sum_univ_two]; rfl)
  rw [hh,←mul_assoc _ u, mul_assoc _ (star u), hu,mul_one,mul_assoc,pack_r hg,mul_assoc]
def tri (s : Fin 2 → A) : Option (Fin 2) → A := fun i => i.elim (s 1) (fun j => s 0 * s j)
lemma tri_fam {s : Fin 2 → A} (hs : Fam s) : Fam (tri s) := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp [tri,star_mul,mul_assoc,hs.dot]
    · rw [←mul_assoc,hs.dot]; norm_num
    · rw [←mul_assoc (star (s 0)), hs.dot]; simp [hs.dot]
  · simp only [tri,Fintype.sum_option,Option.elim,star_mul]
    have hh : (∑ x, s 0 * s x * (star (s x) * star (s 0))) = s 0 * (∑ x, s x * star (s x)) * star (s 0) := by simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [hh,hs.tot,mul_one,add_comm]; simpa [Fin.sum_univ_two] using hs.tot
variable (p : A →⋆ₐ[ℂ] A) (s : Fin 2 → A) (t : Option (Fin 2) → A)
def f (p : A →⋆ₐ[ℂ] A) (i : Option (Fin 2)) := i.elim (StarAlgHom.id ℂ A) (fun _ => p)
def D (x : A) := pack t (fun i => f p i x)
def z := ∑ i, t i * i.elim 1 s
lemma coeff_span (hs : Fam s) (hi : ∀ j, it p (p.comp p) (s j))
    (irr : ∀ a, it p p a → ∃ c : ℂ, a = c • 1) (a : A) (ha : it (p.comp p) (p.comp p) a) :
    a ∈ Submodule.span ℂ (Set.range fun i : Fin 2 × Fin 2 => s i.1 * star (s i.2)) := by
  have hh : a = (∑ j, s j * star (s j)) * a * (∑ k, s k * star (s k)) := by rw [hs.tot, one_mul, mul_one]
  rw [hh, Finset.sum_mul, Finset.sum_mul]
  apply Submodule.sum_mem
  intro j hj
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  intro k hk
  obtain ⟨c,hc⟩ := irr _ (it_mul (it_mul (it_star p (p.comp p) (hi j)) ha) (hi k))
  have eq : s j * star (s j) * a * (s k * star (s k)) = s j * (star (s j) * a * s k) * star (s k) := by simp only [mul_assoc]
  rw [eq,hc,mul_smul_comm,mul_one,smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,k),rfl⟩)
lemma before [Nontrivial A] (ht : Fam t) (hs : Fam s) {r : A} (hr : ∀ x, r * D p t x = D p t x * r) (hz : r * z s t = 0)
    (dis : ∀ a, it (StarAlgHom.id ℂ A) p a → a = 0) (dis' : ∀ a, it p (StarAlgHom.id ℂ A) a → a = 0)
    (irr : ∀ a, it p p a → ∃ c : ℂ, a = c • 1) : r = 0 := by
  let b := fun i j => star (t i) * r * t j
  have hh (i j) : it (f p j) (f p i) (b i j) := by
    intro x
    change f p i x * (star (t i) * r * t j) = star (t i) * r * t j * f p j x
    calc _ = (f p i x * star (t i)) * r * t j := by simp [mul_assoc]
         _ = (star (t i) * D p t x) * r * t j := by rw [D,pack_l ht]
         _ = star (t i) * r * (D p t x * t j) := by rw [←mul_assoc, mul_assoc (star _), ← hr]; simp [mul_assoc]
         _ = _ := by rw [D,pack_r ht]; simp [mul_assoc]
  have eq (i) : ∑ j, b i j * j.elim 1 s = 0 := by
    simpa only [b,z,Finset.mul_sum,mul_assoc,mul_zero] using congrArg (fun x => star (t i) * x) hz
  have hleft (i) : b none (some i) = 0 := dis' _ (hh none (some i))
  have hright (i) : b (some i) none = 0 := dis _ (hh (some i) none)
  have allz (i j) : b i j = 0 := by
    cases i with
    | none => cases j with
      | none => simpa [Fintype.sum_option,hleft] using eq none
      | some j => exact hleft j
    | some i => cases j with
      | none => exact hright i
      | some j =>
        choose c hc using fun k => irr _ (hh (some i) (some k))
        have he : ∑ k, c k • s k = 0 := by simpa [Fintype.sum_option,hright,hc,smul_mul_assoc] using eq (some i)
        have he' := congrArg (fun x => star (s j) * x) he
        rw [hc]; fin_cases j <;> simpa [Fin.sum_univ_two,mul_add,mul_smul_comm,hs.dot] using he'
  apply ext_r ht
  intro j
  calc r * t j = (∑ i, t i * star (t i)) * (r * t j) := by rw [ht.tot,one_mul]
       _ = 0 := by simp only [Finset.sum_mul,mul_assoc]; apply Finset.sum_eq_zero; intro i _; rw [←mul_assoc (star _),show star (t i)*r*t j = 0 from allz i j,mul_zero]
       _ = 0*t j := (zero_mul _).symm
abbrev K := Option (Fin 2 × Fin 2)
lemma dep {v : K → A} {w : Fin 2 × Fin 2 → A} (h : ∀ i, v i ∈ Submodule.span ℂ (Set.range w)) :
    ∃ c : K → ℂ, (∑ i, c i • v i) = 0 ∧ ∃ i, c i ≠ 0 := by
  classical
  by_contra! hn
  let P := Submodule.span ℂ (Set.range w)
  let b (i : K) : P := ⟨_,h i⟩
  have hb : LinearIndependent ℂ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    apply hn c _ i
    simpa [b] using congrArg P.subtype hc
  letI : Module.Finite ℂ P := by dsimp [P]; exact Module.Finite.span_of_finite ℂ (Set.finite_range w)
  have hle := hb.fintype_card_le_finrank
  have hle' : Module.finrank ℂ P ≤ Fintype.card (Fin 2 × Fin 2) := finrank_range_le_card w
  have hh := hle.trans hle'
  norm_num [K] at hh
lemma after [Nontrivial A] (hs : Fam s) (ht : Fam t) (hi : ∀ j, it p (p.comp p) (s j))
    (hsp : ∀ a, it (p.comp p) (p.comp p) a → a ∈ Submodule.span ℂ (Set.range fun i : Fin 2 × Fin 2 => s i.1 * star (s i.2))) :
    ∃ q : A, q ≠ 0 ∧ ∀ x, q * p (D p t x * z s t) = 0 := by
  classical
  let w : K → A := fun o => o.elim (p (t none)) (fun ij => p (t (some ij.1)) * s ij.2)
  have td (i j) : star (p (t i))*p (t j) = if i=j then 1 else 0 := by rw [← map_star,← map_mul,ht.dot]; split <;> simp
  have wd (i j) : star (w i)*w j = if i=j then 1 else 0 := by
    cases i with
    | none => cases j <;> simp [w,←mul_assoc,td]
    | some i => cases j with
      | none => simp [w,star_mul,mul_assoc,td]
      | some j =>
        simp only [w,Option.elim,star_mul,mul_assoc]
        rw [← mul_assoc (star (p _)),td]
        by_cases h : i.1 = j.1 <;> simp [h,hs.dot,Prod.ext_iff]
  have tl (i x) : star (p (t i)) * p (D p t x) = p (f p i x) * star (p (t i)) := by simpa only [D,map_mul,map_star] using congrArg p (pack_l ht (fun i => f p i x) i)
  have adj (i x) : star (s i) * p (p x) = p x * star (s i) := by simpa only [StarAlgHom.comp_apply,star_mul,map_star,star_star] using congrArg star (hi i (star x))
  have wl (i x) : star (w i)*p (D p t x) = p x * star (w i) := by
    cases i with
    | none => exact tl none x
    | some i => simp only [w,Option.elim,star_mul,mul_assoc,tl]; rw [←mul_assoc]; change star _ * p (p x) * _ = _; rw [adj,mul_assoc]
  have tz (i) : star (t i) * z s t = i.elim 1 s := by rw [z,Finset.mul_sum]; simp only [←mul_assoc,ht.dot,ite_mul,one_mul,zero_mul]; simp
  have ptz (i) : star (p (t i)) * p (z s t) = p (i.elim 1 s) := by simpa only [map_mul,map_star] using congrArg p (tz i)
  have mem (i : K) := hsp (star (w i) * p (z s t)) (by
    cases i with
    | none => simp only [w,Option.elim,ptz,map_one]; intro x; simp
    | some i =>
      simp only [w,Option.elim,star_mul,mul_assoc,ptz]
      intro x
      change p (p x) * (star (s i.2) * p (s i.1)) = _
      rw [←mul_assoc,← adj, mul_assoc]
      have hh := congrArg p (hi i.1 x)
      simpa [StarAlgHom.comp_apply,map_mul,mul_assoc] using congrArg (fun a => star (s i.2)*a) hh)
  obtain ⟨c,hc,j,hj⟩ := dep mem
  refine ⟨∑ i, c i • star (w i), ?_, ?_⟩
  · intro h
    have h' := congrArg (fun a => a * w j) h
    change (∑ i, c i • star (w i)) * w j = 0*w j at h'
    rw [Finset.sum_mul] at h'
    simp only [smul_mul_assoc,wd,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,zero_mul] at h'
    simpa [hj] using h'
  · intro x
    rw [map_mul,←mul_assoc, Finset.sum_mul, Finset.sum_mul]
    simp only [smul_mul_assoc,wl,mul_assoc]
    calc _ = ∑ i, p x * (c i • (star (w i)*p (z s t))) := by simp only [mul_smul_comm]
         _ = 0 := by rw [←Finset.mul_sum,hc,mul_zero]
end Algebraic
section Normed
variable {A : Type} [NormedRing A] [StarRing A] [CStarRing A] [Algebra ℂ A] [Nontrivial A]
variable (p : A →⋆ₐ[ℂ] A) (s : Fin 2 → A)
lemma disjoint (irr : ∀ a, it p p a → ∃ c : ℂ, a = c • 1) (hs : ∀ i, it p (p.comp p) (s i))
    (dot : ∀ i j, star (s i)*s j = if i=j then 1 else 0) {a : A} (ha : it (StarAlgHom.id ℂ A) p a) : a = 0 := by
  by_contra hn
  obtain ⟨c,hc⟩ := irr _ (it_mul ha (it_star _ _ ha))
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hnorm := congrArg norm hc
    simp [CStarRing.norm_self_mul_star,hn] at hnorm
  have sur : Function.Surjective p := by
    intro y
    refine ⟨c⁻¹ • (star a * y * a), ?_⟩
    have hh := congrArg (fun t => t * star a) (ha (star a * y * a))
    change p _ * a * star a = a * (star a * y * a) * star a at hh
    rw [mul_assoc,hc,mul_smul_comm,mul_one] at hh
    have h2 : a * (star a * y * a) * star a = (a * star a) * y * (a * star a) := by simp only [mul_assoc]
    rw [h2,hc,smul_mul_assoc,one_mul,mul_smul_comm,mul_one] at hh
    rw [map_smul, (smul_right_injective _ hc0 hh),inv_smul_smul₀ hc0]
  have hi (i) : it (StarAlgHom.id ℂ A) p (s i) := fun x => by obtain ⟨y,rfl⟩ := sur x; exact hs i y
  obtain ⟨d,hd⟩ := irr _ (it_mul (hi 0) (it_star _ _ (hi 0)))
  have h1 := congrArg (fun x => star (s 1) * x * s 1) hd
  simp only [←mul_assoc,dot,show (1 : Fin 2) ≠ 0 by decide,if_false,if_true,zero_mul,mul_smul_comm,mul_one,smul_mul_assoc] at h1
  have hd0 : d = 0 := by apply Or.resolve_right (smul_eq_zero.mp h1.symm) one_ne_zero
  have h0 := congrArg (fun x => star (s 0) * x * s 0) hd
  simpa [←mul_assoc,dot,hd0] using h0
end Normed
end N47071
open N47071

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47071.main) := by
  rintro ⟨H,n,i,c,M,p,v,w,u,⟨⟨hM, _⟩,hnon,_⟩,hn,hir,hv,hw,hvw,hu,hu',he⟩
  haveI : Nontrivial M := hnon
  obtain ⟨s,hs,hi⟩ := normed_pair p v w u hv hw hvw hu hu' he
  let t := tri s
  have ht : Fam t := tri_fam hs
  have irr (a : M) (h : it p p a) := hir a (fun x => (h x).symm)
  obtain ⟨q,hq,ha⟩ := after p s t hs ht hi (coeff_span p s hs hi irr)
  apply bridge M hM p hn (D p t) (z s t) q hq _ _ _ ha
  · intro r hr hz
    have dis (a : M) (h : it (StarAlgHom.id ℂ M) p a) := N47071.disjoint p s irr hi hs.dot h
    apply before p s t ht hs hr hz dis _ irr
    intro a h
    simpa using congrArg star (dis _ (it_star _ _ h))
  · simpa only [D,pack,map_one,mul_one] using ht.tot
  · intro x y; simp only [D,map_mul,pack_mul ht]
  · intro x; simp only [D,map_star,pack_star]