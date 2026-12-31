import OMAReductions.R_mo_384850_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open Classical Polynomial Filter
open scoped nonZeroDivisors TensorProduct
namespace PathSpecialization

variable {L σ : Type} [Field L]

abbrev Forms (σ L : Type) [Field L] := MvPolynomial σ L
def PathField (L : Type) [Field L] : Type := FractionRing L[X]

namespace PathField
noncomputable instance instCommRing (L : Type) [Field L] : CommRing (PathField L) :=
  inferInstanceAs (CommRing (FractionRing L[X]))
noncomputable instance instField (L : Type) [Field L] : Field (PathField L) :=
  inferInstanceAs (Field (FractionRing L[X]))
noncomputable instance instAlgebra (L : Type) [Field L] : Algebra L[X] (PathField L) :=
  inferInstanceAs (Algebra L[X] (FractionRing L[X]))
noncomputable instance instIsFractionRing (L : Type) [Field L] :
    IsFractionRing L[X] (PathField L) :=
  inferInstanceAs (IsFractionRing L[X] (FractionRing L[X]))
noncomputable instance instAlgebraBase (L : Type) [Field L] : Algebra L (PathField L) :=
  ((algebraMap L[X] (PathField L)).comp Polynomial.C).toAlgebra
noncomputable instance instScalarTower (L : Type) [Field L] :
    IsScalarTower L L[X] (PathField L) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
end PathField

abbrev inc (L : Type) [Field L] := algebraMap L[X] (PathField L)

section Detection

lemma finiteTests {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : ι → V →ₗ[K] K) :
    ∃ s : Finset ι, ∀ x : V, (∀ i ∈ s, f i x = 0) → ∀ i, f i x = 0 := by
  let W (s : Finset ι) : Submodule K V := ⨅ i ∈ s, LinearMap.ker (f i)
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := wellFounded_lt.has_min (Set.range W) (Set.range_nonempty W)
  refine ⟨s,fun x hx i => ?_⟩
  have hle : W (insert i s) ≤ W s :=
    le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_insert_of_mem hj)
  have he : W s ≤ W (insert i s) := by
    by_contra hn
    exact hs _ ⟨insert i s,rfl⟩ (lt_of_le_not_ge hle hn)
  have h : x ∈ W (insert i s) := he (by simpa [W,Submodule.mem_iInf] using hx)
  exact (iInf₂_le i (Finset.mem_insert_self i s) : W (insert i s) ≤ LinearMap.ker (f i)) h

lemma detect [Finite σ] (u : σ → Set (PathField L)) (hu : ∀ i, (u i).Infinite) (m : ℕ) :
    ∃ s : Finset (Set.pi Set.univ u), ∀ P : Forms σ (PathField L), P.totalDegree ≤ m →
      (∀ a ∈ s, MvPolynomial.eval a.val P = 0) → P = 0 := by
  let V := MvPolynomial.restrictTotalDegree σ (PathField L) m
  let f : Set.pi Set.univ u → V →ₗ[PathField L] PathField L := fun a =>
    (MvPolynomial.aeval (R := PathField L) a.val).toLinearMap.comp V.subtype
  obtain ⟨s,hs⟩ := finiteTests (K := PathField L) (V := V) f
  refine ⟨s,fun P hp h => ?_⟩
  have hv : P ∈ V := (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp
  apply MvPolynomial.funext_set u hu
  intro a ha
  rw [map_zero]
  exact hs ⟨P,hv⟩ h ⟨a,ha⟩

lemma clearRow {ι : Type} [Fintype ι] (f : (ι → PathField L) →ₗ[PathField L] PathField L) :
    ∃ w : ι → L[X], ∀ y : ι → L[X],
      f (inc L ∘ y) = 0 ↔ ∑ i, w i * y i = 0 := by
  let e (i : ι) : ι → PathField L := Pi.single i 1
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite L[X]⁰ (fun i => f (e i))
  change ∀ i, ∃ a : L[X], inc L a = b.val • f (e i) at hb
  choose w hw using hb
  refine ⟨w,fun y => ?_⟩
  have h : inc L ∘ y = ∑ i, inc L (y i) • e i := by
    funext j
    simp [Finset.sum_apply,e,Pi.single_apply,Algebra.algebraMap_eq_smul_one]
  have hn := IsFractionRing.injective L[X] (PathField L)
  have hb' : inc L b.val ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero b (hn (h.trans (map_zero _).symm))
  have he : inc L (∑ i, w i * y i) = inc L b.val * f (inc L ∘ y) := by
    rw [h,map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_smul,hw i,Algebra.smul_def,smul_eq_mul]
    ring
  constructor
  · intro hfy
    exact hn (by rw [map_zero,he,hfy,mul_zero])
  · intro hy
    exact (mul_eq_zero.mp (he.symm.trans (by rw [hy,map_zero]))).resolve_left hb'

lemma recover {ι : Type} [Fintype ι] (V : Submodule (PathField L) (ι → PathField L))
    (π : L[X]) (hπ : π.natDegree = 1) (B C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ y z : ι → L[X], (inc L ∘ z) ∈ V →
      (∀ i, (y i).natDegree ≤ B*N+C) →
      (∀ i, π ^ ((B+1)*N) ∣ y i - z i) → (inc L ∘ y) ∈ V := by
  obtain ⟨s,hs⟩ := finiteTests (K := PathField L)
    (fun f : V.dualAnnihilator => f.val)
  have aux (f : V.dualAnnihilator) :
      ∀ᶠ N : ℕ in atTop, ∀ y z : ι → L[X], (inc L ∘ z) ∈ V →
        (∀ i, (y i).natDegree ≤ B*N+C) →
        (∀ i, π ^ ((B+1)*N) ∣ y i - z i) → f.val (inc L ∘ y) = 0 := by
    obtain ⟨w,hw⟩ := clearRow f.val
    filter_upwards [eventually_gt_atTop (C + Finset.univ.sup fun i => (w i).natDegree)]
      with N hN y z hz hy hd
    rw [hw]
    have h0 := (hw z).mp ((Submodule.mem_dualAnnihilator _).mp f.property _ hz)
    have hdiv : π ^ ((B+1)*N) ∣ ∑ i, w i * y i := by
      rw [← sub_zero (∑ i, w i * y i), ← h0, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hd i) _
    by_contra hn
    have hle := natDegree_le_of_dvd hdiv hn
    rw [natDegree_pow,hπ,mul_one,add_mul,one_mul] at hle
    have hlt : (∑ i, w i * y i).natDegree ≤
        Finset.univ.sup (fun i => (w i).natDegree) + (B*N+C) :=
      natDegree_sum_le_of_forall_le _ _ fun i hi =>
        natDegree_mul_le.trans (Nat.add_le_add (Finset.le_sup (f := fun i => (w i).natDegree) hi) (hy i))
    omega
  filter_upwards [eventually_all_finset s |>.mpr (fun f _ => aux f)] with N h y z hz hy hd
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  exact hs _ (fun i hi => h i hi y z hz hy hd) ⟨f,hf⟩

end Detection


section Degree

lemma complexity (p : Forms σ L) : ∃ b : ℕ, ∀ (T : Type) [CommRing T] (g : Forms σ L →+* T)
      (v : T → ℕ), (∀ x y, v (x+y) ≤ max (v x) (v y)) →
      (∀ x y, v (x*y) ≤ v x + v y) → (∀ a, v (g (MvPolynomial.C a)) = 0) →
      ∀ n : ℕ, (∀ i, v (g (MvPolynomial.X i)) ≤ n) → v (g p) ≤ b*n := by
  induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0,fun T _ g v _ _ h n _ => by simp [h]⟩
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      refine ⟨max a b,fun T _ g v u w h n e => ?_⟩
      rw [map_add,max_mul]
      exact (u _ _).trans (max_le_max (ha T g v u w h n e) (hb T g v u w h n e))
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hp
      refine ⟨a+1,fun T _ g v u w h n e => ?_⟩
      rw [map_mul,add_mul,one_mul]
      exact (w _ _).trans (Nat.add_le_add (ha T g v u w h n e) (e i))

def cost (p : Forms σ L) := (complexity p).choose

def width (F : (Forms σ L)[X]) :=
  (Finset.range (F.natDegree+1)).sup fun i => cost (F.coeff i)

lemma coeff_bound {S : Type} [CommRing S] (δ : S → ℕ)
    (hadd : ∀ x y, δ (x+y) ≤ max (δ x) (δ y))
    (hmul : ∀ x y, δ (x*y) ≤ δ x + δ y)
    (f : Forms σ L →+* S) (hc : ∀ a, δ (f (MvPolynomial.C a)) = 0)
    (d : ℕ) (hx : ∀ i, δ (f (MvPolynomial.X i)) ≤ d) (F : (Forms σ L)[X])
    (i : ℕ) (hi : i ≤ F.natDegree) :
    δ ((F.map f).coeff i) ≤ width F * d := by
  rw [coeff_map]
  exact ((complexity _).choose_spec S f δ hadd hmul hc d hx).trans
    (Nat.mul_le_mul_right d (Finset.le_sup (f := fun i => cost (F.coeff i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))

lemma root_bound (F : (Forms σ L)[X]) (hm : F.Monic)
    (w : σ → L[X]) (d : ℕ) (hd : ∀ i, (w i).natDegree ≤ d)
    (y : L[X]) (hy : (F.map (MvPolynomial.aeval w).toRingHom).eval y = 0) :
    y.natDegree ≤ width F * d := by
  let f := (MvPolynomial.aeval (R := L) w).toRingHom
  let G := F.map f
  have hg : G.Monic := hm.map _
  change G.eval y = 0 at hy
  by_contra! h
  have hp : 0 < G.natDegree := natDegree_pos_of_monic_of_aeval_eq_zero hg
    (by simpa [coe_aeval_eq_eval] using hy : aeval y G = 0)
  rw [eval_eq_sum_range,Finset.sum_range_succ,hg.coeff_natDegree,one_mul,
    add_eq_zero_iff_eq_neg] at hy
  have he := congrArg natDegree hy
  rw [natDegree_neg,natDegree_pow] at he
  have hc : ∀ a : L, (f (MvPolynomial.C a)).natDegree = 0 := by
    intro a
    have h : f (MvPolynomial.C a) = Polynomial.C a := by simp [f]
    rw [h]
    exact Polynomial.natDegree_C a
  have hx : ∀ i : σ, (f (MvPolynomial.X i)).natDegree ≤ d := by
    intro i
    have h : f (MvPolynomial.X i) = w i := by simp [f]
    rw [h]
    exact hd i
  have hb : (∑ i ∈ Finset.range G.natDegree, G.coeff i * y ^ i).natDegree ≤
      width F * d + (G.natDegree-1)*y.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
    · exact coeff_bound (S := L[X]) Polynomial.natDegree
        (fun p q => Polynomial.natDegree_add_le p q)
        (fun p q => Polynomial.natDegree_mul_le) f hc
        d hx F i (hi'.le.trans natDegree_map_le)
    · rw [natDegree_pow]
      exact Nat.mul_le_mul_right _ (by omega)
  rw [he] at hb
  have eq : (G.natDegree-1)*y.natDegree + y.natDegree = G.natDegree*y.natDegree := by
    rw [← Nat.succ_mul]
    simp only [Nat.succ_eq_add_one]
    rw [Nat.sub_add_cancel hp]
  omega

lemma subst_bound {S : Type} [CommRing S] [Nontrivial S] (F : (Forms σ L)[X]) (hm : F.Monic)
    (f : Forms σ L →+* MvPolynomial σ S)
    (hc : ∀ a, (f (MvPolynomial.C a)).totalDegree = 0)
    (hx : ∀ i, (f (MvPolynomial.X i)).totalDegree ≤ 1)
    (P : MvPolynomial σ S) (m : ℕ) (hp : P.totalDegree ≤ m) :
    ((F.map f).eval P).totalDegree ≤ width F + F.natDegree*m := by
  rw [eval_eq_sum_range,hm.natDegree_map]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply (MvPolynomial.totalDegree_mul _ _).trans
  refine Nat.add_le_add ?_ ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul h hp))
  have hcb := coeff_bound (S := MvPolynomial σ S) MvPolynomial.totalDegree
    (fun p q => MvPolynomial.totalDegree_add p q)
    (fun p q => MvPolynomial.totalDegree_mul p q)
    f hc 1 hx F i h
  simpa only [mul_one] using hcb

end Degree


section Lift

def atPoint {S : Type} [CommRing S] [Algebra L S] (w : σ → S)
    (F : (Forms σ L)[X]) := F.map (MvPolynomial.aeval w).toRingHom

lemma specialize {S T : Type} [CommRing S] [CommRing T] [Algebra L S] [Algebra L T]
    (φ : S →ₐ[L] T) (w : σ → S) (F : (Forms σ L)[X]) (y : S) :
    φ ((atPoint w F).eval y) = (atPoint (φ ∘ w) F).eval (φ y) := by
  have he : φ.comp (MvPolynomial.aeval (R := L) w) =
      MvPolynomial.aeval (R := L) (φ ∘ w) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hcomp : φ.toRingHom.comp (MvPolynomial.aeval (R := L) w).toRingHom =
      (MvPolynomial.aeval (R := L) (φ ∘ w)).toRingHom := by
    change (φ.comp (MvPolynomial.aeval (R := L) w)).toRingHom = _
    rw [he]
  unfold atPoint
  rw [Polynomial.eval_map, Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ (p := F)
    (f := (MvPolynomial.aeval w).toRingHom) (g := φ.toRingHom) y
  rw [hcomp] at h
  exact h

lemma sameMod (w w' : σ → L[X]) (F : (Forms σ L)[X]) (y y' q : L[X])
    (hw : ∀ i, q ∣ w i - w' i) (hy : q ∣ y - y') :
    q ∣ (atPoint w F).eval y - (atPoint w' F).eval y' := by
  let I := Ideal.span {q}
  let φ := Ideal.Quotient.mkₐ L I
  have iff (x z : L[X]) : q ∣ x-z ↔ φ x = φ z :=
    Ideal.mem_span_singleton.symm.trans (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).symm
  rw [iff,specialize,specialize,(iff _ _).mp hy,show φ ∘ w = φ ∘ w' from funext
    fun i => (iff _ _).mp (hw i)]

def liftSize (e n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (liftSize e n i) (e+n*liftSize e n i)

def line {S : Type} [CommRing S] (c : σ → S) (t : S) (i : σ) :=
  MvPolynomial.C (c i) + MvPolynomial.C t * MvPolynomial.X i

lemma line_degree {S : Type} [CommRing S] [Nontrivial S] (c : σ → S) (t : S) (i : σ) :
    (line c t i).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

lemma newton {ι : Type} (F : (Forms σ L)[X]) (hm : F.Monic)
    (c : σ → L[X]) (t : L[X]) (α β : L) (N : ℕ) (hn : 0 < N)
    (ht : (X-C α)^N ∣ t) (a : ι → σ → L[X]) (y : ι → L[X])
    (hy : ∀ j, (atPoint (fun i => c i + t * a j i) F).eval (y j) = 0)
    (hb : ∀ j, (y j).eval α = β)
    (hs : ((atPoint (fun i => (c i).eval α) F).derivative).eval β ≠ 0)
    (r : ℕ) :
    ∃ P : MvPolynomial σ L[X], P.totalDegree ≤ liftSize (width F) F.natDegree r ∧
      ∀ j, (X-C α)^((r+1)*N) ∣ y j - MvPolynomial.eval (a j) P := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0,by simp,fun j => isEmptyElim j⟩
  | inr h =>
    let j₀ := Classical.choice h
    let π := X-C α
    let w (j : ι) (i : σ) := c i + t * a j i
    let G (j : ι) := atPoint (w j) F
    let d := (G j₀).derivative.eval (y j₀)
    have hw (j : ι) (i : σ) : π^N ∣ w j i - w j₀ i := by
      simp only [w,add_sub_add_left_eq_sub,← mul_sub]
      exact dvd_mul_of_dvd_left ht _
    have ht0 : t.eval α = 0 :=
      dvd_iff_isRoot.mp ((dvd_pow_self π hn.ne').trans ht)
    have hd : d.eval α ≠ 0 := by
      change Polynomial.aeval (R := L) α d ≠ 0
      have he : (G j₀).derivative = atPoint (w j₀) F.derivative := by
        simp [G,atPoint,derivative_map]
      unfold d
      rw [he,specialize]
      simpa [Function.comp_def,w,coe_aeval_eq_eval,ht0,hb,atPoint,derivative_map] using hs
    have cp : IsCoprime (π^N) d :=
      ((irreducible_X_sub_C α).coprime_iff_not_dvd.mpr
        (fun e => hd (dvd_iff_isRoot.mp e))).pow_left
    obtain ⟨u,v,hv⟩ := cp
    have hbase (j : ι) : π^N ∣ y j - y j₀ := by
      let z := y j - y j₀
      have hz : z.eval α = 0 := by simp [z,hb]
      obtain ⟨s,hs'⟩ := exists_mul_sq_add_linear_part_eq_eval_add (G j₀) (y j₀) z
      rw [show y j₀ + z = y j by unfold z; abel,show (G j₀).eval (y j₀) = 0 from hy _,add_zero] at hs'
      have hdv : π^N ∣ (G j₀).eval (y j) := by
        have hh := sameMod (w j) (w j₀) F (y j) (y j) (π^N) (hw j) (by simp)
        rw [show (atPoint (w j) F).eval (y j) = 0 from hy j,zero_sub,dvd_neg] at hh
        exact hh
      have cp' : IsCoprime (π^N) (s*z+d) := by
        apply IsCoprime.pow_left
        apply (irreducible_X_sub_C α).coprime_iff_not_dvd.mpr
        intro he
        have he' : (s*z+d).eval α = 0 := dvd_iff_isRoot.mp he
        exact hd (by simpa [hz] using he')
      apply cp'.dvd_of_dvd_mul_left
      change π^N ∣ (s*z+d)*z
      rw [show (s*z+d)*z = (G j₀).eval (y j) by rw [← hs']; unfold d; ring]
      exact hdv
    induction r with
    | zero => exact ⟨MvPolynomial.C (y j₀),by simp [liftSize],by simpa using hbase⟩
    | succ r ih =>
      obtain ⟨P,hP,herr⟩ := ih
      let H := (atPoint (line c t) F).eval P
      refine ⟨P - MvPolynomial.C v * H,?_,?_⟩
      · have hH : H.totalDegree ≤ width F + F.natDegree * liftSize (width F) F.natDegree r :=
          subst_bound F hm _ (by intro x; simp)
            (by intro i; simpa using line_degree c t i) P _ hP
        apply (MvPolynomial.totalDegree_sub _ _).trans
        exact max_le_max hP ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hH))
      intro j
      let x := MvPolynomial.eval (a j) P
      let z := y j - x
      have hx : π^N ∣ z := (pow_dvd_pow π (show N ≤ (r+1)*N by nlinarith)).trans (herr j)
      have hx' : π^N ∣ x - y j₀ := by
        rw [show x - y j₀ = (y j - y j₀) - z by unfold z; abel]
        exact dvd_sub (hbase j) hx
      have hD : π^N ∣ (G j).derivative.eval x - d := by
        simpa only [G,d,atPoint,derivative_map] using sameMod (w j) (w j₀) F.derivative x (y j₀)
          (π^N) (hw j) hx'
      obtain ⟨s,htay⟩ := exists_mul_sq_add_linear_part_eq_eval_add (G j) x z
      rw [show x+z = y j by unfold z; abel,show (G j).eval (y j) = 0 from hy j] at htay
      have hv' : π^N ∣ 1 - v*((G j).derivative.eval x + s*z) := by
        rw [show 1 - v*((G j).derivative.eval x + s*z) =
          u*π^N - v*(((G j).derivative.eval x-d) + s*z) by linear_combination -hv]
        exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right
          (dvd_add hD (dvd_mul_of_dvd_right hx _)) _)
      have hEval : MvPolynomial.eval (a j) H = (G j).eval x := by
        let φ : MvPolynomial σ L[X] →ₐ[L] L[X] :=
          (MvPolynomial.aeval (R := L[X]) (a j)).restrictScalars L
        change φ ((atPoint (line c t) F).eval P) = _
        rw [specialize,show φ ∘ line c t = w j by funext i; simp [φ,line,w]]
        rfl
      rw [map_sub,map_mul,MvPolynomial.eval_C,hEval]
      change π^((r+1+1)*N) ∣ y j - (x-v*(G j).eval x)
      rw [add_mul (r+1) 1,one_mul,pow_add,show y j - (x-v*(G j).eval x) =
        z * (1-v*((G j).derivative.eval x + s*z)) by
          rw [show y j = z+x by unfold z; abel]
          linear_combination v * htay]
      exact mul_dvd_mul (herr j) hv'

end Lift


section Obstructions

abbrev FF (σ L : Type) [Field L] := FractionRing (Forms σ L)

structure Test (σ L : Type) [Field L] where
  F : (Forms σ L)[X]
  mon : F.Monic
  sep : (F.map (algebraMap _ (FF σ L))).Separable
  no : ∀ y : FF σ L, (F.map (algebraMap _ (FF σ L))).eval y ≠ 0

def Test.disc (A : Test σ L) : Forms σ L := A.F.resultant A.F.derivative

lemma Test.good (A : Test σ L) : A.disc ≠ 0 ∧
    ∀ w : σ → L, MvPolynomial.eval w A.disc ≠ 0 →
      ∀ β, (atPoint w A.F).eval β = 0 → (atPoint w A.F).derivative.eval β ≠ 0 := by
  let j := algebraMap (Forms σ L) (FF σ L)
  have hj := IsFractionRing.injective (Forms σ L) (FF σ L)
  have h : IsCoprime (A.F.map j) (A.F.derivative.map j) := by
    rw [← derivative_map]
    exact A.sep
  constructor
  · have hh := resultant_ne_zero _ _ h
    rw [natDegree_map_eq_of_injective hj,natDegree_map_eq_of_injective hj,
      resultant_map_map] at hh
    exact fun he => hh (congrArg j he |>.trans (map_zero _))
  intro w hw β hb hd
  have hn : A.F.natDegree ≠ 0 := by
    intro e
    have he := eq_C_of_natDegree_eq_zero e
    -- Degree zero has no roots at the chosen point.
    rw [atPoint,he,map_C,eval_C] at hb
    have he' := A.mon.coeff_natDegree
    rw [e] at he'
    simp [he'] at hb
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant A.F A.F.derivative
    le_rfl le_rfl (Or.inl hn)
  have hh := congrArg (fun P : (Forms σ L)[X] => (P.map (MvPolynomial.aeval (R := L) w).toRingHom).eval β) he
  unfold atPoint at hb hd
  rw [derivative_map] at hd
  apply hw
  change MvPolynomial.eval w (A.F.resultant A.F.derivative) = 0
  have hh' : (MvPolynomial.aeval (R := L) w).toRingHom
      (A.F.resultant A.F.derivative) = 0 := by
    simpa only [Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C,hb,hd,
      zero_mul,add_zero] using hh.symm
  simpa only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,MvPolynomial.aeval_eq_eval] using hh'

lemma integralRoot {D K : Type} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Field K] [Algebra D K] [IsFractionRing D K] (F : D[X]) (hm : F.Monic)
    (y : K) (hy : (F.map (algebraMap _ K)).eval y = 0) :
    ∃ x : D, F.eval x = 0 := by
  have hi : IsIntegral D y := ⟨F,hm,by rwa [← eval_map]⟩
  obtain ⟨x,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [eval_map_apply] at hy
  exact ⟨x, IsFractionRing.injective D K (hy.trans (map_zero _).symm)⟩

lemma affine_nonzero (A : Test σ L) (c : σ → PathField L) (t : PathField L) (ht : t ≠ 0)
    (Q : Forms σ (PathField L)) : (atPoint (line c t) A.F).eval Q ≠ 0 := by
  intro he
  let K := FF σ L
  let j := algebraMap (Forms σ L) K
  let i := j.comp MvPolynomial.C
  let U := FractionRing K[X]
  let r := algebraMap K[X] U
  let g := r.comp (mapRingHom i)
  have hg : Function.Injective g := (IsFractionRing.injective K[X] U).comp
    (Polynomial.map_injective i i.injective)
  let ψ : PathField L →+* U := IsFractionRing.lift hg
  let z (a : σ) := (r (C (j (MvPolynomial.X a))) - ψ (c a)) / ψ t
  let φ := MvPolynomial.eval₂Hom ψ z
  have eq : φ.comp (MvPolynomial.aeval (R := L) (line c t)).toRingHom =
      r.comp (C.comp j) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change φ (MvPolynomial.aeval (line c t) (MvPolynomial.C (σ := σ) x)) = _
      rw [MvPolynomial.aeval_C]
      change φ (MvPolynomial.C (algebraMap L (PathField L) x)) = _
      rw [MvPolynomial.eval₂Hom_C,IsScalarTower.algebraMap_apply L L[X] (PathField L)]
      simp [ψ,IsFractionRing.lift_algebraMap,g,algebraMap_eq,i]
    · intro a
      have ht' : ψ t ≠ 0 := (map_ne_zero ψ).mpr ht
      change φ (MvPolynomial.aeval (R := L) (line c t) (MvPolynomial.X a)) = _
      rw [MvPolynomial.aeval_X]
      simp [line,φ,z,mul_div_cancel₀ _ ht']
  have eq' := congrArg φ he
  unfold atPoint at eq'
  rw [map_zero,← eval_map_apply,Polynomial.map_map,eq,← Polynomial.map_map] at eq'
  obtain ⟨x,hx⟩ := integralRoot _ (A.mon.map (C.comp j)) _ eq'
  apply A.no (x.eval 0)
  have h := congrArg (evalRingHom (0 : K)) hx
  rw [map_zero,← eval_map_apply,Polynomial.map_map,← RingHom.comp_assoc,
    show (evalRingHom (0 : K)).comp C = RingHom.id K by apply RingHom.ext; intro a; simp,RingHom.id_comp] at h
  exact h

variable {ι : Type} [Fintype ι]

def degLimit (A : Test σ L) (B : ℕ) :=
  width A.F + A.F.natDegree * liftSize (width A.F) A.F.natDegree B

lemma exclude (A : Test σ L) (a : ι → σ → L[X]) (α β : L) (B D : ℕ)
    (c : σ → L[X]) (hs : (atPoint (fun i => (c i).eval α) A.F).derivative.eval β ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ t : L[X], t ≠ 0 → (X-C α)^N ∣ t →
    ∀ y : ι → L[X], (∀ j, (atPoint (fun i => c i + t * a j i) A.F).eval (y j) = 0) →
      (∀ j, (y j).eval α = β) → (∀ j, (y j).natDegree ≤ B*N+D) →
      ∃ P : Forms σ (PathField L), P ≠ 0 ∧ P.totalDegree ≤ degLimit A B ∧
        ∀ j, MvPolynomial.eval (inc L ∘ a j) P = 0 := by
  let m := liftSize (width A.F) A.F.natDegree B
  let V := MvPolynomial.restrictTotalDegree σ (PathField L) m
  let ev : V →ₗ[PathField L] (ι → PathField L) := LinearMap.pi fun j =>
    (MvPolynomial.aeval (R := PathField L) (inc L ∘ a j)).toLinearMap.comp V.subtype
  filter_upwards [eventually_gt_atTop 0,recover ev.range (X-C α)
    (natDegree_X_sub_C _) B D] with N hn hr t ht hd y hy hb hy'
  obtain ⟨P,hP,hz⟩ := newton A.F A.mon c t α β N hn hd a y hy hb hs B
  let z j := MvPolynomial.eval (a j) P
  have hv : inc L ∘ z ∈ ev.range := by
    have hdeg : MvPolynomial.map (inc L) P ∈ V := by
      unfold V
      rw [MvPolynomial.mem_restrictTotalDegree]
      unfold MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective _ _)]
      exact hP
    refine ⟨⟨_,hdeg⟩,?_⟩
    funext j
    change MvPolynomial.eval (inc L ∘ a j) (MvPolynomial.map (inc L) P) = inc L (z j)
    unfold z
    rw [MvPolynomial.eval_map,MvPolynomial.eval₂_comp]
  obtain ⟨Q,hQ⟩ := hr y z hv hy' hz
  let w := line (inc L ∘ c) (inc L t)
  have ht' : inc L t ≠ 0 := fun e => ht (IsFractionRing.injective _ _ (e.trans (map_zero _).symm))
  refine ⟨(atPoint w A.F).eval Q.val,affine_nonzero A _ _ ht' _,?_,?_⟩
  · refine subst_bound A.F A.mon (MvPolynomial.aeval w).toRingHom ?_ ?_ Q.val m
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp Q.property)
    · intro x; simp
    · intro i
      simpa [w] using line_degree (inc L ∘ c) (inc L t) i
  intro j
  let φ := (MvPolynomial.aeval (R := PathField L) (inc L ∘ a j)).restrictScalars L
  let ψ := IsScalarTower.toAlgHom L L[X] (PathField L)
  have hw : φ ∘ w = ψ ∘ (fun i => c i + t * a j i) := by
    funext i
    simp [φ,w,line,ψ,inc]
  have eq : φ Q.val = ψ (y j) := congrFun hQ j
  change φ _ = 0
  rw [specialize,hw,eq,← specialize,hy,map_zero]

end Obstructions


section Avoidance

variable {k : Type} [Field k] [Finite k] [Algebra k L] [IsAlgClosure k L]
  [Fintype σ] {J : Type} [Fintype J]

def extP (k L : Type) [Field k] [Field L] [Algebra k L] :=
  mapRingHom (algebraMap k L)

omit [Finite k] [IsAlgClosure k L] in
lemma injP : Function.Injective (extP k L) :=
  Polynomial.map_injective _ (algebraMap k L).injective

omit [IsAlgClosure k L] [Fintype σ] in
lemma center (b : σ → k[X]) (m : k[X]) (hm : m ≠ 0) (H : Forms σ L) (hh : H ≠ 0) :
    ∃ v : σ → k[X], (∀ i, 0 < (b i + m*v i).natDegree) ∧
      MvPolynomial.aeval (extP k L ∘ (fun i => b i + m*v i)) H ≠ 0 := by
  let f i (x : k[X]) := extP k L (b i + m*x)
  let U i := Set.range (f i) \ Set.range (extP k L ∘ (C : k → k[X]))
  have hu (i : σ) : (U i).Infinite := by
    apply Set.Infinite.sdiff _ (Set.finite_range _)
    apply Set.infinite_range_of_injective
    exact fun x y e => mul_left_cancel₀ hm (add_left_cancel (injP e))
  by_contra! h
  apply hh
  apply MvPolynomial.map_injective (algebraMap L L[X]) (FaithfulSMul.algebraMap_injective _ _)
  rw [map_zero]
  apply MvPolynomial.funext_set U hu
  intro w hw
  choose v hv using fun i => (hw i (Set.mem_univ i)).1
  have he : extP k L ∘ (fun i => b i + m*v i) = w := funext hv
  have hp (i : σ) : 0 < (b i + m*v i).natDegree := by
    apply Nat.pos_of_ne_zero
    intro e
    exact (hw i (Set.mem_univ i)).2 ⟨_,(congrArg (extP k L)
      (eq_C_of_natDegree_eq_zero e).symm).trans (hv i)⟩
  rw [map_zero,MvPolynomial.eval_map,← he]
  exact h v hp

abbrev Label (A : J → Test σ L) (w : σ → L) :=
  Σ j, {β : L // (atPoint w (A j).F).eval β = 0}

instance labelFinite (A : J → Test σ L) (w : σ → L) : Finite (Label A w) := by
  have h (j : J) : Finite {β : L // (atPoint w (A j).F).eval β = 0} :=
    (finite_setOfPred_isRoot ((A j).mon.map (MvPolynomial.aeval w).toRingHom).ne_zero).to_subtype
  unfold Label
  let hfin := h
  infer_instance

omit [Finite k] [IsAlgClosure k L] in
lemma grid (A : J → Test σ L) (c : σ → L[X]) (α : L)
    (hs : ∀ j, MvPolynomial.eval (fun i => (c i).eval α) (A j).disc ≠ 0)
    (p m : k[X]) (hp : p ≠ 0) (hm : m ≠ 0) (hα : (extP k L p).eval α = 0) :
    ∀ᶠ N : ℕ in atTop, ∃ a : σ → k[X], ∀ j y,
      (atPoint (fun i => c i + extP k L (m*p^N) * extP k L (a i)) (A j).F).eval y ≠ 0 := by
  let w (i : σ) := (c i).eval α
  let Z := Label A w
  let hFintypeZ : Fintype Z := Fintype.ofFinite _
  let W := Finset.univ.sup fun j => width (A j).F
  let B := W * p.natDegree
  let l (z : Z) := degLimit (A z.1) B
  let u := inc L ∘ extP k L
  have hu : (Set.range u).Infinite := Set.infinite_range_of_injective
    ((IsFractionRing.injective L[X] (PathField L)).comp (injP (k := k) (L := L)))
  obtain ⟨s,hs'⟩ := detect (σ := σ) (fun _ => Set.range u) (fun _ => hu) (∑ z, l z)
  choose a ha using fun (j : s) (i : σ) => j.val.property i (Set.mem_univ i)
  let b (j : s) := extP k L ∘ a j
  let d := Finset.univ.sup fun i => (c i).natDegree
  let e := Finset.univ.sup fun j : s => Finset.univ.sup fun i => (b j i).natDegree
  let D := W * (d + m.natDegree + e)
  have aux (z : Z) (I : Set s) := exclude (A z.1) (fun j : I => b j.val)
    α z.2.val B D c ((A z.1).good.2 w (hs z.1) z.2.val z.2.property)
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun z =>
    eventually_all.mpr fun I => aux z I] with N hn hN
  let t := extP k L (m*p^N)
  have ht : t ≠ 0 := fun h => mul_ne_zero hm (pow_ne_zero N hp)
    (injP (h.trans (map_zero _).symm))
  have ht' : (X-C α)^N ∣ t := by
    unfold t
    rw [map_mul,map_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hα) N) _
  have ht0 : t.eval α = 0 :=
    dvd_iff_isRoot.mp ((dvd_pow_self _ hn.ne').trans ht')
  by_contra! bad
  choose j y hy using fun i : s => bad (a i)
  have hy' (i : s) : (atPoint w (A (j i)).F).eval ((y i).eval α) = 0 := by
    have h := congrArg (Polynomial.aeval (R := L) α) (hy i)
    rw [specialize,map_zero] at h
    simpa only [Function.comp_def,w,coe_aeval_eq_eval,eval_add,eval_mul,show (extP k L (m*p^N)).eval α = 0 from ht0,zero_mul,add_zero] using h
  let label : s → Z := fun i => ⟨j i,(y i).eval α,hy' i⟩
  have bound (i : s) : (y i).natDegree ≤ B*N+D := by
    have he (r : σ) : (c r + t * b i r).natDegree ≤
        p.natDegree*N + (d + m.natDegree + e) := by
      have hd : (c r).natDegree ≤ d := Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ r)
      have hb : (b i r).natDegree ≤ e := le_trans
        (Finset.le_sup (f := fun r => (b i r).natDegree) (Finset.mem_univ r))
        (Finset.le_sup (f := fun j : s => Finset.univ.sup fun r => (b j r).natDegree) (Finset.mem_univ i))
      have hdeg : t.natDegree ≤ m.natDegree + N*p.natDegree := by
        change ((m*p^N).map (algebraMap k L)).natDegree ≤ _
        exact natDegree_map_le.trans (natDegree_mul_le.trans (by rw [natDegree_pow]))
      refine (natDegree_add_le _ _).trans ?_
      apply max_le
      · omega
      · apply natDegree_mul_le.trans
        rw [Nat.mul_comm p.natDegree]
        omega
    apply (root_bound _ (A (j i)).mon _ _ he _ (hy i)).trans
    unfold B D
    rw [mul_assoc,← mul_add]
    exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun j => width (A j).F) (Finset.mem_univ _))
  have vanish (z : Z) : ∃ P : Forms σ (PathField L), P ≠ 0 ∧ P.totalDegree ≤ l z ∧
      ∀ i : s, label i = z → MvPolynomial.eval i.val.val P = 0 := by
    let I : Set s := {i | label i = z}
    obtain ⟨P,hp',hd,hv⟩ := hN z I t ht ht' (fun i => y i.val)
      (fun i => by
        have eq : j i.val = z.1 := congrArg Sigma.fst (show label i.val = z from i.property)
        rw [← eq]; exact hy _)
      (fun i => congrArg (fun x : Z => x.2.val) (show label i.val = z from i.property))
      (fun i => bound _)
    refine ⟨P,hp',hd,fun i hi => ?_⟩
    rw [← show inc L ∘ b i = i.val.val from funext (ha i)]
    exact hv ⟨i,hi⟩
  choose P hP hd hv using vanish
  apply (Finset.prod_ne_zero_iff.mpr (fun i _ => hP i) : ∏ i, P i ≠ 0)
  apply hs'
  · exact (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => hd i)
  intro i hi
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (label ⟨i,hi⟩)) (hv _ ⟨i,hi⟩ rfl)

lemma avoid (A : J → Test σ L) (H : Forms σ L) (hh : H ≠ 0)
    (b : σ → k[X]) (m : k[X]) (hm : m ≠ 0) :
    ∃ u : σ → k[X], (∀ i, 0 < (b i + m*u i).natDegree) ∧
    let w := extP k L ∘ (fun i => b i + m*u i)
    MvPolynomial.aeval w H ≠ 0 ∧ ∀ j y, (atPoint w (A j).F).eval y ≠ 0 := by
  let T := H * ∏ j, (A j).disc
  obtain ⟨v,hv,he⟩ := center b m hm T
    (mul_ne_zero hh (Finset.prod_ne_zero_iff.mpr fun j _ => (A j).good.1))
  let c₀ i := b i + m*v i
  let c := extP k L ∘ c₀
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  obtain ⟨α,hα⟩ := (finite_setOfPred_isRoot he).exists_notMem
  let p := minpoly k α
  have hi := Algebra.IsIntegral.isIntegral (R := k) α
  have hp : p ≠ 0 := minpoly.ne_zero hi
  have hp' : 0 < p.natDegree := minpoly.natDegree_pos hi
  have hroot : (extP k L p).eval α = 0 := by
    change (p.map _).eval α = _
    rw [eval_map,← aeval_def,minpoly.aeval]
  let w i := (c i).eval α
  have hw : MvPolynomial.eval w T ≠ 0 := by
    change (Polynomial.aeval α) (MvPolynomial.aeval c T) ≠ 0 at hα
    rw [MvPolynomial.comp_aeval_apply] at hα
    exact hα
  unfold T at hw
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hw
  obtain ⟨N,hN,a,ha⟩ := ((eventually_gt_atTop (Finset.univ.sup fun i => (c₀ i).natDegree)).and
    (grid A c α (fun j => hw.2 j (Finset.mem_univ _)) p m hp hm hroot)).exists
  refine ⟨fun i => v i + p^N*a i,?_,?_⟩
  · intro i
    rw [mul_add,← add_assoc]
    by_cases h : a i = 0
    · simpa [h] using hv i
    have hn : (c₀ i).natDegree < N :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i => (c₀ i).natDegree) (Finset.mem_univ i)) hN
    have hd : (c₀ i).natDegree < (m*(p^N*a i)).natDegree := by
      rw [natDegree_mul hm (mul_ne_zero (pow_ne_zero _ hp) h),natDegree_mul (pow_ne_zero _ hp) h,
        natDegree_pow]
      nlinarith
    rw [natDegree_add_eq_right_of_natDegree_lt hd]
    exact Nat.zero_lt_of_lt hd
  · have hn : N ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hN)
    have e : extP k L ∘ (fun i => b i + m*(v i + p^N*a i)) =
        fun i => c i + extP k L (m*p^N)*extP k L (a i) := by
      funext i
      simp only [Function.comp_apply,c,c₀,map_add,map_mul]
      ring
    dsimp only
    rw [e]
    refine ⟨fun h => hw.1 ?_,ha⟩
    have he' := congrArg (Polynomial.aeval (R := L) α) h
    rw [MvPolynomial.comp_aeval_apply,map_zero] at he'
    have h0 : (extP k L (m*p^N)).eval α = 0 := by simp [hroot,hn]
    have hfun : (fun i => (Polynomial.aeval (R := L) α)
        (c i + extP k L (m*p^N) * extP k L (a i))) = w := by
      funext i
      rw [map_add, map_mul]
      change (c i).eval α + ((extP k L (m*p^N)).eval α) *
        ((extP k L (a i)).eval α) = (c i).eval α
      rw [h0, zero_mul, add_zero]
    rw [hfun] at he'
    simpa only [MvPolynomial.aeval_eq_eval] using he'

end Avoidance


section Factors

variable {R S : Type} [CommRing R] [CommRing S]

abbrev Res (p : Ideal R) [p.IsPrime] := FractionRing (R ⧸ p)
def red (p : Ideal R) [p.IsPrime] : R →+* Res p :=
  (algebraMap _ _).comp (Ideal.Quotient.mk p)

lemma red_zero (p : Ideal R) [p.IsPrime] (x : R) : red p x = 0 ↔ x ∈ p := by
  rw [red,RingHom.comp_apply,IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]

lemma extendRed (p : Ideal R) [p.IsPrime] {K : Type} [Field K] (g : R →+* K)
    (he : RingHom.ker g = p) : ∃ i : Res p →+* K, i.comp (red p) = g := by
  subst p
  refine ⟨IsFractionRing.lift g.kerLift_injective,?_⟩
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply,red,RingHom.comp_apply,IsFractionRing.lift_algebraMap]
  rfl

lemma liftPrime [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (p : Ideal R) [p.IsPrime] : ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap (algebraMap R S) = p := by
  obtain ⟨Q,_,h,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) p ⊥
    (by simp [← RingHom.ker_eq_comap_bot])
  exact ⟨Q,h,e⟩

lemma redOver [Algebra R S] {p : Ideal R} [p.IsPrime] {Q : Ideal S} [Q.IsPrime]
    (h : Q.comap (algebraMap R S) = p) :
    ∃ i : Res p →+* Res Q, i.comp (red p) = (red Q).comp (algebraMap R S) := by
  apply extendRed
  apply Ideal.ext
  intro x
  rw [RingHom.mem_ker,RingHom.comp_apply,red_zero]
  exact SetLike.ext_iff.mp h x

def pieces (s : Multiset S) : S[X] := (s.map fun x => X-C x).prod

lemma subpiece [IsDomain S] {K : Type} [Field K] (g : S →+* K)
    (f : S[X]) (hm : f.Monic) (hs : f.Splits) (q : K[X]) (hq : q.Monic)
    (hd : q ∣ f.map g) :
    ∃ s ∈ f.roots.powerset, (pieces s).map g = q := by
  have hle := roots.le_of_dvd (hm.map g).ne_zero hd
  rw [hs.roots_map_of_ne_zero (hm.map g).ne_zero] at hle
  have hx := Multiset.mem_powersetCard.mpr ⟨hle,rfl⟩
  rw [Multiset.powersetCard_map] at hx
  obtain ⟨s,hsub,he⟩ := Multiset.mem_map.mp hx
  refine ⟨s,Multiset.mem_powerset.mpr (Multiset.mem_powersetCard.mp hsub).1,?_⟩
  have hh := (hs.map g).of_dvd (hm.map g).ne_zero hd
  conv_rhs => rw [hh.eq_prod_roots_of_monic hq,← he]
  simp [pieces,Polynomial.map_multiset_prod,Multiset.map_map]

lemma witness [IsDomain R] [IsDomain S] (j : R →+* S) (hj : Function.Injective j)
    (F : R[X]) (hm : F.Monic) (hi : Irreducible F) (hs : (F.map j).Splits)
    (s : Multiset S) (hle : s ∈ (F.map j).roots.powerset)
    (hd : (pieces s).natDegree ∈ Finset.Ioc 0 (F.natDegree/2)) :
    ∃ n, (pieces s).coeff n ∉ j.range := by
  by_contra! h
  have hh : pieces s ∈ Polynomial.lifts j := (lifts_iff_coeff_lifts _).mpr h
  obtain ⟨q,hq⟩ := (mem_lifts _).mp hh
  have hq' : q.Monic := monic_of_injective hj (by rw [hq]; exact monic_multisetProd_X_sub_C _)
  have hdv : pieces s ∣ F.map j := by
    rw [hs.eq_prod_roots_of_monic (hm.map _)]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.mem_powerset.mp hle))
  rw [← hq,hq'.natDegree_map] at hd
  rw [← hq,Polynomial.map_dvd_map _ hj hq'] at hdv
  exact (hm.irreducible_iff_lt_natDegree_lt (fun e => hi.not_isUnit (by rw [e]; exact isUnit_one))).mp hi
    q hq' hd hdv

lemma makeTest {M : Type} [Field M] [Algebra (FF σ L) M] [Algebra (Forms σ L) M]
    [IsScalarTower (Forms σ L) (FF σ L) M] [Algebra.IsSeparable (FF σ L) M]
    (z : integralClosure (Forms σ L) M)
    (hz : z ∉ (algebraMap (Forms σ L) (integralClosure (Forms σ L) M)).range) :
    ∃ A : Test σ L, aeval z A.F = 0 := by
  let R := Forms σ L
  let K := FF σ L
  let S := integralClosure R M
  have hi : IsIntegral R z.val := z.property
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' K hi
  refine ⟨⟨minpoly R z.val,minpoly.monic hi,?_,?_⟩,?_⟩
  · rw [← h]
    exact Algebra.IsSeparable.isSeparable K _
  · intro y hy
    rw [← h] at hy
    have he := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible
      (Algebra.IsIntegral.isIntegral (R := K) z.val))
      (show aeval y (minpoly K z.val) = 0 by simpa [coe_aeval_eq_eval] using hy)
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    have hd : (minpoly K z.val).degree = 1 := by rw [he,minpoly.eq_X_sub_C']; simp
    obtain ⟨x,hx⟩ := minpoly.mem_range_of_degree_eq_one K z.val hd
    rw [← hx] at hi
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      ((isIntegral_algebraMap_iff (algebraMap K M).injective).mp hi)
    apply hz
    refine ⟨a,Subtype.ext ?_⟩
    change algebraMap R M a = z.val
    rw [IsScalarTower.algebraMap_apply R K M,ha,hx]
  · change aeval z (minpoly R z.val) = 0
    apply (show Function.Injective S.val from Subtype.val_injective)
    rw [← Polynomial.aeval_algHom_apply,map_zero]
    exact minpoly.aeval _ _

lemma testsFor (F : (Forms σ L)[X]) (hm : F.Monic) (hi : Irreducible F)
    (hs : (F.map (algebraMap _ (FF σ L))).Separable) :
    ∃ (J : Type) (_ : Fintype J) (A : J → Test σ L), ∀ (p : Ideal (Forms σ L)) [p.IsPrime],
      (∀ j y, ((A j).F.map (red p)).eval y ≠ 0) → Irreducible (F.map (red p)) := by
  let R := Forms σ L
  let K := FF σ L
  let f := F.map (algebraMap R K)
  let M := f.SplittingField
  have : IsGalois K M := IsGalois.of_separable_splitting_field (p := f) hs
  let S := integralClosure R M
  let j := algebraMap R S
  have hj : Function.Injective j := by
    intro a b he
    apply IsFractionRing.injective R K
    apply (algebraMap K M).injective
    exact congrArg Subtype.val he
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hj
  have spl : (F.map j).Splits := by
    apply Splits.of_splits_map_of_injective (show Function.Injective (algebraMap S M) from
      Subtype.val_injective)
    · rw [Polynomial.map_map,show (algebraMap S M).comp j = algebraMap R M from rfl,
        IsScalarTower.algebraMap_eq R K M,← Polynomial.map_map]
      exact SplittingField.splits f
    · intro x hx
      rw [Polynomial.map_map,show (algebraMap S M).comp j = algebraMap R M from rfl] at hx
      exact ⟨⟨x,roots_mem_integralClosure hm hx⟩,rfl⟩
  let I := (F.map j).roots.powerset.toFinset.filter fun s =>
    (pieces s).natDegree ∈ Finset.Ioc 0 (F.natDegree/2)
  choose n hn using fun s : I => witness j hj F hm hi spl s.val
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp s.property).1)
    (Finset.mem_filter.mp s.property).2
  choose A hA using fun s : I => makeTest (M := M) _ (hn s)
  refine ⟨I,inferInstance,A,?_⟩
  intro p hp hav
  obtain ⟨Q,hQ,hq⟩ := liftPrime (S := S) p
  obtain ⟨i,hi'⟩ := redOver hq
  have hne : F.map (red p) ≠ 1 := by
    intro e
    have ht := congrArg natDegree e
    rw [hm.natDegree_map,natDegree_one] at ht
    exact hi.not_isUnit (by rw [hm.natDegree_eq_zero.mp ht]; exact isUnit_one)
  rw [(hm.map _).irreducible_iff_lt_natDegree_lt hne,hm.natDegree_map]
  intro q hmon hd hdv
  have hdd := Polynomial.map_dvd i hdv
  rw [Polynomial.map_map,hi',← Polynomial.map_map] at hdd
  obtain ⟨s,hmem,he⟩ := subpiece (red Q) _ (hm.map j) spl _ (hmon.map i) hdd
  have hh : s ∈ I := by
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem,?_⟩
    rw [← (show (pieces s).Monic from monic_multisetProd_X_sub_C s).natDegree_map (red Q),
      he,hmon.natDegree_map]
    exact hd
  let z : I := ⟨s,hh⟩
  have eq := congrArg (fun P : (Res Q)[X] => P.coeff (n z)) he
  simp only [coeff_map] at eq
  apply hav z (q.coeff (n z))
  apply i.injective
  rw [map_zero,← eval_map_apply,Polynomial.map_map,hi',← Polynomial.map_map,← eq,
    eval_map_apply,eval_map_algebraMap]
  exact (congrArg (red Q) (hA z)).trans (map_zero _)

end Factors


section Normalization

open IntermediateField

variable {R B K J : Type} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Field K] [Field J]

lemma finiteFrac (R B K J : Type) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Field K] [Field J] [Algebra R B] [Module.Finite R B] [Algebra R K] [IsFractionRing R K]
    [Algebra B J] [IsFractionRing B J] [Algebra R J] [Algebra K J] [IsScalarTower R B J]
    [IsScalarTower R K J] : Module.Finite K J := by
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := R) (M := B))
  have inj : Function.Injective (algebraMap R J) := by
    rw [IsScalarTower.algebraMap_eq R K J]
    exact (algebraMap K J).injective.comp (IsFractionRing.injective R K)
  have he := IsFractionRing.ideal_span_singleton_map_subset R (S := B) (K := K)
    (a := (1 : B)) (b := (s : Set B)) inj (by rw [hs]; exact Set.subset_univ _)
  rw [map_one,Ideal.span_singleton_one] at he
  exact ⟨Submodule.fg_def.mpr ⟨_,s.finite_toSet.image (algebraMap B J),
    top_unique (fun x _ => he (show x ∈ (⊤ : Ideal J) from trivial))⟩⟩

variable [Algebra R K] [IsFractionRing R K] [Algebra R J] [Algebra K J]
  [IsScalarTower R K J] [FiniteDimensional K J]

lemma generator (R K J : Type) [CommRing R] [IsDomain R] [Field K] [Field J]
    [Algebra R K] [IsFractionRing R K] [Algebra R J] [Algebra K J]
    [IsScalarTower R K J] [FiniteDimensional K J] [Algebra.IsSeparable K J] :
    ∃ θ : J, IsIntegral R θ ∧ Function.Surjective (aeval (R := K) θ) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K J
  obtain ⟨b,hb⟩ := IsIntegral.exists_multiple_integral_of_isLocalization R⁰ x
    (Algebra.IsIntegral.isIntegral (R := K) x)
  let y := b.val • x
  refine ⟨y,hb,?_⟩
  have hn : algebraMap R K b.val ≠ 0 := fun h =>
    nonZeroDivisors.coe_ne_zero b (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have he : K⟮y⟯ = ⊤ := by
    apply top_unique
    rw [← hx]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have hm := K⟮y⟯.toSubalgebra.smul_mem (mem_adjoin_simple_self K y) (algebraMap R K b.val)⁻¹
    have hs : algebraMap K J (algebraMap R K b.val) ≠ 0 :=
      (map_ne_zero (algebraMap K J)).mpr hn
    have hmem : (algebraMap R K b.val)⁻¹ • y ∈ K⟮y⟯ := hm
    have hxy' : (algebraMap R K b.val)⁻¹ • y = x := by
      simp only [y, Algebra.smul_def, IsScalarTower.algebraMap_apply R K J, map_inv₀]
      rw [inv_mul_cancel_left₀ hs]
    rw [← hxy']
    exact hmem
  intro a
  change a ∈ (aeval (R := K) y).range
  rw [← Algebra.adjoin_singleton_eq_range_aeval,
    ← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := K) y),he]
  trivial

lemma uniformDenom (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K J] [IsScalarTower R K J] [FiniteDimensional K J] [Algebra.IsSeparable K J]
    [IsIntegrallyClosed R] [IsNoetherianRing R] (θ : J)
    (hθ : Function.Surjective (aeval (R := K) θ)) :
    ∃ h : R, h ≠ 0 ∧ ∀ z : J, IsIntegral R z → ∃ f : R[X], aeval θ f = h • z := by
  let S := integralClosure R J
  have : Module.Finite R S := IsIntegralClosure.finite R K J S
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  choose p hp using fun i => hθ (s i).val
  choose b hb he using fun i => IsLocalization.integerNormalization_spec R⁰ (p i)
  let h := ∏ i, b i
  have hn : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (hb i)
  refine ⟨h,hn,fun z hz => ?_⟩
  suffices ∀ a : S, a ∈ Submodule.span R (Set.range s) →
      ∃ f : R[X], aeval θ f = h • a.val from this ⟨z,hz⟩ (by rw [hs]; trivial)
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨u,hu⟩ : b i ∣ h := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨C u * IsLocalization.integerNormalization R⁰ (p i),?_⟩
    rw [aeval_mul,aeval_C,← aeval_map_algebraMap K,he i,
      show b i • p i = (algebraMap R K (b i)) • p i by rw [algebraMap_smul],
      map_smul,hp,hu]
    simp only [Algebra.smul_def,map_mul,IsScalarTower.algebraMap_apply R K J]
    ring
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨g,hg⟩ := hb
    exact ⟨f+g,by simp [hf,hg,smul_add]⟩
  | smul r a _ ha =>
    obtain ⟨f,hf⟩ := ha
    exact ⟨r • f,by rw [map_smul,hf,smul_comm]; rfl⟩

lemma presentation (R K J : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsNoetherianRing R] [Field K] [Field J] [Algebra R K] [IsFractionRing R K]
    [Algebra R J] [Algebra K J] [IsScalarTower R K J] [FiniteDimensional K J] :
    ∃ (θ : integralClosure R J) (F : R[X]) (h : R), h ≠ 0 ∧ F.Monic ∧
      Irreducible F ∧ (F.map (algebraMap R K)).Separable ∧ aeval θ F = 0 ∧
      ∀ z : integralClosure R J, ∃ (n : ℕ) (f : R[X]), 0 < n ∧ aeval θ f = h • (z ^ n) := by
  let S := separableClosure K J
  have : IsScalarTower R S J := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨x,hx,hgen⟩ := generator R K S
  obtain ⟨h,hn,hu⟩ := uniformDenom (R := R) (J := S) K x hgen
  let φ := S.val.restrictScalars R
  let θ : integralClosure R J := ⟨φ x,hx.map φ⟩
  let ι := (integralClosure R J).val
  refine ⟨θ,minpoly R x,h,hn,minpoly.monic hx,minpoly.irreducible hx,?_,?_,?_⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K hx]
    exact Algebra.IsSeparable.isSeparable K x
  · apply (show Function.Injective ι from Subtype.val_injective)
    rw [map_zero,← Polynomial.aeval_algHom_apply]
    change aeval (φ x) _ = _
    rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  intro z
  obtain ⟨q,hq⟩ := ExpChar.exists S
  obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem S q z.val
  have hy' : IsIntegral R y := (isIntegral_algebraMap_iff (algebraMap S J).injective).mp
    (by rw [hy]; exact z.property.pow _)
  obtain ⟨f,hf⟩ := hu y hy'
  refine ⟨q^n,f,expChar_pow_pos S q n,(show Function.Injective ι from Subtype.val_injective) ?_⟩
  rw [← Polynomial.aeval_algHom_apply,map_smul,map_pow]
  change aeval (φ x) f = h • (z.val ^ _)
  rw [Polynomial.aeval_algHom_apply,hf,map_smul]
  exact congrArg (fun t : J => h • t) hy

omit [IsDomain R] [IsDomain B] in
lemma vanishes [Algebra R B] {p : Ideal R} [p.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (hQ : Q.comap (algebraMap R B) = p) (θ : B) (F : R[X]) (hm : F.Monic)
    (hi : Irreducible (F.map (red p))) (he : aeval θ F = 0) (f : R[X]) :
    aeval θ f ∈ Q ↔ F.map (red p) ∣ f.map (red p) := by
  obtain ⟨i,hi'⟩ := redOver hQ
  let hAlg := i.toAlgebra
  have h (g : R[X]) : aeval (red Q θ) (g.map (red p)) = red Q (aeval θ g) := by
    rw [← eval_map_algebraMap]
    change ((g.map (red p)).map i).eval _ = _
    rw [Polynomial.map_map,hi',← Polynomial.map_map,eval_map_apply,eval_map_algebraMap]
  have eq := minpoly.eq_of_irreducible_of_monic hi
    ((h F).trans (by rw [he,map_zero])) (hm.map _)
  rw [← red_zero,← h,eq]
  exact ⟨minpoly.dvd _ _,fun h' => aeval_eq_zero_of_dvd_aeval_eq_zero h' (minpoly.aeval _ _)⟩

def UniqueOver (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (p : Ideal R) :=
  ∀ Q Q' : Ideal B, Q.IsPrime → Q'.IsPrime →
    Q.comap (algebraMap R B) = p → Q'.comap (algebraMap R B) = p → Q = Q'

omit [IsDomain R] [IsDomain B] in
lemma uniqueNormal [Algebra R B] (p : Ideal R) [p.IsPrime] (θ : B) (F : R[X])
    (hm : F.Monic) (hi : Irreducible (F.map (red p))) (he : aeval θ F = 0)
    (h : R) (hh : h ∉ p)
    (hu : ∀ z : B, ∃ (n : ℕ) (f : R[X]), 0 < n ∧ aeval θ f = h • (z ^ n)) :
    UniqueOver R B p := by
  intro Q Q' hQ hQ' h₁ h₂
  ext z
  obtain ⟨n,f,hn,hf⟩ := hu z
  have aux (I : Ideal B) [ip : I.IsPrime] (hI : I.comap (algebraMap R B) = p) :
      z ∈ I ↔ F.map (red p) ∣ f.map (red p) := by
    have ht : algebraMap R B h ∉ I := fun e => hh (hI ▸ (show h ∈ I.comap _ from e))
    rw [← vanishes I hI θ F hm hi he f,hf,Algebra.smul_def,ip.mul_mem_iff_mem_or_mem,
      or_iff_right ht,ip.pow_mem_iff_mem _ hn]
  exact (aux Q h₁).trans (aux Q' h₂).symm

lemma contractUnique (R B S : Type) [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S] [Algebra B S] [IsScalarTower R B S]
    [FaithfulSMul B S] [Algebra.IsIntegral B S] (p : Ideal R)
    (h : UniqueOver R S p) : UniqueOver R B p := by
  intro Q Q' hQ hQ' h₁ h₂
  obtain ⟨U,hU,rfl⟩ := liftPrime (S := S) Q
  obtain ⟨V,hV,rfl⟩ := liftPrime (S := S) Q'
  rw [Ideal.comap_comap,← IsScalarTower.algebraMap_eq] at h₁ h₂
  rw [h U V hU hV h₁ h₂]

end Normalization


section Selection

variable {k : Type} [Field k] [Finite k] [Algebra k L] [IsAlgClosure k L]
    [Fintype σ] {B : Type} [CommRing B] [IsDomain B]

abbrev pathMap (L : Type) [Field L] [Algebra k L] (w : σ → k[X]) :=
  (MvPolynomial.aeval (R := L) (extP k L ∘ w)).toRingHom

lemma preserve (F : (Forms σ L)[X]) (hm : F.Monic) (hi : Irreducible F)
    (hs : (F.map (algebraMap _ (FF σ L))).Separable)
    (H : Forms σ L) (hh : H ≠ 0) (b : σ → k[X]) (m : k[X]) (hn : m ≠ 0) :
    ∃ u : σ → k[X], (∀ i, 0 < (b i + m*u i).natDegree) ∧
      let p := RingHom.ker (pathMap L (fun i => b i + m*u i))
      have : p.IsPrime := RingHom.ker_isPrime _
      H ∉ p ∧ Irreducible (F.map (red p)) := by
  obtain ⟨I,hI,A,ht⟩ := testsFor F hm hi hs
  obtain ⟨u,hu,hH,ha⟩ := avoid A H hh b m hn
  let g := pathMap L (fun i => b i + m*u i)
  have he : RingHom.ker ((inc L).comp g) = RingHom.ker g := by
    ext x
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,IsFractionRing.to_map_eq_zero_iff]
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime _
  obtain ⟨i,hi'⟩ := extendRed _ _ he
  refine ⟨u,hu,hH,ht _ ?_⟩
  intro j y hy
  have h := congrArg i hy
  rw [map_zero,← eval_map_apply,Polynomial.map_map,hi',← Polynomial.map_map] at h
  obtain ⟨x,hx⟩ := integralRoot _ ((A j).mon.map g) _ h
  exact ha j x hx

lemma select (B : Type) [CommRing B] [IsDomain B] [Algebra (Forms σ L) B]
    [FaithfulSMul (Forms σ L) B] [Module.Finite (Forms σ L) B]
    (b : σ → k[X]) (m : k[X]) (hn : m ≠ 0) :
    ∃ u : σ → k[X], (∀ i, 0 < (b i + m*u i).natDegree) ∧
      UniqueOver (Forms σ L) B (RingHom.ker (pathMap L (fun i => b i + m*u i))) := by
  let R := Forms σ L
  let K := FF σ L
  let J := FractionRing B
  let hAlgKJ : Algebra K J := FractionRing.liftAlgebra R J
  have : IsScalarTower R K J := FractionRing.isScalarTower_liftAlgebra R J
  have : Module.Finite K J := finiteFrac R B K J
  obtain ⟨θ,F,h,hh,hm,hi,hs,he,hu⟩ := presentation R K J
  obtain ⟨u,hpos,ha,hf⟩ := preserve F hm hi hs h hh b m hn
  have : (RingHom.ker (pathMap L (fun i => b i + m*u i))).IsPrime :=
    RingHom.ker_isPrime _
  let S := integralClosure R J
  let ι : B →ₐ[R] S :=
    (IsScalarTower.toAlgHom R B J).codRestrict S (fun x =>
      (Algebra.IsIntegral.isIntegral (R := R) x).map (IsScalarTower.toAlgHom R B J))
  let hAlgBS := ι.toRingHom.toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have : FaithfulSMul B S := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun _ _ e => IsFractionRing.injective B J (congrArg Subtype.val e))
  have : Algebra.IsIntegral B S := Algebra.IsIntegral.tower_top R
  exact ⟨u,hpos,contractUnique R B S _ (uniqueNormal _ θ F hm hf he h ha hu)⟩

end Selection


section Geometry

open AlgebraicGeometry CategoryTheory

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

abbrev geom (k A : Type) [Field k] [CommRing A] [Algebra k A] :=
  GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))

lemma groundPrime [geom k A] (L : Type) [Field L] [Algebra k L] :
    (nilradical (L ⊗[k] A)).IsPrime := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let g := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : IrreducibleSpace (Limits.pullback (C := Scheme) f g) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      (f := Limits.pullback.fst f g)
  apply PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
  exact (pullbackSpecIso k L A).hom.homeomorph.irreducibleSpace_iff.mp inferInstance

lemma primeDescend {B D : Type} [CommRing B] [CommRing D] (f : B →+* D)
    (hf : Function.Injective f) (h : (nilradical D).IsPrime) :
    (nilradical B).IsPrime := by
  have he : nilradical B = (nilradical D).comap f := by
    ext x
    rw [Ideal.mem_comap,mem_nilradical,mem_nilradical]
    exact ⟨fun e => e.map f,fun ⟨n,hn⟩ => ⟨n,hf (by rw [map_pow,hn,map_zero])⟩⟩
  rw [he]
  exact Ideal.comap_isPrime _ _

variable {D : Type} [CommRing D] [Algebra L D]

lemma sample [IsAlgClosed L] [Algebra.FiniteType L D] (h : (nilradical D).IsPrime)
    (x : D) (hx : x ∉ nilradical D) :
    ∃ φ : D →ₐ[L] L, φ x ≠ 0 := by
  have hj : IsJacobsonRing D := isJacobsonRing_of_finiteType (A := L)
  rw [← hj.out h.isRadical] at hx
  unfold Ideal.jacobson at hx
  rw [Ideal.mem_sInf] at hx
  push Not at hx
  obtain ⟨I,⟨_,hi⟩,hn⟩ := hx
  let hFieldI := Ideal.Quotient.field I
  have : Module.Finite L (D ⧸ I) := finite_of_finite_type_of_isJacobsonRing L _
  let f : (D ⧸ I) →ₐ[L] L := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ L I),fun e =>
    hn (Ideal.Quotient.eq_zero_iff_mem.mp (f.injective (e.trans (map_zero _).symm)))⟩

variable {W : Type} [Field W] [Algebra L W]

def evalTensor (W : Type) [Field W] [Algebra L W] (φ : D →ₐ[L] L) :
    W ⊗[L] D →ₐ[L] W :=
  (Algebra.TensorProduct.rid L L W).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id L W) φ)

lemma nonvanish (x : W ⊗[L] D) (hx : x ∉ nilradical _) :
    ∃ d : D, d ∉ nilradical D ∧ ∀ φ : D →ₐ[L] L, φ d ≠ 0 → evalTensor W φ x ≠ 0 := by
  let b := Module.Free.chooseBasis L W
  obtain ⟨c,rfl⟩ := TensorProduct.eq_repr_basis_left b x
  have he : ∃ i ∈ c.support, c i ∉ nilradical D := by
    by_contra! e
    apply hx
    apply Ideal.sum_mem
    intro i hi
    obtain ⟨n,hn⟩ := mem_nilradical.mp (e i hi)
    exact mem_nilradical.mpr ⟨n,by rw [Algebra.TensorProduct.tmul_pow,hn,TensorProduct.tmul_zero]⟩
  obtain ⟨i,hi,hd⟩ := he
  refine ⟨c i,hd,fun φ hφ he => ?_⟩
  have hh : ∑ j ∈ c.support, φ (c j) • b j = 0 := by
    simpa [Finsupp.sum,evalTensor,Algebra.TensorProduct.rid_tmul] using he
  have hz := congrArg (b.coord i) hh
  apply hφ
  simpa [map_sum,Module.Basis.coord_apply,hi,Finsupp.single_apply] using hz

lemma tensorPrime [IsAlgClosed L] [Algebra.FiniteType L D]
    (h : (nilradical D).IsPrime) (W : Type) [Field W] [Algebra L W] :
    (nilradical (W ⊗[L] D)).IsPrime := by
  have : Nontrivial D := ⟨⟨1, 0, fun e => h.ne_top ((Ideal.eq_top_iff_one _).mpr
    (mem_nilradical.mpr ⟨1, by simpa using e⟩))⟩⟩
  have : Nontrivial (W ⊗[L] D) :=
    (Algebra.TensorProduct.includeRight_injective (B := D) (algebraMap L W).injective).nontrivial
  rw [Ideal.isPrime_iff]
  refine ⟨fun e => ?_,?_⟩
  · have hh : (1 : W ⊗[L] D) ∈ nilradical _ :=
      e.symm ▸ (show (1 : W ⊗[L] D) ∈ (⊤ : Ideal (W ⊗[L] D)) from trivial)
    obtain ⟨n,hn⟩ := mem_nilradical.mp hh
    rw [one_pow] at hn
    exact one_ne_zero hn
  intro x y hxy
  by_contra! e
  obtain ⟨a,ha,hx⟩ := nonvanish x e.1
  obtain ⟨b,hb,hy⟩ := nonvanish y e.2
  obtain ⟨φ,hφ⟩ := sample (L := L) h (a*b) (fun h' => (h.mem_or_mem h').elim ha hb)
  rw [map_mul,mul_ne_zero_iff] at hφ
  have h0 := ((mem_nilradical.mp hxy).map (evalTensor W φ)).eq_zero
  rw [map_mul] at h0
  exact mul_ne_zero (hx φ hφ.1) (hy φ hφ.2) h0

lemma geometric [Algebra.FiniteType k A] (L : Type) [Field L] [Algebra k L] [IsAlgClosure k L]
    (h : (nilradical (L ⊗[k] A)).IsPrime) : geom k A := by
  rw [geom,GeometricallyIrreducible.eq_geometrically,
    geometrically_iff_of_isClosedUnderIsomorphisms]
  intro F _ g
  let f := Spec.preimage g
  let : Algebra k F := f.hom.toAlgebra
  let W := AlgebraicClosure F
  let ψ : L →ₐ[k] W := IsAlgClosed.lift
  let : Algebra L W := ψ.toRingHom.toAlgebra
  let : IsScalarTower k L W := IsScalarTower.of_algebraMap_eq fun x => (ψ.commutes x).symm
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  have hw := tensorPrime (L := L) h W
  have hw' := primeDescend (Algebra.TensorProduct.cancelBaseChange k L L W A).symm.toRingHom
    (Algebra.TensorProduct.cancelBaseChange k L L W A).symm.injective hw
  let e := Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k F W)
  have he : Function.Injective e := TensorProduct.map_injective_of_flat_flat
    (LinearMap.id (R := k) (M := A)) (IsScalarTower.toAlgHom k F W).toLinearMap
    Function.injective_id (algebraMap F W).injective
  have hp := primeDescend e.toRingHom he (primeDescend
    (Algebra.TensorProduct.comm k A W).toRingHom (Algebra.TensorProduct.comm k A W).injective hw')
  have : IrreducibleSpace (PrimeSpectrum (A ⊗[k] F)) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr hp
  rw [← Spec.map_preimage g]
  exact (pullbackSpecIso k A F).hom.homeomorph.irreducibleSpace_iff.mpr
    (show IrreducibleSpace (PrimeSpectrum (A ⊗[k] F)) from inferInstance)

end Geometry


section BaseChange

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k L]

abbrev right (k L A : Type) [Field k] [Field L] [CommRing A] [Algebra k L] [Algebra k A] :
    A →+* L ⊗[k] A := (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom

def base (L : Type) [Field L] [Algebra k L] (f : Forms σ k →ₐ[k] A) :
    Forms σ L →+* L ⊗[k] A :=
  (Algebra.TensorProduct.map (AlgHom.id k L) f).toRingHom.comp
    (MvPolynomial.algebraTensorAlgEquiv k L).symm.toRingHom

lemma base_inj (f : Forms σ k →ₐ[k] A) (hf : Function.Injective f) :
    Function.Injective (base L f) := by
  have h : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k L) f) :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := k) (M := L))
      f.toLinearMap Function.injective_id hf
  exact h.comp (MvPolynomial.algebraTensorAlgEquiv k L).symm.injective

lemma base_finite (f : Forms σ k →ₐ[k] A) (hf : f.toRingHom.Finite) :
    (base L f).Finite :=
  (RingHom.Finite.tensorProductMap (f := AlgHom.id k L) (RingHom.Finite.id _) (g := f) hf).comp
    (MvPolynomial.algebraTensorAlgEquiv k L).symm.toRingEquiv.finite

lemma base_square (f : Forms σ k →ₐ[k] A) :
    (base L f).comp (MvPolynomial.map (algebraMap k L)) = (right k L A).comp f.toRingHom := by
  apply RingHom.ext
  intro x
  have h : (MvPolynomial.algebraTensorAlgEquiv k L).symm (MvPolynomial.map (algebraMap k L) x) =
      (1 : L) ⊗ₜ[k] x := by
    apply (MvPolynomial.algebraTensorAlgEquiv k L).injective
    simp
  rw [RingHom.comp_apply,base,RingHom.comp_apply]
  change
    Algebra.TensorProduct.map (AlgHom.id k L) f
      ((MvPolynomial.algebraTensorAlgEquiv k L).symm _) = _
  rw [h]; rfl

lemma base_path (w : σ → k[X]) :
    (polyEquivTensor k L).symm.toRingHom.comp (base L (MvPolynomial.aeval w)) = pathMap L w := by
  let e : L ⊗[k] Forms σ k ≃ₐ[L] Forms σ L := MvPolynomial.algebraTensorAlgEquiv k L
  let f := Algebra.TensorProduct.map (AlgHom.id L L) (MvPolynomial.aeval (R := k) w)
  change ((polyEquivTensor' k L).symm.toAlgHom.comp (f.comp e.symm.toAlgHom)).toRingHom = _
  apply congrArg AlgHom.toRingHom
  apply MvPolynomial.algHom_ext
  intro i
  simp [f,e,extP]

lemma kerTensor (g : Forms σ k →ₐ[k] k[X]) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L) g) =
      (RingHom.ker g.toRingHom).map (right k L _) := by
  let φ := Algebra.TensorProduct.map (AlgHom.id k L) g.rangeRestrict
  let ψ := Algebra.TensorProduct.map (AlgHom.id k L) g.range.val
  have hi : Function.Injective ψ := TensorProduct.map_injective_of_flat_flat
    (LinearMap.id (R := k) (M := L)) g.range.val.toLinearMap Function.injective_id
    Subtype.val_injective
  have he : Algebra.TensorProduct.map (AlgHom.id k L) g = ψ.comp φ := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro x; rfl
    · apply AlgHom.ext; intro x; rfl
  rw [he,show RingHom.ker (ψ.comp φ) = RingHom.ker φ by
    apply Ideal.ext
    intro x
    change ψ (φ x) = 0 ↔ φ x = 0
    exact ⟨fun h => hi (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩]
  have hk : RingHom.ker g.rangeRestrict.toRingHom = RingHom.ker g.toRingHom := by
    apply Ideal.ext
    intro x
    exact ⟨fun h => congrArg Subtype.val (show g.rangeRestrict x = 0 from h),fun h => Subtype.ext h⟩
  rw [← hk]
  exact Algebra.TensorProduct.lTensor_ker g.rangeRestrict g.rangeRestrict_surjective

lemma ker_path (w : σ → k[X]) (I : Ideal (L ⊗[k] A)) (f : Forms σ k →ₐ[k] A)
    (h : RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom ≤
      (I.comap (right k L A)).comap f.toRingHom) :
    RingHom.ker (pathMap L w) ≤ I.comap (base L f) := by
  let g := MvPolynomial.aeval (R := k) w
  let e : L ⊗[k] Forms σ k ≃ₐ[L] Forms σ L := MvPolynomial.algebraTensorAlgEquiv k L
  let φ := Algebra.TensorProduct.map (AlgHom.id k L) f
  have hle : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L) g) ≤ I.comap φ.toRingHom := by
    rw [kerTensor,Ideal.map_le_iff_le_comap]
    exact fun x hx => h hx
  intro x hx
  rw [RingHom.mem_ker,← base_path,RingHom.comp_apply] at hx
  have hz : base L g x = 0 := (polyEquivTensor k L).symm.injective
    (hx.trans (map_zero _).symm)
  exact hle (show e.symm x ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L) g)
    from hz)

lemma pullKer (w : σ → k[X]) :
    (RingHom.ker (pathMap L w)).comap (MvPolynomial.map (algebraMap k L)) =
      RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom := by
  let g := MvPolynomial.aeval (R := k) w
  have he : (pathMap L w).comp (MvPolynomial.map (algebraMap k L)) =
      (extP k L).comp g.toRingHom := by
    rw [← base_path,RingHom.comp_assoc,base_square]
    apply RingHom.ext
    intro x
    change (polyEquivTensor k L).symm ((1 : L) ⊗ₜ[k] g x) = extP k L (g x)
    simp [extP]
  ext x
  rw [Ideal.mem_comap,RingHom.mem_ker,← RingHom.comp_apply,he,RingHom.comp_apply,
    RingHom.mem_ker]
  exact ⟨fun h => injP (h.trans (map_zero _).symm),fun h => (congrArg _ h).trans (map_zero _)⟩

lemma right_integral [Algebra.IsIntegral k L] :
    (right k L A).IsIntegral := by
  have h : (algebraMap A (A ⊗[k] L)).IsIntegral := Algebra.IsIntegral.isIntegral
  have h' := (Algebra.TensorProduct.comm k A L).toRingHom.isIntegral_of_surjective
    (Algebra.TensorProduct.comm k A L).surjective
  exact RingHom.IsIntegral.trans _ _ h h'

lemma primeQuot (P : Ideal A) (U : Ideal (L ⊗[k] A)) [U.IsPrime]
    (he : U.comap (right k L A) = P)
    (h : ∀ V : Ideal (L ⊗[k] A), V.IsPrime → P ≤ V.comap (right k L A) → U ≤ V) :
    (nilradical (L ⊗[k] (A ⧸ P))).IsPrime := by
  let g := Ideal.Quotient.mkₐ k P
  let φ := Algebra.TensorProduct.map (AlgHom.id k L) g
  have hs : Function.Surjective φ := Algebra.TensorProduct.map_surjective (AlgHom.id k L) g
    Function.surjective_id Ideal.Quotient.mk_surjective
  have hk : RingHom.ker φ.toRingHom = P.map (right k L A) := by
    rw [show RingHom.ker φ.toRingHom = (RingHom.ker g.toRingHom).map (right k L A) from
      Algebra.TensorProduct.lTensor_ker g Ideal.Quotient.mk_surjective]
    exact congrArg (Ideal.map (right k L A)) (Ideal.mk_ker (I := P))
  have hu : RingHom.ker φ.toRingHom ≤ U := hk.le.trans (Ideal.map_le_iff_le_comap.mpr he.ge)
  have : (U.map φ.toRingHom).IsPrime := Ideal.map_isPrime_of_surjective hs hu
  have hh : U.map φ.toRingHom = nilradical _ := by
    apply le_antisymm _ (nilradical_le_prime _)
    rw [nilradical_eq_sInf]
    apply le_sInf
    intro V hv
    have : V.IsPrime := hv
    rw [Ideal.map_le_iff_le_comap]
    apply h _ (Ideal.comap_isPrime _ V)
    rw [← Ideal.map_le_iff_le_comap,← hk]
    exact Ideal.ker_le_comap _
  rw [← hh]
  infer_instance

end BaseChange


section Descent

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k L]

lemma integralPath (w : σ → k[X]) (i : σ) (hi : 0 < (w i).natDegree) :
    (MvPolynomial.aeval (R := k) w).toRingHom.IsIntegral := by
  let R := Forms σ k
  let g := (MvPolynomial.aeval (R := k) w).toRingHom
  let hAlgG := g.toAlgebra
  have hc (a : k) : IsIntegral R (C a) := by
    have he : algebraMap R k[X] (MvPolynomial.C a) = C a := MvPolynomial.aeval_C _ _
    rw [← he]
    exact isIntegral_algebraMap
  let j := algebraMap k R
  let p := (w i).map j - C (MvPolynomial.X i)
  have hj : Function.Injective j := j.injective
  have hl : p.leadingCoeff = j (w i).leadingCoeff := by
    unfold p
    rw [leadingCoeff_sub_of_degree_lt,leadingCoeff_map_of_injective hj]
    exact degree_lt_degree (by rw [natDegree_C,natDegree_map_eq_of_injective hj]; exact hi)
  have he : p.eval₂ g X = 0 := by
    have he' : g.comp j = C := by
      apply RingHom.ext
      intro x
      exact MvPolynomial.aeval_C _ _
    unfold p
    rw [eval₂_sub,eval₂_C,← eval_map,Polynomial.map_map,he',eval_map]
    change aeval (R := k) (X : k[X]) (w i) - g (MvPolynomial.X i) = 0
    rw [aeval_X_left_apply]
    exact sub_eq_zero.mpr (MvPolynomial.aeval_X w i).symm
  have hX : IsIntegral R (X : k[X]) := by
    have h : IsIntegral R (g p.leadingCoeff * X) :=
      g.isIntegralElem_leadingCoeff_mul p _ he
    have hn : (w i).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (fun e => by simp [e] at hi)
    rw [hl,show g (j (w i).leadingCoeff) = C (w i).leadingCoeff from
      MvPolynomial.aeval_C w _] at h
    simpa only [← mul_assoc,← C_mul,inv_mul_cancel₀ hn,C_1,one_mul] using
      (hc (w i).leadingCoeff⁻¹).mul h
  intro y
  change IsIntegral R y
  induction y using Polynomial.induction_on' with
  | add x y hx hy => exact hx.add hy
  | monomial n a => rw [← C_mul_X_pow_eq_monomial]; exact (hc a).mul (hX.pow n)

lemma reducedSelection [Finite k] [Fintype σ] [IsAlgClosure k L] [geom k A]
    (f : Forms σ k →ₐ[k] A) (hf : Function.Injective f) (hfin : f.toRingHom.Finite)
    (b : σ → k[X]) (m : k[X]) (hm : m ≠ 0) :
    ∃ u : σ → k[X], (∀ i, 0 < (b i + m*u i).natDegree) ∧
      let p := RingHom.ker (pathMap L (fun i => b i + m*u i))
      ∃ U : Ideal (L ⊗[k] A), U.IsPrime ∧ U.comap (base L f) = p ∧
        ∀ V : Ideal (L ⊗[k] A), V.IsPrime → p ≤ V.comap (base L f) → U ≤ V := by
  let D := L ⊗[k] A
  let R := Forms σ L
  let I := nilradical D
  have : I.IsPrime := groundPrime (A := A) (k := k) L
  let B := D ⧸ I
  let q := Ideal.Quotient.mk I
  let φ := q.comp (base L f)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : IsNilpotent (base L f x) :=
      mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    obtain ⟨n,hn⟩ := hx'
    exact (show IsNilpotent x from ⟨n,base_inj f hf
      (by rw [map_pow,hn,map_zero])⟩).eq_zero
  let hAlgRB : Algebra R B := φ.toAlgebra
  let hSmulRB : SMul R B := hAlgRB.toSMul
  let hModRB : Module R B := hAlgRB.toModule
  let hFaithRB : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let hFinRB : Module.Finite R B := RingHom.finite_algebraMap.mp
    ((RingHom.Finite.of_surjective q Ideal.Quotient.mk_surjective).comp (base_finite f hfin))
  obtain ⟨u,hu,huniq⟩ := select (L := L) B b m hm
  let p := RingHom.ker (pathMap L (fun i => b i + m*u i))
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,hP,hp⟩ := liftPrime (S := B) p
  refine ⟨u,hu,P.comap q,Ideal.comap_isPrime _ _,?_,?_⟩
  · rw [Ideal.comap_comap]
    exact hp
  intro V hV hle
  have hk : RingHom.ker q ≤ V := (Ideal.mk_ker (I := I)).le.trans (nilradical_le_prime V)
  have hV' : (V.map q).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk
  have he : (V.map q).comap q = V :=
    (V.comap_map_of_surjective q Ideal.Quotient.mk_surjective).trans (sup_eq_left.mpr hk)
  have hle' : p ≤ (V.map q).comap (algebraMap R B) := by
    change p ≤ (V.map q).comap (q.comp (base L f))
    rw [← Ideal.comap_comap,he]
    exact hle
  have ht : P ≤ V.map q :=
    OMA.R_mo_384850_R1_H2_R1.lift_unique (R := R)
      (fun Q hQ he' => huniq Q P hQ hP he' hp) ⟨V.map q,hV'⟩ hle'
  exact (Ideal.comap_mono (f := q) ht).trans he.le

lemma descend [Algebra.FiniteType k A] [IsAlgClosure k L]
    (f : Forms σ k →ₐ[k] A) (hi : f.toRingHom.IsIntegral) (w : σ → k[X])
    (U : Ideal (L ⊗[k] A)) (hU : U.IsPrime)
    (he : U.comap (base L f) = RingHom.ker (pathMap L w))
    (hu : ∀ V : Ideal (L ⊗[k] A), V.IsPrime →
      RingHom.ker (pathMap L w) ≤ V.comap (base L f) → U ≤ V) :
    ∃ P : Ideal A, P.IsPrime ∧
      P.comap f.toRingHom = RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom ∧
      (∀ Q : Ideal A, Q.IsPrime →
        Q.comap f.toRingHom = RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom → Q = P) ∧
      geom k (A ⧸ P) := by
  let P := U.comap (right k L A)
  have hp : P.IsPrime := Ideal.comap_isPrime _ _
  have eq : P.comap f.toRingHom = RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom := by
    unfold P
    rw [Ideal.comap_comap,← base_square,← Ideal.comap_comap,he,pullKer]
  have aux (V : Ideal (L ⊗[k] A)) (hV : V.IsPrime) (h : P ≤ V.comap (right k L A)) : U ≤ V :=
    hu V hV (ker_path w V f (eq.ge.trans (Ideal.comap_mono h)))
  refine ⟨P,hp,eq,?_,geometric L (primeQuot P U rfl aux)⟩
  intro Q hQ hq
  let hAlgRight := (right k L A).toAlgebra
  have : FaithfulSMul A (L ⊗[k] A) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)
  have : Algebra.IsIntegral A (L ⊗[k] A) := ⟨right_integral⟩
  obtain ⟨V,hV,hv⟩ := liftPrime (S := L ⊗[k] A) Q
  have hle : P ≤ Q := by
    rw [← hv] at hq ⊢
    exact Ideal.comap_mono (hu V hV (ker_path w V f hq.ge))
  let hAlgF := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral (Forms σ k) A := ⟨hi⟩
  by_contra hn
  exact (Ideal.IsIntegral.comap_lt_comap (R := Forms σ k)
    (lt_of_le_of_ne hle (Ne.symm hn))).ne (eq.trans hq.symm)

end Descent

lemma solve : OMA.R_mo_384850_R1_H2_R1.H1 := by
  intro k _ _ d hd A _ _ _ _ _ f hf hi b m hm
  have hfin : f.toRingHom.Finite := by
    let R := Forms (Fin d) k
    let hAlgF := f.toRingHom.toAlgebra
    have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    have : Algebra.IsIntegral R A := ⟨hi⟩
    exact RingHom.finite_algebraMap.mpr (Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨inferInstance,Algebra.FiniteType.of_restrictScalars_finiteType k R A⟩)
  obtain ⟨u,hu,U,hU,he,hl⟩ := reducedSelection (L := AlgebraicClosure k) f hf hfin b m hm
  let i : Fin d := ⟨0,by omega⟩
  exact ⟨u,integralPath _ i (hu i),descend f hi _ U hU he hl⟩

end PathSpecialization
end

theorem OMA.solution : OMA.R_mo_384850_R1_H2_R1.H1 := by
  exact PathSpecialization.solve
