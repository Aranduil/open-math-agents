import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1
import Mathlib

-- Step wp-bass-quillen-conjecture.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction wp-bass-quillen-conjecture.R1.H1.R2.H2.R1
-- Credit: @fufuminiuno-create
-- Self-contained proof of the Quillen-Suslin theorem (Serre's problem over a field):
--   Part 1: Hilbert's Syzygy Theorem -> finitely generated projective modules over K[X_1, ..., X_n] are stably free.
--   Part 2: Local Horrocks-Suslin lemma (Nakayama + elementary matrices + PID coprimality over residue field).
--   Part 3: Vaserstein Monic Patching + Nagata Normalization -> Suslin's Unimodular Row Theorem.
--   Part 4: Stably free cancellation via unimodular row completion -> freeness.

namespace OMA.QuillenSuslin

section Part1
open scoped TensorProduct
open Polynomial

namespace Part1

/-- Inductive characterization of a module having a finite free resolution of length `d`. -/
inductive HasFFR (R : Type) [CommRing R] :
    ℕ → ∀ (M : Type), [AddCommGroup M] → [Module R M] → Prop
  | zero {M : Type} [AddCommGroup M] [Module R M] (m : ℕ)
      (e : M ≃ₗ[R] (Fin m → R)) : HasFFR R 0 M
  | succ {d : ℕ} {M : Type} [AddCommGroup M] [Module R M] (m : ℕ)
      (f : (Fin m → R) →ₗ[R] M) (hf : Function.Surjective f)
      (hker : HasFFR R d (LinearMap.ker f)) : HasFFR R (d + 1) M

lemma HasFFR.of_equiv {R : Type} [CommRing R] {d : ℕ}
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (h : HasFFR R d M) : HasFFR R d N := by
  cases h with
  | zero m eM => exact HasFFR.zero m (e.symm.trans eM)
  | succ m f hf hker =>
    refine HasFFR.succ m (e.toLinearMap.comp f) (e.surjective.comp hf) ?_
    have hk : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
      ext x; simp
    exact HasFFR.of_equiv (LinearEquiv.ofEq _ _ hk.symm) hker

lemma HasFFR.step {R : Type} [CommRing R] {d : ℕ}
    {M : Type} [AddCommGroup M] [Module R M] (h : HasFFR R d M) :
    HasFFR R (d + 1) M := by
  induction h with
  | zero m eM =>
    refine HasFFR.succ m eM.symm.toLinearMap eM.symm.surjective ?_
    refine HasFFR.zero 0 ?_
    refine
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => 0
        map_add' := fun _ _ => by ext i; exact Fin.elim0 i
        map_smul' := fun _ _ => by ext i; exact Fin.elim0 i
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          have hx' : eM.symm x = 0 := hx
          have hx0 : x = 0 := eM.symm.injective (by simpa using hx')
          exact hx0.symm
        right_inv := fun v => by ext i; exact Fin.elim0 i }
  | succ m f hf hker ih =>
    exact HasFFR.succ m f hf ih

lemma HasFFR.mono {R : Type} [CommRing R] {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {M : Type} [AddCommGroup M] [Module R M] (h : HasFFR R d₁ M) :
    HasFFR R d₂ M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih.step

/-- Splitting of a surjective map onto a finite free module. -/
private lemma exists_section_fin {R : Type} [CommRing R]
    {B C : Type} [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (p : B →ₗ[R] C) (hp : Function.Surjective p) {c : ℕ} (fC : (Fin c → R) →ₗ[R] C) :
    ∃ g : (Fin c → R) →ₗ[R] B, p.comp g = fC := by
  choose b hb using fun j : Fin c => hp (fC (Pi.single j 1))
  refine ⟨∑ j : Fin c, (LinearMap.proj j).smulRight (b j), ?_⟩
  ext j
  simp [hb]

/-- Combining two finite tuples into `Fin (a + c) → R`. -/
private def prodFinEquiv (R : Type) [CommRing R] (a c : ℕ) :
    ((Fin a → R) × (Fin c → R)) ≃ₗ[R] (Fin (a + c) → R) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin c) R R).symm.trans
    (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)

/-- Horseshoe lemma for `HasFFR`. -/
lemma HasFFR.horseshoe {R : Type} [CommRing R] {d : ℕ} :
    ∀ {A B C : Type} [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      (i : A →ₗ[R] B) (p : B →ₗ[R] C),
      Function.Injective i → Function.Surjective p →
      (∀ b, p b = 0 ↔ b ∈ LinearMap.range i) →
      HasFFR R d A → HasFFR R d C → HasFFR R d B := by
  induction d with
  | zero =>
    intro A B C _ _ _ _ _ _ i p hi hp hex hA hC
    cases hA with
    | zero a eA =>
      cases hC with
      | zero c eC =>
        obtain ⟨s, hs⟩ := exists_section_fin p hp eC.symm.toLinearMap
        let φ : ((Fin a → R) × (Fin c → R)) →ₗ[R] B :=
          (i.comp eA.symm.toLinearMap).coprod s
        have hφ_inj : Function.Injective φ := by
          rw [injective_iff_map_eq_zero]
          rintro ⟨x, y⟩ hxy
          have hpy : p (φ (x, y)) = 0 := by rw [hxy, map_zero]
          have hpi : p (i (eA.symm x)) = 0 := (hex _).mpr ⟨eA.symm x, rfl⟩
          have hy0 : eC.symm y = 0 := by
            have := congrArg (fun f => f y) hs
            dsimp at this
            rw [← this]
            have : p (i (eA.symm x)) + p (s y) = 0 := by
              simpa [φ, map_add] using hpy
            rw [hpi, zero_add] at this
            exact this
          have hy : y = 0 := eC.symm.injective (by simpa using hy0)
          subst hy
          have hx0 : i (eA.symm x) = 0 := by simpa [φ] using hxy
          have hx : x = 0 := eA.symm.injective (hi (by simpa using hx0))
          exact Prod.ext hx rfl
        have hφ_surj : Function.Surjective φ := by
          intro b
          let y := eC (p b)
          have hpdiff : p (b - s y) = 0 := by
            have := congrArg (fun f => f y) hs
            dsimp [y] at this ⊢
            rw [map_sub, this, eC.symm_apply_apply, sub_self]
          obtain ⟨a', ha'⟩ := (hex _).mp hpdiff
          refine ⟨(eA a', y), ?_⟩
          simp [φ, ha']
        exact HasFFR.zero (a + c)
          ((LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm.trans (prodFinEquiv R a c))
  | succ d ih =>
    intro A B C _ _ _ _ _ _ i p hi hp hex hA hC
    cases hA with
    | succ a fA hfA hkerA =>
      cases hC with
      | succ c fC hfC hkerC =>
        obtain ⟨gC, hgC⟩ := exists_section_fin p hp fC
        let eAC := prodFinEquiv R a c
        let fB : (Fin (a + c) → R) →ₗ[R] B :=
          ((i.comp fA).coprod gC).comp eAC.symm.toLinearMap
        have hfB_apply (v : Fin (a + c) → R) :
            fB v = i (fA (eAC.symm v).1) + gC (eAC.symm v).2 := rfl
        have hfB_surj : Function.Surjective fB := by
          intro b
          obtain ⟨y, hy⟩ := hfC (p b)
          have hpdiff : p (b - gC y) = 0 := by
            have := congrArg (fun f => f y) hgC
            dsimp at this
            rw [map_sub, this, hy, sub_self]
          obtain ⟨a', ha'⟩ := (hex _).mp hpdiff
          obtain ⟨x, hx⟩ := hfA a'
          refine ⟨eAC (x, y), ?_⟩
          rw [hfB_apply, eAC.symm_apply_apply]
          simp [hx, ha']
        let i' : LinearMap.ker fA →ₗ[R] LinearMap.ker fB :=
          { toFun := fun x => ⟨eAC (x.1, 0), by
              change fB (eAC (x.1, 0)) = 0
              rw [hfB_apply, eAC.symm_apply_apply]
              have hx : fA x.1 = 0 := x.2
              simp [hx]⟩
            map_add' := fun x y => by
              apply Subtype.ext
              show eAC (x.1 + y.1, 0) = eAC (x.1, 0) + eAC (y.1, 0)
              rw [← map_add]; simp
            map_smul' := fun r x => by
              apply Subtype.ext
              show eAC (r • x.1, 0) = r • eAC (x.1, 0)
              rw [← map_smul]; simp }
        let p' : LinearMap.ker fB →ₗ[R] LinearMap.ker fC :=
          { toFun := fun z => ⟨(eAC.symm z.1).2, by
              change fC (eAC.symm z.1).2 = 0
              have hz : i (fA (eAC.symm z.1).1) + gC (eAC.symm z.1).2 = 0 := z.2
              have hp0 := congrArg p hz
              rw [map_add, map_zero, (hex _).mpr ⟨fA _, rfl⟩, zero_add] at hp0
              have := congrArg (fun f => f (eAC.symm z.1).2) hgC
              dsimp at this
              rw [← this, hp0]⟩
            map_add' := fun x y => by apply Subtype.ext; simp
            map_smul' := fun r x => by apply Subtype.ext; simp }
        have hi'_inj : Function.Injective i' := by
          intro x y hxy
          have h1 : eAC (x.1, 0) = eAC (y.1, 0) := congrArg Subtype.val hxy
          have h2 := congrArg Prod.fst (eAC.injective h1)
          exact Subtype.ext h2
        have hp'_surj : Function.Surjective p' := by
          intro ⟨y, hy⟩
          have hy' : fC y = 0 := hy
          have hp0 : p (gC y) = 0 := by
            have := congrArg (fun f => f y) hgC
            dsimp at this
            rw [this, hy']
          obtain ⟨a', ha'⟩ := (hex _).mp hp0
          obtain ⟨x, hx⟩ := hfA (-a')
          refine ⟨⟨eAC (x, y), ?_⟩, ?_⟩
          · change fB (eAC (x, y)) = 0
            rw [hfB_apply, eAC.symm_apply_apply]
            simp [hx, ha']
          · apply Subtype.ext
            change (eAC.symm (eAC (x, y))).2 = y
            rw [eAC.symm_apply_apply]
        have hex' : ∀ z, p' z = 0 ↔ z ∈ LinearMap.range i' := by
          intro z
          constructor
          · intro hz
            have hy0 : (eAC.symm z.1).2 = 0 := congrArg Subtype.val hz
            have hfx : fA (eAC.symm z.1).1 = 0 := by
              have hz0 : i (fA (eAC.symm z.1).1) + gC (eAC.symm z.1).2 = 0 := z.2
              rw [hy0, map_zero, add_zero] at hz0
              exact hi (by simpa using hz0)
            refine ⟨⟨(eAC.symm z.1).1, hfx⟩, ?_⟩
            apply Subtype.ext
            change eAC ((eAC.symm z.1).1, 0) = z.1
            rw [← hy0, Prod.mk.eta, eAC.apply_symm_apply]
          · rintro ⟨x, rfl⟩
            apply Subtype.ext
            change (eAC.symm (eAC (x.1, 0))).2 = 0
            rw [eAC.symm_apply_apply]
        exact HasFFR.succ (a + c) fB hfB_surj (ih i' p' hi'_inj hp'_surj hex' hkerA hkerC)

lemma HasFFR.of_short_exact_right {R : Type} [CommRing R] {dA dB : ℕ}
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ b, p b = 0 ↔ b ∈ LinearMap.range i)
    (hA : HasFFR R dA A) (hB : HasFFR R dB B) :
    ∃ dC, HasFFR R dC C := by
  cases hB with
  | zero m eB =>
    let f : (Fin m → R) →ₗ[R] C := p.comp eB.symm.toLinearMap
    have hf : Function.Surjective f := hp.comp eB.symm.surjective
    let eK : A ≃ₗ[R] LinearMap.ker f :=
      { toFun := fun a => ⟨eB (i a), by
          change p (eB.symm (eB (i a))) = 0
          rw [eB.symm_apply_apply]
          exact (hex _).mpr ⟨a, rfl⟩⟩
        invFun := fun z => Classical.choose ((hex (eB.symm z.1)).mp z.2)
        map_add' := fun x y => by apply Subtype.ext; simp
        map_smul' := fun r x => by apply Subtype.ext; simp
        left_inv := fun a => by
          apply hi
          have hspec := Classical.choose_spec ((hex (eB.symm (eB (i a)))).mp
            (by rw [eB.symm_apply_apply]; exact (hex _).mpr ⟨a, rfl⟩))
          simpa [eB.symm_apply_apply] using hspec
        right_inv := fun z => by
          apply Subtype.ext
          have hspec := Classical.choose_spec ((hex (eB.symm z.1)).mp z.2)
          dsimp
          rw [hspec, eB.apply_symm_apply] }
    exact ⟨dA + 1, HasFFR.succ m f hf (hA.of_equiv eK)⟩
  | succ m g hg hker =>
    rename_i d
    let f : (Fin m → R) →ₗ[R] C := p.comp g
    have hf : Function.Surjective f := hp.comp hg
    let i' : LinearMap.ker g →ₗ[R] LinearMap.ker f :=
      { toFun := fun x => ⟨x.1, by change p (g x.1) = 0; rw [x.2, map_zero]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let p' : LinearMap.ker f →ₗ[R] A :=
      { toFun := fun z => Classical.choose ((hex (g z.1)).mp z.2)
        map_add' := fun x y => by
          apply hi
          have hx := Classical.choose_spec ((hex (g x.1)).mp x.2)
          have hy := Classical.choose_spec ((hex (g y.1)).mp y.2)
          have hxy := Classical.choose_spec ((hex (g (x + y).1)).mp (x + y).2)
          rw [map_add, hx, hy, ← map_add]
          exact hxy
        map_smul' := fun r x => by
          apply hi
          have hx := Classical.choose_spec ((hex (g x.1)).mp x.2)
          have hrx := Classical.choose_spec ((hex (g (r • x).1)).mp (r • x).2)
          rw [map_smul, hx, ← map_smul]
          exact hrx }
    have hi'_inj : Function.Injective i' := fun x y h =>
      Subtype.ext (congrArg (fun z : LinearMap.ker f => z.1) h)
    have hp'_surj : Function.Surjective p' := by
      intro a
      obtain ⟨v, hv⟩ := hg (i a)
      refine ⟨⟨v, by change p (g v) = 0; rw [hv]; exact (hex _).mpr ⟨a, rfl⟩⟩, ?_⟩
      apply hi
      have hspec := Classical.choose_spec ((hex (g v)).mp (by rw [hv]; exact (hex _).mpr ⟨a, rfl⟩))
      exact hspec.trans hv
    have hex' : ∀ z, p' z = 0 ↔ z ∈ LinearMap.range i' := by
      intro z
      constructor
      · intro hz
        have hspec := Classical.choose_spec ((hex (g z.1)).mp z.2)
        have hgz : g z.1 = 0 := by
          have : i (p' z) = g z.1 := hspec
          rw [hz, map_zero] at this
          exact this.symm
        exact ⟨⟨z.1, hgz⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        apply hi
        have hspec := Classical.choose_spec ((hex (g x.1)).mp (by rw [x.2, map_zero]))
        have hgx : g x.1 = 0 := x.2
        change i (Classical.choose _) = i 0
        rw [hspec, hgx, map_zero]
    let M := max d dA
    have hk : HasFFR R M (LinearMap.ker f) :=
      HasFFR.horseshoe i' p' hi'_inj hp'_surj hex'
        (hker.mono (le_max_left _ _)) (hA.mono (le_max_right _ _))
    exact ⟨M + 1, HasFFR.succ m f hf hk⟩

/-- `Polynomial R ⊗[R] (Fin m → R) ≃ₗ[Polynomial R] (Fin m → Polynomial R)`. -/
private noncomputable def polyTensorFinEquiv (R : Type) [CommRing R] (m : ℕ) :
    (Polynomial R ⊗[R] (Fin m → R)) ≃ₗ[Polynomial R] (Fin m → Polynomial R) :=
  let coord (j : Fin m) : (Polynomial R ⊗[R] (Fin m → R)) →ₗ[R] Polynomial R :=
    TensorProduct.lift
      { toFun := fun p => (LinearMap.proj j).smulRight p
        map_add' := fun p q => LinearMap.ext fun f => by simp [smul_add]
        map_smul' := fun r p => LinearMap.ext fun f => by
          simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply,
            RingHom.id_apply]
          exact smul_comm (f j) r p }
  have hcoord_smul (j : Fin m) (q : Polynomial R) (z : Polynomial R ⊗[R] (Fin m → R)) :
      coord j (q • z) = q * coord j z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p f =>
      change coord j ((q * p) ⊗ₜ[R] f) = q * coord j (p ⊗ₜ[R] f)
      simp [coord, Algebra.smul_def, mul_left_comm]
    | add x y hx hy => simp [smul_add, map_add, hx, hy, mul_add]
  { toFun := fun z j => coord j z
    invFun := fun v => ∑ j : Fin m, v j ⊗ₜ[R] Pi.single j 1
    map_add' := fun x y => funext fun j => map_add (coord j) x y
    map_smul' := fun q z => funext fun j => hcoord_smul j q z
    left_inv := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul p f =>
        dsimp
        have hf : f = ∑ j : Fin m, f j • Pi.single j (1 : R) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hf, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : coord j (p ⊗ₜ[R] f) = f j • p := by simp [coord]
        rw [hc, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add x y hx hy =>
        have hsum : ∀ (a b : Fin m → Polynomial R),
            ∑ j : Fin m, (a j + b j) ⊗ₜ[R] Pi.single j (1 : R) =
            (∑ j : Fin m, a j ⊗ₜ[R] Pi.single j 1) + ∑ j : Fin m, b j ⊗ₜ[R] Pi.single j 1 := by
          intro a b
          simp_rw [TensorProduct.add_tmul]
          exact Finset.sum_add_distrib
        dsimp at hx hy ⊢
        simp_rw [map_add]
        rw [hsum, hx, hy]
    right_inv := fun v => funext fun j => by
      simp [coord, Pi.single_apply] }

/-- Base change of `HasFFR` along `R → Polynomial R` using flatness of `Polynomial R`. -/
lemma HasFFR.baseChange_polynomial {R : Type} [CommRing R] {d : ℕ}
    {M : Type} [AddCommGroup M] [Module R M] (h : HasFFR R d M) :
    HasFFR (Polynomial R) d (Polynomial R ⊗[R] M) := by
  induction h with
  | zero m eM =>
    refine HasFFR.zero m ?_
    exact (LinearEquiv.baseChange R (Polynomial R) _ _ eM).trans (polyTensorFinEquiv R m)
  | succ m f hf hker ih =>
    rename_i d₀ M₀ _ _
    let e2 := (polyTensorFinEquiv R m).symm
    let F : (Polynomial R ⊗[R] (Fin m → R)) →ₗ[Polynomial R] (Polynomial R ⊗[R] M₀) :=
      LinearMap.baseChange (Polynomial R) f
    have hF_surj : Function.Surjective F := LinearMap.lTensor_surjective (Polynomial R) hf
    let g : (Fin m → Polynomial R) →ₗ[Polynomial R] (Polynomial R ⊗[R] M₀) :=
      F.comp e2.toLinearMap
    have hg_surj : Function.Surjective g := hF_surj.comp e2.surjective
    have hflat : Module.Flat R (Polynomial R) := Module.Flat.of_free
    let ι : LinearMap.ker f →ₗ[R] (Fin m → R) := (LinearMap.ker f).subtype
    have hι_inj : Function.Injective ι := Subtype.val_injective
    let ιB : (Polynomial R ⊗[R] LinearMap.ker f) →ₗ[Polynomial R]
        (Polynomial R ⊗[R] (Fin m → R)) :=
      LinearMap.baseChange (Polynomial R) ι
    have hιB_inj : Function.Injective ιB :=
      Module.Flat.lTensor_preserves_injective_linearMap ι hι_inj
    have hrange : LinearMap.range ιB = LinearMap.ker F := by
      have hex_base : Function.Exact ι f := by
        intro x
        simp [ι]
      have hex_tens := Module.Flat.lTensor_exact (Polynomial R) hex_base
      ext z
      exact (hex_tens z).symm
    let eK1 : (Polynomial R ⊗[R] LinearMap.ker f) ≃ₗ[Polynomial R] LinearMap.ker F :=
      (LinearEquiv.ofInjective ιB hιB_inj).trans (LinearEquiv.ofEq _ _ hrange)
    let eK2 : LinearMap.ker F ≃ₗ[Polynomial R] LinearMap.ker g :=
      { toFun := fun z => ⟨e2.symm z.1, by
          change F (e2 (e2.symm z.1)) = 0
          rw [e2.apply_symm_apply]
          exact z.2⟩
        invFun := fun z => ⟨e2 z.1, z.2⟩
        map_add' := fun _ _ => by apply Subtype.ext; simp
        map_smul' := fun _ _ => by apply Subtype.ext; simp
        left_inv := fun z => by apply Subtype.ext; simp
        right_inv := fun z => by apply Subtype.ext; simp }
    exact HasFFR.succ m g hg_surj (ih.of_equiv (eK1.trans eK2))

/-- `Polynomial R ⊗[R] N ≃ₗ[R] (ℕ →₀ N)` for degree-wise coefficient extraction. -/
private noncomputable def polyTensorEquiv (R : Type) [CommRing R]
    (N : Type) [AddCommGroup N] [Module R N] :
    (Polynomial R ⊗[R] N) ≃ₗ[R] (ℕ →₀ N) :=
  let toF : (Polynomial R ⊗[R] N) →ₗ[R] (ℕ →₀ N) :=
    TensorProduct.lift
      { toFun := fun p =>
          { toFun := fun x => ∑ k ∈ p.support, Finsupp.single k (p.coeff k • x)
            map_add' := fun x y => by
              simp_rw [smul_add, Finsupp.single_add, Finset.sum_add_distrib]
            map_smul' := fun r x => by
              change ∑ k ∈ p.support, Finsupp.single k (p.coeff k • (r • x)) =
                r • ∑ k ∈ p.support, Finsupp.single k (p.coeff k • x)
              simp_rw [smul_comm _ r x, ← Finsupp.smul_single, ← Finset.smul_sum] }
        map_add' := fun p q => LinearMap.ext fun x => Finsupp.ext fun n => by
          have h1 (f : Polynomial R) :
              (∑ k ∈ f.support, Finsupp.single k (f.coeff k • x)) n = f.coeff n • x := by
            rw [Finsupp.finsetSum_apply]
            by_cases hn : n ∈ f.support
            · rw [Finset.sum_eq_single n]
              · simp
              · intro k _ hkn; simp [Finsupp.single_eq_of_ne (Ne.symm hkn)]
              · intro h; exact absurd hn h
            · have hc : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
              rw [hc, zero_smul]
              apply Finset.sum_eq_zero
              intro k hk
              have hkn : n ≠ k := fun h => hn (h ▸ hk)
              simp [Finsupp.single_eq_of_ne hkn]
          change (∑ k ∈ (p + q).support, Finsupp.single k ((p + q).coeff k • x)) n =
            (∑ k ∈ p.support, Finsupp.single k (p.coeff k • x)) n +
            (∑ k ∈ q.support, Finsupp.single k (q.coeff k • x)) n
          rw [h1, h1, h1, Polynomial.coeff_add, add_smul]
        map_smul' := fun r p => LinearMap.ext fun x => Finsupp.ext fun n => by
          have h1 (f : Polynomial R) :
              (∑ k ∈ f.support, Finsupp.single k (f.coeff k • x)) n = f.coeff n • x := by
            rw [Finsupp.finsetSum_apply]
            by_cases hn : n ∈ f.support
            · rw [Finset.sum_eq_single n]
              · simp
              · intro k _ hkn; simp [Finsupp.single_eq_of_ne (Ne.symm hkn)]
              · intro h; exact absurd hn h
            · have hc : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
              rw [hc, zero_smul]
              apply Finset.sum_eq_zero
              intro k hk
              have hkn : n ≠ k := fun h => hn (h ▸ hk)
              simp [Finsupp.single_eq_of_ne hkn]
          change (∑ k ∈ (r • p).support, Finsupp.single k ((r • p).coeff k • x)) n =
            r • (∑ k ∈ p.support, Finsupp.single k (p.coeff k • x)) n
          rw [h1, h1, Polynomial.coeff_smul, smul_eq_mul, mul_smul] }
  let invF : (ℕ →₀ N) → (Polynomial R ⊗[R] N) :=
    fun f => f.sum fun k x => (Polynomial.X ^ k : Polynomial R) ⊗ₜ[R] x
  have htoF_apply (p : Polynomial R) (x : N) (n : ℕ) :
      (toF (p ⊗ₜ[R] x)) n = p.coeff n • x := by
    change (∑ k ∈ p.support, Finsupp.single k (p.coeff k • x)) n = p.coeff n • x
    rw [Finsupp.finsetSum_apply]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [Finsupp.single_eq_of_ne (Ne.symm hkn)]
      · intro h; exact absurd hn h
    · have hc : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hc, zero_smul]
      apply Finset.sum_eq_zero
      intro k hk
      have hkn : n ≠ k := fun h => hn (h ▸ hk)
      simp [Finsupp.single_eq_of_ne hkn]
  { toFun := toF
    invFun := invF
    map_add' := toF.map_add
    map_smul' := toF.map_smul
    left_inv := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp [invF]
      | tmul p x =>
        dsimp [invF]
        have hsum : (toF (p ⊗ₜ[R] x)).sum (fun k y => (Polynomial.X ^ k : Polynomial R) ⊗ₜ[R] y) =
            ∑ k ∈ p.support, (Polynomial.X ^ k : Polynomial R) ⊗ₜ[R] (p.coeff k • x) := by
          rw [Finsupp.sum_of_support_subset _ (s := p.support)]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [htoF_apply]
          · intro k hk
            by_contra hnp
            have hc : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hnp
            have h0 : (toF (p ⊗ₜ[R] x)) k = 0 := by rw [htoF_apply, hc, zero_smul]
            exact Finsupp.mem_support_iff.mp hk h0
          · intro _ _; simp
        rw [hsum]
        conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Polynomial.smul_eq_C_mul]
      | add a b ha hb =>
        dsimp [invF] at ha hb ⊢
        rw [map_add, Finsupp.sum_add_index' (by intro _; simp) (fun k x y => by simp [TensorProduct.tmul_add]),
          ha, hb]
    right_inv := fun f => by
      dsimp [invF]
      rw [Finsupp.sum, map_sum]
      ext n
      rw [Finsupp.finsetSum_apply]
      simp_rw [htoF_apply, Polynomial.coeff_X_pow]
      by_cases hn : n ∈ f.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [Ne.symm hkn]
        · intro h; exact absurd hn h
      · rw [Finsupp.notMem_support_iff.mp hn]
        apply Finset.sum_eq_zero
        intro k hk
        have hkn : n ≠ k := fun h => hn (h ▸ hk)
        simp [hkn] }

private lemma polyTensorEquiv_tmul {R : Type} [CommRing R]
    {N : Type} [AddCommGroup N] [Module R N] (p : Polynomial R) (x : N) (n : ℕ) :
    (polyTensorEquiv R N (p ⊗ₜ[R] x)) n = p.coeff n • x := by
  change (∑ k ∈ p.support, Finsupp.single k (p.coeff k • x)) n = p.coeff n • x
  rw [Finsupp.finsetSum_apply]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [Finsupp.single_eq_of_ne (Ne.symm hkn)]
    · intro h; exact absurd hn h
  · have hc : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [hc, zero_smul]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : n ≠ k := fun h => hn (h ▸ hk)
    simp [Finsupp.single_eq_of_ne hkn]

/-- Characteristic exact sequence for a finitely generated `R[X]`-module over a Noetherian ring `R`. -/
lemma hasFFR_of_polynomial {R : Type} [CommRing R] [IsNoetherianRing R]
    (hR : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], ∃ d, HasFFR R d N)
    (M : Type) [AddCommGroup M] [Module (Polynomial R) M] [Module.Finite (Polynomial R) M] :
    ∃ d, HasFFR (Polynomial R) d M := by
  let _ : Module R M := Module.compHom M (Polynomial.C : R →+* Polynomial R)
  have _ : IsScalarTower R (Polynomial R) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨s, gen, hgen⟩ := Module.Finite.exists_fin (R := Polynomial R) (M := M)
  let φ : (Fin s → Polynomial R) →ₗ[Polynomial R] M :=
    ∑ i : Fin s, (LinearMap.proj i).smulRight (gen i)
  have hφ_surj : Function.Surjective φ := by
    intro m
    have hm : m ∈ Submodule.span (Polynomial R) (Set.range gen) := by rw [hgen]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
    obtain ⟨c, rfl⟩ := hm
    refine ⟨fun i => c i, ?_⟩
    simp [φ, Finsupp.sum_fintype]
  have _ : Module.Finite (Polynomial R) (LinearMap.ker φ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ))
  obtain ⟨t, kgen, hkgen⟩ := Module.Finite.exists_fin (R := Polynomial R) (M := LinearMap.ker φ)
  let D : ℕ := (Finset.univ : Finset (Fin t × Fin s)).sup fun p => ((kgen p.1).1 p.2).natDegree
  let d : ℕ := D + 1
  let S (k : ℕ) : Set M :=
    {x | ∃ (i : Fin s) (j : ℕ), j ≤ k ∧ x = (Polynomial.X ^ j : Polynomial R) • gen i}
  let Mk (k : ℕ) : Submodule R M := Submodule.span R (S k)
  have hMk_fin (k : ℕ) : Module.Finite R (Mk k) := by
    refine Module.Finite.span_of_finite R ?_
    let f : Fin s × Fin (k + 1) → M := fun p => (Polynomial.X ^ p.2.1 : Polynomial R) • gen p.1
    have hsub : S k ⊆ Set.range f := by
      rintro _ ⟨i, j, hj, rfl⟩
      exact ⟨(i, ⟨j, Nat.lt_succ_of_le hj⟩), rfl⟩
    exact (Set.finite_range f).subset hsub
  have hMk_mono : Mk (d - 1) ≤ Mk d := by
    apply Submodule.span_mono
    rintro _ ⟨i, j, hj, rfl⟩
    exact ⟨i, j, by omega, rfl⟩
  have hMk_mulX : ∀ x ∈ Mk (d - 1), (Polynomial.X : Polynomial R) • x ∈ Mk d := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, j, hj, rfl⟩ := hy
      apply Submodule.subset_span
      refine ⟨i, j + 1, by omega, ?_⟩
      rw [pow_succ', mul_smul]
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have : (Polynomial.X : Polynomial R) • (r • a) = r • ((Polynomial.X : Polynomial R) • a) := by
        change (Polynomial.X : Polynomial R) • (Polynomial.C r • a) =
          Polynomial.C r • ((Polynomial.X : Polynomial R) • a)
        rw [smul_comm]
      rw [this]
      exact Submodule.smul_mem _ r ha
  let inc : Mk (d - 1) →ₗ[R] Mk d := Submodule.inclusion hMk_mono
  let mulX : Mk (d - 1) →ₗ[R] Mk d :=
    { toFun := fun x => ⟨(Polynomial.X : Polynomial R) • x.1, hMk_mulX x.1 x.2⟩
      map_add' := fun x y => by ext; exact smul_add _ _ _
      map_smul' := fun r x => by
        ext
        change (Polynomial.X : Polynomial R) • (Polynomial.C r • x.1) =
          Polynomial.C r • ((Polynomial.X : Polynomial R) • x.1)
        rw [smul_comm] }
  let α : (Polynomial R ⊗[R] Mk (d - 1)) →ₗ[Polynomial R] (Polynomial R ⊗[R] Mk d) :=
    (Polynomial.X : Polynomial R) • LinearMap.baseChange (Polynomial R) inc -
    LinearMap.baseChange (Polynomial R) mulX
  have hα_tmul (p : Polynomial R) (x : Mk (d - 1)) :
      α (p ⊗ₜ[R] x) = (Polynomial.X * p) ⊗ₜ[R] inc x - p ⊗ₜ[R] mulX x := by
    simp [α, LinearMap.baseChange_tmul, TensorProduct.smul_tmul']
  let β_R : (Polynomial R ⊗[R] Mk d) →ₗ[R] M :=
    TensorProduct.lift
      { toFun := fun p =>
          { toFun := fun x => p • x.1
            map_add' := fun x y => smul_add p x.1 y.1
            map_smul' := fun r x => by
              change p • (Polynomial.C r • x.1) = Polynomial.C r • (p • x.1)
              rw [smul_comm] }
        map_add' := fun p q => LinearMap.ext fun x => add_smul p q x.1
        map_smul' := fun r p => LinearMap.ext fun x => by
          dsimp
          rw [Polynomial.smul_eq_C_mul, mul_smul]
          rfl }
  let β : (Polynomial R ⊗[R] Mk d) →ₗ[Polynomial R] M :=
    { toFun := β_R
      map_add' := β_R.map_add
      map_smul' := fun q z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul p x =>
          change β_R ((q * p) ⊗ₜ[R] x) = q • β_R (p ⊗ₜ[R] x)
          simp [β_R, mul_smul]
        | add a b ha hb => simp [smul_add, map_add, ha, hb] }
  have hα_inj : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let e1 := polyTensorEquiv R (Mk (d - 1))
    let e2 := polyTensorEquiv R (Mk d)
    have hα_coeff : ∀ (w : Polynomial R ⊗[R] Mk (d - 1)) (n : ℕ),
        (e2 (α w)) n =
          (if n = 0 then 0 else inc ((e1 w) (n - 1))) - mulX ((e1 w) n) := by
      intro w n
      induction w using TensorProduct.induction_on with
      | zero => simp [map_zero]
      | add a b ha hb =>
        simp only [map_add, Finsupp.add_apply, ha, hb]
        split_ifs <;> abel
      | tmul p x =>
        rw [hα_tmul, map_sub, Finsupp.sub_apply]
        simp only [e1, e2, polyTensorEquiv_tmul]
        congr 1
        · cases n with
          | zero => simp
          | succ m => simp [Polynomial.coeff_X_mul, map_smul]
        · simp [map_smul]
    have hzero : ∀ n : ℕ, (e1 z) n = 0 := by
      let N := (e1 z).support.sup id + 1
      have habove : ∀ n ≥ N, (e1 z) n = 0 := by
        intro n hn
        by_contra hne
        have hmem : n ∈ (e1 z).support := Finsupp.mem_support_iff.mpr hne
        have hle : n ≤ (e1 z).support.sup id := Finset.le_sup (f := id) hmem
        omega
      have hdown : ∀ k : ℕ, k ≤ N → (e1 z) (N - k) = 0 := by
        intro k
        induction k with
        | zero => intro _; exact habove N le_rfl
        | succ k ih =>
          intro hk
          have hstep := hα_coeff z (N - k)
          rw [hz, map_zero, Finsupp.zero_apply] at hstep
          have hpos : N - k ≠ 0 := by omega
          rw [if_neg hpos] at hstep
          have hprev : (e1 z) (N - k) = 0 := ih (by omega)
          rw [hprev, map_zero, sub_zero] at hstep
          have hsub : N - k - 1 = N - (k + 1) := by omega
          rw [hsub] at hstep
          have hval : (inc ((e1 z) (N - (k + 1)))).1 = 0 := congrArg Subtype.val hstep.symm
          exact Subtype.ext hval
      intro n
      by_cases hn : n ≤ N
      · have := hdown (N - n) (by omega)
        rwa [Nat.sub_sub_self hn] at this
      · exact habove n (by omega)
    apply e1.injective
    ext n
    simpa using hzero n
  have hβ_surj : Function.Surjective β := by
    intro m
    obtain ⟨v, rfl⟩ := hφ_surj m
    refine ⟨∑ i : Fin s, v i ⊗ₜ[R] ⟨gen i, Submodule.subset_span ⟨i, 0, Nat.zero_le _, by simp⟩⟩, ?_⟩
    simp [β, β_R, φ]
  have hex : ∀ z, β z = 0 ↔ z ∈ LinearMap.range α := by
    intro z
    constructor
    · intro hz
      have hgen_mem (i : Fin s) : gen i ∈ Mk d :=
        Submodule.subset_span ⟨i, 0, Nat.zero_le _, by simp⟩
      have hreduce_elem : ∀ (x : Mk d), ∃ (w : Fin s → Polynomial R),
          (1 : Polynomial R) ⊗ₜ[R] x -
            ∑ i : Fin s, w i ⊗ₜ[R] ⟨gen i, hgen_mem i⟩ ∈ LinearMap.range α := by
        rintro ⟨x, hx⟩
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, j, hj, rfl⟩ := hy
          have hpow : ∀ k (hk : k ≤ d),
              (1 : Polynomial R) ⊗ₜ[R] ⟨(Polynomial.X ^ k : Polynomial R) • gen i,
                Submodule.subset_span ⟨i, k, hk, rfl⟩⟩ -
              (Polynomial.X ^ k : Polynomial R) ⊗ₜ[R] ⟨gen i, hgen_mem i⟩ ∈ LinearMap.range α := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              have hk' : k ≤ d - 1 := by omega
              let yk : Mk (d - 1) :=
                ⟨(Polynomial.X ^ k : Polynomial R) • gen i, Submodule.subset_span ⟨i, k, hk', rfl⟩⟩
              have hstep : α ((1 : Polynomial R) ⊗ₜ[R] yk) =
                  (Polynomial.X : Polynomial R) ⊗ₜ[R] inc yk -
                  (1 : Polynomial R) ⊗ₜ[R] mulX yk := by
                simpa using hα_tmul 1 yk
              have hmulX : mulX yk = ⟨(Polynomial.X ^ (k + 1) : Polynomial R) • gen i,
                  Submodule.subset_span ⟨i, k + 1, hk, rfl⟩⟩ := by
                ext; simp [mulX, yk, pow_succ', mul_smul]
              have hinc : inc yk = ⟨(Polynomial.X ^ k : Polynomial R) • gen i,
                  Submodule.subset_span ⟨i, k, by omega, rfl⟩⟩ := rfl
              have h1 : (1 : Polynomial R) ⊗ₜ[R] mulX yk -
                  (Polynomial.X : Polynomial R) ⊗ₜ[R] inc yk ∈ LinearMap.range α := by
                refine ⟨-((1 : Polynomial R) ⊗ₜ[R] yk), ?_⟩
                rw [map_neg, hstep, neg_sub]
              have h2 := Submodule.smul_mem (LinearMap.range α) (Polynomial.X : Polynomial R)
                (ih (by omega))
              have h2' : (Polynomial.X : Polynomial R) ⊗ₜ[R] inc yk -
                  (Polynomial.X ^ (k + 1) : Polynomial R) ⊗ₜ[R] ⟨gen i, hgen_mem i⟩ ∈
                    LinearMap.range α := by
                simpa [smul_sub, TensorProduct.smul_tmul', pow_succ', hinc] using h2
              have hsum := Submodule.add_mem _ h1 h2'
              rw [hmulX] at hsum
              simpa [sub_add_sub_cancel] using hsum
          refine ⟨Pi.single i (Polynomial.X ^ j), ?_⟩
          have hsum_single : ∑ l : Fin s, Pi.single i (Polynomial.X ^ j : Polynomial R) l ⊗ₜ[R]
              (⟨gen l, hgen_mem l⟩ : Mk d) = (Polynomial.X ^ j : Polynomial R) ⊗ₜ[R] ⟨gen i, hgen_mem i⟩ := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [Pi.single_eq_of_ne hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsum_single]
          exact hpow j hj
        | zero =>
          refine ⟨0, ?_⟩
          have hz0 : (⟨0, Submodule.zero_mem _⟩ : Mk d) = 0 := rfl
          simp [hz0]
        | add a b ha hb iha ihb =>
          obtain ⟨wa, hwa⟩ := iha
          obtain ⟨wb, hwb⟩ := ihb
          refine ⟨wa + wb, ?_⟩
          have h := Submodule.add_mem _ hwa hwb
          have hab : (⟨a + b, Submodule.add_mem _ ha hb⟩ : Mk d) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hab, TensorProduct.tmul_add]
          simpa [TensorProduct.add_tmul, Finset.sum_add_distrib, sub_add_sub_comm] using h
        | smul r a ha iha =>
          obtain ⟨wa, hwa⟩ := iha
          refine ⟨Polynomial.C r • wa, ?_⟩
          have h := Submodule.smul_mem (LinearMap.range α) (Polynomial.C r) hwa
          have hr : (Polynomial.C r : Polynomial R) • ((1 : Polynomial R) ⊗ₜ[R] (⟨a, ha⟩ : Mk d)) =
              (1 : Polynomial R) ⊗ₜ[R] (⟨r • a, Submodule.smul_mem _ r ha⟩ : Mk d) := by
            have hsmul : (⟨r • a, Submodule.smul_mem _ r ha⟩ : Mk d) = r • (⟨a, ha⟩ : Mk d) := rfl
            rw [hsmul, TensorProduct.tmul_smul]
            change (Polynomial.C r * 1) ⊗ₜ[R] _ = (r • (1 : Polynomial R)) ⊗ₜ[R] _
            simp [Algebra.smul_def]
          simpa [smul_sub, hr, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul] using h
      have hreduce : ∀ (w : Polynomial R ⊗[R] Mk d), ∃ (v : Fin s → Polynomial R),
          w - ∑ i : Fin s, v i ⊗ₜ[R] ⟨gen i, hgen_mem i⟩ ∈ LinearMap.range α := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | tmul p x =>
          obtain ⟨v, hv⟩ := hreduce_elem x
          refine ⟨p • v, ?_⟩
          have h := Submodule.smul_mem (LinearMap.range α) p hv
          simpa [smul_sub, TensorProduct.smul_tmul', Finset.smul_sum, smul_eq_mul] using h
        | add a b iha ihb =>
          obtain ⟨va, hva⟩ := iha
          obtain ⟨vb, hvb⟩ := ihb
          refine ⟨va + vb, ?_⟩
          have h := Submodule.add_mem _ hva hvb
          simpa [TensorProduct.add_tmul, Finset.sum_add_distrib, sub_add_sub_comm] using h
      obtain ⟨v, hv⟩ := hreduce z
      have hβα : ∀ u ∈ LinearMap.range α, β u = 0 := by
        rintro _ ⟨w, rfl⟩
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul p x =>
          rw [hα_tmul, map_sub]
          change (Polynomial.X * p) • x.1 - p • ((Polynomial.X : Polynomial R) • x.1) = 0
          rw [mul_comm, mul_smul, sub_self]
        | add a b ha hb => simp [map_add, ha, hb]
      have hφv : φ v = 0 := by
        have h0 := hβα _ hv
        rw [map_sub, hz, zero_sub, neg_eq_zero] at h0
        simpa [β, β_R, φ] using h0
      have hv_mem : (⟨v, hφv⟩ : LinearMap.ker φ) ∈ Submodule.span (Polynomial R) (Set.range kgen) := by
        rw [hkgen]; trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv_mem
      obtain ⟨q, hq⟩ := hv_mem
      have hkgen_in_range : ∀ l : Fin t,
          ∑ i : Fin s, (kgen l).1 i ⊗ₜ[R] ⟨gen i, hgen_mem i⟩ ∈ LinearMap.range α := by
        intro l
        let g : Fin s → Polynomial R := (kgen l).1
        have hg_ker : φ g = 0 := (kgen l).2
        have hg_deg : ∀ i : Fin s, (g i).natDegree ≤ D := fun i =>
          Finset.le_sup (f := fun p : Fin t × Fin s => ((kgen p.1).1 p.2).natDegree)
            (Finset.mem_univ (l, i))
        let u (r : ℕ) : M := ∑ i : Fin s, ((g i).coeff r) • gen i
        have hu_mem (r : ℕ) : u r ∈ Mk 0 := by
          apply Submodule.sum_mem
          intro i _
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, 0, le_rfl, by simp⟩)
        have hu_mem_d (r : ℕ) : u r ∈ Mk d :=
          Submodule.span_mono (by rintro _ ⟨i, j, hj, rfl⟩; exact ⟨i, j, by omega, rfl⟩) (hu_mem r)
        have hu_sum : ∑ r ∈ Finset.range (D + 1), (Polynomial.X ^ r : Polynomial R) • u r = 0 := by
          have : ∑ r ∈ Finset.range (D + 1), (Polynomial.X ^ r : Polynomial R) • u r = φ g := by
            simp only [u, φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
              LinearMap.proj_apply, Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hpoly : g i = ∑ r ∈ Finset.range (D + 1),
                Polynomial.C ((g i).coeff r) * Polynomial.X ^ r :=
              Polynomial.as_sum_range_C_mul_X_pow' (g i) (Nat.lt_succ_of_le (hg_deg i))
            conv_rhs => rw [hpoly, Finset.sum_smul]
            refine Finset.sum_congr rfl fun r _ => ?_
            change (Polynomial.X ^ r : Polynomial R) • (Polynomial.C ((g i).coeff r) • gen i) =
              (Polynomial.C ((g i).coeff r) * Polynomial.X ^ r) • gen i
            rw [mul_comm, mul_smul]
          rw [this, hg_ker]
        have hlhs : ∑ i : Fin s, g i ⊗ₜ[R] (⟨gen i, hgen_mem i⟩ : Mk d) =
            ∑ r ∈ Finset.range (D + 1),
              (Polynomial.X ^ r : Polynomial R) ⊗ₜ[R] (⟨u r, hu_mem_d r⟩ : Mk d) := by
          have hterm (i : Fin s) : g i ⊗ₜ[R] (⟨gen i, hgen_mem i⟩ : Mk d) =
              ∑ r ∈ Finset.range (D + 1),
                (Polynomial.X ^ r : Polynomial R) ⊗ₜ[R]
                  (⟨((g i).coeff r) • gen i, Submodule.smul_mem _ _ (hgen_mem i)⟩ : Mk d) := by
            have hpoly : g i = ∑ r ∈ Finset.range (D + 1),
                Polynomial.C ((g i).coeff r) * Polynomial.X ^ r :=
              Polynomial.as_sum_range_C_mul_X_pow' (g i) (Nat.lt_succ_of_le (hg_deg i))
            conv_lhs => rw [hpoly, TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr_eq : (⟨((g i).coeff r) • gen i, Submodule.smul_mem _ _ (hgen_mem i)⟩ : Mk d) =
                ((g i).coeff r) • (⟨gen i, hgen_mem i⟩ : Mk d) := rfl
            rw [hr_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Polynomial.smul_eq_C_mul]
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← TensorProduct.tmul_sum]
          congr 1
          ext
          simp [u]
        rw [hlhs]
        let sr (r : ℕ) : M :=
          ∑ j ∈ Finset.Ico r (D + 1), (Polynomial.X ^ (j - r) : Polynomial R) • u j
        have hsr_mem (r : ℕ) (hr : 1 ≤ r) : sr r ∈ Mk (d - 1) := by
          apply Submodule.sum_mem
          intro j hj
          have hj' := Finset.mem_Ico.mp hj
          simp only [u, Finset.smul_sum]
          apply Submodule.sum_mem
          intro i _
          have : (Polynomial.X ^ (j - r) : Polynomial R) • (((g i).coeff j) • gen i) =
              ((g i).coeff j) • ((Polynomial.X ^ (j - r) : Polynomial R) • gen i) := by
            change (Polynomial.X ^ (j - r) : Polynomial R) • (Polynomial.C ((g i).coeff j) • gen i) =
              Polynomial.C ((g i).coeff j) • ((Polynomial.X ^ (j - r) : Polynomial R) • gen i)
            rw [smul_comm]
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j - r, by omega, rfl⟩)
        refine ⟨∑ r ∈ Finset.range D,
            (Polynomial.X ^ r : Polynomial R) ⊗ₜ[R]
              (⟨sr (r + 1), hsr_mem (r + 1) (Nat.succ_pos r)⟩ : Mk (d - 1)), ?_⟩
        rw [map_sum]
        have hterm_α (r : ℕ) :
            α ((Polynomial.X ^ r : Polynomial R) ⊗ₜ[R]
              (⟨sr (r + 1), hsr_mem (r + 1) (Nat.succ_pos r)⟩ : Mk (d - 1))) =
            (Polynomial.X ^ (r + 1) : Polynomial R) ⊗ₜ[R]
              (⟨sr (r + 1), hMk_mono (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) -
            (Polynomial.X ^ r : Polynomial R) ⊗ₜ[R]
              (⟨(Polynomial.X : Polynomial R) • sr (r + 1),
                hMk_mulX _ (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) := by
          rw [hα_tmul, pow_succ']
          rfl
        simp_rw [hterm_α]
        rw [Finset.sum_sub_distrib]
        have hsr_rec (r : ℕ) (hr : r < D) :
            sr (r + 1) - (Polynomial.X : Polynomial R) • sr (r + 2) = u (r + 1) := by
          dsimp [sr]
          rw [Finset.sum_eq_sum_Ico_succ_bot (show r + 1 < D + 1 by omega)]
          simp only [Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
          have hshift : ∑ j ∈ Finset.Ico (r + 2) (D + 1),
              (Polynomial.X ^ (j - (r + 1)) : Polynomial R) • u j =
              ∑ j ∈ Finset.Ico (r + 2) (D + 1),
                (Polynomial.X : Polynomial R) • ((Polynomial.X ^ (j - (r + 2)) : Polynomial R) • u j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' := Finset.mem_Ico.mp hj
            rw [← mul_smul, ← pow_succ', show j - (r + 2) + 1 = j - (r + 1) by omega]
          rw [hshift]
          abel
        have hsr_top : sr D = u D := by
          dsimp [sr]
          have : Finset.Ico D (D + 1) = {D} := by ext x; simp
          rw [this]; simp
        have hsr_bot : -((Polynomial.X : Polynomial R) • sr 1) = u 0 := by
          dsimp [sr]
          have h0 : u 0 + ∑ j ∈ Finset.Ico 1 (D + 1), (Polynomial.X ^ j : Polynomial R) • u j = 0 := by
            rw [← hu_sum, Finset.sum_range_succ', add_comm]
            congr 1
            · rw [Finset.sum_Ico_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [add_comm]
            · simp
          have h1 : (Polynomial.X : Polynomial R) •
              ∑ j ∈ Finset.Ico 1 (D + 1), (Polynomial.X ^ (j - 1) : Polynomial R) • u j =
              ∑ j ∈ Finset.Ico 1 (D + 1), (Polynomial.X ^ j : Polynomial R) • u j := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' := Finset.mem_Ico.mp hj
            rw [← mul_smul, ← pow_succ', show j - 1 + 1 = j by omega]
          rw [h1]
          have h0' : (∑ j ∈ Finset.Ico 1 (D + 1), (Polynomial.X ^ j : Polynomial R) • u j) + u 0 = 0 := by
            rw [add_comm]; exact h0
          exact (eq_neg_of_add_eq_zero_right h0').symm
        let e2 := polyTensorEquiv R (Mk d)
        apply e2.injective
        ext n
        simp only [map_sub, map_sum, Finsupp.sub_apply]
        have hcoeff_tmul (k : ℕ) (x : Mk d) :
            (e2 ((Polynomial.X ^ k : Polynomial R) ⊗ₜ[R] x)) n = if n = k then x else 0 := by
          simp only [e2, polyTensorEquiv_tmul, Polynomial.coeff_X_pow]
          split_ifs <;> simp
        simp_rw [Finsupp.coe_finsetSum, Finset.sum_apply, hcoeff_tmul]
        simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
        by_cases hn0 : n = 0
        · subst hn0
          by_cases hD0 : D = 0
          · have hL0 : ∑ r ∈ Finset.range D,
                (if (0 : ℕ) = r + 1 then (⟨sr (r + 1), hMk_mono (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 = 0 := by
              rw [hD0]; simp
            have hR0 : ∑ r ∈ Finset.range D,
                (if (0 : ℕ) = r then (⟨(Polynomial.X : Polynomial R) • sr (r + 1), hMk_mulX _ (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 = 0 := by
              rw [hD0]; simp
            have hT0 : ∑ r ∈ Finset.range (D + 1),
                (if (0 : ℕ) = r then (⟨u r, hu_mem_d r⟩ : Mk d) else 0).1 = u 0 := by
              rw [hD0]; simp
            rw [hL0, hR0, hT0, sub_zero]
            have hu0 : u 0 = 0 := by
              have h := hu_sum
              rw [hD0] at h
              simpa using h
            exact hu0.symm
          · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
            have hL0 : ∑ r ∈ Finset.range D,
                (if (0 : ℕ) = r + 1 then (⟨sr (r + 1), hMk_mono (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 = 0 := by
              apply Finset.sum_eq_zero; intro r _; simp
            have hR0 : ∑ r ∈ Finset.range D,
                (if (0 : ℕ) = r then (⟨(Polynomial.X : Polynomial R) • sr (r + 1), hMk_mulX _ (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 =
                (Polynomial.X : Polynomial R) • sr 1 := by
              rw [Finset.sum_eq_single 0]
              · simp
              · intro r _ hr0; rw [if_neg (Ne.symm hr0)]; rfl
              · intro h; exact absurd (Finset.mem_range.mpr hDpos) h
            have hT0 : ∑ r ∈ Finset.range (D + 1),
                (if (0 : ℕ) = r then (⟨u r, hu_mem_d r⟩ : Mk d) else 0).1 = u 0 := by
              rw [Finset.sum_eq_single 0]
              · simp
              · intro r _ hr0; rw [if_neg (Ne.symm hr0)]; rfl
              · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) h
            rw [hL0, hR0, hT0, zero_sub, hsr_bot]
        · by_cases hnD : n ≤ D
          · have hn1 : n - 1 ∈ Finset.range D := Finset.mem_range.mpr (by omega)
            have hL : ∑ r ∈ Finset.range D,
                (if n = r + 1 then (⟨sr (r + 1), hMk_mono (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 = sr n := by
              rw [Finset.sum_eq_single (n - 1)]
              · have heq : n = n - 1 + 1 := by omega
                rw [if_pos heq]
                change sr (n - 1 + 1) = sr n
                rw [← heq]
              · intro r _ hr; rw [if_neg (by omega)]; rfl
              · intro h; exact absurd hn1 h
            have hT : ∑ r ∈ Finset.range (D + 1),
                (if n = r then (⟨u r, hu_mem_d r⟩ : Mk d) else 0).1 = u n := by
              rw [Finset.sum_eq_single n]
              · simp
              · intro r _ hr; rw [if_neg hr.symm]; rfl
              · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
            by_cases hlt : n < D
            · have hR : ∑ r ∈ Finset.range D,
                  (if n = r then (⟨(Polynomial.X : Polynomial R) • sr (r + 1), hMk_mulX _ (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 =
                  (Polynomial.X : Polynomial R) • sr (n + 1) := by
                rw [Finset.sum_eq_single n]
                · simp
                · intro r _ hr; rw [if_neg hr.symm]; rfl
                · intro h; exact absurd (Finset.mem_range.mpr hlt) h
              rw [hL, hR, hT]
              have := hsr_rec (n - 1) (by omega)
              rwa [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at this
            · have hne : n = D := by omega
              have hR : ∑ r ∈ Finset.range D,
                  (if n = r then (⟨(Polynomial.X : Polynomial R) • sr (r + 1), hMk_mulX _ (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 = 0 := by
                apply Finset.sum_eq_zero
                intro r hr
                rw [if_neg (by have := Finset.mem_range.mp hr; omega)]
                rfl
              rw [hL, hR, hT, sub_zero, hne, hsr_top]
          · have hL : ∑ r ∈ Finset.range D,
                (if n = r + 1 then (⟨sr (r + 1), hMk_mono (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 = 0 := by
              apply Finset.sum_eq_zero
              intro r hr
              rw [if_neg (by have := Finset.mem_range.mp hr; omega)]
              rfl
            have hR : ∑ r ∈ Finset.range D,
                (if n = r then (⟨(Polynomial.X : Polynomial R) • sr (r + 1), hMk_mulX _ (hsr_mem (r + 1) (Nat.succ_pos r))⟩ : Mk d) else 0).1 = 0 := by
              apply Finset.sum_eq_zero
              intro r hr
              rw [if_neg (by have := Finset.mem_range.mp hr; omega)]
              rfl
            have hT : ∑ r ∈ Finset.range (D + 1),
                (if n = r then (⟨u r, hu_mem_d r⟩ : Mk d) else 0).1 = 0 := by
              apply Finset.sum_eq_zero
              intro r hr
              rw [if_neg (by have := Finset.mem_range.mp hr; omega)]
              rfl
            rw [hL, hR, hT, sub_zero]
      have hv_in : ∑ i : Fin s, v i ⊗ₜ[R] (⟨gen i, hgen_mem i⟩ : Mk d) ∈ LinearMap.range α := by
        have hv_eq : v = ∑ l : Fin t, q l • (kgen l).1 := by
          have := congrArg Subtype.val hq
          simpa [Finsupp.sum_fintype] using this.symm
        rw [hv_eq]
        have hrew : ∑ i : Fin s, (∑ l : Fin t, q l • (kgen l).1) i ⊗ₜ[R] (⟨gen i, hgen_mem i⟩ : Mk d) =
            ∑ l : Fin t, q l • ∑ i : Fin s, (kgen l).1 i ⊗ₜ[R] (⟨gen i, hgen_mem i⟩ : Mk d) := by
          simp_rw [Finset.sum_apply, Pi.smul_apply, TensorProduct.sum_tmul, Finset.smul_sum,
            TensorProduct.smul_tmul']
          exact Finset.sum_comm
        rw [hrew]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ (q l) (hkgen_in_range l)
      have := Submodule.add_mem _ hv hv_in
      simpa using this
    · rintro ⟨w, rfl⟩
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul p x =>
        rw [hα_tmul, map_sub]
        change (Polynomial.X * p) • x.1 - p • ((Polynomial.X : Polynomial R) • x.1) = 0
        rw [mul_comm, mul_smul, sub_self]
      | add a b ha hb => simp [map_add, ha, hb]
  have _ := hMk_fin (d - 1)
  have _ := hMk_fin d
  obtain ⟨d1, hd1⟩ := hR (Mk (d - 1))
  obtain ⟨d2, hd2⟩ := hR (Mk d)
  exact HasFFR.of_short_exact_right α β hα_inj hβ_surj hex
    hd1.baseChange_polynomial hd2.baseChange_polynomial

/-- Transport `HasFFR` along a ring equivalence `e : A ≃+* B`. -/
private lemma HasFFR.of_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    {k : ℕ} :
    ∀ {N : Type} [AddCommGroup N] [Module B N],
      HasFFR B k N →
      let _ : Module A N := Module.compHom N e.toRingHom
      HasFFR A k N := by
  induction k with
  | zero =>
    intro N _ _ hN
    cases hN with
    | zero m eN =>
      let _ : Module A N := Module.compHom N e.toRingHom
      refine HasFFR.zero m
        { toFun := fun x j => e.symm (eN x j)
          invFun := fun v => eN.symm (fun j => e (v j))
          map_add' := fun x y => funext fun j => by simp
          map_smul' := fun r x => funext fun j => by
            change e.symm (eN (e r • x) j) = r * e.symm (eN x j)
            rw [eN.map_smul, Pi.smul_apply, smul_eq_mul, map_mul, e.symm_apply_apply]
          left_inv := fun x => by
            dsimp
            have : (fun j => e (e.symm (eN x j))) = eN x := funext fun j => e.apply_symm_apply _
            rw [this, eN.symm_apply_apply]
          right_inv := fun v => funext fun j => by simp }
  | succ k ihk =>
    intro N _ _ hN
    cases hN with
    | succ m f hf hker =>
      let _ : Module A N := Module.compHom N e.toRingHom
      let f' : (Fin m → A) →ₗ[A] N :=
        { toFun := fun v => f (fun j => e (v j))
          map_add' := fun u v => by
            have : (fun j => e ((u + v) j)) = (fun j => e (u j)) + (fun j => e (v j)) :=
              funext fun j => map_add e (u j) (v j)
            rw [this, map_add]
          map_smul' := fun r v => by
            have : (fun j => e ((r • v) j)) = e r • (fun j => e (v j)) :=
              funext fun j => map_mul e r (v j)
            rw [this, map_smul]; rfl }
      have hf' : Function.Surjective f' := by
        intro y
        obtain ⟨v, rfl⟩ := hf y
        refine ⟨fun j => e.symm (v j), ?_⟩
        change f (fun j => e (e.symm (v j))) = f v
        simp
      let _ : Module A (LinearMap.ker f) := Module.compHom (LinearMap.ker f) e.toRingHom
      have hkerA : HasFFR A k (LinearMap.ker f) := ihk hker
      let eK : LinearMap.ker f ≃ₗ[A] LinearMap.ker f' :=
        { toFun := fun z => ⟨fun j => e.symm (z.1 j), by
            change f (fun j => e (e.symm (z.1 j))) = 0
            simp [e.apply_symm_apply]⟩
          invFun := fun z => ⟨fun j => e (z.1 j), z.2⟩
          map_add' := fun x y => Subtype.ext (funext fun j => by simp)
          map_smul' := fun r x => Subtype.ext (funext fun j => by
            change e.symm ((e r • x.1) j) = r * e.symm (x.1 j)
            rw [Pi.smul_apply, smul_eq_mul, map_mul, e.symm_apply_apply])
          left_inv := fun z => Subtype.ext (funext fun j => by simp)
          right_inv := fun z => Subtype.ext (funext fun j => by simp) }
      exact HasFFR.succ m f' hf' (hkerA.of_equiv eK)

/-- Every finitely generated module over `MvPolynomial (Fin n) K` has a finite free resolution. -/
theorem mvPolynomial_hasFFR (n : ℕ) (K : Type) [Field K] :
    ∀ (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
      [Module.Finite (MvPolynomial (Fin n) K) M],
      ∃ d, HasFFR (MvPolynomial (Fin n) K) d M := by
  induction n with
  | zero =>
    intro M _ _ _
    let e : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
    let _ : Module K M := Module.compHom M e.symm.toRingHom
    have _ : Module.Finite K M := by
      obtain ⟨s, gen, hgen⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin 0) K) (M := M)
      refine Module.Finite.of_surjective
        (∑ i : Fin s, (LinearMap.proj i).smulRight (gen i) : (Fin s → K) →ₗ[K] M) ?_
      intro m
      have hm : m ∈ Submodule.span (MvPolynomial (Fin 0) K) (Set.range gen) := by rw [hgen]; trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      obtain ⟨c, rfl⟩ := hm
      refine ⟨fun i => e (c i), ?_⟩
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change e.symm (e (c i)) • gen i = c i • gen i
      rw [e.symm_apply_apply]
    let b := Module.finBasis K M
    have hK : HasFFR K 0 M := HasFFR.zero (Module.finrank K M) b.equivFun
    have hA := HasFFR.of_ringEquiv e hK
    have hmod_eq : (Module.compHom M e.toRingHom : Module (MvPolynomial (Fin 0) K) M) =
        ‹Module (MvPolynomial (Fin 0) K) M› := by
      ext r m
      change e.symm (e r) • m = r • m
      rw [e.symm_apply_apply]
    exact ⟨0, hmod_eq ▸ hA⟩
  | succ n ih =>
    intro M _ _ _
    let A := MvPolynomial (Fin (n + 1)) K
    let R := MvPolynomial (Fin n) K
    let eqv : A ≃+* Polynomial R := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let _ : Module (Polynomial R) M := Module.compHom M eqv.symm.toRingHom
    have _ : Module.Finite (Polynomial R) M := by
      obtain ⟨s, gen, hgen⟩ := Module.Finite.exists_fin (R := A) (M := M)
      refine Module.Finite.of_surjective
        (∑ i : Fin s, (LinearMap.proj i).smulRight (gen i) : (Fin s → Polynomial R) →ₗ[Polynomial R] M) ?_
      intro m
      have hm : m ∈ Submodule.span A (Set.range gen) := by rw [hgen]; trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
      obtain ⟨c, rfl⟩ := hm
      refine ⟨fun i => eqv (c i), ?_⟩
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change eqv.symm (eqv (c i)) • gen i = c i • gen i
      rw [eqv.symm_apply_apply]
    obtain ⟨d, hd⟩ := hasFFR_of_polynomial ih M
    have hM' := HasFFR.of_ringEquiv eqv hd
    have hmod_eq : (Module.compHom M eqv.toRingHom : Module A M) = ‹Module A M› := by
      ext r m
      change eqv.symm (eqv r) • m = r • m
      rw [eqv.symm_apply_apply]
    exact ⟨d, hmod_eq ▸ hM'⟩

/-- Any projective module with a finite free resolution is stably free. -/
theorem stably_free_of_hasFFR {A : Type} [CommRing A] {d : ℕ} :
    ∀ {P : Type} [AddCommGroup P] [Module A P] [Module.Projective A P],
      HasFFR A d P → ∃ a b : ℕ, Nonempty ((P × (Fin a → A)) ≃ₗ[A] (Fin b → A)) := by
  induction d with
  | zero =>
    intro P _ _ _ hP
    cases hP with
    | zero m eP =>
      refine ⟨0, m, ⟨?_⟩⟩
      exact
        { toFun := fun x => eP x.1
          invFun := fun v => (eP.symm v, Fin.elim0)
          map_add' := fun x y => by simp
          map_smul' := fun r x => by simp
          left_inv := fun x => by
            apply Prod.ext
            · simp
            · ext i; exact Fin.elim0 i
          right_inv := fun v => by simp }
  | succ d ih =>
    intro P _ _ _ hP
    cases hP with
    | succ m f hf hker =>
      obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
      let split : (P × LinearMap.ker f) ≃ₗ[A] (Fin m → A) :=
        { toFun := fun x => s x.1 + x.2.1
          invFun := fun v => (f v, ⟨v - s (f v), by
            have := congrArg (fun g => g (f v)) hs
            dsimp at this
            simp [this]⟩)
          map_add' := fun x y => by simp; abel
          map_smul' := fun r x => by simp [smul_add]
          left_inv := fun ⟨p, ⟨k, hk⟩⟩ => by
            have hsp : f (s p) = p := congrArg (fun g => g p) hs
            have hfk : f k = 0 := hk
            apply Prod.ext
            · simp [hsp, hfk]
            · apply Subtype.ext; simp [hsp, hfk]
          right_inv := fun v => by simp }
      have _ : Module.Projective A (LinearMap.ker f) :=
        Module.Projective.of_split
          (split.toLinearMap.comp (LinearMap.inr A P (LinearMap.ker f)))
          ((LinearMap.snd A P (LinearMap.ker f)).comp split.symm.toLinearMap)
          (by
            ext ⟨k, hk⟩
            have hfk : f k = 0 := hk
            simp [split, hfk])
      obtain ⟨a, b, ⟨eK⟩⟩ := ih hker
      let e1 : (P × (Fin b → A)) ≃ₗ[A] (P × (LinearMap.ker f × (Fin a → A))) :=
        LinearEquiv.prodCongr (LinearEquiv.refl A P) eK.symm
      let e2 : (P × (LinearMap.ker f × (Fin a → A))) ≃ₗ[A] ((P × LinearMap.ker f) × (Fin a → A)) :=
        (LinearEquiv.prodAssoc A P (LinearMap.ker f) (Fin a → A)).symm
      let e3 : ((P × LinearMap.ker f) × (Fin a → A)) ≃ₗ[A] ((Fin m → A) × (Fin a → A)) :=
        LinearEquiv.prodCongr split (LinearEquiv.refl A (Fin a → A))
      let e4 : ((Fin m → A) × (Fin a → A)) ≃ₗ[A] (Fin (m + a) → A) :=
        prodFinEquiv A m a
      exact ⟨b, m + a, ⟨e1.trans (e2.trans (e3.trans e4))⟩⟩

end Part1
end Part1

section Part23
open Polynomial Matrix

namespace Part23

/-- A row `v : Fin r → A` is unimodular if its entries generate the unit ideal. -/
def IsUnimodular {A : Type*} [CommRing A] {r : ℕ} (v : Fin r → A) : Prop :=
  ∃ w : Fin r → A, ∑ i : Fin r, w i * v i = 1

/-- Two rows of length `r` are `GL_r(A)`-equivalent. -/
def RowEquiv {A : Type*} [CommRing A] {r : ℕ} (u v : Fin r → A) : Prop :=
  ∃ M : (Matrix (Fin r) (Fin r) A)ˣ, Matrix.vecMul u M.val = v

lemma RowEquiv.refl {A : Type*} [CommRing A] {r : ℕ} (u : Fin r → A) : RowEquiv u u :=
  ⟨1, by simp⟩

lemma RowEquiv.symm {A : Type*} [CommRing A] {r : ℕ} {u v : Fin r → A} (h : RowEquiv u v) :
    RowEquiv v u := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨M⁻¹, by rw [Matrix.vecMul_vecMul]; simp⟩

lemma RowEquiv.trans {A : Type*} [CommRing A] {r : ℕ} {u v w : Fin r → A}
    (h1 : RowEquiv u v) (h2 : RowEquiv v w) : RowEquiv u w := by
  obtain ⟨M1, rfl⟩ := h1
  obtain ⟨M2, rfl⟩ := h2
  exact ⟨M1 * M2, by rw [Units.val_mul, ← Matrix.vecMul_vecMul]⟩

lemma RowEquiv.map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {r : ℕ}
    {u v : Fin r → A} (h : RowEquiv u v) : RowEquiv (f ∘ u) (f ∘ v) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨Units.map (RingHom.mapMatrix f).toMonoidHom M, ?_⟩
  funext j
  change ∑ i : Fin r, f (u i) * f (M.val i j) = f (v j)
  rw [← hM]
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]

/-- Column swap matrix for `i, j : Fin r`. -/
def swapMat {A : Type*} [CommRing A] {r : ℕ} (i j : Fin r) : (Matrix (Fin r) (Fin r) A)ˣ :=
  let M : Matrix (Fin r) (Fin r) A := Matrix.of fun a b => if a = Equiv.swap i j b then 1 else 0
  have hM : M * M = 1 := by
    ext a b
    simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j a)]
    · simp only [Equiv.swap_apply_self, ite_true, one_mul]
      by_cases h : a = b
      · subst h; simp
      · have h' : Equiv.swap i j a ≠ Equiv.swap i j b := fun he => h ((Equiv.swap i j).injective he)
        simp [h, h']
    · intro k _ hk
      have hne : a ≠ Equiv.swap i j k := fun he => hk (by rw [he, Equiv.swap_apply_self])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  ⟨M, M, hM, hM⟩

lemma rowEquiv_swap {A : Type*} [CommRing A] {r : ℕ} (u : Fin r → A) (i j : Fin r) :
    RowEquiv u (u ∘ Equiv.swap i j) := by
  refine ⟨swapMat i j, funext fun b => ?_⟩
  simp only [Matrix.vecMul, dotProduct, swapMat, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j b)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Scaling column `i` by a unit `c : Aˣ`. -/
def scaleMat {A : Type*} [CommRing A] {r : ℕ} (i : Fin r) (c : Aˣ) :
    (Matrix (Fin r) (Fin r) A)ˣ :=
  ⟨Matrix.diagonal (Function.update 1 i c.val),
   Matrix.diagonal (Function.update 1 i c.inv),
   by
     rw [Matrix.diagonal_mul_diagonal]
     convert Matrix.diagonal_one (n := Fin r) (α := A)
     rename_i k
     by_cases hk : k = i <;> simp [hk],
   by
     rw [Matrix.diagonal_mul_diagonal]
     convert Matrix.diagonal_one (n := Fin r) (α := A)
     rename_i k
     by_cases hk : k = i <;> simp [hk]⟩

lemma rowEquiv_scale {A : Type*} [CommRing A] {r : ℕ} (u : Fin r → A) (i : Fin r) (c : Aˣ) :
    RowEquiv u (Function.update u i (u i * c.val)) := by
  refine ⟨scaleMat i c, funext fun b => ?_⟩
  simp only [Matrix.vecMul, dotProduct, scaleMat, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hb : b = i <;> simp [hb]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix clearing all entries `k ≠ i` using entry `i` (assuming entry `i` equals `1`). -/
def clearRowMat {A : Type*} [CommRing A] {r : ℕ} (i : Fin r) (u : Fin r → A) :
    (Matrix (Fin r) (Fin r) A)ˣ :=
  let raw (w : Fin r → A) : Matrix (Fin r) (Fin r) A :=
    Matrix.of fun x y => if x = y then 1 else if x = i then w y else 0
  have hmul (w₁ w₂ : Fin r → A) : raw w₁ * raw w₂ = raw (w₁ + w₂) := by
    apply Matrix.ext; intro x y
    simp only [Matrix.mul_apply, raw, Matrix.of_apply, Pi.add_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x]
      · simp
      · intro k _ hkx
        by_cases hki : k = i
        · subst hki; simp [hkx, hkx.symm]
        · simp [hkx, hkx.symm, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hxi : x = i
      · subst hxi
        have hrew : ∑ k : Fin r, (if x = k then (1 : A) else if x = x then w₁ k else 0) *
            (if k = y then (1 : A) else if k = x then w₂ y else 0) =
            ∑ k : Fin r, (if k = x then w₂ y else if k = y then w₁ y else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkx : k = x
          · subst hkx; simp [hxy]
          · by_cases hky : k = y
            · subst hky; simp [hxy, hkx, Ne.symm hkx]
            · simp [hkx, hky, Ne.symm hkx]
        rw [if_neg hxy, if_pos rfl, hrew]
        have hx : x ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ x
        rw [← Finset.add_sum_erase _ _ hx]
        simp only [ite_true]
        have hrest : ∑ k ∈ Finset.univ.erase x, (if k = x then w₂ y else if k = y then w₁ y else 0) = w₁ y := by
          rw [Finset.sum_eq_single y]
          · simp [Ne.symm hxy]
          · intro k hk hky; have hkx : k ≠ x := (Finset.mem_erase.mp hk).1; simp [hkx, hky]
          · intro hy; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩) hy
        rw [hrest, add_comm]
      · rw [if_neg hxy, if_neg hxi]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hkx : x = k
        · subst hkx; simp [hxy, hxi]
        · simp [hkx, hxi]
  have hzero : raw 0 = 1 := by
    apply Matrix.ext; intro x y
    simp only [raw, Matrix.of_apply, Pi.zero_apply, Matrix.one_apply]
    by_cases hxy : x = y <;> simp [hxy]
  ⟨raw (-u), raw u, by rw [hmul, neg_add_cancel, hzero], by rw [hmul, add_neg_cancel, hzero]⟩

lemma rowEquiv_single_of_entry_one {A : Type*} [CommRing A] {r : ℕ} (u : Fin r → A)
    (i : Fin r) (hi : u i = 1) : RowEquiv u (Pi.single i 1) := by
  refine ⟨clearRowMat i u, funext fun y => ?_⟩
  simp only [Matrix.vecMul, dotProduct, clearRowMat, Matrix.of_apply, Pi.neg_apply, Pi.single_apply]
  by_cases hyi : y = i
  · subst hyi
    rw [Finset.sum_eq_single y]
    · simp [hi]
    · intro k _ hky; simp [hky]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hyi]
    have hrew : ∀ k : Fin r,
        u k * (if k = y then 1 else if k = i then -u y else 0) =
        if k = y then u y else if k = i then -(u y) else 0 := by
      intro k
      by_cases hky : k = y
      · subst hky; simp
      · by_cases hki : k = i
        · subst hki; simp [hky, hi]
        · simp [hky, hki]
    simp_rw [hrew]
    have hy : y ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ y
    rw [← Finset.add_sum_erase _ _ hy]
    simp only [ite_true]
    have hrest : ∑ k ∈ Finset.univ.erase y, (if k = y then u y else if k = i then -u y else 0) = -u y := by
      rw [Finset.sum_eq_single i]
      · simp [Ne.symm hyi]
      · intro k hk hki
        have hky : k ≠ y := (Finset.mem_erase.mp hk).1
        simp [hky, hki]
      · intro hi'
        exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hyi, Finset.mem_univ i⟩) hi'
    rw [hrest, add_neg_cancel]

/-- Adding `∑_{k ≠ i, j} a k * col k` into column `j` in a single invertible matrix. -/
def addToColMat {A : Type*} [CommRing A] {r : ℕ} (j : Fin r) (a : Fin r → A) (haj : a j = 0) :
    (Matrix (Fin r) (Fin r) A)ˣ :=
  let raw (w : Fin r → A) : Matrix (Fin r) (Fin r) A :=
    Matrix.of fun x y => if x = y then 1 else if y = j then w x else 0
  have hmul (w₁ w₂ : Fin r → A) : raw w₁ * raw w₂ = raw (w₁ + w₂) := by
    apply Matrix.ext; intro x y
    simp only [Matrix.mul_apply, raw, Matrix.of_apply, Pi.add_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x]
      · simp
      · intro k _ hkx
        by_cases hxj : x = j
        · subst hxj; simp [hkx, hkx.symm]
        · simp [hkx, hkx.symm, hxj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hyj : y = j
      · subst hyj
        have hrew : ∑ k : Fin r, (if x = k then (1 : A) else if k = y then w₁ x else 0) *
            (if k = y then (1 : A) else if y = y then w₂ k else 0) =
            ∑ k : Fin r, (if k = x then w₂ x else if k = y then w₁ x else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkx : k = x
          · subst hkx; simp [hxy]
          · by_cases hky : k = y
            · subst hky; simp [hxy, hkx, Ne.symm hkx]
            · simp [hkx, hky, Ne.symm hkx]
        rw [if_neg hxy, if_pos rfl, hrew]
        have hx : x ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ x
        rw [← Finset.add_sum_erase _ _ hx]
        simp only [ite_true]
        have hrest : ∑ k ∈ Finset.univ.erase x, (if k = x then w₂ x else if k = y then w₁ x else 0) = w₁ x := by
          rw [Finset.sum_eq_single y]
          · simp [Ne.symm hxy]
          · intro k hk hky; have hkx : k ≠ x := (Finset.mem_erase.mp hk).1; simp [hkx, hky]
          · intro hy; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩) hy
        rw [hrest, add_comm]
      · rw [if_neg hxy, if_neg hyj]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hky : k = y
        · subst hky; simp [hxy, hyj]
        · simp [hky, hyj]
  have hzero : raw 0 = 1 := by
    apply Matrix.ext; intro x y
    simp only [raw, Matrix.of_apply, Pi.zero_apply, Matrix.one_apply]
    by_cases hxy : x = y <;> simp [hxy]
  ⟨raw a, raw (-a),
   by rw [hmul, add_neg_cancel, hzero],
   by rw [hmul, neg_add_cancel, hzero]⟩

lemma rowEquiv_addToCol {A : Type*} [CommRing A] {r : ℕ} (u : Fin r → A) (j : Fin r)
    (a : Fin r → A) (haj : a j = 0) :
    RowEquiv u (Function.update u j (u j + ∑ k : Fin r, a k * u k)) := by
  refine ⟨addToColMat j a haj, funext fun y => ?_⟩
  simp only [Matrix.vecMul, dotProduct, addToColMat, Matrix.of_apply]
  by_cases hyj : y = j
  · subst hyj
    rw [Function.update_self]
    have hrew : ∑ k : Fin r, u k * (if k = y then 1 else if y = y then a k else 0) =
        ∑ k : Fin r, ((if k = y then u y else 0) + a k * u k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hky : k = y
      · subst hky; simp [haj]
      · simp [hky, mul_comm]
    rw [hrew, Finset.sum_add_distrib]
    simp
  · rw [Function.update_of_ne hyj]
    rw [Finset.sum_eq_single y]
    · simp [hyj]
    · intro k _ hky; simp [hky, hyj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `SL_2` block matrix on distinct indices `i, j : Fin r`. -/
def sl2Block {A : Type*} [CommRing A] {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    (a b c d : A) (hdet : a * d - b * c = 1) : (Matrix (Fin r) (Fin r) A)ˣ :=
  let raw (a b c d : A) : Matrix (Fin r) (Fin r) A :=
    Matrix.of fun x y =>
      if x = i ∧ y = i then a
      else if x = i ∧ y = j then b
      else if x = j ∧ y = i then c
      else if x = j ∧ y = j then d
      else if x = y then 1 else 0
  have hmul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
      raw a₁ b₁ c₁ d₁ * raw a₂ b₂ c₂ d₂ =
      raw (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
    ext x y
    simp only [Matrix.mul_apply, raw, Matrix.of_apply]
    by_cases hxi : x = i
    · subst hxi
      have hterm (k : Fin r) :
          (if x = x ∧ k = x then a₁ else if x = x ∧ k = j then b₁
           else if x = j ∧ k = x then c₁ else if x = j ∧ k = j then d₁
           else if x = k then 1 else 0) *
          (if k = x ∧ y = x then a₂ else if k = x ∧ y = j then b₂
           else if k = j ∧ y = x then c₂ else if k = j ∧ y = j then d₂
           else if k = y then 1 else 0) =
          if k = x then a₁ * (if y = x then a₂ else if y = j then b₂ else 0)
          else if k = j then b₁ * (if y = x then c₂ else if y = j then d₂ else 0)
          else 0 := by
        by_cases hkx : k = x
        · rw [hkx]
          by_cases hyx : y = x
          · rw [hyx]; simp [hij]
          · by_cases hyj : y = j
            · rw [hyj]; simp [hij, hyx, Ne.symm hyx]
            · simp [hij, hyx, hyj, Ne.symm hyx]
        · by_cases hkj : k = j
          · rw [hkj]
            by_cases hyx : y = x
            · rw [hyx]; simp [hij, Ne.symm hij]
            · by_cases hyj : y = j
              · rw [hyj]; simp [hij, Ne.symm hij]
              · simp [hij, Ne.symm hij, hyx, hyj, Ne.symm hyj]
          · simp [hkx, hkj, Ne.symm hkx]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      have hx : x ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ x
      rw [← Finset.add_sum_erase _ _ hx]
      simp only [ite_true]
      have hrest : ∑ k ∈ Finset.univ.erase x,
          (if k = x then a₁ * (if y = x then a₂ else if y = j then b₂ else 0)
           else if k = j then b₁ * (if y = x then c₂ else if y = j then d₂ else 0) else 0) =
          b₁ * (if y = x then c₂ else if y = j then d₂ else 0) := by
        rw [Finset.sum_eq_single j]
        · simp [Ne.symm hij]
        · intro k hk hkj; have hkx := (Finset.mem_erase.mp hk).1; simp [hkx, hkj]
        · intro hj; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) hj
      rw [hrest]
      by_cases hyx : y = x
      · subst hyx; simp [hij]
      · by_cases hyj : y = j
        · subst hyj; simp [hij, hyx]
        · simp [hyx, hyj, Ne.symm hyx]
    · by_cases hxj : x = j
      · subst hxj
        have hterm (k : Fin r) :
            (if x = i ∧ k = i then a₁ else if x = i ∧ k = x then b₁
             else if x = x ∧ k = i then c₁ else if x = x ∧ k = x then d₁
             else if x = k then 1 else 0) *
            (if k = i ∧ y = i then a₂ else if k = i ∧ y = x then b₂
             else if k = x ∧ y = i then c₂ else if k = x ∧ y = x then d₂
             else if k = y then 1 else 0) =
            if k = i then c₁ * (if y = i then a₂ else if y = x then b₂ else 0)
            else if k = x then d₁ * (if y = i then c₂ else if y = x then d₂ else 0)
            else 0 := by
          by_cases hki : k = i
          · rw [hki]
            by_cases hyi : y = i
            · rw [hyi]; simp [hij, Ne.symm hij]
            · by_cases hyx : y = x
              · rw [hyx]; simp [hij, Ne.symm hij]
              · simp [hij, Ne.symm hij, hyi, hyx, Ne.symm hyi]
          · by_cases hkx : k = x
            · rw [hkx]
              by_cases hyi : y = i
              · rw [hyi]; simp [hij, Ne.symm hij]
              · by_cases hyx : y = x
                · rw [hyx]; simp [hij, Ne.symm hij]
                · simp [hij, Ne.symm hij, hyi, hyx, Ne.symm hyx]
            · simp [hki, hkx, Ne.symm hkx]
        rw [Finset.sum_congr rfl fun k _ => hterm k]
        have hi' : i ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i
        rw [← Finset.add_sum_erase _ _ hi']
        simp only [ite_true]
        have hrest : ∑ k ∈ Finset.univ.erase i,
            (if k = i then c₁ * (if y = i then a₂ else if y = x then b₂ else 0)
             else if k = x then d₁ * (if y = i then c₂ else if y = x then d₂ else 0) else 0) =
            d₁ * (if y = i then c₂ else if y = x then d₂ else 0) := by
          rw [Finset.sum_eq_single x]
          · simp [Ne.symm hij]
          · intro k hk hkx; have hki := (Finset.mem_erase.mp hk).1; simp [hki, hkx]
          · intro hx; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ x⟩) hx
        rw [hrest]
        by_cases hyi : y = i
        · subst hyi; simp [hij, Ne.symm hij]
        · by_cases hyx : y = x
          · subst hyx; simp [hij, Ne.symm hij]
          · simp [hyi, hyx, Ne.symm hyx]
      · rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst hxy; simp [hxi, hxj]
          · simp [hxi, hxj, hxy]
        · intro k _ hkx; simp [hxi, hxj, Ne.symm hkx]
        · intro hx; exact absurd (Finset.mem_univ x) hx
  have hone : raw 1 0 0 1 = 1 := by
    apply Matrix.ext; intro x y
    simp only [raw, Matrix.of_apply, Matrix.one_apply]
    by_cases hxi : x = i
    · subst hxi; by_cases hyx : y = x <;> [subst hyx; by_cases hyj : y = j] <;> simp_all [Ne.symm]
    · by_cases hxj : x = j
      · subst hxj; by_cases hyi : y = i <;> [subst hyi; by_cases hyx : y = x] <;> simp_all [Ne.symm]
      · simp [hxi, hxj]
  ⟨raw a b c d, raw d (-b) (-c) a,
    by
      rw [hmul]
      have h1 : a * d + b * (-c) = 1 := by linear_combination hdet
      have h2 : a * (-b) + b * a = 0 := by ring
      have h3 : c * d + d * (-c) = 0 := by ring
      have h4 : c * (-b) + d * a = 1 := by linear_combination hdet
      rw [h1, h2, h3, h4, hone],
    by
      rw [hmul]
      have h1 : d * a + (-b) * c = 1 := by linear_combination hdet
      have h2 : d * b + (-b) * d = 0 := by ring
      have h3 : (-c) * a + a * c = 0 := by ring
      have h4 : (-c) * b + a * d = 1 := by linear_combination hdet
      rw [h1, h2, h3, h4, hone]⟩

/-- If two entries `u i, u j` (`i ≠ j`) are coprime (`g₁ * u i + g₂ * u j = 1`), then `u` is
`GL_r(A)`-equivalent to `Pi.single i 1`. -/
lemma rowEquiv_single_of_coprime_pair {A : Type*} [CommRing A] {r : ℕ} (u : Fin r → A)
    (i j : Fin r) (hij : i ≠ j) (g₁ g₂ : A) (hcop : g₁ * u i + g₂ * u j = 1) :
    RowEquiv u (Pi.single i 1) := by
  have hdet : g₁ * u i - (-u j) * g₂ = 1 := by linear_combination hcop
  let M := sl2Block i j hij g₁ (-u j) g₂ (u i) hdet
  have hu' : (Matrix.vecMul u M.val) i = 1 := by
    change ∑ k : Fin r, u k * M.val k i = 1
    have hterm (k : Fin r) :
        u k * M.val k i = if k = i then u i * g₁ else if k = j then u j * g₂ else 0 := by
      simp only [M, sl2Block, Matrix.of_apply]
      by_cases hki : k = i
      · rw [hki]; simp
      · by_cases hkj : k = j
        · rw [hkj]; simp [hij.symm]
        · simp [hki, hkj]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    have hi : i ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i
    rw [← Finset.add_sum_erase _ _ hi]
    simp only [ite_true]
    have hrest : ∑ k ∈ Finset.univ.erase i, (if k = i then u i * g₁ else if k = j then u j * g₂ else 0) =
        u j * g₂ := by
      rw [Finset.sum_eq_single j]
      · simp [Ne.symm hij]
      · intro k hk hkj; have hki := (Finset.mem_erase.mp hk).1; simp [hki, hkj]
      · intro hj; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) hj
    rw [hrest]
    linear_combination hcop
  have hstep : RowEquiv u (Matrix.vecMul u M.val) := ⟨M, rfl⟩
  exact hstep.trans (rowEquiv_single_of_entry_one _ i hu')

/-- Over a field `k`, if `(f₀, f₁, ..., f_{r-1})` is unimodular in `k[X]` with `f₀ ≠ 0` and `r ≥ 3`,
there exist `a : Fin r → k[X]` supported away from `{0, 1}` such that
`f₁ + ∑ k, a k * f k` is coprime to `f₀`. -/
private lemma pid_coprime_linear_comb {k : Type*} [Field k] {r : ℕ} (hr : 3 ≤ r)
    (v : Fin r → Polynomial k) (hv : IsUnimodular v) (hf0 : v ⟨0, by omega⟩ ≠ 0) :
    ∃ a : Fin r → Polynomial k,
      a ⟨0, by omega⟩ = 0 ∧ a ⟨1, by omega⟩ = 0 ∧
      IsCoprime (v ⟨0, by omega⟩) (v ⟨1, by omega⟩ + ∑ j : Fin r, a j * v j) := by
  classical
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let S : Finset (Polynomial k) := (UniqueFactorizationMonoid.normalizedFactors (v i0)).toFinset
  have hS_prime : ∀ p ∈ S, Prime p := fun p hp =>
    UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hS_norm : ∀ p ∈ S, normalize p = p := fun p hp =>
    UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hS_dvd : ∀ p ∈ S, p ∣ v i0 := fun p hp =>
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)
  have hS_ndvd : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ p ∣ q := by
    intro p hp q hq hpq hdvd
    have hp_irr : Irreducible p := (hS_prime p hp).irreducible
    have hq_irr : Irreducible q := (hS_prime q hq).irreducible
    have hqp : q ∣ p := by
      obtain ⟨c, hc⟩ := hdvd
      rcases hq_irr.isUnit_or_isUnit hc with h1 | h2
      · exact absurd h1 hp_irr.not_isUnit
      · obtain ⟨u, rfl⟩ := h2
        exact ⟨u.inv, by rw [hc, mul_assoc, u.val_inv, mul_one]⟩
    have hne := normalize_eq_normalize_iff.mpr ⟨hdvd, hqp⟩
    rw [hS_norm p hp, hS_norm q hq] at hne
    exact hpq hne
  -- For each p ∈ S dividing v i1, pick an index j ≠ i0, i1 with ¬ p ∣ v j
  have hex_j : ∀ p ∈ S, p ∣ v i1 → ∃ j : Fin r, j ≠ i0 ∧ j ≠ i1 ∧ ¬ p ∣ v j := by
    intro p hp hp1
    obtain ⟨w, hw⟩ := hv
    by_contra hall
    push Not at hall
    have hall' : ∀ j : Fin r, p ∣ v j := by
      intro j
      by_cases hj0 : j = i0
      · exact hj0 ▸ hS_dvd p hp
      · by_cases hj1 : j = i1
        · exact hj1 ▸ hp1
        · exact hall j hj0 hj1
    have hdvd1 : p ∣ (1 : Polynomial k) := by
      rw [← hw]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hall' j) (w j)
    exact (hS_prime p hp).not_isUnit (isUnit_of_dvd_one hdvd1)
  let bad := S.filter fun p => p ∣ v i1
  let pick (p : Polynomial k) : Fin r :=
    if h : p ∈ bad then Classical.choose (hex_j p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
    else ⟨2, by omega⟩
  have hpick_spec (p : Polynomial k) (hp : p ∈ bad) :
      pick p ≠ i0 ∧ pick p ≠ i1 ∧ ¬ p ∣ v (pick p) := by
    simp only [pick, dif_pos hp]
    exact Classical.choose_spec (hex_j p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  let E (p : Polynomial k) : Polynomial k := ∏ q ∈ S.erase p, q
  have hE_ndvd (p : Polynomial k) (hp : p ∈ S) : ¬ p ∣ E p := by
    intro hdvd
    obtain ⟨q, hq, hpq⟩ := ((hS_prime p hp).dvd_finsetProd_iff id).mp hdvd
    exact hS_ndvd p hp q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1.symm hpq
  have hE_dvd (p q : Polynomial k) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) : p ∣ E q :=
    Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hpq, hp⟩)
  let a (j : Fin r) : Polynomial k := ∑ p ∈ bad.filter (fun p => pick p = j), E p
  have ha0 : a i0 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpb := (Finset.mem_filter.mp hp).1
    have hpe := (Finset.mem_filter.mp hp).2
    exact absurd hpe (hpick_spec p hpb).1
  have ha1 : a i1 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpb := (Finset.mem_filter.mp hp).1
    have hpe := (Finset.mem_filter.mp hp).2
    exact absurd hpe (hpick_spec p hpb).2.1
  refine ⟨a, ha0, ha1, ?_⟩
  let h : Polynomial k := v i1 + ∑ j : Fin r, a j * v j
  have hsum : ∑ j : Fin r, a j * v j = ∑ p ∈ bad, E p * v (pick p) := by
    simp only [a, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := bad) (t := Finset.univ) (g := pick)
      (fun _ _ => Finset.mem_univ _) (fun p => E p * v (pick p))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hh_ndvd : ∀ p ∈ S, ¬ p ∣ h := by
    intro p hp
    dsimp [h]
    rw [hsum]
    by_cases hp1 : p ∣ v i1
    · have hp_bad : p ∈ bad := Finset.mem_filter.mpr ⟨hp, hp1⟩
      rw [← Finset.add_sum_erase _ _ hp_bad]
      intro hdvd
      have hrest : p ∣ ∑ q ∈ bad.erase p, E q * v (pick q) := by
        apply Finset.dvd_sum
        intro q hq
        have hqp : p ≠ q := (Finset.mem_erase.mp hq).1.symm
        have hqS : q ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1
        exact dvd_mul_of_dvd_left (hE_dvd p q hp hqS hqp) _
      have hmid : p ∣ E p * v (pick p) := by
        have hsub : E p * v (pick p) = (v i1 + (E p * v (pick p) + ∑ q ∈ bad.erase p, E q * v (pick q))) -
            (v i1 + ∑ q ∈ bad.erase p, E q * v (pick q)) := by ring
        rw [hsub]
        exact dvd_sub hdvd (dvd_add hp1 hrest)
      rcases (hS_prime p hp).dvd_or_dvd hmid with h1 | h2
      · exact hE_ndvd p hp h1
      · exact (hpick_spec p hp_bad).2.2 h2
    · intro hdvd
      have hrest : p ∣ ∑ q ∈ bad, E q * v (pick q) := by
        apply Finset.dvd_sum
        intro q hq
        have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
        have hpq : p ≠ q := fun he => hp1 (he ▸ (Finset.mem_filter.mp hq).2)
        exact dvd_mul_of_dvd_left (hE_dvd p q hp hqS hpq) _
      have : p ∣ v i1 := by
        have hsub : v i1 = (v i1 + ∑ q ∈ bad, E q * v (pick q)) - ∑ q ∈ bad, E q * v (pick q) := by ring
        rw [hsub]
        exact dvd_sub hdvd hrest
      exact hp1 this
  -- Since no normalized prime factor of v i0 divides h, gcd (v i0) h is a unit, hence IsCoprime
  have hgcd_unit : IsUnit (EuclideanDomain.gcd (v i0) h) := by
    by_contra hnu
    have hgcd_ne : EuclideanDomain.gcd (v i0) h ≠ 0 := by
      intro h0
      exact hf0 ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hgcd_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_v0 : q ∣ v i0 := hq_dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hq_h : q ∣ h := hq_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨p, hp_mem, hqp⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf0 hq_irr hq_v0
    have hpS : p ∈ S := Multiset.mem_toFinset.mpr hp_mem
    have hp_h : p ∣ h := (hqp.dvd_iff_dvd_left.mp hq_h)
    exact hh_ndvd p hpS hp_h
  obtain ⟨u, hu⟩ := hgcd_unit
  refine ⟨EuclideanDomain.gcdA (v i0) h * u.inv, EuclideanDomain.gcdB (v i0) h * u.inv, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (v i0) h
  have hu' : v i0 * EuclideanDomain.gcdA (v i0) h + h * EuclideanDomain.gcdB (v i0) h = u.val :=
    hbez.symm.trans hu.symm
  have hmul1 : (EuclideanDomain.gcdA (v i0) h * v i0 + EuclideanDomain.gcdB (v i0) h * h) * u.inv = 1 := by
    have : EuclideanDomain.gcdA (v i0) h * v i0 + EuclideanDomain.gcdB (v i0) h * h = u.val := by
      linear_combination hu'
    rw [this, u.val_inv]
  change EuclideanDomain.gcdA (v i0) h * u.inv * v i0 + EuclideanDomain.gcdB (v i0) h * u.inv * h = 1
  linear_combination hmul1

/-- Nakayama lifting of coprimality modulo the maximal ideal for a monic polynomial over a local ring. -/
private lemma local_isCoprime_of_mod_maximal {B : Type} [CommRing B] [IsLocalRing B]
    {f h : Polynomial B} (hf : f.Monic)
    (hcop : IsCoprime
      (Polynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B)) f)
      (Polynomial.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B)) h)) :
    IsCoprime f h := by
  let m := IsLocalRing.maximalIdeal B
  let π : Polynomial B →+* Polynomial (B ⧸ m) := Polynomial.mapRingHom (Ideal.Quotient.mk m)
  suffices htop : Ideal.span ({f, h} : Set (Polynomial B)) = ⊤ by
    have h1 : (1 : Polynomial B) ∈ Ideal.span ({f, h} : Set (Polynomial B)) := by rw [htop]; trivial
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨a, b, hab⟩ := h1
    exact ⟨a, b, hab⟩
  by_contra hne
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hfM : f ∈ M := hle (Ideal.subset_span (by simp))
  have hhM : h ∈ M := hle (Ideal.subset_span (by simp))
  let F := Polynomial B ⧸ M
  letI : Field F := Ideal.Quotient.field M
  let q : Polynomial B →+* F := Ideal.Quotient.mk M
  have hsmul_F (b : B) (y : F) : b • y = q (Polynomial.C b) * y := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk M (b • g) = Ideal.Quotient.mk M (Polynomial.C b) * Ideal.Quotient.mk M g
    rw [Polynomial.smul_eq_C_mul, map_mul]
  have hF_fg : (⊤ : Submodule B F).FG := by
    rw [Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨f.natDegree, fun i => q (Polynomial.X ^ i.val), ?_⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmod : q g = q (g %ₘ f) := by
      have hdiv := Polynomial.modByMonic_add_div g f
      have h0 : q (f * (g /ₘ f)) = 0 := by
        rw [map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr hfM, zero_mul]
      have := congrArg q hdiv
      rw [map_add, h0, add_zero] at this
      exact this.symm
    rw [hmod]
    by_cases hr0 : g %ₘ f = 0
    · rw [hr0, map_zero]; exact Submodule.zero_mem _
    · have hdeg : (g %ₘ f).natDegree < f.natDegree := Polynomial.natDegree_modByMonic_lt g hf (by
        intro h1
        have : f = 1 := h1
        rw [this] at hfM
        exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M hfM isUnit_one))
      have hpoly : g %ₘ f = ∑ k ∈ Finset.range f.natDegree,
          Polynomial.C ((g %ₘ f).coeff k) * Polynomial.X ^ k :=
        Polynomial.as_sum_range_C_mul_X_pow' (g %ₘ f) hdeg
      rw [hpoly, map_sum, ← Fin.sum_univ_eq_sum_range]
      apply Submodule.sum_mem
      intro i _
      have hterm : q (Polynomial.C ((g %ₘ f).coeff i.val) * Polynomial.X ^ i.val) =
          ((g %ₘ f).coeff i.val) • q (Polynomial.X ^ i.val) := by
        rw [map_mul, hsmul_F]
      rw [hterm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hm_zero : ∀ a ∈ m, q (Polynomial.C a) = 0 := by
    intro a ha
    by_contra hne0
    have hsmul : (⊤ : Submodule B F) ≤ m • (⊤ : Submodule B F) := by
      intro y _
      have hinv : q (Polynomial.C a) * (q (Polynomial.C a))⁻¹ = 1 := mul_inv_cancel₀ hne0
      have hy : y = a • ((q (Polynomial.C a))⁻¹ * y) := by
        rw [hsmul_F, ← mul_assoc, hinv, one_mul]
      rw [hy]
      exact Submodule.smul_mem_smul ha (Submodule.mem_top : ((q (Polynomial.C a))⁻¹ * y) ∈ ⊤)
    have hjac : m ≤ Ideal.jacobson (⊥ : Ideal B) := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hbot : (⊤ : Submodule B F) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m ⊤ hF_fg hsmul hjac
    have h1 : (1 : F) ∈ (⊥ : Submodule B F) := hbot ▸ trivial
    simp at h1
  -- Lift Bezout relation u₁ * π f + u₂ * π h = 1 from (B ⧸ m)[X] to B[X]
  obtain ⟨u₁, u₂, hu⟩ := hcop
  obtain ⟨U₁, hU₁⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective u₁
  obtain ⟨U₂, hU₂⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective u₂
  let r : Polynomial B := U₁ * f + U₂ * h - 1
  have hr_zero : π r = 0 := by
    change Polynomial.map (Ideal.Quotient.mk m) (U₁ * f + U₂ * h - 1) = 0
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, hU₁, hU₂, hu, sub_self]
  have hqr : q r = 0 := by
    rw [Polynomial.as_sum_support_C_mul_X_pow r, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    have hck : r.coeff k ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := congrArg (fun p : Polynomial (B ⧸ m) => p.coeff k) hr_zero
      simpa [π] using this
    rw [map_mul, hm_zero _ hck, zero_mul]
  have hq1 : q (1 : Polynomial B) = 0 := by
    have hfh : q (U₁ * f + U₂ * h) = 0 := by
      rw [map_add, map_mul, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr hfM,
        (Ideal.Quotient.eq_zero_iff_mem).mpr hhM, mul_zero, mul_zero, add_zero]
    have : q (U₁ * f + U₂ * h) - q 1 = 0 := by simpa [r, map_sub] using hqr
    rw [hfh, zero_sub, neg_eq_zero] at this
    exact this
  rw [map_one] at hq1
  exact one_ne_zero hq1

/-- **Horrocks–Suslin Local Monic Theorem**: Over a local ring `B`, every unimodular row
over `B[X]` whose first entry is monic is `GL_r(B[X])`-equivalent to `(1, 0, ..., 0)`. -/
theorem local_monic_unimodular {B : Type} [CommRing B] [IsLocalRing B] {r : ℕ} (hr : 0 < r)
    (v : Fin r → Polynomial B) (hv : IsUnimodular v) (hmon : (v ⟨0, hr⟩).Monic) :
    RowEquiv v (Pi.single ⟨0, hr⟩ 1) := by
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨w, hw⟩ := hv
    have hw0 : v 0 * w 0 = 1 := by rw [mul_comm]; simpa using hw
    have hu : IsUnit (v 0) := isUnit_iff_exists_inv.mpr ⟨w 0, hw0⟩
    obtain ⟨c, hc⟩ := hu
    have hsc := rowEquiv_scale v 0 c⁻¹
    have heq : Function.update v 0 (v 0 * (c⁻¹ : (Polynomial B)ˣ).val) = Pi.single 0 1 := by
      funext k
      fin_cases k
      simp [← hc]
    rwa [heq] at hsc
  · by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨w, hw⟩ := hv
      have hw01 : w 0 * v 0 + w 1 * v 1 = 1 := by
        simpa [Fin.sum_univ_two] using hw
      exact rowEquiv_single_of_coprime_pair v 0 1 (by decide) (w 0) (w 1) hw01
    · have hr3 : 3 ≤ r := by omega
      let i0 : Fin r := ⟨0, hr⟩
      let i1 : Fin r := ⟨1, by omega⟩
      by_cases hdeg0 : (v i0).natDegree = 0
      · have hv0 : v i0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg0
        exact rowEquiv_single_of_entry_one v i0 hv0
      · let m := IsLocalRing.maximalIdeal B
        let k := B ⧸ m
        letI : Field k := Ideal.Quotient.field m
        let π : Polynomial B →+* Polynomial k := Polynomial.mapRingHom (Ideal.Quotient.mk m)
        let vbar : Fin r → Polynomial k := fun j => π (v j)
        have hvbar : IsUnimodular vbar := by
          obtain ⟨w, hw⟩ := hv
          refine ⟨fun j => π (w j), ?_⟩
          have := congrArg π hw
          simpa [vbar, map_sum, map_mul] using this
        have hfbar_mon : (vbar i0).Monic := hmon.map (Ideal.Quotient.mk m)
        have hfbar_ne : vbar ⟨0, by omega⟩ ≠ 0 := hfbar_mon.ne_zero
        obtain ⟨abar, ha0, ha1, hcopbar⟩ := pid_coprime_linear_comb hr3 vbar hvbar hfbar_ne
        -- Lift abar j to A j : Polynomial B with A i0 = 0, A i1 = 0
        choose Araw hAraw using fun j : Fin r =>
          Polynomial.map_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective (abar j)
        let A (j : Fin r) : Polynomial B := if j = i0 ∨ j = i1 then 0 else Araw j
        have hA_map (j : Fin r) : π (A j) = abar j := by
          dsimp [A]
          split_ifs with hj
          · rcases hj with rfl | rfl
            · rw [map_zero]; exact ha0.symm
            · rw [map_zero]; exact ha1.symm
          · exact hAraw j
        have hA1 : A i1 = 0 := by simp [A]
        let h : Polynomial B := v i1 + ∑ j : Fin r, A j * v j
        have hh_map : π h = π (v i1) + ∑ j : Fin r, abar j * π (v j) := by
          simp only [h, map_add, map_sum, map_mul, hA_map]
        have hcop : IsCoprime (v i0) h := by
          apply local_isCoprime_of_mod_maximal hmon
          change IsCoprime (π (v i0)) (π h)
          rw [hh_map]
          exact hcopbar
        obtain ⟨g₁, g₂, hg⟩ := hcop
        have hstep1 : RowEquiv v (Function.update v i1 h) := rowEquiv_addToCol v i1 A hA1
        have hstep2 : RowEquiv (Function.update v i1 h) (Pi.single i0 1) := by
          apply rowEquiv_single_of_coprime_pair _ i0 i1 (by simp [i0, i1, Fin.ext_iff]) g₁ g₂
          have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          simp [Function.update_of_ne hi01, Function.update_self, hg]
        exact hstep1.trans hstep2

/-! ### Part 3: Vaserstein Patching and Nagata Change of Variables -/

/-- The shift ring hom `τ s : R[X] →+* R[X][Y]` sending `X ↦ X + s * Y`. -/
noncomputable def shiftHom {R : Type*} [CommRing R] (s : R) :
    Polynomial R →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
    (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C s) * Polynomial.X)

lemma shiftHom_C {R : Type*} [CommRing R] (s r : R) :
    shiftHom s (Polynomial.C r) = Polynomial.C (Polynomial.C r) := by
  simp [shiftHom]

lemma shiftHom_X {R : Type*} [CommRing R] (s : R) :
    shiftHom s Polynomial.X = Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C s) * Polynomial.X := by
  simp [shiftHom]

lemma shiftHom_zero {R : Type*} [CommRing R] (p : Polynomial R) :
    shiftHom (0 : R) p = Polynomial.C p := by
  have h1 : shiftHom (0 : R) = Polynomial.C := by
    apply Polynomial.ringHom_ext
    · intro a; simp [shiftHom]
    · simp [shiftHom]
  exact RingHom.congr_fun h1 p

/-- Scaling `Y ↦ r * Y` in `R[X][Y]`. -/
noncomputable def scaleYHom {R : Type*} [CommRing R] (r : R) :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (Polynomial.C r) * Polynomial.X)

lemma scaleYHom_comp_shiftHom {R : Type*} [CommRing R] (r s : R) (p : Polynomial R) :
    scaleYHom r (shiftHom s p) = shiftHom (r * s) p := by
  have h1 : (scaleYHom r).comp (shiftHom s) = shiftHom (r * s) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [scaleYHom, shiftHom]
    · simp [scaleYHom, shiftHom]; ring
  exact RingHom.congr_fun h1 p

lemma scaleYHom_C {R : Type*} [CommRing R] (r : R) (p : Polynomial R) :
    scaleYHom r (Polynomial.C p) = Polynomial.C p := by
  simp [scaleYHom]

/-- Shifting `X ↦ X + s₂ * Y` while fixing `Y` in `R[X][Y]`. -/
noncomputable def shiftXHom {R : Type*} [CommRing R] (s : R) :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom (shiftHom s) Polynomial.X

lemma shiftXHom_comp_shiftHom {R : Type*} [CommRing R] (s₁ s₂ : R) (p : Polynomial R) :
    shiftXHom s₂ (shiftHom s₁ p) = shiftHom (s₁ + s₂) p := by
  have h1 : (shiftXHom s₂).comp (shiftHom s₁) = shiftHom (s₁ + s₂) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [shiftXHom, shiftHom]
    · simp [shiftXHom, shiftHom]; ring
  exact RingHom.congr_fun h1 p

lemma shiftXHom_C {R : Type*} [CommRing R] (s : R) (p : Polynomial R) :
    shiftXHom s (Polynomial.C p) = shiftHom s p := by
  simp [shiftXHom]

/-- Evaluating `X = 0, Y = X` via `R[X][Y] →+* R[X]`. -/
noncomputable def evalZeroXHom (R : Type*) [CommRing R] :
    Polynomial (Polynomial R) →+* Polynomial R :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.evalRingHom (0 : R))) Polynomial.X

lemma evalZeroXHom_shiftHom_one {R : Type*} [CommRing R] (p : Polynomial R) :
    evalZeroXHom R (shiftHom (1 : R) p) = p := by
  have h1 : (evalZeroXHom R).comp (shiftHom (1 : R)) = RingHom.id (Polynomial R) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [evalZeroXHom, shiftHom]
    · simp [evalZeroXHom, shiftHom]
  exact RingHom.congr_fun h1 p

lemma evalZeroXHom_C {R : Type*} [CommRing R] (p : Polynomial R) :
    evalZeroXHom R (Polynomial.C p) = Polynomial.C (p.eval 0) := by
  simp [evalZeroXHom]

/-- Vaserstein's patching ideal for a row `v : Fin r → R[X]`. -/
def vasersteinIdeal {R : Type*} [CommRing R] {r : ℕ} (v : Fin r → Polynomial R) : Ideal R where
  carrier := {s : R | RowEquiv (fun i => shiftHom s (v i)) (fun i => Polynomial.C (v i))}
  zero_mem' := by
    change RowEquiv (fun i => shiftHom 0 (v i)) (fun i => Polynomial.C (v i))
    have : (fun i => shiftHom (0 : R) (v i)) = (fun i => Polynomial.C (v i)) :=
      funext fun i => shiftHom_zero (v i)
    rw [this]
    exact RowEquiv.refl _
  add_mem' := by
    intro s₁ s₂ hs₁ hs₂
    have h1 := RowEquiv.map (shiftXHom s₂) hs₁
    have heq1 : (shiftXHom s₂ ∘ fun i => shiftHom s₁ (v i)) = (fun i => shiftHom (s₁ + s₂) (v i)) :=
      funext fun i => shiftXHom_comp_shiftHom s₁ s₂ (v i)
    have heq2 : (shiftXHom s₂ ∘ fun i => Polynomial.C (v i)) = (fun i => shiftHom s₂ (v i)) :=
      funext fun i => shiftXHom_C s₂ (v i)
    rw [heq1, heq2] at h1
    exact h1.trans hs₂
  smul_mem' := by
    intro a s hs
    have h1 := RowEquiv.map (scaleYHom a) hs
    have heq1 : (scaleYHom a ∘ fun i => shiftHom s (v i)) = (fun i => shiftHom (a * s) (v i)) :=
      funext fun i => scaleYHom_comp_shiftHom a s (v i)
    have heq2 : (scaleYHom a ∘ fun i => Polynomial.C (v i)) = (fun i => Polynomial.C (v i)) :=
      funext fun i => scaleYHom_C a (v i)
    rw [heq1, heq2] at h1
    exact h1

/-- Clearing denominators of a finite family of elements in `Localization.AtPrime m`. -/
private lemma exists_common_denom {R : Type} [CommRing R] (m : Ideal R) [m.IsPrime]
    {ι : Type*} (s : Finset ι) (f : ι → Localization.AtPrime m) :
    ∃ t : m.primeCompl, ∀ i ∈ s, ∃ r : R,
      algebraMap R (Localization.AtPrime m) r = algebraMap R (Localization.AtPrime m) t.1 * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t₁, ht₁⟩ := ih
    obtain ⟨⟨r₀, t₀⟩, hfrac⟩ := IsLocalization.surj m.primeCompl (f a)
    refine ⟨t₁ * t₀, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · refine ⟨t₁.1 * r₀, ?_⟩
      simp only [Submonoid.coe_mul, map_mul]
      have hfrac' : f i * algebraMap R (Localization.AtPrime m) t₀.1 =
          algebraMap R (Localization.AtPrime m) r₀ := hfrac
      calc algebraMap R (Localization.AtPrime m) t₁.1 * algebraMap R (Localization.AtPrime m) r₀
          = algebraMap R (Localization.AtPrime m) t₁.1 * (f i * algebraMap R (Localization.AtPrime m) t₀.1) := by rw [hfrac']
        _ = (algebraMap R (Localization.AtPrime m) t₁.1 * algebraMap R (Localization.AtPrime m) t₀.1) * f i := by ring
    · obtain ⟨ri, hri⟩ := ht₁ i his
      refine ⟨t₀.1 * ri, ?_⟩
      simp only [Submonoid.coe_mul, map_mul]
      calc algebraMap R (Localization.AtPrime m) t₀.1 * algebraMap R (Localization.AtPrime m) ri
          = algebraMap R (Localization.AtPrime m) t₀.1 * (algebraMap R (Localization.AtPrime m) t₁.1 * f i) := by rw [hri]
        _ = (algebraMap R (Localization.AtPrime m) t₁.1 * algebraMap R (Localization.AtPrime m) t₀.1) * f i := by ring

/-- Lifting a polynomial `P ∈ B[X][Y]` with `P(X, 0) = a` (already in `R[X]`) along `Y ↦ t * Y`
when `t` clears all denominators of the coefficients of `P`. -/
private lemma lift_poly_poly_scaleY {R : Type} [CommRing R] (m : Ideal R) [m.IsPrime]
    (P : Polynomial (Polynomial (Localization.AtPrime m)))
    (a : Polynomial R) (h0 : P.eval 0 = Polynomial.map (algebraMap R (Localization.AtPrime m)) a)
    (t : m.primeCompl)
    (ht : ∀ j ∈ P.support, ∀ k ∈ (P.coeff j).support, ∃ r : R,
      algebraMap R (Localization.AtPrime m) r =
        algebraMap R (Localization.AtPrime m) t.1 * (P.coeff j).coeff k) :
    ∃ Q : Polynomial (Polynomial R),
      Polynomial.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime m))) Q =
        scaleYHom (algebraMap R (Localization.AtPrime m) t.1) P := by
  classical
  let φ : R →+* Localization.AtPrime m := algebraMap R (Localization.AtPrime m)
  let φX : Polynomial R →+* Polynomial (Localization.AtPrime m) := Polynomial.mapRingHom φ
  let φXY : Polynomial (Polynomial R) →+* Polynomial (Polynomial (Localization.AtPrime m)) :=
    Polynomial.mapRingHom φX
  -- For each j ∈ P.support with j ≥ 1, lift t • (P.coeff j) to a polynomial in R[X]
  have hlift_coeff (j : ℕ) (hj : j ∈ P.support) :
      ∃ q : Polynomial R, φX q = Polynomial.C (φ t.1) * P.coeff j := by
    choose c hc using fun k (hk : k ∈ (P.coeff j).support) => ht j hj k hk
    let q : Polynomial R :=
      ∑ k ∈ (P.coeff j).support, Polynomial.C (if hk : k ∈ (P.coeff j).support then c k hk else 0) * Polynomial.X ^ k
    refine ⟨q, ?_⟩
    simp only [q, map_sum, map_mul, map_pow, φX, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.map_X]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow (P.coeff j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dif_pos hk]
    have hck : φ (c k hk) = φ t.1 * (P.coeff j).coeff k := hc k hk
    rw [hck, map_mul, mul_assoc]
  choose qj hqj using hlift_coeff
  let Q : Polynomial (Polynomial R) :=
    Polynomial.C a + ∑ j ∈ P.support.erase 0,
      Polynomial.C (Polynomial.C (t.1 ^ (j - 1)) * (if hj : j ∈ P.support then qj j hj else 0)) *
        Polynomial.X ^ j
  refine ⟨Q, ?_⟩
  change φXY Q = scaleYHom (φ t.1) P
  simp only [Q, φXY, map_add, map_sum, map_mul, map_pow, Polynomial.coe_mapRingHom,
    Polynomial.map_C, Polynomial.map_X]
  have hP_eval : P.coeff 0 = φX a := by
    rw [Polynomial.coeff_zero_eq_eval_zero, h0]; rfl
  have hP_sum : P = Polynomial.C (P.coeff 0) + ∑ j ∈ P.support.erase 0,
      Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    by_cases h0s : (0 : ℕ) ∈ P.support
    · rw [← Finset.add_sum_erase _ _ h0s]
      simp
    · rw [Finset.erase_eq_of_notMem h0s, Polynomial.notMem_support_iff.mp h0s, map_zero, zero_add]
  conv_rhs => rw [hP_sum, map_add, map_sum, scaleYHom_C, hP_eval]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjS : j ∈ P.support := (Finset.mem_erase.mp hj).2
  have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
  rw [dif_pos hjS]
  have hscale : scaleYHom (φ t.1) (Polynomial.C (P.coeff j) * Polynomial.X ^ j) =
      Polynomial.C (P.coeff j * Polynomial.C (φ t.1 ^ j)) * Polynomial.X ^ j := by
    rw [map_mul, map_pow, scaleYHom_C]
    have hX : scaleYHom (φ t.1) Polynomial.X = Polynomial.C (Polynomial.C (φ t.1)) * Polynomial.X := by
      simp [scaleYHom]
    rw [hX, mul_pow, ← map_pow, ← map_pow, ← mul_assoc, ← map_mul]
  rw [hscale]
  congr 1
  rw [map_mul, hqj j hjS]
  simp only [φX, Polynomial.coe_mapRingHom, Polynomial.map_C, map_pow]
  rw [map_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
  ring

/-- **Quillen–Suslin / Vaserstein Monic Patching Theorem**: Over an integral domain `R`,
any unimodular row `v : Fin r → R[X]` with `v 0` monic is `GL_r(R[X])`-equivalent to `C (v(0))`. -/
theorem vaserstein_monic_patching {R : Type} [CommRing R] [IsDomain R] {r : ℕ} (hr : 0 < r)
    (v : Fin r → Polynomial R) (hv : IsUnimodular v) (hmon : (v ⟨0, hr⟩).Monic) :
    RowEquiv v (fun i => Polynomial.C ((v i).eval 0)) := by
  classical
  have htop : vasersteinIdeal v = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
    let B := Localization.AtPrime m
    let φ : R →+* B := algebraMap R B
    let φX : Polynomial R →+* Polynomial B := Polynomial.mapRingHom φ
    let φXY : Polynomial (Polynomial R) →+* Polynomial (Polynomial B) := Polynomial.mapRingHom φX
    have hφ_inj : Function.Injective φ :=
      IsLocalization.injective B (Ideal.primeCompl_le_nonZeroDivisors m)
    have hφX_inj : Function.Injective φX := Polynomial.map_injective φ hφ_inj
    have hφXY_inj : Function.Injective φXY := Polynomial.map_injective φX hφX_inj
    let vB : Fin r → Polynomial B := fun i => φX (v i)
    have hvB : IsUnimodular vB := by
      obtain ⟨w, hw⟩ := hv
      refine ⟨fun i => φX (w i), ?_⟩
      have := congrArg φX hw
      simpa [vB, map_sum, map_mul] using this
    have hmonB : (vB ⟨0, hr⟩).Monic := hmon.map φ
    obtain ⟨G, hG⟩ := local_monic_unimodular hr vB hvB hmonB
    -- Build H(X, Y) = G(X + Y) * G(X)⁻¹ and Hinv(X, Y) = G(X) * G(X + Y)⁻¹ in M_r(B[X][Y])
    let τ1B : Polynomial B →+* Polynomial (Polynomial B) := shiftHom (1 : B)
    let Cmat : Matrix (Fin r) (Fin r) (Polynomial B) →+* Matrix (Fin r) (Fin r) (Polynomial (Polynomial B)) :=
      (Polynomial.C : Polynomial B →+* Polynomial (Polynomial B)).mapMatrix
    let Tmat : Matrix (Fin r) (Fin r) (Polynomial B) →+* Matrix (Fin r) (Fin r) (Polynomial (Polynomial B)) :=
      τ1B.mapMatrix
    let H : Matrix (Fin r) (Fin r) (Polynomial (Polynomial B)) := Tmat G.val * Cmat G.inv
    let Hinv : Matrix (Fin r) (Fin r) (Polynomial (Polynomial B)) := Cmat G.val * Tmat G.inv
    have hHHinv : H * Hinv = 1 := by
      calc Tmat G.val * Cmat G.inv * (Cmat G.val * Tmat G.inv)
          = Tmat G.val * ((Cmat G.inv * Cmat G.val) * Tmat G.inv) := by simp [Matrix.mul_assoc]
        _ = Tmat G.val * Tmat G.inv := by rw [← map_mul, G.inv_val, map_one, Matrix.one_mul]
        _ = 1 := by rw [← map_mul, G.val_inv, map_one]
    have hHinvH : Hinv * H = 1 := by
      calc Cmat G.val * Tmat G.inv * (Tmat G.val * Cmat G.inv)
          = Cmat G.val * ((Tmat G.inv * Tmat G.val) * Cmat G.inv) := by simp [Matrix.mul_assoc]
        _ = Cmat G.val * Cmat G.inv := by rw [← map_mul, G.inv_val, map_one, Matrix.one_mul]
        _ = 1 := by rw [← map_mul, G.val_inv, map_one]
    have hHv : Matrix.vecMul (fun i => τ1B (vB i)) H = fun i => Polynomial.C (vB i) := by
      dsimp [H]
      rw [← Matrix.vecMul_vecMul]
      have h1 : Matrix.vecMul (fun i => τ1B (vB i)) (Tmat G.val) =
          fun i => τ1B ((Pi.single ⟨0, hr⟩ (1 : Polynomial B) : Fin r → Polynomial B) i) := by
        funext j
        change ∑ i : Fin r, τ1B (vB i) * τ1B (G.val i j) =
          τ1B ((Pi.single ⟨0, hr⟩ (1 : Polynomial B) : Fin r → Polynomial B) j)
        rw [← hG]
        simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
      rw [h1]
      have h2 : (fun i => τ1B ((Pi.single ⟨0, hr⟩ (1 : Polynomial B) : Fin r → Polynomial B) i)) =
          fun i => Polynomial.C ((Pi.single ⟨0, hr⟩ (1 : Polynomial B) : Fin r → Polynomial B) i) := by
        funext i
        by_cases hi : i = ⟨0, hr⟩ <;> simp [hi]
      rw [h2]
      funext j
      change ∑ i : Fin r, Polynomial.C ((Pi.single ⟨0, hr⟩ (1 : Polynomial B) : Fin r → Polynomial B) i) *
          Polynomial.C (G.inv i j) = Polynomial.C (vB j)
      have hGinv : Matrix.vecMul (Pi.single ⟨0, hr⟩ (1 : Polynomial B)) G.inv = vB := by
        rw [← hG, Matrix.vecMul_vecMul, G.val_inv, Matrix.vecMul_one]
      rw [← hGinv]
      simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
    have hev0_τ1 (p : Polynomial B) : (τ1B p).eval 0 = p := by
      have h1 : (Polynomial.evalRingHom (0 : Polynomial B)).comp τ1B = RingHom.id (Polynomial B) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [τ1B, shiftHom]
        · simp [τ1B, shiftHom]
      exact RingHom.congr_fun h1 p
    let ev0Mat := (Polynomial.evalRingHom (0 : Polynomial B)).mapMatrix (m := Fin r)
    have hH0 (i j : Fin r) : (H i j).eval 0 = (1 : Matrix (Fin r) (Fin r) (Polynomial B)) i j := by
      have hmat : ev0Mat H = 1 := by
        dsimp [H, ev0Mat]
        rw [map_mul]
        have hA : (Polynomial.evalRingHom (0 : Polynomial B)).mapMatrix (Tmat G.val) = G.val :=
          Matrix.ext fun a b => hev0_τ1 (G.val a b)
        have hB : (Polynomial.evalRingHom (0 : Polynomial B)).mapMatrix (Cmat ↑G⁻¹) = ↑G⁻¹ :=
          Matrix.ext fun a b => by simp [Cmat]
        rw [hA, hB, Units.mul_inv]
      exact congrArg (fun M : Matrix (Fin r) (Fin r) (Polynomial B) => M i j) hmat
    have hHinv0 (i j : Fin r) : (Hinv i j).eval 0 = (1 : Matrix (Fin r) (Fin r) (Polynomial B)) i j := by
      have hmat : ev0Mat Hinv = 1 := by
        dsimp [Hinv, ev0Mat]
        rw [map_mul]
        have hA : (Polynomial.evalRingHom (0 : Polynomial B)).mapMatrix (Cmat G.val) = G.val :=
          Matrix.ext fun a b => by simp [Cmat]
        have hB : (Polynomial.evalRingHom (0 : Polynomial B)).mapMatrix (Tmat ↑G⁻¹) = ↑G⁻¹ :=
          Matrix.ext fun a b => hev0_τ1 ((↑G⁻¹ : Matrix (Fin r) (Fin r) (Polynomial B)) a b)
        rw [hA, hB, Units.mul_inv]
      exact congrArg (fun M : Matrix (Fin r) (Fin r) (Polynomial B) => M i j) hmat
    let idxMat (M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial B))) :
        Finset (Fin r × Fin r × ℕ × ℕ) :=
      (Finset.univ : Finset (Fin r × Fin r)).biUnion fun ij =>
        (M ij.1 ij.2).support.biUnion fun d1 =>
          ((M ij.1 ij.2).coeff d1).support.image fun d2 => (ij.1, ij.2, d1, d2)
    let allIdx : Finset (Bool × Fin r × Fin r × ℕ × ℕ) :=
      (idxMat H).image (fun x => (false, x)) ∪ (idxMat Hinv).image (fun x => (true, x))
    let coeffOf (x : Bool × Fin r × Fin r × ℕ × ℕ) : B :=
      if x.1 then ((Hinv x.2.1 x.2.2.1).coeff x.2.2.2.1).coeff x.2.2.2.2
      else ((H x.2.1 x.2.2.1).coeff x.2.2.2.1).coeff x.2.2.2.2
    obtain ⟨t, ht⟩ := exists_common_denom m allIdx coeffOf
    have hlift_H (i j : Fin r) : ∃ Q : Polynomial (Polynomial R),
        φXY Q = scaleYHom (φ t.1) (H i j) := by
      apply lift_poly_poly_scaleY m (H i j) ((1 : Matrix (Fin r) (Fin r) (Polynomial R)) i j)
      · rw [hH0 i j]
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply]
        · simp [Matrix.one_apply, hij]
      · intro d1 hd1 d2 hd2
        have hmem : (false, i, j, d1, d2) ∈ allIdx := by
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j, d1, d2), ?_, rfl⟩)
          refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨d1, hd1, ?_⟩
          exact Finset.mem_image.mpr ⟨d2, hd2, rfl⟩
        simpa [coeffOf] using ht _ hmem
    have hlift_Hinv (i j : Fin r) : ∃ Q : Polynomial (Polynomial R),
        φXY Q = scaleYHom (φ t.1) (Hinv i j) := by
      apply lift_poly_poly_scaleY m (Hinv i j) ((1 : Matrix (Fin r) (Fin r) (Polynomial R)) i j)
      · rw [hHinv0 i j]
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply]
        · simp [Matrix.one_apply, hij]
      · intro d1 hd1 d2 hd2
        have hmem : (true, i, j, d1, d2) ∈ allIdx := by
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j, d1, d2), ?_, rfl⟩)
          refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨d1, hd1, ?_⟩
          exact Finset.mem_image.mpr ⟨d2, hd2, rfl⟩
        simpa [coeffOf] using ht _ hmem
    choose Mraw hM using hlift_H
    choose Nraw hN using hlift_Hinv
    let M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial R)) := Matrix.of Mraw
    let N : Matrix (Fin r) (Fin r) (Polynomial (Polynomial R)) := Matrix.of Nraw
    have hM_mat : φXY.mapMatrix M = (scaleYHom (φ t.1)).mapMatrix H :=
      Matrix.ext fun i j => hM i j
    have hN_mat : φXY.mapMatrix N = (scaleYHom (φ t.1)).mapMatrix Hinv :=
      Matrix.ext fun i j => hN i j
    have hMN : M * N = 1 :=
      Matrix.ext fun i j => hφXY_inj <| by
        have : φXY.mapMatrix (M * N) = φXY.mapMatrix 1 := by
          rw [map_mul, map_one, hM_mat, hN_mat, ← map_mul, hHHinv, map_one]
        exact congrArg (fun A => A i j) this
    have hNM : N * M = 1 :=
      Matrix.ext fun i j => hφXY_inj <| by
        have : φXY.mapMatrix (N * M) = φXY.mapMatrix 1 := by
          rw [map_mul, map_one, hM_mat, hN_mat, ← map_mul, hHinvH, map_one]
        exact congrArg (fun A => A i j) this
    have hMv : Matrix.vecMul (fun i => shiftHom t.1 (v i)) M = fun i => Polynomial.C (v i) := by
      funext j
      apply hφXY_inj
      have hcomm (p : Polynomial R) : φXY (shiftHom t.1 p) = scaleYHom (φ t.1) (τ1B (φX p)) := by
        have h1 : φXY.comp (shiftHom t.1) = ((scaleYHom (φ t.1)).comp τ1B).comp φX := by
          apply Polynomial.ringHom_ext
          · intro a; simp [φXY, φX, shiftHom, scaleYHom, τ1B]
          · simp [φXY, φX, shiftHom, scaleYHom, τ1B]
        exact RingHom.congr_fun h1 p
      have hcommC (p : Polynomial R) : φXY (Polynomial.C p) = scaleYHom (φ t.1) (Polynomial.C (φX p)) := by
        simp [φXY, φX, scaleYHom]
      have hLHS : φXY ((Matrix.vecMul (fun i => shiftHom t.1 (v i)) M) j) =
          scaleYHom (φ t.1) ((Matrix.vecMul (fun i => τ1B (vB i)) H) j) := by
        simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, hcomm, vB]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show φXY (M i j) = scaleYHom (φ t.1) (H i j) from hM i j]
      rw [hLHS, hHv, hcommC]
    have ht_mem : t.1 ∈ vasersteinIdeal v := ⟨⟨M, N, hMN, hNM⟩, hMv⟩
    exact t.2 (hle ht_mem)
  have h1 : (1 : R) ∈ vasersteinIdeal v := by rw [htop]; trivial
  have h2 := RowEquiv.map (evalZeroXHom R) h1
  have heq1 : (evalZeroXHom R ∘ fun i => shiftHom (1 : R) (v i)) = v :=
    funext fun i => evalZeroXHom_shiftHom_one (v i)
  have heq2 : (evalZeroXHom R ∘ fun i => Polynomial.C (v i)) = fun i => Polynomial.C ((v i).eval 0) :=
    funext fun i => evalZeroXHom_C (v i)
  rw [heq1, heq2] at h2
  exact h2

/-! ### Part 3b: Nagata Change of Variables and Suslin's Unimodular Row Theorem -/

/-- Base-`D` weight of an exponent vector on `Fin (n + 1)`. -/
def nagataWeight {n : ℕ} (D : ℕ) (m : Fin (n + 1) →₀ ℕ) : ℕ :=
  ∑ j : Fin (n + 1), m j * D ^ j.val

private lemma baseD_digits_inj {D : ℕ} (hD : 0 < D) :
    ∀ (n : ℕ) (a b : Fin (n + 1) → ℕ),
      (∀ j, a j < D) → (∀ j, b j < D) →
      (∑ j : Fin (n + 1), a j * D ^ j.val) = (∑ j : Fin (n + 1), b j * D ^ j.val) →
      a = b := by
  intro n
  induction n with
  | zero =>
    intro a b _ _ hsum
    funext j
    fin_cases j
    simpa using hsum
  | succ n ih =>
    intro a b ha hb hsum
    have hsplit (f : Fin (n + 2) → ℕ) :
        ∑ j : Fin (n + 2), f j * D ^ j.val = f 0 + D * ∑ i : Fin (n + 1), f i.succ * D ^ i.val := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit a, hsplit b] at hsum
    have h0 : a 0 = b 0 := by
      have hmod := congrArg (· % D) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
      exact hmod
    have hrest : ∑ i : Fin (n + 1), a i.succ * D ^ i.val = ∑ i : Fin (n + 1), b i.succ * D ^ i.val := by
      rw [h0] at hsum
      have hmul := Nat.add_left_cancel hsum
      exact Nat.eq_of_mul_eq_mul_left hD hmul
    have hsucc := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) hrest
    funext j
    refine Fin.cases h0 (fun i => congrFun hsucc i) j

private lemma nagataWeight_inj {n D : ℕ} (hD : 0 < D) {m₁ m₂ : Fin (n + 1) →₀ ℕ}
    (h1 : ∀ j, m₁ j < D) (h2 : ∀ j, m₂ j < D)
    (heq : nagataWeight D m₁ = nagataWeight D m₂) : m₁ = m₂ := by
  have hfun := baseD_digits_inj hD n (fun j => m₁ j) (fun j => m₂ j) h1 h2 heq
  ext j
  exact congrFun hfun j

/-- Nagata's `K`-algebra automorphism on `K[X₀, ..., Xₙ]` fixing `X₀` and sending
`X_{i+1} ↦ X_{i+1} + X₀^{D^{i+1}}`. -/
noncomputable def nagataEquiv (K : Type) [CommRing K] (n D : ℕ) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  let fwd : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
    Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ + MvPolynomial.X 0 ^ (D ^ (i.val + 1)))
  let bwd : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
    Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ - MvPolynomial.X 0 ^ (D ^ (i.val + 1)))
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fwd) (MvPolynomial.aeval bwd)
    (by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [fwd, bwd]
      · simp [fwd, bwd])
    (by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [fwd, bwd]
      · simp [fwd, bwd])

/-- **Nagata's Normalization Lemma**: For any nonzero `f ∈ K[X₀, ..., Xₙ]` over a field `K`,
a Nagata automorphism and nonzero scalar make `f` monic in `X₀` over `K[X₁, ..., Xₙ]`. -/
theorem nagata_monic (K : Type) [Field K] (n : ℕ) (f : MvPolynomial (Fin (n + 1)) K) (hf : f ≠ 0) :
    ∃ (σ : MvPolynomial (Fin (n + 1)) K ≃+* MvPolynomial (Fin (n + 1)) K) (c : Kˣ),
      (Polynomial.C (MvPolynomial.C c.val) * (MvPolynomial.finSuccEquiv K n) (σ f)).Monic := by
  classical
  let D : ℕ := f.totalDegree + 1
  have hD : 0 < D := Nat.succ_pos _
  let σA := nagataEquiv K n D
  let eqv := MvPolynomial.finSuccEquiv K n
  -- Show eqv (σA (monomial m 1)) is monic of natDegree = nagataWeight D m
  have hmon_mono (m : Fin (n + 1) →₀ ℕ) :
      (eqv (σA (MvPolynomial.monomial m (1 : K)))).Monic ∧
      (eqv (σA (MvPolynomial.monomial m (1 : K)))).natDegree = nagataWeight D m := by
    have hm_prod : MvPolynomial.monomial m (1 : K) =
        ∏ j : Fin (n + 1), (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) K) ^ m j := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
        (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [hm_prod, map_prod, map_prod]
    have hvar : ∀ j : Fin (n + 1),
        (eqv (σA (MvPolynomial.X j))).Monic ∧
        (eqv (σA (MvPolynomial.X j))).natDegree = D ^ j.val := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · have h0 : eqv (σA (MvPolynomial.X 0)) = Polynomial.X := by
          simp [σA, nagataEquiv, eqv, MvPolynomial.finSuccEquiv_X_zero]
        rw [h0]
        exact ⟨Polynomial.monic_X, by simp⟩
      · have hi : eqv (σA (MvPolynomial.X i.succ)) =
            Polynomial.C (MvPolynomial.X i) + Polynomial.X ^ (D ^ (i.val + 1)) := by
          simp [σA, nagataEquiv, eqv, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero]
        rw [hi]
        have hpos : 0 < D ^ (i.val + 1) := pow_pos hD _
        have hlt : (Polynomial.C (MvPolynomial.X i) : Polynomial (MvPolynomial (Fin n) K)).degree <
            (Polynomial.X ^ (D ^ (i.val + 1)) : Polynomial (MvPolynomial (Fin n) K)).degree := by
          rw [Polynomial.degree_X_pow]
          calc (Polynomial.C (MvPolynomial.X i) : Polynomial (MvPolynomial (Fin n) K)).degree
              ≤ 0 := Polynomial.degree_C_le
            _ < (D ^ (i.val + 1) : WithBot ℕ) := by exact_mod_cast hpos
        have hmonX : (Polynomial.X ^ (D ^ (i.val + 1)) : Polynomial (MvPolynomial (Fin n) K)).Monic :=
          Polynomial.monic_X_pow _
        rw [add_comm]
        refine ⟨hmonX.add_of_left hlt, ?_⟩
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
        rfl
    have hpow_mon : ∀ j : Fin (n + 1),
        (eqv (σA (MvPolynomial.X j ^ m j))).Monic := fun j => by
      rw [map_pow, map_pow]
      exact (hvar j).1.pow (m j)
    have hpow_deg : ∀ j : Fin (n + 1),
        (eqv (σA (MvPolynomial.X j ^ m j))).natDegree = m j * D ^ j.val := fun j => by
      rw [map_pow, map_pow, (hvar j).1.natDegree_pow, (hvar j).2]
    refine ⟨Polynomial.monic_prod_of_monic _ _ (fun j _ => hpow_mon j), ?_⟩
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => hpow_mon j)]
    exact Finset.sum_congr rfl fun j _ => hpow_deg j
  -- Pick the unique monomial m₀ in f.support maximizing nagataWeight D
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image f.support (nagataWeight D) hne
  let W := nagataWeight D m₀
  let a₀ : K := MvPolynomial.coeff m₀ f
  have ha₀ : a₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  have hlt_D : ∀ m ∈ f.support, ∀ j : Fin (n + 1), m j < D := by
    intro m hm j
    have h1 : m j ≤ m.sum fun _ k => k := by
      by_cases h0 : m j = 0
      · rw [h0]; exact Nat.zero_le _
      · rw [Finsupp.sum]
        exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr h0)
    have h2 : m.sum (fun _ k => k) ≤ f.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s.sum fun _ e => e) hm
    omega
  have hstrict : ∀ m ∈ f.support, m ≠ m₀ → nagataWeight D m < W := by
    intro m hm hne'
    have hle : nagataWeight D m ≤ W := hmax m hm
    have hneq : nagataWeight D m ≠ W := fun he =>
      hne' (nagataWeight_inj hD (hlt_D m hm) (hlt_D m₀ hm₀) he)
    omega
  -- Expand eqv (σA f) = ∑ m ∈ f.support, C (C (coeff m f)) * eqv (σA (monomial m 1))
  have hexp : eqv (σA f) = ∑ m ∈ f.support,
      Polynomial.C (MvPolynomial.C (MvPolynomial.coeff m f)) * eqv (σA (MvPolynomial.monomial m 1)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcm : MvPolynomial.monomial m (MvPolynomial.coeff m f) =
        MvPolynomial.C (MvPolynomial.coeff m f) * MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hcm, map_mul, map_mul]
    congr 1
    rw [← MvPolynomial.algebraMap_eq, σA.commutes, eqv.commutes]
    simp [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  let c : Kˣ := Units.mk0 a₀⁻¹ (inv_ne_zero ha₀)
  refine ⟨σA.toRingEquiv, c, ?_⟩
  let q : Polynomial (MvPolynomial (Fin n) K) :=
    Polynomial.C (MvPolynomial.C c.val) * eqv (σA f)
  have hcoeff_W : q.coeff W = 1 := by
    change (Polynomial.C (MvPolynomial.C a₀⁻¹) * eqv (σA f)).coeff W = 1
    rw [Polynomial.coeff_C_mul, hexp, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single m₀]
    · have hW : W = (eqv (σA (MvPolynomial.monomial m₀ 1))).natDegree := ((hmon_mono m₀).2).symm
      rw [Polynomial.coeff_C_mul, hW, Polynomial.coeff_natDegree,
        (hmon_mono m₀).1.leadingCoeff, mul_one, ← map_mul, inv_mul_cancel₀ ha₀, map_one]
    · intro m hm hne'
      rw [Polynomial.coeff_C_mul]
      have hdeg_lt : (eqv (σA (MvPolynomial.monomial m 1))).natDegree < W := by
        rw [(hmon_mono m).2]; exact hstrict m hm hne'
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    · intro h; exact absurd hm₀ h
  have hcoeff_gt : ∀ k > W, q.coeff k = 0 := by
    intro k hk
    change (Polynomial.C (MvPolynomial.C a₀⁻¹) * eqv (σA f)).coeff k = 0
    rw [Polynomial.coeff_C_mul, hexp, Polynomial.finsetSum_coeff]
    have hzero : ∑ m ∈ f.support,
        (Polynomial.C (MvPolynomial.C (MvPolynomial.coeff m f)) *
          eqv (σA (MvPolynomial.monomial m 1))).coeff k = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Polynomial.coeff_C_mul]
      have hdeg_lt : (eqv (σA (MvPolynomial.monomial m 1))).natDegree < k := by
        rw [(hmon_mono m).2]; exact lt_of_le_of_lt (hmax m hm) hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    rw [hzero, mul_zero]
  have hdeg_q : q.natDegree = W := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      exact fun k hk => hcoeff_gt k hk
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff_W]
      exact one_ne_zero
  show q.Monic
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_q, hcoeff_W]

/-- **Suslin's Unimodular Row Theorem (1976)**: Over `K[X₀, ..., X_{n-1}]` for any field `K`,
every unimodular row of length `r ≥ 1` is `GL_r`-equivalent to `(1, 0, ..., 0)`. -/
theorem suslin_unimodular (n : ℕ) (K : Type) [Field K] :
    ∀ {r : ℕ} (hr : 0 < r) (v : Fin r → MvPolynomial (Fin n) K),
      IsUnimodular v → RowEquiv v (Pi.single ⟨0, hr⟩ 1) := by
  induction n with
  | zero =>
    intro r hr v hv
    let e : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
    -- Some entry v j is nonzero, hence a unit since K is a field
    have hex : ∃ j : Fin r, v j ≠ 0 := by
      obtain ⟨w, hw⟩ := hv
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin r, w i * v i = 0 := Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
      rw [h0] at hw
      exact zero_ne_one hw
    obtain ⟨j, hj⟩ := hex
    have hu : IsUnit (v j) := by
      have hne : e (v j) ≠ 0 := fun h => hj (e.injective (by rw [h, map_zero]))
      exact isUnit_iff_exists_inv.mpr ⟨e.symm (e (v j))⁻¹, by
        apply e.injective
        rw [map_mul, map_one, e.apply_symm_apply, mul_inv_cancel₀ hne]⟩
    obtain ⟨c, hc⟩ := hu
    let i0 : Fin r := ⟨0, hr⟩
    have h1 : RowEquiv v (v ∘ Equiv.swap i0 j) := rowEquiv_swap v i0 j
    have h2 : RowEquiv (v ∘ Equiv.swap i0 j)
        (Function.update (v ∘ Equiv.swap i0 j) i0 ((v ∘ Equiv.swap i0 j) i0 * (c⁻¹ : (MvPolynomial (Fin 0) K)ˣ).val)) :=
      rowEquiv_scale _ i0 c⁻¹
    have hval1 : Function.update (v ∘ Equiv.swap i0 j) i0
        ((v ∘ Equiv.swap i0 j) i0 * (c⁻¹ : (MvPolynomial (Fin 0) K)ˣ).val) i0 = 1 := by
      simp [← hc]
    exact (h1.trans h2).trans (rowEquiv_single_of_entry_one _ i0 hval1)
  | succ n ih =>
    intro r hr v hv
    let A := MvPolynomial (Fin (n + 1)) K
    let R := MvPolynomial (Fin n) K
    let eqv : A ≃+* Polynomial R := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let i0 : Fin r := ⟨0, hr⟩
    -- Swap a nonzero entry into index 0
    have hex : ∃ j : Fin r, v j ≠ 0 := by
      obtain ⟨w, hw⟩ := hv
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin r, w i * v i = 0 := Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
      rw [h0] at hw
      exact zero_ne_one hw
    obtain ⟨j, hj⟩ := hex
    let v1 : Fin r → A := v ∘ Equiv.swap i0 j
    have hstep1 : RowEquiv v v1 := rowEquiv_swap v i0 j
    have hv1_ne : v1 i0 ≠ 0 := by simpa [v1] using hj
    -- Apply Nagata change of variables to make v1 i0 monic after scaling by c
    obtain ⟨σ, c, hmon⟩ := nagata_monic K n (v1 i0) hv1_ne
    let v2 : Fin r → Polynomial R := fun i => eqv (σ (v1 i))
    have hv2_unim : IsUnimodular v2 := by
      obtain ⟨w, hw⟩ := hv
      refine ⟨fun i => eqv (σ (w (Equiv.swap i0 j i))), ?_⟩
      have hsw : ∑ i : Fin r, w (Equiv.swap i0 j i) * v (Equiv.swap i0 j i) = 1 := by
        rw [Equiv.sum_comp (Equiv.swap i0 j) (fun k => w k * v k)]
        exact hw
      have := congrArg (eqv.toRingHom.comp σ.toRingHom) hsw
      simpa [v2, v1, map_sum, map_mul] using this
    let cP : (Polynomial R)ˣ :=
      Units.map (Polynomial.C.comp MvPolynomial.C : K →+* Polynomial R).toMonoidHom c
    let v3 : Fin r → Polynomial R := Function.update v2 i0 (v2 i0 * cP.val)
    have hstep2 : RowEquiv v2 v3 := rowEquiv_scale v2 i0 cP
    have hv3_unim : IsUnimodular v3 := by
      obtain ⟨w, hw⟩ := hv2_unim
      refine ⟨Function.update w i0 (w i0 * cP.inv), ?_⟩
      rw [← hw]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i0
      · subst hi
        simp only [v3, Function.update_self]
        calc w i0 * cP.inv * (v2 i0 * cP.val)
            = w i0 * v2 i0 * (cP.inv * cP.val) := by ring
          _ = w i0 * v2 i0 := by rw [cP.inv_val, mul_one]
      · simp [v3, hi]
    have hv3_mon : (v3 i0).Monic := by
      have : v3 i0 = Polynomial.C (MvPolynomial.C c.val) * (MvPolynomial.finSuccEquiv K n) (σ (v1 i0)) := by
        simp [v3, v2, cP, eqv, mul_comm]
      rw [this]
      exact hmon
    -- Vaserstein monic patching reduces v3 to its constant evaluation v3(0) ∈ R^r
    have hstep3 : RowEquiv v3 (fun i => Polynomial.C ((v3 i).eval 0)) :=
      vaserstein_monic_patching hr v3 hv3_unim hv3_mon
    -- v3(0) is unimodular over R = MvPolynomial (Fin n) K, so IH applies
    let v0 : Fin r → R := fun i => (v3 i).eval 0
    have hv0_unim : IsUnimodular v0 := by
      obtain ⟨w, hw⟩ := hv3_unim
      refine ⟨fun i => (w i).eval 0, ?_⟩
      have := congrArg (Polynomial.evalRingHom (0 : R)) hw
      simpa [v0, map_sum, map_mul] using this
    have hstep4 : RowEquiv (fun i => Polynomial.C (v0 i)) (Pi.single i0 1) := by
      have hih := RowEquiv.map (Polynomial.C : R →+* Polynomial R) (ih hr v0 hv0_unim)
      have heq : (Polynomial.C ∘ (Pi.single i0 (1 : R) : Fin r → R)) =
          (Pi.single i0 (1 : Polynomial R) : Fin r → Polynomial R) := by
        funext i
        by_cases hi : i = i0 <;> simp [hi]
      rw [heq] at hih
      exact hih
    have hpoly : RowEquiv v2 (Pi.single i0 1) := (hstep2.trans hstep3).trans hstep4
    -- Transport back along (eqv.trans ...).symm = σ.symm ∘ eqv.symm
    have hback := RowEquiv.map (σ.symm.toRingHom.comp eqv.symm.toRingHom) hpoly
    have heq_lhs : ((σ.symm.toRingHom.comp eqv.symm.toRingHom) ∘ v2) = v1 := by
      funext i
      change σ.symm (eqv.symm (eqv (σ (v1 i)))) = v1 i
      simp
    have heq_rhs : ((σ.symm.toRingHom.comp eqv.symm.toRingHom) ∘
        (Pi.single i0 (1 : Polynomial R) : Fin r → Polynomial R)) = Pi.single i0 1 := by
      funext i
      by_cases hi : i = i0 <;> simp [hi]
    rw [heq_lhs, heq_rhs] at hback
    exact hstep1.trans hback

/-! ### Part 4: Stably Free Cancellation -/

/-- If `Q × A ≃ₗ[A] (Fin b → A)` and every unimodular row over `A` is completable,
then `Q ≃ₗ[A] (Fin (b - 1) → A)`. -/
theorem cancel_one_of_unimodular {A : Type} [CommRing A]
    (hunim : ∀ {r : ℕ} (hr : 0 < r) (v : Fin r → A), IsUnimodular v → RowEquiv v (Pi.single ⟨0, hr⟩ 1))
    {Q : Type} [AddCommGroup Q] [Module A Q] {b : ℕ}
    (e : (Q × A) ≃ₗ[A] (Fin b → A)) :
    b = 0 ∧ Subsingleton A ∨ ∃ b' : ℕ, b = b' + 1 ∧ Nonempty (Q ≃ₗ[A] (Fin b' → A)) := by
  cases b with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    refine subsingleton_of_forall_eq 0 fun a => ?_
    have h0 : e (0, a) = e (0, 0) := funext fun i => Fin.elim0 i
    exact congrArg Prod.snd (e.injective h0)
  | succ b' =>
    right
    refine ⟨b', rfl, ?_⟩
    let π : (Fin (b' + 1) → A) →ₗ[A] A := (LinearMap.snd A Q A).comp e.symm.toLinearMap
    let v : Fin (b' + 1) → A := fun j => π (Pi.single j 1)
    let w : Fin (b' + 1) → A := e (0, 1)
    have hπ_apply (x : Fin (b' + 1) → A) : π x = ∑ j : Fin (b' + 1), x j * v j := by
      have hx : x = ∑ j : Fin (b' + 1), x j • Pi.single j (1 : A) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [v, smul_eq_mul]
    have hv_unim : IsUnimodular v := by
      refine ⟨w, ?_⟩
      rw [← hπ_apply w]
      simp [π, w]
    obtain ⟨M, hM⟩ := hunim (Nat.succ_pos b') v hv_unim
    -- Linear equiv on Fin (b' + 1) → A given by x ↦ M.val.mulVec x
    let eM : (Fin (b' + 1) → A) ≃ₗ[A] (Fin (b' + 1) → A) :=
      { toFun := fun x => Matrix.mulVec M.val x
        invFun := fun x => Matrix.mulVec M.inv x
        map_add' := fun x y => Matrix.mulVec_add M.val x y
        map_smul' := fun r x => Matrix.mulVec_smul M.val r x
        left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, M.inv_val, Matrix.one_mulVec]
        right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, M.val_inv, Matrix.one_mulVec] }
    -- Check π (eM x) = x 0!
    have hπ_eM (x : Fin (b' + 1) → A) : π (eM x) = x 0 := by
      rw [hπ_apply]
      change ∑ j : Fin (b' + 1), (Matrix.mulVec M.val x) j * v j = x 0
      have hdot : ∑ j : Fin (b' + 1), (Matrix.mulVec M.val x) j * v j =
          dotProduct (Matrix.vecMul v M.val) x := by
        calc ∑ j : Fin (b' + 1), (Matrix.mulVec M.val x) j * v j
            = dotProduct v (Matrix.mulVec M.val x) := by
              simp only [dotProduct]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          _ = dotProduct (Matrix.vecMul v M.val) x := Matrix.dotProduct_mulVec v M.val x
      rw [hdot, hM]
      simp [dotProduct, Pi.single_apply]
    -- Compose eM⁻¹ ∘ e : Q × A ≃ (Fin (b' + 1) → A) restricts on Q × {0} to ker (x ↦ x 0) ≃ (Fin b' → A)
    let e' : (Q × A) ≃ₗ[A] (Fin (b' + 1) → A) := e.trans eM.symm
    have he'_0 (q : Q) (a : A) : e' (q, a) 0 = a := by
      have := hπ_eM (e' (q, a))
      dsimp [e'] at this
      rw [eM.apply_symm_apply] at this
      have hπe : π (e (q, a)) = a := by simp [π]
      rw [hπe] at this
      exact this.symm
    refine ⟨{
      toFun := fun q i => e' (q, 0) i.succ
      invFun := fun y => (e'.symm (Fin.cons 0 y)).1
      map_add' := fun q₁ q₂ => funext fun i => by
        have h : (q₁ + q₂, (0 : A)) = (q₁, 0) + (q₂, 0) := by ext <;> simp
        rw [h, map_add]; rfl
      map_smul' := fun r q => funext fun i => by
        have h : (r • q, (0 : A)) = r • (q, (0 : A)) := by ext <;> simp
        rw [h, map_smul]; rfl
      left_inv := fun q => by
        have hcons : Fin.cons (0 : A) (fun i : Fin b' => e' (q, 0) i.succ) = e' (q, 0) := by
          funext j
          refine Fin.cases ?_ (fun i => rfl) j
          simp [he'_0]
        dsimp only
        rw [hcons, e'.symm_apply_apply]
      right_inv := fun y => funext fun i => by
        have h2 : (e'.symm (Fin.cons (0 : A) y)).2 = 0 := by
          have := he'_0 (e'.symm (Fin.cons 0 y)).1 (e'.symm (Fin.cons 0 y)).2
          rw [Prod.mk.eta, e'.apply_symm_apply] at this
          simpa using this.symm
        have hpair : ((e'.symm (Fin.cons (0 : A) y)).1, (0 : A)) = e'.symm (Fin.cons 0 y) :=
          Prod.ext rfl h2.symm
        dsimp only
        rw [hpair, e'.apply_symm_apply]
        rfl }⟩

/-- Stably free implies free when every unimodular row over `A` is completable. -/
theorem free_of_stably_free {A : Type} [CommRing A]
    (hunim : ∀ {r : ℕ} (hr : 0 < r) (v : Fin r → A), IsUnimodular v → RowEquiv v (Pi.single ⟨0, hr⟩ 1))
    {P : Type} [AddCommGroup P] [Module A P] :
    ∀ (a b : ℕ), Nonempty ((P × (Fin a → A)) ≃ₗ[A] (Fin b → A)) → Module.Free A P := by
  intro a
  induction a with
  | zero =>
    intro b ⟨e⟩
    let eP : P ≃ₗ[A] (Fin b → A) :=
      { toFun := fun p => e (p, Fin.elim0)
        invFun := fun v => (e.symm v).1
        map_add' := fun p₁ p₂ => by
          have : (p₁ + p₂, (Fin.elim0 : Fin 0 → A)) = (p₁, Fin.elim0) + (p₂, Fin.elim0) := by
            apply Prod.ext; rfl; funext i; exact Fin.elim0 i
          rw [this, map_add]
        map_smul' := fun r p => by
          have : (r • p, (Fin.elim0 : Fin 0 → A)) = r • (p, (Fin.elim0 : Fin 0 → A)) := by
            apply Prod.ext; rfl; funext i; exact Fin.elim0 i
          rw [this, map_smul]; rfl
        left_inv := fun p => by simp
        right_inv := fun v => by
          have : ((e.symm v).1, (Fin.elim0 : Fin 0 → A)) = e.symm v := by
            apply Prod.ext; rfl; funext i; exact Fin.elim0 i
          dsimp only
          rw [this, e.apply_symm_apply] }
    exact Module.Free.of_equiv eP.symm
  | succ a ih =>
    intro b ⟨e⟩
    let eSplit : ((P × (Fin a → A)) × A) ≃ₗ[A] (P × (Fin (a + 1) → A)) :=
      { toFun := fun ⟨⟨p, u⟩, x⟩ => (p, Fin.cons x u)
        invFun := fun ⟨p, w⟩ => ((p, fun i => w i.succ), w 0)
        map_add' := fun ⟨⟨p₁, u₁⟩, x₁⟩ ⟨⟨p₂, u₂⟩, x₂⟩ => by
          apply Prod.ext; rfl
          funext j; refine Fin.cases rfl (fun i => rfl) j
        map_smul' := fun r ⟨⟨p, u⟩, x⟩ => by
          apply Prod.ext; rfl
          funext j; refine Fin.cases rfl (fun i => rfl) j
        left_inv := fun ⟨⟨p, u⟩, x⟩ => rfl
        right_inv := fun ⟨p, w⟩ => by
          apply Prod.ext; rfl
          funext j; refine Fin.cases rfl (fun i => rfl) j }
    rcases cancel_one_of_unimodular hunim (eSplit.trans e) with ⟨_, hsub⟩ | ⟨b', _, ⟨eQ⟩⟩
    · have hsubP : Subsingleton P := ⟨fun p₁ p₂ => by
        have h10 : (1 : A) = 0 := hsub.elim 1 0
        calc p₁ = (1 : A) • p₁ := (one_smul A p₁).symm
          _ = (0 : A) • p₁ := by rw [h10]
          _ = 0 := zero_smul A p₁
          _ = (0 : A) • p₂ := (zero_smul A p₂).symm
          _ = (1 : A) • p₂ := by rw [h10]
          _ = p₂ := one_smul A p₂⟩
      let e0 : (Fin 0 → A) ≃ₗ[A] P :=
        { toFun := fun _ => 0
          invFun := fun _ => Fin.elim0
          map_add' := fun _ _ => (add_zero 0).symm
          map_smul' := fun _ _ => (smul_zero _).symm
          left_inv := fun v => funext fun i => Fin.elim0 i
          right_inv := fun p => hsubP.elim 0 p }
      exact Module.Free.of_equiv e0
    · exact ih b' ⟨eQ⟩

end Part23
end Part23

end OMA.QuillenSuslin

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1.H2 := by
  intro R _ _ _ hF _ n _ P _ _ _ _ _
  letI : Field R := hF.toField
  obtain ⟨d, hd⟩ := OMA.QuillenSuslin.Part1.mvPolynomial_hasFFR n R P
  obtain ⟨a, b, hab⟩ := OMA.QuillenSuslin.Part1.stably_free_of_hasFFR hd
  exact OMA.QuillenSuslin.Part23.free_of_stably_free
    (OMA.QuillenSuslin.Part23.suslin_unimodular n R) a b hab
