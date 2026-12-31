import OMAStatements.S_mo_291268
import Mathlib

/-!
# Cyclic twists, a second local coefficient and a tower with restricted base fields
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

See the mathematical argument at
https://github.com/mjkang-estrella/open-math-agents/blob/3b180fb2561f372a89b5821c2b50b9287fec4722/research/gln-applications/serre/AllCurves.md

The finite family of fields depends on a tuple of local Frobenius values.
For a surviving curve use one place with nonzero residual inertia r.
On each line in that direction, z encodes the first cochain of a lift
modulo (zeta-1)^2. D records coboundary defects and local conditions,
and q reads the Frobenius component in the one-dimensional quotient at
the chosen place. Global reciprocity gives ker D ≤ ker q. The two
displayed scalar equations come from the local Kummer calculation.
One can restrict to a finite-dimensional span of the lifts in a fiber.
The field invariant is only needed for the CM curves.
-/
namespace OMA.R_mo_291268_R2
open IntermediateField WeierstrassCurve Module
open scoped Classical

/-- The geometric input. The collection of allowed base fields can be
restricted, for example by intersection with the ring class fields.
Only one coordinate per curve needs a lifting obstruction. -/
def H1 : Prop :=
  ∃ C : Set (IntermediateField ℚ (AlgebraicClosure ℚ)), C.Nonempty ∧
    (∀ L ∈ C, FiniteDimensional ℚ L) ∧
    ∀ L ∈ C, ∀ S : Finset (WeierstrassCurve (AlgebraicClosure ℚ)),
    ∃ (p d : ℕ) (M : (Fin d → ZMod p) → IntermediateField ℚ (AlgebraicClosure ℚ)),
      p.Prime ∧ 2*S.card < p ∧ (∀ b, M b ∈ C ∧ L < M b) ∧
      ∀ W ∈ S, W.IsElliptic →
        (W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L) →
        let gains := fun b => ∃ x y : AlgebraicClosure ℚ,
          x ∈ M b ∧ y ∈ M b ∧ W.toAffine.Equation x y ∧ ¬ (x ∈ L ∧ y ∈ L)
        (∀ b, ¬ gains b) ∨ ∃ i : Fin d, ∀ b : Fin d → ZMod p,
          ∃ (n k : ℕ) (D : (Fin n → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p))
            (q : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (u v : Fin k → ZMod p)
            (r : ZMod p), r ≠ 0 ∧ LinearMap.ker D ≤ LinearMap.ker q ∧
            ∀ x, gains (Function.update b i x) →
              ∃ z y, D z = u + x • v ∧ y + x*r = 0 ∧ q z = x*y

/-- Two exceptional parameters at most, independently of the global dimensions. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (n k : ℕ)
    (D : (Fin n → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p))
    (q : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (u v : Fin k → ZMod p)
    (r : ZMod p), r ≠ 0 → LinearMap.ker D ≤ LinearMap.ker q →
    ∀ X : Finset (ZMod p),
      (∀ x ∈ X, ∃ z y, D z = u + x • v ∧ y + x*r = 0 ∧ q z = x*y) → X.card ≤ 2

/-- A counting lemma in which the good direction is allowed to depend on the curve. -/
def H3 : Prop :=
  ∀ (p d : ℕ) [NeZero p], p.Prime →
    ∀ (ι : Type) (S : Finset ι), 2*S.card < p →
    ∀ bad : ι → (Fin d → ZMod p) → Prop,
    (∀ a ∈ S, (∀ b, ¬ bad a b) ∨ ∃ i : Fin d, ∀ b : Fin d → ZMod p,
      (Finset.univ.filter fun x => bad a (Function.update b i x)).card ≤ 2) →
    ∃ b, ∀ a ∈ S, ¬ bad a b

/-- Only ordinary Mordell-Weil on finite subextensions is required. -/
def H4 : Prop :=
  ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)), FiniteDimensional ℚ L →
    ∀ (E : WeierstrassCurve L) [E.IsElliptic], AddGroup.FG E.toAffine.Point

theorem select_field (algebra : H2) (count : H3) (data : H1) :
    ∃ C : Set (IntermediateField ℚ (AlgebraicClosure ℚ)), C.Nonempty ∧
      (∀ L ∈ C, FiniteDimensional ℚ L) ∧
      ∀ L ∈ C, ∀ S : Finset (WeierstrassCurve (AlgebraicClosure ℚ)),
      ∃ M ∈ C, L < M ∧ ∀ W ∈ S, W.IsElliptic →
        (W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L) →
        ∀ x y : AlgebraicClosure ℚ, x ∈ M → y ∈ M → W.toAffine.Equation x y → x ∈ L ∧ y ∈ L := by
  obtain ⟨C,nonempty,fd,f⟩ := data
  refine ⟨C,nonempty,fd,fun L hl S => ?_⟩
  obtain ⟨p,d,M,hp,hbig,grow,bound⟩ := f L hl S
  let bad := fun (W : WeierstrassCurve (AlgebraicClosure ℚ)) (b : Fin d → ZMod p) =>
    W.IsElliptic ∧ (W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L) ∧
    ∃ x y : AlgebraicClosure ℚ, x ∈ M b ∧ y ∈ M b ∧ W.toAffine.Equation x y ∧ ¬ (x ∈ L ∧ y ∈ L)
  have : NeZero p := ⟨hp.ne_zero⟩
  have good : ∃ b, ∀ W ∈ S, ¬ bad W b := by
    apply count p d hp _ S hbig bad
    intro W hw
    by_cases ok : W.IsElliptic ∧ (W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L)
    · rcases bound W hw ok.1 ok.2 with z|⟨i,a⟩
      · exact Or.inl fun b h => z b h.2.2
      refine Or.inr ⟨i,fun b => ?_⟩
      obtain ⟨n,k,D,q,u,v,r,hr,hq,t⟩ := a b
      apply algebra p hp n k D q u v r hr hq
      intro x hx
      simp only [Finset.mem_filter] at hx
      exact t x hx.2.2.2
    · exact Or.inl fun _ h => ok ⟨h.1,h.2.1⟩
  obtain ⟨b,hb⟩ := good
  refine ⟨M b,(grow b).1,(grow b).2,fun W hw he hc x y hx hy eq => ?_⟩
  exact Classical.byContradiction fun no => hb W hw ⟨he,hc,x,y,hx,hy,eq,no⟩

theorem capture (mw : H4) {L K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (hL : FiniteDimensional ℚ L) (sub : L ≤ K) (E : WeierstrassCurve K) [hE : E.IsElliptic]
    (c : E.a₁.val ∈ L ∧ E.a₂.val ∈ L ∧ E.a₃.val ∈ L ∧ E.a₄.val ∈ L ∧ E.a₆.val ∈ L)
    (points : ∀ x y : K, E.toAffine.Equation x y → x.val ∈ L ∧ y.val ∈ L) :
    AddGroup.FG E.toAffine.Point := by
  let f := IntermediateField.inclusion sub
  let : Algebra L K := f.toRingHom.toAlgebra
  let A : WeierstrassCurve L :=
    ⟨⟨_,c.1⟩,⟨_,c.2.1⟩,⟨_,c.2.2.1⟩,⟨_,c.2.2.2.1⟩,⟨_,c.2.2.2.2⟩⟩
  have hA : A.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
    intro hz
    apply hE.isUnit.ne_zero
    change (A.map f.toRingHom).Δ = 0
    rw [map_Δ,hz,map_zero]
  have hi : (A.baseChange L).IsElliptic := inferInstanceAs (A.map (algebraMap L L)).IsElliptic
  have hfg := mw L hL (A.baseChange L)
  let ι : L →ₐ[L] K := Algebra.ofId L K
  let add : (A.baseChange L).toAffine.Point →+ E.toAffine.Point :=
    Affine.Point.map (W' := A.toAffine) ι
  apply AddGroup.fg_of_surjective (f := add)
  rintro (_|⟨x,y,h⟩)
  · exact ⟨0,rfl⟩
  obtain ⟨hx,hy⟩ := points x y h.1
  let u : L := ⟨x.val,hx⟩
  let v : L := ⟨y.val,hy⟩
  have s : (A.baseChange L).toAffine.Nonsingular u v :=
    (A.toAffine.baseChange_nonsingular ι.injective u v).mp h
  exact ⟨Affine.Point.some u v s,rfl⟩

theorem enumerate_models :
    ∃ e : ℕ → WeierstrassCurve (AlgebraicClosure ℚ), Function.Surjective e := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have h : Countable (AlgebraicClosure ℚ) := by
    apply Set.countable_univ_iff.mp
    exact (Algebraic.countable ℚ (AlgebraicClosure ℚ)).mono
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  let tuple := fun A : WeierstrassCurve (AlgebraicClosure ℚ) =>
    (A.a₁,A.a₂,A.a₃,A.a₄,A.a₆)
  have inj : Function.Injective tuple := by
    rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,j,k⟩
    simp [tuple]
  have hc := inj.countable
  have ne : Nonempty (WeierstrassCurve (AlgebraicClosure ℚ)) := ⟨⟨0,0,0,0,0⟩⟩
  exact exists_surjective_nat _

open Filter

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_291268.main := by
  intro geom alg count mw
  obtain ⟨C,⟨L₀,start⟩,finite,step⟩ := select_field alg count geom
  obtain ⟨e,onto⟩ := enumerate_models
  let targets := fun n : ℕ => (Finset.range n).image e
  have step' (n : ℕ) (L : C) :
      ∃ M : C, L.val < M.val ∧ ∀ W ∈ targets n, W.IsElliptic →
        (W.a₁ ∈ L.val ∧ W.a₂ ∈ L.val ∧ W.a₃ ∈ L.val ∧ W.a₄ ∈ L.val ∧ W.a₆ ∈ L.val) →
        ∀ x y : AlgebraicClosure ℚ, x ∈ M.val → y ∈ M.val → W.toAffine.Equation x y →
          x ∈ L.val ∧ y ∈ L.val := by
    obtain ⟨M,hm,t⟩ := step L.val L.property (targets n)
    exact ⟨⟨M,hm⟩,t⟩
  choose extend increase stable using step'
  let chain : ℕ → C := Nat.rec ⟨L₀,start⟩ extend
  let F := fun n => (chain n).val
  have fd (n) : FiniteDimensional ℚ (F n) := finite _ (chain n).property
  have inc : StrictMono F := strictMono_nat_of_lt_succ (fun n => increase n (chain n))
  let K := ⨆ n, F n
  have contains (n) : F n ≤ K := le_iSup F n
  have late (x : K) : ∀ᶠ n in atTop, x.val ∈ F n := by
    have h : x.val ∈ (↑(⨆ n, F n) : Set (AlgebraicClosure ℚ)) := x.property
    rw [IntermediateField.coe_iSup_of_directed inc.monotone.directed_le] at h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact (eventually_ge_atTop n).mono fun m hm => inc.monotone hm hn
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have ha : Algebra.IsAlgebraic ℚ K :=
    Algebra.IsAlgebraic.tower_bot ℚ K (AlgebraicClosure ℚ)
  refine ⟨K,inferInstance,inferInstance,ha,?_,?_⟩
  · intro h
    have rank : StrictMono (fun i => finrank ℚ (F i)) := by
      intro a b hlt
      exact lt_of_not_ge fun hh => (inc hlt).ne
        (IntermediateField.eq_of_le_of_finrank_le (inc.monotone hlt.le) hh)
    have impossible : finrank ℚ K + 1 ≤ finrank ℚ K := rank.le_apply.trans
      (IntermediateField.finrank_le_of_le_right (contains (finrank ℚ K + 1)))
    exact Nat.not_succ_le_self _ impossible
  intro E hE
  let W := E.baseChange (AlgebraicClosure ℚ)
  have hw : W.IsElliptic := inferInstanceAs (E.map (algebraMap K (AlgebraicClosure ℚ))).IsElliptic
  obtain ⟨i,hi⟩ := onto W
  obtain ⟨N,ltN,hc⟩ := ((eventually_gt_atTop i).and ((late E.a₁).and ((late E.a₂).and
    ((late E.a₃).and ((late E.a₄).and (late E.a₆)))))).exists
  have dec : (fun a b : K => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq K) :=
    Subsingleton.elim _ _
  rw [dec]
  apply capture mw (fd N) (contains N) E hc
  intro x y hxy
  have he : W.toAffine.Equation x.val y.val :=
    (E.toAffine.map_equation (algebraMap K (AlgebraicClosure ℚ)).injective x y).mpr hxy
  have down (n : ℕ) (hn : N ≤ n) :
      x.val ∈ F n → y.val ∈ F n → x.val ∈ F N ∧ y.val ∈ F N := by
    induction n, hn using Nat.le_induction with
    | base => exact fun a b => ⟨a,b⟩
    | succ n hn ih =>
      intro a b
      have t := inc.monotone hn
      have here : W ∈ targets n :=
        Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (lt_of_lt_of_le ltN hn),hi⟩
      have j := stable n (chain n) W here hw
        ⟨t hc.1,t hc.2.1,t hc.2.2.1,t hc.2.2.2.1,t hc.2.2.2.2⟩ x.val y.val a b he
      exact ih j.1 j.2
  obtain ⟨n,hn,hx,hy⟩ := ((eventually_ge_atTop N).and ((late x).and (late y))).exists
  exact down n hn hx hy

end OMA.R_mo_291268_R2
