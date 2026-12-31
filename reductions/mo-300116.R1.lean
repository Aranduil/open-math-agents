import OMAStatements.S_mo_300116
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic

-- Reduction mo-300116.R1 of A question on surfaces in $\mathbb{P}^4$
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_300116_R1

open Function Manifold Set
open scoped Topology ContDiff Manifold LinearAlgebra.Projectivization
open OMA.S_mo_300116

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace SurfaceCoords X]

/- The classical input and three remaining geometric problems.

Write a = HK, b = K² and c = χ(O). The Hilbert function below is the dimension
of the span of all degree-t monomials restricted to the affine cone. Its
eventual values determine a and c. The integer n in H2 through H4 is
-χ(O(H)). All ideal generation here concerns the homogeneous ideal.

H1 asks for classical surface theory, without the conjectural cutoff.
The first alternative is separation of tangent directions at one point,
as supplied by a birational pluricanonical map. For the others use Chow,
Enriques–Kodaira, surface Riemann–Roch, the double point formula and the
Decker–Schreyer degree bound (J. Symbolic Comput. 29, 545–585). For the
sectional genus bound use the cubic exclusion in Ellia, A survey on the
classification of codimension two subvarieties, Cor. 3.5, followed by
lifting and the genus bound with s = 4 (Braun–Fløystad, Compositio Math.
93, sections 2.5 and 4). The adjunction exceptions have small degree.
See also Abo–Ranestad–Schreyer, arXiv:2607.16753, sections 1–3.

For the implication on generators, link by two general quintics to a
smooth residual of degree r, sectional genus g, geometric genus p and
Euler characteristic y. See Ellia, section 3.3, for smooth linkage.
There are at least three quintics through the original surface, since
otherwise global generation would give a complete intersection of type
(5,5). Liaison gives p ≥ 1 and no quartic through the residual, since
K-H effective would make K big. Restriction of quartics to successive
hyperplane sections gives 70 ≤ 1 + the sum of h⁰(iH) on the residual
curve for i = 1,...,4. For g > r the four terms are at most
1+r/2, 1+r, 2r, 3r by Clifford and Riemann–Roch. For g ≤ r, restriction
of the canonical system and Clifford give 2p ≤ 2g-r.

For a rational ruling of degree r, contract to a geometrically ruled
surface. The defect -br²-4ar-4d is the sum of (r-2m)² over the 8c-b
blowups with multiplicities m in [1,r-1]. Line and conic bundles have
small degree (see Braun–Ranestad, alg-geom/9309006). For Kodaira dimension
zero use torsion of order dividing 12 on the minimal model. For dimension
one use smooth elliptic fibers away from the centers of blowups.

H2 asks to exclude rational curves covering an open set. H3 excludes
a one-dimensional space of 12-canonical sections. H4 excludes an open
set covered by embedded complex tori. Each is restricted to the indicated
Hilbert polynomials and ideals requiring a generator above degree five.
The numerical conditions alone do not imply existence of a surface. -/

-- The four geometric statements can be posed in Type. Identify an arbitrary
-- surface with its image, with topology and charts transported from the source.
omit [ChartedSpace SurfaceCoords X] in
private lemma transport_change {Y : Type} [TopologicalSpace Y] (k : Y ≃ₜ X)
    (i j : OpenPartialHomeomorph X SurfaceCoords) :
    (k.transOpenPartialHomeomorph i).symm.trans (k.transOpenPartialHomeomorph j) =
      i.symm.trans j := by
  apply OpenPartialHomeomorph.ext
  · intro z
    change j (k (k.symm (i.symm z))) = j (i.symm z)
    rw [k.apply_symm_apply]
  · intro z
    change i (k (k.symm (j.symm z))) = i (j.symm z)
    rw [k.apply_symm_apply]
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    ext z
    change (z ∈ i.target ∧ k (k.symm (i.symm z)) ∈ j.source) ↔
      z ∈ i.target ∧ i.symm z ∈ j.source
    rw [k.apply_symm_apply]

private lemma small_model
    (solve : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X] [ChartedSpace SurfaceCoords X]
    [IsManifold ComplexModel ω X] (e : X → ℙ ℂ HomogeneousCoords) (d : ℕ),
    IsHolomorphicEmbedding e → HasDegree e d → 15 < d → IsOfGeneralType X) :
    type_of% @OMA.S_mo_300116.main.{u} := by
  intro M top haus compact conn count chart man e d he hd h15
  let Y : Type := Set.range e
  let b : Y ≃ M := (Equiv.ofInjective e he.1).symm
  let : TopologicalSpace Y := TopologicalSpace.induced b top
  let k : Y ≃ₜ M := b.toHomeomorphOfIsInducing (.induced _)
  let : T2Space Y := k.symm.t2Space
  let : CompactSpace Y := k.symm.compactSpace
  let : ConnectedSpace Y := k.symm.surjective.connectedSpace k.symm.continuous
  let : SecondCountableTopology Y := k.secondCountableTopology
  let ch := fun y => k.transOpenPartialHomeomorph (chartAt SurfaceCoords (k y))
  let : ChartedSpace SurfaceCoords Y :=
    ⟨Set.range ch, ch, fun y => mem_chart_source SurfaceCoords (k y),
      fun y => Set.mem_range_self y⟩
  let : IsManifold ComplexModel ω Y := by
    refine { compatible := ?_ }
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    change (ch i).symm.trans (ch j) ∈ contDiffGroupoid ω ComplexModel
    unfold ch
    rw [transport_change]
    exact StructureGroupoid.compatible _ (chart_mem_atlas SurfaceCoords (k i))
      (chart_mem_atlas SurfaceCoords (k j))
  have lift (y : Y) (l : LocalLift e (k y)) :
      ∃ l' : LocalLift (e ∘ k) y, l'.lift = l.lift := by
    refine ⟨⟨l.domain, l.isOpen, l.mem_domain, l.subset_target, l.lift, l.holomorphic, ?_⟩, rfl⟩
    intro z hz
    change ∃ h : l.lift z ≠ 0, Projectivization.mk ℂ (l.lift z) h =
      e (k (k.symm ((chartAt SurfaceCoords (k y)).symm z)))
    rw [k.apply_symm_apply]
    exact l.represents z hz
  have emb : IsHolomorphicEmbedding (e ∘ k) := by
    refine ⟨he.1.comp k.injective, fun y => ?_⟩
    obtain ⟨l, hl⟩ := he.2 (k y)
    obtain ⟨l', eq⟩ := lift y l
    refine ⟨l', ?_⟩
    rw [eq]
    exact hl
  have deg : HasDegree (e ∘ k) d := by
    obtain ⟨A, hA, hf, hn, ht⟩ := hd
    let S := {x | (e x).submodule ≤ A.toLinearMap.ker}
    have hpre : k '' (k ⁻¹' S) = S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        obtain ⟨y, rfl⟩ := k.surjective x
        exact ⟨y, hx, rfl⟩
    refine ⟨A, hA, Set.Finite.preimage k.injective.injOn hf, ?_, ?_⟩
    · change (k ⁻¹' S).ncard = d
      rw [← k.injective.injOn.ncard_image, hpre]
      exact hn
    · intro y hy
      obtain ⟨l, hl⟩ := ht (k y) hy
      obtain ⟨l', eq⟩ := lift y l
      refine ⟨l', ?_⟩
      rw [eq]
      exact hl
  have sol := solve Y (e ∘ k) d emb deg h15
  have ch_eq (x : M) : chartAt SurfaceCoords (k.symm x) =
      k.transOpenPartialHomeomorph (chartAt SurfaceCoords x) := by
    change ch (k.symm x) = _
    unfold ch
    rw [k.apply_symm_apply]
  have target (x : M) : (chartAt SurfaceCoords (k.symm x)).target =
      (chartAt SurfaceCoords x).target := by
    rw [ch_eq]
    rfl
  obtain ⟨c, hc, large⟩ := sol
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨m, n, hm, hn, s, hi, hs⟩ := large N
  refine ⟨m, n, hm, hn, fun i x => s i (k.symm x), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    intro a ha
    apply hi
    funext y z
    have hh := congrFun (congrFun ha (k y)) z
    simpa only [Finset.sum_apply, Pi.smul_apply, k.symm_apply_apply, Pi.zero_apply] using hh
  · intro i
    refine ⟨fun x => ?_, fun x z hz => ?_, ?_⟩
    · rw [← target x]
      exact (hs i).1 _
    · rw [← target x] at hz
      exact (hs i).2.1 _ z hz
    · intro x y z hz hw
      have hz' : z ∈ (chartAt SurfaceCoords (k.symm x)).target := by rwa [target]
      have hw' : (chartAt SurfaceCoords (k.symm x)).symm z ∈
          (chartAt SurfaceCoords (k.symm y)).source := by
        rw [ch_eq, ch_eq]
        change k (k.symm ((chartAt SurfaceCoords x).symm z)) ∈ (chartAt SurfaceCoords y).source
        rwa [k.apply_symm_apply]
      have tr : (fun w => chartAt SurfaceCoords (k.symm y)
            ((chartAt SurfaceCoords (k.symm x)).symm w)) =
          (fun w => chartAt SurfaceCoords y ((chartAt SurfaceCoords x).symm w)) := by
        rw [ch_eq, ch_eq]
        funext w
        change chartAt SurfaceCoords y (k (k.symm ((chartAt SurfaceCoords x).symm w))) = _
        rw [k.apply_symm_apply]
      have h := (hs i).2.2 (k.symm x) (k.symm y) z hz' hw'
      dsimp only at h ⊢
      simp only [show ∀ w, chartAt SurfaceCoords (k.symm y)
          ((chartAt SurfaceCoords (k.symm x)).symm w) =
          chartAt SurfaceCoords y ((chartAt SurfaceCoords x).symm w) from congrFun tr] at h
      exact h

-- Eliminate the residual and compute bounds for the remaining Hilbert polynomials.
private lemma linkage_bound {d a b c g p y : ℤ} (hd : 16 ≤ d) (hb : b ≤ 0)
    (dp : d^2 - 10*d - 5*a - 2*b + 12*c = 0)
    (hpost : 70 ≤ 5 + 10*(25-d))
    (hbig : 25-d < g → 140 ≤ 6 + 13*(25-d))
    (hsmall : g ≤ 25-d → 2*p ≤ 2*g-(25-d))
    (hp : 1 ≤ p) (hy : y ≤ 1+p)
    (hg : a+d+2 = 2*(g+6*d-75)) (hres : 2*y = 250-2*c-25*d+5*a) :
    False := by
  have hr : 7 ≤ 25-d := by omega
  have low : g ≤ 25-d := by by_contra h; have := hbig (by omega); omega
  have hcl := hsmall low
  have hg' : 5 ≤ g := by omega
  have e : 12*y = 50*g + d^2 + 115*d - 2300 - 2*b := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d + 16 by omega)
  nlinarith

private lemma coefficients {d a b c : ℤ}
    (dp : d^2 - 10*d - 5*a - 2*b + 12*c = 0) :
    ∃ n : ℤ, a = d + 2*(c+n) ∧ 2*b = d^2 - 15*d + 2*c - 10*n := by
  have parity : d^2 % 2 = d % 2 := by
    rw [pow_two, Int.mul_emod]
    have cases : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases cases with h | h <;> rw [h] <;> decide
  exact ⟨(a-d)/2-c, by omega, by omega⟩

private lemma coefficient_bounds {d n c b : ℤ} (dl : 16 ≤ d) (du : d ≤ 52)
    (eq : 2*b = d^2 - 15*d + 2*c - 10*n)
    (genus : 8*(c+n) ≤ d^2-8*d) (adj : 2*n ≤ d^2-9*d+10*c)
    (hb : b ≤ 0) (hr : c < 0 → b ≤ 8*c) :
    (-144 ≤ c ∧ c ≤ 78) ∧ 2 ≤ n ∧ n ≤ 430 := by
  have min : 16 ≤ d^2 - 15*d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr dl) (show 0 ≤ d + 1 by omega)]
  have max : d^2 - 8*d ≤ 52^2 - 8*52 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr du) (show 0 ≤ d + 44 by omega)]
  have max'' : d^2 + 20*d ≤ 52^2 + 20*52 := by omega
  have hl : 4*d^2 - 30*d ≤ 4*52^2 - 30*52 := by omega
  have l : -144 ≤ c := by
    by_cases h : c < 0
    · have := hr h
      have : -64*c ≤ 4*d^2 - 30*d := by linarith
      omega
    · omega
  have u : c ≤ 78 := by
    have : 48*c ≤ d^2 + 20*d := by linarith
    omega
  have hbc : b ≤ c := by
    by_cases h : c < 0
    · have := hr h
      omega
    · omega
  exact ⟨⟨l,u⟩, by omega, by omega⟩

private lemma ruling_bound {d a b c n r : ℤ}
    (dl : 16 ≤ d) (du : d ≤ 52) (ha : a = d + 2*(c+n))
    (eq : 2*b = d^2 - 15*d + 2*c - 10*n)
    (genus : 8*(c+n) ≤ d^2-8*d)
    (hbc : b ≤ 8*c) (hr : 3 ≤ r)
    (hm : -b*r^2-4*a*r-4*d ≤ (8*c-b)*(r-2)^2) :
    -87 ≤ c ∧ n ≤ 373 ∧ (c ≤ 0 → 4*n ≤ d^2 - 11*d + 10*c) ∧ (c < 0 → r ≤ 320) := by
  have cap : d^2 - 8*d ≤ 52^2 - 8*52 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr du) (show 0 ≤ d + 44 by omega)]
  have semi : c ≤ 0 → 4*n ≤ d^2 - 11*d + 10*c := by
    intro hc
    have l := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hr)
    have k := mul_nonneg (show 0 ≤ d by omega) (sub_nonneg.mpr hr)
    have s := mul_nonpos_of_nonpos_of_nonneg hc
      (mul_nonneg (show 0 ≤ r by omega) (sub_nonneg.mpr hr))
    have z : r * (-2*b-3*a-d-2*c) ≤ 0 := by linarith only [l, k, s, hm]
    have : -2*b-3*a-d-2*c ≤ 0 := nonpos_of_mul_nonpos_right z (by omega)
    linarith
  have cl : -87 ≤ c := by
    by_cases hc : c ≤ 0
    · have lo : -78*c ≤ 3*d^2-25*d := by linarith [semi hc]
      have up : 3*d^2-25*d ≤ 3*52^2 - 25*52 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr du) (show 0 ≤ 3*d + 131 by omega)]
      omega
    · omega
  refine ⟨cl, by omega, semi, ?_⟩
  intro hc
  have h0 : 0 ≤ r := by omega
  have q := mul_nonneg (sub_nonneg.mpr hbc) (show 0 ≤ r-1 by omega)
  have w := mul_nonpos_of_nonpos_of_nonneg (show c+1 ≤ 0 by omega) (sq_nonneg r)
  have z : 2*r^2 ≤ a*r+d := by linarith only [hm, q, w]
  have au : a ≤ 624 := by omega
  by_contra h
  have sz := mul_nonneg (show 0 ≤ r-321 by omega) h0
  nlinarith [mul_le_mul_of_nonneg_right au h0]

-- A Cartesian grid determines a polynomial of degree less than n in each variable.
private lemma vandermonde_unique {n : ℕ} {x : Fin n → ℂ} (hx : Injective x)
    (c : Fin n → ℂ) (hc : ∀ i, ∑ j : Fin n, x i ^ j.val * c j = 0) :
    c = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  funext i
  simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hc i

private lemma grid_unique {n : ℕ} {u v : Fin n → ℂ} (hu : Injective u) (hv : Injective v)
    (c : Fin n × Fin n → ℂ)
    (hc : ∀ a b : Fin n, ∑ i : Fin n, ∑ j : Fin n, u a ^ i.val * (v b ^ j.val * c (i,j)) = 0) :
    ∀ ij, c ij = 0 := by
  intro ij
  have hb (b : Fin n) : (fun i => ∑ j : Fin n, v b ^ j.val * c (i,j)) = 0 := by
    apply vandermonde_unique hu
    intro a
    simpa only [Finset.mul_sum] using hc a b
  have hi : (fun j => c (ij.1,j)) = 0 := by
    apply vandermonde_unique hv
    intro b
    exact congrFun (hb b) ij.1
  exact congrFun hi ij.2

-- Use positive padding by f to preserve zero extension even for i or j zero.
private lemma product_section {m : ℕ} {f g h : X → SurfaceCoords → ℂ}
    (hf : IsPluricanonical m f) (hg : IsPluricanonical m g) (hh : IsPluricanonical m h)
    {n : ℕ} (i j : Fin n) :
    IsPluricanonical (2*n*m)
      (fun x z => f x z ^ (2*n - (i.val + j.val)) * g x z ^ i.val * h x z ^ j.val) := by
  have p : 0 < 2*n - (i.val + j.val) := by omega
  refine ⟨fun x => ?_, fun x z hz => ?_, ?_⟩
  · exact (((hf.1 x).pow _).mul ((hg.1 x).pow _)).mul ((hh.1 x).pow _)
  · dsimp only
    rw [hf.2.1 x z hz, zero_pow p.ne', zero_mul, zero_mul]
  · intro x y z hz hw
    dsimp only
    rw [hf.2.2 x y z hz hw, hg.2.2 x y z hz hw, hh.2.2 x y z hz hw]
    simp only [mul_pow, ← pow_mul]
    have e : 2*n*m = m * (2*n - (i.val + j.val)) + m * i.val + m * j.val := by
      rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_comm (2*n)]
      congr 1
      omega
    rw [e, pow_add, pow_add]
    ring

omit [TopologicalSpace X] [ChartedSpace SurfaceCoords X] in
private lemma grid_independent {n : ℕ} {f g h : X → SurfaceCoords → ℂ}
    {u v : Fin n → ℂ} (hu : Injective u) (hv : Injective v)
    (cover : ∀ a b, ∃ x z, f x z ≠ 0 ∧ g x z = u a * f x z ∧ h x z = v b * f x z) :
    LinearIndependent ℂ (fun ij : Fin n × Fin n => fun x z =>
      f x z ^ (2*n - (ij.1.val + ij.2.val)) * g x z ^ ij.1.val * h x z ^ ij.2.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply grid_unique hu hv c
  intro a b
  obtain ⟨x, z, hf, hg, hh⟩ := cover a b
  have e := congrFun (congrFun hc x) z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_prod_type] at e
  apply (mul_eq_zero.mp (show f x z ^ (2*n) * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hf)
  rw [← e]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have eqv : f x z ^ (2*n) = f x z ^ (2*n - (i.val + j.val)) * f x z ^ i.val * f x z ^ j.val := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [eqv, hg, hh, mul_pow, mul_pow]
  ring

private lemma sample_nhds {x : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 x) (n : ℕ) :
    ∃ f : Fin n → ℂ, Injective f ∧ ∀ i, f i ∈ U := by
  let e := (infinite_of_mem_nhds x hU).natEmbedding U
  exact ⟨fun i => (e i.val).val,
    fun _ _ hij => Fin.ext (e.injective (Subtype.ext hij)), fun i => (e i.val).property⟩

-- The two ratios cover an open rectangle. Interpolate n² sections of order 2nm.
private lemma growth_of_submersion {m : ℕ} (hm : 0 < m) {f g h : X → SurfaceCoords → ℂ}
    (hf : IsPluricanonical m f) (hg : IsPluricanonical m g) (hh : IsPluricanonical m h)
    (x : X) (z : SurfaceCoords) (hfz : f x z ≠ 0)
    (hs : Surjective (fderiv ℂ (fun w => (g x w / f x w, h x w / f x w)) z)) :
    IsOfGeneralType X := by
  let q := fun w => (g x w / f x w, h x w / f x w)
  have hz : z ∈ (chartAt SurfaceCoords x).target := by
    by_contra hn
    exact hfz (hf.2.1 x z hn)
  have fac := hf.1 x z hz
  have hq : AnalyticAt ℂ q z :=
    ((hg.1 x z hz).div fac hfz).prod ((hh.1 x z hz).div fac hfz)
  have hopen := hq.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  have he : {w | f x w ≠ 0} ∈ 𝓝 z := fac.continuousAt.eventually_ne hfz
  have him : q '' {w | f x w ≠ 0} ∈ 𝓝 (q z) := hopen ▸ Filter.image_mem_map (m := q) he
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp him
  refine ⟨1 / (2 * (m : ℝ)) ^ 2, by positivity, ?_⟩
  intro N
  let n := N + 1
  obtain ⟨u, hu, hu'⟩ := sample_nhds hU n
  obtain ⟨v, hv, hv'⟩ := sample_nhds hV n
  have cover : ∀ a b, ∃ y w, f y w ≠ 0 ∧ g y w = u a * f y w ∧ h y w = v b * f y w := by
    intro a b
    obtain ⟨w, hw, eq⟩ := hUV (show (u a, v b) ∈ U ×ˢ V from ⟨hu' a, hv' b⟩)
    exact ⟨x, w, hw, (div_eq_iff hw).mp (congrArg Prod.fst eq),
      (div_eq_iff hw).mp (congrArg Prod.snd eq)⟩
  refine ⟨2*n*m, n*n, ?_, ?_, _, (grid_independent hu hv cover).comp
    finProdFinEquiv.symm finProdFinEquiv.symm.injective, fun i => product_section hf hg hh _ _⟩
  · exact le_trans (show N ≤ 2*n by dsimp [n]; omega) (Nat.le_mul_of_pos_right _ hm)
  · push_cast
    have hp : (m : ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp

private lemma two_directions (A B : SurfaceCoords →L[ℂ] ℂ)
    {u v : SurfaceCoords} (hu : A u ≠ 0) (hv : A v = 0) (hw : B v ≠ 0) :
    Surjective (A.prod B) := by
  rintro ⟨a,b⟩
  let r := a / A u
  let s := (b - r * B u) / B v
  refine ⟨r • u + s • v, Prod.ext ?_ ?_⟩
  · change A (r • u + s • v) = a
    simp only [map_add, map_smul, smul_eq_mul, hv, mul_zero, add_zero]
    exact div_mul_cancel₀ a hu
  · change B (r • u + s • v) = b
    simp only [map_add, map_smul, smul_eq_mul, s, div_mul_cancel₀ _ hw]
    ring

private lemma growth_of_separation {m : ℕ} (hm : 0 < m) {f : X → SurfaceCoords → ℂ}
    (hf : IsPluricanonical m f) (x : X) (z : SurfaceCoords) (hz : f x z ≠ 0)
    (sep : ∀ v : SurfaceCoords, v ≠ 0 →
        ∃ g, IsPluricanonical m g ∧ fderiv ℂ (fun w => g x w / f x w) z v ≠ 0) :
    IsOfGeneralType X := by
  have ht : z ∈ (chartAt SurfaceCoords x).target := by
    by_contra hn
    exact hz (hf.2.1 x z hn)
  have deriv (g : X → SurfaceCoords → ℂ) (hg : IsPluricanonical m g) :
      HasFDerivAt (fun w => g x w / f x w)
        (fderiv ℂ (fun w => g x w / f x w) z) z := by
    have h : AnalyticAt ℂ (fun w => g x w / f x w) z :=
      (hg.1 x z ht).div (hf.1 x z ht) hz
    exact h.differentiableAt.hasFDerivAt
  obtain ⟨g, hg, hu⟩ := sep 1 one_ne_zero
  let A := fderiv ℂ (fun w => g x w / f x w) z
  have hn : A.toLinearMap.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [SurfaceCoords])
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨h, hh, hw⟩ := sep v hv'
  apply growth_of_submersion hm hf hg hh x z hz
  rw [((deriv g hg).prodMk (deriv h hh)).fderiv]
  exact two_directions _ _ hu (show A v = 0 from hv) hw

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X] [ChartedSpace SurfaceCoords X]
    [IsManifold ComplexModel ω X] (e : X → ℙ ℂ HomogeneousCoords) (d : ℕ),
    IsHolomorphicEmbedding e → HasDegree e d → 12 < d →
    (∃ (m : ℕ) (f : X → SurfaceCoords → ℂ), ∃ x z,
      0 < m ∧ IsPluricanonical m f ∧ f x z ≠ 0 ∧ ∀ v, v ≠ 0 →
        ∃ g, IsPluricanonical m g ∧ fderiv ℂ (fun w => g x w / f x w) z v ≠ 0) ∨
    (d ≤ 52 ∧ ∃ a b c : ℤ, (d : ℤ)^2 - 10*d - 5*a - 2*b + 12*c = 0 ∧
    4*(a+d) ≤ (d : ℤ)^2 ∧ 2*a+d+b ≥ 0 ∧
    (∀ᶠ t : ℕ in Filter.atTop,
      2 * (Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin t → Fin 5 =>
        fun v : {v : HomogeneousCoords // ∃ x, v ∈ (e x).submodule} =>
          ∏ j, v.val (i j))) : ℤ) = d * (t : ℤ)^2 - a*t + 2*c) ∧
    ((let I := {p : MvPolynomial (Fin 5) ℂ | ∀ x v, v ∈ (e x).submodule → MvPolynomial.eval v p = 0};
       I ⊆ ↑(Ideal.span {p ∈ I | p.totalDegree ≤ 5})) →
     ∃ g p y : ℤ, let r := 25-(d:ℤ);
       70 ≤ 5+10*r ∧ (r < g → 140 ≤ 6+13*r) ∧ (g ≤ r → 2*p ≤ 2*g-r) ∧
       1 ≤ p ∧ y ≤ 1+p ∧ a+d+2 = 2*(g+6*d-75) ∧ 2*y = 250-2*c-25*d+5*a) ∧
    ((b ≤ 8*c ∧ c ≤ 1 ∧ b < 0 ∧ (∃ r : ℤ, 3 ≤ r ∧
      0 ≤ -b*r^2-4*a*r-4*d ∧ -b*r^2-4*a*r-4*d ≤ (8*c-b)*(r-2)^2) ∧
     (∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U,
      ∃ p : Fin 5 → Polynomial ℂ, (∀ z : ℂ, ∃ y, let v := fun i => (p i).eval z; v ≠ 0 ∧ v ∈ (e y).submodule) ∧
        (fun i => (p i).eval 0) ∈ (e x).submodule ∧ (fun i => (p i).eval 1) ∉ (e x).submodule)) ∨
     (b < 0 ∧ 0 ≤ c ∧ c ≤ 2 ∧ -b ≤ a ∧ (∃ s : X → SurfaceCoords → ℂ, IsPluricanonical 12 s ∧ s ≠ 0 ∧
      ∀ r, IsPluricanonical 12 r → ∃ k : ℂ, r = k • s)) ∨
     (b ≤ 0 ∧ 0 ≤ c ∧ -b < a ∧ (∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U,
      ∃ (f : ℂ → X) (τ : ℂ), Continuous f ∧ f 0 = x ∧ 0 < τ.im ∧
        (∀ z, AnalyticAt ℂ (chartAt SurfaceCoords (f z) ∘ f) z) ∧
        ∀ z w, f z = f w ↔ ∃ m n : ℤ, z - w = m + n * τ))))

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X] [ChartedSpace SurfaceCoords X]
    [IsManifold ComplexModel ω X] (e : X → ℙ ℂ HomogeneousCoords) (d : ℕ),
    IsHolomorphicEmbedding e → HasDegree e d → 16 ≤ d → d ≤ 52 →
    let D := (d : ℤ)
    ∀ c n : ℤ, (-87 ≤ c ∧ c ≤ 1) → (2 ≤ n ∧ n ≤ 373) →
    8*(c+n) ≤ D^2 - 8*D →
    D^2 - 15*D - 14*c ≤ 10*n → D^2 - 15*D + 2*c < 10*n →
    2*n ≤ D^2 - 9*D + 10*c →
    (c ≤ 0 → 4*n ≤ D^2 - 11*D + 10*c) →
    (∃ r : ℤ, 3 ≤ r ∧ (c < 0 → r ≤ 320) ∧
      let a := D+2*(c+n)
      let b := (D^2 - 15*D + 2*c - 10*n)/2
      0 ≤ -b*r^2-4*a*r-4*D ∧ -b*r^2-4*a*r-4*D ≤ (8*c-b)*(r-2)^2) →
    (∀ᶠ t : ℕ in Filter.atTop,
      2 * (Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin t → Fin 5 =>
        fun v : {v : HomogeneousCoords // ∃ x, v ∈ (e x).submodule} =>
          ∏ j, v.val (i j))) : ℤ) = D * (t : ℤ)^2 - (D+2*(c+n))*t + 2*c) →
    ¬ (let I := {p : MvPolynomial (Fin 5) ℂ | ∀ x v, v ∈ (e x).submodule → MvPolynomial.eval v p = 0};
       I ⊆ ↑(Ideal.span {p ∈ I | p.totalDegree ≤ 5})) →
    ¬ (∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U,
      ∃ p : Fin 5 → Polynomial ℂ, (∀ z : ℂ, ∃ y, let v := fun i => (p i).eval z;
        v ≠ 0 ∧ v ∈ (e y).submodule) ∧
        (fun i => (p i).eval 0) ∈ (e x).submodule ∧ (fun i => (p i).eval 1) ∉ (e x).submodule)

def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X] [ChartedSpace SurfaceCoords X]
    [IsManifold ComplexModel ω X] (e : X → ℙ ℂ HomogeneousCoords) (d : ℕ),
    IsHolomorphicEmbedding e → HasDegree e d → 16 ≤ d → d ≤ 52 →
    let D := (d : ℤ)
    ∀ c n : ℤ, (0 ≤ c ∧ c ≤ 2) → (2 ≤ n ∧ n ≤ 430) →
    8*(c+n) ≤ D^2 - 8*D →
    D^2 - 15*D + 2*c < 10*n → 6*n ≤ D^2 - 13*D + 6*c →
    (∀ᶠ t : ℕ in Filter.atTop,
      2 * (Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin t → Fin 5 =>
        fun v : {v : HomogeneousCoords // ∃ x, v ∈ (e x).submodule} =>
          ∏ j, v.val (i j))) : ℤ) = D * (t : ℤ)^2 - (D+2*(c+n))*t + 2*c) →
    ¬ (let I := {p : MvPolynomial (Fin 5) ℂ | ∀ x v, v ∈ (e x).submodule → MvPolynomial.eval v p = 0};
       I ⊆ ↑(Ideal.span {p ∈ I | p.totalDegree ≤ 5})) →
    ¬ (∃ s : X → SurfaceCoords → ℂ, IsPluricanonical 12 s ∧ s ≠ 0 ∧
      ∀ r, IsPluricanonical 12 r → ∃ k : ℂ, r = k • s)

def H4 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X] [ChartedSpace SurfaceCoords X]
    [IsManifold ComplexModel ω X] (e : X → ℙ ℂ HomogeneousCoords) (d : ℕ),
    IsHolomorphicEmbedding e → HasDegree e d → 16 ≤ d → d ≤ 52 →
    let D := (d : ℤ)
    ∀ c n : ℤ, (0 ≤ c ∧ c ≤ 78) → (2 ≤ n ∧ n ≤ 430) →
    8*(c+n) ≤ D^2 - 8*D →
    D^2 - 15*D + 2*c ≤ 10*n → 6*n < D^2 - 13*D + 6*c →
    (∀ᶠ t : ℕ in Filter.atTop,
      2 * (Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin t → Fin 5 =>
        fun v : {v : HomogeneousCoords // ∃ x, v ∈ (e x).submodule} =>
          ∏ j, v.val (i j))) : ℤ) = D * (t : ℤ)^2 - (D+2*(c+n))*t + 2*c) →
    ¬ (let I := {p : MvPolynomial (Fin 5) ℂ | ∀ x v, v ∈ (e x).submodule → MvPolynomial.eval v p = 0};
       I ⊆ ↑(Ideal.span {p ∈ I | p.totalDegree ≤ 5})) →
    ¬ (∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U,
      ∃ (f : ℂ → X) (τ : ℂ), Continuous f ∧ f 0 = x ∧ 0 < τ.im ∧
        (∀ z, AnalyticAt ℂ (chartAt SurfaceCoords (f z) ∘ f) z) ∧
        ∀ z w, f z = f w ↔ ∃ m n : ℤ, z - w = m + n * τ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_300116.main := by
  intro h1 h2 h3 h4
  apply small_model
  intro X top haus compact conn count chart man e d he hd h15
  rcases h1 X e d he hd (by omega) with
    ⟨m, f, x, z, hm, hf, hz, hsep⟩ | ⟨hu, a, b, c, dp, cap, adj, hilb, link, types⟩
  · exact growth_of_separation hm hf x z hz hsep
  have dl : 16 ≤ (d : ℤ) := by omega
  have du : (d : ℤ) ≤ 52 := by omega
  have hb : b ≤ 0 := by
    rcases types with h | h | h
    · exact h.2.2.1.le
    · exact h.1.le
    · exact h.1
  have hr : c < 0 → b ≤ 8*c := by
    intro hc
    rcases types with h | h | h
    · exact h.1
    · exact False.elim (hc.not_ge h.2.1)
    · exact False.elim (hc.not_ge h.2.1)
  obtain ⟨n, ha, eq⟩ := coefficients dp
  have genus : 8*(c+n) ≤ (d : ℤ)^2 - 8*d := by omega
  have hadj : 2*n ≤ (d : ℤ)^2 - 9*d + 10*c := by omega
  obtain ⟨⟨_, cu⟩, hn⟩ := coefficient_bounds dl du eq genus hadj hb hr
  have high : ¬ (let I := {p : MvPolynomial (Fin 5) ℂ | ∀ x v, v ∈ (e x).submodule → MvPolynomial.eval v p = 0};
       I ⊆ ↑(Ideal.span {p ∈ I | p.totalDegree ≤ 5})) := by
    intro gen
    obtain ⟨g, p, y, hpost, hbig, hsmall, hp, hy, hg, hres⟩ := link gen
    exact linkage_bound dl hb dp hpost hbig hsmall hp hy hg hres
  rw [ha] at hilb
  exfalso
  rcases types with ⟨hbc, hc, hneg, ⟨r, hr3, hlow, hhigh⟩, cov⟩ | ⟨hneg, hc, hc', hba, onlyOne⟩ |
      ⟨_, hc, hba, cov⟩
  · obtain ⟨cl', nu, semi, bound⟩ := ruling_bound dl du ha eq genus hbc hr3 hhigh
    refine h2 X e d he hd h15 hu c n ⟨cl', hc⟩ ⟨hn.1, nu⟩ genus
      (by omega) (by omega) hadj semi ?_ hilb high cov
    refine ⟨r, hr3, bound, ?_⟩
    dsimp only
    rw [← ha, ← eq, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    exact ⟨hlow, hhigh⟩
  · exact h3 X e d he hd h15 hu c n ⟨hc, hc'⟩ hn genus (by omega) (by omega) hilb high onlyOne
  · exact h4 X e d he hd h15 hu c n ⟨hc, cu⟩ hn genus (by omega) (by omega) hilb high cov

end OMA.R_mo_300116_R1
