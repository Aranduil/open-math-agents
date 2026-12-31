import OMAStatements.S_mo_391321

-- Reduction mo-391321.R1 of Torsion-free subgroups in arbitrary lattices
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_391321_R1

/-
The two indefinite places suggested by @Harry-Jing on the problem board
lead to a test with just two diagonal matrices. These are directions for
the four open hypotheses.

M is symmetric with characteristic polynomial t^3 + t^2 - 2t - 1.
The cyclic integral basis e, Me, M^2 e for e = (1,0,0) identifies the
commuting matrices with matrices over the cubic order. At each real
root a the form splits off a block diag(1,1,1,1,a,a,a).

H1 concerns only the real group. The base B should be the product of
two copies of the identity component of SO(4,3) and one SO(7). For H2 retract to the
maximal compact groups. Negating four positive axes rotates two planes.
Negating two positive and two negative axes instead rotates one plane in
each compact factor at the indefinite places. The lift squares should
differ by two full turns in separate factors at each indefinite place.

For H3 the definite place gives anisotropy. For H4 one route is to
restrict a finite quotient to the integral preimage in the spin group
and use strong approximation and triviality of the congruence kernel.
See Prasad and Rapinchuk, arXiv 0809.1622, sections 3.5, 5.1 and
Theorems 2 and 3. With one-based indices the spin elements to conjugate
are e1 e2 e3 e4 and e1 e2 e5 e6 / a. At a finite place solve u²+v²=a
integrally and exchange e3,e4 with (u e5+v e6)/a, (-v e5+u e6)/a.
The swap is a product of two reflections of norm 2. At the dyadic place
use the preimage of the integral orthogonal group and lift the simple
root a² of X² - s X + (2a²+2a+1) modulo 2, with s=a²+a+1 and v=s-u.

Below, the normal core lets us lift conjugacy from one finite quotient
downstairs at a time. Its error upstairs is killed on squaring. We get
the same involution in every subgroup of finite index.
-/

open scoped Manifold ContDiff
open Topology

-- Construction of the ambient Lie group.
def H1 : Prop :=
  let I := Fin 3 × Fin 7
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]
  let T := Matrix.blockDiagonal (fun _ : Fin 7 => M)
  let J := Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else M)
  let B := Subgroup.closure (connectedComponentIn
    {g : (Matrix I I ℝ)ˣ | T * g.val = g.val * T ∧ g.val.transpose * J * g.val = J} 1)
  ∃ (G : Type) (grp : Group G) (top : TopologicalSpace G),
    letI := grp
    letI := top
    ∃ atlas : ChartedSpace (Fin 63 → ℝ) G,
    letI := atlas
    ∃ smooth : LieGroup 𝓘(ℝ, Fin 63 → ℝ) ∞ G,
    letI := smooth
    letI : LieGroup 𝓘(ℝ, Fin 63 → ℝ) (minSmoothness ℝ 3) G := by
      rw [minSmoothness_of_isRCLikeNormedField]
      infer_instance
    T2Space G ∧ SecondCountableTopology G ∧ SimplyConnectedSpace G ∧
    LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, Fin 63 → ℝ) G) ∧
    ∃ p : G →* B, Function.Surjective p ∧ IsCoveringMap p

-- Covering calculation for the two sign changes.
def H2 : Prop :=
  let I := Fin 3 × Fin 7
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]
  let T := Matrix.blockDiagonal (fun _ : Fin 7 => M)
  let J := Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else M)
  let B := Subgroup.closure (connectedComponentIn
    {g : (Matrix I I ℝ)ˣ | T * g.val = g.val * T ∧ g.val.transpose * J * g.val = J} 1)
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    (p : G →* B), Function.Surjective p → IsCoveringMap p →
    Finite p.ker ∧ (∀ z ∈ p.ker, z ^ 2 = 1) ∧ ∃ x y : G,
      (p x).val.val = Matrix.diagonal (fun i : I => if i.2 < 4 then (-1 : ℝ) else 1) ∧
      (p y).val.val = Matrix.diagonal (fun i : I =>
        if i.2 < 2 ∨ i.2 = 4 ∨ i.2 = 5 then (-1 : ℝ) else 1) ∧
      x ^ 2 = 1 ∧ y ^ 2 ≠ 1

-- Compactness at the linear level.
def H3 : Prop :=
  let I := Fin 3 × Fin 7
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]
  let T := Matrix.blockDiagonal (fun _ : Fin 7 => M)
  let J := Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else M)
  let B := Subgroup.closure (connectedComponentIn
    {g : (Matrix I I ℝ)ˣ | T * g.val = g.val * T ∧ g.val.transpose * J * g.val = J} 1)
  let c : (Matrix I I ℤ)ˣ →* (Matrix I I ℝ)ˣ :=
    Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom
  let D := c.range.comap B.subtype
  CompactSpace (B ⧸ D)

-- Conjugacy of the two sign changes in each finite quotient.
def H4 : Prop :=
  let I := Fin 3 × Fin 7
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]
  let T := Matrix.blockDiagonal (fun _ : Fin 7 => M)
  let J := Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else M)
  let B := Subgroup.closure (connectedComponentIn
    {g : (Matrix I I ℝ)ˣ | T * g.val = g.val * T ∧ g.val.transpose * J * g.val = J} 1)
  let c : (Matrix I I ℤ)ˣ →* (Matrix I I ℝ)ˣ :=
    Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom
  let D := c.range.comap B.subtype
  ∀ x y : D,
    x.val.val.val = Matrix.diagonal (fun i : I => if i.2 < 4 then (-1 : ℝ) else 1) →
    y.val.val.val = Matrix.diagonal (fun i : I =>
      if i.2 < 2 ∨ i.2 = 4 ∨ i.2 = 5 then (-1 : ℝ) else 1) →
    ∀ N : Subgroup D, N.Normal → N.FiniteIndex →
      ∃ d : D, d * x * d⁻¹ * y⁻¹ ∈ N

lemma compactPullback {G B : Type} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
    (p : G →* B) (hp : IsQuotientMap p)
    (D : Subgroup B) [CompactSpace (B ⧸ D)] : CompactSpace (G ⧸ D.comap p) := by
  let f := (QuotientGroup.mk : B → B ⧸ D) ∘ p
  have hf : IsQuotientMap f := (QuotientGroup.isQuotientMap_mk D).comp hp
  obtain ⟨s, hs⟩ := hf.surjective.hasRightInverse
  -- The section need not be continuous, but its projection to cosets is.
  let g := (QuotientGroup.mk : G → G ⧸ D.comap p) ∘ s
  have hgf : g ∘ f = (QuotientGroup.mk : G → G ⧸ D.comap p) := by
    funext x
    apply QuotientGroup.eq.mpr
    change p ((s (f x))⁻¹ * x) ∈ D
    rw [map_mul, map_inv]
    exact QuotientGroup.eq.mp (hs (f x))
  have hc : Continuous g := by
    rw [hf.continuous_iff, hgf]
    exact (QuotientGroup.isQuotientMap_mk (D.comap p)).continuous
  apply Function.Surjective.compactSpace hc
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨f x, congrFun hgf x⟩

lemma discretePullback {G B : Type} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
    [IsTopologicalGroup G] [T1Space G]
    (p : G →* B) (hp : Continuous p) [Finite p.ker]
    (D : Subgroup B) [DiscreteTopology D] : DiscreteTopology (D.comap p) := by
  let A := D.comap p
  let q : A →* D := p.subgroupComap D
  have hq : Continuous q := (hp.comp continuous_subtype_val).subtype_mk _
  have hopen : IsOpen (q ⁻¹' {1}) := (isOpen_discrete _).preimage hq
  -- Remove the remaining points of the finite fibre.
  let S := (p.ker : Set G) \ {1}
  have hclosed : IsClosed S := (show S.Finite from (Set.toFinite (p.ker : Set G)).sdiff).isClosed
  rw [discreteTopology_iff_isOpen_singleton_one]
  have heq : ({1} : Set A) = q ⁻¹' {1} ∩ (Subtype.val ⁻¹' S)ᶜ := by
    ext x
    constructor
    · rintro rfl
      exact ⟨map_one q, fun h => h.2 rfl⟩
    · rintro ⟨hx, hn⟩
      have hker : (x : G) ∈ p.ker := congrArg Subtype.val (show q x = 1 from hx)
      exact Subtype.ext (show (x : G) = 1 by by_contra h; exact hn ⟨hker, h⟩)
  rw [heq]
  exact hopen.inter (hclosed.preimage continuous_subtype_val).isOpen_compl

lemma squareInEverySubgroup {A D : Type} [Group A] [Group D]
    (q : A →* D) (hs : Function.Surjective q)
    (hc : ∀ z ∈ q.ker, z ∈ Subgroup.center A) (he : ∀ z ∈ q.ker, z ^ 2 = 1)
    (x y : A) (hx : x ^ 2 = 1)
    (h : ∀ N : Subgroup D, N.Normal → N.FiniteIndex →
      ∃ d : D, d * q x * d⁻¹ * (q y)⁻¹ ∈ N)
    (H : Subgroup A) [H.FiniteIndex] : y ^ 2 ∈ H := by
  -- Pass to the core before taking the image in D.
  let K := H.normalCore
  have hi : (K.map q).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (K.index_map_dvd hs)⟩
  have hn : (K.map q).Normal := Subgroup.Normal.map (by infer_instance) q hs
  obtain ⟨d, hd⟩ := h (K.map q) hn hi
  obtain ⟨w, rfl⟩ := hs d
  obtain ⟨n, hnK, hnq⟩ := Subgroup.mem_map.mp hd
  let a := w * x * w⁻¹
  -- Separate the error in the normal core from the central error.
  let z := (n * y)⁻¹ * a
  have hz : z ∈ q.ker := by
    change q ((n * y)⁻¹ * (w * x * w⁻¹)) = 1
    simp only [map_mul, map_inv, hnq, inv_mul_eq_one]
    group
  have ha : a ^ 2 = 1 := by
    calc
      _ = w * x ^ 2 * w⁻¹ := by simp [a, pow_two, mul_assoc]
      _ = 1 := by rw [hx, mul_one, mul_inv_cancel]
  let π := QuotientGroup.mk' K
  have hπ : π a = π (y * z) := by
    have hna : a = n * (y * z) := by unfold z; group
    rw [hna, map_mul, show π n = 1 from (QuotientGroup.eq_one_iff _).mpr hnK, one_mul]
  have hyz : Commute y z := Subgroup.mem_center_iff.mp (hc z hz) y
  apply H.normalCore_le
  apply (QuotientGroup.eq_one_iff _).mp
  change π (y ^ 2) = 1
  calc
    _ = π ((y * z) ^ 2) := by rw [hyz.mul_pow, he z hz, mul_one]
    _ = 1 := by rw [map_pow, ← hπ, ← map_pow, ha, map_one]

lemma centralOfFiniteKernel {A D : Type} [Group A] [Group D]
    [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [ConnectedSpace A] (q : A →* D) [Finite q.ker] :
    ∀ z ∈ q.ker, z ∈ Subgroup.center A := by
  intro z hz
  let f : A → q.ker := fun a => ⟨a * z * a⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hz,
      mul_one, mul_inv_cancel]⟩
  have hf : Continuous f := by unfold f; fun_prop
  have : DiscreteTopology q.ker := by infer_instance
  rw [Subgroup.mem_center_iff]
  intro a
  have hs := (isPreconnected_range hf).subsingleton
  have ha : f a = f 1 := hs (Set.mem_range_self _) (Set.mem_range_self _)
  have e : a * z * a⁻¹ = 1 * z * 1⁻¹ := congrArg Subtype.val ha
  simpa only [one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul] using e

lemma integralDiscrete {I : Type} [Fintype I] [DecidableEq I]
    (B : Subgroup (Matrix I I ℝ)ˣ) :
    let c : (Matrix I I ℤ)ˣ →* (Matrix I I ℝ)ˣ :=
      Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom
    DiscreteTopology (c.range.comap B.subtype) := by
  intro c
  let D := c.range.comap B.subtype
  let e : D → Matrix I I ℝ := fun x => x.val.val.val
  have he : Continuous e :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  let U (i j : I) : Set D := {x | |e x i j - (1 : Matrix I I ℝ) i j| < 1}
  have hu (i j : I) : IsOpen (U i j) :=
    isOpen_lt ((he.matrix_elem i j).sub continuous_const).abs continuous_const
  rw [discreteTopology_iff_isOpen_singleton_one]
  have eq : ({1} : Set D) = ⋂ i, ⋂ j, U i j := by
    ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · rintro rfl i j
      change |(1 : Matrix I I ℝ) i j - (1 : Matrix I I ℝ) i j| < 1
      simp
    · intro h
      obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (Subgroup.mem_comap.mp x.property)
      apply Subtype.ext
      apply Subtype.ext
      apply Units.ext
      change e x = 1
      ext i j
      have heq : e x i j = (g.val i j : ℝ) := by
        exact (congrArg (fun t : (Matrix I I ℝ)ˣ => t.val i j) hg).symm
      have hone : (1 : Matrix I I ℝ) i j = ((1 : Matrix I I ℤ) i j : ℝ) := by
        simp [Matrix.one_apply, apply_ite]
      have hlt : |e x i j - (1 : Matrix I I ℝ) i j| < 1 := h i j
      rw [heq, hone] at hlt ⊢
      have ht : |g.val i j - (1 : Matrix I I ℤ) i j| < 1 := by exact_mod_cast hlt
      have ht' := abs_lt.mp ht
      exact_mod_cast (show g.val i j = (1 : Matrix I I ℤ) i j by omega)
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hu i)

lemma signFlip {I : Type} [Fintype I] [DecidableEq I]
    (B : Subgroup (Matrix I I ℝ)ˣ) (x : B) (P : I → Prop) [DecidablePred P]
    (hx : x.val.val = Matrix.diagonal fun i => if P i then (-1 : ℝ) else 1) :
    let c : (Matrix I I ℤ)ˣ →* (Matrix I I ℝ)ˣ :=
      Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom
    x ∈ c.range.comap B.subtype ∧ x ^ 2 = 1 := by
  intro c
  let m : Matrix I I ℤ := Matrix.diagonal fun i => if P i then -1 else 1
  have hm : m * m = 1 := by
    unfold m
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := I) (α := ℤ) using 2
    funext i
    split <;> simp
  let u : (Matrix I I ℤ)ˣ := ⟨m, m, hm, hm⟩
  have hux : c u = x.val := by
    apply Units.ext
    change m.map (Int.castRingHom ℝ) = x.val.val
    rw [hx]
    ext i j
    simp only [m, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  refine ⟨⟨u, hux⟩, Subtype.ext ?_⟩
  change x.val ^ 2 = 1
  have hu : u ^ 2 = 1 := by rw [pow_two]; exact Units.ext hm
  rw [← hux, ← map_pow, hu, map_one]

lemma obstruction {G B : Type} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    (p : G →* B) (hs : Function.Surjective p) (hp : IsCoveringMap p)
    [Finite p.ker] (he : ∀ z ∈ p.ker, z ^ 2 = 1) (D : Subgroup B)
    [DiscreteTopology D] [CompactSpace (B ⧸ D)]
    (x y : G) (hx : x ^ 2 = 1) (hy : y ^ 2 ≠ 1)
    (hX : p x ∈ D) (hY : p y ∈ D) (hy' : (p y) ^ 2 = 1)
    (hconj : ∀ N : Subgroup D, N.Normal → N.FiniteIndex →
      ∃ d : D, d * ⟨p x, hX⟩ * d⁻¹ * (⟨p y, hY⟩ : D)⁻¹ ∈ N) :
    OMA.S_mo_391321.HasUniformLatticeWithTorsion G := by
  let A := D.comap p
  refine ⟨A, discretePullback p hp.continuous D,
    compactPullback p (hp.isOpenMap.isQuotientMap hp.continuous hs) D, ?_⟩
  let q : A →* D := p.subgroupComap D
  have hker (z : A) (hz : z ∈ q.ker) : z.val ∈ p.ker :=
    congrArg Subtype.val (MonoidHom.mem_ker.mp hz)
  have hc (z : A) (hz : z ∈ q.ker) : z ∈ Subgroup.center A := by
    rw [Subgroup.mem_center_iff]
    exact fun g => Subtype.ext (Subgroup.mem_center_iff.mp
      (centralOfFiniteKernel p z.val (hker z hz)) g.val)
  have hz2 (z : A) (hz : z ∈ q.ker) : z ^ 2 = 1 := Subtype.ext (he z.val (hker z hz))
  let a : A := ⟨x, hX⟩
  let b : A := ⟨y, hY⟩
  have hbk : b ^ 2 ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_pow]
    exact Subtype.ext hy'
  intro H hH
  have hm := squareInEverySubgroup q (p.subgroupComap_surjective_of_surjective D hs)
    hc hz2 a b (Subtype.ext hx) hconj H
  refine ⟨⟨b ^ 2, hm⟩, fun e => hy ?_, isOfFinOrder_iff_pow_eq_one.mpr ?_⟩
  · exact congrArg (fun t : H => t.val.val) e
  · exact ⟨2, by decide, Subtype.ext (hz2 _ hbk)⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_391321.main := by
  intro h₁ h₂ h₃ h₄
  let I := Fin 3 × Fin 7
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]
  let T := Matrix.blockDiagonal (fun _ : Fin 7 => M)
  let J := Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else M)
  let B := Subgroup.closure (connectedComponentIn
    {g : (Matrix I I ℝ)ˣ | T * g.val = g.val * T ∧ g.val.transpose * J * g.val = J} 1)
  let c : (Matrix I I ℤ)ˣ →* (Matrix I I ℝ)ˣ :=
    Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom
  let D := c.range.comap B.subtype
  obtain ⟨G, grp, top, atlas, smooth, t2, sc, conn, ss, p, hs, hp⟩ := h₁
  have : IsTopologicalGroup G := {
    continuous_mul := (contMDiff_mul 𝓘(ℝ, Fin 63 → ℝ) ∞).continuous
    continuous_inv := (contMDiff_inv 𝓘(ℝ, Fin 63 → ℝ) ∞).continuous }
  have : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace (Fin 63 → ℝ) G
  obtain ⟨hf, he, x, y, hx, hy, hx2, hy2⟩ := h₂ G p hs hp
  have hX := signFlip B (p x) (fun i : I => i.2 < 4) hx
  have hY := signFlip B (p y) (fun i : I => i.2 < 2 ∨ i.2 = 4 ∨ i.2 = 5) hy
  have : DiscreteTopology D := integralDiscrete B
  have : CompactSpace (B ⧸ D) := h₃
  refine ⟨63, G, grp, top, atlas, smooth, t2, sc, conn, ss, ?_⟩
  apply obstruction p hs hp he D x y hx2 hy2 hX.1 hY.1 hY.2
  exact h₄ ⟨p x, hX.1⟩ ⟨p y, hY.1⟩ hx hy

end OMA.R_mo_391321_R1
