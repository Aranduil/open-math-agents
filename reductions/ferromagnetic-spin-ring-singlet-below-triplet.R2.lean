import OMAStatements.S_ferromagnetic_spin_ring_singlet_below_triplet

/-!
# A reduction by local spin excitations

We separate the real span of local z-spin excitations of a lowest singlet
from its orthogonal complement in the triplet sector for the shifted energy form.
The reduction does not settle the conjecture.

Heson, Starr and Thornton (2025) proved uniqueness of the singlet ground state
and the single-mode formula for Fourier raising operators. Here H1 uses real
z-spin profiles and a uniform energy bound. The argument needs only a rotation
eigenvector in the lowest singlet space.
-/

namespace OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R2

open Matrix OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
open scoped InnerProductSpace

/-- A lowest singlet of bounded energy gives triplets of strictly higher Rayleigh quotient for nonconstant real z-spin profiles. -/
def H1 : Prop := ∀ L : ℕ, 6 ≤ L → Even L →
  ∃ (a : ℝ) (v : (Fin L → Fin 2) → ℂ),
    IsLeast (levelsOfSpin L 0) a ∧ v ≠ 0 ∧ totalSpinSq L 2 *ᵥ v = 0 ∧
    hamiltonian L *ᵥ v = (a : ℂ) • v ∧ (∃ c : ℂ, (fun σ => v (σ ∘ finRotate L)) = c • v) ∧
    L * a ≤ (L : ℝ) + 2 ∧ a < L / 4 ∧
    ∀ f : Fin L → ℝ,
      let w := (∑ i, (f i : ℂ) • atSite i (sz 2)) *ᵥ v
      totalSpinSq L 2 *ᵥ w = (2 : ℂ) • w ∧
        ((∃ i j, f i ≠ f j) → a * (w ⬝ᵥ star w).re < ((hamiltonian L *ᵥ w) ⬝ᵥ star w).re)

/-- For each lowest singlet that is a rotation eigenvector, the shifted form is positive on nonzero triplets orthogonal to its modes for that form. -/
def H2 : Prop := ∀ L : ℕ, 6 ≤ L → Even L → ∀ (a : ℝ) (v : (Fin L → Fin 2) → ℂ),
  IsLeast (levelsOfSpin L 0) a → v ≠ 0 → totalSpinSq L 2 *ᵥ v = 0 →
  hamiltonian L *ᵥ v = (a : ℂ) • v → (∃ c : ℂ, (fun σ => v (σ ∘ finRotate L)) = c • v) →
  let B := fun x y : (Fin L → Fin 2) → ℂ =>
    ((hamiltonian L *ᵥ y) ⬝ᵥ star x).re - a * (y ⬝ᵥ star x).re
  ∀ x, x ≠ 0 → totalSpinSq L 2 *ᵥ x = (2 : ℂ) • x →
    (∀ f : Fin L → ℝ, B x ((∑ i, (f i : ℂ) • atSite i (sz 2)) *ᵥ v) = 0) → 0 < B x x

variable {L : ℕ}

-- Matrix action and sector minimization adapted from the R1 reduction by @PythonProgrammer77.
lemma site_action (i : Fin L) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : (Fin L → Fin 2) → ℂ) (σ : Fin L → Fin 2) :
    (atSite i A *ᵥ v) σ = ∑ b, A (σ i) b * v (Function.update σ i b) := by
  have h (τ : Fin L → Fin 2) :
      atSite i A σ τ * v τ =
        ∑ b, if τ = Function.update σ i b then A (σ i) b * v τ else 0 := by
    simp only [atSite, Matrix.of_apply]
    split_ifs with he
    · have eq : τ = Function.update σ i (τ i) := by
        ext k
        by_cases hk : k = i
        · simp [hk]
        · simp [hk, he k hk]
      rw [Finset.sum_eq_single (τ i)]
      · rw [if_pos eq]
      · intro b _ hb
        exact if_neg (fun e => hb (by simpa using (congrFun e i).symm))
      · simp
    · rw [zero_mul, Finset.sum_eq_zero]
      intro b _
      refine if_neg fun e => he ?_
      intro k hk
      rw [e, Function.update_of_ne hk]
  change (∑ τ, atSite i A σ τ * v τ) = _
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

lemma update_swap {i j : Fin L} (h : i ≠ j) (σ : Fin L → Fin 2) :
    Function.update (Function.update σ i (σ j)) j (σ i) = σ ∘ Equiv.swap i j := by
  ext k
  by_cases hi : k = i
  · simp [hi, h]
  by_cases hj : k = j
  · simp [hj]
  simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

lemma bond_action {i j : Fin L} (h : i ≠ j)
    (v : (Fin L → Fin 2) → ℂ) (σ : Fin L → Fin 2) :
    (exchange 2 i j *ᵥ v) σ = 2⁻¹ * v (σ ∘ Equiv.swap i j) - 4⁻¹ * v σ := by
  rw [← update_swap h, exchange, add_mulVec, smul_mulVec, add_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec, site_action,
    Fin.sum_univ_two, Function.update_of_ne h.symm]
  generalize hx : σ i = a
  generalize hy : σ j = b
  fin_cases a <;> fin_cases b <;>
    norm_num [sz, sp, sm, diagonal_apply] <;>
    norm_num at hx hy <;>
    simp only [← hx, ← hy, Function.update_eq_self] <;>
    (try rw [hx.trans hy.symm, Function.update_eq_self]) <;> ring

lemma next_ne (hL : 2 ≤ L) (i : Fin L) : i ≠ finRotate L i := by
  cases L with
  | zero => omega
  | succ n =>
    by_cases e : i = Fin.last n
    · subst i
      rw [finRotate_last]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · intro h
      have hh := congrArg Fin.val h
      rw [coe_finRotate_of_ne_last e] at hh
      omega

lemma bond_hermitian {i j : Fin L} (h : i ≠ j) : (exchange 2 i j).IsHermitian := by
  have he (σ τ : Fin L → Fin 2) :
      exchange 2 i j σ τ = 2⁻¹ * (if σ ∘ Equiv.swap i j = τ then 1 else 0) -
        4⁻¹ * (if σ = τ then 1 else 0) := by
    simpa only [mulVec_single_one, Matrix.col_apply, Pi.single_apply] using
      bond_action h (Pi.single τ 1) σ
  apply Matrix.ext
  intro σ τ
  have iff : τ ∘ Equiv.swap i j = σ ↔ σ ∘ Equiv.swap i j = τ := by
    constructor
    · rintro rfl
      ext x
      simp
    · rintro rfl
      ext x
      simp
  simp only [conjTranspose_apply, he, iff, (eq_comm : τ = σ ↔ σ = τ)]
  split_ifs <;> simp

lemma ring_hermitian (hL : 2 ≤ L) : (hamiltonian L).IsHermitian := by
  unfold Matrix.IsHermitian hamiltonian
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    (bond_hermitian (next_ne hL i)).eq, star_inv₀, star_ofNat]

lemma total_equivariant (p : Equiv.Perm (Fin L)) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : (Fin L → Fin 2) → ℂ) (σ : Fin L → Fin 2) :
    ((∑ i, atSite i A) *ᵥ (fun τ => v (τ ∘ p))) σ =
      ((∑ i, atSite i A) *ᵥ v) (σ ∘ p) := by
  simp only [Matrix.sum_mulVec, Finset.sum_apply, site_action, Function.update_comp_equiv]
  exact Fintype.sum_equiv p.symm _ _ fun i => by simp

lemma bond_comm {i j : Fin L} (h : i ≠ j) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (exchange 2 i j) (∑ k, atSite k A) := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hb : exchange 2 i j *ᵥ v =
      (2 : ℂ)⁻¹ • (fun σ => v (σ ∘ Equiv.swap i j)) - (4 : ℂ)⁻¹ • v :=
    funext (bond_action h v)
  rw [hb, mulVec_sub, mulVec_smul, mulVec_smul]
  ext σ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bond_action h, total_equivariant]

lemma ring_comm (hL : 2 ≤ L) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (hamiltonian L) (∑ k, atSite k A) := by
  unfold hamiltonian
  apply Commute.sum_left
  intro i _
  exact ((Commute.one_left _).smul_left _).sub_left (bond_comm (next_ne hL i) A)

lemma casimir_expand :
    totalSpinSq L 2 = (∑ i : Fin L, atSite i (sz 2)) * (∑ i, atSite i (sz 2)) +
      (2 : ℂ)⁻¹ • ((∑ i, atSite i (sp 2)) * (∑ i, atSite i (sm 2)) +
        (∑ i, atSite i (sm 2)) * (∑ i, atSite i (sp 2))) := by
  simp only [totalSpinSq, exchange, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul]

lemma ring_comm_casimir (hL : 2 ≤ L) : Commute (hamiltonian L) (totalSpinSq L 2) := by
  rw [casimir_expand]
  exact ((ring_comm hL _).mul_right (ring_comm hL _)).add_right
    ((((ring_comm hL _).mul_right (ring_comm hL _)).add_right
      ((ring_comm hL _).mul_right (ring_comm hL _))).smul_right _)

lemma min_symmetric {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] {T : E →ₗ[ℂ] E} (hs : T.IsSymmetric) :
    ∃ a : ℝ, (∃ w : E, w ≠ 0 ∧ T w = (a : ℂ) • w) ∧
      ∀ w : E, a * ‖w‖ ^ 2 ≤ (⟪T w, w⟫_ℂ).re := by
  let R : {x : E // x ≠ 0} → ℝ := fun x => (⟪T x, x.val⟫_ℂ).re / ‖x.val‖ ^ 2
  have he : Module.End.HasEigenvalue T ((⨅ x, R x : ℝ) : ℂ) :=
    hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  refine ⟨_, ⟨x, hx.2, Module.End.mem_eigenspace_iff.mp hx.1⟩, ?_⟩
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have hb : BddBelow (Set.range R) := by
    refine ⟨-‖T.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (abs_le.mp (T.toContinuousLinearMap.rayleighQuotient_le_norm y.val)).1
  exact (le_div_iff₀ (by positivity : 0 < ‖w‖ ^ 2)).mp (ciInf_le hb ⟨w, hw⟩)

lemma min_sector (hL : 2 ≤ L) (S : ℝ)
    (hs : ∃ v : (Fin L → Fin 2) → ℂ, v ≠ 0 ∧ totalSpinSq L 2 *ᵥ v = ((S * (S+1) : ℝ) : ℂ) • v) :
    ∃ a : ℝ, IsLeast (levelsOfSpin L S) a ∧
      ∀ v : (Fin L → Fin 2) → ℂ,
        totalSpinSq L 2 *ᵥ v = ((S * (S+1) : ℝ) : ℂ) • v →
        a * (v ⬝ᵥ star v).re ≤ (v ⬝ᵥ star (hamiltonian L *ᵥ v)).re := by
  let C := (totalSpinSq L 2).toEuclideanLin
  let H := (hamiltonian L).toEuclideanLin
  let s : ℂ := ((S * (S+1) : ℝ) : ℂ)
  let V := Module.End.eigenspace C s
  have mem (x : EuclideanSpace ℂ (Fin L → Fin 2)) :
      x ∈ V ↔ totalSpinSq L 2 *ᵥ x.ofLp = s • x.ofLp := by
    rw [Module.End.mem_eigenspace_iff]
    exact (WithLp.ofLp_injective 2).eq_iff.symm
  have inv : ∀ x ∈ V, H x ∈ V := by
    intro x hx
    rw [mem] at hx ⊢
    change totalSpinSq L 2 *ᵥ (hamiltonian L *ᵥ x.ofLp) = s • (hamiltonian L *ᵥ x.ofLp)
    rw [mulVec_mulVec, ← (ring_comm_casimir hL).eq, ← mulVec_mulVec, hx, mulVec_smul]
  have nz (v : (Fin L → Fin 2) → ℂ) (hv : v ≠ 0) (hc : totalSpinSq L 2 *ᵥ v = s • v) :
      (⟨WithLp.toLp 2 v, (mem _).mpr hc⟩ : V) ≠ 0 :=
    fun e => hv (congrArg (fun z : V => z.val.ofLp) e)
  have : Nontrivial V := by
    obtain ⟨v, hn, hc⟩ := hs
    exact ⟨_, 0, nz v hn hc⟩
  have hSym : H.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (ring_hermitian hL)
  obtain ⟨a, ⟨x, hn, he⟩, hmin⟩ := min_symmetric (hSym.restrict_invariant inv)
  have hbound (v : (Fin L → Fin 2) → ℂ) (hc : totalSpinSq L 2 *ᵥ v = s • v) :
      a * (v ⬝ᵥ star v).re ≤ (v ⬝ᵥ star (hamiltonian L *ᵥ v)).re := by
    let y : V := ⟨WithLp.toLp 2 v, (mem _).mpr hc⟩
    have hb := hmin y
    have hnrm : (v ⬝ᵥ star v).re = ‖y‖ ^ 2 := by
      change (y.val.ofLp ⬝ᵥ star y.val.ofLp).re = ‖y.val‖ ^ 2
      rw [← EuclideanSpace.inner_eq_star_dotProduct]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) y.val
    rw [hnrm]
    change a * ‖y‖ ^ 2 ≤ (⟪H y.val, y.val⟫_ℂ).re at hb
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hb
    exact hb
  refine ⟨a, ⟨⟨x.val.ofLp, ?_, ?_, (mem _).mp x.property⟩, ?_⟩, hbound⟩
  · exact fun h => hn (Subtype.ext (WithLp.ofLp_injective 2 h))
  · exact congrArg (fun z : V => z.val.ofLp) he
  · rintro b ⟨v, hv, hev, hc⟩
    let y : V := ⟨WithLp.toLp 2 v, (mem _).mpr hc⟩
    have hne : y ≠ 0 := nz v hv hc
    have hy : H.restrict inv y = (b : ℂ) • y :=
      Subtype.ext (WithLp.ofLp_injective 2 hev)
    have hb := hmin y
    rw [hy, inner_smul_left (𝕜 := ℂ) y y (b : ℂ), Complex.conj_ofReal, Complex.re_ofReal_mul] at hb
    have hid : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [hid] at hb
    exact le_of_mul_le_mul_right hb (by positivity)

lemma site_mul (i : Fin L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    atSite i A * atSite i B = atSite i (A * B) := by
  apply Matrix.mulVec_injective
  funext v σ
  simp only [← mulVec_mulVec, site_action, Function.update_self, Function.update_idem,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma onsite (i : Fin L) : exchange 2 i i = (3 / 4 : ℂ) • (1 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) := by
  have h : sz 2 * sz 2 + (2 : ℂ)⁻¹ • (sp 2 * sm 2 + sm 2 * sp 2) =
      (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [sz, sp, sm, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]
  apply Matrix.mulVec_injective
  funext v σ
  have e := congrArg (fun A => (atSite i A *ᵥ v) σ) h
  rw [exchange, site_mul, site_mul, site_mul]
  simp only [site_action, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum] at e ⊢
  simpa [Matrix.one_apply] using e

-- A constant profile commutes with the Casimir and hence preserves singlets.
lemma constant_mode {v : (Fin L → Fin 2) → ℂ} (hc : totalSpinSq L 2 *ᵥ v = 0)
    (r : ℂ) : totalSpinSq L 2 *ᵥ ((∑ i, r • atSite i (sz 2)) *ᵥ v) = 0 := by
  have h : Commute (totalSpinSq L 2) (∑ i : Fin L, atSite i (sz 2)) := by
    unfold totalSpinSq
    apply Commute.sum_left
    intro i _
    apply Commute.sum_left
    intro j _
    by_cases e : i = j
    · subst j
      rw [onsite]
      exact (Commute.one_left _).smul_left _
    exact bond_comm e _
  rw [← Finset.smul_sum, smul_mulVec, mulVec_smul, mulVec_mulVec, h.eq,
    ← mulVec_mulVec, hc, mulVec_zero, smul_zero]

-- The restriction to U identifies U with its real dual.
lemma project {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (pos : ∀ z ∈ U, z ≠ 0 → 0 < B z z) (x : E) :
    ∃ z ∈ U, ∀ y ∈ U, B (x - z) y = 0 := by
  let T : U →ₗ[ℝ] Module.Dual ℝ U :=
    { toFun := fun z => (B z.val).comp U.subtype
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra hn
    exact (pos z z.property (fun h => hn (Subtype.ext h))).ne' (LinearMap.congr_fun hz z)
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.Dual])).mp inj
  obtain ⟨z,hz⟩ := sur ((B x).comp U.subtype)
  refine ⟨z,z.property,fun y hy => ?_⟩
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (LinearMap.congr_fun hz ⟨y,hy⟩).symm

lemma positive_triplet (hL : 2 ≤ L) (a : ℝ) (U : Submodule ℝ ((Fin L → Fin 2) → ℂ))
    (spin : ∀ z ∈ U, totalSpinSq L 2 *ᵥ z = (2 : ℂ) • z) :
    let B := fun x y : (Fin L → Fin 2) → ℂ =>
      ((hamiltonian L *ᵥ y) ⬝ᵥ star x).re - a * (y ⬝ᵥ star x).re
    (∀ z ∈ U, z ≠ 0 → 0 < B z z) →
    (∀ x, x ≠ 0 → totalSpinSq L 2 *ᵥ x = (2 : ℂ) • x →
      (∀ y ∈ U, B x y = 0) → 0 < B x x) →
    ∀ x, x ≠ 0 → totalSpinSq L 2 *ᵥ x = (2 : ℂ) • x → 0 < B x x := by
  intro B pos rest x hx ht
  let F : ((Fin L → Fin 2) → ℂ) →ₗ[ℝ] ((Fin L → Fin 2) → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := B u
          map_add' := by
            intros
            simp only [B, mulVec_add, add_dotProduct, Complex.add_re]
            ring
          map_smul' := by
            intros
            simp [B, mulVec_smul, smul_dotProduct]
            ring }
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro z
        change B (u+v) z = B u z + B v z
        simp only [B, star_add, dotProduct_add, Complex.add_re]
        ring
      map_smul' := by
        intro r u
        apply LinearMap.ext
        intro z
        change B (r • u) z = r • B u z
        simp [B, star_smul, dotProduct_smul]
        ring }
  have symm (u w : (Fin L → Fin 2) → ℂ) : F u w = F w u := by
    have e (p q : (Fin L → Fin 2) → ℂ) : (q ⬝ᵥ star p).re = (p ⬝ᵥ star q).re := by
      have h : q ⬝ᵥ star p = star (p ⬝ᵥ star q) := by
        rw [dotProduct_comm, Matrix.star_dotProduct, dotProduct_comm (star q)]
      rw [h]
      simp
    change B u w = B w u
    have adj : (hamiltonian L *ᵥ w) ⬝ᵥ star u = w ⬝ᵥ star (hamiltonian L *ᵥ u) := by
      rw [star_mulVec, (ring_hermitian hL).eq, dotProduct_comm w,
        dotProduct_comm (hamiltonian L *ᵥ w), dotProduct_mulVec]
    unfold B
    rw [adj, e _ w, e u w]
  obtain ⟨z,hz,ho⟩ := project U F pos x
  by_cases he : x = z
  · exact pos x (he.symm ▸ hz) hx
  have hr : 0 < F (x-z) (x-z) := rest (x-z) (sub_ne_zero.mpr he)
    (by rw [mulVec_sub, ht, spin z hz, smul_sub]) ho
  have hn : 0 ≤ F z z := by
    by_cases h : z = 0
    · simp [h]
    exact (pos z hz h).le
  have hm := ho z hz
  have eq : F x x = F (x-z) (x-z) + F z z := by
    calc
      _ = F ((x-z)+z) ((x-z)+z) := by rw [sub_add_cancel]
      _ = _ := by rw [map_add F, LinearMap.add_apply, map_add, map_add, symm z (x-z), hm,
        zero_add, add_zero]
  change 0 < F x x
  rw [eq]
  exact add_pos_of_pos_of_nonneg hr hn

theorem main : H1 → H2 → type_of% @OMA.S_ferromagnetic_spin_ring_singlet_below_triplet.main := by
  intro h1 h2 L hL hE
  obtain ⟨a,v,ha,hv,hc,he,hr,_,_,hp⟩ := h1 L hL hE
  let m := fun f : Fin L → ℝ => (∑ i, (f i : ℂ) • atSite i (sz 2)) *ᵥ v
  let U : Submodule ℝ ((Fin L → Fin 2) → ℂ) :=
    { carrier := Set.range m
      zero_mem' := ⟨0, by simp [m]⟩
      add_mem' := by
        rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
        exact ⟨f + g, by simp [m, add_smul, Finset.sum_add_distrib, add_mulVec]⟩
      smul_mem' := by
        rintro r _ ⟨f,rfl⟩
        refine ⟨r • f, ?_⟩
        simp only [m, Pi.smul_apply, smul_eq_mul,
          mul_smul, ← Finset.smul_sum, smul_mulVec, Complex.coe_smul] }
  let i : Fin L := ⟨0, by omega⟩
  let f : Fin L → ℝ := fun k => if k = i then 1 else 0
  have hne : m f ≠ 0 := by
    have hji := Ne.symm (next_ne (by omega) i)
    have hh := (hp f).2 ⟨i,finRotate L i,by unfold f; rw [if_pos rfl, if_neg hji]; exact one_ne_zero⟩
    intro h
    change a * (m f ⬝ᵥ star (m f)).re < ((hamiltonian L *ᵥ m f) ⬝ᵥ star (m f)).re at hh
    rw [h] at hh
    simp at hh
  obtain ⟨b,hb,_⟩ := min_sector (by omega : 2 ≤ L) 1
    ⟨m f, hne, by norm_num; exact (hp f).1⟩
  refine ⟨a,b,ha,hb,?_⟩
  obtain ⟨x,hx,hb',ht⟩ := hb.1
  norm_num at ht
  have spin : ∀ z ∈ U, totalSpinSq L 2 *ᵥ z = (2 : ℂ) • z := by
    rintro _ ⟨g,rfl⟩
    exact (hp g).1
  have hh := positive_triplet (by omega : 2 ≤ L) a U spin (by
    rintro _ ⟨g,rfl⟩ hn
    apply sub_pos.mpr
    apply (hp g).2
    by_contra! h
    have hconst : g = fun _ => g i := funext fun j => h j i
    have hs := (hp g).1
    rw [hconst, constant_mode hc] at hs
    apply hn
    rw [hconst]
    exact (smul_eq_zero.mp hs.symm).resolve_left (by norm_num)) (by
    intro y hy hs ho
    exact h2 L hL hE a v ha hv hc he hr y hy hs (fun g => ho _ ⟨g,rfl⟩)) x hx ht
  change 0 < ((hamiltonian L *ᵥ x) ⬝ᵥ star x).re - a * (x ⬝ᵥ star x).re at hh
  rw [hb', smul_dotProduct, smul_eq_mul, Complex.re_ofReal_mul] at hh
  have hn : 0 ≤ (x ⬝ᵥ star x).re := by
    let y : EuclideanSpace ℂ (Fin L → Fin 2) := WithLp.toLp 2 x
    change 0 ≤ (y.ofLp ⬝ᵥ star y.ofLp).re
    rw [← EuclideanSpace.inner_eq_star_dotProduct]
    have e : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [e]
    exact sq_nonneg _
  exact lt_of_mul_lt_mul_right (sub_pos.mp hh) hn

end OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R2
