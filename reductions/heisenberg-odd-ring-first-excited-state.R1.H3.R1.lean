import OMAReductions.R_heisenberg_odd_ring_first_excited_state_R1

/-!
A split of the ground level step for odd rings of half-integer spins, by total spin.

Write d = 2s + 1 and let g be the least level. H1 bounds the total spin S of every ground vector by
4S(S + 1) < N(N − 1)(d − 1). H2 concerns only the sector of magnetization 1/2, and H3 only the sector
of magnetization 3/2 and only total spins inside the bound of H1.
The reduction itself uses the total spin operators and the flip that reverses the basis of every
site. They show that a level with no vector of magnetization 3/2 has exactly twice the
dimension of its part of magnetization 1/2. The split does not decide the ground degeneracy.
H1 and H3 together also force total spin 1/2 on the ground level, which the parent step does not ask.
For d = 2 the bound of H1 excludes only the largest total spin N/2.

The lemmas on one-site matrices, on commutation with the total spin and on the total spin square
are adapted from the proof of step R1.H2 in this library.
-/

namespace OMA.R_heisenberg_odd_ring_first_excited_state_R1_H3_R1

open OMA.S_heisenberg_odd_ring_first_excited_state Matrix
open scoped ComplexOrder

/-- For odd N ≥ 7 and even d ≥ 2 there is a least level, and every nonzero vector in its eigenspace that
is an eigenvector of the squared total spin, with real eigenvalue c, satisfies 4c < N(N − 1)(d − 1). -/
def H1 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
    (∃ g : ℝ, IsLeast (levels N d) g) ∧
    ∀ g : ℝ, IsLeast (levels N d) g → ∀ (c : ℝ) (v : (Fin N → Fin d) → ℂ), v ≠ 0 →
      hamiltonian N d *ᵥ v = (g : ℂ) • v → totalSpinSq N d *ᵥ v = (c : ℂ) • v →
      4 * c < N * ((N : ℝ) - 1) * ((d : ℝ) - 1)

/-- For odd N ≥ 7 and even d ≥ 2, the vectors of magnetization 1/2 in the eigenspace of the least level
form a space of dimension two. -/
def H2 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d → ∀ g : ℝ, IsLeast (levels N d) g →
    Module.finrank ℂ (↥(Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (g : ℂ) ⊓
      Module.End.eigenspace (Matrix.toLin' (∑ i : Fin N, atSite i (sz d))) (1 / 2))) = 2

/-- For odd N ≥ 7 and even d ≥ 2, the eigenspace of the least level contains no nonzero vector of
magnetization 3/2 that is an eigenvector of the squared total spin with a real eigenvalue c such that
4c < N(N − 1)(d − 1). -/
def H3 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d → ∀ g : ℝ, IsLeast (levels N d) g →
    ∀ (c : ℝ) (v : (Fin N → Fin d) → ℂ), 4 * c < N * ((N : ℝ) - 1) * ((d : ℝ) - 1) →
      hamiltonian N d *ᵥ v = (g : ℂ) • v → totalSpinSq N d *ᵥ v = (c : ℂ) • v →
      (∑ i : Fin N, atSite i (sz d)) *ᵥ v = (3 / 2 : ℂ) • v → v = 0

section Sites

variable {N d : ℕ}

lemma atSite_mulVec (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (atSite i A *ᵥ v) σ = ∑ c, A (σ i) c * v (Function.update σ i c) := by
  symm
  refine Fintype.sum_of_injective (fun c => Function.update σ i c) (Function.update_injective σ i) _ _ ?_ ?_
  · intro ρ hρ
    have : ¬ ∀ k, k ≠ i → σ k = ρ k := fun h => hρ ⟨ρ i, by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, h k hk]⟩
    simp [atSite, this]
  · intro c
    have : ∀ k, k ≠ i → σ k = Function.update σ i c k := fun k hk => by simp [hk]
    simp only [atSite, of_apply]
    rw [if_pos this, Function.update_self]

lemma ext_vec {A B : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} (h : ∀ v σ, (A *ᵥ v) σ = (B *ᵥ v) σ) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => funext (h v))

lemma atSite_mul (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) : atSite i A * atSite i B = atSite i (A * B) := by
  refine ext_vec fun v σ => ?_
  rw [← mulVec_mulVec, atSite_mulVec, atSite_mulVec]
  simp only [atSite_mulVec, Function.update_self, Function.update_idem, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma atSite_comm {i j : Fin N} (h : i ≠ j) (A B : Matrix (Fin d) (Fin d) ℂ) :
    atSite i A * atSite j B = atSite j B * atSite i A := by
  refine ext_vec fun v σ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, atSite_mulVec, atSite_mulVec]
  simp only [atSite_mulVec, Function.update_of_ne h, Function.update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Function.update_comm h]
  ring

lemma atSite_sub (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) : atSite i (A - B) = atSite i A - atSite i B := by
  ext σ τ
  simp only [atSite, of_apply, Matrix.sub_apply]
  split_ifs <;> simp

lemma atSite_smul (i : Fin N) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : atSite i (c • A) = c • atSite i A := by
  ext σ τ
  simp only [atSite, of_apply, Matrix.smul_apply]
  split_ifs <;> simp

lemma atSite_zero (i : Fin N) : atSite i (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  ext σ τ
  simp [atSite]

lemma atSite_star (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) :
    (atSite i A)ᴴ = atSite i Aᴴ := by
  ext x y
  simp only [conjTranspose_apply, atSite, of_apply]
  have ht : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
    ⟨fun H k h => (H k h).symm, fun H k h => (H k h).symm⟩
  simp only [ht]
  split <;> simp

lemma sp_sq (d : ℕ) : sm d * sp d =
    diagonal (fun a : Fin d => (a.val : ℂ) * (d - (a.val : ℂ))) := by
  ext a b
  simp only [Matrix.mul_apply, sm, conjTranspose_apply, sp, of_apply, diagonal_apply]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    by_cases ha : a.val = 0
    · simp [ha]
    let c : Fin d := ⟨a.val - 1, by omega⟩
    rw [Finset.sum_eq_single c]
    · rw [if_pos (show a.val = c.val + 1 by dsimp [c]; omega)]
      have he := Real.sq_sqrt (show 0 ≤ (a.val : ℝ) * (d - (a.val : ℝ)) from
        mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast a.isLt.le)))
      rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, he]
      push_cast
      rfl
    · intro x _ hx
      have he : a.val ≠ x.val + 1 := fun h => hx (Fin.ext (by dsimp [c]; omega))
      simp [he]
    · simp
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs <;> simp
    omega

lemma sm_sq (d : ℕ) : sp d * sm d =
    diagonal (fun a : Fin d => ((a.val : ℂ) + 1) * (d - 1 - (a.val : ℂ))) := by
  ext a b
  simp only [Matrix.mul_apply, sm, conjTranspose_apply, sp, of_apply, diagonal_apply]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    by_cases ha : a.val + 1 < d
    · let c : Fin d := ⟨a.val + 1, ha⟩
      rw [Finset.sum_eq_single c]
      · rw [if_pos (show c.val = a.val + 1 from rfl)]
        have he := Real.sq_sqrt (show 0 ≤ (c.val : ℝ) * (d - (c.val : ℝ)) from
          mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast c.isLt.le)))
        rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, he]
        dsimp [c]
        push_cast
        ring
      · intro x _ hx
        have he : x.val ≠ a.val + 1 := fun h => hx (Fin.ext h)
        simp [he]
      · simp
    · have he : ∀ x : Fin d, x.val ≠ a.val + 1 := by intro x; omega
      have h : (d : ℂ) = a.val + 1 := by exact_mod_cast (show d = a.val + 1 by omega)
      simp [he, h]
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs <;> simp
    omega

lemma tot_site (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (∑ k : Fin N, atSite k A) * atSite i B = atSite i B * (∑ k : Fin N, atSite k A) + atSite i (A * B - B * A) := by
  rw [← sub_eq_iff_eq_add', Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [atSite_mul, atSite_mul, atSite_sub]
  · intro j _ hj
    rw [atSite_comm hj, sub_self]
  · simp

lemma tot_tot (A B : Matrix (Fin d) (Fin d) ℂ) : (∑ k : Fin N, atSite k A) * (∑ k : Fin N, atSite k B) = (∑ k : Fin N, atSite k B) * (∑ k : Fin N, atSite k A) + (∑ k : Fin N, atSite k (A * B - B * A)) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => tot_site i A B

lemma tot_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : (∑ k : Fin N, atSite k (c • A)) = c • (∑ k : Fin N, atSite k A) := by
  simp only [atSite_smul, Finset.smul_sum]

lemma zp : sz d * sp d - sp d * sz d = (1 : ℂ) • sp d := by
  ext a b
  simp only [sz, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, sp, of_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]; push_cast; ring
  · simp

lemma zm : sz d * sm d - sm d * sz d = (-1 : ℂ) • sm d := by
  ext a b
  simp only [sz, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, sm, conjTranspose_apply, sp, of_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [h]; push_cast; ring
  · simp

lemma pm : sp d * sm d - sm d * sp d = (2 : ℂ) • sz d := by
  rw [sp_sq, sm_sq, sz]
  ext a b
  by_cases h : a = b
  · subst h; simp; ring
  · simp [h]

lemma swap_neg {A B C : Matrix (Fin d) (Fin d) ℂ} {c : ℂ} (h : A * B - B * A = c • C) :
    B * A - A * B = (-c) • C := by rw [← neg_sub, h, neg_smul]

/-- `S_i · S_j` commutes with the three total spin operators. -/
lemma exchange_comm (i j : Fin N) :
    Commute (exchange d i j) ((∑ k : Fin N, atSite k (sz d))) ∧ Commute (exchange d i j) ((∑ k : Fin N, atSite k (sp d))) ∧
      Commute (exchange d i j) ((∑ k : Fin N, atSite k (sm d))) := by
  have key : ∀ (A X Y X' Y' : Matrix (Fin d) (Fin d) ℂ), A * X - X * A = X' → A * Y - Y * A = Y' → 
      (∑ k : Fin N, atSite k A) * (atSite i X * atSite j Y) = atSite i X * atSite j Y * (∑ k : Fin N, atSite k A) +
        (atSite i X' * atSite j Y + atSite i X * atSite j Y') := by
    intro A X Y X' Y' h1 h2
    rw [← mul_assoc, tot_site, h1, add_mul, mul_assoc, tot_site, h2]
    noncomm_ring
  have z0 : sz d * sz d - sz d * sz d = (0 : ℂ) • sz d := by simp
  have p0 : sp d * sp d - sp d * sp d = (0 : ℂ) • sp d := by simp
  have m0 : sm d * sm d - sm d * sm d = (0 : ℂ) • sm d := by simp
  refine ⟨Commute.symm ?_, Commute.symm ?_, Commute.symm ?_⟩
  · change (∑ k : Fin N, atSite k _) * exchange d i j = exchange d i j * (∑ k : Fin N, atSite k _)
    rw [exchange, mul_add, mul_smul_comm, mul_add, key _ _ _ _ _ z0 z0, key _ _ _ _ _ zp zm, key _ _ _ _ _ zm zp]
    simp only [atSite_smul, atSite_zero, zero_smul, zero_mul, mul_zero, smul_mul_assoc, mul_smul_comm, add_mul, smul_add]
    module
  · change (∑ k : Fin N, atSite k _) * exchange d i j = exchange d i j * (∑ k : Fin N, atSite k _)
    rw [exchange, mul_add, mul_smul_comm, mul_add, key _ _ _ _ _ (swap_neg zp) (swap_neg zp), key _ _ _ _ _ p0 pm,
      key _ _ _ _ _ pm p0]
    simp only [atSite_smul, atSite_zero, zero_smul, zero_mul, mul_zero, smul_mul_assoc, mul_smul_comm, add_mul, smul_add]
    module
  · change (∑ k : Fin N, atSite k _) * exchange d i j = exchange d i j * (∑ k : Fin N, atSite k _)
    rw [exchange, mul_add, mul_smul_comm, mul_add, key _ _ _ _ _ (swap_neg zm) (swap_neg zm),
      key _ _ _ _ _ (swap_neg pm) m0, key _ _ _ _ _ m0 (swap_neg pm)]
    simp only [atSite_smul, atSite_zero, zero_smul, zero_mul, mul_zero, smul_mul_assoc, mul_smul_comm, add_mul, smul_add]
    module
lemma casimir : totalSpinSq N d = (∑ k : Fin N, atSite k (sz d)) * (∑ k : Fin N, atSite k (sz d)) +
    (2 : ℂ)⁻¹ • ((∑ k : Fin N, atSite k (sp d)) * (∑ k : Fin N, atSite k (sm d)) + (∑ k : Fin N, atSite k (sm d)) * (∑ k : Fin N, atSite k (sp d))) := by
  have e : ∀ A B : Matrix (Fin d) (Fin d) ℂ, (∑ k : Fin N, atSite k A) * (∑ k : Fin N, atSite k B) = ∑ i, ∑ j, atSite i A * atSite j B := fun A B => by
    exact Finset.sum_mul_sum _ _ _ _
  simp only [totalSpinSq, exchange, e, Finset.sum_add_distrib, Finset.smul_sum, smul_add]

lemma mem_eig {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} {c : ℂ} {x : n → ℂ} :
    x ∈ Module.End.eigenspace (Matrix.toLin' X) c ↔ X *ᵥ x = c • x := by
  rw [Module.End.mem_eigenspace_iff, toLin'_apply]

lemma eig_comm {n : Type*} [Fintype n] [DecidableEq n] {X A : Matrix n n ℂ} (h : Commute X A) {c : ℂ} {x : n → ℂ}
    (hx : x ∈ Module.End.eigenspace (Matrix.toLin' X) c) : A *ᵥ x ∈ Module.End.eigenspace (Matrix.toLin' X) c := by
  rw [mem_eig] at hx ⊢
  rw [mulVec_mulVec, h.eq, ← mulVec_mulVec, hx, mulVec_smul]

lemma tot_star (A : Matrix (Fin d) (Fin d) ℂ) :
    (∑ k : Fin N, atSite k A)ᴴ = ∑ k : Fin N, atSite k Aᴴ := by
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => atSite_star k A

lemma sz_star : (sz d)ᴴ = sz d := by
  rw [sz, diagonal_conjTranspose]
  congr 1
  funext a
  have h : ((d : ℂ) - 1) / 2 - (a.val : ℂ) = (((d : ℝ) - 1) / 2 - (a.val : ℝ) : ℝ) := by push_cast; ring
  rw [Pi.star_apply, h, Complex.star_def, Complex.conj_ofReal]

lemma spin_star : (totalSpinSq N d)ᴴ = totalSpinSq N d := by
  have h : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [casimir, conjTranspose_add, conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, tot_star, tot_star, tot_star, sz_star, h, Complex.star_def, Complex.conj_ofReal]
  simp only [sm, conjTranspose_conjTranspose]

lemma ham_comm (N d : ℕ) :
    Commute (hamiltonian N d) (∑ k : Fin N, atSite k (sz d)) ∧
    Commute (hamiltonian N d) (∑ k : Fin N, atSite k (sp d)) ∧
      Commute (hamiltonian N d) (∑ k : Fin N, atSite k (sm d)) := by
  unfold hamiltonian
  exact ⟨(Commute.sum_left _ _ _ fun i _ => (exchange_comm i _).1).smul_left _,
    (Commute.sum_left _ _ _ fun i _ => (exchange_comm i _).2.1).smul_left _,
    (Commute.sum_left _ _ _ fun i _ => (exchange_comm i _).2.2).smul_left _⟩

lemma ham_spin (N d : ℕ) : Commute (hamiltonian N d) (totalSpinSq N d) := by
  obtain ⟨h1, h2, h3⟩ := ham_comm N d
  rw [casimir]
  exact (h1.mul_right h1).add_right (((h2.mul_right h3).add_right (h3.mul_right h2)).smul_right _)

lemma spin_z (N d : ℕ) : Commute (totalSpinSq N d) (∑ k : Fin N, atSite k (sz d)) := by
  unfold totalSpinSq
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => (exchange_comm i j).1

lemma z_apply (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    ((∑ k : Fin N, atSite k (sz d)) *ᵥ v) σ =
      ((N : ℂ) * (((d : ℂ) - 1) / 2) - ((∑ i, (σ i).val : ℕ) : ℂ)) * v σ := by
  rw [sum_mulVec, Finset.sum_apply]
  have h (k : Fin N) : (atSite k (sz d) *ᵥ v) σ = (((d : ℂ) - 1) / 2 - ((σ k).val : ℂ)) * v σ := by
    rw [atSite_mulVec, Finset.sum_eq_single (σ k)]
    · rw [sz, diagonal_apply_eq, Function.update_eq_self]
    · intro c _ hc
      rw [sz, diagonal_apply_ne _ hc.symm, zero_mul]
    · simp
  simp_rw [h, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp

/-- Cutting an eigenvector of the Hamiltonian down to one value of the index sum keeps the eigenvalue equation. -/
lemma ham_slice (v : (Fin N → Fin d) → ℂ) (g : ℂ) (n : ℕ) (hv : hamiltonian N d *ᵥ v = g • v) :
    hamiltonian N d *ᵥ (fun σ => if (∑ i, (σ i).val) = n then v σ else 0) =
      g • fun σ => if (∑ i, (σ i).val) = n then v σ else 0 := by
  have hz (σ τ : Fin N → Fin d) (h : (∑ i, (σ i).val) ≠ ∑ i, (τ i).val) : hamiltonian N d σ τ = 0 := by
    have h1 := congrFun (congrArg (fun X => X *ᵥ Pi.single τ (1 : ℂ)) (ham_comm N d).1.eq) σ
    have h2 : (∑ k : Fin N, atSite k (sz d)) *ᵥ Pi.single τ (1 : ℂ) =
        ((N : ℂ) * (((d : ℂ) - 1) / 2) - ((∑ i, (τ i).val : ℕ) : ℂ)) • Pi.single τ (1 : ℂ) := by
      funext ρ
      rw [z_apply, Pi.smul_apply, smul_eq_mul]
      by_cases he : ρ = τ
      · rw [he]
      · rw [Pi.single_eq_of_ne he, mul_zero, mul_zero]
    simp only [← mulVec_mulVec] at h1
    rw [h2, mulVec_smul, z_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one] at h1
    have h3 : (((∑ i, (σ i).val : ℕ) : ℂ) - ((∑ i, (τ i).val : ℕ) : ℂ)) * hamiltonian N d σ τ = 0 := by
      have h4 : (hamiltonian N d).col τ σ = hamiltonian N d σ τ := rfl
      rw [h4] at h1
      linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))
  funext σ
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hs : (∑ i, (σ i).val) = n
  · rw [if_pos hs]
    refine Eq.trans ?_ (congrFun hv σ)
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases ht : (∑ i, (τ i).val) = n
    · simp only [if_pos ht]
    · have := hz σ τ (by rw [hs]; exact fun h => ht h.symm)
      simp only [this, zero_mul]
  · rw [if_neg hs, mul_zero]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases ht : (∑ i, (τ i).val) = n
    · have := hz σ τ (by rw [ht]; exact hs)
      simp only [this, zero_mul]
    · simp only [if_neg ht, mul_zero]

/-- Reversing the basis at every site carries a one-site matrix to its reversed matrix. -/
lemma flip_site (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) (v : (Fin N → Fin d) → ℂ) :
    (fun σ => (atSite i A *ᵥ v) fun k => (σ k).rev) =
      atSite i (A.submatrix Fin.rev Fin.rev) *ᵥ fun σ => v fun k => (σ k).rev := by
  funext σ
  rw [atSite_mulVec, atSite_mulVec, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [submatrix_apply, Fin.revPerm_apply]
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Function.update_of_ne hk]

lemma rev_cast (a : Fin d) : ((a.rev.val : ℕ) : ℂ) = (d : ℂ) - 1 - (a.val : ℂ) := by
  rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring

lemma rev_sz : (sz d).submatrix Fin.rev Fin.rev = (-1 : ℂ) • sz d := by
  ext a b
  rw [submatrix_apply, Matrix.smul_apply, sz, diagonal_apply, diagonal_apply]
  by_cases h : a = b
  · rw [if_pos h, if_pos (congrArg Fin.rev h), rev_cast, smul_eq_mul]; ring
  · rw [if_neg h, if_neg (fun he => h (Fin.rev_injective he)), smul_zero]

lemma rev_sp : (sp d).submatrix Fin.rev Fin.rev = sm d := by
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [submatrix_apply, sm, conjTranspose_apply, sp, of_apply, Fin.val_rev]
  by_cases h : a.val = b.val + 1
  · rw [if_pos h, if_pos (by omega), Complex.star_def, Complex.conj_ofReal]
    congr 2
    rw [Nat.cast_sub (by omega), h]; push_cast; ring
  · rw [if_neg h, if_neg (by omega), star_zero]

lemma rev_sm : (sm d).submatrix Fin.rev Fin.rev = sp d := by
  rw [← rev_sp, submatrix_submatrix]
  ext a b
  simp

lemma flip_z (v : (Fin N → Fin d) → ℂ) (c : ℂ) (hv : (∑ k : Fin N, atSite k (sz d)) *ᵥ v = c • v) :
    (∑ k : Fin N, atSite k (sz d)) *ᵥ (fun σ => v fun k => (σ k).rev) =
      (-c) • fun σ => v fun k => (σ k).rev := by
  have h : (fun σ => ((∑ k : Fin N, atSite k (sz d)) *ᵥ v) fun k => (σ k).rev) =
      (-1 : ℂ) • ((∑ k : Fin N, atSite k (sz d)) *ᵥ fun σ => v fun k => (σ k).rev) := by
    rw [sum_mulVec, sum_mulVec, Finset.smul_sum]
    funext σ
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congrFun (flip_site i (sz d) v) σ
    rw [rev_sz, atSite_smul, smul_mulVec] at h1
    exact h1
  rw [hv] at h
  rw [neg_smul, eq_neg_iff_add_eq_zero]
  have h2 : (fun σ : Fin N → Fin d => (c • v) fun k => (σ k).rev) = c • fun σ => v fun k => (σ k).rev := rfl
  rw [← h2, h, neg_one_smul, add_neg_cancel]

lemma flip_pair (i j : Fin N) (A B A' B' : Matrix (Fin d) (Fin d) ℂ) (v : (Fin N → Fin d) → ℂ)
    (hA : A.submatrix Fin.rev Fin.rev = A') (hB : B.submatrix Fin.rev Fin.rev = B') :
    (fun σ => ((atSite i A * atSite j B) *ᵥ v) fun k => (σ k).rev) =
      (atSite i A' * atSite j B') *ᵥ fun σ => v fun k => (σ k).rev := by
  rw [← mulVec_mulVec, flip_site, flip_site, hA, hB, mulVec_mulVec]

lemma flip_ham (v : (Fin N → Fin d) → ℂ) (c : ℂ) (hv : hamiltonian N d *ᵥ v = c • v) :
    hamiltonian N d *ᵥ (fun σ => v fun k => (σ k).rev) = c • fun σ => v fun k => (σ k).rev := by
  have h (i j : Fin N) : (fun σ => (exchange d i j *ᵥ v) fun k => (σ k).rev) =
      exchange d i j *ᵥ fun σ => v fun k => (σ k).rev := by
    have h1 := flip_pair i j _ _ _ _ v rev_sz rev_sz
    have h2 := flip_pair i j _ _ _ _ v rev_sp rev_sm
    have h3 := flip_pair i j _ _ _ _ v rev_sm rev_sp
    rw [atSite_smul, atSite_smul, smul_mul_smul_comm, neg_one_mul, neg_neg, one_smul] at h1
    funext σ
    have e1 := congrFun h1 σ
    have e2 := congrFun h2 σ
    have e3 := congrFun h3 σ
    simp only [exchange, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply] at e1 e2 e3 ⊢
    rw [e1, e2, e3, add_comm ((atSite i (sm d) * atSite j (sp d)) *ᵥ _ <| σ)]
  funext σ
  have h1 := congrFun hv fun k => (σ k).rev
  rw [Pi.smul_apply] at h1 ⊢
  rw [← h1]
  simp only [hamiltonian, smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (congrFun (h i _) σ).symm

end Sites

section Glue

variable {N d : ℕ}

lemma dot_self {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

/-- A vector of positive magnetization that the lowering operator kills is zero. -/
lemma lower_zero (v : (Fin N → Fin d) → ℂ) (c : ℝ) (hc : 0 < c)
    (hz : (∑ k : Fin N, atSite k (sz d)) *ᵥ v = (c : ℂ) • v)
    (hm : (∑ k : Fin N, atSite k (sm d)) *ᵥ v = 0) : v = 0 := by
  have h1 := congrArg (fun X => star v ⬝ᵥ (X *ᵥ v)) (tot_tot (N := N) (sp d) (sm d))
  have h2 : (∑ k : Fin N, atSite k (sm d)) = (∑ k : Fin N, atSite k (sp d))ᴴ := by rw [tot_star]; rfl
  simp only [pm, tot_smul, add_mulVec, smul_mulVec, hz, dotProduct_add, dotProduct_smul] at h1
  rw [← mulVec_mulVec, hm, mulVec_zero, dotProduct_zero, h2, dot_self] at h1
  have h3 := dotProduct_star_self_nonneg v
  have h4 := dotProduct_star_self_nonneg ((∑ k : Fin N, atSite k (sp d)) *ᵥ v)
  have h5 : (0 : ℂ) ≤ (2 : ℂ) * c := by
    have : (0 : ℝ) ≤ 2 * c := by linarith
    exact_mod_cast this
  have h6 : (2 : ℂ) • (c : ℂ) • (star v ⬝ᵥ v) = 0 := by
    have h7 : (0 : ℂ) ≤ (2 : ℂ) • (c : ℂ) • (star v ⬝ᵥ v) := by
      rw [smul_smul]; exact mul_nonneg h5 h3
    refine le_antisymm ?_ h7
    rw [h1]; exact le_add_of_nonneg_left h4
  have h8 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [smul_eq_mul, mul_eq_zero, h8, OfNat.ofNat_ne_zero, false_or] at h6
  exact dotProduct_star_self_eq_zero.mp h6

lemma lower_step (v : (Fin N → Fin d) → ℂ) (c : ℂ)
    (hz : (∑ k : Fin N, atSite k (sz d)) *ᵥ v = (c + 1) • v) :
    (∑ k : Fin N, atSite k (sz d)) *ᵥ ((∑ k : Fin N, atSite k (sm d)) *ᵥ v) =
      c • ((∑ k : Fin N, atSite k (sm d)) *ᵥ v) := by
  rw [mulVec_mulVec, tot_tot, zm, tot_smul, add_mulVec, ← mulVec_mulVec, hz, mulVec_smul, smul_mulVec]
  module

/-- If the eigenspace for g has no nonzero vector of magnetization 3/2, then it has none of magnetization
3/2 + n for any natural number n. -/
lemma high_zero (g : ℂ) (h0 : ∀ v : (Fin N → Fin d) → ℂ, hamiltonian N d *ᵥ v = g • v →
      (∑ k : Fin N, atSite k (sz d)) *ᵥ v = (3 / 2 : ℂ) • v → v = 0) (n : ℕ) :
    ∀ v : (Fin N → Fin d) → ℂ, hamiltonian N d *ᵥ v = g • v →
      (∑ k : Fin N, atSite k (sz d)) *ᵥ v = (3 / 2 + n : ℂ) • v → v = 0 := by
  induction n with
  | zero => intro v h1 h2; exact h0 v h1 (by simpa using h2)
  | succ n ih =>
    intro v h1 h2
    refine lower_zero v (3 / 2 + (n + 1 : ℕ)) (by positivity) (by rw [h2]; push_cast; rfl) ?_
    refine ih _ ?_ (lower_step v _ (by rw [h2]; push_cast; congr 1; ring))
    rw [mulVec_mulVec, (ham_comm N d).2.2.eq, ← mulVec_mulVec, h1, mulVec_smul]

/-- For N(d − 1) odd, an eigenspace of the Hamiltonian with no nonzero vector of magnetization 3/2 has
twice the dimension of its part of magnetization 1/2. -/
lemma twice (hodd : Odd (N * (d - 1))) (hd : 1 ≤ d) (g : ℂ)
    (h0 : ∀ v : (Fin N → Fin d) → ℂ, hamiltonian N d *ᵥ v = g • v →
      (∑ k : Fin N, atSite k (sz d)) *ᵥ v = (3 / 2 : ℂ) • v → v = 0) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) g) =
      2 * Module.finrank ℂ (↥(Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) g ⊓
        Module.End.eigenspace (Matrix.toLin' (∑ i : Fin N, atSite i (sz d))) (1 / 2))) := by
  obtain ⟨b, hb⟩ := hodd
  have hbC : (N : ℂ) * (((d : ℂ) - 1) / 2) = b + 1 / 2 := by
    have h1 : ((N * (d - 1) : ℕ) : ℂ) = ((2 * b + 1 : ℕ) : ℂ) := by rw [hb]
    rw [Nat.cast_mul, Nat.cast_sub hd] at h1
    push_cast at h1
    linear_combination h1 / 2
  let G := Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) g
  let Z := fun c : ℂ => Module.End.eigenspace (Matrix.toLin' (∑ i : Fin N, atSite i (sz d))) c
  have hslz (v : (Fin N → Fin d) → ℂ) (n : ℕ) (c : ℂ) (hc : (b : ℂ) + 1 / 2 - n = c) :
      (∑ k : Fin N, atSite k (sz d)) *ᵥ (fun σ => if (∑ i, (σ i).val) = n then v σ else 0) =
        c • fun σ => if (∑ i, (σ i).val) = n then v σ else 0 := by
    funext σ
    rw [z_apply, Pi.smul_apply, smul_eq_mul, hbC]
    split_ifs with h
    · rw [h, hc]
    · rw [mul_zero, mul_zero]
  have hsupp (v : (Fin N → Fin d) → ℂ) (hv : hamiltonian N d *ᵥ v = g • v) (σ : Fin N → Fin d)
      (h1 : (∑ i, (σ i).val) ≠ b) (h2 : (∑ i, (σ i).val) ≠ b + 1) : v σ = 0 := by
    have hs := ham_slice v g (∑ i, (σ i).val) hv
    have key : (fun τ => if (∑ i, (τ i).val) = ∑ i, (σ i).val then v τ else 0) = 0 := by
      rcases (by omega : (∑ i, (σ i).val) < b ∨ b + 1 < ∑ i, (σ i).val) with h | h
      · obtain ⟨n, hn⟩ : ∃ n, b = (∑ i, (σ i).val) + 1 + n := ⟨b - (∑ i, (σ i).val) - 1, by omega⟩
        refine high_zero g h0 n _ hs (hslz v _ _ ?_)
        have hn' : (b : ℂ) = ((∑ i, (σ i).val : ℕ) : ℂ) + 1 + n := by exact_mod_cast hn
        rw [hn']; ring
      · obtain ⟨n, hn⟩ : ∃ n, (∑ i, (σ i).val) = b + 2 + n := ⟨(∑ i, (σ i).val) - b - 2, by omega⟩
        have hn' : ((∑ i, (σ i).val : ℕ) : ℂ) = (b : ℂ) + 2 + n := by exact_mod_cast hn
        have h3 := high_zero g h0 n _ (flip_ham _ _ hs) (by
          have h4 := flip_z _ _ (hslz v (∑ i, (σ i).val) _ rfl)
          rw [h4]
          congr 1
          rw [hn']; ring)
        funext τ
        have h5 := congrFun h3 fun k => (τ k).rev
        simpa only [Fin.rev_rev, Pi.zero_apply] using h5
    simpa using congrFun key σ
  have hsup : (G ⊓ Z (1 / 2)) ⊔ (G ⊓ Z (-(1 / 2))) = G := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun v hv => ?_
    have hv' := mem_eig.mp hv
    have he : v = (fun σ => if (∑ i, (σ i).val) = b then v σ else 0) +
        fun σ => if (∑ i, (σ i).val) = b + 1 then v σ else 0 := by
      funext σ
      rw [Pi.add_apply]
      by_cases h1 : (∑ i, (σ i).val) = b
      · rw [if_pos h1, if_neg (by omega), add_zero]
      · by_cases h2 : (∑ i, (σ i).val) = b + 1
        · rw [if_neg h1, if_pos h2, zero_add]
        · rw [if_neg h1, if_neg h2, add_zero, hsupp v hv' σ h1 h2]
    rw [he]
    refine Submodule.add_mem_sup ⟨mem_eig.mpr (ham_slice v g _ hv'), mem_eig.mpr (hslz v _ _ (by ring))⟩
      ⟨mem_eig.mpr (ham_slice v g _ hv'), mem_eig.mpr (hslz v _ _ (by push_cast; ring))⟩
  have hinf : (G ⊓ Z (1 / 2)) ⊓ (G ⊓ Z (-(1 / 2))) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    have h1 := mem_eig.mp hv.1.2
    have h2 := mem_eig.mp hv.2.2
    rw [h1] at h2
    have h3 : (1 : ℂ) • v = 0 := by
      have : ((1 / 2 : ℂ) - (-(1 / 2))) • v = 0 := by rw [sub_smul, h2, sub_self]
      norm_num at this
      rw [this, smul_zero]
    simpa using h3
  let F := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.piCongrRight fun _ : Fin N => (Fin.revPerm : Equiv.Perm (Fin d)))
  have hF (v : (Fin N → Fin d) → ℂ) : F v = fun σ => v fun k => (σ k).rev := rfl
  have hle (c : ℂ) : Module.finrank ℂ (↥(G ⊓ Z c)) ≤ Module.finrank ℂ (↥(G ⊓ Z (-c))) := by
    rw [← LinearEquiv.finrank_map_eq F (G ⊓ Z c)]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_eig.mpr (flip_ham v g (mem_eig.mp hv.1)), mem_eig.mpr (flip_z v c (mem_eig.mp hv.2))⟩
  have heq : Module.finrank ℂ (↥(G ⊓ Z (-(1 / 2)))) = Module.finrank ℂ (↥(G ⊓ Z (1 / 2))) :=
    le_antisymm ((hle (-(1 / 2))).trans (by rw [neg_neg])) (hle (1 / 2))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (G ⊓ Z (1 / 2)) (G ⊓ Z (-(1 / 2)))
  rw [hsup, hinf, finrank_bot, heq] at hdim
  change Module.finrank ℂ G = 2 * Module.finrank ℂ (↥(G ⊓ Z (1 / 2)))
  omega

end Glue

theorem main : H1 → H2 → H3 → OMA.R_heisenberg_odd_ring_first_excited_state_R1.H3 := by
  intro h₁ h₂ h₃ N d hN ho hd he
  obtain ⟨⟨g, hg⟩, hb⟩ := h₁ N d hN ho hd he
  refine ⟨g, hg, ?_⟩
  have hodd : Odd (N * (d - 1)) := ho.mul (Nat.Even.sub_odd (by omega) he odd_one)
  rw [twice hodd (by omega) (g : ℂ) ?_, h₂ N d hN ho hd he g hg]
  intro v hv hz
  by_contra hne
  let U := Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (g : ℂ) ⊓
    Module.End.eigenspace (Matrix.toLin' (∑ i : Fin N, atSite i (sz d))) (3 / 2)
  have hU : ∀ x ∈ U, Matrix.toLin' (totalSpinSq N d) x ∈ U := fun x hx =>
    ⟨eig_comm (ham_spin N d) hx.1, eig_comm (spin_z N d).symm hx.2⟩
  have : Nontrivial U := ⟨⟨⟨v, mem_eig.mpr hv, mem_eig.mpr hz⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' (totalSpinSq N d)).restrict hU)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hx0 : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have hxc : totalSpinSq N d *ᵥ x.val = c • x.val := congrArg Subtype.val hx.apply_eq_smul
  have hreal : ((c.re : ℝ) : ℂ) = c := by
    apply Complex.conj_eq_iff_re.mp
    have h1 : star (totalSpinSq N d *ᵥ x.val) ⬝ᵥ x.val = star x.val ⬝ᵥ (totalSpinSq N d *ᵥ x.val) := by
      rw [star_mulVec, spin_star, dotProduct_mulVec]
    rw [hxc, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    exact mul_right_cancel₀ (fun h => hx0 (dotProduct_star_self_eq_zero.mp h)) h1
  rw [← hreal] at hxc
  have hlt := hb g hg c.re x.val hx0 (mem_eig.mp x.property.1) hxc
  exact hx0 (h₃ N d hN ho hd he g hg c.re x.val hlt (mem_eig.mp x.property.1) hxc (mem_eig.mp x.property.2))

end OMA.R_heisenberg_odd_ring_first_excited_state_R1_H3_R1
