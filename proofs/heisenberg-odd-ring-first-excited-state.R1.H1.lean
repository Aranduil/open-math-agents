import OMAReductions.R_heisenberg_odd_ring_first_excited_state_R1
import Mathlib

-- Step heisenberg-odd-ring-first-excited-state.R1.H1: hypothesis H1 of reduction heisenberg-odd-ring-first-excited-state.R1
-- Credit: @djinyus
-- The three total spin operators commute with the Hamiltonian, the square of the total spin and the shift, so they
-- act on the joint eigenspace. There the Casimir value 15/4 makes S+ and S- injective on every generalized weight
-- space except at the ends 3/2 and -3/2, which leaves four weight spaces of equal dimension.

section

open OMA.S_heisenberg_odd_ring_first_excited_state Matrix Module

namespace SpinQuartets

section Ladder

variable {K : Type*} [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K]

/-- A ladder operator is injective on a generalized weight space unless the Casimir relation vanishes there. -/
lemma ladder (z p m : End ℂ K) (s a b : ℂ) (h : z * p = p * z + s • p)
    (hq : m * p = -((z - a • 1) * (z - b • 1))) {μ : ℂ} (ha : μ ≠ a) (hb : μ ≠ b) :
    finrank ℂ (z.maxGenEigenspace μ) ≤ finrank ℂ (z.maxGenEigenspace (μ + s)) := by
  have sc : SemiconjBy p (z - μ • 1) (z - (μ + s) • 1) := by
    simp [SemiconjBy, mul_sub, sub_mul, h, add_smul, add_mul]
  have mp : ∀ x ∈ z.maxGenEigenspace μ, p x ∈ z.maxGenEigenspace (μ + s) := fun x hx => by
    simp only [End.mem_maxGenEigenspace] at hx ⊢
    refine hx.imp fun k hk => ?_
    rw [← End.mul_apply, ← (sc.pow_right k).eq, End.mul_apply, hk, map_zero]
  have dj : ∀ c, μ ≠ c → ∀ y ∈ z.maxGenEigenspace μ, (z - c • 1) y = 0 → y = 0 := fun c hc y hy h0 =>
    Submodule.disjoint_def.1 (z.disjoint_genEigenspace hc ⊤ 1) y hy (End.mem_genEigenspace_one.2 (sub_eq_zero.1 h0))
  refine LinearMap.finrank_le_finrank_of_injective (f := p.restrict mp) ((injective_iff_map_eq_zero _).2 fun x h0 =>
    Subtype.ext (dj b hb _ x.2 (dj a ha _ (End.mapsTo_maxGenEigenspace_of_comm
      ((Commute.refl z).sub_right ((Commute.one_right z).smul_right b)) μ x.2) ?_)))
  rw [← End.mul_apply, ← neg_eq_zero, ← LinearMap.neg_apply, ← hq, End.mul_apply,
    show p x = 0 from congrArg Subtype.val h0, map_zero]

/-- An `su(2)` module on which the Casimir operator is `15/4` has dimension divisible by four. -/
theorem four_dvd (z p m : End ℂ K) (h1 : z * p = p * z + (1 : ℂ) • p) (h2 : z * m = m * z + (-1 : ℂ) • m)
    (hc : z * z + (2 : ℂ)⁻¹ • (p * m + m * p) = (15 / 4 : ℂ) • 1) (hpm : p * m = m * p + (2 : ℂ) • z) :
    4 ∣ finrank ℂ K := by
  let n : ℂ → ℕ := fun μ => finrank ℂ (z.maxGenEigenspace μ)
  have nr : ∀ μ, n μ = z.charpoly.roots.count μ := fun μ => by
    rw [Polynomial.count_roots]; exact LinearMap.finrank_maxGenEigenspace_eq z μ
  have walk : ∀ s a b μ : ℂ, s ≠ 0 → (∀ x, x ≠ a → x ≠ b → n x ≤ n (x + s)) → n μ ≠ 0 →
      ∃ k : ℕ, μ + k * s = a ∨ μ + k * s = b := by
    intro s a b μ hs st hμ
    by_contra! h
    have hc : ∀ k : ℕ, 0 < n (μ + k * s) := fun k => by
      induction k with
      | zero => simpa [Nat.pos_iff_ne_zero]
      | succ k ih =>
        rw [Nat.cast_succ, add_one_mul, ← add_assoc]
        exact ih.trans_le (st _ (h k).1 (h k).2)
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => μ + k * s) (s := {x | x ∈ z.charpoly.roots})
      (fun x y e => by simpa [hs] using e) (fun k => ?_) (Multiset.finite_toSet _)
    exact Multiset.count_pos.1 (nr _ ▸ hc k)
  have up : ∀ μ, μ ≠ -(5 / 2) → μ ≠ 3 / 2 → n μ ≤ n (μ + 1) := fun _ => ladder z p m 1 _ _ h1 <| by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    linear_combination (norm := module) hc - (1 / 2 : ℂ) • hpm
  have down : ∀ μ, μ ≠ 5 / 2 → μ ≠ -(3 / 2) → n μ ≤ n (μ + -1) := fun _ => ladder z m p (-1) _ _ h2 <| by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    linear_combination (norm := module) hc + (1 / 2 : ℂ) • hpm
  have step : ∀ μ, μ ≠ -(5 / 2) → μ ≠ 3 / 2 → n μ = n (μ + 1) := fun μ a b =>
    (up μ a b).antisymm <| by
      simpa using down (μ + 1) (fun e => b (by linear_combination e)) (fun e => a (by linear_combination e))
  have supp : ∀ μ ∈ z.charpoly.roots, ∃ k < (4 : ℕ), (3 / 2 : ℂ) - k = μ := fun μ hμ => by
    rw [← Multiset.count_ne_zero, ← nr] at hμ
    obtain ⟨k, hk⟩ := walk _ _ _ μ one_ne_zero up hμ
    obtain ⟨l, hl⟩ := walk _ _ _ μ (by norm_num) down hμ
    have := k.cast_nonneg (α := ℝ)
    have := l.cast_nonneg (α := ℝ)
    refine ⟨k, ?_⟩
    rcases hk with hk | hk <;> rcases hl with hl | hl <;>
      have h := congrArg₂ (fun x y : ℂ => (x - y).re) hk hl <;> norm_num at h
    all_goals first
      | exact ⟨by exact_mod_cast (show (k : ℝ) < 4 by linarith), by linear_combination -hk⟩
      | (exfalso; linarith)
  have e : ∀ k < (4 : ℕ), n (3 / 2 - k) = n (3 / 2) := fun k hk => by
    interval_cases k <;> norm_num [step]
  refine ⟨n (3 / 2), ?_⟩
  rw [← LinearMap.charpoly_natDegree z, (IsAlgClosed.splits _).natDegree_eq_card_roots,
    ← Multiset.sum_count_eq_card (s := (Finset.range 4).image fun k : ℕ => (3 / 2 : ℂ) - k) (by simpa using supp),
    Finset.sum_image (fun a _ b _ h => by simpa using h)]
  exact (Finset.sum_congr rfl fun k hk => (nr _).symm.trans (e k (Finset.mem_range.1 hk))).trans (by simp)

end Ladder

section Sites

variable {N d : ℕ}

lemma atSite_mulVec (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (atSite i A *ᵥ v) σ = ∑ c, A (σ i) c * v (Function.update σ i c) := by
  refine (Fintype.sum_of_injective _ (Function.update_injective σ i) _ _ (fun ρ hρ => ?_) fun c => ?_).symm
  · have : ¬∀ k, k ≠ i → σ k = ρ k := fun h =>
      hρ ⟨ρ i, (Function.eq_update_iff.2 ⟨rfl, fun k hk => (h k hk).symm⟩).symm⟩
    simp [atSite, this]
  · simp +contextual [atSite, Function.update_of_ne]

lemma atSite_mul (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) : atSite i A * atSite i B = atSite i (A * B) := by
  refine ext_iff_mulVec.2 fun v => funext fun σ => ?_
  simp only [← mulVec_mulVec, atSite_mulVec, Function.update_self, Function.update_idem, mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma atSite_comm {i j : Fin N} (h : i ≠ j) (A B : Matrix (Fin d) (Fin d) ℂ) :
    atSite i A * atSite j B = atSite j B * atSite i A := by
  refine ext_iff_mulVec.2 fun v => funext fun σ => ?_
  simp only [← mulVec_mulVec, atSite_mulVec, Function.update_of_ne h, Function.update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Function.update_comm h, mul_left_comm]

lemma atSite_sub (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) : atSite i (A - B) = atSite i A - atSite i B := by
  ext σ τ
  simp only [atSite, of_apply, Matrix.sub_apply]
  split_ifs <;> simp

lemma atSite_smul (i : Fin N) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : atSite i (c • A) = c • atSite i A := by
  ext σ τ
  simp [atSite]

lemma atSite_zero (i : Fin N) : atSite i (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  ext σ τ
  simp [atSite]

/-- The total of a one-site matrix. -/
noncomputable def tot (N : ℕ) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ i, atSite i A

lemma tot_site (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) :
    tot N A * atSite i B = atSite i B * tot N A + atSite i (A * B - B * A) := by
  rw [← sub_eq_iff_eq_add', tot, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single i, atSite_mul, atSite_mul, atSite_sub]
  exact fun j hj => by rw [atSite_comm hj, sub_self]

lemma tot_tot (A B : Matrix (Fin d) (Fin d) ℂ) : tot N A * tot N B = tot N B * tot N A + tot N (A * B - B * A) := by
  simp only [tot.eq_1 N B, tot.eq_1 N (A * B - B * A), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, tot_site]

lemma tot_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : tot N (c • A) = c • tot N A := by
  simp only [tot, atSite_smul, Finset.smul_sum]

lemma zpm : sz d * sp d - sp d * sz d = (1 : ℂ) • sp d ∧ sz d * sm d - sm d * sz d = (-1 : ℂ) • sm d := by
  constructor <;> ext a b <;> simp only [sz, sm, sp, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    Matrix.smul_apply, conjTranspose_apply, of_apply, smul_eq_mul] <;> split_ifs with h <;> simp [h] <;> ring

lemma pm : sp d * sm d - sm d * sp d = (2 : ℂ) • sz d := by
  let f (k : ℕ) : ℂ := k * (d - k)
  have sq : ∀ c : Fin d, (Real.sqrt (c.val * (d - c.val)) : ℂ) * Real.sqrt (c.val * (d - c.val)) = f c.val := fun c => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg c.val.cast_nonneg (sub_nonneg.2 (Nat.cast_le.2 c.isLt.le)))]
    push_cast [f]; rfl
  have one : ∀ (g : ℕ → ℂ) (k), (d ≤ k → g k = 0) → ∑ c : Fin d, (if c.val = k then g c else 0) = g k := fun g k h => by
    rw [Fin.sum_univ_eq_sum_range (fun c => if c = k then g c else 0), Finset.sum_ite_eq', ite_eq_left_iff]
    exact fun hk => (h (by simpa using hk)).symm
  ext a b
  simp only [Matrix.sub_apply, mul_apply, Matrix.smul_apply, sz, sm, sp, conjTranspose_apply, of_apply,
    apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal]
  obtain rfl | hab := eq_or_ne a b
  · have e : ∀ c : Fin d, (if a.val = c.val + 1 then f a else 0) = if c.val = a.val - 1 then f a else 0 := fun c => by
      split_ifs <;> first | rfl | omega | simp [f, show a.val = 0 by omega]
    have := a.isLt
    simp only [ite_zero_mul_ite_zero, and_self, sq, e, diagonal_apply_eq]
    rw [one f _ fun h => by simp [f, show a.val + 1 = d by omega], one (fun _ => f a) _ fun h => by omega]
    simp [f]
    ring
  · rw [diagonal_apply_ne _ hab, smul_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero] <;>
      exact fun c _ => by rw [ite_zero_mul_ite_zero, if_neg (by have := Fin.val_ne_iff.2 hab; omega)]

/-- `S_i · S_j` commutes with the three total spin operators. -/
lemma exchange_comm (i j : Fin N) :
    Commute (exchange d i j) (tot N (sz d)) ∧ Commute (exchange d i j) (tot N (sp d)) ∧
      Commute (exchange d i j) (tot N (sm d)) := by
  have key : ∀ A X Y : Matrix (Fin d) (Fin d) ℂ, tot N A * (atSite i X * atSite j Y) = atSite i X * atSite j Y * tot N A +
      (atSite i (A * X - X * A) * atSite j Y + atSite i X * atSite j (A * Y - Y * A)) := fun A X Y => by
    rw [← mul_assoc, tot_site, add_mul, mul_assoc, tot_site]
    noncomm_ring
  refine ⟨Commute.symm ?_, Commute.symm ?_, Commute.symm ?_⟩ <;>
    simp only [commute_iff_eq, exchange, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, key, sub_self, zpm.1, zpm.2,
      pm, ← neg_sub (sz d * sp d), ← neg_sub (sz d * sm d), ← neg_sub (sp d * sm d), ← neg_smul, atSite_zero,
      atSite_smul, zero_mul, mul_zero] <;> module

lemma shift_mulVec (v : (Fin N → Fin d) → ℂ) (τ : Fin N → Fin d) : (shift N d *ᵥ v) τ = v (τ ∘ finRotate N) := by
  simp [mulVec, dotProduct, shift, Equiv.eq_comp_symm]

lemma shift_comm (A : Matrix (Fin d) (Fin d) ℂ) : Commute (shift N d) (tot N A) := by
  refine ext_iff_mulVec.2 fun v => funext fun σ => ?_
  simp only [← mulVec_mulVec, shift_mulVec, tot, sum_mulVec, Finset.sum_apply, atSite_mulVec,
    Function.update_comp_equiv]
  exact Fintype.sum_equiv (finRotate N) _ _ fun i => by simp only [Equiv.symm_apply_apply, Function.comp_apply]

lemma casimir : totalSpinSq N d = tot N (sz d) * tot N (sz d) +
    (2 : ℂ)⁻¹ • (tot N (sp d) * tot N (sm d) + tot N (sm d) * tot N (sp d)) := by
  simp only [totalSpinSq, exchange, tot, Finset.sum_mul_sum, Finset.sum_add_distrib, Finset.smul_sum, smul_add]

end Sites

end SpinQuartets

open SpinQuartets in
theorem OMA.solution : OMA.R_heisenberg_odd_ring_first_excited_state_R1.H1 := by
  intro N d _ _ _ _ q G J B e _
  let V : Submodule ℂ ((Fin N → Fin d) → ℂ) := (G e ⊓ J) ⊓ momentumSpace N d q
  change 4 ∣ finrank ℂ V
  have inv : ∀ A : Matrix (Fin d) (Fin d) ℂ, (∀ i j : Fin N, Commute (exchange d i j) (tot N A)) →
      ∀ v ∈ V, toLin' (tot N A) v ∈ V := fun A h v hv => by
    have es : ∀ X c, Commute X (tot N A) → ∀ w ∈ End.eigenspace (toLin' X) c,
        toLin' (tot N A) w ∈ End.eigenspace (toLin' X) c := fun X c hX w hw =>
      End.mapsTo_genEigenspace_of_comm (hX.map toLinAlgEquiv') c 1 hw
    exact ⟨⟨es _ _ ((Commute.sum_left _ _ _ fun i _ => h i _).smul_left _) _ hv.1.1,
      es _ _ (Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => h i j) _ hv.1.2⟩,
      es _ _ (shift_comm A) _ hv.2⟩
  let R (A) (h : ∀ v ∈ V, toLin' (tot N A) v ∈ V) := (toLin' (tot N A)).restrict h
  have iz := inv _ fun i j => (exchange_comm i j).1
  have ip := inv _ fun i j => (exchange_comm i j).2.1
  have im := inv _ fun i j => (exchange_comm i j).2.2
  have rel : ∀ (A B C : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) a b h, A * B - B * A = c • C →
      R A a * R B b = R B b * R A a + c • R C h :=
    fun A B C c _ _ _ e => LinearMap.ext fun v => Subtype.ext (show tot N A *ᵥ (tot N B *ᵥ v.1) =
        tot N B *ᵥ (tot N A *ᵥ v.1) + c • (tot N C *ᵥ v.1) by
      rw [mulVec_mulVec, mulVec_mulVec, tot_tot, e, tot_smul, add_mulVec, smul_mulVec])
  have cas : R _ iz * R _ iz + (2 : ℂ)⁻¹ • (R _ ip * R _ im + R _ im * R _ ip) = (15 / 4 : ℂ) • 1 := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have h : v.1 ∈ End.eigenspace (toLin' (totalSpinSq N d)) ((15 / 4 : ℝ) : ℂ) := v.2.1.2
    rw [End.mem_eigenspace_iff, toLin'_apply, casimir] at h
    simpa [R, add_mulVec, smul_mulVec, ← mulVec_mulVec] using h
  exact four_dvd (R _ iz) (R _ ip) (R _ im) (rel _ _ _ _ _ _ _ zpm.1) (rel _ _ _ _ _ _ _ zpm.2) cas
    (rel _ _ _ _ _ _ _ pm)

end
