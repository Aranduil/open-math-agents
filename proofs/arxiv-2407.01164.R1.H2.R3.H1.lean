import OMAReductions.R_arxiv_2407_01164_R1_H2_R3
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2407_01164_R1_H2_R3_H1

private noncomputable def cEntry {B : Type} (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if M i j = 0 then 0 else -Real.cos (Real.pi / (M i j : ℝ))

private lemma cEntry_symm {B : Type} (M : CoxeterMatrix B) (i j : B) :
    cEntry M i j = cEntry M j i := by
  simp only [cEntry, M.symmetric i j]

private lemma cEntry_diag {B : Type} (M : CoxeterMatrix B) (i : B) :
    cEntry M i i = 1 := by
  simp [cEntry, Real.cos_pi]

private noncomputable def cVec {B : Type} (M : CoxeterMatrix B) (i : B) : B → ℝ :=
  fun k => cEntry M i k

private noncomputable def titsEnd {B : Type} (M : CoxeterMatrix B) (i : B) :
    Module.End ℝ (B → ℝ) where
  toFun f k := f k - 2 * cEntry M i k * f i
  map_add' f g := by funext k; simp [Pi.add_apply]; ring
  map_smul' r f := by funext k; simp [Pi.smul_apply]; ring

private lemma titsEnd_apply {B : Type} (M : CoxeterMatrix B) (i : B) (f : B → ℝ) (k : B) :
    titsEnd M i f k = f k - 2 * cEntry M i k * f i := rfl

private lemma titsEnd_mul_self {B : Type} (M : CoxeterMatrix B) (i : B) :
    titsEnd M i * titsEnd M i = 1 := by
  apply LinearMap.ext
  intro f
  funext k
  change titsEnd M i (titsEnd M i f) k = f k
  simp only [titsEnd_apply, cEntry_diag]
  ring

private lemma titsEnd_cVec_other {B : Type} (M : CoxeterMatrix B) (i j : B) :
    titsEnd M i (cVec M j) = (-2 * cEntry M i j) • cVec M i + cVec M j := by
  funext k
  simp only [titsEnd_apply, cVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cEntry_symm M j i]
  ring

private lemma titsEnd_fix {B : Type} (M : CoxeterMatrix B) (i : B) (f : B → ℝ) (hf : f i = 0) :
    titsEnd M i f = f := by
  funext k
  simp [titsEnd_apply, hf]

private lemma titsEnd_isLiftable {B : Type} (M : CoxeterMatrix B) :
    M.IsLiftable (titsEnd M) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one]
    exact titsEnd_mul_self M i
  by_cases hm0 : M i j = 0
  · rw [hm0, pow_zero]
  have hm1 : M i j ≠ 1 := M.off_diagonal i j hij
  have hm2 : 2 ≤ M i j := by omega
  set m : ℕ := M i j
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  set θ : ℝ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
  have hθm : θ * (m : ℝ) = Real.pi := div_mul_cancel₀ Real.pi hm_ne
  have hθ_lt_pi : θ < Real.pi := by nlinarith
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hm0, m, θ]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  let u1 : B → ℝ := Real.sin θ • cVec M i
  let u2 : B → ℝ := Real.cos θ • cVec M i + cVec M j
  let rot : Module.End ℝ (B → ℝ) := titsEnd M i * titsEnd M j
  have hrot_u1 : rot u1 = Real.cos (2 * θ) • u1 + Real.sin (2 * θ) • u2 := by
    change titsEnd M i (titsEnd M j u1) = _
    simp only [u1, u2, map_smul, map_add, titsEnd_cVec_other, cEntry_diag, hc_ij, hc_ji]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (2 : ℝ) * θ = θ + θ by ring, Real.cos_add, Real.sin_add]
    linear_combination (Real.sin θ * cVec M i k) * (Real.sin_sq_add_cos_sq θ)
  have hrot_u2 : rot u2 = (-Real.sin (2 * θ)) • u1 + Real.cos (2 * θ) • u2 := by
    change titsEnd M i (titsEnd M j u2) = _
    simp only [u1, u2, map_smul, map_add, titsEnd_cVec_other, cEntry_diag, hc_ij, hc_ji]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (2 : ℝ) * θ = θ + θ by ring, Real.cos_add, Real.sin_add]
    linear_combination (3 * Real.cos θ * cVec M i k + cVec M j k) * (Real.sin_sq_add_cos_sq θ)
  have hrot_pow : ∀ r : ℕ,
      (rot ^ r) u1 = Real.cos (2 * (r : ℝ) * θ) • u1 + Real.sin (2 * (r : ℝ) * θ) • u2 ∧
      (rot ^ r) u2 = (-Real.sin (2 * (r : ℝ) * θ)) • u1 + Real.cos (2 * (r : ℝ) * θ) • u2 := by
    intro r
    induction r with
    | zero =>
      simp
    | succ r ih =>
      rcases ih with ⟨ih1, ih2⟩
      have hangle : 2 * ((r + 1 : ℕ) : ℝ) * θ = 2 * (r : ℝ) * θ + 2 * θ := by
        push_cast
        ring
      constructor
      · rw [pow_succ', Module.End.mul_apply, ih1, map_add,
          LinearMap.map_smul rot _ u1, LinearMap.map_smul rot _ u2,
          hrot_u1, hrot_u2, hangle, Real.cos_add, Real.sin_add]
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [pow_succ', Module.End.mul_apply, ih2, map_add,
          LinearMap.map_smul rot _ u1, LinearMap.map_smul rot _ u2,
          hrot_u1, hrot_u2, hangle, Real.cos_add, Real.sin_add]
        funext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have hm_angle : 2 * (m : ℝ) * θ = 2 * Real.pi := by
    calc 2 * (m : ℝ) * θ = 2 * (θ * (m : ℝ)) := by ring
      _ = 2 * Real.pi := by rw [hθm]
  have hF_u1 : (rot ^ m) u1 = u1 := by
    rw [(hrot_pow m).1, hm_angle, Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul, add_zero]
  have hF_u2 : (rot ^ m) u2 = u2 := by
    rw [(hrot_pow m).2, hm_angle, Real.cos_two_pi, Real.sin_two_pi, neg_zero, zero_smul, one_smul, zero_add]
  have hF_ci : (rot ^ m) (cVec M i) = cVec M i := by
    have h1 : Real.sin θ • (rot ^ m) (cVec M i) = Real.sin θ • cVec M i := by
      simpa only [u1, map_smul] using hF_u1
    funext k
    have hk := congrFun h1 k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    exact mul_left_cancel₀ hsin_ne hk
  have hF_cj : (rot ^ m) (cVec M j) = cVec M j := by
    have h2 : Real.cos θ • (rot ^ m) (cVec M i) + (rot ^ m) (cVec M j) =
        Real.cos θ • cVec M i + cVec M j := by
      simpa only [u2, map_add, map_smul] using hF_u2
    rw [hF_ci] at h2
    exact add_left_cancel h2
  apply LinearMap.ext
  intro f
  change (rot ^ m) f = f
  let d : ℝ := 1 - cEntry M i j ^ 2
  have hd_eq : d = Real.sin θ ^ 2 := by
    dsimp only [d]
    rw [hc_ij]
    linear_combination -Real.sin_sq_add_cos_sq θ
  have hd_ne : d ≠ 0 := by
    rw [hd_eq]
    exact pow_ne_zero 2 hsin_ne
  let α : ℝ := f i - cEntry M i j * f j
  let β : ℝ := f j - cEntry M i j * f i
  let z : B → ℝ := d • f - α • cVec M i - β • cVec M j
  have hzi : z i = 0 := by
    simp only [z, d, α, β, cVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cEntry_diag, cEntry_symm M j i]
    ring
  have hzj : z j = 0 := by
    simp only [z, d, α, β, cVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cEntry_diag]
    ring
  have hrot_z : rot z = z := by
    change titsEnd M i (titsEnd M j z) = z
    rw [titsEnd_fix M j z hzj, titsEnd_fix M i z hzi]
  have hpow_z : ∀ r : ℕ, (rot ^ r) z = z := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Module.End.mul_apply, hrot_z, ih]
  have hFz : (rot ^ m) z = z := hpow_z m
  have hFz_exp : d • (rot ^ m) f - α • (rot ^ m) (cVec M i) - β • (rot ^ m) (cVec M j) =
      d • f - α • cVec M i - β • cVec M j := by
    simpa only [z, map_sub, map_smul] using hFz
  rw [hF_ci, hF_cj] at hFz_exp
  have hdf : d • (rot ^ m) f = d • f :=
    sub_left_inj.mp (sub_left_inj.mp hFz_exp)
  funext k
  have hk := congrFun hdf k
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  exact mul_left_cancel₀ hd_ne hk

theorem finite_rank_of_fg : OMA.R_arxiv_2407_01164_R1_H2_R3.H1 := by
  intro W _ hfg hcox
  classical
  rcases hcox.nonempty_system with ⟨B, M, ⟨cs⟩⟩
  rcases hfg with ⟨S, hS⟩
  let wordOf : W → List B := fun w => Classical.choose (cs.wordProd_surjective w)
  have hword : ∀ w : W, cs.wordProd (wordOf w) = w :=
    fun w => Classical.choose_spec (cs.wordProd_surjective w)
  let J : Finset B := S.biUnion (fun w => (wordOf w).toFinset)
  let ρ : W →* Module.End ℝ (B → ℝ) := cs.lift ⟨titsEnd M, titsEnd_isLiftable M⟩
  have hρ_simple : ∀ i : B, ρ (cs.simple i) = titsEnd M i :=
    fun i => cs.lift_apply_simple (titsEnd_isLiftable M) i
  have hmem_J : ∀ b : B, b ∈ J := by
    intro b
    by_contra hb
    let eb : B → ℝ := fun k => if k = b then 1 else 0
    have heb_b : eb b = 1 := by simp [eb]
    have hfix_J : ∀ i ∈ J, ρ (cs.simple i) eb = eb := by
      intro i hi
      rw [hρ_simple]
      apply titsEnd_fix
      have hne : i ≠ b := fun h => hb (h ▸ hi)
      simp [eb, hne]
    have hfix_word : ∀ ω : List B, (∀ i ∈ ω, i ∈ J) → ρ (cs.wordProd ω) eb = eb := by
      intro ω hω
      induction ω with
      | nil =>
        rw [cs.wordProd_nil, map_one]
        rfl
      | cons i ω ih =>
        rw [cs.wordProd_cons, map_mul, Module.End.mul_apply,
          ih (fun x hx => hω x (List.mem_cons_of_mem i hx)),
          hfix_J i (hω i List.mem_cons_self)]
    have hfix_S : ∀ w ∈ S, ρ w eb = eb := by
      intro w hw
      rw [← hword w]
      apply hfix_word
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hi⟩
    have hfix_all : ∀ w : W, ρ w eb = eb := by
      intro w
      have hw : w ∈ Subgroup.closure (S : Set W) := hS.symm ▸ Subgroup.mem_top w
      refine Subgroup.closure_induction (p := fun x _ => ρ x eb = eb) ?_ ?_ ?_ ?_ hw
      · intro x hx
        exact hfix_S x hx
      · rw [map_one]
        rfl
      · intro x y _ _ hx hy
        rw [map_mul, Module.End.mul_apply, hy, hx]
      · intro x _ hx
        calc ρ x⁻¹ eb
            = ρ x⁻¹ (ρ x eb) := congrArg (ρ x⁻¹) hx.symm
          _ = (ρ x⁻¹ * ρ x) eb := rfl
          _ = ρ (x⁻¹ * x) eb := by rw [← map_mul]
          _ = eb := by simp
    have hsb : ρ (cs.simple b) eb = eb := hfix_all (cs.simple b)
    rw [hρ_simple] at hsb
    have eval_b := congrFun hsb b
    rw [titsEnd_apply, heb_b, cEntry_diag] at eval_b
    norm_num at eval_b
  have huniv : (Set.univ : Set B) ⊆ (J : Set B) := fun b _ => hmem_J b
  have hfinB : Finite B := Set.finite_univ_iff.mp (J.finite_toSet.subset huniv)
  exact ⟨B, hfinB, M, ⟨cs⟩⟩

end OMA.P_arxiv_2407_01164_R1_H2_R3_H1

theorem OMA.solution : OMA.R_arxiv_2407_01164_R1_H2_R3.H1 :=
  OMA.P_arxiv_2407_01164_R1_H2_R3_H1.finite_rank_of_fg
