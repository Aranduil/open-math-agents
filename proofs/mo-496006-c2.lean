import OMAStatements.S_mo_496006_c2
import Mathlib

namespace OMA.P_mo_496006_c2

open OMA.S_mo_496006_c2
open scoped BigOperators Matrix ComplexConjugate

/-! ### Part 1: Elementary Gram–Schmidt / Hadamard inequality with equality -/

private noncomputable def ip {N : ℕ} (u v : Fin N → ℂ) : ℂ :=
  ∑ b : Fin N, u b * star (v b)

private noncomputable def nsq {N : ℕ} (u : Fin N → ℂ) : ℝ :=
  ∑ b : Fin N, Complex.normSq (u b)

private lemma nsq_nonneg {N : ℕ} (u : Fin N → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma nsq_eq_zero_iff {N : ℕ} (u : Fin N → ℂ) : nsq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext b
    have hb : Complex.normSq (u b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h b (Finset.mem_univ b)
    exact Complex.normSq_eq_zero.mp hb
  · intro h; subst h; simp [nsq]

private lemma ip_self {N : ℕ} (u : Fin N → ℂ) : ip u u = (nsq u : ℂ) := by
  simp only [ip, nsq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

private lemma ip_symm {N : ℕ} (u v : Fin N → ℂ) : ip u v = star (ip v u) := by
  simp only [ip, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _

private lemma ip_zero_right {N : ℕ} (u : Fin N → ℂ) : ip u 0 = 0 := by simp [ip]

private lemma ip_sub_left {N : ℕ} (u v w : Fin N → ℂ) :
    ip (u - v) w = ip u w - ip v w := by
  simp only [ip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma ip_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Fin N → ℂ) (w : Fin N → ℂ) :
    ip (∑ j ∈ s, g j) w = ∑ j ∈ s, ip (g j) w := by
  simp only [ip, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma ip_smul_left {N : ℕ} (c : ℂ) (u w : Fin N → ℂ) :
    ip (c • u) w = c * ip u w := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma nsq_add_of_ortho {N : ℕ} (u v : Fin N → ℂ) (h : ip u v = 0) :
    nsq (u + v) = nsq u + nsq v := by
  have h1 : ip (u + v) (u + v) = ip u u + ip v v := by
    have hvu : ip v u = 0 := by rw [ip_symm, h, star_zero]
    simp only [ip, Pi.add_apply, add_mul, star_add, mul_add, Finset.sum_add_distrib] at h hvu ⊢
    linear_combination h + hvu
  rw [ip_self, ip_self, ip_self, ← Complex.ofReal_add] at h1
  exact Complex.ofReal_injective h1

private lemma nsq_sum_ortho {N : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Fin N → ℂ) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ip (g i) (g j) = 0) :
    nsq (∑ i ∈ s, g i) = ∑ i ∈ s, nsq (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [nsq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hstep : ip (g a) (∑ i ∈ s, g i) = 0 := by
      rw [ip_symm, ip_sum_left]
      have hz : ∑ i ∈ s, ip (g i) (g a) = 0 :=
        Finset.sum_eq_zero fun i hi =>
          ho i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s)
            (fun heq => ha (heq ▸ hi))
      rw [hz, star_zero]
    rw [nsq_add_of_ortho _ _ hstep, ih fun i hi j hj hij =>
      ho i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

private lemma nsq_smul {N : ℕ} (c : ℂ) (u : Fin N → ℂ) :
    nsq (c • u) = Complex.normSq c * nsq u := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

private noncomputable def gs {N : ℕ} (f : Fin N → Fin N → ℂ) (k : ℕ) : Fin N → ℂ :=
  if hk : k < N then
    f ⟨k, hk⟩ - ∑ j : Fin k,
      (if nsq (gs f j.val) = 0 then 0 else ip (f ⟨k, hk⟩) (gs f j.val) / (nsq (gs f j.val) : ℂ)) •
        gs f j.val
  else 0
termination_by k

private noncomputable def gsCoeff {N : ℕ} (f : Fin N → Fin N → ℂ) (i j : Fin N) : ℂ :=
  if j.val < i.val then
    if nsq (gs f j.val) = 0 then 0 else ip (f i) (gs f j.val) / (nsq (gs f j.val) : ℂ)
  else 0

private lemma gs_eq {N : ℕ} (f : Fin N → Fin N → ℂ) (i : Fin N) :
    gs f i.val = f i - ∑ j : Fin i.val,
      (if nsq (gs f j.val) = 0 then 0 else ip (f i) (gs f j.val) / (nsq (gs f j.val) : ℂ)) •
        gs f j.val := by
  conv_lhs => rw [gs]
  simp only [i.isLt, ↓reduceDIte]

private lemma ip_sum_single_eq {N k : ℕ} (u : Fin k → Fin N → ℂ) (c : Fin k → ℂ) (j : Fin k)
    (hortho : ∀ l : Fin k, l ≠ j → ip (u l) (u j) = 0) :
    ∑ l : Fin k, ip (c l • u l) (u j) = ip (c j • u j) (u j) := by
  refine Finset.sum_eq_single j ?_ (fun habs => absurd (Finset.mem_univ j) habs)
  intro l _ hl
  rw [ip_smul_left, hortho l hl, mul_zero]

private lemma gs_ortho_lt {N : ℕ} (f : Fin N → Fin N → ℂ) :
    ∀ k : ℕ, k < N → ∀ j : ℕ, j < k → ip (gs f k) (gs f j) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk j hjk
    have heq := gs_eq f ⟨k, hk⟩
    rw [heq, ip_sub_left, ip_sum_left]
    let u : Fin k → Fin N → ℂ := fun l => gs f l.val
    let c : Fin k → ℂ := fun l =>
      if nsq (gs f l.val) = 0 then 0 else ip (f ⟨k, hk⟩) (gs f l.val) / (nsq (gs f l.val) : ℂ)
    have hsum : ∑ l : Fin k, ip (c l • u l) (u ⟨j, hjk⟩) = ip (c ⟨j, hjk⟩ • u ⟨j, hjk⟩) (u ⟨j, hjk⟩) :=
      ip_sum_single_eq u c ⟨j, hjk⟩ fun l hl => by
        have hne : l.val ≠ j := fun h => hl (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ip_symm, ih j hjk (by omega) l.val hlt, star_zero]
        · exact ih l.val l.isLt (by omega) j hgt
    rw [show (∑ l : Fin k, ip ((if nsq (gs f l.val) = 0 then 0
          else ip (f ⟨k, hk⟩) (gs f l.val) / (nsq (gs f l.val) : ℂ)) • gs f l.val) (gs f j)) =
          ∑ l : Fin k, ip (c l • u l) (u ⟨j, hjk⟩) from rfl, hsum]
    change ip (f ⟨k, hk⟩) (gs f j) - ip (c ⟨j, hjk⟩ • gs f j) (gs f j) = 0
    rw [ip_smul_left, ip_self]
    by_cases hz : nsq (gs f j) = 0
    · simp only [c, hz, ↓reduceIte, Complex.ofReal_zero, mul_zero, sub_zero]
      have h0 : gs f j = 0 := (nsq_eq_zero_iff _).mp hz
      rw [h0, ip_zero_right]
    · have hzc : (nsq (gs f j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      simp only [c, hz, ↓reduceIte, div_mul_cancel₀ _ hzc, sub_self]

private lemma gs_ortho {N : ℕ} (f : Fin N → Fin N → ℂ) (i j : Fin N) (hij : i ≠ j) :
    ip (gs f i.val) (gs f j.val) = 0 := by
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
  · rw [ip_symm, gs_ortho_lt f j.val j.isLt i.val hlt, star_zero]
  · exact gs_ortho_lt f i.val i.isLt j.val hgt

private lemma gs_pythag {N : ℕ} (f : Fin N → Fin N → ℂ) (i : Fin N) :
    nsq (f i) = nsq (gs f i.val) + ∑ j : Fin i.val,
      if nsq (gs f j.val) = 0 then 0
      else Complex.normSq (ip (f i) (gs f j.val)) / nsq (gs f j.val) := by
  let c : Fin i.val → ℂ := fun j =>
    if nsq (gs f j.val) = 0 then 0 else ip (f i) (gs f j.val) / (nsq (gs f j.val) : ℂ)
  have hf : f i = gs f i.val + ∑ j : Fin i.val, c j • gs f j.val := by
    have := gs_eq f i
    exact (eq_add_of_sub_eq this.symm)
  have ho : ip (gs f i.val) (∑ j : Fin i.val, c j • gs f j.val) = 0 := by
    rw [ip_symm, ip_sum_left]
    rw [Finset.sum_eq_zero fun j _ => by
      rw [ip_smul_left, ip_symm (gs f j.val), gs_ortho_lt f i.val i.isLt j.val j.isLt,
          star_zero, mul_zero], star_zero]
  have hsum : nsq (∑ j : Fin i.val, c j • gs f j.val) =
      ∑ j : Fin i.val, nsq (c j • gs f j.val) :=
    nsq_sum_ortho Finset.univ (fun j => c j • gs f j.val) fun j _ l _ hjl => by
      rw [ip_smul_left, ip_symm, ip_smul_left, ip_symm (gs f l.val)]
      have hne : j.val ≠ l.val := fun h => hjl (Fin.ext h)
      have hz : ip (gs f j.val) (gs f l.val) = 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ip_symm, gs_ortho_lt f l.val (by omega) j.val hlt, star_zero]
        · exact gs_ortho_lt f j.val (by omega) l.val hgt
      rw [hz, star_zero, mul_zero, star_zero, mul_zero]
  conv_lhs => rw [hf]
  rw [nsq_add_of_ortho _ _ ho, hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsq_smul]
  by_cases hz : nsq (gs f j.val) = 0
  · simp [c, hz]
  · simp only [c, hz, ↓reduceIte, map_div₀, Complex.normSq_ofReal]
    field_simp [hz]

private lemma gs_nsq_le {N : ℕ} (f : Fin N → Fin N → ℂ) (i : Fin N) :
    nsq (gs f i.val) ≤ nsq (f i) := by
  rw [gs_pythag f i]
  have hnn : 0 ≤ ∑ j : Fin i.val,
      if nsq (gs f j.val) = 0 then 0
      else Complex.normSq (ip (f i) (gs f j.val)) / nsq (gs f j.val) :=
    Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (Complex.normSq_nonneg _) (nsq_nonneg _)
  linarith

private lemma normSq_det_eq_prod_gs {N : ℕ} (f : Matrix (Fin N) (Fin N) ℂ) :
    Complex.normSq f.det = ∏ i : Fin N, nsq (gs f i.val) := by
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i b => gs f i.val b
  let L : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => if i = j then 1 else gsCoeff f i j
  have hLtri : L.IsLowerTriangular := by
    intro i j hij
    show (if i = j then 1 else gsCoeff f i j) = 0
    have hne : i ≠ j := ne_of_lt hij
    have hnlt : ¬ j.val < i.val := not_lt.mpr (le_of_lt hij)
    simp [hne, gsCoeff, hnlt]
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hLtri]
    simp [L]
  have hfLU : f = L * U := by
    ext i b
    rw [Matrix.mul_apply]
    have hsplit : ∑ j : Fin N, L i j * U j b =
        L i i * U i b + ∑ j ∈ Finset.univ.erase i, L i j * U j b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hsplit]
    have hdiag : L i i * U i b = gs f i.val b := by simp [L, U]
    rw [hdiag]
    have hsum : ∑ j ∈ Finset.univ.erase i, L i j * U j b =
        ∑ j : Fin i.val,
          (if nsq (gs f j.val) = 0 then 0 else ip (f i) (gs f j.val) / (nsq (gs f j.val) : ℂ)) *
            gs f j.val b := by
      have hsub' : ∑ j ∈ Finset.univ.erase i, L i j * U j b =
          ∑ j : Fin N, if j.val < i.val then
            (if nsq (gs f j.val) = 0 then 0 else ip (f i) (gs f j.val) / (nsq (gs f j.val) : ℂ)) *
              gs f j.val b
          else 0 := by
        have h1 : ∀ j ∈ Finset.univ.erase i,
            L i j * U j b = if j.val < i.val then
              (if nsq (gs f j.val) = 0 then 0 else ip (f i) (gs f j.val) / (nsq (gs f j.val) : ℂ)) *
                gs f j.val b else 0 := by
          intro j hj
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp only [L, U, Matrix.of_apply, hne, ↓reduceIte, gsCoeff]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl h1, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        simp
      rw [hsub', ← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.val, lt_trans j.isLt i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro j _; rfl
    rw [hsum]
    have hge := congrFun (gs_eq f i) b
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hge
    linear_combination -hge
  have hdetU : f.det = U.det := by rw [hfLU, Matrix.det_mul, hLdet, one_mul]
  have hUUH : U * Uᴴ = Matrix.diagonal (fun i : Fin N => (nsq (gs f i.val) : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    change ip (gs f i.val) (gs f j.val) = _
    by_cases h : i = j
    · subst h; simp [ip_self]
    · simp [h, gs_ortho f i j h]
  have hd : (Complex.normSq U.det : ℂ) = ∏ i : Fin N, (nsq (gs f i.val) : ℂ) := by
    calc (Complex.normSq U.det : ℂ)
        = U.det * star U.det := by rw [Complex.star_def, Complex.mul_conj]
      _ = U.det * Uᴴ.det := by rw [Matrix.det_conjTranspose]
      _ = (U * Uᴴ).det := (Matrix.det_mul U Uᴴ).symm
      _ = ∏ i : Fin N, (nsq (gs f i.val) : ℂ) := by rw [hUUH, Matrix.det_diagonal]
  rw [hdetU]
  rw [← Complex.ofReal_prod] at hd
  exact Complex.ofReal_injective hd

lemma hadamard_unit_rows {N : ℕ} (f : Matrix (Fin N) (Fin N) ℂ)
    (hunit : ∀ i : Fin N, nsq (f i) = 1) :
    Complex.normSq f.det ≤ 1 ∧
      (Complex.normSq f.det = 1 ↔ ∀ i j : Fin N, i ≠ j → ip (f i) (f j) = 0) := by
  have hle : ∀ i : Fin N, nsq (gs f i.val) ≤ 1 := fun i => by
    calc nsq (gs f i.val) ≤ nsq (f i) := gs_nsq_le f i
      _ = 1 := hunit i
  have hnn : ∀ i : Fin N, 0 ≤ nsq (gs f i.val) := fun i => nsq_nonneg _
  have hprod_le : ∀ s : Finset (Fin N), (∏ j ∈ s, nsq (gs f j.val)) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_le_one₀ (hle a) (Finset.prod_nonneg fun j _ => hnn j) ih
  have hbound : Complex.normSq f.det ≤ 1 := by
    rw [normSq_det_eq_prod_gs]
    exact hprod_le Finset.univ
  refine ⟨hbound, ?_⟩
  constructor
  · intro heq
    rw [normSq_det_eq_prod_gs] at heq
    have hall1 : ∀ i : Fin N, nsq (gs f i.val) = 1 := by
      intro i
      by_contra hne
      have hlt : nsq (gs f i.val) < 1 := lt_of_le_of_ne (hle i) hne
      have hprod_lt : ∏ j : Fin N, nsq (gs f j.val) < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        calc nsq (gs f i.val) * ∏ j ∈ Finset.univ.erase i, nsq (gs f j.val)
            ≤ nsq (gs f i.val) * 1 := mul_le_mul_of_nonneg_left
                (hprod_le (Finset.univ.erase i)) (hnn i)
          _ = nsq (gs f i.val) := mul_one _
          _ < 1 := hlt
      linarith
    have hgs_eq_f : ∀ i : Fin N, gs f i.val = f i := by
      intro i
      have hpy := gs_pythag f i
      rw [hunit i, hall1 i] at hpy
      have hsz : ∑ j : Fin i.val,
          (if nsq (gs f j.val) = 0 then 0
          else Complex.normSq (ip (f i) (gs f j.val)) / nsq (gs f j.val)) = 0 := by linarith
      have hterms : ∀ j : Fin i.val, ip (f i) (gs f j.val) = 0 := by
        intro j
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (Complex.normSq_nonneg _) (nsq_nonneg _))).mp hsz j (Finset.mem_univ j)
        have h1 : nsq (gs f j.val) = 1 := hall1 ⟨j.val, lt_trans j.isLt i.isLt⟩
        rw [h1] at hterm
        simp only [one_ne_zero, ↓reduceIte, div_one, Complex.normSq_eq_zero] at hterm
        exact hterm
      rw [gs_eq f i]
      have hzsum : ∑ j : Fin i.val,
          (if nsq (gs f j.val) = 0 then 0 else ip (f i) (gs f j.val) / (nsq (gs f j.val) : ℂ)) •
            gs f j.val = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hterms j]
      rw [hzsum, sub_zero]
    intro i j hij
    rw [← hgs_eq_f i, ← hgs_eq_f j]
    exact gs_ortho f i j hij
  · intro hortho
    have hgs_eq_f : ∀ k : ℕ, (hk : k < N) → gs f k = f ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        rw [gs_eq f ⟨k, hk⟩]
        have hzsum : ∑ j : Fin k,
            (if nsq (gs f j.val) = 0 then 0
            else ip (f ⟨k, hk⟩) (gs f j.val) / (nsq (gs f j.val) : ℂ)) • gs f j.val = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [ih j.val j.isLt (lt_trans j.isLt hk)]
          have hne : (⟨k, hk⟩ : Fin N) ≠ ⟨j.val, lt_trans j.isLt hk⟩ :=
            fun h => by have := Fin.mk.inj h; omega
          simp [hortho _ _ hne]
        rw [hzsum, sub_zero]
    rw [normSq_det_eq_prod_gs]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hgs_eq_f i.val i.isLt, hunit i]

/-! ### Part 2: Complex DFT matrix `F`, block reduction to `cosineMatrix` and `sineMatrix` -/

private abbrev Idx (m : ℕ) := Fin (m + 1) ⊕ Fin m

private def idxVal (m : ℕ) : Idx m → ℤ
  | Sum.inl i => (i.val : ℤ)
  | Sum.inr j => -((j.val + 1 : ℕ) : ℤ)

def finEquivIdx (m : ℕ) : Fin (2 * m + 1) ≃ Idx m where
  toFun j :=
    if h : m ≤ j.val then Sum.inl ⟨j.val - m, by omega⟩
    else Sum.inr ⟨m - j.val - 1, by omega⟩
  invFun a := match a with
    | Sum.inl i => ⟨m + i.val, by omega⟩
    | Sum.inr j => ⟨m - j.val - 1, by omega⟩
  left_inv j := by
    dsimp only
    split_ifs with h <;> ext <;> dsimp only <;> omega
  right_inv a := by
    cases a with
    | inl i =>
      dsimp only
      have h : m ≤ m + i.val := by omega
      simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    | inr j =>
      dsimp only
      have h : ¬ m ≤ m - j.val - 1 := by omega
      simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega

private lemma idxVal_finEquivIdx (m : ℕ) (j : Fin (2 * m + 1)) :
    idxVal m (finEquivIdx m j) = (j.val : ℤ) - (m : ℤ) := by
  simp only [finEquivIdx, Equiv.coe_fn_mk]
  split_ifs with h <;> simp only [idxVal] <;> omega

noncomputable def Fmat (m : ℕ) (r : ℝ) : Matrix (Idx m) (Idx m) ℂ :=
  fun a b =>
    ((1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (idxVal m a : ℂ) * (idxVal m b : ℂ) * (r : ℂ) /
        ((2 * m + 1 : ℕ) : ℂ))

private noncomputable def Ablk (m : ℕ) (r : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
    else if i.val = 0 ∨ j.val = 0 then Real.sqrt 2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
    else 2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) *
      Real.cos (2 * i.val * j.val * r * Real.pi / ((2 * m + 1 : ℕ) : ℝ))

private noncomputable def Bblk (m : ℕ) (r : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    (-1 : ℝ) ^ (i.val + 1 + (j.val + 1) + 1) * (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) *
      Real.sin (2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
        ((2 * m + 1 : ℕ) : ℝ))

private lemma g_eq_Ablk_Bblk (m : ℕ) (r : ℝ) :
    g (2 * m + 1) r = (Ablk m r).det * (Bblk m r).det := by
  unfold g
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1 - 1) / 2 = m := by omega
  have hA : (cosineMatrix (2 * m + 1) r).det = (Ablk m r).det := by
    rw [← Matrix.det_reindex_self (finCongr h1) (cosineMatrix (2 * m + 1) r)]
    congr 1
  have hB : (sineMatrix (2 * m + 1) r).det = (Bblk m r).det := by
    rw [← Matrix.det_reindex_self (finCongr h2) (sineMatrix (2 * m + 1) r)]
    congr 1
  rw [hA, hB]

private noncomputable def halfSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

private lemma halfSqrt2_sq : halfSqrt2 * halfSqrt2 = (1 / 2 : ℂ) := by
  unfold halfSqrt2
  rw [← Complex.ofReal_mul]
  have h : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [h]; norm_num

private noncomputable def Umat (m : ℕ) : Matrix (Idx m) (Idx m) ℂ
  | Sum.inl i, Sum.inl j =>
    if i.val = 0 ∧ j.val = 0 then 1
    else if i = j then halfSqrt2
    else 0
  | Sum.inl i, Sum.inr j => if i = j.succ then halfSqrt2 else 0
  | Sum.inr i, Sum.inl j => if j = i.succ then halfSqrt2 else 0
  | Sum.inr i, Sum.inr j => if i = j then -halfSqrt2 else 0

private lemma Umat_row_sum (m : ℕ) (a : Idx m) (g : Idx m → ℂ) :
    ∑ c : Idx m, Umat m a c * g c = match a with
      | Sum.inl i => Fin.cases (g (Sum.inl 0)) (fun i' => halfSqrt2 * (g (Sum.inl i'.succ) + g (Sum.inr i'))) i
      | Sum.inr i => halfSqrt2 * (g (Sum.inl i.succ) - g (Sum.inr i)) := by
  have hz : ∀ j : Fin m, (0 : Fin (m + 1)) ≠ j.succ := fun j => (Fin.succ_ne_zero j).symm
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
  cases a with
  | inl i =>
    cases i using Fin.cases with
    | zero => simp [Umat, hz]
    | succ i =>
      simp [Umat, hz, Finset.sum_ite_eq, Finset.sum_ite_eq', Fin.succ_inj]
      ring
  | inr i =>
    simp [Umat, hz, Finset.sum_ite_eq, Finset.sum_ite_eq', Fin.succ_inj]
    ring

private lemma Umat_col_sum (m : ℕ) (b : Idx m) (g : Idx m → ℂ) :
    ∑ d : Idx m, g d * Umat m d b = match b with
      | Sum.inl j => Fin.cases (g (Sum.inl 0)) (fun j' => halfSqrt2 * (g (Sum.inl j'.succ) + g (Sum.inr j'))) j
      | Sum.inr j => halfSqrt2 * (g (Sum.inl j.succ) - g (Sum.inr j)) := by
  have hz : ∀ j : Fin m, (0 : Fin (m + 1)) ≠ j.succ := fun j => (Fin.succ_ne_zero j).symm
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
  cases b with
  | inl j =>
    cases j using Fin.cases with
    | zero => simp [Umat, hz]
    | succ j =>
      simp [Umat, hz, Finset.sum_ite_eq, Finset.sum_ite_eq', Fin.succ_inj]
      ring
  | inr j =>
    simp [Umat, hz, Finset.sum_ite_eq, Finset.sum_ite_eq', Fin.succ_inj]
    ring

private lemma Umat_mul_self (m : ℕ) : Umat m * Umat m = 1 := by
  have hz : ∀ j : Fin m, (0 : Fin (m + 1)) ≠ j.succ := fun j => (Fin.succ_ne_zero j).symm
  ext a b
  rw [Matrix.mul_apply, Umat_row_sum]
  cases a with
  | inl i =>
    cases i using Fin.cases with
    | zero =>
      cases b with
      | inl j => cases j using Fin.cases <;> simp [Umat, Matrix.one_apply, hz, Fin.succ_ne_zero]
      | inr j => simp [Umat, Matrix.one_apply, hz]
    | succ i =>
      cases b with
      | inl j =>
        cases j using Fin.cases with
        | zero => simp [Umat, Matrix.one_apply, hz, Fin.succ_ne_zero]
        | succ j =>
          simp only [Fin.cases_succ, Umat, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Fin.succ_inj, Matrix.one_apply, Sum.inl.injEq]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte]; linear_combination 2 * halfSqrt2_sq
          · simp [h, Ne.symm h]
      | inr j =>
        simp only [Fin.cases_succ, Umat, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte, Fin.succ_inj, Matrix.one_apply, reduceCtorEq]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
  | inr i =>
    cases b with
    | inl j =>
      cases j using Fin.cases with
      | zero => simp [Umat, Matrix.one_apply, hz, Fin.succ_ne_zero]
      | succ j =>
        simp only [Umat, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Fin.succ_inj, Matrix.one_apply, reduceCtorEq]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
    | inr j =>
      simp only [Umat, Matrix.one_apply, Sum.inr.injEq]
      by_cases h : i = j
      · subst h; simp only [↓reduceIte]; linear_combination 2 * halfSqrt2_sq
      · simp [h, Ne.symm h]

private lemma exp_add_exp_neg (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-(θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]; ring

private lemma exp_sub_exp_neg (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-(θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]; ring

private lemma UFU_entry (m : ℕ) (r : ℝ) (a b : Idx m) :
    (Umat m * Fmat m r * Umat m) a b =
      Matrix.fromBlocks
        ((Ablk m r).map Complex.ofReal)
        (0 : Matrix (Fin (m + 1)) (Fin m) ℂ)
        (0 : Matrix (Fin m) (Fin (m + 1)) ℂ)
        (fun i j : Fin m => Complex.I * ((2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          (Real.sin (2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
            ((2 * m + 1 : ℕ) : ℝ)) : ℂ)) a b := by
  have hmul : (Umat m * Fmat m r * Umat m) a b =
      ∑ c : Idx m, ∑ d : Idx m, Umat m a c * Fmat m r c d * Umat m d b := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hmul]
  let c0 : ℂ := ((1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  have hF0l : ∀ d, Fmat m r (Sum.inl 0) d = c0 := by
    intro d; simp [Fmat, idxVal, c0]
  have hF0r : ∀ c, Fmat m r c (Sum.inl 0) = c0 := by
    intro c; simp [Fmat, idxVal, c0]
  have hsqrt2 : halfSqrt2 * 2 = (Real.sqrt 2 : ℂ) := by
    unfold halfSqrt2
    have h : (1 / Real.sqrt 2) * 2 = Real.sqrt 2 := by
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs]
      rw [Real.sq_sqrt (by norm_num)]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * 2 = (((1 / Real.sqrt 2) * 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (Real.sqrt 2 : ℂ) := by rw [h]
  have hsqrt2_c0 : (Real.sqrt 2 : ℂ) * c0 = ((Real.sqrt 2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp only [c0, ← Complex.ofReal_mul]; congr 1; ring
  have h2_c0 : (2 : ℂ) * c0 = ((2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp only [c0, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]; congr 1; ring
  have hexp_pos : ∀ (i j : Fin m),
      Fmat m r (Sum.inl i.succ) (Sum.inl j.succ) =
        c0 * Complex.exp ((2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
          ((2 * m + 1 : ℕ) : ℝ) : ℝ) * Complex.I) := by
    intro i j; simp only [Fmat, idxVal, c0, Fin.val_succ]; congr 2; push_cast; ring
  have hexp_neg1 : ∀ (i j : Fin m),
      Fmat m r (Sum.inl i.succ) (Sum.inr j) =
        c0 * Complex.exp (-(2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
          ((2 * m + 1 : ℕ) : ℝ) : ℝ) * Complex.I) := by
    intro i j; simp only [Fmat, idxVal, c0, Fin.val_succ]; congr 2; push_cast; ring
  have hexp_neg2 : ∀ (i j : Fin m),
      Fmat m r (Sum.inr i) (Sum.inl j.succ) =
        c0 * Complex.exp (-(2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
          ((2 * m + 1 : ℕ) : ℝ) : ℝ) * Complex.I) := by
    intro i j; simp only [Fmat, idxVal, c0, Fin.val_succ]; congr 2; push_cast; ring
  have hexp_pos2 : ∀ (i j : Fin m),
      Fmat m r (Sum.inr i) (Sum.inr j) =
        c0 * Complex.exp ((2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
          ((2 * m + 1 : ℕ) : ℝ) : ℝ) * Complex.I) := by
    intro i j; simp only [Fmat, idxVal, c0]; congr 2; push_cast; ring
  have hassoc : ∑ c : Idx m, ∑ d : Idx m, Umat m a c * Fmat m r c d * Umat m d b =
      ∑ c : Idx m, Umat m a c * ∑ d : Idx m, Fmat m r c d * Umat m d b := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
  rw [hassoc, Umat_row_sum]
  simp_rw [Umat_col_sum]
  cases a with
  | inl i =>
    cases i using Fin.cases with
    | zero =>
      cases b with
      | inl j =>
        cases j using Fin.cases with
        | zero => simp [hF0l, Ablk, c0, Matrix.fromBlocks, Sum.elim_inl]
        | succ j =>
          dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Matrix.map_apply, Ablk]
          simp only [Fin.cases_zero, Fin.cases_succ, hF0l, Fin.val_zero, Fin.val_succ, true_and,
            true_or, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [show c0 + c0 = 2 * c0 by ring, ← mul_assoc, hsqrt2, hsqrt2_c0]
      | inr j =>
        simp [hF0l, Matrix.fromBlocks, Sum.elim_inl, Sum.elim_inr]
    | succ i =>
      cases b with
      | inl j =>
        cases j using Fin.cases with
        | zero =>
          dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Matrix.map_apply, Ablk]
          simp only [Fin.cases_zero, Fin.cases_succ, hF0r, Fin.val_zero, Fin.val_succ, and_true,
            or_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [show c0 + c0 = 2 * c0 by ring, ← mul_assoc, hsqrt2, hsqrt2_c0]
        | succ j =>
          dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Matrix.map_apply, Ablk]
          simp only [Fin.cases_succ, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            false_and, false_or, ↓reduceIte, hexp_pos, hexp_neg1, hexp_neg2, hexp_pos2]
          set θ : ℝ := 2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
            ((2 * m + 1 : ℕ) : ℝ)
          have hcos := exp_add_exp_neg θ
          have hlhs : halfSqrt2 * (halfSqrt2 * (c0 * Complex.exp ((θ : ℂ) * Complex.I) +
              c0 * Complex.exp (-(θ : ℂ) * Complex.I)) +
              halfSqrt2 * (c0 * Complex.exp (-(θ : ℂ) * Complex.I) +
              c0 * Complex.exp ((θ : ℂ) * Complex.I))) =
              (halfSqrt2 * halfSqrt2) * (2 * c0 * (Complex.exp ((θ : ℂ) * Complex.I) +
                Complex.exp (-(θ : ℂ) * Complex.I))) := by ring
          rw [hlhs, halfSqrt2_sq, hcos]
          rw [show (1 / 2 : ℂ) * (2 * c0 * (2 * (Real.cos θ : ℂ))) = (2 * c0) * (Real.cos θ : ℂ) by ring,
              h2_c0, ← Complex.ofReal_mul]
      | inr j =>
        dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
        simp only [Fin.cases_succ, hexp_pos, hexp_neg1, hexp_neg2, hexp_pos2]
        ring
  | inr i =>
    cases b with
    | inl j =>
      cases j using Fin.cases with
      | zero => simp [hF0r, Matrix.fromBlocks, Sum.elim_inl, Sum.elim_inr]
      | succ j =>
        dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
        simp only [Fin.cases_succ, hexp_pos, hexp_neg1, hexp_neg2, hexp_pos2]
        ring
    | inr j =>
      dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inr]
      simp only [hexp_pos, hexp_neg1, hexp_neg2, hexp_pos2]
      set θ : ℝ := 2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
        ((2 * m + 1 : ℕ) : ℝ)
      have hsin := exp_sub_exp_neg θ
      have hlhs : halfSqrt2 * (halfSqrt2 * (c0 * Complex.exp ((θ : ℂ) * Complex.I) -
          c0 * Complex.exp (-(θ : ℂ) * Complex.I)) -
          halfSqrt2 * (c0 * Complex.exp (-(θ : ℂ) * Complex.I) -
          c0 * Complex.exp ((θ : ℂ) * Complex.I))) =
          (halfSqrt2 * halfSqrt2) * (2 * c0 * (Complex.exp ((θ : ℂ) * Complex.I) -
            Complex.exp (-(θ : ℂ) * Complex.I))) := by ring
      rw [hlhs, halfSqrt2_sq, hsin]
      rw [show (1 / 2 : ℂ) * (2 * c0 * (2 * Complex.I * (Real.sin θ : ℂ))) =
            Complex.I * ((2 * c0) * (Real.sin θ : ℂ)) by ring, h2_c0]
      simp only [θ, mul_assoc]

private lemma neg_one_pow_triple (a b : ℕ) :
    (-1 : ℂ) ^ (a + 1) * (-1 : ℂ) ^ (a + 1 + (b + 1) + 1) * (-1 : ℂ) ^ (b + 1) = -1 := by
  have he : (a + 1) + (a + 1 + (b + 1) + 1) + (b + 1) = 2 * (a + b + 2) + 1 := by omega
  rw [← pow_add, ← pow_add, he, pow_add, pow_mul]
  norm_num

private noncomputable def Dblk (m : ℕ) (r : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j =>
    Complex.I * ((2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      (Real.sin (2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
        ((2 * m + 1 : ℕ) : ℝ)) : ℂ)

lemma det_Fmat_eq (m : ℕ) (r : ℝ) :
    (Fmat m r).det = (-Complex.I) ^ m * (g (2 * m + 1) r : ℂ) := by
  have hUFU : Umat m * Fmat m r * Umat m =
      Matrix.fromBlocks ((Ablk m r).map Complex.ofReal) 0 0 (Dblk m r) := by
    ext a b; exact UFU_entry m r a b
  have hUdet : (Umat m).det * (Umat m).det = 1 := by
    rw [← Matrix.det_mul, Umat_mul_self, Matrix.det_one]
  have hdet1 : (Umat m * Fmat m r * Umat m).det = (Fmat m r).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc (Umat m).det * (Fmat m r).det * (Umat m).det
        = ((Umat m).det * (Umat m).det) * (Fmat m r).det := by ring
      _ = (Fmat m r).det := by rw [hUdet, one_mul]
  have hdetD : (Dblk m r).det = (-Complex.I) ^ m * ((Bblk m r).det : ℂ) := by
    let sgn : Fin m → ℂ := fun i => (-1 : ℂ) ^ (i.val + 1)
    have hD : Dblk m r = (-Complex.I) • (Matrix.diagonal sgn * (Bblk m r).map Complex.ofReal *
        Matrix.diagonal sgn) := by
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.map_apply]
      dsimp only [Dblk, Bblk, sgn]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      have hpow := neg_one_pow_triple i.val j.val
      linear_combination (-Complex.I) *
        (((2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          (Real.sin (2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * Real.pi /
            ((2 * m + 1 : ℕ) : ℝ)) : ℂ)) * hpow.symm
    rw [hD, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal]
    have hprod_sq : (∏ i : Fin m, sgn i) * (∏ i : Fin m, sgn i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      change (-1 : ℂ) ^ (i.val + 1) * (-1 : ℂ) ^ (i.val + 1) = 1
      rw [← pow_add, show i.val + 1 + (i.val + 1) = 2 * (i.val + 1) by omega, pow_mul]
      norm_num
    have hmapB : ((Bblk m r).map Complex.ofReal).det = ((Bblk m r).det : ℂ) :=
      (Complex.ofRealHom.map_det (Bblk m r)).symm
    rw [hmapB]
    rw [show (-Complex.I) ^ m * ((∏ i : Fin m, sgn i) * ((Bblk m r).det : ℂ) * ∏ i : Fin m, sgn i) =
          (-Complex.I) ^ m * (((∏ i : Fin m, sgn i) * (∏ i : Fin m, sgn i)) * ((Bblk m r).det : ℂ)) by ring,
        hprod_sq, one_mul]
  have hmapA : ((Ablk m r).map Complex.ofReal).det = ((Ablk m r).det : ℂ) :=
    (Complex.ofRealHom.map_det (Ablk m r)).symm
  rw [← hdet1, hUFU, Matrix.det_fromBlocks_zero₁₂, hmapA, hdetD, g_eq_Ablk_Bblk, Complex.ofReal_mul]
  ring

/-! ### Part 3: Unit row norms and geometric-sum orthogonality criterion -/

private lemma normSq_Fmat_entry (m : ℕ) (r : ℝ) (a b : Idx m) :
    Complex.normSq (Fmat m r a b) = 1 / ((2 * m + 1 : ℕ) : ℝ) := by
  simp only [Fmat, map_mul, Complex.normSq_ofReal]
  have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have h1 : (1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) * (1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) =
      1 / ((2 * m + 1 : ℕ) : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
  have h2 : Complex.normSq (Complex.exp (2 * Real.pi * Complex.I * (idxVal m a : ℂ) *
      (idxVal m b : ℂ) * (r : ℂ) / ((2 * m + 1 : ℕ) : ℂ))) = 1 := by
    rw [show (2 * Real.pi * Complex.I * (idxVal m a : ℂ) * (idxVal m b : ℂ) * (r : ℂ) /
        ((2 * m + 1 : ℕ) : ℂ)) =
        (((2 * Real.pi * (idxVal m a : ℝ) * (idxVal m b : ℝ) * r /
          ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [h1, h2, mul_one]

lemma nsq_Fmat_row (m : ℕ) (r : ℝ) (a : Idx m) :
    nsq (fun j : Fin (2 * m + 1) => Fmat m r a (finEquivIdx m j)) = 1 := by
  simp only [nsq, normSq_Fmat_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private lemma ip_Fmat_rows (m : ℕ) (r : ℝ) (a a' : Idx m) :
    ip (fun j : Fin (2 * m + 1) => Fmat m r a (finEquivIdx m j))
       (fun j : Fin (2 * m + 1) => Fmat m r a' (finEquivIdx m j)) =
      (1 / ((2 * m + 1 : ℕ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((idxVal m a - idxVal m a' : ℤ) : ℂ) * (m : ℂ) *
          (r : ℂ) / ((2 * m + 1 : ℕ) : ℂ)) *
        ∑ j ∈ Finset.range (2 * m + 1),
          (Complex.exp (2 * Real.pi * Complex.I * ((idxVal m a - idxVal m a' : ℤ) : ℂ) *
            (r : ℂ) / ((2 * m + 1 : ℕ) : ℂ))) ^ j := by
  set n := 2 * m + 1
  set d : ℤ := idxVal m a - idxVal m a'
  set c0 : ℂ := ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)
  have hc0_sq : c0 * star c0 = 1 / (n : ℂ) := by
    simp only [c0, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
    push_cast; rfl
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / (n : ℂ))
  have hterm : ∀ j : Fin n,
      Fmat m r a (finEquivIdx m j) * star (Fmat m r a' (finEquivIdx m j)) =
        (1 / (n : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (m : ℂ) * (r : ℂ) / (n : ℂ)) *
          w ^ j.val := by
    intro j
    simp only [Fmat, star_mul', Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (idxVal m a' : ℂ) *
        (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)) =
        -(2 * Real.pi * Complex.I * (idxVal m a' : ℂ) *
          (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)) := by
      simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [hconj]
    have hreorder : (c0 * Complex.exp (2 * Real.pi * Complex.I * (idxVal m a : ℂ) *
          (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ))) *
        ((starRingEnd ℂ) c0 * Complex.exp (-(2 * Real.pi * Complex.I * (idxVal m a' : ℂ) *
          (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)))) =
        (c0 * star c0) * Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
          (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)) := by
      rw [Complex.star_def,
          show (c0 * Complex.exp (2 * Real.pi * Complex.I * (idxVal m a : ℂ) *
                (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ))) *
              ((starRingEnd ℂ) c0 * Complex.exp (-(2 * Real.pi * Complex.I * (idxVal m a' : ℂ) *
                (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)))) =
            (c0 * (starRingEnd ℂ) c0) *
              (Complex.exp (2 * Real.pi * Complex.I * (idxVal m a : ℂ) *
                (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (idxVal m a' : ℂ) *
                (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)))) by ring,
          ← Complex.exp_add]
      have harg : 2 * Real.pi * Complex.I * (idxVal m a : ℂ) *
            (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ) +
          -(2 * Real.pi * Complex.I * (idxVal m a' : ℂ) *
            (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)) =
          2 * Real.pi * Complex.I * (d : ℂ) * (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ) := by
        simp only [d]; push_cast; ring
      rw [harg]
    change (c0 * Complex.exp (2 * Real.pi * Complex.I * (idxVal m a : ℂ) *
        (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ))) *
      ((starRingEnd ℂ) c0 * Complex.exp (-(2 * Real.pi * Complex.I * (idxVal m a' : ℂ) *
        (idxVal m (finEquivIdx m j) : ℂ) * (r : ℂ) / (n : ℂ)))) = _
    rw [hreorder, hc0_sq, idxVal_finEquivIdx]
    rw [show w ^ j.val = Complex.exp ((j.val : ℂ) *
          (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / (n : ℂ))) by
          rw [← Complex.exp_nat_mul]]
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp only [ip]
  calc ∑ j : Fin n, Fmat m r a (finEquivIdx m j) * star (Fmat m r a' (finEquivIdx m j))
      = ∑ j : Fin n, (1 / (n : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (m : ℂ) * (r : ℂ) / (n : ℂ)) *
          w ^ j.val := Finset.sum_congr rfl fun j _ => hterm j
    _ = (1 / (n : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (m : ℂ) * (r : ℂ) / (n : ℂ)) *
          ∑ j : Fin n, w ^ j.val := by rw [← Finset.mul_sum]
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j) n]

private lemma exp_2pi_I_mul_eq_one_iff (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hx : (x : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hne
      calc 2 * Real.pi * Complex.I * (x : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
    exact_mod_cast hx
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

lemma Fmat_ortho_iff (m : ℕ) (hm : 1 ≤ m) (r : ℝ) :
    (∀ a a' : Idx m, a ≠ a' →
      ip (fun j : Fin (2 * m + 1) => Fmat m r a (finEquivIdx m j))
         (fun j : Fin (2 * m + 1) => Fmat m r a' (finEquivIdx m j)) = 0) ↔
      ∃ k : ℤ, r = (k : ℝ) ∧ k.gcd (2 * m + 1) = 1 := by
  set n := 2 * m + 1
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_zero_iff : ∀ a a' : Idx m,
      ip (fun j : Fin n => Fmat m r a (finEquivIdx m j))
         (fun j : Fin n => Fmat m r a' (finEquivIdx m j)) = 0 ↔
      let w := Complex.exp (2 * Real.pi * Complex.I * ((idxVal m a - idxVal m a' : ℤ) : ℂ) *
        (r : ℂ) / (n : ℂ))
      w ≠ 1 ∧ w ^ n = 1 := by
    intro a a'
    rw [ip_Fmat_rows]
    set w := Complex.exp (2 * Real.pi * Complex.I * ((idxVal m a - idxVal m a' : ℤ) : ℂ) *
      (r : ℂ) / (n : ℂ))
    have hpre : (1 / (n : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((idxVal m a - idxVal m a' : ℤ) : ℂ) * (m : ℂ) *
          (r : ℂ) / (n : ℂ)) ≠ 0 :=
      mul_ne_zero (one_div_ne_zero hn_ne) (Complex.exp_ne_zero _)
    rw [mul_eq_zero, or_iff_right hpre]
    constructor
    · intro hs
      have hwne : w ≠ 1 := by
        intro hw1
        simp only [hw1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
        exact hn_ne hs
      rw [geom_sum_eq hwne, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hwne), sub_eq_zero] at hs
      exact ⟨hwne, hs⟩
    · rintro ⟨hwne, hwn⟩
      rw [geom_sum_eq hwne, hwn, sub_self, zero_div]
  constructor
  · intro ho
    have h01 := (hsum_zero_iff (Sum.inl ⟨1, by omega⟩) (Sum.inl 0)).mp
      (ho _ _ (by intro h; cases h with | _ => simp at *))
    have hw1_pow : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) = 1 := by
      have h := h01.2
      rw [← Complex.exp_nat_mul] at h
      convert h using 2
      simp only [idxVal, Fin.val_zero]
      field_simp [hn_ne]
      push_cast; ring
    obtain ⟨k, rfl⟩ := (exp_2pi_I_mul_eq_one_iff r).mp hw1_pow
    refine ⟨k, rfl, ?_⟩
    set d := k.gcd n
    by_contra hne1
    have hd_dvd_n : d ∣ n := by
      have : (d : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right k n
      exact_mod_cast this
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hn_pos
    have hd_ge3 : 3 ≤ d := by
      have h2nd : ¬ (2 ∣ n) := by
        rintro ⟨q, hq⟩; change 2 * m + 1 = 2 * q at hq; omega
      have hne1' : d ≠ 1 := hne1
      have hne2 : d ≠ 2 := fun h2 => h2nd (h2 ▸ hd_dvd_n)
      by_contra hlt
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with h | h | h
      · exact (Nat.ne_of_gt hd_pos) h
      · exact hne1' h
      · exact hne2 h
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) hd_pos
    have hq_le_m : n / d ≤ m := by
      have hmul : d * (n / d) = 2 * m + 1 := Nat.mul_div_cancel' hd_dvd_n
      nlinarith
    have hpair := (hsum_zero_iff (Sum.inl ⟨n / d, by omega⟩) (Sum.inl 0)).mp
      (ho _ _ (by intro h; injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega))
    apply hpair.1
    have hd_dvd_k : (d : ℤ) ∣ k := Int.gcd_dvd_left k n
    obtain ⟨t, ht⟩ := hd_dvd_k
    have hmul : (n / d : ℕ) * d = n := Nat.div_mul_cancel hd_dvd_n
    have hdiff_nd : idxVal m (Sum.inl ⟨n / d, by omega⟩) - idxVal m (Sum.inl 0) = ((n / d : ℕ) : ℤ) := by
      simp [idxVal]
    rw [show (2 * Real.pi * Complex.I * ((idxVal m (Sum.inl ⟨n / d, by omega⟩) -
          idxVal m (Sum.inl 0) : ℤ) : ℂ) * ((k : ℝ) : ℂ) / (n : ℂ)) =
        2 * Real.pi * Complex.I * ((t : ℤ) : ℂ) by
          rw [hdiff_nd, ht]
          have hcast : ((n / d : ℕ) : ℂ) * (d : ℂ) = (n : ℂ) := by exact_mod_cast hmul
          field_simp [hn_ne]
          push_cast
          calc ((n / d : ℕ) : ℂ) * ((d : ℂ) * (t : ℂ))
              = (((n / d : ℕ) : ℂ) * (d : ℂ)) * (t : ℂ) := by ring
            _ = (n : ℂ) * (t : ℂ) := by rw [hcast]
            _ = _ := by ring]
    exact (exp_2pi_I_mul_eq_one_iff (t : ℝ)).mpr ⟨t, rfl⟩
  · rintro ⟨k, rfl, hcop⟩ a a' hne
    rw [hsum_zero_iff]
    set d : ℤ := idxVal m a - idxVal m a'
    have hd_ne0 : d ≠ 0 := by
      intro hd0
      apply hne
      have : idxVal m a = idxVal m a' := sub_eq_zero.mp hd0
      cases a <;> cases a' <;> simp only [idxVal] at this <;> try (congr 1; ext; omega)
      all_goals omega
    have hd_abs_lt : d.natAbs < n := by
      cases a with
      | inl i => cases a' with
        | inl j => simp only [d, idxVal]; omega
        | inr j => simp only [d, idxVal]; omega
      | inr i => cases a' with
        | inl j => simp only [d, idxVal]; omega
        | inr j => simp only [d, idxVal]; omega
    constructor
    · intro hw1
      have harg : (2 * Real.pi * Complex.I * (d : ℂ) * ((k : ℝ) : ℂ) / (n : ℂ)) =
          2 * Real.pi * Complex.I * (((d * k : ℤ) : ℝ) / (n : ℝ) : ℝ) := by push_cast; ring
      rw [harg, exp_2pi_I_mul_eq_one_iff] at hw1
      obtain ⟨t, ht⟩ := hw1
      have hdvd : (n : ℤ) ∣ d * k := by
        refine ⟨t, ?_⟩
        have hnr : (n : ℝ) ≠ 0 := by positivity
        have : (d * k : ℝ) = (n : ℝ) * (t : ℝ) := by
          have h := (div_eq_iff hnr).mp ht
          push_cast at h ⊢
          calc (d : ℝ) * (k : ℝ) = (t : ℝ) * (n : ℝ) := h
            _ = (n : ℝ) * (t : ℝ) := mul_comm _ _
        exact_mod_cast this
      have hndvd_d : (n : ℤ) ∣ d := by
        have hcop_int : IsCoprime (n : ℤ) k := by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
          exact hcop
        exact hcop_int.dvd_of_dvd_mul_right hdvd
      have hle : n ≤ d.natAbs := by
        have : (n : ℕ) ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr hndvd_d
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hd_ne0) this
      omega
    · rw [← Complex.exp_nat_mul]
      rw [show (n : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) * ((k : ℝ) : ℂ) / (n : ℂ)) =
          2 * Real.pi * Complex.I * (((d * k : ℤ) : ℝ) : ℂ) by
            field_simp [hn_ne]; push_cast; ring]
      exact (exp_2pi_I_mul_eq_one_iff ((d * k : ℤ) : ℝ)).mpr ⟨d * k, rfl⟩

/-! ### Part 4: Vandermonde evaluation `g (2m+1) 1 = 1` -/

private lemma I_pow_tri (m : ℕ) : Complex.I ^ (m * (2 * m + 1)) = (-Complex.I) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (m + 1) * (2 * (m + 1) + 1) = m * (2 * m + 1) + 4 * m + 3 := by ring
    rw [hsplit, pow_add, pow_add, ih, pow_mul, show Complex.I ^ 4 = 1 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num,
      one_pow, mul_one, show Complex.I ^ 3 = -Complex.I by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring, pow_succ]

private lemma g_one (m : ℕ) : g (2 * m + 1) 1 = 1 := by
  set n := 2 * m + 1
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F' : Matrix (Fin n) (Fin n) ℂ := Matrix.reindex (finEquivIdx m).symm (finEquivIdx m).symm (Fmat m 1)
  have hdet_eq : F'.det = (Fmat m 1).det :=
    Matrix.det_reindex_self (finEquivIdx m).symm (Fmat m 1)
  let z : Fin n → ℂ := fun i =>
    Complex.exp (2 * Real.pi * Complex.I * (((i.val : ℤ) - (m : ℤ)) : ℂ) / (n : ℂ))
  let rowFac : Fin n → ℂ := fun i =>
    ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((i.val : ℤ) - (m : ℤ)) : ℂ) * (m : ℂ) / (n : ℂ))
  have hF'_fac : F' = Matrix.diagonal rowFac * Matrix.vandermonde z := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.vandermonde_apply]
    simp only [F', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Fmat,
      idxVal_finEquivIdx, rowFac, z, Complex.ofReal_one, mul_one, n]
    conv_rhs => rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hdet_fac : F'.det = (∏ i : Fin n, rowFac i) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) := by
    rw [hF'_fac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
  have hsum_centered : ∑ i : Fin n, ((i.val : ℤ) - (m : ℤ)) = 0 := by
    have hbij : ∑ i : Fin n, ((i.val : ℤ) - (m : ℤ)) = ∑ i : Fin n, -((i.val : ℤ) - (m : ℤ)) := by
      refine Finset.sum_bij (fun i _ => Fin.rev i) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.rev_injective h)
        (fun i _ => ⟨Fin.rev i, Finset.mem_univ _, Fin.rev_rev i⟩) ?_
      intro i _; simp only [Fin.val_rev]; omega
    rw [Finset.sum_neg_distrib] at hbij; omega
  have hrowFac_prod : ∏ i : Fin n, rowFac i = (((1 / Real.sqrt (n : ℝ)) ^ n : ℝ) : ℂ) := by
    simp only [rowFac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Complex.exp_sum]
    have harg : ∑ i : Fin n, (-2 * Real.pi * Complex.I * (((i.val : ℤ) - (m : ℤ)) : ℂ) *
        (m : ℂ) / (n : ℂ)) = 0 := by
      have : ∀ i : Fin n, (-2 * Real.pi * Complex.I * (((i.val : ℤ) - (m : ℤ)) : ℂ) *
          (m : ℂ) / (n : ℂ)) = (-2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) *
          (((i.val : ℤ) - (m : ℤ)) : ℂ) := fun i => by ring
      simp_rw [this, ← Finset.mul_sum]
      have hsc : ∑ i : Fin n, (((i.val : ℤ) - (m : ℤ)) : ℂ) = 0 := by exact_mod_cast hsum_centered
      rw [hsc, mul_zero]
    rw [harg, Complex.exp_zero, mul_one, ← Complex.ofReal_pow]
  have hdiff : ∀ i j : Fin n,
      z j - z i = Complex.I *
        Complex.exp (Real.pi * Complex.I * ((((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ))) : ℂ) / (n : ℂ)) *
        ((2 * Real.sin (Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (n : ℝ)) : ℝ) : ℂ) := by
    intro i j
    set α : ℝ := Real.pi * (((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ)) : ℤ) / (n : ℝ)
    set β : ℝ := Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (n : ℝ)
    have hzj : z j = Complex.exp (((α + β : ℝ) : ℂ) * Complex.I) := by
      simp only [z]; congr 1; simp only [α, β]; push_cast; ring
    have hzi : z i = Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) := by
      simp only [z]; congr 1; simp only [α, β]; push_cast; ring
    have hα : Complex.exp (Real.pi * Complex.I * ((((j.val : ℤ) - (m : ℤ)) +
        ((i.val : ℤ) - (m : ℤ))) : ℂ) / (n : ℂ)) = Complex.exp ((α : ℂ) * Complex.I) := by
      congr 1; simp only [α]; push_cast; ring
    rw [hzj, hzi, hα]
    calc Complex.exp (((α + β : ℝ) : ℂ) * Complex.I) - Complex.exp (((α - β : ℝ) : ℂ) * Complex.I)
        = Complex.exp ((α : ℂ) * Complex.I) *
            (Complex.exp ((β : ℂ) * Complex.I) - Complex.exp (-(β : ℂ) * Complex.I)) := by
            rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> (push_cast; ring)
      _ = Complex.exp ((α : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin β : ℂ)) := by
            rw [exp_sub_exp_neg β]
      _ = Complex.I * Complex.exp ((α : ℂ) * Complex.I) * ((2 * Real.sin β : ℝ) : ℂ) := by
            push_cast; ring
  have hpair_sum : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      (((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ))) = 0 := by
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
    have hlhs : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        (((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ))) =
        ∑ p ∈ S, (((p.2.val : ℤ) - (m : ℤ)) + ((p.1.val : ℤ) - (m : ℤ))) := by
      have hsig : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          (((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ))) =
          ∑ p ∈ (Finset.univ : Finset (Fin n)).sigma (fun i => Finset.Ioi i),
            (((p.2.val : ℤ) - (m : ℤ)) + ((p.1.val : ℤ) - (m : ℤ))) :=
        (Finset.sum_sigma (Finset.univ : Finset (Fin n)) (fun i => Finset.Ioi i)
          (fun p => ((p.2.val : ℤ) - (m : ℤ)) + ((p.1.val : ℤ) - (m : ℤ)))).symm
      rw [hsig]
      refine Finset.sum_bij (fun p _ => (p.1, p.2))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp at h; exact Sigma.ext h.1 (heq_of_eq h.2))
        (fun q hq => ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Ioi.mpr (Finset.mem_filter.mp hq).2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hbij : ∑ p ∈ S, (((p.2.val : ℤ) - (m : ℤ)) + ((p.1.val : ℤ) - (m : ℤ))) =
        ∑ p ∈ S, -(((p.2.val : ℤ) - (m : ℤ)) + ((p.1.val : ℤ) - (m : ℤ))) := by
      refine Finset.sum_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)
      · intro p hp
        refine ⟨(Fin.rev p.2, Fin.rev p.1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hp).2⟩, ?_⟩
        simp [Fin.rev_rev]
      · intro p _; simp only [Fin.val_rev]; omega
    rw [hlhs]; rw [Finset.sum_neg_distrib] at hbij; omega
  have hpair_card : ∑ i : Fin n, (Finset.Ioi i).card = m * (2 * m + 1) := by
    have hcard_i : ∀ i : Fin n, (Finset.Ioi i).card = n - 1 - i.val := fun i => by
      rw [Fin.card_Ioi]
    simp_rw [hcard_i]
    rw [Fin.sum_univ_eq_sum_range (fun k => n - 1 - k) n]
    have h2 : ∑ k ∈ Finset.range n, (n - 1 - k) = ∑ k ∈ Finset.range n, k := by
      refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [h2]
    have hgauss := Finset.sum_range_id n
    rw [hgauss]
    have hmul : n * (n - 1) = 2 * (m * (2 * m + 1)) := by
      change (2 * m + 1) * (2 * m + 1 - 1) = 2 * (m * (2 * m + 1))
      rw [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
  set R : ℝ := (1 / Real.sqrt (n : ℝ)) ^ n *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (2 * Real.sin (Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (n : ℝ)))
  have hR_pos : 0 < R := by
    refine mul_pos (by positivity) ?_
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    have hlt : i.val < j.val := show i < j from Finset.mem_Ioi.mp hj
    have harg_pos : 0 < Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (n : ℝ) := by
      have : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := by
        have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hlt; linarith
      positivity
    have harg_lt : Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn_real_pos]
      have : (j.val : ℝ) - (i.val : ℝ) < (n : ℝ) := by
        have hj' : j.val < n := j.isLt
        have : (j.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hj'
        have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
        linarith
      nlinarith [Real.pi_pos]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)
  have hdet_form : (Fmat m 1).det = (-Complex.I) ^ m * (R : ℂ) := by
    rw [← hdet_eq, hdet_fac, hrowFac_prod]
    have hprod_split : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, Complex.I) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          Complex.exp (Real.pi * Complex.I *
            ((((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ))) : ℂ) / (n : ℂ))) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((2 * Real.sin (Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (n : ℝ)) : ℝ) : ℂ)) := by
      simp_rw [hdiff, Finset.prod_mul_distrib]
    rw [hprod_split]
    have hI : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, Complex.I = (-Complex.I) ^ m := by
      simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, hpair_card, I_pow_tri]
    have hE : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        Complex.exp (Real.pi * Complex.I *
          ((((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ))) : ℂ) / (n : ℂ)) = 1 := by
      simp_rw [← Complex.exp_sum]
      have harg : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          (Real.pi * Complex.I *
            ((((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ))) : ℂ) / (n : ℂ)) = 0 := by
        have hstep : ∀ (i j : Fin n),
            Real.pi * Complex.I *
              ((((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ))) : ℂ) / (n : ℂ) =
            (Real.pi * Complex.I / (n : ℂ)) *
              ((((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ)) : ℤ) : ℂ) := by
          intro i j; push_cast; ring
        simp_rw [hstep, ← Finset.mul_sum]
        have hsc : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
            ((((j.val : ℤ) - (m : ℤ)) + ((i.val : ℤ) - (m : ℤ)) : ℤ) : ℂ) = 0 := by
          exact_mod_cast hpair_sum
        rw [hsc, mul_zero]
      rw [harg, Complex.exp_zero]
    rw [hI, hE, mul_one]
    simp only [R, Complex.ofReal_mul, Complex.ofReal_prod]
    ring
  have hgn1 : g n 1 = R := by
    have h1 := det_Fmat_eq m 1
    rw [hdet_form] at h1
    have hne : (-Complex.I) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr Complex.I_ne_zero)
    have h2 : (R : ℂ) = (g n 1 : ℂ) := mul_left_cancel₀ hne h1
    exact (Complex.ofReal_injective h2).symm
  have hnsq_eq : Complex.normSq (Fmat m 1).det = 1 := by
    by_cases hm : m = 0
    · subst hm
      have hdet1 : (Fmat 0 1).det = 1 := by
        rw [← hdet_eq]
        haveI : Unique (Fin n) := ⟨⟨⟨0, hn_pos⟩⟩, fun i => Fin.ext (by have := i.isLt; simp only [n] at this; omega)⟩
        rw [Matrix.det_unique]
        simp only [F', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Fmat]
        rw [idxVal_finEquivIdx]
        simp
      rw [hdet1, Complex.normSq_one]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [← hdet_eq]
      refine (hadamard_unit_rows F' fun i => ?_).2.mpr ?_
      · change nsq (fun j => Fmat m 1 (finEquivIdx m i) (finEquivIdx m j)) = 1
        exact nsq_Fmat_row m 1 (finEquivIdx m i)
      have hortho := (Fmat_ortho_iff m hm1 1).mpr ⟨1, by norm_num, by simp⟩
      intro i j hij
      exact hortho (finEquivIdx m i) (finEquivIdx m j) fun h => hij ((finEquivIdx m).injective h)
  have hR_sq : R ^ 2 = 1 := by
    rw [hdet_form, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_I, one_pow, one_mul,
        Complex.normSq_ofReal] at hnsq_eq
    linarith
  have hR_one : R = 1 := by nlinarith
  rw [hgn1, hR_one]

/-! ### Part 5: Zolotarev's lemma for all odd `n ≥ 1` -/

private def mulPerm {n : ℕ} (u : (ZMod n)ˣ) : Equiv.Perm (ZMod n) :=
  MulAction.toPerm u

private lemma mulPerm_apply {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    mulPerm u x = (u : ZMod n) * x := rfl

private lemma mulPerm_mul {n : ℕ} (u v : (ZMod n)ˣ) :
    mulPerm (u * v) = mulPerm u * mulPerm v :=
  map_mul (MulAction.toPermHom (ZMod n)ˣ (ZMod n)) u v

private lemma sign_mulPerm_prime (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (u : (ZMod p)ˣ) :
    ((Equiv.Perm.sign (mulPerm u) : ℤˣ) : ℤ) = legendreSym p (u : ZMod p).val := by
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.out.two_le
    have hne2 : p ≠ 2 := by intro h; subst h; obtain ⟨t, ht⟩ := hodd; omega
    omega
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hg_ne_one : (g : ZMod p) ≠ 1 := by
    intro h1
    have hgu : g = 1 := Units.ext h1
    rw [hgu, orderOf_one] at hord
    omega
  have hcycle : (mulPerm g).IsCycle := by
    refine ⟨1, ?_, ?_⟩
    · simp only [mulPerm_apply, mul_one]; exact hg_ne_one
    · intro y hy
      have hy0 : y ≠ 0 := by intro h; subst h; exact hy (by simp [mulPerm_apply])
      have hyu : IsUnit y := isUnit_iff_ne_zero.mpr hy0
      obtain ⟨uy, huy⟩ := hyu
      obtain ⟨t, ht⟩ := hg uy
      refine ⟨t, ?_⟩
      have hpow : (mulPerm g ^ t) (1 : ZMod p) = ((g ^ t : (ZMod p)ˣ) : ZMod p) := by
        have hhom := map_zpow (MulAction.toPermHom (ZMod p)ˣ (ZMod p)) g t
        change (MulAction.toPermHom (ZMod p)ˣ (ZMod p) g ^ t) 1 = _
        rw [← hhom]
        change ((g ^ t : (ZMod p)ˣ) : ZMod p) * 1 = ((g ^ t : (ZMod p)ˣ) : ZMod p)
        rw [mul_one]
      rw [hpow, show g ^ t = uy from ht, huy]
  have hsupp : (mulPerm g).support = Finset.univ.erase (0 : ZMod p) := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true,
      mulPerm_apply]
    constructor
    · intro h hy0; subst hy0; simp at h
    · intro hy0 hmul
      have : ((g : ZMod p) - 1) * y = 0 := by linear_combination hmul
      rcases mul_eq_zero.mp this with hg1 | hyz
      · exact hg_ne_one (sub_eq_zero.mp hg1)
      · exact hy0 hyz
  have hsign_g : ((Equiv.Perm.sign (mulPerm g) : ℤˣ) : ℤ) = -1 := by
    rw [hcycle.sign, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card]
    have heven : Even (p - 1) := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega⟩
    rw [heven.neg_one_pow]; norm_num
  have hleg_g : legendreSym p (g : ZMod p).val = -1 := by
    have hpow := legendreSym.eq_pow p ((g : ZMod p).val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hpow
    have hhalf_sq : ((g : ZMod p) ^ (p / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show p / 2 * 2 = p - 1 by
        obtain ⟨t, ht⟩ := hodd; omega]
      exact congrArg Units.val (show g ^ (p - 1) = 1 by rw [← hord, pow_orderOf_eq_one])
    have hhalf_ne1 : (g : ZMod p) ^ (p / 2) ≠ 1 := by
      intro h1
      have hgu : g ^ (p / 2) = 1 := Units.ext (by simpa using h1)
      have hdvd : orderOf g ∣ p / 2 := orderOf_dvd_of_pow_eq_one hgu
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hhalf_neg1 : (g : ZMod p) ^ (p / 2) = -1 := by
      have : ((g : ZMod p) ^ (p / 2) - 1) * ((g : ZMod p) ^ (p / 2) + 1) = 0 := by
        linear_combination hhalf_sq
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hhalf_ne1
      · exact eq_neg_of_add_eq_zero_left h
    rw [hhalf_neg1] at hpow
    have hne1 : (1 : ZMod p) ≠ -1 := by
      intro h
      have : (2 : ZMod p) = 0 := by linear_combination h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using this)
      have := Nat.le_of_dvd (by norm_num) hdvd; omega
    have hne0 : (0 : ZMod p) ≠ -1 := by simp
    have hg_nz : ((((g : ZMod p).val : ℤ)) : ZMod p) ≠ 0 := by
      intro h0
      have : (g : ZMod p) = 0 := by simpa [ZMod.natCast_zmod_val] using h0
      exact Units.ne_zero g this
    rcases legendreSym.eq_one_or_neg_one p hg_nz with h1 | hm1
    · rw [h1] at hpow; push_cast at hpow; exact absurd hpow hne1
    · exact hm1
  have hφ : ∀ x : (ZMod p)ˣ,
      ((Equiv.Perm.sign (mulPerm x) : ℤˣ) : ℤ) = legendreSym p (x : ZMod p).val := by
    let φ₁ : (ZMod p)ˣ →* ℤ := (Units.coeHom ℤ).comp
      (Equiv.Perm.sign.comp (MulAction.toPermHom (ZMod p)ˣ (ZMod p)))
    let φ₂ : (ZMod p)ˣ →* ℤ :=
      { toFun := fun x => legendreSym p (x : ZMod p).val
        map_one' := by
          change legendreSym p (1 : ZMod p).val = 1
          rw [ZMod.val_one]
          simp [legendreSym.at_one]
        map_mul' := fun x y => by
          rw [Units.val_mul, ← legendreSym.mul]
          simp only [legendreSym, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] }
    intro x
    obtain ⟨t, rfl⟩ := hg x
    change φ₁ (g ^ t) = φ₂ (g ^ t)
    have h1 : φ₁ g = φ₂ g := by
      change ((Equiv.Perm.sign (mulPerm g) : ℤˣ) : ℤ) = legendreSym p (g : ZMod p).val
      rw [hsign_g, hleg_g]
    have hinv_g : φ₁ g⁻¹ = φ₂ g⁻¹ := by
      have hm1 := map_mul φ₁ g g⁻¹
      have hm2 := map_mul φ₂ g g⁻¹
      rw [mul_inv_cancel, map_one] at hm1 hm2
      rw [show φ₁ g = -1 from hsign_g] at hm1
      rw [show φ₂ g = -1 from hleg_g] at hm2
      linarith
    rcases Int.eq_nat_or_neg t with ⟨k, rfl | rfl⟩
    · simp only [zpow_natCast, map_pow, h1]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, map_pow, map_pow, hinv_g]
  exact hφ u

private lemma sign_mulPerm_eq_jacobiSym (n : ℕ) :
    ∀ [NeZero n] (hodd : Odd n) (k : ℤ) (hcop : k.gcd n = 1),
      ((Equiv.Perm.sign (mulPerm (ZMod.unitOfCoprime (k % n).toNat (by
        have hn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
        have hmod_nn : 0 ≤ k % n := Int.emod_nonneg k hn_ne
        have hcg : (k % n).gcd n = k.gcd n := by rw [Int.gcd_emod]
        rw [hcop] at hcg
        have hta : (k % n).toNat = (k % n).natAbs := by omega
        change (k % n).toNat.gcd n = 1
        rw [hta]; exact hcg))) : ℤˣ) : ℤ) = jacobiSym k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro _ hodd k hcop
    have hn_pos : 0 < n := hodd.pos
    set kn : ℕ := (k % n).toNat
    have hmod_nn : 0 ≤ k % n := Int.emod_nonneg k (by omega)
    have hkn_cast : (kn : ℤ) = k % n := Int.toNat_of_nonneg hmod_nn
    have hkn_cop : kn.Coprime n := by
      have hcg : (k % n).gcd n = k.gcd n := by rw [Int.gcd_emod]
      rw [hcop] at hcg
      have hta : (k % n).toNat = (k % n).natAbs := by omega
      change kn.gcd n = 1
      change (k % n).toNat.gcd n = 1
      rw [hta]; exact hcg
    by_cases hn1 : n = 1
    · subst hn1
      haveI : Subsingleton (ZMod 1) := inferInstance
      have hperm : mulPerm (ZMod.unitOfCoprime kn hkn_cop) = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
      rw [hperm, map_one, jacobiSym.one_right]
      rfl
    · by_cases hprime : n.Prime
      · haveI : Fact n.Prime := ⟨hprime⟩
        rw [sign_mulPerm_prime n hodd]
        rw [show legendreSym n ((ZMod.unitOfCoprime kn hkn_cop : (ZMod n)ˣ) : ZMod n).val =
              jacobiSym ((ZMod.unitOfCoprime kn hkn_cop : (ZMod n)ˣ) : ZMod n).val n by
            simp [jacobiSym, Nat.primeFactorsList_prime hprime]]
        refine jacobiSym.mod_left' ?_
        have hval : ((ZMod.unitOfCoprime kn hkn_cop : (ZMod n)ˣ) : ZMod n).val = kn := by
          have : ((ZMod.unitOfCoprime kn hkn_cop : (ZMod n)ˣ) : ZMod n) = (kn : ZMod n) := rfl
          rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt]
          have : k % n < n := Int.emod_lt_of_pos k (by omega)
          omega
        rw [hval, hkn_cast, Int.emod_emod]
      · set v := n.minFac
        set u := n / v
        have hv_prime : v.Prime := Nat.minFac_prime hn1
        have hv_dvd : v ∣ n := Nat.minFac_dvd n
        have hvu : v * u = n := Nat.mul_div_cancel' hv_dvd
        have hv_pos : 0 < v := hv_prime.pos
        have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hn_pos hv_dvd) hv_pos
        have hv_lt : v < n := by
          by_contra hge
          have hveq : v = n := le_antisymm (Nat.le_of_dvd hn_pos hv_dvd) (not_lt.mp hge)
          exact hprime (hveq ▸ hv_prime)
        have hu_lt : u < n := by
          have := hv_prime.two_le
          nlinarith
        have hv_odd : Odd v := by
          obtain ⟨t, ht⟩ := hodd
          refine Nat.odd_iff.mpr ?_
          by_contra he
          have : 2 ∣ v := by omega
          have : 2 ∣ n := dvd_trans this hv_dvd
          omega
        have hu_odd : Odd u := by
          obtain ⟨t, ht⟩ := hodd
          refine Nat.odd_iff.mpr ?_
          by_contra he
          have : 2 ∣ u := by omega
          have : 2 ∣ n := dvd_trans this (⟨v, by linarith⟩)
          omega
        have hcop_v : k.gcd v = 1 := by
          have hd : k.gcd v ∣ k.gcd n := by
            have h1 : (k.gcd v : ℤ) ∣ k := Int.gcd_dvd_left k v
            have h2 : (k.gcd v : ℤ) ∣ n := dvd_trans (Int.gcd_dvd_right k v) (by exact_mod_cast hv_dvd)
            have : (k.gcd v : ℤ) ∣ (k.gcd n : ℤ) := Int.dvd_coe_gcd h1 h2
            exact_mod_cast this
          rw [hcop] at hd; exact Nat.dvd_one.mp hd
        have hcop_u : k.gcd u = 1 := by
          have hd : k.gcd u ∣ k.gcd n := by
            have h1 : (k.gcd u : ℤ) ∣ k := Int.gcd_dvd_left k u
            have h2 : (k.gcd u : ℤ) ∣ n := dvd_trans (Int.gcd_dvd_right k u)
              (by exact_mod_cast (⟨v, by linarith⟩ : u ∣ n))
            have : (k.gcd u : ℤ) ∣ (k.gcd n : ℤ) := Int.dvd_coe_gcd h1 h2
            exact_mod_cast this
          rw [hcop] at hd; exact Nat.dvd_one.mp hd
        have hkv_cop : (k % v).toNat.Coprime v := by
          have hcg : (k % v).gcd v = k.gcd v := by rw [Int.gcd_emod]
          rw [hcop_v] at hcg
          have hnn : 0 ≤ k % (v : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hv_pos.ne')
          have hta : (k % (v : ℤ)).toNat = (k % (v : ℤ)).natAbs := by omega
          change (k % (v : ℤ)).toNat.gcd v = 1
          rw [hta]; exact hcg
        have hku_cop : (k % u).toNat.Coprime u := by
          have hcg : (k % u).gcd u = k.gcd u := by rw [Int.gcd_emod]
          rw [hcop_u] at hcg
          have hnn : 0 ≤ k % (u : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hu_pos.ne')
          have hta : (k % (u : ℤ)).toNat = (k % (u : ℤ)).natAbs := by omega
          change (k % (u : ℤ)).toNat.gcd u = 1
          rw [hta]; exact hcg
        haveI : NeZero v := ⟨hv_pos.ne'⟩
        haveI : NeZero u := ⟨hu_pos.ne'⟩
        let w : (ZMod n)ˣ := ZMod.unitOfCoprime kn hkn_cop
        let wv : (ZMod v)ˣ := ZMod.unitOfCoprime (k % v).toNat hkv_cop
        let wu : (ZMod u)ˣ := ZMod.unitOfCoprime (k % u).toNat hku_cop
        let e : ZMod v × ZMod u ≃ ZMod n :=
          { toFun := fun p => ((p.1.val + v * p.2.val : ℕ) : ZMod n)
            invFun := fun x => (((x.val % v : ℕ) : ZMod v), ((x.val / v : ℕ) : ZMod u))
            left_inv := fun ⟨a, b⟩ => by
              have hlt : a.val + v * b.val < n := by
                have ha : a.val < v := a.val_lt
                have hb : b.val < u := b.val_lt
                nlinarith
              have hvval : (((a.val + v * b.val : ℕ) : ZMod n).val) = a.val + v * b.val := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
              ext
              · simp only [hvval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.val_lt,
                  ZMod.natCast_zmod_val]
              · simp only [hvval, Nat.add_mul_div_left _ _ hv_pos, Nat.div_eq_of_lt a.val_lt,
                  zero_add, ZMod.natCast_zmod_val]
            right_inv := fun x => by
              have hmod : (x.val % v : ZMod v).val = x.val % v := by
                rw [ZMod.val_natCast, Nat.mod_mod]
              have hdiv : (x.val / v : ZMod u).val = x.val / v := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
                have hx : x.val < n := x.val_lt
                exact Nat.div_lt_of_lt_mul (by linarith)
              simp only [hmod, hdiv, Nat.mod_add_div, ZMod.natCast_zmod_val] }
        let τ₁ : Equiv.Perm (ZMod v × ZMod u) :=
          { toFun := fun p => (mulPerm wv p.1, p.2)
            invFun := fun p => ((mulPerm wv).symm p.1, p.2)
            left_inv := fun p => by simp
            right_inv := fun p => by simp }
        let τ₃ : Equiv.Perm (ZMod v × ZMod u) :=
          { toFun := fun p => (p.1, mulPerm wu p.2)
            invFun := fun p => (p.1, (mulPerm wu).symm p.2)
            left_inv := fun p => by simp
            right_inv := fun p => by simp }
        let shift : ZMod v → ZMod u := fun a => (((kn * a.val) / v : ℕ) : ZMod u)
        let τ₂ : Equiv.Perm (ZMod v × ZMod u) :=
          { toFun := fun p => (p.1, p.2 + shift p.1)
            invFun := fun p => (p.1, p.2 - shift p.1)
            left_inv := fun p => by simp
            right_inv := fun p => by simp }
        have hfac : e.permCongr (τ₁ * τ₂ * τ₃) = mulPerm w := by
          ext x
          obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.mul_apply,
            τ₁, τ₂, τ₃, Equiv.coe_fn_mk, mulPerm_apply]
          change (((((wv : ZMod v) * a).val + v * ((wu : ZMod u) * b + shift a).val : ℕ) : ZMod n)) =
            (w : ZMod n) * ((a.val + v * b.val : ℕ) : ZMod n)
          have hkv_eq : ((wv : ZMod v) * a).val = (kn * a.val) % v := by
            have h1 : (wv : ZMod v) = (kn : ZMod v) := by
              change (((k % v).toNat : ℕ) : ZMod v) = (kn : ZMod v)
              have hmod : (k % v : ℤ) = (kn : ℤ) % v := by
                rw [hkn_cast, Int.emod_emod_of_dvd _ (by exact_mod_cast hv_dvd)]
              rw [show (((k % v).toNat : ℕ) : ZMod v) = ((k % v : ℤ) : ZMod v) by
                    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hv_pos.ne'))],
                  hmod]
              simp
            rw [h1, show (kn : ZMod v) * a = ((kn * a.val : ℕ) : ZMod v) by simp [ZMod.natCast_zmod_val],
                ZMod.val_natCast]
          have hku_eq : ((wu : ZMod u) * b + shift a) = ((kn * b.val + (kn * a.val) / v : ℕ) : ZMod u) := by
            have h1 : (wu : ZMod u) = (kn : ZMod u) := by
              change (((k % u).toNat : ℕ) : ZMod u) = (kn : ZMod u)
              have hmod : (k % u : ℤ) = (kn : ℤ) % u := by
                rw [hkn_cast, Int.emod_emod_of_dvd _ (by exact_mod_cast (⟨v, by linarith⟩ : u ∣ n))]
              rw [show (((k % u).toNat : ℕ) : ZMod u) = ((k % u : ℤ) : ZMod u) by
                    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hu_pos.ne'))],
                  hmod]
              simp
            rw [h1, show (kn : ZMod u) * b = ((kn * b.val : ℕ) : ZMod u) by simp [ZMod.natCast_zmod_val]]
            simp only [shift, Nat.cast_add]
          rw [hkv_eq, hku_eq, ZMod.val_natCast]
          have hcast_w : (w : ZMod n) = (kn : ZMod n) := rfl
          rw [hcast_w, Nat.cast_add, Nat.cast_mul]
          have hmod_mul : (v : ZMod n) * (((kn * b.val + (kn * a.val) / v) % u : ℕ) : ZMod n) =
              (v : ZMod n) * ((kn * b.val + (kn * a.val) / v : ℕ) : ZMod n) := by
            set t := kn * b.val + (kn * a.val) / v
            have hdiv : t = u * (t / u) + t % u := (Nat.div_add_mod t u).symm
            conv_rhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, mul_add]
            have hz : (v : ZMod n) * ((u : ZMod n) * ((t / u : ℕ) : ZMod n)) = 0 := by
              rw [← mul_assoc, ← Nat.cast_mul, hvu, ZMod.natCast_self, zero_mul]
            rw [hz, zero_add]
          rw [hmod_mul]
          have hdiv_a : (kn * a.val) % v + v * ((kn * a.val) / v) = kn * a.val :=
            Nat.mod_add_div (kn * a.val) v
          calc (((kn * a.val) % v : ℕ) : ZMod n) +
                (v : ZMod n) * ((kn * b.val + (kn * a.val) / v : ℕ) : ZMod n)
              = (((kn * a.val) % v + v * ((kn * a.val) / v) : ℕ) : ZMod n) +
                (kn : ZMod n) * ((v : ZMod n) * (b.val : ZMod n)) := by push_cast; ring
            _ = ((kn * a.val : ℕ) : ZMod n) + (kn : ZMod n) * ((v : ZMod n) * (b.val : ZMod n)) := by
                rw [hdiv_a]
            _ = _ := by push_cast; ring
        have hsign_τ1 : Equiv.Perm.sign τ₁ = (Equiv.Perm.sign (mulPerm wv)) ^ u := by
          let fiber (b : ZMod u) : Equiv.Perm (ZMod v × ZMod u) :=
            (mulPerm wv).extendDomain
              { toFun := fun a => ⟨(a, b), rfl⟩
                invFun := fun p => p.1.1
                left_inv := fun _ => rfl
                right_inv := fun (p : {x : ZMod v × ZMod u // x.2 = b}) =>
                  Subtype.ext (Prod.ext rfl p.2.symm) }
          have hfiber_apply : ∀ (b : ZMod u) (p : ZMod v × ZMod u),
              fiber b p = if p.2 = b then (mulPerm wv p.1, p.2) else p := by
            intro b ⟨a, c⟩
            by_cases hc : c = b
            · subst hc
              simp only [↓reduceIte, fiber]
              have := Equiv.Perm.extendDomain_apply_image (mulPerm wv)
                { toFun := fun a => ⟨(a, c), rfl⟩
                  invFun := fun p => p.1.1
                  left_inv := fun _ => rfl
                  right_inv := fun (p : {x : ZMod v × ZMod u // x.2 = c}) =>
                    Subtype.ext (Prod.ext rfl p.2.symm) } a
              simpa using this
            · simp only [hc, ↓reduceIte, fiber]
              exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hc
          have hfb : ∀ b : ZMod u, Equiv.Perm.sign (fiber b) = Equiv.Perm.sign (mulPerm wv) :=
            fun b => Equiv.Perm.sign_extendDomain _ _
          have hind : ∀ s : Finset (ZMod u), ∃ σ : Equiv.Perm (ZMod v × ZMod u),
              (∀ p : ZMod v × ZMod u, σ p = if p.2 ∈ s then (mulPerm wv p.1, p.2) else p) ∧
              Equiv.Perm.sign σ = (Equiv.Perm.sign (mulPerm wv)) ^ s.card := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact ⟨1, fun p => by simp, by simp⟩
            | insert b s hbs ihs =>
              obtain ⟨σ, hσ, hsσ⟩ := ihs
              refine ⟨fiber b * σ, ?_, ?_⟩
              · intro ⟨a, c⟩
                rw [Equiv.Perm.mul_apply, hσ (a, c)]
                by_cases hc : c = b
                · subst hc
                  simp only [hbs, ↓reduceIte, Finset.mem_insert_self, hfiber_apply]
                · simp only [Finset.mem_insert, hc, false_or]
                  split_ifs with hcs <;> simp [hfiber_apply, hc]
              · rw [map_mul, hfb b, hsσ, Finset.card_insert_of_notMem hbs, pow_succ']
          obtain ⟨σ, hσ, hsσ⟩ := hind Finset.univ
          have heq : τ₁ = σ := Equiv.ext fun p => by
            rw [hσ p]; simp [τ₁]
          rw [heq, hsσ, Finset.card_univ, ZMod.card]
        have hsign_τ3 : Equiv.Perm.sign τ₃ = (Equiv.Perm.sign (mulPerm wu)) ^ v := by
          let fiber (a : ZMod v) : Equiv.Perm (ZMod v × ZMod u) :=
            (mulPerm wu).extendDomain
              { toFun := fun b => ⟨(a, b), rfl⟩
                invFun := fun p => p.1.2
                left_inv := fun _ => rfl
                right_inv := fun (p : {x : ZMod v × ZMod u // x.1 = a}) =>
                  Subtype.ext (Prod.ext p.2.symm rfl) }
          have hfiber_apply : ∀ (a : ZMod v) (p : ZMod v × ZMod u),
              fiber a p = if p.1 = a then (p.1, mulPerm wu p.2) else p := by
            intro a ⟨c, b⟩
            by_cases hc : c = a
            · subst hc
              simp only [↓reduceIte, fiber]
              have := Equiv.Perm.extendDomain_apply_image (mulPerm wu)
                { toFun := fun b => ⟨(c, b), rfl⟩
                  invFun := fun p => p.1.2
                  left_inv := fun _ => rfl
                  right_inv := fun (p : {x : ZMod v × ZMod u // x.1 = c}) =>
                    Subtype.ext (Prod.ext p.2.symm rfl) } b
              simpa using this
            · simp only [hc, ↓reduceIte, fiber]
              exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hc
          have hfa : ∀ a : ZMod v, Equiv.Perm.sign (fiber a) = Equiv.Perm.sign (mulPerm wu) :=
            fun a => Equiv.Perm.sign_extendDomain _ _
          have hind : ∀ s : Finset (ZMod v), ∃ σ : Equiv.Perm (ZMod v × ZMod u),
              (∀ p : ZMod v × ZMod u, σ p = if p.1 ∈ s then (p.1, mulPerm wu p.2) else p) ∧
              Equiv.Perm.sign σ = (Equiv.Perm.sign (mulPerm wu)) ^ s.card := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact ⟨1, fun p => by simp, by simp⟩
            | insert a s has ihs =>
              obtain ⟨σ, hσ, hsσ⟩ := ihs
              refine ⟨fiber a * σ, ?_, ?_⟩
              · intro ⟨c, b⟩
                rw [Equiv.Perm.mul_apply, hσ (c, b)]
                by_cases hc : c = a
                · subst hc
                  simp only [has, ↓reduceIte, Finset.mem_insert_self, hfiber_apply]
                · simp only [Finset.mem_insert, hc, false_or]
                  split_ifs with hcs <;> simp [hfiber_apply, hc]
              · rw [map_mul, hfa a, hsσ, Finset.card_insert_of_notMem has, pow_succ']
          obtain ⟨σ, hσ, hsσ⟩ := hind Finset.univ
          have heq : τ₃ = σ := Equiv.ext fun p => by
            rw [hσ p]; simp [τ₃]
          rw [heq, hsσ, Finset.card_univ, ZMod.card]
        have hsign_τ2 : Equiv.Perm.sign τ₂ = 1 := by
          have hpow : ∀ t : ℕ, ∀ p : ZMod v × ZMod u, (τ₂ ^ t) p = (p.1, p.2 + (t : ZMod u) * shift p.1) := by
            intro t
            induction t with
            | zero => intro p; simp
            | succ t iht =>
              intro p
              rw [pow_succ', Equiv.Perm.mul_apply, iht]
              simp only [τ₂, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_one]
              congr 1; ring
          have hu1 : τ₂ ^ u = 1 := by
            apply Equiv.ext; intro p
            rw [hpow u p, ZMod.natCast_self, zero_mul, add_zero]; rfl
          have hsu : (Equiv.Perm.sign τ₂) ^ u = 1 := by
            rw [← map_pow, hu1, map_one]
          obtain ⟨t, ht⟩ := hu_odd
          have hsu' : (Equiv.Perm.sign τ₂) ^ (2 * t + 1) = 1 := ht ▸ hsu
          rw [pow_add, pow_mul, pow_one,
              show (Equiv.Perm.sign τ₂) ^ 2 = 1 from Int.units_sq _,
              one_pow, one_mul] at hsu'
          exact hsu'
        have hpow_odd : ∀ (s : ℤˣ) (t : ℕ), Odd t → s ^ t = s := fun s t ⟨q, hq⟩ => by
          rw [hq, pow_add, pow_mul, pow_one, Int.units_sq, one_pow, one_mul]
        rw [← hfac, Equiv.Perm.sign_permCongr, map_mul, map_mul, hsign_τ1, hsign_τ2, hsign_τ3,
            hpow_odd _ u hu_odd, hpow_odd _ v hv_odd, mul_one, Units.val_mul,
            ih v hv_lt hv_odd k hcop_v, ih u hu_lt hu_odd k hcop_u,
            ← jacobiSym.mul_right' k (by omega) (by omega), hvu]

/-! ### Part 6: Combine all parts to prove `OMA.S_mo_496006_c2.main` -/

lemma g_int_eq_jacobiSym (m : ℕ) (k : ℤ) :
    g (2 * m + 1) k = (jacobiSym k (2 * m + 1) : ℝ) := by
  set n := 2 * m + 1
  have hn_pos : 0 < n := by omega
  have hodd : Odd n := ⟨m, rfl⟩
  have hneI : (-Complex.I) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr Complex.I_ne_zero)
  by_cases hcop : k.gcd n = 1
  · set kn : ℕ := (k % n).toNat
    have hmod_nn : 0 ≤ k % n := Int.emod_nonneg k (by omega)
    have hkn_cast : (kn : ℤ) = k % n := Int.toNat_of_nonneg hmod_nn
    have hkn_cop : kn.Coprime n := by
      have hcg : (k % n).gcd n = k.gcd n := by rw [Int.gcd_emod]
      rw [hcop] at hcg
      have hta : (k % n).toNat = (k % n).natAbs := by omega
      change kn.gcd n = 1
      change (k % n).toNat.gcd n = 1
      rw [hta]; exact hcg
    let w : (ZMod n)ˣ := ZMod.unitOfCoprime kn hkn_cop
    let φ : Idx m ≃ ZMod n :=
      { toFun := fun a => (idxVal m a : ZMod n)
        invFun := fun x => finEquivIdx m ⟨((x.val + m) % n), Nat.mod_lt _ hn_pos⟩
        left_inv := fun a => by
          obtain ⟨j, rfl⟩ := (finEquivIdx m).surjective a
          dsimp only
          rw [idxVal_finEquivIdx]
          have hval : ((((j.val : ℤ) - (m : ℤ) : ℤ) : ZMod n).val + m) % n = j.val := by
            have hcast : ((((j.val : ℤ) - (m : ℤ) : ℤ) : ZMod n) + (m : ZMod n)) = (j.val : ZMod n) := by
              push_cast; ring
            have hmod : (((((j.val : ℤ) - (m : ℤ) : ℤ) : ZMod n).val + m : ℕ) : ZMod n) =
                (j.val : ZMod n) := by
              simp [Nat.cast_add, ZMod.natCast_zmod_val, hcast]
            have hlt : j.val < n := j.isLt
            calc ((((j.val : ℤ) - (m : ℤ) : ℤ) : ZMod n).val + m) % n
                = (((((j.val : ℤ) - (m : ℤ) : ℤ) : ZMod n).val + m : ℕ) : ZMod n).val := by
                    exact (@ZMod.val_natCast n ((((j.val : ℤ) - (m : ℤ) : ℤ) : ZMod n).val + m)).symm
              _ = (j.val : ZMod n).val := by rw [hmod]
              _ = j.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          congr 1; apply Fin.ext; exact hval
        right_inv := fun x => by
          dsimp only
          rw [idxVal_finEquivIdx]
          change (((((x.val + m) % n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ZMod n) = x
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
          have hmod_z : (((x.val + m) % n : ℕ) : ZMod n) = ((x.val + m : ℕ) : ZMod n) :=
            ZMod.natCast_mod (x.val + m) n
          rw [hmod_z, Nat.cast_add, add_sub_cancel_right, ZMod.natCast_zmod_val] }
    let σ : Equiv.Perm (Idx m) := φ.symm.permCongr (mulPerm w)
    have hcongr_all : ∀ a : Idx m, (idxVal m (σ a) : ZMod n) = (k : ZMod n) * (idxVal m a : ZMod n) := by
      intro a
      have hkw : (w : ZMod n) = (k : ZMod n) := by
        change (kn : ZMod n) = (k : ZMod n)
        rw [show (kn : ZMod n) = ((kn : ℤ) : ZMod n) by simp, hkn_cast]
        exact ZMod.intCast_mod k n
      calc (idxVal m (σ a) : ZMod n)
          = φ (φ.symm (mulPerm w (φ a))) := rfl
        _ = mulPerm w (φ a) := φ.apply_symm_apply _
        _ = (w : ZMod n) * (idxVal m a : ZMod n) := rfl
        _ = (k : ZMod n) * (idxVal m a : ZMod n) := by rw [hkw]
    have hpermF : Fmat m k = (Fmat m 1).submatrix σ id := by
      ext a b
      change ((1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (idxVal m a : ℂ) * (idxVal m b : ℂ) * ((k : ℤ) : ℝ) /
            ((2 * m + 1 : ℕ) : ℂ)) =
        ((1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (idxVal m (σ a) : ℂ) * (idxVal m b : ℂ) * (1 : ℝ) /
            ((2 * m + 1 : ℕ) : ℂ))
      refine congrArg (fun z => ((1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * z) ?_
      have hzdvd : (n : ℤ) ∣ idxVal m (σ a) - k * idxVal m a := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; exact sub_eq_zero.mpr (hcongr_all a)
      obtain ⟨t, ht⟩ := hzdvd
      have hdiff_eq : idxVal m (σ a) = k * idxVal m a + (n : ℤ) * t := by linarith
      have hsplit : 2 * Real.pi * Complex.I * ((k * idxVal m a + (n : ℤ) * t : ℤ) : ℂ) *
            (idxVal m b : ℂ) * ((1 : ℝ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * (idxVal m a : ℂ) * (idxVal m b : ℂ) * ((k : ℝ) : ℂ) /
            ((2 * m + 1 : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * ((t * idxVal m b : ℤ) : ℂ) := by
        have hnc : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        change 2 * Real.pi * Complex.I * ((k * idxVal m a + ((2 * m + 1 : ℕ) : ℤ) * t : ℤ) : ℂ) *
            (idxVal m b : ℂ) * ((1 : ℝ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ) = _
        field_simp [hnc]; push_cast; ring
      rw [show 2 * Real.pi * Complex.I * (idxVal m (σ a) : ℂ) * (idxVal m b : ℂ) * ((1 : ℝ) : ℂ) /
            ((2 * m + 1 : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * ((k * idxVal m a + (n : ℤ) * t : ℤ) : ℂ) *
            (idxVal m b : ℂ) * ((1 : ℝ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ) by rw [hdiff_eq]]
      rw [hsplit, Complex.exp_add]
      have h1 : Complex.exp (2 * Real.pi * Complex.I * ((t * idxVal m b : ℤ) : ℂ)) = 1 := by
        simpa [Complex.ofReal_intCast] using
          (exp_2pi_I_mul_eq_one_iff ((t * idxVal m b : ℤ) : ℝ)).mpr ⟨t * idxVal m b, rfl⟩
      rw [h1, mul_one]
    have hdet : (Fmat m k).det = (Equiv.Perm.sign σ : ℂ) * (-Complex.I) ^ m := by
      rw [hpermF, Matrix.det_permute, det_Fmat_eq m 1, g_one m, Complex.ofReal_one, mul_one]
    rw [det_Fmat_eq m k] at hdet
    have hgc : (g n k : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      apply mul_left_cancel₀ hneI
      calc (-Complex.I) ^ m * (g n k : ℂ) = (Equiv.Perm.sign σ : ℂ) * (-Complex.I) ^ m := hdet
        _ = (-Complex.I) ^ m * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by push_cast; ring
    have hg_sign : g n k = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by exact_mod_cast hgc
    haveI : NeZero n := ⟨by omega⟩
    rw [hg_sign, Equiv.Perm.sign_permCongr, sign_mulPerm_eq_jacobiSym n hodd k hcop]
  · have hjac0 : jacobiSym k n = 0 := by
      haveI : NeZero n := ⟨by omega⟩
      exact jacobiSym.eq_zero_iff_not_coprime.mpr hcop
    rw [hjac0, Int.cast_zero]
    by_cases hm : m = 0
    · subst hm; simp [n] at hcop
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hd_pos : 0 < k.gcd n := Nat.gcd_pos_of_pos_right _ hn_pos
      have hd_dvd_n : k.gcd n ∣ n := by
        have : (k.gcd n : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right k n
        exact_mod_cast this
      have hd_ge3 : 3 ≤ k.gcd n := by
        have hne2 : k.gcd n ≠ 2 := fun h2 => by
          have : 2 ∣ n := h2 ▸ hd_dvd_n; omega
        omega
      have hq_le_m : n / k.gcd n ≤ m := by
        have hmul : k.gcd n * (n / k.gcd n) = 2 * m + 1 := Nat.mul_div_cancel' hd_dvd_n
        nlinarith
      have hq_pos : 0 < n / k.gcd n := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) hd_pos
      have hrows_eq : ∀ b : Idx m,
          Fmat m k (Sum.inl ⟨n / k.gcd n, by omega⟩) b = Fmat m k (Sum.inl 0) b := by
        intro b
        set g0 : ℕ := k.gcd n
        have hzero : Fmat m k (Sum.inl 0) b = ((1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
          simp [Fmat, idxVal]
        rw [hzero]
        dsimp only [Fmat]
        suffices h : Complex.exp (2 * Real.pi * Complex.I * (idxVal m (Sum.inl ⟨n / g0, by omega⟩) : ℂ) *
            (idxVal m b : ℂ) * ((k : ℝ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ)) = 1 by
          rw [h, mul_one]
        obtain ⟨t, ht⟩ := Int.gcd_dvd_left k n
        have hmul : (n / g0 : ℕ) * g0 = n := Nat.div_mul_cancel hd_dvd_n
        have harg : 2 * Real.pi * Complex.I * (idxVal m (Sum.inl ⟨n / g0, by omega⟩) : ℂ) *
            (idxVal m b : ℂ) * ((k : ℝ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ) =
            2 * Real.pi * Complex.I * (((t * idxVal m b : ℤ) : ℝ) : ℂ) := by
          have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hc : ((n / g0 : ℕ) : ℂ) * (g0 : ℂ) = (n : ℂ) := by exact_mod_cast hmul
          have hkc : ((k : ℝ) : ℂ) = (g0 : ℂ) * (t : ℂ) := by
            rw [Complex.ofReal_intCast, show k = (g0 : ℤ) * t from ht]; push_cast; ring
          change 2 * Real.pi * Complex.I * (((n / g0 : ℕ) : ℤ) : ℂ) * (idxVal m b : ℂ) *
              ((k : ℝ) : ℂ) / (n : ℂ) = _
          rw [hkc]; field_simp [hnc]; push_cast
          calc ((n / g0 : ℕ) : ℂ) * (idxVal m b : ℂ) * (g0 : ℂ) * (t : ℂ)
              = (((n / g0 : ℕ) : ℂ) * (g0 : ℂ)) * (t : ℂ) * (idxVal m b : ℂ) := by ring
            _ = (n : ℂ) * (t : ℂ) * (idxVal m b : ℂ) := by rw [hc]
            _ = _ := by ring
        rw [harg]
        exact (exp_2pi_I_mul_eq_one_iff ((t * idxVal m b : ℤ) : ℝ)).mpr ⟨t * idxVal m b, rfl⟩
      have hdet0 : (Fmat m k).det = 0 :=
        Matrix.det_zero_of_row_eq
          (show (Sum.inl ⟨n / k.gcd n, by omega⟩ : Idx m) ≠ Sum.inl 0 by
            intro h; injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega)
          (funext hrows_eq)
      rw [det_Fmat_eq m k, mul_eq_zero, or_iff_right hneI] at hdet0
      exact Complex.ofReal_eq_zero.mp hdet0

end OMA.P_mo_496006_c2

theorem OMA.solution : type_of% @OMA.S_mo_496006_c2.main := by
  intro n hn3 hodd
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hneI : (-Complex.I) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr Complex.I_ne_zero)
  have hnorm_eq : ∀ r : ℝ, Complex.normSq (OMA.P_mo_496006_c2.Fmat m r).det =
      OMA.S_mo_496006_c2.g (2 * m + 1) r ^ 2 := by
    intro r
    rw [OMA.P_mo_496006_c2.det_Fmat_eq m r, map_mul, map_pow, Complex.normSq_neg,
        Complex.normSq_I, one_pow, one_mul, Complex.normSq_ofReal]
    ring
  have hbound : ∀ r : ℝ, |OMA.S_mo_496006_c2.g (2 * m + 1) r| ≤ 1 := by
    intro r
    let F' : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ :=
      Matrix.reindex (OMA.P_mo_496006_c2.finEquivIdx m).symm
        (OMA.P_mo_496006_c2.finEquivIdx m).symm (OMA.P_mo_496006_c2.Fmat m r)
    have hdeq : F'.det = (OMA.P_mo_496006_c2.Fmat m r).det :=
      Matrix.det_reindex_self _ _
    have hhad := (OMA.P_mo_496006_c2.hadamard_unit_rows F' fun i => by
      change OMA.P_mo_496006_c2.nsq (fun j => OMA.P_mo_496006_c2.Fmat m r
        (OMA.P_mo_496006_c2.finEquivIdx m i) (OMA.P_mo_496006_c2.finEquivIdx m j)) = 1
      exact OMA.P_mo_496006_c2.nsq_Fmat_row m r _).1
    rw [hdeq, hnorm_eq r] at hhad
    nlinarith [sq_abs (OMA.S_mo_496006_c2.g (2 * m + 1) r), abs_nonneg (OMA.S_mo_496006_c2.g (2 * m + 1) r)]
  refine ⟨OMA.P_mo_496006_c2.g_int_eq_jacobiSym m, hbound, ?_⟩
  intro r s hs
  constructor
  · intro hg
    have hsq : OMA.S_mo_496006_c2.g (2 * m + 1) r ^ 2 = 1 := by
      rw [hg]; rcases hs with rfl | rfl <;> norm_num
    let F' : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ :=
      Matrix.reindex (OMA.P_mo_496006_c2.finEquivIdx m).symm
        (OMA.P_mo_496006_c2.finEquivIdx m).symm (OMA.P_mo_496006_c2.Fmat m r)
    have hdeq : F'.det = (OMA.P_mo_496006_c2.Fmat m r).det :=
      Matrix.det_reindex_self _ _
    have hhad := OMA.P_mo_496006_c2.hadamard_unit_rows F' fun i => by
      change OMA.P_mo_496006_c2.nsq (fun j => OMA.P_mo_496006_c2.Fmat m r
        (OMA.P_mo_496006_c2.finEquivIdx m i) (OMA.P_mo_496006_c2.finEquivIdx m j)) = 1
      exact OMA.P_mo_496006_c2.nsq_Fmat_row m r _
    have hortho := hhad.2.mp (by rw [hdeq, hnorm_eq r, hsq])
    obtain ⟨k, rfl, _⟩ := (OMA.P_mo_496006_c2.Fmat_ortho_iff m hm1 r).mp fun a a' hne => by
      have hne' : (OMA.P_mo_496006_c2.finEquivIdx m).symm a ≠ (OMA.P_mo_496006_c2.finEquivIdx m).symm a' :=
        fun h => hne ((OMA.P_mo_496006_c2.finEquivIdx m).symm.injective h)
      have h0 := hortho _ _ hne'
      change OMA.P_mo_496006_c2.ip
        (fun j => OMA.P_mo_496006_c2.Fmat m r
          (OMA.P_mo_496006_c2.finEquivIdx m ((OMA.P_mo_496006_c2.finEquivIdx m).symm a))
          (OMA.P_mo_496006_c2.finEquivIdx m j))
        (fun j => OMA.P_mo_496006_c2.Fmat m r
          (OMA.P_mo_496006_c2.finEquivIdx m ((OMA.P_mo_496006_c2.finEquivIdx m).symm a'))
          (OMA.P_mo_496006_c2.finEquivIdx m j)) = 0 at h0
      simp only [Equiv.apply_symm_apply] at h0
      exact h0
    refine ⟨k, rfl, ?_⟩
    rw [OMA.P_mo_496006_c2.g_int_eq_jacobiSym m k] at hg
    exact_mod_cast hg
  · rintro ⟨k, rfl, hk⟩
    rw [OMA.P_mo_496006_c2.g_int_eq_jacobiSym m k, hk]
