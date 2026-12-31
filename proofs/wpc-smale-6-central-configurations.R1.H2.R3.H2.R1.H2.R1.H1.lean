import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset

namespace OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H1

private lemma inv_cube_lt_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b ^ 3)⁻¹ < (a ^ 3)⁻¹ := by
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  have hab3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by decide)
  exact inv_strictAnti₀ ha3 hab3

end OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H1

open OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro n m x v l a hm hn hx_inj hxa hva hfx hfv
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let X : Fin n → ℝ := x ∘ σ
  let V : Fin n → ℝ := v ∘ σ
  let M : Fin n → ℝ := m ∘ σ
  have hM : ∀ k, 0 < M k := fun k => hm (σ k)
  have hX_strict : StrictMono X :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx_inj.comp σ.injective)
  have sum_perm_erase (i : Fin n) (f : Fin n → ℝ) :
      (∑ j ∈ univ.erase (σ i), f j) = ∑ k ∈ univ.erase i, f (σ k) := by
    refine Finset.sum_bij (fun j _ => σ.symm j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h => hj.1 (by rw [← h, σ.apply_symm_apply]), mem_univ _⟩
    · intro j₁ _ j₂ _ h
      exact σ.symm.injective h
    · intro k hk
      rw [Finset.mem_erase] at hk
      exact ⟨σ k, Finset.mem_erase.mpr ⟨σ.injective.ne hk.1, mem_univ _⟩, σ.symm_apply_apply k⟩
    · intro j _
      rw [σ.apply_symm_apply]
  have hFX (i : Fin n) :
      ∑ k ∈ univ.erase i, M k * (|X k - X i| ^ 3)⁻¹ * (X k - X i) = l * X i := by
    have h := hfx (σ i)
    rw [sum_perm_erase i (fun j => m j * (|x j - x (σ i)| ^ 3)⁻¹ * (x j - x (σ i)))] at h
    exact h
  have hFV (i : Fin n) :
      ∑ k ∈ univ.erase i, M k * (|X k - X i| ^ 3)⁻¹ * (V k - V i) = l * V i := by
    have h := hfv (σ i)
    rw [sum_perm_erase i (fun j => m j * (|x j - x (σ i)| ^ 3)⁻¹ * (v j - v (σ i)))] at h
    exact h
  have hl_ne : l ≠ 0 := by
    intro hl0
    let imax : Fin n := ⟨n - 1, by omega⟩
    let k0 : Fin n := ⟨0, by omega⟩
    have hk0_lt : k0 < imax := Fin.lt_def.mpr (by dsimp [k0, imax]; omega)
    have hsum := hFX imax
    rw [hl0, zero_mul] at hsum
    have hterm_neg : ∀ k ∈ univ.erase imax,
        M k * (|X k - X imax| ^ 3)⁻¹ * (X k - X imax) < 0 := by
      intro k hk
      have hne : k ≠ imax := (Finset.mem_erase.mp hk).1
      have hk_lt : k < imax := Fin.lt_def.mpr (by
        have := k.isLt
        have : k.val ≠ n - 1 := fun h => hne (Fin.ext h)
        dsimp [imax]; omega)
      have hlt : X k < X imax := hX_strict hk_lt
      have hpos : 0 < M k * (|X k - X imax| ^ 3)⁻¹ :=
        mul_pos (hM k) (inv_pos.mpr (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hlt.ne)) 3))
      exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)
    have hneg : ∑ k ∈ univ.erase imax, M k * (|X k - X imax| ^ 3)⁻¹ * (X k - X imax) < 0 :=
      Finset.sum_neg hterm_neg ⟨k0, Finset.mem_erase.mpr ⟨hk0_lt.ne, mem_univ k0⟩⟩
    linarith
  let lo (r : Fin (n - 1)) : Fin n := ⟨r.val, by omega⟩
  let hi (r : Fin (n - 1)) : Fin n := ⟨r.val + 1, by omega⟩
  have hlo_lt (r : Fin (n - 1)) : lo r < hi r := Fin.lt_def.mpr (by dsimp [lo, hi]; omega)
  have hgap_pos (r : Fin (n - 1)) : 0 < X (hi r) - X (lo r) :=
    sub_pos.mpr (hX_strict (hlo_lt r))
  let ratio (r : Fin (n - 1)) : ℝ := (V (hi r) - V (lo r)) / (X (hi r) - X (lo r))
  have hne_I : (univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨r0, _, hr0_max⟩ := Finset.exists_max_image univ ratio hne_I
  let c : ℝ := ratio r0
  let Q (k : Fin n) : ℝ := V k - c * X k
  have hQ_step (r : Fin (n - 1)) : Q (hi r) ≤ Q (lo r) := by
    have hle : ratio r ≤ c := hr0_max r (mem_univ r)
    have hmul := (div_le_iff₀ (hgap_pos r)).mp hle
    dsimp [Q]
    linarith
  have hQ_anti_nat : ∀ (d : ℕ) (a0 : ℕ) (ha : a0 + d < n),
      Q ⟨a0 + d, ha⟩ ≤ Q ⟨a0, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro a0 ha
      simp
    | succ d ih =>
      intro a0 ha
      let r : Fin (n - 1) := ⟨a0 + d, by omega⟩
      have h1 : Q ⟨a0 + d + 1, ha⟩ ≤ Q ⟨a0 + d, by omega⟩ := hQ_step r
      have h2 : Q ⟨a0 + d, by omega⟩ ≤ Q ⟨a0, by omega⟩ := ih a0 (by omega)
      exact le_trans h1 h2
  have hQ_anti : Antitone Q := by
    intro a1 b1 hab
    have hle : a1.val ≤ b1.val := Fin.le_def.mp hab
    have heq : b1 = ⟨a1.val + (b1.val - a1.val), by omega⟩ := by
      ext; dsimp; omega
    rw [heq]
    simpa only [Fin.eta] using hQ_anti_nat (b1.val - a1.val) a1.val (by omega)
  have hQ_eq : Q (hi r0) = Q (lo r0) := by
    have hne : X (hi r0) - X (lo r0) ≠ 0 := (hgap_pos r0).ne'
    dsimp [Q, c, ratio]
    field_simp [hne]
    ring
  have hFQ (i : Fin n) :
      ∑ k ∈ univ.erase i, M k * (|X k - X i| ^ 3)⁻¹ * (Q k - Q i) = l * Q i := by
    have h : (∑ k ∈ univ.erase i, M k * (|X k - X i| ^ 3)⁻¹ * (Q k - Q i)) =
        (∑ k ∈ univ.erase i, M k * (|X k - X i| ^ 3)⁻¹ * (V k - V i)) -
        c * (∑ k ∈ univ.erase i, M k * (|X k - X i| ^ 3)⁻¹ * (X k - X i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [Q]; ring
    rw [h, hFV i, hFX i]
    dsimp [Q]; ring
  let i0 := lo r0
  let i1 := hi r0
  let α := Q i0
  have hi01 : i0 ≠ i1 := (hlo_lt r0).ne
  have hQi1 : Q i1 = α := hQ_eq
  let S := (univ.erase i0).erase i1
  have hS_i1 : ∑ k ∈ univ.erase i1, M k * (|X k - X i1| ^ 3)⁻¹ * (Q k - α) =
      ∑ k ∈ S, M k * (|X k - X i1| ^ 3)⁻¹ * (Q k - α) := by
    have hmem : i0 ∈ univ.erase i1 := Finset.mem_erase.mpr ⟨hi01, mem_univ i0⟩
    have hset : (univ.erase i1).erase i0 = S := by
      ext k; simp [S, Finset.mem_erase, and_comm]
    rw [← Finset.sum_erase_add (univ.erase i1) _ hmem, hset]
    have hz : M i0 * (|X i0 - X i1| ^ 3)⁻¹ * (Q i0 - α) = 0 := by
      dsimp [α]; ring
    rw [hz, add_zero]
  have hS_i0 : ∑ k ∈ univ.erase i0, M k * (|X k - X i0| ^ 3)⁻¹ * (Q k - α) =
      ∑ k ∈ S, M k * (|X k - X i0| ^ 3)⁻¹ * (Q k - α) := by
    have hmem : i1 ∈ univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, mem_univ i1⟩
    rw [← Finset.sum_erase_add (univ.erase i0) _ hmem]
    have hz : M i1 * (|X i1 - X i0| ^ 3)⁻¹ * (Q i1 - α) = 0 := by
      rw [hQi1, sub_self, mul_zero]
    rw [hz, add_zero]
  have hdiff_zero :
      ∑ k ∈ S, M k * ((|X k - X i1| ^ 3)⁻¹ - (|X k - X i0| ^ 3)⁻¹) * (Q k - α) = 0 := by
    have h1 := hFQ i1
    have h0 := hFQ i0
    rw [hQi1] at h1
    change ∑ k ∈ univ.erase i0, M k * (|X k - X i0| ^ 3)⁻¹ * (Q k - α) = l * α at h0
    rw [hS_i1] at h1
    rw [hS_i0] at h0
    have hsub : (∑ k ∈ S, M k * ((|X k - X i1| ^ 3)⁻¹ - (|X k - X i0| ^ 3)⁻¹) * (Q k - α)) =
        (∑ k ∈ S, M k * (|X k - X i1| ^ 3)⁻¹ * (Q k - α)) -
        (∑ k ∈ S, M k * (|X k - X i0| ^ 3)⁻¹ * (Q k - α)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsub, h1, h0, sub_self]
  have hterm_np : ∀ k ∈ S,
      M k * ((|X k - X i1| ^ 3)⁻¹ - (|X k - X i0| ^ 3)⁻¹) * (Q k - α) ≤ 0 ∧
      ((|X k - X i1| ^ 3)⁻¹ - (|X k - X i0| ^ 3)⁻¹) ≠ 0 := by
    intro k hk
    have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk_cases : k < i0 ∨ i1 < k := by
      have hne1 : k.val ≠ r0.val + 1 := fun h => hk1 (Fin.ext h)
      have hne0 : k.val ≠ r0.val := fun h => hk0 (Fin.ext h)
      by_cases hlt : k.val < r0.val
      · exact Or.inl (Fin.lt_def.mpr hlt)
      · exact Or.inr (Fin.lt_def.mpr (by dsimp [i1, hi]; omega))
    rcases hk_cases with hlt | hgt
    · have hXk0 : X k < X i0 := hX_strict hlt
      have hX01 : X i0 < X i1 := hX_strict (hlo_lt r0)
      have ha_pos : 0 < X i0 - X k := sub_pos.mpr hXk0
      have hab : X i0 - X k < X i1 - X k := by linarith
      have habs0 : |X k - X i0| = X i0 - X k := by rw [abs_sub_comm, abs_of_pos ha_pos]
      have habs1 : |X k - X i1| = X i1 - X k := by
        rw [abs_sub_comm, abs_of_pos (lt_trans ha_pos hab)]
      have hw_lt : (|X k - X i1| ^ 3)⁻¹ < (|X k - X i0| ^ 3)⁻¹ := by
        rw [habs0, habs1]; exact inv_cube_lt_of_lt ha_pos hab
      have hw_neg : (|X k - X i1| ^ 3)⁻¹ - (|X k - X i0| ^ 3)⁻¹ < 0 := sub_neg.mpr hw_lt
      have hQ_ge : 0 ≤ Q k - α := sub_nonneg.mpr (hQ_anti hlt.le)
      exact ⟨mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hM k).le hw_neg.le) hQ_ge, hw_neg.ne⟩
    · have hX01 : X i0 < X i1 := hX_strict (hlo_lt r0)
      have hX1k : X i1 < X k := hX_strict hgt
      have ha_pos : 0 < X k - X i1 := sub_pos.mpr hX1k
      have hab : X k - X i1 < X k - X i0 := by linarith
      have habs1 : |X k - X i1| = X k - X i1 := abs_of_pos ha_pos
      have habs0 : |X k - X i0| = X k - X i0 := abs_of_pos (lt_trans ha_pos hab)
      have hw_gt : (|X k - X i0| ^ 3)⁻¹ < (|X k - X i1| ^ 3)⁻¹ := by
        rw [habs0, habs1]; exact inv_cube_lt_of_lt ha_pos hab
      have hw_pos : 0 < (|X k - X i1| ^ 3)⁻¹ - (|X k - X i0| ^ 3)⁻¹ := sub_pos.mpr hw_gt
      have hQ_le : Q k - α ≤ 0 := by
        rw [← hQi1]; exact sub_nonpos.mpr (hQ_anti hgt.le)
      exact ⟨mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hM k).le hw_pos.le) hQ_le, hw_pos.ne'⟩
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonpos (fun k hk => (hterm_np k hk).1)).mp hdiff_zero
  have hQ_const : ∀ k : Fin n, Q k = α := by
    intro k
    by_cases hk0 : k = i0
    · subst hk0; rfl
    · by_cases hk1 : k = i1
      · subst hk1; exact hQi1
      · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hk1, Finset.mem_erase.mpr ⟨hk0, mem_univ k⟩⟩
        have htz := hall_zero k hkS
        have hcoeff_ne : M k * ((|X k - X i1| ^ 3)⁻¹ - (|X k - X i0| ^ 3)⁻¹) ≠ 0 :=
          mul_ne_zero (hM k).ne' (hterm_np k hkS).2
        have hsub0 : Q k - α = 0 := (mul_eq_zero.mp htz).resolve_left hcoeff_ne
        linarith
  have hα_zero : α = 0 := by
    have h0 := hFQ i0
    have hlhs0 : ∑ k ∈ univ.erase i0, M k * (|X k - X i0| ^ 3)⁻¹ * (Q k - Q i0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hQ_const k, hQ_const i0, sub_self, mul_zero]
    rw [hlhs0, hQ_const i0] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hl_ne
  have hv_lin : ∀ j : Fin n, v j = c * x j := by
    intro j
    have hQj := hQ_const (σ.symm j)
    rw [hα_zero] at hQj
    dsimp [Q, V, X] at hQj
    rw [σ.apply_symm_apply] at hQj
    linarith
  have hc_zero : c = 0 := by
    have ha_eq := hv_lin a
    rw [hva, hxa, mul_one] at ha_eq
    exact ha_eq.symm
  intro j
  rw [hv_lin j, hc_zero, zero_mul]
