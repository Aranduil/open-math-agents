import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H2

open EuclideanGeometry Metric Finset
open scoped InnerProductSpace Classical

private abbrev det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private noncomputable def rot90 (u : ℝ²) : ℝ² := WithLp.toLp 2 ![-u 1, u 0]

private lemma inner_eq_coords (u v : ℝ²) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_coords (u : ℝ²) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

private lemma rot90_coords (u : ℝ²) :
    rot90 u 0 = -u 1 ∧ rot90 u 1 = u 0 := ⟨rfl, rfl⟩

private lemma inner_rot90_self (u : ℝ²) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_eq_coords, (rot90_coords u).1, (rot90_coords u).2]
  ring

private lemma norm_sq_rot90 (u : ℝ²) : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_coords, norm_sq_eq_coords, (rot90_coords u).1, (rot90_coords u).2]
  ring

private lemma pythagoras_orthonormal {u w : ℝ²} (hu : ‖u‖ = 1) :
    inner ℝ w u ^ 2 + inner ℝ w (rot90 u) ^ 2 = ‖w‖ ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← norm_sq_eq_coords, hu]; norm_num
  rw [inner_eq_coords, inner_eq_coords, norm_sq_eq_coords,
    (rot90_coords u).1, (rot90_coords u).2]
  have hid : (w 0 * u 0 + w 1 * u 1) ^ 2 + (w 0 * -u 1 + w 1 * u 0) ^ 2 =
      (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
  rw [hid, hu2, one_mul]

/-- In `ℝ²`, three unit vectors cannot all have pairwise inner products strictly in `(-1/2, 1/2)`. -/
private lemma no_three_unit_inner_lt_half {w₁ w₂ w₃ : ℝ²}
    (h1 : ‖w₁‖ = 1) (h2 : ‖w₂‖ = 1) (h3 : ‖w₃‖ = 1)
    (h12 : |inner ℝ w₁ w₂| < 1 / 2)
    (h13 : |inner ℝ w₁ w₃| < 1 / 2)
    (h23 : |inner ℝ w₂ w₃| < 1 / 2) : False := by
  have hn1 : w₁ 0 ^ 2 + w₁ 1 ^ 2 = 1 := by rw [← norm_sq_eq_coords, h1]; norm_num
  have hn2 : w₂ 0 ^ 2 + w₂ 1 ^ 2 = 1 := by rw [← norm_sq_eq_coords, h2]; norm_num
  have hn3 : w₃ 0 ^ 2 + w₃ 1 ^ 2 = 1 := by rw [← norm_sq_eq_coords, h3]; norm_num
  set a := inner ℝ w₁ w₂
  set b := inner ℝ w₁ w₃
  set c := inner ℝ w₂ w₃
  have hgram : 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 = 0 := by
    have hpoly :
        (w₁ 0 ^ 2 + w₁ 1 ^ 2) * (w₂ 0 ^ 2 + w₂ 1 ^ 2) * (w₃ 0 ^ 2 + w₃ 1 ^ 2) +
        2 * (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) * (w₁ 0 * w₃ 0 + w₁ 1 * w₃ 1) *
          (w₂ 0 * w₃ 0 + w₂ 1 * w₃ 1) -
        (w₃ 0 ^ 2 + w₃ 1 ^ 2) * (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) ^ 2 -
        (w₂ 0 ^ 2 + w₂ 1 ^ 2) * (w₁ 0 * w₃ 0 + w₁ 1 * w₃ 1) ^ 2 -
        (w₁ 0 ^ 2 + w₁ 1 ^ 2) * (w₂ 0 * w₃ 0 + w₂ 1 * w₃ 1) ^ 2 = 0 := by ring
    rw [hn1, hn2, hn3] at hpoly
    have ha : a = w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 := inner_eq_coords w₁ w₂
    have hb : b = w₁ 0 * w₃ 0 + w₁ 1 * w₃ 1 := inner_eq_coords w₁ w₃
    have hc : c = w₂ 0 * w₃ 0 + w₂ 1 * w₃ 1 := inner_eq_coords w₂ w₃
    rw [ha, hb, hc]
    linarith
  rw [abs_lt] at h12 h13 h23
  have ha2 : a ^ 2 < 1 / 4 := by nlinarith
  have hb2 : b ^ 2 < 1 / 4 := by nlinarith
  have hc2 : c ^ 2 < 1 / 4 := by nlinarith
  have habc : -(1 / 8) < a * b * c := by
    have hab : |a * b| < 1 / 4 := by
      rw [abs_mul]
      have h1' : |a| < 1 / 2 := abs_lt.mpr h12
      have h2' : |b| < 1 / 2 := abs_lt.mpr h13
      nlinarith [abs_nonneg a, abs_nonneg b]
    have habc' : |a * b * c| < 1 / 8 := by
      rw [abs_mul]
      have h3' : |c| < 1 / 2 := abs_lt.mpr h23
      nlinarith [abs_nonneg (a * b), abs_nonneg c]
    exact (abs_lt.mp habc').1
  linarith

/-- Core rhombus algebra: if `a, b, c, d` have `dist a b = dist c d = dist a c = dist b d = 1`
with `a ≠ d` and `b ≠ c`, then `b + c = a + d`, so `b - a = d - c`, `c - a = d - b`,
and `midpoint ℝ a d = midpoint ℝ b c`. -/
private lemma rhombus_identities {a b c d : ℝ²}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c) :
    b + c = a + d ∧ b - a = d - c ∧ c - a = d - b ∧ midpoint ℝ a d = midpoint ℝ b c := by
  let u : ℝ² := b - a
  let v : ℝ² := c - a
  let w : ℝ² := d - a
  have hu : ‖u‖ ^ 2 = 1 := by
    dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]; norm_num
  have hv : ‖v‖ ^ 2 = 1 := by
    dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]; norm_num
  have hwu : ‖w - u‖ ^ 2 = 1 := by
    have : w - u = d - b := by dsimp only [w, u]; abel
    rw [this, ← dist_eq_norm, dist_comm, hbd]; norm_num
  have hwv : ‖w - v‖ ^ 2 = 1 := by
    have : w - v = d - c := by dsimp only [w, v]; abel
    rw [this, ← dist_eq_norm, dist_comm, hcd]; norm_num
  have h2wu : 2 * inner ℝ w u = ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real] at hwu; linarith
  have h2wv : 2 * inner ℝ w v = ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real] at hwv; linarith
  have horth1 : inner ℝ w (u - v) = 0 := by
    rw [inner_sub_right]; linarith
  have horth2 : inner ℝ (u + v) (u - v) = 0 := by
    rw [inner_add_left, inner_sub_right u u v, inner_sub_right v u v,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
    linarith
  have huv_ne : u - v ≠ 0 := by
    have : u - v = b - c := by dsimp only [u, v]; abel
    rw [this]; exact sub_ne_zero.mpr hbc
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr had.symm
  have hdet0 : det2 w (u + v) = 0 := by
    rw [inner_eq_coords] at horth1 horth2
    have h01 : (u - v) 0 ≠ 0 ∨ (u - v) 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply huv_ne
      ext i; fin_cases i
      · exact h.1
      · exact h.2
    have hmul0 : det2 w (u + v) * (u - v) 0 = 0 := by
      dsimp only [det2]
      linear_combination (u + v) 1 * horth1 - w 1 * horth2
    have hmul1 : det2 w (u + v) * (u - v) 1 = 0 := by
      dsimp only [det2]
      linear_combination -(u + v) 0 * horth1 + w 0 * horth2
    rcases h01 with h0 | h1
    · exact (mul_eq_zero.mp hmul0).resolve_right h0
    · exact (mul_eq_zero.mp hmul1).resolve_right h1
  have hin_w : inner ℝ (u + v) w = ‖w‖ ^ 2 := by
    rw [inner_add_left, real_inner_comm w u, real_inner_comm w v]
    linarith
  have hlag : inner ℝ (u + v) w ^ 2 + det2 w (u + v) ^ 2 = ‖u + v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]
    ring
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hnorm_uv : ‖u + v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [hin_w, hdet0] at hlag
    nlinarith
  have hdiff0 : ‖(u + v) - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm_uv, hin_w]
    ring
  have huv_eq_w : u + v = w := by
    have : ‖(u + v) - w‖ = 0 := by nlinarith [norm_nonneg ((u + v) - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hbc_ad : b + c = a + d := by
    have h1 : b - a + (c - a) = d - a := huv_eq_w
    ext i
    have hi := congrArg (fun z : ℝ² => z i) h1
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  refine ⟨hbc_ad, ?_, ?_, ?_⟩
  · ext i
    have hi := congrArg (fun z : ℝ² => z i) hbc_ad
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  · ext i
    have hi := congrArg (fun z : ℝ² => z i) hbc_ad
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  · rw [midpoint_eq_smul_add, midpoint_eq_smul_add, hbc_ad]

/-- In a triangle-free unit-separated set, a rhombus has diagonals strictly greater than `1`,
sides with `|inner (b - a) (c - a)| < 1/2`, and all four vertices strictly inside `B(z, √3/2)`. -/
private lemma rhombus_geometry {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    {a b c d : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c) :
    |inner ℝ (b - a) (c - a)| < 1 / 2 ∧
    ‖a - midpoint ℝ a d‖ ^ 2 < 3 / 4 ∧
    ‖b - midpoint ℝ a d‖ ^ 2 < 3 / 4 ∧
    ‖c - midpoint ℝ a d‖ ^ 2 < 3 / 4 ∧
    ‖d - midpoint ℝ a d‖ ^ 2 < 3 / 4 ∧
    0 < ‖a - midpoint ℝ a d‖ ∧ 0 < ‖b - midpoint ℝ a d‖ := by
  obtain ⟨hsum, hba_dc, hca_db, hmid⟩ := rhombus_identities hab hcd hac hbd had hbc
  have hdist_ad : 1 < dist a d := by
    have hge := hsep a ha d hd had
    refine lt_of_le_of_ne hge fun heq => hnotri ⟨a, ha, b, hb, d, hd, hab, hbd, heq.symm⟩
  have hdist_bc : 1 < dist b c := by
    have hge := hsep b hb c hc hbc
    refine lt_of_le_of_ne hge fun heq => hnotri ⟨a, ha, b, hb, c, hc, hab, heq.symm, hac⟩
  let u := b - a
  let v := c - a
  have hu : ‖u‖ ^ 2 = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]; norm_num
  have hv : ‖v‖ ^ 2 = 1 := by dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]; norm_num
  have huv_add : u + v = d - a := by
    ext i
    have hi := congrArg (fun z : ℝ² => z i) hsum
    simp only [u, v, PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  have huv_sub : u - v = b - c := by dsimp only [u, v]; abel
  have had_sq : 1 < ‖u + v‖ ^ 2 := by
    rw [huv_add, ← dist_eq_norm, dist_comm]
    nlinarith
  have hbc_sq : 1 < ‖u - v‖ ^ 2 := by
    rw [huv_sub, ← dist_eq_norm]
    nlinarith
  have hin : |inner ℝ u v| < 1 / 2 := by
    rw [norm_add_sq_real] at had_sq
    rw [norm_sub_sq_real] at hbc_sq
    rw [abs_lt]
    constructor <;> linarith
  have ha_mid : a - midpoint ℝ a d = -(1 / 2 : ℝ) • (d - a) := by
    rw [midpoint_eq_smul_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hd_mid : d - midpoint ℝ a d = (1 / 2 : ℝ) • (d - a) := by
    rw [midpoint_eq_smul_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hb_mid : b - midpoint ℝ a d = (1 / 2 : ℝ) • (b - c) := by
    rw [hmid, midpoint_eq_smul_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hc_mid : c - midpoint ℝ a d = -(1 / 2 : ℝ) • (b - c) := by
    rw [hmid, midpoint_eq_smul_add]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hpar : ‖d - a‖ ^ 2 + ‖b - c‖ ^ 2 = 4 := by
    have h1 := norm_add_sq_real u v
    have h2 := norm_sub_sq_real u v
    rw [huv_add] at h1
    rw [huv_sub] at h2
    linarith
  have hna : ‖a - midpoint ℝ a d‖ ^ 2 = ‖d - a‖ ^ 2 / 4 := by
    rw [ha_mid, norm_smul, Real.norm_eq_abs]; norm_num; ring
  have hnd : ‖d - midpoint ℝ a d‖ ^ 2 = ‖d - a‖ ^ 2 / 4 := by
    rw [hd_mid, norm_smul, Real.norm_eq_abs]; norm_num; ring
  have hnb : ‖b - midpoint ℝ a d‖ ^ 2 = ‖b - c‖ ^ 2 / 4 := by
    rw [hb_mid, norm_smul, Real.norm_eq_abs]; norm_num; ring
  have hnc : ‖c - midpoint ℝ a d‖ ^ 2 = ‖b - c‖ ^ 2 / 4 := by
    rw [hc_mid, norm_smul, Real.norm_eq_abs]; norm_num; ring
  have hda_pos : 0 < ‖a - midpoint ℝ a d‖ := by
    rw [ha_mid, norm_smul, Real.norm_eq_abs]
    have : 0 < ‖d - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr had.symm)
    positivity
  have hdb_pos : 0 < ‖b - midpoint ℝ a d‖ := by
    rw [hb_mid, norm_smul, Real.norm_eq_abs]
    have : 0 < ‖b - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbc)
    positivity
  rw [huv_add] at had_sq
  rw [huv_sub] at hbc_sq
  refine ⟨hin, by linarith, by linarith, by linarith, by linarith, hda_pos, hdb_pos⟩

/-- At most 5 unit-separated points can lie in the open disk of radius `√3/2` around any point `z`. -/
private lemma card_lt_six_in_ball_sqrt3_div_2 {S : Finset ℝ²} {z : ℝ²}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y)
    (hball : ∀ x ∈ S, ‖x - z‖ ^ 2 < 3 / 4)
    (hne : ∀ x ∈ S, x ≠ z) : S.card < 6 := by
  by_contra hge
  push Not at hge
  let ang : ℝ² → ℝ := fun x => (⟨(x - z) 0, (x - z) 1⟩ : ℂ).arg
  let k := S.card
  let eS : Fin k ≃ ↥S := S.equivFin.symm
  let key : Fin k → ℝ := fun i => ang (eS i).1
  let τ : Equiv.Perm (Fin k) := Tuple.sort key
  let σ : Fin k ≃ ↥S := τ.trans eS
  have hmono : Monotone (fun i : Fin k => ang (σ i).1) := Tuple.monotone_sort key
  let θ : Fin k → ℝ := fun i => ang (σ i).1
  -- The k circular gaps around (-π, π] sum to 2π, so at least one gap is ≤ π/3
  let gap : Fin k → ℝ := fun i =>
    if h : i.val + 1 < k then θ ⟨i.val + 1, h⟩ - θ i
    else (θ ⟨0, by omega⟩ + 2 * Real.pi) - θ i
  have hgap_sum : ∑ i : Fin k, gap i = 2 * Real.pi := by
    have hk_pos : 0 < k := by omega
    let fθ : ℕ → ℝ := fun j =>
      if hj : j < k then θ ⟨j, hj⟩ else θ ⟨0, hk_pos⟩ + 2 * Real.pi
    have hgap_eq : ∀ i : Fin k, gap i = fθ (i.val + 1) - fθ i.val := by
      intro i
      dsimp only [gap, fθ]
      rw [dif_pos i.isLt]
      split_ifs with h <;> rfl
    simp_rw [hgap_eq]
    rw [Fin.sum_univ_eq_sum_range (fun j => fθ (j + 1) - fθ j) k, Finset.sum_range_sub fθ k]
    dsimp only [fθ]
    rw [dif_neg (lt_irrefl k), dif_pos hk_pos]
    ring
  have hex_small : ∃ i : Fin k, gap i ≤ Real.pi / 3 := by
    by_contra hall
    push Not at hall
    have hlt : (k : ℝ) * (Real.pi / 3) < ∑ i : Fin k, gap i := by
      have h1 : ∑ _i : Fin k, (Real.pi / 3) < ∑ i : Fin k, gap i :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i _ => hall i)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
    rw [hgap_sum] at hlt
    have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    nlinarith [Real.pi_pos]
  obtain ⟨i, hi_le⟩ := hex_small
  -- Extract the pair of distinct points (x, y) achieving gap i
  have hpair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ 1 / 2 ≤ Real.cos (ang y - ang x) := by
    by_cases hlt : i.val + 1 < k
    · let j : Fin k := ⟨i.val + 1, hlt⟩
      refine ⟨(σ i).1, (σ i).2, (σ j).1, (σ j).2, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val (σ.injective (Subtype.ext h))
        dsimp [j] at this; omega
      · have hge0 : 0 ≤ ang (σ j).1 - ang (σ i).1 := sub_nonneg.mpr (hmono (show i ≤ j by change i.val ≤ i.val + 1; omega))
        have hle' : ang (σ j).1 - ang (σ i).1 ≤ Real.pi / 3 := by
          dsimp only [gap] at hi_le
          rw [dif_pos hlt] at hi_le
          exact hi_le
        have hcos := Real.antitoneOn_cos
          (⟨hge0, hle'.trans (by linarith [Real.pi_pos])⟩ : ang (σ j).1 - ang (σ i).1 ∈ Set.Icc 0 Real.pi)
          (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : Real.pi / 3 ∈ Set.Icc 0 Real.pi)
          hle'
        rwa [Real.cos_pi_div_three] at hcos
    · let j : Fin k := ⟨0, by omega⟩
      refine ⟨(σ i).1, (σ i).2, (σ j).1, (σ j).2, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val (σ.injective (Subtype.ext h))
        dsimp [j] at this; omega
      · have h1 : -Real.pi < ang (σ j).1 := Complex.neg_pi_lt_arg _
        have h2 : ang (σ i).1 ≤ Real.pi := Complex.arg_le_pi _
        have hge0 : 0 ≤ (ang (σ j).1 + 2 * Real.pi) - ang (σ i).1 := by linarith
        have hle' : (ang (σ j).1 + 2 * Real.pi) - ang (σ i).1 ≤ Real.pi / 3 := by
          dsimp only [gap] at hi_le
          rw [dif_neg hlt] at hi_le
          exact hi_le
        have hcos := Real.antitoneOn_cos
          (⟨hge0, hle'.trans (by linarith [Real.pi_pos])⟩ :
            (ang (σ j).1 + 2 * Real.pi) - ang (σ i).1 ∈ Set.Icc 0 Real.pi)
          (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : Real.pi / 3 ∈ Set.Icc 0 Real.pi)
          hle'
        rw [Real.cos_pi_div_three] at hcos
        have hper : Real.cos ((ang (σ j).1 + 2 * Real.pi) - ang (σ i).1) =
            Real.cos (ang (σ j).1 - ang (σ i).1) := by
          rw [show (ang (σ j).1 + 2 * Real.pi) - ang (σ i).1 =
            (ang (σ j).1 - ang (σ i).1) + 2 * Real.pi by ring, Real.cos_add_two_pi]
        rwa [hper] at hcos
  obtain ⟨x, hxS, y, hyS, hxy, hcos⟩ := hpair
  let u := x - z
  let v := y - z
  have hinner_cos : inner ℝ u v = ‖u‖ * ‖v‖ * Real.cos (ang y - ang x) := by
    let cu : ℂ := ⟨u 0, u 1⟩
    let cv : ℂ := ⟨v 0, v 1⟩
    have hnu : ‖cu‖ = ‖u‖ := by
      have hsq : ‖cu‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk, norm_sq_eq_coords]; ring
      nlinarith [norm_nonneg cu, norm_nonneg u]
    have hnv : ‖cv‖ = ‖v‖ := by
      have hsq : ‖cv‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk, norm_sq_eq_coords]; ring
      nlinarith [norm_nonneg cv, norm_nonneg v]
    have hcu0 : cu ≠ 0 := by
      intro h; apply hne x hxS
      apply sub_eq_zero.mp; ext m; fin_cases m
      · exact congrArg Complex.re h
      · exact congrArg Complex.im h
    have hcv0 : cv ≠ 0 := by
      intro h; apply hne y hyS
      apply sub_eq_zero.mp; ext m; fin_cases m
      · exact congrArg Complex.re h
      · exact congrArg Complex.im h
    have hu0 : u 0 = ‖u‖ * Real.cos (ang x) := by
      have := Complex.cos_arg hcu0
      have hre : cu.re = u 0 := rfl
      rw [hre, hnu] at this
      have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne x hxS))
      change u 0 = ‖u‖ * Real.cos cu.arg
      rw [this, mul_div_cancel₀ _ hn]
    have hu1 : u 1 = ‖u‖ * Real.sin (ang x) := by
      have := Complex.sin_arg cu
      have him : cu.im = u 1 := rfl
      rw [him, hnu] at this
      have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne x hxS))
      change u 1 = ‖u‖ * Real.sin cu.arg
      rw [this, mul_div_cancel₀ _ hn]
    have hv0 : v 0 = ‖v‖ * Real.cos (ang y) := by
      have := Complex.cos_arg hcv0
      have hre : cv.re = v 0 := rfl
      rw [hre, hnv] at this
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne y hyS))
      change v 0 = ‖v‖ * Real.cos cv.arg
      rw [this, mul_div_cancel₀ _ hn]
    have hv1 : v 1 = ‖v‖ * Real.sin (ang y) := by
      have := Complex.sin_arg cv
      have him : cv.im = v 1 := rfl
      rw [him, hnv] at this
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne y hyS))
      change v 1 = ‖v‖ * Real.sin cv.arg
      rw [this, mul_div_cancel₀ _ hn]
    rw [inner_eq_coords, hu0, hu1, hv0, hv1, Real.cos_sub]
    ring
  have hdist1 : 1 ≤ ‖u - v‖ ^ 2 := by
    have : u - v = x - y := by dsimp only [u, v]; abel
    rw [this, ← dist_eq_norm]
    have := hsep x hxS y hyS hxy
    nlinarith
  have hin_ge : (1 / 2) * (‖u‖ * ‖v‖) ≤ inner ℝ u v := by
    rw [hinner_cos]
    have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
    nlinarith
  have hu34 : ‖u‖ ^ 2 < 3 / 4 := hball x hxS
  have hv34 : ‖v‖ ^ 2 < 3 / 4 := hball y hyS
  rw [norm_sub_sq_real] at hdist1
  rcases le_total ‖u‖ ‖v‖ with hle | hle
  · nlinarith [norm_nonneg u, norm_nonneg v]
  · nlinarith [norm_nonneg u, norm_nonneg v]

/-- Two rhombi in a triangle-free unit-separated set with the same center have the exact same
4-element vertex set. -/
private lemma unique_rhombus_vertices {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ²}
    (ha₁ : a₁ ∈ X) (hb₁ : b₁ ∈ X) (hc₁ : c₁ ∈ X) (hd₁ : d₁ ∈ X)
    (hab₁ : dist a₁ b₁ = 1) (hcd₁ : dist c₁ d₁ = 1)
    (hac₁ : dist a₁ c₁ = 1) (hbd₁ : dist b₁ d₁ = 1) (had₁ : a₁ ≠ d₁) (hbc₁ : b₁ ≠ c₁)
    (ha₂ : a₂ ∈ X) (hb₂ : b₂ ∈ X) (hc₂ : c₂ ∈ X) (hd₂ : d₂ ∈ X)
    (hab₂ : dist a₂ b₂ = 1) (hcd₂ : dist c₂ d₂ = 1)
    (hac₂ : dist a₂ c₂ = 1) (hbd₂ : dist b₂ d₂ = 1) (had₂ : a₂ ≠ d₂) (hbc₂ : b₂ ≠ c₂)
    (hmid : midpoint ℝ a₁ d₁ = midpoint ℝ a₂ d₂) :
    ({a₂, b₂, c₂, d₂} : Finset ℝ²) = {a₁, b₁, c₁, d₁} := by
  let z := midpoint ℝ a₁ d₁
  have hg₁ := rhombus_geometry hsep hnotri ha₁ hb₁ hc₁ hd₁ hab₁ hcd₁ hac₁ hbd₁ had₁ hbc₁
  have hg₂ := rhombus_geometry hsep hnotri ha₂ hb₂ hc₂ hd₂ hab₂ hcd₂ hac₂ hbd₂ had₂ hbc₂
  obtain ⟨hsum₁, _, _, hmid₁⟩ := rhombus_identities hab₁ hcd₁ hac₁ hbd₁ had₁ hbc₁
  obtain ⟨hsum₂, _, _, hmid₂⟩ := rhombus_identities hab₂ hcd₂ hac₂ hbd₂ had₂ hbc₂
  let R₁ : Finset ℝ² := {a₁, b₁, c₁, d₁}
  let R₂ : Finset ℝ² := {a₂, b₂, c₂, d₂}
  have hcard₁ : R₁.card = 4 := by
    have hne_ab : a₁ ≠ b₁ := fun h => by rw [h, dist_self] at hab₁; norm_num at hab₁
    have hne_ac : a₁ ≠ c₁ := fun h => by rw [h, dist_self] at hac₁; norm_num at hac₁
    have hne_bd : b₁ ≠ d₁ := fun h => by rw [h, dist_self] at hbd₁; norm_num at hbd₁
    have hne_cd : c₁ ≠ d₁ := fun h => by rw [h, dist_self] at hcd₁; norm_num at hcd₁
    simp [R₁, hne_ab, hne_ac, had₁, hbc₁, hne_bd, hne_cd]
  have hcard₂ : R₂.card = 4 := by
    have hne_ab : a₂ ≠ b₂ := fun h => by rw [h, dist_self] at hab₂; norm_num at hab₂
    have hne_ac : a₂ ≠ c₂ := fun h => by rw [h, dist_self] at hac₂; norm_num at hac₂
    have hne_bd : b₂ ≠ d₂ := fun h => by rw [h, dist_self] at hbd₂; norm_num at hbd₂
    have hne_cd : c₂ ≠ d₂ := fun h => by rw [h, dist_self] at hcd₂; norm_num at hcd₂
    simp [R₂, hne_ab, hne_ac, had₂, hbc₂, hne_bd, hne_cd]
  have hsym₁ : ∀ x ∈ R₁, (2 : ℝ) • z - x ∈ R₁ := by
    have h2z_ad : (2 : ℝ) • z = a₁ + d₁ := by
      dsimp only [z]; rw [midpoint_eq_smul_add, smul_smul]; norm_num
    have h2z_bc : (2 : ℝ) • z = b₁ + c₁ := h2z_ad.trans hsum₁.symm
    intro x hx
    simp only [R₁, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · right; right; right; rw [h2z_ad]; abel
    · right; right; left; rw [h2z_bc]; abel
    · right; left; rw [h2z_bc]; abel
    · left; rw [h2z_ad]; abel
  have hsym₂ : ∀ x ∈ R₂, (2 : ℝ) • z - x ∈ R₂ := by
    have h2z_ad : (2 : ℝ) • z = a₂ + d₂ := by
      dsimp only [z]; rw [hmid, midpoint_eq_smul_add, smul_smul]; norm_num
    have h2z_bc : (2 : ℝ) • z = b₂ + c₂ := h2z_ad.trans hsum₂.symm
    intro x hx
    simp only [R₂, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · right; right; right; rw [h2z_ad]; abel
    · right; right; left; rw [h2z_bc]; abel
    · right; left; rw [h2z_bc]; abel
    · left; rw [h2z_ad]; abel
  have hne_z₁ : ∀ w ∈ R₁, w ≠ z := by
    have ha1 : 0 < ‖a₁ - z‖ := hg₁.2.2.2.2.2.1
    have hb1 : 0 < ‖b₁ - z‖ := hg₁.2.2.2.2.2.2
    have hc1 : 0 < ‖c₁ - z‖ := by
      have : c₁ - z = -(b₁ - z) := by
        dsimp only [z]; rw [hmid₁, midpoint_eq_smul_add]
        ext m; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.neg_apply, invOf_eq_inv]; ring
      rw [this, norm_neg]; exact hb1
    have hd1 : 0 < ‖d₁ - z‖ := by
      have : d₁ - z = -(a₁ - z) := by
        dsimp only [z]; rw [midpoint_eq_smul_add]
        ext m; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.neg_apply, invOf_eq_inv]; ring
      rw [this, norm_neg]; exact ha1
    intro w hw hEq
    simp only [R₁, mem_insert, mem_singleton] at hw
    rcases hw with h | h | h | h
    · rw [h] at hEq; rw [hEq, sub_self, norm_zero] at ha1; exact lt_irrefl _ ha1
    · rw [h] at hEq; rw [hEq, sub_self, norm_zero] at hb1; exact lt_irrefl _ hb1
    · rw [h] at hEq; rw [hEq, sub_self, norm_zero] at hc1; exact lt_irrefl _ hc1
    · rw [h] at hEq; rw [hEq, sub_self, norm_zero] at hd1; exact lt_irrefl _ hd1
  have hne_z₂ : ∀ w ∈ R₂, w ≠ z := by
    have ha2 : 0 < ‖a₂ - z‖ := by dsimp only [z]; rw [hmid]; exact hg₂.2.2.2.2.2.1
    have hb2 : 0 < ‖b₂ - z‖ := by dsimp only [z]; rw [hmid]; exact hg₂.2.2.2.2.2.2
    have hc2 : 0 < ‖c₂ - z‖ := by
      have : c₂ - z = -(b₂ - z) := by
        dsimp only [z]; rw [hmid, hmid₂, midpoint_eq_smul_add]
        ext m; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.neg_apply, invOf_eq_inv]; ring
      rw [this, norm_neg]; exact hb2
    have hd2 : 0 < ‖d₂ - z‖ := by
      have : d₂ - z = -(a₂ - z) := by
        dsimp only [z]; rw [hmid, midpoint_eq_smul_add]
        ext m; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.neg_apply, invOf_eq_inv]; ring
      rw [this, norm_neg]; exact ha2
    intro w hw hEq
    simp only [R₂, mem_insert, mem_singleton] at hw
    rcases hw with h | h | h | h
    · rw [h] at hEq; rw [hEq, sub_self, norm_zero] at ha2; exact lt_irrefl _ ha2
    · rw [h] at hEq; rw [hEq, sub_self, norm_zero] at hb2; exact lt_irrefl _ hb2
    · rw [h] at hEq; rw [hEq, sub_self, norm_zero] at hc2; exact lt_irrefl _ hc2
    · rw [h] at hEq; rw [hEq, sub_self, norm_zero] at hd2; exact lt_irrefl _ hd2
  have hsub : R₂ ⊆ R₁ := by
    intro x hx
    by_contra hnot
    let x' := (2 : ℝ) • z - x
    have hx'₂ : x' ∈ R₂ := hsym₂ x hx
    have hx'not : x' ∉ R₁ := by
      intro hmem
      have := hsym₁ x' hmem
      have heq : (2 : ℝ) • z - x' = x := by dsimp only [x']; abel
      exact hnot (heq ▸ this)
    have hne_xx' : x ≠ x' := by
      intro heq
      have hxz : x = z := by
        ext m
        have hm := congrArg (fun w : ℝ² => w m) heq
        simp only [x', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm
        linarith
      exact hne_z₂ x hx hxz
    let S := insert x (insert x' R₁)
    have hS_card : S.card = 6 := by
      rw [card_insert_of_notMem (by simp [hne_xx', hnot]), card_insert_of_notMem hx'not, hcard₁]
    have hS_sub : S ⊆ X := by
      intro w hw
      simp only [S, R₁, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [R₂, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · simp only [R₂, mem_insert, mem_singleton] at hx'₂
        rcases hx'₂ with h | h | h | h <;> rw [h] <;> assumption
      · exact ha₁
      · exact hb₁
      · exact hc₁
      · exact hd₁
    have hS_ball : ∀ w ∈ S, ‖w - z‖ ^ 2 < 3 / 4 := by
      intro w hw
      simp only [S, R₁, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [R₂, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp only [z, hmid]
        · exact hg₂.2.1
        · exact hg₂.2.2.1
        · exact hg₂.2.2.2.1
        · exact hg₂.2.2.2.2.1
      · simp only [R₂, mem_insert, mem_singleton] at hx'₂
        rcases hx'₂ with h | h | h | h <;> rw [h] <;> simp only [z, hmid]
        · exact hg₂.2.1
        · exact hg₂.2.2.1
        · exact hg₂.2.2.2.1
        · exact hg₂.2.2.2.2.1
      · exact hg₁.2.1
      · exact hg₁.2.2.1
      · exact hg₁.2.2.2.1
      · exact hg₁.2.2.2.2.1
    have hS_ne : ∀ w ∈ S, w ≠ z := by
      intro w hw
      simp only [S, mem_insert] at hw
      rcases hw with h | h | h
      · exact h ▸ hne_z₂ x hx
      · exact h ▸ hne_z₂ x' hx'₂
      · exact hne_z₁ w h
    have hlt6 := card_lt_six_in_ball_sqrt3_div_2
      (fun x hx y hy => hsep x (hS_sub hx) y (hS_sub hy)) hS_ball hS_ne
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard₁, hcard₂])

/-- Same-side rhombus uniqueness: if `(a, b)` forms rhombi with `(c₁, d₁)` and `(c₂, d₂)`
on the same side of `b - a`, then `(c₁, d₁) = (c₂, d₂)`. -/
private lemma unique_rhombus_same_side {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    {a b c₁ d₁ c₂ d₂ : ℝ²}
    (ha : a ∈ X) (hb : b ∈ X) (hc₁ : c₁ ∈ X) (hd₁ : d₁ ∈ X) (hc₂ : c₂ ∈ X) (hd₂ : d₂ ∈ X)
    (hab : dist a b = 1)
    (hcd₁ : dist c₁ d₁ = 1) (hac₁ : dist a c₁ = 1) (hbd₁ : dist b d₁ = 1)
    (had₁ : a ≠ d₁) (hbc₁ : b ≠ c₁)
    (hcd₂ : dist c₂ d₂ = 1) (hac₂ : dist a c₂ = 1) (hbd₂ : dist b d₂ = 1)
    (had₂ : a ≠ d₂) (hbc₂ : b ≠ c₂)
    (hside : 0 < inner ℝ (c₁ - a) (rot90 (b - a)) * inner ℝ (c₂ - a) (rot90 (b - a))) :
    (c₁, d₁) = (c₂, d₂) := by
  let u := b - a
  let v₁ := c₁ - a
  let v₂ := c₂ - a
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]
  have hv₁ : ‖v₁‖ = 1 := by dsimp only [v₁]; rw [← dist_eq_norm, dist_comm, hac₁]
  have hv₂ : ‖v₂‖ = 1 := by dsimp only [v₂]; rw [← dist_eq_norm, dist_comm, hac₂]
  have hg₁ := (rhombus_geometry hsep hnotri ha hb hc₁ hd₁ hab hcd₁ hac₁ hbd₁ had₁ hbc₁).1
  have hg₂ := (rhombus_geometry hsep hnotri ha hb hc₂ hd₂ hab hcd₂ hac₂ hbd₂ had₂ hbc₂).1
  have hpy₁ : inner ℝ v₁ u ^ 2 + inner ℝ v₁ (rot90 u) ^ 2 = 1 := by
    rw [pythagoras_orthonormal hu, hv₁]; norm_num
  have hpy₂ : inner ℝ v₂ u ^ 2 + inner ℝ v₂ (rot90 u) ^ 2 = 1 := by
    rw [pythagoras_orthonormal hu, hv₂]; norm_num
  have h1u : |inner ℝ v₁ u| < 1 / 2 := by rw [real_inner_comm]; exact hg₁
  have h2u : |inner ℝ v₂ u| < 1 / 2 := by rw [real_inner_comm]; exact hg₂
  have h1p : 3 / 4 < inner ℝ v₁ (rot90 u) ^ 2 := by
    rw [abs_lt] at h1u; nlinarith
  have h2p : 3 / 4 < inner ℝ v₂ (rot90 u) ^ 2 := by
    rw [abs_lt] at h2u; nlinarith
  have hperp_prod : 3 / 4 < inner ℝ v₁ (rot90 u) * inner ℝ v₂ (rot90 u) := by
    nlinarith [sq_nonneg (inner ℝ v₁ (rot90 u) - inner ℝ v₂ (rot90 u)),
      mul_pos (by linarith : 0 < inner ℝ v₁ (rot90 u) ^ 2) (by linarith : 0 < inner ℝ v₂ (rot90 u) ^ 2),
      sq_nonneg (inner ℝ v₁ (rot90 u) * inner ℝ v₂ (rot90 u) - 3 / 4)]
  have hpara_prod : -(1 / 4) < inner ℝ v₁ u * inner ℝ v₂ u := by
    rw [abs_lt] at h1u h2u; nlinarith
  have hin_eq : inner ℝ v₁ v₂ =
      inner ℝ v₁ u * inner ℝ v₂ u + inner ℝ v₁ (rot90 u) * inner ℝ v₂ (rot90 u) := by
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq_coords, hu]; norm_num
    rw [inner_eq_coords, inner_eq_coords, inner_eq_coords, inner_eq_coords, inner_eq_coords,
      (rot90_coords u).1, (rot90_coords u).2]
    have hid : (v₁ 0 * u 0 + v₁ 1 * u 1) * (v₂ 0 * u 0 + v₂ 1 * u 1) +
        (v₁ 0 * -u 1 + v₁ 1 * u 0) * (v₂ 0 * -u 1 + v₂ 1 * u 0) =
        (u 0 ^ 2 + u 1 ^ 2) * (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) := by ring
    rw [hid, hu2, one_mul]
  have hdist_lt : ‖c₁ - c₂‖ ^ 2 < 1 := by
    have : c₁ - c₂ = v₁ - v₂ := by dsimp only [v₁, v₂]; abel
    rw [this, norm_sub_sq_real, hv₁, hv₂]
    linarith
  have hc_eq : c₁ = c₂ := by
    by_contra hne
    have hge := hsep c₁ hc₁ c₂ hc₂ hne
    rw [dist_eq_norm] at hge
    nlinarith
  have hd_eq : d₁ = d₂ := by
    have h1 := (rhombus_identities hab hcd₁ hac₁ hbd₁ had₁ hbc₁).2.1
    have h2 := (rhombus_identities hab hcd₂ hac₂ hbd₂ had₂ hbc₂).2.1
    subst hc_eq
    ext m
    have hm := congrArg (fun z : ℝ² => z m) (h1.symm.trans h2)
    simp only [PiLp.sub_apply] at hm
    linarith
  exact Prod.ext hc_eq hd_eq

end OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H2

open EuclideanGeometry Metric Finset
open scoped InnerProductSpace Classical
open OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R2_H2_R1_H2_R1.H2 := by
  intro X E A F R T C hsep hnotri
  have hE_mem : ∀ e, e ∈ E ↔ e.1 ∈ X ∧ e.2 ∈ X ∧ dist e.1 e.2 = 1 := by
    intro e; simp [E, and_assoc]
  have hA_symm : ∀ e f, A e f → A f e := by
    intro e f ⟨h1, h2, h3, h4⟩
    exact ⟨h2.symm, h1.symm, by rwa [dist_comm], by rwa [dist_comm]⟩
  have hA_swap : ∀ e f, A e f → A e.swap f.swap := by
    intro e f ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, h4, h3⟩
  have hE_swap : ∀ e, e ∈ E → e.swap ∈ E := by
    intro e he
    rw [hE_mem] at he ⊢
    exact ⟨he.2.1, he.1, by simp only [Prod.swap]; rw [dist_comm]; exact he.2.2⟩
  have hR_symm : ∀ e f, R e f → R f e := by
    intro e f h
    rcases h with rfl | ⟨he, hf, hA⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hf, he, hA_symm e f hA⟩
  -- Direction invariant along EqvGen R
  have hdir_inv : ∀ e f, Relation.EqvGen R e f →
      (f.2 - f.1 = e.2 - e.1 ∨ f.2 - f.1 = -(e.2 - e.1)) := by
    intro e f h
    induction h with
    | rel x y hr =>
      rcases hr with rfl | ⟨hx, hy, hA⟩
      · right; simp [Prod.swap]
      · left
        have hx' := (hE_mem x).mp hx
        have hy' := (hE_mem y).mp hy
        exact (rhombus_identities hx'.2.2 hy'.2.2 hA.2.2.1 hA.2.2.2 hA.1 hA.2.1).2.1.symm
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (h2.trans h1)
      · exact Or.inr (h2.trans (congrArg Neg.neg h1))
      · exact Or.inr (h2.trans h1)
      · exact Or.inl (h2.trans (by rw [h1, neg_neg]))
  -- Track properties: equivalence classes partition E
  have hT_mem : ∀ t ∈ T, ∃ e ∈ E, t = E.filter (Relation.EqvGen R e) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨e, he, rfl⟩
  have hT_sub : ∀ t ∈ T, t ⊆ E := by
    intro t ht; obtain ⟨_, _, rfl⟩ := hT_mem t ht; exact Finset.filter_subset _ _
  have hT_ne : ∀ t ∈ T, t.Nonempty := by
    intro t ht; obtain ⟨e, he, rfl⟩ := hT_mem t ht
    exact ⟨e, Finset.mem_filter.mpr ⟨he, Relation.EqvGen.refl e⟩⟩
  have hT_eq_of_mem : ∀ t ∈ T, ∀ e ∈ t, t = E.filter (Relation.EqvGen R e) := by
    intro t ht e he
    obtain ⟨e₀, _, rfl⟩ := hT_mem t ht
    have hrel := (Finset.mem_filter.mp he).2
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, h0f⟩; exact ⟨hf, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel) h0f⟩
    · rintro ⟨hf, hef⟩; exact ⟨hf, Relation.EqvGen.trans _ _ _ hrel hef⟩
  have hT_disj : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint t u := by
    intro t ht u hu hne
    rw [Finset.disjoint_left]
    intro e het heu
    exact hne ((hT_eq_of_mem t ht e het).trans (hT_eq_of_mem u hu e heu).symm)
  have hT_closed_R : ∀ t ∈ T, ∀ e ∈ t, ∀ f ∈ E, R e f → f ∈ t := by
    intro t ht e het f hfE hRef
    rw [hT_eq_of_mem t ht e het]
    exact Finset.mem_filter.mpr ⟨hfE, Relation.EqvGen.rel _ _ hRef⟩
  -- Pick a canonical unit direction vector for each track t ∈ T
  let dirT : Finset (ℝ² × ℝ²) → ℝ² := fun t =>
    if h : t.Nonempty then h.choose.2 - h.choose.1 else 0
  have hdirT_norm : ∀ t ∈ T, ‖dirT t‖ = 1 := by
    intro t ht
    have hne := hT_ne t ht
    have hmem : hne.choose ∈ E := hT_sub t ht hne.choose_spec
    have hd := ((hE_mem _).mp hmem).2.2
    simp only [dirT, dif_pos hne]
    rw [← dist_eq_norm, dist_comm, hd]
  have hdirT_edge : ∀ t ∈ T, ∀ e ∈ t, e.2 - e.1 = dirT t ∨ e.2 - e.1 = -dirT t := by
    intro t ht e het
    have hne := hT_ne t ht
    have hrel : Relation.EqvGen R hne.choose e := by
      have ht' := hT_eq_of_mem t ht hne.choose hne.choose_spec
      rw [ht'] at het
      exact (Finset.mem_filter.mp het).2
    simpa only [dirT, dif_pos hne] using hdir_inv hne.choose e hrel
  -- Every center z ∈ F E belongs to a unique pair of distinct tracks {t, u}, with |⟨dirT t, dirT u⟩| < 1/2
  have hcenter_tracks : ∀ z ∈ F E, ∃ t ∈ T, ∃ u ∈ T, t ≠ u ∧ z ∈ F t ∧ z ∈ F u ∧
      (∀ w ∈ T, z ∈ F w → w = t ∨ w = u) ∧ |inner ℝ (dirT t) (dirT u)| < 1 / 2 := by
    intro z hz
    obtain ⟨⟨e, f⟩, hef_mem, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hef_prod, hAef⟩ := Finset.mem_filter.mp hef_mem
    obtain ⟨heE, hfE⟩ := Finset.mem_product.mp hef_prod
    have he' := (hE_mem e).mp heE
    have hf' := (hE_mem f).mp hfE
    let t := E.filter (Relation.EqvGen R e)
    let e' : ℝ² × ℝ² := (e.1, f.1)
    let f' : ℝ² × ℝ² := (e.2, f.2)
    have he'E : e' ∈ E := (hE_mem e').mpr ⟨he'.1, hf'.1, hAef.2.2.1⟩
    have hf'E : f' ∈ E := (hE_mem f').mpr ⟨he'.2.1, hf'.2.1, hAef.2.2.2⟩
    have hAef' : A e' f' := ⟨hAef.1, hAef.2.1.symm, he'.2.2, hf'.2.2⟩
    let u := E.filter (Relation.EqvGen R e')
    have htT : t ∈ T := Finset.mem_image.mpr ⟨e, heE, rfl⟩
    have huT : u ∈ T := Finset.mem_image.mpr ⟨e', he'E, rfl⟩
    have het : e ∈ t := Finset.mem_filter.mpr ⟨heE, Relation.EqvGen.refl e⟩
    have hft : f ∈ t := Finset.mem_filter.mpr ⟨hfE, Relation.EqvGen.rel _ _ (Or.inr ⟨heE, hfE, hAef⟩)⟩
    have he'u : e' ∈ u := Finset.mem_filter.mpr ⟨he'E, Relation.EqvGen.refl e'⟩
    have hf'u : f' ∈ u := Finset.mem_filter.mpr ⟨hf'E, Relation.EqvGen.rel _ _ (Or.inr ⟨he'E, hf'E, hAef'⟩)⟩
    have hzt : midpoint ℝ e.1 f.2 ∈ F t :=
      Finset.mem_image.mpr ⟨(e, f), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨het, hft⟩, hAef⟩, rfl⟩
    have hzu : midpoint ℝ e.1 f.2 ∈ F u :=
      Finset.mem_image.mpr ⟨(e', f'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he'u, hf'u⟩, hAef'⟩, rfl⟩
    have hgeom := rhombus_geometry hsep hnotri he'.1 he'.2.1 hf'.1 hf'.2.1
      he'.2.2 hf'.2.2 hAef.2.2.1 hAef.2.2.2 hAef.1 hAef.2.1
    have hdir_in : |inner ℝ (dirT t) (dirT u)| < 1 / 2 := by
      rcases hdirT_edge t htT e het with hd1 | hd1 <;>
        rcases hdirT_edge u huT e' he'u with hd2 | hd2
      · rw [← hd1, ← hd2]; exact hgeom.1
      · have : dirT u = -(e'.2 - e'.1) := by rw [hd2, neg_neg]
        rw [← hd1, this, inner_neg_right, abs_neg]; exact hgeom.1
      · have : dirT t = -(e.2 - e.1) := by rw [hd1, neg_neg]
        rw [this, ← hd2, inner_neg_left, abs_neg]; exact hgeom.1
      · have h1 : dirT t = -(e.2 - e.1) := by rw [hd1, neg_neg]
        have h2 : dirT u = -(e'.2 - e'.1) := by rw [hd2, neg_neg]
        rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]; exact hgeom.1
    have htu : t ≠ u := by
      intro heq
      rw [heq, real_inner_self_eq_norm_sq, hdirT_norm u huT] at hdir_in
      norm_num at hdir_in
    refine ⟨t, htT, u, huT, htu, hzt, hzu, ?_, hdir_in⟩
    intro w hwT hzw
    obtain ⟨⟨e₂, f₂⟩, he₂f₂, hmid_eq⟩ := Finset.mem_image.mp hzw
    obtain ⟨hprod₂, hA₂⟩ := Finset.mem_filter.mp he₂f₂
    obtain ⟨he₂w, hf₂w⟩ := Finset.mem_product.mp hprod₂
    have he₂' := (hE_mem e₂).mp (hT_sub w hwT he₂w)
    have hf₂' := (hE_mem f₂).mp (hT_sub w hwT hf₂w)
    have hverts := unique_rhombus_vertices hsep hnotri
      he'.1 he'.2.1 hf'.1 hf'.2.1 he'.2.2 hf'.2.2 hAef.2.2.1 hAef.2.2.2 hAef.1 hAef.2.1
      he₂'.1 he₂'.2.1 hf₂'.1 hf₂'.2.1 he₂'.2.2 hf₂'.2.2 hA₂.2.2.1 hA₂.2.2.2 hA₂.1 hA₂.2.1
      hmid_eq.symm
    have he21 : e₂.1 ∈ ({e.1, e.2, f.1, f.2} : Finset ℝ²) := by
      rw [← hverts]; simp
    have he22 : e₂.2 ∈ ({e.1, e.2, f.1, f.2} : Finset ℝ²) := by
      rw [← hverts]; simp
    have hdiag1 : dist e.1 f.2 ≠ 1 := fun h => hnotri ⟨e.1, he'.1, e.2, he'.2.1, f.2, hf'.2.1, he'.2.2, hAef.2.2.2, h⟩
    have hdiag2 : dist e.2 f.1 ≠ 1 := fun h => hnotri ⟨e.1, he'.1, e.2, he'.2.1, f.1, hf'.1, he'.2.2, h, hAef.2.2.1⟩
    -- e₂ must be one of the 8 directed sides of the rhombus, so e₂ ∈ t ∨ e₂ ∈ u
    have he2_tu : e₂ ∈ t ∨ e₂ ∈ u := by
      simp only [mem_insert, mem_singleton] at he21 he22
      have hdist_e2 : dist e₂.1 e₂.2 = 1 := he₂'.2.2
      rcases he21 with h1 | h1 | h1 | h1 <;> rcases he22 with h2 | h2 | h2 | h2
      · rw [h1, h2, dist_self] at hdist_e2; norm_num at hdist_e2
      · left; exact (Prod.ext h1 h2 : e₂ = e) ▸ het
      · right; exact (Prod.ext h1 h2 : e₂ = e') ▸ he'u
      · rw [h1, h2] at hdist_e2; exact (hdiag1 hdist_e2).elim
      · left; exact (Prod.ext h1 h2 : e₂ = e.swap) ▸ hT_closed_R t htT e het e.swap (hE_swap e heE) (Or.inl rfl)
      · rw [h1, h2, dist_self] at hdist_e2; norm_num at hdist_e2
      · rw [h1, h2] at hdist_e2; exact (hdiag2 hdist_e2).elim
      · right; exact (Prod.ext h1 h2 : e₂ = f') ▸ hf'u
      · right; exact (Prod.ext h1 h2 : e₂ = e'.swap) ▸ hT_closed_R u huT e' he'u e'.swap (hE_swap e' he'E) (Or.inl rfl)
      · rw [h1, h2, dist_comm] at hdist_e2; exact (hdiag2 hdist_e2).elim
      · rw [h1, h2, dist_self] at hdist_e2; norm_num at hdist_e2
      · left; exact (Prod.ext h1 h2 : e₂ = f) ▸ hft
      · rw [h1, h2, dist_comm] at hdist_e2; exact (hdiag1 hdist_e2).elim
      · right; exact (Prod.ext h1 h2 : e₂ = f'.swap) ▸ hT_closed_R u huT f' hf'u f'.swap (hE_swap f' hf'E) (Or.inl rfl)
      · left; exact (Prod.ext h1 h2 : e₂ = f.swap) ▸ hT_closed_R t htT f hft f.swap (hE_swap f hfE) (Or.inl rfl)
      · rw [h1, h2, dist_self] at hdist_e2; norm_num at hdist_e2
    rcases he2_tu with hm | hm
    · left; exact (hT_eq_of_mem w hwT e₂ he₂w).trans (hT_eq_of_mem t htT e₂ hm).symm
    · right; exact (hT_eq_of_mem w hwT e₂ he₂w).trans (hT_eq_of_mem u huT e₂ hm).symm
  -- Track chain structure: each track t ∈ T is a strictly h-monotone chain of undirected edges,
  -- giving (F t).card + 1 = (t.image s(·.1, ·.2)).card and the cone bound for any two centers in F t!
  have htrack_chain : ∀ t ∈ T,
      (F t).card + 1 = (t.image fun p => s(p.1, p.2)).card ∧
      ∀ z₁ ∈ F t, ∀ z₂ ∈ F t, z₁ ≠ z₂ →
        4 * inner ℝ (z₂ - z₁) (dirT t) ^ 2 < ‖z₂ - z₁‖ ^ 2 := by
    intro t htT
    let u := dirT t
    have hu : ‖u‖ = 1 := hdirT_norm t htT
    have hu_ne_neg : u ≠ -u := by
      intro h
      have h0 : u = 0 := by
        ext m
        have hm := congrArg (fun z : ℝ² => z m) h
        simp only [PiLp.neg_apply, PiLp.zero_apply] at hm ⊢
        linarith
      rw [h0, norm_zero] at hu; norm_num at hu
    let tPos := t.filter (fun e => e.2 - e.1 = u)
    let Ut := t.image (fun p => s(p.1, p.2))
    -- tPos is in bijection with Ut via s(·.1, ·.2)
    have htPos_card : tPos.card = Ut.card := by
      have himg : tPos.image (fun p => s(p.1, p.2)) = Ut := by
        ext s
        simp only [Finset.mem_image, Ut, tPos, Finset.mem_filter]
        constructor
        · rintro ⟨e, ⟨het, _⟩, rfl⟩; exact ⟨e, het, rfl⟩
        · rintro ⟨e, het, rfl⟩
          rcases hdirT_edge t htT e het with hd | hd
          · exact ⟨e, ⟨het, hd⟩, rfl⟩
          · refine ⟨e.swap, ⟨hT_closed_R t htT e het e.swap (hE_swap e (hT_sub t htT het)) (Or.inl rfl), ?_⟩, ?_⟩
            · simp only [Prod.swap]; rw [← neg_sub, hd, neg_neg]
            · exact Sym2.eq_swap
      rw [← himg]
      symm
      refine Finset.card_image_of_injOn ?_
      intro e₁ he₁ e₂ he₂ heq
      obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp he₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have : u = -u := by
          calc u = e₁.2 - e₁.1 := hd₁.symm
            _ = e₂.1 - e₂.2 := by rw [h1, h2]
            _ = -(e₂.2 - e₂.1) := by abel
            _ = -u := by rw [hd₂]
        exact hu_ne_neg this
    have htPos_ne : tPos.Nonempty := by
      have hne := hT_ne t htT
      obtain ⟨e, het⟩ := hne
      rcases hdirT_edge t htT e het with hd | hd
      · exact ⟨e, Finset.mem_filter.mpr ⟨het, hd⟩⟩
      · exact ⟨e.swap, Finset.mem_filter.mpr
          ⟨hT_closed_R t htT e het e.swap (hE_swap e (hT_sub t htT het)) (Or.inl rfl),
           by simp only [Prod.swap]; rw [← neg_sub, hd, neg_neg]⟩⟩
    -- Height functional h(e) = inner e.1 (rot90 u)
    let hFun : ℝ² × ℝ² → ℝ := fun e => inner ℝ e.1 (rot90 u)
    -- Any A-step in tPos changes h by strictly more than √3/2 (squared > 3/4)
    have hstep_geom : ∀ e ∈ tPos, ∀ f ∈ tPos, A e f →
        |inner ℝ (f.1 - e.1) u| < 1 / 2 ∧
        3 / 4 < (hFun f - hFun e) ^ 2 ∧
        hFun e ≠ hFun f := by
      intro e he f hf hAef
      have heE := (hE_mem e).mp (hT_sub t htT (Finset.mem_filter.mp he).1)
      have hfE := (hE_mem f).mp (hT_sub t htT (Finset.mem_filter.mp hf).1)
      have hdu : e.2 - e.1 = u := (Finset.mem_filter.mp he).2
      have hgeom := (rhombus_geometry hsep hnotri heE.1 heE.2.1 hfE.1 hfE.2.1
        heE.2.2 hfE.2.2 hAef.2.2.1 hAef.2.2.2 hAef.1 hAef.2.1).1
      have hin : |inner ℝ (f.1 - e.1) u| < 1 / 2 := by
        rw [← hdu, real_inner_comm]; exact hgeom
      have hpy : inner ℝ (f.1 - e.1) u ^ 2 + inner ℝ (f.1 - e.1) (rot90 u) ^ 2 = 1 := by
        rw [pythagoras_orthonormal hu, ← dist_eq_norm, dist_comm, hAef.2.2.1]; norm_num
      have hdiff : hFun f - hFun e = inner ℝ (f.1 - e.1) (rot90 u) := by
        dsimp only [hFun]; rw [inner_sub_left]
      rw [abs_lt] at hin
      have hsq : 3 / 4 < (hFun f - hFun e) ^ 2 := by rw [hdiff]; nlinarith
      refine ⟨abs_lt.mpr hin, hsq, fun heq => by rw [heq, sub_self] at hsq; norm_num at hsq⟩
    -- Unique up-neighbor and unique down-neighbor in tPos
    have huniq_up : ∀ e ∈ tPos, ∀ f₁ ∈ tPos, ∀ f₂ ∈ tPos,
        A e f₁ → A e f₂ → hFun e < hFun f₁ → hFun e < hFun f₂ → f₁ = f₂ := by
      intro e he f₁ hf₁ f₂ hf₂ hA1 hA2 hl1 hl2
      have heE := (hE_mem e).mp (hT_sub t htT (Finset.mem_filter.mp he).1)
      have hf₁E := (hE_mem f₁).mp (hT_sub t htT (Finset.mem_filter.mp hf₁).1)
      have hf₂E := (hE_mem f₂).mp (hT_sub t htT (Finset.mem_filter.mp hf₂).1)
      have hdu : e.2 - e.1 = u := (Finset.mem_filter.mp he).2
      have hside : 0 < inner ℝ (f₁.1 - e.1) (rot90 (e.2 - e.1)) *
          inner ℝ (f₂.1 - e.1) (rot90 (e.2 - e.1)) := by
        rw [hdu, inner_sub_left, inner_sub_left]
        exact mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hl2)
      exact unique_rhombus_same_side hsep hnotri heE.1 heE.2.1 hf₁E.1 hf₁E.2.1 hf₂E.1 hf₂E.2.1
        heE.2.2 hf₁E.2.2 hA1.2.2.1 hA1.2.2.2 hA1.1 hA1.2.1
        hf₂E.2.2 hA2.2.2.1 hA2.2.2.2 hA2.1 hA2.2.1 hside
    have huniq_dn : ∀ e ∈ tPos, ∀ f₁ ∈ tPos, ∀ f₂ ∈ tPos,
        A e f₁ → A e f₂ → hFun f₁ < hFun e → hFun f₂ < hFun e → f₁ = f₂ := by
      intro e he f₁ hf₁ f₂ hf₂ hA1 hA2 hl1 hl2
      have heE := (hE_mem e).mp (hT_sub t htT (Finset.mem_filter.mp he).1)
      have hf₁E := (hE_mem f₁).mp (hT_sub t htT (Finset.mem_filter.mp hf₁).1)
      have hf₂E := (hE_mem f₂).mp (hT_sub t htT (Finset.mem_filter.mp hf₂).1)
      have hdu : e.2 - e.1 = u := (Finset.mem_filter.mp he).2
      have hside : 0 < inner ℝ (f₁.1 - e.1) (rot90 (e.2 - e.1)) *
          inner ℝ (f₂.1 - e.1) (rot90 (e.2 - e.1)) := by
        rw [hdu, inner_sub_left, inner_sub_left]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hl1) (sub_neg.mpr hl2)
      exact unique_rhombus_same_side hsep hnotri heE.1 heE.2.1 hf₁E.1 hf₁E.2.1 hf₂E.1 hf₂E.2.1
        heE.2.2 hf₁E.2.2 hA1.2.2.1 hA1.2.2.2 hA1.1 hA1.2.1
        hf₂E.2.2 hA2.2.2.1 hA2.2.2.2 hA2.1 hA2.2.1 hside
    -- Canonical orientation map φ : t → tPos preserves A and collapses swap
    let φ : ℝ² × ℝ² → ℝ² × ℝ² := fun e => if e.2 - e.1 = u then e else e.swap
    have hφ_mem : ∀ e ∈ t, φ e ∈ tPos := by
      intro e het
      dsimp only [φ]
      split_ifs with h
      · exact Finset.mem_filter.mpr ⟨het, h⟩
      · rcases hdirT_edge t htT e het with hd | hd
        · exact (h hd).elim
        · exact Finset.mem_filter.mpr
            ⟨hT_closed_R t htT e het e.swap (hE_swap e (hT_sub t htT het)) (Or.inl rfl),
             by simp only [Prod.swap]; rw [← neg_sub, hd, neg_neg]⟩
    have hφ_self : ∀ e ∈ tPos, φ e = e := fun e he => if_pos (Finset.mem_filter.mp he).2
    let Apos : (ℝ² × ℝ²) → (ℝ² × ℝ²) → Prop := fun x y => x ∈ tPos ∧ y ∈ tPos ∧ A x y
    have htPos_conn : ∀ e ∈ tPos, ∀ f ∈ tPos, Relation.EqvGen Apos e f := by
      intro e he f hf
      have het : e ∈ t := (Finset.mem_filter.mp he).1
      have hft : f ∈ t := (Finset.mem_filter.mp hf).1
      have hrel : Relation.EqvGen R e f := by
        rw [hT_eq_of_mem t htT e het] at hft
        exact (Finset.mem_filter.mp hft).2
      have htrans : ∀ x y, Relation.EqvGen R x y → x ∈ t → y ∈ t →
          Relation.EqvGen Apos (φ x) (φ y) := by
        intro x y hxy
        induction hxy with
        | rel a b hab =>
          intro hat hbt
          rcases hab with rfl | ⟨haE, hbE, hAab⟩
          · have hφeq : φ b.swap = φ b := by
              dsimp only [φ]
              by_cases hb : b.2 - b.1 = u
              · have hbs : ¬ (b.swap.2 - b.swap.1 = u) := by
                  simp only [Prod.swap]; rw [← neg_sub, hb]; exact hu_ne_neg.symm
                rw [if_pos hb, if_neg hbs, Prod.swap_swap]
              · have hbs : b.swap.2 - b.swap.1 = u := by
                  rcases hdirT_edge t htT b hbt with hd | hd
                  · exact (hb hd).elim
                  · simp only [Prod.swap]; rw [← neg_sub, hd, neg_neg]
                rw [if_neg hb, if_pos hbs]
            rw [hφeq]
            exact Relation.EqvGen.refl _
          · have ha' := (hE_mem a).mp haE
            have hb' := (hE_mem b).mp hbE
            have hsame := (rhombus_identities ha'.2.2 hb'.2.2 hAab.2.2.1 hAab.2.2.2 hAab.1 hAab.2.1).2.1
            have hAφ : A (φ a) (φ b) := by
              dsimp only [φ]
              by_cases ha : a.2 - a.1 = u
              · have hb : b.2 - b.1 = u := hsame.symm.trans ha
                rw [if_pos ha, if_pos hb]; exact hAab
              · have hb : ¬ (b.2 - b.1 = u) := fun h => ha (hsame.trans h)
                rw [if_neg ha, if_neg hb]; exact hA_swap a b hAab
            exact Relation.EqvGen.rel _ _ ⟨hφ_mem a hat, hφ_mem b hbt, hAφ⟩
        | refl a => intro _ _; exact Relation.EqvGen.refl _
        | symm a b _ ih => intro hat hbt; exact Relation.EqvGen.symm _ _ (ih hbt hat)
        | trans a b c hab hbc ih1 ih2 =>
          intro hat hct
          have hbt : b ∈ t := by
            rw [hT_eq_of_mem t htT a hat]
            have hbE : b ∈ E := by
              -- Walk along hab from a ∈ E to prove b ∈ E
              have hmemE : ∀ x y, Relation.EqvGen R x y → (x ∈ E ↔ y ∈ E) := by
                intro x y hxy
                induction hxy with
                | rel p q hpq =>
                  rcases hpq with rfl | ⟨hpE, hqE, _⟩
                  · exact ⟨fun h => by simpa using hE_swap q.swap h, fun h => hE_swap q h⟩
                  · exact ⟨fun _ => hqE, fun _ => hpE⟩
                | refl _ => exact Iff.rfl
                | symm _ _ _ ih => exact ih.symm
                | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
              exact (hmemE a b hab).mp (hT_sub t htT hat)
            exact Finset.mem_filter.mpr ⟨hbE, hab⟩
          exact Relation.EqvGen.trans _ _ _ (ih1 hat hbt) (ih2 hbt hct)
      have := htrans e f hrel het hft
      rwa [hφ_self e he, hφ_self f hf] at this
    -- Walk up from the h-minimum edge e₀ of tPos to enumerate the entire chain
    obtain ⟨e₀, he₀, he₀_min⟩ := Finset.exists_min_image tPos hFun htPos_ne
    let upOf : (ℝ² × ℝ²) → Option (ℝ² × ℝ²) := fun e =>
      if h : ∃ f ∈ tPos, A e f ∧ hFun e < hFun f then some h.choose else none
    let step : (ℝ² × ℝ²) → (ℝ² × ℝ²) := fun e =>
      match upOf e with
      | some f => f
      | none => e
    let walk : ℕ → ℝ² × ℝ² := fun k => step^[k] e₀
    have hwalk_zero : walk 0 = e₀ := rfl
    have hwalk_succ : ∀ k, walk (k + 1) = step (walk k) := fun k =>
      Function.iterate_succ_apply' step k e₀
    have hwalk_mem : ∀ k, walk k ∈ tPos := by
      intro k
      induction k with
      | zero => exact he₀
      | succ k ih =>
        rw [hwalk_succ]
        dsimp only [step, upOf]
        split_ifs with h
        · exact h.choose_spec.1
        · exact ih
    have hwalk_step : ∀ k, (∃ f ∈ tPos, A (walk k) f ∧ hFun (walk k) < hFun f) →
        A (walk k) (walk (k + 1)) ∧ hFun (walk k) < hFun (walk (k + 1)) := by
      intro k hex
      have : walk (k + 1) = hex.choose := by
        rw [hwalk_succ]
        dsimp only [step, upOf]
        rw [dif_pos hex]
      rw [this]
      exact hex.choose_spec.2
    -- There exists a first index L where walk L has no up-neighbor
    have hex_end : ∃ k, ¬ ∃ f ∈ tPos, A (walk k) f ∧ hFun (walk k) < hFun f := by
      by_contra hall
      push Not at hall
      have hstrict : StrictMono (fun k => hFun (walk k)) :=
        strictMono_nat_of_lt_succ fun k => (hwalk_step k (hall k)).2
      have hinj : Function.Injective walk := fun i j hij =>
        hstrict.injective (congrArg hFun hij)
      have hsub : (range (tPos.card + 1)).image walk ⊆ tPos := by
        intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hwalk_mem k
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
      omega
    let L := Nat.find hex_end
    have hL_end : ¬ ∃ f ∈ tPos, A (walk L) f ∧ hFun (walk L) < hFun f := Nat.find_spec hex_end
    have hL_step : ∀ k < L, A (walk k) (walk (k + 1)) ∧ hFun (walk k) < hFun (walk (k + 1)) := by
      intro k hk
      have hex : ∃ f ∈ tPos, A (walk k) f ∧ hFun (walk k) < hFun f := by
        by_contra hno
        exact Nat.find_min hex_end hk hno
      exact hwalk_step k hex
    have hL_mono : ∀ i j, i < j → j ≤ L → hFun (walk i) < hFun (walk j) := by
      intro i j hij hjL
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
      induction d with
      | zero => exact (hL_step i (by omega)).2
      | succ d ih =>
        exact lt_trans (ih (by omega) (by omega)) (hL_step (i + 1 + d) (by omega)).2
    have hL_inj : Set.InjOn walk (range (L + 1) : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | h | hgt
      · exact (ne_of_lt (hL_mono i j hlt (by omega)) (congrArg hFun heq)).elim
      · exact h
      · exact (ne_of_lt (hL_mono j i hgt (by omega)) (congrArg hFun heq.symm)).elim
    let P := (range (L + 1)).image walk
    -- P is closed under Apos in tPos, hence P = tPos!
    have hP_closed : ∀ x ∈ P, ∀ y ∈ tPos, A x y → y ∈ P := by
      intro x hx y hy hAxy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hkL : k ≤ L := by have := mem_range.mp hk; omega
      have hne_h := (hstep_geom _ (hwalk_mem k) y hy hAxy).2.2
      rcases lt_or_gt_of_ne hne_h with hup | hdn
      · have hk_lt : k < L := by
          by_contra hge
          have heq : k = L := by omega
          subst heq
          exact hL_end ⟨y, hy, hAxy, hup⟩
        have hy_eq : y = walk (k + 1) :=
          huniq_up _ (hwalk_mem k) y hy _ (hwalk_mem (k + 1)) hAxy (hL_step k hk_lt).1
            hup (hL_step k hk_lt).2
        exact Finset.mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), hy_eq.symm⟩
      · have hk_pos : 0 < k := by
          by_contra h0
          have heq : k = 0 := by omega
          subst heq
          exact (not_lt_of_ge (he₀_min y hy)) hdn
        have hstep_prev := hL_step (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at hstep_prev
        have hy_eq : y = walk (k - 1) :=
          huniq_dn _ (hwalk_mem k) y hy _ (hwalk_mem (k - 1)) hAxy (hA_symm _ _ hstep_prev.1)
            hdn hstep_prev.2
        exact Finset.mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), hy_eq.symm⟩
    have hP_eq : P = tPos := by
      refine Finset.Subset.antisymm (fun x hx => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hwalk_mem k) ?_
      intro y hy
      have hconn := htPos_conn e₀ he₀ y hy
      have hmemP : ∀ a b, Relation.EqvGen Apos a b → (a ∈ P ↔ b ∈ P) := by
        intro a b hab
        induction hab with
        | rel x z hxz =>
          exact ⟨fun hxP => hP_closed x hxP z hxz.2.1 hxz.2.2,
                 fun hzP => hP_closed z hzP x hxz.1 (hA_symm _ _ hxz.2.2)⟩
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hmemP e₀ y hconn).mp (Finset.mem_image.mpr ⟨0, mem_range.mpr (Nat.zero_lt_succ L), hwalk_zero⟩)
    have hUt_card : Ut.card = L + 1 := by
      rw [← htPos_card, ← hP_eq, Finset.card_image_of_injOn hL_inj, Finset.card_range]
    -- Characterize F t as the image of range L under center(k) := midpoint (walk k).1 (walk (k+1)).2
    let ctr : ℕ → ℝ² := fun k => midpoint ℝ (walk k).1 (walk (k + 1)).2
    have hctr_h : ∀ k < L, inner ℝ (ctr k) (rot90 u) = (hFun (walk k) + hFun (walk (k + 1))) / 2 := by
      intro k hk
      have hdu : (walk (k + 1)).2 - (walk (k + 1)).1 = u := (Finset.mem_filter.mp (hwalk_mem (k + 1))).2
      have h2eq : (walk (k + 1)).2 = (walk (k + 1)).1 + u := by
        ext m; have hm := congrArg (fun z : ℝ² => z m) hdu; simp only [PiLp.add_apply, PiLp.sub_apply] at hm ⊢; linarith
      dsimp only [ctr, hFun]
      rw [midpoint_eq_smul_add, inner_smul_left, h2eq, inner_add_left, inner_add_left,
        inner_rot90_self]
      simp only [conj_trivial, invOf_eq_inv]
      ring
    have hctr_inj : Set.InjOn ctr (range L : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | h | hgt
      · have h1 := hL_mono i j hlt (by omega)
        have h2 := hL_mono (i + 1) (j + 1) (by omega) (by omega)
        have hc := congrArg (fun z : ℝ² => inner ℝ z (rot90 u)) heq
        rw [hctr_h i hi, hctr_h j hj] at hc
        linarith
      · exact h
      · have h1 := hL_mono j i hgt (by omega)
        have h2 := hL_mono (j + 1) (i + 1) (by omega) (by omega)
        have hc := congrArg (fun z : ℝ² => inner ℝ z (rot90 u)) heq
        rw [hctr_h i hi, hctr_h j hj] at hc
        linarith
    have hFt_eq : F t = (range L).image ctr := by
      ext z
      constructor
      · intro hz
        obtain ⟨⟨e, f⟩, hef, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hprod, hAef⟩ := Finset.mem_filter.mp hef
        obtain ⟨het, hft⟩ := Finset.mem_product.mp hprod
        have heE := (hE_mem e).mp (hT_sub t htT het)
        have hfE := (hE_mem f).mp (hT_sub t htT hft)
        have hrhom := rhombus_identities heE.2.2 hfE.2.2 hAef.2.2.1 hAef.2.2.2 hAef.1 hAef.2.1
        have hAφ : A (φ e) (φ f) := by
          dsimp only [φ]
          by_cases he : e.2 - e.1 = u
          · have hf : f.2 - f.1 = u := hrhom.2.1.symm.trans he
            rw [if_pos he, if_pos hf]; exact hAef
          · have hf : ¬ (f.2 - f.1 = u) := fun h => he (hrhom.2.1.trans h)
            rw [if_neg he, if_neg hf]; exact hA_swap e f hAef
        have hmid_φ : midpoint ℝ (φ e).1 (φ f).2 = midpoint ℝ e.1 f.2 := by
          dsimp only [φ]
          by_cases he : e.2 - e.1 = u
          · have hf : f.2 - f.1 = u := hrhom.2.1.symm.trans he
            rw [if_pos he, if_pos hf]
          · have hf : ¬ (f.2 - f.1 = u) := fun h => he (hrhom.2.1.trans h)
            rw [if_neg he, if_neg hf]; simp only [Prod.swap]; exact hrhom.2.2.2.symm
        have heP : φ e ∈ P := hP_eq ▸ hφ_mem e het
        have hfP : φ f ∈ P := hP_eq ▸ hφ_mem f hft
        obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp heP
        obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hfP
        have hiL : i ≤ L := by have := mem_range.mp hi; omega
        have hjL : j ≤ L := by have := mem_range.mp hj; omega
        rw [← hei, ← hfj] at hAφ hmid_φ
        have hne_h := (hstep_geom _ (hwalk_mem i) _ (hwalk_mem j) hAφ).2.2
        rcases lt_or_gt_of_ne hne_h with hup | hdn
        · have hi_lt : i < L := by
            by_contra hge
            have : i = L := by omega
            subst this; exact hL_end ⟨walk j, hwalk_mem j, hAφ, hup⟩
          have hj_eq : walk j = walk (i + 1) :=
            huniq_up _ (hwalk_mem i) _ (hwalk_mem j) _ (hwalk_mem (i + 1)) hAφ
              (hL_step i hi_lt).1 hup (hL_step i hi_lt).2
          refine Finset.mem_image.mpr ⟨i, mem_range.mpr hi_lt, ?_⟩
          dsimp only [ctr]
          rw [← hj_eq, hmid_φ]
        · have hj_lt : j < L := by
            by_contra hge
            have : j = L := by omega
            subst this; exact hL_end ⟨walk i, hwalk_mem i, hA_symm _ _ hAφ, hdn⟩
          have hi_eq : walk i = walk (j + 1) :=
            huniq_up _ (hwalk_mem j) _ (hwalk_mem i) _ (hwalk_mem (j + 1)) (hA_symm _ _ hAφ)
              (hL_step j hj_lt).1 hdn (hL_step j hj_lt).2
          refine Finset.mem_image.mpr ⟨j, mem_range.mpr hj_lt, ?_⟩
          dsimp only [ctr]
          rw [← hi_eq, ← hmid_φ]
          have h1 := (hE_mem (walk i)).mp (hT_sub t htT (Finset.mem_filter.mp (hwalk_mem i)).1)
          have h2 := (hE_mem (walk j)).mp (hT_sub t htT (Finset.mem_filter.mp (hwalk_mem j)).1)
          have hm := (rhombus_identities h1.2.2 h2.2.2 hAφ.2.2.1 hAφ.2.2.2 hAφ.1 hAφ.2.1).2.2.2
          rw [midpoint_comm, ← hm]
      · intro hz
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
        have hkL : k < L := mem_range.mp hk
        exact Finset.mem_image.mpr ⟨(walk k, walk (k + 1)),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp (hwalk_mem k)).1, (Finset.mem_filter.mp (hwalk_mem (k + 1))).1⟩,
            (hL_step k hkL).1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hFt_eq, Finset.card_image_of_injOn hctr_inj, Finset.card_range, hUt_card]
    · intro z₁ hz₁ z₂ hz₂ hne
      rw [hFt_eq] at hz₁ hz₂
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hz₁
      obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hz₂
      have hk₁L : k₁ < L := mem_range.mp hk₁
      have hk₂L : k₂ < L := mem_range.mp hk₂
      have hk_ne : k₁ ≠ k₂ := fun h => hne (by rw [h])
      have hcone : ∀ a b : ℕ, a < b → b < L →
          4 * inner ℝ (ctr b - ctr a) u ^ 2 < ‖ctr b - ctr a‖ ^ 2 := by
        intro a b hab hbL
        -- Express ctr b - ctr a = (1/2) * (∑_{j=a}^{b-1} v_j + ∑_{j=a+1}^{b} v_j)
        let vStep : ℕ → ℝ² := fun j => (walk (j + 1)).1 - (walk j).1
        have htele : ∀ c d : ℕ, c ≤ d →
            (walk d).1 - (walk c).1 = ∑ j ∈ Ico c d, vStep j := by
          intro c d hcd
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hcd
          induction m with
          | zero => simp
          | succ m ih =>
            rw [show c + (m + 1) = (c + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
              ← ih (by omega)]
            dsimp only [vStep]; abel
        have hdiff_eq : (2 : ℝ) • (ctr b - ctr a) =
            (∑ j ∈ Ico a b, vStep j) + (∑ j ∈ Ico (a + 1) (b + 1), vStep j) := by
          have hdu_a : (walk (a + 1)).2 = (walk (a + 1)).1 + u := by
            have h := (Finset.mem_filter.mp (hwalk_mem (a + 1))).2
            ext m; have hm := congrArg (fun z : ℝ² => z m) h; simp only [PiLp.add_apply, PiLp.sub_apply] at hm ⊢; linarith
          have hdu_b : (walk (b + 1)).2 = (walk (b + 1)).1 + u := by
            have h := (Finset.mem_filter.mp (hwalk_mem (b + 1))).2
            ext m; have hm := congrArg (fun z : ℝ² => z m) h; simp only [PiLp.add_apply, PiLp.sub_apply] at hm ⊢; linarith
          rw [← htele a b hab.le, ← htele (a + 1) (b + 1) (by omega)]
          dsimp only [ctr]
          rw [midpoint_eq_smul_add, midpoint_eq_smul_add, hdu_a, hdu_b]
          ext m
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
          ring
        have hv_u : ∀ j < L, |inner ℝ (vStep j) u| < 1 / 2 := fun j hj =>
          (hstep_geom _ (hwalk_mem j) _ (hwalk_mem (j + 1)) (hL_step j hj).1).1
        have hv_p : ∀ j < L, Real.sqrt 3 / 2 < inner ℝ (vStep j) (rot90 u) := by
          intro j hj
          have hstep := hstep_geom _ (hwalk_mem j) _ (hwalk_mem (j + 1)) (hL_step j hj).1
          have hpos : 0 < inner ℝ (vStep j) (rot90 u) := by
            have := (hL_step j hj).2
            dsimp only [hFun, vStep] at this ⊢
            rw [inner_sub_left]; linarith
          have hsq : 3 / 4 < inner ℝ (vStep j) (rot90 u) ^ 2 := by
            have h2 := hstep.2.1
            dsimp only [hFun, vStep] at h2 ⊢
            rwa [inner_sub_left]
          have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
          nlinarith [Real.sqrt_nonneg 3]
        have hsum_u_abs : |inner ℝ ((2 : ℝ) • (ctr b - ctr a)) u| < ((b - a : ℕ) : ℝ) := by
          rw [hdiff_eq, inner_add_left, sum_inner, sum_inner]
          have h1 : |∑ j ∈ Ico a b, inner ℝ (vStep j) u| < ((b - a : ℕ) : ℝ) * (1 / 2) := by
            have hneI : (Ico a b).Nonempty := ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩
            calc |∑ j ∈ Ico a b, inner ℝ (vStep j) u|
                ≤ ∑ j ∈ Ico a b, |inner ℝ (vStep j) u| := Finset.abs_sum_le_sum_abs _ _
              _ < ∑ _j ∈ Ico a b, (1 / 2 : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty hneI fun j hj =>
                    hv_u j (lt_trans (mem_Ico.mp hj).2 hbL)
              _ = ((b - a : ℕ) : ℝ) * (1 / 2) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have h2 : |∑ j ∈ Ico (a + 1) (b + 1), inner ℝ (vStep j) u| < ((b - a : ℕ) : ℝ) * (1 / 2) := by
            have hneI : (Ico (a + 1) (b + 1)).Nonempty := ⟨a + 1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
            calc |∑ j ∈ Ico (a + 1) (b + 1), inner ℝ (vStep j) u|
                ≤ ∑ j ∈ Ico (a + 1) (b + 1), |inner ℝ (vStep j) u| := Finset.abs_sum_le_sum_abs _ _
              _ < ∑ _j ∈ Ico (a + 1) (b + 1), (1 / 2 : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty hneI fun j hj =>
                    hv_u j (by have := (mem_Ico.mp hj).2; omega)
              _ = ((b - a : ℕ) : ℝ) * (1 / 2) := by
                  rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_add_right, nsmul_eq_mul]
          calc |∑ j ∈ Ico a b, inner ℝ (vStep j) u + ∑ j ∈ Ico (a + 1) (b + 1), inner ℝ (vStep j) u|
              ≤ |∑ j ∈ Ico a b, inner ℝ (vStep j) u| + |∑ j ∈ Ico (a + 1) (b + 1), inner ℝ (vStep j) u| :=
                abs_add_le _ _
            _ < _ := by linarith
        have hsum_p : ((b - a : ℕ) : ℝ) * Real.sqrt 3 < inner ℝ ((2 : ℝ) • (ctr b - ctr a)) (rot90 u) := by
          rw [hdiff_eq, inner_add_left, sum_inner, sum_inner]
          have h1 : ((b - a : ℕ) : ℝ) * (Real.sqrt 3 / 2) < ∑ j ∈ Ico a b, inner ℝ (vStep j) (rot90 u) := by
            have hneI : (Ico a b).Nonempty := ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩
            calc ((b - a : ℕ) : ℝ) * (Real.sqrt 3 / 2)
                = ∑ _j ∈ Ico a b, (Real.sqrt 3 / 2) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              _ < ∑ j ∈ Ico a b, inner ℝ (vStep j) (rot90 u) :=
                  Finset.sum_lt_sum_of_nonempty hneI fun j hj =>
                    hv_p j (lt_trans (mem_Ico.mp hj).2 hbL)
          have h2 : ((b - a : ℕ) : ℝ) * (Real.sqrt 3 / 2) <
              ∑ j ∈ Ico (a + 1) (b + 1), inner ℝ (vStep j) (rot90 u) := by
            have hneI : (Ico (a + 1) (b + 1)).Nonempty := ⟨a + 1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
            calc ((b - a : ℕ) : ℝ) * (Real.sqrt 3 / 2)
                = ∑ _j ∈ Ico (a + 1) (b + 1), (Real.sqrt 3 / 2) := by
                  rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_add_right, nsmul_eq_mul]
              _ < ∑ j ∈ Ico (a + 1) (b + 1), inner ℝ (vStep j) (rot90 u) :=
                  Finset.sum_lt_sum_of_nonempty hneI fun j hj =>
                    hv_p j (by have := (mem_Ico.mp hj).2; omega)
          linarith
        rw [inner_smul_left] at hsum_u_abs hsum_p
        simp only [conj_trivial] at hsum_u_abs hsum_p
        have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
        have hsq_u : (2 * inner ℝ (ctr b - ctr a) u) ^ 2 < ((b - a : ℕ) : ℝ) ^ 2 := by
          rw [abs_lt] at hsum_u_abs; nlinarith
        have hsq_p : 3 * ((b - a : ℕ) : ℝ) ^ 2 < (2 * inner ℝ (ctr b - ctr a) (rot90 u)) ^ 2 := by
          have h3 : (((b - a : ℕ) : ℝ) * Real.sqrt 3) ^ 2 = 3 * ((b - a : ℕ) : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
          have hnn : 0 ≤ ((b - a : ℕ) : ℝ) * Real.sqrt 3 := mul_nonneg hba_pos.le (Real.sqrt_nonneg 3)
          nlinarith
        have hpy := pythagoras_orthonormal (w := ctr b - ctr a) hu
        nlinarith
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · exact hcone k₁ k₂ hlt hk₂L
      · have := hcone k₂ k₁ hgt hk₁L
        have heq : ctr k₁ - ctr k₂ = -(ctr k₂ - ctr k₁) := by abel
        rw [heq, inner_neg_left, neg_sq, norm_neg] at this
        exact this
  -- Assemble all 4 conjuncts!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: T.card + 2 * (F E).card = (E.image s(·.1, ·.2)).card
    have hsum_F : ∑ t ∈ T, (F t).card = 2 * (F E).card := by
      have hsub : ∀ t ∈ T, F t ⊆ F E := by
        intro t ht z hz
        obtain ⟨⟨e, f⟩, hef, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hp, hA⟩ := Finset.mem_filter.mp hef
        obtain ⟨he, hf⟩ := Finset.mem_product.mp hp
        exact Finset.mem_image.mpr ⟨(e, f), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hT_sub t ht he, hT_sub t ht hf⟩, hA⟩, rfl⟩
      have hdouble : ∑ t ∈ T, (F t).card = ∑ z ∈ F E, (T.filter (fun t => z ∈ F t)).card := by
        calc ∑ t ∈ T, (F t).card
            = ∑ t ∈ T, ∑ z ∈ F E, if z ∈ F t then 1 else 0 := by
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1
              ext z; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub t ht h, h⟩, fun h => h.2⟩
          _ = ∑ z ∈ F E, ∑ t ∈ T, if z ∈ F t then 1 else 0 := Finset.sum_comm
          _ = ∑ z ∈ F E, (T.filter (fun t => z ∈ F t)).card := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hdouble]
      have htwo : ∀ z ∈ F E, (T.filter (fun t => z ∈ F t)).card = 2 := by
        intro z hz
        obtain ⟨t, ht, u, hu, htu, hzt, hzu, huniq, _⟩ := hcenter_tracks z hz
        have heq : T.filter (fun w => z ∈ F w) = {t, u} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hwT, hzw⟩; exact huniq w hwT hzw
          · rintro (rfl | rfl)
            · exact ⟨ht, hzt⟩
            · exact ⟨hu, hzu⟩
        rw [heq, Finset.card_pair htu]
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_U : ∑ t ∈ T, (t.image fun p => s(p.1, p.2)).card =
        (E.image fun p => s(p.1, p.2)).card := by
      have hbi : T.biUnion (fun t => t.image fun p => s(p.1, p.2)) =
          E.image fun p => s(p.1, p.2) := by
        ext s
        simp only [Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨t, htT, e, het, rfl⟩; exact ⟨e, hT_sub t htT het, rfl⟩
        · rintro ⟨e, heE, rfl⟩
          exact ⟨E.filter (Relation.EqvGen R e), Finset.mem_image.mpr ⟨e, heE, rfl⟩,
            e, Finset.mem_filter.mpr ⟨heE, Relation.EqvGen.refl e⟩, rfl⟩
      rw [← hbi, Finset.card_biUnion]
      intro t ht u hu htu
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hst hsu
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hst
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hsu
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he12 : e₁ = e₂ := Prod.ext h1.symm h2.symm
        exact Finset.disjoint_left.mp (hT_disj t ht u hu htu) he₁ (he12 ▸ he₂)
      · have he12 : e₂ = e₁.swap := Prod.ext h1 h2
        have hsw : e₁.swap ∈ t :=
          hT_closed_R t ht e₁ he₁ e₁.swap (hE_swap e₁ (hT_sub t ht he₁)) (Or.inl rfl)
        exact Finset.disjoint_left.mp (hT_disj t ht u hu htu) hsw (he12 ▸ he₂)
    have hsum_eq : ∑ t ∈ T, ((F t).card + 1) = ∑ t ∈ T, (t.image fun p => s(p.1, p.2)).card :=
      Finset.sum_congr rfl fun t ht => (htrack_chain t ht).1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_F, hsum_U] at hsum_eq
    omega
  · -- Conjunct 2: every z ∈ F E lies in two distinct tracks t, u ∈ T
    intro z hz
    obtain ⟨t, ht, u, hu, htu, hzt, hzu, _, _⟩ := hcenter_tracks z hz
    exact ⟨t, ht, u, hu, htu, hzt, hzu⟩
  · -- Conjunct 3: two distinct tracks share at most 1 center
    intro t ht u hu htu
    by_contra hgt
    push Not at hgt
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hz₁t, hz₁u⟩ := Finset.mem_inter.mp hz₁
    obtain ⟨hz₂t, hz₂u⟩ := Finset.mem_inter.mp hz₂
    have hcone_t := (htrack_chain t ht).2 z₁ hz₁t z₂ hz₂t hne
    have hcone_u := (htrack_chain u hu).2 z₁ hz₁u z₂ hz₂u hne
    have hz₁E : z₁ ∈ F E := by
      obtain ⟨⟨e, f⟩, hef, rfl⟩ := Finset.mem_image.mp hz₁t
      obtain ⟨hp, hA⟩ := Finset.mem_filter.mp hef
      obtain ⟨he, hf⟩ := Finset.mem_product.mp hp
      exact Finset.mem_image.mpr ⟨(e, f), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hT_sub t ht he, hT_sub t ht hf⟩, hA⟩, rfl⟩
    obtain ⟨t', ht', u', hu', _, _, _, huniq, hin'⟩ := hcenter_tracks z₁ hz₁E
    have hin_tu : |inner ℝ (dirT t) (dirT u)| < 1 / 2 := by
      rcases huniq t ht hz₁t with rfl | rfl <;> rcases huniq u hu hz₁u with rfl | rfl
      · exact (htu rfl).elim
      · exact hin'
      · rw [real_inner_comm]; exact hin'
      · exact (htu rfl).elim
    let w := z₂ - z₁
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne.symm
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let wHat : ℝ² := (‖w‖⁻¹ : ℝ) • w
    have hwHat_norm : ‖wHat‖ = 1 := by
      dsimp only [wHat]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hin_wt : |inner ℝ wHat (dirT t)| < 1 / 2 := by
      dsimp only [wHat]
      rw [inner_smul_left]
      simp only [conj_trivial]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_lt_iff₀ hw_pos]
      have hsq : (2 * |inner ℝ w (dirT t)|) ^ 2 < ‖w‖ ^ 2 := by
        rw [mul_pow, sq_abs]; norm_num; exact hcone_t
      nlinarith [abs_nonneg (inner ℝ w (dirT t))]
    have hin_wu : |inner ℝ wHat (dirT u)| < 1 / 2 := by
      dsimp only [wHat]
      rw [inner_smul_left]
      simp only [conj_trivial]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_lt_iff₀ hw_pos]
      have hsq : (2 * |inner ℝ w (dirT u)|) ^ 2 < ‖w‖ ^ 2 := by
        rw [mul_pow, sq_abs]; norm_num; exact hcone_u
      nlinarith [abs_nonneg (inner ℝ w (dirT u))]
    exact no_three_unit_inner_lt_half (hdirT_norm t ht) (hdirT_norm u hu) hwHat_norm
      hin_tu (by rw [real_inner_comm]; exact hin_wt) (by rw [real_inner_comm]; exact hin_wu)
  · -- Conjunct 4: track intersection graph is triangle-free
    intro t ht u hu v hv hCtu hCtv hCuv
    have hdir_lt : ∀ a ∈ T, ∀ b ∈ T, C a b → |inner ℝ (dirT a) (dirT b)| < 1 / 2 := by
      intro a ha b hb ⟨hab, z, hz⟩
      obtain ⟨hza, hzb⟩ := Finset.mem_inter.mp hz
      have hzE : z ∈ F E := by
        obtain ⟨⟨e, f⟩, hef, rfl⟩ := Finset.mem_image.mp hza
        obtain ⟨hp, hA⟩ := Finset.mem_filter.mp hef
        obtain ⟨he, hf⟩ := Finset.mem_product.mp hp
        exact Finset.mem_image.mpr ⟨(e, f), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hT_sub a ha he, hT_sub a ha hf⟩, hA⟩, rfl⟩
      obtain ⟨a', _, b', _, _, _, _, huniq, hin'⟩ := hcenter_tracks z hzE
      rcases huniq a ha hza with rfl | rfl <;> rcases huniq b hb hzb with rfl | rfl
      · exact (hab rfl).elim
      · exact hin'
      · rw [real_inner_comm]; exact hin'
      · exact (hab rfl).elim
    exact no_three_unit_inner_lt_half (hdirT_norm t ht) (hdirT_norm u hu) (hdirT_norm v hv)
      (hdir_lt t ht u hu hCtu) (hdir_lt t ht v hv hCtv) (hdir_lt u hu v hv hCuv)
