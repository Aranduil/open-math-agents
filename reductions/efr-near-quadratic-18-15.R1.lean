import OMAStatements.S_efr_near_quadratic_18_15
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Reduction R1 for efr-near-quadratic-18-15

Credit: @chelindos-eng

Reduces the Erdős–Frankl–Rödl near-quadratic lower bound
`f_3(n, 18, 15) ≥ n ^ (2 - ε)` to two hypotheses:
- `H1`: (a) existence of dense pair sets `P ⊆ S_B × S_B` over `ZMod p` whose coordinates lie in
  a `(2C)`-convex-independent set `S_B` and whose differences `y - x` lie in a
  `C`-convex-independent set `S_diff`, with `|P| ≥ p² exp(-(18 + 9 log(4C)) √(log p))`, and
  (b) the minimal subhypergraph reduction for 3-partite 3-uniform `(6, 3)`-free hypergraphs,
  showing any `(18, 15)`-violation contains a minimal `(e + 3, e)` subhypergraph with
  `e ∈ {6, 8, 9, 10, 11, 12, 13, 14, 15}`, minimum degree `≥ 2`, and `2 |V_i(F)| ≤ e`.
- `H2`: the residual construction step, producing for every `d ≥ 2` and sufficiently large
  prime `p` a 3-partite 3-uniform `(6, 3)`-free hypergraph on `Fin (3 * p ^ d)` with at least
  `|P| ^ d / p` edges that contains no such minimal `(e + 3, e)` subhypergraph.

`main` combines `H1` and `H2` with Bertrand's postulate and isolated-vertex padding to obtain
`OMA.S_efr_near_quadratic_18_15.main`.
-/

namespace OMA.R_efr_near_quadratic_18_15_R1

private lemma padHypergraph_card {m n : ℕ} (h : m ≤ n) (H : Finset (Finset (Fin m))) :
    (H.image (fun e => e.map (Fin.castLEEmb h))).card = H.card :=
  Finset.card_image_of_injective H (Finset.map_injective (Fin.castLEEmb h))

private lemma padHypergraph_isFree {m n v e : ℕ} (h : m ≤ n) {H : Finset (Finset (Fin m))}
    (hH : OMA.S_efr_near_quadratic_18_15.IsFree v e H) :
    OMA.S_efr_near_quadratic_18_15.IsFree v e (H.image (fun f => f.map (Fin.castLEEmb h))) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [Finset.mem_image] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    rw [Finset.card_map]; exact hH.1 f hf
  · intro T hT hcard
    set S : Finset (Finset (Fin m)) := H.filter (fun f => f.map (Fin.castLEEmb h) ∈ T)
    have hS_sub : S ⊆ H := Finset.filter_subset _ _
    have hT_eq : S.image (fun f => f.map (Fin.castLEEmb h)) = T := by
      ext g
      simp only [Finset.mem_image, S, Finset.mem_filter]
      constructor
      · rintro ⟨f, ⟨_, hfg⟩, rfl⟩; exact hfg
      · intro hg
        have hmem := hT hg
        simp only [Finset.mem_image] at hmem
        obtain ⟨f, hf, rfl⟩ := hmem
        exact ⟨f, ⟨hf, hg⟩, rfl⟩
    have hS_card : S.card = e := by
      have : (S.image (fun f => f.map (Fin.castLEEmb h))).card = T.card := by rw [hT_eq]
      rw [Finset.card_image_of_injective S (Finset.map_injective (Fin.castLEEmb h))] at this
      omega
    have hU_eq : T.biUnion id = (S.biUnion id).map (Fin.castLEEmb h) := by
      rw [← hT_eq]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_map, id_eq]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hx⟩
        simp only [Finset.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, ⟨f, hf, ha⟩, rfl⟩
      · rintro ⟨a, ⟨f, hf, ha⟩, rfl⟩
        exact ⟨f.map (Fin.castLEEmb h), ⟨f, hf, rfl⟩, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
    rw [hU_eq, Finset.card_map]
    exact hH.2 S hS_sub hS_card

private lemma of_isFree_family
    (hfam : ∀ d : ℕ, 2 ≤ d →
      ∃ (B : ℝ) (p₀ : ℕ), 0 ≤ B ∧
        ∀ p : ℕ, p.Prime → p₀ ≤ p →
          ∃ H : Finset (Finset (Fin (3 * p ^ d))),
            OMA.S_efr_near_quadratic_18_15.IsFree 18 15 H ∧
            (p : ℝ) ^ (2 * d - 1) * Real.exp (-B * Real.sqrt (Real.log (p : ℝ))) ≤ (H.card : ℝ)) :
    type_of% @OMA.S_efr_near_quadratic_18_15.main := by
  intro ε hε
  set d : ℕ := max 2 (Nat.ceil (2 / ε) + 1)
  have hd2 : 2 ≤ d := le_max_left _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1d_lt : 1 / (d : ℝ) < ε / 2 := by
    have hgt : 2 / ε < (d : ℝ) := by
      have h1 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / ε) + 1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (le_max_right 2 (Nat.ceil (2 / ε) + 1))
      linarith
    rw [div_lt_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_iff₀ hε] at hgt
    linarith
  obtain ⟨B, pF, hB_nn, hF⟩ := hfam d hd2
  set pMin : ℕ := max pF 4
  set K : ℝ := 3 * (4 : ℝ) ^ d
  have hK_ge1 : (1 : ℝ) ≤ K := by
    have : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    dsimp only [K]; linarith
  set A : ℝ := 2 * Real.log K
  have hA_nn : 0 ≤ A := mul_nonneg (by norm_num) (Real.log_nonneg hK_ge1)
  set T : ℝ := max (4 * A / ε) ((4 * B / ε) ^ 2)
  set n₀ : ℕ := max (3 * (2 * pMin) ^ d) (max 4 (Nat.ceil (Real.exp T)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hn_min : 3 * (2 * pMin) ^ d ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set m : ℕ := Nat.floor (((n : ℝ) / 3) ^ (1 / (d : ℝ)))
  have hm_ge : 2 * pMin ≤ m := by
    refine Nat.le_floor ?_
    have h1 : ((2 * pMin : ℕ) : ℝ) ^ d ≤ (n : ℝ) / 3 := by
      have : (3 * (2 * pMin) ^ d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_min
      push_cast at this ⊢; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hd_pos), Real.rpow_one] at h2
    exact h2
  have h3md_le : 3 * m ^ d ≤ n := by
    have h1 : (m : ℝ) ≤ ((n : ℝ) / 3) ^ (1 / (d : ℝ)) := Nat.floor_le (by positivity)
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg m) h1 d
    rw [← Real.rpow_natCast (((n : ℝ) / 3) ^ (1 / (d : ℝ))) d,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hd_pos), Real.rpow_one] at h2
    have h4 : (3 * (m : ℝ) ^ d) ≤ (n : ℝ) := by linarith
    exact_mod_cast h4
  have hn_lt_3m1 : n < 3 * (m + 1) ^ d := by
    have h1 : ((n : ℝ) / 3) ^ (1 / (d : ℝ)) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (((n : ℝ) / 3) ^ (1 / (d : ℝ))) ^ d < ((m : ℝ) + 1) ^ d :=
      pow_lt_pow_left₀ h1 (by positivity) (by omega)
    rw [← Real.rpow_natCast (((n : ℝ) / 3) ^ (1 / (d : ℝ))) d,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hd_pos), Real.rpow_one] at h2
    have h4 : (n : ℝ) < 3 * ((m : ℝ) + 1) ^ d := by linarith
    exact_mod_cast h4
  have hm2_ne : m / 2 ≠ 0 := by have : 4 ≤ pMin := le_max_right _ _; omega
  obtain ⟨p, hp_prime, hm2_lt_p, hp_le_2m2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) hm2_ne
  have hp_le_m : p ≤ m := le_trans hp_le_2m2 (Nat.mul_div_le m 2)
  have hp_ge_min : pMin ≤ p := by omega
  have hp_ge_pF : pF ≤ p := le_trans (le_max_left _ _) hp_ge_min
  have h3pd_le : 3 * p ^ d ≤ n :=
    le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hp_le_m d)) h3md_le
  have hp_le_n : p ≤ n := by
    calc p ≤ p ^ 1 := (pow_one p).symm.le
      _ ≤ p ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 3 * p ^ d := by omega
      _ ≤ n := h3pd_le
  have hn_le_Kpd : (n : ℝ) ≤ K * (p : ℝ) ^ d := by
    have hm1_le : m + 1 ≤ 4 * p := by omega
    have hN : n ≤ 3 * (4 * p) ^ d :=
      le_trans (le_of_lt hn_lt_3m1) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hm1_le d))
    have hR : (n : ℝ) ≤ (3 * (4 * p) ^ d : ℝ) := by exact_mod_cast hN
    calc (n : ℝ) ≤ (3 * (4 * p) ^ d : ℝ) := hR
      _ = K * (p : ℝ) ^ d := by dsimp only [K]; rw [mul_pow]; ring
  obtain ⟨H₀, hH₀_free, hH₀_card⟩ := hF p hp_prime hp_ge_pF
  refine ⟨H₀.image (fun f => f.map (Fin.castLEEmb h3pd_le)),
    padHypergraph_isFree h3pd_le hH₀_free, ?_⟩
  rw [padHypergraph_card]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hsqrt_le : Real.sqrt (Real.log (p : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log hp_pos (by exact_mod_cast hp_le_n))
  have hpd_pow : ((p : ℝ) ^ d) ^ (2 - 1 / (d : ℝ)) = (p : ℝ) ^ (2 * d - 1) := by
    rw [← Real.rpow_natCast (p : ℝ) d, ← Real.rpow_mul (le_of_lt hp_pos),
      ← Real.rpow_natCast (p : ℝ) (2 * d - 1)]
    congr 1
    have h2d : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2d]; field_simp
  have hE_ge : ((p : ℝ) ^ d) ^ (2 - 1 / (d : ℝ)) * Real.exp (-B * Real.sqrt (Real.log (n : ℝ))) ≤
      (H₀.card : ℝ) := by
    rw [hpd_pow]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)) hH₀_card
  have hlogn_ge_T : T ≤ Real.log (n : ℝ) := by
    have hc : Nat.ceil (Real.exp T) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have he : Real.exp T ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hc)
    have := Real.log_le_log (Real.exp_pos _) he
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hK_pos : 0 < K := by linarith
  have hgap : (n : ℝ) ^ (2 - ε) ≤
      ((n : ℝ) / K) ^ (2 - 1 / (d : ℝ)) * Real.exp (-B * Real.sqrt (Real.log (n : ℝ))) := by
    have hL_pos : 0 < (n : ℝ) ^ (2 - ε) := Real.rpow_pos_of_pos hn_pos _
    have hR_pos : 0 < ((n : ℝ) / K) ^ (2 - 1 / (d : ℝ)) *
        Real.exp (-B * Real.sqrt (Real.log (n : ℝ))) := by positivity
    rw [← Real.exp_log hL_pos, ← Real.exp_log hR_pos, Real.exp_le_exp]
    rw [Real.log_rpow hn_pos, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_div (ne_of_gt hn_pos) (ne_of_gt hK_pos),
      Real.log_exp]
    set t : ℝ := Real.log (n : ℝ)
    have ht_A : 4 * A / ε ≤ t := le_trans (le_max_left _ _) hlogn_ge_T
    have ht_B : (4 * B / ε) ^ 2 ≤ t := le_trans (le_max_right _ _) hlogn_ge_T
    have hsqrt_B : 4 * B / ε ≤ Real.sqrt t := by
      have hsq_le : (4 * B / ε) ^ 2 ≤ (Real.sqrt t) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hlogn_pos)]; exact ht_B
      have hnn : 0 ≤ 4 * B / ε := by positivity
      have hsnn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      nlinarith
    have h1 : A ≤ (ε / 4) * t := by rw [div_le_iff₀ hε] at ht_A; linarith
    have h2 : B * Real.sqrt t ≤ (ε / 4) * t := by
      rw [div_le_iff₀ hε] at hsqrt_B
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt hlogn_pos)
      have hsnn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      nlinarith
    have hK_term : (2 - 1 / (d : ℝ)) * Real.log K ≤ A := by
      have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge1
      have : 0 ≤ 1 / (d : ℝ) := by positivity
      dsimp only [A]; nlinarith
    nlinarith
  have hpd_ge : (n : ℝ) / K ≤ (p : ℝ) ^ d := by rw [div_le_iff₀ hK_pos]; linarith
  have hmono : ((n : ℝ) / K) ^ (2 - 1 / (d : ℝ)) ≤ ((p : ℝ) ^ d) ^ (2 - 1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpd_ge (by
      have : 1 / (d : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd2)
      linarith)
  exact le_trans hgap
    (le_trans (mul_le_mul_of_nonneg_right hmono (le_of_lt (Real.exp_pos _))) hE_ge)

/-- Dense Behrend-sphere pair sets `(S_B, S_diff, P)` with strict `(2C)`- and
`C`-convex-independence, together with the minimal subhypergraph reduction for 3-partite
3-uniform `(6, 3)`-free hypergraphs (ruling out `e ≤ 5` and `e = 7`). -/
def H1 : Prop :=
  (∀ C : ℕ, 1 ≤ C → ∃ p₀ : ℕ, 4 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
    ∃ (S_B S_diff : Finset (ZMod p)) (P : Finset (ZMod p × ZMod p)),
      (∀ uv ∈ P, uv.1 ∈ S_B ∧ uv.2 ∈ S_B ∧ uv.2 - uv.1 ∈ S_diff) ∧
      (∀ {m : ℕ} (s : Fin m → ZMod p), (∀ j, s j ∈ S_B) → ∀ s₀ ∈ S_B,
        ∀ w : Fin m → ℕ, ∑ j, w j ≤ 2 * C →
          ∑ j, (w j : ZMod p) * s j = ((∑ j, w j : ℕ) : ZMod p) * s₀ →
          ∀ j, 0 < w j → s j = s₀) ∧
      (∀ {m : ℕ} (s : Fin m → ZMod p), (∀ j, s j ∈ S_diff) → ∀ s₀ ∈ S_diff,
        ∀ w : Fin m → ℕ, ∑ j, w j ≤ C →
          ∑ j, (w j : ZMod p) * s j = ((∑ j, w j : ℕ) : ZMod p) * s₀ →
          ∀ j, 0 < w j → s j = s₀) ∧
      (p : ℝ) ^ 2 *
        Real.exp (-(18 + 9 * Real.log (4 * (C : ℝ))) * Real.sqrt (Real.log (p : ℝ))) ≤
        (P.card : ℝ)) ∧
  (∀ (m : ℕ) (H : Finset (Finset (Fin (3 * m)))),
    0 < m →
    (∀ e ∈ H, ∀ i : Fin 3, (e.filter (fun v => v.val / m = i.val)).card = 1) →
    OMA.S_efr_near_quadratic_18_15.IsFree 6 3 H →
    ¬ OMA.S_efr_near_quadratic_18_15.IsFree 18 15 H →
    ∃ F ⊆ H,
      F.card ∈ ({6, 8, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) ∧
      (F.biUnion id).card = F.card + 3 ∧
      (∀ F' ⊆ F, 3 ≤ F'.card → F' ≠ F → F'.card + 4 ≤ (F'.biUnion id).card) ∧
      (∀ v ∈ F.biUnion id, 2 ≤ (F.filter (fun e => v ∈ e)).card) ∧
      (∀ i : Fin 3, 2 * ((F.biUnion id).filter (fun v => v.val / m = i.val)).card ≤ F.card))

/-- Residual construction step: given the dense `(2C)`- and `C`-convex-independent pair sets
`(S_B, S_diff, P)` from `H1`, construct for each `d ≥ 2` and sufficiently large prime `p` a
3-partite 3-uniform `(6, 3)`-free hypergraph on `Fin (3 * p ^ d)` with at least `|P| ^ d / p`
edges avoiding every minimal `(e + 3, e)` subhypergraph with `e ∈ {6, 8, …, 15}` and minimum
degree `≥ 2`. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ C : ℕ, 1 ≤ C ∧
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ (S_B S_diff : Finset (ZMod p)) (P : Finset (ZMod p × ZMod p)),
        (∀ uv ∈ P, uv.1 ∈ S_B ∧ uv.2 ∈ S_B ∧ uv.2 - uv.1 ∈ S_diff) →
        (∀ {m : ℕ} (s : Fin m → ZMod p), (∀ j, s j ∈ S_B) → ∀ s₀ ∈ S_B,
          ∀ w : Fin m → ℕ, ∑ j, w j ≤ 2 * C →
            ∑ j, (w j : ZMod p) * s j = ((∑ j, w j : ℕ) : ZMod p) * s₀ →
            ∀ j, 0 < w j → s j = s₀) →
        (∀ {m : ℕ} (s : Fin m → ZMod p), (∀ j, s j ∈ S_diff) → ∀ s₀ ∈ S_diff,
          ∀ w : Fin m → ℕ, ∑ j, w j ≤ C →
            ∑ j, (w j : ZMod p) * s j = ((∑ j, w j : ℕ) : ZMod p) * s₀ →
            ∀ j, 0 < w j → s j = s₀) →
        ∃ H : Finset (Finset (Fin (3 * p ^ d))),
          (∀ e ∈ H, ∀ i : Fin 3,
            (e.filter (fun v => v.val / p ^ d = i.val)).card = 1) ∧
          OMA.S_efr_near_quadratic_18_15.IsFree 6 3 H ∧
          (∀ F ⊆ H,
            F.card ∈ ({6, 8, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) →
            (F.biUnion id).card = F.card + 3 →
            (∀ F' ⊆ F, 3 ≤ F'.card → F' ≠ F → F'.card + 4 ≤ (F'.biUnion id).card) →
            (∀ v ∈ F.biUnion id, 2 ≤ (F.filter (fun e => v ∈ e)).card) →
            (∀ i : Fin 3,
              2 * ((F.biUnion id).filter (fun v => v.val / p ^ d = i.val)).card ≤ F.card) →
            False) ∧
          (P.card : ℝ) ^ d / (p : ℝ) ≤ (H.card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_efr_near_quadratic_18_15.main := by
  intro ⟨hBehrend, hMin⟩ hRes
  refine of_isFree_family ?_
  intro d hd
  obtain ⟨C, hC, p₁, hH2⟩ := hRes d hd
  obtain ⟨p₂, hp₂, hB⟩ := hBehrend C hC
  set A : ℝ := 18 + 9 * Real.log (4 * (C : ℝ))
  have hA_nn : 0 ≤ A := by
    have h4C : (1 : ℝ) ≤ 4 * (C : ℝ) := by exact_mod_cast (show 1 ≤ 4 * C by omega)
    have hlog : 0 ≤ Real.log (4 * (C : ℝ)) := Real.log_nonneg h4C
    dsimp only [A]; linarith
  refine ⟨(d : ℝ) * A, max p₁ p₂, mul_nonneg (Nat.cast_nonneg d) hA_nn, ?_⟩
  intro p hp_prime hp_ge
  have hp1 : p₁ ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp2 : p₂ ≤ p := le_trans (le_max_right _ _) hp_ge
  obtain ⟨S_B, S_diff, P, hP_mem, hSB, hSdiff, hP_card⟩ := hB p hp2
  obtain ⟨H, hpart, h63, hnoMin, hH_card⟩ := hH2 p hp_prime hp1 S_B S_diff P hP_mem hSB hSdiff
  have hfree : OMA.S_efr_near_quadratic_18_15.IsFree 18 15 H := by
    by_contra hnot
    obtain ⟨F, hF_sub, hF_mem, hF_vert, hF_prop, hF_deg, hF_part⟩ :=
      hMin (p ^ d) H (pow_pos hp_prime.pos d) hpart h63 hnot
    exact hnoMin F hF_sub hF_mem hF_vert hF_prop hF_deg hF_part
  refine ⟨H, hfree, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hpow : ((p : ℝ) ^ 2 * Real.exp (-A * Real.sqrt (Real.log (p : ℝ)))) ^ d ≤
      (P.card : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) hP_card d
  have hlhs : ((p : ℝ) ^ 2 * Real.exp (-A * Real.sqrt (Real.log (p : ℝ)))) ^ d / (p : ℝ) =
      (p : ℝ) ^ (2 * d - 1) * Real.exp (-((d : ℝ) * A) * Real.sqrt (Real.log (p : ℝ))) := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have hpow_div : (p : ℝ) ^ (2 * d) / (p : ℝ) = (p : ℝ) ^ (2 * d - 1) := by
      have h1 : (p : ℝ) ^ (2 * d) = (p : ℝ) ^ (2 * d - 1) * (p : ℝ) := by
        conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega]
        rw [pow_succ]
      rw [h1, mul_div_cancel_right₀ _ (ne_of_gt hp_pos)]
    have hexp_eq : (d : ℝ) * (-A * Real.sqrt (Real.log (p : ℝ))) =
        -((d : ℝ) * A) * Real.sqrt (Real.log (p : ℝ)) := by ring
    rw [mul_div_right_comm, hpow_div, hexp_eq]
  calc (p : ℝ) ^ (2 * d - 1) * Real.exp (-((d : ℝ) * A) * Real.sqrt (Real.log (p : ℝ)))
      = ((p : ℝ) ^ 2 * Real.exp (-A * Real.sqrt (Real.log (p : ℝ)))) ^ d / (p : ℝ) := hlhs.symm
    _ ≤ (P.card : ℝ) ^ d / (p : ℝ) := div_le_div_of_nonneg_right hpow (le_of_lt hp_pos)
    _ ≤ (H.card : ℝ) := hH_card

end OMA.R_efr_near_quadratic_18_15_R1
