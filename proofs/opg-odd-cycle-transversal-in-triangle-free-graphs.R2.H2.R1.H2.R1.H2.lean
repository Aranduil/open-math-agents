import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Weighted Erdos-Faudree-Pach-Spencer four-cycle codegree low-density bound (cost <= 43 / 250).

noncomputable section
open Finset SimpleGraph
open scoped Classical

private def adjw {V : Type} (G : SimpleGraph V) (i j : V) : ℝ := if G.Adj i j then 1 else 0

private def ccost {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (c : V → Bool) : ℝ :=
  ∑ i, ∑ j, if c i = c j then w i * w j * adjw G i j else 0

-- Some completion of the colouring d of S does at least as well as the uniformly random one.
private lemma exists_cut {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (S : Finset V)
    (d : V → Bool) (hd : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → d i ≠ d j) :
    ∃ c, 2 * ccost G w c ≤ ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then 0 else w i * w j * adjw G i j := by
  let c' (c : V → Bool) (i : V) := if i ∈ S then d i else c i
  have half (x y : V) (a : ℝ) (hx : x ∉ S) (hy : y ≠ x) :
      2 * (∑ c, if c' c x = c' c y then a else 0) = ∑ _c : V → Bool, a := by
    have hf : Function.Involutive fun c : V → Bool => Function.update c x (!c x) := fun c => by simp
    rw [two_mul]
    nth_rw 2 [← Equiv.sum_comp (hf.toPerm _)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp [c', hx, hy]
    cases c x <;> split_ifs <;> simp_all
  have key (i j : V) : ∑ c, 2 * (if c' c i = c' c j then w i * w j * adjw G i j else 0) =
      ∑ _c : V → Bool, if i ∈ S ∧ j ∈ S then 0 else w i * w j * adjw G i j := by
    rw [← mul_sum]
    by_cases h : G.Adj i j
    swap
    · simp [adjw, h]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [c', hi, hj, hd i hi j hj h]
      simp only [hj, and_false, if_false, eq_comm (a := c' _ i)]
      exact half j i _ hj h.ne
    simp only [hi, false_and, if_false]
    exact half i j _ hi h.ne'
  have : ∑ c, 2 * ccost G w (c' c) = ∑ _c : V → Bool, ∑ i, ∑ j,
      if i ∈ S ∧ j ∈ S then 0 else w i * w j * adjw G i j := by
    simp only [ccost, mul_sum, sum_comm (s := (univ : Finset (V → Bool)))]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => key i j
  obtain ⟨c, -, h⟩ := exists_le_of_sum_le univ_nonempty this.le
  exact ⟨_, h⟩

theorem OMA.solution :
    OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1.H2 := by
  intro V _ G hg w hw hp
  have e (c : V → Bool) : (∑ i, w i * ∑ j, (if G.Adj i j ∧ c i = c j then (1 : ℝ) else 0) * w j) =
      ccost G w c := by
    simp only [ccost, adjw, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  obtain ⟨c, hc⟩ := Finite.exists_min (ccost G w)
  refine (inf'_le _ (mem_univ c)).trans ((e c).trans_le ?_)
  replace hp := (e fun _ => false).symm.trans_le hp
  obtain ⟨p, hP⟩ : ∃ p, p = ∑ i, ∑ j, w i * w j * adjw G i j := ⟨_, rfl⟩
  simp [ccost, ← hP] at hp
  have tf : ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z :=
    fun x y z h₁ h₂ h₃ => hg _ (is3Clique_triple_iff.2 ⟨h₁, h₂, h₃⟩)
  have hs (i j : V) : adjw G i j = adjw G j i := by simp [adjw, G.adj_comm]
  have h1 : 2 * ccost G w c ≤ p := by
    obtain ⟨c', h⟩ := exists_cut G w ∅ c (by simp)
    simp [← hP] at h
    linarith [hc c']
  by_cases hlow : p ≤ 4 / 25
  · linarith
  let T (u v : V) := ∑ i, ∑ j, w i * w j * adjw G i j * adjw G u i * adjw G v j
  have h2 (u v : V) (huv : G.Adj u v) : 2 * ccost G w c + 2 * T u v ≤ p := by
    let S := univ.filter fun i => G.Adj u i ∨ G.Adj v i
    obtain ⟨c', h⟩ := exists_cut G w S (fun i => decide (G.Adj v i)) (by
      intro i hi j hj hij h
      simp only [S, mem_filter, mem_univ, true_and, decide_eq_decide] at hi hj h
      by_cases hv : G.Adj v i
      · exact tf v i j hv (h.1 hv) hij
      · exact tf u i j (hi.resolve_right hv) (hj.resolve_right (mt h.2 hv)) hij)
    have hsym : T v u = T u v := sum_comm.trans
      (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring)
    have : (∑ i, ∑ j, if i ∈ S ∧ j ∈ S then 0 else w i * w j * adjw G i j) =
        p - T u v - T v u := by
      simp only [hP, T, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hij : G.Adj i j
      swap
      · simp [adjw, hij]
      have a : G.Adj u i → ¬ G.Adj u j := fun h h' => tf u i j h h' hij
      have b : G.Adj v i → ¬ G.Adj v j := fun h h' => tf v i j h h' hij
      have x : G.Adj u i → ¬ G.Adj v i := fun h h' => tf i u v h.symm h'.symm huv
      by_cases h₁ : G.Adj u i
      · by_cases h₄ : G.Adj v j <;> simp [S, adjw, hij, h₁, h₄, x h₁, a h₁]
      by_cases h₂ : G.Adj v i
      · by_cases h₃ : G.Adj u j <;> simp [S, adjw, hij, h₁, h₂, h₃, b h₂]
      simp [S, adjw, h₁, h₂]
    linarith [hc c']
  have h3 : 2 * p * ccost G w c + 2 * (∑ u, ∑ v, w u * w v * adjw G u v * T u v) ≤ p ^ 2 := by
    have := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ =>
      show w u * w v * adjw G u v * (2 * ccost G w c + 2 * T u v) ≤ w u * w v * adjw G u v * p by
        by_cases h : G.Adj u v
        · exact mul_le_mul_of_nonneg_left (h2 u v h)
            (mul_nonneg (mul_nonneg (hw.1 u) (hw.1 v)) (by simp [adjw, h]))
        · simp [adjw, h]
    simp only [mul_add, sum_add_distrib, mul_left_comm _ (2 : ℝ), ← mul_sum, ← sum_mul, ← hP] at this
    linarith
  let C (x y : V) := ∑ u, adjw G x u * adjw G y u * w u
  have hc4 : ∑ u, ∑ v, w u * w v * adjw G u v * T u v = ∑ x, ∑ y, w x * w y * C x y ^ 2 := by
    refine sum_congr rfl fun u _ => ?_
    simp only [T, C, sq, sum_mul, mul_sum]
    refine sum_comm_cycle.trans (sum_congr rfl fun j _ => sum_congr rfl fun v _ =>
      sum_congr rfl fun i _ => ?_)
    rw [hs v j, hs i j]; ring
  have h0 (x y : V) : adjw G x y * C x y = 0 := by
    simp only [C, mul_sum]
    refine sum_eq_zero fun u _ => ?_
    have := tf x y u
    simp only [adjw]; split_ifs <;> simp_all
  let D (u : V) := ∑ x, w x * adjw G x u
  have hq : ∑ x, ∑ y, w x * w y * C x y = ∑ u, w u * D u ^ 2 := by
    simp only [C, D, sq, sum_mul, mul_sum]
    exact sum_comm_cycle.trans (sum_congr rfl fun u _ => sum_congr rfl fun x _ =>
      sum_congr rfl fun y _ => by ring)
  have hpD : ∑ u, w u * D u = p := by
    simp only [D, mul_sum, hP]
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  have h4 : p ^ 2 ≤ ∑ u, w u * D u ^ 2 := by
    rw [← hpD]
    exact even_two.convexOn_pow.map_sum_le (fun u _ => hw.1 u) hw.2 fun _ _ => Set.mem_univ _
  have h5 : (∑ x, ∑ y, w x * w y * C x y) ^ 2 ≤ (1 - p) * ∑ x, ∑ y, w x * w y * C x y ^ 2 := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (V × V))
      (r := fun a => w a.1 * w a.2 * C a.1 a.2) (f := fun a => w a.1 * w a.2 * (1 - adjw G a.1 a.2))
      (g := fun a => w a.1 * w a.2 * C a.1 a.2 ^ 2)
      (fun a _ => mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _))
        (sub_nonneg.2 (by unfold adjw; split_ifs <;> norm_num)))
      (fun a _ => mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _)) (sq_nonneg _))
      fun a _ => le_of_eq (by linear_combination (w a.1 * w a.2) ^ 2 * C a.1 a.2 * h0 a.1 a.2)
    simp only [Fintype.sum_prod_type, mul_sub, mul_one, sum_sub_distrib, ← mul_sum, hw.2, ← hP] at h
    exact h
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have h6 : (p - 4 / 25) * (1 - p) < 2 * p ^ 3 := by
    nlinarith [mul_nonneg hp0.le (sq_nonneg (p - 4 / 25)), sq_nonneg (p - 43 / 250)]
  have h7 := pow_le_pow_left₀ (sq_nonneg p) (h4.trans_eq hq.symm) 2
  rw [hc4] at h3
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h3 h1p.le, mul_lt_mul_of_pos_left h6 hp0,
    mul_pos (mul_pos hp0 h1p) (sub_pos.2 h)]

end
