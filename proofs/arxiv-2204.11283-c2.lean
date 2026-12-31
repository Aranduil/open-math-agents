import OMAStatements.S_arxiv_2204_11283_c2
import Mathlib

namespace OMA.P_arxiv_2204_11283_c2
open OMA.S_arxiv_2204_11283_c2 Filter Topology

/-- total distance -/
noncomputable def tot {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  ∑ w : V, (G.dist v w : ℝ)

lemma prod_eq {V : Type} [Fintype V] (G : SimpleGraph V) (h : 2 ≤ Fintype.card V) :
    meanDistance G * closeness G
      = (∑ v, tot G v) * (∑ v, (tot G v)⁻¹) / (Fintype.card V : ℝ) ^ 2 := by
  have : (Fintype.card V : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by norm_cast; omega)
  unfold meanDistance closeness vertexCloseness
  simp only [div_eq_mul_inv _ (Finset.sum _ _), ← Finset.mul_sum]
  change _ / _ * (∑ v, tot G v) * (_ * (∑ v, (tot G v)⁻¹) / _) = _
  field_simp

lemma bounds {V : Type} [Fintype V] (G : SimpleGraph V) (h : 2 ≤ Fintype.card V)
    (hG : G.Connected) : meanDistance G * closeness G ∈ Set.Ico 1 2 := by
  classical
  have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h
  have hp : ∀ v, 0 < tot G v := fun v => by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card h v
    exact Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _)
      ⟨w, Finset.mem_univ _, Nat.cast_pos.2 (hG.pos_dist_of_ne hw.symm)⟩
  have wl : ∀ u, ∑ v, tot G v ≤ 2 * ((Fintype.card V : ℝ) - 1) * tot G u := fun u => by
    have key : ∀ x y : V, (G.dist x y : ℝ) ≤
        G.dist u x + G.dist u y - (if x = y then 2 * (G.dist u x : ℝ) else 0) := fun x y => by
      split_ifs with hxy
      · simp [hxy, two_mul]
      · rw [sub_zero, G.dist_comm (u := u)]
        exact_mod_cast hG.dist_triangle
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => key x y).trans_eq ?_
    simp [tot, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [prod_eq G h]
  constructor
  · rw [one_le_div (by positivity)]
    simpa using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun _ => 1)
      (fun v _ => (hp v).le) (fun v _ => (inv_pos.2 (hp v)).le) (fun v _ => by simp [(hp v).ne'])
  · rw [div_lt_iff₀ (by positivity), Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => (div_le_iff₀ (hp v)).2 (wl v)).trans_lt ?_
    simp
    nlinarith

/-! The graphs: a clique with `a` vertices, all joined to the first vertex of a path with `k`
vertices. -/

abbrev lev {a k : ℕ} : Fin a ⊕ Fin k → ℕ
  | .inl _ => 0
  | .inr j => j + 1

def K (a k : ℕ) : SimpleGraph (Fin a ⊕ Fin k) :=
  .fromRel fun u v => lev u ≤ lev v ∧ lev v ≤ lev u + 1

lemma lev_walk {a k : ℕ} {u v : Fin a ⊕ Fin k} (p : (K a k).Walk u v) :
    lev v ≤ lev u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih => have := h.2; simp; omega

lemma walk_up {a k : ℕ} (i : Fin a) (n : ℕ) (h : n < k) :
    ∃ p : (K a k).Walk (.inl i) (.inr ⟨n, h⟩), p.length = n + 1 := by
  induction n with
  | zero => exact ⟨.cons ⟨Sum.inl_ne_inr, .inl ⟨Nat.zero_le _, le_rfl⟩⟩ .nil, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    exact ⟨p.concat ⟨by simp, .inl ⟨Nat.le_succ _, le_rfl⟩⟩, (p.length_concat _).trans (by rw [hp])⟩

lemma K_dist_lr {a k : ℕ} (i : Fin a) (j : Fin k) : (K a k).dist (.inl i) (.inr j) = j.1 + 1 := by
  obtain ⟨p, hp⟩ := walk_up i j.1 j.2
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have := lev_walk q
  have := SimpleGraph.dist_le p
  simp [lev] at *
  omega

lemma K_conn {a k : ℕ} (ha : 0 < a) : (K a k).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨.inl ⟨0, ha⟩, ?_⟩
  rintro (v | ⟨n, h⟩)
  · rcases eq_or_ne ⟨0, ha⟩ v with rfl | h
    · rfl
    · exact SimpleGraph.Adj.reachable ⟨by simpa, .inl ⟨le_rfl, Nat.zero_le _⟩⟩
  · exact (walk_up _ n h).choose.reachable

lemma sum_lev (k : ℕ) : ∑ j : Fin k, (j.1 : ℝ) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih => simp [Fin.sum_univ_castSucc, ih]; ring

lemma tot_l {a k : ℕ} (i : Fin a) :
    tot (K a k) (.inl i) = a - 1 + k * (k + 1) / 2 := by
  have : ∀ j, ((K a k).dist (.inl i) (.inl j) : ℝ) = 1 - if i = j then 1 else 0 := fun j => by
    split_ifs with h
    · simp [h]
    · simp [SimpleGraph.dist_eq_one_iff_adj.2 (show (K a k).Adj (.inl i) (.inl j) from ⟨by simpa, .inl ⟨le_rfl, Nat.zero_le _⟩⟩)]
  simp [tot, this, K_dist_lr, Finset.sum_add_distrib, sum_lev]
  ring

lemma tot_r {a k : ℕ} (j : Fin k) :
    tot (K a k) (.inr j) = a * (j.1 + 1) + ∑ i, ((K a k).dist (.inr j) (.inr i) : ℝ) := by
  simp [tot, SimpleGraph.dist_comm (v := Sum.inl _), K_dist_lr]
  ring

lemma lim (x : ℝ) (hx : 0 < x) : (x + 1) / (x + 1 / 2) ∈ closure productValues := by
  let a (k : ℕ) := ⌈x * (k : ℝ) ^ 2⌉₊
  have hu : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hy : Tendsto (fun k : ℕ => (a k : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 x) :=
    (tendsto_nat_ceil_mul_div_atTop hx.le).comp
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hpos : ∀ k : ℕ, 0 < k → 0 < a k := fun k hk => Nat.ceil_pos.2 (by positivity)
  have hs := (hu.const_add 1).div_const 2
  have hz : Tendsto (fun k : ℕ => ((a k : ℝ) - 1 + k * (k + 1) / 2) / k ^ 2) atTop
      (𝓝 (x + 1 / 2)) := by
    have := (hy.sub (hu.pow 2)).add hs
    refine (by simpa using this : Tendsto _ _ (𝓝 (x + 1 / 2))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    field_simp
  have hE : Tendsto (fun k => (∑ j, ∑ i, ((K (a k) k).dist (.inr j) (.inr i) : ℝ)) / k ^ 4)
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun k => by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat 2)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : ∑ j : Fin k, ∑ i : Fin k, ((K (a k) k).dist (.inr j) (.inr i) : ℝ)
        ≤ ∑ j : Fin k, ∑ i : Fin k, 2 * (k : ℝ) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
        have h := hpos k hk
        have := (K_conn h).dist_triangle (u := .inr j) (v := .inl ⟨0, h⟩) (w := .inr i)
        rw [SimpleGraph.dist_comm (v := Sum.inl _), K_dist_lr, K_dist_lr] at this
        exact_mod_cast (by omega : (K (a k) k).dist (.inr j) (.inr i) ≤ 2 * k)
    simp at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hF : Tendsto (fun k => ∑ j, (tot (K (a k) k) (.inr j))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun k => Finset.sum_nonneg fun j _ =>
      inv_nonneg.2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) ?_
      (by simpa using hu.div hy hx.ne')
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h := hpos k hk
    refine (Finset.sum_le_card_nsmul _ _ (a k : ℝ)⁻¹ fun j _ => inv_anti₀ (by positivity) ?_).trans_eq ?_
    · rw [tot_r]
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity) (by simp)) (by positivity)
    · simp
      field_simp
  have := ((((hy.mul hz).add (hy.mul hs)).add hE).mul ((hy.div hz (by positivity)).add hF)).div
    ((hy.add hu).pow 2) (by positivity)
  convert mem_closure_of_tendsto this ?_ using 1
  · field_simp
    ring
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h := hpos k hk
  have hc : 2 ≤ Fintype.card (Fin (a k) ⊕ Fin k) := by simp; omega
  refine ⟨_, _, K (a k) k, hc, K_conn h, ?_⟩
  simp only [prod_eq _ hc, Fintype.sum_sum_type, tot_l, tot_r, Finset.sum_add_distrib, sum_lev,
    ← Finset.mul_sum]
  simp
  field_simp
  ring

end OMA.P_arxiv_2204_11283_c2

open OMA.S_arxiv_2204_11283_c2 OMA.P_arxiv_2204_11283_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_11283_c2.main := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨V, _, G, h, hG, rfl⟩
    exact bounds G h hG
  · have h1 : Set.Ioo (1 : ℝ) 2 ⊆ closure productValues := by
      rintro t ⟨ht1, ht2⟩
      have : t - 1 ≠ 0 := by linarith
      convert lim _ (div_pos (sub_pos.2 ht2) (by linarith : 0 < 2 * (t - 1))) using 1
      field_simp
      ring
    refine Set.Ico_subset_Icc_self.trans ?_
    rw [← closure_Ioo (show (1 : ℝ) ≠ 2 by norm_num)]
    exact closure_minimal h1 isClosed_closure
