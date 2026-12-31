import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H1

open Finset SimpleGraph Filter Topology Matrix
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

-- Monochromatic adjacency matrix: each edge contributes in both directions.
def cutEnt (G : SimpleGraph V) (c : V → Bool) : Matrix V V ℝ :=
  fun i j => if G.Adj i j ∧ c i = c j then 1 else 0

def cutCost (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) : ℝ := w ⬝ᵥ cutEnt G c *ᵥ w

def cutBest (G : SimpleGraph V) (w : V → ℝ) : ℝ := univ.inf' univ_nonempty (cutCost G · w)

lemma cutBest_le (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) : cutBest G w ≤ cutCost G c w :=
  inf'_le _ (mem_univ c)

lemma cutEnt_comm (G : SimpleGraph V) (c : V → Bool) (i j : V) : cutEnt G c i j = cutEnt G c j i := by
  simp [cutEnt, G.adj_comm, eq_comm]

lemma cut_symm (G : SimpleGraph V) (c : V → Bool) (x y : V → ℝ) :
    x ⬝ᵥ cutEnt G c *ᵥ y = y ⬝ᵥ cutEnt G c *ᵥ x := by
  have : (cutEnt G c)ᵀ = cutEnt G c := by ext; apply cutEnt_comm
  rw [dotProduct_mulVec, ← mulVec_transpose, this, dotProduct_comm]

end
end OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H1

section
open Finset SimpleGraph Filter Topology Matrix OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H1
open scoped Classical

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1.H1 := by
  intro V _ G hg w hw
  induction h : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    obtain ⟨H, hle, hmax⟩ := Finite.exists_le_maximal (p := fun K : SimpleGraph V => K.CliqueFree 3) hg
    have hk := isCompact_stdSimplex ℝ V
    have hcont : Continuous (cutBest H) := Continuous.finset_inf'_apply _ fun c _ => by
      unfold cutCost; fun_prop
    obtain ⟨a, ha, hm⟩ := hk.exists_isMaxOn ⟨w, hw⟩ hcont.continuousOn
    obtain ⟨p, ⟨hp, hpa⟩, hn⟩ := (hk.inter_right (isClosed_Ici.preimage hcont)).exists_isMaxOn
      ⟨a, ha, le_refl (cutBest H a)⟩ (f := fun x => x ⬝ᵥ x) (by fun_prop)
    have hmb : ∀ x ∈ stdSimplex ℝ V, cutBest H x ≤ cutBest H p := fun x hx => (hm hx).trans hpa
    have hb : cutBest G w ≤ cutBest H p := by
      refine (le_inf' _ _ fun c _ => (cutBest_le G c w).trans ?_).trans (hmb w hw)
      refine dotProduct_le_dotProduct_of_nonneg_left (fun i =>
        dotProduct_le_dotProduct_of_nonneg_right (fun j => ?_) hw.1) hw.1
      unfold cutEnt
      split_ifs with a b <;> norm_num
      exact b ⟨hle a.1, a.2⟩
    by_cases hpos : ∀ i, 0 < p i
    · have key : ∀ d : V → ℝ, ∑ i, d i = 0 →
          (∀ c, cutCost H c p = cutBest H p → 0 ≤ d ⬝ᵥ cutEnt H c *ᵥ p ∧
            (d ⬝ᵥ cutEnt H c *ᵥ p = 0 → 0 ≤ cutCost H c d)) →
          ∃ t : ℝ, 0 < t ∧ p + t • d ∈ stdSimplex ℝ V ∧ ∀ c, cutBest H p ≤ cutCost H c (p + t • d) ∧
            ((cutCost H c p = cutBest H p → 0 < d ⬝ᵥ cutEnt H c *ᵥ p) →
              cutBest H p < cutCost H c (p + t • d)) := by
        intro d hd h
        have ev : ∀ f : ℝ → ℝ, Continuous f → ∀ u < f 0, ∀ᶠ t in 𝓝[>] 0, u < f t :=
          fun f hf u hu => nhdsWithin_le_nhds (hf.continuousAt.eventually_const_lt hu)
        have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < p i + t * d i :=
          eventually_all.2 fun i => ev _ (by fun_prop) 0 (by simpa using hpos i)
        have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c, cutBest H p ≤ cutCost H c (p + t • d) ∧
            ((cutCost H c p = cutBest H p → 0 < d ⬝ᵥ cutEnt H c *ᵥ p) →
              cutBest H p < cutCost H c (p + t • d)) := by
          refine eventually_all.2 fun c => ?_
          have ex (t : ℝ) : cutCost H c (p + t • d) =
              cutCost H c p + t * (2 * (d ⬝ᵥ cutEnt H c *ᵥ p) + t * cutCost H c d) := by
            simp only [cutCost, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, cut_symm H c p d]
            ring
          by_cases hc : cutCost H c p = cutBest H p
          · obtain ⟨h1, h2⟩ := h c hc
            rcases h1.eq_or_lt with e | l
            · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
              have := h2 e.symm
              rw [ex, hc, ← e]
              exact ⟨le_add_of_nonneg_right (by positivity), fun k => ((k rfl).false).elim⟩
            · filter_upwards [ev (fun t => 2 * (d ⬝ᵥ cutEnt H c *ᵥ p) + t * cutCost H c d)
                (by fun_prop) 0 (by simpa), self_mem_nhdsWithin] with t a (b : 0 < t)
              have := lt_add_of_pos_right (cutBest H p) (mul_pos b a)
              rw [ex, hc]
              exact ⟨this.le, fun _ => this⟩
          · filter_upwards [ev (fun t => cutCost H c (p + t • d)) (by unfold cutCost; fun_prop)
              (cutBest H p) (by simpa using (cutBest_le H c p).lt_of_ne' hc)] with t a
            exact ⟨a.le, fun _ => a⟩
        have htp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        obtain ⟨t, ht, hts, htc⟩ := (htp.and (hs.and hc)).exists
        exact ⟨t, ht, ⟨fun i => (hts i).le, by simp [sum_add_distrib, ← mul_sum, hd, hp.2]⟩, htc⟩
      have hbal : (fun _ => cutBest H p) ∈
          convexHull ℝ ((cutEnt H · *ᵥ p) '' {c | cutCost H c p = cutBest H p}) := by
        by_contra hnot
        obtain ⟨f, u, hu, hu'⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
          ((Set.toFinite _).isClosed_convexHull ℝ) hnot
        obtain ⟨a, ha⟩ := (dotProductEquiv ℝ V).surjective f.toLinearMap
        have rep x : f x = a ⬝ᵥ x := (LinearMap.congr_fun ha x).symm
        have hpos' : ∀ c, cutCost H c p = cutBest H p →
            0 < (a - (∑ i, a i) • p) ⬝ᵥ cutEnt H c *ᵥ p := fun c hc => by
          have := hu.trans (hu' _ (subset_convexHull ℝ _ ⟨c, hc, rfl⟩))
          rw [rep, rep] at this
          rw [sub_dotProduct, smul_dotProduct, sub_pos, ← cutCost, hc]
          simpa [dotProduct, ← sum_mul] using this
        obtain ⟨t, ht, hts, h⟩ := key (a - (∑ i, a i) • p) (by simp [sum_sub_distrib, ← mul_sum, hp.2])
          fun c hc => ⟨(hpos' c hc).le, fun e => ((hpos' c hc).ne' e).elim⟩
        exact ((lt_inf'_iff _).2 fun c _ => (h c).2 (hpos' c)).not_ge (hmb _ hts)
      have E : ∀ (c : V → Bool) (f : V → ℝ), 2 * (f ⬝ᵥ (p * cutEnt H c *ᵥ p)) =
          ∑ x, ∑ y, p x * (cutEnt H c x y * p y) * (f x + f y) := fun c f => by
        have h : ∑ x, ∑ y, p x * (cutEnt H c x y * p y) * f y =
            ∑ x, ∑ y, p x * (cutEnt H c x y * p y) * f x := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [cutEnt_comm]; ring
        simp only [mul_add, sum_add_distrib, h, ← two_mul, dotProduct, mulVec, Pi.mul_apply, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      have cheap : ∀ c, cutCost H c p = cutBest H p → ∀ i b,
          (cutEnt H c *ᵥ p) i ≤ (cutEnt H (Function.update c i b) *ᵥ p) i := by
        intro c hc i b
        have h a : 2 * (p i * (cutEnt H a *ᵥ p) i) = ∑ x, ∑ y, p x * (cutEnt H a x y * p y) *
            ((Pi.single i 1 : V → ℝ) x + (Pi.single i 1 : V → ℝ) y) := by
          rw [← E]; simp
        have e : cutCost H (Function.update c i b) p - cutCost H c p =
            2 * (p i * (cutEnt H (Function.update c i b) *ᵥ p) i) - 2 * (p i * (cutEnt H c *ᵥ p) i) := by
          rw [h, h]
          simp only [cutCost, dotProduct, mulVec, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          by_cases hx : x = i <;> by_cases hy : y = i <;> simp [cutEnt, hx, hy]
        have := hc.le.trans (cutBest_le H (Function.update c i b) p)
        exact le_of_mul_le_mul_left (by linarith) (hpos i)
      have low : ∀ (v : V → ℝ) r, (∀ c, cutCost H c p = cutBest H p → v ⬝ᵥ cutEnt H c *ᵥ p ≤ r) →
          v ⬝ᵥ (fun _ => cutBest H p) ≤ r := fun v r h =>
        convexHull_min (by rintro _ ⟨c, hc, rfl⟩; exact h c hc)
          ((convex_Iic r).linear_preimage (dotProductEquiv ℝ V v)) hbal
      have hdeg : ∀ i, 2 * cutBest H p ≤ (cutEnt H (fun _ => false) *ᵥ p) i := fun i => by
        have := low (Pi.single i 1) ((cutEnt H (fun _ => false) *ᵥ p) i / 2) fun c hc => by
          have e : (cutEnt H (Function.update c i true) *ᵥ p) i + (cutEnt H (Function.update c i false) *ᵥ p) i =
              (cutEnt H (fun _ => false) *ᵥ p) i := by
            simp only [mulVec, dotProduct, ← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            by_cases hj : j = i <;> cases h : c j <;> simp [cutEnt, hj, h]
          rw [single_dotProduct]
          linarith [cheap c hc i true, cheap c hc i false]
        rw [single_dotProduct] at this
        linarith
      have hrig : ∀ d : V → ℝ, d ≠ 0 → ∑ i, d i = 0 → 0 ≤ p ⬝ᵥ d → ∃ c, cutCost H c p = cutBest H p ∧
          (d ⬝ᵥ cutEnt H c *ᵥ p < 0 ∨ d ⬝ᵥ cutEnt H c *ᵥ p = 0 ∧ cutCost H c d < 0) := by
        intro d hne hd hpd
        by_contra h
        push Not at h
        obtain ⟨t, ht, hts, h'⟩ := key d hd h
        have : (p + t • d) ⬝ᵥ (p + t • d) ≤ p ⬝ᵥ p :=
          hn ⟨hts, hpa.trans (le_inf' _ _ fun c _ => (h' c).1)⟩
        have hdd : 0 < d ⬝ᵥ d := dotProduct_self_star_pos_iff.2 hne
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm d p] at this
        nlinarith [mul_nonneg ht.le hpd, mul_pos (mul_pos ht ht) hdd]
      have htw : Function.Injective H.neighborSet := by
        intro i j he
        by_contra hij
        wlog hle' : p j ≤ p i generalizing i j
        · exact this he.symm (Ne.symm hij) (le_of_not_ge hle')
        have same k : H.Adj i k ↔ H.Adj j k := Set.ext_iff.1 he k
        have hij' : ¬ H.Adj i j := by simp [same]
        obtain ⟨c, hc, h'⟩ := hrig (Pi.single i 1 - Pi.single j 1) (fun e => by simpa [hij] using congrFun e i)
          (by simp) (by simpa [dotProduct_sub] using hle')
        have hr : (cutEnt H c *ᵥ p) j ≤ (cutEnt H c *ᵥ p) i := by
          refine (cheap c hc j (c i)).trans_eq (sum_congr rfl fun k _ => ?_)
          by_cases hk : k = j <;> simp [cutEnt, hk, same]
        have hz : cutCost H c (Pi.single i 1 - Pi.single j 1) = 0 := by
          simp [cutCost, mulVec_sub, cutEnt, hij', adj_comm]
        rw [sub_dotProduct, single_dotProduct, single_dotProduct, hz] at h'
        rcases h' with h' | h' <;> linarith
      have hwin : 2 / 25 < cutBest H p →
          (∀ f : V → ℝ, (∀ i j, H.Adj i j → f i + f j ≤ 0) → ∑ i, p i * f i ≤ 0) ∧
          cutCost H (fun _ => false) p < 2 / 5 ∧
          2 * (∑ i, p i * (cutEnt H (fun _ => false) *ᵥ p) i ^ 2) + 2 / 25 < cutCost H (fun _ => false) p := by
        intro hr
        refine ⟨fun f hf => ?_, ?_⟩
        · have := low (p * f) 0 fun c _ => by
            have : 2 * (f ⬝ᵥ (p * cutEnt H c *ᵥ p)) ≤ 0 := by
              rw [E]
              refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
              unfold cutEnt
              split_ifs with h
              · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp.1 i) (by simpa using hp.1 j)) (hf i j h.1)
              · simp
            rw [show (p * f) ⬝ᵥ cutEnt H c *ᵥ p = f ⬝ᵥ (p * cutEnt H c *ᵥ p) by
              simp [dotProduct, mul_assoc, mul_left_comm]]
            linarith
          change ∑ i, p i * f i * cutBest H p ≤ 0 at this
          rw [← sum_mul] at this
          exact nonpos_of_mul_nonpos_left this (by linarith)
        · set D := cutEnt H (fun _ => false) *ᵥ p with hD
          have nb v : cutBest H p + 2 * (cutEnt H (fun _ => false) v ⬝ᵥ (p * D)) ≤
              cutCost H (fun _ => false) p := by
            rw [hD, E]
            refine (add_le_add_left (cutBest_le H (fun i => decide (H.Adj i v)) p) _).trans_eq ?_
            simp only [cutCost, dotProduct, mulVec, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            have tri (x : H.Adj i v) (y : H.Adj j v) (z : H.Adj i j) : False :=
              hmax.1 _ (is3Clique_triple_iff.2 ⟨z, x, y⟩)
            by_cases h : H.Adj i j <;> by_cases hi : H.Adj i v <;> by_cases hj : H.Adj j v <;>
              simp [cutEnt, h, hi, hj, H.adj_comm v] <;> exact (tri hi hj h).elim
          have h := sum_le_sum (s := univ) fun v _ => mul_le_mul_of_nonneg_left (nb v) (hp.1 v)
          simp only [mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul, mul_left_comm _ (2 : ℝ), ← mul_sum] at h
          change cutBest H p + 2 * (p ⬝ᵥ cutEnt H (fun _ => false) *ᵥ (p * D)) ≤
            cutCost H (fun _ => false) p at h
          rw [cut_symm] at h
          have hv := sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg (hp.1 i) (sq_nonneg (D i - 2 / 5))
          have e i : p i * (D i - 2 / 5) ^ 2 = p i * D i * D i - 4 / 5 * (p i * D i) + 4 / 25 * p i := by ring
          simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp.2] at hv
          change 0 ≤ (p * D) ⬝ᵥ D - 4 / 5 * cutCost H (fun _ => false) p + 4 / 25 * 1 at hv
          refine ⟨by linarith, ?_⟩
          simp only [sq, ← mul_assoc]
          change 2 * ((p * D) ⬝ᵥ D) + 2 / 25 < cutCost H (fun _ => false) p
          linarith
      exact ⟨V, _, H, p, hmax, hp, hpos, hbal, hrig, htw, hdeg, hwin, hb⟩
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      let S : Set V := {j | p j ≠ 0}
      have hsum : ∀ f : V → ℝ, (∀ j, p j = 0 → f j = 0) → ∑ j : S, f j = ∑ j, f j := fun f hf =>
        Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun j hj => hf j (by simpa [S] using hj))
          fun _ => rfl
      have hr : cutBest H p ≤ cutBest (H.induce S) (fun j => p j) := le_inf' _ _ fun c _ => by
        refine (cutBest_le H (Function.extend (↑) c fun _ => false) p).trans_eq ?_
        simp only [cutCost, mulVec, dotProduct]
        rw [← hsum _ fun j hj => by simp [hj]]
        refine sum_congr rfl fun j _ => congrArg (p j * ·) ?_
        rw [← hsum _ fun k hk => by simp [hk]]
        simp [cutEnt]
      obtain ⟨U, f, K, q, a, b, c, d, e, g, h', i', j⟩ :=
        ih _ (h ▸ Fintype.card_subtype_lt (x := i) fun k => k (hi.antisymm (hp.1 i)))
          S (H.induce S) (hmax.1.comap (Embedding.induce S).isContained) (fun j => p j)
          ⟨fun j => hp.1 j, (hsum _ fun _ => id).trans hp.2⟩ rfl
      exact ⟨U, f, K, q, a, b, c, d, e, g, h', i', (hb.trans hr).trans j⟩

end
