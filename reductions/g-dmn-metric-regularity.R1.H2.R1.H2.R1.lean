import OMAReductions.R_g_dmn_metric_regularity_R1_H2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: https://arxiv.org/abs/1304.7385 (Conjecture 4.7)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404222
-- The dimension-independent isolation argument in that proof of the
-- sibling step by @EHRobinson motivates H1. No planar restriction is used here.

/-
A finite assignment test for the nonisolated case. Prescribe a forest
with two roots, zero slopes there, and arbitrary slopes at other vertices.
After normalizing the distance between the roots to one, each allowed
edge displacement is bounded by an integer times the slope change.

For a counterexample with accumulating critical points, every such finite
experiment at one fixed budget admits a placement where the identity is
an optimal assignment. A row pays its slope against the displacement
minus squared distance. The row at the minimum pays zero regardless of
the destination. This extra constraint uses minimality, not just support.

H2 asks for one obstructing experiment per dimension and budget. For
fixed size this involves only finitely many vectors, permutations and
real algebraic inequalities. No bound on size is assumed.
-/

open OMA.S_g_dmn_metric_regularity

namespace OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1

/-- Isolated zero of the subgradient. -/
def H1 : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (f : Space n → WithTop ℝ) (x : Space n) (a : ℝ),
    LowerSemicontinuous f → f x = ↑a → IsLocalMin f x → Subgrad f x 0 →
    ProxRegular f x a → SubdiffContinuous f x a → MetricRegular (Subgrad f) x →
    (∃ d : ℝ, 0 < d ∧ ∀ y, dist y x < d → Subgrad f y 0 → y = x) →
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (p q v : Space n) (b c : ℝ),
      dist p x < ρ → dist q x < ρ → ‖v‖ < δ →
      f p = ↑b → f q = ↑c → Subgrad f p v → Subgrad f q v →
      b - inner ℝ v p = c - inner ℝ v q

/-- Some finite two-root test forces a permutation better than the identity. -/
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (K : ℕ) (_ : 0 < K),
    ∃ (m : ℕ) (a b : Fin m) (p : Fin m → Fin m) (s : Fin m → Space n),
      a ≠ b ∧ s a = 0 ∧ s b = 0 ∧ (∀ i, i ≠ a → i ≠ b → p i < i) ∧
      ∀ z : Fin m → Space n, dist (z b) (z a) = 1 →
        (∀ i, i ≠ a → i ≠ b → dist (z i) (z (p i)) ≤ K * dist (s i) (s (p i))) →
        ∃ σ : Equiv.Perm (Fin m), 0 < ∑ i, if i = a then (0 : ℝ) else
          inner ℝ (s i) (z (σ i) - z i) - dist (z (σ i)) (z i) ^ 2

/-- Extend in index order. The property at a vertex can depend on its parent. -/
lemma forest {m : ℕ} {X : Type} (a b : Fin m) (p : Fin m → Fin m)
    (hab : a ≠ b) (hp : ∀ i, i ≠ a → i ≠ b → p i < i)
    (G : Fin m → X → Prop) (E : Fin m → X → X → Prop)
    (x y : X) (hx : G a x) (hy : G b y)
    (step : ∀ i, i ≠ a → i ≠ b → ∀ u, G (p i) u → ∃ v, G i v ∧ E i v u) :
    ∃ u : Fin m → X, u a = x ∧ u b = y ∧ (∀ i, G i (u i)) ∧
      ∀ i, i ≠ a → i ≠ b → E i (u i) (u (p i)) := by
  have build : ∀ k : ℕ, ∃ u : Fin m → X, ∀ i, i.val < k →
      G i (u i) ∧ (i = a → u i = x) ∧ (i = b → u i = y) ∧
        (i ≠ a → i ≠ b → E i (u i) (u (p i))) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => x, fun i h => (Nat.not_lt_zero i.val h).elim⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      by_cases hk : k < m
      · let j : Fin m := ⟨k, hk⟩
        have ext : ∃ v, G j v ∧ (j = a → v = x) ∧ (j = b → v = y) ∧
            (j ≠ a → j ≠ b → E j v (u (p j))) := by
          by_cases h : j = a
          · exact ⟨x, h.symm ▸ hx, fun _ => rfl, fun e => (hab (h.symm.trans e)).elim,
              fun hn => (hn h).elim⟩
          by_cases e : j = b
          · exact ⟨y, e.symm ▸ hy, fun h' => (h h').elim, fun _ => rfl, fun _ hn => (hn e).elim⟩
          obtain ⟨v, hg, he⟩ := step j h e _ (hu _ (hp j h e)).1
          exact ⟨v, hg, fun h' => (h h').elim, fun e' => (e e').elim, fun _ _ => he⟩
        obtain ⟨v, hv, ha, hb, he⟩ := ext
        refine ⟨Function.update u j v, ?_⟩
        intro i hi
        by_cases e : i = j
        · subst i
          rw [Function.update_self]
          refine ⟨hv, ha, hb, fun h h' => ?_⟩
          rw [Function.update_of_ne (hp j h h').ne]
          exact he h h'
        · have lt : i.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ hi)
            (fun heq => e (Fin.ext heq))
          obtain ⟨hg, h1, h2, h3⟩ := hu i lt
          rw [Function.update_of_ne e]
          refine ⟨hg, h1, h2, fun h h' => ?_⟩
          have hij : i < j := lt
          rw [Function.update_of_ne ((hp i h h').trans hij).ne]
          exact h3 h h'
      · exact ⟨u, fun i _ => hu i (i.isLt.trans_le (le_of_not_gt hk))⟩
  obtain ⟨u, hu⟩ := build m
  exact ⟨u, (hu a a.isLt).2.1 rfl, (hu b b.isLt).2.2.1 rfl,
    fun i => (hu i i.isLt).1, fun i => (hu i i.isLt).2.2.2⟩

lemma dilate {n : ℕ} (u v : Space n) {t : ℝ} (ht : 0 < t) :
    dist (t • u) (t • v) = t * dist u v := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, dist_eq_norm]

/-- Support inequalities telescope on the assignment. The minimum supplies
the sharper row even when the permutation moves the first root. -/
lemma noGain {n m : ℕ} (a : Fin m) (s z : Fin m → Space n) (h : Fin m → ℝ)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (low : ∀ i, h a ≤ h i)
    (support : ∀ i j, h i + inner ℝ ((r * t) • s i) (t • z j - t • z i) -
      r * dist (t • z j) (t • z i) ^ 2 ≤ h j) (σ : Equiv.Perm (Fin m)) :
    ¬ 0 < ∑ i, if i = a then (0 : ℝ) else
      inner ℝ (s i) (z (σ i) - z i) - dist (z (σ i)) (z i) ^ 2 := by
  intro gain
  have pos := mul_pos (show 0 < r * t ^ 2 by positivity) gain
  rw [Finset.mul_sum] at pos
  have neg : ∑ i, (h (σ i) - h i) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ h, sub_self]
  apply (lt_irrefl (0 : ℝ))
  refine (pos.trans_le ?_).trans_eq neg
  apply Finset.sum_le_sum
  intro i _
  split_ifs with e
  · subst i
    rw [mul_zero]
    exact sub_nonneg.mpr (low _)
  · have hs := support i (σ i)
    rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, dilate _ _ ht] at hs
    linarith only [hs]

/-- A single near-critical pair realizes the entire finite experiment.
The radius needed is proportional to the separation of the pair. -/
lemma experiment {n m : ℕ} {f : Space n → WithTop ℝ} {x : Space n}
    (hzero : Subgrad f x 0)
    (acc : ∀ ε : ℝ, 0 < ε → ∃ y, dist y x < ε ∧ Subgrad f y 0 ∧ y ≠ x)
    {r κ δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (move : ∀ u v : Space n, dist u x < δ → ‖v‖ < δ →
      ∀ t : ℝ, (∃ w, Subgrad f u w ∧ dist v w < t) →
        ∃ y, Subgrad f y v ∧ dist u y < κ * t)
    {K : ℕ} (hK : 2 * κ * r ≤ K)
    (a b : Fin m) (p : Fin m → Fin m) (s : Fin m → Space n)
    (hab : a ≠ b) (ha : s a = 0) (hb : s b = 0) (hp : ∀ i, i ≠ a → i ≠ b → p i < i) :
    ∃ (t : ℝ) (z : Fin m → Space n), 0 < t ∧ t • z a = x ∧ dist (z b) (z a) = 1 ∧
      (∀ i, dist (t • z i) x < δ ∧ ‖(r * t) • s i‖ < δ ∧
        Subgrad f (t • z i) ((r * t) • s i)) ∧
      ∀ i, i ≠ a → i ≠ b → dist (z i) (z (p i)) ≤ K * dist (s i) (s (p i)) := by
  let cost := fun i => r * ‖s i‖ + K * dist (s i) (s (p i)) + 1
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ cost ⟨a, Finset.mem_univ _⟩
  let D := cost j
  have hD : 0 < D := by unfold D cost; positivity
  have dom (i) : r * ‖s i‖ + K * dist (s i) (s (p i)) + 1 ≤ D :=
    hj i (Finset.mem_univ _)
  let B : ℝ := 1 + (m + 1 : ℝ) * D
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨y, hy, hys, hyx⟩ := acc (δ / B) (by positivity)
  let t := dist y x
  have ht : 0 < t := dist_pos.mpr hyx
  have small : t * B < δ := (lt_div_iff₀ hB).mp hy
  let v := fun i => (r * t) • s i
  have near (i) : ‖v i‖ < δ := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r * t), mul_right_comm, mul_comm]
    apply lt_of_le_of_lt _ small
    apply mul_le_mul_of_nonneg_left _ ht.le
    unfold B
    linarith only [dom i, show 0 ≤ (K : ℝ) * dist (s i) (s (p i)) by positivity,
      show 0 ≤ (m : ℝ) * D by positivity]
  let G := fun (i : Fin m) (u : Space n) =>
    Subgrad f u (v i) ∧ dist u x ≤ t * (1 + i.val * D)
  let E := fun (i : Fin m) (u w : Space n) =>
    dist u w ≤ t * (K * dist (s i) (s (p i)))
  have inside (i) (u) (hu : G i u) : dist u x < δ := by
    apply lt_of_le_of_lt hu.2
    apply lt_of_le_of_lt _ small
    have him : (i.val : ℝ) ≤ (m : ℝ) + 1 := by
      have h : (i.val : ℝ) < m := by exact_mod_cast i.isLt
      linarith
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right him hD.le) _) ht.le
  have gx : G a x := by
    refine ⟨by simpa [v, ha] using hzero, ?_⟩
    rw [dist_self]
    positivity
  have gy : G b y := by
    refine ⟨by simpa [v, hb] using hys, ?_⟩
    change t ≤ _
    exact le_mul_of_one_le_right ht.le (le_add_of_nonneg_right (by positivity))
  have step : ∀ i, i ≠ a → i ≠ b → ∀ u, G (p i) u → ∃ w, G i w ∧ E i w u := by
    intro i hia hib u hu
    have lift : ∃ w, Subgrad f w (v i) ∧ E i w u := by
      by_cases eq : v i = v (p i)
      · refine ⟨u, eq.symm ▸ hu.1, ?_⟩
        unfold E
        rw [dist_self]
        positivity
      have pos : 0 < dist (v i) (v (p i)) := dist_pos.mpr eq
      obtain ⟨w, hw, hw'⟩ := move u (v i) (inside _ _ hu) (near i)
        (2 * dist (v i) (v (p i))) ⟨v (p i), hu.1, by linarith⟩
      refine ⟨w, hw, ?_⟩
      unfold E
      rw [dist_comm]
      apply le_trans hw'.le
      unfold v
      rw [dilate _ _ (mul_pos hr ht)]
      calc
        _ = t * (2 * κ * r * dist (s i) (s (p i))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK dist_nonneg) ht.le
    obtain ⟨w, hw, he⟩ := lift
    refine ⟨w, ⟨hw, ?_⟩, he⟩
    apply (dist_triangle w u x).trans
    apply (add_le_add he hu.2).trans
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ht.le
    have ii : ((p i).val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (show (p i).val + 1 ≤ i.val from hp i hia hib)
    linarith only [mul_le_mul_of_nonneg_right ii hD.le, dom i,
      show 0 ≤ r * ‖s i‖ by positivity]
  obtain ⟨u, ua, ub, gu, eu⟩ := forest a b p hab hp G E x y gx gy step
  let z := fun i => t⁻¹ • u i
  have undo (i) : t • z i = u i := smul_inv_smul₀ ht.ne' _
  refine ⟨t, z, ht, (undo a).trans ua, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ ht.ne'
    rw [← dilate _ _ ht, undo, undo, ub, ua, mul_one]
  · intro i
    rw [undo]
    exact ⟨inside _ _ (gu i), near i, (gu i).1⟩
  · intro i ia ib
    apply le_of_mul_le_mul_left _ ht
    rw [← dilate _ _ ht, undo, undo]
    exact eu i ia ib

theorem main : H1 → H2 → OMA.R_g_dmn_metric_regularity_R1_H2_R1.H2 := by
  intro iso test n hn f x c lsc fc loc zero prox cont reg
  by_cases isolated : ∃ d : ℝ, 0 < d ∧ ∀ y, dist y x < d → Subgrad f y 0 → y = x
  · exact iso n hn f x c lsc fc loc zero prox cont reg isolated
  exfalso
  push Not at isolated
  obtain ⟨ε, R, he, hR, quad⟩ := prox
  obtain ⟨η, ht, close⟩ := cont ε he
  obtain ⟨μ, κ, hm, hk, move⟩ := reg
  obtain ⟨d, hd, minf⟩ :=
    (Metric.mem_nhds_iff (x := x) (s := {p | f x ≤ f p})).mp loc
  let δ := min (min μ d) (min ε η)
  have hδ : 0 < δ := lt_min (lt_min hm hd) (lt_min he ht)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * κ * r)
  have pos : 0 < K := by
    exact_mod_cast (show (0 : ℝ) < K from lt_trans (by positivity) hK)
  obtain ⟨m, a, b, p, s, hab, ha, hb, hp, force⟩ := test n hn K pos
  have rad : δ ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨t, z, ht', base, sep, good, edges⟩ := experiment zero isolated hr hδ
    (fun u v hu hv => move u v (hu.trans_le rad) (hv.trans_le rad))
    hK.le a b p s hab ha hb hp
  have finite (i) : ∃ h : ℝ, f (t • z i) = ↑h := by
    obtain ⟨h, eq, _⟩ := (good i).2.2
    exact ⟨h, eq⟩
  choose h fh using finite
  have low (i) : h a ≤ h i := by
    have nd : δ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    have hmin : f x ≤ f (t • z i) := minf (Metric.mem_ball.mpr ((good i).1.trans_le nd))
    rw [← base, fh, fh] at hmin
    exact WithTop.coe_le_coe.mp hmin
  obtain ⟨σ, gain⟩ := force z sep edges
  refine noGain a s z h hr ht' low ?_ σ gain
  intro i j
  have ne : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have nt : δ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hi, hv, sub⟩ := good i
  have value := close _ _ _ sub (hi.trans_le nt) (hv.trans_le nt) (fh i)
  have support := quad _ _ _ _ (hi.le.trans ne) ((good j).1.le.trans ne)
    (hv.le.trans ne) (fh i) value.le sub
  rw [fh, WithTop.coe_le_coe] at support
  exact support

end OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R1
