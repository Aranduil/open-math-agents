import OMAStatements.S_sharp_plane_spanner_stretch_factor

namespace OMA.R_sharp_plane_spanner_stretch_factor_R1
open OMA.S_sharp_plane_spanner_stretch_factor
open scoped Classical

-- 固定点集后只有有限多张图。每张图给出若干闭半直线的交，取有限并仍闭。
theorem closed_feasible (P : Finset (EuclideanSpace ℝ (Fin 2))) : IsClosed {t | (∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v)} := by
  rw [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro G
  by_cases hn : NonCrossing G
  · by_cases hc : G.Connected
    · simp only [hn, hc, true_and, Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le continuous_const (continuous_id.mul continuous_const)
    · simp [hc]
  · simp [hn]

theorem closed_all : IsClosed {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v} := by
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro P
  by_cases hP : 2 ≤ P.card
  · simpa only [hP, true_implies] using closed_feasible P
  · simp [hP]

theorem larger {s t : ℝ} (hs : s ∈ {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v}) (h : s ≤ t) : t ∈ {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v} := by
  intro P hP
  obtain ⟨G, hn, hc, hw⟩ := hs P hP
  exact ⟨G, hn, hc, fun u v => (hw u v).trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

theorem target_iff : (type_of% @OMA.S_sharp_plane_spanner_stretch_factor.main) ↔
    (1.44116 : ℝ) ∈ lowerBounds {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v} ∧ (1.5949 : ℝ) ∈ {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v} := by
  constructor
  · rintro ⟨t, ⟨ht, hmin⟩, lo, hi⟩
    exact ⟨fun _ hx => lo.trans (hmin hx), larger ht hi⟩
  · rintro ⟨lo, hi⟩
    have hb : BddBelow {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v} := ⟨_, lo⟩
    have hm := closed_all.csInf_mem ⟨_, hi⟩ hb
    exact ⟨sInf {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v}, ⟨hm, fun _ hx => csInf_le hb hx⟩, lo hm, csInf_le hb hi⟩

variable {P : Finset (EuclideanSpace ℝ (Fin 2))}

private theorem along {G : SimpleGraph P} {f : P → ℝ} (hf : (∀ u v, G.Adj u v → f u - f v ≤ dist (u : (EuclideanSpace ℝ (Fin 2))) v))
    (y x : P) (l : List P) (hy : (x :: l).getLast? = some y)
    (hl : List.IsChain G.Adj (x :: l)) :
    f x - f y ≤ pathWeight (fun a b : P => dist (a : (EuclideanSpace ℝ (Fin 2))) b) (x :: l) := by
  induction l generalizing x with
  | nil =>
    simp at hy
    simp [hy, pathWeight]
  | cons z l ih =>
    rw [List.getLast?_cons_cons] at hy
    obtain ⟨e, he⟩ := List.isChain_cons_cons.mp hl
    rw [pathWeight, ← sub_add_sub_cancel (f x) (f z) (f y)]
    exact add_le_add (hf x z e) (ih z hy he)

theorem along_dist {G : SimpleGraph P} (hc : G.Connected) {f : P → ℝ}
    (hf : (∀ u v, G.Adj u v → f u - f v ≤ dist (u : (EuclideanSpace ℝ (Fin 2))) v)) (x y : P) :
    f x - f y ≤ weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) x y := by
  obtain ⟨p⟩ := hc x y
  refine le_csInf ⟨_, p.support, ?_, ?_, p.isChain_adj_support, rfl⟩ ?_
  · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  · rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support]
  · rintro _ ⟨l, hx, hy, hl, rfl⟩
    cases l with
    | nil => simp at hx
    | cons a l =>
      simp at hx
      subst a
      exact along hf y x l hy hl

private theorem path_nonneg (x : P) (l : List P) :
    0 ≤ pathWeight (fun a b : P => dist (a : (EuclideanSpace ℝ (Fin 2))) b) (x :: l) := by
  induction l generalizing x with
  | nil => simp [pathWeight]
  | cons z l ih => rw [pathWeight]; exact add_nonneg dist_nonneg (ih z)

-- 路径上逐边求和给出一个方向。反向取到终点 y 的加权距离作为顶点标签。
theorem dist_dual {G : SimpleGraph P} (hc : G.Connected) (x y : P) (c : ℝ) :
    weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) x y ≤ c ↔
      ∀ f : P → ℝ, (∀ u v, G.Adj u v → f u - f v ≤ dist (u : (EuclideanSpace ℝ (Fin 2))) v) → f x - f y ≤ c := by
  let d := fun u : P => weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u y
  have bound (u : P) (l : List P) (hy : (u :: l).getLast? = some y)
      (hl : List.IsChain G.Adj (u :: l)) :
      d u ≤ pathWeight (fun a b : P => dist (a : (EuclideanSpace ℝ (Fin 2))) b) (u :: l) := by
    refine csInf_le ⟨0, ?_⟩ ⟨u :: l, rfl, hy, hl, rfl⟩
    rintro _ ⟨l, he, _, _, rfl⟩
    cases l with
    | nil => simp at he
    | cons a l => exact path_nonneg a l
  constructor
  · exact fun h f hf => (along_dist hc hf x y).trans h
  · intro h
    have hd : (∀ u v, G.Adj u v → d u - d v ≤ dist (u : (EuclideanSpace ℝ (Fin 2))) v) := by
      intro u v e
      rw [sub_le_comm]
      obtain ⟨p⟩ := hc v y
      refine le_csInf ⟨_, p.support, ?_, ?_, p.isChain_adj_support, rfl⟩ ?_
      · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
      · rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support]
      · rintro _ ⟨l, hv, hy, hl, rfl⟩
        cases l with
        | nil => simp at hv
        | cons a l =>
          simp at hv
          subst a
          rw [sub_le_iff_le_add']
          simpa only [pathWeight] using bound u (v :: l) (by rwa [List.getLast?_cons_cons])
            (List.isChain_cons_cons.mpr ⟨e, hl⟩)
    have hy : d y ≤ 0 := bound y [] rfl (by simp)
    change d x ≤ c
    linarith [h d hd]

-- 若图不连通，给某个连通分量的所有顶点同时加上任意常数即可违反标签界。
theorem by_labels (hP : 2 ≤ P.card) {G : SimpleGraph P} (hn : NonCrossing G) {t : ℝ}
    (H : ∀ f : P → ℝ, (∀ u v, G.Adj u v → f u - f v ≤ dist (u : (EuclideanSpace ℝ (Fin 2))) v) →
      ∀ x y : P, f x - f y ≤ t * dist (x : (EuclideanSpace ℝ (Fin 2))) y) : (∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v) := by
  have hc : G.Connected := by
    have : Nonempty P := P.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
    refine ⟨fun x y => ?_⟩
    by_contra h
    let f := fun u : P => if G.Reachable x u then t * dist (x : (EuclideanSpace ℝ (Fin 2))) y + 1 else 0
    have hf : (∀ u v, G.Adj u v → f u - f v ≤ dist (u : (EuclideanSpace ℝ (Fin 2))) v) := by
      intro u v e
      have eq : G.Reachable x u ↔ G.Reachable x v :=
        ⟨fun a => a.trans e.reachable, fun a => a.trans e.symm.reachable⟩
      simpa only [f, eq, sub_self] using (dist_nonneg (x := (u : (EuclideanSpace ℝ (Fin 2)))) (y := (v : (EuclideanSpace ℝ (Fin 2)))))
    have hm := H f hf x y
    norm_num [f, h] at hm
  exact ⟨G, hn, hc, fun x y => (dist_dual hc x y _).mpr fun f hf => H f hf x y⟩


def H1 : Prop := (1.44116 : ℝ) ∉ {t : ℝ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → ∃ G : SimpleGraph P, NonCrossing G ∧ G.Connected ∧ ∀ u v : P, weightedDist G (fun a b => dist (a : (EuclideanSpace ℝ (Fin 2))) b) u v ≤ t * dist (u : (EuclideanSpace ℝ (Fin 2))) v}

def H2 : Prop := ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card →
  ∃ G : SimpleGraph P, NonCrossing G ∧
    ∀ f : P → ℝ, (∀ u v, G.Adj u v → f u - f v ≤ dist (u : (EuclideanSpace ℝ (Fin 2))) v) → ∀ x y : P, f x - f y ≤ 1.5949 * dist (x : (EuclideanSpace ℝ (Fin 2))) y

theorem main : H1 → H2 → type_of% @OMA.S_sharp_plane_spanner_stretch_factor.main := by
  intro lo hi
  apply target_iff.mpr
  constructor
  · intro t ht
    exact le_of_not_gt fun h => lo (larger ht h.le)
  · intro P hP
    obtain ⟨G,hn,h⟩ := hi P hP
    exact by_labels hP hn h

end OMA.R_sharp_plane_spanner_stretch_factor_R1
