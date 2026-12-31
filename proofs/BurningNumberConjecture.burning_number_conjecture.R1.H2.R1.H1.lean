import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1
import Mathlib

/-!
A tree on `k²` vertices and of diameter at most `2k` burns in `k` rounds.
Root it at a midpoint of a diameter. If the outermost level has fewer than `k`
vertices, burn the root and then those vertices individually. Otherwise the first
`k-1` non-root levels contain fewer than `k(k-1)` vertices.

The counting lemma selects one ancestor at each of `h` levels whenever their
combined size is less than `h(h+1)`. If deleting any first-level branch failed,
sum the lower bounds for the remaining levels over the deleted branches.
Each later vertex is counted in every branch deletion except its own.
The selected ancestors reach the last two levels in time, and the first fire
covers the interior.

This proves the bounded-diameter step of OMA reduction #231310 for the
Bonato–Janssen–Roshanbin burning number conjecture.
-/

section
open Finset SimpleGraph BurningNumberConjecture Classical

variable {V : Type} {G : SimpleGraph V}

theorem layer_selection [Nonempty V] (h : ℕ) (a : ℕ → V → V) (U : Finset V)
    (coherent : ∀ x ∈ U, ∀ y ∈ U, ∀ i j, i ≤ j → j < h → a j x = a j y → a i x = a i y)
    (small : ∑ j ∈ range h, #(U.image (a j)) < h*(h+1)) :
    ∃ c : ℕ → V, ∀ x ∈ U, ∃ i < h, a i x = c i := by
  induction h generalizing U a with
  | zero => simp at small
  | succ h ih =>
    rw [sum_range_succ'] at small
    set B := U.image (a 0)
    by_cases hb : #B ≤ 1
    · obtain ⟨v,hv⟩ := card_le_one_iff_subset_singleton.1 hb
      exact ⟨fun _ => v,fun x hx => ⟨0,h.succ_pos,mem_singleton.1 (hv (mem_image_of_mem _ hx))⟩⟩
    have key : ∃ b ∈ B, ∑ j ∈ range h, #(image (a (j+1)) {x ∈ U | a 0 x ≠ b}) < h*(h+1) := by
      by_contra! big
      have h1 : ∑ b ∈ B, (h*(h+1) + ∑ j ∈ range h, #(image (a (j+1)) {x ∈ U | a 0 x = b})) ≤
          ∑ _b ∈ B, ∑ j ∈ range h, #(U.image (a (j+1))) :=
        sum_le_sum fun b hb => (Nat.add_le_add_right (big b hb) _).trans <|
          sum_add_distrib.symm.trans_le <| sum_le_sum fun j hj => by
            rw [← card_union_of_disjoint,← image_union,union_comm,filter_union_filter_not_eq]
            simp only [disjoint_iff_ne,forall_mem_image,mem_filter]
            rintro x ⟨hx,ne⟩ y ⟨hy,rfl⟩ e
            exact ne (coherent x hx y hy 0 (j+1) (by omega) (by simp at hj; omega) e)
      have h2 : ∑ j ∈ range h, #(U.image (a (j+1))) ≤
          ∑ b ∈ B, ∑ j ∈ range h, #(image (a (j+1)) {x ∈ U | a 0 x = b}) := by
        rw [sum_comm]
        refine sum_le_sum fun j _ => le_of_eq_of_le ?_ card_biUnion_le
        rw [← biUnion_image,image_biUnion_filter_eq]
      obtain ⟨d,hd⟩ : ∃ d, #B = d+1 := ⟨#B-1,by omega⟩
      simp only [sum_add_distrib,sum_const,smul_eq_mul,hd] at h1 small hb
      nlinarith [two_mul_le_add_sq d h,two_mul_le_add_sq d (h+1),Nat.mul_le_mul_left d small]
    obtain ⟨b,_,tiny⟩ := key
    obtain ⟨c,hc⟩ := ih (fun j => a (j+1)) _ (fun x hx y hy i j le _ =>
      coherent x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 (i+1) (j+1) (by omega) (by omega)) tiny
    refine ⟨fun i => Nat.casesOn i b c,fun x hx => ?_⟩
    by_cases eq : a 0 x = b
    · exact ⟨0,h.succ_pos,eq⟩
    · obtain ⟨i,hi,hit⟩ := hc x (mem_filter.2 ⟨hx,eq⟩)
      exact ⟨i+1,by omega,hit⟩

theorem geod_depth {d x : V} (p : G.Walk d x) (geo : p.length = G.dist d x) {i : ℕ}
    (hi : i ≤ p.length) : G.dist d (p.getVert i) = i ∧ G.dist (p.getVert i) x = p.length - i := by
  rw [← length_eq_dist_of_subwalk geo (p.isSubwalk_take i),
    ← length_eq_dist_of_subwalk geo (p.isSubwalk_drop i)]
  simpa

theorem geod_mem {x a z : V} (p : G.Walk x a) (geo : p.length = G.dist x a) (mem : z ∈ p.support) :
    G.dist x z + G.dist z a = G.dist x a := by
  obtain ⟨i,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.1 mem
  have := geod_depth p geo le
  omega

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1.H1 := by
  intro k V _ T tr size hk _ _ diam
  have := tr.connected.nonempty
  obtain _|h := k
  · omega
  choose path ispath len using tr.connected.exists_path_of_dist
  obtain ⟨a,b,hdiam⟩ := T.exists_dist_eq_diam
  have ⟨lc,rc⟩ := geod_depth (path a b) (len a b) (i := T.diam/2) (by have := len a b; omega)
  set root := (path a b).getVert (T.diam/2)
  have height (x) : T.dist root x ≤ h+1 := by
    have mem : root ∈ ((path x a).reverse.append (path x b)).support := by
      apply Walk.support_bypass_subset_support
      rw [(tr.existsUnique_path a b).unique (Walk.bypass_isPath _) (ispath a b)]
      exact Walk.getVert_mem_support _ _
    simp [Walk.mem_support_append_iff] at mem
    have bound (v) : T.dist x v ≤ T.diam := dist_le_diam (connected_iff_ediam_ne_top.1 tr.connected)
    have := bound a
    have := bound b
    have := T.dist_comm (u := a) (v := root)
    have := len a b
    rw [T.dist_comm]
    rcases mem with m | m
    exacts [by have := geod_mem _ (len x a) m; omega,by have := geod_mem _ (len x b) m; omega]
  let F : Finset V := {v | T.dist root v = h+1}
  by_cases few : #F ≤ h
  · refine Nat.sInf_le ⟨fun i => (root :: F.toList).getD i root,fun x => ?_⟩
    by_cases hx : T.dist root x ≤ h
    · exact ⟨0,tr.connected _ _,by simpa using Nat.lt_succ_of_le hx⟩
    · have := height x
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (mem_toList.2 (show x ∈ F by simp [F]; omega))
      have : i < h := by simp at hi; omega
      refine ⟨⟨i+1,by omega⟩,tr.connected _ _,?_⟩
      simp [List.getElem?_eq_getElem hi,this]
  let U : Finset V := {v | T.dist root v = h}
  let f (j : ℕ) (x : V) := (path root x).getVert (j+1)
  have depth {x j} (hx : x ∈ U) (hj : j < h) :
      T.dist root (f j x) = j+1 ∧ T.dist (f j x) x = h-(j+1) := by
    have e := (len root x).trans (mem_filter.1 hx).2
    simpa only [f,e] using geod_depth _ (len root x) (i := j+1) (by omega)
  obtain ⟨c,hit⟩ := layer_selection h f U (fun x _ y _ i j le _ eq => by
    have key (z) : f i z = (path root (f j z)).getVert (i+1) := by
      rw [(tr.existsUnique_path _ _).unique (ispath root (f j z)) ((ispath root z).take (j+1))]
      simp [f,le]
    rw [key x,key y,eq]) (by
    have h1 : ∑ j ∈ range h, #(U.image (f j)) ≤ ∑ j ∈ range h, #{v | T.dist root v = j+1} :=
      sum_le_sum fun j hj => card_le_card <| image_subset_iff.2 fun x hx => by
        simpa using (depth hx (mem_range.1 hj)).1
    have h2 := (sum_card_fiberwise_eq_card_filter univ (range (h+2)) (T.dist root)).trans_le
      (card_filter_le _ _)
    rw [sum_range_succ,sum_range_succ',card_univ] at h2
    have : 0 < #{v | T.dist root v = 0} := card_pos.2 ⟨root,by simp⟩
    simp [F] at few
    nlinarith)
  let fire (i : Fin (h+1)) := if T.dist root (c i) = i+1 then c i else root
  refine Nat.sInf_le ⟨fire,fun v => ?_⟩
  by_cases short : T.dist root v < h
  · have : T.dist (fire 0) root ≤ 1 := by
      rw [dist_comm]
      dsimp [fire]
      split_ifs <;> simp [*]
    have := tr.connected.dist_triangle (u := fire 0) (v := root) (w := v)
    exact ⟨0,tr.connected _ _,by simp; omega⟩
  · have := height v
    have := len root v
    have ⟨du,uv⟩ := geod_depth _ (len root v) (i := h) (by omega)
    generalize (path root v).getVert h = u at du uv
    have hu : u ∈ U := by simpa [U]
    obtain ⟨i,hi,eq⟩ := hit u hu
    have ⟨d1,d2⟩ := depth hu hi
    have := tr.connected.dist_triangle (u := f i u) (v := u) (w := v)
    refine ⟨⟨i,by omega⟩,tr.connected _ _,?_⟩
    simp [fire,← eq,d1]
    omega

end
