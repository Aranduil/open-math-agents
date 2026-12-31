import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Eliminates order Fintype.card V = 6 algebraically via L x R non-twin separation,
global degree-product cancellation on the 4-vertex core, and stabilizer loss-minimality.
-/

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1_H2
open SimpleGraph Finset
open scoped Classical

section Helpers
variable {V : Type} [Fintype V] [DecidableEq V]

private def mkJ (G : SimpleGraph V) (u : V) (t : Equiv.Perm V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ G.Adj u (t y)))

omit [Fintype V] [DecidableEq V] in
private lemma mkJ_adj_off (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {x y : V} (hx : x ≠ u) (hy : y ≠ u) :
    (mkJ G u t).Adj x y ↔ G.Adj x y := by
  simp only [mkJ, fromRel_adj, hx, hy]
  have sy := G.adj_comm x y
  have hne := fun h : G.Adj x y => h.ne
  tauto

omit [Fintype V] [DecidableEq V] in
private lemma mkJ_adj_u (G : SimpleGraph V) (u : V) (t : Equiv.Perm V)
    {y : V} (hy : y ≠ u) :
    (mkJ G u t).Adj u y ↔ G.Adj u (t y) := by
  simp [mkJ, fromRel_adj, hy, hy.symm]

private lemma deg_on_six (K : SimpleGraph V) {u v x₀ y₀ w₀ z₀ : V}
    (huniv : (univ : Finset V) = {u, v, x₀, y₀, w₀, z₀})
    (hu : u ∉ ({v, x₀, y₀, w₀, z₀} : Finset V))
    (hv : v ∉ ({x₀, y₀, w₀, z₀} : Finset V))
    (hx : x₀ ∉ ({y₀, w₀, z₀} : Finset V))
    (hy : y₀ ∉ ({w₀, z₀} : Finset V))
    (hwz : w₀ ≠ z₀) (a : V) :
    K.degree a =
      (if K.Adj a u then 1 else 0) + (if K.Adj a v then 1 else 0) +
      (if K.Adj a x₀ then 1 else 0) + (if K.Adj a y₀ then 1 else 0) +
      (if K.Adj a w₀ then 1 else 0) + (if K.Adj a z₀ then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← Nat.cast_id (univ.filter _).card,
      ← sum_boole, huniv]
  rw [sum_insert hu, sum_insert hv, sum_insert hx, sum_insert hy, sum_pair hwz]
  omega

private lemma sum_on_six {u v x₀ y₀ w₀ z₀ : V}
    (huniv : (univ : Finset V) = {u, v, x₀, y₀, w₀, z₀})
    (hu : u ∉ ({v, x₀, y₀, w₀, z₀} : Finset V))
    (hv : v ∉ ({x₀, y₀, w₀, z₀} : Finset V))
    (hx : x₀ ∉ ({y₀, w₀, z₀} : Finset V))
    (hy : y₀ ∉ ({w₀, z₀} : Finset V))
    (hwz : w₀ ≠ z₀) (f : V → ℕ) :
    (∑ a : V, f a) = f u + f v + f x₀ + f y₀ + f w₀ + f z₀ := by
  rw [huniv, sum_insert hu, sum_insert hv, sum_insert hx, sum_insert hy, sum_pair hwz]
  omega

omit [Fintype V] [DecidableEq V] in
private lemma cross_of_eq {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (k1 k2 : ℕ) (hk : k1 = k2 + 1)
    (h1 : k1 = 1 + 0 + 0 + (if B_xy then 1 else 0) + (if A then 1 else 0) + (if B then 1 else 0))
    (h2 : k2 = 0 + 0 + (if B_xy then 1 else 0) + 0 + (if C then 1 else 0) + (if D then 1 else 0))
    (hdiff : ¬ (A ↔ C) ∨ ¬ (B ↔ D)) :
    (A ∧ ¬ B ∧ ¬ C ∧ D) ∨ (¬ A ∧ B ∧ C ∧ ¬ D) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
  by_cases hxy : B_xy <;>
  simp only [hA, hB, hC, hD, hxy, if_true, if_false, iff_true, iff_false, not_true, not_false_eq_true,
    or_self, or_true, true_or, and_self, and_true, and_false] at hk h1 h2 hdiff ⊢ <;>
  omega

private lemma double_swap_aut (G : SimpleGraph V) {u v x₀ y₀ w₀ z₀ : V}
    (huniv : (univ : Finset V) = {u, v, x₀, y₀, w₀, z₀})
    (hqx₀ : ¬ G.Adj v x₀) (hqy₀ : ¬ G.Adj v y₀) (hqw₀ : G.Adj v w₀) (hqz : G.Adj v z₀)
    (hcross : (G.Adj x₀ w₀ ∧ ¬ G.Adj x₀ z₀ ∧ ¬ G.Adj y₀ w₀ ∧ G.Adj y₀ z₀) ∨
      (¬ G.Adj x₀ w₀ ∧ G.Adj x₀ z₀ ∧ G.Adj y₀ w₀ ∧ ¬ G.Adj y₀ z₀))
    (e : Equiv.Perm V)
    (ev : e v = v) (ex : e x₀ = y₀) (ey : e y₀ = x₀) (ew : e w₀ = z₀) (ez : e z₀ = w₀)
    (i j : V) (hiu : i ≠ u) (hju : j ≠ u) :
    G.Adj (e i) (e j) ↔ G.Adj i j := by
  have hi : i = v ∨ i = x₀ ∨ i = y₀ ∨ i = w₀ ∨ i = z₀ := by
    have hm : i ∈ ({u, v, x₀, y₀, w₀, z₀} : Finset V) := huniv ▸ mem_univ i
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | hrest
    · exact absurd rfl hiu
    · exact hrest
  have hj : j = v ∨ j = x₀ ∨ j = y₀ ∨ j = w₀ ∨ j = z₀ := by
    have hm : j ∈ ({u, v, x₀, y₀, w₀, z₀} : Finset V) := huniv ▸ mem_univ j
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | hrest
    · exact absurd rfl hju
    · exact hrest
  have hqx₀' : ¬ G.Adj x₀ v := fun h => hqx₀ h.symm
  have hqy₀' : ¬ G.Adj y₀ v := fun h => hqy₀ h.symm
  have hqw₀' : G.Adj w₀ v := hqw₀.symm
  have hqz' : G.Adj z₀ v := hqz.symm
  rcases hcross with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
  · have c1' : G.Adj w₀ x₀ := c1.symm
    have c2' : ¬ G.Adj z₀ x₀ := fun h => c2 h.symm
    have c3' : ¬ G.Adj w₀ y₀ := fun h => c3 h.symm
    have c4' : G.Adj z₀ y₀ := c4.symm
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    simp only [ev, ex, ey, ew, ez, G.irrefl,
      hqx₀, hqy₀, hqw₀, hqz, hqx₀', hqy₀', hqw₀', hqz',
      c1, c2, c3, c4, c1', c2', c3', c4'] <;>
    first | exact Iff.rfl | exact G.adj_comm _ _
  · have c1' : ¬ G.Adj w₀ x₀ := fun h => c1 h.symm
    have c2' : G.Adj z₀ x₀ := c2.symm
    have c3' : G.Adj w₀ y₀ := c3.symm
    have c4' : ¬ G.Adj z₀ y₀ := fun h => c4 h.symm
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    simp only [ev, ex, ey, ew, ez, G.irrefl,
      hqx₀, hqy₀, hqw₀, hqz, hqx₀', hqy₀', hqw₀', hqz',
      c1, c2, c3, c4, c1', c2', c3', c4'] <;>
    first | exact Iff.rfl | exact G.adj_comm _ _

theorem refute_card_six
    (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (hcard6 : Fintype.card V = 6) (ne : u ≠ v)
    (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j))
    (best : ∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card ≤
        (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t (e x)))).card)
    (nonempty : ∃ x, G.Adj u x ∧ ¬ G.Adj u (t x))
    (hside : ∀ x, (G.Adj u x ∧ ¬ G.Adj u (t x)) ∨ (¬ G.Adj u x ∧ G.Adj u (t x)) → ¬ G.Adj v x)
    (hq_move : ∃ z, z ≠ u ∧ z ≠ v ∧ ¬ (G.Adj v (t z) ↔ G.Adj v z))
    (hprod : (∑ x : V, ∑ y : V, if G.Adj x y then G.degree x * G.degree y else 0) =
      (∑ x : V, ∑ y : V, if (mkJ G u t).Adj x y then (mkJ G u t).degree x * (mkJ G u t).degree y else 0))
    (hdegL : ∀ x : V, G.Adj u x ∧ ¬ G.Adj u (t x) → (mkJ G u t).degree x + 1 = G.degree x)
    (hdegR : ∀ y : V, ¬ G.Adj u y ∧ G.Adj u (t y) → (mkJ G u t).degree y = G.degree y + 1)
    (hdeg0 : ∀ z : V, ¬ (G.Adj u z ∧ ¬ G.Adj u (t z)) → ¬ (¬ G.Adj u z ∧ G.Adj u (t z)) →
      (mkJ G u t).degree z = G.degree z)
    (hbal : ∀ k : ℕ,
      (univ.filter (fun x => (G.Adj u x ∧ ¬ G.Adj u (t x)) ∧ G.degree x = k)).card =
      (univ.filter (fun y => (¬ G.Adj u y ∧ G.Adj u (t y)) ∧ (mkJ G u t).degree y = k)).card)
    (hnotwin : ∀ x y : V, (G.Adj u x ∧ ¬ G.Adj u (t x)) → (¬ G.Adj u y ∧ G.Adj u (t y)) →
      ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ ¬ (G.Adj x z ↔ G.Adj y z)) :
    False := by
  let P := G.Adj u
  let Q := G.Adj v
  let L := fun x => P x ∧ ¬ P (t x)
  let R := fun x => ¬ P x ∧ P (t x)
  let J := mkJ G u t
  obtain ⟨x₀, hx₀⟩ := nonempty
  have hposR : 0 < (univ.filter (fun y => R y ∧ J.degree y = G.degree x₀)).card := by
    rw [← hbal (G.degree x₀)]
    exact card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀, rfl⟩⟩
  obtain ⟨y₀, hy₀_mem⟩ := card_pos.mp hposR
  obtain ⟨hy₀, hdeg_yx⟩ := (mem_filter.mp hy₀_mem).2
  obtain ⟨z₁, hz₁u, hz₁v, hqz₁⟩ := hq_move
  have hw₀_ex : ∃ w₀ : V, w₀ ≠ u ∧ w₀ ≠ v ∧ Q w₀ := by
    by_cases hq : Q z₁
    · exact ⟨z₁, hz₁u, hz₁v, hq⟩
    · have hqtz : Q (t z₁) :=
        Classical.byContradiction fun hn => hqz₁ ⟨fun h => absurd h hn, fun h => absurd h hq⟩
      exact ⟨t z₁, fun e => hz₁u (t.injective (e.trans tu.symm)),
              fun e => hz₁v (t.injective (e.trans tv.symm)), hqtz⟩
  obtain ⟨w₀, hw₀u, hw₀v, hqw₀⟩ := hw₀_ex
  have hx₀u : x₀ ≠ u := hx₀.1.ne.symm
  have hx₀v : x₀ ≠ v := by rintro rfl; exact hx₀.2 (tv.symm ▸ hx₀.1)
  have hy₀u : y₀ ≠ u := fun e => G.irrefl (tu ▸ (e ▸ hy₀.2))
  have hy₀v : y₀ ≠ v := by rintro rfl; exact hy₀.1 (tv ▸ hy₀.2)
  have hxy : x₀ ≠ y₀ := fun e => hy₀.1 (e ▸ hx₀.1)
  have hqx₀ : ¬ Q x₀ := hside x₀ (Or.inl hx₀)
  have hqy₀ : ¬ Q y₀ := hside y₀ (Or.inr hy₀)
  have hwx : w₀ ≠ x₀ := fun e => hqx₀ (e ▸ hqw₀)
  have hwy : w₀ ≠ y₀ := fun e => hqy₀ (e ▸ hqw₀)
  let S5 : Finset V := {u, v, x₀, y₀, w₀}
  have hu_n : u ∉ ({v, x₀, y₀, w₀} : Finset V) := by
    simp [ne, hx₀u.symm, hy₀u.symm, hw₀u.symm]
  have hv_n : v ∉ ({x₀, y₀, w₀} : Finset V) := by
    simp [hx₀v.symm, hy₀v.symm, hw₀v.symm]
  have hx_n : x₀ ∉ ({y₀, w₀} : Finset V) := by
    simp [hxy, hwx.symm]
  have hS5_card : S5.card = 5 := by
    dsimp [S5]
    rw [card_insert_of_notMem hu_n, card_insert_of_notMem hv_n,
        card_insert_of_notMem hx_n, card_pair hwy.symm]
  have hcompl_card : (univ \ S5).card = 1 := by
    have h := card_sdiff_add_card_eq_card (subset_univ S5)
    rw [card_univ, hcard6, hS5_card] at h
    omega
  obtain ⟨z₀, hz₀_eq⟩ := card_eq_one.mp hcompl_card
  have hz₀_mem : z₀ ∈ univ \ S5 := hz₀_eq ▸ mem_singleton_self z₀
  have hz₀_not : z₀ ∉ S5 := (mem_sdiff.mp hz₀_mem).2
  have hzu : z₀ ≠ u := fun e => hz₀_not (by simp [S5, e])
  have hzv : z₀ ≠ v := fun e => hz₀_not (by simp [S5, e])
  have hzx : z₀ ≠ x₀ := fun e => hz₀_not (by simp [S5, e])
  have hzy : z₀ ≠ y₀ := fun e => hz₀_not (by simp [S5, e])
  have hzw : z₀ ≠ w₀ := fun e => hz₀_not (by simp [S5, e])
  have huniv : (univ : Finset V) = {u, v, x₀, y₀, w₀, z₀} := by
    ext a
    simp only [mem_univ, true_iff]
    by_cases ha : a ∈ S5
    · dsimp [S5] at ha
      simp only [mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · have ha' : a ∈ univ \ S5 := mem_sdiff.mpr ⟨mem_univ a, ha⟩
      rw [hz₀_eq, mem_singleton] at ha'
      simp [ha']
  have hu6 : u ∉ ({v, x₀, y₀, w₀, z₀} : Finset V) := by
    simp [ne, hx₀u.symm, hy₀u.symm, hw₀u.symm, hzu.symm]
  have hv6 : v ∉ ({x₀, y₀, w₀, z₀} : Finset V) := by
    simp [hx₀v.symm, hy₀v.symm, hw₀v.symm, hzv.symm]
  have hx6 : x₀ ∉ ({y₀, w₀, z₀} : Finset V) := by
    simp [hxy, hwx.symm, hzx.symm]
  have hy6 : y₀ ∉ ({w₀, z₀} : Finset V) := by
    simp [hwy.symm, hzy.symm]
  -- Show z₀ is neither in L nor in R (since |L| = |R| >= 1 and L, R subset {x₀, y₀, z₀} disjoint)
  have hcard_p : (univ.filter (fun x => P (t x))).card = (univ.filter P).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv t fun _ => Iff.rfl)
  have hp1 := card_filter_add_card_filter_not (s := univ.filter P) (fun x => P (t x))
  have hp2 := card_filter_add_card_filter_not (s := univ.filter (fun x => P (t x))) P
  simp only [filter_filter] at hp1 hp2
  have hlr_card : (univ.filter L).card = (univ.filter R).card := by
    have hc1 : univ.filter (fun x => P x ∧ P (t x)) = univ.filter (fun x => P (t x) ∧ P x) := by
      ext x; simp [and_comm]
    have hc2 : univ.filter (fun x => P x ∧ ¬ P (t x)) = univ.filter L := by
      ext x; simp [L]
    have hc3 : univ.filter (fun x => P (t x) ∧ ¬ P x) = univ.filter R := by
      ext x; simp [R, and_comm]
    rw [hc1, hc2] at hp1
    rw [hc3] at hp2
    omega
  have hnl_z : ¬ L z₀ := by
    intro hlz
    have hsubL : ({x₀, z₀} : Finset V) ⊆ univ.filter L := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hx₀⟩
      · exact mem_filter.mpr ⟨mem_univ _, hlz⟩
    have hle2 : 2 ≤ (univ.filter L).card := by
      have hc : ({x₀, z₀} : Finset V).card = 2 := card_pair hzx.symm
      exact hc ▸ card_le_card hsubL
    have hsubLR : univ.filter L ∪ univ.filter R ⊆ ({x₀, y₀, z₀} : Finset V) := by
      intro a ha
      have hor : L a ∨ R a := by
        rcases mem_union.mp ha with h | h
        · exact Or.inl (mem_filter.mp h).2
        · exact Or.inr (mem_filter.mp h).2
      have hau : a ≠ u := by
        rintro rfl
        rcases hor with h | h
        · exact G.irrefl h.1
        · exact G.irrefl (tu ▸ h.2)
      have hav : a ≠ v := by
        rintro rfl
        rcases hor with h | h
        · exact h.2 (tv.symm ▸ h.1)
        · exact h.1 (tv ▸ h.2)
      have haw : a ≠ w₀ := fun e => hside a hor (e ▸ hqw₀)
      have ham : a ∈ ({u, v, x₀, y₀, w₀, z₀} : Finset V) := huniv ▸ mem_univ a
      simp only [mem_insert, mem_singleton] at ham ⊢
      rcases ham with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hau
      · exact absurd rfl hav
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl haw
      · exact Or.inr (Or.inr rfl)
    have hdisj : Disjoint (univ.filter L) (univ.filter R) :=
      disjoint_left.mpr fun a ha1 ha2 => (mem_filter.mp ha2).2.1 (mem_filter.mp ha1).2.1
    have h3 : (({x₀, y₀, z₀} : Finset V)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hzy.symm]
    have hub := card_le_card hsubLR
    rw [card_union_of_disjoint hdisj, h3] at hub
    omega
  have hnr_z : ¬ R z₀ := by
    intro hrz
    have hsubR : ({y₀, z₀} : Finset V) ⊆ univ.filter R := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hy₀⟩
      · exact mem_filter.mpr ⟨mem_univ _, hrz⟩
    have hle2 : 2 ≤ (univ.filter R).card := by
      have hc : ({y₀, z₀} : Finset V).card = 2 := card_pair hzy.symm
      exact hc ▸ card_le_card hsubR
    have hsubLR : univ.filter L ∪ univ.filter R ⊆ ({x₀, y₀, z₀} : Finset V) := by
      intro a ha
      have hor : L a ∨ R a := by
        rcases mem_union.mp ha with h | h
        · exact Or.inl (mem_filter.mp h).2
        · exact Or.inr (mem_filter.mp h).2
      have hau : a ≠ u := by
        rintro rfl
        rcases hor with h | h
        · exact G.irrefl h.1
        · exact G.irrefl (tu ▸ h.2)
      have hav : a ≠ v := by
        rintro rfl
        rcases hor with h | h
        · exact h.2 (tv.symm ▸ h.1)
        · exact h.1 (tv ▸ h.2)
      have haw : a ≠ w₀ := fun e => hside a hor (e ▸ hqw₀)
      have ham : a ∈ ({u, v, x₀, y₀, w₀, z₀} : Finset V) := huniv ▸ mem_univ a
      simp only [mem_insert, mem_singleton] at ham ⊢
      rcases ham with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hau
      · exact absurd rfl hav
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl haw
      · exact Or.inr (Or.inr rfl)
    have hdisj : Disjoint (univ.filter L) (univ.filter R) :=
      disjoint_left.mpr fun a ha1 ha2 => (mem_filter.mp ha2).2.1 (mem_filter.mp ha1).2.1
    have h3 : (({x₀, y₀, z₀} : Finset V)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hzy.symm]
    have hub := card_le_card hsubLR
    rw [card_union_of_disjoint hdisj, h3] at hub
    omega
  -- Degrees of x₀ and y₀ in G and J
  have hgx_eq : G.degree x₀ = G.degree y₀ + 1 := by
    have hr := hdegR y₀ hy₀
    change J.degree y₀ = G.degree y₀ + 1 at hr
    omega
  have hJx_eq : J.degree x₀ = G.degree y₀ := by
    have hl := hdegL x₀ hx₀
    change J.degree x₀ + 1 = G.degree x₀ at hl
    omega
  have hJu : J.degree u = G.degree u :=
    hdeg0 u (fun h => G.irrefl h.1) (fun h => G.irrefl (tu ▸ h.2))
  have hJv : J.degree v = G.degree v :=
    hdeg0 v (fun h => h.2 (tv.symm ▸ h.1)) (fun h => h.1 (tv ▸ h.2))
  have hJw : J.degree w₀ = G.degree w₀ :=
    hdeg0 w₀ (fun h => hside w₀ (Or.inl h) hqw₀) (fun h => hside w₀ (Or.inr h) hqw₀)
  have hJz : J.degree z₀ = G.degree z₀ := hdeg0 z₀ hnl_z hnr_z
  -- Compare G.degree x₀ and G.degree y₀ on the 6 vertices
  have dx_exp := deg_on_six G huniv hu6 hv6 hx6 hy6 hzw.symm x₀
  have dy_exp := deg_on_six G huniv hu6 hv6 hx6 hy6 hzw.symm y₀
  have hux_g : G.Adj x₀ u := hx₀.1.symm
  have huy_g : ¬ G.Adj y₀ u := fun h => hy₀.1 h.symm
  have hvx_g : ¬ G.Adj x₀ v := fun h => hqx₀ h.symm
  have hvy_g : ¬ G.Adj y₀ v := fun h => hqy₀ h.symm
  simp only [hux_g, huy_g, hvx_g, hvy_g, G.irrefl, if_true, if_false, G.adj_comm y₀ x₀] at dx_exp dy_exp
  -- Obtain non-twin witness in {w₀, z₀}
  obtain ⟨zt, hztu, hztv, hztx, hzty, hntw⟩ := hnotwin x₀ y₀ hx₀ hy₀
  have hzt_wz : zt = w₀ ∨ zt = z₀ := by
    have hm : zt ∈ ({u, v, x₀, y₀, w₀, z₀} : Finset V) := huniv ▸ mem_univ zt
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hztu
    · exact absurd rfl hztv
    · exact absurd rfl hztx
    · exact absurd rfl hzty
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcross : (G.Adj x₀ w₀ ∧ ¬ G.Adj x₀ z₀ ∧ ¬ G.Adj y₀ w₀ ∧ G.Adj y₀ z₀) ∨
      (¬ G.Adj x₀ w₀ ∧ G.Adj x₀ z₀ ∧ G.Adj y₀ w₀ ∧ ¬ G.Adj y₀ z₀) := by
    have hdiff : ¬ (G.Adj x₀ w₀ ↔ G.Adj y₀ w₀) ∨ ¬ (G.Adj x₀ z₀ ↔ G.Adj y₀ z₀) := by
      rcases hzt_wz with hzt | hzt
      · rw [hzt] at hntw; exact Or.inl hntw
      · rw [hzt] at hntw; exact Or.inr hntw
    exact cross_of_eq (G.degree x₀) (G.degree y₀) hgx_eq dx_exp dy_exp hdiff
  -- Expand hprod on the 6 vertices to deduce G.degree w₀ = G.degree z₀!
  have expand2 (K : SimpleGraph V) :
      (∑ a : V, ∑ b : V, if K.Adj a b then K.degree a * K.degree b else 0) =
      ∑ a : V, (
        (if K.Adj a u then K.degree a * K.degree u else 0) +
        (if K.Adj a v then K.degree a * K.degree v else 0) +
        (if K.Adj a x₀ then K.degree a * K.degree x₀ else 0) +
        (if K.Adj a y₀ then K.degree a * K.degree y₀ else 0) +
        (if K.Adj a w₀ then K.degree a * K.degree w₀ else 0) +
        (if K.Adj a z₀ then K.degree a * K.degree z₀ else 0)) := by
    refine sum_congr rfl fun a _ => ?_
    exact sum_on_six huniv hu6 hv6 hx6 hy6 hzw.symm _
  have pG := (expand2 G).trans (sum_on_six huniv hu6 hv6 hx6 hy6 hzw.symm _)
  have pJ := (expand2 (mkJ G u t)).trans (sum_on_six huniv hu6 hv6 hx6 hy6 hzw.symm _)
  -- Adjacencies of J vs G on {u, v, x₀, y₀, w₀, z₀}
  have j_uv : (mkJ G u t).Adj u v ↔ G.Adj u v := by rw [mkJ_adj_u G u t ne.symm, tv]
  have j_vu : (mkJ G u t).Adj v u ↔ G.Adj v u := by rw [(mkJ G u t).adj_comm, G.adj_comm]; exact j_uv
  have j_ux : ¬ (mkJ G u t).Adj u x₀ := by rw [mkJ_adj_u G u t hx₀u]; exact hx₀.2
  have j_xu : ¬ (mkJ G u t).Adj x₀ u := fun h => j_ux h.symm
  have j_uy : (mkJ G u t).Adj u y₀ := (mkJ_adj_u G u t hy₀u).mpr hy₀.2
  have j_yu : (mkJ G u t).Adj y₀ u := j_uy.symm
  have hp_w : G.Adj u (t w₀) ↔ G.Adj u w₀ := by
    have hnl : ¬ L w₀ := fun h => hside w₀ (Or.inl h) hqw₀
    have hnr : ¬ R w₀ := fun h => hside w₀ (Or.inr h) hqw₀
    exact ⟨fun h => Classical.byContradiction fun hn => hnr ⟨hn, h⟩,
           fun h => Classical.byContradiction fun hn => hnl ⟨h, hn⟩⟩
  have hp_z : G.Adj u (t z₀) ↔ G.Adj u z₀ := by
    exact ⟨fun h => Classical.byContradiction fun hn => hnr_z ⟨hn, h⟩,
           fun h => Classical.byContradiction fun hn => hnl_z ⟨h, hn⟩⟩
  have j_uw : (mkJ G u t).Adj u w₀ ↔ G.Adj u w₀ := (mkJ_adj_u G u t hw₀u).trans hp_w
  have j_wu : (mkJ G u t).Adj w₀ u ↔ G.Adj w₀ u := by rw [(mkJ G u t).adj_comm, G.adj_comm]; exact j_uw
  have j_uz : (mkJ G u t).Adj u z₀ ↔ G.Adj u z₀ := (mkJ_adj_u G u t hzu).trans hp_z
  have j_zu : (mkJ G u t).Adj z₀ u ↔ G.Adj z₀ u := by rw [(mkJ G u t).adj_comm, G.adj_comm]; exact j_uz
  have hvw_g : G.Adj w₀ v := hqw₀.symm
  dsimp only [J] at hJx_eq hdeg_yx hJu hJv hJw hJz
  dsimp only [P, Q] at hx₀ hy₀ hqx₀ hqy₀ hqw₀
  have hny_u : ¬ G.Adj u y₀ := hy₀.1
  rw [mkJ_adj_off G u t ne.symm hx₀u, mkJ_adj_off G u t ne.symm hy₀u,
      mkJ_adj_off G u t ne.symm hw₀u, mkJ_adj_off G u t ne.symm hzu,
      mkJ_adj_off G u t hx₀u ne.symm, mkJ_adj_off G u t hx₀u hy₀u,
      mkJ_adj_off G u t hx₀u hw₀u, mkJ_adj_off G u t hx₀u hzu,
      mkJ_adj_off G u t hy₀u ne.symm, mkJ_adj_off G u t hy₀u hx₀u,
      mkJ_adj_off G u t hy₀u hw₀u, mkJ_adj_off G u t hy₀u hzu,
      mkJ_adj_off G u t hw₀u ne.symm, mkJ_adj_off G u t hw₀u hx₀u,
      mkJ_adj_off G u t hw₀u hy₀u, mkJ_adj_off G u t hw₀u hzu,
      mkJ_adj_off G u t hzu ne.symm, mkJ_adj_off G u t hzu hx₀u,
      mkJ_adj_off G u t hzu hy₀u, mkJ_adj_off G u t hzu hw₀u] at pJ
  simp only [(mkJ G u t).irrefl, hJu, hJv, hJw, hJz, hJx_eq, hdeg_yx, hgx_eq,
    j_uv, j_vu, j_ux, j_xu, j_uy, j_yu, j_uw, j_wu, j_uz, j_zu,
    hqx₀, hvx_g, hqy₀, hvy_g, hqw₀, hvw_g, if_true, if_false] at pJ
  simp only [G.irrefl, hgx_eq, hux_g, hx₀.1, huy_g, hny_u,
    hqx₀, hvx_g, hqy₀, hvy_g, hqw₀, hvw_g, if_true, if_false] at pG
  have hxy_prod :
      (if G.Adj x₀ y₀ then (G.degree y₀ + 1) * G.degree y₀ else 0) =
      (if G.Adj x₀ y₀ then G.degree y₀ * (G.degree y₀ + 1) else 0) := by
    by_cases hxy_e : G.Adj x₀ y₀ <;> simp [hxy_e, Nat.mul_comm]
  have hyx_prod :
      (if G.Adj y₀ x₀ then G.degree y₀ * (G.degree y₀ + 1) else 0) =
      (if G.Adj y₀ x₀ then (G.degree y₀ + 1) * G.degree y₀ else 0) := by
    by_cases hyx_e : G.Adj y₀ x₀ <;> simp [hyx_e, Nat.mul_comm]
  have hdeg_wz : G.degree w₀ = G.degree z₀ := by
    have hp_eq := pG.symm.trans (hprod.trans pJ)
    rcases hcross with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · have c1' : G.Adj w₀ x₀ := c1.symm
      have c2' : ¬ G.Adj z₀ x₀ := fun h => c2 h.symm
      have c3' : ¬ G.Adj w₀ y₀ := fun h => c3 h.symm
      have c4' : G.Adj z₀ y₀ := c4.symm
      simp only [c1, c2, c3, c4, c1', c2', c3', c4', if_true, if_false] at hp_eq
      rw [hxy_prod, hyx_prod] at hp_eq
      simp only [add_mul, one_mul, mul_add, mul_one] at hp_eq
      have comm1 : G.degree w₀ * G.degree y₀ = G.degree y₀ * G.degree w₀ := Nat.mul_comm _ _
      have comm2 : G.degree z₀ * G.degree y₀ = G.degree y₀ * G.degree z₀ := Nat.mul_comm _ _
      have comm3 : G.degree u * G.degree y₀ = G.degree y₀ * G.degree u := Nat.mul_comm _ _
      rw [comm1, comm2, comm3] at hp_eq
      omega
    · have c1' : ¬ G.Adj w₀ x₀ := fun h => c1 h.symm
      have c2' : G.Adj z₀ x₀ := c2.symm
      have c3' : G.Adj w₀ y₀ := c3.symm
      have c4' : ¬ G.Adj z₀ y₀ := fun h => c4 h.symm
      simp only [c1, c2, c3, c4, c1', c2', c3', c4', if_true, if_false] at hp_eq
      rw [hxy_prod, hyx_prod] at hp_eq
      simp only [add_mul, one_mul, mul_add, mul_one] at hp_eq
      have comm1 : G.degree w₀ * G.degree y₀ = G.degree y₀ * G.degree w₀ := Nat.mul_comm _ _
      have comm2 : G.degree z₀ * G.degree y₀ = G.degree y₀ * G.degree z₀ := Nat.mul_comm _ _
      have comm3 : G.degree u * G.degree y₀ = G.degree y₀ * G.degree u := Nat.mul_comm _ _
      rw [comm1, comm2, comm3] at hp_eq
      omega
  -- Now compare G.degree w₀ and G.degree z₀!
  have dw_exp := deg_on_six G huniv hu6 hv6 hx6 hy6 hzw.symm w₀
  have dz_exp := deg_on_six G huniv hu6 hv6 hx6 hy6 hzw.symm z₀
  simp only [G.irrefl, hvw_g, G.adj_comm w₀ u, G.adj_comm z₀ u, G.adj_comm z₀ v,
    G.adj_comm w₀ x₀, G.adj_comm w₀ y₀, G.adj_comm z₀ x₀, G.adj_comm z₀ y₀,
    G.adj_comm z₀ w₀, if_true, if_false] at dw_exp dz_exp
  have hsum_pq : (if G.Adj u w₀ then 1 else 0) + 1 =
      (if G.Adj u z₀ then 1 else 0) + (if G.Adj v z₀ then 1 else 0) := by
    rcases hcross with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
    simp only [c1, c2, c3, c4, if_true, if_false] at dw_exp dz_exp <;> omega
  by_cases hqz : G.Adj v z₀
  · -- Case 1: Q z₀ holds, so P w₀ ↔ P z₀, and (x₀ y₀)(w₀ z₀) ∈ Aut(G - u) achieves 0 losses!
    have hpwz : G.Adj u w₀ ↔ G.Adj u z₀ := by
      simp only [hqz, if_true] at hsum_pq
      constructor
      · intro hw
        by_cases hz : G.Adj u z₀
        · exact hz
        · simp only [hw, hz, if_true, if_false] at hsum_pq; omega
      · intro hz
        by_cases hw : G.Adj u w₀
        · exact hw
        · simp only [hw, hz, if_true, if_false] at hsum_pq; omega
    let e := (Equiv.swap x₀ y₀).trans (Equiv.swap w₀ z₀)
    have eu : e u = u := by
      simp [e, Equiv.swap_apply_of_ne_of_ne hx₀u.symm hy₀u.symm,
            Equiv.swap_apply_of_ne_of_ne hw₀u.symm hzu.symm]
    have ev : e v = v := by
      simp [e, Equiv.swap_apply_of_ne_of_ne hx₀v.symm hy₀v.symm,
            Equiv.swap_apply_of_ne_of_ne hw₀v.symm hzv.symm]
    have ex : e x₀ = y₀ := by
      simp [e, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwy.symm hzy.symm]
    have ey : e y₀ = x₀ := by
      simp [e, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwx.symm hzx.symm]
    have ew : e w₀ = z₀ := by
      simp [e, Equiv.swap_apply_of_ne_of_ne hwx hwy, Equiv.swap_apply_left]
    have ez : e z₀ = w₀ := by
      simp [e, Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_right]
    have he : ∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j) :=
      double_swap_aut G huniv hqx₀ hqy₀ hqw₀ hqz hcross e ev ex ey ew ez
    have hb := best e eu he
    have hemp : univ.filter (fun a => G.Adj u a ∧ ¬ G.Adj u (t (e a))) = ∅ := by
      ext a
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not]
      intro hpa
      have ha : a = u ∨ a = v ∨ a = x₀ ∨ a = y₀ ∨ a = w₀ ∨ a = z₀ := by
        have hm : a ∈ ({u, v, x₀, y₀, w₀, z₀} : Finset V) := huniv ▸ mem_univ a
        simp only [mem_insert, mem_singleton] at hm; exact hm
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hpa G.irrefl
      · rw [ev, tv]; exact hpa
      · rw [ex]; exact hy₀.2
      · exact absurd hpa hy₀.1
      · rw [ew]; exact hp_z.mpr (hpwz.mp hpa)
      · rw [ez]; exact hp_w.mpr (hpwz.mpr hpa)
    rw [hemp, card_empty] at hb
    have hposL : 0 < (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card :=
      card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
    omega
  · -- Case 2: ¬ Q z₀, so ¬ P w₀ and P z₀!
    simp only [hqz, if_false, add_zero] at hsum_pq
    have hnpw : ¬ G.Adj u w₀ := by
      intro h
      by_cases hz : G.Adj u z₀ <;>
      simp only [h, hz, if_true, if_false] at hsum_pq <;> omega
    have hpz : G.Adj u z₀ := by
      by_cases h : G.Adj u z₀
      · exact h
      · simp only [hnpw, h, if_false] at hsum_pq; omega
    have hpt_y : G.Adj u (t y₀) := hy₀.2
    have hpt_z : G.Adj u (t z₀) := hp_z.mpr hpz
    have hnp_x : ¬ G.Adj u (t x₀) := hx₀.2
    have hnp_w : ¬ G.Adj u (t w₀) := fun h => hnpw (hp_w.mp h)
    have member_xz {b : V} (hb_u : b ≠ u) (hb_v : b ≠ v) (hpb : G.Adj u b) :
        b = x₀ ∨ b = z₀ := by
      have hm : b ∈ ({u, v, x₀, y₀, w₀, z₀} : Finset V) := huniv ▸ mem_univ b
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hb_u
      · exact absurd rfl hb_v
      · exact Or.inl rfl
      · exact absurd hpb hy₀.1
      · exact absurd hpb hnpw
      · exact Or.inr rfl
    have hty_u : t y₀ ≠ u := fun e => hy₀u (t.injective (e.trans tu.symm))
    have hty_v : t y₀ ≠ v := fun e => hy₀v (t.injective (e.trans tv.symm))
    have htz_u : t z₀ ≠ u := fun e => hzu (t.injective (e.trans tu.symm))
    have htz_v : t z₀ ≠ v := fun e => hzv (t.injective (e.trans tv.symm))
    have hty_in := member_xz hty_u hty_v hpt_y
    have htz_in := member_xz htz_u htz_v hpt_z
    have htyz_ne : t y₀ ≠ t z₀ := t.injective.ne hzy.symm
    have hadj_tyz : G.Adj (t y₀) (t z₀) ↔ G.Adj x₀ z₀ := by
      rcases hty_in with h1 | h1 <;> rcases htz_in with h2 | h2
      · exact absurd (h1.trans h2.symm) htyz_ne
      · rw [h1, h2]
      · rw [h1, h2]; exact G.adj_comm z₀ x₀
      · exact absurd (h1.trans h2.symm) htyz_ne
    have ht_yz := (ht y₀ z₀ hy₀u hy₀v hzu hzv).symm.trans hadj_tyz
    rcases hcross with ⟨_, c2, _, c4⟩ | ⟨_, c2, _, c4⟩
    · exact c2 (ht_yz.mp c4)
    · exact c4 (ht_yz.mpr c2)

end Helpers

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1.H2 := by
  open OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1_H2 in
  open SimpleGraph Finset in
  classical
  intro V _ G u v t hc6 ne tu tv ht _P _Q _L _R best nonempty hside hq_move _J
    hprod hdegL hdegR hdeg0 hbal hnotwin
  have hJ : _J = mkJ G u t := rfl
  apply refute_card_six G u v t hc6 ne tu tv ht
  · intro e eu he; convert best e eu he
  · exact nonempty
  · exact hside
  · exact hq_move
  · convert hprod <;> exact hJ.symm
  · intro x hx; convert hdegL x hx <;> exact hJ.symm
  · intro y hy; convert hdegR y hy <;> exact hJ.symm
  · intro z h1 h2; convert hdeg0 z h1 h2 <;> exact hJ.symm
  · intro k; convert hbal k <;> exact hJ.symm
  · exact hnotwin
