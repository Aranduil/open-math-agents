import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

section
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V]

private noncomputable abbrev triAt (K : SimpleGraph V) (w : V) : ℕ :=
  ∑ a, ∑ b, if K.Adj w a ∧ K.Adj a b ∧ K.Adj w b then 1 else 0

private lemma card_tri_decomp (K : SimpleGraph V) (w : V) :
    ∑ x, triAt (K.induce {w}ᶜ) x + 3 * triAt K w = ∑ x, triAt K x := by
  have s (g : V → ℕ) : ∑ x, g x = g w + ∑ x : ({w}ᶜ : Set V), g x := by
    convert Fintype.sum_eq_add_sum_subtype_ne g w <;> rfl
  simp only [triAt, s, sum_add_distrib, induce_adj, K.irrefl, false_and, if_false,
    sum_const_zero, K.adj_comm _ w, and_assoc, and_comm, zero_add]
  omega

private lemma vertex_tri_eq (hn : 6 ≤ Fintype.card V) {A B : SimpleGraph V} (σ : Equiv.Perm V)
    (hσ : ∀ w, Nonempty (A.induce {w}ᶜ ≃g B.induce {σ w}ᶜ)) (w : V) :
    triAt A w = triAt B (σ w) := by
  have hc x : ∑ y, triAt (A.induce {x}ᶜ) y = ∑ y, triAt (B.induce {σ x}ᶜ) y :=
    (hσ x).elim fun f => Fintype.sum_equiv f.toEquiv _ _ fun _ => Fintype.sum_equiv f.toEquiv _ _
      fun _ => Fintype.sum_equiv f.toEquiv _ _ fun _ =>
      if_congr (by simp only [RelIso.coe_fn_toEquiv, f.map_adj_iff]) rfl rfl
  have s (K : SimpleGraph V) : ∑ x, ∑ y, triAt (K.induce {x}ᶜ) y + 3 * ∑ x, triAt K x =
      Fintype.card V * ∑ x, triAt K x := by
    have := sum_congr rfl fun x (_ : x ∈ univ) => card_tri_decomp K x
    rwa [sum_add_distrib, ← mul_sum, sum_const] at this
  have h := (Fintype.sum_congr _ _ hc).trans
    (Equiv.sum_comp σ fun x => ∑ y, triAt (B.induce {x}ᶜ) y)
  have a := s A
  have b := s B
  have : ∑ x, triAt A x = ∑ x, triAt B x :=
    Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card V - 3 by omega)
      (by rw [Nat.sub_mul, Nat.sub_mul]; omega)
  have := card_tri_decomp A w
  have := card_tri_decomp B (σ w)
  have := hc w
  omega

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro V _ G u v t hn tu tv P Q L R best hside J σ σu hσ hprof
  have a y : J.Adj u y ↔ G.Adj u (t y) := by
    by_cases h : y = u <;> simp [J, P, h, tu, Ne.symm]
  have deg x : J.degree x + (if G.Adj u x then 1 else 0) =
      G.degree x + (if G.Adj u (t x) then 1 else 0) := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    by_cases hx : x = u
    · simp only [hx, a, tu, Equiv.sum_comp t fun z => if G.Adj u z then 1 else 0]
    rw [← sum_erase_add _ _ (mem_univ u), ← sum_erase_add _ _ (mem_univ u),
      sum_congr rfl fun z hz => if_congr (show J.Adj x z ↔ G.Adj x z by
        simpa [J, hx, ne_of_mem_erase hz, G.adj_comm z] using Adj.ne) rfl rfl]
    simp only [J.adj_comm x u, a, G.adj_comm x u]
    omega
  have same z (h : G.Adj u z ↔ G.Adj u (t z)) : J.degree z = G.degree z := by
    simpa [h] using deg z
  refine ⟨fun w => by convert vertex_tri_eq hn σ hσ w, fun w => by
      convert vertex_tri_eq (A := Gᶜ) (B := Jᶜ) hn σ
        (fun w => (hσ w).map fun f => ⟨f.toEquiv, fun {a b} => by
          have := f.map_adj_iff (v := a) (w := b)
          simp_all [Subtype.coe_inj]⟩) w,
    fun x hx => by
      simpa [show G.Adj u x from hx.1, show ¬G.Adj u (t x) from hx.2] using deg x,
    fun y hy => by
      simpa [show ¬G.Adj u y from hy.1, show G.Adj u (t y) from hy.2] using deg y,
    fun z h h' => same z ⟨fun p => by_contra fun q => h ⟨p, q⟩,
      fun q => by_contra fun p => h' ⟨p, q⟩⟩, fun k => ?_, fun x y hx hy => ?_⟩
  · have h := hprof u k
    rw [σu] at h
    simp only [card_filter] at h ⊢
    have key z : (if J.Adj u z ∧ J.degree z = k then 1 else 0) +
        (if L z ∧ G.degree z = k then 1 else 0) =
        (if G.Adj u z ∧ G.degree z = k then 1 else 0) +
        (if R z ∧ J.degree z = k then 1 else 0) := by
      by_cases hp : G.Adj u z <;> by_cases hq : G.Adj u (t z) <;> simp [a, L, R, P, hp, hq, same]
    have := sum_congr rfl fun z (_ : z ∈ univ) => key z
    simp only [sum_add_distrib] at this
    omega
  · by_contra! h
    have hv z (hz : L z ∨ R z) : ¬G.Adj z v := fun k => hside z hz k.symm
    have tw z (hzu : z ≠ u) (hzx : z ≠ x) (hzy : z ≠ y) : G.Adj x z ↔ G.Adj y z := by
      by_cases hzv : z = v
      · rw [hzv]; exact iff_of_false (hv x (.inl hx)) (hv y (.inr hy))
      exact h z hzu hzv hzx hzy
    have hy2 : G.Adj u (t y) := hy.2
    have yu : y ≠ u := fun e => by simp [e, tu] at hy2
    let e := Equiv.swap x y
    have eu : e u = u := Equiv.swap_apply_of_ne_of_ne (Adj.ne hx.1) yu.symm
    have aut i j (hi : i ≠ u) (hj : j ≠ u) : G.Adj (e i) (e j) ↔ G.Adj i j := by
      have ci := tw i hi
      have cj := tw j hj
      simp only [e, Equiv.swap_apply_def]
      split_ifs <;> simp_all [G.adj_comm]
    refine (best e eu aut).not_gt (card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).mpr
      ⟨x, by simpa using hx, by simp [e, P, hy2]⟩))
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    by_cases hzx : z = x
    · simp [e, hzx, P, hy2] at hz
    by_cases hzy : z = y
    · exact absurd (hzy ▸ hz.1) hy.1
    rwa [show e z = z from Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz

end
