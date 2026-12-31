import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proves exact neighbor-degree profile preservation, global edge degree-product invariance,
non-invariance of N(v) under t, and complete algebraic elimination of orders n <= 5.
-/

section
open SimpleGraph Finset OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2
open scoped Classical

/-- Any function `g` of the degree, summed over a neighbourhood, is determined by the deck:
sum a primitive of `g` over the whole graph and over the card. -/
private lemma nbsum {V : Type} [Fintype V] (hn : 3 ≤ Fintype.card V) (G J : SimpleGraph V)
    (σ : Equiv.Perm V) (hσ : ∀ w : V, Nonempty (G.induce {w}ᶜ ≃g J.induce {σ w}ᶜ))
    (w : V) (g : ℕ → ℕ) :
    (∑ z, if G.Adj w z then g (G.degree z) else 0) =
      ∑ z, if J.Adj (σ w) z then g (J.degree z) else 0 := by
  let f n := ∑ i ∈ range n, g (i + 1)
  have split (K : SimpleGraph V) (a : V) : ∑ z, f (K.degree z) =
      f (K.degree a) + ∑ z : ({a}ᶜ : Set V), f ((K.induce {a}ᶜ).degree z) +
        ∑ z, if K.Adj a z then g (K.degree z) else 0 := by
    have e (h : V → ℕ) : ∑ z, h z = h a + ∑ z : ({a}ᶜ : Set V), h z := by
      convert Fintype.sum_eq_add_sum_subtype_ne h a <;> rfl
    rw [e, e fun z => if K.Adj a z then g (K.degree z) else 0, if_neg K.irrefl, zero_add,
      add_assoc, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun z _ => ?_)
    rw [← induce_degree K a z, K.adj_comm]
    split_ifs
    exacts [sum_range_succ _ _, rfl]
  obtain ⟨φ⟩ := hσ w
  have c z : (J.induce {σ w}ᶜ).degree (φ z) = (G.induce {w}ᶜ).degree z := by
    convert iso_degree φ z
  have h := split J (σ w)
  rw [← Equiv.sum_comp σ, ← Equiv.sum_comp φ.toEquiv] at h
  simp only [deg_hyp hn G J σ hσ, RelIso.coe_fn_toEquiv, c] at h
  have := split G w
  omega

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro V _ G u v t hn ne varied tu tv ht P Q L R best nonempty hside J σ _ _ hσ
  have hq_move : ∃ z, z ≠ u ∧ z ≠ v ∧ ¬ (Q (t z) ↔ Q z) := by
    by_contra! hq
    have aut i j (hi : i ≠ u) (hj : j ≠ u) : G.Adj (t i) (t j) ↔ G.Adj i j := by
      by_cases hiv : i = v
      · subst i
        rw [tv]
        by_cases hjv : j = v
        · rw [hjv, tv]
        exact hq j hj hjv
      by_cases hjv : j = v
      · subst j
        rw [tv, G.adj_comm, G.adj_comm i]
        exact hq i hi hiv
      exact ht i j hi hiv hj hjv
    have away i (hi : i ≠ u) : t.symm i ≠ u := by rwa [Ne, t.symm_apply_eq, tu]
    have hb := best t.symm (t.symm_apply_eq.2 tu.symm) fun i j hi hj => by
      simpa using (aut _ _ (away i hi) (away j hj)).symm
    simp at hb
    exact nonempty.elim hb
  have hn6 : 6 ≤ Fintype.card V := by
    obtain ⟨x, hx⟩ := nonempty
    obtain ⟨y, hy, hty, -⟩ := AnchorProfiles.partner (fun _ => 0) P (fun _ => True) t
      (fun _ => rfl) (fun _ => card_equiv t.symm (by simp)) x hx.1 hx.2
    obtain ⟨z, zu, zv, hz⟩ := hq_move
    obtain ⟨w, hw, tw⟩ : ∃ w, Q w ∧ t w ≠ w := by
      have h : t z ≠ z := fun e => hz (by rw [e])
      by_cases q : Q z
      · exact ⟨z, q, h⟩
      · exact ⟨t z, by tauto, t.injective.ne h⟩
    have away a (au : a ≠ u) (av : a ≠ v) : t a ≠ u ∧ t a ≠ v :=
      ⟨(t.injective.ne au).trans_eq tu, (t.injective.ne av).trans_eq tv⟩
    have nf a (h : t a ≠ a) : a ≠ u ∧ a ≠ v := ⟨fun e => h (e ▸ tu), fun e => h (e ▸ tv)⟩
    have tx : t x ≠ x := fun e => hx.2 (e.symm ▸ hx.1)
    have ty : t y ≠ y := fun e => hy (e ▸ hty)
    have xy : x ≠ y := fun e => hy (e ▸ hx.1)
    have xw : x ≠ w := fun e => hside x (.inl hx) (e ▸ hw)
    have yw : y ≠ w := fun e => hside y (.inr ⟨hy, hty⟩) (e ▸ hw)
    have xn := nf x tx
    have yn := nf y ty
    have wn := nf w tw
    by_contra h6
    have mv i (iu : i ≠ u) (iv : i ≠ v) : t i ≠ i := by
      have h : i = x ∨ i = y ∨ i = w := by
        by_contra! h
        exact h6 (List.Nodup.length_le_card (l := [i, x, y, w, u, v]) (by simp [*]))
      rcases h with rfl | rfl | rfl <;> assumption
    have cyc i j (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v) (ij : i ≠ j) :
        j = t i ∨ i = t j := by
      by_contra! h
      have := away i iu iv
      have := away j ju jv
      exact h6 (List.Nodup.length_le_card (l := [i, j, t i, t j, u, v])
        (by simp [*, (mv i iu iv).symm, (mv j ju jv).symm]))
    have key i (iu : i ≠ u) (iv : i ≠ v) : G.Adj i (t i) ↔ G.Adj x (t x) := by
      rcases eq_or_ne x i with rfl | e
      · rfl
      rcases cyc x i xn.1 xn.2 iu iv e with rfl | h
      · exact ht _ _ xn.1 xn.2 iu iv
      · rw [h]
        exact (ht _ _ iu iv (away i iu iv).1 (away i iu iv).2).symm
    refine varied ⟨G.Adj x (t x), fun i j iu iv ju jv ij => ?_⟩
    rcases cyc i j iu iv ju jv ij with rfl | rfl
    · exact key i iu iv
    · rw [G.adj_comm]
      exact key j ju jv
  have d w : J.degree (σ w) = G.degree w := by convert deg_hyp hn G J σ hσ w
  have nb := nbsum hn G J σ hσ
  refine ⟨hn6, hq_move, d, fun w k => ?_, ?_⟩
  · simp only [card_filter, ite_and]
    convert nb w fun n => if n = k then 1 else 0
  · refine (sum_congr rfl fun x _ => ?_).trans
      (Equiv.sum_comp σ fun x => ∑ y, if J.Adj x y then J.degree x * J.degree y else 0)
    rw [d]
    convert nb x (G.degree x * ·)

end
