import OMAReductions.R_molecular_graph_global_rigidity_conjecture_R2_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_molecular_graph_global_rigidity_conjecture_R2_H2_R1_H1

open Finset Matrix OMA.S_molecular_graph_global_rigidity_conjecture
open scoped RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma exists_generic (n : ℕ) : ∃ p : Fin n → E3, IsGeneric p := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have : Infinite s := by
    refine not_finite_iff_infinite.mp fun _ => Cardinal.not_countable_real ?_
    have : Countable (MvPolynomial s ℚ) :=
      Cardinal.mk_le_aleph0_iff.mp (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have := hs.1.aevalEquiv.symm.injective.countable
    have := hs.isAlgebraic
    exact (Algebraic.countable (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ).mono fun x _ =>
      Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Fin n × Fin 3)
  exact ⟨fun i => WithLp.toLp 2 fun j => Infinite.natEmbedding s (g (i, j)),
    hs.1.comp _ ((Infinite.natEmbedding s).injective.comp hg)⟩

private lemma generic_det {n : ℕ} (p : Fin n → E3) (hp : IsGeneric p) (s : Fin 4 → Fin n)
    (hs : Function.Injective s) : (of fun i k : Fin 3 => p (s i.succ) k - p (s 0) k).det ≠ 0 := by
  intro h
  have h0 : (of fun i k : Fin 3 => (MvPolynomial.X (s i.succ, k) - MvPolynomial.X (s 0, k) :
      MvPolynomial (Fin n × Fin 3) ℚ)).det = 0 := by
    refine algebraicIndependent_iff.mp hp _ ((AlgHom.map_det _ _).trans ((congrArg det ?_).trans h))
    ext i k
    simp
  have := congrArg (MvPolynomial.eval fun c => if ∃ i : Fin 3, c = (s i.succ, i) then 1 else 0) h0
  rw [RingHom.map_det, map_zero] at this
  refine one_ne_zero (det_one.symm.trans ((congrArg det ?_).trans this))
  ext i k
  simp [one_apply, hs.eq_iff, Fin.succ_ne_zero, eq_comm]

private lemma four_connected_of_globally_rigid {n : ℕ} (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) (hrigid : IsGloballyRigid G) : IsFourConnected G := by
  refine ⟨hn, fun S hS => ?_⟩
  classical
  by_contra hnc
  let H := G.induce (↑S : Set (Fin n))ᶜ
  have : Nonempty ↑((↑S : Set (Fin n))ᶜ) := by
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset (Fin n)).card by simp; omega)
    exact ⟨⟨v, hv⟩⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y, ¬ H.Reachable x y := by
    by_contra! h
    exact hnc ⟨h⟩
  have hab : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h ▸ .rfl)
  obtain ⟨T, hST, hTU, hT3⟩ := exists_subsuperset_card_eq (s := S) (t := {x.1, y.1}ᶜ) (n := 3)
    (fun v hv => by
      rw [mem_compl, mem_insert, mem_singleton]
      rintro (rfl | rfl)
      exacts [x.2 hv, y.2 hv]) hS (by rw [card_compl, card_pair hab, Fintype.card_fin]; omega)
  obtain ⟨p, hp⟩ := exists_generic n
  let e := T.orderEmbOfFin hT3
  have he : Set.range e = T := range_orderEmbOfFin _ _
  obtain ⟨u, hu, h0⟩ := exists_mulVec_eq_zero_iff.mpr
    (det_eq_zero_of_row_eq_zero (A := of fun i k => p (e i) k - p (e 0) k) 0 fun _ => sub_self _)
  let u' : E3 := WithLp.toLp 2 u
  have hT : ∀ i, ⟪u', p (e i) - p (e 0)⟫ = 0 := congrFun h0
  have hw : ∀ w ∉ T, ⟪u', p w - p (e 0)⟫ ≠ 0 := by
    intro w hw h
    refine hu (eq_zero_of_mulVec_eq_zero (generic_det p hp (Fin.cons w e)
      (Fin.cons_injective_iff.mpr ⟨by rwa [he], e.injective⟩)) (funext fun i => ?_))
    show ⟪u', p (e i) - p w⟫ = 0
    rw [← sub_sub_sub_cancel_right _ _ (p (e 0)), inner_sub_right, hT, h, sub_zero]
  let r := (ℝ ∙ u')ᗮ.reflection
  let R (z : E3) : E3 := p (e 0) + r (z - p (e 0))
  have hR_dist : ∀ z w, dist (R z) (R w) = dist z w := by simp [R]
  have hR_fix : ∀ s ∈ S, R (p s) = p s := fun s hs => by
    obtain ⟨i, rfl⟩ : s ∈ Set.range e := he ▸ hST hs
    simp only [R, r]
    rw [Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hT i)), add_sub_cancel]
  let inB (v : Fin n) : Prop := ∃ hv : v ∈ (↑S : Set (Fin n))ᶜ, ¬ H.Reachable x ⟨v, hv⟩
  let q (v : Fin n) : E3 := if inB v then R (p v) else p v
  have hq : ∀ v w, G.Adj v w → inB v → q w = R (p w) := by
    rintro v w hadj ⟨hv, hnr⟩
    by_cases hw : inB w
    · exact if_pos hw
    refine (if_neg hw).trans (hR_fix w ?_).symm
    by_contra hwS
    have hadj' : H.Adj ⟨w, hwS⟩ ⟨v, hv⟩ := hadj.symm
    exact hw ⟨hwS, fun h => hnr (h.trans hadj'.reachable)⟩
  have hq_adj : ∀ v w, G.Adj v w → dist (q v) (q w) = dist (p v) (p w) := by
    intro v w hadj
    by_cases h : inB v ∨ inB w
    · obtain ⟨hv, hw⟩ : q v = R (p v) ∧ q w = R (p w) :=
        h.elim (fun h => ⟨if_pos h, hq v w hadj h⟩) fun h => ⟨hq w v hadj.symm h, if_pos h⟩
      rw [hv, hw, hR_dist]
    rw [not_or] at h
    simp only [q, if_neg h.1, if_neg h.2]
  have hsame := hrigid p q hp hq_adj x.1 y.1
  have hqa : q x.1 = p x.1 := if_neg fun ⟨_, h⟩ => h .rfl
  have hqb : q y.1 = R (p y.1) := if_pos ⟨y.2, hxy⟩
  rw [hqa, hqb, dist_eq_norm, dist_eq_norm] at hsame
  let a := p x.1 - p (e 0)
  let b := p y.1 - p (e 0)
  have h1 : ‖a - r b‖ = ‖a - b‖ := by
    simpa only [a, b, R, ← sub_sub, sub_sub_sub_cancel_right] using hsame
  have h2 : ⟪a, r b⟫ = ⟪a, b⟫ := by
    simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      r.norm_map, h1]
  have h3 : r b = b - (2 * (⟪u', b⟫ / ‖u'‖ ^ 2)) • u' := by
    simp [r, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      mul_smul, two_smul]
  rw [h3, inner_sub_right, real_inner_smul_right, real_inner_comm u'] at h2
  have hu' : u' ≠ 0 := by simpa [u'] using hu
  exact mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero (hw y.1 fun h => by simpa using hTU h)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu')))) (hw x.1 fun h => by simpa using hTU h)
    (by linarith)

end OMA.P_molecular_graph_global_rigidity_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_molecular_graph_global_rigidity_conjecture_R2_H2_R1.H1 :=
  fun _ G hn _ _ hrigid =>
    OMA.P_molecular_graph_global_rigidity_conjecture_R2_H2_R1_H1.four_connected_of_globally_rigid
      hn (OMA.S_molecular_graph_global_rigidity_conjecture.square G) hrigid
