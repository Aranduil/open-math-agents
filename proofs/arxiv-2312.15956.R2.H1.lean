import OMAReductions.R_arxiv_2312_15956_R2
/-!
# Simultaneous sampling in a rainbow-free graph system

Credit: @Deldor14. Source: arXiv:2312.15956, §1.1 and OMA's loopless multigraph convention.
We use the one-vertex viewpoint of Mathlib's SimpleGraph.Extremal.TuranDensity.
To preserve all colours, delete a vertex for which the sum of squared deviations
from the initial density vector exceeds the old sum by at most the quadratic remainder.
The quadratic remainder telescopes, without averaging the minimum (desk #1809546).
-/
section
open Finset SimpleGraph

noncomputable def rate {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := G.edgeSet.ncard / n.choose 2

lemma size_le {n : ℕ} (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  simpa using G.card_edgeFinset_le_card_choose_two

lemma cut_size {n : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] (x : Fin (n+1)) :
    ((G.comap x.succAbove).edgeSet.ncard : ℝ) = G.edgeSet.ncard - G.degree x := by
  classical
  have iso : G.comap x.succAbove ≃g G.induce {x}ᶜ := .comap (finSuccAboveEquiv x) (G.induce {x}ᶜ)
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset,
    iso.card_edgeFinset_eq, card_edgeFinset_induce_compl_singleton,
    card_edgeFinset_deleteIncidenceSet, Nat.cast_sub (G.degree_le_card_edgeFinset x)]

lemma sample {k n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (G : Fin k → SimpleGraph (Fin N)) (a : Fin k → ℝ) :
    ∃ f : Fin n ↪ Fin N, ∑ i, (rate ((G i).comap f) - a i)^2 ≤
      ∑ i, (rate (G i) - a i)^2 + (4*k/n - 4*k/N) := by
  classical
  induction N, hN using Nat.le_induction with
  | base => exact ⟨.refl _, by simp; rfl⟩
  | succ N hN ih =>
    have h2 : (2:ℝ) ≤ N := mod_cast hn.trans hN
    have : (N:ℝ) - 1 ≠ 0 := by linarith
    have : (N:ℝ) ≠ 0 := by linarith
    have key : ∑ x : Fin (N+1), ∑ i, (rate ((G i).comap x.succAbove) - a i)^2 ≤
        ∑ _x : Fin (N+1), ∑ i, ((rate (G i) - a i)^2 + (4/N - 4/(N+1))) := by
      refine sum_comm.trans_le ((sum_le_sum fun i _ => ?_).trans_eq sum_comm)
      have center : ∑ x : Fin (N+1), (rate ((G i).comap x.succAbove) - rate (G i)) = 0 := by
        have hdeg : ∑ x, ((G i).degree x : ℝ) = 2 * (G i).edgeSet.ncard := by
          rw [← coe_edgeFinset, Set.ncard_coe_finset]
          exact_mod_cast (G i).sum_degrees_eq_twice_card_edges
        simp [rate, cut_size, sum_sub_distrib, ← sum_div, hdeg, Nat.cast_choose_two]
        field_simp
        ring
      have bound (x : Fin (N+1)) : (rate ((G i).comap x.succAbove) - rate (G i))^2 ≤ 4/N - 4/(N+1) := by
        have e : rate ((G i).comap x.succAbove) - rate (G i) =
            2/(N+1) * (rate ((G i).comap x.succAbove) - (G i).degree x / N) := by
          simp [rate, cut_size, Nat.cast_choose_two]
          field_simp
          ring
        have : |rate ((G i).comap x.succAbove) - (G i).degree x / N| ≤ 1 :=
          abs_sub_le_of_nonneg_of_le (by unfold rate; positivity)
            (div_le_one_of_le₀ (mod_cast size_le _) (Nat.cast_nonneg _)) (by positivity)
            (div_le_one_of_le₀ (mod_cast Nat.le_of_lt_succ (by simpa using (G i).degree_lt_card_verts x))
              (Nat.cast_nonneg _))
        rw [e, mul_pow]
        refine (mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 this)).trans ?_
        field_simp
        linarith
      have := sum_le_sum (s := univ) fun (x : Fin (N+1)) _ => show (rate ((G i).comap x.succAbove) - a i)^2 ≤
          (rate (G i) - a i)^2 + (4/N - 4/(N+1)) +
            2 * (rate (G i) - a i) * (rate ((G i).comap x.succAbove) - rate (G i)) by
        linear_combination bound x
      simpa only [sum_add_distrib, ← mul_sum, center, mul_zero, add_zero] using this
    obtain ⟨x, -, hx⟩ := exists_le_of_sum_le univ_nonempty key
    obtain ⟨f, hf⟩ := ih fun i => (G i).comap x.succAbove
    refine ⟨f.trans x.succAboveEmb, hf.trans ?_⟩
    simp [sum_add_distrib] at hx ⊢
    linear_combination hx

theorem OMA.solution : OMA.R_arxiv_2312_15956_R2.H1 := by
  intro v m left right hm _ k hk d n N hn hN
  have : NeZero k := ⟨hk.ne'⟩
  have bdd : ∀ n, BddAbove {r : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
      ¬ (∃ (p : Fin v ↪ Fin n) (c : Fin m ↪ Fin k), ∀ e, (G (c e)).Adj (p (left e)) (p (right e))) ∧
      ∀ i, r ≤ (G i).edgeSet.ncard} :=
    fun n => ⟨n.choose 2, fun _ ⟨_,_,h⟩ => (h 0).trans (size_le _)⟩
  obtain ⟨G, free, lower⟩ := Nat.sSup_mem
    (by exact ⟨0, fun _ => ⊥, fun ⟨_,_,h⟩ => h ⟨0,hm⟩, fun _ => Nat.zero_le _⟩) (bdd N)
  obtain ⟨f, h⟩ := sample hn hN G fun i => rate (G i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => ((G i).comap f).edgeSet.ncard
  have h₁ : d N ≤ rate (G j) :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 (lower j)) (Nat.cast_nonneg _)
  have h₂ : rate ((G j).comap f) ≤ d n := div_le_div_of_nonneg_right (Nat.cast_le.2
    (le_csSup (bdd n) ⟨fun i => (G i).comap f, fun ⟨p,c,h⟩ => free ⟨p.trans f, c, h⟩, hj⟩))
    (Nat.cast_nonneg _)
  simp at h
  have := Real.abs_le_sqrt ((single_le_sum (fun i _ => sq_nonneg (rate ((G i).comap f) - rate (G i)))
    (mem_univ j)).trans (h.trans (sub_le_self _ (by positivity))))
  linarith [(abs_le.1 this).1]
end
