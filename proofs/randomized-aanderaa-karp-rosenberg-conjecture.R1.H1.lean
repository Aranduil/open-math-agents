import OMAReductions.R_randomized_aanderaa_karp_rosenberg_conjecture_R1

/-!
# Single-Input Randomized Certificate Bound for Graph Decision Trees

Proves the single-input certificate lemma in the randomized Aanderaa–Karp–Rosenberg
framework:
if a randomized decision tree with query budget `d` computes `f` with error at most
`1/3` on every input, then for any graph `G` and any distribution `p` over graphs
`X_j` with `f(X_j) ≠ f(G)`, there exists an edge query set `E` of size at most `d`
such that the `p`-mass of inputs agreeing with `G` on `E` is at most `1/2`.
-/

namespace RAKRR1H1

open OMA.S_randomized_aanderaa_karp_rosenberg_conjecture Finset
open scoped Classical

private noncomputable def queriedEdges {n : ℕ} :
    DTree n → SimpleGraph (Fin n) → Finset (Fin n × Fin n)
  | .leaf _, _ => ∅
  | .query u v no yes, G =>
      insert (u, v) (if G.Adj u v then queriedEdges yes G else queriedEdges no G)

private lemma card_queriedEdges_le_cost {n : ℕ} (t : DTree n) (G : SimpleGraph (Fin n)) :
    (queriedEdges t G).card ≤ t.cost G := by
  induction t with
  | leaf b =>
    simp [queriedEdges, DTree.cost]
  | query u v no yes ihn ihy =>
    simp only [queriedEdges, DTree.cost]
    refine (Finset.card_insert_le _ _).trans ?_
    split_ifs <;> omega

private lemma eval_eq_of_agree {n : ℕ} (t : DTree n) (G H : SimpleGraph (Fin n))
    (h : ∀ e ∈ queriedEdges t G, H.Adj e.1 e.2 ↔ G.Adj e.1 e.2) :
    t.eval H = t.eval G := by
  induction t with
  | leaf b => rfl
  | query u v no yes ihn ihy =>
    have huv : H.Adj u v ↔ G.Adj u v := h (u, v) (Finset.mem_insert_self _ _)
    by_cases hg : G.Adj u v
    · have hh : H.Adj u v := huv.mpr hg
      simp only [DTree.eval, hg, hh, ↓reduceIte]
      refine ihy fun e he => h e ?_
      simp only [queriedEdges, hg, ↓reduceIte]
      exact Finset.mem_insert_of_mem he
    · have hh : ¬ H.Adj u v := fun h' => hg (huv.mp h')
      simp only [DTree.eval, hg, hh, ↓reduceIte]
      refine ihn fun e he => h e ?_
      simp only [queriedEdges, hg, ↓reduceIte]
      exact Finset.mem_insert_of_mem he

end RAKRR1H1

open scoped Classical in
theorem OMA.solution : OMA.R_randomized_aanderaa_karp_rosenberg_conjecture_R1.H1 := by
  intro n f d k w T hw hw1 herr hcost G m X p hdiff hp hp1
  let Good : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k => 0 < w i ∧ (T i).eval G = f G
  have hgood_sum :
      ∑ i ∈ Good, w i = ∑ i ∈ Finset.univ.filter (fun i : Fin k => (T i).eval G = f G), w i := by
    simp only [Good, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : (T i).eval G = f G
    · by_cases hpos : 0 < w i
      · simp [he, hpos]
      · have hzero : w i = 0 := le_antisymm (le_of_not_gt hpos) (hw i)
        simp [he, hzero]
    · simp [he]
  have hsplit :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => (T i).eval G = f G), w i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => (T i).eval G ≠ f G), w i) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hw1]
  have hW_ge : (2 : ℝ) / 3 ≤ ∑ i ∈ Good, w i := by
    have hgerr := herr G
    linarith
  let agree (i : Fin k) (j : Fin m) : Prop :=
    ∀ e ∈ RAKRR1H1.queriedEdges (T i) G, (X j).Adj e.1 e.2 ↔ G.Adj e.1 e.2
  let mass (i : Fin k) : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin m => agree i j), p j
  have havg : ∑ i ∈ Good, w i * mass i ≤ (1 : ℝ) / 3 := by
    have hswap :
        ∑ i ∈ Good, w i * mass i =
          ∑ j : Fin m, p j * ∑ i ∈ Good.filter (fun i : Fin k => agree i j), w i := by
      simp only [mass, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hswap]
    have hle :
        ∑ j : Fin m, p j * ∑ i ∈ Good.filter (fun i : Fin k => agree i j), w i ≤
          ∑ j : Fin m, p j * ((1 : ℝ) / 3) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hp j)
      have hsub : Good.filter (fun i : Fin k => agree i j) ⊆
          Finset.univ.filter (fun i : Fin k => (T i).eval (X j) ≠ f (X j)) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiGood, hagr⟩
        rcases Finset.mem_filter.mp hiGood with ⟨_, _, hevalG⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [RAKRR1H1.eval_eq_of_agree (T i) G (X j) hagr, hevalG]
        exact (hdiff j).symm
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw i).trans (herr (X j))
    exact hle.trans_eq (by rw [← Finset.sum_mul, hp1, one_mul])
  have hGood_ne : Good.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hW_ge
    linarith
  have hex : ∃ i ∈ Good, mass i ≤ (1 : ℝ) / 2 := by
    by_contra hall
    push Not at hall
    have hstrict : ∑ i ∈ Good, w i * ((1 : ℝ) / 2) < ∑ i ∈ Good, w i * mass i := by
      refine Finset.sum_lt_sum_of_nonempty hGood_ne fun i hi => ?_
      have hwpos : 0 < w i := (Finset.mem_filter.mp hi).2.1
      exact mul_lt_mul_of_pos_left (hall i hi) hwpos
    rw [← Finset.sum_mul] at hstrict
    linarith
  obtain ⟨i, hiGood, himass⟩ := hex
  have hwpos : 0 < w i := (Finset.mem_filter.mp hiGood).2.1
  refine ⟨RAKRR1H1.queriedEdges (T i) G,
    (RAKRR1H1.card_queriedEdges_le_cost (T i) G).trans (hcost G i hwpos), himass⟩
