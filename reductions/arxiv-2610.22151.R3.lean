import OMAStatements.S_arxiv_2610_22151

/- Alon, Conjecture 1.5. A matching reduction for every two-column
   lower shape, including disconnected graphs and zero edge weights.
   H1 is a one-edge recurrence, H2 is a trial-vector bound on the
   upper shape alone, and H3 is the comparison for wider lower shapes.
   Credit @PythonProgrammer77. -/

namespace OMA.R_arxiv_2610_22151_R3
open OMA.S_arxiv_2610_22151 Finset
open private Rows isPartition dominates minEigenvalue from OMAStatements.S_arxiv_2610_22151
open scoped BigOperators Classical

-- A telescoping matching construction. W is the induced weight on
-- a vertex set, but no property of this set function is needed here.
private lemma extract_pairs {n : ℕ} (W : Finset (Fin n) → ℝ)
    (w : Fin n → Fin n → ℝ) (F : Finset (Fin n) → ℕ → ℝ)
    (base : ∀ A, 2 * W A ≤ F A 0)
    (pivot : ∀ A k, 2 * W A ≤ F A (k+1) ∨
      ∃ i ∈ A, ∃ j ∈ A, i < j ∧
        W A - w i j - W ((A.erase i).erase j) +
          F ((A.erase i).erase j) k ≤ F A (k+1))
    (A : Finset (Fin n)) (t : ℕ) :
    ∃ (M : Finset (Fin n × Fin n)) (U : Finset (Fin n)),
      M.card ≤ t ∧
      (∀ e ∈ M, e.1 < e.2 ∧ e.1 ∈ A ∧ e.2 ∈ A) ∧
      (M : Set (Fin n × Fin n)).Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
      (∀ v, v ∈ U ↔ v ∈ A ∧ ∀ e ∈ M, v ≠ e.1 ∧ v ≠ e.2) ∧
      W A - (∑ e ∈ M, w e.1 e.2) + W U ≤ F A t := by
  induction t generalizing A with
  | zero =>
    refine ⟨∅, A, by simp, by simp, by simp, by simp, ?_⟩
    simpa [two_mul] using base A
  | succ k ih =>
    rcases pivot A k with done | ⟨i, hi, j, hj, hij, cost⟩
    · refine ⟨∅, A, by simp, by simp, by simp, by simp, ?_⟩
      simpa [two_mul] using done
    obtain ⟨M, U, hm, he, hp, hu, hs⟩ := ih ((A.erase i).erase j)
    simp only [mem_erase] at he hu
    have hn : (i,j) ∉ M := fun h => (he (i,j) h).2.1.2.1 rfl
    refine ⟨insert (i,j) M, U, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hn]
      exact Nat.succ_le_succ hm
    · intro e h
      rcases mem_insert.mp h with rfl | ho
      · exact ⟨hij, hi, hj⟩
      · exact ⟨(he e ho).1, (he e ho).2.1.2.2, (he e ho).2.2.2.2⟩
    · intro e h f g hne
      rcases mem_insert.mp h with rfl | ho <;> rcases mem_insert.mp g with rfl | go
      · exact (hne rfl).elim
      · obtain ⟨_, ⟨a,b,_⟩, c,d,_⟩ := he f go
        exact ⟨Ne.symm b, Ne.symm d, Ne.symm a, Ne.symm c⟩
      · obtain ⟨_, ⟨a,b,_⟩, c,d,_⟩ := he e ho
        exact ⟨b,a,d,c⟩
      · exact hp ho go hne
    · intro v
      rw [hu, forall_mem_insert]
      exact ⟨fun ⟨⟨a,b,c⟩, d⟩ => ⟨c, ⟨b,a⟩, d⟩,
        fun ⟨c, ⟨b,a⟩, d⟩ => ⟨⟨a,b,c⟩,d⟩⟩
    · rw [sum_insert hn]
      dsimp only
      linarith

-- Use F(A,k) = 2 W(A) minus the largest token Laplacian eigenvalue
-- in sectors with at most k tokens. r is the length of the shape.
def H1 : Prop :=
  ∀ (n : ℕ) (τ : Rows n), isPartition τ → (∀ i, τ i ≤ 2) →
    ∀ w : Fin n → Fin n → ℝ, (∀ i j, i < j → 0 ≤ w i j) →
    let W := fun A : Finset (Fin n) =>
      ∑ i ∈ A, ∑ j ∈ A, if i < j then w i j else 0
    ∃ (r : ℕ) (F : Finset (Fin n) → ℕ → ℝ),
      (∑ i ∈ univ.filter (fun i : Fin n => i.val < r), τ i) = n ∧
      F univ (n-r) ≤ minEigenvalue τ w ∧
      (∀ A, 2 * W A ≤ F A 0) ∧
      ∀ A k, 2 * W A ≤ F A (k+1) ∨
        ∃ i ∈ A, ∃ j ∈ A, i < j ∧ W A - w i j - W ((A.erase i).erase j) +
          F ((A.erase i).erase j) k ≤ F A (k+1)

-- A vector invariant under each matched pair has cost zero on that
-- pair, at most 3/2 on touching edges and at most 2 on untouched ones.
def H2 : Prop :=
  ∀ (n : ℕ) (σ : Rows n), isPartition σ →
    ∀ w : Fin n → Fin n → ℝ, (∀ i j, i < j → 0 ≤ w i j) →
    let W := fun A : Finset (Fin n) =>
      ∑ i ∈ A, ∑ j ∈ A, if i < j then w i j else 0
    ∀ (M : Finset (Fin n × Fin n)) (U : Finset (Fin n)),
      (∑ i ∈ univ.filter (fun i : Fin n => i.val < n - M.card), σ i) = n →
      (∀ e ∈ M, e.1 < e.2) →
      (M : Set (Fin n × Fin n)).Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) →
      (∀ v, v ∈ U ↔ ∀ e ∈ M, v ≠ e.1 ∧ v ≠ e.2) →
      minEigenvalue σ w ≤
        3 / 2 * (W univ - (∑ e ∈ M, w e.1 e.2)) + W U / 2

def H3 : Prop :=
  ∀ (n : ℕ) (σ τ : Rows n), isPartition σ → isPartition τ →
    (∃ i : Fin n, 0 < i.val ∧ 0 < σ i) → dominates σ τ →
    (∃ i, 3 ≤ τ i) →
    ∀ w : Fin n → Fin n → ℝ, (∀ i j, i < j → 0 ≤ w i j) →
      (2 / 3 : ℝ) * minEigenvalue σ w ≤ minEigenvalue τ w

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_22151.main := by
  intro one two wide n σ τ hσ hτ nontriv dom w hw
  by_cases h : ∃ i, 3 ≤ τ i
  · exact wide n σ τ hσ hτ nontriv dom h w hw
  have small : ∀ i, τ i ≤ 2 := fun i => Nat.le_of_not_lt fun hi => h ⟨i, hi⟩
  let W := fun A : Finset (Fin n) =>
    ∑ i ∈ A, ∑ j ∈ A, if i < j then w i j else 0
  obtain ⟨r, F, hr, lo, base, pivot⟩ := one n τ hτ small w hw
  obtain ⟨M, U, hm, he, hp, hu, bound⟩ :=
    extract_pairs W w F base pivot univ (n-r)
  have pref : (∑ i ∈ univ.filter (fun i : Fin n => i.val < n - M.card), σ i) = n := by
    apply le_antisymm
    · apply le_trans _ hσ.2.le
      exact sum_le_sum_of_subset (filter_subset _ _)
    · apply le_trans _ (dom (n - M.card))
      apply le_trans hr.ge
      apply sum_le_sum_of_subset
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      omega
  have top := two n σ hσ w hw M U pref (fun e h => (he e h).1) hp
    (by simpa using hu)
  change minEigenvalue σ w ≤ 3 / 2 * (W univ - (∑ e ∈ M, w e.1 e.2)) + W U / 2 at top
  have hu0 : 0 ≤ W U := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    split
    · exact hw i j ‹_›
    · exact le_rfl
  linarith

end OMA.R_arxiv_2610_22151_R3
