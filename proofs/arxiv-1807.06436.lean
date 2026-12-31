import OMAStatements.S_arxiv_1807_06436
import Mathlib

/-!
# Whole-root proof assembly for `arxiv-1807.06436`

Statement: `OMAStatements.S_arxiv_1807_06436` (`statements/arxiv-1807.06436.lean`,
PR #13657, @pyaf) — arXiv:1807.06436 (Levene–Oblak–Šmigoc), Conjecture 1.2:
for every simple graph `G` on `Fin n`, `q G + q Gᶜ ≤ n + 2` if and only if
`G` is not isomorphic to `P₄`, `P₅`, `P₅ᶜ`, or `T₂,₂`.

Assembled verbatim from three accepted files on `main` (dropping only per-file
`import` lines, wrapping `R1.H1` in `section OMAWrapH1` and `R1.H2` in
`section OMAWrapH2`, and renaming the two leaf solution theorems to
`oma_sol_h1` and `oma_sol_h2`):

- `reductions/arxiv-1807.06436.R1.lean` (PR #27283, @cj-55m)
- `proofs/arxiv-1807.06436.R1.H1.lean` (PR #52674)
  -- Credit: @carterleffen
- `proofs/arxiv-1807.06436.R1.H2.lean` (PR #332560)
  -- Credit: @qtyan0721
  -- Written with OpenAI Codex assistance.
-/

/- The four exceptional graphs violate the bound. A unique shortest path of
length d between two vertices forces at least d + 1 distinct eigenvalues for
every matrix of S(G): such a real symmetric matrix is killed by the product of
X - r over its eigenvalues, while the (u, v) entry of its d-th power is nonzero
and all lower powers vanish there. This gives q at least 4 for P4 and its
complement, 5 and 3 for P5 and its complement, and 4 for T22 and its complement.
The remaining direction is split at seven vertices: the source paper checks all
graphs on at most seven vertices, and larger graphs are the open part. -/
namespace OMA.R_arxiv_1807_06436_R1

open OMA.S_arxiv_1807_06436 SimpleGraph Polynomial Matrix

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ 7 →
    ¬ (Nonempty (G ≃g pathGraph 4) ∨ Nonempty (G ≃g pathGraph 5) ∨
      Nonempty (G ≃g (pathGraph 5)ᶜ) ∨ Nonempty (G ≃g T22)) →
    q G + q Gᶜ ≤ n + 2

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 8 ≤ n → q G + q Gᶜ ≤ n + 2

theorem prod_monic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ r ∈ A.charpoly.roots.toFinset, (X - C r)).Monic :=
  monic_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)

theorem prod_natDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ r ∈ A.charpoly.roots.toFinset, (X - C r)).natDegree = A.charpoly.roots.toFinset.card := by
  rw [natDegree_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)]
  simp

theorem isHermitian_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA

/-- A real symmetric matrix is annihilated by the product of `X - r` over its distinct
eigenvalues. -/
theorem aeval_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    aeval A (∏ r ∈ A.charpoly.roots.toFinset, (X - C r)) = 0 := by
  have hH := isHermitian_of_isSymm hA
  set p := ∏ r ∈ A.charpoly.roots.toFinset, (X - C r) with hp
  have hroot : ∀ i, p.eval (hH.eigenvalues i) = 0 := by
    intro i
    rw [hp, eval_prod]
    apply Finset.prod_eq_zero (i := hH.eigenvalues i)
    · rw [Multiset.mem_toFinset, hH.roots_charpoly_eq_eigenvalues]
      simp
    · simp
  have hD : aeval (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) p
      = 0 := by
    have : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ)
        = diagonalAlgHom ℝ (RCLike.ofReal ∘ hH.eigenvalues) := rfl
    rw [this, aeval_algHom_apply, aeval_pi_apply]
    have h0 : (fun j : Fin n => (aeval ((RCLike.ofReal ∘ hH.eigenvalues) j) p : ℝ)) = 0 := by
      funext j
      simpa [aeval_def, eval₂_eq_eval_map] using hroot j
    rw [h0, map_zero]
  rw [hH.spectral_theorem, aeval_algHom_apply, hD, map_zero]

theorem pow_entry_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (d : ℕ)
    (hk : A.charpoly.roots.toFinset.card ≤ d) (u v : Fin n)
    (hlow : ∀ j < d, (A ^ j) u v = 0) : (A ^ d) u v = 0 := by
  have hm := prod_monic A
  have hroot := aeval_prod A hA
  set p := ∏ r ∈ A.charpoly.roots.toFinset, (X - C r) with hp
  have heq : aeval A ((X : ℝ[X]) ^ d) = aeval A ((X ^ d) %ₘ p) :=
    (aeval_modByMonic_eq_self_of_root hroot).symm
  rw [map_pow, aeval_X] at heq
  rw [heq]
  by_cases h1 : p = 1
  · rw [h1, modByMonic_one, map_zero]
    rfl
  have hdeg : ((X : ℝ[X]) ^ d %ₘ p).natDegree < d := by
    have := natDegree_modByMonic_lt ((X : ℝ[X]) ^ d) hm h1
    have h2 := prod_natDegree A
    rw [← hp] at h2
    omega
  rw [aeval_eq_sum_range' hdeg, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Matrix.smul_apply, hlow j hj, smul_zero]

theorem card_roots_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (d : ℕ)
    (u v : Fin n) (hlow : ∀ j < d, (A ^ j) u v = 0) (hd : (A ^ d) u v ≠ 0) :
    d + 1 ≤ A.charpoly.roots.toFinset.card := by
  by_contra h
  exact hd (pow_entry_eq_zero A hA d (by omega) u v hlow)

open Classical in
theorem qset_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) :
    {k | ∃ A ∈ S G, A.charpoly.roots.toFinset.card = k}.Nonempty := by
  refine ⟨_, Matrix.of (fun i j => if G.Adj i j then (1 : ℝ) else 0), ⟨?_, ?_⟩, rfl⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, G.adj_comm]
  · intro i j _
    simp

theorem le_q {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (h : ∀ A ∈ S G, m ≤ A.charpoly.roots.toFinset.card) : m ≤ q G := by
  unfold q
  apply le_csInf (qset_nonempty G)
  rintro k ⟨A, hA, rfl⟩
  exact h A hA

theorem q_le {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S G) :
    q G ≤ A.charpoly.roots.toFinset.card :=
  Nat.sInf_le ⟨A, hA, rfl⟩

theorem q_spec {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ A ∈ S G, A.charpoly.roots.toFinset.card = q G :=
  Nat.sInf_mem (qset_nonempty G)

theorem reindex_mem {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ≃g H) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S G) :
    Matrix.reindex e.toEquiv e.toEquiv A ∈ S H := by
  obtain ⟨hs, hadj⟩ := hA
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hs _) _
  · intro i j hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hne : e.toEquiv.symm i ≠ e.toEquiv.symm j := fun h => hij (e.toEquiv.symm.injective h)
    rw [hadj _ _ hne]
    exact e.symm.map_adj_iff

theorem q_le_of_iso {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ≃g H) : q H ≤ q G := by
  obtain ⟨A, hA, hk⟩ := q_spec G
  rw [← hk]
  have := q_le H _ (reindex_mem e A hA)
  rwa [Matrix.charpoly_reindex] at this

theorem q_iso {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ≃g H) : q G = q H :=
  le_antisymm (q_le_of_iso e.symm) (q_le_of_iso e)

theorem q_ge_of_entry {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (u v : Fin n)
    (h : ∀ A ∈ S G, (∀ j < d, (A ^ j) u v = 0) ∧ (A ^ d) u v ≠ 0) : d + 1 ≤ q G :=
  le_q G _ (fun A hA => card_roots_ge A hA.1 d u v (h A hA).1 (h A hA).2)

theorem iso_compl {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ≃g H) : Nonempty (Gᶜ ≃g Hᶜ) :=
  ⟨⟨e.toEquiv, by intro a b; simp [compl_adj, e.map_adj_iff]⟩⟩

theorem card_iso {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ≃g H) : n = m := by
  simpa using Fintype.card_congr e.toEquiv

theorem q_P4 : 4 ≤ q (pathGraph 4) := by
  apply q_ge_of_entry _ 3 0 3
  intro A hA
  have hz : ∀ i j, i ≠ j → ¬ (pathGraph 4).Adj i j → A i j = 0 :=
    fun i j hij h => by_contra (fun hne => h ((hA.2 i j hij).1 hne))
  have hn : ∀ i j, i ≠ j → (pathGraph 4).Adj i j → A i j ≠ 0 :=
    fun i j hij h => (hA.2 i j hij).2 h
  have z02 := hz 0 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z03 := hz 0 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z13 := hz 1 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z20 := hz 2 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z30 := hz 3 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z31 := hz 3 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n01 := hn 0 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n12 := hn 1 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n23 := hn 2 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have e2 : A ^ 2 = A * A := sq A
  have e3 : A ^ 3 = A * A * A := by rw [pow_succ, sq]
  have e4 : A ^ 4 = A * A * A * A := by rw [pow_succ, e3]
  refine ⟨?_, ?_⟩
  · intro j hj
    interval_cases j <;> simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, z02, z03, z13, z20, z30, z31]
  · have hp : (A ^ 3) 0 3 = A 0 1 * A 1 2 * A 2 3 := by
      simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, z02, z03, z13, z20, z30, z31]
      try ring
    rw [hp]
    simp [n01, n12, n23]

theorem q_P4c : 4 ≤ q (pathGraph 4)ᶜ := by
  apply q_ge_of_entry _ 3 2 1
  intro A hA
  have hz : ∀ i j, i ≠ j → ¬ ((pathGraph 4)ᶜ).Adj i j → A i j = 0 :=
    fun i j hij h => by_contra (fun hne => h ((hA.2 i j hij).1 hne))
  have hn : ∀ i j, i ≠ j → ((pathGraph 4)ᶜ).Adj i j → A i j ≠ 0 :=
    fun i j hij h => (hA.2 i j hij).2 h
  have z01 := hz 0 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z10 := hz 1 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z12 := hz 1 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z21 := hz 2 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z23 := hz 2 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z32 := hz 3 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n20 := hn 2 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n03 := hn 0 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n31 := hn 3 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have e2 : A ^ 2 = A * A := sq A
  have e3 : A ^ 3 = A * A * A := by rw [pow_succ, sq]
  have e4 : A ^ 4 = A * A * A * A := by rw [pow_succ, e3]
  refine ⟨?_, ?_⟩
  · intro j hj
    interval_cases j <;> simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, z01, z10, z12, z21, z23, z32]
  · have hp : (A ^ 3) 2 1 = A 2 0 * A 0 3 * A 3 1 := by
      simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, z01, z10, z12, z21, z23, z32]
      try ring
    rw [hp]
    simp [n20, n03, n31]

theorem q_P5 : 5 ≤ q (pathGraph 5) := by
  apply q_ge_of_entry _ 4 0 4
  intro A hA
  have hz : ∀ i j, i ≠ j → ¬ (pathGraph 5).Adj i j → A i j = 0 :=
    fun i j hij h => by_contra (fun hne => h ((hA.2 i j hij).1 hne))
  have hn : ∀ i j, i ≠ j → (pathGraph 5).Adj i j → A i j ≠ 0 :=
    fun i j hij h => (hA.2 i j hij).2 h
  have z02 := hz 0 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z03 := hz 0 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z04 := hz 0 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z13 := hz 1 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z14 := hz 1 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z20 := hz 2 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z24 := hz 2 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z30 := hz 3 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z31 := hz 3 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z40 := hz 4 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z41 := hz 4 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z42 := hz 4 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n01 := hn 0 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n12 := hn 1 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n23 := hn 2 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n34 := hn 3 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have e2 : A ^ 2 = A * A := sq A
  have e3 : A ^ 3 = A * A * A := by rw [pow_succ, sq]
  have e4 : A ^ 4 = A * A * A * A := by rw [pow_succ, e3]
  refine ⟨?_, ?_⟩
  · intro j hj
    interval_cases j <;> simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, z02, z03, z04, z13, z14, z20, z24, z30, z31, z40, z41, z42]
  · have hp : (A ^ 4) 0 4 = A 0 1 * A 1 2 * A 2 3 * A 3 4 := by
      simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, z02, z03, z04, z13, z14, z20, z24, z30, z31, z40, z41, z42]
      try ring
    rw [hp]
    simp [n01, n12, n23, n34]

theorem q_P5c : 3 ≤ q (pathGraph 5)ᶜ := by
  apply q_ge_of_entry _ 2 1 2
  intro A hA
  have hz : ∀ i j, i ≠ j → ¬ ((pathGraph 5)ᶜ).Adj i j → A i j = 0 :=
    fun i j hij h => by_contra (fun hne => h ((hA.2 i j hij).1 hne))
  have hn : ∀ i j, i ≠ j → ((pathGraph 5)ᶜ).Adj i j → A i j ≠ 0 :=
    fun i j hij h => (hA.2 i j hij).2 h
  have z01 := hz 0 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z10 := hz 1 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z12 := hz 1 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z21 := hz 2 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z23 := hz 2 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z32 := hz 3 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z34 := hz 3 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z43 := hz 4 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n14 := hn 1 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n42 := hn 4 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have e2 : A ^ 2 = A * A := sq A
  have e3 : A ^ 3 = A * A * A := by rw [pow_succ, sq]
  have e4 : A ^ 4 = A * A * A * A := by rw [pow_succ, e3]
  refine ⟨?_, ?_⟩
  · intro j hj
    interval_cases j <;> simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, z01, z10, z12, z21, z23, z32, z34, z43]
  · have hp : (A ^ 2) 1 2 = A 1 4 * A 4 2 := by
      simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, z01, z10, z12, z21, z23, z32, z34, z43]
      try ring
    rw [hp]
    simp [n14, n42]

theorem q_T22 : 4 ≤ q T22 := by
  apply q_ge_of_entry _ 3 0 4
  intro A hA
  have hz : ∀ i j, i ≠ j → ¬ (T22).Adj i j → A i j = 0 :=
    fun i j hij h => by_contra (fun hne => h ((hA.2 i j hij).1 hne))
  have hn : ∀ i j, i ≠ j → (T22).Adj i j → A i j ≠ 0 :=
    fun i j hij h => (hA.2 i j hij).2 h
  have z02 := hz 0 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z03 := hz 0 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z04 := hz 0 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z14 := hz 1 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z20 := hz 2 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z24 := hz 2 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z30 := hz 3 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z40 := hz 4 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z41 := hz 4 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z42 := hz 4 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n01 := hn 0 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n13 := hn 1 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n34 := hn 3 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have e2 : A ^ 2 = A * A := sq A
  have e3 : A ^ 3 = A * A * A := by rw [pow_succ, sq]
  have e4 : A ^ 4 = A * A * A * A := by rw [pow_succ, e3]
  refine ⟨?_, ?_⟩
  · intro j hj
    interval_cases j <;> simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, z02, z03, z04, z14, z20, z24, z30, z40, z41, z42]
  · have hp : (A ^ 3) 0 4 = A 0 1 * A 1 3 * A 3 4 := by
      simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, z02, z03, z04, z14, z20, z24, z30, z40, z41, z42]
      try ring
    rw [hp]
    simp [n01, n13, n34]

theorem q_T22c : 4 ≤ q T22ᶜ := by
  apply q_ge_of_entry _ 3 1 3
  intro A hA
  have hz : ∀ i j, i ≠ j → ¬ (T22ᶜ).Adj i j → A i j = 0 :=
    fun i j hij h => by_contra (fun hne => h ((hA.2 i j hij).1 hne))
  have hn : ∀ i j, i ≠ j → (T22ᶜ).Adj i j → A i j ≠ 0 :=
    fun i j hij h => (hA.2 i j hij).2 h
  have z01 := hz 0 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z10 := hz 1 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z12 := hz 1 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z13 := hz 1 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z21 := hz 2 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z23 := hz 2 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z31 := hz 3 1 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z32 := hz 3 2 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z34 := hz 3 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have z43 := hz 4 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n14 := hn 1 4 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n40 := hn 4 0 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have n03 := hn 0 3 (by decide) (by simp only [T22, compl_adj, pathGraph_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; decide)
  have e2 : A ^ 2 = A * A := sq A
  have e3 : A ^ 3 = A * A * A := by rw [pow_succ, sq]
  have e4 : A ^ 4 = A * A * A * A := by rw [pow_succ, e3]
  refine ⟨?_, ?_⟩
  · intro j hj
    interval_cases j <;> simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, z01, z10, z12, z13, z21, z23, z31, z32, z34, z43]
  · have hp : (A ^ 3) 1 3 = A 1 4 * A 4 0 * A 0 3 := by
      simp [e2, e3, e4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, z01, z10, z12, z13, z21, z23, z31, z32, z34, z43]
      try ring
    rw [hp]
    simp [n14, n40, n03]

theorem bad {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (e : Nonempty (G ≃g H))
    (h : m + 2 < q H + q Hᶜ) : ¬ q G + q Gᶜ ≤ n + 2 := by
  obtain ⟨e⟩ := e
  obtain ⟨ec⟩ := iso_compl e
  rw [q_iso e, q_iso ec, card_iso e]
  omega

theorem viol_P4 : 4 + 2 < q (pathGraph 4) + q (pathGraph 4)ᶜ := by
  have := q_P4; have := q_P4c; omega

theorem viol_P5 : 5 + 2 < q (pathGraph 5) + q (pathGraph 5)ᶜ := by
  have := q_P5; have := q_P5c; omega

theorem viol_P5c : 5 + 2 < q (pathGraph 5)ᶜ + q (pathGraph 5)ᶜᶜ := by
  rw [compl_compl]; have := q_P5; have := q_P5c; omega

theorem viol_T22 : 5 + 2 < q T22 + q T22ᶜ := by
  have := q_T22; have := q_T22c; omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_06436.main := by
  intro h1 h2 n G
  constructor
  · intro hle hex
    rcases hex with e | e | e | e
    · exact bad e viol_P4 hle
    · exact bad e viol_P5 hle
    · exact bad e viol_P5c hle
    · exact bad e viol_T22 hle
  · intro hne
    by_cases hn : n ≤ 7
    · exact h1 n G hn hne
    · exact h2 n G (by omega)

end OMA.R_arxiv_1807_06436_R1

section OMAWrapH1
open Algebra renaming algebraMap_eq_smul_one → 𝓌,smul_def → 𝓹
open Bool renaming and_eq_true → 𝓗,or_eq_true → 𝓠,not_true → 𝔪,false_or → 𝔫,false_ne_true → 𝔾,or_comm → 𝖐,not_eq_true' → 𝖑
open Finite renaming injective_iff_surjective → 𝒷,injective_iff_bijective → 𝖅
open Finset renaming mem_singleton → 𝒜,mem_insert → 𝒝,mem_univ → 𝒞,mem_erase → 𝒠,mem_sdiff → 𝒡,mem_filter → 𝒢,univ → 𝒥,mem_image → 𝒦,card_le_card → 𝒧,disjoint_left → 𝒬,card_erase_of_mem → 𝒭,eq_of_subset_of_card_le → 𝒯,sum_eq_single → 𝒰,card_union_of_disjoint → 𝒱,card_pair → 𝒳,sdiff_eq_empty_iff_subset → 𝒴,nonempty_iff_ne_empty → 𝒸,mem_union → 𝒺,card_sdiff → 𝒽,card_univ → 𝒿,card_eq_two → 𝓂,card_eq_one → 𝓆,card_pos → 𝓈,inter_univ → 𝓍,card_image_of_injective → 𝓑,card_singleton → 𝓒,mem_insert_of_mem → 𝓓,sum_congr → 𝓔,inter_eq_left → 𝓙,card_insert_of_notMem → 𝓚,card_le_univ → 𝓡,card_bij → 𝓩,card_eq_three → 𝓯,card_eq_zero → 𝓱,sum_add_distrib → 𝓴,sum_eq_zero_iff_of_nonneg → 𝓵,card_insert_le → 𝓻,mem_inter → 𝓼,inter_subset_left → 𝔊,mem_range → 𝔌,mem_of_mem_erase → 𝔎,sum_const_zero → 𝔑,filter_subset → 𝔔,one_lt_card → 𝔗,card_filter → 𝔘,card_union_add_card_inter → 𝔛,le_max' → 𝔥,inter_subset_right → 𝔦,mem_image_of_mem → 𝔩,eq_univ_of_card → 𝔬,mem_union_left → 𝔯,card_image_le → 𝔰,insert_erase → 𝔲,mem_product → 𝔵,union_comm → 𝔷,sum_filter → 𝔸,sum_comm → 𝕂,max'_mem → 𝕃,sum_mul → 𝕄,sum_bij → 𝕅,mul_sum → 𝕆,range → 𝕉,union_subset → 𝕬,union_sdiff_of_subset → 𝕭,sum_nonneg → 𝕮,sum_neg_distrib → 𝕯,sum_apply → 𝕰,subset_univ → 𝕱,single_le_sum → 𝕲,sdiff_union_of_subset → 𝕳,sdiff_disjoint → 𝕴,prod_singleton → 𝕵,prod_insert → 𝕶,prod_empty → 𝕷,pair_comm → 𝕸,notMem_empty → 𝕹,ne_of_mem_erase → 𝕺,mem_val → 𝕻,mem_insert_self → 𝕼,induction → 𝕽,equivFinOfCardEq → 𝕾,disjoint_sdiff → 𝕿,disjoint_iff_inter_eq_empty → 𝖀,card_union_le → 𝖁,card_product → 𝖂,card_image_of_injOn → 𝖃,card_fin → 𝖄
open Fintype renaming card_fin → 𝒹,sum_sum_type → 𝓊,sum_prod_type → 𝔐,sum_equiv → 𝔙,card_prod → 𝕔,card_le_of_injective → 𝕕
open Function renaming Injective → 𝒨,Surjective → 𝒾
open Int renaming castRingHom → 𝒤
open List renaming nodup_cons → 𝒪,toFinset_card_of_nodup → 𝓁,finRange → 𝓃,mem_cons → 𝓐,mem_toFinset → 𝓛,mem_finRange → 𝓜,not_mem_nil → 𝓧,mem_singleton → 𝓪,mem_cons_of_mem → 𝓰,head?_cons → 𝓳,all_eq_true → 𝓽,getLast?_eq_some_getLast → 𝔁,take_sublist → 𝔋,getLast_eq_getElem → 𝔏,nodup_append → 𝔟,getElem_take → 𝔡,drop_sublist → 𝔢,any_eq_true → 𝔣,head?_eq_some_head → 𝔭,getLast?_singleton → 𝔮,mem_iff_getElem → 𝔳,head_eq_getElem → 𝔴,getElem_drop → 𝕁,nodup_singleton → 𝖊,mem_cons_self → 𝖋,mem_append → 𝖌,head?_map → 𝖍,getLast?_map → 𝖎,getLast?_concat → 𝖏
open List.Nodup renaming getElem_inj_iff → 𝔂
open Matrix renaming mul_apply → 𝒩,transpose_apply → 𝒲,submatrix_apply → 𝒻,reindex_apply → 𝓀,of_apply → 𝓅,mul_assoc → 𝓉,transpose_mul → 𝓋,of → 𝓎,map_apply → 𝓖,mul_smul → 𝓣,trace → 𝓥,smul_apply → 𝓦,charpoly_monic → 𝓫,zero_apply → 𝓬,fromBlocks → 𝓭,reindex → 𝓮,diagonal_apply → 𝓺,smul_mul → 𝓾,diagonal → 𝓿,one_apply_ne → 𝔃,charpoly_diagonal → 𝔉,charpoly_reindex → 𝔍,mul_one → 𝔒,transpose_sub → 𝔓,one_apply_eq → 𝔕,mul_adjugate → 𝔖,exists_mulVec_eq_zero_iff → 𝔚,one_apply → 𝔜,neg_apply → 𝔝,add_apply → 𝔞,one_mul → 𝔤,scalar → 𝔧,charpoly_mul_comm → 𝔨,adjugate_mul → 𝔱,sub_mulVec → 𝔶,trace_sub → 𝔺,updateRow_self → 𝕖,updateRow_ne → 𝕗,transpose_transpose → 𝕘,transpose_one → 𝕙,transpose_add → 𝕚,transpose → 𝕛,trace_mul_comm → 𝕜,sub_mul → 𝕝,sub_apply → 𝕞,scalar_apply → 𝕟,one_mulVec → 𝕠,neg_mulVec → 𝕡,mul_sub → 𝕢,mulVec_transpose → 𝕣,mulVec_diagonal → 𝕤,mulVec → 𝕥,eval_charpoly → 𝕦,dotProduct_mulVec → 𝕧,diag_apply → 𝕨,det_apply → 𝕩,charpoly_natDegree_eq_dim → 𝕪,adjugate_apply → 𝕫
open Multiset renaming toFinset_add → 𝓶,mem_toFinset → 𝓷,toFinset_singleton → 𝔀,toFinset_card_le → 𝔅,mem_map → 𝕒
open Nat renaming ble_eq → 𝔿,pos_of_ne_zero → 𝕀,mod_eq_of_lt → 𝕈
open Option.some renaming injEq → 𝓘
open Polynomial renaming natDegree_add_le → 𝒵,degree_C_le → 𝒶,natDegree_C_mul_le → 𝒼,degree_mul_le → 𝓄,degree_add_le → 𝓇,monic_X_pow → 𝓏,monic_X_sub_C → 𝓢,natDegree_sub_le → 𝓨,roots_mul → 𝓸,roots_X_sub_C → 𝔄,card_roots' → 𝔈,natDegree_prod_of_monic → 𝕊,monic_prod_of_monic → 𝕌,mem_roots → 𝕍,map_monomial → 𝕎,map_add → 𝕏,induction_on' → 𝕐,IsRoot → 𝕑
open Real renaming sqrt → 𝒣,sqrt_ne_zero' → 𝔆,mul_self_sqrt → 𝔇,sqrt_mul → 𝖈,norm_eq_abs → 𝖉


/-!
# Proof of arxiv-1807.06436.R1.H1 (Levene-Oblak-Smigoc Conjecture for n <= 7)

This file proves `OMA.R_arxiv_1807_06436_R1.H1`: for every simple graph `G` on `Fin n` with
`n <= 7` that is not isomorphic to `P_4`, `P_5`, `P_5^c`, or `T_{2,2}`, we have
`q G + q G^c <= n + 2`.

The proof is completely structural:
1. Spectral annihilator bounds for real and integer matrices, plus isolated-vertex reduction.
2. Twin contraction via an explicit block-orthogonal involution, giving twin induction.
3. The Strong Spectral Property (SSP) supergraph theorem via the Cayley transform and the
   surjective inverse function theorem (`HasStrictFDerivAt.map_nhds_eq_of_surj`), plus SSP
   padding by isolated vertices.
4. Explicit matrix witnesses: five pure-integer SSP cycle matrices (`C_3` through `C_7`),
   two quadratic-radical orthogonal witnesses (`P_6^c` and the SSP witness `H_7^c`), and
   ten pure-integer residual matrices.
5. Structural graph-theoretic classification for `n <= 7`: twin-killing lemma, unified
   minimum-degree-2 cycle theorem for twin-free graphs on 6 and 7 vertices, dense-cycle
   corollaries, and sparse cycle-free/triangle-only classifications for `n = 6, 7`.
6. Sequential assembly for `n = 0, 1, ..., 7`.
-/

-- Credit: @carterleffen

namespace OMA.P_arxiv_1807_06436_R1_H1

open OMA.S_arxiv_1807_06436 OMA.R_arxiv_1807_06436_R1
open SimpleGraph Polynomial Matrix

/- ============================================================================
   SECTION 1: Basic Spectral & Annihilator Machinery
   ============================================================================ -/

lemma card_roots_le_of_annihilator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (p : ℝ[X]) (hp : p ≠ 0) (hzero : aeval A p = 0) :
    A.charpoly.roots.toFinset.card ≤ p.natDegree := by
  have hH := isHermitian_of_isSymm hA
  have hD : aeval (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) p = 0 := by
    rw [hH.spectral_theorem, aeval_algHom_apply] at hzero
    exact (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary).injective
      (by rw [map_zero]; exact hzero)
  have hroot : ∀ i, p.eval (hH.eigenvalues i) = 0 := by
    intro i
    have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ)
        = diagonalAlgHom ℝ (RCLike.ofReal ∘ hH.eigenvalues) := rfl
    rw [hdiag, aeval_algHom_apply, aeval_pi_apply] at hD
    have hentry := congrFun (congrFun hD i) i
    simpa [𝓺                    , aeval_def, eval₂_eq_eval_map] using hentry
  have hsub : A.charpoly.roots.toFinset ⊆ p.roots.toFinset := by
    intro r hr
    rw [𝓷                    , hH.roots_charpoly_eq_eigenvalues] at hr
    simp only [𝕒               , 𝕻             , 𝒞              , true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    rw [𝓷                    , mem_roots hp, IsRoot.def]
    exact hroot i
  calc A.charpoly.roots.toFinset.card
      ≤ p.roots.toFinset.card := 𝒧                   hsub
    _ ≤ p.roots.card := 𝔅                         _
    _ ≤ p.natDegree := 𝔈                      p

lemma q_le_of_annihilator {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ S G) (p : ℝ[X]) (hp : p ≠ 0) (hzero : aeval A p = 0) :
    q G ≤ p.natDegree :=
  (q_le G A hA).trans (card_roots_le_of_annihilator A hA.1 p hp hzero)

lemma aeval_mapMatrix_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p : ℤ[X]) :
    aeval (A.map (𝒤               ℝ)) (p.map (𝒤               ℝ)) =
      (aeval A p).map (𝒤               ℝ) := by
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
    RingHom.mapMatrix (𝒤               ℝ)
  change aeval (f A) (p.map (𝒤               ℝ)) = f (aeval A p)
  refine 𝕐                        p (fun p₁ p₂ hp₁ hp₂ => ?_) (fun k a => ?_)
  · simp [𝕏                 , map_add, hp₁, hp₂]
  · simp only [𝕎                      , aeval_monomial, map_mul, map_pow]
    congr 1
    ext i j
    simp [f]

lemma card_roots_le_of_int_annihilator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (p : ℤ[X]) (hmonic : p.Monic) (hzero : aeval A p = 0) :
    (A.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ p.natDegree := by
  have hsymR : (A.map (𝒤               ℝ)).IsSymm := by
    ext i j
    simpa [𝒲                     ] using congrArg (𝒤               ℝ) (congrFun (congrFun hsym i) j)
  have hmonicR : (p.map (𝒤               ℝ)).Monic := hmonic.map (𝒤               ℝ)
  have hzeroR : aeval (A.map (𝒤               ℝ)) (p.map (𝒤               ℝ)) = 0 := by
    rw [aeval_mapMatrix_int, hzero]
    ext i j
    simp
  have hdeg : (p.map (𝒤               ℝ)).natDegree = p.natDegree :=
    hmonic.natDegree_map (𝒤               ℝ)
  rw [← hdeg]
  exact card_roots_le_of_annihilator _ hsymR _ hmonicR.ne_zero hzeroR

lemma int_matrix_mem_S {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hpat : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)) :
    A.map (𝒤               ℝ) ∈ S G := by
  refine ⟨?_, ?_⟩
  · ext i j
    simpa [𝒲                     ] using congrArg (𝒤               ℝ) (congrFun (congrFun hsym i) j)
  · intro i j hij
    simp only [𝓖               , eq_intCast, ne_eq, Int.cast_eq_zero]
    exact hpat i j hij

lemma q_le_of_int_annihilator {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (hsym : A.IsSymm) (hpat : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j))
    (p : ℤ[X]) (hmonic : p.Monic) (hzero : aeval A p = 0) :
    q G ≤ p.natDegree :=
  (q_le G _ (int_matrix_mem_S G A hsym hpat)).trans
    (card_roots_le_of_int_annihilator A hsym p hmonic hzero)

lemma q_le_card {n : ℕ} (G : SimpleGraph (Fin n)) : q G ≤ n := by
  obtain ⟨A, _, hk⟩ := q_spec G
  calc q G = A.charpoly.roots.toFinset.card := hk.symm
    _ ≤ A.charpoly.roots.card := 𝔅                         _
    _ ≤ A.charpoly.natDegree := 𝔈                      _
    _ = n := by simp [𝕪                               ]

lemma q_zero_n (G : SimpleGraph (Fin 0)) : q G = 0 :=
  Nat.eq_zero_of_le_zero (q_le_card G)

lemma q_bot_le {n : ℕ} : q (⊥ : SimpleGraph (Fin n)) ≤ 1 := by
  have h := q_le_of_annihilator ⊥ (0 : Matrix (Fin n) (Fin n) ℝ)
    ⟨by ext i j; rfl, fun i j _ => by simp⟩ X X_ne_zero (by simp)
  simpa using h

lemma q_top_le {n : ℕ} : q (⊤ : SimpleGraph (Fin n)) ≤ 2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := 𝓎         fun _ _ => 1
  have hA : A ∈ S (⊤ : SimpleGraph (Fin n)) := by
    refine ⟨by ext i j; rfl, fun i j hij => ?_⟩
    simp [A, hij]
  have hAA : A * A = (n : ℝ) • A := by
    ext i j
    simp [A, 𝒩               ]
  have hp : (X ^ 2 - C (n : ℝ) * X : ℝ[X]).Monic := by
    have h1 : (C (n : ℝ) * X : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
      calc (C (n : ℝ) * X : ℝ[X]).degree
          ≤ (C (n : ℝ) : ℝ[X]).degree + (X : ℝ[X]).degree := 𝓄                        _ _
        _ ≤ 0 + 1 := add_le_add 𝒶                      (by simp)
        _ < (X ^ 2 : ℝ[X]).degree := by simp
    exact (𝓏                      2).sub_of_left h1
  have hdeg : (X ^ 2 - C (n : ℝ) * X : ℝ[X]).natDegree ≤ 2 := by
    refine le_trans (𝓨                           _ _) ?_
    simp only [natDegree_pow, natDegree_X, mul_one, max_le_iff, le_refl, true_and]
    exact (𝒼                             (n : ℝ) X).trans (by simp)
  have hzero : aeval A (X ^ 2 - C (n : ℝ) * X) = 0 := by
    simp [sq, hAA, 𝓹               ]
  exact (q_le_of_annihilator ⊤ A hA _ hp.ne_zero hzero).trans hdeg

lemma two_le_q_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (huv : G.Adj u v) :
    2 ≤ q G := by
  obtain ⟨A, hA, hk⟩ := q_spec G
  by_contra hlt
  have hcard : A.charpoly.roots.toFinset.card < 2 := by omega
  have hae := aeval_prod A hA.1
  rcases Nat.eq_zero_or_pos A.charpoly.roots.toFinset.card with h0 | hpos
  · rw [𝓱.mp                   h0, 𝕷                , map_one] at hae
    have h10 := congrFun (congrFun hae u) u
    simp at h10
  · have h1 : A.charpoly.roots.toFinset.card = 1 := by omega
    obtain ⟨r, hr⟩ := 𝓆.mp                  h1
    rw [hr, 𝕵                    , map_sub, aeval_X, aeval_C] at hae
    have hsub := sub_eq_zero.mp hae
    have hne : u ≠ v := G.ne_of_adj huv
    have hzero : A u v = 0 := by
      have := congrFun (congrFun hsub u) v
      simpa [𝓌                             , 𝔜               , hne] using this
    exact (hA.2 u v hne).2 huv hzero

/-- Delete vertex `v` from a graph on `Fin (m + 1)`. -/
def delVert {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1)) : SimpleGraph (Fin m) :=
  G.comap v.succAbove

/-- Equivalence splitting `Fin (m + 1)` into `Fin m` (via `v.succAbove`) and `Fin 1` (at `v`). -/
def splitEquiv {m : ℕ} (v : Fin (m + 1)) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) where
  toFun
    | Sum.inl i => v.succAbove i
    | Sum.inr _ => v
  invFun x :=
    if h : x = v then Sum.inr 0
    else if hlt : x.val < v.val then Sum.inl ⟨x.val, by omega⟩
    else Sum.inl ⟨x.val - 1, by
      have hx : x.val ≠ v.val := fun heq => h (Fin.ext heq)
      omega⟩
  left_inv := by
    rintro (i | j)
    · have hne : v.succAbove i ≠ v := Fin.succAbove_ne v i
      simp only [hne, ↓reduceDIte]
      by_cases hi : i.castSucc < v
      · have hval : (v.succAbove i).val = i.val := by
          rw [Fin.succAbove_of_castSucc_lt v i hi]; rfl
        have hlt : (v.succAbove i).val < v.val := by rw [hval]; exact hi
        simp only [hlt, ↓reduceDIte, Sum.inl.injEq]
        exact Fin.ext hval
      · have hle : v ≤ i.castSucc := not_lt.mp hi
        have hval : (v.succAbove i).val = i.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc v i hle]; rfl
        have hnlt : ¬ (v.succAbove i).val < v.val := by
          have : v.val ≤ i.val := hle
          omega
        simp only [hnlt, ↓reduceDIte, Sum.inl.injEq]
        exact Fin.ext (by change (v.succAbove i).val - 1 = i.val; omega)
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp
  right_inv x := by
    by_cases h : x = v
    · simp [h]
    · simp only [h, ↓reduceDIte]
      by_cases hlt : x.val < v.val
      · simp only [hlt, ↓reduceDIte]
        have hi : (⟨x.val, by omega⟩ : Fin m).castSucc < v := hlt
        rw [Fin.succAbove_of_castSucc_lt v _ hi]
        exact Fin.ext rfl
      · simp only [hlt, ↓reduceDIte]
        have hxne : x.val ≠ v.val := fun heq => h (Fin.ext heq)
        have hle : v ≤ (⟨x.val - 1, by omega⟩ : Fin m).castSucc := by
          change v.val ≤ x.val - 1
          omega
        rw [Fin.succAbove_of_le_castSucc v _ hle]
        exact Fin.ext (by change x.val - 1 + 1 = x.val; omega)

lemma splitEquiv_inl {m : ℕ} (v : Fin (m + 1)) (i : Fin m) :
    splitEquiv v (Sum.inl i) = v.succAbove i := rfl

lemma splitEquiv_inr {m : ℕ} (v : Fin (m + 1)) (j : Fin 1) :
    splitEquiv v (Sum.inr j) = v := rfl

lemma exists_succAbove_eq {m : ℕ} (u v : Fin (m + 1)) (huv : u ≠ v) :
    ∃ u' : Fin m, v.succAbove u' = u := by
  let e := splitEquiv v
  rcases h : e.symm u with u' | j
  · refine ⟨u', ?_⟩
    calc v.succAbove u' = e (Sum.inl u') := rfl
      _ = e (e.symm u) := by rw [h]
      _ = u := e.apply_symm_apply u
  · exfalso
    exact huv (by
      calc u = e (e.symm u) := (e.apply_symm_apply u).symm
        _ = e (Sum.inr j) := by rw [h]
        _ = v := rfl)

lemma delVert_compl {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1)) :
    (delVert G v)ᶜ = delVert Gᶜ v := by
  ext i j
  simp [delVert, SimpleGraph.compl_adj, (Fin.succAbove_right_injective).ne_iff]

lemma q_le_of_isolated {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1))
    (hiso : ∀ w, ¬ G.Adj v w) : q G ≤ q (delVert G v) := by
  obtain ⟨B, hB, hcard⟩ := q_spec (delVert G v)
  have hH := isHermitian_of_isSymm hB.1
  let r : ℝ := hH.eigenvalues ⟨0, by omega⟩
  have hr_mem : r ∈ B.charpoly.roots.toFinset := by
    rw [𝓷                    , hH.roots_charpoly_eq_eigenvalues]
    simp [r]
  let M : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
    𝓭                 B 0 0 (𝓎         fun _ _ => r)
  let e := splitEquiv v
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 𝓮              e e M
  have hM_sym : M.IsSymm := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simpa [M] using congrFun (congrFun hB.1 i) j
    · simp [M]
    · simp [M]
    · simp [M]
  have hA_mem : A ∈ S G := by
    refine ⟨?_, ?_⟩
    · ext i j
      simpa [A, 𝒲                     , 𝓀                   , 𝒻                     ] using
        congrFun (congrFun hM_sym (e.symm i)) (e.symm j)
    · intro x y hxy
      have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
      simp only [A, 𝓀                   , 𝒻                     ]
      rcases hx' : e.symm x with i | i <;> rcases hy' : e.symm y with j | j
      · rw [hx, hy, hx', hy', splitEquiv_inl, splitEquiv_inl]
        have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        simpa [M, delVert] using hB.2 i j hij
      · rw [hx, hy, hx', hy', splitEquiv_inl, splitEquiv_inr]
        simp [M, G.adj_comm, hiso]
      · rw [hx, hy, hx', hy', splitEquiv_inr, splitEquiv_inl]
        simp [M, hiso]
      · exfalso
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        exact hne (by rw [hx', hy', hi, hj])
  have hcp : A.charpoly = B.charpoly * (X - C r) := by
    rw [𝔍                      , Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    have hdiag : (𝓎         fun (_ _ : Fin 1) => r) = 𝓿               (fun _ : Fin 1 => r) := by
      ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [hdiag, 𝔉                       , Fin.prod_univ_one]
  have hBne : B.charpoly ≠ 0 := (𝓫                     B).ne_zero
  have hXne : (X - C r : ℝ[X]) ≠ 0 := (𝓢                        r).ne_zero
  have hroots : A.charpoly.roots.toFinset = B.charpoly.roots.toFinset := by
    rw [hcp, 𝓸                    (mul_ne_zero hBne hXne), 𝔄                       ,
      𝓶                    , 𝔀                          ]
    ext z
    simp only [𝒺               , 𝒜                   , or_iff_left_iff_imp]
    rintro rfl
    exact hr_mem
  calc q G ≤ A.charpoly.roots.toFinset.card := q_le G A hA_mem
    _ = B.charpoly.roots.toFinset.card := by rw [hroots]
    _ = q (delVert G v) := hcard

lemma q_single_edge_le_two {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v)
    (hedge : ∀ i j, G.Adj i j ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u)) :
    q G ≤ 2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := 𝓎         fun i j =>
    if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then 1
    else if i = j ∧ i ≠ u ∧ i ≠ v then 1
    else 0
  have hA : A ∈ S G := by
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [𝒲                     , 𝓅              , A]
      by_cases h1 : (j = u ∧ i = v) ∨ (j = v ∧ i = u)
      · have h2 : (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by tauto
        simp [h1, h2]
      · have h2 : ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by tauto
        simp only [h1, h2, ↓reduceIte]
        by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro i j hij
      rw [hedge i j]
      simp only [𝓅              , A, hij, false_and, ↓reduceIte]
      split_ifs with h <;> simp [h]
  have hAA : A * A = 1 := by
    ext i j
    rw [𝒩               , 𝔜               ]
    by_cases hiu : i = u
    · rw [hiu, 𝒰                    v]
      · by_cases hju : u = j
        · rw [← hju]; simp [A, huv]
        · simp [A, huv, huv.symm, hju, Ne.symm hju]
      · intro k _ hkv
        have h0 : A u k = 0 := by simp [A, hkv, huv]
        simp [h0]
      · intro h; exact absurd (𝒞               v) h
    · by_cases hiv : i = v
      · rw [hiv, 𝒰                    u]
        · by_cases hjv : v = j
          · rw [← hjv]; simp [A, huv, huv.symm]
          · simp [A, huv, huv.symm, hjv, Ne.symm hjv]
        · intro k _ hku
          have h0 : A v k = 0 := by simp [A, hku, huv.symm]
          simp [h0]
        · intro h; exact absurd (𝒞               u) h
      · rw [𝒰                    i]
        · by_cases hij : i = j
          · rw [← hij]; simp [A, hiu, hiv]
          · simp [A, hiu, hiv, hij]
        · intro k _ hki
          have h0 : A i k = 0 := by simp [A, hiu, hiv, Ne.symm hki]
          simp [h0]
        · intro h; exact absurd (𝒞               i) h
  have hp : (X ^ 2 - 1 : ℝ[X]).Monic := by
    have h1 : (1 : ℝ[X]).degree < ((X ^ 2 : ℝ[X]).degree) := by simp
    exact (𝓏                      2).sub_of_left h1
  have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 := by
    refine le_trans (𝓨                           _ _) ?_
    simp
  have hzero : aeval A (X ^ 2 - 1 : ℝ[X]) = 0 := by
    simp [sq, hAA]
  exact (q_le_of_annihilator G A hA _ hp.ne_zero hzero).trans hdeg

/- ============================================================================
   SECTION 2: Twin Contraction & Twin Induction
   ============================================================================ -/

def IsTrueTwin {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ G.Adj u v ∧ ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

def IsFalseTwin {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

def IsTwin {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  IsTrueTwin G u v ∨ IsFalseTwin G u v

def HasTwin {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v, IsTwin G u v

lemma isTrueTwin_compl {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    IsTrueTwin Gᶜ u v ↔ IsFalseTwin G u v := by
  constructor
  · rintro ⟨hne, hadj, h⟩
    rw [SimpleGraph.compl_adj] at hadj
    refine ⟨hne, hadj.2, fun w hwu hwv => ?_⟩
    have := h w hwu hwv
    simp only [SimpleGraph.compl_adj, hwu.symm, hwv.symm, ne_eq, not_false_eq_true, true_and,
      not_iff_not] at this
    exact this
  · rintro ⟨hne, hnadj, h⟩
    refine ⟨hne, ⟨hne, hnadj⟩, fun w hwu hwv => ?_⟩
    simp only [SimpleGraph.compl_adj, hwu.symm, hwv.symm, ne_eq, not_false_eq_true, true_and,
      not_iff_not]
    exact h w hwu hwv

lemma isFalseTwin_compl {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    IsFalseTwin Gᶜ u v ↔ IsTrueTwin G u v := by
  simpa [compl_compl] using (@isTrueTwin_compl n Gᶜ u v).symm

lemma isTwin_compl {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    IsTwin Gᶜ u v ↔ IsTwin G u v := by
  simp only [IsTwin, isTrueTwin_compl, isFalseTwin_compl, or_comm]

lemma hasTwin_compl {n : ℕ} {G : SimpleGraph (Fin n)} :
    HasTwin Gᶜ ↔ HasTwin G := by
  simp only [HasTwin, isTwin_compl]

lemma isTwin_symm {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (h : IsTwin G u v) :
    IsTwin G v u := by
  rcases h with ⟨hne, hadj, h⟩ | ⟨hne, hnadj, h⟩
  · exact Or.inl ⟨hne.symm, hadj.symm, fun w h1 h2 => (h w h2 h1).symm⟩
  · exact Or.inr ⟨hne.symm, fun h1 => hnadj h1.symm, fun w h1 h2 => (h w h2 h1).symm⟩

/-- Explicit orthogonal involution mixing `inl u'` and `inr 0`. -/
noncomputable def twinQ {k : ℕ} (u' : Fin (k + 1)) :
    Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) ℝ :=
  let s : ℝ := (𝒣         2)⁻¹
  𝓎         fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j =>
      if i = u' ∧ j = u' then s
      else if i ≠ u' ∧ j ≠ u' ∧ i = j then 1
      else 0
    | Sum.inl i, Sum.inr _ => if i = u' then s else 0
    | Sum.inr _, Sum.inl j => if j = u' then s else 0
    | Sum.inr _, Sum.inr _ => -s

lemma twinQ_isSymm {k : ℕ} (u' : Fin (k + 1)) : (twinQ u').IsSymm := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [twinQ]
  by_cases hi : i = u' <;> by_cases hj : j = u' <;> simp [hi, hj, eq_comm]

lemma inv_sqrt_two_mul_self : (𝒣         2)⁻¹ * (𝒣         2)⁻¹ = (1 : ℝ) / 2 := by
  rw [← mul_inv, 𝔇                  (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma twinQ_mul_self {k : ℕ} (u' : Fin (k + 1)) : twinQ u' * twinQ u' = 1 := by
  ext x y
  rw [𝒩               , 𝓊                   , Fin.sum_univ_one]
  rcases x with i | i <;> rcases y with j | j
  · by_cases hi : i = u'
    · rw [hi, 𝒰                    u']
      · by_cases hj : j = u'
        · rw [hj]
          simp only [twinQ, 𝓅              , and_self, ↓reduceIte, 𝔕                  ]
          rw [inv_sqrt_two_mul_self]; ring
        · simp [twinQ, hj, Ne.symm hj]
      · intro r _ hru
        simp [twinQ, hru]
      · intro h; exact absurd (𝒞               u') h
    · rw [𝒰                    i]
      · by_cases hij : i = j
        · rw [hij]; simp [twinQ, hij ▸ hi]
        · simp [twinQ, hi, hij]
      · intro r _ hri
        simp [twinQ, hi, Ne.symm hri]
      · intro h; exact absurd (𝒞               i) h
  · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    rw [𝒰                    u']
    · by_cases hi : i = u'
      · rw [hi]; simp [twinQ]
      · simp [twinQ, hi]
    · intro r _ hru
      simp [twinQ, hru]
    · intro h; exact absurd (𝒞               u') h
  · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    rw [𝒰                    u']
    · by_cases hj : j = u'
      · rw [hj]; simp [twinQ]
      · simp [twinQ, hj]
    · intro r _ hru
      simp [twinQ, hru]
    · intro h; exact absurd (𝒞               u') h
  · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    rw [𝒰                    u']
    · simp only [twinQ, 𝓅              , ↓reduceIte, 𝔕                  , neg_mul, mul_neg, neg_neg]
      rw [inv_sqrt_two_mul_self]; ring
    · intro r _ hru
      simp [twinQ, hru]
    · intro h; exact absurd (𝒞               u') h

lemma twin_split_step {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hB : B.IsSymm)
    (u' : Fin (k + 1)) (lam : ℝ) :
    let M : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) ℝ :=
      𝓭                 B 0 0 (𝓎         fun _ _ => lam)
    let A := twinQ u' * M * twinQ u'
    A.IsSymm ∧
    A.charpoly = B.charpoly * (X - C lam) ∧
    (∀ i j, i ≠ u' → j ≠ u' → A (Sum.inl i) (Sum.inl j) = B i j) ∧
    (∀ j, j ≠ u' → A (Sum.inl u') (Sum.inl j) = (𝒣         2)⁻¹ * B u' j) ∧
    (∀ j, j ≠ u' → A (Sum.inr 0) (Sum.inl j) = (𝒣         2)⁻¹ * B u' j) ∧
    A (Sum.inl u') (Sum.inr 0) = (B u' u' - lam) / 2 := by
  intro M A
  have hMsym : M.IsSymm := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simpa [M] using congrFun (congrFun hB i) j
    · simp [M]
    · simp [M]
    · simp [M]
  have hQsym := twinQ_isSymm u'
  have hQQ := twinQ_mul_self u'
  have hAsym : A.IsSymm := by
    change (twinQ u' * M * twinQ u')ᵀ = twinQ u' * M * twinQ u'
    rw [𝓋                   , 𝓋                   , hQsym.eq, hMsym.eq, 𝓉               ]
  have hAcp : A.charpoly = B.charpoly * (X - C lam) := by
    change (twinQ u' * M * twinQ u').charpoly = _
    rw [𝔨                       , ← 𝓉               , hQQ, 𝔤             ,
      Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    have hdiag : (𝓎         fun (_ _ : Fin 1) => lam) = 𝓿               (fun _ : Fin 1 => lam) := by
      ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [hdiag, 𝔉                       , Fin.prod_univ_one]
  have hQM_inl_inl : ∀ i j, (twinQ u' * M) (Sum.inl i) (Sum.inl j) =
      if i = u' then (𝒣         2)⁻¹ * B u' j else B i j := by
    intro i j
    rw [𝒩               , 𝓊                   , Fin.sum_univ_one]
    by_cases hi : i = u'
    · rw [hi, 𝒰                    u']
      · simp [twinQ, M]
      · intro r _ hru; simp [twinQ, hru]
      · intro h; exact absurd (𝒞               u') h
    · rw [𝒰                    i]
      · simp [twinQ, M, hi]
      · intro r _ hri; simp [twinQ, hi, Ne.symm hri]
      · intro h; exact absurd (𝒞               i) h
  have hQM_inl_inr : ∀ i, (twinQ u' * M) (Sum.inl i) (Sum.inr 0) =
      if i = u' then (𝒣         2)⁻¹ * lam else 0 := by
    intro i
    rw [𝒩               , 𝓊                   , Fin.sum_univ_one]
    simp [twinQ, M]
  have hQM_inr_inl : ∀ j, (twinQ u' * M) (Sum.inr 0) (Sum.inl j) =
      (𝒣         2)⁻¹ * B u' j := by
    intro j
    rw [𝒩               , 𝓊                   , Fin.sum_univ_one]
    rw [𝒰                    u']
    · simp [twinQ, M]
    · intro r _ hru; simp [twinQ, hru]
    · intro h; exact absurd (𝒞               u') h
  refine ⟨hAsym, hAcp, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    change ((twinQ u' * M) * twinQ u') (Sum.inl i) (Sum.inl j) = B i j
    rw [𝒩               , 𝓊                   , Fin.sum_univ_one, 𝒰                    j]
    · rw [hQM_inl_inl, hQM_inl_inr]; simp [twinQ, hi, hj]
    · intro r _ hrj; simp [twinQ, hj, hrj]
    · intro h; exact absurd (𝒞               j) h
  · intro j hj
    change ((twinQ u' * M) * twinQ u') (Sum.inl u') (Sum.inl j) = (𝒣         2)⁻¹ * B u' j
    rw [𝒩               , 𝓊                   , Fin.sum_univ_one, 𝒰                    j]
    · rw [hQM_inl_inl, hQM_inl_inr]; simp [twinQ, hj]
    · intro r _ hrj; simp [twinQ, hj, hrj]
    · intro h; exact absurd (𝒞               j) h
  · intro j hj
    change ((twinQ u' * M) * twinQ u') (Sum.inr 0) (Sum.inl j) = (𝒣         2)⁻¹ * B u' j
    rw [𝒩               , 𝓊                   , Fin.sum_univ_one, 𝒰                    j]
    · rw [hQM_inr_inl]; simp [twinQ, hj]
    · intro r _ hrj; simp [twinQ, hj, hrj]
    · intro h; exact absurd (𝒞               j) h
  · change ((twinQ u' * M) * twinQ u') (Sum.inl u') (Sum.inr 0) = (B u' u' - lam) / 2
    rw [𝒩               , 𝓊                   , Fin.sum_univ_one, 𝒰                    u']
    · rw [hQM_inl_inl, hQM_inl_inr]
      simp only [twinQ, 𝓅              , ↓reduceIte]
      have hsq := inv_sqrt_two_mul_self
      calc (𝒣         2)⁻¹ * B u' u' * (𝒣         2)⁻¹ + (𝒣         2)⁻¹ * lam * -(𝒣         2)⁻¹
          = ((𝒣         2)⁻¹ * (𝒣         2)⁻¹) * (B u' u' - lam) := by ring
        _ = (B u' u' - lam) / 2 := by rw [hsq]; ring
    · intro r _ hru; simp [twinQ, hru]
    · intro h; exact absurd (𝒞               u') h

lemma twin_split_mem_S {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (u' : Fin (k + 1)) (heu' : v.succAbove u' = u)
    (htwin : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hB : B ∈ S (delVert G v)) (lam : ℝ)
    (hlam : (B u' u' - lam ≠ 0) ↔ G.Adj u v) :
    ∃ A ∈ S G, A.charpoly = B.charpoly * (X - C lam) := by
  let e := splitEquiv v
  set M : Matrix (Fin (k + 1) ⊕ Fin 1) (Fin (k + 1) ⊕ Fin 1) ℝ :=
    𝓭                 B 0 0 (𝓎         fun _ _ => lam)
  set A₀ := twinQ u' * M * twinQ u'
  obtain ⟨hAsym, hAcp, h11, h01, h21, h02⟩ := twin_split_step B hB.1 u' lam
  change A₀.IsSymm at hAsym
  change A₀.charpoly = B.charpoly * (X - C lam) at hAcp
  change ∀ i j, i ≠ u' → j ≠ u' → A₀ (Sum.inl i) (Sum.inl j) = B i j at h11
  change ∀ j, j ≠ u' → A₀ (Sum.inl u') (Sum.inl j) = (𝒣         2)⁻¹ * B u' j at h01
  change ∀ j, j ≠ u' → A₀ (Sum.inr 0) (Sum.inl j) = (𝒣         2)⁻¹ * B u' j at h21
  change A₀ (Sum.inl u') (Sum.inr 0) = (B u' u' - lam) / 2 at h02
  let A := 𝓮              e e A₀
  have hsne : (𝒣         2)⁻¹ ≠ 0 := inv_ne_zero (𝔆.mpr                  (by norm_num))
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    simpa [A, 𝒲                     , 𝓀                   , 𝒻                     ] using
      congrFun (congrFun hAsym (e.symm i)) (e.symm j)
  · intro x y hxy
    have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
    have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    simp only [A, 𝓀                   , 𝒻                     ]
    rcases hx' : e.symm x with i | i <;> rcases hy' : e.symm y with j | j
    · rw [hx, hy, hx', hy', splitEquiv_inl, splitEquiv_inl]
      have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
      by_cases hi : i = u'
      · rw [hi, h01 j (hi ▸ hij).symm, mul_ne_zero_iff, and_iff_right hsne]
        simpa [delVert] using hB.2 u' j (hi ▸ hij)
      · by_cases hj : j = u'
        · have hsym_ij : A₀ (Sum.inl i) (Sum.inl u') = A₀ (Sum.inl u') (Sum.inl i) :=
            hAsym.apply (Sum.inl u') (Sum.inl i)
          rw [hj, hsym_ij, h01 i hi, mul_ne_zero_iff, and_iff_right hsne]
          simpa [delVert, G.adj_comm] using hB.2 u' i (Ne.symm hi)
        · rw [h11 i j hi hj]
          simpa [delVert] using hB.2 i j hij
    · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      rw [hx, hy, hx', hy', splitEquiv_inl, splitEquiv_inr]
      by_cases hi : i = u'
      · rw [hi, h02, heu', div_ne_zero_iff, and_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
        exact hlam
      · have hsym_i0 : A₀ (Sum.inl i) (Sum.inr 0) = A₀ (Sum.inr 0) (Sum.inl i) :=
          hAsym.apply (Sum.inr 0) (Sum.inl i)
        rw [hsym_i0, h21 i hi, mul_ne_zero_iff, and_iff_right hsne]
        have h1 : B u' i ≠ 0 ↔ G.Adj u (v.succAbove i) := by
          simpa [delVert, heu'] using hB.2 u' i (Ne.symm hi)
        have hwu : v.succAbove i ≠ u := by
          rw [← heu']; exact Fin.succAbove_right_injective.ne hi
        have hwv : v.succAbove i ≠ v := Fin.succAbove_ne v i
        rw [h1, htwin (v.succAbove i) hwu hwv, G.adj_comm]
    · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      rw [hx, hy, hx', hy', splitEquiv_inr, splitEquiv_inl]
      by_cases hj : j = u'
      · have hsym_0u : A₀ (Sum.inr 0) (Sum.inl u') = A₀ (Sum.inl u') (Sum.inr 0) :=
          hAsym.apply (Sum.inl u') (Sum.inr 0)
        rw [hj, hsym_0u, h02, heu', G.adj_comm, div_ne_zero_iff,
          and_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
        exact hlam
      · rw [h21 j hj, mul_ne_zero_iff, and_iff_right hsne]
        have h1 : B u' j ≠ 0 ↔ G.Adj u (v.succAbove j) := by
          simpa [delVert, heu'] using hB.2 u' j (Ne.symm hj)
        have hwu : v.succAbove j ≠ u := by
          rw [← heu']; exact Fin.succAbove_right_injective.ne hj
        have hwv : v.succAbove j ≠ v := Fin.succAbove_ne v j
        rw [h1, htwin (v.succAbove j) hwu hwv]
    · exfalso
      have hi0 : i = 0 := Subsingleton.elim i 0
      have hj0 : j = 0 := Subsingleton.elim j 0
      exact hne (by rw [hx', hy', hi0, hj0])
  · rw [𝔍                      ]
    exact hAcp

lemma q_le_of_true_twin {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (ht : IsTrueTwin G u v) (hq : 2 ≤ q (delVert G v)) :
    q G ≤ q (delVert G v) := by
  obtain ⟨B, hB, hcard⟩ := q_spec (delVert G v)
  have hcard2 : 2 ≤ B.charpoly.roots.toFinset.card := by omega
  obtain ⟨u', heu'⟩ := exists_succAbove_eq u v ht.1
  have hex : ∃ lam ∈ B.charpoly.roots.toFinset, lam ≠ B u' u' := by
    by_contra hall
    push Not at hall
    have hsub : B.charpoly.roots.toFinset ⊆ {B u' u'} := fun x hx =>
      𝒜.mpr                    (hall x hx)
    have hle := 𝒧                   hsub
    simp at hle
    omega
  obtain ⟨lam, hlam_mem, hlam_ne⟩ := hex
  have hcond : (B u' u' - lam ≠ 0) ↔ G.Adj u v := by
    simp only [ht.2.1, iff_true]
    exact sub_ne_zero.mpr (Ne.symm hlam_ne)
  obtain ⟨A, hA, hcp⟩ := twin_split_mem_S G u v u' heu' ht.2.2 B hB lam hcond
  have hBne : B.charpoly ≠ 0 := (𝓫                     B).ne_zero
  have hXne : (X - C lam : ℝ[X]) ≠ 0 := (𝓢                        lam).ne_zero
  have hroots : A.charpoly.roots.toFinset = B.charpoly.roots.toFinset := by
    rw [hcp, 𝓸                    (mul_ne_zero hBne hXne), 𝔄                       ,
      𝓶                    , 𝔀                          ]
    ext z
    simp only [𝒺               , 𝒜                   , or_iff_left_iff_imp]
    rintro rfl
    exact hlam_mem
  calc q G ≤ A.charpoly.roots.toFinset.card := q_le G A hA
    _ = B.charpoly.roots.toFinset.card := by rw [hroots]
    _ = q (delVert G v) := hcard

lemma q_le_of_false_twin {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (hf : IsFalseTwin G u v) :
    q G ≤ q (delVert G v) + 1 := by
  obtain ⟨B, hB, hcard⟩ := q_spec (delVert G v)
  obtain ⟨u', heu'⟩ := exists_succAbove_eq u v hf.1
  let lam := B u' u'
  have hcond : (B u' u' - lam ≠ 0) ↔ G.Adj u v := by
    simp [lam, hf.2.1]
  obtain ⟨A, hA, hcp⟩ := twin_split_mem_S G u v u' heu' hf.2.2 B hB lam hcond
  have hBne : B.charpoly ≠ 0 := (𝓫                     B).ne_zero
  have hXne : (X - C lam : ℝ[X]) ≠ 0 := (𝓢                        lam).ne_zero
  have hroots : A.charpoly.roots.toFinset ⊆ insert lam B.charpoly.roots.toFinset := by
    rw [hcp, 𝓸                    (mul_ne_zero hBne hXne), 𝔄                       ,
      𝓶                    , 𝔀                          ]
    intro z hz
    simp only [𝒺               , 𝒜                   , 𝒝                ] at hz ⊢
    tauto
  calc q G ≤ A.charpoly.roots.toFinset.card := q_le G A hA
    _ ≤ (insert lam B.charpoly.roots.toFinset).card := 𝒧                   hroots
    _ ≤ B.charpoly.roots.toFinset.card + 1 := 𝓻                     _ _
    _ = q (delVert G v) + 1 := by rw [hcard]

lemma twin_induction_true {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (ht : IsTrueTwin G u v)
    (hIH : q (delVert G v) + q (delVert G v)ᶜ ≤ (k + 1) + 2) :
    q G + q Gᶜ ≤ (k + 2) + 2 := by
  by_cases hadj : ∃ a b, (delVert G v).Adj a b
  · obtain ⟨a, b, hab⟩ := hadj
    have hq2 : 2 ≤ q (delVert G v) := two_le_q_of_adj hab
    have h1 : q G ≤ q (delVert G v) := q_le_of_true_twin G u v ht hq2
    have hfc : IsFalseTwin Gᶜ u v := isFalseTwin_compl.mpr ht
    have h2 : q Gᶜ ≤ q (delVert Gᶜ v) + 1 := q_le_of_false_twin Gᶜ u v hfc
    rw [← delVert_compl] at h2
    omega
  · push Not at hadj
    have hedge : ∀ i j, G.Adj i j ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
      intro i j
      constructor
      · intro hij
        by_cases hiv : i = v
        · by_cases hju : j = u
          · exact Or.inr ⟨hiv, hju⟩
          · exfalso
            have hjv : j ≠ v := fun h => G.ne_of_adj hij (hiv.trans h.symm)
            have hiu : G.Adj u j := (ht.2.2 j hju hjv).mpr (hiv ▸ hij)
            obtain ⟨u', hu'⟩ := exists_succAbove_eq u v ht.1
            obtain ⟨j', hj'⟩ := exists_succAbove_eq j v hjv
            exact hadj u' j' (by simpa [delVert, hu', hj'] using hiu)
        · by_cases hjv : j = v
          · by_cases hiu : i = u
            · exact Or.inl ⟨hiu, hjv⟩
            · exfalso
              have hui : G.Adj u i := (ht.2.2 i hiu hiv).mpr (hjv ▸ hij.symm)
              obtain ⟨u', hu'⟩ := exists_succAbove_eq u v ht.1
              obtain ⟨i', hi'⟩ := exists_succAbove_eq i v hiv
              exact hadj u' i' (by simpa [delVert, hu', hi'] using hui)
          · exfalso
            obtain ⟨i', hi'⟩ := exists_succAbove_eq i v hiv
            obtain ⟨j', hj'⟩ := exists_succAbove_eq j v hjv
            exact hadj i' j' (by simpa [delVert, hi', hj'] using hij)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ht.2.1
        · exact ht.2.1.symm
    have hq1 : q G ≤ 2 := q_single_edge_le_two G u v ht.1 hedge
    have hq2 : q Gᶜ ≤ k + 2 := q_le_card Gᶜ
    omega

lemma twin_induction {k : ℕ} (G : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2))
    (ht : IsTwin G u v)
    (hIH : q (delVert G v) + q (delVert G v)ᶜ ≤ (k + 1) + 2) :
    q G + q Gᶜ ≤ (k + 2) + 2 := by
  rcases ht with htrue | hfalse
  · exact twin_induction_true G u v htrue hIH
  · have htc : IsTrueTwin Gᶜ u v := isTrueTwin_compl.mpr hfalse
    have hIHc : q (delVert Gᶜ v) + q (delVert Gᶜ v)ᶜ ≤ (k + 1) + 2 := by
      rw [← delVert_compl, compl_compl]
      omega
    have := twin_induction_true Gᶜ u v htc hIHc
    rw [compl_compl] at this
    omega

/- ============================================================================
   SECTION 3: The Strong Spectral Property (SSP) Supergraph Theorem
   ============================================================================ -/

def HasSSP {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : Prop :=
  ∀ X : Matrix α α ℝ, X.IsSymm →
    (∀ i, X i i = 0) → (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A → X = 0

lemma hasSSP_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℝ} (hSSP : HasSSP A) :
    HasSSP (𝓮              e e A) := by
  intro X hXsym hXdiag hXzero hcomm
  let Y : Matrix α α ℝ := 𝓮              e.symm e.symm X
  have hYsym : Y.IsSymm := by
    ext i j
    simpa [Y, 𝒲                     , 𝓀                   , 𝒻                     ] using
      hXsym.apply (e i) (e j)
  have hYdiag : ∀ i, Y i i = 0 := fun i => by
    simpa [Y, 𝓀                   , 𝒻                     ] using hXdiag (e i)
  have hYzero : ∀ i j, A i j ≠ 0 → Y i j = 0 := fun i j hij => by
    have hA' : 𝓮              e e A (e i) (e j) ≠ 0 := by
      simpa [𝓀                   , 𝒻                     ] using hij
    simpa [Y, 𝓀                   , 𝒻                     ] using hXzero (e i) (e j) hA'
  have hYcomm : A * Y = Y * A := by
    ext i j
    have h := congrFun (congrFun hcomm (e i)) (e j)
    simp only [𝒩               , 𝓀                   , 𝒻                     ] at h ⊢
    have hL : ∑ x : β, A (e.symm (e i)) (e.symm x) * X x (e j) = ∑ k : α, A i k * Y k j :=
      𝔙                 e.symm _ _ fun x => by simp [Y, 𝓀                   , 𝒻                     ]
    have hR : ∑ x : β, X (e i) x * A (e.symm x) (e.symm (e j)) = ∑ k : α, Y i k * A k j :=
      𝔙                 e.symm _ _ fun x => by simp [Y, 𝓀                   , 𝒻                     ]
    rw [← hL, ← hR]
    exact h
  have hY0 : Y = 0 := hSSP Y hYsym hYdiag hYzero hYcomm
  ext i j
  have := congrFun (congrFun hY0 (e.symm i)) (e.symm j)
  simpa [Y, 𝓀                   , 𝒻                     ] using this

/-- Upper-triangular off-diagonal index type for skew-symmetric matrices on `Fin n`. -/
abbrev SkewIdx (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Upper-triangular zero-entry index type for a matrix `A` on `Fin n`. -/
abbrev ZeroIdx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ A p.1 p.2 = 0 }

def toSkew {n : ℕ} (k : SkewIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  𝓎         fun i j =>
    if h1 : i < j then k ⟨(i, j), h1⟩
    else if h2 : j < i then -k ⟨(j, i), h2⟩
    else 0

lemma toSkew_transpose {n : ℕ} (k : SkewIdx n → ℝ) : (toSkew k)ᵀ = -toSkew k := by
  ext i j
  simp only [𝒲                     , 𝔝               , toSkew, 𝓅              ]
  rcases lt_trichotomy i j with h | rfl | h
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt h)
    simp [h, hnot]
  · simp
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt h)
    simp [h, hnot]

lemma toSkew_zero {n : ℕ} : toSkew (0 : SkewIdx n → ℝ) = 0 := by
  ext i j
  simp only [toSkew, 𝓅              , 𝓬                , Pi.zero_apply, neg_zero]
  split_ifs <;> rfl

lemma toSkew_smul {n : ℕ} (t : ℝ) (k : SkewIdx n → ℝ) : toSkew (t • k) = t • toSkew k := by
  ext i j
  simp only [toSkew, 𝓅              , 𝓦                , Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma toSkew_neg {n : ℕ} (k : SkewIdx n → ℝ) : toSkew (-k) = -toSkew k := by
  ext i j
  simp only [toSkew, 𝓅              , 𝔝               , Pi.neg_apply]
  split_ifs <;> ring

lemma det_one_sub_skew_ne_zero {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = -K) :
    (1 - K).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := (𝔚                                (M := 1 - K)).mpr hdet
  have hKv : K *ᵥ v = v := by
    have h1 : (1 - K) *ᵥ v = v - K *ᵥ v := by
      rw [𝔶                , 𝕠                ]
    rw [h1] at hv
    exact (sub_eq_zero.mp hv).symm
  have hdot : v ⬝ᵥ (K *ᵥ v) = 0 := by
    have hsym : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
      calc v ⬝ᵥ (K *ᵥ v) = (v ᵥ* K) ⬝ᵥ v := 𝕧                        v K v
        _ = (Kᵀ *ᵥ v) ⬝ᵥ v := by rw [𝕣                      ]
        _ = ((-K) *ᵥ v) ⬝ᵥ v := by rw [hK]
        _ = -(K *ᵥ v ⬝ᵥ v) := by rw [𝕡                , neg_dotProduct]
        _ = -(v ⬝ᵥ (K *ᵥ v)) := by rw [dotProduct_comm]
    linarith
  rw [hKv] at hdot
  have hsum : ∑ i : Fin n, v i * v i = 0 := hdot
  have hall : ∀ i ∈ (𝒥           : Finset (Fin n)), v i * v i = 0 :=
    (𝓵                                (fun i _ => mul_self_nonneg (v i))).mp hsum
  apply hv_ne
  funext i
  exact mul_self_eq_zero.mp (hall i (𝒞               i))

noncomputable def cayleyQ {n : ℕ} (k : SkewIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - toSkew k).det⁻¹ • ((1 + toSkew k) * (1 - toSkew k).adjugate)

lemma cayleyQ_zero {n : ℕ} : cayleyQ (0 : SkewIdx n → ℝ) = 1 := by
  simp [cayleyQ, toSkew_zero]

lemma one_sub_mul_cayleyQ {n : ℕ} (k : SkewIdx n → ℝ) :
    (1 - toSkew k) * cayleyQ k = 1 + toSkew k := by
  set K := toSkew k
  have hd : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hcomm : (1 - K) * (1 + K) = (1 + K) * (1 - K) := by noncomm_ring
  calc (1 - K) * cayleyQ k
      = (1 - K).det⁻¹ • ((1 - K) * ((1 + K) * (1 - K).adjugate)) := by
          rw [cayleyQ, 𝓣              ]
    _ = (1 - K).det⁻¹ • (((1 + K) * (1 - K)) * (1 - K).adjugate) := by
          rw [← 𝓉               , hcomm]
    _ = (1 - K).det⁻¹ • ((1 + K) * ((1 - K).det • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [𝓉               , 𝔖                  ]
    _ = ((1 - K).det⁻¹ * (1 - K).det) • (1 + K) := by
          rw [𝓣              , 𝔒             , smul_smul]
    _ = 1 + K := by rw [inv_mul_cancel₀ hd, one_smul]

lemma cayleyQ_mul_one_sub {n : ℕ} (k : SkewIdx n → ℝ) :
    cayleyQ k * (1 - toSkew k) = 1 + toSkew k := by
  set K := toSkew k
  have hd : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  calc cayleyQ k * (1 - K)
      = (1 - K).det⁻¹ • (((1 + K) * (1 - K).adjugate) * (1 - K)) := by
          rw [cayleyQ, 𝓾              ]
    _ = (1 - K).det⁻¹ • ((1 + K) * ((1 - K).det • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [𝓉               , 𝔱                  ]
    _ = ((1 - K).det⁻¹ * (1 - K).det) • (1 + K) := by
          rw [𝓣              , 𝔒             , smul_smul]
    _ = 1 + K := by rw [inv_mul_cancel₀ hd, one_smul]

lemma cayleyQ_transpose {n : ℕ} (k : SkewIdx n → ℝ) :
    (cayleyQ k)ᵀ = cayleyQ (-k) := by
  set K := toSkew k
  have h1 : (cayleyQ k)ᵀ * (1 + K) = 1 - K := by
    have h := congrArg 𝕛                (one_sub_mul_cayleyQ k)
    rw [𝓋                   , 𝔓                   , 𝕚                   , 𝕙                   ,
      toSkew_transpose k, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  have h2 : cayleyQ (-k) * (1 + K) = 1 - K := by
    have h := cayleyQ_mul_one_sub (-k)
    rw [toSkew_neg k, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  have hd : (1 + K).det ≠ 0 := by
    have h := det_one_sub_skew_ne_zero (toSkew_transpose (-k))
    rwa [toSkew_neg k, sub_neg_eq_add] at h
  have hcancel : ∀ M N : Matrix (Fin n) (Fin n) ℝ, M * (1 + K) = N * (1 + K) → M = N := by
    intro M N hMN
    have := congrArg (fun X => (1 + K).det⁻¹ • (X * (1 + K).adjugate)) hMN
    simp only [𝓉               , 𝔖                  , 𝓣              , 𝔒             ,
      smul_smul, inv_mul_cancel₀ hd, one_smul] at this
    exact this
  exact hcancel _ _ (h1.trans h2.symm)

lemma cayleyQ_mul_transpose {n : ℕ} (k : SkewIdx n → ℝ) :
    cayleyQ k * (cayleyQ k)ᵀ = 1 := by
  set K := toSkew k
  have hd1 : (1 - K).det ≠ 0 := det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hd2 : (1 + K).det ≠ 0 := by
    have h := det_one_sub_skew_ne_zero (toSkew_transpose (-k))
    rwa [toSkew_neg k, sub_neg_eq_add] at h
  have hT : (cayleyQ k)ᵀ * (1 + K) = 1 - K := by
    rw [cayleyQ_transpose]
    have h := cayleyQ_mul_one_sub (-k)
    rwa [toSkew_neg k, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have hmid : (1 - K) * (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K) = (1 - K) * (1 : Matrix (Fin n) (Fin n) ℝ) * (1 + K) := by
    calc (1 - K) * (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K)
        = ((1 - K) * cayleyQ k) * ((cayleyQ k)ᵀ * (1 + K)) := by simp [𝓉               ]
      _ = (1 + K) * (1 - K) := by rw [one_sub_mul_cayleyQ, hT]
      _ = (1 - K) * (1 + K) := by noncomm_ring
      _ = (1 - K) * 1 * (1 + K) := by simp
  have hleft : (cayleyQ k * (cayleyQ k)ᵀ) * (1 + K) = 1 + K := by
    have := congrArg (fun X => (1 - K).det⁻¹ • ((1 - K).adjugate * X)) hmid
    simp only [← 𝓉               , 𝔱                  , 𝓾              , 𝔤             ,
      smul_smul, inv_mul_cancel₀ hd1, one_smul] at this
    exact this
  have hright := congrArg (fun X => (1 + K).det⁻¹ • (X * (1 + K).adjugate)) hleft
  simp only [𝓉               , 𝔖                  , 𝓣              , 𝔒             ,
    smul_smul, inv_mul_cancel₀ hd2, one_smul] at hright
  exact hright

lemma cayleyQ_transpose_mul {n : ℕ} (k : SkewIdx n → ℝ) :
    (cayleyQ k)ᵀ * cayleyQ k = 1 := by
  have h := cayleyQ_mul_transpose (-k)
  rwa [cayleyQ_transpose, neg_neg, ← cayleyQ_transpose] at h

noncomputable def cayleyPhi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : SkewIdx n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  cayleyQ k * A * (cayleyQ k)ᵀ

lemma cayleyPhi_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : cayleyPhi A 0 = A := by
  simp [cayleyPhi, cayleyQ_zero]

lemma cayleyPhi_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (k : SkewIdx n → ℝ) : (cayleyPhi A k).IsSymm := by
  change (cayleyQ k * A * (cayleyQ k)ᵀ)ᵀ = cayleyQ k * A * (cayleyQ k)ᵀ
  rw [𝓋                   , 𝓋                   , 𝕘                         , hA.eq,
    𝓉               ]

lemma cayleyPhi_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : SkewIdx n → ℝ) :
    (cayleyPhi A k).charpoly = A.charpoly := by
  change (cayleyQ k * A * (cayleyQ k)ᵀ).charpoly = A.charpoly
  rw [𝔨                       , ← 𝓉               , cayleyQ_transpose_mul, 𝔤             ]

lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using 𝕽                with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hprod : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact 𝕶                  ha
    rw [hprod]
    exact (hf a (𝕼                      a s)).mul
      (ih fun i hi => hf i (𝓓                        hi))

lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : E → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j)) :
    ContDiff ℝ 1 (fun x => (M x).det) := by
  have hdet : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    funext x
    rw [𝕩               ]
    refine 𝓔                rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_finset_prod 𝒥           (fun i x => M x (σ i) i) (fun i _ => hM (σ i) i)

lemma contDiff_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : E → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j))
    (i j : Fin n) :
    ContDiff ℝ 1 (fun x => (M x).adjugate i j) := by
  have hadj : (fun x => (M x).adjugate i j) =
      fun x => ((M x).updateRow j (Pi.single i 1)).det := by
    funext x; exact 𝕫                     (M x) i j
  rw [hadj]
  refine contDiff_matrix_det (fun x => (M x).updateRow j (Pi.single i 1)) fun r s => ?_
  by_cases hr : r = j
  · subst hr
    simpa [𝕖                    ] using contDiff_const
  · simpa [𝕗                   hr] using hM r s

lemma contDiff_toSkew_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => toSkew k i j) := by
  simp only [toSkew, 𝓅              ]
  split_ifs with h1 h2
  · exact contDiff_apply ℝ ℝ (⟨(i, j), h1⟩ : SkewIdx n)
  · exact (contDiff_apply ℝ ℝ (⟨(j, i), h2⟩ : SkewIdx n)).neg
  · exact contDiff_const

lemma contDiff_cayleyQ_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => cayleyQ k i j) := by
  have h1sub : ∀ r s, ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k) r s) := fun r s =>
    contDiff_const.sub (contDiff_toSkew_entry r s)
  have h1add : ∀ r s, ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 + toSkew k) r s) := fun r s =>
    contDiff_const.add (contDiff_toSkew_entry r s)
  have hdet : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k).det) :=
    contDiff_matrix_det (fun k => 1 - toSkew k) h1sub
  have hdet_inv : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => (1 - toSkew k).det⁻¹) :=
    hdet.inv fun k => det_one_sub_skew_ne_zero (toSkew_transpose k)
  have hprod : ContDiff ℝ 1 (fun k : SkewIdx n → ℝ =>
      ((1 + toSkew k) * (1 - toSkew k).adjugate) i j) := by
    have heq : (fun k : SkewIdx n → ℝ => ((1 + toSkew k) * (1 - toSkew k).adjugate) i j) =
        fun k => ∑ r : Fin n, (1 + toSkew k) i r * (1 - toSkew k).adjugate r j := by
      funext k; exact 𝒩               
    rw [heq]
    exact ContDiff.sum fun r _ => (h1add i r).mul (contDiff_matrix_adjugate _ h1sub r j)
  simpa [cayleyQ, 𝓦                , smul_eq_mul] using hdet_inv.mul hprod

lemma contDiff_cayleyPhi_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun k : SkewIdx n → ℝ => cayleyPhi A k i j) := by
  have heq : (fun k : SkewIdx n → ℝ => cayleyPhi A k i j) =
      fun k => ∑ r : Fin n, ∑ s : Fin n, cayleyQ k i r * A r s * cayleyQ k j s := by
    funext k
    simp only [cayleyPhi, 𝒩               , 𝒲                     , 𝕄             ]
    rw [𝕂              ]
  rw [heq]
  exact ContDiff.sum fun r _ => ContDiff.sum fun s _ =>
    ((contDiff_cayleyQ_entry i r).mul contDiff_const).mul (contDiff_cayleyQ_entry j s)

lemma hasDerivAt_cayleyQ_line {n : ℕ} (h : SkewIdx n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cayleyQ (t • h) i j) (2 * toSkew h i j) 0 := by
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • h) := contDiff_id.smul contDiff_const
  have hdiff : ∀ r s, DifferentiableAt ℝ (fun t : ℝ => cayleyQ (t • h) r s) 0 := fun r s =>
    ((contDiff_cayleyQ_entry r s).comp hline).differentiable one_ne_zero 0
  let D : Matrix (Fin n) (Fin n) ℝ := 𝓎         fun r s => deriv (fun t : ℝ => cayleyQ (t • h) r s) 0
  have hD : ∀ r s, HasDerivAt (fun t : ℝ => cayleyQ (t • h) r s) (D r s) 0 := fun r s =>
    (hdiff r s).hasDerivAt
  have hH : ∀ r s, HasDerivAt (fun t : ℝ => (1 - t • toSkew h) r s) (-toSkew h r s) 0 := fun r s => by
    have h0 : (fun t : ℝ => (1 - t • toSkew h) r s) =
        fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) r s - t * toSkew h r s := by
      funext t; simp [smul_eq_mul]
    rw [h0]
    simpa using (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) r s)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (toSkew h r s))
  have hlhs : HasDerivAt
      (fun t : ℝ => ∑ r : Fin n, (1 - t • toSkew h) i r * cayleyQ (t • h) r j)
      (∑ r : Fin n, (-toSkew h i r * cayleyQ 0 r j +
        (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j)) 0 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    simpa [zero_smul] using (hH i r).fun_mul (hD r j)
  have hfun_eq : (fun t : ℝ => ∑ r : Fin n, (1 - t • toSkew h) i r * cayleyQ (t • h) r j) =
      fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + t * toSkew h i j := by
    funext t
    have hmul := congrFun (congrFun (one_sub_mul_cayleyQ (t • h)) i) j
    rw [toSkew_smul] at hmul
    simpa [𝒩               , smul_eq_mul] using hmul
  have hrhs : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + t * toSkew h i j)
      (toSkew h i j) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (toSkew h i j))
  rw [hfun_eq] at hlhs
  have heq := hlhs.unique hrhs
  have hsum : ∑ r : Fin n, (-toSkew h i r * cayleyQ 0 r j +
      (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j) = -toSkew h i j + D i j := by
    rw [𝓴                     , cayleyQ_zero]
    have h1 : ∑ r : Fin n, -toSkew h i r * (1 : Matrix (Fin n) (Fin n) ℝ) r j = -toSkew h i j := by
      rw [𝒰                    j]
      · simp
      · intro r _ hrj; simp [𝔃                   hrj]
      · intro h0; exact absurd (𝒞               j) h0
    have h2 : ∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i r * D r j = D i j := by
      rw [𝒰                    i]
      · simp
      · intro r _ hri; simp [𝔃                   (Ne.symm hri)]
      · intro h0; exact absurd (𝒞               i) h0
    rw [h1, h2]
  have hDij : D i j = 2 * toSkew h i j := by linarith
  rw [← hDij]
  exact hD i j

lemma hasDerivAt_cayleyPhi_line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : SkewIdx n → ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cayleyPhi A (t • h) i j)
      (2 * (toSkew h * A - A * toSkew h) i j) 0 := by
  have heq : (fun t : ℝ => cayleyPhi A (t • h) i j) =
      fun t => ∑ r : Fin n, ∑ s : Fin n,
        (cayleyQ (t • h) i r * A r s) * cayleyQ (t • h) j s := by
    funext t
    simp only [cayleyPhi, 𝒩               , 𝒲                     , 𝕄             ]
    rw [𝕂              ]
  rw [heq]
  have hd : HasDerivAt
      (fun t : ℝ => ∑ r : Fin n, ∑ s : Fin n,
        (cayleyQ (t • h) i r * A r s) * cayleyQ (t • h) j s)
      (∑ r : Fin n, ∑ s : Fin n,
        ((2 * toSkew h i r * A r s) * (1 : Matrix (Fin n) (Fin n) ℝ) j s +
          ((1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s) * (2 * toSkew h j s))) 0 := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => cayleyQ (t • h) i r * A r s)
        (2 * toSkew h i r * A r s) 0 :=
      (hasDerivAt_cayleyQ_line h i r).mul_const (A r s)
    have h2 : HasDerivAt (fun t : ℝ => cayleyQ (t • h) j s) (2 * toSkew h j s) 0 :=
      hasDerivAt_cayleyQ_line h j s
    simpa [zero_smul, cayleyQ_zero] using h1.fun_mul h2
  have hval : (∑ r : Fin n, ∑ s : Fin n,
      ((2 * toSkew h i r * A r s) * (1 : Matrix (Fin n) (Fin n) ℝ) j s +
        ((1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s) * (2 * toSkew h j s))) =
      2 * (toSkew h * A - A * toSkew h) i j := by
    simp only [𝓴                     ]
    have h1 : ∑ r : Fin n, ∑ s : Fin n,
        2 * toSkew h i r * A r s * (1 : Matrix (Fin n) (Fin n) ℝ) j s =
        2 * (toSkew h * A) i j := by
      have hinner : ∀ r : Fin n, ∑ s : Fin n,
          2 * toSkew h i r * A r s * (1 : Matrix (Fin n) (Fin n) ℝ) j s =
          2 * (toSkew h i r * A r j) := fun r => by
        rw [𝒰                    j]
        · simp [mul_assoc]
        · intro s _ hsj; simp [𝔃                   (Ne.symm hsj)]
        · intro h0; exact absurd (𝒞               j) h0
      simp_rw [hinner, ← 𝕆             , 𝒩               ]
    have h2 : ∑ r : Fin n, ∑ s : Fin n,
        (1 : Matrix (Fin n) (Fin n) ℝ) i r * A r s * (2 * toSkew h j s) =
        -(2 * (A * toSkew h) i j) := by
      rw [𝒰                    i]
      · simp only [𝔕                  , one_mul]
        have hskew : ∀ s : Fin n, toSkew h j s = -toSkew h s j := fun s => by
          have := congrFun (congrFun (toSkew_transpose h) s) j
          simpa [𝒲                     ] using this
        simp_rw [hskew]
        rw [𝒩               , 𝕆             , ← 𝕯                     ]
        refine 𝓔                rfl fun s _ => by ring
      · intro r _ hri
        simp [𝔃                   (Ne.symm hri)]
      · intro h0; exact absurd (𝒞               i) h0
    rw [h1, h2, 𝕞               ]
    ring
  rwa [hval] at hd

lemma q_le_of_ssp_subgraph {n : ℕ} {G₀ G : SimpleGraph (Fin n)} (hle : G₀ ≤ G)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S G₀) (hSSP : HasSSP A) :
    q G ≤ A.charpoly.roots.toFinset.card := by
  classical
  let f : (SkewIdx n → ℝ) → (ZeroIdx A → ℝ) := fun k p => cayleyPhi A k p.1.1 p.1.2
  have hf_cd : ContDiff ℝ 1 f := contDiff_pi.mpr fun p => contDiff_cayleyPhi_entry A p.1.1 p.1.2
  have hf_strict : HasStrictFDerivAt f (fderiv ℝ f 0) 0 :=
    hf_cd.contDiffAt.hasStrictFDerivAt one_ne_zero
  have hderiv : ∀ (h : SkewIdx n → ℝ) (p : ZeroIdx A),
      fderiv ℝ f 0 h p = 2 * (toSkew h * A - A * toSkew h) p.1.1 p.1.2 := by
    intro h p
    have hcomp : HasDerivAt (fun t : ℝ => f (t • h)) (fderiv ℝ f 0 h) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • h) h 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
      have hf0' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • h) := by
        simpa [zero_smul] using hf_strict.hasFDerivAt
      exact hf0'.comp_hasDerivAt (0 : ℝ) h1
    have hp1 : HasDerivAt (fun t : ℝ => cayleyPhi A (t • h) p.1.1 p.1.2) (fderiv ℝ f 0 h p) 0 :=
      (hasDerivAt_pi.mp hcomp) p
    have hp2 := hasDerivAt_cayleyPhi_line A h p.1.1 p.1.2
    exact hp1.unique hp2
  have hsurj : LinearMap.range (fderiv ℝ f 0).toLinearMap = ⊤ := by
    by_contra hne
    have hlt : LinearMap.range (fderiv ℝ f 0).toLinearMap < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    let w : ZeroIdx A → ℝ := fun p => φ (Pi.single p 1)
    have hφ_eq : ∀ y : ZeroIdx A → ℝ, φ y = ∑ p : ZeroIdx A, w p * y p := by
      intro y
      have hy : y = ∑ p : ZeroIdx A, y p • Pi.single p (1 : ℝ) := by
        ext q
        simp [𝕰               , Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine 𝓔                rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hφ_ne
      ext p
      exact congrFun hw0 p
    let Y : Matrix (Fin n) (Fin n) ℝ := 𝓎         fun i j =>
      if h1 : i < j then
        if h0 : A i j = 0 then w ⟨(i, j), ⟨h1, h0⟩⟩ else 0
      else if h2 : j < i then
        if h0 : A j i = 0 then w ⟨(j, i), ⟨h2, h0⟩⟩ else 0
      else 0
    have hYsym : Y.IsSymm := by
      ext i j
      simp only [𝒲                     , Y, 𝓅              ]
      rcases lt_trichotomy i j with h | rfl | h
      · have hn : ¬ j < i := not_lt.mpr (le_of_lt h)
        simp [h, hn]
      · simp
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        simp [h, hn]
    have hYdiag : ∀ i, Y i i = 0 := fun i => by simp [Y]
    have hYzero : ∀ i j, A i j ≠ 0 → Y i j = 0 := by
      intro i j hij
      simp only [Y, 𝓅              ]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, hij]
      · simp
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        have hji : A j i ≠ 0 := by rwa [hA.1.apply i j]
        simp [h, hn, hji]
    have htr : ∀ h : SkewIdx n → ℝ, 𝓥            ((A * Y - Y * A) * toSkew h) = 0 := by
      intro h
      let H := toSkew h
      let M := H * A - A * H
      have hMsym : M.IsSymm := by
        change (H * A - A * H)ᵀ = H * A - A * H
        rw [𝔓                   , 𝓋                   , 𝓋                   ,
          toSkew_transpose h, hA.1.eq]
        noncomm_ring
      have htr_eq : 𝓥            ((A * Y - Y * A) * H) = 𝓥            (Y * M) := by
        rw [𝕝             , 𝕢             , 𝔺               , 𝔺               ]
        have h1 : 𝓥            (A * Y * H) = 𝓥            (Y * (H * A)) := by
          rw [𝓉               , 𝕜                     A (Y * H), 𝓉               ]
        have h2 : 𝓥            (Y * A * H) = 𝓥            (Y * (A * H)) := by
          rw [𝓉               ]
        rw [h1, h2]
      rw [htr_eq]
      simp only [𝓥           , 𝕨                ]
      have hsum_eq : ∑ i : Fin n, (Y * M) i i = ∑ p : ZeroIdx A, w p * (2 * M p.1.1 p.1.2) := by
        simp_rw [𝒩               ]
        have hsplit : ∑ i : Fin n, ∑ j : Fin n, Y i j * M j i =
            ∑ x : Fin n × Fin n, Y x.1 x.2 * M x.1 x.2 := by
          rw [𝔐                    ]
          refine 𝓔                rfl fun i _ => 𝓔                rfl fun j _ => ?_
          rw [hMsym.apply i j]
        rw [hsplit]
        have hpoint : ∀ x : Fin n × Fin n, Y x.1 x.2 * M x.1 x.2 =
            (if x.1 < x.2 ∧ A x.1 x.2 = 0 then Y x.1 x.2 * M x.1 x.2 else 0) +
            (if x.2 < x.1 ∧ A x.2 x.1 = 0 then Y x.1 x.2 * M x.1 x.2 else 0) := by
          intro ⟨i, j⟩
          rcases lt_trichotomy i j with h | rfl | h
          · have hn : ¬ j < i := not_lt.mpr (le_of_lt h)
            by_cases h0 : A i j = 0
            · simp [h, hn, h0]
            · have hY0 : Y i j = 0 := by dsimp [Y]; simp [h, h0]
              simp [h, hn, h0, hY0]
          · have hY0 : Y i i = 0 := hYdiag i
            simp [hY0]
          · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
            by_cases h0 : A j i = 0
            · simp [h, hn, h0]
            · have hY0 : Y i j = 0 := by dsimp [Y]; simp [h, hn, h0]
              simp [h, hn, h0, hY0]
        rw [𝓔                rfl fun x _ => hpoint x]
        rw [𝓴                     , ← 𝔸                , ← 𝔸                ]
        have hsum1 : ∑ x ∈ 𝒥.filter           (fun x : Fin n × Fin n => x.1 < x.2 ∧ A x.1 x.2 = 0),
            Y x.1 x.2 * M x.1 x.2 = ∑ p : ZeroIdx A, w p * M p.1.1 p.1.2 := by
          symm
          refine 𝕅              (fun p _ => p.1)
            (fun p _ => by simp [p.2.1, p.2.2])
            (fun p₁ _ p₂ _ heq => Subtype.ext heq)
            (fun x hx => by
              simp only [𝒢                , 𝒞              , true_and] at hx
              exact ⟨⟨x, hx⟩, 𝒞               _, rfl⟩)
            (fun p _ => by simp [Y, p.2.1, p.2.2])
        have hsum2 : ∑ x ∈ 𝒥.filter           (fun x : Fin n × Fin n => x.2 < x.1 ∧ A x.2 x.1 = 0),
            Y x.1 x.2 * M x.1 x.2 = ∑ p : ZeroIdx A, w p * M p.1.1 p.1.2 := by
          symm
          refine 𝕅              (fun p _ => (p.1.2, p.1.1))
            (fun p _ => by simp [p.2.1, p.2.2])
            (fun p₁ _ p₂ _ heq => by
              apply Subtype.ext
              rcases p₁ with ⟨⟨a₁, b₁⟩, _⟩
              rcases p₂ with ⟨⟨a₂, b₂⟩, _⟩
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext heq.2 heq.1)
            (fun x hx => by
              simp only [𝒢                , 𝒞              , true_and] at hx
              exact ⟨⟨(x.2, x.1), hx⟩, 𝒞               _, Prod.ext rfl rfl⟩)
            (fun p _ => by
              have hn : ¬ p.1.2 < p.1.1 := not_lt.mpr (le_of_lt p.2.1)
              rw [hMsym.apply p.1.1 p.1.2]
              simp [Y, p.2.1, hn, p.2.2])
        rw [hsum1, hsum2, ← 𝓴                     ]
        refine 𝓔                rfl fun p _ => by ring
      have hφ0 : φ (fderiv ℝ f 0 h) = 0 := by
        have hmem : φ (fderiv ℝ f 0 h) ∈ Submodule.map φ (LinearMap.range (fderiv ℝ f 0).toLinearMap) :=
          ⟨fderiv ℝ f 0 h, ⟨h, rfl⟩, rfl⟩
        rw [hφ_zero] at hmem
        exact (Submodule.mem_bot ℝ).mp hmem
      rw [hφ_eq] at hφ0
      have heq0 : ∑ p : ZeroIdx A, w p * (2 * M p.1.1 p.1.2) = 0 := by
        simpa [hderiv h, M, H] using hφ0
      rw [hsum_eq, heq0]
    let C := A * Y - Y * A
    have hCskew : Cᵀ = -C := by
      change (A * Y - Y * A)ᵀ = -(A * Y - Y * A)
      rw [𝔓                   , 𝓋                   , 𝓋                   , hA.1.eq, hYsym.eq]
      noncomm_ring
    let h₀ : SkewIdx n → ℝ := fun p => -C p.1.1 p.1.2
    have hh₀ : toSkew h₀ = -C := by
      ext i j
      simp only [toSkew, 𝓅              , 𝔝               , h₀]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h]
      · have hdiag : C i i = -C i i := by
          simpa [𝒲                     ] using congrFun (congrFun hCskew i) i
        simp; linarith
      · have hn : ¬ i < j := not_lt.mpr (le_of_lt h)
        have hji : C j i = -C i j := by
          simpa [𝒲                     ] using congrFun (congrFun hCskew i) j
        simp [h, hn, hji]
    have htr0 := htr h₀
    change 𝓥            (C * toSkew h₀) = 0 at htr0
    rw [hh₀, 𝓥           ] at htr0
    have hsq : ∑ i : Fin n, ∑ j : Fin n, C i j * C i j = 0 := by
      have h1 : ∀ i : Fin n, (C * -C) i i = ∑ j : Fin n, C i j * C i j := fun i => by
        rw [𝒩               ]
        refine 𝓔                rfl fun j _ => ?_
        have hji : C j i = -C i j := by
          simpa [𝒲                     ] using congrFun (congrFun hCskew i) j
        simp [hji]
      have h2 : ∑ i : Fin n, (C * -C) i i = ∑ i : Fin n, ∑ j : Fin n, C i j * C i j :=
        𝓔                rfl fun i _ => h1 i
      rw [← h2]
      exact htr0
    have hC0 : C = 0 := by
      have hall1 := (𝓵                                (fun i _ =>
        𝕮                 fun j _ => mul_self_nonneg (C i j))).mp hsq
      ext i j
      have hall2 := (𝓵                                (fun j _ =>
        mul_self_nonneg (C i j))).mp (hall1 i (𝒞               i))
      exact mul_self_eq_zero.mp (hall2 j (𝒞               j))
    have hY0 : Y = 0 := hSSP Y hYsym hYdiag hYzero (sub_eq_zero.mp hC0)
    apply hw_ne
    funext p
    have := congrFun (congrFun hY0 p.1.1) p.1.2
    simpa [Y, p.2.1, p.2.2] using this
  have hmap : Filter.map f (nhds (0 : SkewIdx n → ℝ)) = nhds (f 0) :=
    hf_strict.map_nhds_eq_of_surj hsurj
  have hf0 : f 0 = 0 := by
    funext p
    simp [f, cayleyPhi_zero, p.2.2]
  rw [hf0] at hmap
  let U : Set (SkewIdx n → ℝ) := { k | ∀ i j, A i j ≠ 0 → cayleyPhi A k i j ≠ 0 }
  have hU_open : IsOpen U := by
    have hUeq : U = ⋂ i : Fin n, ⋂ j : Fin n,
        { k : SkewIdx n → ℝ | A i j ≠ 0 → cayleyPhi A k i j ≠ 0 } := by
      ext k; simp [U]
    rw [hUeq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hAij : A i j = 0
    · convert isOpen_univ; ext k; simp [hAij]
    · have hcont : Continuous (fun k => cayleyPhi A k i j) :=
        (contDiff_cayleyPhi_entry A i j).continuous
      convert isOpen_ne_fun hcont (continuous_const (y := (0 : ℝ))) using 1
      ext k; simp [hAij]
  have h0U : (0 : SkewIdx n → ℝ) ∈ U := fun i j hij => by
    rwa [cayleyPhi_zero]
  have hfU : f '' U ∈ nhds (0 : ZeroIdx A → ℝ) := by
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds h0U)
  let v : ℝ → (ZeroIdx A → ℝ) := fun t p => if G.Adj p.1.1 p.1.2 then t else 0
  have hv_cont : Continuous v :=
    continuous_pi fun p => by
      by_cases hadj : G.Adj p.1.1 p.1.2
      · simp only [v, hadj, ↓reduceIte]; exact continuous_id
      · simp only [v, hadj, ↓reduceIte]; exact continuous_const
  have hv0 : v 0 = 0 := by funext p; simp [v]
  have hpre : v ⁻¹' (f '' U) ∈ nhds (0 : ℝ) :=
    hv_cont.continuousAt.preimage_mem_nhds (by rwa [hv0])
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, dist_zero_right, 𝖉               , abs_of_pos (half_pos hεpos)]
    linarith
  obtain ⟨k, hkU, hfk⟩ := hball ht_mem
  have hBmem : cayleyPhi A k ∈ S G := by
    refine ⟨cayleyPhi_isSymm hA.1 k, fun i j hij => ?_⟩
    by_cases hAij : A i j = 0
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · let p : ZeroIdx A := ⟨(i, j), ⟨hlt, hAij⟩⟩
        have heq : cayleyPhi A k i j = v (ε / 2) p := congrFun hfk p
        rw [heq]
        simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
      · exact absurd rfl hij
      · have hAji : A j i = 0 := by rwa [← hA.1.apply j i]
        let p : ZeroIdx A := ⟨(j, i), ⟨hgt, hAji⟩⟩
        have heq : cayleyPhi A k j i = v (ε / 2) p := congrFun hfk p
        have hsym_ij : cayleyPhi A k i j = cayleyPhi A k j i :=
          (cayleyPhi_isSymm hA.1 k).apply j i
        rw [hsym_ij, heq, G.adj_comm]
        simp only [v, p]
        split_ifs with hadj
        · exact ⟨fun _ => hadj, fun _ => ne_of_gt (half_pos hεpos)⟩
        · simp [hadj]
    · have hG0 : G₀.Adj i j := (hA.2 i j hij).mp hAij
      have hG : G.Adj i j := hle hG0
      exact ⟨fun _ => hG, fun _ => hkU i j hAij⟩
  have hq := q_le G (cayleyPhi A k) hBmem
  rwa [cayleyPhi_charpoly] at hq

lemma ssp_fromBlocks_diag {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hSSP : HasSSP A) (d : Fin m → ℝ) (hd_inj : 𝒨                  d)
    (hd_disj : ∀ j, d j ∉ A.charpoly.roots.toFinset) :
    HasSSP (𝓭                 A 0 0 (𝓿               d)) := by
  intro X hXsym hXdiag hXzero hcomm
  set D := 𝓿               d
  set A' := 𝓭                 A 0 0 D
  have h11_comm : A * X.toBlocks₁₁ = X.toBlocks₁₁ * A := by
    ext i j
    have h := congrFun (congrFun hcomm (Sum.inl i)) (Sum.inl j)
    simp only [A', 𝒩               , 𝓊                   , Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, 𝓬                , zero_mul, mul_zero,
      𝔑                    , add_zero] at h
    simpa [𝒩               , Matrix.toBlocks₁₁] using h
  have h11_zero : X.toBlocks₁₁ = 0 := by
    refine hSSP X.toBlocks₁₁ ?_ ?_ ?_ h11_comm
    · ext i j
      simpa [Matrix.toBlocks₁₁, 𝒲                     ] using hXsym.apply (Sum.inl i) (Sum.inl j)
    · intro i; exact hXdiag (Sum.inl i)
    · intro i j hij
      exact hXzero (Sum.inl i) (Sum.inl j) (by simpa [A'] using hij)
  have h22_zero : X.toBlocks₂₂ = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hXdiag (Sum.inr i)
    · have h := congrFun (congrFun hcomm (Sum.inr i)) (Sum.inr j)
      simp only [A', D, 𝒩               , 𝓊                   , Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, 𝓬                , zero_mul, mul_zero,
        𝔑                    , zero_add, 𝓺                    ] at h
      have hl : ∑ x : Fin m, (if i = x then d i else 0) * X (Sum.inr x) (Sum.inr j) =
          d i * X (Sum.inr i) (Sum.inr j) := by
        rw [𝒰                    i]
        · simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro h0; exact absurd (𝒞               i) h0
      have hr : ∑ x : Fin m, X (Sum.inr i) (Sum.inr x) * (if x = j then d x else 0) =
          X (Sum.inr i) (Sum.inr j) * d j := by
        rw [𝒰                    j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro h0; exact absurd (𝒞               j) h0
      rw [hl, hr] at h
      have hdiff : (d i - d j) * X (Sum.inr i) (Sum.inr j) = 0 := by linarith
      have hdne : d i - d j ≠ 0 := sub_ne_zero.mpr (fun heq => hij (hd_inj heq))
      exact (mul_eq_zero.mp hdiff).resolve_left hdne
  have h12_zero : X.toBlocks₁₂ = 0 := by
    ext i j
    let v : Fin k → ℝ := fun r => X (Sum.inl r) (Sum.inr j)
    have hmul : (𝔧             (Fin k) (d j) - A) *ᵥ v = 0 := by
      rw [𝔶                , 𝕟                  ]
      ext r
      have h := congrFun (congrFun hcomm (Sum.inl r)) (Sum.inr j)
      simp only [A', D, 𝒩               , 𝓊                   , Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, 𝓬                , zero_mul, mul_zero,
        𝔑                    , add_zero, zero_add, 𝓺                    ] at h
      have hr : ∑ x : Fin m, X (Sum.inl r) (Sum.inr x) * (if x = j then d x else 0) =
          X (Sum.inl r) (Sum.inr j) * d j := by
        rw [𝒰                    j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro h0; exact absurd (𝒞               j) h0
      rw [hr] at h
      rw [Pi.sub_apply, 𝕤                     ]
      simp only [Pi.zero_apply, 𝕥            , dotProduct]
      change d j * X (Sum.inl r) (Sum.inr j) - ∑ x : Fin k, A r x * X (Sum.inl x) (Sum.inr j) = 0
      linarith
    have hdet : (𝔧             (Fin k) (d j) - A).det ≠ 0 := by
      rw [← 𝕦                   ]
      intro heval
      apply hd_disj j
      rw [𝓷                    , 𝕍                    (𝓫                     A).ne_zero,
        𝕑.def                ]
      exact heval
    have hv0 : v = 0 := by
      by_contra hvne
      exact hdet ((𝔚                                (M := 𝔧             (Fin k) (d j) - A)).mp
        ⟨v, hvne, hmul⟩)
    exact congrFun hv0 i
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · exact congrFun (congrFun h11_zero i) j
  · exact congrFun (congrFun h12_zero i) j
  · rw [hXsym.apply (Sum.inl j) (Sum.inr i)]
    exact congrFun (congrFun h12_zero j) i
  · exact congrFun (congrFun h22_zero i) j

/-- Extend a vertex embedding `f : Fin k ↪ Fin n` to an equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n`. -/
noncomputable def extendEmbeddingEquiv {k n : ℕ} (f : Fin k ↪ Fin n) :
    Fin k ⊕ Fin (n - k) ≃ Fin n := by
  classical
  let s : Finset (Fin n) := 𝒥.image           f
  have hcard_s : s.card = k := by
    rw [𝓑                              _ f.injective, 𝖄              ]
  have hcard_c : (𝒥           \ s).card = n - k := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , hcard_s]
  let e1 : Fin k ≃ s :=
    { toFun := fun i => ⟨f i, 𝔩                       f (𝒞               i)⟩
      invFun := fun x => Classical.choose (𝒦.mp                x.2)
      left_inv := fun i => by
        have h := (Classical.choose_spec (𝒦.mp               
          (𝔩                       f (𝒞               i)))).2
        exact f.injective h
      right_inv := fun x => Subtype.ext (Classical.choose_spec (𝒦.mp                x.2)).2 }
  let e2 : Fin (n - k) ≃ { x : Fin n // x ∉ s } :=
    (𝕾                       hcard_c).symm.trans
      { toFun := fun x => ⟨x.1, (𝒡.mp                x.2).2⟩
        invFun := fun x => ⟨x.1, 𝒡.mpr                ⟨𝒞               _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ s))

lemma extendEmbeddingEquiv_inl {k n : ℕ} (f : Fin k ↪ Fin n) (i : Fin k) :
    extendEmbeddingEquiv f (Sum.inl i) = f i := rfl

lemma q_le_of_subgraph_ssp_pad {k n : ℕ}
    {H : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (f : Fin k ↪ Fin n) (hf : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A ∈ S H) (hSSP : HasSSP A) :
    q G ≤ A.charpoly.roots.toFinset.card + (n - k) := by
  let M : ℝ := 1 + ∑ r ∈ A.charpoly.roots.toFinset, |r|
  let d : Fin (n - k) → ℝ := fun j => M + (j.val : ℝ)
  have hd_inj : 𝒨                  d := by
    intro i j hij
    have hval : (i.val : ℝ) = (j.val : ℝ) := by dsimp [d] at hij; linarith
    exact Fin.ext (Nat.cast_injective hval)
  have hd_disj : ∀ j, d j ∉ A.charpoly.roots.toFinset := by
    intro j hj
    have hle1 : d j ≤ |d j| := le_abs_self _
    have hle2 : |d j| ≤ ∑ r ∈ A.charpoly.roots.toFinset, |r| :=
      𝕲                    (fun r _ => abs_nonneg r) hj
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    dsimp [d, M] at hle1 hle2
    linarith
  let A_blk : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℝ :=
    𝓭                 A 0 0 (𝓿               d)
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := extendEmbeddingEquiv f
  let A' : Matrix (Fin n) (Fin n) ℝ := 𝓮              e e A_blk
  let G₀ : SimpleGraph (Fin n) := SimpleGraph.fromRel fun x y =>
    ∃ a b : Fin k, f a = x ∧ f b = y ∧ H.Adj a b
  have hG0_adj : ∀ x y : Fin n, G₀.Adj x y ↔ ∃ a b : Fin k, f a = x ∧ f b = y ∧ H.Adj a b := by
    intro x y
    simp only [G₀, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)⟩
      · exact ⟨a, b, rfl, rfl, hab⟩
      · exact ⟨b, a, rfl, rfl, hab.symm⟩
    · rintro ⟨a, b, rfl, rfl, hab⟩
      exact ⟨fun h => H.ne_of_adj hab (f.injective h), Or.inl ⟨a, b, rfl, rfl, hab⟩⟩
  have hle : G₀ ≤ G := by
    intro x y hxy
    obtain ⟨a, b, rfl, rfl, hab⟩ := (hG0_adj x y).mp hxy
    exact hf a b hab
  have hA'_mem : A' ∈ S G₀ := by
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [A', 𝒲                     , 𝓀                   , 𝒻                     ]
      rcases e.symm x with i | i <;> rcases e.symm y with j | j
      · exact hA.1.apply i j
      · simp [A_blk]
      · simp [A_blk]
      · by_cases hij : i = j
        · subst hij; simp [A_blk]
        · simp [A_blk, hij, Ne.symm hij]
    · intro x y hxy
      rw [hG0_adj]
      have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
      simp only [A', 𝓀                   , 𝒻                     ]
      rcases hx' : e.symm x with i | i <;> rcases hy' : e.symm y with j | j
      · have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        have hfx : f i = x := by rw [hx, hx', extendEmbeddingEquiv_inl]
        have hfy : f j = y := by rw [hy, hy', extendEmbeddingEquiv_inl]
        simp only [A_blk, Matrix.fromBlocks_apply₁₁]
        rw [hA.2 i j hij]
        constructor
        · intro hab; exact ⟨i, j, hfx, hfy, hab⟩
        · rintro ⟨a, b, ha, hb, hab⟩
          have hai : a = i := f.injective (ha.trans hfx.symm)
          have hbj : b = j := f.injective (hb.trans hfy.symm)
          rwa [hai, hbj] at hab
      · simp only [A_blk, Matrix.fromBlocks_apply₁₂, 𝓬                , ne_eq, not_true_eq_false,
          false_iff]
        rintro ⟨a, b, _, hb, _⟩
        have : e (Sum.inl b) = e (Sum.inr j) := by
          rw [extendEmbeddingEquiv_inl, hb, hy, hy']
        exact Sum.inl_ne_inr (e.injective this)
      · simp only [A_blk, Matrix.fromBlocks_apply₂₁, 𝓬                , ne_eq, not_true_eq_false,
          false_iff]
        rintro ⟨a, b, ha, _, _⟩
        have : e (Sum.inl a) = e (Sum.inr i) := by
          rw [extendEmbeddingEquiv_inl, ha, hx, hx']
        exact Sum.inl_ne_inr (e.injective this)
      · have hij : i ≠ j := fun h => hne (by rw [hx', hy', h])
        simp only [A_blk, Matrix.fromBlocks_apply₂₂, 𝓺                    , hij, ↓reduceIte,
          ne_eq, not_true_eq_false, false_iff]
        rintro ⟨a, b, ha, _, _⟩
        have : e (Sum.inl a) = e (Sum.inr i) := by
          rw [extendEmbeddingEquiv_inl, ha, hx, hx']
        exact Sum.inl_ne_inr (e.injective this)
  have hSSP' : HasSSP A' :=
    hasSSP_reindex e (ssp_fromBlocks_diag A hSSP d hd_inj hd_disj)
  have hq := q_le_of_ssp_subgraph hle A' hA'_mem hSSP'
  have hcp : A'.charpoly = A.charpoly * ∏ j : Fin (n - k), (X - C (d j)) := by
    rw [𝔍                      , Matrix.charpoly_fromBlocks_zero₁₂, 𝔉                       ]
  have hprod_ne : (∏ j : Fin (n - k), (X - C (d j)) : ℝ[X]) ≠ 0 :=
    (𝕌                              _ _ (fun j _ => 𝓢                        (d j))).ne_zero
  have hroots_le : A'.charpoly.roots.toFinset.card ≤ A.charpoly.roots.toFinset.card + (n - k) := by
    rw [hcp, 𝓸                    (mul_ne_zero (𝓫                     A).ne_zero hprod_ne),
      𝓶                    ]
    calc (A.charpoly.roots.toFinset ∪ (∏ j : Fin (n - k), (X - C (d j))).roots.toFinset).card
        ≤ A.charpoly.roots.toFinset.card +
            (∏ j : Fin (n - k), (X - C (d j))).roots.toFinset.card := 𝖁                    _ _
      _ ≤ A.charpoly.roots.toFinset.card + (∏ j : Fin (n - k), (X - C (d j))).roots.card := by
            gcongr; exact 𝔅                         _
      _ ≤ A.charpoly.roots.toFinset.card + (∏ j : Fin (n - k), (X - C (d j))).natDegree := by
            gcongr; exact 𝔈                      _
      _ = A.charpoly.roots.toFinset.card + (n - k) := by
            rw [𝕊                                  _ _ (fun j _ => 𝓢                        (d j))]
            simp
  exact hq.trans hroots_le

lemma q_compl_le_of_spanning_subgraph_ssp {n : ℕ} {G H : SimpleGraph (Fin n)}
    (e : Fin n ≃ Fin n) (hsub : ∀ u v, G.Adj u v → H.Adj (e u) (e v))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ S Hᶜ) (hSSP : HasSSP A) :
    q Gᶜ ≤ A.charpoly.roots.toFinset.card := by
  have hle : Hᶜ ≤ Gᶜ.comap e.symm := by
    intro x y hxy
    rw [SimpleGraph.comap_adj, SimpleGraph.compl_adj]
    rw [SimpleGraph.compl_adj] at hxy
    refine ⟨fun h => hxy.1 (e.symm.injective h), fun hadj => hxy.2 ?_⟩
    simpa [e.apply_symm_apply] using hsub (e.symm x) (e.symm y) hadj
  have hq := q_le_of_ssp_subgraph hle A hA hSSP
  have hiso : Gᶜ ≃g Gᶜ.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [SimpleGraph.comap_adj] }
  rwa [← q_iso hiso] at hq

/- ============================================================================
   SECTION 4: The 17 Explicit Verified Matrix Witnesses
   ============================================================================ -/

lemma card_roots_le_2_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c1 c0 : ℤ)
    (hzero : A ^ 2 + c1 • A + c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 2 := by
  let p : ℤ[X] := X ^ 2 + C c1 * X + C c0
  have hdeg_tail : (C c1 * X + C c0 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
    · calc (C c1 * X : ℤ[X]).degree
          ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := 𝓄                        _ _
        _ ≤ 0 + 1 := add_le_add 𝒶                      (by simp)
        _ < (X ^ 2 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt 𝒶                      (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 2 + (C c1 * X + C c0) := by ring
    rw [hp]
    exact (𝓏                      2).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 2 := by
    refine le_trans (𝒵                           _ _) (max_le ?_ (by simp))
    refine le_trans (𝒵                           _ _) (max_le (by simp) ?_)
    exact (𝒼                             c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, 𝓌                             , 𝓹               , add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

lemma card_roots_le_3_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c2 c1 c0 : ℤ)
    (hzero : A ^ 3 + c2 • A ^ 2 + c1 • A + c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 3 := by
  let p : ℤ[X] := X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg_tail : (C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]).degree < (X ^ 3 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
      · calc (C c2 * X ^ 2 : ℤ[X]).degree
            ≤ (C c2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := 𝓄                        _ _
          _ ≤ 0 + 2 := add_le_add 𝒶                      (by simp)
          _ < (X ^ 3 : ℤ[X]).degree := by simp; norm_num
      · calc (C c1 * X : ℤ[X]).degree
            ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := 𝓄                        _ _
          _ ≤ 0 + 1 := add_le_add 𝒶                      (by simp)
          _ < (X ^ 3 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt 𝒶                      (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 3 + (C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [hp]
    exact (𝓏                      3).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 3 := by
    refine le_trans (𝒵                           _ _) (max_le ?_ (by simp))
    refine le_trans (𝒵                           _ _) (max_le ?_ ?_)
    · refine le_trans (𝒵                           _ _) (max_le (by simp) ?_)
      exact (𝒼                             c2 (X ^ 2)).trans (by simp)
    · exact (𝒼                             c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, 𝓌                             , 𝓹               , add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

lemma card_roots_le_4_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c3 c2 c1 c0 : ℤ)
    (hzero : A ^ 4 + c3 • A ^ 3 + c2 • A ^ 2 + c1 • A + c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 4 := by
  let p : ℤ[X] := X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg_tail :
      (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
        · calc (C c3 * X ^ 3 : ℤ[X]).degree
              ≤ (C c3 : ℤ[X]).degree + (X ^ 3 : ℤ[X]).degree := 𝓄                        _ _
            _ ≤ 0 + 3 := add_le_add 𝒶                      (by simp)
            _ < (X ^ 4 : ℤ[X]).degree := by simp; norm_num
        · calc (C c2 * X ^ 2 : ℤ[X]).degree
              ≤ (C c2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := 𝓄                        _ _
            _ ≤ 0 + 2 := add_le_add 𝒶                      (by simp)
            _ < (X ^ 4 : ℤ[X]).degree := by simp; norm_num
      · calc (C c1 * X : ℤ[X]).degree
            ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := 𝓄                        _ _
          _ ≤ 0 + 1 := add_le_add 𝒶                      (by simp)
          _ < (X ^ 4 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt 𝒶                      (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 4 + (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [hp]
    exact (𝓏                      4).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 4 := by
    refine le_trans (𝒵                           _ _) (max_le ?_ (by simp))
    refine le_trans (𝒵                           _ _) (max_le ?_ ?_)
    · refine le_trans (𝒵                           _ _) (max_le ?_ ?_)
      · refine le_trans (𝒵                           _ _) (max_le (by simp) ?_)
        exact (𝒼                             c3 (X ^ 3)).trans (by simp)
      · exact (𝒼                             c2 (X ^ 2)).trans (by simp)
    · exact (𝒼                             c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, 𝓌                             , 𝓹               , add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

lemma card_roots_le_5_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hsym : A.IsSymm)
    (c4 c3 c2 c1 c0 : ℤ)
    (hzero : A ^ 5 + c4 • A ^ 4 + c3 • A ^ 3 + c2 • A ^ 2 + c1 • A +
      c0 • (1 : Matrix (Fin n) (Fin n) ℤ) = 0) :
    (A.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 5 := by
  let p : ℤ[X] := X ^ 5 + C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg_tail :
      (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 : ℤ[X]).degree <
        (X ^ 5 : ℤ[X]).degree := by
    refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (𝓇                        _ _) (max_lt ?_ ?_)
          · calc (C c4 * X ^ 4 : ℤ[X]).degree
                ≤ (C c4 : ℤ[X]).degree + (X ^ 4 : ℤ[X]).degree := 𝓄                        _ _
              _ ≤ 0 + 4 := add_le_add 𝒶                      (by simp)
              _ < (X ^ 5 : ℤ[X]).degree := by simp; norm_num
          · calc (C c3 * X ^ 3 : ℤ[X]).degree
                ≤ (C c3 : ℤ[X]).degree + (X ^ 3 : ℤ[X]).degree := 𝓄                        _ _
              _ ≤ 0 + 3 := add_le_add 𝒶                      (by simp)
              _ < (X ^ 5 : ℤ[X]).degree := by simp; norm_num
        · calc (C c2 * X ^ 2 : ℤ[X]).degree
              ≤ (C c2 : ℤ[X]).degree + (X ^ 2 : ℤ[X]).degree := 𝓄                        _ _
            _ ≤ 0 + 2 := add_le_add 𝒶                      (by simp)
            _ < (X ^ 5 : ℤ[X]).degree := by simp; norm_num
      · calc (C c1 * X : ℤ[X]).degree
            ≤ (C c1 : ℤ[X]).degree + (X : ℤ[X]).degree := 𝓄                        _ _
          _ ≤ 0 + 1 := add_le_add 𝒶                      (by simp)
          _ < (X ^ 5 : ℤ[X]).degree := by simp
    · exact lt_of_le_of_lt 𝒶                      (by simp)
  have hmonic : p.Monic := by
    have hp : p = X ^ 5 + (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) := by ring
    rw [hp]
    exact (𝓏                      5).add_of_left hdeg_tail
  have hdeg : p.natDegree ≤ 5 := by
    refine le_trans (𝒵                           _ _) (max_le ?_ (by simp))
    refine le_trans (𝒵                           _ _) (max_le ?_ ?_)
    · refine le_trans (𝒵                           _ _) (max_le ?_ ?_)
      · refine le_trans (𝒵                           _ _) (max_le ?_ ?_)
        · refine le_trans (𝒵                           _ _) (max_le (by simp) ?_)
          exact (𝒼                             c4 (X ^ 4)).trans (by simp)
        · exact (𝒼                             c3 (X ^ 3)).trans (by simp)
      · exact (𝒼                             c2 (X ^ 2)).trans (by simp)
    · exact (𝒼                             c1 X).trans (by simp)
  have hae : aeval A p = 0 := by
    simpa [p, 𝓌                             , 𝓹               , add_assoc] using hzero
  exact (card_roots_le_of_int_annihilator A hsym p hmonic hae).trans hdeg

/-- Graph defined by the off-diagonal support of a symmetric integer matrix. -/
def graphOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hsym : M.IsSymm) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ M i j ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [hsym.apply i j]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma mapMatrix_nsmul {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    (RingHom.mapMatrix (𝒤               ℝ)) (k • M) =
      (k : ℝ) • (RingHom.mapMatrix (𝒤               ℝ)) M := by
  ext i j
  rw [RingHom.mapMatrix_apply, 𝓖               , 𝓦                , 𝓦                ]
  simp

lemma int_mat_mem_graphOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hsym : M.IsSymm) :
    M.map (𝒤               ℝ) ∈ S (graphOfMat M hsym) :=
  int_matrix_mem_S (graphOfMat M hsym) M hsym (fun i j hij => by simp [graphOfMat, hij])

/-- Cycle graph `C_k` on `Fin k`. -/
def cycleGraph (k : ℕ) [NeZero k] : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` contains a `k`-cycle as a subgraph. -/
def HasCycle {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) [NeZero k] : Prop :=
  ∃ f : Fin k ↪ Fin n, ∀ i : Fin k, G.Adj (f i) (f (i + 1))

lemma hasCycle_to_cycleGraph {n k : ℕ} [NeZero k] {G : SimpleGraph (Fin n)} (h : HasCycle G k) :
    ∃ f : Fin k ↪ Fin n, ∀ a b : Fin k, (cycleGraph k).Adj a b → G.Adj (f a) (f b) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun a b hab => ?_⟩
  rcases hab.2 with rfl | rfl
  · exact hf a
  · exact (hf b).symm

-- ---- 4A. Five Pure-Integer Cycle SSP Matrices (C_3 .. C_7) ----

def matC3 : Matrix (Fin 3) (Fin 3) ℤ := 𝓎         fun _ _ => 1

lemma q_le_of_cycle3 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 3) :
    q G ≤ 2 + (n - 3) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC3.IsSymm := by decide
  have hpat : ∀ i j : Fin 3, i ≠ j → (matC3 i j ≠ 0 ↔ (cycleGraph 3).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC3, cycleGraph] at hij ⊢
  have hmem : matC3.map (𝒤               ℝ) ∈ S (cycleGraph 3) :=
    int_matrix_mem_S (cycleGraph 3) matC3 hsym hpat
  have hcard : (matC3.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 2 :=
    card_roots_le_2_int matC3 hsym (-3) 0 (by decide)
  have hSSP : HasSSP (matC3.map (𝒤               ℝ)) := by
    intro X _ hdiag hzero _
    ext i j
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · exact hzero i j (by simp [matC3])
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def matC4 : Matrix (Fin 4) (Fin 4) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => 1
  | 0, 3 | 3, 0 => -1
  | _, _ => 0

lemma q_le_of_cycle4 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 4) :
    q G ≤ 2 + (n - 4) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC4.IsSymm := by decide
  have hpat : ∀ i j : Fin 4, i ≠ j → (matC4 i j ≠ 0 ↔ (cycleGraph 4).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC4, cycleGraph] at hij ⊢
  have hmem : matC4.map (𝒤               ℝ) ∈ S (cycleGraph 4) :=
    int_matrix_mem_S (cycleGraph 4) matC4 hsym hpat
  have hcard : (matC4.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 2 :=
    card_roots_le_2_int matC4 hsym 0 (-2) (by decide)
  have hSSP : HasSSP (matC4.map (𝒤               ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hz : ∀ i j : Fin 4, matC4 i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have x00 := hdiag 0; have x11 := hdiag 1; have x22 := hdiag 2; have x33 := hdiag 3
    have x01 := hz 0 1 (by decide); have x10 := hz 1 0 (by decide)
    have x12 := hz 1 2 (by decide); have x21 := hz 2 1 (by decide)
    have x23 := hz 2 3 (by decide); have x32 := hz 3 2 (by decide)
    have x03 := hz 0 3 (by decide); have x30 := hz 3 0 (by decide)
    have s20 : X 2 0 = X 0 2 := hXsym.apply 0 2
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have e01 := congrFun (congrFun hcomm 0) 1
    have e03 := congrFun (congrFun hcomm 0) 3
    simp only [𝒩               , Fin.sum_univ_four, 𝓖               , eq_intCast, matC4,
      𝓅              ] at e01 e03
    simp only [x00, x11, x33, x01, x21, x23, x03, s31] at e01 e03
    norm_num at e01 e03
    have x02 : X 0 2 = 0 := by linarith
    have x13 : X 1 3 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x00, x11, x22, x33, x01, x10, x12, x21, x23, x32,
      x03, x30, s20, s31, x02, x13]
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def matC5 : Matrix (Fin 5) (Fin 5) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 0 | 2, 2 | 3, 3 => 3
  | 0, 1 | 1, 0 | 0, 4 | 4, 0 | 2, 3 | 3, 2 => 1
  | 1, 2 | 2, 1 | 3, 4 | 4, 3 => 2
  | _, _ => 0

lemma q_le_of_cycle5 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 5) :
    q G ≤ 3 + (n - 5) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC5.IsSymm := by decide
  have hpat : ∀ i j : Fin 5, i ≠ j → (matC5 i j ≠ 0 ↔ (cycleGraph 5).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC5, cycleGraph] at hij ⊢
  have hmem : matC5.map (𝒤               ℝ) ∈ S (cycleGraph 5) :=
    int_matrix_mem_S (cycleGraph 5) matC5 hsym hpat
  have hcard : (matC5.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 3 :=
    card_roots_le_3_int matC5 hsym (-7) 6 20 (by decide)
  have hSSP : HasSSP (matC5.map (𝒤               ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hz : ∀ i j : Fin 5, matC5 i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
    have d3 := hdiag 3; have d4 := hdiag 4
    have z01 := hz 0 1 (by decide); have z10 := hz 1 0 (by decide)
    have z12 := hz 1 2 (by decide); have z21 := hz 2 1 (by decide)
    have z23 := hz 2 3 (by decide); have z32 := hz 3 2 (by decide)
    have z34 := hz 3 4 (by decide); have z43 := hz 4 3 (by decide)
    have z04 := hz 0 4 (by decide); have z40 := hz 4 0 (by decide)
    have s20 : X 2 0 = X 0 2 := hXsym.apply 0 2
    have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have s41 : X 4 1 = X 1 4 := hXsym.apply 1 4
    have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
    have e01 := congrFun (congrFun hcomm 0) 1
    have e02 := congrFun (congrFun hcomm 0) 2
    have e03 := congrFun (congrFun hcomm 0) 3
    have e04 := congrFun (congrFun hcomm 0) 4
    have e13 := congrFun (congrFun hcomm 1) 3
    simp only [𝒩               , Fin.sum_univ_five, 𝓖               , eq_intCast, matC5,
      𝓅              ] at e01 e02 e03 e04 e13
    norm_num [d0, d1, d2, d3, d4, z01, z10, z12, z21, z23, z32, z34, z43, z04, z40,
      s20, s30, s31, s41, s42] at e01 e02 e03 e04 e13
    have x02 : X 0 2 = 0 := by linarith
    have x03 : X 0 3 = 0 := by linarith
    have x13 : X 1 3 = 0 := by linarith
    have x14 : X 1 4 = 0 := by linarith
    have x24 : X 2 4 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d0, d1, d2, d3, d4, z01, z10, z12, z21, z23, z32,
      z34, z43, z04, z40, s20, s30, s31, s41, s42, x02, x03, x13, x14, x24]
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def matC6 : Matrix (Fin 6) (Fin 6) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 1 | 1, 0 | 0, 5 | 5, 0 | 1, 1 | 1, 2 | 2, 1 | 3, 4 | 4, 3 | 4, 4 | 4, 5 | 5, 4 => 1
  | 2, 3 | 3, 2 => -1
  | _, _ => 0

lemma q_le_of_cycle6 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 6) :
    q G ≤ 3 + (n - 6) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC6.IsSymm := by decide
  have hpat : ∀ i j : Fin 6, i ≠ j → (matC6 i j ≠ 0 ↔ (cycleGraph 6).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC6, cycleGraph] at hij ⊢
  have hmem : matC6.map (𝒤               ℝ) ∈ S (cycleGraph 6) :=
    int_matrix_mem_S (cycleGraph 6) matC6 hsym hpat
  have hcard : (matC6.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 3 :=
    card_roots_le_3_int matC6 hsym (-1) (-3) 1 (by decide)
  have hSSP : HasSSP (matC6.map (𝒤               ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hz : ∀ i j : Fin 6, matC6 i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2
    have d3 := hdiag 3; have d4 := hdiag 4; have d5 := hdiag 5
    have z01 := hz 0 1 (by decide); have z10 := hz 1 0 (by decide)
    have z12 := hz 1 2 (by decide); have z21 := hz 2 1 (by decide)
    have z23 := hz 2 3 (by decide); have z32 := hz 3 2 (by decide)
    have z34 := hz 3 4 (by decide); have z43 := hz 4 3 (by decide)
    have z45 := hz 4 5 (by decide); have z54 := hz 5 4 (by decide)
    have z05 := hz 0 5 (by decide); have z50 := hz 5 0 (by decide)
    have s20 : X 2 0 = X 0 2 := hXsym.apply 0 2
    have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
    have s40 : X 4 0 = X 0 4 := hXsym.apply 0 4
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have s41 : X 4 1 = X 1 4 := hXsym.apply 1 4
    have s51 : X 5 1 = X 1 5 := hXsym.apply 1 5
    have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
    have s52 : X 5 2 = X 2 5 := hXsym.apply 2 5
    have s53 : X 5 3 = X 3 5 := hXsym.apply 3 5
    have e01 := congrFun (congrFun hcomm 0) 1
    have e02 := congrFun (congrFun hcomm 0) 2
    have e04 := congrFun (congrFun hcomm 0) 4
    have e05 := congrFun (congrFun hcomm 0) 5
    have e12 := congrFun (congrFun hcomm 1) 2
    have e13 := congrFun (congrFun hcomm 1) 3
    have e15 := congrFun (congrFun hcomm 1) 5
    have e23 := congrFun (congrFun hcomm 2) 3
    have e34 := congrFun (congrFun hcomm 3) 4
    simp only [𝒩               , Fin.sum_univ_six, 𝓖               , eq_intCast, matC6,
      𝓅              ] at e01 e02 e04 e05 e12 e13 e15 e23 e34
    norm_num [d0, d1, d2, d3, d4, d5, z01, z10, z12, z21, z23, z32, z34, z43, z45, z54, z05, z50,
      s20, s30, s40, s31, s41, s51, s42, s52, s53] at e01 e02 e04 e05 e12 e13 e15 e23 e34
    have x02 : X 0 2 = 0 := by linarith
    have x15 : X 1 5 = 0 := by linarith
    have x04 : X 0 4 = 0 := by linarith
    have x13 : X 1 3 = 0 := by linarith
    have x24 : X 2 4 = 0 := by linarith
    have x35 : X 3 5 = 0 := by linarith
    have x03 : X 0 3 = 0 := by linarith
    have x14 : X 1 4 = 0 := by linarith
    have x25 : X 2 5 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d0, d1, d2, d3, d4, d5, z01, z10, z12, z21, z23, z32,
      z34, z43, z45, z54, z05, z50, s20, s30, s40, s31, s41, s51, s42, s52, s53,
      x02, x15, x04, x13, x24, x35, x03, x14, x25]
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

def matC7 : Matrix (Fin 7) (Fin 7) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 1 | 1, 0 | 0, 6 | 6, 0 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 4 => 1
  | 1, 2 | 2, 1 | 5, 6 | 6, 5 => 2
  | 2, 2 | 5, 5 => -3
  | _, _ => 0

lemma matC7_mul_row (X : Matrix (Fin 7) (Fin 7) ℝ) (j : Fin 7) :
    ((matC7.map (𝒤               ℝ) * X) 0 j = X 1 j + X 6 j) ∧
    ((matC7.map (𝒤               ℝ) * X) 1 j = X 0 j + 2 * X 2 j) ∧
    ((matC7.map (𝒤               ℝ) * X) 2 j = 2 * X 1 j - 3 * X 2 j + X 3 j) ∧
    ((matC7.map (𝒤               ℝ) * X) 3 j = X 2 j + X 4 j) ∧
    ((matC7.map (𝒤               ℝ) * X) 4 j = X 3 j + X 5 j) ∧
    ((matC7.map (𝒤               ℝ) * X) 5 j = X 4 j - 3 * X 5 j + 2 * X 6 j) ∧
    ((matC7.map (𝒤               ℝ) * X) 6 j = X 0 j + 2 * X 5 j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [𝒩               , Fin.sum_univ_seven, 𝓖               , eq_intCast, matC7,
      𝓅              ]; ring_nf)

lemma q_le_of_cycle7 {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasCycle G 7) :
    q G ≤ 4 + (n - 7) := by
  obtain ⟨f, hf⟩ := hasCycle_to_cycleGraph h
  have hsym : matC7.IsSymm := by decide
  have hpat : ∀ i j : Fin 7, i ≠ j → (matC7 i j ≠ 0 ↔ (cycleGraph 7).Adj i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matC7, cycleGraph] at hij ⊢
  have hmem : matC7.map (𝒤               ℝ) ∈ S (cycleGraph 7) :=
    int_matrix_mem_S (cycleGraph 7) matC7 hsym hpat
  have hcard : (matC7.map (𝒤               ℝ)).charpoly.roots.toFinset.card ≤ 4 :=
    card_roots_le_4_int matC7 hsym 2 (-10) 0 8 (by decide)
  have hSSP : HasSSP (matC7.map (𝒤               ℝ)) := by
    intro X hXsym hdiag hzero hcomm
    have hsymR : (matC7.map (𝒤               ℝ)).IsSymm := hmem.1
    have hsym_comm : ∀ i j : Fin 7,
        (matC7.map (𝒤               ℝ) * X) i j = (matC7.map (𝒤               ℝ) * X) j i := by
      intro i j
      have h1 := congrFun (congrFun hcomm i) j
      have h2 : (X * matC7.map (𝒤               ℝ)) i j =
          (matC7.map (𝒤               ℝ) * X) j i := by
        have ht : (matC7.map (𝒤               ℝ) * X)ᵀ = X * matC7.map (𝒤               ℝ) := by
          rw [𝓋                   , hXsym.eq, hsymR.eq]
        exact (congrFun (congrFun ht i) j).symm
      rw [h1, h2]
    have hz : ∀ i j : Fin 7, matC7 i j ≠ 0 → X i j = 0 := fun i j hij =>
      hzero i j (by simpa using hij)
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2; have d3 := hdiag 3
    have d4 := hdiag 4; have d5 := hdiag 5; have d6 := hdiag 6
    have z01 := hz 0 1 (by decide); have z12 := hz 1 2 (by decide)
    have z23 := hz 2 3 (by decide); have z34 := hz 3 4 (by decide)
    have z45 := hz 4 5 (by decide); have z56 := hz 5 6 (by decide)
    have z06 := hz 0 6 (by decide)
    have s20 : X 2 0 = X 0 2 := hXsym.apply 0 2
    have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
    have s40 : X 4 0 = X 0 4 := hXsym.apply 0 4
    have s50 : X 5 0 = X 0 5 := hXsym.apply 0 5
    have s60 : X 6 0 = X 0 6 := hXsym.apply 0 6
    have s10 : X 1 0 = X 0 1 := hXsym.apply 0 1
    have s21 : X 2 1 = X 1 2 := hXsym.apply 1 2
    have s31 : X 3 1 = X 1 3 := hXsym.apply 1 3
    have s41 : X 4 1 = X 1 4 := hXsym.apply 1 4
    have s51 : X 5 1 = X 1 5 := hXsym.apply 1 5
    have s61 : X 6 1 = X 1 6 := hXsym.apply 1 6
    have s32 : X 3 2 = X 2 3 := hXsym.apply 2 3
    have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
    have s52 : X 5 2 = X 2 5 := hXsym.apply 2 5
    have s62 : X 6 2 = X 2 6 := hXsym.apply 2 6
    have s43 : X 4 3 = X 3 4 := hXsym.apply 3 4
    have s53 : X 5 3 = X 3 5 := hXsym.apply 3 5
    have s63 : X 6 3 = X 3 6 := hXsym.apply 3 6
    have s54 : X 5 4 = X 4 5 := hXsym.apply 4 5
    have s64 : X 6 4 = X 4 6 := hXsym.apply 4 6
    have s65 : X 6 5 = X 5 6 := hXsym.apply 5 6
    have r := matC7_mul_row X
    have e01 : -(2 * X 0 2) + X 1 6 = 0 := by
      have := hsym_comm 0 1; rw [(r 1).1, (r 0).2.1] at this
      linarith only [this, d0, d1, s20, s61]
    have e02 : 3 * X 0 2 - X 0 3 + X 2 6 = 0 := by
      have := hsym_comm 0 2; rw [(r 2).1, (r 0).2.2.1] at this
      linarith only [this, z12, s10, z01, s20, s30, s62]
    have e05 : -X 0 4 + 3 * X 0 5 + X 1 5 = 0 := by
      have := hsym_comm 0 5; rw [(r 5).1, (r 0).2.2.2.2.2.1] at this
      linarith only [this, z56, s65, z06, s60, s40, s50]
    have e06 : -(2 * X 0 5) + X 1 6 = 0 := by
      have := hsym_comm 0 6; rw [(r 6).1, (r 0).2.2.2.2.2.2] at this
      linarith only [this, d0, d6, s50]
    have e12 : X 0 2 - X 1 3 = 0 := by
      have := hsym_comm 1 2; rw [(r 2).2.1, (r 1).2.2.1] at this
      linarith only [this, d1, d2, z12, s21, s31]
    have e13 : X 0 3 - X 1 4 = 0 := by
      have := hsym_comm 1 3; rw [(r 3).2.1, (r 1).2.2.2.1] at this
      linarith only [this, z23, z12, s21, s41]
    have e15 : X 0 5 - X 1 4 + 3 * X 1 5 - 2 * X 1 6 + 2 * X 2 5 = 0 := by
      have := hsym_comm 1 5; rw [(r 5).2.1, (r 1).2.2.2.2.2.1] at this
      linarith only [this, s41, s51, s61]
    have e16 : -(2 * X 1 5) + 2 * X 2 6 = 0 := by
      have := hsym_comm 1 6; rw [(r 6).2.1, (r 1).2.2.2.2.2.2] at this
      linarith only [this, z06, z01, s10, s51]
    have e23 : 2 * X 1 3 - X 2 4 = 0 := by
      have := hsym_comm 2 3; rw [(r 3).2.2.1, (r 2).2.2.2.1] at this
      linarith only [this, d2, d3, z23, s32, s42]
    have e24 : 2 * X 1 4 - 3 * X 2 4 - X 2 5 = 0 := by
      have := hsym_comm 2 4; rw [(r 4).2.2.1, (r 2).2.2.2.2.1] at this
      linarith only [this, z34, z23, s32, s52]
    have e34 : X 2 4 - X 3 5 = 0 := by
      have := hsym_comm 3 4; rw [(r 4).2.2.2.1, (r 3).2.2.2.2.1] at this
      linarith only [this, d3, d4, s53]
    have e36 : -X 0 3 + X 2 6 - 2 * X 3 5 + X 4 6 = 0 := by
      have := hsym_comm 3 6; rw [(r 6).2.2.2.1, (r 3).2.2.2.2.2.2] at this
      linarith only [this, s30, s53]
    have e45 : X 3 5 - 2 * X 4 6 = 0 := by
      have := hsym_comm 4 5; rw [(r 5).2.2.2.2.1, (r 4).2.2.2.2.2.1] at this
      linarith only [this, d4, d5, z45, s54, s64]
    have e46 : -X 0 4 + X 3 6 = 0 := by
      have := hsym_comm 4 6; rw [(r 6).2.2.2.2.1, (r 4).2.2.2.2.2.2] at this
      linarith only [this, z56, z45, s54, s40]
    have x02 : X 0 2 = 0 := by
      linarith only [e01, e02, e06, e12, e16, e23, e34, e36, e45]
    have x16 : X 1 6 = 0 := by linarith only [e01, x02]
    have x05 : X 0 5 = 0 := by linarith only [e06, x16]
    have x13 : X 1 3 = 0 := by linarith only [e12, x02]
    have x24 : X 2 4 = 0 := by linarith only [e23, x13]
    have x35 : X 3 5 = 0 := by linarith only [e34, x24]
    have x46 : X 4 6 = 0 := by linarith only [e45, x35]
    have x15 : X 1 5 = 0 := by
      linarith only [e02, e13, e15, e16, e24, x02, x05, x16, x24]
    have x26 : X 2 6 = 0 := by linarith only [e16, x15]
    have x04 : X 0 4 = 0 := by linarith only [e05, x05, x15]
    have x36 : X 3 6 = 0 := by linarith only [e46, x04]
    have x03 : X 0 3 = 0 := by linarith only [e02, x02, x26]
    have x14 : X 1 4 = 0 := by linarith only [e13, x03]
    have x25 : X 2 5 = 0 := by linarith only [e24, x14, x24]
    have hupper : ∀ i j : Fin 7, i < j → X i j = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hupper i j hlt
    · exact hdiag i
    · rw [hXsym.apply j i]; exact hupper j i hgt
  exact (q_le_of_subgraph_ssp_pad f hf _ hmem hSSP).trans (by omega)

-- ---- 4B. Two Quadratic-Radical Orthogonal Witnesses (P_6^c and H_7^c) ----

lemma sqrt2_mul_sqrt2 : 𝒣         2 * 𝒣         2 = 2 := 𝔇                  (by norm_num)
lemma sqrt3_mul_sqrt3 : 𝒣         3 * 𝒣         3 = 3 := 𝔇                  (by norm_num)
lemma sqrt6_eq : 𝒣         6 = 𝒣         2 * 𝒣         3 := by
  rw [← 𝖈             (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
lemma sqrt6_mul_sqrt6 : 𝒣         6 * 𝒣         6 = 6 := 𝔇                  (by norm_num)
lemma sqrt2_ne_zero : 𝒣         2 ≠ 0 := 𝔆.mpr                  (by norm_num)
lemma sqrt3_ne_zero : 𝒣         3 ≠ 0 := 𝔆.mpr                  (by norm_num)
lemma sqrt6_ne_zero : 𝒣         6 ≠ 0 := 𝔆.mpr                  (by norm_num)

def matP6c_0 : Matrix (Fin 6) (Fin 6) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 0 | 0, 3 | 3, 0 => 3
  | 3, 3 => -3
  | 0, 1 | 1, 0 | 0, 4 | 4, 0 | 1, 3 | 3, 1 => 2
  | 3, 4 | 4, 3 => -2
  | 2, 2 => 1
  | 2, 5 | 5, 2 | 5, 5 => -1
  | _, _ => 0

def matP6c_6 : Matrix (Fin 6) (Fin 6) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 2 | 2, 0 => 1
  | 3, 5 | 5, 3 => -1
  | 1, 2 | 2, 1 => -2
  | 4, 5 | 5, 4 => 2
  | _, _ => 0

noncomputable def matP6c : Matrix (Fin 6) (Fin 6) ℝ :=
  matP6c_0.map (𝒤               ℝ) + 𝒣         6 • matP6c_6.map (𝒤               ℝ)

lemma matP6c_sq : matP6c * matP6c = (32 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  let f : Matrix (Fin 6) (Fin 6) ℤ →+* Matrix (Fin 6) (Fin 6) ℝ :=
    RingHom.mapMatrix (𝒤               ℝ)
  have h1 : matP6c_0 * matP6c_0 + (6 : ℕ) • (matP6c_6 * matP6c_6) = (32 : ℕ) • 1 := by decide
  have h2 : matP6c_0 * matP6c_6 + matP6c_6 * matP6c_0 = 0 := by decide
  have h1R : f matP6c_0 * f matP6c_0 + (6 : ℝ) • (f matP6c_6 * f matP6c_6) = (32 : ℝ) • 1 := by
    have := congrArg f h1
    rw [map_add, mapMatrix_nsmul, mapMatrix_nsmul, map_mul, map_mul, map_one] at this
    exact this
  have h2R : f matP6c_0 * f matP6c_6 + f matP6c_6 * f matP6c_0 = 0 := by
    have := congrArg f h2
    simpa [f, map_add, map_mul, map_zero] using this
  change (f matP6c_0 + 𝒣         6 • f matP6c_6) * (f matP6c_0 + 𝒣         6 • f matP6c_6) = _
  rw [add_mul, mul_add, mul_add, 𝓾              , 𝓣              , 𝓾              ,
    𝓣              , smul_smul, sqrt6_mul_sqrt6]
  calc f matP6c_0 * f matP6c_0 + 𝒣         6 • (f matP6c_0 * f matP6c_6) +
        (𝒣         6 • (f matP6c_6 * f matP6c_0) + (6 : ℝ) • (f matP6c_6 * f matP6c_6))
      = (f matP6c_0 * f matP6c_0 + (6 : ℝ) • (f matP6c_6 * f matP6c_6)) +
        𝒣         6 • (f matP6c_0 * f matP6c_6 + f matP6c_6 * f matP6c_0) := by
          rw [smul_add]; abel
    _ = (32 : ℝ) • 1 := by rw [h1R, h2R, smul_zero, add_zero]

lemma q_P6c_le_two : q (pathGraph 6)ᶜ ≤ 2 := by
  let e : Fin 6 ≃ Fin 6 :=
    { toFun := ![0, 5, 1, 4, 2, 3]
      invFun := ![0, 2, 4, 5, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  let A : Matrix (Fin 6) (Fin 6) ℝ := 𝓮              e.symm e.symm matP6c
  have hsym0 : matP6c_0.IsSymm := by decide
  have hsym6 : matP6c_6.IsSymm := by decide
  have hsym : matP6c.IsSymm := by
    ext i j
    simp only [matP6c, 𝒲                     , 𝔞               , 𝓦                ,
      𝓖               , eq_intCast, smul_eq_mul]
    rw [hsym0.apply i j, hsym6.apply i j]
  have hmem0 : matP6c ∈ S ((pathGraph 6)ᶜ.comap e.symm) := by
    refine ⟨hsym, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [matP6c, matP6c_0, matP6c_6, e, SimpleGraph.comap_adj, SimpleGraph.compl_adj,
        pathGraph_adj] at hij ⊢
  have hA_mem : A ∈ S (pathGraph 6)ᶜ := by
    let hiso : (pathGraph 6)ᶜ.comap e.symm ≃g (pathGraph 6)ᶜ :=
      { toEquiv := e.symm
        map_rel_iff' := by intro a b; rfl }
    exact reindex_mem hiso matP6c hmem0
  have hAsq : A * A = (32 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    ext i j
    have h := congrFun (congrFun matP6c_sq (e i)) (e j)
    simp only [A, 𝒩               , 𝓀                   , 𝒻                     , Equiv.symm_symm]
    have hsum : ∑ k : Fin 6, matP6c (e i) (e k) * matP6c (e k) (e j) =
        ∑ r : Fin 6, matP6c (e i) r * matP6c r (e j) :=
      𝔙                 e _ _ (fun _ => rfl)
    rw [hsum]
    simpa [𝒩               , 𝔜               , e.injective.eq_iff] using h
  have hp : (X ^ 2 - C (32 : ℝ) : ℝ[X]).Monic :=
    (𝓏                      2).sub_of_left (lt_of_le_of_lt 𝒶                      (by simp))
  have hdeg : (X ^ 2 - C (32 : ℝ) : ℝ[X]).natDegree ≤ 2 :=
    (𝓨                           _ _).trans (by simp)
  have hzero : aeval A (X ^ 2 - C (32 : ℝ) : ℝ[X]) = 0 := by
    simp [sq, hAsq, 𝓌                             ]
  exact (q_le_of_annihilator (pathGraph 6)ᶜ A hA_mem _ hp.ne_zero hzero).trans hdeg

/-- The 7-vertex graph `H_7` (C_7 with one chord): non-edges of `matH7c`. -/
def graphH7 : SimpleGraph (Fin 7) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 6)) ∨
    (i = 1 ∧ (j = 0 ∨ j = 5 ∨ j = 6)) ∨
    (i = 2 ∧ (j = 4 ∨ j = 5)) ∨
    (i = 3 ∧ (j = 0 ∨ j = 4)) ∨
    (i = 4 ∧ (j = 2 ∨ j = 3)) ∨
    (i = 5 ∧ (j = 1 ∨ j = 2)) ∨
    (i = 6 ∧ (j = 0 ∨ j = 1))
  symm := ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

def matH7c_0 : Matrix (Fin 7) (Fin 7) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 2 | 2, 0 => 4
  | 1, 1 => -3
  | 1, 3 | 3, 1 | 4, 4 | 6, 6 => 3
  | 3, 3 => 1
  | 4, 6 | 6, 4 => -1
  | 5, 5 => 2
  | _, _ => 0

def matH7c_2 : Matrix (Fin 7) (Fin 7) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 4 | 4, 0 | 2, 6 | 6, 2 | 3, 5 | 5, 3 => 2
  | _, _ => 0

def matH7c_3 : Matrix (Fin 7) (Fin 7) ℤ := 𝓎         fun i j =>
  match i, j with
  | 0, 5 | 5, 0 | 1, 4 | 4, 1 | 3, 6 | 6, 3 => 2
  | _, _ => 0

def matH7c_6 : Matrix (Fin 7) (Fin 7) ℤ := 𝓎         fun i j =>
  match i, j with
  | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 4, 5 | 5, 4 | 5, 6 | 6, 5 => -1
  | _, _ => 0

noncomputable def matH7c : Matrix (Fin 7) (Fin 7) ℝ :=
  matH7c_0.map (𝒤               ℝ) +
    𝒣         2 • matH7c_2.map (𝒤               ℝ) +
    𝒣         3 • matH7c_3.map (𝒤               ℝ) +
    𝒣         6 • matH7c_6.map (𝒤               ℝ)

lemma matH7c_isSymm : matH7c.IsSymm := by
  have s0 : matH7c_0.IsSymm := by decide
  have s2 : matH7c_2.IsSymm := by decide
  have s3 : matH7c_3.IsSymm := by decide
  have s6 : matH7c_6.IsSymm := by decide
  ext i j
  simp only [matH7c, 𝒲                     , 𝔞               , 𝓦                ,
    𝓖               , eq_intCast, smul_eq_mul]
  rw [s0.apply i j, s2.apply i j, s3.apply i j, s6.apply i j]

lemma matH7c_mem_S : matH7c ∈ S graphH7ᶜ := by
  refine ⟨matH7c_isSymm, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [matH7c, matH7c_0, matH7c_2, matH7c_3, matH7c_6, graphH7, SimpleGraph.compl_adj] at hij ⊢

lemma matH7c_sq : matH7c * matH7c = (36 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
  let f : Matrix (Fin 7) (Fin 7) ℤ →+* Matrix (Fin 7) (Fin 7) ℝ :=
    RingHom.mapMatrix (𝒤               ℝ)
  set A0 := f matH7c_0
  set A2 := f matH7c_2
  set A3 := f matH7c_3
  set A6 := f matH7c_6
  have h1 : matH7c_0 * matH7c_0 + (2 : ℕ) • (matH7c_2 * matH7c_2) +
      (3 : ℕ) • (matH7c_3 * matH7c_3) + (6 : ℕ) • (matH7c_6 * matH7c_6) = (36 : ℕ) • 1 := by decide
  have h2 : matH7c_0 * matH7c_2 + matH7c_2 * matH7c_0 +
      (3 : ℕ) • (matH7c_3 * matH7c_6 + matH7c_6 * matH7c_3) = 0 := by decide
  have h3 : matH7c_0 * matH7c_3 + matH7c_3 * matH7c_0 +
      (2 : ℕ) • (matH7c_2 * matH7c_6 + matH7c_6 * matH7c_2) = 0 := by decide
  have h6 : matH7c_0 * matH7c_6 + matH7c_6 * matH7c_0 +
      matH7c_2 * matH7c_3 + matH7c_3 * matH7c_2 = 0 := by decide
  have h1R : A0 * A0 + (2 : ℝ) • (A2 * A2) + (3 : ℝ) • (A3 * A3) + (6 : ℝ) • (A6 * A6) =
      (36 : ℝ) • 1 := by
    have := congrArg f h1
    rw [map_add, map_add, map_add, mapMatrix_nsmul, mapMatrix_nsmul, mapMatrix_nsmul,
      mapMatrix_nsmul, map_mul, map_mul, map_mul, map_mul, map_one] at this
    exact this
  have h2R : A0 * A2 + A2 * A0 + (3 : ℝ) • (A3 * A6 + A6 * A3) = 0 := by
    have := congrArg f h2
    rw [map_add, map_add, mapMatrix_nsmul, map_add, map_mul, map_mul, map_mul, map_mul,
      map_zero] at this
    exact this
  have h3R : A0 * A3 + A3 * A0 + (2 : ℝ) • (A2 * A6 + A6 * A2) = 0 := by
    have := congrArg f h3
    rw [map_add, map_add, mapMatrix_nsmul, map_add, map_mul, map_mul, map_mul, map_mul,
      map_zero] at this
    exact this
  have h6R : A0 * A6 + A6 * A0 + A2 * A3 + A3 * A2 = 0 := by
    have := congrArg f h6
    simpa [A0, A2, A3, A6, f, map_add, map_mul, map_zero] using this
  have hs23 : 𝒣         2 * 𝒣         3 = 𝒣         6 := sqrt6_eq.symm
  have hs32 : 𝒣         3 * 𝒣         2 = 𝒣         6 := by rw [mul_comm, hs23]
  have hs26 : 𝒣         2 * 𝒣         6 = 2 * 𝒣         3 := by
    rw [sqrt6_eq, ← mul_assoc, sqrt2_mul_sqrt2]
  have hs62 : 𝒣         6 * 𝒣         2 = 2 * 𝒣         3 := by rw [mul_comm, hs26]
  have hs36 : 𝒣         3 * 𝒣         6 = 3 * 𝒣         2 := by
    rw [sqrt6_eq, mul_comm (𝒣         2), ← mul_assoc, sqrt3_mul_sqrt3]
  have hs63 : 𝒣         6 * 𝒣         3 = 3 * 𝒣         2 := by rw [mul_comm, hs36]
  have hmat : matH7c = A0 + 𝒣         2 • A2 + 𝒣         3 • A3 + 𝒣         6 • A6 := rfl
  rw [hmat]
  trans ((A0 * A0 + (2 : ℝ) • (A2 * A2) + (3 : ℝ) • (A3 * A3) + (6 : ℝ) • (A6 * A6)) +
      𝒣         2 • (A0 * A2 + A2 * A0 + (3 : ℝ) • (A3 * A6 + A6 * A3)) +
      𝒣         3 • (A0 * A3 + A3 * A0 + (2 : ℝ) • (A2 * A6 + A6 * A2)) +
      𝒣         6 • (A0 * A6 + A6 * A0 + A2 * A3 + A3 * A2))
  · simp only [add_mul, mul_add, 𝓾              , 𝓣              , smul_add, smul_smul,
      sqrt2_mul_sqrt2, sqrt3_mul_sqrt3, sqrt6_mul_sqrt6, hs23, hs32, hs26, hs62, hs36, hs63]
    have c1 : 𝒣         2 * 3 = 3 * 𝒣         2 := mul_comm _ _
    have c2 : 𝒣         3 * 2 = 2 * 𝒣         3 := mul_comm _ _
    rw [c1, c2]
    abel
  · rw [h1R, h2R, h3R, h6R, smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]

lemma matH7c_card_roots : matH7c.charpoly.roots.toFinset.card ≤ 2 := by
  have hp : (X ^ 2 - C (36 : ℝ) : ℝ[X]).Monic :=
    (𝓏                      2).sub_of_left (lt_of_le_of_lt 𝒶                      (by simp))
  have hdeg : (X ^ 2 - C (36 : ℝ) : ℝ[X]).natDegree ≤ 2 :=
    (𝓨                           _ _).trans (by simp)
  have hzero : aeval matH7c (X ^ 2 - C (36 : ℝ) : ℝ[X]) = 0 := by
    simp [sq, matH7c_sq, 𝓌                             ]
  exact (card_roots_le_of_annihilator matH7c matH7c_isSymm _ hp.ne_zero hzero).trans hdeg

lemma matH7c_mul_row (X : Matrix (Fin 7) (Fin 7) ℝ) (j : Fin 7) :
    ((matH7c * X) 0 j = 4 * X 2 j + 2 * 𝒣         2 * X 4 j + 2 * 𝒣         3 * X 5 j) ∧
    ((matH7c * X) 1 j = -3 * X 1 j - 𝒣         6 * X 2 j + 3 * X 3 j + 2 * 𝒣         3 * X 4 j) ∧
    ((matH7c * X) 2 j = 4 * X 0 j - 𝒣         6 * X 1 j - 𝒣         6 * X 3 j + 2 * 𝒣         2 * X 6 j) ∧
    ((matH7c * X) 3 j = 3 * X 1 j - 𝒣         6 * X 2 j + X 3 j + 2 * 𝒣         2 * X 5 j + 2 * 𝒣         3 * X 6 j) ∧
    ((matH7c * X) 4 j = 2 * 𝒣         2 * X 0 j + 2 * 𝒣         3 * X 1 j + 3 * X 4 j - 𝒣         6 * X 5 j - X 6 j) ∧
    ((matH7c * X) 5 j = 2 * 𝒣         3 * X 0 j + 2 * 𝒣         2 * X 3 j - 𝒣         6 * X 4 j + 2 * X 5 j - 𝒣         6 * X 6 j) ∧
    ((matH7c * X) 6 j = 2 * 𝒣         2 * X 2 j + 2 * 𝒣         3 * X 3 j - X 4 j - 𝒣         6 * X 5 j + 3 * X 6 j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [𝒩               , Fin.sum_univ_seven, matH7c, matH7c_0, matH7c_2, matH7c_3,
      matH7c_6, 𝔞               , 𝓦                , 𝓖               , 𝓅              ,
      eq_intCast, smul_eq_mul]; norm_num; ring)

lemma matH7c_hasSSP : HasSSP matH7c := by
  intro X hXsym hdiag hzero hcomm
  have hsym_comm : ∀ i j : Fin 7, (matH7c * X) i j = (matH7c * X) j i := by
    intro i j
    have h1 := congrFun (congrFun hcomm i) j
    have h2 : (X * matH7c) i j = (matH7c * X) j i := by
      have ht : (matH7c * X)ᵀ = X * matH7c := by
        rw [𝓋                   , hXsym.eq, matH7c_isSymm.eq]
      exact (congrFun (congrFun ht i) j).symm
    rw [h1, h2]
  have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2; have d3 := hdiag 3
  have d4 := hdiag 4; have d5 := hdiag 5; have d6 := hdiag 6
  have hz : ∀ i j : Fin 7, i ≠ j → ¬ graphH7.Adj i j → X i j = 0 := fun i j hij h =>
    hzero i j ((matH7c_mem_S.2 i j hij).mpr ⟨hij, h⟩)
  have z02 := hz 0 2 (by decide) (by simp [graphH7])
  have z20 := hz 2 0 (by decide) (by simp [graphH7])
  have z04 := hz 0 4 (by decide) (by simp [graphH7])
  have z40 := hz 4 0 (by decide) (by simp [graphH7])
  have z05 := hz 0 5 (by decide) (by simp [graphH7])
  have z50 := hz 5 0 (by decide) (by simp [graphH7])
  have z12 := hz 1 2 (by decide) (by simp [graphH7])
  have z21 := hz 2 1 (by decide) (by simp [graphH7])
  have z13 := hz 1 3 (by decide) (by simp [graphH7])
  have z31 := hz 3 1 (by decide) (by simp [graphH7])
  have z14 := hz 1 4 (by decide) (by simp [graphH7])
  have z41 := hz 4 1 (by decide) (by simp [graphH7])
  have z23 := hz 2 3 (by decide) (by simp [graphH7])
  have z32 := hz 3 2 (by decide) (by simp [graphH7])
  have z26 := hz 2 6 (by decide) (by simp [graphH7])
  have z62 := hz 6 2 (by decide) (by simp [graphH7])
  have z35 := hz 3 5 (by decide) (by simp [graphH7])
  have z53 := hz 5 3 (by decide) (by simp [graphH7])
  have z36 := hz 3 6 (by decide) (by simp [graphH7])
  have z63 := hz 6 3 (by decide) (by simp [graphH7])
  have z45 := hz 4 5 (by decide) (by simp [graphH7])
  have z54 := hz 5 4 (by decide) (by simp [graphH7])
  have z46 := hz 4 6 (by decide) (by simp [graphH7])
  have z64 := hz 6 4 (by decide) (by simp [graphH7])
  have z56 := hz 5 6 (by decide) (by simp [graphH7])
  have z65 := hz 6 5 (by decide) (by simp [graphH7])
  have s10 : X 1 0 = X 0 1 := hXsym.apply 0 1
  have s30 : X 3 0 = X 0 3 := hXsym.apply 0 3
  have s60 : X 6 0 = X 0 6 := hXsym.apply 0 6
  have s51 : X 5 1 = X 1 5 := hXsym.apply 1 5
  have s61 : X 6 1 = X 1 6 := hXsym.apply 1 6
  have s42 : X 4 2 = X 2 4 := hXsym.apply 2 4
  have s52 : X 5 2 = X 2 5 := hXsym.apply 2 5
  have s43 : X 4 3 = X 3 4 := hXsym.apply 3 4
  have r := matH7c_mul_row X
  have e06 : -(2 * 𝒣         3 * X 0 3) - 3 * X 0 6 = 0 := by
    have := hsym_comm 0 6; rw [(r 6).1, (r 0).2.2.2.2.2.2] at this
    rw [z26, z46, z56, z20, s30, z40, z50, s60] at this; linarith only [this]
  have e23 : 4 * X 0 3 - 2 * 𝒣         2 * X 2 5 = 0 := by
    have := hsym_comm 2 3; rw [(r 3).2.2.1, (r 2).2.2.2.1] at this
    rw [z13, d3, z63, z12, d2, z32, z62, s52] at this; linarith only [this]
  have e56 : 2 * 𝒣         3 * X 0 6 - 2 * 𝒣         2 * X 2 5 = 0 := by
    have := hsym_comm 5 6; rw [(r 6).2.2.2.2.2.1, (r 5).2.2.2.2.2.2] at this
    rw [z36, z46, z56, d6, z35, z45, d5, z65] at this; linarith only [this]
  have e16 : 𝒣         6 * X 1 5 - 6 * X 1 6 = 0 := by
    have := hsym_comm 1 6; rw [(r 6).2.1, (r 1).2.2.2.2.2.2] at this
    rw [z26, z36, z46, z21, z31, z41, s51, s61] at this; linarith only [this]
  have e36 : 3 * X 1 6 + X 3 4 = 0 := by
    have := hsym_comm 3 6; rw [(r 6).2.2.2.1, (r 3).2.2.2.2.2.2] at this
    rw [z26, z36, z56, d6, z23, d3, z53, z63, s43] at this; linarith only [this]
  have e45 : 2 * 𝒣         3 * X 1 5 - 2 * 𝒣         2 * X 3 4 = 0 := by
    have := hsym_comm 4 5; rw [(r 5).2.2.2.2.1, (r 4).2.2.2.2.2.1] at this
    rw [z05, z45, d5, z65, z04, d4, z54, z64] at this; linarith only [this]
  have e01 : 3 * X 0 1 - 3 * X 0 3 + 2 * 𝒣         3 * X 1 5 = 0 := by
    have := hsym_comm 0 1; rw [(r 1).1, (r 0).2.1] at this
    rw [z21, z41, z20, z40, s10, s30, s51] at this; linarith only [this]
  have e04 : -(2 * 𝒣         3 * X 0 1) + X 0 6 + 4 * X 2 4 = 0 := by
    have := hsym_comm 0 4; rw [(r 4).1, (r 0).2.2.2.2.1] at this
    rw [d4, z54, d0, z40, z50, s10, s60] at this; linarith only [this]
  have h_s3_x06 : 𝒣         3 * X 0 6 = 2 * X 0 3 := by linarith only [e23, e56]
  have h_3x06 : 3 * X 0 6 = -(2 * 𝒣         3 * X 0 3) := by linarith only [e06]
  have hx03 : X 0 3 = 0 := by
    have hmul := congrArg (fun t => 𝒣         3 * t) h_3x06
    have hsq3 := sqrt3_mul_sqrt3
    nlinarith only [hmul, h_s3_x06, hsq3]
  have hx06 : X 0 6 = 0 := by
    have h1 : 3 * X 0 6 = 0 := by rw [hx03] at h_3x06; linarith only [h_3x06]
    linarith only [h1]
  have hx25 : X 2 5 = 0 := by
    have hne : (2 : ℝ) * 𝒣         2 ≠ 0 := mul_ne_zero (by norm_num) sqrt2_ne_zero
    have h1 : (2 * 𝒣         2) * X 2 5 = 0 := by rw [hx03] at e23; linarith only [e23]
    exact (mul_eq_zero.mp h1).resolve_left hne
  have hx34_eq : X 3 4 = -(3 * X 1 6) := by linarith only [e36]
  have h_s3_x15 : 𝒣         3 * X 1 5 = -(3 * 𝒣         2 * X 1 6) := by
    rw [hx34_eq] at e45; linarith only [e45]
  have hx16 : X 1 6 = 0 := by
    have h1 : 𝒣         6 * X 1 5 = -(6 * X 1 6) := by
      calc 𝒣         6 * X 1 5
          = 𝒣         2 * (𝒣         3 * X 1 5) := by rw [sqrt6_eq, mul_assoc]
        _ = 𝒣         2 * -(3 * 𝒣         2 * X 1 6) := by rw [h_s3_x15]
        _ = -(3 * (𝒣         2 * 𝒣         2) * X 1 6) := by ring
        _ = -(6 * X 1 6) := by rw [sqrt2_mul_sqrt2]; ring
    linarith only [h1, e16]
  have hx34 : X 3 4 = 0 := by rw [hx16] at hx34_eq; linarith only [hx34_eq]
  have hx15 : X 1 5 = 0 := by
    have h1 : 𝒣         3 * X 1 5 = 0 := by rw [hx16] at h_s3_x15; linarith only [h_s3_x15]
    exact (mul_eq_zero.mp h1).resolve_left sqrt3_ne_zero
  have hx01 : X 0 1 = 0 := by
    rw [hx03, hx15] at e01; linarith only [e01]
  have hx24 : X 2 4 = 0 := by
    rw [hx01, hx06] at e04; linarith only [e04]
  have hupper : ∀ i j : Fin 7, i < j → X i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hupper i j hlt
  · exact hdiag i
  · rw [hXsym.apply j i]; exact hupper j i hgt

lemma q_compl_le_two_of_sub_H7 {G : SimpleGraph (Fin 7)}
    (e : Fin 7 ≃ Fin 7) (hsub : ∀ u v, G.Adj u v → graphH7.Adj (e u) (e v)) :
    q Gᶜ ≤ 2 :=
  (q_compl_le_of_spanning_subgraph_ssp e hsub matH7c matH7c_mem_S matH7c_hasSSP).trans
    matH7c_card_roots

-- ---- 4C. Ten Pure-Integer Residual Witnesses ----

-- 1. n=5, S^2_{2,1} (mask 836), deg 4
def matS221 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2,  0,  0,  2,  0;
      0, -2,  0,  0,  1;
      0,  0, -2,  0,  1;
      2,  0,  0, -1, -1;
      0,  1,  1, -1, -2]

lemma matS221_isSymm : matS221.IsSymm := by decide
def graphS221 : SimpleGraph (Fin 5) := graphOfMat matS221 matS221_isSymm

lemma q_graphS221_le_four : q graphS221 ≤ 4 :=
  (q_le graphS221 _ (int_mat_mem_graphOfMat matS221 matS221_isSymm)).trans
    (card_roots_le_4_int matS221 matS221_isSymm 3 (-9) (-26) (-8) (by decide))

-- 2. n=5, T_{2,2} (deg 4)
def matT22 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1;
     0, 0, 0, 1, 0;
     0, 0, 0, 1, 1;
     0, 1, 1, 1, 1;
     1, 0, 1, 1, 1]

lemma matT22_isSymm : matT22.IsSymm := by decide

lemma q_T22_le_four : q T22 ≤ 4 := by
  let e : Fin 5 ≃ Fin 5 :=
    { toFun := ![0, 4, 2, 3, 1]
      invFun := ![0, 4, 2, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  have hiso : T22 ≃g graphOfMat matT22 matT22_isSymm :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [T22, e, graphOfMat, matT22, pathGraph_adj, SimpleGraph.edge_adj] }
  rw [q_iso hiso]
  exact (q_le _ _ (int_mat_mem_graphOfMat matT22 matT22_isSymm)).trans
    (card_roots_le_4_int matT22 matT22_isSymm (-3) (-1) 3 0 (by decide))

-- 3. n=6, S^3_{2,1} (mask 22788), deg 5
def matS321 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 1;
     0, 1, 1, 0, 1, 0]

lemma matS321_isSymm : matS321.IsSymm := by decide
def graphS321 : SimpleGraph (Fin 6) := graphOfMat matS321 matS321_isSymm

lemma q_graphS321_le_five : q graphS321 ≤ 5 :=
  (q_le graphS321 _ (int_mat_mem_graphOfMat matS321 matS321_isSymm)).trans
    (card_roots_le_5_int matS321 matS321_isSymm 0 (-5) 0 5 0 (by decide))

-- 4. n=6, W(2,1) (mask 26696), deg 5
def matW21 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0,  0,  0,  2,  0;
     0, 2,  0,  2,  0,  0;
     0, 0, -2,  0,  0,  1;
     0, 2,  0, -1,  0, -1;
     2, 0,  0,  0, -1, -1;
     0, 0,  1, -1, -1, -2]

lemma matW21_isSymm : matW21.IsSymm := by decide
def graphW21 : SimpleGraph (Fin 6) := graphOfMat matW21 matW21_isSymm

lemma q_graphW21_le_five : q graphW21 ≤ 5 :=
  (q_le graphW21 _ (int_mat_mem_graphOfMat matW21 matW21_isSymm)).trans
    (card_roots_le_5_int matW21 matW21_isSymm 0 (-18) 0 71 30 (by decide))

-- 5. n=6, dup(T_{2,2}) (mask 30984), deg 4
def matDupT22 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 5, 0;
     0, 0, 0, 0, 0, 3;
     0, 0, 0, 0, 0, 4;
     0, 0, 0, 0, 5, 5;
     5, 0, 0, 5, 5, 5;
     0, 3, 4, 5, 5, 5]

lemma matDupT22_isSymm : matDupT22.IsSymm := by decide
def graphDupT22 : SimpleGraph (Fin 6) := graphOfMat matDupT22 matDupT22_isSymm

lemma q_graphDupT22_le_four : q graphDupT22 ≤ 4 :=
  (q_le graphDupT22 _ (int_mat_mem_graphOfMat matDupT22 matDupT22_isSymm)).trans
    (card_roots_le_4_int matDupT22 matDupT22_isSymm (-15) (-25) 375 0 (by decide))

-- 6. n=7, W(3,0) (mask 1706256), deg 5
def matW30 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 1;
     0, 1, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 1, 1, 0]

lemma matW30_isSymm : matW30.IsSymm := by decide
def graphW30 : SimpleGraph (Fin 7) := graphOfMat matW30 matW30_isSymm

lemma q_graphW30_le_five : q graphW30 ≤ 5 :=
  (q_le graphW30 _ (int_mat_mem_graphOfMat matW30 matW30_isSymm)).trans
    (card_roots_le_5_int matW30 matW30_isSymm 0 (-5) 0 4 0 (by decide))

-- 7. n=7, K_1 + net (mask 1876992), deg 5
def matK1Net : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 1, 0, 1, 1;
     0, 0, 1, 0, 1, 0, 1;
     0, 1, 0, 0, 1, 1, 0]

lemma matK1Net_isSymm : matK1Net.IsSymm := by decide
def graphK1Net : SimpleGraph (Fin 7) := graphOfMat matK1Net matK1Net_isSymm

lemma q_graphK1Net_le_five : q graphK1Net ≤ 5 :=
  (q_le graphK1Net _ (int_mat_mem_graphOfMat matK1Net matK1Net_isSymm)).trans
    (card_roots_le_5_int matK1Net matK1Net_isSymm (-1) (-4) 1 1 0 (by decide))

-- 8. n=7, 2-triangle + 2 leaves (mask 1761552), deg 5
def matG1761552 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2,  0, 0, 0,  0, -2, 0;
      0,  2, 0, 0, -2,  0, 0;
      0,  0, 2, 0,  0,  2, 2;
      0,  0, 0, 2,  2,  0, 2;
      0, -2, 0, 2,  0,  0, 1;
     -2,  0, 2, 0,  0,  0, 1;
      0,  0, 2, 2,  1,  1, 0]

lemma matG1761552_isSymm : matG1761552.IsSymm := by decide
def graphG1761552 : SimpleGraph (Fin 7) := graphOfMat matG1761552 matG1761552_isSymm

lemma q_graphG1761552_le_five : q graphG1761552 ≤ 5 :=
  (q_le graphG1761552 _ (int_mat_mem_graphOfMat matG1761552 matG1761552_isSymm)).trans
    (card_roots_le_5_int matG1761552 matG1761552_isSymm (-12) 42 (-8) (-184) 224 (by decide))

-- 9. n=7, triangle + P_2 + 2 leaves (mask 1970692), deg 5
def matG1970692 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 1,  0,  0, -1,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  0;
      0,  0,  0,  0, -1,  0,  0;
     -1,  0,  0,  0,  0,  0, -1;
      0,  0, -1,  0, -2, -2,  2;
      0, -1,  0,  0, -2, -2,  2;
      0,  0,  0, -1,  2,  2, -1]

lemma matG1970692_isSymm : matG1970692.IsSymm := by decide
def graphG1970692 : SimpleGraph (Fin 7) := graphOfMat matG1970692 matG1970692_isSymm

lemma q_graphG1970692_le_five : q graphG1970692 ≤ 5 :=
  (q_le graphG1970692 _ (int_mat_mem_graphOfMat matG1970692 matG1970692_isSymm)).trans
    (card_roots_le_5_int matG1970692 matG1970692_isSymm 4 (-12) (-4) 11 0 (by decide))

-- 10. n=7, triangle + P_2 + leaf + leaf (mask 1982980), deg 5
def matG1982980 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 1, 0,  0,  0;
     0, 0, 0, 0, 0,  1,  0;
     0, 0, 0, 0, 0,  0,  1;
     1, 0, 0, 1, 0,  0,  1;
     0, 0, 0, 0, 0,  1,  1;
     0, 1, 0, 0, 1, -1, -1;
     0, 0, 1, 1, 1, -1, -1]

lemma matG1982980_isSymm : matG1982980.IsSymm := by decide
def graphG1982980 : SimpleGraph (Fin 7) := graphOfMat matG1982980 matG1982980_isSymm

lemma q_graphG1982980_le_five : q graphG1982980 ≤ 5 :=
  (q_le graphG1982980 _ (int_mat_mem_graphOfMat matG1982980 matG1982980_isSymm)).trans
    (card_roots_le_5_int matG1982980 matG1982980_isSymm 1 (-8) (-2) 8 0 (by decide))

/- ============================================================================
   SECTION 5A: Graph Utilities, Twin-Killing Lemma, and Cases n = 0..5
   ============================================================================ -/

section GraphTheory
open Classical

noncomputable def nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  𝒥.filter           (G.Adj v)

noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := (nbhd G v).card

noncomputable def edgeSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  𝒥.filter           fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (edgeSet G).card

lemma not_adj_symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : ¬ G.Adj u v) : ¬ G.Adj v u :=
  fun h' => h h'.symm

lemma mem_nbhd {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ nbhd G v ↔ G.Adj v w := by
  simp [nbhd]

lemma mem_edgeSet {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n × Fin n} :
    p ∈ edgeSet G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  simp [edgeSet]

lemma deg_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v + deg Gᶜ v = n - 1 := by
  have hdisj : Disjoint (nbhd G v) (nbhd Gᶜ v) := by
    rw [𝒬                   ]
    intro w hw1 hw2
    rw [mem_nbhd] at hw1 hw2
    exact hw2.2 hw1
  have hunion : nbhd G v ∪ nbhd Gᶜ v = 𝒥.erase           v := by
    ext w
    simp only [𝒺               , mem_nbhd, 𝒠               , 𝒞              , and_true,
      SimpleGraph.compl_adj]
    by_cases hvw : v = w
    · subst hvw; simp
    · simp only [hvw, Ne.symm hvw, ne_eq, not_false_eq_true, true_and, iff_true]
      exact Classical.em (G.Adj v w)
  have hcard := 𝒱                             hdisj
  rw [hunion, 𝒭                        (𝒞               v), 𝒿               , 𝒹               ] at hcard
  exact hcard.symm

lemma edgeCount_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeCount G + edgeCount Gᶜ = n * (n - 1) / 2 := by
  let sall := 𝒥.filter           fun p : Fin n × Fin n => p.1 < p.2
  have hdisj : Disjoint (edgeSet G) (edgeSet Gᶜ) := by
    rw [𝒬                   ]
    intro p hp1 hp2
    rw [mem_edgeSet] at hp1 hp2
    exact hp2.2.2 hp1.2
  have hunion : edgeSet G ∪ edgeSet Gᶜ = sall := by
    ext p
    simp only [sall, 𝒺               , mem_edgeSet, 𝒢                , 𝒞              , true_and,
      SimpleGraph.compl_adj]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hadj : G.Adj p.1 p.2
      · exact Or.inl ⟨h, hadj⟩
      · exact Or.inr ⟨h, ne_of_lt h, hadj⟩
  have hcard_all : 2 * sall.card = n * (n - 1) := by
    let sgt := 𝒥.filter           fun p : Fin n × Fin n => p.2 < p.1
    have hbij : sall.card = sgt.card := by
      refine 𝓩               (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [sall, sgt, 𝒢                , 𝒞              , true_and] at hp ⊢; exact hp)
        (fun p₁ _ p₂ _ h => by
          rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨c, d⟩
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
        (fun p hp => ⟨(p.2, p.1), by
          simp only [sall, sgt, 𝒢                , 𝒞              , true_and] at hp ⊢; exact hp, rfl⟩)
    have hdisj' : Disjoint sall sgt := by
      rw [𝒬                   ]
      intro p hp1 hp2
      simp only [sall, sgt, 𝒢                , 𝒞              , true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hunion' : sall ∪ sgt = 𝒥.filter           fun p : Fin n × Fin n => p.1 ≠ p.2 := by
      ext p
      simp only [sall, sgt, 𝒺               , 𝒢                , 𝒞              , true_and]
      exact (ne_iff_lt_or_gt).symm
    have hoff : (𝒥.filter           fun p : Fin n × Fin n => p.1 ≠ p.2).card = n * (n - 1) := by
      let sd := 𝒥.filter           fun p : Fin n × Fin n => p.1 = p.2
      let sn := 𝒥.filter           fun p : Fin n × Fin n => p.1 ≠ p.2
      have hdiag : sd.card = n := by
        refine (𝓩               (fun p _ => p.1) (fun _ _ => 𝒞               _)
          (fun p₁ hp1 p₂ hp2 h => by
            simp only [sd, 𝒢                , 𝒞              , true_and] at hp1 hp2
            exact Prod.ext h (hp1.symm.trans (h.trans hp2)))
          (fun a _ => ⟨(a, a), by simp [sd], rfl⟩)).trans (by simp)
      have hdisj_d : Disjoint sd sn := by
        rw [𝒬                   ]
        intro p h1 h2
        simp only [sd, sn, 𝒢                , 𝒞              , true_and] at h1 h2
        exact h2 h1
      have hunion_d : sd ∪ sn = 𝒥           := by
        ext p; simp only [sd, sn, 𝒺               , 𝒢                , 𝒞              , true_and,
          iff_true]; exact Classical.em _
      have htot := 𝒱                             hdisj_d
      rw [hunion_d, 𝒿               , 𝕔                , 𝒹               , hdiag] at htot
      have hmul : n * n = n + n * (n - 1) := by
        cases n with
        | zero => simp
        | succ m => simp [Nat.mul_succ]; ring
      change sn.card = n * (n - 1)
      omega
    have hu := 𝒱                             hdisj'
    rw [hunion', hoff, ← hbij] at hu
    omega
  have hu := 𝒱                             hdisj
  rw [hunion] at hu
  change (edgeSet G).card + (edgeSet Gᶜ).card = n * (n - 1) / 2
  omega

lemma sum_deg_eq_two_mul_edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v : Fin n, deg G v = 2 * edgeCount G := by
  let sgt := 𝒥.filter           fun p : Fin n × Fin n => p.2 < p.1 ∧ G.Adj p.1 p.2
  let sadj := 𝒥.filter           fun p : Fin n × Fin n => G.Adj p.1 p.2
  have hsum : ∑ v : Fin n, deg G v = sadj.card := by
    simp only [deg, nbhd, sadj, 𝔘                 ]
    rw [𝔐                    ]
  have hbij : (edgeSet G).card = sgt.card := by
    refine 𝓩               (fun p _ => (p.2, p.1))
      (fun p hp => by
        rw [mem_edgeSet] at hp
        simp only [sgt, 𝒢                , 𝒞              , true_and]
        exact ⟨hp.1, hp.2.symm⟩)
      (fun p₁ _ p₂ _ h => by
        rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨c, d⟩
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun p hp => ⟨(p.2, p.1), by
        simp only [sgt, 𝒢                , 𝒞              , true_and] at hp
        rw [mem_edgeSet]; exact ⟨hp.1, hp.2.symm⟩, rfl⟩)
  have hdisj : Disjoint (edgeSet G) sgt := by
    rw [𝒬                   ]
    intro p hp1 hp2
    rw [mem_edgeSet] at hp1
    simp only [sgt, 𝒢                , 𝒞              , true_and] at hp2
    exact lt_asymm hp1.1 hp2.1
  have hunion : edgeSet G ∪ sgt = sadj := by
    ext p
    simp only [sgt, sadj, 𝒺               , mem_edgeSet, 𝒢                , 𝒞              , true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact absurd heq (G.ne_of_adj h)
      · exact Or.inr ⟨hgt, h⟩
  have hu := 𝒱                             hdisj
  rw [hunion, ← hbij] at hu
  change ∑ v : Fin n, deg G v = 2 * (edgeSet G).card
  omega

lemma edgeCount_delVert {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1)) :
    edgeCount G = edgeCount (delVert G v) + deg G v := by
  let sAvoid := (edgeSet G).filter fun p => p.1 ≠ v ∧ p.2 ≠ v
  let sHit := (edgeSet G).filter fun p => p.1 = v ∨ p.2 = v
  have hdisj : Disjoint sAvoid sHit := by
    rw [𝒬                   ]
    intro p h1 h2
    simp only [sAvoid, sHit, 𝒢                ] at h1 h2
    tauto
  have hunion : sAvoid ∪ sHit = edgeSet G := by
    ext p
    simp only [sAvoid, sHit, 𝒺               , 𝒢                ]
    tauto
  have hAvoid : sAvoid.card = (edgeSet (delVert G v)).card := by
    symm
    refine 𝓩               (fun p _ => (v.succAbove p.1, v.succAbove p.2))
      (fun p hp => by
        rw [mem_edgeSet] at hp
        simp only [sAvoid, 𝒢                , mem_edgeSet]
        exact ⟨⟨Fin.succAbove_lt_succAbove_iff.mpr hp.1, hp.2⟩,
          Fin.succAbove_ne v p.1, Fin.succAbove_ne v p.2⟩)
      (fun p₁ _ p₂ _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.succAbove_right_injective h.1) (Fin.succAbove_right_injective h.2))
      (fun p hp => by
        simp only [sAvoid, 𝒢                , mem_edgeSet] at hp
        obtain ⟨a, ha⟩ := exists_succAbove_eq p.1 v hp.2.1
        obtain ⟨b, hb⟩ := exists_succAbove_eq p.2 v hp.2.2
        refine ⟨(a, b), ?_, Prod.ext ha hb⟩
        rw [mem_edgeSet]
        refine ⟨Fin.succAbove_lt_succAbove_iff.mp (by rw [ha, hb]; exact hp.1.1),
          by change G.Adj (v.succAbove a) (v.succAbove b); rw [ha, hb]; exact hp.1.2⟩)
  have hHit : sHit.card = deg G v := by
    refine 𝓩               (fun p _ => if p.1 = v then p.2 else p.1)
      (fun p hp => by
        simp only [sHit, 𝒢                , mem_edgeSet] at hp
        rw [mem_nbhd]
        split_ifs with h1
        · rw [← h1]; exact hp.1.2
        · rcases hp.2 with h | h
          · exact absurd h h1
          · rw [← h]; exact hp.1.2.symm)
      (fun p₁ hp1 p₂ hp2 h => by
        simp only [sHit, 𝒢                , mem_edgeSet] at hp1 hp2
        by_cases h1 : p₁.1 = v <;> by_cases h2 : p₂.1 = v
        · simp only [h1, h2, ↓reduceIte] at h
          exact Prod.ext (h1.trans h2.symm) h
        · simp only [h1, h2, ↓reduceIte] at h
          rcases hp2.2 with h2' | h2'
          · exact absurd h2' h2
          · exfalso
            have ha : v < p₁.2 := h1 ▸ hp1.1.1
            have hb : p₁.2 < v := h ▸ h2' ▸ hp2.1.1
            exact lt_asymm ha hb
        · simp only [h1, h2, ↓reduceIte] at h
          rcases hp1.2 with h1' | h1'
          · exact absurd h1' h1
          · exfalso
            have ha : p₁.1 < v := h1' ▸ hp1.1.1
            have hb : v < p₁.1 := h.symm ▸ h2 ▸ hp2.1.1
            exact lt_asymm ha hb
        · simp only [h1, h2, ↓reduceIte] at h
          rcases hp1.2 with h1' | h1'
          · exact absurd h1' h1
          · rcases hp2.2 with h2' | h2'
            · exact absurd h2' h2
            · exact Prod.ext h (h1'.trans h2'.symm))
      (fun w hw => by
        rw [mem_nbhd] at hw
        rcases lt_trichotomy v w with hlt | heq | hgt
        · exact ⟨(v, w), by simp [sHit, mem_edgeSet, hlt, hw], by simp⟩
        · exact absurd heq (G.ne_of_adj hw)
        · exact ⟨(w, v), by simp [sHit, mem_edgeSet, hgt, hw.symm], by simp [ne_of_lt hgt]⟩)
  have hu := 𝒱                             hdisj
  rw [hunion, hAvoid, hHit] at hu
  change (edgeSet G).card = (edgeSet (delVert G v)).card + deg G v
  exact hu

lemma isTwin_trans {n : ℕ} {G : SimpleGraph (Fin n)} {u a b : Fin n}
    (hua : IsTwin G u a) (hub : IsTwin G u b) (hab : a ≠ b) :
    IsTwin G a b := by
  rcases hua with ⟨hna, hadja, ha⟩ | ⟨hna, hnadja, ha⟩
  · rcases hub with ⟨hnb, hadjb, hb⟩ | ⟨hnb, hnadjb, hb⟩
    · refine Or.inl ⟨hab, (ha b hnb.symm hab.symm).mp hadjb, fun w hwa hwb => ?_⟩
      by_cases hwu : w = u
      · subst hwu; exact ⟨fun _ => hadjb.symm, fun _ => hadja.symm⟩
      · exact (ha w hwu hwa).symm.trans (hb w hwu hwb)
    · exfalso
      have h1 : ¬ G.Adj a b := fun h => hnadjb ((ha b hnb.symm hab.symm).mpr h)
      have h2 : G.Adj b a := (hb a hna.symm hab).mp hadja
      exact h1 h2.symm
  · rcases hub with ⟨hnb, hadjb, hb⟩ | ⟨hnb, hnadjb, hb⟩
    · exfalso
      have h1 : ¬ G.Adj b a := fun h => hnadja ((hb a hna.symm hab).mpr h)
      have h2 : G.Adj a b := (ha b hnb.symm hab.symm).mp hadjb
      exact h1 h2.symm
    · refine Or.inr ⟨hab, fun h => hnadjb ((ha b hnb.symm hab.symm).mpr h), fun w hwa hwb => ?_⟩
      by_cases hwu : w = u
      · subst hwu; exact ⟨fun h => absurd h.symm hnadja, fun h => absurd h.symm hnadjb⟩
      · exact (ha w hwu hwa).symm.trans (hb w hwu hwb)

lemma lift_twin_avoiding {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {v : Fin (m + 1)}
    {a b : Fin m} (ht : IsTwin (delVert G v) a b)
    (heq_v : G.Adj (v.succAbove a) v ↔ G.Adj (v.succAbove b) v) :
    IsTwin G (v.succAbove a) (v.succAbove b) := by
  have hne : v.succAbove a ≠ v.succAbove b := by
    rcases ht with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact Fin.succAbove_right_injective.ne h
  have hcomm : ∀ w, w ≠ v.succAbove a → w ≠ v.succAbove b →
      (G.Adj (v.succAbove a) w ↔ G.Adj (v.succAbove b) w) := by
    intro w hwa hwb
    by_cases hwv : w = v
    · subst hwv; exact heq_v
    · obtain ⟨w', rfl⟩ := exists_succAbove_eq w v hwv
      have hwa' : w' ≠ a := fun h => hwa (by rw [h])
      have hwb' : w' ≠ b := fun h => hwb (by rw [h])
      rcases ht with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact h w' hwa' hwb'
      · exact h w' hwa' hwb'
  rcases ht with ⟨_, hadj, _⟩ | ⟨_, hnadj, _⟩
  · exact Or.inl ⟨hne, hadj, hcomm⟩
  · exact Or.inr ⟨hne, hnadj, hcomm⟩

lemma twin_killing {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1))
    (hdeg : ∀ x y, G.Adj v x → G.Adj v y → x = y)
    (a b c d : Fin m)
    (hab : IsTwin (delVert G v) a b) (hcd : IsTwin (delVert G v) c d)
    (hdiff : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    HasTwin G := by
  by_cases h1 : G.Adj (v.succAbove a) v ↔ G.Adj (v.succAbove b) v
  · exact ⟨v.succAbove a, v.succAbove b, lift_twin_avoiding hab h1⟩
  · by_cases h2 : G.Adj (v.succAbove c) v ↔ G.Adj (v.succAbove d) v
    · exact ⟨v.succAbove c, v.succAbove d, lift_twin_avoiding hcd h2⟩
    · have hex_ab : ∃ x y : Fin m, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
          G.Adj v (v.succAbove x) ∧ ¬ G.Adj v (v.succAbove y) := by
        by_cases ha : G.Adj v (v.succAbove a)
        · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, ha, fun hb => h1 ⟨fun _ => hb.symm, fun _ => ha.symm⟩⟩
        · have hb : G.Adj v (v.succAbove b) := by
            by_contra hnb; exact h1 ⟨fun h => absurd h.symm ha, fun h => absurd h.symm hnb⟩
          exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, hb, ha⟩
      have hex_cd : ∃ x y : Fin m, (x = c ∧ y = d ∨ x = d ∧ y = c) ∧
          G.Adj v (v.succAbove x) ∧ ¬ G.Adj v (v.succAbove y) := by
        by_cases hc : G.Adj v (v.succAbove c)
        · exact ⟨c, d, Or.inl ⟨rfl, rfl⟩, hc, fun hd => h2 ⟨fun _ => hd.symm, fun _ => hc.symm⟩⟩
        · have hd : G.Adj v (v.succAbove d) := by
            by_contra hnd; exact h2 ⟨fun h => absurd h.symm hc, fun h => absurd h.symm hnd⟩
          exact ⟨d, c, Or.inr ⟨rfl, rfl⟩, hd, hc⟩
      obtain ⟨w1, y1, hxy1, hw1, hy1⟩ := hex_ab
      obtain ⟨w2, y2, hxy2, hw2, hy2⟩ := hex_cd
      have hw : w1 = w2 := Fin.succAbove_right_injective (hdeg _ _ hw1 hw2)
      subst hw
      have ht1 : IsTwin (delVert G v) w1 y1 := by
        rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact isTwin_symm hab
      have ht2 : IsTwin (delVert G v) w1 y2 := by
        rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcd
        · exact isTwin_symm hcd
      have hyne : y1 ≠ y2 := by
        intro heq; subst heq
        rcases hxy1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hxy2 with ⟨h2c, h2d⟩ | ⟨h2c, h2d⟩
        · exact hdiff (Or.inl ⟨h1a.symm.trans h2c, h1b.symm.trans h2d⟩)
        · exact hdiff (Or.inr ⟨h1a.symm.trans h2c, h1b.symm.trans h2d⟩)
        · exact hdiff (Or.inr ⟨h1b.symm.trans h2d, h1a.symm.trans h2c⟩)
        · exact hdiff (Or.inl ⟨h1b.symm.trans h2d, h1a.symm.trans h2c⟩)
      have ht12 : IsTwin (delVert G v) y1 y2 := isTwin_trans ht1 ht2 hyne
      refine ⟨v.succAbove y1, v.succAbove y2, lift_twin_avoiding ht12 ?_⟩
      exact ⟨fun h => absurd h.symm hy1, fun h => absurd h.symm hy2⟩

-- ---- Helper constructors for equivalences and cycles ----

noncomputable def equivOfInj {n : ℕ} (f : Fin n → Fin n) (hf : 𝒨                  f) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective f (𝖅.mp                              hf)

lemma mkCycle3 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 : Fin n)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e20 : G.Adj v2 v0) :
    HasCycle G 3 := by
  let f : Fin 3 → Fin n := ![v0, v1, v2]
  have hf : 𝒨                  f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12
            | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
  refine ⟨⟨f, hf⟩, fun i => ?_⟩
  fin_cases i <;> simpa [f] using (by first | exact e01 | exact e12 | exact e20)

lemma mkCycle4 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 v3 : Fin n)
    (hinj : 𝒨                  ![v0, v1, v2, v3])
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e30 : G.Adj v3 v0) :
    HasCycle G 4 := by
  refine ⟨⟨![v0, v1, v2, v3], hinj⟩, fun i => ?_⟩
  fin_cases i <;> simpa using (by first | exact e01 | exact e12 | exact e23 | exact e30)

lemma mkCycle5 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 v3 v4 : Fin n)
    (hinj : 𝒨                  ![v0, v1, v2, v3, v4])
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0) :
    HasCycle G 5 := by
  refine ⟨⟨![v0, v1, v2, v3, v4], hinj⟩, fun i => ?_⟩
  fin_cases i <;> simpa using (by first | exact e01 | exact e12 | exact e23 | exact e34 | exact e40)

lemma mkCycle6 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 v3 v4 v5 : Fin n)
    (hinj : 𝒨                  ![v0, v1, v2, v3, v4, v5])
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0) :
    HasCycle G 6 := by
  refine ⟨⟨![v0, v1, v2, v3, v4, v5], hinj⟩, fun i => ?_⟩
  fin_cases i <;> simpa using (by
    first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e50)

lemma mkCycle7 {n : ℕ} {G : SimpleGraph (Fin n)} (v0 v1 v2 v3 v4 v5 v6 : Fin n)
    (hinj : 𝒨                  ![v0, v1, v2, v3, v4, v5, v6])
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e60 : G.Adj v6 v0) :
    HasCycle G 7 := by
  refine ⟨⟨![v0, v1, v2, v3, v4, v5, v6], hinj⟩, fun i => ?_⟩
  fin_cases i <;> simpa using (by
    first | exact e01 | exact e12 | exact e23 | exact e34 | exact e45 | exact e56 | exact e60)

lemma hasCycle_of_iso {n k : ℕ} [NeZero k] {G H : SimpleGraph (Fin n)}
    (e : G ≃g H) (h : HasCycle G k) : HasCycle H k := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans e.toEquiv.toEmbedding, fun i => e.map_adj_iff.mpr (hf i)⟩

lemma inj_vec4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    𝒨                  ![a, b, c, d] := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
    first | exact absurd h hab | exact absurd h.symm hab | exact absurd h hac | exact absurd h.symm hac
          | exact absurd h had | exact absurd h.symm had | exact absurd h hbc | exact absurd h.symm hbc
          | exact absurd h hbd | exact absurd h.symm hbd | exact absurd h hcd | exact absurd h.symm hcd

lemma inj_vec5 {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    𝒨                  ![a, b, c, d, e] := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
    first | exact absurd h hab | exact absurd h.symm hab | exact absurd h hac | exact absurd h.symm hac
          | exact absurd h had | exact absurd h.symm had | exact absurd h hae | exact absurd h.symm hae
          | exact absurd h hbc | exact absurd h.symm hbc | exact absurd h hbd | exact absurd h.symm hbd
          | exact absurd h hbe | exact absurd h.symm hbe | exact absurd h hcd | exact absurd h.symm hcd
          | exact absurd h hce | exact absurd h.symm hce | exact absurd h hde | exact absurd h.symm hde

lemma inj_vec6 {α : Type*} {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    𝒨                  ![a, b, c, d, e, f] := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
    first | exact absurd h hab | exact absurd h.symm hab | exact absurd h hac | exact absurd h.symm hac
          | exact absurd h had | exact absurd h.symm had | exact absurd h hae | exact absurd h.symm hae
          | exact absurd h haf | exact absurd h.symm haf | exact absurd h hbc | exact absurd h.symm hbc
          | exact absurd h hbd | exact absurd h.symm hbd | exact absurd h hbe | exact absurd h.symm hbe
          | exact absurd h hbf | exact absurd h.symm hbf | exact absurd h hcd | exact absurd h.symm hcd
          | exact absurd h hce | exact absurd h.symm hce | exact absurd h hcf | exact absurd h.symm hcf
          | exact absurd h hde | exact absurd h.symm hde | exact absurd h hdf | exact absurd h.symm hdf
          | exact absurd h hef | exact absurd h.symm hef

lemma mkCycle4_comp {n m : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m → Fin n)
    (hf : 𝒨                  f) (i0 i1 i2 i3 : Fin m)
    (hi : 𝒨                  ![i0, i1, i2, i3])
    (e0 : G.Adj (f i0) (f i1)) (e1 : G.Adj (f i1) (f i2))
    (e2 : G.Adj (f i2) (f i3)) (e3 : G.Adj (f i3) (f i0)) : HasCycle G 4 := by
  refine mkCycle4 (f i0) (f i1) (f i2) (f i3) ?_ e0 e1 e2 e3
  have heq : (![f i0, f i1, f i2, f i3] : Fin 4 → Fin n) = f ∘ ![i0, i1, i2, i3] := by
    funext r; fin_cases r <;> rfl
  rw [heq]; exact hf.comp hi

lemma mkCycle5_comp {n m : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m → Fin n)
    (hf : 𝒨                  f) (i0 i1 i2 i3 i4 : Fin m)
    (hi : 𝒨                  ![i0, i1, i2, i3, i4])
    (e0 : G.Adj (f i0) (f i1)) (e1 : G.Adj (f i1) (f i2)) (e2 : G.Adj (f i2) (f i3))
    (e3 : G.Adj (f i3) (f i4)) (e4 : G.Adj (f i4) (f i0)) : HasCycle G 5 := by
  refine mkCycle5 (f i0) (f i1) (f i2) (f i3) (f i4) ?_ e0 e1 e2 e3 e4
  have heq : (![f i0, f i1, f i2, f i3, f i4] : Fin 5 → Fin n) = f ∘ ![i0, i1, i2, i3, i4] := by
    funext r; fin_cases r <;> rfl
  rw [heq]; exact hf.comp hi

lemma mkCycle6_comp {n m : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m → Fin n)
    (hf : 𝒨                  f) (i0 i1 i2 i3 i4 i5 : Fin m)
    (hi : 𝒨                  ![i0, i1, i2, i3, i4, i5])
    (e0 : G.Adj (f i0) (f i1)) (e1 : G.Adj (f i1) (f i2)) (e2 : G.Adj (f i2) (f i3))
    (e3 : G.Adj (f i3) (f i4)) (e4 : G.Adj (f i4) (f i5)) (e5 : G.Adj (f i5) (f i0)) :
    HasCycle G 6 := by
  refine mkCycle6 (f i0) (f i1) (f i2) (f i3) (f i4) (f i5) ?_ e0 e1 e2 e3 e4 e5
  have heq : (![f i0, f i1, f i2, f i3, f i4, f i5] : Fin 6 → Fin n) = f ∘ ![i0, i1, i2, i3, i4, i5] := by
    funext r; fin_cases r <;> rfl
  rw [heq]; exact hf.comp hi

lemma card_three_of_ne {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [𝓚                            (by simp [hab, hac]), 𝒳                hbc]

lemma card_four_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [𝓚                            (by simp [hab, hac, had]), card_three_of_ne hbc hbd hcd]

lemma surj_vec7 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 : α)
    (h : ∀ w : α, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = v5 ∨ w = v6) :
    𝒾                   (![v0, v1, v2, v3, v4, v5, v6] : Fin 7 → α) := fun w => by
  rcases h w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩

lemma nodup_append_singleton {α : Type*} {L : List α} {u : α} (hnd : L.Nodup) (hu : u ∉ L) :
    (L ++ [u]).Nodup :=
  𝔟.mpr                 ⟨hnd, 𝖊                    u, fun _ ha _ hb hab =>
    hu ((hab.trans (𝓪.mp                  hb)) ▸ ha)⟩

-- ---- Base cases n = 0, 1, 2, 3, 4 ----

lemma H1_at_0 (G : SimpleGraph (Fin 0)) : q G + q Gᶜ ≤ 0 + 2 := by
  rw [q_zero_n G, q_zero_n Gᶜ]; omega

lemma H1_at_1 (G : SimpleGraph (Fin 1)) : q G + q Gᶜ ≤ 1 + 2 := by
  have := q_le_card G; have := q_le_card Gᶜ; omega

lemma H1_at_2 (G : SimpleGraph (Fin 2)) : q G + q Gᶜ ≤ 2 + 2 := by
  have := q_le_card G; have := q_le_card Gᶜ; omega

lemma n3_hasTwin (G : SimpleGraph (Fin 3)) : HasTwin G := by
  by_cases h01 : G.Adj 0 1 <;> by_cases h02 : G.Adj 0 2 <;> by_cases h12 : G.Adj 1 2
  · refine ⟨0, 1, Or.inl ⟨by decide, h01, fun w hw0 hw1 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact ⟨fun _ => h12, fun _ => h02⟩
  · refine ⟨1, 2, Or.inr ⟨by decide, h12, fun w hw1 hw2 => ?_⟩⟩
    fin_cases w
    · exact ⟨fun _ => h02.symm, fun _ => h01.symm⟩
    · exact absurd rfl hw1
    · exact absurd rfl hw2
  · refine ⟨0, 2, Or.inr ⟨by decide, h02, fun w hw0 hw2 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact ⟨fun _ => h12.symm, fun _ => h01⟩
    · exact absurd rfl hw2
  · refine ⟨0, 1, Or.inl ⟨by decide, h01, fun w hw0 hw1 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact ⟨fun h => absurd h h02, fun h => absurd h h12⟩
  · refine ⟨0, 1, Or.inr ⟨by decide, h01, fun w hw0 hw1 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact ⟨fun _ => h12, fun _ => h02⟩
  · refine ⟨0, 2, Or.inl ⟨by decide, h02, fun w hw0 hw2 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact ⟨fun h => absurd h h01, fun h => absurd h.symm h12⟩
    · exact absurd rfl hw2
  · refine ⟨1, 2, Or.inl ⟨by decide, h12, fun w hw1 hw2 => ?_⟩⟩
    fin_cases w
    · exact ⟨fun h => absurd h.symm h01, fun h => absurd h.symm h02⟩
    · exact absurd rfl hw1
    · exact absurd rfl hw2
  · refine ⟨0, 1, Or.inr ⟨by decide, h01, fun w hw0 hw1 => ?_⟩⟩
    fin_cases w
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact ⟨fun h => absurd h h02, fun h => absurd h h12⟩

lemma H1_at_3 (G : SimpleGraph (Fin 3)) : q G + q Gᶜ ≤ 3 + 2 := by
  obtain ⟨u, v, ht⟩ := n3_hasTwin G
  exact twin_induction G u v ht (H1_at_2 (delVert G v))

def complBool {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  (i != j) && !(adj i j)

def adjPath (n : ℕ) (i j : Fin n) : Bool := (i.val + 1 == j.val) || (j.val + 1 == i.val)

lemma adjPath_symm (n : ℕ) (i j : Fin n) : adjPath n i j = adjPath n j i := by
  unfold adjPath; exact 𝖐            _ _

lemma adjPath_irrefl (n : ℕ) (i : Fin n) : adjPath n i i = false := by
  unfold adjPath; simp

lemma adjPath_iff (n : ℕ) (i j : Fin n) : (pathGraph n).Adj i j ↔ adjPath n i j = true := by
  simp [pathGraph_adj, adjPath]

def adjT22 (i j : Fin 5) : Bool := adjPath 5 i j || (i.val == 1 && j.val == 3) || (i.val == 3 && j.val == 1)

lemma adjT22_symm (i j : Fin 5) : adjT22 i j = adjT22 j i := by fin_cases i <;> fin_cases j <;> decide
lemma adjT22_irrefl (i : Fin 5) : adjT22 i i = false := by fin_cases i <;> decide
lemma adjT22_iff (i j : Fin 5) : T22.Adj i j ↔ adjT22 i j = true := by
  fin_cases i <;> fin_cases j <;> simp [T22, pathGraph_adj, SimpleGraph.edge_adj, adjT22, adjPath]

lemma hasCycle_of_bool {n k : ℕ} [NeZero k] {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ adj i j = true) (v : Fin k → Fin n)
    (hinj : 𝒨                  v) (hc : ∀ i : Fin k, adj (v i) (v (i + 1)) = true) :
    HasCycle G k :=
  ⟨⟨v, hinj⟩, fun i => (hG _ _).mpr (hc i)⟩

lemma compl_iff_complBool {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ adj i j = true) (i j : Fin n) :
    Gᶜ.Adj i j ↔ complBool adj i j = true := by
  simp [SimpleGraph.compl_adj, complBool, hG]

def iso_graphOfMat_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ adj i j = true) (M : Matrix (Fin n) (Fin n) ℤ) (hsym : M.IsSymm)
    (f g : Fin n → Fin n) (hgf : ∀ i, g (f i) = i) (hfg : ∀ i, f (g i) = i)
    (hrel : ∀ a b : Fin n, ((f a != f b) && (M (f a) (f b) != 0)) = adj a b) :
    G ≃g graphOfMat M hsym :=
  { toEquiv := ⟨f, g, hgf, hfg⟩
    map_rel_iff' := fun {a b} => by
      change (f a ≠ f b ∧ M (f a) (f b) ≠ 0) ↔ G.Adj a b
      rw [hG, ← hrel a b]; simp }

lemma isTrueTwin_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ adj i j = true) (u v : Fin n)
    (hne : u ≠ v) (huv : adj u v = true)
    (hcomm : ∀ w : Fin n, w ≠ u → w ≠ v → adj u w = adj v w) : IsTrueTwin G u v :=
  ⟨hne, (hG u v).mpr huv, fun w hwu hwv => by rw [hG, hG, hcomm w hwu hwv]⟩

def isTwinB {n : ℕ} (a : Fin n → Fin n → Bool) (u v : Fin n) : Bool :=
  (u != v) && (𝓃             n).all fun w => w == u || w == v || a u w == a v w

def hasTwinB {n : ℕ} (a : Fin n → Fin n → Bool) : Bool :=
  (𝓃             n).any fun u => (𝓃             n).any fun v => Nat.ble (u.val + 1) v.val && isTwinB a u v

def isInjB {n : ℕ} (p : Fin n → Fin n) : Bool :=
  (𝓃             n).all fun i => (𝓃             n).all fun j => (p i != p j) || (i == j)

def isIsoB {n : ℕ} (a b : Fin n → Fin n → Bool) (p : Fin n → Fin n) : Bool :=
  isInjB p && (𝓃             n).all fun i => (𝓃             n).all fun j => a (p i) (p j) == b i j

def isCycB {n k : ℕ} [NeZero k] (a : Fin n → Fin n → Bool) (p : Fin k → Fin n) : Bool :=
  ((𝓃             k).all fun i => (𝓃             k).all fun j => (p i != p j) || (i == j)) &&
  (𝓃             k).all fun i => a (p i) (p (i + 1))

def isIsoVertB {n : ℕ} (a : Fin n → Fin n → Bool) (v : Fin n) : Bool :=
  (𝓃             n).all fun w => !(a v w)

def degB {n : ℕ} (a : Fin n → Fin n → Bool) (v : Fin n) : ℕ :=
  ((𝓃             n).filter fun w => a v w).length

def firstB {n : ℕ} [NeZero n] (p : Fin n → Bool) : Fin n :=
  ((𝓃             n).find? p).getD 0

lemma isTwin_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) {u v : Fin n} (ht : isTwinB a u v = true) :
    IsTwin G u v := by
  simp only [isTwinB, 𝓗               , bne_iff_ne, 𝓽               , 𝓜                ,
    𝓠              , beq_iff_eq, forall_const] at ht
  have hcomm : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := fun w hwu hwv => by
    rcases ht.2 w with (h | h) | h
    · exact absurd h hwu
    · exact absurd h hwv
    · rw [hG, hG, h]
  by_cases huv : G.Adj u v
  · exact Or.inl ⟨ht.1, huv, hcomm⟩
  · exact Or.inr ⟨ht.1, huv, hcomm⟩

lemma hasTwin_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) (ht : hasTwinB a = true) : HasTwin G := by
  simp only [hasTwinB, 𝔣               , 𝓜                , true_and, 𝓗               ] at ht
  obtain ⟨u, v, _, huv⟩ := ht; exact ⟨u, v, isTwin_of_bool hG huv⟩

lemma iso_of_bool {n : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) (hH : ∀ i j, H.Adj i j ↔ b i j = true)
    (p : Fin n → Fin n) (h : isIsoB a b p = true) : Nonempty (G ≃g H) := by
  simp only [isIsoB, isInjB, 𝓗               , 𝓽               , 𝓜                ,
    𝓠              , bne_iff_ne, beq_iff_eq, forall_const] at h
  have hinj : 𝒨                  p := fun i j hij => by
    rcases h.1 i j with hne | heq
    · exact absurd hij hne
    · exact heq
  let e : H ≃g G :=
    { toEquiv := equivOfInj p hinj
      map_rel_iff' := fun {i j} => by
        change G.Adj (p i) (p j) ↔ H.Adj i j
        rw [hG, hH, h.2 i j] }
  exact ⟨e.symm⟩

lemma hasCycle_of_isCycB {n k : ℕ} [NeZero k] {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) (p : Fin k → Fin n) (h : isCycB a p = true) :
    HasCycle G k := by
  simp only [isCycB, 𝓗               , 𝓽               , 𝓜                , 𝓠              ,
    bne_iff_ne, beq_iff_eq, forall_const] at h
  refine hasCycle_of_bool hG p (fun i j hij => ?_) h.2
  rcases h.1 i j with hne | heq
  · exact absurd hij hne
  · exact heq

lemma isoVert_of_bool {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hG : ∀ i j, G.Adj i j ↔ a i j = true) {v : Fin n} (h : isIsoVertB a v = true) :
    ∀ w, ¬ G.Adj v w := fun w hw => by
  simp only [isIsoVertB, 𝓽               , 𝓜                , 𝖑                , forall_const] at h
  rw [hG, h w] at hw; exact 𝔾                  hw

def adj4 (b0 b1 b2 b3 b4 b5 : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => b0 | 0, 2 | 2, 0 => b1 | 0, 3 | 3, 0 => b2
  | 1, 2 | 2, 1 => b3 | 1, 3 | 3, 1 => b4 | 2, 3 | 3, 2 => b5
  | _, _ => false

def walkP4 (a : Fin 4 → Fin 4 → Bool) : Fin 4 → Fin 4 :=
  let v0 := firstB fun i => degB a i == 1
  let v1 := firstB fun i => a v0 i
  let v2 := firstB fun i => (i != v0) && a v1 i
  let v3 := firstB fun i => (i != v1) && a v2 i
  ![v0, v1, v2, v3]

lemma adj4_ok : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let a := adj4 b0 b1 b2 b3 b4 b5
    (hasTwinB a || isIsoB a (adjPath 4) (walkP4 a)) = true := by decide

lemma n4_hasTwin_or_P4 (G : SimpleGraph (Fin 4)) :
    HasTwin G ∨ Nonempty (G ≃g pathGraph 4) := by
  let a := adj4 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  have hG : ∀ i j, G.Adj i j ↔ a i j = true := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [a, adj4] <;> exact G.adj_comm _ _
  have h := adj4_ok (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  rw [𝓠              ] at h
  rcases h with ht | hp
  · exact Or.inl (hasTwin_of_bool hG ht)
  · exact Or.inr (iso_of_bool hG (adjPath_iff 4) (walkP4 a) hp)

lemma H1_at_4 (G : SimpleGraph (Fin 4)) (hne : ¬ Nonempty (G ≃g pathGraph 4)) :
    q G + q Gᶜ ≤ 4 + 2 := by
  rcases n4_hasTwin_or_P4 G with ⟨u, v, ht⟩ | hP4
  · exact twin_induction G u v ht (H1_at_3 (delVert G v))
  · exact absurd hP4 hne

-- ---- Case n = 5 ----

lemma iso_T22_compl : Nonempty (T22 ≃g T22ᶜ) := by
  let e : Fin 5 ≃ Fin 5 :=
    { toFun := ![1, 4, 2, 0, 3]
      invFun := ![3, 0, 2, 4, 1]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  fin_cases a <;> fin_cases b <;>
    simp [T22, e, SimpleGraph.compl_adj, pathGraph_adj, SimpleGraph.edge_adj]

def twinExtAdj {n : ℕ} (adj0 : Fin n → Fin n → Bool) (t0 : Fin n) (isTrue : Bool)
    (i j : Fin (n + 1)) : Bool :=
  if hi : i.val < n then
    if hj : j.val < n then adj0 ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else if ⟨i.val, hi⟩ = t0 then isTrue else adj0 t0 ⟨i.val, hi⟩
  else
    if hj : j.val < n then
      if ⟨j.val, hj⟩ = t0 then isTrue else adj0 t0 ⟨j.val, hj⟩
    else false

def twinExtGraph {n : ℕ} (adj0 : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj0 i j = adj0 j i) (hirr : ∀ i, adj0 i i = false)
    (t0 : Fin n) (isTrue : Bool) : SimpleGraph (Fin (n + 1)) where
  Adj i j := twinExtAdj adj0 t0 isTrue i j = true
  symm := ⟨fun i j h => by
    unfold twinExtAdj at h ⊢
    split_ifs at h ⊢ with hi hj <;> first | exact h | (rw [hsym]; exact h)⟩
  loopless := ⟨fun i h => by
    unfold twinExtAdj at h; split_ifs at h with hi; rw [hirr] at h; exact 𝔾                  h⟩

lemma iso_twinExtGraph {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {G0 : SimpleGraph (Fin n)}
    (adj0 : Fin n → Fin n → Bool) (hsym : ∀ i j, adj0 i j = adj0 j i) (hirr : ∀ i, adj0 i i = false)
    (hadj : ∀ i j : Fin n, G0.Adj i j ↔ adj0 i j = true)
    (u v : Fin (n + 1)) (ht : IsTwin G u v) (e0 : delVert G v ≃g G0) :
    ∃ (t0 : Fin n) (isTrue : Bool), Nonempty (twinExtGraph adj0 hsym hirr t0 isTrue ≃g G) := by
  obtain ⟨u', heu'⟩ := exists_succAbove_eq u v (by rcases ht with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h)
  let φ : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h : i.val < n then v.succAbove (e0.symm ⟨i.val, h⟩) else v
  have hφ_inj : 𝒨                  φ := fun a b hab => by
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [φ, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (e0.symm.injective (Fin.succAbove_right_injective hab)))
    · simp only [φ, ha, hb, ↓reduceDIte] at hab; exact absurd hab (Fin.succAbove_ne v _)
    · simp only [φ, ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (Fin.succAbove_ne v _)
    · exact Fin.ext (by omega)
  have hlink : ∀ (i : Fin (n + 1)) (hi : i.val < n),
      G.Adj (v.succAbove (e0.symm ⟨i.val, hi⟩)) v ↔
      (if ⟨i.val, hi⟩ = e0 u' then decide (G.Adj u v) else adj0 (e0 u') ⟨i.val, hi⟩) = true := fun i hi => by
    split_ifs with hit
    · have hEq : e0.symm ⟨i.val, hi⟩ = u' := by rw [hit]; exact e0.symm_apply_apply u'
      rw [hEq, heu', decide_eq_true_eq]
    · have hne_u' : e0.symm ⟨i.val, hi⟩ ≠ u' := fun h => hit (by have := congrArg e0 h; simpa using this)
      have hne_u : v.succAbove (e0.symm ⟨i.val, hi⟩) ≠ u := by rw [← heu']; exact Fin.succAbove_right_injective.ne hne_u'
      have htw : G.Adj u (v.succAbove (e0.symm ⟨i.val, hi⟩)) ↔ G.Adj v (v.succAbove (e0.symm ⟨i.val, hi⟩)) := by
        rcases ht with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h _ hne_u (Fin.succAbove_ne v _)
      rw [G.adj_comm, ← htw, ← heu', ← hadj]
      change (delVert G v).Adj u' (e0.symm ⟨i.val, hi⟩) ↔ _
      rw [← e0.map_adj_iff, e0.apply_symm_apply]
  refine ⟨e0 u', decide (G.Adj u v), ⟨{ toEquiv := equivOfInj φ hφ_inj, map_rel_iff' := fun {a b} => ?_ }⟩⟩
  change G.Adj (φ a) (φ b) ↔ twinExtAdj adj0 (e0 u') (decide (G.Adj u v)) a b = true
  unfold twinExtAdj; simp only [φ]
  by_cases ha : a.val < n <;> by_cases hb : b.val < n <;> simp only [ha, hb, ↓reduceDIte]
  · change (delVert G v).Adj (e0.symm ⟨a.val, ha⟩) (e0.symm ⟨b.val, hb⟩) ↔ _
    rw [← hadj, ← e0.map_adj_iff, e0.apply_symm_apply, e0.apply_symm_apply]
  · exact hlink a ha
  · rw [G.adj_comm]; exact hlink b hb
  · simp

lemma twinExt_P4 (G : SimpleGraph (Fin 5)) (u v : Fin 5) (ht : IsTwin G u v)
    (eP4 : delVert G v ≃g pathGraph 4) : q G + q Gᶜ ≤ 5 + 2 := by
  obtain ⟨t0, isTrue, ⟨hiso⟩⟩ :=
    iso_twinExtGraph (adjPath 4) (adjPath_symm 4) (adjPath_irrefl 4) (adjPath_iff 4) u v ht eP4
  rw [← q_iso hiso, ← q_iso (Classical.choice (iso_compl hiso))]
  let K := twinExtGraph (adjPath 4) (adjPath_symm 4) (adjPath_irrefl 4) t0 isTrue
  have hK : ∀ i j, K.Adj i j ↔ twinExtAdj (adjPath 4) t0 isTrue i j = true := fun _ _ => Iff.rfl
  have hKc : ∀ i j, Kᶜ.Adj i j ↔ complBool (twinExtAdj (adjPath 4) t0 isTrue) i j = true := compl_iff_complBool hK
  change q K + q Kᶜ ≤ 5 + 2
  cases isTrue
  · fin_cases t0
    · have : q K ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matS221 matS221_isSymm ![1, 4, 3, 0, 2] ![3, 0, 4, 2, 1] (by decide) (by decide) (by decide))]
        exact q_graphS221_le_four
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 3, 4, 2] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![0, 1, 2, 4] (by decide) (by decide))
      have := q_le_of_cycle3 (hasCycle_of_bool hKc ![1, 3, 4] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 4] (by decide) (by decide))
      have := q_le_of_cycle3 (hasCycle_of_bool hKc ![0, 2, 4] (by decide) (by decide)); omega
    · have : q K ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matS221 matS221_isSymm ![0, 3, 4, 1, 2] ![0, 3, 4, 1, 2] (by decide) (by decide) (by decide))]
        exact q_graphS221_le_four
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 3, 1, 4] (by decide) (by decide)); omega
  · fin_cases t0
    · have := q_le_of_cycle3 (hasCycle_of_bool hK ![0, 1, 4] (by decide) (by decide))
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 2, 4, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![0, 1, 2, 4] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hKc matS221 matS221_isSymm ![3, 1, 0, 4, 2] ![2, 1, 4, 0, 3] (by decide) (by decide) (by decide))]
        exact q_graphS221_le_four
      omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 4] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hKc matS221 matS221_isSymm ![4, 0, 1, 3, 2] ![1, 2, 4, 3, 0] (by decide) (by decide) (by decide))]
        exact q_graphS221_le_four
      omega
    · have := q_le_of_cycle3 (hasCycle_of_bool hK ![2, 3, 4] (by decide) (by decide))
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 3, 1, 4] (by decide) (by decide)); omega

def adj5 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (i j : Fin 5) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => b0 | 0, 2 | 2, 0 => b1 | 0, 3 | 3, 0 => b2 | 0, 4 | 4, 0 => b3
  | 1, 2 | 2, 1 => b4 | 1, 3 | 3, 1 => b5 | 1, 4 | 4, 1 => b6
  | 2, 3 | 3, 2 => b7 | 2, 4 | 4, 2 => b8 | 3, 4 | 4, 3 => b9
  | _, _ => false

def walkP5 (a : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 :=
  let v0 := firstB fun i => degB a i == 1
  let v1 := firstB fun i => a v0 i
  let v2 := firstB fun i => (i != v0) && a v1 i
  let v3 := firstB fun i => (i != v1) && a v2 i
  let v4 := firstB fun i => (i != v2) && a v3 i
  ![v0, v1, v2, v3, v4]

def walkT22 (a : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 :=
  let v0 := firstB fun i => degB a i == 1
  let v1 := firstB fun i => a v0 i
  let v2 := firstB fun i => degB a i == 2
  let v3 := firstB fun i => (i != v1) && a v2 i
  let v4 := firstB fun i => (i != v0) && (degB a i == 1)
  ![v0, v1, v2, v3, v4]

def walkC5 (a : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 :=
  let v0 : Fin 5 := 0
  let v1 := firstB fun i => a v0 i
  let v2 := firstB fun i => (i != v0) && a v1 i
  let v3 := firstB fun i => (i != v1) && a v2 i
  let v4 := firstB fun i => (i != v2) && a v3 i
  ![v0, v1, v2, v3, v4]

def walkIsoC5c (a : Fin 5 → Fin 5 → Bool) : Fin 5 × (Fin 5 → Fin 5) :=
  let v0 := firstB fun i => degB a i == 0
  let u0 := firstB fun i => degB a i == 1
  let u1 := firstB fun i => a u0 i
  let u2 := firstB fun i => (i != u0) && a u1 i
  let u3 := firstB fun i => (i != u1) && a u2 i
  (v0, ![v0, u1, u3, u0, u2])

def adj5Check (a : Fin 5 → Fin 5 → Bool) : Bool :=
  let ac := complBool a
  let w1 := walkIsoC5c a
  let w2 := walkIsoC5c ac
  let c := walkC5 a
  hasTwinB a ||
  (isIsoVertB a w1.1 && isCycB ac w1.2) ||
  (isIsoVertB ac w2.1 && isCycB a w2.2) ||
  (isCycB a c && isCycB ac ![c 0, c 2, c 4, c 1, c 3]) ||
  isIsoB a (adjPath 5) (walkP5 a) ||
  isIsoB a (complBool (adjPath 5)) (walkP5 ac) ||
  isIsoB a adjT22 (walkT22 a)

lemma adj5_ok_ff : ∀ b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 false false b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide
lemma adj5_ok_ft : ∀ b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 false true b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide
lemma adj5_ok_tf : ∀ b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 true false b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide
lemma adj5_ok_tt : ∀ b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 true true b2 b3 b4 b5 b6 b7 b8 b9) = true := by decide

lemma adj5_ok : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    adj5Check (adj5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) = true := fun b0 b1 => by
  cases b0 <;> cases b1
  · exact adj5_ok_ff
  · exact adj5_ok_ft
  · exact adj5_ok_tf
  · exact adj5_ok_tt

lemma H1_at_5 (G : SimpleGraph (Fin 5))
    (hne5 : ¬ Nonempty (G ≃g pathGraph 5))
    (hne5c : ¬ Nonempty (G ≃g (pathGraph 5)ᶜ))
    (hneT : ¬ Nonempty (G ≃g T22)) :
    q G + q Gᶜ ≤ 5 + 2 := by
  let a := adj5 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
    (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
  have hG : ∀ i j, G.Adj i j ↔ a i j = true := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [a, adj5] <;> exact G.adj_comm _ _
  have hGc : ∀ i j, Gᶜ.Adj i j ↔ complBool a i j = true := compl_iff_complBool hG
  have h := adj5_ok (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
    (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
  change adj5Check a = true at h
  simp only [adj5Check, 𝓠              , 𝓗               ] at h
  rcases h with (((((ht | ⟨hi1, hc1⟩) | ⟨hi2, hc2⟩) | ⟨hc5, hc5c⟩) | h5) | h5c) | hT
  · obtain ⟨u, v, htw⟩ := hasTwin_of_bool hG ht
    by_cases hP4 : Nonempty (delVert G v ≃g pathGraph 4)
    · obtain ⟨eP4⟩ := hP4; exact twinExt_P4 G u v htw eP4
    · exact twin_induction G u v htw (H1_at_4 (delVert G v) hP4)
  · have hq4 : q G ≤ 4 := (q_le_of_isolated (by omega) G _ (isoVert_of_bool hG hi1)).trans (q_le_card _)
    have := q_le_of_cycle5 (hasCycle_of_isCycB hGc _ hc1); omega
  · have hq4 : q Gᶜ ≤ 4 := (q_le_of_isolated (by omega) Gᶜ _ (isoVert_of_bool hGc hi2)).trans (q_le_card _)
    have := q_le_of_cycle5 (hasCycle_of_isCycB hG _ hc2); omega
  · have := q_le_of_cycle5 (hasCycle_of_isCycB hG _ hc5)
    have := q_le_of_cycle5 (hasCycle_of_isCycB hGc _ hc5c); omega
  · exact absurd (iso_of_bool hG (adjPath_iff 5) _ h5) hne5
  · exact absurd (iso_of_bool hG (compl_iff_complBool (adjPath_iff 5)) _ h5c) hne5c
  · exact absurd (iso_of_bool hG adjT22_iff _ hT) hneT

/- ============================================================================
   SECTION 5B: Twin Extensions of P_5 and T_{2,2} at n = 6
   ============================================================================ -/

lemma twinExt_P5 (G : SimpleGraph (Fin 6)) (u v : Fin 6) (ht : IsTwin G u v)
    (eP5 : delVert G v ≃g pathGraph 5) : q G + q Gᶜ ≤ 6 + 2 := by
  obtain ⟨t0, isTrue, ⟨hiso⟩⟩ :=
    iso_twinExtGraph (adjPath 5) (adjPath_symm 5) (adjPath_irrefl 5) (adjPath_iff 5) u v ht eP5
  rw [← q_iso hiso, ← q_iso (Classical.choice (iso_compl hiso))]
  let K := twinExtGraph (adjPath 5) (adjPath_symm 5) (adjPath_irrefl 5) t0 isTrue
  have hK : ∀ i j, K.Adj i j ↔ twinExtAdj (adjPath 5) t0 isTrue i j = true := fun _ _ => Iff.rfl
  have hKc : ∀ i j, Kᶜ.Adj i j ↔ complBool (twinExtAdj (adjPath 5) t0 isTrue) i j = true := compl_iff_complBool hK
  change q K + q Kᶜ ≤ 6 + 2
  cases isTrue
  · fin_cases t0
    · have : q K ≤ 5 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matS321 matS321_isSymm ![1, 5, 4, 3, 0, 2] ![4, 0, 5, 3, 2, 1] (by decide) (by decide) (by decide))]
        exact q_graphS321_le_five
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 4, 1, 3, 5] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![0, 1, 2, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 4, 1, 5, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 5, 4, 1, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![2, 3, 4, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 4, 1, 5, 3] (by decide) (by decide)); omega
    · have : q K ≤ 5 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matS321 matS321_isSymm ![0, 3, 4, 5, 1, 2] ![0, 4, 5, 1, 2, 3] (by decide) (by decide) (by decide))]
        exact q_graphS321_le_five
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 4, 5, 1, 3] (by decide) (by decide)); omega
  · fin_cases t0
    · have := q_le_of_cycle3 (hasCycle_of_bool hK ![0, 1, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 2, 5, 3, 1, 4] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![0, 1, 2, 5] (by decide) (by decide))
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 5] (by decide) (by decide))
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![2, 3, 4, 5] (by decide) (by decide))
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle3 (hasCycle_of_bool hK ![3, 4, 5] (by decide) (by decide))
      have := q_le_of_cycle6 (hasCycle_of_bool hKc ![0, 3, 1, 5, 2, 4] (by decide) (by decide)); omega

lemma twinExt_T22 (G : SimpleGraph (Fin 6)) (u v : Fin 6) (ht : IsTwin G u v)
    (eT : delVert G v ≃g T22) : q G + q Gᶜ ≤ 6 + 2 := by
  obtain ⟨t0, isTrue, ⟨hiso⟩⟩ := iso_twinExtGraph adjT22 adjT22_symm adjT22_irrefl adjT22_iff u v ht eT
  rw [← q_iso hiso, ← q_iso (Classical.choice (iso_compl hiso))]
  let K := twinExtGraph adjT22 adjT22_symm adjT22_irrefl t0 isTrue
  have hK : ∀ i j, K.Adj i j ↔ twinExtAdj adjT22 t0 isTrue i j = true := fun _ _ => Iff.rfl
  have hKc : ∀ i j, Kᶜ.Adj i j ↔ complBool (twinExtAdj adjT22 t0 isTrue) i j = true := compl_iff_complBool hK
  change q K + q Kᶜ ≤ 6 + 2
  have hdelT : delVert K 5 ≃g T22 :=
    { toEquiv := Equiv.refl (Fin 5)
      map_rel_iff' := fun {a b} => by
        change T22.Adj a b ↔ K.Adj ((5 : Fin 6).succAbove a) ((5 : Fin 6).succAbove b)
        rw [show (5 : Fin 6) = Fin.last 5 from rfl, Fin.succAbove_last, adjT22_iff]
        simp [K, twinExtGraph, twinExtAdj] }
  have hq_del : q (delVert K 5) ≤ 4 := by rw [q_iso hdelT]; exact q_T22_le_four
  have hq_del_ge2 : 2 ≤ q (delVert K 5) :=
    two_le_q_of_adj ((hdelT.symm.map_adj_iff (v := 0) (w := 1)).mpr (by simp [T22, pathGraph_adj]))
  have hdelTc : (delVert K 5)ᶜ ≃g T22 :=
    (Classical.choice (iso_compl hdelT)).trans (Classical.choice iso_T22_compl).symm
  have hq_delc : q (delVert Kᶜ 5) ≤ 4 := by rw [← delVert_compl, q_iso hdelTc]; exact q_T22_le_four
  have hq_delc_ge2 : 2 ≤ q (delVert Kᶜ 5) := by
    rw [← delVert_compl]
    exact two_le_q_of_adj ((hdelTc.symm.map_adj_iff (v := 0) (w := 1)).mpr (by simp [T22, pathGraph_adj]))
  cases isTrue
  · fin_cases t0
    · have : q K ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matDupT22 matDupT22_isSymm ![1, 5, 3, 4, 0, 2] ![4, 0, 5, 2, 3, 1] (by decide) (by decide) (by decide))]
        exact q_graphDupT22_le_four
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 5, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle5 (hasCycle_of_bool hK ![0, 1, 2, 3, 5] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := (q_le_of_true_twin Kᶜ 1 5 (isTrueTwin_of_bool hKc 1 5 (by decide) (by decide) (by decide)) hq_delc_ge2).trans hq_delc; omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 5] (by decide) (by decide))
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 2, 4, 5] (by decide) (by decide)); omega
    · have := q_le_of_cycle5 (hasCycle_of_bool hK ![1, 2, 3, 4, 5] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := (q_le_of_true_twin Kᶜ 3 5 (isTrueTwin_of_bool hKc 3 5 (by decide) (by decide) (by decide)) hq_delc_ge2).trans hq_delc; omega
    · have : q K ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hK matDupT22 matDupT22_isSymm ![0, 4, 3, 5, 1, 2] ![0, 4, 5, 2, 1, 3] (by decide) (by decide) (by decide))]
        exact q_graphDupT22_le_four
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 5] (by decide) (by decide)); omega
  · fin_cases t0
    · have : q K ≤ 4 := (q_le_of_true_twin K 0 5 (isTrueTwin_of_bool hK 0 5 (by decide) (by decide) (by decide)) hq_del_ge2).trans hq_del
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 5, 3] (by decide) (by decide)); omega
    · have := q_le_of_cycle5 (hasCycle_of_bool hK ![0, 1, 2, 3, 5] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hKc matDupT22 matDupT22_isSymm ![4, 1, 3, 0, 5, 2] ![3, 1, 5, 2, 0, 4] (by decide) (by decide) (by decide))]
        exact q_graphDupT22_le_four
      omega
    · have := q_le_of_cycle4 (hasCycle_of_bool hK ![1, 2, 3, 5] (by decide) (by decide))
      have := q_le_of_cycle4 (hasCycle_of_bool hKc ![0, 2, 4, 5] (by decide) (by decide)); omega
    · have := q_le_of_cycle5 (hasCycle_of_bool hK ![1, 2, 3, 4, 5] (by decide) (by decide))
      have : q Kᶜ ≤ 4 := by
        rw [q_iso (iso_graphOfMat_of_bool hKc matDupT22 matDupT22_isSymm ![5, 0, 3, 1, 4, 2] ![1, 3, 5, 2, 4, 0] (by decide) (by decide) (by decide))]
        exact q_graphDupT22_le_four
      omega
    · have : q K ≤ 4 := (q_le_of_true_twin K 4 5 (isTrueTwin_of_bool hK 4 5 (by decide) (by decide) (by decide)) hq_del_ge2).trans hq_del
      have := q_le_of_cycle5 (hasCycle_of_bool hKc ![0, 2, 4, 1, 5] (by decide) (by decide)); omega

/- ============================================================================
   SECTION 5C: Unified min-degree >= 2 Cycle Theorem and Dense-Cycle Lemmas
   ============================================================================ -/

def NoEdgesBetween {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

lemma noEdgesBetween_symm {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (h : NoEdgesBetween G A B) : NoEdgesBetween G B A :=
  fun b hb a ha hadj => h a ha b hb hadj.symm

lemma no_sep0_small {n : ℕ} (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (A B : Finset (Fin n)) (hA_le : A.card ≤ 3)
    (hA_ne : A.Nonempty) (_hdisj : Disjoint A B) (hunion : A ∪ B = 𝒥          )
    (hno : NoEdgesBetween G A B) : False := by
  have hnb_sub : ∀ a ∈ A, nbhd G a ⊆ A.erase a := by
    intro a ha w hw
    rw [mem_nbhd] at hw
    rw [𝒠               ]
    refine ⟨(G.ne_of_adj hw).symm, ?_⟩
    have hmem : w ∈ A ∪ B := by rw [hunion]; exact 𝒞               w
    rcases 𝒺.mp                hmem with hwA | hwB
    · exact hwA
    · exact absurd hw (hno a ha w hwB)
  have hcard3 : A.card = 3 := by
    obtain ⟨a0, ha0⟩ := hA_ne
    have h1 := 𝒧                   (hnb_sub a0 ha0)
    rw [𝒭                        ha0] at h1
    change deg G a0 ≤ A.card - 1 at h1
    have h2 := hdeg a0
    omega
  obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := 𝓯.mp                    hcard3
  have haA : a ∈ A := by rw [hAeq]; simp
  have hbA : b ∈ A := by rw [hAeq]; simp
  have hnb_a : nbhd G a = {b, c} := by
    refine 𝒯                              ?_ ?_
    · intro w hw
      have := hnb_sub a haA hw
      rw [hAeq] at this
      simp only [𝒠               , 𝒝                , 𝒜                   ] at this ⊢
      tauto
    · rw [𝒳                hbc]; exact hdeg a
  have hnb_b : nbhd G b = {a, c} := by
    refine 𝒯                              ?_ ?_
    · intro w hw
      have := hnb_sub b hbA hw
      rw [hAeq] at this
      simp only [𝒠               , 𝒝                , 𝒜                   ] at this ⊢
      tauto
    · rw [𝒳                hac]; exact hdeg b
  have eab : G.Adj a b := mem_nbhd.mp (by rw [hnb_a]; simp)
  have eac : G.Adj a c := mem_nbhd.mp (by rw [hnb_a]; simp)
  have ebc : G.Adj b c := mem_nbhd.mp (by rw [hnb_b]; simp)
  refine htw ⟨a, b, Or.inl ⟨hab, eab, fun w hwa hwb => ?_⟩⟩
  by_cases hwc : w = c
  · rw [hwc]; exact ⟨fun _ => ebc, fun _ => eac⟩
  · constructor
    · intro h; have hm : w ∈ nbhd G a := mem_nbhd.mpr h; rw [hnb_a] at hm; simp [hwb, hwc] at hm
    · intro h; have hm : w ∈ nbhd G b := mem_nbhd.mpr h; rw [hnb_b] at hm; simp [hwa, hwc] at hm

lemma no_sep0_of_twinFree_minDeg2 {n : ℕ} (hn : n ≤ 7) (G : SimpleGraph (Fin n))
    (htw : ¬ HasTwin G) (hdeg : ∀ v, 2 ≤ deg G v)
    (A B : Finset (Fin n)) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hdisj : Disjoint A B) (hunion : A ∪ B = 𝒥          )
    (hno : NoEdgesBetween G A B) : False := by
  have hsum : A.card + B.card = n := by
    have := 𝒱                             hdisj
    rw [hunion, 𝒿               , 𝒹               ] at this
    exact this.symm
  by_cases hle : A.card ≤ 3
  · exact no_sep0_small G htw hdeg A B hle hA_ne hdisj hunion hno
  · exact no_sep0_small G htw hdeg B A (by omega) hB_ne hdisj.symm
      (by rw [𝔷                ]; exact hunion) (noEdgesBetween_symm hno)

lemma no_sep1_small {n : ℕ} (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (v : Fin n) (A B : Finset (Fin n)) (hA_le : A.card ≤ 3)
    (hA_ne : A.Nonempty) (_hdisj : Disjoint A B) (hunion : A ∪ B = 𝒥.erase           v)
    (hno : NoEdgesBetween G A B) : False := by
  have hv_notA : v ∉ A := fun hv => by
    have : v ∈ 𝒥.erase           v := by rw [← hunion]; exact 𝔯                     B hv
    simp at this
  have hnb_sub : ∀ a ∈ A, nbhd G a ⊆ insert v (A.erase a) := by
    intro a ha w hw
    rw [mem_nbhd] at hw
    rw [𝒝                , 𝒠               ]
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      refine ⟨(G.ne_of_adj hw).symm, ?_⟩
      have hmem : w ∈ A ∪ B := by rw [hunion]; exact 𝒠.mpr                ⟨hwv, 𝒞               w⟩
      rcases 𝒺.mp                hmem with hwA | hwB
      · exact hwA
      · exact absurd hw (hno a ha w hwB)
  have hcard_ge2 : 2 ≤ A.card := by
    obtain ⟨a0, ha0⟩ := hA_ne
    have h1 := 𝒧                   (hnb_sub a0 ha0)
    have hv_notE : v ∉ A.erase a0 := fun h => hv_notA (𝔎                       h)
    rw [𝓚                            hv_notE, 𝒭                        ha0] at h1
    have hpos : 1 ≤ A.card := 𝓈.mpr               ⟨a0, ha0⟩
    change deg G a0 ≤ A.card - 1 + 1 at h1
    have h2 := hdeg a0
    omega
  have hcard_cases : A.card = 2 ∨ A.card = 3 := by omega
  rcases hcard_cases with hcard2 | hcard3
  · obtain ⟨a, b, hab, hAeq⟩ := 𝓂.mp                  hcard2
    have haA : a ∈ A := by rw [hAeq]; simp
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hva : v ≠ a := fun h => hv_notA (h ▸ haA)
    have hvb : v ≠ b := fun h => hv_notA (h ▸ hbA)
    have hnb_a : nbhd G a = {v, b} := by
      refine 𝒯                              ?_ ?_
      · intro w hw
        have := hnb_sub a haA hw
        rw [hAeq] at this
        simp only [𝒝                , 𝒠               , 𝒜                   ] at this ⊢
        tauto
      · rw [𝒳                hvb]; exact hdeg a
    have hnb_b : nbhd G b = {v, a} := by
      refine 𝒯                              ?_ ?_
      · intro w hw
        have := hnb_sub b hbA hw
        rw [hAeq] at this
        simp only [𝒝                , 𝒠               , 𝒜                   ] at this ⊢
        tauto
      · rw [𝒳                hva]; exact hdeg b
    have eab : G.Adj a b := mem_nbhd.mp (by rw [hnb_a]; simp)
    have eav : G.Adj a v := mem_nbhd.mp (by rw [hnb_a]; simp)
    have ebv : G.Adj b v := mem_nbhd.mp (by rw [hnb_b]; simp)
    refine htw ⟨a, b, Or.inl ⟨hab, eab, fun w hwa hwb => ?_⟩⟩
    by_cases hwv : w = v
    · rw [hwv]; exact ⟨fun _ => ebv, fun _ => eav⟩
    · constructor
      · intro h; have hm : w ∈ nbhd G a := mem_nbhd.mpr h; rw [hnb_a] at hm; simp [hwv, hwb] at hm
      · intro h; have hm : w ∈ nbhd G b := mem_nbhd.mpr h; rw [hnb_b] at hm; simp [hwv, hwa] at hm
  · obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := 𝓯.mp                    hcard3
    have haA : a ∈ A := by rw [hAeq]; simp
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hcA : c ∈ A := by rw [hAeq]; simp
    have hva : v ≠ a := fun h => hv_notA (h ▸ haA)
    have hvb : v ≠ b := fun h => hv_notA (h ▸ hbA)
    have hvc : v ≠ c := fun h => hv_notA (h ▸ hcA)
    have hfalse_of_nadj : ∀ x y z : Fin n, A = {x, y, z} → x ≠ y → v ≠ z → ¬ G.Adj x y → False := by
      intro x y z hAx hxy hvz hnxy
      have hxA : x ∈ A := by rw [hAx]; simp
      have hyA : y ∈ A := by rw [hAx]; simp
      have hnb_x : nbhd G x = {v, z} := by
        refine 𝒯                              ?_ ?_
        · intro w hw
          have hm := hnb_sub x hxA hw
          rw [hAx] at hm
          simp only [𝒝                , 𝒠               , 𝒜                   ] at hm ⊢
          rcases hm with rfl | ⟨_, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd (mem_nbhd.mp hw) (G.irrefl)
          · exact absurd (mem_nbhd.mp hw) hnxy
          · exact Or.inr rfl
        · rw [𝒳                hvz]; exact hdeg x
      have hnb_y : nbhd G y = {v, z} := by
        refine 𝒯                              ?_ ?_
        · intro w hw
          have hm := hnb_sub y hyA hw
          rw [hAx] at hm
          simp only [𝒝                , 𝒠               , 𝒜                   ] at hm ⊢
          rcases hm with rfl | ⟨_, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd (mem_nbhd.mp hw).symm hnxy
          · exact absurd (mem_nbhd.mp hw) (G.irrefl)
          · exact Or.inr rfl
        · rw [𝒳                hvz]; exact hdeg y
      refine htw ⟨x, y, Or.inr ⟨hxy, hnxy, fun w _ _ => ?_⟩⟩
      rw [← mem_nbhd, ← mem_nbhd, hnb_x, hnb_y]
    by_cases eab : G.Adj a b
    · by_cases ebc : G.Adj b c
      · by_cases eac : G.Adj a c
        · have htrue_pair : ∀ x y z : Fin n, A = {x, y, z} → x ≠ y →
              G.Adj x y → G.Adj x z → G.Adj y z → (G.Adj x v ↔ G.Adj y v) → False := by
            intro x y z hAx hxy exy exz eyz hxv
            have hxA : x ∈ A := by rw [hAx]; simp
            have hyA : y ∈ A := by rw [hAx]; simp
            refine htw ⟨x, y, Or.inl ⟨hxy, exy, fun w hwx hwy => ?_⟩⟩
            by_cases hwv : w = v
            · rw [hwv]; exact hxv
            · by_cases hwz : w = z
              · rw [hwz]; exact ⟨fun _ => eyz, fun _ => exz⟩
              · have hw_notA : w ∉ A := by rw [hAx]; simp [hwx, hwy, hwz]
                have hwB : w ∈ B := by
                  have hmem : w ∈ A ∪ B := by
                    rw [hunion]; exact 𝒠.mpr                ⟨hwv, 𝒞               w⟩
                  exact (𝒺.mp                hmem).resolve_left hw_notA
                exact ⟨fun h => absurd h (hno x hxA w hwB), fun h => absurd h (hno y hyA w hwB)⟩
          by_cases hav : G.Adj a v <;> by_cases hbv : G.Adj b v <;> by_cases hcv : G.Adj c v
          · exact htrue_pair a b c hAeq hab eab eac ebc (by simp [hav, hbv])
          · exact htrue_pair a b c hAeq hab eab eac ebc (by simp [hav, hbv])
          · exact htrue_pair a c b (by rw [hAeq]; ext w; simp; tauto) hac eac eab ebc.symm (by simp [hav, hcv])
          · exact htrue_pair b c a (by rw [hAeq]; ext w; simp; tauto) hbc ebc eab.symm eac.symm (by simp [hbv, hcv])
          · exact htrue_pair b c a (by rw [hAeq]; ext w; simp; tauto) hbc ebc eab.symm eac.symm (by simp [hbv, hcv])
          · exact htrue_pair a c b (by rw [hAeq]; ext w; simp; tauto) hac eac eab ebc.symm (by simp [hav, hcv])
          · exact htrue_pair a b c hAeq hab eab eac ebc (by simp [hav, hbv])
          · exact htrue_pair a b c hAeq hab eab eac ebc (by simp [hav, hbv])
        · exact hfalse_of_nadj a c b (by rw [hAeq]; ext w; simp; tauto) hac hvb eac
      · exact hfalse_of_nadj b c a (by rw [hAeq]; ext w; simp; tauto) hbc hva ebc
    · exact hfalse_of_nadj a b c hAeq hab hvc eab

lemma no_sep1_of_twinFree_minDeg2 {n : ℕ} (hn : n ≤ 7) (G : SimpleGraph (Fin n))
    (htw : ¬ HasTwin G) (hdeg : ∀ v, 2 ≤ deg G v) (v : Fin n)
    (A B : Finset (Fin n)) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hdisj : Disjoint A B) (hunion : A ∪ B = 𝒥.erase           v)
    (hno : NoEdgesBetween G A B) : False := by
  have hsum : A.card + B.card = n - 1 := by
    have := 𝒱                             hdisj
    rw [hunion, 𝒭                        (𝒞               v), 𝒿               , 𝒹               ] at this
    exact this.symm
  by_cases hle : A.card ≤ 3
  · exact no_sep1_small G htw hdeg v A B hle hA_ne hdisj hunion hno
  · exact no_sep1_small G htw hdeg v B A (by omega) hB_ne hdisj.symm
      (by rw [𝔷                ]; exact hunion) (noEdgesBetween_symm hno)

-- ---- Simple paths via AdjChain ----

def AdjChain {n : ℕ} (G : SimpleGraph (Fin n)) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => G.Adj a b ∧ AdjChain G (b :: t)

lemma adjChain_concat {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (a b : Fin n), AdjChain G L → L.getLast? = some a → G.Adj a b →
      AdjChain G (L ++ [b])
  | [], _, _, _, hlast, _ => by simp at hlast
  | [x], a, b, _, hlast, hab => by
    simp only [𝔮                      , 𝓘                ] at hlast
    subst hlast; exact ⟨hab, trivial⟩
  | x :: y :: t, a, b, ⟨hxy, hch⟩, hlast, hab => by
    have hlast' : (y :: t).getLast? = some a := by simpa using hlast
    exact ⟨hxy, adjChain_concat (y :: t) a b hch hlast' hab⟩

lemma adjChain_mem_prefix {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (u y : Fin n),
      L.Nodup → L.head? = some u → AdjChain G L → y ∈ L →
      ∃ P : List (Fin n), P.Nodup ∧ P.head? = some u ∧ P.getLast? = some y ∧
        (∀ z ∈ P, z ∈ L) ∧ AdjChain G P
  | [], _, _, _, hhead, _, _ => by simp at hhead
  | [a], u, y, _, hhead, _, hy => by
    simp only [𝓳              , 𝓘                ] at hhead
    simp only [𝓪                 ] at hy
    rw [← hhead, hy]
    exact ⟨[a], by simp, rfl, rfl, fun z hz => hz, trivial⟩
  | a :: b :: t, u, y, hnd, hhead, ⟨hab, hch⟩, hy => by
    simp only [𝓳              , 𝓘                ] at hhead
    rw [← hhead]
    rcases 𝓐.mp             hy with hya | hy'
    · rw [hya]; exact ⟨[a], by simp, rfl, rfl, fun z hz => by simp at hz; simp [hz], trivial⟩
    · rw [𝒪              ] at hnd
      obtain ⟨P', hPnd, hPhead, hPlast, hPsub, hPch⟩ :=
        adjChain_mem_prefix (b :: t) b y hnd.2 rfl hch hy'
      have ha_notP : a ∉ P' := fun h => hnd.1 (hPsub a h)
      cases P' with
      | nil => simp at hPhead
      | cons c P'' =>
        simp only [𝓳              , 𝓘                ] at hPhead
        rw [hPhead] at hPnd hPlast hPsub hPch ha_notP
        refine ⟨a :: b :: P'', 𝒪.mpr               ⟨ha_notP, hPnd⟩, rfl, by simpa using hPlast, ?_,
          ⟨hab, hPch⟩⟩
        intro z hz
        rcases 𝓐.mp             hz with rfl | hz'
        · exact 𝖋                 
        · exact 𝓰                    a (hPsub z hz')

lemma exists_simple_path_in {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u w : Fin n) (hu : u ∈ S) (hw : w ∈ S)
    (hconn : ∀ A B : Finset (Fin n), Disjoint A B → A ∪ B = S → u ∈ A → w ∈ B →
      ¬ NoEdgesBetween G A B) :
    ∃ L : List (Fin n), L.Nodup ∧ L.head? = some u ∧ L.getLast? = some w ∧
      (∀ x ∈ L, x ∈ S) ∧ AdjChain G L := by
  let Reach (x : Fin n) : Prop :=
    ∃ L : List (Fin n), L.Nodup ∧ L.head? = some u ∧ L.getLast? = some x ∧
      (∀ z ∈ L, z ∈ S) ∧ AdjChain G L
  let A : Finset (Fin n) := S.filter Reach
  let B : Finset (Fin n) := S \ A
  have huA : u ∈ A := by
    rw [𝒢                ]
    exact ⟨hu, [u], by simp, rfl, rfl, fun z hz => by simp at hz; exact hz ▸ hu, trivial⟩
  by_cases hwA : w ∈ A
  · rw [𝒢                ] at hwA; exact hwA.2
  · exfalso
    have hwB : w ∈ B := 𝒡.mpr                ⟨hw, hwA⟩
    have hdisj : Disjoint A B := 𝕿                    
    have hunion : A ∪ B = S := 𝕭                            (𝔔                    _ _)
    have hnotno := hconn A B hdisj hunion huA hwB
    unfold NoEdgesBetween at hnotno
    push Not at hnotno
    obtain ⟨a, haA, b, hbB, hab⟩ := hnotno
    rw [𝒢                ] at haA
    rw [𝒡               ] at hbB
    obtain ⟨L, hLnd, hLhead, hLlast, hLsub, hLch⟩ := haA.2
    have hb_notL : b ∉ L := fun hbL => by
      obtain ⟨P, hPnd, hPhead, hPlast, hPsub, hPch⟩ :=
        adjChain_mem_prefix L u b hLnd hLhead hLch hbL
      exact hbB.2 (𝒢.mpr                 ⟨hbB.1, P, hPnd, hPhead, hPlast,
        fun z hz => hLsub z (hPsub z hz), hPch⟩)
    have hLne : L ≠ [] := fun h => by simp [h] at hLhead
    have hnd' : (L ++ [b]).Nodup := by
      rw [𝔟                ]
      refine ⟨hLnd, by simp, fun x hx y hy hxy => ?_⟩
      simp only [𝓪                 ] at hy
      subst hy; subst hxy; exact hb_notL hx
    have hhead' : (L ++ [b]).head? = some u := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons c t => simpa using hLhead
    have hlast' : (L ++ [b]).getLast? = some b := by simp
    have hsub' : ∀ z ∈ L ++ [b], z ∈ S := fun z hz => by
      simp only [𝖌              , 𝓪                 ] at hz
      rcases hz with hz | rfl
      · exact hLsub z hz
      · exact hbB.1
    have hch' : AdjChain G (L ++ [b]) := adjChain_concat L a b hLch hLlast hab
    exact hbB.2 (𝒢.mpr                 ⟨hbB.1, L ++ [b], hnd', hhead', hlast', hsub', hch'⟩)

lemma internal_deg_ge2_of_path {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (x : Fin n),
      L.Nodup → AdjChain G L → x ∈ L → L.head? ≠ some x → L.getLast? ≠ some x →
      ∃ a b : Fin n, a ≠ b ∧ a ∈ L ∧ b ∈ L ∧ G.Adj x a ∧ G.Adj x b
  | [], _, _, _, hx, _, _ => by simp at hx
  | [a], x, _, _, hx, hhead, _ => by
    simp only [𝓪                 ] at hx
    subst hx; exact absurd rfl hhead
  | a :: b :: t, x, hnd, ⟨hab, hch⟩, hx, hhead, hlast => by
    have hxa : x ≠ a := fun h => hhead (by simp [h])
    rcases 𝓐.mp             hx with rfl | hx'
    · exact absurd rfl hxa
    · by_cases hxb : x = b
      · subst hxb
        cases t with
        | nil => exact absurd rfl hlast
        | cons c t' =>
          rw [𝒪              ] at hnd
          have hac : a ≠ c := fun h => hnd.1 (by simp [h])
          exact ⟨a, c, hac, by simp, by simp, hab.symm, hch.1⟩
      · rw [𝒪              ] at hnd
        have hhead' : (b :: t).head? ≠ some x := fun h => by
          have : b = x := by simpa using h
          exact hxb this.symm
        have hlast' : (b :: t).getLast? ≠ some x := by simpa using hlast
        obtain ⟨p, q, hpq, hp, hq, hxp, hxq⟩ :=
          internal_deg_ge2_of_path (b :: t) x hnd.2 hch hx' hhead' hlast'
        exact ⟨p, q, hpq, by simp [hp], by simp [hq], hxp, hxq⟩

lemma adjChain_getElem {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)), AdjChain G L →
      ∀ (i : ℕ) (h : i + 1 < L.length), G.Adj L[i] L[i + 1]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: t, ⟨hab, hch⟩, 0, _ => hab
  | a :: b :: t, ⟨_, hch⟩, i + 1, h => adjChain_getElem (b :: t) hch i (by simpa using h)

lemma adjChain_take {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (m : ℕ), AdjChain G L → AdjChain G (L.take m)
  | [], _, _ => by simp [AdjChain]
  | [a], m, _ => by cases m <;> simp [AdjChain]
  | a :: b :: t, 0, _ => by simp [AdjChain]
  | a :: b :: t, 1, _ => by simp [AdjChain]
  | a :: b :: t, m + 2, ⟨hab, hch⟩ => ⟨hab, adjChain_take (b :: t) (m + 1) hch⟩

lemma getElem_zero_of_head? {α : Type*} :
    ∀ (L : List α) (u : α) (h : 0 < L.length), L.head? = some u → L[0] = u
  | [], _, h, _ => by simp at h
  | a :: _, _, _, hu => by simpa using hu

lemma getElem_last_of_getLast? {α : Type*} :
    ∀ (L : List α) (w : α) (h : 0 < L.length), L.getLast? = some w → L[L.length - 1] = w
  | [], _, h, _ => by simp at h
  | [a], _, _, hw => by simpa using hw
  | _ :: b :: t, w, _, hw => by
    have h' : (b :: t).getLast? = some w := by simpa using hw
    simpa using getElem_last_of_getLast? (b :: t) w (by simp) h'

lemma hasCycle_of_simple_path {n k : ℕ} [NeZero k] {G : SimpleGraph (Fin n)}
    (L : List (Fin n)) (hlen : L.length = k) (hk : 3 ≤ k)
    (hnodup : L.Nodup) (hch : AdjChain G L)
    (u w : Fin n) (hu : L.head? = some u) (hw : L.getLast? = some w)
    (hback : G.Adj w u) : HasCycle G k := by
  let f : Fin k → Fin n := fun i => L[i.val]'(by omega)
  have hf : 𝒨                  f := by
    intro i j hij
    have := (𝔂                          hnodup).mp hij
    exact Fin.ext this
  refine ⟨⟨f, hf⟩, fun i => ?_⟩
  dsimp only [Function.Embedding.coeFn_mk, f]
  have h1val : (1 : Fin k).val = 1 := by
    rw [Fin.val_one']
    exact 𝕈                (by omega)
  by_cases hi : i.val + 1 < k
  · have hsucc : (i + 1 : Fin k).val = i.val + 1 := by
      rw [Fin.val_add, h1val]; exact 𝕈                hi
    simp only [hsucc]
    exact adjChain_getElem L hch i.val (by omega)
  · have hlast_i : i.val = k - 1 := by omega
    have hsucc : (i + 1 : Fin k).val = 0 := by
      rw [Fin.val_add, h1val, hlast_i, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hlast_i, hsucc]
    have h0 : L[0]'(by omega) = u := getElem_zero_of_head? L u (by omega) hu
    have hl : L[k - 1]'(by omega) = w := by
      have := getElem_last_of_getLast? L w (by omega) hw
      simpa [hlen] using this
    rw [h0, hl]
    exact hback

lemma hasCycle_ge4_of_list {n : ℕ} (hn7 : n ≤ 7) {G : SimpleGraph (Fin n)}
    (L : List (Fin n)) (hlen4 : 4 ≤ L.length)
    (hnodup : L.Nodup) (hch : AdjChain G L)
    (u w : Fin n) (hu : L.head? = some u) (hw : L.getLast? = some w)
    (hback : G.Adj w u) :
    HasCycle G 4 ∨ HasCycle G 5 ∨ HasCycle G 6 ∨ HasCycle G 7 := by
  have hle : L.length ≤ 7 := by
    have h1 : L.length = L.toFinset.card := (𝓁                           hnodup).symm
    have h2 : L.toFinset.card ≤ n := (𝓡                   _).trans (by simp)
    omega
  have hcases : L.length = 4 ∨ L.length = 5 ∨ L.length = 6 ∨ L.length = 7 := by omega
  rcases hcases with h | h | h | h
  · exact Or.inl (hasCycle_of_simple_path L h (by omega) hnodup hch u w hu hw hback)
  · exact Or.inr (Or.inl (hasCycle_of_simple_path L h (by omega) hnodup hch u w hu hw hback))
  · exact Or.inr (Or.inr (Or.inl (hasCycle_of_simple_path L h (by omega) hnodup hch u w hu hw hback)))
  · exact Or.inr (Or.inr (Or.inr (hasCycle_of_simple_path L h (by omega) hnodup hch u w hu hw hback)))

lemma exists_cycle_ge4_of_twinFree_minDeg2 {n : ℕ} (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G) (hdeg : ∀ v, 2 ≤ deg G v) :
    HasCycle G 4 ∨ HasCycle G 5 ∨ HasCycle G 6 ∨ HasCycle G 7 := by
  let IsSP (L : List (Fin n)) : Prop := L ≠ [] ∧ L.Nodup ∧ AdjChain G L
  let Slen : Finset ℕ := (𝕉            (n + 1)).filter fun k => ∃ L, L.length = k ∧ IsSP L
  have h3_mem : 3 ∈ Slen := by
    rw [𝒢                , 𝔌               ]
    refine ⟨by omega, ?_⟩
    let v0 : Fin n := ⟨0, by omega⟩
    have hv0_pos : 0 < (nbhd G v0).card := by have := hdeg v0; change 2 ≤ (nbhd G v0).card at this; omega
    obtain ⟨v1, hv1⟩ := 𝓈.mp               hv0_pos
    rw [mem_nbhd] at hv1
    have h01 : v0 ≠ v1 := G.ne_of_adj hv1
    have hsub : (nbhd G v1 \ {v0}).Nonempty := by
      rw [𝒸                           ]; intro hemp
      have hle := 𝒧                   (𝒴.mp                                hemp)
      simp only [𝓒                    ] at hle; change deg G v1 ≤ 1 at hle; have := hdeg v1; omega
    obtain ⟨v2, hv2⟩ := hsub
    simp only [𝒡               , mem_nbhd, 𝒜                   ] at hv2
    have h12 : v1 ≠ v2 := G.ne_of_adj hv2.1
    have h02 : v0 ≠ v2 := Ne.symm hv2.2
    refine ⟨[v0, v1, v2], rfl, by simp, ?_, hv1, hv2.1, trivial⟩
    simp [h01, h02, h12]
  have hS_ne : Slen.Nonempty := ⟨3, h3_mem⟩
  let m := Slen.max' hS_ne
  have hm_mem : m ∈ Slen := 𝕃               Slen hS_ne
  have hm_ge3 : 3 ≤ m := 𝔥              Slen 3 h3_mem
  have hm_max : ∀ L : List (Fin n), IsSP L → L.length ≤ m := by
    intro L hL
    have hlen_le : L.length ≤ n := by
      rw [← 𝓁                           hL.2.1]
      exact (𝓡                   _).trans (by simp)
    exact 𝔥              Slen L.length
      (𝒢.mpr                 ⟨𝔌.mpr                (by omega), L, rfl, hL⟩)
  rw [𝒢                ] at hm_mem
  obtain ⟨L, hLlen, hLne, hLnd, hLch⟩ := hm_mem.2
  match hL : L with
  | [] => exact absurd rfl hLne
  | [_] => simp at hLlen; omega
  | [_, _] => simp at hLlen; omega
  | v0 :: v1 :: v2 :: rest =>
    subst hL
    have hv0_inL : ∀ z, G.Adj v0 z → z ∈ v0 :: v1 :: v2 :: rest := by
      intro z hz
      by_contra hnot
      have hsp : IsSP (z :: v0 :: v1 :: v2 :: rest) :=
        ⟨by simp, 𝒪.mpr               ⟨hnot, hLnd⟩, ⟨hz.symm, hLch⟩⟩
      have := hm_max _ hsp
      simp [hLlen] at this
    by_cases hrest : ∃ z ∈ rest, G.Adj v0 z
    · obtain ⟨z, hz_mem, hz_adj⟩ := hrest
      obtain ⟨j, hj, hzj⟩ := 𝔳.mp                    hz_mem
      let P := (v0 :: v1 :: v2 :: rest).take (j + 4)
      have hPlen : P.length = j + 4 := by simp [P]; omega
      have hPnd : P.Nodup := hLnd.sublist (𝔋                 _ _)
      have hPch : AdjChain G P := adjChain_take _ _ hLch
      have hPhead : P.head? = some v0 := by simp [P]
      have hPlast : P.getLast? = some z := by
        have hPne : P ≠ [] := by intro h; simp [h] at hPlen
        rw [𝔁                             hPne]
        congr 1
        rw [𝔏                      ]
        simp only [P, 𝔡                , hPlen]
        simpa using hzj
      exact hasCycle_ge4_of_list hn7 P (by omega) hPnd hPch v0 z hPhead hPlast hz_adj.symm
    · push Not at hrest
      have hnd1 : v0 ∉ v1 :: v2 :: rest ∧ (v1 :: v2 :: rest).Nodup := 𝒪.mp               hLnd
      have hnd2 : v1 ∉ v2 :: rest ∧ (v2 :: rest).Nodup := 𝒪.mp               hnd1.2
      have h01 : v0 ≠ v1 := fun h => hnd1.1 (by simp [h])
      have h02 : v0 ≠ v2 := fun h => hnd1.1 (by simp [h])
      have h12 : v1 ≠ v2 := fun h => hnd2.1 (by simp [h])
      have hnb0_sub : nbhd G v0 ⊆ {v1, v2} := by
        intro z hz
        rw [mem_nbhd] at hz
        have hm := hv0_inL z hz
        simp only [𝓐            ] at hm
        rcases hm with rfl | rfl | rfl | hm
        · exact absurd hz G.irrefl
        · simp
        · simp
        · exact absurd hz (hrest z hm)
      have hnb0 : nbhd G v0 = {v1, v2} := by
        refine 𝒯                              hnb0_sub ?_
        rw [𝒳                h12]; exact hdeg v0
      have e01 : G.Adj v0 v1 := hLch.1
      have e02 : G.Adj v0 v2 := mem_nbhd.mp (by rw [hnb0]; simp)
      have hex_u : ∃ u : Fin n, G.Adj v2 u ∧ u ≠ v0 ∧ u ≠ v1 := by
        by_contra hnone
        push Not at hnone
        have hnb2_sub : nbhd G v2 ⊆ {v0, v1} := by
          intro z hz; rw [mem_nbhd] at hz
          by_cases hz0 : z = v0
          · simp [hz0]
          · by_cases hz1 : z = v1
            · simp [hz1]
            · exact absurd (hnone z hz hz0) hz1
        have hnb2 : nbhd G v2 = {v0, v1} := by
          refine 𝒯                              hnb2_sub ?_
          rw [𝒳                h01]; exact hdeg v2
        refine htw ⟨v0, v2, Or.inl ⟨h02, e02, fun w hw0 hw2 => ?_⟩⟩
        rw [← mem_nbhd, ← mem_nbhd, hnb0, hnb2]
        simp [hw0, hw2]
      obtain ⟨u, e2u, hu0, hu1⟩ := hex_u
      have hu2 : u ≠ v2 := (G.ne_of_adj e2u).symm
      have hv1_in : v1 ∈ 𝒥.erase           v2 := 𝒠.mpr                ⟨h12, 𝒞               v1⟩
      have hu_in : u ∈ 𝒥.erase           v2 := 𝒠.mpr                ⟨hu2, 𝒞               u⟩
      obtain ⟨P, hPnd, hPhead, hPlast, hPsub, hPch⟩ :=
        exists_simple_path_in G (𝒥.erase           v2) v1 u hv1_in hu_in
          (fun A B hdisj hunion hv1A huB hno =>
            no_sep1_of_twinFree_minDeg2 hn7 G htw hdeg v2 A B ⟨v1, hv1A⟩ ⟨u, huB⟩ hdisj hunion hno)
      have hv2_notP : v2 ∉ P := fun h => by
        have := hPsub v2 h; simp at this
      have hv0_notP : v0 ∉ P := fun hv0P => by
        have hnh : P.head? ≠ some v0 := fun h => h01 (by rw [hPhead] at h; simpa using h.symm)
        have hnl : P.getLast? ≠ some v0 := fun h => hu0 (by rw [hPlast] at h; simpa using h)
        obtain ⟨a, b, hab, haP, hbP, h0a, h0b⟩ :=
          internal_deg_ge2_of_path P v0 hPnd hPch hv0P hnh hnl
        have ha_nb : a ∈ ({v1, v2} : Finset (Fin n)) := by rw [← hnb0]; exact mem_nbhd.mpr h0a
        have hb_nb : b ∈ ({v1, v2} : Finset (Fin n)) := by rw [← hnb0]; exact mem_nbhd.mpr h0b
        simp only [𝒝                , 𝒜                   ] at ha_nb hb_nb
        rcases ha_nb with rfl | rfl
        · rcases hb_nb with rfl | rfl
          · exact hab rfl
          · exact hv2_notP hbP
        · exact hv2_notP haP
      have hPlen2 : 2 ≤ P.length := by
        cases P with
        | nil => simp at hPhead
        | cons a t =>
          cases t with
          | nil =>
            simp only [𝓳              , 𝓘                ] at hPhead
            simp only [𝔮                      , 𝓘                ] at hPlast
            exact absurd (hPlast.symm.trans hPhead) hu1
          | cons _ _ => simp
      let C := v0 :: (P ++ [v2])
      have hPne : P ≠ [] := fun h => by simp [h] at hPhead
      have hCnd : C.Nodup := by
        rw [𝒪              ]
        refine ⟨by simp [hv0_notP, h02], ?_⟩
        rw [𝔟                ]
        refine ⟨hPnd, by simp, fun x hx y hy hxy => ?_⟩
        simp only [𝓪                 ] at hy; subst hy; subst hxy; exact hv2_notP hx
      have hCch : AdjChain G C := by
        have hPv2 : AdjChain G (P ++ [v2]) := adjChain_concat P u v2 hPch hPlast e2u.symm
        change AdjChain G (v0 :: (P ++ [v2]))
        cases hPeq : P with
        | nil => exact absurd hPeq hPne
        | cons a t =>
          rw [hPeq] at hPhead hPv2
          simp only [𝓳              , 𝓘                ] at hPhead
          rw [← hPhead] at e01
          exact ⟨e01, hPv2⟩
      have hChead : C.head? = some v0 := rfl
      have hClast : C.getLast? = some v2 := by
        have hCeq : C = (v0 :: P) ++ [v2] := rfl
        rw [hCeq, 𝖏                   ]
      have hClen4 : 4 ≤ C.length := by simp [C]; omega
      exact hasCycle_ge4_of_list hn7 C hClen4 hCnd hCch v0 v2 hChead hClast e02.symm

-- ---- C5 and C4 elimination for twin-free minDeg >= 2 at n = 6, 7 ----

lemma c5_nonconsec_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 5 ↪ Fin n)
    (x : Fin n) (hsub : nbhd G x ⊆ 𝒥.image           f) (hdeg : 2 ≤ deg G x)
    (hnc : ∀ i : Fin 5, ¬ (G.Adj x (f i) ∧ G.Adj x (f (i + 1)))) :
    ∃ s : Fin 5, G.Adj x (f s) ∧ G.Adj x (f (s + 2)) := by
  have hgt : 1 < (nbhd G x).card := by change 1 < deg G x; omega
  obtain ⟨a, ha, b, hb, hab⟩ := 𝔗.mp                  hgt
  obtain ⟨i, _, hi⟩ := 𝒦.mp                (hsub ha)
  obtain ⟨j, _, hj⟩ := 𝒦.mp                (hsub hb)
  have hxa : G.Adj x (f i) := hi ▸ mem_nbhd.mp ha
  have hxb : G.Adj x (f j) := hj ▸ mem_nbhd.mp hb
  have hij : i ≠ j := fun h => hab (hi.symm.trans (by rw [h]; exact hj))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 0)
  · exact ⟨0, hxa, hxb⟩
  · exact ⟨3, hxb, hxa⟩
  · exact absurd ⟨hxb, hxa⟩ (hnc 4)
  · exact absurd ⟨hxb, hxa⟩ (hnc 0)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 1)
  · exact ⟨1, hxa, hxb⟩
  · exact ⟨4, hxb, hxa⟩
  · exact ⟨0, hxb, hxa⟩
  · exact absurd ⟨hxb, hxa⟩ (hnc 1)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 2)
  · exact ⟨2, hxa, hxb⟩
  · exact ⟨3, hxa, hxb⟩
  · exact ⟨1, hxb, hxa⟩
  · exact absurd ⟨hxb, hxa⟩ (hnc 2)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 3)
  · exact absurd ⟨hxa, hxb⟩ (hnc 4)
  · exact ⟨4, hxa, hxb⟩
  · exact ⟨2, hxb, hxa⟩
  · exact absurd ⟨hxb, hxa⟩ (hnc 3)
  · exact absurd rfl hij

lemma c4_nonconsec_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 4 ↪ Fin n)
    (x : Fin n) (hsub : nbhd G x ⊆ 𝒥.image           f) (hdeg : 2 ≤ deg G x)
    (hnc : ∀ i : Fin 4, ¬ (G.Adj x (f i) ∧ G.Adj x (f (i + 1)))) :
    nbhd G x = {f 0, f 2} ∨ nbhd G x = {f 1, f 3} := by
  have hgt : 1 < (nbhd G x).card := by change 1 < deg G x; omega
  obtain ⟨a, ha, b, hb, hab⟩ := 𝔗.mp                  hgt
  obtain ⟨i, _, hi⟩ := 𝒦.mp                (hsub ha)
  obtain ⟨j, _, hj⟩ := 𝒦.mp                (hsub hb)
  have hxa : G.Adj x (f i) := hi ▸ mem_nbhd.mp ha
  have hxb : G.Adj x (f j) := hj ▸ mem_nbhd.mp hb
  have hij : i ≠ j := fun h => hab (hi.symm.trans (by rw [h]; exact hj))
  have h02 : G.Adj x (f 0) → G.Adj x (f 2) → nbhd G x = {f 0, f 2} := fun h0 h2 => by
    ext w; simp only [mem_nbhd, 𝒝                , 𝒜                   ]
    constructor
    · intro hw
      obtain ⟨k, _, hk⟩ := 𝒦.mp                (hsub (mem_nbhd.mpr hw))
      rw [← hk] at hw ⊢
      fin_cases k
      · exact Or.inl rfl
      · exact absurd ⟨h0, hw⟩ (hnc 0)
      · exact Or.inr rfl
      · exact absurd ⟨hw, h0⟩ (hnc 3)
    · rintro (rfl | rfl) <;> assumption
  have h13 : G.Adj x (f 1) → G.Adj x (f 3) → nbhd G x = {f 1, f 3} := fun h1 h3 => by
    ext w; simp only [mem_nbhd, 𝒝                , 𝒜                   ]
    constructor
    · intro hw
      obtain ⟨k, _, hk⟩ := 𝒦.mp                (hsub (mem_nbhd.mpr hw))
      rw [← hk] at hw ⊢
      fin_cases k
      · exact absurd ⟨hw, h1⟩ (hnc 0)
      · exact Or.inl rfl
      · exact absurd ⟨h1, hw⟩ (hnc 1)
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> assumption
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 0)
  · exact Or.inl (h02 hxa hxb)
  · exact absurd ⟨hxb, hxa⟩ (hnc 3)
  · exact absurd ⟨hxb, hxa⟩ (hnc 0)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 1)
  · exact Or.inr (h13 hxa hxb)
  · exact Or.inl (h02 hxb hxa)
  · exact absurd ⟨hxb, hxa⟩ (hnc 1)
  · exact absurd rfl hij
  · exact absurd ⟨hxa, hxb⟩ (hnc 2)
  · exact absurd ⟨hxa, hxb⟩ (hnc 3)
  · exact Or.inr (h13 hxb hxa)
  · exact absurd ⟨hxb, hxa⟩ (hnc 2)
  · exact absurd rfl hij

lemma c5_insert_C6 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 5 ↪ Fin n)
    (hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) (x : Fin n)
    (hx : ∀ i : Fin 5, x ≠ f i) (i : Fin 5) (h1 : G.Adj x (f i)) (h2 : G.Adj x (f (i + 1))) :
    HasCycle G 6 := by
  have hi2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  have hi3 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
  have hi4 : (i + 3) + 1 = i + 4 := by fin_cases i <;> decide
  have hi5 : (i + 4) + 1 = i := by fin_cases i <;> decide
  refine mkCycle6 (f i) x (f (i + 1)) (f (i + 2)) (f (i + 3)) (f (i + 4)) ?_
    h1.symm h2 (by simpa [hi2] using hf (i + 1)) (by simpa [hi3] using hf (i + 2))
    (by simpa [hi4] using hf (i + 3)) (by simpa [hi5] using hf (i + 4))
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first
    | exact absurd hab.symm (hx _)
    | exact absurd hab (hx _)

lemma c5_chord_C6_13 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 5 ↪ Fin n)
    (hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) (x : Fin n)
    (hx : ∀ i : Fin 5, x ≠ f i) (h0 : G.Adj x (f 0)) (h2 : G.Adj x (f 2)) (h13 : G.Adj (f 1) (f 3)) :
    HasCycle G 6 := by
  refine mkCycle6 (f 0) x (f 2) (f 1) (f 3) (f 4) ?_
    h0.symm h2 (hf 1).symm h13 (hf 3) (hf 4)
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first | exact absurd hab.symm (hx _) | exact absurd hab (hx _)

lemma c5_chord_C6_14 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 5 ↪ Fin n)
    (hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) (x : Fin n)
    (hx : ∀ i : Fin 5, x ≠ f i) (h0 : G.Adj x (f 0)) (h2 : G.Adj x (f 2)) (h14 : G.Adj (f 1) (f 4)) :
    HasCycle G 6 := by
  refine mkCycle6 (f 0) x (f 2) (f 3) (f 4) (f 1) ?_
    h0.symm h2 (hf 2) (hf 3) h14.symm (hf 0).symm
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first | exact absurd hab.symm (hx _) | exact absurd hab (hx _)

lemma no_C5_of_twinFree_minDeg2_6 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (hc5 : HasCycle G 5) (hnc6 : ¬ HasCycle G 6) : False := by
  obtain ⟨f0, hf0⟩ := hc5
  have hcomp_card : (𝒥           \ 𝒥.image           f0).card = 1 := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               ,
      𝓑                              _ f0.injective, 𝒿               , 𝒹               ]
  obtain ⟨x, hx_eq⟩ := 𝓆.mp                  hcomp_card
  have hx_notC : ∀ i : Fin 5, x ≠ f0 i := fun i h => by
    have hm : x ∈ 𝒥           \ 𝒥.image           f0 := by rw [hx_eq]; simp
    rw [𝒡               ] at hm
    exact hm.2 (𝒦.mpr                ⟨i, 𝒞               i, h.symm⟩)
  have hx_sub : nbhd G x ⊆ 𝒥.image           f0 := fun w hw => by
    rw [mem_nbhd] at hw
    by_contra hnot
    have hm : w ∈ ({x} : Finset (Fin 6)) := by
      rw [← hx_eq]; exact 𝒡.mpr                ⟨𝒞               w, hnot⟩
    rw [𝒜                   ] at hm
    exact absurd (hm ▸ hw) G.irrefl
  have hnc : ∀ i : Fin 5, ¬ (G.Adj x (f0 i) ∧ G.Adj x (f0 (i + 1))) := fun i ⟨h1, h2⟩ =>
    hnc6 (c5_insert_C6 f0 hf0 x hx_notC i h1 h2)
  obtain ⟨s, hs0, hs2⟩ := c5_nonconsec_neighbors f0 x hx_sub (hdeg x) hnc
  let f : Fin 5 ↪ Fin 6 :=
    ⟨fun i => f0 (i + s), fun a b h => by have := f0.injective h; exact add_right_cancel this⟩
  have hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i => by
    change G.Adj (f0 (i + s)) (f0 (i + 1 + s))
    rw [add_right_comm]; exact hf0 (i + s)
  have hx_notC' : ∀ i : Fin 5, x ≠ f i := fun i => hx_notC (i + s)
  have h0 : G.Adj x (f 0) := by change G.Adj x (f0 (0 + s)); rw [zero_add]; exact hs0
  have h2 : G.Adj x (f 2) := by change G.Adj x (f0 (2 + s)); rw [add_comm]; exact hs2
  have hn1 : ¬ G.Adj x (f 1) := fun h1 => hnc6 (c5_insert_C6 f hf x hx_notC' 0 h0 h1)
  have hn3 : ¬ G.Adj x (f 3) := fun h3 => hnc6 (c5_insert_C6 f hf x hx_notC' 2 h2 h3)
  have hn4 : ¬ G.Adj x (f 4) := fun h4 => hnc6 (c5_insert_C6 f hf x hx_notC' 4 h4 h0)
  have hn13 : ¬ G.Adj (f 1) (f 3) := fun h => hnc6 (c5_chord_C6_13 f hf x hx_notC' h0 h2 h)
  have hn14 : ¬ G.Adj (f 1) (f 4) := fun h => hnc6 (c5_chord_C6_14 f hf x hx_notC' h0 h2 h)
  have hall : ∀ w : Fin 6, w = x ∨ ∃ i : Fin 5, w = f i := fun w => by
    by_cases hw : w ∈ 𝒥.image           f0
    · obtain ⟨j, _, hj⟩ := 𝒦.mp                hw
      exact Or.inr ⟨j - s, by change w = f0 (j - s + s); rw [sub_add_cancel, hj]⟩
    · have hm : w ∈ ({x} : Finset (Fin 6)) := by
        rw [← hx_eq]; exact 𝒡.mpr                ⟨𝒞               w, hw⟩
      exact Or.inl (𝒜.mp                    hm)
  refine htw ⟨x, f 1, Or.inr ⟨hx_notC' 1, hn1, fun w hwx hwf1 => ?_⟩⟩
  rcases hall w with rfl | ⟨k, rfl⟩
  · exact absurd rfl hwx
  · fin_cases k
    · exact ⟨fun _ => (hf 0).symm, fun _ => h0⟩
    · exact absurd rfl hwf1
    · exact ⟨fun _ => hf 1, fun _ => h2⟩
    · exact ⟨fun h => absurd h hn3, fun h => absurd h hn13⟩
    · exact ⟨fun h => absurd h hn4, fun h => absurd h hn14⟩

lemma no_C5_of_twinFree_minDeg2_7 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (hc5 : HasCycle G 5)
    (hnc6 : ¬ HasCycle G 6) (hnc7 : ¬ HasCycle G 7) : False := by
  obtain ⟨f0, hf0⟩ := hc5
  have hcomp_card : (𝒥           \ 𝒥.image           f0).card = 2 := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               ,
      𝓑                              _ f0.injective, 𝒿               , 𝒹               ]
  obtain ⟨x, y, hxy, hUeq⟩ := 𝓂.mp                  hcomp_card
  have hmemU : ∀ w ∈ ({x, y} : Finset (Fin 7)), ∀ i : Fin 5, w ≠ f0 i := fun w hw i h => by
    rw [← hUeq, 𝒡               ] at hw
    exact hw.2 (𝒦.mpr                ⟨i, 𝒞               i, h.symm⟩)
  have hx_notC : ∀ i : Fin 5, x ≠ f0 i := hmemU x (by simp)
  have hy_notC : ∀ i : Fin 5, y ≠ f0 i := hmemU y (by simp)
  have hall0 : ∀ w : Fin 7, w = x ∨ w = y ∨ ∃ i : Fin 5, w = f0 i := fun w => by
    by_cases hw : w ∈ 𝒥.image           f0
    · obtain ⟨j, _, hj⟩ := 𝒦.mp                hw; exact Or.inr (Or.inr ⟨j, hj.symm⟩)
    · have hm : w ∈ ({x, y} : Finset (Fin 7)) := by
        rw [← hUeq]; exact 𝒡.mpr                ⟨𝒞               w, hw⟩
      simp only [𝒝                , 𝒜                   ] at hm
      rcases hm with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  have hnxy : ¬ G.Adj x y := by
    intro exy
    have hex_xC : ∃ s : Fin 5, G.Adj x (f0 s) := by
      have hsub : (nbhd G x \ {y}).Nonempty := by
        rw [𝒸                           ]; intro hemp
        have hle := 𝒧                   (𝒴.mp                                hemp)
        simp only [𝓒                    ] at hle; change deg G x ≤ 1 at hle; have := hdeg x; omega
      obtain ⟨w, hw⟩ := hsub
      simp only [𝒡               , mem_nbhd, 𝒜                   ] at hw
      rcases hall0 w with rfl | rfl | ⟨s, rfl⟩
      · exact absurd hw.1 G.irrefl
      · exact absurd rfl hw.2
      · exact ⟨s, hw.1⟩
    obtain ⟨s, hs⟩ := hex_xC
    let f : Fin 5 ↪ Fin 7 :=
      ⟨fun i => f0 (i + s), fun a b h => add_right_cancel (f0.injective h)⟩
    have hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i => by
      change G.Adj (f0 (i + s)) (f0 (i + 1 + s))
      rw [add_right_comm]; exact hf0 (i + s)
    have hxC : ∀ i : Fin 5, x ≠ f i := fun i => hx_notC (i + s)
    have hyC : ∀ i : Fin 5, y ≠ f i := fun i => hy_notC (i + s)
    have ex0 : G.Adj x (f 0) := by change G.Adj x (f0 (0 + s)); rw [zero_add]; exact hs
    have hny1 : ¬ G.Adj y (f 1) := fun ey1 => hnc7 (mkCycle7 (f 0) x y (f 1) (f 2) (f 3) (f 4)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      ex0.symm exy ey1 (hf 1) (hf 2) (hf 3) (hf 4))
    have hny4 : ¬ G.Adj y (f 4) := fun ey4 => hnc7 (mkCycle7 (f 0) (f 1) (f 2) (f 3) (f 4) y x
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      (hf 0) (hf 1) (hf 2) (hf 3) ey4.symm exy.symm ex0)
    have hny2 : ¬ G.Adj y (f 2) := fun ey2 => hnc6 (mkCycle6 (f 0) x y (f 2) (f 3) (f 4)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      ex0.symm exy ey2 (hf 2) (hf 3) (hf 4))
    have hny3 : ¬ G.Adj y (f 3) := fun ey3 => hnc6 (mkCycle6 (f 0) (f 1) (f 2) (f 3) y x
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      (hf 0) (hf 1) (hf 2) ey3.symm exy.symm ex0)
    have ey0 : G.Adj y (f 0) := by
      have hsub : (nbhd G y \ {x}).Nonempty := by
        rw [𝒸                           ]; intro hemp
        have hle := 𝒧                   (𝒴.mp                                hemp)
        simp only [𝓒                    ] at hle; change deg G y ≤ 1 at hle; have := hdeg y; omega
      obtain ⟨w, hw⟩ := hsub
      simp only [𝒡               , mem_nbhd, 𝒜                   ] at hw
      rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
      · exact absurd rfl hw.2
      · exact absurd hw.1 G.irrefl
      · have hjs : f0 j = f (j - s) := by change f0 j = f0 (j - s + s); rw [sub_add_cancel]
        rw [hjs] at hw
        generalize j - s = k at hw
        fin_cases k
        · exact hw.1
        · exact absurd hw.1 hny1
        · exact absurd hw.1 hny2
        · exact absurd hw.1 hny3
        · exact absurd hw.1 hny4
    have hnx1 : ¬ G.Adj x (f 1) := fun ex1 => hnc6 (c5_insert_C6 f hf x hxC 0 ex0 ex1)
    have hnx4 : ¬ G.Adj x (f 4) := fun ex4 => hnc6 (c5_insert_C6 f hf x hxC 4 ex4 ex0)
    have hnx2 : ¬ G.Adj x (f 2) := fun ex2 => hnc6 (mkCycle6 (f 0) y x (f 2) (f 3) (f 4)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      ey0.symm exy.symm ex2 (hf 2) (hf 3) (hf 4))
    have hnx3 : ¬ G.Adj x (f 3) := fun ex3 => hnc6 (mkCycle6 (f 0) (f 1) (f 2) (f 3) x y
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hxy | exact absurd hab.symm hxy
                | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
      (hf 0) (hf 1) (hf 2) ex3.symm exy ey0)
    let A : Finset (Fin 7) := {x, y}
    let B : Finset (Fin 7) := {f 1, f 2, f 3, f 4}
    refine no_sep1_of_twinFree_minDeg2 (by omega) G htw hdeg (f 0) A B ⟨x, by simp [A]⟩
      ⟨f 1, by simp [B]⟩ ?_ ?_ ?_
    · rw [𝒬                   ]; intro w hwA hwB
      simp only [A, B, 𝒝                , 𝒜                   ] at hwA hwB
      rcases hwA with rfl | rfl <;> rcases hwB with h | h | h | h <;>
        first | exact hxC _ h | exact hyC _ h
    · ext w
      simp only [A, B, 𝒺               , 𝒝                , 𝒜                   , 𝒠               ,
        𝒞              , and_true]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl | rfl | rfl))
        · exact hxC 0
        · exact hyC 0
        · exact f.injective.ne (by decide)
        · exact f.injective.ne (by decide)
        · exact f.injective.ne (by decide)
        · exact f.injective.ne (by decide)
      · intro hne
        rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · have hjs : f0 j = f (j - s) := by change f0 j = f0 (j - s + s); rw [sub_add_cancel]
          rw [hjs] at hne ⊢
          generalize j - s = k at hne ⊢
          fin_cases k
          · exact absurd rfl hne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · intro a ha b hb
      simp only [A, B, 𝒝                , 𝒜                   ] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> assumption
  have hx_sub : nbhd G x ⊆ 𝒥.image           f0 := fun w hw => by
    rw [mem_nbhd] at hw
    rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
    · exact absurd hw G.irrefl
    · exact absurd hw hnxy
    · exact 𝒦.mpr                ⟨j, 𝒞               j, rfl⟩
  have hnc_x : ∀ i : Fin 5, ¬ (G.Adj x (f0 i) ∧ G.Adj x (f0 (i + 1))) := fun i ⟨h1, h2⟩ =>
    hnc6 (c5_insert_C6 f0 hf0 x hx_notC i h1 h2)
  obtain ⟨s, hs0, hs2⟩ := c5_nonconsec_neighbors f0 x hx_sub (hdeg x) hnc_x
  let f : Fin 5 ↪ Fin 7 :=
    ⟨fun i => f0 (i + s), fun a b h => add_right_cancel (f0.injective h)⟩
  have hf : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i => by
    change G.Adj (f0 (i + s)) (f0 (i + 1 + s))
    rw [add_right_comm]; exact hf0 (i + s)
  have hxC : ∀ i : Fin 5, x ≠ f i := fun i => hx_notC (i + s)
  have hyC : ∀ i : Fin 5, y ≠ f i := fun i => hy_notC (i + s)
  have h0 : G.Adj x (f 0) := by change G.Adj x (f0 (0 + s)); rw [zero_add]; exact hs0
  have h2 : G.Adj x (f 2) := by change G.Adj x (f0 (2 + s)); rw [add_comm]; exact hs2
  have hn1 : ¬ G.Adj x (f 1) := fun h1 => hnc6 (c5_insert_C6 f hf x hxC 0 h0 h1)
  have hn3 : ¬ G.Adj x (f 3) := fun h3 => hnc6 (c5_insert_C6 f hf x hxC 2 h2 h3)
  have hn4 : ¬ G.Adj x (f 4) := fun h4 => hnc6 (c5_insert_C6 f hf x hxC 4 h4 h0)
  have hn13 : ¬ G.Adj (f 1) (f 3) := fun h => hnc6 (c5_chord_C6_13 f hf x hxC h0 h2 h)
  have hn14 : ¬ G.Adj (f 1) (f 4) := fun h => hnc6 (c5_chord_C6_14 f hf x hxC h0 h2 h)
  have hy_sub : nbhd G y ⊆ 𝒥.image           f := fun w hw => by
    rw [mem_nbhd] at hw
    rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
    · exact absurd hw.symm hnxy
    · exact absurd hw G.irrefl
    · exact 𝒦.mpr                ⟨j - s, 𝒞               _, by change f0 (j - s + s) = f0 j; rw [sub_add_cancel]⟩
  have hnc_y : ∀ i : Fin 5, ¬ (G.Adj y (f i) ∧ G.Adj y (f (i + 1))) := fun i ⟨h1, h2⟩ =>
    hnc6 (c5_insert_C6 f hf y hyC i h1 h2)
  by_cases hy1 : G.Adj y (f 1)
  · have hny0 : ¬ G.Adj y (f 0) := fun h => hnc_y 0 ⟨h, hy1⟩
    have hny2 : ¬ G.Adj y (f 2) := fun h => hnc_y 1 ⟨hy1, h⟩
    have hy34 : G.Adj y (f 3) ∨ G.Adj y (f 4) := by
      have hsub : (nbhd G y \ {f 1}).Nonempty := by
        rw [𝒸                           ]; intro hemp
        have hle := 𝒧                   (𝒴.mp                                hemp)
        simp only [𝓒                    ] at hle; change deg G y ≤ 1 at hle; have := hdeg y; omega
      obtain ⟨w, hw⟩ := hsub
      simp only [𝒡               , mem_nbhd, 𝒜                   ] at hw
      obtain ⟨k, _, rfl⟩ := 𝒦.mp                (hy_sub (mem_nbhd.mpr hw.1))
      fin_cases k
      · exact absurd hw.1 hny0
      · exact absurd rfl hw.2
      · exact absurd hw.1 hny2
      · exact Or.inl hw.1
      · exact Or.inr hw.1
    rcases hy34 with hy3 | hy4
    · exact hnc7 (mkCycle7 (f 0) x (f 2) (f 1) y (f 3) (f 4)
        (fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
            first | exact absurd hab hxy | exact absurd hab.symm hxy
                  | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                  | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
        h0.symm h2 (hf 1).symm hy1.symm hy3 (hf 3) (hf 4))
    · exact hnc7 (mkCycle7 (f 0) (f 1) y (f 4) (f 3) (f 2) x
        (fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
            first | exact absurd hab hxy | exact absurd hab.symm hxy
                  | exact absurd hab (hxC _) | exact absurd hab.symm (hxC _)
                  | exact absurd hab (hyC _) | exact absurd hab.symm (hyC _))
        (hf 0) hy1.symm hy4 (hf 3).symm (hf 2).symm h2.symm h0)
  · refine htw ⟨x, f 1, Or.inr ⟨hxC 1, hn1, fun w hwx hwf1 => ?_⟩⟩
    rcases hall0 w with rfl | rfl | ⟨j, rfl⟩
    · exact absurd rfl hwx
    · exact ⟨fun h => absurd h hnxy, fun h => absurd h.symm hy1⟩
    · have hjs : f0 j = f (j - s) := by change f0 j = f0 (j - s + s); rw [sub_add_cancel]
      rw [hjs] at hwf1 ⊢
      generalize j - s = k at hwf1 ⊢
      fin_cases k
      · exact ⟨fun _ => (hf 0).symm, fun _ => h0⟩
      · exact absurd rfl hwf1
      · exact ⟨fun _ => hf 1, fun _ => h2⟩
      · exact ⟨fun h => absurd h hn3, fun h => absurd h hn13⟩
      · exact ⟨fun h => absurd h hn4, fun h => absurd h hn14⟩

lemma c4_insert_C5 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1))) (x : Fin n)
    (hx : ∀ i : Fin 4, x ≠ f i) (i : Fin 4) (h1 : G.Adj x (f i)) (h2 : G.Adj x (f (i + 1))) :
    HasCycle G 5 := by
  have hi2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  have hi3 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
  have hi4 : (i + 3) + 1 = i := by fin_cases i <;> decide
  refine mkCycle5 (f i) x (f (i + 1)) (f (i + 2)) (f (i + 3)) ?_
    h1.symm h2 (by simpa [hi2] using hf (i + 1)) (by simpa [hi3] using hf (i + 2))
    (by simpa [hi4] using hf (i + 3))
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first
    | exact absurd hab.symm (hx _)
    | exact absurd hab (hx _)

lemma c4_edge_C56 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)))
    (p q : Fin n) (hpq : p ≠ q) (epq : G.Adj p q)
    (hpC : ∀ i : Fin 4, p ≠ f i) (hqC : ∀ i : Fin 4, q ≠ f i)
    (i j : Fin 4) (hij : i ≠ j) (hpi : G.Adj p (f i)) (hqj : G.Adj q (f j)) :
    HasCycle G 5 ∨ HasCycle G 6 := by
  have h1 : ∀ s : Fin 4, G.Adj p (f s) → G.Adj q (f (s + 1)) → HasCycle G 6 := fun s hps hqs => by
    have hs2 : (s + 1) + 1 = s + 2 := by fin_cases s <;> decide
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle6 (f s) p q (f (s + 1)) (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hps.symm epq hqs (by simpa [hs2] using hf (s + 1)) (by simpa [hs3] using hf (s + 2))
      (by simpa [hs4] using hf (s + 3))
  have h2 : ∀ s : Fin 4, G.Adj p (f s) → G.Adj q (f (s + 2)) → HasCycle G 5 := fun s hps hqs => by
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle5 (f s) p q (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hps.symm epq hqs (by simpa [hs3] using hf (s + 2)) (by simpa [hs4] using hf (s + 3))
  have h3 : ∀ s : Fin 4, G.Adj p (f (s + 1)) → G.Adj q (f s) → HasCycle G 6 := fun s hps hqs => by
    have hs2 : (s + 1) + 1 = s + 2 := by fin_cases s <;> decide
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle6 (f s) q p (f (s + 1)) (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hqs.symm epq.symm hps (by simpa [hs2] using hf (s + 1)) (by simpa [hs3] using hf (s + 2))
      (by simpa [hs4] using hf (s + 3))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inr (h1 0 hpi hqj)
  · exact Or.inl (h2 0 hpi hqj)
  · exact Or.inr (h3 3 hpi hqj)
  · exact Or.inr (h3 0 hpi hqj)
  · exact absurd rfl hij
  · exact Or.inr (h1 1 hpi hqj)
  · exact Or.inl (h2 1 hpi hqj)
  · exact Or.inl (h2 2 hpi hqj)
  · exact Or.inr (h3 1 hpi hqj)
  · exact absurd rfl hij
  · exact Or.inr (h1 2 hpi hqj)
  · exact Or.inr (h1 3 hpi hqj)
  · exact Or.inl (h2 3 hpi hqj)
  · exact Or.inr (h3 2 hpi hqj)
  · exact absurd rfl hij

lemma c4_path2_C67 {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)))
    (p r q : Fin n) (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) (epr : G.Adj p r) (erq : G.Adj r q)
    (hpC : ∀ i : Fin 4, p ≠ f i) (hrC : ∀ i : Fin 4, r ≠ f i) (hqC : ∀ i : Fin 4, q ≠ f i)
    (i j : Fin 4) (hij : i ≠ j) (hpi : G.Adj p (f i)) (hqj : G.Adj q (f j)) :
    HasCycle G 6 ∨ HasCycle G 7 := by
  have h1 : ∀ s : Fin 4, G.Adj p (f s) → G.Adj q (f (s + 1)) → HasCycle G 7 := fun s hps hqs => by
    have hs2 : (s + 1) + 1 = s + 2 := by fin_cases s <;> decide
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle7 (f s) p r q (f (s + 1)) (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpr | exact absurd hab.symm hpr
                | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab hrq | exact absurd hab.symm hrq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hrC _) | exact absurd hab.symm (hrC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hps.symm epr erq hqs (by simpa [hs2] using hf (s + 1)) (by simpa [hs3] using hf (s + 2))
      (by simpa [hs4] using hf (s + 3))
  have h2 : ∀ s : Fin 4, G.Adj p (f s) → G.Adj q (f (s + 2)) → HasCycle G 6 := fun s hps hqs => by
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle6 (f s) p r q (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpr | exact absurd hab.symm hpr
                | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab hrq | exact absurd hab.symm hrq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hrC _) | exact absurd hab.symm (hrC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hps.symm epr erq hqs (by simpa [hs3] using hf (s + 2)) (by simpa [hs4] using hf (s + 3))
  have h3 : ∀ s : Fin 4, G.Adj p (f (s + 1)) → G.Adj q (f s) → HasCycle G 7 := fun s hps hqs => by
    have hs2 : (s + 1) + 1 = s + 2 := by fin_cases s <;> decide
    have hs3 : (s + 2) + 1 = s + 3 := by fin_cases s <;> decide
    have hs4 : (s + 3) + 1 = s := by fin_cases s <;> decide
    exact mkCycle7 (f s) q r p (f (s + 1)) (f (s + 2)) (f (s + 3))
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpr | exact absurd hab.symm hpr
                | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab hrq | exact absurd hab.symm hrq
                | exact absurd hab (hpC _) | exact absurd hab.symm (hpC _)
                | exact absurd hab (hrC _) | exact absurd hab.symm (hrC _)
                | exact absurd hab (hqC _) | exact absurd hab.symm (hqC _))
      hqs.symm erq.symm epr.symm hps (by simpa [hs2] using hf (s + 1))
      (by simpa [hs3] using hf (s + 2)) (by simpa [hs4] using hf (s + 3))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inr (h1 0 hpi hqj)
  · exact Or.inl (h2 0 hpi hqj)
  · exact Or.inr (h3 3 hpi hqj)
  · exact Or.inr (h3 0 hpi hqj)
  · exact absurd rfl hij
  · exact Or.inr (h1 1 hpi hqj)
  · exact Or.inl (h2 1 hpi hqj)
  · exact Or.inl (h2 2 hpi hqj)
  · exact Or.inr (h3 1 hpi hqj)
  · exact absurd rfl hij
  · exact Or.inr (h1 2 hpi hqj)
  · exact Or.inr (h1 3 hpi hqj)
  · exact Or.inl (h2 3 hpi hqj)
  · exact Or.inr (h3 2 hpi hqj)
  · exact absurd rfl hij

lemma c4_pair_outside_false {n : ℕ} (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)))
    (hnc5 : ¬ HasCycle G 5) (hnc6 : ¬ HasCycle G 6)
    (a b : Fin n) (hab : a ≠ b) (eab : G.Adj a b)
    (haC : ∀ i : Fin 4, a ≠ f i) (hbC : ∀ i : Fin 4, b ≠ f i)
    (hno_out : ∀ z, z ≠ a → z ≠ b → (∀ i : Fin 4, z ≠ f i) → ¬ G.Adj a z ∧ ¬ G.Adj b z) : False := by
  have hex_a : ∃ i : Fin 4, G.Adj a (f i) := by
    have hsub : (nbhd G a \ {b}).Nonempty := by
      rw [𝒸                           ]; intro hemp
      have hle := 𝒧                   (𝒴.mp                                hemp)
      simp only [𝓒                    ] at hle; change deg G a ≤ 1 at hle; have := hdeg a; omega
    obtain ⟨w, hw⟩ := hsub
    simp only [𝒡               , mem_nbhd, 𝒜                   ] at hw
    by_contra hnone; push Not at hnone
    exact (hno_out w (G.ne_of_adj hw.1).symm hw.2 (fun i h => hnone i (h ▸ hw.1))).1 hw.1
  have hex_b : ∃ j : Fin 4, G.Adj b (f j) := by
    have hsub : (nbhd G b \ {a}).Nonempty := by
      rw [𝒸                           ]; intro hemp
      have hle := 𝒧                   (𝒴.mp                                hemp)
      simp only [𝓒                    ] at hle; change deg G b ≤ 1 at hle; have := hdeg b; omega
    obtain ⟨w, hw⟩ := hsub
    simp only [𝒡               , mem_nbhd, 𝒜                   ] at hw
    by_contra hnone; push Not at hnone
    exact (hno_out w hw.2 (G.ne_of_adj hw.1).symm (fun i h => hnone i (h ▸ hw.1))).2 hw.1
  obtain ⟨i0, hi0⟩ := hex_a
  obtain ⟨j0, hj0⟩ := hex_b
  have heq : i0 = j0 := by
    by_contra hne
    rcases c4_edge_C56 f hf a b hab eab haC hbC i0 j0 hne hi0 hj0 with hc5 | hc6
    · exact hnc5 hc5
    · exact hnc6 hc6
  subst heq
  have ha_only : ∀ j : Fin 4, j ≠ i0 → ¬ G.Adj a (f j) := fun j hj hadj => by
    rcases c4_edge_C56 f hf a b hab eab haC hbC j i0 hj hadj hj0 with hc5 | hc6
    · exact hnc5 hc5
    · exact hnc6 hc6
  have hb_only : ∀ j : Fin 4, j ≠ i0 → ¬ G.Adj b (f j) := fun j hj hadj => by
    rcases c4_edge_C56 f hf a b hab eab haC hbC i0 j hj.symm hi0 hadj with hc5 | hc6
    · exact hnc5 hc5
    · exact hnc6 hc6
  refine htw ⟨a, b, Or.inl ⟨hab, eab, fun w hwa hwb => ?_⟩⟩
  by_cases hwC : ∃ j : Fin 4, w = f j
  · obtain ⟨j, rfl⟩ := hwC
    by_cases hj : j = i0
    · rw [hj]; exact ⟨fun _ => hj0, fun _ => hi0⟩
    · exact ⟨fun h => absurd h (ha_only j hj), fun h => absurd h (hb_only j hj)⟩
  · push Not at hwC
    have := hno_out w hwa hwb hwC
    exact ⟨fun h => absurd h this.1, fun h => absurd h this.2⟩

lemma c4_triple_outside_false {n : ℕ} (hn7 : n ≤ 7) (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) (f : Fin 4 ↪ Fin n)
    (hf : ∀ i : Fin 4, G.Adj (f i) (f (i + 1)))
    (hnc5 : ¬ HasCycle G 5) (hnc6 : ¬ HasCycle G 6) (hnc7 : ¬ HasCycle G 7)
    (p r q : Fin n) (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) (epr : G.Adj p r) (erq : G.Adj r q)
    (hUeq : 𝒥           \ 𝒥.image           f = {p, r, q}) : False := by
  let C : Finset (Fin n) := 𝒥.image           f
  let U : Finset (Fin n) := 𝒥           \ C
  have hUeq' : U = {p, r, q} := hUeq
  have hU3 : U.card = 3 := by
    rw [hUeq', 𝓚                            (by simp [hpr, hpq]), 𝒳                hrq]
  have hpU : p ∈ U := by rw [hUeq']; simp
  have hrU : r ∈ U := by rw [hUeq']; simp
  have hqU : q ∈ U := by rw [hUeq']; simp
  have hnotC : ∀ u ∈ U, ∀ i : Fin 4, u ≠ f i := fun u hu i h => by
    rw [𝒡               ] at hu
    exact hu.2 (𝒦.mpr                ⟨i, 𝒞               i, h.symm⟩)
  have hno_two_att : ∀ x y : Fin n, x ∈ U → y ∈ U → x ≠ y →
      ∀ i j : Fin 4, i ≠ j → G.Adj x (f i) → G.Adj y (f j) → False := by
    intro x y hxU hyU hxy i j hij hxi hyj
    by_cases exy : G.Adj x y
    · rcases c4_edge_C56 f hf x y hxy exy (hnotC x hxU) (hnotC y hyU) i j hij hxi hyj with h | h
      · exact hnc5 h
      · exact hnc6 h
    · have hx3 : x = p ∨ x = r ∨ x = q := by
        rw [hUeq'] at hxU; simpa only [𝒝                , 𝒜                   ] using hxU
      have hy3 : y = p ∨ y = r ∨ y = q := by
        rw [hUeq'] at hyU; simpa only [𝒝                , 𝒜                   ] using hyU
      rcases hx3 with hx | hx | hx <;> rcases hy3 with hy | hy | hy
      · exact hxy (hx.trans hy.symm)
      · exact exy (by rw [hx, hy]; exact epr)
      · rcases c4_path2_C67 f hf p r q hpr hpq hrq epr erq (hnotC p hpU) (hnotC r hrU)
          (hnotC q hqU) i j hij (hx ▸ hxi) (hy ▸ hyj) with h | h
        · exact hnc6 h
        · exact hnc7 h
      · exact exy (by rw [hx, hy]; exact epr.symm)
      · exact hxy (hx.trans hy.symm)
      · exact exy (by rw [hx, hy]; exact erq)
      · rcases c4_path2_C67 f hf q r p hrq.symm hpq.symm hpr.symm erq.symm epr.symm
          (hnotC q hqU) (hnotC r hrU) (hnotC p hpU) i j hij (hx ▸ hxi) (hy ▸ hyj) with h | h
        · exact hnc6 h
        · exact hnc7 h
      · exact exy (by rw [hx, hy]; exact erq.symm)
      · exact hxy (hx.trans hy.symm)
  by_cases hexC : ∃ x ∈ U, ∃ i : Fin 4, G.Adj x (f i)
  · obtain ⟨x0, hx0U, i0, hx0i⟩ := hexC
    by_cases hother_C : ∃ y ∈ U, ∃ j : Fin 4, j ≠ i0 ∧ G.Adj y (f j)
    · obtain ⟨y0, hy0U, j0, hj0, hy0j⟩ := hother_C
      by_cases hxy0 : x0 = y0
      · rw [← hxy0] at hy0j
        by_cases hrest_C : ∃ z ∈ U, z ≠ x0 ∧ ∃ k : Fin 4, G.Adj z (f k)
        · obtain ⟨z0, hz0U, hzx, k0, hz0k⟩ := hrest_C
          by_cases hk : k0 = i0
          · rw [hk] at hz0k; exact hno_two_att x0 z0 hx0U hz0U hzx.symm j0 i0 hj0 hy0j hz0k
          · exact hno_two_att x0 z0 hx0U hz0U hzx.symm i0 k0 (Ne.symm hk) hx0i hz0k
        · push Not at hrest_C
          have hcard2 : (U.erase x0).card = 2 := by rw [𝒭                        hx0U, hU3]
          obtain ⟨u1, u2, hu12, hU2eq⟩ := 𝓂.mp                  hcard2
          have hu1m : u1 ∈ U.erase x0 := by rw [hU2eq]; simp
          have hu2m : u2 ∈ U.erase x0 := by rw [hU2eq]; simp
          rw [𝒠               ] at hu1m hu2m
          have hUe : U = {x0, u1, u2} := by rw [← 𝔲                   hx0U, hU2eq]
          have hnb_sub : ∀ u ∈ ({u1, u2} : Finset (Fin n)), nbhd G u ⊆ U.erase u := fun u hu w hw => by
            rw [mem_nbhd] at hw
            rw [𝒠               ]
            refine ⟨(G.ne_of_adj hw).symm, ?_⟩
            by_contra hwC
            have hm : w ∈ C := by
              have : w ∉ 𝒥           \ C := hwC
              simp at this; exact this
            obtain ⟨k, _, rfl⟩ := 𝒦.mp                hm
            simp only [𝒝                , 𝒜                   ] at hu
            rcases hu with hu1 | hu2
            · rw [hu1] at hw; exact hrest_C u1 hu1m.2 hu1m.1 k hw
            · rw [hu2] at hw; exact hrest_C u2 hu2m.2 hu2m.1 k hw
          have hnb1 : nbhd G u1 = {x0, u2} := by
            refine 𝒯                              ?_ ?_
            · intro w hw
              have hm := hnb_sub u1 (by simp) hw
              rw [hUe] at hm
              simp only [𝒠               , 𝒝                , 𝒜                   ] at hm ⊢
              rcases hm with ⟨hne, h | h | h⟩
              · exact Or.inl h
              · exact absurd h hne
              · exact Or.inr h
            · rw [𝒳                hu2m.1.symm]; exact hdeg u1
          have hnb2 : nbhd G u2 = {x0, u1} := by
            refine 𝒯                              ?_ ?_
            · intro w hw
              have hm := hnb_sub u2 (by simp) hw
              rw [hUe] at hm
              simp only [𝒠               , 𝒝                , 𝒜                   ] at hm ⊢
              rcases hm with ⟨hne, h | h | h⟩
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h hne
            · rw [𝒳                hu1m.1.symm]; exact hdeg u2
          have eu12 : G.Adj u1 u2 := mem_nbhd.mp (by rw [hnb1]; simp)
          refine htw ⟨u1, u2, Or.inl ⟨hu12, eu12, fun w hw1 hw2 => ?_⟩⟩
          rw [← mem_nbhd, ← mem_nbhd, hnb1, hnb2]
          simp [hw1, hw2]
      · exact hno_two_att x0 y0 hx0U hy0U hxy0 i0 j0 (Ne.symm hj0) hx0i hy0j
    · push Not at hother_C
      refine no_sep1_of_twinFree_minDeg2 hn7 G htw hdeg (f i0) U (C.erase (f i0))
        ⟨p, hpU⟩ ⟨f (i0 + 1), 𝒠.mpr                ⟨f.injective.ne (by fin_cases i0 <;> decide),
          𝒦.mpr                ⟨i0 + 1, 𝒞               _, rfl⟩⟩⟩ ?_ ?_ ?_
      · rw [𝒬                   ]; intro w hwU hwC
        exact (𝒡.mp                hwU).2 (𝔎                       hwC)
      · ext w
        simp only [U, 𝒺               , 𝒡               , 𝒞              , true_and,
          𝒠               , and_true]
        constructor
        · rintro (hnotC | ⟨hne, _⟩)
          · exact fun heq => hnotC (heq ▸ 𝒦.mpr                ⟨i0, 𝒞               _, rfl⟩)
          · exact hne
        · intro hne
          by_cases hwC : w ∈ C
          · exact Or.inr ⟨hne, hwC⟩
          · exact Or.inl hwC
      · intro u hu w hw
        rw [𝒠               ] at hw
        obtain ⟨j, _, rfl⟩ := 𝒦.mp                hw.2
        have hji : j ≠ i0 := fun h => hw.1 (by rw [h])
        exact hother_C u hu j hji
  · push Not at hexC
    refine no_sep0_of_twinFree_minDeg2 hn7 G htw hdeg U C ⟨p, hpU⟩
      ⟨f 0, 𝒦.mpr                ⟨0, 𝒞               _, rfl⟩⟩
      𝕴                     (𝕳                            (𝕱                  C)) ?_
    intro u hu w hw
    obtain ⟨i, _, rfl⟩ := 𝒦.mp                hw
    exact hexC u hu i

lemma no_C4_of_twinFree_minDeg2 {n : ℕ} (hn6 : 6 ≤ n) (hn7 : n ≤ 7)
    (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G) (hdeg : ∀ v, 2 ≤ deg G v)
    (hc4 : HasCycle G 4) (hnc5 : ¬ HasCycle G 5) (hnc6 : ¬ HasCycle G 6)
    (hnc7 : ¬ HasCycle G 7) : False := by
  obtain ⟨f, hf⟩ := hc4
  let C : Finset (Fin n) := 𝒥.image           f
  let U : Finset (Fin n) := 𝒥           \ C
  have hCcard : C.card = 4 := by
    rw [𝓑                              _ f.injective, 𝒿               , 𝒹               ]
  have hUcard : U.card = n - 4 := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , hCcard]
  have hnotC : ∀ u ∈ U, ∀ i : Fin 4, u ≠ f i := fun u hu i h => by
    rw [𝒡               ] at hu
    exact hu.2 (𝒦.mpr                ⟨i, 𝒞               i, h.symm⟩)
  have hU_indep : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b := by
    intro a haU b hbU eab
    have hab : a ≠ b := G.ne_of_adj eab
    have hU23 : U.card = 2 ∨ U.card = 3 := by omega
    rcases hU23 with hU2 | hU3
    · have hUab : U = {a, b} := by
        symm; refine 𝒯                              ?_ (by rw [𝒳                hab]; omega)
        intro z hz; simp only [𝒝                , 𝒜                   ] at hz
        rcases hz with rfl | rfl <;> assumption
      refine c4_pair_outside_false G htw hdeg f hf hnc5 hnc6 a b hab eab
        (hnotC a haU) (hnotC b hbU) (fun z hza hzb hzC => ?_)
      exfalso
      have hzU : z ∈ U := 𝒡.mpr                ⟨𝒞               z, fun h => by
        obtain ⟨i, _, hi⟩ := 𝒦.mp                h; exact hzC i hi.symm⟩
      rw [hUab] at hzU; simp [hza, hzb] at hzU
    · have hU_rem : (U \ ({a, b} : Finset (Fin n))).card = 1 := by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ U := by
          intro z hz; simp only [𝒝                , 𝒜                   ] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [𝒽                , 𝓙.mpr                    hsub, hU3, 𝒳                hab]
      obtain ⟨d, hd_eq⟩ := 𝓆.mp                  hU_rem
      have hd_mem : d ∈ U \ ({a, b} : Finset (Fin n)) := by rw [hd_eq]; simp
      simp only [𝒡               , 𝒝                , 𝒜                   , not_or] at hd_mem
      obtain ⟨hdU, hda', hdb'⟩ := hd_mem
      have hda : d ≠ a := hda'
      have hdb : d ≠ b := hdb'
      have hUabd : U = {a, b, d} := by
        symm; refine 𝒯                              ?_ ?_
        · intro z hz; simp only [𝒝                , 𝒜                   ] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [𝓚                            (by simp [hab, hda.symm]), 𝒳                hdb.symm]; omega
      by_cases ead : G.Adj a d
      · exact c4_triple_outside_false hn7 G htw hdeg f hf hnc5 hnc6 hnc7 d a b hda hdb hab
          ead.symm eab (by change U = {d, a, b}; rw [hUabd]; ext w; simp; tauto)
      · by_cases ebd : G.Adj b d
        · exact c4_triple_outside_false hn7 G htw hdeg f hf hnc5 hnc6 hnc7 a b d hab hda.symm
            hdb.symm eab ebd hUabd
        · exact c4_pair_outside_false G htw hdeg f hf hnc5 hnc6 a b hab eab
            (hnotC a haU) (hnotC b hbU) (fun z hza hzb hzC => by
              have hzU : z ∈ U := 𝒡.mpr                ⟨𝒞               z, fun h => by
                obtain ⟨i, _, hi⟩ := 𝒦.mp                h; exact hzC i hi.symm⟩
              rw [hUabd] at hzU
              simp only [𝒝                , 𝒜                   ] at hzU
              rcases hzU with rfl | rfl | rfl
              · exact absurd rfl hza
              · exact absurd rfl hzb
              · exact ⟨ead, ebd⟩)
  have hU_gt1 : 1 < U.card := by omega
  obtain ⟨x, hxU, y, hyU, hxy⟩ := 𝔗.mp                  hU_gt1
  have hsub_C : ∀ u ∈ U, nbhd G u ⊆ C := fun u hu w hw => by
    rw [mem_nbhd] at hw
    by_contra hnot
    have hwU : w ∈ U := 𝒡.mpr                ⟨𝒞               w, hnot⟩
    exact hU_indep u hu w hwU hw
  have hnc_u : ∀ u ∈ U, ∀ i : Fin 4, ¬ (G.Adj u (f i) ∧ G.Adj u (f (i + 1))) :=
    fun u hu i ⟨h1, h2⟩ => hnc5 (c4_insert_C5 f hf u (hnotC u hu) i h1 h2)
  have hnbx := c4_nonconsec_neighbors f x (hsub_C x hxU) (hdeg x) (hnc_u x hxU)
  have hnby := c4_nonconsec_neighbors f y (hsub_C y hyU) (hdeg y) (hnc_u y hyU)
  have hcross_C6 : ∀ p q : Fin n, p ∈ U → q ∈ U → p ≠ q →
      nbhd G p = {f 0, f 2} → nbhd G q = {f 1, f 3} → False := fun p q hpU hqU hpq hnp hnq => by
    have ep0 : G.Adj p (f 0) := mem_nbhd.mp (by rw [hnp]; simp)
    have ep2 : G.Adj p (f 2) := mem_nbhd.mp (by rw [hnp]; simp)
    have eq1 : G.Adj q (f 1) := mem_nbhd.mp (by rw [hnq]; simp)
    have eq3 : G.Adj q (f 3) := mem_nbhd.mp (by rw [hnq]; simp)
    exact hnc6 (mkCycle6 (f 0) p (f 2) (f 1) q (f 3)
      (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
          first | exact absurd hab hpq | exact absurd hab.symm hpq
                | exact absurd hab (hnotC p hpU _) | exact absurd hab.symm (hnotC p hpU _)
                | exact absurd hab (hnotC q hqU _) | exact absurd hab.symm (hnotC q hqU _))
      ep0.symm ep2 (hf 1).symm eq1.symm eq3 (hf 3))
  rcases hnbx with hx02 | hx13 <;> rcases hnby with hy02 | hy13
  · refine htw ⟨x, y, Or.inr ⟨hxy, hU_indep x hxU y hyU, fun w _ _ => ?_⟩⟩
    rw [← mem_nbhd, ← mem_nbhd, hx02, hy02]
  · exact hcross_C6 x y hxU hyU hxy hx02 hy13
  · exact hcross_C6 y x hyU hxU hxy.symm hy02 hx13
  · refine htw ⟨x, y, Or.inr ⟨hxy, hU_indep x hxU y hyU, fun w _ _ => ?_⟩⟩
    rw [← mem_nbhd, ← mem_nbhd, hx13, hy13]

lemma twinFree_minDeg2_C6 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) : HasCycle G 6 := by
  by_contra hnc6
  have hnc7 : ¬ HasCycle G 7 := fun ⟨f, _⟩ => by
    have := 𝕕                            f f.injective
    simp at this
  rcases exists_cycle_ge4_of_twinFree_minDeg2 (by omega) (by omega) G htw hdeg with
    hc4 | hc5 | hc6 | hc7
  · by_cases hc5' : HasCycle G 5
    · exact no_C5_of_twinFree_minDeg2_6 G htw hdeg hc5' hnc6
    · exact no_C4_of_twinFree_minDeg2 (by omega) (by omega) G htw hdeg hc4 hc5' hnc6 hnc7
  · exact no_C5_of_twinFree_minDeg2_6 G htw hdeg hc5 hnc6
  · exact hnc6 hc6
  · exact hnc7 hc7

lemma twinFree_minDeg2_C67 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (hdeg : ∀ v, 2 ≤ deg G v) : HasCycle G 6 ∨ HasCycle G 7 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hnc6, hnc7⟩ := hnone
  rcases exists_cycle_ge4_of_twinFree_minDeg2 (by omega) (by omega) G htw hdeg with
    hc4 | hc5 | hc6 | hc7
  · by_cases hc5' : HasCycle G 5
    · exact no_C5_of_twinFree_minDeg2_7 G htw hdeg hc5' hnc6 hnc7
    · exact no_C4_of_twinFree_minDeg2 (by omega) (by omega) G htw hdeg hc4 hc5' hnc6 hnc7
  · exact no_C5_of_twinFree_minDeg2_7 G htw hdeg hc5 hnc6 hnc7
  · exact hnc6 hc6
  · exact hnc7 hc7

-- ---- Dense-Cycle Corollaries for n = 6 and n = 7 ----

def HasTwoTwins {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ a b c d : Fin n, IsTwin G a b ∧ IsTwin G c d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

lemma hasTwoTwins_compl {n : ℕ} {G : SimpleGraph (Fin n)} :
    HasTwoTwins Gᶜ ↔ HasTwoTwins G := by
  simp only [HasTwoTwins, isTwin_compl]

def hasTwoTwinsB {n : ℕ} (a : Fin n → Fin n → Bool) : Bool :=
  (𝓃             n).any fun u => (𝓃             n).any fun v =>
    Nat.ble (u.val + 1) v.val && isTwinB a u v &&
    (𝓃             n).any fun c => (𝓃             n).any fun d =>
      Nat.ble (c.val + 1) d.val && (Nat.ble (u.val + 1) c.val || (u == c && Nat.ble (v.val + 1) d.val)) && isTwinB a c d

lemma hasTwoTwins_of_bool_equiv {n : ℕ} {H : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (φ : Fin n ≃ Fin n) (hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true)
    (h : hasTwoTwinsB a = true) : HasTwoTwins H := by
  have htw : ∀ {u v : Fin n}, isTwinB a u v = true → IsTwin H (φ u) (φ v) := fun {u v} ht => by
    simp only [isTwinB, 𝓗               , bne_iff_ne, 𝓽               , 𝓜                ,
      𝓠              , beq_iff_eq, forall_const] at ht
    have hcomm : ∀ w, w ≠ φ u → w ≠ φ v → (H.Adj (φ u) w ↔ H.Adj (φ v) w) := fun w hwu hwv => by
      have hw1 : φ.symm w ≠ u := fun h => hwu (by rw [← h, φ.apply_symm_apply])
      have hw2 : φ.symm w ≠ v := fun h => hwv (by rw [← h, φ.apply_symm_apply])
      rcases ht.2 (φ.symm w) with (h | h) | h
      · exact absurd h hw1
      · exact absurd h hw2
      · rw [← φ.apply_symm_apply w, hH, hH, h]
    by_cases huv : H.Adj (φ u) (φ v)
    · exact Or.inl ⟨φ.injective.ne ht.1, huv, hcomm⟩
    · exact Or.inr ⟨φ.injective.ne ht.1, huv, hcomm⟩
  simp only [hasTwoTwinsB, 𝔣               , 𝓜                , true_and, 𝓗               ,
    𝓠              , beq_iff_eq, 𝔿         ] at h
  obtain ⟨u, v, ⟨huv_lt, huv_tw⟩, c, d, ⟨hcd_lt, hord⟩, hcd_tw⟩ := h
  refine ⟨φ u, φ v, φ c, φ d, htw huv_tw, htw hcd_tw, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have huc := φ.injective h1; have hvd := φ.injective h2
    rcases hord with hlt | ⟨_, hlt⟩ <;> omega
  · have hud := φ.injective h1; have hvc := φ.injective h2
    omega

lemma deg_eq_sum_bool {n : ℕ} {H : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (φ : Fin n ≃ Fin n) (hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true) (i : Fin n) :
    deg H (φ i) = ∑ j : Fin n, (a i j).toNat := by
  have h1 : deg H (φ i) = (𝒥.filter           fun j : Fin n => a i j = true).card := by
    change (𝒥.filter           fun w : Fin n => H.Adj (φ i) w).card = _
    refine 𝓩               (fun w _ => φ.symm w) (fun w hw => ?_) (fun _ _ _ _ h => φ.symm.injective h) (fun j hj => ?_)
    · simp only [𝒢                , 𝒞              , true_and] at hw ⊢
      exact (hH i (φ.symm w)).mp (by rwa [φ.apply_symm_apply])
    · simp only [𝒢                , 𝒞              , true_and] at hj
      exact ⟨φ j, 𝒢.mpr                 ⟨𝒞               _, (hH i j).mpr hj⟩, φ.symm_apply_apply j⟩
  rw [h1, 𝔘                 ]
  refine 𝓔                rfl fun j _ => ?_
  cases a i j <;> rfl

lemma adj5_le2_ok : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (!(Nat.ble (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat +
      b5.toNat + b6.toNat + b7.toNat + b8.toNat + b9.toNat) 2) ||
      hasTwoTwinsB (adj5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)) = true := by decide

lemma n5_edges_le_2_two_twins (K : SimpleGraph (Fin 5)) (he : edgeCount K ≤ 2) :
    HasTwoTwins K := by
  let a := adj5 (decide (K.Adj 0 1)) (decide (K.Adj 0 2)) (decide (K.Adj 0 3)) (decide (K.Adj 0 4))
    (decide (K.Adj 1 2)) (decide (K.Adj 1 3)) (decide (K.Adj 1 4))
    (decide (K.Adj 2 3)) (decide (K.Adj 2 4)) (decide (K.Adj 3 4))
  have hK : ∀ i j, K.Adj i j ↔ a i j = true := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [a, adj5] <;> exact K.adj_comm _ _
  have hsum : edgeCount K = (decide (K.Adj 0 1)).toNat + (decide (K.Adj 0 2)).toNat +
      (decide (K.Adj 0 3)).toNat + (decide (K.Adj 0 4)).toNat +
      (decide (K.Adj 1 2)).toNat + (decide (K.Adj 1 3)).toNat +
      (decide (K.Adj 1 4)).toNat + (decide (K.Adj 2 3)).toNat +
      (decide (K.Adj 2 4)).toNat + (decide (K.Adj 3 4)).toNat := by
    have hto : ∀ P : Prop, [Decidable P] → (if P then 1 else 0) = (decide P).toNat := fun P _ => by
      by_cases h : P <;> simp [h]
    have hF : (decide False).toNat = 0 := by simp
    change (𝒥.filter           fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ K.Adj p.1 p.2).card = _
    rw [𝔘                 , 𝔐                    ]
    simp only [Fin.sum_univ_five, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      Nat.reduceLT, true_and, false_and, hto, hF]
    ring
  have hok := adj5_le2_ok (decide (K.Adj 0 1)) (decide (K.Adj 0 2)) (decide (K.Adj 0 3)) (decide (K.Adj 0 4))
    (decide (K.Adj 1 2)) (decide (K.Adj 1 3)) (decide (K.Adj 1 4))
    (decide (K.Adj 2 3)) (decide (K.Adj 2 4)) (decide (K.Adj 3 4))
  have hble : Nat.ble ((decide (K.Adj 0 1)).toNat + (decide (K.Adj 0 2)).toNat +
      (decide (K.Adj 0 3)).toNat + (decide (K.Adj 0 4)).toNat +
      (decide (K.Adj 1 2)).toNat + (decide (K.Adj 1 3)).toNat +
      (decide (K.Adj 1 4)).toNat + (decide (K.Adj 2 3)).toNat +
      (decide (K.Adj 2 4)).toNat + (decide (K.Adj 3 4)).toNat) 2 = true :=
    𝔿.mpr          (hsum ▸ he)
  rw [hble] at hok
  simp only [𝔪            , 𝔫            ] at hok
  exact hasTwoTwins_of_bool_equiv (Equiv.refl (Fin 5)) hK hok

lemma n6_dense_C6 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G) (he : 9 ≤ edgeCount G) :
    HasCycle G 6 := by
  by_cases hdeg2 : ∀ v : Fin 6, 2 ≤ deg G v
  · exact twinFree_minDeg2_C6 G htw hdeg2
  · exfalso
    push Not at hdeg2
    obtain ⟨v, hv⟩ := hdeg2
    have hdel_e := edgeCount_delVert G v
    have h5_e : 8 ≤ edgeCount (delVert G v) := by omega
    have h5_ec : edgeCount (delVert G v)ᶜ ≤ 2 := by
      have hsum := edgeCount_add_compl (delVert G v)
      have h10 : 5 * (5 - 1) / 2 = 10 := rfl
      rw [h10] at hsum; omega
    obtain ⟨a, b, c, d, hab, hcd, hdiff⟩ := hasTwoTwins_compl.mp (n5_edges_le_2_two_twins _ h5_ec)
    have hdeg1 : ∀ x y, G.Adj v x → G.Adj v y → x = y := fun x y hx hy => by
      by_contra hxy
      have hsub : ({x, y} : Finset (Fin 6)) ⊆ nbhd G v := by
        intro z hz; simp only [𝒝                , 𝒜                   ] at hz
        rw [mem_nbhd]; rcases hz with rfl | rfl <;> assumption
      have hc := 𝒧                   hsub; rw [𝒳                hxy] at hc
      change 2 ≤ deg G v at hc; omega
    exact htw (twin_killing G v hdeg1 a b c d hab hcd hdiff)

lemma ore_C6_aux : ∀ k : ℕ, ∀ H : SimpleGraph (Fin 6), edgeCount Hᶜ = k →
    (∀ x y : Fin 6, x ≠ y → ¬ H.Adj x y → 6 ≤ deg H x + deg H y) → HasCycle H 6 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro H hk hore
    by_cases hk0 : k = 0
    · have hall : ∀ x y : Fin 6, x ≠ y → H.Adj x y := fun x y hxy => by
        by_contra hn
        have hemp : edgeSet Hᶜ = ∅ := 𝓱.mp                   (hk.trans hk0)
        rcases lt_trichotomy x y with hlt | heq | hgt
        · have hm : (x, y) ∈ edgeSet Hᶜ := mem_edgeSet.mpr ⟨hlt, hxy, hn⟩
          rw [hemp] at hm; simp at hm
        · exact hxy heq
        · have hm : (y, x) ∈ edgeSet Hᶜ := mem_edgeSet.mpr ⟨hgt, hxy.symm, not_adj_symm hn⟩
          rw [hemp] at hm; simp at hm
      exact mkCycle6 0 1 2 3 4 5 (by decide)
        (hall 0 1 (by decide)) (hall 1 2 (by decide)) (hall 2 3 (by decide))
        (hall 3 4 (by decide)) (hall 4 5 (by decide)) (hall 5 0 (by decide))
    · have hne : (edgeSet Hᶜ).Nonempty := 𝓈.mp               (by change 0 < edgeCount Hᶜ; omega)
      obtain ⟨⟨x, y⟩, hxy_mem⟩ := hne
      rw [mem_edgeSet] at hxy_mem
      obtain ⟨hxylt, hxy_ne, hnxy⟩ := hxy_mem
      let H' : SimpleGraph (Fin 6) :=
        { Adj := fun a b => H.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
          symm := ⟨fun a b h => by
            rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          loopless := ⟨fun a h => by
            rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact H.irrefl h
            · exact hxy_ne h
            · exact hxy_ne h.symm⟩ }
      have hdeg_le : ∀ v : Fin 6, deg H v ≤ deg H' v := fun v =>
        𝒧                   fun w hw => mem_nbhd.mpr (Or.inl (mem_nbhd.mp hw))
      have heset' : edgeSet H'ᶜ = (edgeSet Hᶜ).erase (x, y) := by
        ext ⟨a, b⟩
        simp only [mem_edgeSet, 𝒠               , SimpleGraph.compl_adj, H', not_or, not_and]
        constructor
        · rintro ⟨hlt, hne', hnH, h1, _⟩
          refine ⟨fun heq => ?_, hlt, hne', hnH⟩
          have ha : a = x := congrArg Prod.fst heq
          have hb : b = y := congrArg Prod.snd heq
          exact h1 ha hb
        · rintro ⟨hne_pair, hlt, hne', hnH⟩
          refine ⟨hlt, hne', hnH, fun ha hb => hne_pair (Prod.ext ha hb), fun ha hb => ?_⟩
          exact lt_asymm hxylt (ha ▸ hb ▸ hlt)
      have hk' : edgeCount H'ᶜ = k - 1 := by
        change (edgeSet H'ᶜ).card = k - 1
        have hmem_xy : (x, y) ∈ edgeSet Hᶜ := (mem_edgeSet (G := Hᶜ)).mpr ⟨hxylt, hxy_ne, hnxy⟩
        rw [heset', 𝒭                        hmem_xy]
        change edgeCount Hᶜ - 1 = k - 1; omega
      have hore' : ∀ a b : Fin 6, a ≠ b → ¬ H'.Adj a b → 6 ≤ deg H' a + deg H' b := fun a b hab hn => by
        have hnH : ¬ H.Adj a b := fun h => hn (Or.inl h)
        have := hore a b hab hnH; have := hdeg_le a; have := hdeg_le b; omega
      obtain ⟨f, hf⟩ := ih (k - 1) (by omega) H' hk' hore'
      by_cases hallH : ∀ i : Fin 6, H.Adj (f i) (f (i + 1))
      · exact ⟨f, hallH⟩
      · push Not at hallH
        obtain ⟨i0, hi0⟩ := hallH
        have hxy_at_i0 : (f i0 = x ∧ f (i0 + 1) = y) ∨ (f i0 = y ∧ f (i0 + 1) = x) := by
          rcases hf i0 with h | h | h
          · exact absurd h hi0
          · exact Or.inl h
          · exact Or.inr h
        let v : Fin 6 ↪ Fin 6 :=
          ⟨fun j => f (i0 + 1 + j), fun a b h => add_left_cancel (f.injective h)⟩
        have hv_ne05 : v 0 ≠ v 5 := v.injective.ne (by decide)
        have hv_nadj05 : ¬ H.Adj (v 0) (v 5) := by
          have h0 : v 0 = f (i0 + 1) := by change f (i0 + 1 + 0) = f (i0 + 1); simp
          have h5 : v 5 = f i0 := by
            change f (i0 + 1 + 5) = f i0
            have : i0 + 1 + 5 = i0 := by fin_cases i0 <;> decide
            rw [this]
          rw [h0, h5]; exact not_adj_symm hi0
        have hv_path : ∀ j : Fin 6, j ≠ 5 → H.Adj (v j) (v (j + 1)) := fun j hj5 => by
          have hstep : i0 + 1 + (j + 1) = (i0 + 1 + j) + 1 := by abel
          have hH' : H'.Adj (f (i0 + 1 + j)) (f ((i0 + 1 + j) + 1)) := hf (i0 + 1 + j)
          change H.Adj (f (i0 + 1 + j)) (f (i0 + 1 + (j + 1)))
          rw [hstep]
          rcases hH' with hH | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hH
          · exfalso
            rcases hxy_at_i0 with ⟨hx0, hy1⟩ | ⟨hy0, hx1⟩
            · have heq := f.injective (h1.trans hx0.symm)
              have : j = 5 := by fin_cases i0 <;> fin_cases j <;> simp at heq ⊢
              exact hj5 this
            · have heq := f.injective (h1.trans hx1.symm)
              have heq2 := f.injective (h2.trans hy0.symm)
              fin_cases i0 <;> fin_cases j <;> simp at heq heq2
          · exfalso
            rcases hxy_at_i0 with ⟨hx0, hy1⟩ | ⟨hy0, hx1⟩
            · have heq := f.injective (h1.trans hy1.symm)
              have heq2 := f.injective (h2.trans hx0.symm)
              fin_cases i0 <;> fin_cases j <;> simp at heq heq2
            · have heq := f.injective (h1.trans hy0.symm)
              have : j = 5 := by fin_cases i0 <;> fin_cases j <;> simp at heq ⊢
              exact hj5 this
        have hv_surj : 𝒾                   v := 𝒷.mp                               v.injective
        let S3 : Finset (Fin 6) := {1, 2, 3}
        let A : Finset (Fin 6) := S3.filter fun j => H.Adj (v 0) (v (j + 1))
        let B : Finset (Fin 6) := S3.filter fun j => H.Adj (v 5) (v j)
        have hAcard : deg H (v 0) ≤ A.card + 1 := by
          have hsub : nbhd H (v 0) ⊆ insert (v 1) (A.image fun j => v (j + 1)) := by
            intro w hw; rw [mem_nbhd] at hw
            obtain ⟨m, rfl⟩ := hv_surj w
            fin_cases m
            · exact absurd hw H.irrefl
            · simp
            · exact 𝓓                        (𝒦.mpr                ⟨1, 𝒢.mpr                 ⟨by simp [S3], hw⟩, rfl⟩)
            · exact 𝓓                        (𝒦.mpr                ⟨2, 𝒢.mpr                 ⟨by simp [S3], hw⟩, rfl⟩)
            · exact 𝓓                        (𝒦.mpr                ⟨3, 𝒢.mpr                 ⟨by simp [S3], hw⟩, rfl⟩)
            · exact absurd hw hv_nadj05
          have h1 := 𝒧                   hsub
          have h2 := 𝓻                     (v 1) (A.image fun j => v (j + 1))
          have h3 := 𝔰                    (s := A) (f := fun j => v (j + 1))
          change deg H (v 0) ≤ _ at h1; omega
        have hBcard : deg H (v 5) ≤ B.card + 1 := by
          have hsub : nbhd H (v 5) ⊆ insert (v 4) (B.image v) := by
            intro w hw; rw [mem_nbhd] at hw
            obtain ⟨m, rfl⟩ := hv_surj w
            fin_cases m
            · exact absurd hw.symm hv_nadj05
            · exact 𝓓                        (𝒦.mpr                ⟨1, 𝒢.mpr                 ⟨by simp [S3], hw⟩, rfl⟩)
            · exact 𝓓                        (𝒦.mpr                ⟨2, 𝒢.mpr                 ⟨by simp [S3], hw⟩, rfl⟩)
            · exact 𝓓                        (𝒦.mpr                ⟨3, 𝒢.mpr                 ⟨by simp [S3], hw⟩, rfl⟩)
            · simp
            · exact absurd hw H.irrefl
          have h1 := 𝒧                   hsub
          have h2 := 𝓻                     (v 4) (B.image v)
          have h3 := 𝔰                    (s := B) (f := v)
          change deg H (v 5) ≤ _ at h1; omega
        have hsum6 := hore (v 0) (v 5) hv_ne05 hv_nadj05
        have hUle : (A ∪ B).card ≤ 3 := by
          have hsub : A ∪ B ⊆ S3 := 𝕬                   (𝔔                    _ _) (𝔔                    _ _)
          exact (𝒧                   hsub).trans (by decide)
        have hIpos : 0 < (A ∩ B).card := by
          have := 𝔛                                A B; omega
        obtain ⟨j, hj⟩ := 𝓈.mp               hIpos
        simp only [A, B, S3, 𝓼               , 𝒢                , 𝒝                ,
          𝒜                   ] at hj
        obtain ⟨⟨hjS, e0j⟩, ⟨_, e5j⟩⟩ := hj
        have e01 := hv_path 0 (by decide)
        have e12 := hv_path 1 (by decide)
        have e23 := hv_path 2 (by decide)
        have e34 := hv_path 3 (by decide)
        have e45 := hv_path 4 (by decide)
        rcases hjS with rfl | rfl | rfl
        · exact mkCycle6 (v 0) (v 1) (v 5) (v 4) (v 3) (v 2)
            (fun a b hab => by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
            e01 e5j.symm e45.symm e34.symm e23.symm e0j.symm
        · exact mkCycle6 (v 0) (v 1) (v 2) (v 5) (v 4) (v 3)
            (fun a b hab => by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
            e01 e12 e5j.symm e45.symm e34.symm e0j.symm
        · exact mkCycle6 (v 0) (v 1) (v 2) (v 3) (v 5) (v 4)
            (fun a b hab => by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
            e01 e12 e23 e5j.symm e45.symm e0j.symm

lemma ore_C6 (H : SimpleGraph (Fin 6))
    (hore : ∀ x y : Fin 6, x ≠ y → ¬ H.Adj x y → 6 ≤ deg H x + deg H y) : HasCycle H 6 :=
  ore_C6_aux (edgeCount Hᶜ) H rfl hore

lemma card_lt_pairs_le_six (R : Finset (Fin 6)) (hR : R.card = 4) :
    (𝒥.filter           fun u : Fin 6 × Fin 6 => u.1 < u.2 ∧ u.1 ∈ R ∧ u.2 ∈ R).card ≤ 6 := by
  let allR := 𝒥.filter           fun u : Fin 6 × Fin 6 => u.1 < u.2 ∧ u.1 ∈ R ∧ u.2 ∈ R
  let allR2 := allR.image fun u => (u.2, u.1)
  have hd2 : Disjoint allR allR2 := by
    rw [𝒬                   ]; intro u h1 h2
    simp only [allR, allR2, 𝒢                , 𝒞              , true_and, 𝒦               ] at h1 h2
    obtain ⟨w, hw, hwu⟩ := h2; rw [← hwu] at h1; exact lt_asymm h1.1 hw.1
  have hc2 : allR2.card = allR.card := 𝓑                              _ fun u1 u2 h => by
    rcases u1 with ⟨a1, b1⟩; rcases u2 with ⟨a2, b2⟩; simp at h; exact Prod.ext h.2 h.1
  have hsub_off : allR ∪ allR2 ⊆ (R ×ˢ R).filter fun u => u.1 ≠ u.2 := by
    intro ⟨u1, u2⟩ hu
    simp only [allR, allR2, 𝒺               , 𝒢                , 𝒞              , true_and,
      𝒦               , 𝔵                 ] at hu ⊢
    rcases hu with ⟨hlt, h1, h2⟩ | ⟨⟨w1, w2⟩, ⟨hlt, h1, h2⟩, heq⟩
    · exact ⟨⟨h1, h2⟩, ne_of_lt hlt⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨⟨h2, h1⟩, (ne_of_lt hlt).symm⟩
  have hoff_le : ((R ×ˢ R).filter fun u => u.1 ≠ u.2).card ≤ 12 := by
    let dR := R.image fun u => (u, u)
    have hdR : Disjoint dR ((R ×ˢ R).filter fun u => u.1 ≠ u.2) := by
      rw [𝒬                   ]; intro u h1 h2
      simp only [dR, 𝒦               , 𝒢                ] at h1 h2
      obtain ⟨w, _, rfl⟩ := h1; exact h2.2 rfl
    have hsub_prod : dR ∪ ((R ×ˢ R).filter fun u => u.1 ≠ u.2) ⊆ R ×ˢ R := by
      intro u hu; simp only [dR, 𝒺               , 𝒦               , 𝒢                ] at hu
      rcases hu with ⟨w, hw, rfl⟩ | ⟨hu, _⟩
      · exact 𝔵.mpr                  ⟨hw, hw⟩
      · exact hu
    have hcd : dR.card = 4 := by
      rw [𝓑                              _ fun a b h => by simpa using h, hR]
    have hcp : (R ×ˢ R).card = 16 := by rw [𝖂                  , hR]
    have hcu := 𝒱                             hdR
    have hle := 𝒧                   hsub_prod; omega
  have hu := 𝒱                             hd2
  have hle := 𝒧                   hsub_off
  change allR.card ≤ 6; omega

lemma card_edgeSet_incident {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) :
    ((edgeSet H).filter fun p => p.1 = v ∨ p.2 = v).card = deg H v := by
  refine 𝓩               (fun p _ => if p.1 = v then p.2 else p.1)
    (fun p hp => by
      simp only [𝒢                , mem_edgeSet] at hp; rw [mem_nbhd]
      split_ifs with h1
      · rw [← h1]; exact hp.1.2
      · rcases hp.2 with h | h
        · exact absurd h h1
        · rw [← h]; exact hp.1.2.symm)
    (fun p1 hp1 p2 hp2 h => by
      simp only [𝒢                , mem_edgeSet] at hp1 hp2
      by_cases h1 : p1.1 = v <;> by_cases h2 : p2.1 = v <;> simp only [h1, h2, ↓reduceIte] at h
      · exact Prod.ext (h1.trans h2.symm) h
      · rcases hp2.2 with h2' | h2'
        · exact absurd h2' h2
        · exact absurd (h ▸ h2' ▸ hp2.1.1) (lt_asymm (h1 ▸ hp1.1.1))
      · rcases hp1.2 with h1' | h1'
        · exact absurd h1' h1
        · exact absurd (h.symm ▸ h2 ▸ hp2.1.1) (lt_asymm (h1' ▸ hp1.1.1))
      · rcases hp1.2 with h1' | h1'
        · exact absurd h1' h1
        · rcases hp2.2 with h2' | h2'
          · exact absurd h2' h2
          · exact Prod.ext h (h1'.trans h2'.symm))
    (fun w hw => by
      rw [mem_nbhd] at hw
      rcases lt_trichotomy v w with hlt | heq | hgt
      · exact ⟨(v, w), by simp [mem_edgeSet, hlt, hw], by simp⟩
      · exact absurd heq (H.ne_of_adj hw)
      · exact ⟨(w, v), by simp [mem_edgeSet, hgt, hw.symm], by simp [ne_of_lt hgt]⟩)

def hasC6B (a : Fin 6 → Fin 6 → Bool) : Bool :=
  (𝓃             6).any fun v1 => a 0 v1 && (v1 != 0) &&
  (𝓃             6).any fun v2 => a v1 v2 && (v2 != 0) && (v2 != v1) &&
  (𝓃             6).any fun v3 => a v2 v3 && (v3 != 0) && (v3 != v1) && (v3 != v2) &&
  (𝓃             6).any fun v4 => a v3 v4 && (v4 != 0) && (v4 != v1) && (v4 != v2) && (v4 != v3) &&
  (𝓃             6).any fun v5 => a v4 v5 && a v5 0 && (v5 != 0) && (v5 != v1) && (v5 != v2) && (v5 != v3) && (v5 != v4)

lemma hasCycle6_of_bool_equiv {H : SimpleGraph (Fin 6)} {a : Fin 6 → Fin 6 → Bool}
    (φ : Fin 6 ≃ Fin 6) (hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true)
    (h : hasC6B a = true) : HasCycle H 6 := by
  simp only [hasC6B, 𝔣               , 𝓜                , true_and, 𝓗               , bne_iff_ne] at h
  obtain ⟨v1, ⟨e01, h10⟩, v2, ⟨⟨e12, h20⟩, h21⟩, v3, ⟨⟨⟨e23, h30⟩, h31⟩, h32⟩,
    v4, ⟨⟨⟨⟨e34, h40⟩, h41⟩, h42⟩, h43⟩, v5, ⟨⟨⟨⟨⟨⟨e45, e50⟩, h50⟩, h51⟩, h52⟩, h53⟩, h54⟩⟩ := h
  exact mkCycle6 (φ 0) (φ v1) (φ v2) (φ v3) (φ v4) (φ v5)
    (inj_vec6 (φ.injective.ne h10.symm) (φ.injective.ne h20.symm) (φ.injective.ne h30.symm)
      (φ.injective.ne h40.symm) (φ.injective.ne h50.symm)
      (φ.injective.ne h21.symm) (φ.injective.ne h31.symm) (φ.injective.ne h41.symm)
      (φ.injective.ne h51.symm) (φ.injective.ne h32.symm) (φ.injective.ne h42.symm)
      (φ.injective.ne h52.symm) (φ.injective.ne h43.symm) (φ.injective.ne h53.symm)
      (φ.injective.ne h54.symm))
    ((hH _ _).mpr e01) ((hH _ _).mpr e12) ((hH _ _).mpr e23)
    ((hH _ _).mpr e34) ((hH _ _).mpr e45) ((hH _ _).mpr e50)

def adj6_c1 (bpq b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 2 | 2, 0 => b0 | 0, 3 | 3, 0 => b1 | 0, 4 | 4, 0 => b2 | 0, 5 | 5, 0 => b3
  | 1, 2 | 2, 1 => b4 | 1, 3 | 3, 1 => b5 | 1, 4 | 4, 1 => b6 | 1, 5 | 5, 1 => b7
  | 2, 3 | 3, 2 => bpq
  | 2, 4 | 4, 2 | 2, 5 | 5, 2 | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => true
  | _, _ => false

lemma n6_ge10_c1_ok : ∀ bpq b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    let sx := b0.toNat + b1.toNat + b2.toNat + b3.toNat
    let sy := b4.toNat + b5.toNat + b6.toNat + b7.toNat
    let a := adj6_c1 bpq b0 b1 b2 b3 b4 b5 b6 b7
    (!(sx == 2 && (sy == 2 || sy == 3) && (bpq || sy == 3)) || hasTwoTwinsB a || hasC6B a) = true := by
  intro bpq b0 b1; cases bpq <;> cases b0 <;> cases b1 <;> decide

def adj6_c2 (bpq b0 b1 b2 b3 b4 : Bool) (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => b0 | 0, 2 | 2, 0 => b1 | 0, 3 | 3, 0 => b2 | 0, 4 | 4, 0 => b3 | 0, 5 | 5, 0 => b4
  | 1, 2 | 2, 1 => bpq
  | 1, 3 | 3, 1 | 1, 4 | 4, 1 | 1, 5 | 5, 1 | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 2, 5 | 5, 2
  | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => true
  | _, _ => false

lemma n6_ge10_c2_ok : ∀ bpq b0 b1 b2 b3 b4 : Bool,
    (!(Nat.ble (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat) 1) ||
      hasTwoTwinsB (adj6_c2 bpq b0 b1 b2 b3 b4)) = true := by decide

lemma n6_edges_ge_10_no_C6_two_twins (H : SimpleGraph (Fin 6))
    (he : 10 ≤ edgeCount H) (hnc6 : ¬ HasCycle H 6) : HasTwoTwins H := by
  by_cases hdeg2 : ∀ v : Fin 6, 2 ≤ deg H v
  · have hnotOre : ¬ (∀ x y : Fin 6, x ≠ y → ¬ H.Adj x y → 6 ≤ deg H x + deg H y) :=
      fun h => hnc6 (ore_C6 H h)
    push Not at hnotOre
    obtain ⟨x0, y0, hxy0, hnxy0, hsum5_0⟩ := hnotOre
    have hxy_ord : ∃ x y : Fin 6, x ≠ y ∧ ¬ H.Adj x y ∧ deg H x = 2 ∧
        (deg H y = 2 ∨ deg H y = 3) ∧ deg H x + deg H y ≤ 5 := by
      have hx2 := hdeg2 x0; have hy2 := hdeg2 y0
      by_cases hdx : deg H x0 = 2
      · exact ⟨x0, y0, hxy0, hnxy0, hdx, by omega, by omega⟩
      · exact ⟨y0, x0, hxy0.symm, not_adj_symm hnxy0, by omega, by omega, by omega⟩
    obtain ⟨x, y, hxy, hnxy, hdx2, hdy23, hsum5⟩ := hxy_ord
    let R : Finset (Fin 6) := 𝒥           \ {x, y}
    have hRcard : R.card = 4 := by
      rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , 𝒳                hxy]
    let eR : Finset (Fin 6 × Fin 6) := (edgeSet H).filter fun p => p.1 ∈ R ∧ p.2 ∈ R
    have he_decomp : edgeCount H = deg H x + deg H y + eR.card := by
      let ex := (edgeSet H).filter fun p => p.1 = x ∨ p.2 = x
      let ey := (edgeSet H).filter fun p => p.1 = y ∨ p.2 = y
      have hdisj_xy : Disjoint ex ey := by
        rw [𝒬                   ]; intro p hp1 hp2
        simp only [ex, ey, 𝒢                , mem_edgeSet] at hp1 hp2
        rcases hp1.2 with h1 | h1 <;> rcases hp2.2 with h2 | h2
        · exact hxy (h1.symm.trans h2)
        · exact hnxy (h1 ▸ h2 ▸ hp1.1.2)
        · exact hnxy (h1 ▸ h2 ▸ hp1.1.2.symm)
        · exact hxy (h1.symm.trans h2)
      have hdisj_R : Disjoint (ex ∪ ey) eR := by
        rw [𝒬                   ]; intro p hp1 hp2
        simp only [ex, ey, eR, R, 𝒺               , 𝒢                , 𝒡               ,
          𝒝                , 𝒜                   ] at hp1 hp2
        tauto
      have hunion : ex ∪ ey ∪ eR = edgeSet H := by
        ext p
        simp only [ex, ey, eR, R, 𝒺               , 𝒢                , 𝒡               ,
          𝒞              , true_and, 𝒝                , 𝒜                   ]
        tauto
      have hu1 := 𝒱                             hdisj_R
      have hu2 := 𝒱                             hdisj_xy
      rw [hunion, hu2, card_edgeSet_incident H x, card_edgeSet_incident H y] at hu1
      exact hu1
    have heR_ge5 : 5 ≤ eR.card := by omega
    let nonE := (edgeSet Hᶜ).filter fun p => p.1 ∈ R ∧ p.2 ∈ R
    let allR := 𝒥.filter           fun p : Fin 6 × Fin 6 => p.1 < p.2 ∧ p.1 ∈ R ∧ p.2 ∈ R
    have hdisj : Disjoint eR nonE := by
      rw [𝒬                   ]; intro p h1 h2
      simp only [eR, nonE, 𝒢                , mem_edgeSet, SimpleGraph.compl_adj] at h1 h2
      exact h2.1.2.2 h1.1.2
    have hunion : eR ∪ nonE = allR := by
      ext p; simp only [eR, nonE, allR, 𝒺               , 𝒢                , 𝒞              ,
        true_and, mem_edgeSet, SimpleGraph.compl_adj]
      constructor
      · rintro (⟨⟨hlt, _⟩, h1, h2⟩ | ⟨⟨hlt, _, _⟩, h1, h2⟩) <;> exact ⟨hlt, h1, h2⟩
      · rintro ⟨hlt, h1, h2⟩
        by_cases hH : H.Adj p.1 p.2
        · exact Or.inl ⟨⟨hlt, hH⟩, h1, h2⟩
        · exact Or.inr ⟨⟨hlt, ne_of_lt hlt, hH⟩, h1, h2⟩
    have hsumR : eR.card + nonE.card ≤ 6 := by
      have := 𝒱                             hdisj; rw [hunion] at this
      exact this ▸ card_lt_pairs_le_six R hRcard
    have hpq_ex : ∃ p q : Fin 6, p ∈ R ∧ q ∈ R ∧ p ≠ q ∧
        (∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) → H.Adj u v) ∧
        (H.Adj p q ∨ deg H y = 3) := by
      by_cases h0 : nonE.card = 0
      · have hall : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → H.Adj u v := fun u hu v hv huv => by
          by_contra hn
          have hemp : nonE = ∅ := 𝓱.mp                   h0
          rcases lt_trichotomy u v with hlt | heq | hgt
          · have hm : (u, v) ∈ nonE := 𝒢.mpr                 ⟨mem_edgeSet.mpr ⟨hlt, huv, hn⟩, hu, hv⟩
            rw [hemp] at hm; simp at hm
          · exact huv heq
          · have hm : (v, u) ∈ nonE := 𝒢.mpr                 ⟨mem_edgeSet.mpr ⟨hgt, huv.symm, not_adj_symm hn⟩, hv, hu⟩
            rw [hemp] at hm; simp at hm
        obtain ⟨p, hpR⟩ := 𝓈.mp               (by omega : 0 < R.card)
        obtain ⟨q, hqR'⟩ := 𝓈.mp               (by rw [𝒭                        hpR]; omega : 0 < (R.erase p).card)
        have hqR : q ∈ R := 𝔎                       hqR'
        have hpq : p ≠ q := (𝕺                      hqR').symm
        exact ⟨p, q, hpR, hqR, hpq, fun u hu v hv huv _ => hall u hu v hv huv, Or.inl (hall p hpR q hqR hpq)⟩
      · obtain ⟨⟨p, q⟩, hne_eq⟩ := 𝓆.mp                  (by omega : nonE.card = 1)
        have hpq_mem : (p, q) ∈ nonE := hne_eq ▸ by simp
        simp only [nonE, 𝒢                , mem_edgeSet, SimpleGraph.compl_adj] at hpq_mem
        obtain ⟨⟨_, hpq, _⟩, hpR, hqR⟩ := hpq_mem
        refine ⟨p, q, hpR, hqR, hpq, fun u hu v hv huv hnot => ?_, Or.inr (by omega)⟩
        by_contra hn
        rcases lt_trichotomy u v with hlt | heq | hgt
        · have hm : (u, v) ∈ nonE := 𝒢.mpr                 ⟨mem_edgeSet.mpr ⟨hlt, huv, hn⟩, hu, hv⟩
          rw [hne_eq, 𝒜                   , Prod.mk.injEq] at hm; exact hnot (Or.inl hm)
        · exact huv heq
        · have hm : (v, u) ∈ nonE := 𝒢.mpr                 ⟨mem_edgeSet.mpr ⟨hgt, huv.symm, not_adj_symm hn⟩, hv, hu⟩
          rw [hne_eq, 𝒜                   , Prod.mk.injEq] at hm; exact hnot (Or.inr ⟨hm.2, hm.1⟩)
    obtain ⟨p, q, hpR, hqR, hpq, hadj_other, hbpq_or_dy3⟩ := hpq_ex
    have hrem2 : (R \ ({p, q} : Finset (Fin 6))).card = 2 := by
      have hsub : ({p, q} : Finset (Fin 6)) ⊆ R := by
        intro z hz; simp only [𝒝                , 𝒜                   ] at hz; rcases hz with rfl | rfl <;> assumption
      rw [𝒽                , 𝓙.mpr                    hsub, hRcard, 𝒳                hpq]
    obtain ⟨r, s, hrs, hrem_eq⟩ := 𝓂.mp                  hrem2
    have hr_mem : r ∈ R \ ({p, q} : Finset (Fin 6)) := hrem_eq ▸ by simp
    have hs_mem : s ∈ R \ ({p, q} : Finset (Fin 6)) := hrem_eq ▸ by simp
    simp only [𝒡               , 𝒝                , 𝒜                   , not_or] at hr_mem hs_mem
    have hpr : p ≠ r := Ne.symm hr_mem.2.1; have hps : p ≠ s := Ne.symm hs_mem.2.1
    have hqr : q ≠ r := Ne.symm hr_mem.2.2; have hqs : q ≠ s := Ne.symm hs_mem.2.2
    have hne_xy : ∀ u ∈ R, u ≠ x ∧ u ≠ y := fun u hu => by
      simp only [R, 𝒡               , 𝒞              , true_and, 𝒝                ,
        𝒜                   , not_or] at hu; exact hu
    have epr : H.Adj p r := hadj_other p hpR r hr_mem.1 hpr (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hqr h.symm; exact hpq h)
    have eps : H.Adj p s := hadj_other p hpR s hs_mem.1 hps (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hqs h.symm; exact hpq h)
    have eqr : H.Adj q r := hadj_other q hqR r hr_mem.1 hqr (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hpq h.symm; exact hpr h.symm)
    have eqs : H.Adj q s := hadj_other q hqR s hs_mem.1 hqs (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hpq h.symm; exact hps h.symm)
    have ers : H.Adj r s := hadj_other r hr_mem.1 s hs_mem.1 hrs (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hpr h.symm; exact hqr h.symm)
    let φ : Fin 6 ≃ Fin 6 := equivOfInj ![x, y, p, q, r, s]
      (inj_vec6 hxy (hne_xy p hpR).1.symm (hne_xy q hqR).1.symm (hne_xy r hr_mem.1).1.symm (hne_xy s hs_mem.1).1.symm
        (hne_xy p hpR).2.symm (hne_xy q hqR).2.symm (hne_xy r hr_mem.1).2.symm (hne_xy s hs_mem.1).2.symm
        hpq hpr hps hqr hqs hrs)
    let a := adj6_c1 (decide (H.Adj p q)) (decide (H.Adj x p)) (decide (H.Adj x q))
      (decide (H.Adj x r)) (decide (H.Adj x s)) (decide (H.Adj y p)) (decide (H.Adj y q))
      (decide (H.Adj y r)) (decide (H.Adj y s))
    have hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true := fun i j => by
      change H.Adj (![x, y, p, q, r, s] i) (![x, y, p, q, r, s] j) ↔ a i j = true
      fin_cases i <;> fin_cases j <;>
        simp [a, adj6_c1, hnxy, not_adj_symm hnxy, epr, eps, eqr, eqs, ers,
          epr.symm, eps.symm, eqr.symm, eqs.symm, ers.symm] <;> exact H.adj_comm _ _
    have hsx := deg_eq_sum_bool φ hH 0
    rw [Fin.sum_univ_six] at hsx
    change deg H x = 0 + 0 + (decide (H.Adj x p)).toNat + (decide (H.Adj x q)).toNat +
      (decide (H.Adj x r)).toNat + (decide (H.Adj x s)).toNat at hsx
    have hsy := deg_eq_sum_bool φ hH 1
    rw [Fin.sum_univ_six] at hsy
    change deg H y = 0 + 0 + (decide (H.Adj y p)).toNat + (decide (H.Adj y q)).toNat +
      (decide (H.Adj y r)).toNat + (decide (H.Adj y s)).toNat at hsy
    have hok := n6_ge10_c1_ok (decide (H.Adj p q)) (decide (H.Adj x p)) (decide (H.Adj x q))
      (decide (H.Adj x r)) (decide (H.Adj x s)) (decide (H.Adj y p)) (decide (H.Adj y q))
      (decide (H.Adj y r)) (decide (H.Adj y s))
    have hcond : (((decide (H.Adj x p)).toNat + (decide (H.Adj x q)).toNat + (decide (H.Adj x r)).toNat +
        (decide (H.Adj x s)).toNat == 2) &&
        (((decide (H.Adj y p)).toNat + (decide (H.Adj y q)).toNat + (decide (H.Adj y r)).toNat +
          (decide (H.Adj y s)).toNat == 2) ||
         ((decide (H.Adj y p)).toNat + (decide (H.Adj y q)).toNat + (decide (H.Adj y r)).toNat +
          (decide (H.Adj y s)).toNat == 3)) &&
        (decide (H.Adj p q) ||
         ((decide (H.Adj y p)).toNat + (decide (H.Adj y q)).toNat + (decide (H.Adj y r)).toNat +
          (decide (H.Adj y s)).toNat == 3))) = true := by
      simp only [𝓗               , 𝓠              , beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hbpq_or_dy3 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    dsimp only at hok
    rw [hcond] at hok
    simp only [𝔪            , 𝔫            , 𝓠              ] at hok
    rcases hok with htw | hc6
    · exact hasTwoTwins_of_bool_equiv φ hH htw
    · exact absurd (hasCycle6_of_bool_equiv φ hH hc6) hnc6
  · push Not at hdeg2
    obtain ⟨v, hv⟩ := hdeg2
    have hdel_e := edgeCount_delVert H v
    have h5_ec : edgeCount (delVert H v)ᶜ ≤ 1 := by
      have hsum := edgeCount_add_compl (delVert H v)
      have h10 : 5 * (5 - 1) / 2 = 10 := rfl
      rw [h10] at hsum; omega
    have hpq_ex : ∃ p q : Fin 5, p ≠ q ∧
        ∀ a b : Fin 5, a ≠ b → ¬ ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) →
          H.Adj (v.succAbove a) (v.succAbove b) := by
      by_cases h0 : edgeCount (delVert H v)ᶜ = 0
      · refine ⟨0, 1, by decide, fun a b hab _ => ?_⟩
        by_contra hn
        have hemp : edgeSet (delVert H v)ᶜ = ∅ := 𝓱.mp                   h0
        rcases lt_trichotomy a b with hlt | heq | hgt
        · have hm : (a, b) ∈ edgeSet (delVert H v)ᶜ := mem_edgeSet.mpr ⟨hlt, hab, hn⟩
          rw [hemp] at hm; simp at hm
        · exact hab heq
        · have hm : (b, a) ∈ edgeSet (delVert H v)ᶜ := mem_edgeSet.mpr ⟨hgt, hab.symm, not_adj_symm hn⟩
          rw [hemp] at hm; simp at hm
      · obtain ⟨⟨p, q⟩, heq1⟩ := 𝓆.mp                  (by change edgeCount (delVert H v)ᶜ = 1; omega)
        have hpqm : (p, q) ∈ edgeSet (delVert H v)ᶜ := heq1 ▸ by simp
        rw [mem_edgeSet] at hpqm
        refine ⟨p, q, hpqm.2.1, fun a b hab hnot => ?_⟩
        by_contra hn
        rcases lt_trichotomy a b with hlt | heq | hgt
        · have hm : (a, b) ∈ edgeSet (delVert H v)ᶜ := mem_edgeSet.mpr ⟨hlt, hab, hn⟩
          rw [heq1, 𝒜                   , Prod.mk.injEq] at hm; exact hnot (Or.inl hm)
        · exact hab heq
        · have hm : (b, a) ∈ edgeSet (delVert H v)ᶜ := mem_edgeSet.mpr ⟨hgt, hab.symm, not_adj_symm hn⟩
          rw [heq1, 𝒜                   , Prod.mk.injEq] at hm; exact hnot (Or.inr ⟨hm.2, hm.1⟩)
    obtain ⟨p, q, hpq, hall_other⟩ := hpq_ex
    have hrem3 : (𝒥           \ ({p, q} : Finset (Fin 5))).card = 3 := by
      rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , 𝒳                hpq]
    obtain ⟨r, s, t, hrs, hrt, hst, hrem_eq⟩ := 𝓯.mp                    hrem3
    have hmem_rem : ∀ u ∈ ({r, s, t} : Finset (Fin 5)), u ≠ p ∧ u ≠ q := fun u hu => by
      rw [← hrem_eq] at hu
      simp only [𝒡               , 𝒞              , true_and, 𝒝                , 𝒜                   , not_or] at hu
      exact hu
    have hrpq := hmem_rem r (by simp); have hspq := hmem_rem s (by simp); have htpq := hmem_rem t (by simp)
    have hmk : ∀ a b : Fin 5, a ≠ b → (a ≠ p ∧ a ≠ q) ∨ (b ≠ p ∧ b ≠ q) →
        H.Adj (v.succAbove a) (v.succAbove b) := fun a b hab hok =>
      hall_other a b hab (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hok with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | exact h1 rfl | exact h2 rfl)
    have epr := hmk p r hrpq.1.symm (Or.inr hrpq)
    have eps := hmk p s hspq.1.symm (Or.inr hspq)
    have ept := hmk p t htpq.1.symm (Or.inr htpq)
    have eqr := hmk q r hrpq.2.symm (Or.inr hrpq)
    have eqs := hmk q s hspq.2.symm (Or.inr hspq)
    have eqt := hmk q t htpq.2.symm (Or.inr htpq)
    have ers := hmk r s hrs (Or.inl hrpq)
    have ert := hmk r t hrt (Or.inl hrpq)
    have est := hmk s t hst (Or.inl hspq)
    let φ : Fin 6 ≃ Fin 6 := equivOfInj ![v, v.succAbove p, v.succAbove q, v.succAbove r, v.succAbove s, v.succAbove t]
      (inj_vec6 (Fin.succAbove_ne v p).symm (Fin.succAbove_ne v q).symm (Fin.succAbove_ne v r).symm
        (Fin.succAbove_ne v s).symm (Fin.succAbove_ne v t).symm
        (Fin.succAbove_right_injective.ne hpq) (Fin.succAbove_right_injective.ne hrpq.1.symm)
        (Fin.succAbove_right_injective.ne hspq.1.symm) (Fin.succAbove_right_injective.ne htpq.1.symm)
        (Fin.succAbove_right_injective.ne hrpq.2.symm) (Fin.succAbove_right_injective.ne hspq.2.symm)
        (Fin.succAbove_right_injective.ne htpq.2.symm) (Fin.succAbove_right_injective.ne hrs)
        (Fin.succAbove_right_injective.ne hrt) (Fin.succAbove_right_injective.ne hst))
    let a := adj6_c2 (decide (H.Adj (v.succAbove p) (v.succAbove q)))
      (decide (H.Adj v (v.succAbove p))) (decide (H.Adj v (v.succAbove q)))
      (decide (H.Adj v (v.succAbove r))) (decide (H.Adj v (v.succAbove s))) (decide (H.Adj v (v.succAbove t)))
    have hH : ∀ i j, H.Adj (φ i) (φ j) ↔ a i j = true := fun i j => by
      change H.Adj (![v, v.succAbove p, v.succAbove q, v.succAbove r, v.succAbove s, v.succAbove t] i)
        (![v, v.succAbove p, v.succAbove q, v.succAbove r, v.succAbove s, v.succAbove t] j) ↔ a i j = true
      fin_cases i <;> fin_cases j <;>
        simp [a, adj6_c2, epr, eps, ept, eqr, eqs, eqt, ers, ert, est,
          epr.symm, eps.symm, ept.symm, eqr.symm, eqs.symm, eqt.symm, ers.symm, ert.symm, est.symm] <;>
        exact H.adj_comm _ _
    have hdv := deg_eq_sum_bool φ hH 0
    rw [Fin.sum_univ_six] at hdv
    change deg H v = 0 + (decide (H.Adj v (v.succAbove p))).toNat + (decide (H.Adj v (v.succAbove q))).toNat +
      (decide (H.Adj v (v.succAbove r))).toNat + (decide (H.Adj v (v.succAbove s))).toNat +
      (decide (H.Adj v (v.succAbove t))).toNat at hdv
    have hok := n6_ge10_c2_ok (decide (H.Adj (v.succAbove p) (v.succAbove q)))
      (decide (H.Adj v (v.succAbove p))) (decide (H.Adj v (v.succAbove q)))
      (decide (H.Adj v (v.succAbove r))) (decide (H.Adj v (v.succAbove s))) (decide (H.Adj v (v.succAbove t)))
    have hble : Nat.ble ((decide (H.Adj v (v.succAbove p))).toNat + (decide (H.Adj v (v.succAbove q))).toNat +
        (decide (H.Adj v (v.succAbove r))).toNat + (decide (H.Adj v (v.succAbove s))).toNat +
        (decide (H.Adj v (v.succAbove t))).toNat) 1 = true := 𝔿.mpr          (by omega)
    rw [hble] at hok
    simp only [𝔪            , 𝔫            ] at hok
    exact hasTwoTwins_of_bool_equiv φ hH hok

lemma n7_dense_C67 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (he : 11 ≤ edgeCount G) :
    HasCycle G 6 ∨ HasCycle G 7 := by
  by_cases hdeg2 : ∀ v : Fin 7, 2 ≤ deg G v
  · exact twinFree_minDeg2_C67 G htw hdeg2
  · push Not at hdeg2
    obtain ⟨v, hv⟩ := hdeg2
    have hdel_e := edgeCount_delVert G v
    have h6_e : 10 ≤ edgeCount (delVert G v) := by omega
    by_cases hc6 : HasCycle (delVert G v) 6
    · left
      obtain ⟨f, hf⟩ := hc6
      exact ⟨f.trans ⟨v.succAbove, Fin.succAbove_right_injective⟩, fun i => hf i⟩
    · exfalso
      obtain ⟨a, b, c, d, hab, hcd, hdiff⟩ := n6_edges_ge_10_no_C6_two_twins (delVert G v) h6_e hc6
      have hdeg1 : ∀ x y, G.Adj v x → G.Adj v y → x = y := fun x y hx hy => by
        by_contra hxy
        have hsub : ({x, y} : Finset (Fin 7)) ⊆ nbhd G v := by
          intro z hz; simp only [𝒝                , 𝒜                   ] at hz
          rw [mem_nbhd]; rcases hz with rfl | rfl <;> assumption
        have hc := 𝒧                   hsub; rw [𝒳                hxy] at hc
        change 2 ≤ deg G v at hc; omega
      exact htw (twin_killing G v hdeg1 a b c d hab hcd hdiff)

/- ============================================================================
   SECTION 5D: Sparse Classifications and Cases n = 6 and n = 7
   ============================================================================ -/

def Acyclic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L : List (Fin n), 3 ≤ L.length → L.Nodup → AdjChain G L →
    ∀ u w, L.head? = some u → L.getLast? = some w → ¬ G.Adj w u

lemma adjChain_drop {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (L : List (Fin n)) (m : ℕ), AdjChain G L → AdjChain G (L.drop m)
  | [], _, _ => by simp [AdjChain]
  | [a], m, _ => by cases m <;> simp [AdjChain]
  | a :: b :: t, 0, h => h
  | a :: b :: t, m + 1, ⟨_, hch⟩ => adjChain_drop (b :: t) m hch

lemma acyclic_no_chord {n : ℕ} {G : SimpleGraph (Fin n)} (hac : Acyclic G)
    (L : List (Fin n)) (hnd : L.Nodup) (hch : AdjChain G L)
    (i j : ℕ) (hij : i + 1 < j) (hj : j < L.length) : ¬ G.Adj L[i] L[j] := by
  intro hadj
  let P := (L.drop i).take (j - i + 1)
  have hPlen : P.length = j - i + 1 := by simp [P]; omega
  have hPnd : P.Nodup := (hnd.sublist (𝔢                 _ _)).sublist (𝔋                 _ _)
  have hPch : AdjChain G P := adjChain_take _ _ (adjChain_drop _ _ hch)
  have hPne : P ≠ [] := by intro h; simp [h] at hPlen
  have hPhead : P.head? = some L[i] := by
    rw [𝔭                       hPne]; congr 1
    rw [𝔴                   ]; simp [P]
  have hPlast : P.getLast? = some L[j] := by
    rw [𝔁                             hPne]; congr 1
    rw [𝔏                      ]
    simp only [P, 𝔡                , 𝕁                , hPlen]
    congr 1; omega
  exact hac P (by omega) hPnd hPch L[i] L[j] hPhead hPlast hadj.symm

lemma acyclic_of_no_cycles6 {n : ℕ} (hn6 : n ≤ 6) {G : SimpleGraph (Fin n)}
    (h3 : ¬ HasCycle G 3) (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6) :
    Acyclic G := by
  intro L hlen hnd hch u w hu hw hback
  have hle : L.length ≤ 6 := by
    have h1 : L.length = L.toFinset.card := (𝓁                           hnd).symm
    have h2 : L.toFinset.card ≤ n := (𝓡                   _).trans (by simp)
    omega
  have hc : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 ∨ L.length = 6 := by omega
  rcases hc with h | h | h | h
  · exact h3 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h4 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h5 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h6 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)

lemma acyclic_of_no_cycles7 {G : SimpleGraph (Fin 7)}
    (h3 : ¬ HasCycle G 3) (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5)
    (h6 : ¬ HasCycle G 6) (h7 : ¬ HasCycle G 7) : Acyclic G := by
  intro L hlen hnd hch u w hu hw hback
  have hle : L.length ≤ 7 := by
    have h1 : L.length = L.toFinset.card := (𝓁                           hnd).symm
    have h2 : L.toFinset.card ≤ 7 := (𝓡                   _).trans (by simp)
    omega
  have hc : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 ∨ L.length = 6 ∨ L.length = 7 := by omega
  rcases hc with h | h | h | h | h
  · exact h3 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h4 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h5 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h6 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)
  · exact h7 (hasCycle_of_simple_path L h (by omega) hnd hch u w hu hw hback)

lemma acyclic_ext_atmost1 {n : ℕ} {G : SimpleGraph (Fin n)} (hac : Acyclic G)
    (L : List (Fin n)) (hLnd : L.Nodup) (hLch : AdjChain G L) (u : Fin n) (huL : u ∉ L)
    (i j : ℕ) (hij : i < j) (hj : j < L.length)
    (ei : G.Adj u (L[i]'(by omega))) (ej : G.Adj u (L[j]'hj)) : False := by
  let P := (L.drop i).take (j - i + 1)
  have hPlen : P.length = j - i + 1 := by simp [P]; omega
  have hPnd : P.Nodup := (hLnd.sublist (𝔢                 _ _)).sublist (𝔋                 _ _)
  have hPch : AdjChain G P := adjChain_take _ _ (adjChain_drop _ _ hLch)
  have hu_notP : u ∉ P := fun h => huL ((𝔢                 _ _).subset ((𝔋                 _ _).subset h))
  have hPne : P ≠ [] := by intro h; simp [h] at hPlen
  have hPhead : P.head? = some (L[i]'(by omega)) := by
    rw [𝔭                       hPne]; congr 1; rw [𝔴                   ]; simp [P]
  have hPlast : P.getLast? = some (L[j]'hj) := by
    rw [𝔁                             hPne]; congr 1; rw [𝔏                      ]
    simp only [P, 𝔡                , 𝕁                , hPlen]; congr 1; omega
  have hch' : AdjChain G (u :: P) := by
    cases hPeq : P with
    | nil => exact absurd hPeq hPne
    | cons a t =>
      rw [hPeq] at hPhead hPch; simp only [𝓳              , 𝓘                ] at hPhead
      rw [← hPhead] at ei; exact ⟨ei, hPch⟩
  have hlast' : (u :: P).getLast? = some (L[j]'hj) := by
    cases hPeq : P with
    | nil => exact absurd hPeq hPne
    | cons a t => rw [hPeq] at hPlast; simpa using hPlast
  exact hac (u :: P) (by simp [hPlen]; omega) (𝒪.mpr               ⟨hu_notP, hPnd⟩) hch' u _ rfl hlast' ej.symm

lemma exists_longest_simple_path {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ L : List (Fin n), L ≠ [] ∧ L.Nodup ∧ AdjChain G L ∧
      ∀ P : List (Fin n), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ L.length := by
  let IsSP (L : List (Fin n)) : Prop := L ≠ [] ∧ L.Nodup ∧ AdjChain G L
  let Slen : Finset ℕ := (𝕉            (n + 1)).filter fun k => ∃ L, L.length = k ∧ IsSP L
  have h1 : 1 ∈ Slen := 𝒢.mpr                
    ⟨𝔌.mpr                (by omega), [⟨0, by omega⟩], rfl, by simp, by simp, trivial⟩
  let m := Slen.max' ⟨1, h1⟩
  have hm := 𝕃               Slen ⟨1, h1⟩
  rw [𝒢                ] at hm
  obtain ⟨L, hLlen, hLne, hLnd, hLch⟩ := hm.2
  refine ⟨L, hLne, hLnd, hLch, fun P hPne hPnd hPch => ?_⟩
  have hle : P.length ≤ n := by
    rw [← 𝓁                           hPnd]; exact (𝓡                   _).trans (by simp)
  rw [hLlen]
  exact 𝔥              Slen P.length
    (𝒢.mpr                 ⟨𝔌.mpr                (by omega), P, rfl, hPne, hPnd, hPch⟩)

lemma acyclic_exists_deg_le_one {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hac : Acyclic G) :
    ∃ v : Fin n, deg G v ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨L, hLne, hLnd, hLch, hLmax⟩ := exists_longest_simple_path hn G
  have hLlen3 : 3 ≤ L.length := by
    let v0 : Fin n := ⟨0, by omega⟩
    obtain ⟨v1, hv1⟩ := 𝓈.mp               (by have := h v0; change 2 ≤ (nbhd G v0).card at this; omega : 0 < (nbhd G v0).card)
    rw [mem_nbhd] at hv1
    have hsub : (nbhd G v1 \ {v0}).Nonempty := by
      rw [𝒸                           ]; intro hemp
      have hle := 𝒧                   (𝒴.mp                                hemp)
      simp only [𝓒                    ] at hle; change deg G v1 ≤ 1 at hle; have := h v1; omega
    obtain ⟨v2, hv2⟩ := hsub
    simp only [𝒡               , mem_nbhd, 𝒜                   ] at hv2
    have hnd3 : ([v0, v1, v2] : List (Fin n)).Nodup := by
      simp [G.ne_of_adj hv1, Ne.symm hv2.2, G.ne_of_adj hv2.1]
    exact hLmax [v0, v1, v2] (by simp) hnd3 ⟨hv1, hv2.1, trivial⟩
  match L with
  | [] => exact absurd rfl hLne
  | [_] => simp at hLlen3
  | [_, _] => simp at hLlen3
  | v0 :: v1 :: v2 :: rest =>
    have hsub : (nbhd G v0 \ {v1}).Nonempty := by
      rw [𝒸                           ]; intro hemp
      have hle := 𝒧                   (𝒴.mp                                hemp)
      simp only [𝓒                    ] at hle; change deg G v0 ≤ 1 at hle; have := h v0; omega
    obtain ⟨z, hz⟩ := hsub
    simp only [𝒡               , mem_nbhd, 𝒜                   ] at hz
    have hzL : z ∈ v0 :: v1 :: v2 :: rest := by
      by_contra hnot
      have := hLmax (z :: v0 :: v1 :: v2 :: rest) (by simp) (𝒪.mpr               ⟨hnot, hLnd⟩) ⟨hz.1.symm, hLch⟩
      simp at this
    obtain ⟨j, hj, hzj⟩ := 𝔳.mp                    hzL
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · simp at hzj; exact G.irrefl (hzj ▸ hz.1)
      · simp at hzj; exact hz.2 hzj.symm
    exact acyclic_no_chord hac (v0 :: v1 :: v2 :: rest) hLnd hLch 0 j (by omega) hj (by simpa [hzj] using hz.1)

lemma acyclic_delVert {m : ℕ} {G : SimpleGraph (Fin (m + 1))} (v : Fin (m + 1)) (hac : Acyclic G) :
    Acyclic (delVert G v) := by
  intro L hlen hnd hch u w hu hw hback
  let L' := L.map v.succAbove
  have hch' : ∀ P : List (Fin m), AdjChain (delVert G v) P → AdjChain G (P.map v.succAbove) := by
    intro P; induction P with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b t' => rintro ⟨hab, ht⟩; exact ⟨hab, ih ht⟩
  have hu' : L'.head? = some (v.succAbove u) := by simp [L', 𝖍             , hu]
  have hw' : L'.getLast? = some (v.succAbove w) := by simp [L', 𝖎                , hw]
  exact hac L' (by simp [L', hlen]) (hnd.map Fin.succAbove_right_injective) (hch' L hch)
    (v.succAbove u) (v.succAbove w) hu' hw' hback

lemma acyclic_edgeCount_le : ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n), Acyclic G →
    edgeCount G ≤ n - 1 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ G hac
    cases m with
    | zero =>
      have hemp : edgeSet G = ∅ := by
        ext ⟨a, b⟩; simp only [mem_edgeSet, 𝕹                  , iff_false]
        rintro ⟨hlt, _⟩; omega
      change (edgeSet G).card ≤ 0; rw [hemp]; simp
    | succ k =>
      obtain ⟨v, hv⟩ := acyclic_exists_deg_le_one (by omega) G hac
      have hdel := edgeCount_delVert G v
      have hih := ih (by omega) (delVert G v) (acyclic_delVert v hac)
      omega

lemma n6_twinFree_noC456_atmost_one_tri (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4)
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (exy : G.Adj x y) (eyz : G.Adj y z) (exz : G.Adj x z)
    (hdiff : ({a, b, c} : Finset (Fin 6)) ≠ {x, y, z}) : False := by
  let T1 : Finset (Fin 6) := {a, b, c}
  let T2 : Finset (Fin 6) := {x, y, z}
  have hT1c : T1.card = 3 := card_three_of_ne hab hac hbc
  have hT2c : T2.card = 3 := card_three_of_ne hxy hxz hyz
  have hmem1 : ∀ w ∈ T1, ∀ t ∈ T1, w ≠ t → G.Adj w t := fun w hw t ht hwt => by
    simp only [T1, 𝒝                , 𝒜                   ] at hw ht
    rcases hw with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact absurd rfl hwt | exact eab | exact eab.symm | exact ebc | exact ebc.symm | exact eac | exact eac.symm
  have hmem2 : ∀ w ∈ T2, ∀ t ∈ T2, w ≠ t → G.Adj w t := fun w hw t ht hwt => by
    simp only [T2, 𝒝                , 𝒜                   ] at hw ht
    rcases hw with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact absurd rfl hwt | exact exy | exact exy.symm | exact eyz | exact eyz.symm | exact exz | exact exz.symm
  have hinter_le1 : (T1 ∩ T2).card ≤ 1 := by
    by_contra hgt
    have hc2 : (T1 ∩ T2).card = 2 := by
      have hle : (T1 ∩ T2).card ≤ 3 := (𝒧                   𝔊                       ).trans hT1c.le
      have hne3 : (T1 ∩ T2).card ≠ 3 := fun h3 => by
        have he1 : T1 ∩ T2 = T1 := 𝒯                              𝔊                        (by omega)
        have he2 : T1 ∩ T2 = T2 := 𝒯                              𝔦                         (by omega)
        exact hdiff (he1.symm.trans he2)
      omega
    obtain ⟨p, q, hpq, hIeq⟩ := 𝓂.mp                  hc2
    have h1_rem : (T1 \ (T1 ∩ T2)).card = 1 := by
      rw [𝒽                , 𝓙.mpr                    𝔊                       , hT1c, hc2]
    have h2_rem : (T2 \ (T1 ∩ T2)).card = 1 := by
      rw [𝒽                , 𝓙.mpr                    𝔦                        , hT2c, hc2]
    obtain ⟨u, hu⟩ := 𝓆.mp                  h1_rem
    obtain ⟨v, hv⟩ := 𝓆.mp                  h2_rem
    have hpI : p ∈ T1 ∩ T2 := hIeq ▸ by simp
    have hqI : q ∈ T1 ∩ T2 := hIeq ▸ by simp
    have hu1 : u ∈ T1 \ (T1 ∩ T2) := hu ▸ by simp
    have hv2 : v ∈ T2 \ (T1 ∩ T2) := hv ▸ by simp
    rw [𝓼               ] at hpI hqI; rw [𝒡               ] at hu1 hv2
    have hup : u ≠ p := fun h => hu1.2 (h ▸ (hIeq ▸ by simp))
    have huq : u ≠ q := fun h => hu1.2 (h ▸ (hIeq ▸ by simp))
    have hvp : v ≠ p := fun h => hv2.2 (h ▸ (hIeq ▸ by simp))
    have hvq : v ≠ q := fun h => hv2.2 (h ▸ (hIeq ▸ by simp))
    have huv : u ≠ v := fun h => hu1.2 (𝓼.mpr                ⟨hu1.1, h ▸ hv2.1⟩)
    exact h4 (mkCycle4 p u q v (inj_vec4 hup.symm hpq hvp.symm huq huv hvq.symm)
      (hmem1 p hpI.1 u hu1.1 hup.symm) (hmem1 u hu1.1 q hqI.1 huq)
      (hmem2 q hqI.2 v hv2.1 hvq.symm) (hmem2 v hv2.1 p hpI.2 hvp))
  by_cases h0 : (T1 ∩ T2).card = 0
  · have hdisj : Disjoint T1 T2 := 𝖀.mpr                                  (𝓱.mp                   h0)
    have hunion : T1 ∪ T2 = 𝒥           := 𝔬                      _
      (by rw [𝒱                             hdisj, hT1c, hT2c, 𝒹               ])
    have hno2 : ∀ u1 ∈ T1, ∀ u2 ∈ T1, u1 ≠ u2 → ∀ v1 ∈ T2, ∀ v2 ∈ T2,
        G.Adj u1 v1 → G.Adj u2 v2 → False := fun u1 hu1 u2 hu2 hu12 v1 hv1 v2 hv2 e1 e2 => by
      have hne_12 : ∀ p ∈ T1, ∀ q ∈ T2, p ≠ q := fun p hp q hq h =>
        𝒬.mp                    hdisj hp (h ▸ hq)
      by_cases hv12 : v1 = v2
      · subst hv12
        have hrem : (T1 \ ({u1, u2} : Finset (Fin 6))).Nonempty := by
          rw [𝒸                           ]; intro hemp
          have hle := 𝒧                   (𝒴.mp                                hemp)
          rw [𝒳                hu12] at hle; omega
        obtain ⟨u3, hu3⟩ := hrem
        simp only [𝒡               , 𝒝                , 𝒜                   , not_or] at hu3
        exact h4 (mkCycle4 u1 v1 u2 u3
          (inj_vec4 (hne_12 _ hu1 _ hv1) hu12 (Ne.symm hu3.2.1) (hne_12 _ hu2 _ hv1).symm (hne_12 _ hu3.1 _ hv1).symm (Ne.symm hu3.2.2))
          e1 e2.symm (hmem1 u2 hu2 u3 hu3.1 (Ne.symm hu3.2.2)) (hmem1 u3 hu3.1 u1 hu1 hu3.2.1))
      · exact h4 (mkCycle4 u1 v1 v2 u2
          (inj_vec4 (hne_12 _ hu1 _ hv1) (hne_12 _ hu1 _ hv2) hu12 hv12 (hne_12 _ hu2 _ hv1).symm (hne_12 _ hu2 _ hv2).symm)
          e1 (hmem2 v1 hv1 v2 hv2 hv12) e2.symm (hmem1 u2 hu2 u1 hu1 hu12.symm))
    have htw_pair : ∀ u1 ∈ T1, ∀ u2 ∈ T1, u1 ≠ u2 →
        (∀ v ∈ T2, ¬ G.Adj u1 v) → (∀ v ∈ T2, ¬ G.Adj u2 v) → False := fun u1 hu1 u2 hu2 hu12 h1 h2 => by
      refine htw ⟨u1, u2, Or.inl ⟨hu12, hmem1 u1 hu1 u2 hu2 hu12, fun w hw1 hw2 => ?_⟩⟩
      have hw : w ∈ T1 ∪ T2 := hunion.symm ▸ 𝒞               w
      rcases 𝒺.mp                hw with hwT1 | hwT2
      · exact ⟨fun _ => hmem1 u2 hu2 w hwT1 hw2.symm, fun _ => hmem1 u1 hu1 w hwT1 hw1.symm⟩
      · exact ⟨fun h => absurd h (h1 w hwT2), fun h => absurd h (h2 w hwT2)⟩
    have haT1 : a ∈ T1 := by simp [T1]
    have hbT1 : b ∈ T1 := by simp [T1]
    have hcT1 : c ∈ T1 := by simp [T1]
    by_cases ha2 : ∃ v ∈ T2, G.Adj a v
    · obtain ⟨va, hva, eava⟩ := ha2
      exact htw_pair b hbT1 c hcT1 hbc (fun v hv h => hno2 a haT1 b hbT1 hab va hva v hv eava h)
        (fun v hv h => hno2 a haT1 c hcT1 hac va hva v hv eava h)
    · push Not at ha2
      by_cases hb2 : ∃ v ∈ T2, G.Adj b v
      · obtain ⟨vb, hvb, ebvb⟩ := hb2
        exact htw_pair a haT1 c hcT1 hac ha2 (fun v hv h => hno2 b hbT1 c hcT1 hbc vb hvb v hv ebvb h)
      · push Not at hb2; exact htw_pair a haT1 b hbT1 hab ha2 hb2
  · have hc1 : (T1 ∩ T2).card = 1 := by omega
    obtain ⟨m, hm_eq⟩ := 𝓆.mp                  hc1
    have hm12 : m ∈ T1 ∩ T2 := hm_eq ▸ by simp
    rw [𝓼               ] at hm12
    have hT1e : (T1.erase m).card = 2 := by rw [𝒭                        hm12.1, hT1c]
    have hT2e : (T2.erase m).card = 2 := by rw [𝒭                        hm12.2, hT2c]
    obtain ⟨p1, p2, hp12, hPeq⟩ := 𝓂.mp                  hT1e
    obtain ⟨q1, q2, hq12, hQeq⟩ := 𝓂.mp                  hT2e
    have hp1m : p1 ∈ T1.erase m := hPeq ▸ by simp
    have hp2m : p2 ∈ T1.erase m := hPeq ▸ by simp
    have hq1m : q1 ∈ T2.erase m := hQeq ▸ by simp
    have hq2m : q2 ∈ T2.erase m := hQeq ▸ by simp
    rw [𝒠               ] at hp1m hp2m hq1m hq2m
    have hdisj_PQ : Disjoint (T1.erase m) (T2.erase m) := by
      rw [𝒬                   ]; intro w h1 h2
      rw [𝒠               ] at h1 h2
      have hm' : w ∈ T1 ∩ T2 := 𝓼.mpr                ⟨h1.2, h2.2⟩
      rw [hm_eq, 𝒜                   ] at hm'; exact h1.1 hm'
    have hUcard : (T1 ∪ T2).card = 5 := by have := 𝔛                                T1 T2; omega
    have hw_card : (𝒥           \ (T1 ∪ T2)).card = 1 := by
      rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , hUcard]
    obtain ⟨w, hw_eq⟩ := 𝓆.mp                  hw_card
    have hw_mem : w ∈ 𝒥           \ (T1 ∪ T2) := by rw [hw_eq]; simp
    have hw_notU : w ∉ T1 ∪ T2 := (𝒡.mp                hw_mem).2
    have hnoPQ : ∀ p ∈ T1.erase m, ∀ q ∈ T2.erase m, ¬ G.Adj p q := fun p hp q hq epq => by
      rw [𝒠               ] at hp hq
      have hne_pq : p ≠ q := fun h => 𝒬.mp                    hdisj_PQ (𝒠.mpr                hp) (h ▸ 𝒠.mpr                hq)
      have hremP : (T1.erase m \ {p}).Nonempty := by
        rw [𝒸                           ]; intro hemp
        have hle := 𝒧                   (𝒴.mp                                hemp); simp at hle; omega
      obtain ⟨p', hp'⟩ := hremP
      simp only [𝒡               , 𝒠               , 𝒜                   ] at hp'
      have hp'q : p' ≠ q := fun h => 𝒬.mp                    hdisj_PQ (𝒠.mpr                hp'.1) (h ▸ 𝒠.mpr                hq)
      exact h4 (mkCycle4 m p' p q (inj_vec4 hp'.1.1.symm hp.1.symm hq.1.symm hp'.2 hp'q hne_pq)
        (hmem1 m hm12.1 p' hp'.1.2 hp'.1.1.symm) (hmem1 p' hp'.1.2 p hp.2 hp'.2)
        epq (hmem2 q hq.2 m hm12.2 hq.1))
    have hall6 : ∀ z : Fin 6, z = m ∨ z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2 ∨ z = w := fun z => by
      by_cases hzU : z ∈ T1 ∪ T2
      · rcases 𝒺.mp                hzU with hz1 | hz2
        · by_cases hzm : z = m
          · exact Or.inl hzm
          · have : z ∈ ({p1, p2} : Finset (Fin 6)) := hPeq ▸ 𝒠.mpr                ⟨hzm, hz1⟩
            simp only [𝒝                , 𝒜                   ] at this; rcases this with h | h <;> simp [h]
        · by_cases hzm : z = m
          · exact Or.inl hzm
          · have : z ∈ ({q1, q2} : Finset (Fin 6)) := hQeq ▸ 𝒠.mpr                ⟨hzm, hz2⟩
            simp only [𝒝                , 𝒜                   ] at this; rcases this with h | h <;> simp [h]
      · have : z ∈ ({w} : Finset (Fin 6)) := hw_eq ▸ 𝒡.mpr                ⟨𝒞               z, hzU⟩
        simp only [𝒜                   ] at this; simp [this]
    have hwp : G.Adj w p1 ∨ G.Adj w p2 := by
      by_contra hnone; push Not at hnone
      refine htw ⟨p1, p2, Or.inl ⟨hp12, hmem1 p1 hp1m.2 p2 hp2m.2 hp12, fun z hz1 hz2 => ?_⟩⟩
      rcases hall6 z with hz | hz | hz | hz | hz | hz
      · rw [hz]; exact ⟨fun _ => hmem1 p2 hp2m.2 m hm12.1 hp2m.1, fun _ => hmem1 p1 hp1m.2 m hm12.1 hp1m.1⟩
      · exact absurd hz hz1
      · exact absurd hz hz2
      · rw [hz]; exact ⟨fun h => absurd h (hnoPQ p1 (𝒠.mpr                hp1m) q1 (𝒠.mpr                hq1m)),
               fun h => absurd h (hnoPQ p2 (𝒠.mpr                hp2m) q1 (𝒠.mpr                hq1m))⟩
      · rw [hz]; exact ⟨fun h => absurd h (hnoPQ p1 (𝒠.mpr                hp1m) q2 (𝒠.mpr                hq2m)),
               fun h => absurd h (hnoPQ p2 (𝒠.mpr                hp2m) q2 (𝒠.mpr                hq2m))⟩
      · rw [hz]; exact ⟨fun h => absurd h.symm hnone.1, fun h => absurd h.symm hnone.2⟩
    have hwq : G.Adj w q1 ∨ G.Adj w q2 := by
      by_contra hnone; push Not at hnone
      refine htw ⟨q1, q2, Or.inl ⟨hq12, hmem2 q1 hq1m.2 q2 hq2m.2 hq12, fun z hz1 hz2 => ?_⟩⟩
      rcases hall6 z with hz | hz | hz | hz | hz | hz
      · rw [hz]; exact ⟨fun _ => hmem2 q2 hq2m.2 m hm12.2 hq2m.1, fun _ => hmem2 q1 hq1m.2 m hm12.2 hq1m.1⟩
      · rw [hz]; exact ⟨fun h => absurd h.symm (hnoPQ p1 (𝒠.mpr                hp1m) q1 (𝒠.mpr                hq1m)),
               fun h => absurd h.symm (hnoPQ p1 (𝒠.mpr                hp1m) q2 (𝒠.mpr                hq2m))⟩
      · rw [hz]; exact ⟨fun h => absurd h.symm (hnoPQ p2 (𝒠.mpr                hp2m) q1 (𝒠.mpr                hq1m)),
               fun h => absurd h.symm (hnoPQ p2 (𝒠.mpr                hp2m) q2 (𝒠.mpr                hq2m))⟩
      · exact absurd hz hz1
      · exact absurd hz hz2
      · rw [hz]; exact ⟨fun h => absurd h.symm hnone.1, fun h => absurd h.symm hnone.2⟩
    have h4_of_wq : ∀ p ∈ T1.erase m, ∀ q ∈ T2.erase m, G.Adj w p → G.Adj w q → False := by
      intro p hp q hq ewp ewq
      rw [𝒠               ] at hp hq
      have hne_pq : p ≠ q := fun h => 𝒬.mp                    hdisj_PQ (𝒠.mpr                hp) (h ▸ 𝒠.mpr                hq)
      have hwm : w ≠ m := fun h => hw_notU (h ▸ 𝔯                     T2 hm12.1)
      exact h4 (mkCycle4 m p w q (inj_vec4 hp.1.symm hwm.symm hq.1.symm (G.ne_of_adj ewp).symm hne_pq (G.ne_of_adj ewq))
        (hmem1 m hm12.1 p hp.2 hp.1.symm) ewp.symm ewq (hmem2 q hq.2 m hm12.2 hq.1))
    rcases hwp with e1 | e1 <;> rcases hwq with e2 | e2
    · exact h4_of_wq p1 (𝒠.mpr                hp1m) q1 (𝒠.mpr                hq1m) e1 e2
    · exact h4_of_wq p1 (𝒠.mpr                hp1m) q2 (𝒠.mpr                hq2m) e1 e2
    · exact h4_of_wq p2 (𝒠.mpr                hp2m) q1 (𝒠.mpr                hq1m) e1 e2
    · exact h4_of_wq p2 (𝒠.mpr                hp2m) q2 (𝒠.mpr                hq2m) e1 e2

lemma n6_twinFree_noC456_edges_le_6 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6) : edgeCount G ≤ 6 := by
  by_cases h3 : HasCycle G 3
  · obtain ⟨f, hf⟩ := h3
    let a := f 0; let b := f 1; let c := f 2
    have hab : a ≠ b := f.injective.ne (by decide)
    have hac : a ≠ c := f.injective.ne (by decide)
    have hbc : b ≠ c := f.injective.ne (by decide)
    have eab : G.Adj a b := hf 0; have ebc : G.Adj b c := hf 1; have eac : G.Adj a c := (hf 2).symm
    let G' : SimpleGraph (Fin 6) :=
      { Adj := fun u v => G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
        symm := ⟨fun u v ⟨h, hn⟩ => ⟨h.symm, by tauto⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ => G.irrefl h⟩ }
    have hsubG : ∀ u v, G'.Adj u v → G.Adj u v := fun _ _ h => h.1
    have h4' : ¬ HasCycle G' 4 := fun ⟨g, hg⟩ => h4 ⟨g, fun i => hsubG _ _ (hg i)⟩
    have h5' : ¬ HasCycle G' 5 := fun ⟨g, hg⟩ => h5 ⟨g, fun i => hsubG _ _ (hg i)⟩
    have h6' : ¬ HasCycle G' 6 := fun ⟨g, hg⟩ => h6 ⟨g, fun i => hsubG _ _ (hg i)⟩
    have h3' : ¬ HasCycle G' 3 := fun ⟨g, hg⟩ => by
      let x := g 0; let y := g 1; let z := g 2
      have hxy : x ≠ y := g.injective.ne (by decide)
      have hxz : x ≠ z := g.injective.ne (by decide)
      have hyz : y ≠ z := g.injective.ne (by decide)
      have exy : G.Adj x y := (hg 0).1; have eyz : G.Adj y z := (hg 1).1; have exz : G.Adj x z := (hg 2).1.symm
      have hdiff : ({a, b, c} : Finset (Fin 6)) ≠ {x, y, z} := fun heq => by
        have ha : a ∈ ({x, y, z} : Finset (Fin 6)) := heq ▸ by simp
        have hb : b ∈ ({x, y, z} : Finset (Fin 6)) := heq ▸ by simp
        simp only [𝒝                , 𝒜                   ] at ha hb
        rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2
        · exact hab (h1.trans h2.symm)
        · exact (hg 0).2 (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact (hg 2).2 (Or.inr ⟨h2.symm, h1.symm⟩)
        · exact (hg 0).2 (Or.inr ⟨h2.symm, h1.symm⟩)
        · exact hab (h1.trans h2.symm)
        · exact (hg 1).2 (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact (hg 2).2 (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact (hg 1).2 (Or.inr ⟨h2.symm, h1.symm⟩)
        · exact hab (h1.trans h2.symm)
      exact n6_twinFree_noC456_atmost_one_tri G htw h4 a b c hab hac hbc eab ebc eac
        x y z hxy hxz hyz exy eyz exz hdiff
    have hac' : Acyclic G' := acyclic_of_no_cycles6 (by omega) h3' h4' h5' h6'
    have he' : edgeCount G' ≤ 5 := acyclic_edgeCount_le 6 (by omega) G' hac'
    have he_sub : edgeSet G ⊆ insert (if a < b then (a, b) else (b, a)) (edgeSet G') := by
      intro ⟨u, v⟩ huv
      rw [mem_edgeSet] at huv
      rw [𝒝                , mem_edgeSet]
      by_cases hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · left
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [huv.1]
        · have hnot : ¬ a < b := lt_asymm huv.1; simp [hnot]
      · right; exact ⟨huv.1, huv.2, hpair⟩
    have hle := (𝒧                   he_sub).trans (𝓻                     _ _)
    change edgeCount G ≤ edgeCount G' + 1 at hle; omega
  · exact (acyclic_edgeCount_le 6 (by omega) G (acyclic_of_no_cycles6 (by omega) h3 h4 h5 h6)).trans (by omega)

lemma acyclic_twinFree_path_ge4 {n : ℕ} (G : SimpleGraph (Fin n)) (htw : ¬ HasTwin G)
    (hac : Acyclic G) (L : List (Fin n)) (hLnd : L.Nodup) (hLch : AdjChain G L)
    (hLmax : ∀ P : List (Fin n), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ L.length)
    (hge2 : 2 ≤ L.length) : 4 ≤ L.length := by
  by_contra hlt
  have hc : L.length = 2 ∨ L.length = 3 := by omega
  rcases hc with h2 | h3
  · match L with
    | [v0, v1] =>
      have h01 : v0 ≠ v1 := G.ne_of_adj hLch.1
      have hno0 : ∀ z, z ≠ v1 → ¬ G.Adj v0 z := fun z hz hadj => by
        have := hLmax (z :: [v0, v1]) (by simp) (𝒪.mpr               ⟨by simp [(G.ne_of_adj hadj).symm, hz], hLnd⟩) ⟨hadj.symm, hLch⟩
        simp at this
      have hno1 : ∀ z, z ≠ v0 → ¬ G.Adj v1 z := fun z hz hadj => by
        have := hLmax [v0, v1, z] (by simp) (by simp [h01, hz.symm, G.ne_of_adj hadj]) ⟨hLch.1, hadj, trivial⟩
        simp at this
      exact htw ⟨v0, v1, Or.inl ⟨h01, hLch.1, fun z hz0 hz1 => ⟨fun h => absurd h (hno0 z hz1), fun h => absurd h (hno1 z hz0)⟩⟩⟩
  · match L with
    | [v0, v1, v2] =>
      have hnd1 := 𝒪.mp               hLnd; have hnd2 := 𝒪.mp               hnd1.2
      have h01 : v0 ≠ v1 := fun h => hnd1.1 (by simp [h])
      have h02 : v0 ≠ v2 := fun h => hnd1.1 (by simp [h])
      have h12 : v1 ≠ v2 := fun h => hnd2.1 (by simp [h])
      have hn02 : ¬ G.Adj v0 v2 := acyclic_no_chord hac [v0, v1, v2] hLnd hLch 0 2 (by omega) (by change 2 < 3; omega)
      have hno0 : ∀ z, z ≠ v1 → ¬ G.Adj v0 z := fun z hz hadj => by
        by_cases hz2 : z = v2
        · exact hn02 (hz2 ▸ hadj)
        · have := hLmax (z :: [v0, v1, v2]) (by simp) (𝒪.mpr               ⟨by simp [(G.ne_of_adj hadj).symm, hz, hz2], hLnd⟩) ⟨hadj.symm, hLch⟩
          simp at this
      have hno2 : ∀ z, z ≠ v1 → ¬ G.Adj v2 z := fun z hz hadj => by
        by_cases hz0 : z = v0
        · exact hn02 (hz0 ▸ hadj).symm
        · have := hLmax [v0, v1, v2, z] (by simp) (by simp [h01, h02, h12, Ne.symm hz0, Ne.symm hz, G.ne_of_adj hadj]) ⟨hLch.1, hLch.2.1, hadj, trivial⟩
          simp at this
      exact htw ⟨v0, v2, Or.inr ⟨h02, hn02, fun z hz0 hz2 => by
        by_cases hz1 : z = v1
        · rw [hz1]; exact ⟨fun _ => hLch.2.1.symm, fun _ => hLch.1⟩
        · exact ⟨fun h => absurd h (hno0 z hz1), fun h => absurd h (hno2 z hz1)⟩⟩⟩

lemma acyclic_twinFree_len4_false {n : ℕ} (hn : n = 6 ∨ n = 7) (G : SimpleGraph (Fin n))
    (htw : ¬ HasTwin G) (hac : Acyclic G) (v0 v1 v2 v3 : Fin n)
    (hLnd : ([v0, v1, v2, v3] : List (Fin n)).Nodup) (hLch : AdjChain G [v0, v1, v2, v3])
    (hLmax : ∀ P : List (Fin n), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ 4) : False := by
  have hno_half : ∀ a0 a1 a2 a3 : Fin n, ([a0, a1, a2, a3] : List (Fin n)).Nodup →
      AdjChain G [a0, a1, a2, a3] →
      ∀ u : Fin n, u ∉ [a0, a1, a2, a3] → ¬ G.Adj u a0 ∧ ¬ G.Adj u a1 := by
    intro a0 a1 a2 a3 hnd hch u huL
    have hnd1 := 𝒪.mp               hnd; have hnd2 := 𝒪.mp               hnd1.2
    have h12 : a1 ≠ a2 := fun h => hnd2.1 (by simp [h])
    have hn02 : ¬ G.Adj a0 a2 := acyclic_no_chord hac [a0, a1, a2, a3] hnd hch 0 2 (by omega) (by change 2 < 4; omega)
    have hn03 : ¬ G.Adj a0 a3 := acyclic_no_chord hac [a0, a1, a2, a3] hnd hch 0 3 (by omega) (by change 3 < 4; omega)
    have hno0 : ∀ w : Fin n, w ∉ [a0, a1, a2, a3] → ¬ G.Adj w a0 := fun w hw h => by
      have := hLmax (w :: [a0, a1, a2, a3]) (by simp) (𝒪.mpr               ⟨hw, hnd⟩) ⟨h, hch⟩; simp at this
    have hno3 : ∀ w : Fin n, w ∉ [a0, a1, a2, a3] → ¬ G.Adj w a3 := fun w hw h => by
      have hnd' : ([a0, a1, a2, a3, w] : List (Fin n)).Nodup := by simpa using nodup_append_singleton hnd hw
      have := hLmax [a0, a1, a2, a3, w] (by simp) hnd' ⟨hch.1, hch.2.1, hch.2.2.1, h.symm, trivial⟩; simp at this
    refine ⟨hno0 u huL, fun hu1 => ?_⟩
    have hnuU : ∀ w : Fin n, w ∉ [a0, a1, a2, a3] → ¬ G.Adj u w := fun w hw euw => by
      have hnd5 : ([w, u, a1, a2, a3] : List (Fin n)).Nodup :=
        𝒪.mpr               ⟨fun h => by
          rcases 𝓐.mp             h with h1 | h1
          · exact (G.ne_of_adj euw) h1.symm
          · exact hw (𝓰                    a0 h1),
          𝒪.mpr               ⟨fun h => huL (𝓰                    a0 h), hnd1.2⟩⟩
      have := hLmax [w, u, a1, a2, a3] (by simp) hnd5 ⟨euw.symm, hu1, hch.2.1, hch.2.2.1, trivial⟩; simp at this
    have hu1' : u ≠ a1 := fun h => huL (by simp [h])
    have hu2' : u ≠ a2 := fun h => huL (by simp [h])
    have hnu2 : ¬ G.Adj u a2 := fun hu2 =>
      hac [u, a1, a2] (by simp) (by simp [hu1', hu2', h12]) ⟨hu1, hch.2.1, trivial⟩ u a2 rfl rfl hu2.symm
    refine htw ⟨u, a0, Or.inr ⟨fun h => huL (by simp [h]), hno0 u huL, fun w hwu hwa0 => ?_⟩⟩
    by_cases hwL : w ∈ [a0, a1, a2, a3]
    · simp only [𝓐            , 𝓧               , or_false] at hwL
      rcases hwL with rfl | rfl | rfl | rfl
      · exact absurd rfl hwa0
      · exact ⟨fun _ => hch.1, fun _ => hu1⟩
      · exact ⟨fun h => absurd h hnu2, fun h => absurd h hn02⟩
      · exact ⟨fun h => absurd h (hno3 u huL), fun h => absurd h hn03⟩
    · exact ⟨fun h => absurd h (hnuU w hwL), fun h => absurd h.symm (hno0 w hwL)⟩
  have hnd1 := 𝒪.mp               hLnd; have hnd2 := 𝒪.mp               hnd1.2; have hnd3 := 𝒪.mp               hnd2.2
  have hLrev_nd : ([v3, v2, v1, v0] : List (Fin n)).Nodup := by
    have h01 : v0 ≠ v1 := fun h => hnd1.1 (by simp [h]); have h02 : v0 ≠ v2 := fun h => hnd1.1 (by simp [h])
    have h03 : v0 ≠ v3 := fun h => hnd1.1 (by simp [h]); have h12 : v1 ≠ v2 := fun h => hnd2.1 (by simp [h])
    have h13 : v1 ≠ v3 := fun h => hnd2.1 (by simp [h]); have h23 : v2 ≠ v3 := fun h => hnd3.1 (by simp [h])
    simp [h23.symm, h13.symm, h03.symm, h12.symm, h02.symm, h01.symm]
  have hLrev_ch : AdjChain G [v3, v2, v1, v0] := ⟨hLch.2.2.1.symm, hLch.2.1.symm, hLch.1.symm, trivial⟩
  have hnoL : ∀ u : Fin n, u ∉ [v0, v1, v2, v3] → ∀ w ∈ [v0, v1, v2, v3], ¬ G.Adj u w := fun u huL w hw => by
    have huR : u ∉ [v3, v2, v1, v0] := fun h => huL (by simp only [𝓐            , 𝓧               , or_false] at h ⊢; rcases h with h | h | h | h <;> simp [h])
    simp only [𝓐            , 𝓧               , or_false] at hw
    rcases hw with hw | hw | hw | hw
    · rw [hw]; exact (hno_half v0 v1 v2 v3 hLnd hLch u huL).1
    · rw [hw]; exact (hno_half v0 v1 v2 v3 hLnd hLch u huL).2
    · rw [hw]; exact (hno_half v3 v2 v1 v0 hLrev_nd hLrev_ch u huR).2
    · rw [hw]; exact (hno_half v3 v2 v1 v0 hLrev_nd hLrev_ch u huR).1
  let Ls := ([v0, v1, v2, v3] : List (Fin n)).toFinset
  have hLcard : Ls.card = 4 := by rw [𝓁                           hLnd]; rfl
  have hrem : (𝒥           \ Ls).card = n - 4 := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , hLcard]
  rcases hn with rfl | rfl
  · obtain ⟨x, y, hxy, hUeq⟩ := 𝓂.mp                  hrem
    have hnotL : ∀ u ∈ ({x, y} : Finset (Fin 6)), u ∉ [v0, v1, v2, v3] := fun u hu hm =>
      (𝒡.mp                (hUeq ▸ hu)).2 (𝓛.mpr                 hm)
    have hcomm : ∀ w : Fin 6, w ≠ x → w ≠ y → (G.Adj x w ↔ G.Adj y w) := fun w hwx hwy => by
      have hwL : w ∈ [v0, v1, v2, v3] := by
        by_contra hnL
        have hm : w ∈ ({x, y} : Finset (Fin 6)) := hUeq ▸ 𝒡.mpr                ⟨𝒞               w, by simpa [Ls] using hnL⟩
        simp only [𝒝                , 𝒜                   ] at hm
        rcases hm with rfl | rfl
        · exact hwx rfl
        · exact hwy rfl
      exact ⟨fun h => absurd h (hnoL x (hnotL x (by simp)) w hwL), fun h => absurd h (hnoL y (hnotL y (by simp)) w hwL)⟩
    by_cases exy : G.Adj x y
    · exact htw ⟨x, y, Or.inl ⟨hxy, exy, hcomm⟩⟩
    · exact htw ⟨x, y, Or.inr ⟨hxy, exy, hcomm⟩⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, hUeq⟩ := 𝓯.mp                    hrem
    have hnotL : ∀ u ∈ ({x, y, z} : Finset (Fin 7)), u ∉ [v0, v1, v2, v3] := fun u hu hm =>
      (𝒡.mp                (hUeq ▸ hu)).2 (𝓛.mpr                 hm)
    let f3 : Fin 3 → Fin 7 := ![x, y, z]
    have hf3 : 𝒨                  f3 := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [f3] at hij ⊢ <;>
        first | exact absurd hij hxy | exact absurd hij.symm hxy | exact absurd hij hxz
              | exact absurd hij.symm hxz | exact absurd hij hyz | exact absurd hij.symm hyz
    obtain ⟨a, b, htab⟩ := n3_hasTwin (G.comap f3)
    have hmem3 : ∀ i : Fin 3, f3 i ∈ ({x, y, z} : Finset (Fin 7)) := fun i => by fin_cases i <;> simp [f3]
    have hcomm : ∀ (hc : ∀ k : Fin 3, k ≠ a → k ≠ b → (G.Adj (f3 a) (f3 k) ↔ G.Adj (f3 b) (f3 k))) (w : Fin 7),
        w ≠ f3 a → w ≠ f3 b → (G.Adj (f3 a) w ↔ G.Adj (f3 b) w) := fun hc w hwa hwb => by
      by_cases hwL : w ∈ [v0, v1, v2, v3]
      · exact ⟨fun h => absurd h (hnoL _ (hnotL _ (hmem3 a)) w hwL), fun h => absurd h (hnoL _ (hnotL _ (hmem3 b)) w hwL)⟩
      · have hwU : w ∈ ({x, y, z} : Finset (Fin 7)) := hUeq ▸ 𝒡.mpr                ⟨𝒞               w, by simpa [Ls] using hwL⟩
        simp only [𝒝                , 𝒜                   ] at hwU
        have hexk : ∃ k : Fin 3, w = f3 k := by
          rcases hwU with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        obtain ⟨k, rfl⟩ := hexk
        exact hc k (fun h => hwa (by rw [h])) (fun h => hwb (by rw [h]))
    rcases htab with ⟨hab, eab, hc⟩ | ⟨hab, hnab, hc⟩
    · exact htw ⟨f3 a, f3 b, Or.inl ⟨hf3.ne hab, eab, hcomm hc⟩⟩
    · exact htw ⟨f3 a, f3 b, Or.inr ⟨hf3.ne hab, hnab, hcomm hc⟩⟩

lemma n6_tree_len5_W21 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G) (hac : Acyclic G)
    (hdeg1 : ∀ v : Fin 6, 1 ≤ deg G v) (v0 v1 v2 v3 v4 : Fin 6)
    (hLnd : ([v0, v1, v2, v3, v4] : List (Fin 6)).Nodup)
    (hLch : AdjChain G [v0, v1, v2, v3, v4])
    (hLmax : ∀ P : List (Fin 6), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ 5) :
    Nonempty (G ≃g graphW21) := by
  have hLcard : ([v0, v1, v2, v3, v4] : List (Fin 6)).toFinset.card = 5 := by
    rw [𝓁                           hLnd]; rfl
  have hrem1 : (𝒥           \ ([v0, v1, v2, v3, v4] : List (Fin 6)).toFinset).card = 1 := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , hLcard]
  obtain ⟨x, hx_eq⟩ := 𝓆.mp                  hrem1
  have hx_mem : x ∈ 𝒥           \ ([v0, v1, v2, v3, v4] : List (Fin 6)).toFinset := by rw [hx_eq]; simp
  have hxL : x ∉ [v0, v1, v2, v3, v4] := by
    rw [𝒡               , 𝓛                ] at hx_mem; exact hx_mem.2
  have hall6 : ∀ w : Fin 6, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = x := fun w => by
    by_cases hw : w ∈ ([v0, v1, v2, v3, v4] : List (Fin 6)).toFinset
    · rw [𝓛                ] at hw; simp only [𝓐            , 𝓧               , or_false] at hw
      rcases hw with h | h | h | h | h <;> simp [h]
    · have : w ∈ ({x} : Finset (Fin 6)) := hx_eq ▸ 𝒡.mpr                ⟨𝒞               w, hw⟩
      simp only [𝒜                   ] at this; simp [this]
  have hlen5 : ([v0, v1, v2, v3, v4] : List (Fin 6)).length = 5 := rfl
  have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 5) →
      ¬ G.Adj ([v0, v1, v2, v3, v4][i]'(by omega)) ([v0, v1, v2, v3, v4][j]'(by omega)) :=
    fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4] hLnd hLch i j hij (by omega)
  have hn02 : ¬ G.Adj v0 v2 := hnochord 0 2 (by omega) (by omega)
  have hn03 : ¬ G.Adj v0 v3 := hnochord 0 3 (by omega) (by omega)
  have hn04 : ¬ G.Adj v0 v4 := hnochord 0 4 (by omega) (by omega)
  have hn13 : ¬ G.Adj v1 v3 := hnochord 1 3 (by omega) (by omega)
  have hn14 : ¬ G.Adj v1 v4 := hnochord 1 4 (by omega) (by omega)
  have hn24 : ¬ G.Adj v2 v4 := hnochord 2 4 (by omega) (by omega)
  have hnx0 : ¬ G.Adj x v0 := fun h => by
    have := hLmax (x :: [v0, v1, v2, v3, v4]) (by simp) (𝒪.mpr               ⟨hxL, hLnd⟩) ⟨h, hLch⟩
    simp at this
  have hnx4 : ¬ G.Adj x v4 := fun h => by
    have hnd' : ([v0, v1, v2, v3, v4, x] : List (Fin 6)).Nodup := by
      simpa using nodup_append_singleton hLnd hxL
    have := hLmax [v0, v1, v2, v3, v4, x] (by simp) hnd' ⟨hLch.1, hLch.2.1, hLch.2.2.1, hLch.2.2.2.1, h.symm, trivial⟩
    simp at this
  have hx_atmost1 : ∀ i j : ℕ, (hij : i < j) → (hj : j < 5) →
      G.Adj x ([v0, v1, v2, v3, v4][i]'(by omega)) → G.Adj x ([v0, v1, v2, v3, v4][j]'(by omega)) → False :=
    fun i j hij hj ei ej => acyclic_ext_atmost1 hac [v0, v1, v2, v3, v4] hLnd hLch x hxL i j hij (by omega) ei ej
  have hnx1 : ¬ G.Adj x v1 := fun hx1 => by
    have hnx2 : ¬ G.Adj x v2 := fun hx2 => hx_atmost1 1 2 (by omega) (by omega) hx1 hx2
    have hnx3 : ¬ G.Adj x v3 := fun hx3 => hx_atmost1 1 3 (by omega) (by omega) hx1 hx3
    refine htw ⟨x, v0, Or.inr ⟨fun h => hxL (by simp [h]), hnx0, fun z hzx hz0 => ?_⟩⟩
    rcases hall6 z with hz | hz | hz | hz | hz | hz
    · exact absurd hz hz0
    · rw [hz]; exact ⟨fun _ => hLch.1, fun _ => hx1⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx2, fun h => absurd h hn02⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx3, fun h => absurd h hn03⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx4, fun h => absurd h hn04⟩
    · exact absurd hz hzx
  have hnx3 : ¬ G.Adj x v3 := fun hx3 => by
    have hnx2 : ¬ G.Adj x v2 := fun hx2 => hx_atmost1 2 3 (by omega) (by omega) hx2 hx3
    refine htw ⟨x, v4, Or.inr ⟨fun h => hxL (by simp [h]), hnx4, fun z hzx hz4 => ?_⟩⟩
    rcases hall6 z with hz | hz | hz | hz | hz | hz
    · rw [hz]; exact ⟨fun h => absurd h hnx0, fun h => absurd h.symm hn04⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx1, fun h => absurd h.symm hn14⟩
    · rw [hz]; exact ⟨fun h => absurd h hnx2, fun h => absurd h.symm hn24⟩
    · rw [hz]; exact ⟨fun _ => hLch.2.2.2.1.symm, fun _ => hx3⟩
    · exact absurd hz hz4
    · exact absurd hz hzx
  have ex2 : G.Adj x v2 := by
    obtain ⟨w, hw⟩ := 𝓈.mp               (by have := hdeg1 x; change 1 ≤ (nbhd G x).card at this; omega : 0 < (nbhd G x).card)
    rw [mem_nbhd] at hw
    rcases hall6 w with hw' | hw' | hw' | hw' | hw' | hw'
    · exact absurd (hw' ▸ hw) hnx0
    · exact absurd (hw' ▸ hw) hnx1
    · exact hw' ▸ hw
    · exact absurd (hw' ▸ hw) hnx3
    · exact absurd (hw' ▸ hw) hnx4
    · exact absurd (hw' ▸ hw) G.irrefl
  let f : Fin 6 → Fin 6 := ![v4, v0, x, v1, v3, v2]
  have hsurj : 𝒾                   f := fun w => by
    rcases hall6 w with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  let e := equivOfInj f (𝒷.mpr                               hsurj)
  have e01 := hLch.1; have e12 := hLch.2.1; have e23 := hLch.2.2.1; have e34 := hLch.2.2.2.1
  let iso : graphW21 ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j; change G.Adj (f i) (f j) ↔ graphW21.Adj i j
        fin_cases i <;> fin_cases j <;>
          simp [f, graphW21, graphOfMat, matW21,
            e01, e01.symm, e12, e12.symm, e23, e23.symm, e34, e34.symm, ex2, ex2.symm,
            hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04,
            hn13, not_adj_symm hn13, hn14, not_adj_symm hn14, hn24, not_adj_symm hn24,
            hnx0, not_adj_symm hnx0, hnx1, not_adj_symm hnx1, hnx3, not_adj_symm hnx3,
            hnx4, not_adj_symm hnx4] }
  exact ⟨iso.symm⟩

lemma n6_twinFree_tree_classify (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (hac : Acyclic G) (hdeg1 : ∀ v : Fin 6, 1 ≤ deg G v) :
    Nonempty (G ≃g pathGraph 6) ∨ Nonempty (G ≃g graphW21) := by
  obtain ⟨L, hLne, hLnd, hLch, hLmax⟩ := exists_longest_simple_path (by omega) G
  have hLle6 : L.length ≤ 6 := by
    rw [← 𝓁                           hLnd]; exact (𝓡                   _).trans (by simp)
  have hLge2 : 2 ≤ L.length := by
    obtain ⟨w, hw⟩ := 𝓈.mp               (by have := hdeg1 0; change 1 ≤ (nbhd G 0).card at this; omega : 0 < (nbhd G 0).card)
    rw [mem_nbhd] at hw
    exact hLmax [0, w] (by simp) (by simp [G.ne_of_adj hw]) ⟨hw, trivial⟩
  have hLge4 := acyclic_twinFree_path_ge4 G htw hac L hLnd hLch hLmax hLge2
  have hLcases : L.length = 4 ∨ L.length = 5 ∨ L.length = 6 := by omega
  rcases hLcases with h4 | h5 | h6
  · match L with
    | [v0, v1, v2, v3] =>
      exact False.elim (acyclic_twinFree_len4_false (Or.inl rfl) G htw hac v0 v1 v2 v3 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3))
  · match L with
    | [v0, v1, v2, v3, v4] =>
      exact Or.inr (n6_tree_len5_W21 G htw hac hdeg1 v0 v1 v2 v3 v4 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3))
  · match L with
    | [v0, v1, v2, v3, v4, v5] =>
      left
      let f : Fin 6 → Fin 6 := ![v0, v1, v2, v3, v4, v5]
      have hlen6 : ([v0, v1, v2, v3, v4, v5] : List (Fin 6)).length = 6 := rfl
      have hf : 𝒨                  f := by
        intro a b hab
        have h1 : ([v0, v1, v2, v3, v4, v5] : List (Fin 6))[a.val]'(by omega) =
            ([v0, v1, v2, v3, v4, v5] : List (Fin 6))[b.val]'(by omega) := by
          fin_cases a <;> fin_cases b <;> first | rfl | simpa [f] using hab
        exact Fin.ext ((𝔂                          hLnd).mp h1)
      let e := equivOfInj f hf
      have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 6) →
          ¬ G.Adj ([v0, v1, v2, v3, v4, v5][i]'(by omega)) ([v0, v1, v2, v3, v4, v5][j]'(by omega)) :=
        fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4, v5] hLnd hLch i j hij (by omega)
      have e01 := hLch.1; have e12 := hLch.2.1; have e23 := hLch.2.2.1
      have e34 := hLch.2.2.2.1; have e45 := hLch.2.2.2.2.1
      have hn02 : ¬ G.Adj v0 v2 := hnochord 0 2 (by omega) (by omega)
      have hn03 : ¬ G.Adj v0 v3 := hnochord 0 3 (by omega) (by omega)
      have hn04 : ¬ G.Adj v0 v4 := hnochord 0 4 (by omega) (by omega)
      have hn05 : ¬ G.Adj v0 v5 := hnochord 0 5 (by omega) (by omega)
      have hn13 : ¬ G.Adj v1 v3 := hnochord 1 3 (by omega) (by omega)
      have hn14 : ¬ G.Adj v1 v4 := hnochord 1 4 (by omega) (by omega)
      have hn15 : ¬ G.Adj v1 v5 := hnochord 1 5 (by omega) (by omega)
      have hn24 : ¬ G.Adj v2 v4 := hnochord 2 4 (by omega) (by omega)
      have hn25 : ¬ G.Adj v2 v5 := hnochord 2 5 (by omega) (by omega)
      have hn35 : ¬ G.Adj v3 v5 := hnochord 3 5 (by omega) (by omega)
      let iso : pathGraph 6 ≃g G :=
        { toEquiv := e
          map_rel_iff' := by
            intro i j; change G.Adj (f i) (f j) ↔ (pathGraph 6).Adj i j
            fin_cases i <;> fin_cases j <;>
              simp [f, pathGraph_adj,
                e01, e01.symm, e12, e12.symm, e23, e23.symm, e34, e34.symm, e45, e45.symm,
                hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04,
                hn05, not_adj_symm hn05, hn13, not_adj_symm hn13, hn14, not_adj_symm hn14,
                hn15, not_adj_symm hn15, hn24, not_adj_symm hn24, hn25, not_adj_symm hn25,
                hn35, not_adj_symm hn35] }
      exact ⟨iso.symm⟩

lemma H1_at_6_twinFree_noC456 (G : SimpleGraph (Fin 6)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6) :
    q G + q Gᶜ ≤ 6 + 2 := by
  have he6 := n6_twinFree_noC456_edges_le_6 G htw h4 h5 h6
  have hec9 : 9 ≤ edgeCount Gᶜ := by
    have hsum := edgeCount_add_compl G
    have h15 : 6 * (6 - 1) / 2 = 15 := rfl
    rw [h15] at hsum; omega
  have htwc : ¬ HasTwin Gᶜ := fun h => htw (hasTwin_compl.mp h)
  have hc6c : HasCycle Gᶜ 6 := n6_dense_C6 Gᶜ htwc hec9
  have hqc3 : q Gᶜ ≤ 3 := by have := q_le_of_cycle6 hc6c; omega
  by_cases h3 : HasCycle G 3
  · have := q_le_of_cycle3 h3; omega
  · by_cases hiso : ∃ v : Fin 6, deg G v = 0
    · obtain ⟨v, hv⟩ := hiso
      have hv0 : ∀ w, ¬ G.Adj v w := fun w hw => by
        have := 𝓈.mpr               ⟨w, mem_nbhd.mpr hw⟩; change 0 < deg G v at this; omega
      have hq5 : q G ≤ 5 := (q_le_of_isolated (by omega) G v hv0).trans (q_le_card _)
      omega
    · push Not at hiso
      have hdeg1 : ∀ v : Fin 6, 1 ≤ deg G v := fun v => 𝕀                  (hiso v)
      rcases n6_twinFree_tree_classify G htw (acyclic_of_no_cycles6 (by omega) h3 h4 h5 h6) hdeg1 with
        hP6 | hW21
      · obtain ⟨eP6⟩ := hP6
        have hqc2 : q Gᶜ ≤ 2 := by
          obtain ⟨ec⟩ := iso_compl eP6
          rw [q_iso ec]; exact q_P6c_le_two
        have := q_le_card G; omega
      · obtain ⟨eW21⟩ := hW21
        have hq5 : q G ≤ 5 := by rw [q_iso eW21]; exact q_graphW21_le_five
        omega

lemma H1_at_6 (G : SimpleGraph (Fin 6)) : q G + q Gᶜ ≤ 6 + 2 := by
  by_cases htw : HasTwin G
  · obtain ⟨u, v, ht⟩ := htw
    by_cases hP5 : Nonempty (delVert G v ≃g pathGraph 5)
    · obtain ⟨eP5⟩ := hP5; exact twinExt_P5 G u v ht eP5
    · by_cases hP5c : Nonempty (delVert G v ≃g (pathGraph 5)ᶜ)
      · obtain ⟨eP5c⟩ := hP5c
        obtain ⟨ec⟩ := iso_compl eP5c
        rw [compl_compl, delVert_compl] at ec
        have := twinExt_P5 Gᶜ u v (isTwin_compl.mpr ht) ec
        rw [compl_compl] at this; omega
      · by_cases hT : Nonempty (delVert G v ≃g T22)
        · obtain ⟨eT⟩ := hT; exact twinExt_T22 G u v ht eT
        · exact twin_induction G u v ht (H1_at_5 (delVert G v) hP5 hP5c hT)
  · by_cases hG : HasCycle G 4 ∨ HasCycle G 5 ∨ HasCycle G 6
    · have hqG4 : q G ≤ 4 := by
        rcases hG with h4 | h5 | h6
        · have := q_le_of_cycle4 h4; omega
        · have := q_le_of_cycle5 h5; omega
        · have := q_le_of_cycle6 h6; omega
      by_cases hGc : HasCycle Gᶜ 4 ∨ HasCycle Gᶜ 5 ∨ HasCycle Gᶜ 6
      · have hqGc4 : q Gᶜ ≤ 4 := by
          rcases hGc with h4 | h5 | h6
          · have := q_le_of_cycle4 h4; omega
          · have := q_le_of_cycle5 h5; omega
          · have := q_le_of_cycle6 h6; omega
        omega
      · push Not at hGc
        have htwc : ¬ HasTwin Gᶜ := fun h => htw (hasTwin_compl.mp h)
        have := H1_at_6_twinFree_noC456 Gᶜ htwc hGc.1 hGc.2.1 hGc.2.2
        rw [compl_compl] at this; omega
    · push Not at hG
      exact H1_at_6_twinFree_noC456 G htw hG.1 hG.2.1 hG.2.2

-- ---- Case n = 7 ----

lemma q_compl_le_two_of_map_H7 {G : SimpleGraph (Fin 7)} (f : Fin 7 → Fin 7)
    (hsurj : 𝒾                   f) (eH : Fin 7 ≃ Fin 7)
    (hsub : ∀ i j : Fin 7, G.Adj (f i) (f j) → graphH7.Adj (eH i) (eH j)) : q Gᶜ ≤ 2 := by
  let ef := equivOfInj f (𝒷.mpr                               hsurj)
  refine q_compl_le_two_of_sub_H7 (ef.symm.trans eH) fun u v huv => ?_
  have hu : f (ef.symm u) = u := ef.apply_symm_apply u
  have hv : f (ef.symm v) = v := ef.apply_symm_apply v
  exact hsub (ef.symm u) (ef.symm v) (by rwa [hu, hv])

lemma q_eq_of_map_iso {G H : SimpleGraph (Fin 7)} (f : Fin 7 → Fin 7)
    (hsurj : 𝒾                   f) (hiff : ∀ i j : Fin 7, G.Adj (f i) (f j) ↔ H.Adj i j) :
    q G = q H := by
  let ef := equivOfInj f (𝒷.mpr                               hsurj)
  exact (q_iso ({ toEquiv := ef, map_rel_iff' := fun {i j} => hiff i j } : H ≃g G)).symm

def eH7_P7 : Fin 7 ≃ Fin 7 :=
  { toFun := ![0, 3, 4, 2, 5, 1, 6], invFun := ![0, 5, 3, 1, 2, 4, 6],
    left_inv := by decide, right_inv := by decide }

def eH7_S421 : Fin 7 ≃ Fin 7 :=
  { toFun := ![0, 6, 1, 3, 5, 4, 2], invFun := ![0, 2, 6, 3, 5, 4, 1],
    left_inv := by decide, right_inv := by decide }

def eH7_T33 : Fin 7 ≃ Fin 7 :=
  { toFun := ![0, 1, 6, 3, 4, 5, 2], invFun := ![0, 1, 6, 3, 4, 5, 2],
    left_inv := by decide, right_inv := by decide }

def eH7_T42 : Fin 7 ≃ Fin 7 :=
  { toFun := ![0, 1, 6, 3, 4, 2, 5], invFun := ![0, 1, 5, 3, 4, 6, 2],
    left_inv := by decide, right_inv := by decide }

lemma n7_tree_len5_W30 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hac : Acyclic G)
    (hdeg1 : ∀ v : Fin 7, 1 ≤ deg G v) (v0 v1 v2 v3 v4 : Fin 7)
    (hLnd : ([v0, v1, v2, v3, v4] : List (Fin 7)).Nodup)
    (hLch : AdjChain G [v0, v1, v2, v3, v4])
    (hLmax : ∀ P : List (Fin 7), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ 5) :
    q G ≤ 5 := by
  let Ls := ([v0, v1, v2, v3, v4] : List (Fin 7)).toFinset
  have hLcard : Ls.card = 5 := by rw [𝓁                           hLnd]; rfl
  have hrem2 : (𝒥           \ Ls).card = 2 := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , hLcard]
  obtain ⟨x, y, hxy, hUeq⟩ := 𝓂.mp                  hrem2
  have hnotL : ∀ u ∈ ({x, y} : Finset (Fin 7)), u ∉ [v0, v1, v2, v3, v4] := fun u hu hmem => by
    have hm : u ∈ 𝒥           \ Ls := hUeq ▸ hu
    rw [𝒡               , 𝓛                ] at hm; exact hm.2 hmem
  have hall7 : ∀ w : Fin 7, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = x ∨ w = y := fun w => by
    by_cases hw : w ∈ Ls
    · rw [𝓛                ] at hw; simp only [𝓐            , 𝓧               , or_false] at hw
      rcases hw with h | h | h | h | h <;> simp [h]
    · have : w ∈ ({x, y} : Finset (Fin 7)) := hUeq ▸ 𝒡.mpr                ⟨𝒞               w, hw⟩
      simp only [𝒝                , 𝒜                   ] at this; rcases this with h | h <;> simp [h]
  have hlen5 : ([v0, v1, v2, v3, v4] : List (Fin 7)).length = 5 := rfl
  have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 5) →
      ¬ G.Adj ([v0, v1, v2, v3, v4][i]'(by omega)) ([v0, v1, v2, v3, v4][j]'(by omega)) :=
    fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4] hLnd hLch i j hij (by omega)
  have hn02 : ¬ G.Adj v0 v2 := hnochord 0 2 (by omega) (by omega)
  have hn03 : ¬ G.Adj v0 v3 := hnochord 0 3 (by omega) (by omega)
  have hn04 : ¬ G.Adj v0 v4 := hnochord 0 4 (by omega) (by omega)
  have hn13 : ¬ G.Adj v1 v3 := hnochord 1 3 (by omega) (by omega)
  have hn14 : ¬ G.Adj v1 v4 := hnochord 1 4 (by omega) (by omega)
  have hn24 : ¬ G.Adj v2 v4 := hnochord 2 4 (by omega) (by omega)
  have hno04 : ∀ u ∈ ({x, y} : Finset (Fin 7)), ¬ G.Adj u v0 ∧ ¬ G.Adj u v4 := fun u hu => by
    have huL := hnotL u hu
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hLmax (u :: [v0, v1, v2, v3, v4]) (by simp) (𝒪.mpr               ⟨huL, hLnd⟩) ⟨h, hLch⟩; simp at this
    · have hnd' : ([v0, v1, v2, v3, v4, u] : List (Fin 7)).Nodup := by simpa using nodup_append_singleton hLnd huL
      have := hLmax [v0, v1, v2, v3, v4, u] (by simp) hnd' ⟨hLch.1, hLch.2.1, hLch.2.2.1, hLch.2.2.2.1, h.symm, trivial⟩; simp at this
  have hu_atmost1 : ∀ u ∈ ({x, y} : Finset (Fin 7)), ∀ i j : ℕ, (hij : i < j) → (hj : j < 5) →
      G.Adj u ([v0, v1, v2, v3, v4][i]'(by omega)) → G.Adj u ([v0, v1, v2, v3, v4][j]'(by omega)) → False :=
    fun u hu i j hij hj ei ej => acyclic_ext_atmost1 hac [v0, v1, v2, v3, v4] hLnd hLch u (hnotL u hu) i j hij (by change j < 5; omega) ei ej
  by_cases exy : G.Adj x y
  · have hnd1 := 𝒪.mp               hLnd; have hnd2 := 𝒪.mp               hnd1.2; have hnd3 := 𝒪.mp               hnd2.2
    have h01 : v0 ≠ v1 := fun h => hnd1.1 (by simp [h])
    have h02 : v0 ≠ v2 := fun h => hnd1.1 (by simp [h])
    have h03 : v0 ≠ v3 := fun h => hnd1.1 (by simp [h])
    have h12 : v1 ≠ v2 := fun h => hnd2.1 (by simp [h])
    have h13 : v1 ≠ v3 := fun h => hnd2.1 (by simp [h])
    have h23 : v2 ≠ v3 := fun h => hnd3.1 (by simp [h])
    have hno13 : ∀ u v : Fin 7, u ∈ ({x, y} : Finset (Fin 7)) → v ∈ ({x, y} : Finset (Fin 7)) →
        G.Adj u v → ¬ G.Adj u v1 ∧ ¬ G.Adj u v3 := fun u v hu hv euv => by
      have huL := hnotL u hu; have hvL := hnotL v hv; have huv := G.ne_of_adj euv
      refine ⟨fun hu1 => ?_, fun hu3 => ?_⟩
      · have hnd6 : ([v, u, v1, v2, v3, v4] : List (Fin 7)).Nodup :=
          𝒪.mpr               ⟨fun h => by
            rcases 𝓐.mp             h with h1 | h1
            · exact huv h1.symm
            · exact hvL (𝓰                    v0 h1),
            𝒪.mpr               ⟨fun h => huL (𝓰                    v0 h), hnd1.2⟩⟩
        have := hLmax [v, u, v1, v2, v3, v4] (by simp) hnd6 ⟨euv.symm, hu1, hLch.2.1, hLch.2.2.1, hLch.2.2.2.1, trivial⟩; simp at this
      · have hnd4r : ([v3, v2, v1, v0] : List (Fin 7)).Nodup := by
          simp [h23.symm, h13.symm, h03.symm, h12.symm, h02.symm, h01.symm]
        have hsub : ∀ t ∈ ([v3, v2, v1, v0] : List (Fin 7)), t ∈ [v0, v1, v2, v3, v4] := fun t ht => by
          simp only [𝓐            , 𝓧               , or_false] at ht ⊢; rcases ht with h | h | h | h <;> simp [h]
        have hnd6 : ([v, u, v3, v2, v1, v0] : List (Fin 7)).Nodup :=
          𝒪.mpr               ⟨fun h => by
            rcases 𝓐.mp             h with h1 | h1
            · exact huv h1.symm
            · exact hvL (hsub _ h1),
            𝒪.mpr               ⟨fun h => huL (hsub _ h), hnd4r⟩⟩
        have := hLmax [v, u, v3, v2, v1, v0] (by simp) hnd6 ⟨euv.symm, hu3, hLch.2.2.1.symm, hLch.2.1.symm, hLch.1.symm, trivial⟩; simp at this
    have hx04 := hno04 x (by simp); have hy04 := hno04 y (by simp)
    have hx13 := hno13 x y (by simp) (by simp) exy; have hy13 := hno13 y x (by simp) (by simp) exy.symm
    have hxv2 : x ≠ v2 := fun h => hnotL x (by simp) (by simp [h])
    have hyv2 : y ≠ v2 := fun h => hnotL y (by simp) (by simp [h])
    have hnot_both : ¬ (G.Adj x v2 ∧ G.Adj y v2) := fun ⟨hx2, hy2⟩ =>
      hac [x, y, v2] (by simp) (by simp [hxy, hxv2, hyv2]) ⟨exy, hy2, trivial⟩ x v2 rfl rfl hx2.symm
    have hnot_neither : G.Adj x v2 ∨ G.Adj y v2 := by
      by_contra hn; push Not at hn
      refine htw ⟨x, y, Or.inl ⟨hxy, exy, fun w hwx hwy => ?_⟩⟩
      rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
      · rw [hw]; exact ⟨fun h => absurd h hx04.1, fun h => absurd h hy04.1⟩
      · rw [hw]; exact ⟨fun h => absurd h hx13.1, fun h => absurd h hy13.1⟩
      · rw [hw]; exact ⟨fun h => absurd h hn.1, fun h => absurd h hn.2⟩
      · rw [hw]; exact ⟨fun h => absurd h hx13.2, fun h => absurd h hy13.2⟩
      · rw [hw]; exact ⟨fun h => absurd h hx04.2, fun h => absurd h hy04.2⟩
      · exact absurd hw hwx
      · exact absurd hw hwy
    have hfinish : ∀ p1 p2 : Fin 7, (∀ w : Fin 7, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = p1 ∨ w = p2) →
        G.Adj p1 p2 → G.Adj p1 v2 → ¬ G.Adj p1 v0 → ¬ G.Adj p1 v1 → ¬ G.Adj p1 v3 → ¬ G.Adj p1 v4 →
        ¬ G.Adj p2 v0 → ¬ G.Adj p2 v1 → ¬ G.Adj p2 v2 → ¬ G.Adj p2 v3 → ¬ G.Adj p2 v4 → q G ≤ 5 := by
      intro p1 p2 hall' epq ep2 hp0 hp1 hp3 hp4 hq0 hq1 hq2 hq3 hq4
      let f : Fin 7 → Fin 7 := ![p2, v0, v4, v3, v1, p1, v2]
      have hsurj : 𝒾                   f := fun w => by
        rcases hall' w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
      have e01 := hLch.1; have e12 := hLch.2.1; have e23 := hLch.2.2.1; have e34 := hLch.2.2.2.1
      rw [q_eq_of_map_iso f hsurj (H := graphW30) (fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [f, graphW30, graphOfMat, matW30,
            e01, e01.symm, e12, e12.symm, e23, e23.symm, e34, e34.symm, epq, epq.symm, ep2, ep2.symm,
            hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04,
            hn13, not_adj_symm hn13, hn14, not_adj_symm hn14, hn24, not_adj_symm hn24,
            hp0, not_adj_symm hp0, hp1, not_adj_symm hp1, hp3, not_adj_symm hp3, hp4, not_adj_symm hp4,
            hq0, not_adj_symm hq0, hq1, not_adj_symm hq1, hq2, not_adj_symm hq2, hq3, not_adj_symm hq3, hq4, not_adj_symm hq4])]
      exact q_graphW30_le_five
    rcases hnot_neither with hx2 | hy2
    · exact hfinish x y hall7 exy hx2 hx04.1 hx13.1 hx13.2 hx04.2 hy04.1 hy13.1 (fun h => hnot_both ⟨hx2, h⟩) hy13.2 hy04.2
    · exact hfinish y x (fun w => by rcases hall7 w with h | h | h | h | h | h | h <;> simp [h])
        exy.symm hy2 hy04.1 hy13.1 hy13.2 hy04.2 hx04.1 hx13.1 (fun h => hnot_both ⟨h, hy2⟩) hx13.2 hx04.2
  · exfalso
    have hmust2 : ∀ u ∈ ({x, y} : Finset (Fin 7)), G.Adj u v2 ∧ ¬ G.Adj u v1 ∧ ¬ G.Adj u v3 := fun u hu => by
      have hu04 := hno04 u hu; have huL := hnotL u hu
      have hnuU : ∀ w ∈ ({x, y} : Finset (Fin 7)), ¬ G.Adj u w := fun w hw => by
        simp only [𝒝                , 𝒜                   ] at hu hw
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;>
          first | exact G.irrefl | exact exy | exact not_adj_symm exy
      have hnu1 : ¬ G.Adj u v1 := fun hu1 => by
        have hnu2 : ¬ G.Adj u v2 := fun hu2 => hu_atmost1 u hu 1 2 (by omega) (by omega) hu1 hu2
        have hnu3 : ¬ G.Adj u v3 := fun hu3 => hu_atmost1 u hu 1 3 (by omega) (by omega) hu1 hu3
        refine htw ⟨u, v0, Or.inr ⟨fun h => huL (by simp [h]), hu04.1, fun w hwu hw0 => ?_⟩⟩
        rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
        · exact absurd hw hw0
        · rw [hw]; exact ⟨fun _ => hLch.1, fun _ => hu1⟩
        · rw [hw]; exact ⟨fun h => absurd h hnu2, fun h => absurd h hn02⟩
        · rw [hw]; exact ⟨fun h => absurd h hnu3, fun h => absurd h hn03⟩
        · rw [hw]; exact ⟨fun h => absurd h hu04.2, fun h => absurd h hn04⟩
        · rw [hw]; exact ⟨fun h => absurd h (hnuU x (by simp)), fun h => absurd h.symm (hno04 x (by simp)).1⟩
        · rw [hw]; exact ⟨fun h => absurd h (hnuU y (by simp)), fun h => absurd h.symm (hno04 y (by simp)).1⟩
      have hnu3 : ¬ G.Adj u v3 := fun hu3 => by
        have hnu2 : ¬ G.Adj u v2 := fun hu2 => hu_atmost1 u hu 2 3 (by omega) (by omega) hu2 hu3
        refine htw ⟨u, v4, Or.inr ⟨fun h => huL (by simp [h]), hu04.2, fun w hwu hw4 => ?_⟩⟩
        rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
        · rw [hw]; exact ⟨fun h => absurd h hu04.1, fun h => absurd h.symm hn04⟩
        · rw [hw]; exact ⟨fun h => absurd h hnu1, fun h => absurd h.symm hn14⟩
        · rw [hw]; exact ⟨fun h => absurd h hnu2, fun h => absurd h.symm hn24⟩
        · rw [hw]; exact ⟨fun _ => hLch.2.2.2.1.symm, fun _ => hu3⟩
        · exact absurd hw hw4
        · rw [hw]; exact ⟨fun h => absurd h (hnuU x (by simp)), fun h => absurd h.symm (hno04 x (by simp)).2⟩
        · rw [hw]; exact ⟨fun h => absurd h (hnuU y (by simp)), fun h => absurd h.symm (hno04 y (by simp)).2⟩
      have hu2 : G.Adj u v2 := by
        obtain ⟨w, hw⟩ := 𝓈.mp               (by have := hdeg1 u; change 1 ≤ (nbhd G u).card at this; omega : 0 < (nbhd G u).card)
        rw [mem_nbhd] at hw
        rcases hall7 w with hw' | hw' | hw' | hw' | hw' | hw' | hw'
        · exact absurd (hw' ▸ hw) hu04.1
        · exact absurd (hw' ▸ hw) hnu1
        · exact hw' ▸ hw
        · exact absurd (hw' ▸ hw) hnu3
        · exact absurd (hw' ▸ hw) hu04.2
        · exact absurd (hw' ▸ hw) (hnuU x (by simp))
        · exact absurd (hw' ▸ hw) (hnuU y (by simp))
      exact ⟨hu2, hnu1, hnu3⟩
    have hx := hmust2 x (by simp); have hy := hmust2 y (by simp)
    have hx04 := hno04 x (by simp); have hy04 := hno04 y (by simp)
    refine htw ⟨x, y, Or.inr ⟨hxy, exy, fun w hwx hwy => ?_⟩⟩
    rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
    · rw [hw]; exact ⟨fun h => absurd h hx04.1, fun h => absurd h hy04.1⟩
    · rw [hw]; exact ⟨fun h => absurd h hx.2.1, fun h => absurd h hy.2.1⟩
    · rw [hw]; exact ⟨fun _ => hy.1, fun _ => hx.1⟩
    · rw [hw]; exact ⟨fun h => absurd h hx.2.2, fun h => absurd h hy.2.2⟩
    · rw [hw]; exact ⟨fun h => absurd h hx04.2, fun h => absurd h hy04.2⟩
    · exact absurd hw hwx
    · exact absurd hw hwy

lemma n7_tree_len6_H7 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hac : Acyclic G)
    (hdeg1 : ∀ v : Fin 7, 1 ≤ deg G v) (v0 v1 v2 v3 v4 v5 : Fin 7)
    (hLnd : ([v0, v1, v2, v3, v4, v5] : List (Fin 7)).Nodup)
    (hLch : AdjChain G [v0, v1, v2, v3, v4, v5])
    (hLmax : ∀ P : List (Fin 7), P ≠ [] → P.Nodup → AdjChain G P → P.length ≤ 6) :
    q Gᶜ ≤ 2 := by
  let Ls := ([v0, v1, v2, v3, v4, v5] : List (Fin 7)).toFinset
  have hLcard : Ls.card = 6 := by rw [𝓁                           hLnd]; rfl
  have hrem1 : (𝒥           \ Ls).card = 1 := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , hLcard]
  obtain ⟨x, hx_eq⟩ := 𝓆.mp                  hrem1
  have hx_mem : x ∈ 𝒥           \ Ls := by rw [hx_eq]; simp
  have hxL : x ∉ [v0, v1, v2, v3, v4, v5] := by rw [𝒡               , 𝓛                ] at hx_mem; exact hx_mem.2
  have hall7 : ∀ w : Fin 7, w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = v4 ∨ w = v5 ∨ w = x := fun w => by
    by_cases hw : w ∈ Ls
    · rw [𝓛                ] at hw; simp only [𝓐            , 𝓧               , or_false] at hw
      rcases hw with h | h | h | h | h | h <;> simp [h]
    · have : w ∈ ({x} : Finset (Fin 7)) := hx_eq ▸ 𝒡.mpr                ⟨𝒞               w, hw⟩
      simp only [𝒜                   ] at this; simp [this]
  have hlen6 : ([v0, v1, v2, v3, v4, v5] : List (Fin 7)).length = 6 := rfl
  have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 6) →
      ¬ G.Adj ([v0, v1, v2, v3, v4, v5][i]'(by omega)) ([v0, v1, v2, v3, v4, v5][j]'(by omega)) :=
    fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4, v5] hLnd hLch i j hij (by omega)
  have hn02 : ¬ G.Adj v0 v2 := hnochord 0 2 (by omega) (by omega)
  have hn03 : ¬ G.Adj v0 v3 := hnochord 0 3 (by omega) (by omega)
  have hn04 : ¬ G.Adj v0 v4 := hnochord 0 4 (by omega) (by omega)
  have hn05 : ¬ G.Adj v0 v5 := hnochord 0 5 (by omega) (by omega)
  have hn13 : ¬ G.Adj v1 v3 := hnochord 1 3 (by omega) (by omega)
  have hn14 : ¬ G.Adj v1 v4 := hnochord 1 4 (by omega) (by omega)
  have hn15 : ¬ G.Adj v1 v5 := hnochord 1 5 (by omega) (by omega)
  have hn24 : ¬ G.Adj v2 v4 := hnochord 2 4 (by omega) (by omega)
  have hn25 : ¬ G.Adj v2 v5 := hnochord 2 5 (by omega) (by omega)
  have hn35 : ¬ G.Adj v3 v5 := hnochord 3 5 (by omega) (by omega)
  have hnx0 : ¬ G.Adj x v0 := fun h => by
    have := hLmax (x :: [v0, v1, v2, v3, v4, v5]) (by simp) (𝒪.mpr               ⟨hxL, hLnd⟩) ⟨h, hLch⟩; simp at this
  have hnx5 : ¬ G.Adj x v5 := fun h => by
    have hnd' : ([v0, v1, v2, v3, v4, v5, x] : List (Fin 7)).Nodup := by simpa using nodup_append_singleton hLnd hxL
    have := hLmax [v0, v1, v2, v3, v4, v5, x] (by simp) hnd' ⟨hLch.1, hLch.2.1, hLch.2.2.1, hLch.2.2.2.1, hLch.2.2.2.2.1, h.symm, trivial⟩; simp at this
  have hx_atmost1 : ∀ i j : ℕ, (hij : i < j) → (hj : j < 6) →
      G.Adj x ([v0, v1, v2, v3, v4, v5][i]'(by omega)) → G.Adj x ([v0, v1, v2, v3, v4, v5][j]'(by omega)) → False :=
    fun i j hij hj ei ej => acyclic_ext_atmost1 hac [v0, v1, v2, v3, v4, v5] hLnd hLch x hxL i j hij (by change j < 6; omega) ei ej
  have hnx1 : ¬ G.Adj x v1 := fun hx1 => by
    have hnx2 : ¬ G.Adj x v2 := fun h => hx_atmost1 1 2 (by omega) (by omega) hx1 h
    have hnx3 : ¬ G.Adj x v3 := fun h => hx_atmost1 1 3 (by omega) (by omega) hx1 h
    have hnx4 : ¬ G.Adj x v4 := fun h => hx_atmost1 1 4 (by omega) (by omega) hx1 h
    refine htw ⟨x, v0, Or.inr ⟨fun h => hxL (by simp [h]), hnx0, fun w hwx hw0 => ?_⟩⟩
    rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
    · exact absurd hw hw0
    · rw [hw]; exact ⟨fun _ => hLch.1, fun _ => hx1⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx2, fun h => absurd h hn02⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx3, fun h => absurd h hn03⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx4, fun h => absurd h hn04⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx5, fun h => absurd h hn05⟩
    · exact absurd hw hwx
  have hnx4 : ¬ G.Adj x v4 := fun hx4 => by
    have hnx2 : ¬ G.Adj x v2 := fun h => hx_atmost1 2 4 (by omega) (by omega) h hx4
    have hnx3 : ¬ G.Adj x v3 := fun h => hx_atmost1 3 4 (by omega) (by omega) h hx4
    refine htw ⟨x, v5, Or.inr ⟨fun h => hxL (by simp [h]), hnx5, fun w hwx hw5 => ?_⟩⟩
    rcases hall7 w with hw | hw | hw | hw | hw | hw | hw
    · rw [hw]; exact ⟨fun h => absurd h hnx0, fun h => absurd h.symm hn05⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx1, fun h => absurd h.symm hn15⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx2, fun h => absurd h.symm hn25⟩
    · rw [hw]; exact ⟨fun h => absurd h hnx3, fun h => absurd h.symm hn35⟩
    · rw [hw]; exact ⟨fun _ => hLch.2.2.2.2.1.symm, fun _ => hx4⟩
    · exact absurd hw hw5
    · exact absurd hw hwx
  have hx23 : G.Adj x v2 ∨ G.Adj x v3 := by
    obtain ⟨w, hw⟩ := 𝓈.mp               (by have := hdeg1 x; change 1 ≤ (nbhd G x).card at this; omega : 0 < (nbhd G x).card)
    rw [mem_nbhd] at hw
    rcases hall7 w with hw' | hw' | hw' | hw' | hw' | hw' | hw'
    · exact absurd (hw' ▸ hw) hnx0
    · exact absurd (hw' ▸ hw) hnx1
    · exact Or.inl (hw' ▸ hw)
    · exact Or.inr (hw' ▸ hw)
    · exact absurd (hw' ▸ hw) hnx4
    · exact absurd (hw' ▸ hw) hnx5
    · exact absurd (hw' ▸ hw) G.irrefl
  rcases hx23 with hx2 | hx3
  · have hnx3 : ¬ G.Adj x v3 := fun h => hx_atmost1 2 3 (by omega) (by omega) hx2 h
    let f : Fin 7 → Fin 7 := ![v2, x, v1, v3, v0, v4, v5]
    have hsurj : 𝒾                   f := fun w => by
      rcases hall7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
    exact q_compl_le_two_of_map_H7 f hsurj eH7_S421 fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        simp [f, eH7_S421, graphH7,
          hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04, hn05, not_adj_symm hn05,
          hn13, not_adj_symm hn13, hn14, not_adj_symm hn14, hn15, not_adj_symm hn15,
          hn24, not_adj_symm hn24, hn25, not_adj_symm hn25, hn35, not_adj_symm hn35,
          hnx0, not_adj_symm hnx0, hnx1, not_adj_symm hnx1, hnx3, not_adj_symm hnx3,
          hnx4, not_adj_symm hnx4, hnx5, not_adj_symm hnx5] at hij ⊢
  · have hnx2 : ¬ G.Adj x v2 := fun h => hx_atmost1 2 3 (by omega) (by omega) h hx3
    let f : Fin 7 → Fin 7 := ![v3, x, v4, v2, v5, v1, v0]
    have hsurj : 𝒾                   f := fun w => by
      rcases hall7 w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
    exact q_compl_le_two_of_map_H7 f hsurj eH7_S421 fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        simp [f, eH7_S421, graphH7,
          hn02, not_adj_symm hn02, hn03, not_adj_symm hn03, hn04, not_adj_symm hn04, hn05, not_adj_symm hn05,
          hn13, not_adj_symm hn13, hn14, not_adj_symm hn14, hn15, not_adj_symm hn15,
          hn24, not_adj_symm hn24, hn25, not_adj_symm hn25, hn35, not_adj_symm hn35,
          hnx0, not_adj_symm hnx0, hnx1, not_adj_symm hnx1, hnx2, not_adj_symm hnx2,
          hnx4, not_adj_symm hnx4, hnx5, not_adj_symm hnx5] at hij ⊢

lemma n7_acyclic_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hac : Acyclic G)
    (hqc4 : q Gᶜ ≤ 4) : q G + q Gᶜ ≤ 7 + 2 := by
  by_cases hiso : ∃ v : Fin 7, deg G v = 0
  · obtain ⟨v, hv⟩ := hiso
    have hv0 : ∀ w, ¬ G.Adj v w := fun w hw => by
      have := 𝓈.mpr               ⟨w, mem_nbhd.mpr hw⟩; change 0 < deg G v at this; omega
    have hHtw : ¬ HasTwin (delVert G v) := fun ⟨a, b, hab⟩ =>
      htw ⟨v.succAbove a, v.succAbove b, lift_twin_avoiding hab
        ⟨fun h => absurd h.symm (hv0 _), fun h => absurd h.symm (hv0 _)⟩⟩
    have hHdeg1 : ∀ u : Fin 6, 1 ≤ deg (delVert G v) u := fun u => by
      by_contra h0
      have hu0 : ∀ w, ¬ G.Adj (v.succAbove u) w := fun w hw => by
        by_cases hwv : w = v
        · exact hv0 _ (hwv ▸ hw.symm)
        · obtain ⟨w', rfl⟩ := exists_succAbove_eq w v hwv
          have := 𝓈.mpr               ⟨w', (mem_nbhd (G := delVert G v)).mpr hw⟩
          change 0 < deg (delVert G v) u at this; omega
      exact htw ⟨v, v.succAbove u, Or.inr ⟨(Fin.succAbove_ne v u).symm, hv0 _,
        fun w _ _ => ⟨fun h => absurd h (hv0 w), fun h => absurd h (hu0 w)⟩⟩⟩
    rcases n6_twinFree_tree_classify (delVert G v) hHtw (acyclic_delVert v hac) hHdeg1 with hP6 | hW21
    · obtain ⟨eP6⟩ := hP6
      let p : Fin 6 → Fin 7 := fun k => v.succAbove (eP6.symm k)
      let f : Fin 7 → Fin 7 := ![v, p 0, p 1, p 2, p 3, p 4, p 5]
      have hsurj : 𝒾                   f := fun w => by
        by_cases hwv : w = v
        · exact ⟨0, hwv.symm⟩
        · obtain ⟨w', rfl⟩ := exists_succAbove_eq w v hwv
          have h : eP6.symm (eP6 w') = w' := eP6.symm_apply_apply w'
          generalize eP6 w' = k at h
          fin_cases k
          · exact ⟨1, congrArg v.succAbove h⟩
          · exact ⟨2, congrArg v.succAbove h⟩
          · exact ⟨3, congrArg v.succAbove h⟩
          · exact ⟨4, congrArg v.succAbove h⟩
          · exact ⟨5, congrArg v.succAbove h⟩
          · exact ⟨6, congrArg v.succAbove h⟩
      have hpadj : ∀ i j : Fin 6, G.Adj (p i) (p j) ↔ (pathGraph 6).Adj i j := fun i j =>
        eP6.symm.map_adj_iff (v := i) (w := j)
      have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 f hsurj eH7_P7 fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          simp [f, eH7_P7, graphH7, hpadj, pathGraph_adj, hv0, not_adj_symm (hv0 _)] at hij ⊢
      have := q_le_card G; omega
    · obtain ⟨eW21⟩ := hW21
      let p : Fin 6 → Fin 7 := fun k => v.succAbove (eW21.symm k)
      let f : Fin 7 → Fin 7 := ![p 5, p 2, p 3, p 4, p 1, p 0, v]
      have hsurj : 𝒾                   f := fun w => by
        by_cases hwv : w = v
        · exact ⟨6, hwv.symm⟩
        · obtain ⟨w', rfl⟩ := exists_succAbove_eq w v hwv
          have h : eW21.symm (eW21 w') = w' := eW21.symm_apply_apply w'
          generalize eW21 w' = k at h
          fin_cases k
          · exact ⟨5, congrArg v.succAbove h⟩
          · exact ⟨4, congrArg v.succAbove h⟩
          · exact ⟨1, congrArg v.succAbove h⟩
          · exact ⟨2, congrArg v.succAbove h⟩
          · exact ⟨3, congrArg v.succAbove h⟩
          · exact ⟨0, congrArg v.succAbove h⟩
      have hpadj : ∀ i j : Fin 6, G.Adj (p i) (p j) ↔ graphW21.Adj i j := fun i j =>
        eW21.symm.map_adj_iff (v := i) (w := j)
      have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 f hsurj eH7_S421 fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          simp [f, eH7_S421, graphH7, hpadj, graphW21, graphOfMat, matW21, hv0, not_adj_symm (hv0 _)] at hij ⊢
      have := q_le_card G; omega
  · push Not at hiso
    have hdeg1 : ∀ v : Fin 7, 1 ≤ deg G v := fun v => 𝕀                  (hiso v)
    obtain ⟨L, hLne, hLnd, hLch, hLmax⟩ := exists_longest_simple_path (by omega) G
    have hLle7 : L.length ≤ 7 := by
      rw [← 𝓁                           hLnd]; exact (𝓡                   _).trans (by simp)
    have hLge2 : 2 ≤ L.length := by
      obtain ⟨w, hw⟩ := 𝓈.mp               (by have := hdeg1 0; change 1 ≤ (nbhd G 0).card at this; omega : 0 < (nbhd G 0).card)
      rw [mem_nbhd] at hw
      exact hLmax [0, w] (by simp) (by simp [G.ne_of_adj hw]) ⟨hw, trivial⟩
    have hLge4 := acyclic_twinFree_path_ge4 G htw hac L hLnd hLch hLmax hLge2
    have hLcases : L.length = 4 ∨ L.length = 5 ∨ L.length = 6 ∨ L.length = 7 := by omega
    rcases hLcases with h4 | h5 | h6 | h7
    · match L with
      | [v0, v1, v2, v3] =>
        exact False.elim (acyclic_twinFree_len4_false (Or.inr rfl) G htw hac v0 v1 v2 v3 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3))
    · match L with
      | [v0, v1, v2, v3, v4] =>
        have hq5 := n7_tree_len5_W30 G htw hac hdeg1 v0 v1 v2 v3 v4 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3)
        omega
    · match L with
      | [v0, v1, v2, v3, v4, v5] =>
        have hqc2 := n7_tree_len6_H7 G htw hac hdeg1 v0 v1 v2 v3 v4 v5 hLnd hLch (fun P h1 h2 h3 => hLmax P h1 h2 h3)
        have := q_le_card G; omega
    · match L with
      | [v0, v1, v2, v3, v4, v5, v6] =>
        let f : Fin 7 → Fin 7 := ![v0, v1, v2, v3, v4, v5, v6]
        have hf : 𝒨                  f := fun a b hab => by
          have h1 : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[a.val]'(by omega) =
              ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[b.val]'(by omega) := by
            fin_cases a <;> fin_cases b <;> first | rfl | simpa [f] using hab
          exact Fin.ext ((𝔂                          hLnd).mp h1)
        have hnochord : ∀ i j : ℕ, (hij : i + 1 < j) → (hj : j < 7) →
            ¬ G.Adj ([v0, v1, v2, v3, v4, v5, v6][i]'(by omega)) ([v0, v1, v2, v3, v4, v5, v6][j]'(by omega)) :=
          fun i j hij hj => acyclic_no_chord hac [v0, v1, v2, v3, v4, v5, v6] hLnd hLch i j hij (by change j < 7; omega)
        have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 f (𝒷.mp                               hf) eH7_P7 fun i j hij => by
          have hne : i ≠ j := fun h => G.irrefl (h ▸ hij)
          have hconsec : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
            by_contra hnc
            rcases lt_trichotomy i.val j.val with hlt | heq | hgt
            · have hi1j : i.val + 1 < j.val := by omega
              have h := hnochord i.val j.val hi1j j.isLt
              have hfi : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[i.val]'(by omega) = f i := by fin_cases i <;> rfl
              have hfj : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[j.val]'(by omega) = f j := by fin_cases j <;> rfl
              exact h (by rw [hfi, hfj]; exact hij)
            · exact hne (Fin.ext heq)
            · have hj1i : j.val + 1 < i.val := by omega
              have h := hnochord j.val i.val hj1i i.isLt
              have hfi : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[i.val]'(by omega) = f i := by fin_cases i <;> rfl
              have hfj : ([v0, v1, v2, v3, v4, v5, v6] : List (Fin 7))[j.val]'(by omega) = f j := by fin_cases j <;> rfl
              exact h (by rw [hfi, hfj]; exact hij.symm)
          fin_cases i <;> fin_cases j <;> simp [eH7_P7, graphH7] at hconsec ⊢
        have := q_le_card G; omega

-- ---- Triangle case at n = 7 ----

lemma n7_tri_disj_false (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5)
    (a b c u v w z : Fin 7) (hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u ∨ t = v ∨ t = w ∨ t = z)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (euv : G.Adj u v) (evw : G.Adj v w) (euw : G.Adj u w) : False := by
  let f : Fin 7 → Fin 7 := ![a, b, c, u, v, w, z]
  have hfinj : 𝒨                  f := 𝒷.mpr                               (surj_vec7 _ _ _ _ _ _ _ hall)
  have hne : ∀ i j : Fin 7, i ≠ j → f i ≠ f j := fun i j h => hfinj.ne h
  let T1 : Finset (Fin 7) := {a, b, c}
  let T2 : Finset (Fin 7) := {u, v, w}
  have hmem1 : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    simp only [T1, 𝒝                , 𝒜                   ] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact eab | exact eab.symm | exact ebc | exact ebc.symm | exact eac | exact eac.symm
  have hmem2 : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    simp only [T2, 𝒝                , 𝒜                   ] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact euv | exact euv.symm | exact evw | exact evw.symm | exact euw | exact euw.symm
  have hdisj : Disjoint T1 T2 := by
    rw [𝒬                   ]; intro t h1 h2
    simp only [T1, T2, 𝒝                , 𝒜                   ] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      first | exact hne 0 3 (by decide) h | exact hne 0 4 (by decide) h | exact hne 0 5 (by decide) h
            | exact hne 1 3 (by decide) h | exact hne 1 4 (by decide) h | exact hne 1 5 (by decide) h
            | exact hne 2 3 (by decide) h | exact hne 2 4 (by decide) h | exact hne 2 5 (by decide) h
  have hz1 : z ∉ T1 := by
    simp only [T1, 𝒝                , 𝒜                   , not_or]
    exact ⟨hne 6 0 (by decide), hne 6 1 (by decide), hne 6 2 (by decide)⟩
  have hz2 : z ∉ T2 := by
    simp only [T2, 𝒝                , 𝒜                   , not_or]
    exact ⟨hne 6 3 (by decide), hne 6 4 (by decide), hne 6 5 (by decide)⟩
  have hT1c : T1.card = 3 := card_three_of_ne (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  have hT2c : T2.card = 3 := card_three_of_ne (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide))
  have hno_2to1 : ∀ (T : Finset (Fin 7)), T.card = 3 → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) →
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∀ t : Fin 7, t ∉ T → G.Adj p t → G.Adj q t → False := by
    intro T hTc hmemT p hp q hq hpq t ht ep eq
    have hrem : (T \ ({p, q} : Finset (Fin 7))).Nonempty := by
      rw [𝒸                           ]; intro hemp
      have hle := 𝒧                   (𝒴.mp                                hemp)
      rw [𝒳                hpq] at hle; omega
    obtain ⟨r, hr⟩ := hrem
    simp only [𝒡               , 𝒝                , 𝒜                   , not_or] at hr
    exact h4 (mkCycle4 p t q r
      (inj_vec4 (fun h => ht (h ▸ hp)) hpq (Ne.symm hr.2.1) (fun h => ht (h.symm ▸ hq))
        (fun h => ht (h.symm ▸ hr.1)) (Ne.symm hr.2.2))
      ep eq.symm (hmemT q hq r hr.1 (Ne.symm hr.2.2)) (hmemT r hr.1 p hp hr.2.1))
  have hne12 : ∀ s ∈ T1, ∀ t ∈ T2, s ≠ t := fun s hs t ht h => 𝒬.mp                    hdisj hs (h ▸ ht)
  have hno_cross : ∀ p1 ∈ T1, ∀ p2 ∈ T1, p1 ≠ p2 → ∀ q1 ∈ T2, ∀ q2 ∈ T2,
      G.Adj p1 q1 → G.Adj p2 q2 → False := fun p1 hp1 p2 hp2 hp12 q1 hq1 q2 hq2 e1 e2 => by
    by_cases hq12 : q1 = q2
    · exact hno_2to1 T1 hT1c hmem1 p1 hp1 p2 hp2 hp12 q1 (fun h => 𝒬.mp                    hdisj h hq1) e1 (hq12 ▸ e2)
    · exact h4 (mkCycle4 p1 q1 q2 p2
        (inj_vec4 (hne12 _ hp1 _ hq1) (hne12 _ hp1 _ hq2) hp12 hq12 (hne12 _ hp2 _ hq1).symm (hne12 _ hp2 _ hq2).symm)
        e1 (hmem2 q1 hq1 q2 hq2 hq12) e2.symm (hmem1 p2 hp2 p1 hp1 hp12.symm))
  have hall_part : ∀ t : Fin 7, t ∈ T1 ∨ t ∈ T2 ∨ t = z := fun t => by
    rcases hall t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [T1, T2]
  by_cases hcross : ∃ p ∈ T1, ∃ q ∈ T2, G.Adj p q
  · obtain ⟨p0, hp0, q0, hq0, ep0q0⟩ := hcross
    have hp_rem : (T1.erase p0).card = 2 := by rw [𝒭                        hp0, hT1c]
    have hq_rem : (T2.erase q0).card = 2 := by rw [𝒭                        hq0, hT2c]
    obtain ⟨p1, p2, hp12, hPeq⟩ := 𝓂.mp                  hp_rem
    obtain ⟨q1, q2, hq12, hQeq⟩ := 𝓂.mp                  hq_rem
    have hp1m : p1 ∈ T1.erase p0 := hPeq ▸ by simp
    have hp2m : p2 ∈ T1.erase p0 := hPeq ▸ by simp
    have hq1m : q1 ∈ T2.erase q0 := hQeq ▸ by simp
    have hq2m : q2 ∈ T2.erase q0 := hQeq ▸ by simp
    rw [𝒠               ] at hp1m hp2m hq1m hq2m
    have hzp : G.Adj z p1 ∨ G.Adj z p2 := by
      by_contra hn; push Not at hn
      refine htw ⟨p1, p2, Or.inl ⟨hp12, hmem1 p1 hp1m.2 p2 hp2m.2 hp12, fun t ht1 ht2 => ?_⟩⟩
      rcases hall_part t with htT1 | htT2 | rfl
      · exact ⟨fun _ => hmem1 p2 hp2m.2 t htT1 ht2.symm, fun _ => hmem1 p1 hp1m.2 t htT1 ht1.symm⟩
      · exact ⟨fun h => absurd h (fun h' => hno_cross p0 hp0 p1 hp1m.2 hp1m.1.symm q0 hq0 t htT2 ep0q0 h'),
               fun h => absurd h (fun h' => hno_cross p0 hp0 p2 hp2m.2 hp2m.1.symm q0 hq0 t htT2 ep0q0 h')⟩
      · exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2⟩
    have hzq : G.Adj z q1 ∨ G.Adj z q2 := by
      by_contra hn; push Not at hn
      refine htw ⟨q1, q2, Or.inl ⟨hq12, hmem2 q1 hq1m.2 q2 hq2m.2 hq12, fun t ht1 ht2 => ?_⟩⟩
      rcases hall_part t with htT1 | htT2 | rfl
      · exact ⟨fun h => absurd h.symm (fun h' => by
          by_cases htp : t = p0
          · exact hno_2to1 T2 hT2c hmem2 q0 hq0 q1 hq1m.2 hq1m.1.symm p0 (fun hm => 𝒬.mp                    hdisj hp0 hm) ep0q0.symm (htp ▸ h').symm
          · exact hno_cross p0 hp0 t htT1 (Ne.symm htp) q0 hq0 q1 hq1m.2 ep0q0 h'),
               fun h => absurd h.symm (fun h' => by
          by_cases htp : t = p0
          · exact hno_2to1 T2 hT2c hmem2 q0 hq0 q2 hq2m.2 hq2m.1.symm p0 (fun hm => 𝒬.mp                    hdisj hp0 hm) ep0q0.symm (htp ▸ h').symm
          · exact hno_cross p0 hp0 t htT1 (Ne.symm htp) q0 hq0 q2 hq2m.2 ep0q0 h')⟩
      · exact ⟨fun _ => hmem2 q2 hq2m.2 t htT2 ht2.symm, fun _ => hmem2 q1 hq1m.2 t htT2 ht1.symm⟩
      · exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2⟩
    have hc5 : ∀ p ∈ T1.erase p0, ∀ q ∈ T2.erase q0, G.Adj z p → G.Adj z q → False := by
      intro p hp q hq ezp ezq
      rw [𝒠               ] at hp hq
      exact h5 (mkCycle5 p0 q0 q z p
        (inj_vec5 (hne12 _ hp0 _ hq0) (hne12 _ hp0 _ hq.2) (fun h => hz1 (h.symm ▸ hp0)) hp.1.symm
          hq.1.symm (fun h => hz2 (h.symm ▸ hq0)) (hne12 _ hp.2 _ hq0).symm
          (fun h => hz2 (h.symm ▸ hq.2)) (hne12 _ hp.2 _ hq.2).symm (fun h => hz1 (h ▸ hp.2)))
        ep0q0 (hmem2 q0 hq0 q hq.2 hq.1.symm) ezq.symm ezp (hmem1 p hp.2 p0 hp0 hp.1))
    rcases hzp with e1 | e1 <;> rcases hzq with e2 | e2
    · exact hc5 p1 (𝒠.mpr                hp1m) q1 (𝒠.mpr                hq1m) e1 e2
    · exact hc5 p1 (𝒠.mpr                hp1m) q2 (𝒠.mpr                hq2m) e1 e2
    · exact hc5 p2 (𝒠.mpr                hp2m) q1 (𝒠.mpr                hq1m) e1 e2
    · exact hc5 p2 (𝒠.mpr                hp2m) q2 (𝒠.mpr                hq2m) e1 e2
  · push Not at hcross
    have htw1 : ∀ p1 ∈ T1, ∀ p2 ∈ T1, p1 ≠ p2 → ¬ G.Adj p1 z → ¬ G.Adj p2 z → False :=
      fun p1 hp1 p2 hp2 hp12 hn1 hn2 => by
        refine htw ⟨p1, p2, Or.inl ⟨hp12, hmem1 p1 hp1 p2 hp2 hp12, fun t ht1 ht2 => ?_⟩⟩
        rcases hall_part t with htT1 | htT2 | rfl
        · exact ⟨fun _ => hmem1 p2 hp2 t htT1 ht2.symm, fun _ => hmem1 p1 hp1 t htT1 ht1.symm⟩
        · exact ⟨fun h => absurd h (hcross p1 hp1 t htT2), fun h => absurd h (hcross p2 hp2 t htT2)⟩
        · exact ⟨fun h => absurd h hn1, fun h => absurd h hn2⟩
    have haT1 : a ∈ T1 := by simp [T1]
    have hbT1 : b ∈ T1 := by simp [T1]
    have hcT1 : c ∈ T1 := by simp [T1]
    by_cases haz : G.Adj a z
    · exact htw1 b hbT1 c hcT1 (hne 1 2 (by decide))
        (fun h => hno_2to1 T1 hT1c hmem1 a haT1 b hbT1 (hne 0 1 (by decide)) z hz1 haz h)
        (fun h => hno_2to1 T1 hT1c hmem1 a haT1 c hcT1 (hne 0 2 (by decide)) z hz1 haz h)
    · by_cases hbz : G.Adj b z
      · exact htw1 a haT1 c hcT1 (hne 0 2 (by decide)) haz
          (fun h => hno_2to1 T1 hT1c hmem1 b hbT1 c hcT1 (hne 1 2 (by decide)) z hz1 hbz h)
      · exact htw1 a haT1 b hbT1 (hne 0 1 (by decide)) haz hbz

lemma n7_tri_bowtie_G1761552 (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5)
    (a b c u v x y : Fin 7) (hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u ∨ t = v ∨ t = x ∨ t = y)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (eau : G.Adj a u) (eav : G.Adj a v) (euv : G.Adj u v) : q G ≤ 5 := by
  let f0 : Fin 7 → Fin 7 := ![a, b, c, u, v, x, y]
  have hf0 : 𝒨                  f0 := 𝒷.mpr                               (surj_vec7 _ _ _ _ _ _ _ hall)
  have hnbu : ¬ G.Adj b u := fun h => h4 (mkCycle4_comp f0 hf0 0 2 1 3 (by decide) eac ebc.symm h eau.symm)
  have hnbv : ¬ G.Adj b v := fun h => h4 (mkCycle4_comp f0 hf0 0 2 1 4 (by decide) eac ebc.symm h eav.symm)
  have hncu : ¬ G.Adj c u := fun h => h4 (mkCycle4_comp f0 hf0 0 1 2 3 (by decide) eab ebc h eau.symm)
  have hncv : ¬ G.Adj c v := fun h => h4 (mkCycle4_comp f0 hf0 0 1 2 4 (by decide) eab ebc h eav.symm)
  have hno_k : ∀ k : Fin 7, k = 5 ∨ k = 6 →
      (G.Adj (f0 k) b → ¬ G.Adj (f0 k) c ∧ ¬ G.Adj (f0 k) a ∧ ¬ G.Adj (f0 k) u ∧ ¬ G.Adj (f0 k) v) ∧
      (G.Adj (f0 k) c → ¬ G.Adj (f0 k) b ∧ ¬ G.Adj (f0 k) a ∧ ¬ G.Adj (f0 k) u ∧ ¬ G.Adj (f0 k) v) ∧
      (G.Adj (f0 k) u → ¬ G.Adj (f0 k) v ∧ ¬ G.Adj (f0 k) a ∧ ¬ G.Adj (f0 k) b ∧ ¬ G.Adj (f0 k) c) ∧
      (G.Adj (f0 k) v → ¬ G.Adj (f0 k) u ∧ ¬ G.Adj (f0 k) a ∧ ¬ G.Adj (f0 k) b ∧ ¬ G.Adj (f0 k) c) := by
    intro k hk
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
    have hk1 : k ≠ 1 := by rcases hk with rfl | rfl <;> decide
    have hk2 : k ≠ 2 := by rcases hk with rfl | rfl <;> decide
    have hk3 : k ≠ 3 := by rcases hk with rfl | rfl <;> decide
    have hk4 : k ≠ 4 := by rcases hk with rfl | rfl <;> decide
    have c4 := fun i j r s (hij : i ≠ j) (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) (hrs : r ≠ s)
        e1 e2 e3 e4 => h4 (mkCycle4_comp f0 hf0 i j r s (inj_vec4 hij hir his hjr hjs hrs) e1 e2 e3 e4)
    exact ⟨fun h => ⟨fun h' => c4 0 1 k 2 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk2 eab h.symm h' eac.symm,
                     fun h' => c4 0 k 1 2 hk0.symm (by decide) (by decide) hk1 hk2 (by decide) h'.symm h ebc eac.symm,
                     fun h' => c4 0 1 k 3 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk3 eab h.symm h' eau.symm,
                     fun h' => c4 0 1 k 4 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk4 eab h.symm h' eav.symm⟩,
           fun h => ⟨fun h' => c4 0 1 k 2 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk2 eab h'.symm h eac.symm,
                     fun h' => c4 0 k 2 1 hk0.symm (by decide) (by decide) hk2 hk1 (by decide) h'.symm h ebc.symm eab.symm,
                     fun h' => c4 0 2 k 3 (by decide) hk0.symm (by decide) hk2.symm (by decide) hk3 eac h.symm h' eau.symm,
                     fun h' => c4 0 2 k 4 (by decide) hk0.symm (by decide) hk2.symm (by decide) hk4 eac h.symm h' eav.symm⟩,
           fun h => ⟨fun h' => c4 0 3 k 4 (by decide) hk0.symm (by decide) hk3.symm (by decide) hk4 eau h.symm h' eav.symm,
                     fun h' => c4 0 k 3 4 hk0.symm (by decide) (by decide) hk3 hk4 (by decide) h'.symm h euv eav.symm,
                     fun h' => c4 0 1 k 3 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk3 eab h'.symm h eau.symm,
                     fun h' => c4 0 2 k 3 (by decide) hk0.symm (by decide) hk2.symm (by decide) hk3 eac h'.symm h eau.symm⟩,
           fun h => ⟨fun h' => c4 0 3 k 4 (by decide) hk0.symm (by decide) hk3.symm (by decide) hk4 eau h'.symm h eav.symm,
                     fun h' => c4 0 k 4 3 hk0.symm (by decide) (by decide) hk4 hk3 (by decide) h'.symm h euv.symm eau.symm,
                     fun h' => c4 0 1 k 4 (by decide) hk0.symm (by decide) hk1.symm (by decide) hk4 eab h'.symm h eav.symm,
                     fun h' => c4 0 2 k 4 (by decide) hk0.symm (by decide) hk2.symm (by decide) hk4 eac h'.symm h eav.symm⟩⟩
  have hhit_bc : G.Adj x b ∨ G.Adj x c ∨ G.Adj y b ∨ G.Adj y c := by
    by_contra hn; push Not at hn
    refine htw ⟨b, c, Or.inl ⟨G.ne_of_adj ebc, ebc, fun t htb htc => ?_⟩⟩
    rcases hall t with ht | ht | ht | ht | ht | ht | ht
    · rw [ht]; exact ⟨fun _ => eac.symm, fun _ => eab.symm⟩
    · exact absurd ht htb
    · exact absurd ht htc
    · rw [ht]; exact ⟨fun h => absurd h hnbu, fun h => absurd h hncu⟩
    · rw [ht]; exact ⟨fun h => absurd h hnbv, fun h => absurd h hncv⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2.1⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hn.2.2.1, fun h => absurd h.symm hn.2.2.2⟩
  have hhit_uv : G.Adj x u ∨ G.Adj x v ∨ G.Adj y u ∨ G.Adj y v := by
    by_contra hn; push Not at hn
    refine htw ⟨u, v, Or.inl ⟨G.ne_of_adj euv, euv, fun t htu htv => ?_⟩⟩
    rcases hall t with ht | ht | ht | ht | ht | ht | ht
    · rw [ht]; exact ⟨fun _ => eav.symm, fun _ => eau.symm⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hnbu, fun h => absurd h.symm hnbv⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hncu, fun h => absurd h.symm hncv⟩
    · exact absurd ht htu
    · exact absurd ht htv
    · rw [ht]; exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2.1⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm hn.2.2.1, fun h => absurd h.symm hn.2.2.2⟩
  have hfinish : ∀ b1 c1 u1 v1 x1 y1 : Fin 7,
      (∀ t : Fin 7, t = a ∨ t = b1 ∨ t = c1 ∨ t = u1 ∨ t = v1 ∨ t = x1 ∨ t = y1) →
      G.Adj a b1 → G.Adj b1 c1 → G.Adj a c1 → G.Adj a u1 → G.Adj a v1 → G.Adj u1 v1 →
      G.Adj x1 b1 → G.Adj y1 u1 →
      ¬ G.Adj b1 u1 → ¬ G.Adj b1 v1 → ¬ G.Adj c1 u1 → ¬ G.Adj c1 v1 →
      ¬ G.Adj x1 c1 → ¬ G.Adj x1 a → ¬ G.Adj x1 u1 → ¬ G.Adj x1 v1 →
      ¬ G.Adj y1 v1 → ¬ G.Adj y1 a → ¬ G.Adj y1 b1 → ¬ G.Adj y1 c1 → q G ≤ 5 := by
    intro b1 c1 u1 v1 x1 y1 hall' e1 e2 e3 e4 e5 e6 exb eyu
      hbu hbv hcu hcv hxc hxa hxu hxv hyv hya hyb hyc
    let f : Fin 7 → Fin 7 := ![x1, y1, c1, v1, u1, b1, a]
    have hsurj : 𝒾                   f := fun t => by
      rcases hall' t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
    have hfi : 𝒨                  f := 𝒷.mpr                               hsurj
    have hnxy : ¬ G.Adj x1 y1 := fun exy =>
      h5 (mkCycle5_comp f hfi 6 5 0 1 4 (by decide) e1 exb.symm exy eyu e4.symm)
    rw [q_eq_of_map_iso f hsurj (H := graphG1761552) (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [f, graphG1761552, graphOfMat, matG1761552,
          e1, e1.symm, e2, e2.symm, e3, e3.symm, e4, e4.symm, e5, e5.symm, e6, e6.symm,
          exb, exb.symm, eyu, eyu.symm,
          hbu, not_adj_symm hbu, hbv, not_adj_symm hbv, hcu, not_adj_symm hcu, hcv, not_adj_symm hcv,
          hxc, not_adj_symm hxc, hxa, not_adj_symm hxa, hxu, not_adj_symm hxu, hxv, not_adj_symm hxv,
          hyv, not_adj_symm hyv, hya, not_adj_symm hya, hyb, not_adj_symm hyb, hyc, not_adj_symm hyc,
          hnxy, not_adj_symm hnxy])]
    exact q_graphG1761552_le_five
  have hxy_step : ∀ x1 y1 : Fin 7, (∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u ∨ t = v ∨ t = x1 ∨ t = y1) →
      (G.Adj x1 b → ¬ G.Adj x1 c ∧ ¬ G.Adj x1 a ∧ ¬ G.Adj x1 u ∧ ¬ G.Adj x1 v) →
      (G.Adj x1 c → ¬ G.Adj x1 b ∧ ¬ G.Adj x1 a ∧ ¬ G.Adj x1 u ∧ ¬ G.Adj x1 v) →
      (G.Adj y1 u → ¬ G.Adj y1 v ∧ ¬ G.Adj y1 a ∧ ¬ G.Adj y1 b ∧ ¬ G.Adj y1 c) →
      (G.Adj y1 v → ¬ G.Adj y1 u ∧ ¬ G.Adj y1 a ∧ ¬ G.Adj y1 b ∧ ¬ G.Adj y1 c) →
      (G.Adj x1 b ∨ G.Adj x1 c) → (G.Adj y1 u ∨ G.Adj y1 v) → q G ≤ 5 := by
    intro x1 y1 hall' hxb_n hxc_n hyu_n hyv_n hbc' huv'
    rcases hbc' with h1 | h1 <;> rcases huv' with h2 | h2
    · exact hfinish b c u v x1 y1 hall' eab ebc eac eau eav euv h1 h2 hnbu hnbv hncu hncv
        (hxb_n h1).1 (hxb_n h1).2.1 (hxb_n h1).2.2.1 (hxb_n h1).2.2.2
        (hyu_n h2).1 (hyu_n h2).2.1 (hyu_n h2).2.2.1 (hyu_n h2).2.2.2
    · exact hfinish b c v u x1 y1 (fun t => by rcases hall' t with h | h | h | h | h | h | h <;> simp [h])
        eab ebc eac eav eau euv.symm h1 h2 hnbv hnbu hncv hncu
        (hxb_n h1).1 (hxb_n h1).2.1 (hxb_n h1).2.2.2 (hxb_n h1).2.2.1
        (hyv_n h2).1 (hyv_n h2).2.1 (hyv_n h2).2.2.1 (hyv_n h2).2.2.2
    · exact hfinish c b u v x1 y1 (fun t => by rcases hall' t with h | h | h | h | h | h | h <;> simp [h])
        eac ebc.symm eab eau eav euv h1 h2 hncu hncv hnbu hnbv
        (hxc_n h1).1 (hxc_n h1).2.1 (hxc_n h1).2.2.1 (hxc_n h1).2.2.2
        (hyu_n h2).1 (hyu_n h2).2.1 (hyu_n h2).2.2.2 (hyu_n h2).2.2.1
    · exact hfinish c b v u x1 y1 (fun t => by rcases hall' t with h | h | h | h | h | h | h <;> simp [h])
        eac ebc.symm eab eav eau euv.symm h1 h2 hncv hncu hnbv hnbu
        (hxc_n h1).1 (hxc_n h1).2.1 (hxc_n h1).2.2.2 (hxc_n h1).2.2.1
        (hyv_n h2).1 (hyv_n h2).2.1 (hyv_n h2).2.2.2 (hyv_n h2).2.2.1
  have hx := hno_k 5 (Or.inl rfl); have hy := hno_k 6 (Or.inr rfl)
  rcases hhit_bc with hxb | hxc | hyb | hyc
  · exact hxy_step x y hall hx.1 hx.2.1 hy.2.2.1 hy.2.2.2 (Or.inl hxb) (by
      rcases hhit_uv with h | h | h | h
      · exact False.elim ((hx.1 hxb).2.2.1 h)
      · exact False.elim ((hx.1 hxb).2.2.2 h)
      · exact Or.inl h
      · exact Or.inr h)
  · exact hxy_step x y hall hx.1 hx.2.1 hy.2.2.1 hy.2.2.2 (Or.inr hxc) (by
      rcases hhit_uv with h | h | h | h
      · exact False.elim ((hx.2.1 hxc).2.2.1 h)
      · exact False.elim ((hx.2.1 hxc).2.2.2 h)
      · exact Or.inl h
      · exact Or.inr h)
  · exact hxy_step y x (fun t => by rcases hall t with h | h | h | h | h | h | h <;> simp [h])
      hy.1 hy.2.1 hx.2.2.1 hx.2.2.2 (Or.inl hyb) (by
      rcases hhit_uv with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim ((hy.1 hyb).2.2.1 h)
      · exact False.elim ((hy.1 hyb).2.2.2 h))
  · exact hxy_step y x (fun t => by rcases hall t with h | h | h | h | h | h | h <;> simp [h])
      hy.1 hy.2.1 hx.2.2.1 hx.2.2.2 (Or.inr hyc) (by
      rcases hhit_uv with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim ((hy.2.1 hyc).2.2.1 h)
      · exact False.elim ((hy.2.1 hyc).2.2.2 h))

lemma n7_tri_indep_K1Net (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (a b c u0 u1 u2 u3 : Fin 7) (hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u0 ∨ t = u1 ∨ t = u2 ∨ t = u3)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (hUind : ∀ u ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ∀ v ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ¬ G.Adj u v)
    (hatmost1 : ∀ u ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ∀ t1 ∈ ({a, b, c} : Finset (Fin 7)),
      ∀ t2 ∈ ({a, b, c} : Finset (Fin 7)), t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2) : q G ≤ 5 := by
  let f0 : Fin 7 → Fin 7 := ![a, b, c, u0, u1, u2, u3]
  have hf0 : 𝒨                  f0 := 𝒷.mpr                               (surj_vec7 _ _ _ _ _ _ _ hall)
  have hne : ∀ i j : Fin 7, i ≠ j → f0 i ≠ f0 j := fun i j h => hf0.ne h
  let U : Finset (Fin 7) := {u0, u1, u2, u3}
  have hUcard : U.card = 4 := card_four_of_ne (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 3 6 (by decide))
    (hne 4 5 (by decide)) (hne 4 6 (by decide)) (hne 5 6 (by decide))
  let tag (u : Fin 7) : Fin 4 :=
    if G.Adj u a then 1 else if G.Adj u b then 2 else if G.Adj u c then 3 else 0
  have htag_inj : ∀ u ∈ U, ∀ v ∈ U, tag u = tag v → u = v := fun u hu v hv heq => by
    by_contra huv
    have hnb_eq : ∀ w : Fin 7, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := fun w _ _ => by
      rcases hall w with hw | hw | hw | hw | hw | hw | hw
      · rw [hw]; simp only [tag] at heq
        by_cases ha1 : G.Adj u a <;> by_cases ha2 : G.Adj v a
        · exact ⟨fun _ => ha2, fun _ => ha1⟩
        · simp only [ha1, ha2, ↓reduceIte] at heq
          by_cases hb2 : G.Adj v b <;> by_cases hc2 : G.Adj v c <;> simp [hb2, hc2] at heq
        · simp only [ha1, ha2, ↓reduceIte] at heq
          by_cases hb1 : G.Adj u b <;> by_cases hc1 : G.Adj u c <;> simp [hb1, hc1] at heq
        · exact ⟨fun h => absurd h ha1, fun h => absurd h ha2⟩
      · rw [hw]; simp only [tag] at heq
        by_cases hb1 : G.Adj u b <;> by_cases hb2 : G.Adj v b
        · exact ⟨fun _ => hb2, fun _ => hb1⟩
        · have hna1 : ¬ G.Adj u a := hatmost1 u hu b (by simp) a (by simp) (hne 1 0 (by decide)) hb1
          simp only [hna1, hb1, ↓reduceIte] at heq
          by_cases ha2 : G.Adj v a <;> by_cases hc2 : G.Adj v c <;> simp [ha2, hb2, hc2] at heq
        · have hna2 : ¬ G.Adj v a := hatmost1 v hv b (by simp) a (by simp) (hne 1 0 (by decide)) hb2
          simp only [hna2, hb2, ↓reduceIte] at heq
          by_cases ha1 : G.Adj u a <;> by_cases hc1 : G.Adj u c <;> simp [ha1, hb1, hc1] at heq
        · exact ⟨fun h => absurd h hb1, fun h => absurd h hb2⟩
      · rw [hw]; simp only [tag] at heq
        by_cases hc1 : G.Adj u c <;> by_cases hc2 : G.Adj v c
        · exact ⟨fun _ => hc2, fun _ => hc1⟩
        · have hna1 : ¬ G.Adj u a := hatmost1 u hu c (by simp) a (by simp) (hne 2 0 (by decide)) hc1
          have hnb1 : ¬ G.Adj u b := hatmost1 u hu c (by simp) b (by simp) (hne 2 1 (by decide)) hc1
          simp only [hna1, hnb1, hc1, ↓reduceIte] at heq
          by_cases ha2 : G.Adj v a <;> by_cases hb2 : G.Adj v b <;> simp [ha2, hb2, hc2] at heq
        · have hna2 : ¬ G.Adj v a := hatmost1 v hv c (by simp) a (by simp) (hne 2 0 (by decide)) hc2
          have hnb2 : ¬ G.Adj v b := hatmost1 v hv c (by simp) b (by simp) (hne 2 1 (by decide)) hc2
          simp only [hna2, hnb2, hc2, ↓reduceIte] at heq
          by_cases ha1 : G.Adj u a <;> by_cases hb1 : G.Adj u b <;> simp [ha1, hb1, hc1] at heq
        · exact ⟨fun h => absurd h hc1, fun h => absurd h hc2⟩
      · rw [hw]; exact ⟨fun h => absurd h (hUind u hu u0 (by simp)), fun h => absurd h (hUind v hv u0 (by simp))⟩
      · rw [hw]; exact ⟨fun h => absurd h (hUind u hu u1 (by simp)), fun h => absurd h (hUind v hv u1 (by simp))⟩
      · rw [hw]; exact ⟨fun h => absurd h (hUind u hu u2 (by simp)), fun h => absurd h (hUind v hv u2 (by simp))⟩
      · rw [hw]; exact ⟨fun h => absurd h (hUind u hu u3 (by simp)), fun h => absurd h (hUind v hv u3 (by simp))⟩
    exact htw ⟨u, v, Or.inr ⟨huv, hUind u hu v hv, hnb_eq⟩⟩
  have hImg : U.image tag = 𝒥           := 𝔬                      _
    (by rw [𝖃                          htag_inj, hUcard, 𝒹               ])
  have hex : ∀ k : Fin 4, ∃ u ∈ U, tag u = k := fun k => 𝒦.mp                (hImg.symm ▸ 𝒞               k)
  obtain ⟨w0, hw0U, htw0⟩ := hex 0; obtain ⟨w1, hw1U, htw1⟩ := hex 1
  obtain ⟨w2, hw2U, htw2⟩ := hex 2; obtain ⟨w3, hw3U, htw3⟩ := hex 3
  have hw0_n : ¬ G.Adj w0 a ∧ ¬ G.Adj w0 b ∧ ¬ G.Adj w0 c := by
    simp only [tag] at htw0
    refine ⟨fun h => by simp [h] at htw0,
            fun h => by by_cases h1 : G.Adj w0 a <;> simp [h1, h] at htw0,
            fun h => by by_cases h1 : G.Adj w0 a <;> by_cases h2 : G.Adj w0 b <;> simp [h1, h2, h] at htw0⟩
  have hw1_a : G.Adj w1 a ∧ ¬ G.Adj w1 b ∧ ¬ G.Adj w1 c := by
    have ha : G.Adj w1 a := by
      by_contra hn; simp only [tag, hn, ↓reduceIte] at htw1
      by_cases hb : G.Adj w1 b <;> by_cases hc : G.Adj w1 c <;> simp [hb, hc] at htw1
    exact ⟨ha, hatmost1 w1 hw1U a (by simp) b (by simp) (hne 0 1 (by decide)) ha,
               hatmost1 w1 hw1U a (by simp) c (by simp) (hne 0 2 (by decide)) ha⟩
  have hw2_b : G.Adj w2 b ∧ ¬ G.Adj w2 a ∧ ¬ G.Adj w2 c := by
    have hb : G.Adj w2 b := by
      by_contra hn; simp only [tag] at htw2
      by_cases ha : G.Adj w2 a <;> by_cases hc : G.Adj w2 c <;> simp [ha, hn, hc] at htw2
    exact ⟨hb, hatmost1 w2 hw2U b (by simp) a (by simp) (hne 1 0 (by decide)) hb,
               hatmost1 w2 hw2U b (by simp) c (by simp) (hne 1 2 (by decide)) hb⟩
  have hw3_c : G.Adj w3 c ∧ ¬ G.Adj w3 a ∧ ¬ G.Adj w3 b := by
    have hc : G.Adj w3 c := by
      by_contra hn; simp only [tag] at htw3
      by_cases ha : G.Adj w3 a <;> by_cases hb : G.Adj w3 b <;> simp [ha, hb, hn] at htw3
    exact ⟨hc, hatmost1 w3 hw3U c (by simp) a (by simp) (hne 2 0 (by decide)) hc,
               hatmost1 w3 hw3U c (by simp) b (by simp) (hne 2 1 (by decide)) hc⟩
  let f : Fin 7 → Fin 7 := ![w0, w3, w2, w1, a, b, c]
  have hsurj : 𝒾                   f := fun t => by
    rcases hall t with rfl | rfl | rfl | ht | ht | ht | ht
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    all_goals
      have htU : t ∈ U := by simp [U, ht]
      generalize htk : tag t = k
      fin_cases k
      · exact ⟨0, htag_inj w0 hw0U t htU (htw0.trans htk.symm)⟩
      · exact ⟨3, htag_inj w1 hw1U t htU (htw1.trans htk.symm)⟩
      · exact ⟨2, htag_inj w2 hw2U t htU (htw2.trans htk.symm)⟩
      · exact ⟨1, htag_inj w3 hw3U t htU (htw3.trans htk.symm)⟩
  rw [q_eq_of_map_iso f hsurj (H := graphK1Net) (fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [f, graphK1Net, graphOfMat, matK1Net,
        eab, eab.symm, ebc, ebc.symm, eac, eac.symm,
        hw1_a.1, hw1_a.1.symm, hw2_b.1, hw2_b.1.symm, hw3_c.1, hw3_c.1.symm,
        hw0_n.1, not_adj_symm hw0_n.1, hw0_n.2.1, not_adj_symm hw0_n.2.1, hw0_n.2.2, not_adj_symm hw0_n.2.2,
        hw1_a.2.1, not_adj_symm hw1_a.2.1, hw1_a.2.2, not_adj_symm hw1_a.2.2,
        hw2_b.2.1, not_adj_symm hw2_b.2.1, hw2_b.2.2, not_adj_symm hw2_b.2.2,
        hw3_c.2.1, not_adj_symm hw3_c.2.1, hw3_c.2.2, not_adj_symm hw3_c.2.2,
        hUind _ hw0U _ hw1U, hUind _ hw1U _ hw0U, hUind _ hw0U _ hw2U, hUind _ hw2U _ hw0U,
        hUind _ hw0U _ hw3U, hUind _ hw3U _ hw0U, hUind _ hw1U _ hw2U, hUind _ hw2U _ hw1U,
        hUind _ hw1U _ hw3U, hUind _ hw3U _ hw1U, hUind _ hw2U _ hw3U, hUind _ hw3U _ hw2U])]
  exact q_graphK1Net_le_five

lemma n7_tri_one_edge_do_b (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hqc4 : q Gᶜ ≤ 4)
    (a1 b2 c2 p0 p1 w2 w3 : Fin 7)
    (hall : ∀ t : Fin 7, t = a1 ∨ t = b2 ∨ t = c2 ∨ t = p0 ∨ t = p1 ∨ t = w2 ∨ t = w3)
    (eb2 : G.Adj a1 b2) (ec2 : G.Adj b2 c2) (eac2 : G.Adj a1 c2) (ep01 : G.Adj p0 p1) (ep0a : G.Adj p0 a1)
    (np0b2 : ¬ G.Adj p0 b2) (np0c2 : ¬ G.Adj p0 c2) (np1a : ¬ G.Adj p1 a1) (np1b2 : ¬ G.Adj p1 b2) (np1c2 : ¬ G.Adj p1 c2)
    (nw20 : ¬ G.Adj w2 p0) (nw21 : ¬ G.Adj w2 p1) (nw30 : ¬ G.Adj w3 p0) (nw31 : ¬ G.Adj w3 p1) (nw23 : ¬ G.Adj w2 w3)
    (hat1 : ∀ u ∈ ({w2, w3} : Finset (Fin 7)), ∀ t1 ∈ ({a1, b2, c2} : Finset (Fin 7)),
      ∀ t2 ∈ ({a1, b2, c2} : Finset (Fin 7)), t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2)
    (ew2b : G.Adj w2 b2) : q G + q Gᶜ ≤ 7 + 2 := by
  let f2 : Fin 7 → Fin 7 := ![a1, b2, c2, p0, p1, w2, w3]
  have hsurj2 : 𝒾                   f2 := surj_vec7 _ _ _ _ _ _ _ hall
  have hne2 : ∀ i j : Fin 7, i ≠ j → f2 i ≠ f2 j := fun i j h => (𝒷.mpr                               hsurj2).ne h
  have nw2a : ¬ G.Adj w2 a1 := hat1 w2 (by simp) b2 (by simp) a1 (by simp) (G.ne_of_adj eb2).symm ew2b
  have nw2c : ¬ G.Adj w2 c2 := hat1 w2 (by simp) b2 (by simp) c2 (by simp) (G.ne_of_adj ec2) ew2b
  let fm : Fin 7 → Fin 7 := ![p1, w2, w3, p0, c2, b2, a1]
  have hsm : 𝒾                   fm := fun t => by
    rcases hall t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
  by_cases hw3a : G.Adj w3 a1
  · have nw3b : ¬ G.Adj w3 b2 := hat1 w3 (by simp) a1 (by simp) b2 (by simp) (G.ne_of_adj eb2) hw3a
    have nw3c : ¬ G.Adj w3 c2 := hat1 w3 (by simp) a1 (by simp) c2 (by simp) (G.ne_of_adj eac2) hw3a
    have hq5 : q G ≤ 5 := by
      rw [q_eq_of_map_iso fm hsm (H := graphG1982980) (fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [fm, graphG1982980, graphOfMat, matG1982980,
            eb2, eb2.symm, ec2, ec2.symm, eac2, eac2.symm, ep01, ep01.symm, ep0a, ep0a.symm,
            ew2b, ew2b.symm, hw3a, hw3a.symm,
            np0b2, not_adj_symm np0b2, np0c2, not_adj_symm np0c2, np1a, not_adj_symm np1a,
            np1b2, not_adj_symm np1b2, np1c2, not_adj_symm np1c2, nw20, not_adj_symm nw20,
            nw21, not_adj_symm nw21, nw30, not_adj_symm nw30, nw31, not_adj_symm nw31,
            nw23, not_adj_symm nw23, nw2a, not_adj_symm nw2a, nw2c, not_adj_symm nw2c,
            nw3b, not_adj_symm nw3b, nw3c, not_adj_symm nw3c])]
      exact q_graphG1982980_le_five
    omega
  · by_cases hw3c : G.Adj w3 c2
    · have nw3b : ¬ G.Adj w3 b2 := hat1 w3 (by simp) c2 (by simp) b2 (by simp) (G.ne_of_adj ec2).symm hw3c
      have hq5 : q G ≤ 5 := by
        rw [q_eq_of_map_iso fm hsm (H := graphG1970692) (fun i j => by
          fin_cases i <;> fin_cases j <;>
            simp [fm, graphG1970692, graphOfMat, matG1970692,
              eb2, eb2.symm, ec2, ec2.symm, eac2, eac2.symm, ep01, ep01.symm, ep0a, ep0a.symm,
              ew2b, ew2b.symm, hw3c, hw3c.symm,
              np0b2, not_adj_symm np0b2, np0c2, not_adj_symm np0c2, np1a, not_adj_symm np1a,
              np1b2, not_adj_symm np1b2, np1c2, not_adj_symm np1c2, nw20, not_adj_symm nw20,
              nw21, not_adj_symm nw21, nw30, not_adj_symm nw30, nw31, not_adj_symm nw31,
              nw23, not_adj_symm nw23, nw2a, not_adj_symm nw2a, nw2c, not_adj_symm nw2c,
              hw3a, not_adj_symm hw3a, nw3b, not_adj_symm nw3b])]
        exact q_graphG1970692_le_five
      omega
    · have nw3b : ¬ G.Adj w3 b2 := fun hw3b => by
        refine htw ⟨w2, w3, Or.inr ⟨hne2 5 6 (by decide), nw23, fun t ht2 ht3 => ?_⟩⟩
        rcases hall t with ht | ht | ht | ht | ht | ht | ht
        · rw [ht]; exact ⟨fun h => absurd h nw2a, fun h => absurd h hw3a⟩
        · rw [ht]; exact ⟨fun _ => hw3b, fun _ => ew2b⟩
        · rw [ht]; exact ⟨fun h => absurd h nw2c, fun h => absurd h hw3c⟩
        · rw [ht]; exact ⟨fun h => absurd h nw20, fun h => absurd h nw30⟩
        · rw [ht]; exact ⟨fun h => absurd h nw21, fun h => absurd h nw31⟩
        · exact absurd ht ht2
        · exact absurd ht ht3
      have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 f2 hsurj2 eH7_T33 fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          simp [f2, eH7_T33, graphH7,
            np0b2, not_adj_symm np0b2, np0c2, not_adj_symm np0c2, np1a, not_adj_symm np1a,
            np1b2, not_adj_symm np1b2, np1c2, not_adj_symm np1c2, nw20, not_adj_symm nw20,
            nw21, not_adj_symm nw21, nw30, not_adj_symm nw30, nw31, not_adj_symm nw31,
            nw23, not_adj_symm nw23, nw2a, not_adj_symm nw2a, nw2c, not_adj_symm nw2c,
            hw3a, not_adj_symm hw3a, nw3b, not_adj_symm nw3b, hw3c, not_adj_symm hw3c] at hij ⊢
      have := q_le_card G; omega

lemma n7_tri_one_edge_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hqc4 : q Gᶜ ≤ 4)
    (a b c u0 u1 u2 u3 : Fin 7) (hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u0 ∨ t = u1 ∨ t = u2 ∨ t = u3)
    (eab : G.Adj a b) (ebc : G.Adj b c) (eac : G.Adj a c)
    (eu01 : G.Adj u0 u1) (hno_u23 : ∀ u ∈ ({u2, u3} : Finset (Fin 7)), ∀ v ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ¬ G.Adj u v)
    (hatmost1 : ∀ u ∈ ({u0, u1, u2, u3} : Finset (Fin 7)), ∀ t1 ∈ ({a, b, c} : Finset (Fin 7)),
      ∀ t2 ∈ ({a, b, c} : Finset (Fin 7)), t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2)
    (hno_edge_both : ∀ t1 ∈ ({a, b, c} : Finset (Fin 7)), ∀ t2 ∈ ({a, b, c} : Finset (Fin 7)),
      G.Adj u0 t1 → ¬ G.Adj u1 t2) : q G + q Gᶜ ≤ 7 + 2 := by
  let f0 : Fin 7 → Fin 7 := ![a, b, c, u0, u1, u2, u3]
  have hne : ∀ i j : Fin 7, i ≠ j → f0 i ≠ f0 j := fun i j h => (𝒷.mpr                               (surj_vec7 _ _ _ _ _ _ _ hall)).ne h
  have hhit01 : (G.Adj u0 a ∨ G.Adj u0 b ∨ G.Adj u0 c) ∨ (G.Adj u1 a ∨ G.Adj u1 b ∨ G.Adj u1 c) := by
    by_contra hn; push Not at hn
    refine htw ⟨u0, u1, Or.inl ⟨hne 3 4 (by decide), eu01, fun t ht0 ht1 => ?_⟩⟩
    rcases hall t with ht | ht | ht | ht | ht | ht | ht
    · rw [ht]; exact ⟨fun h => absurd h hn.1.1, fun h => absurd h hn.2.1⟩
    · rw [ht]; exact ⟨fun h => absurd h hn.1.2.1, fun h => absurd h hn.2.2.1⟩
    · rw [ht]; exact ⟨fun h => absurd h hn.1.2.2, fun h => absurd h hn.2.2.2⟩
    · exact absurd ht ht0
    · exact absurd ht ht1
    · rw [ht]; exact ⟨fun h => absurd h.symm (hno_u23 u2 (by simp) u0 (by simp)),
                      fun h => absurd h.symm (hno_u23 u2 (by simp) u1 (by simp))⟩
    · rw [ht]; exact ⟨fun h => absurd h.symm (hno_u23 u3 (by simp) u0 (by simp)),
                      fun h => absurd h.symm (hno_u23 u3 (by simp) u1 (by simp))⟩
  have hcore : ∀ a1 b1 c1 p0 p1 : Fin 7,
      (∀ t : Fin 7, t = a1 ∨ t = b1 ∨ t = c1 ∨ t = p0 ∨ t = p1 ∨ t = u2 ∨ t = u3) →
      ({a1, b1, c1} : Finset (Fin 7)) = {a, b, c} →
      G.Adj a1 b1 → G.Adj b1 c1 → G.Adj a1 c1 → G.Adj p0 p1 → G.Adj p0 a1 →
      ¬ G.Adj p0 b1 → ¬ G.Adj p0 c1 → ¬ G.Adj p1 a1 → ¬ G.Adj p1 b1 → ¬ G.Adj p1 c1 →
      ¬ G.Adj u2 p0 → ¬ G.Adj u2 p1 → ¬ G.Adj u3 p0 → ¬ G.Adj u3 p1 → ¬ G.Adj u2 u3 →
      q G + q Gᶜ ≤ 7 + 2 := by
    intro a1 b1 c1 p0 p1 hall' hTeq e1 e2 e3 ep01 ep0a np0b np0c np1a np1b np1c nu20 nu21 nu30 nu31 nu23
    have hat1 : ∀ u ∈ ({u2, u3} : Finset (Fin 7)), ∀ t1 ∈ ({a1, b1, c1} : Finset (Fin 7)),
        ∀ t2 ∈ ({a1, b1, c1} : Finset (Fin 7)), t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2 := fun u hu t1 h1 t2 h2 =>
      hatmost1 u (by simp only [𝒝                , 𝒜                   ] at hu ⊢; rcases hu with h | h <;> simp [h])
        t1 (hTeq ▸ h1) t2 (hTeq ▸ h2)
    have hbc_hit : G.Adj u2 b1 ∨ G.Adj u2 c1 ∨ G.Adj u3 b1 ∨ G.Adj u3 c1 := by
      by_contra hn; push Not at hn
      refine htw ⟨b1, c1, Or.inl ⟨G.ne_of_adj e2, e2, fun t htb htc => ?_⟩⟩
      rcases hall' t with ht | ht | ht | ht | ht | ht | ht
      · rw [ht]; exact ⟨fun _ => e3.symm, fun _ => e1.symm⟩
      · exact absurd ht htb
      · exact absurd ht htc
      · rw [ht]; exact ⟨fun h => absurd h.symm np0b, fun h => absurd h.symm np0c⟩
      · rw [ht]; exact ⟨fun h => absurd h.symm np1b, fun h => absurd h.symm np1c⟩
      · rw [ht]; exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2.1⟩
      · rw [ht]; exact ⟨fun h => absurd h.symm hn.2.2.1, fun h => absurd h.symm hn.2.2.2⟩
    have hswapT : ({a1, c1, b1} : Finset (Fin 7)) = {a1, b1, c1} := by
      ext t; simp only [𝒝                , 𝒜                   ]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
    have hswapW : ({u3, u2} : Finset (Fin 7)) = {u2, u3} := 𝕸                u3 u2
    rcases hbc_hit with h | h | h | h
    · exact n7_tri_one_edge_do_b G htw hqc4 a1 b1 c1 p0 p1 u2 u3 hall'
        e1 e2 e3 ep01 ep0a np0b np0c np1a np1b np1c nu20 nu21 nu30 nu31 nu23 hat1 h
    · exact n7_tri_one_edge_do_b G htw hqc4 a1 c1 b1 p0 p1 u2 u3
        (fun t => by rcases hall' t with x | x | x | x | x | x | x <;> simp [x])
        e3 e2.symm e1 ep01 ep0a np0c np0b np1a np1c np1b nu20 nu21 nu30 nu31 nu23
        (fun u hu t1 h1 t2 h2 => hat1 u hu t1 (hswapT ▸ h1) t2 (hswapT ▸ h2)) h
    · exact n7_tri_one_edge_do_b G htw hqc4 a1 b1 c1 p0 p1 u3 u2
        (fun t => by rcases hall' t with x | x | x | x | x | x | x <;> simp [x])
        e1 e2 e3 ep01 ep0a np0b np0c np1a np1b np1c nu30 nu31 nu20 nu21 (not_adj_symm nu23)
        (fun u hu => hat1 u (hswapW ▸ hu)) h
    · exact n7_tri_one_edge_do_b G htw hqc4 a1 c1 b1 p0 p1 u3 u2
        (fun t => by rcases hall' t with x | x | x | x | x | x | x <;> simp [x])
        e3 e2.symm e1 ep01 ep0a np0c np0b np1a np1c np1b nu30 nu31 nu20 nu21 (not_adj_symm nu23)
        (fun u hu t1 h1 t2 h2 => hat1 u (hswapW ▸ hu) t1 (hswapT ▸ h1) t2 (hswapT ▸ h2)) h
  have nu20 := hno_u23 u2 (by simp) u0 (by simp); have nu21 := hno_u23 u2 (by simp) u1 (by simp)
  have nu30 := hno_u23 u3 (by simp) u0 (by simp); have nu31 := hno_u23 u3 (by simp) u1 (by simp)
  have nu23 := hno_u23 u2 (by simp) u3 (by simp)
  have hbac : ({b, a, c} : Finset (Fin 7)) = {a, b, c} := by
    ext t; simp only [𝒝                , 𝒜                   ]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hcab : ({c, a, b} : Finset (Fin 7)) = {a, b, c} := by
    ext t; simp only [𝒝                , 𝒜                   ]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  rcases hhit01 with (h0a | h0b | h0c) | (h1a | h1b | h1c)
  · exact hcore a b c u0 u1 hall rfl eab ebc eac eu01 h0a
      (hatmost1 u0 (by simp) a (by simp) b (by simp) (hne 0 1 (by decide)) h0a)
      (hatmost1 u0 (by simp) a (by simp) c (by simp) (hne 0 2 (by decide)) h0a)
      (hno_edge_both a (by simp) a (by simp) h0a) (hno_edge_both a (by simp) b (by simp) h0a)
      (hno_edge_both a (by simp) c (by simp) h0a) nu20 nu21 nu30 nu31 nu23
  · exact hcore b a c u0 u1 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      hbac eab.symm eac ebc eu01 h0b
      (hatmost1 u0 (by simp) b (by simp) a (by simp) (hne 1 0 (by decide)) h0b)
      (hatmost1 u0 (by simp) b (by simp) c (by simp) (hne 1 2 (by decide)) h0b)
      (hno_edge_both b (by simp) b (by simp) h0b) (hno_edge_both b (by simp) a (by simp) h0b)
      (hno_edge_both b (by simp) c (by simp) h0b) nu20 nu21 nu30 nu31 nu23
  · exact hcore c a b u0 u1 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      hcab eac.symm eab ebc.symm eu01 h0c
      (hatmost1 u0 (by simp) c (by simp) a (by simp) (hne 2 0 (by decide)) h0c)
      (hatmost1 u0 (by simp) c (by simp) b (by simp) (hne 2 1 (by decide)) h0c)
      (hno_edge_both c (by simp) c (by simp) h0c) (hno_edge_both c (by simp) a (by simp) h0c)
      (hno_edge_both c (by simp) b (by simp) h0c) nu20 nu21 nu30 nu31 nu23
  · exact hcore a b c u1 u0 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      rfl eab ebc eac eu01.symm h1a
      (hatmost1 u1 (by simp) a (by simp) b (by simp) (hne 0 1 (by decide)) h1a)
      (hatmost1 u1 (by simp) a (by simp) c (by simp) (hne 0 2 (by decide)) h1a)
      (fun h => hno_edge_both a (by simp) a (by simp) h h1a)
      (fun h => hno_edge_both b (by simp) a (by simp) h h1a)
      (fun h => hno_edge_both c (by simp) a (by simp) h h1a) nu21 nu20 nu31 nu30 nu23
  · exact hcore b a c u1 u0 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      hbac eab.symm eac ebc eu01.symm h1b
      (hatmost1 u1 (by simp) b (by simp) a (by simp) (hne 1 0 (by decide)) h1b)
      (hatmost1 u1 (by simp) b (by simp) c (by simp) (hne 1 2 (by decide)) h1b)
      (fun h => hno_edge_both b (by simp) b (by simp) h h1b)
      (fun h => hno_edge_both a (by simp) b (by simp) h h1b)
      (fun h => hno_edge_both c (by simp) b (by simp) h h1b) nu21 nu20 nu31 nu30 nu23
  · exact hcore c a b u1 u0 (fun t => by rcases hall t with x | x | x | x | x | x | x <;> simp [x])
      hcab eac.symm eab ebc.symm eu01.symm h1c
      (hatmost1 u1 (by simp) c (by simp) a (by simp) (hne 2 0 (by decide)) h1c)
      (hatmost1 u1 (by simp) c (by simp) b (by simp) (hne 2 1 (by decide)) h1c)
      (fun h => hno_edge_both c (by simp) c (by simp) h h1c)
      (fun h => hno_edge_both a (by simp) c (by simp) h h1c)
      (fun h => hno_edge_both b (by simp) c (by simp) h h1c) nu21 nu20 nu31 nu30 nu23

lemma n7_tri_P3_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (T U : Finset (Fin 7)) (hTc : T.card = 3) (hUdef : U = 𝒥           \ T)
    (hmemT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y)
    (hatmost1 : ∀ u ∈ U, ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2)
    (hno_dist1 : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj v t2)
    (hno_dist2 : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, u ≠ w → G.Adj u v → G.Adj v w →
      ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj w t2)
    (hno_dist3 : ∀ p1 ∈ U, ∀ p2 ∈ U, ∀ p3 ∈ U, ∀ p4 ∈ U,
      p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p4 → G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p3 p4 →
      ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj p1 t1 → ¬ G.Adj p4 t2)
    (hno_triU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hneed2 : ¬ (∃ u0 ∈ U, ∀ u ∈ U, u ≠ u0 → ∀ t ∈ T, ¬ G.Adj u t))
    (q0 q1 q2 q3 : Fin 7) (hUq : U = {q0, q1, q2, q3})
    (h02 : q0 ≠ q2) (h03 : q0 ≠ q3) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (eq01 : G.Adj q0 q1) (eq12 : G.Adj q1 q2) :
    q G + q Gᶜ ≤ 7 + 2 := by
  have hq0U : q0 ∈ U := hUq ▸ by simp
  have hq1U : q1 ∈ U := hUq ▸ by simp
  have hq2U : q2 ∈ U := hUq ▸ by simp
  have hq3U : q3 ∈ U := hUq ▸ by simp
  have hnq02 : ¬ G.Adj q0 q2 := hno_triU q0 hq0U q1 hq1U q2 hq2U eq01 eq12
  have hconn_false : G.Adj q3 q0 ∨ G.Adj q3 q1 ∨ G.Adj q3 q2 → False := fun hhit => by
    have hP_q012 : ∀ s1 ∈ ({q0, q1, q2} : Finset (Fin 7)), ∀ s2 ∈ ({q0, q1, q2} : Finset (Fin 7)), s1 ≠ s2 →
        G.Adj s1 s2 ∨ (G.Adj s1 q1 ∧ G.Adj q1 s2) := fun s1 h1 s2 h2 h12 => by
      simp only [𝒝                , 𝒜                   ] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first | exact absurd rfl h12 | exact Or.inl eq01 | exact Or.inl eq01.symm
              | exact Or.inl eq12 | exact Or.inl eq12.symm
              | exact Or.inr ⟨eq01, eq12⟩ | exact Or.inr ⟨eq12.symm, eq01.symm⟩
    have hq3_ne : ∀ s ∈ ({q0, q1, q2} : Finset (Fin 7)), q3 ≠ s := fun s hs => by
      simp only [𝒝                , 𝒜                   ] at hs
      rcases hs with rfl | rfl | rfl
      · exact h03.symm
      · exact h13.symm
      · exact h23.symm
    have hq3_to : ∀ s ∈ ({q0, q1, q2} : Finset (Fin 7)), ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj q3 t1 → ¬ G.Adj s t2 := by
      intro s hs t1 ht1 t2 ht2 e3 es
      have hsU : s ∈ U := by
        rw [hUq]; simp only [𝒝                , 𝒜                   ] at hs ⊢
        rcases hs with rfl | rfl | rfl <;> simp
      have step : ∀ r ∈ ({q0, q1, q2} : Finset (Fin 7)), G.Adj q3 r → False := fun r hr e3r => by
        have hrU : r ∈ U := by
          rw [hUq]; simp only [𝒝                , 𝒜                   ] at hr ⊢
          rcases hr with rfl | rfl | rfl <;> simp
        by_cases hsr : r = s
        · exact hno_dist1 q3 hq3U s hsU (hsr ▸ e3r) t1 ht1 t2 ht2 e3 es
        · rcases hP_q012 r hr s hs hsr with ers | ⟨er1, e1s⟩
          · exact hno_dist2 q3 hq3U r hrU s hsU (hq3_ne s hs) e3r ers t1 ht1 t2 ht2 e3 es
          · exact hno_dist3 q3 hq3U r hrU q1 hq1U s hsU h13.symm (hq3_ne s hs) hsr e3r er1 e1s t1 ht1 t2 ht2 e3 es
      rcases hhit with e | e | e
      · exact step q0 (by simp) e
      · exact step q1 (by simp) e
      · exact step q2 (by simp) e
    have hpair_T : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj v t2 := by
      intro u hu v hv huv t1 ht1 t2 ht2 eu ev
      by_cases hu3 : u = q3
      · have hv012 : v ∈ ({q0, q1, q2} : Finset (Fin 7)) := by
          rw [hUq] at hv; simp only [𝒝                , 𝒜                   ] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd hu3 huv
        exact hq3_to v hv012 t1 ht1 t2 ht2 (hu3 ▸ eu) ev
      · by_cases hv3 : v = q3
        · have hu012 : u ∈ ({q0, q1, q2} : Finset (Fin 7)) := by
            rw [hUq] at hu; simp only [𝒝                , 𝒜                   ] at hu ⊢
            rcases hu with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd hv3.symm huv
          exact hq3_to u hu012 t2 ht2 t1 ht1 (hv3 ▸ ev) eu
        · have hu012 : u ∈ ({q0, q1, q2} : Finset (Fin 7)) := by
            rw [hUq] at hu; simp only [𝒝                , 𝒜                   ] at hu ⊢
            rcases hu with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd rfl hu3
          have hv012 : v ∈ ({q0, q1, q2} : Finset (Fin 7)) := by
            rw [hUq] at hv; simp only [𝒝                , 𝒜                   ] at hv ⊢
            rcases hv with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd rfl hv3
          rcases hP_q012 u hu012 v hv012 huv with euv | ⟨eu1, e1v⟩
          · exact hno_dist1 u hu v hv euv t1 ht1 t2 ht2 eu ev
          · exact hno_dist2 u hu q1 hq1U v hv huv eu1 e1v t1 ht1 t2 ht2 eu ev
    by_cases hexU : ∃ u ∈ U, ∃ t ∈ T, G.Adj u t
    · obtain ⟨u, hu, t, ht, eut⟩ := hexU
      exact hneed2 ⟨u, hu, fun v hv hvu t2 ht2 evt2 => hpair_T u hu v hv hvu.symm t ht t2 ht2 eut evt2⟩
    · push Not at hexU; exact hneed2 ⟨q0, hq0U, fun v hv _ t ht => hexU v hv t ht⟩
  by_cases h30 : G.Adj q3 q0
  · exact False.elim (hconn_false (Or.inl h30))
  · by_cases h31 : G.Adj q3 q1
    · exact False.elim (hconn_false (Or.inr (Or.inl h31)))
    · by_cases h32 : G.Adj q3 q2
      · exact False.elim (hconn_false (Or.inr (Or.inr h32)))
      · have hhit02 : (∃ t ∈ T, G.Adj q0 t) ∨ (∃ t ∈ T, G.Adj q2 t) := by
          by_contra hn; push Not at hn
          refine htw ⟨q0, q2, Or.inr ⟨h02, hnq02, fun w hw0 hw2 => ?_⟩⟩
          by_cases hwT : w ∈ T
          · exact ⟨fun h => absurd h (hn.1 w hwT), fun h => absurd h (hn.2 w hwT)⟩
          · have hwU : w ∈ ({q0, q1, q2, q3} : Finset (Fin 7)) := hUq ▸ hUdef ▸ 𝒡.mpr                ⟨𝒞               w, hwT⟩
            simp only [𝒝                , 𝒜                   ] at hwU
            rcases hwU with hw | hw | hw | hw
            · exact absurd hw hw0
            · rw [hw]; exact ⟨fun _ => eq12.symm, fun _ => eq01⟩
            · exact absurd hw hw2
            · rw [hw]; exact ⟨fun h => absurd h.symm h30, fun h => absurd h.symm h32⟩
        have hdo_T42 : ∀ r0 r2 : Fin 7, ({r0, r2} : Finset (Fin 7)) = {q0, q2} → r0 ≠ r2 →
            G.Adj r0 q1 → G.Adj q1 r2 → ¬ G.Adj r0 r2 → ¬ G.Adj q3 r0 → ¬ G.Adj q3 r2 →
            (∃ t ∈ T, G.Adj r0 t) → q G + q Gᶜ ≤ 7 + 2 := by
          intro r0 r2 hr02_eq hr02 er01 er12 hnr02 hn3r0 hn3r2 ⟨t0, ht0, er0t⟩
          have hr0U : r0 ∈ U := by
            have hm : r0 ∈ ({q0, q2} : Finset (Fin 7)) := hr02_eq ▸ by simp
            rw [hUq]; simp only [𝒝                , 𝒜                   ] at hm ⊢
            rcases hm with h | h <;> simp [h]
          have hr2U : r2 ∈ U := by
            have hm : r2 ∈ ({q0, q2} : Finset (Fin 7)) := hr02_eq ▸ by simp
            rw [hUq]; simp only [𝒝                , 𝒜                   ] at hm ⊢
            rcases hm with h | h <;> simp [h]
          have hnq1T : ∀ t ∈ T, ¬ G.Adj q1 t := fun t ht => hno_dist1 r0 hr0U q1 hq1U er01 t0 ht0 t ht er0t
          have hnr2T : ∀ t ∈ T, ¬ G.Adj r2 t := fun t ht => hno_dist2 r0 hr0U q1 hq1U r2 hr2U hr02 er01 er12 t0 ht0 t ht er0t
          have hq3_other : ∃ t1 ∈ T.erase t0, G.Adj q3 t1 := by
            by_contra hn; push Not at hn
            have hTe2 : (T.erase t0).card = 2 := by rw [𝒭                        ht0, hTc]
            obtain ⟨s1, s2, hs12, hTeq⟩ := 𝓂.mp                  hTe2
            have hs1m : s1 ∈ T.erase t0 := hTeq ▸ by simp
            have hs2m : s2 ∈ T.erase t0 := hTeq ▸ by simp
            rw [𝒠               ] at hs1m hs2m
            refine htw ⟨s1, s2, Or.inl ⟨hs12, hmemT s1 hs1m.2 s2 hs2m.2 hs12, fun w hw1 hw2 => ?_⟩⟩
            by_cases hwT : w ∈ T
            · exact ⟨fun _ => hmemT s2 hs2m.2 w hwT hw2.symm, fun _ => hmemT s1 hs1m.2 w hwT hw1.symm⟩
            · have hwU : w ∈ U := hUdef ▸ 𝒡.mpr                ⟨𝒞               w, hwT⟩
              have hw_cases : w = r0 ∨ w = q1 ∨ w = r2 ∨ w = q3 := by
                rw [hUq] at hwU; simp only [𝒝                , 𝒜                   ] at hwU
                rcases hwU with h | h | h | h
                · have : w ∈ ({r0, r2} : Finset (Fin 7)) := hr02_eq.symm ▸ (h ▸ by simp)
                  simp only [𝒝                , 𝒜                   ] at this; rcases this with h' | h' <;> simp [h']
                · exact Or.inr (Or.inl h)
                · have : w ∈ ({r0, r2} : Finset (Fin 7)) := hr02_eq.symm ▸ (h ▸ by simp)
                  simp only [𝒝                , 𝒜                   ] at this; rcases this with h' | h' <;> simp [h']
                · exact Or.inr (Or.inr (Or.inr h))
              rcases hw_cases with hw' | hw' | hw' | hw'
              · rw [hw']; exact ⟨fun h => absurd h.symm (hatmost1 r0 hr0U t0 ht0 s1 hs1m.2 hs1m.1.symm er0t),
                                 fun h => absurd h.symm (hatmost1 r0 hr0U t0 ht0 s2 hs2m.2 hs2m.1.symm er0t)⟩
              · rw [hw']; exact ⟨fun h => absurd h.symm (hnq1T s1 hs1m.2), fun h => absurd h.symm (hnq1T s2 hs2m.2)⟩
              · rw [hw']; exact ⟨fun h => absurd h.symm (hnr2T s1 hs1m.2), fun h => absurd h.symm (hnr2T s2 hs2m.2)⟩
              · rw [hw']; exact ⟨fun h => absurd h.symm (hn s1 (𝒠.mpr                hs1m)),
                                 fun h => absurd h.symm (hn s2 (𝒠.mpr                hs2m))⟩
          obtain ⟨t1, ht1e, eq3t1⟩ := hq3_other
          have hTe1 : ((T.erase t0).erase t1).card = 1 := by rw [𝒭                        ht1e, 𝒭                        ht0, hTc]
          obtain ⟨t2, ht2eq⟩ := 𝓆.mp                  hTe1
          have ht2m : t2 ∈ (T.erase t0).erase t1 := ht2eq ▸ by simp
          rw [𝒠               , 𝒠               ] at ht2m
          rw [𝒠               ] at ht1e
          let fm : Fin 7 → Fin 7 := ![t0, t1, t2, r0, q1, r2, q3]
          have hsm : 𝒾                   fm := fun s => by
            by_cases hsT : s ∈ T
            · by_cases h0 : s = t0
              · exact ⟨0, h0.symm⟩
              · by_cases h1 : s = t1
                · exact ⟨1, h1.symm⟩
                · have : s ∈ ({t2} : Finset (Fin 7)) := ht2eq ▸ 𝒠.mpr                ⟨h1, 𝒠.mpr                ⟨h0, hsT⟩⟩
                  exact ⟨2, (𝒜.mp                    this).symm⟩
            · have hsU : s ∈ U := hUdef ▸ 𝒡.mpr                ⟨𝒞               s, hsT⟩
              rw [hUq] at hsU; simp only [𝒝                , 𝒜                   ] at hsU
              rcases hsU with h | h | h | h
              · have : s ∈ ({r0, r2} : Finset (Fin 7)) := hr02_eq.symm ▸ (h ▸ by simp)
                simp only [𝒝                , 𝒜                   ] at this
                rcases this with rfl | rfl
                · exact ⟨3, rfl⟩
                · exact ⟨5, rfl⟩
              · exact ⟨4, h.symm⟩
              · have : s ∈ ({r0, r2} : Finset (Fin 7)) := hr02_eq.symm ▸ (h ▸ by simp)
                simp only [𝒝                , 𝒜                   ] at this
                rcases this with rfl | rfl
                · exact ⟨3, rfl⟩
                · exact ⟨5, rfl⟩
              · exact ⟨6, h.symm⟩
          have nr0t1 : ¬ G.Adj r0 t1 := hatmost1 r0 hr0U t0 ht0 t1 ht1e.2 ht1e.1.symm er0t
          have nr0t2 : ¬ G.Adj r0 t2 := hatmost1 r0 hr0U t0 ht0 t2 ht2m.2.2 ht2m.2.1.symm er0t
          have nq3t0 : ¬ G.Adj q3 t0 := hatmost1 q3 hq3U t1 ht1e.2 t0 ht0 ht1e.1 eq3t1
          have nq3t2 : ¬ G.Adj q3 t2 := hatmost1 q3 hq3U t1 ht1e.2 t2 ht2m.2.2 ht2m.1.symm eq3t1
          have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 fm hsm eH7_T42 fun i j hij => by
            fin_cases i <;> fin_cases j <;>
              simp [fm, eH7_T42, graphH7,
                nr0t1, not_adj_symm nr0t1, nr0t2, not_adj_symm nr0t2,
                hnq1T t0 ht0, not_adj_symm (hnq1T t0 ht0), hnq1T t1 ht1e.2, not_adj_symm (hnq1T t1 ht1e.2),
                hnq1T t2 ht2m.2.2, not_adj_symm (hnq1T t2 ht2m.2.2),
                hnr2T t0 ht0, not_adj_symm (hnr2T t0 ht0), hnr2T t1 ht1e.2, not_adj_symm (hnr2T t1 ht1e.2),
                hnr2T t2 ht2m.2.2, not_adj_symm (hnr2T t2 ht2m.2.2),
                nq3t0, not_adj_symm nq3t0, nq3t2, not_adj_symm nq3t2,
                hnr02, not_adj_symm hnr02, hn3r0, not_adj_symm hn3r0, h31, not_adj_symm h31,
                hn3r2, not_adj_symm hn3r2] at hij ⊢
          have := q_le_card G; omega
        rcases hhit02 with h0 | h2
        · exact hdo_T42 q0 q2 rfl h02 eq01 eq12 hnq02 h30 h32 h0
        · exact hdo_T42 q2 q0 (by ext s; simp; tauto) h02.symm eq12.symm eq01.symm (not_adj_symm hnq02) h32 h30 h2

lemma n7_tri_matching_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (T U : Finset (Fin 7)) (hTc : T.card = 3) (hUdef : U = 𝒥           \ T)
    (hmemT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y)
    (hatmost1 : ∀ u ∈ U, ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2)
    (hno_dist1 : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj v t2)
    (p0 p1 p2 p3 : Fin 7) (hU_pq : U = {p0, p1, p2, p3})
    (ep01 : G.Adj p0 p1) (ep23 : G.Adj p2 p3)
    (hcross01 : ∀ x ∈ ({p0, p1} : Finset (Fin 7)), ∀ y ∈ ({p2, p3} : Finset (Fin 7)), ¬ G.Adj x y) :
    q G + q Gᶜ ≤ 7 + 2 := by
  have hno02 : ¬ G.Adj p0 p2 := hcross01 p0 (by simp) p2 (by simp)
  have hno03 : ¬ G.Adj p0 p3 := hcross01 p0 (by simp) p3 (by simp)
  have hno12 : ¬ G.Adj p1 p2 := hcross01 p1 (by simp) p2 (by simp)
  have hno13 : ¬ G.Adj p1 p3 := hcross01 p1 (by simp) p3 (by simp)
  have hhit01 : (∃ t ∈ T, G.Adj p0 t) ∨ (∃ t ∈ T, G.Adj p1 t) := by
    by_contra hn; push Not at hn
    refine htw ⟨p0, p1, Or.inl ⟨G.ne_of_adj ep01, ep01, fun s hs0 hs1 => ?_⟩⟩
    by_cases hsT : s ∈ T
    · exact ⟨fun h => absurd h (hn.1 s hsT), fun h => absurd h (hn.2 s hsT)⟩
    · have hsU : s ∈ ({p0, p1, p2, p3} : Finset (Fin 7)) := hU_pq ▸ hUdef ▸ 𝒡.mpr                ⟨𝒞               s, hsT⟩
      simp only [𝒝                , 𝒜                   ] at hsU
      rcases hsU with hs | hs | hs | hs
      · exact absurd hs hs0
      · exact absurd hs hs1
      · rw [hs]; exact ⟨fun h => absurd h hno02, fun h => absurd h hno12⟩
      · rw [hs]; exact ⟨fun h => absurd h hno03, fun h => absurd h hno13⟩
  have hhit23 : (∃ t ∈ T, G.Adj p2 t) ∨ (∃ t ∈ T, G.Adj p3 t) := by
    by_contra hn; push Not at hn
    refine htw ⟨p2, p3, Or.inl ⟨G.ne_of_adj ep23, ep23, fun s hs2 hs3 => ?_⟩⟩
    by_cases hsT : s ∈ T
    · exact ⟨fun h => absurd h (hn.1 s hsT), fun h => absurd h (hn.2 s hsT)⟩
    · have hsU : s ∈ ({p0, p1, p2, p3} : Finset (Fin 7)) := hU_pq ▸ hUdef ▸ 𝒡.mpr                ⟨𝒞               s, hsT⟩
      simp only [𝒝                , 𝒜                   ] at hsU
      rcases hsU with hs | hs | hs | hs
      · rw [hs]; exact ⟨fun h => absurd h.symm hno02, fun h => absurd h.symm hno03⟩
      · rw [hs]; exact ⟨fun h => absurd h.symm hno12, fun h => absurd h.symm hno13⟩
      · exact absurd hs hs2
      · exact absurd hs hs3
  have hdo_T33 : ∀ q0 q1 q2 q3 : Fin 7, ({q0, q1} : Finset (Fin 7)) = {p0, p1} → ({q2, q3} : Finset (Fin 7)) = {p2, p3} →
      G.Adj q0 q1 → G.Adj q2 q3 → (∃ t ∈ T, G.Adj q0 t) → (∃ t ∈ T, G.Adj q2 t) → q G + q Gᶜ ≤ 7 + 2 := by
    intro q0 q1 q2 q3 h01e h23e eq01 eq23 ⟨t0, ht0, eq0t⟩ ⟨t1, ht1, eq2t⟩
    have hq0U : q0 ∈ U := by
      have hm : q0 ∈ ({p0, p1} : Finset (Fin 7)) := h01e ▸ by simp
      rw [hU_pq]; simp only [𝒝                , 𝒜                   ] at hm ⊢; rcases hm with h | h <;> simp [h]
    have hq1U : q1 ∈ U := by
      have hm : q1 ∈ ({p0, p1} : Finset (Fin 7)) := h01e ▸ by simp
      rw [hU_pq]; simp only [𝒝                , 𝒜                   ] at hm ⊢; rcases hm with h | h <;> simp [h]
    have hq2U : q2 ∈ U := by
      have hm : q2 ∈ ({p2, p3} : Finset (Fin 7)) := h23e ▸ by simp
      rw [hU_pq]; simp only [𝒝                , 𝒜                   ] at hm ⊢; rcases hm with h | h <;> simp [h]
    have hq3U : q3 ∈ U := by
      have hm : q3 ∈ ({p2, p3} : Finset (Fin 7)) := h23e ▸ by simp
      rw [hU_pq]; simp only [𝒝                , 𝒜                   ] at hm ⊢; rcases hm with h | h <;> simp [h]
    have hq1_noT : ∀ t ∈ T, ¬ G.Adj q1 t := fun t ht => hno_dist1 q0 hq0U q1 hq1U eq01 t0 ht0 t ht eq0t
    have hq3_noT : ∀ t ∈ T, ¬ G.Adj q3 t := fun t ht => hno_dist1 q2 hq2U q3 hq3U eq23 t1 ht1 t ht eq2t
    have hno_cross' : ∀ x ∈ ({q0, q1} : Finset (Fin 7)), ∀ y ∈ ({q2, q3} : Finset (Fin 7)), ¬ G.Adj x y :=
      fun x hx y hy => hcross01 x (h01e ▸ hx) y (h23e ▸ hy)
    have ht01 : t0 ≠ t1 := by
      intro heq; subst heq
      have hTe2 : (T.erase t0).card = 2 := by rw [𝒭                        ht0, hTc]
      obtain ⟨s1, s2, hs12, hTeq⟩ := 𝓂.mp                  hTe2
      have hs1m : s1 ∈ T.erase t0 := hTeq ▸ by simp
      have hs2m : s2 ∈ T.erase t0 := hTeq ▸ by simp
      rw [𝒠               ] at hs1m hs2m
      refine htw ⟨s1, s2, Or.inl ⟨hs12, hmemT s1 hs1m.2 s2 hs2m.2 hs12, fun w hw1 hw2 => ?_⟩⟩
      by_cases hwT : w ∈ T
      · exact ⟨fun _ => hmemT s2 hs2m.2 w hwT hw2.symm, fun _ => hmemT s1 hs1m.2 w hwT hw1.symm⟩
      · have hwU : w ∈ U := hUdef ▸ 𝒡.mpr                ⟨𝒞               w, hwT⟩
        have hw_or : w = q0 ∨ w = q1 ∨ w = q2 ∨ w = q3 := by
          rw [hU_pq] at hwU; simp only [𝒝                , 𝒜                   ] at hwU
          rcases hwU with h | h | h | h
          · have : w ∈ ({q0, q1} : Finset (Fin 7)) := h01e.symm ▸ (h ▸ by simp)
            simp only [𝒝                , 𝒜                   ] at this; rcases this with h' | h' <;> simp [h']
          · have : w ∈ ({q0, q1} : Finset (Fin 7)) := h01e.symm ▸ (h ▸ by simp)
            simp only [𝒝                , 𝒜                   ] at this; rcases this with h' | h' <;> simp [h']
          · have : w ∈ ({q2, q3} : Finset (Fin 7)) := h23e.symm ▸ (h ▸ by simp)
            simp only [𝒝                , 𝒜                   ] at this; rcases this with h' | h' <;> simp [h']
          · have : w ∈ ({q2, q3} : Finset (Fin 7)) := h23e.symm ▸ (h ▸ by simp)
            simp only [𝒝                , 𝒜                   ] at this; rcases this with h' | h' <;> simp [h']
        rcases hw_or with hw' | hw' | hw' | hw'
        · rw [hw']; exact ⟨fun h => absurd h.symm (hatmost1 q0 hq0U t0 ht0 s1 hs1m.2 hs1m.1.symm eq0t),
                           fun h => absurd h.symm (hatmost1 q0 hq0U t0 ht0 s2 hs2m.2 hs2m.1.symm eq0t)⟩
        · rw [hw']; exact ⟨fun h => absurd h.symm (hq1_noT s1 hs1m.2), fun h => absurd h.symm (hq1_noT s2 hs2m.2)⟩
        · rw [hw']; exact ⟨fun h => absurd h.symm (hatmost1 q2 hq2U t0 ht0 s1 hs1m.2 hs1m.1.symm eq2t),
                           fun h => absurd h.symm (hatmost1 q2 hq2U t0 ht0 s2 hs2m.2 hs2m.1.symm eq2t)⟩
        · rw [hw']; exact ⟨fun h => absurd h.symm (hq3_noT s1 hs1m.2), fun h => absurd h.symm (hq3_noT s2 hs2m.2)⟩
    have hTe1 : ((T.erase t0).erase t1).card = 1 := by
      rw [𝒭                        (𝒠.mpr                ⟨ht01.symm, ht1⟩), 𝒭                        ht0, hTc]
    obtain ⟨t2, ht2eq⟩ := 𝓆.mp                  hTe1
    have ht2m : t2 ∈ (T.erase t0).erase t1 := ht2eq ▸ by simp
    rw [𝒠               , 𝒠               ] at ht2m
    let fm : Fin 7 → Fin 7 := ![t0, t1, t2, q0, q1, q2, q3]
    have hsm : 𝒾                   fm := fun s => by
      by_cases hsT : s ∈ T
      · by_cases h0 : s = t0
        · exact ⟨0, h0.symm⟩
        · by_cases h1 : s = t1
          · exact ⟨1, h1.symm⟩
          · have : s ∈ ({t2} : Finset (Fin 7)) := ht2eq ▸ 𝒠.mpr                ⟨h1, 𝒠.mpr                ⟨h0, hsT⟩⟩
            exact ⟨2, (𝒜.mp                    this).symm⟩
      · have hsU : s ∈ U := hUdef ▸ 𝒡.mpr                ⟨𝒞               s, hsT⟩
        rw [hU_pq] at hsU; simp only [𝒝                , 𝒜                   ] at hsU
        rcases hsU with h | h | h | h
        · have : s ∈ ({q0, q1} : Finset (Fin 7)) := h01e.symm ▸ (h ▸ by simp)
          simp only [𝒝                , 𝒜                   ] at this
          rcases this with rfl | rfl
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        · have : s ∈ ({q0, q1} : Finset (Fin 7)) := h01e.symm ▸ (h ▸ by simp)
          simp only [𝒝                , 𝒜                   ] at this
          rcases this with rfl | rfl
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        · have : s ∈ ({q2, q3} : Finset (Fin 7)) := h23e.symm ▸ (h ▸ by simp)
          simp only [𝒝                , 𝒜                   ] at this
          rcases this with rfl | rfl
          · exact ⟨5, rfl⟩
          · exact ⟨6, rfl⟩
        · have : s ∈ ({q2, q3} : Finset (Fin 7)) := h23e.symm ▸ (h ▸ by simp)
          simp only [𝒝                , 𝒜                   ] at this
          rcases this with rfl | rfl
          · exact ⟨5, rfl⟩
          · exact ⟨6, rfl⟩
    have nq0t1 : ¬ G.Adj q0 t1 := hatmost1 q0 hq0U t0 ht0 t1 ht1 ht01 eq0t
    have nq0t2 : ¬ G.Adj q0 t2 := hatmost1 q0 hq0U t0 ht0 t2 ht2m.2.2 ht2m.2.1.symm eq0t
    have nq2t0 : ¬ G.Adj q2 t0 := hatmost1 q2 hq2U t1 ht1 t0 ht0 ht01.symm eq2t
    have nq2t2 : ¬ G.Adj q2 t2 := hatmost1 q2 hq2U t1 ht1 t2 ht2m.2.2 ht2m.1.symm eq2t
    have nc02 := hno_cross' q0 (by simp) q2 (by simp); have nc03 := hno_cross' q0 (by simp) q3 (by simp)
    have nc12 := hno_cross' q1 (by simp) q2 (by simp); have nc13 := hno_cross' q1 (by simp) q3 (by simp)
    have hqc2 : q Gᶜ ≤ 2 := q_compl_le_two_of_map_H7 fm hsm eH7_T33 fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        simp [fm, eH7_T33, graphH7,
          nq0t1, not_adj_symm nq0t1, nq0t2, not_adj_symm nq0t2,
          hq1_noT t0 ht0, not_adj_symm (hq1_noT t0 ht0), hq1_noT t1 ht1, not_adj_symm (hq1_noT t1 ht1),
          hq1_noT t2 ht2m.2.2, not_adj_symm (hq1_noT t2 ht2m.2.2),
          nq2t0, not_adj_symm nq2t0, nq2t2, not_adj_symm nq2t2,
          hq3_noT t0 ht0, not_adj_symm (hq3_noT t0 ht0), hq3_noT t1 ht1, not_adj_symm (hq3_noT t1 ht1),
          hq3_noT t2 ht2m.2.2, not_adj_symm (hq3_noT t2 ht2m.2.2),
          nc02, not_adj_symm nc02, nc03, not_adj_symm nc03, nc12, not_adj_symm nc12, nc13, not_adj_symm nc13] at hij ⊢
    have := q_le_card G; omega
  rcases hhit01 with h0 | h1 <;> rcases hhit23 with h2 | h3
  · exact hdo_T33 p0 p1 p2 p3 rfl rfl ep01 ep23 h0 h2
  · exact hdo_T33 p0 p1 p3 p2 rfl (by ext s; simp; tauto) ep01 ep23.symm h0 h3
  · exact hdo_T33 p1 p0 p2 p3 (by ext s; simp; tauto) rfl ep01.symm ep23 h1 h2
  · exact hdo_T33 p1 p0 p3 p2 (by ext s; simp; tauto) (by ext s; simp; tauto) ep01.symm ep23.symm h1 h3

lemma n7_tri_bound (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G) (hqc4 : q Gᶜ ≤ 4)
    (h4 : ¬ HasCycle G 4) (h5 : ¬ HasCycle G 5) (h6 : ¬ HasCycle G 6) (hc3 : HasCycle G 3) :
    q G + q Gᶜ ≤ 7 + 2 := by
  obtain ⟨ft, hft⟩ := hc3
  let a := ft 0; let b := ft 1; let c := ft 2
  have eab : G.Adj a b := hft 0; have ebc : G.Adj b c := hft 1; have eac : G.Adj a c := (hft 2).symm
  let T : Finset (Fin 7) := {a, b, c}
  have hab : a ≠ b := ft.injective.ne (by decide)
  have hac : a ≠ c := ft.injective.ne (by decide)
  have hbc : b ≠ c := ft.injective.ne (by decide)
  have hTc : T.card = 3 := card_three_of_ne hab hac hbc
  let U : Finset (Fin 7) := 𝒥           \ T
  have hUc : U.card = 4 := by
    rw [𝒽                , 𝓍                , 𝒿               , 𝒹               , hTc]
  obtain ⟨u0, hu0U⟩ := 𝓈.mp               (by omega : 0 < U.card)
  have hU3 : (U.erase u0).card = 3 := by rw [𝒭                        hu0U, hUc]
  obtain ⟨u1, u2, u3, _, _, _, hUe⟩ := 𝓯.mp                    hU3
  have hUeq : U = {u0, u1, u2, u3} := by rw [← 𝔲                   hu0U, hUe]
  have hall : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = u0 ∨ t = u1 ∨ t = u2 ∨ t = u3 := fun t => by
    by_cases ht : t ∈ T
    · simp only [T, 𝒝                , 𝒜                   ] at ht; rcases ht with h | h | h <;> simp [h]
    · have : t ∈ ({u0, u1, u2, u3} : Finset (Fin 7)) := hUeq ▸ 𝒡.mpr                ⟨𝒞               t, ht⟩
      simp only [𝒝                , 𝒜                   ] at this; rcases this with h | h | h | h <;> simp [h]
  have hmemT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
    simp only [T, 𝒝                , 𝒜                   ] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact eab | exact eab.symm | exact ebc | exact ebc.symm | exact eac | exact eac.symm
  have hneTU : ∀ t ∈ T, ∀ u ∈ U, t ≠ u := fun t ht u hu h => (𝒡.mp                hu).2 (h ▸ ht)
  have hatmost1 : ∀ u ∈ U, ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj u t2 := by
    intro u hu t1 h1 t2 h2 h12 e1 e2
    have hrem : (T \ ({t1, t2} : Finset (Fin 7))).Nonempty := by
      rw [𝒸                           ]; intro hemp
      have hle := 𝒧                   (𝒴.mp                                hemp)
      rw [𝒳                h12] at hle; omega
    obtain ⟨t3, ht3⟩ := hrem
    simp only [𝒡               , 𝒝                , 𝒜                   , not_or] at ht3
    exact h4 (mkCycle4 t1 u t2 t3
      (inj_vec4 (hneTU _ h1 _ hu) h12 (Ne.symm ht3.2.1) (hneTU _ h2 _ hu).symm (hneTU _ ht3.1 _ hu).symm (Ne.symm ht3.2.2))
      e1.symm e2 (hmemT t2 h2 t3 ht3.1 (Ne.symm ht3.2.2)) (hmemT t3 ht3.1 t1 h1 ht3.2.1))
  have hno_dist1_diff : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → G.Adj u t1 → ¬ G.Adj v t2 :=
    fun u hu v hv euv t1 h1 t2 h2 h12 e1 e2 =>
      h4 (mkCycle4 t1 u v t2
        (inj_vec4 (hneTU _ h1 _ hu) (hneTU _ h1 _ hv) h12 (G.ne_of_adj euv) (hneTU _ h2 _ hu).symm (hneTU _ h2 _ hv).symm)
        e1.symm euv e2 (hmemT t2 h2 t1 h1 h12.symm))
  have hno_dist2 : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, u ≠ w → G.Adj u v → G.Adj v w →
      ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj w t2 := fun u hu v hv w hw huw euv evw t1 h1 t2 h2 e1 e2 => by
    have huv := G.ne_of_adj euv; have hvw := G.ne_of_adj evw
    by_cases h12 : t1 = t2
    · exact h4 (mkCycle4 t1 u v w
        (inj_vec4 (hneTU _ h1 _ hu) (hneTU _ h1 _ hv) (hneTU _ h1 _ hw) huv huw hvw)
        e1.symm euv evw (h12 ▸ e2))
    · exact h5 (mkCycle5 t1 u v w t2
        (inj_vec5 (hneTU _ h1 _ hu) (hneTU _ h1 _ hv) (hneTU _ h1 _ hw) h12 huv huw (hneTU _ h2 _ hu).symm
          hvw (hneTU _ h2 _ hv).symm (hneTU _ h2 _ hw).symm)
        e1.symm euv evw e2 (hmemT t2 h2 t1 h1 (Ne.symm h12)))
  have hno_dist3 : ∀ p1 ∈ U, ∀ p2 ∈ U, ∀ p3 ∈ U, ∀ p4 ∈ U,
      p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p4 → G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p3 p4 →
      ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj p1 t1 → ¬ G.Adj p4 t2 :=
    fun p1 h1 p2 h2 p3 h3 p4 h4' h13 h14 h24 e12 e23 e34 t1 ht1 t2 ht2 et1 et2 => by
    have h12 := G.ne_of_adj e12; have h23 := G.ne_of_adj e23; have h34 := G.ne_of_adj e34
    by_cases ht12 : t1 = t2
    · exact h5 (mkCycle5 t1 p1 p2 p3 p4
        (inj_vec5 (hneTU _ ht1 _ h1) (hneTU _ ht1 _ h2) (hneTU _ ht1 _ h3) (hneTU _ ht1 _ h4') h12 h13 h14 h23 h24 h34)
        et1.symm e12 e23 e34 (ht12 ▸ et2))
    · exact h6 (mkCycle6 t1 p1 p2 p3 p4 t2
        (inj_vec6 (hneTU _ ht1 _ h1) (hneTU _ ht1 _ h2) (hneTU _ ht1 _ h3) (hneTU _ ht1 _ h4') ht12
          h12 h13 h14 (hneTU _ ht2 _ h1).symm h23 h24 (hneTU _ ht2 _ h2).symm
          h34 (hneTU _ ht2 _ h3).symm (hneTU _ ht2 _ h4').symm)
        et1.symm e12 e23 e34 et2 (hmemT t2 ht2 t1 ht1 (Ne.symm ht12)))
  by_cases hbow : ∃ t ∈ T, ∃ u ∈ U, ∃ v ∈ U, G.Adj u v ∧ G.Adj t u ∧ G.Adj t v
  · obtain ⟨t0, ht0, u, huU, v, hvU, euv, etu, etv⟩ := hbow
    have hTe2 : (T.erase t0).card = 2 := by rw [𝒭                        ht0, hTc]
    obtain ⟨t1, t2, ht12, hTeq⟩ := 𝓂.mp                  hTe2
    have hUrem : (U \ ({u, v} : Finset (Fin 7))).card = 2 := by
      have hsub : ({u, v} : Finset (Fin 7)) ⊆ U := by
        intro z hz; simp only [𝒝                , 𝒜                   ] at hz; rcases hz with rfl | rfl <;> assumption
      rw [𝒽                , 𝓙.mpr                    hsub, hUc, 𝒳                (G.ne_of_adj euv)]
    obtain ⟨x, y, _, hXYeq⟩ := 𝓂.mp                  hUrem
    have ht1m : t1 ∈ T.erase t0 := hTeq ▸ by simp
    have ht2m : t2 ∈ T.erase t0 := hTeq ▸ by simp
    rw [𝒠               ] at ht1m ht2m
    have hall' : ∀ s : Fin 7, s = t0 ∨ s = t1 ∨ s = t2 ∨ s = u ∨ s = v ∨ s = x ∨ s = y := fun s => by
      by_cases hsT : s ∈ T
      · by_cases hst : s = t0
        · exact Or.inl hst
        · have : s ∈ ({t1, t2} : Finset (Fin 7)) := hTeq ▸ 𝒠.mpr                ⟨hst, hsT⟩
          simp only [𝒝                , 𝒜                   ] at this; rcases this with h | h <;> simp [h]
      · have hsU : s ∈ U := 𝒡.mpr                ⟨𝒞               s, hsT⟩
        by_cases hsu : s ∈ ({u, v} : Finset (Fin 7))
        · simp only [𝒝                , 𝒜                   ] at hsu; rcases hsu with h | h <;> simp [h]
        · have : s ∈ ({x, y} : Finset (Fin 7)) := hXYeq ▸ 𝒡.mpr                ⟨hsU, hsu⟩
          simp only [𝒝                , 𝒜                   ] at this; rcases this with h | h <;> simp [h]
    have hq5 := n7_tri_bowtie_G1761552 G htw h4 h5 t0 t1 t2 u v x y hall'
      (hmemT t0 ht0 t1 ht1m.2 ht1m.1.symm) (hmemT t1 ht1m.2 t2 ht2m.2 ht12)
      (hmemT t0 ht0 t2 ht2m.2 ht2m.1.symm) etu etv euv
    omega
  · push Not at hbow
    have hno_dist1 : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ t1 ∈ T, ∀ t2 ∈ T, G.Adj u t1 → ¬ G.Adj v t2 := by
      intro u hu v hv euv t1 h1 t2 h2 e1 e2
      by_cases h12 : t1 = t2
      · exact hbow t1 h1 u hu v hv euv e1.symm (h12 ▸ e2.symm)
      · exact hno_dist1_diff u hu v hv euv t1 h1 t2 h2 h12 e1 e2
    have hno_triU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj y z → ¬ G.Adj x z := fun x hx y hy z hz exy eyz exz => by
      have hUrem1 : (U \ ({x, y, z} : Finset (Fin 7))).card = 1 := by
        have hsub : ({x, y, z} : Finset (Fin 7)) ⊆ U := by
          intro t ht; simp only [𝒝                , 𝒜                   ] at ht; rcases ht with rfl | rfl | rfl <;> assumption
        rw [𝒽                , 𝓙.mpr                    hsub, hUc,
          card_three_of_ne (G.ne_of_adj exy) (G.ne_of_adj exz) (G.ne_of_adj eyz)]
      obtain ⟨w, hw_eq⟩ := 𝓆.mp                  hUrem1
      have hall' : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = x ∨ t = y ∨ t = z ∨ t = w := fun t => by
        by_cases htT : t ∈ T
        · simp only [T, 𝒝                , 𝒜                   ] at htT; rcases htT with h | h | h <;> simp [h]
        · have htU : t ∈ U := 𝒡.mpr                ⟨𝒞               t, htT⟩
          by_cases hxyz : t ∈ ({x, y, z} : Finset (Fin 7))
          · simp only [𝒝                , 𝒜                   ] at hxyz; rcases hxyz with h | h | h <;> simp [h]
          · have : t ∈ ({w} : Finset (Fin 7)) := hw_eq ▸ 𝒡.mpr                ⟨htU, hxyz⟩
            simp only [𝒜                   ] at this; simp [this]
      exact n7_tri_disj_false G htw h4 h5 a b c x y z w hall' eab ebc eac exy eyz exz
    have hneed2 : ¬ (∃ u0 ∈ U, ∀ u ∈ U, u ≠ u0 → ∀ t ∈ T, ¬ G.Adj u t) := by
      rintro ⟨u0, hu0, hrest⟩
      have htwT : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → ¬ G.Adj u0 t1 → ¬ G.Adj u0 t2 → False :=
        fun t1 h1 t2 h2 h12 hn1 hn2 => by
          refine htw ⟨t1, t2, Or.inl ⟨h12, hmemT t1 h1 t2 h2 h12, fun s hs1 hs2 => ?_⟩⟩
          by_cases hsT : s ∈ T
          · exact ⟨fun _ => hmemT t2 h2 s hsT hs2.symm, fun _ => hmemT t1 h1 s hsT hs1.symm⟩
          · have hsU : s ∈ U := 𝒡.mpr                ⟨𝒞               s, hsT⟩
            by_cases hsu0 : s = u0
            · rw [hsu0]; exact ⟨fun h => absurd h.symm hn1, fun h => absurd h.symm hn2⟩
            · exact ⟨fun h => absurd h.symm (hrest s hsU hsu0 t1 h1), fun h => absurd h.symm (hrest s hsU hsu0 t2 h2)⟩
      have haT : a ∈ T := by simp [T]
      have hbT : b ∈ T := by simp [T]
      have hcT : c ∈ T := by simp [T]
      by_cases ha : G.Adj u0 a
      · exact htwT b hbT c hcT hbc (hatmost1 u0 hu0 a haT b hbT hab ha) (hatmost1 u0 hu0 a haT c hcT hac ha)
      · by_cases hb : G.Adj u0 b
        · exact htwT a haT c hcT hac ha (hatmost1 u0 hu0 b hbT c hcT hbc hb)
        · exact htwT a haT b hbT hab ha hb
    by_cases hUedge : ∃ x ∈ U, ∃ y ∈ U, G.Adj x y
    · obtain ⟨p0, hp0U, p1, hp1U, ep01⟩ := hUedge
      have hUrem2 : (U \ ({p0, p1} : Finset (Fin 7))).card = 2 := by
        have hsub : ({p0, p1} : Finset (Fin 7)) ⊆ U := by
          intro t ht; simp only [𝒝                , 𝒜                   ] at ht; rcases ht with rfl | rfl <;> assumption
        rw [𝒽                , 𝓙.mpr                    hsub, hUc, 𝒳                (G.ne_of_adj ep01)]
      obtain ⟨p2, p3, hp23, hrem_eq⟩ := 𝓂.mp                  hUrem2
      have hp2m : p2 ∈ U \ ({p0, p1} : Finset (Fin 7)) := hrem_eq ▸ by simp
      have hp3m : p3 ∈ U \ ({p0, p1} : Finset (Fin 7)) := hrem_eq ▸ by simp
      simp only [𝒡               , 𝒝                , 𝒜                   , not_or] at hp2m hp3m
      have hU_pq : U = {p0, p1, p2, p3} := by
        symm; refine 𝒯                              ?_ ?_
        · intro t ht; simp only [𝒝                , 𝒜                   ] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> first | exact hp0U | exact hp1U | exact hp2m.1 | exact hp3m.1
        · rw [card_four_of_ne (G.ne_of_adj ep01) (Ne.symm hp2m.2.1) (Ne.symm hp3m.2.1)
            (Ne.symm hp2m.2.2) (Ne.symm hp3m.2.2) hp23]; omega
      by_cases hcross01 : ∃ x ∈ ({p0, p1} : Finset (Fin 7)), ∃ y ∈ ({p2, p3} : Finset (Fin 7)), G.Adj x y
      · obtain ⟨x0, hx0, y0, hy0, ex0y0⟩ := hcross01
        simp only [𝒝                , 𝒜                   ] at hx0 hy0
        rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0
        · rw [hx0, hy0] at ex0y0
          exact n7_tri_P3_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 hno_dist2 hno_dist3 hno_triU hneed2
            p1 p0 p2 p3 (by rw [hU_pq]; ext s; simp only [𝒝                , 𝒜                   ]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
            (Ne.symm hp2m.2.2) (Ne.symm hp3m.2.2) (Ne.symm hp3m.2.1) hp23 ep01.symm ex0y0
        · rw [hx0, hy0] at ex0y0
          exact n7_tri_P3_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 hno_dist2 hno_dist3 hno_triU hneed2
            p1 p0 p3 p2 (by rw [hU_pq]; ext s; simp only [𝒝                , 𝒜                   ]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
            (Ne.symm hp3m.2.2) (Ne.symm hp2m.2.2) (Ne.symm hp2m.2.1) hp23.symm ep01.symm ex0y0
        · rw [hx0, hy0] at ex0y0
          exact n7_tri_P3_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 hno_dist2 hno_dist3 hno_triU hneed2
            p0 p1 p2 p3 hU_pq (Ne.symm hp2m.2.1) (Ne.symm hp3m.2.1) (Ne.symm hp3m.2.2) hp23 ep01 ex0y0
        · rw [hx0, hy0] at ex0y0
          exact n7_tri_P3_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 hno_dist2 hno_dist3 hno_triU hneed2
            p0 p1 p3 p2 (by rw [hU_pq]; ext s; simp only [𝒝                , 𝒜                   ]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
            (Ne.symm hp3m.2.1) (Ne.symm hp2m.2.1) (Ne.symm hp2m.2.2) hp23.symm ep01 ex0y0
      · push Not at hcross01
        by_cases ep23 : G.Adj p2 p3
        · exact n7_tri_matching_bound G htw T U hTc rfl hmemT hatmost1 hno_dist1 p0 p1 p2 p3 hU_pq ep01 ep23 hcross01
        · have hall' : ∀ t : Fin 7, t = a ∨ t = b ∨ t = c ∨ t = p0 ∨ t = p1 ∨ t = p2 ∨ t = p3 := fun t => by
            by_cases htT : t ∈ T
            · simp only [T, 𝒝                , 𝒜                   ] at htT; rcases htT with h | h | h <;> simp [h]
            · have : t ∈ ({p0, p1, p2, p3} : Finset (Fin 7)) := hU_pq ▸ 𝒡.mpr                ⟨𝒞               t, htT⟩
              simp only [𝒝                , 𝒜                   ] at this; rcases this with h | h | h | h <;> simp [h]
          exact n7_tri_one_edge_bound G htw hqc4 a b c p0 p1 p2 p3 hall' eab ebc eac ep01
            (fun u hu v hv => by
              simp only [𝒝                , 𝒜                   ] at hu hv
              rcases hu with hu | hu <;> rcases hv with hv | hv | hv | hv <;> rw [hu, hv] <;>
                first | exact G.irrefl | exact ep23 | exact not_adj_symm ep23
                      | exact not_adj_symm (hcross01 p0 (by simp) p2 (by simp))
                      | exact not_adj_symm (hcross01 p1 (by simp) p2 (by simp))
                      | exact not_adj_symm (hcross01 p0 (by simp) p3 (by simp))
                      | exact not_adj_symm (hcross01 p1 (by simp) p3 (by simp)))
            (fun u hu => hatmost1 u (hU_pq ▸ hu))
            (fun t1 h1 t2 h2 => hno_dist1 p0 hp0U p1 hp1U ep01 t1 h1 t2 h2)
    · push Not at hUedge
      have hq5 := n7_tri_indep_K1Net G htw a b c u0 u1 u2 u3 hall eab ebc eac
        (fun u hu v hv => hUedge u (hUeq ▸ hu) v (hUeq ▸ hv))
        (fun u hu => hatmost1 u (hUeq ▸ hu))
      omega

lemma H1_at_7_twinFree_dense_compl (G : SimpleGraph (Fin 7)) (htw : ¬ HasTwin G)
    (hec11 : 11 ≤ edgeCount Gᶜ) : q G + q Gᶜ ≤ 7 + 2 := by
  have htwc : ¬ HasTwin Gᶜ := fun h => htw (hasTwin_compl.mp h)
  have hqc4 : q Gᶜ ≤ 4 := by
    rcases n7_dense_C67 Gᶜ htwc hec11 with hc6 | hc7
    · have := q_le_of_cycle6 hc6; omega
    · have := q_le_of_cycle7 hc7; omega
  by_cases hc4 : HasCycle G 4
  · have := q_le_of_cycle4 hc4; omega
  · by_cases hc5 : HasCycle G 5
    · have := q_le_of_cycle5 hc5; omega
    · by_cases hc6 : HasCycle G 6
      · have := q_le_of_cycle6 hc6; omega
      · by_cases hc7 : HasCycle G 7
        · have := q_le_of_cycle7 hc7; omega
        · by_cases hc3 : HasCycle G 3
          · exact n7_tri_bound G htw hqc4 hc4 hc5 hc6 hc3
          · exact n7_acyclic_bound G htw (acyclic_of_no_cycles7 hc3 hc4 hc5 hc6 hc7) hqc4

lemma H1_at_7 (G : SimpleGraph (Fin 7)) : q G + q Gᶜ ≤ 7 + 2 := by
  by_cases htw : HasTwin G
  · obtain ⟨u, v, ht⟩ := htw
    exact twin_induction G u v ht (H1_at_6 (delVert G v))
  · have hsum := edgeCount_add_compl G
    have h21 : 7 * (7 - 1) / 2 = 21 := rfl
    rw [h21] at hsum
    by_cases h11 : 11 ≤ edgeCount Gᶜ
    · exact H1_at_7_twinFree_dense_compl G htw h11
    · have h11' : 11 ≤ edgeCount G := by omega
      have htwc : ¬ HasTwin Gᶜ := fun h => htw (hasTwin_compl.mp h)
      have := H1_at_7_twinFree_dense_compl Gᶜ htwc (by rw [compl_compl]; exact h11')
      rw [compl_compl] at this; omega

end GraphTheory

end OMA.P_arxiv_1807_06436_R1_H1

/- ============================================================================
   SECTION 6: Final Target Theorem
   ============================================================================ -/

theorem oma_sol_h1 : OMA.R_arxiv_1807_06436_R1.H1 := by
  intro n G hn hne
  interval_cases n
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_0 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_1 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_2 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_3 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_4 G (fun h => hne (Or.inl h))
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_5 G (fun h => hne (Or.inr (Or.inl h)))
      (fun h => hne (Or.inr (Or.inr (Or.inl h))))
      (fun h => hne (Or.inr (Or.inr (Or.inr h))))
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_6 G
  · exact OMA.P_arxiv_1807_06436_R1_H1.H1_at_7 G

end OMAWrapH1

section OMAWrapH2

-- Credit: @qtyan0721
-- Written with OpenAI Codex assistance.
-- The complement bound follows for every order at least six by the
-- single-cycle induction, vertex extension, and six-vertex certificates.
namespace LOS586
section
section
namespace NG.Local
structure Radii (R : Type) [Zero R] [Add R] [LE R] : Prop where
  refl (a : R) : a ≤ a
  trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c
  assoc (a b c : R) : (a + b) + c = a + (b + c)
  comm (a b : R) : a + b = b + a
  add0 (a : R) : a + 0 = a
  mono {a b : R} (c : R) : a ≤ b → a + c ≤ b + c
  cancel {a b : R} (c : R) : a + c ≤ b + c → a ≤ b
variable {R : Type} [Zero R] [Add R] [LE R]
theorem descent (o : Radii R) (d d' r s : R)
    (opt : r + r + d ≤ s + s + d') (step : d' ≤ r + d)
    (gain : s + s + s ≤ r) : r ≤ 0 := by
  have h : s + s + d' ≤ s + s + (r + d) := by
    rw [o.comm (s+s) d', o.comm (s+s) (r+d)]
    exact o.mono _ step
  have k := o.trans opt h
  rw [o.assoc r r d] at k
  have j := o.cancel (r+d) k
  have v := o.trans gain j
  rw [o.comm (s+s) s] at v
  have u : s ≤ 0 := o.cancel (s+s) (by
    rw [o.comm 0 (s+s), o.add0]
    exact v)
  exact o.trans j (o.trans (o.mono s u) (by rw [o.comm, o.add0]; exact u))
variable {E F : Type} [Add E] [Add F] [Zero F]
theorem solve (o : Radii R) (d e : E → R) (n : F → R)
    (c : E) (radius : R) (f L : E → F)
    (dc : d c = 0)
    (pos : ∀ y, 0 ≤ n y) (sep : ∀ y, n y ≤ 0 → y = 0)
    (move : ∀ x h, d (x+h) ≤ e h + d x)
    (right : ∀ y, ∃ h, y + L h = 0 ∧ e h ≤ n y)
    (strict : ∀ x h, d x ≤ radius → d (x+h) ≤ radius → f x + L h = 0 →
      n (f (x+h)) + n (f (x+h)) + n (f (x+h)) ≤ e h)
    (start : n (f c) + n (f c) ≤ radius)
    (compactMin : ∃ x, d x ≤ radius ∧ ∀ z, d z ≤ radius →
      n (f x) + n (f x) + d x ≤ n (f z) + n (f z) + d z) :
    ∃ x, d x ≤ radius ∧ f x = 0 := by
  have hc : d c ≤ radius := by
    rw [dc]
    have v := o.mono (n (f c)) (pos (f c))
    rw [o.comm 0, o.add0] at v
    exact o.trans (pos _) (o.trans v start)
  obtain ⟨x, hx, hop⟩ := compactMin
  obtain ⟨h, hsolve, hcost⟩ := right (f x)
  have near := hop c hc
  rw [dc, o.add0] at near
  have step := o.trans (move x h) (o.mono (d x) hcost)
  have inBall : d (x+h) ≤ radius := by
    have v := o.mono (n (f x)) (pos (f x))
    rw [o.comm 0, o.add0] at v
    exact o.trans step (o.trans (o.mono (d x) v) (o.trans near start))
  refine ⟨x, hx, sep _ ?_⟩
  exact descent o _ _ _ _ (hop _ inBall) step
    (o.trans (strict x h hx inBall hsolve) hcost)
end NG.Local
end
section
namespace NG.Local
variable {E R : Type} [Zero E] [Add E] [Neg E] [Zero R] [Add R] [LE R]
structure NormLaws (n : E → R) : Prop where
  n0 : n 0 = 0
  pos : ∀ x, 0 ≤ n x
  sep : ∀ x, n x ≤ 0 → x = 0
  neg : ∀ x, n (-x) = n x
  triangle : ∀ x y, n (x+y) ≤ n y + n x
  cancel : ∀ x : E, x + -x = 0
  negInj : ∀ x y : E, -x = -y → x = y
  subZero : ∀ x y : E, x + -y = 0 → x = y
  leftzero : ∀ x : E, 0 + x = x
  reassoc : ∀ x y z : E, ((x+y)+z) + -(x+z) = y
def Third (n : E → R) (F : E → E) (r : R) :=
  ∀ x h, n x ≤ r → n (x+h) ≤ r →
    let z := n (F (x+h) + -(F x + h))
    z + z + z ≤ n h
def Extreme (n : E → R) (F : E → E) (r : R) :=
  ∀ t : E, ∃ x, n x ≤ r ∧ ∀ z, n z ≤ r →
    n (F x + -t) + n (F x + -t) + n x ≤
    n (F z + -t) + n (F z + -t) + n z
theorem inverseOnBall (o : Radii R) (n : E → R) (p : NormLaws n)
    (F : E → E) (f0 : F 0 = 0) (r : R) (strict : Third n F r)
    (minimum : Extreme n F r) (t : E) (small : n t + n t ≤ r) :
    ∃ x, n x ≤ r ∧ F x = t := by
  let f := fun x => F x + -t
  have error (x h : E) (hx : n x ≤ r) (hxh : n (x+h) ≤ r)
      (cancel : f x + h = 0) :
      n (f (x+h)) + n (f (x+h)) + n (f (x+h)) ≤ n h := by
    have a := strict x h hx hxh
    have b : F x + h = t := by
      have q := p.reassoc (F x) (-t) h
      change (F x + -t) + h = 0 at cancel
      rw [cancel,p.leftzero] at q
      exact p.negInj _ _ q
    rw [b] at a
    exact a
  obtain ⟨x,hx,z⟩ :=
    solve o n n n 0 r f (fun x => x) p.n0 p.pos p.sep p.triangle
      (fun y => ⟨-y,p.cancel y,by rw [p.neg]; exact o.refl _⟩) error
      (by simpa only [f, f0, p.leftzero, p.neg] using small) (minimum t)
  exact ⟨x,hx,p.subZero _ _ z⟩
end NG.Local
end
section
namespace Augment
class Scalar (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K] : Prop where
  o_ne : (1 : K) ≠ 0
  acm : ∀ a b : K, a + b = b + a
  aas : ∀ a b c : K, (a + b) + c = a + (b + c)
  arz : ∀ a : K, a + 0 = a
  ari : ∀ a : K, a + -a = 0
  mcm : ∀ a b : K, a * b = b * a
  mas : ∀ a b c : K, (a * b) * c = a * (b * c)
  mrz : ∀ a : K, a * 0 = 0
  mro : ∀ a : K, a * 1 = a
  mad : ∀ a b c : K, a * (b+c) = a*b + a*c
  solve : ∀ b a : K, b ≠ 0 → ∃ c : K, c*b = a
  avoid : ∀ l : List K, ∃ c, c ∉ l
  two : ∀ a : K, a + a = 0 → a = 0
open Scalar
variable {K I J V : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem alz (a : K) : 0+a = a := (acm ..).trans (arz _)
theorem ali (a : K) : -a+a = 0 := (acm ..).trans (ari _)
theorem mlz (a : K) : 0*a = 0 := (mcm ..).trans (mrz _)
theorem mlo (a : K) : 1*a = a := (mcm ..).trans (mro _)
theorem mac (a b c : K) : (a+b)*c = a*c+b*c := by
  rw [mcm, mad, mcm c a, mcm c b]
theorem exchange (a b c d : K) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [aas, ← aas b c, acm b c, aas c b, aas a c]
theorem add_cancel (a b c : K) (h : a+b = a+c) : b = c := by
  have e := congrArg (fun x => -a + x) h
  change -a + (a+b) = -a + (a+c) at e
  rw [← aas, ali, alz, ← aas, ali, alz] at e
  exact e
theorem zero_of_sum (a b : K) (h : a+b = 0) : b = -a :=
  add_cancel a b (-a) (h.trans (ari a).symm)
theorem nz : -(0 : K) = 0 := by
  have h := ari (0 : K)
  rw [alz] at h
  exact h
theorem nn (a : K) : -(-a) = a := (zero_of_sum (-a) a (ali a)).symm
theorem nadd (a b : K) : -(a+b) = -a + -b := by
  symm
  apply zero_of_sum
  rw [exchange, ari, ari, arz]
theorem mnr (a b : K) : a * -b = -(a*b) := by
  apply zero_of_sum
  rw [← mad, ari, mrz]
theorem mnl (a b : K) : -a * b = -(a*b) := by
  rw [mcm, mnr, mcm]
theorem mul_swap (a b c : K) : a * (b*c) = b * (a*c) := by
  rw [← mas, mcm a b, mas]
theorem mul_cancel (a b c : K) (hc : c ≠ 0) (h : a*c = b*c) : a = b := by
  obtain ⟨d,hd⟩ := solve c 1 hc
  have e := congrArg (fun x => x*d) h
  change a*c*d = b*c*d at e
  rw [mas, mas, mcm c d, hd, mro, mro] at e
  exact e
theorem adjust (a b t : K) (hb : b ≠ 0) : ∃ c, a+c*b=t := by
  obtain ⟨c,hc⟩ := solve b (-a+t) hb
  exact ⟨c,by rw [hc, ← aas, ari, alz]⟩
def total (l : List I) (f : I → K) : K :=
  match l with
  | [] => 0
  | i :: l => f i + total l f
omit [One K] [Neg K] [Mul K] [Scalar K] in
theorem total_eq (l : List I) {f g : I → K}
    (h : ∀ i, i ∈ l → f i = g i) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, total, h i (by simp), ih (fun j hj => h j (List.Mem.tail _ hj))]
theorem total_zero (l : List I) (f : I → K) (h : ∀ i, i ∈ l → f i = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total, h i (by simp), ih (fun j hj => h j (List.Mem.tail _ hj)), arz]
theorem total_add (l : List I) (f g : I → K) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => exact (arz _).symm
  | cons i l ih => rw [total, total, total, ih, exchange]
theorem total_neg (l : List I) (f : I → K) :
    total l (fun i => - f i) = - total l f := by
  induction l with
  | nil => exact nz.symm
  | cons i l ih => rw [total, total, ih, nadd]
theorem total_mul (l : List I) (c : K) (f : I → K) :
    total l (fun i => c*f i) = c * total l f := by
  induction l with
  | nil => exact (mrz _).symm
  | cons i l ih => rw [total, total, ih, mad]
theorem total_mulr (l : List I) (f : I → K) (c : K) :
    total l (fun i => f i*c) = total l f*c := by
  induction l with
  | nil => exact (mlz _).symm
  | cons i l ih => rw [total, total, ih, mac]
theorem total_swap (l : List I) (m : List J) (f : I → J → K) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => exact (total_zero m _ (fun _ _ => rfl)).symm
  | cons i l ih =>
    change total m (f i) + total l (fun k => total m (f k)) =
      total m (fun j => f i j + total l (fun k => f k j))
    rw [total_add, ih]
omit [One K] [Neg K] [Mul K] [Scalar K] in
theorem total_map (l : List I) (u : I → J) (f : J → K) :
    total (l.map u) f = total l (fun i => f (u i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, total, total, ih]
theorem total_single (l : List I) (nd : l.Nodup) (f : I → K)
    (y : I) (hy : y ∈ l) (h : ∀ i, i ∈ l → i ≠ y → f i = 0) :
    total l f = f y := by
  induction l with
  | nil => simp at hy
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hy with e|e
    · subst i
      rw [total, total_zero l f (by
        intro j hj
        exact h j (List.Mem.tail _ hj) (by intro eq; exact ni (eq ▸ hj))), arz]
    · have ne : i ≠ y := by intro eq; exact ni (eq ▸ e)
      rw [total, h i (by simp) ne, alz, ih nd e (fun j hj => h j (List.Mem.tail _ hj))]
theorem nd_filter (l : List I) (p : I → Bool) (nd : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    by_cases e : p i = true
    · rw [List.filter_cons_of_pos e]
      exact List.nodup_cons.mpr ⟨fun h => hi (List.mem_filter.mp h).1, ih nd⟩
    · rw [List.filter_cons_of_neg e]
      exact ih nd
theorem total_filter (l : List I) (p : I → Bool) (f : I → K) :
    total (l.filter p) f = total l (fun i => if p i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases e : p i = true
    · rw [List.filter_cons_of_pos e, total, total, ih, if_pos e]
    · rw [List.filter_cons_of_neg e, total, ih, if_neg e, alz]
def Linear (op : V → K → V → V) (f : V → K) : Prop :=
  ∀ x c y, f (op x c y) = f x + c*f y
theorem linear_sum {op : V → K → V → V} {f g : V → K}
    (hf : Linear op f) (hg : Linear op g) (t : K) :
    Linear op (fun x => f x + t * g x) := by
  intro x c y
  dsimp only
  rw [hf, hg, mad, mul_swap t c, mad c, exchange]
theorem represent (op : V → K → V → V) (f : I → V → K)
    (hf : ∀ i, Linear op (f i)) (l : List I) (nd : l.Nodup)
    (g : V → K) (hg : Linear op g)
    (vanish : ∀ x, (∀ i, i ∈ l → f i x = 0) → g x = 0) :
    ∃ a : I → K, ∀ x, g x = total l (fun i => a i * f i x) := by
  classical
  induction l generalizing g with
  | nil => exact ⟨fun _ => 0, fun x => vanish x (by simp)⟩
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have recstep : ∃ c : K, ∀ x, (∀ j, j ∈ l → f j x = 0) → g x + c*f i x = 0 := by
      by_cases h : ∃ u, (∀ j, j ∈ l → f j u = 0) ∧ f i u ≠ 0
      · obtain ⟨u,hu,nu⟩ := h
        obtain ⟨c,hc⟩ := adjust (g u) (f i u) 0 nu
        refine ⟨c,?_⟩
        intro x hx
        obtain ⟨d,hd⟩ := adjust (f i x) (f i u) 0 nu
        have eq : ∀ j, j ∈ i::l → f j (op x d u) = 0 := by
          intro j hj
          rw [hf j]
          rcases List.mem_cons.mp hj with h|h
          · subst j; exact hd
          · rw [hx j h, hu j h, mrz, arz]
        have g0 := vanish _ eq
        have ha := linear_sum hg (hf i) c x d u
        change g (op x d u) + c*f i (op x d u) =
          g x + c*f i x + d*(g u + c*f i u) at ha
        rw [g0, eq i (by simp), mrz, arz, hc, mrz, arz] at ha
        exact ha.symm
      · refine ⟨0,?_⟩
        intro x hx
        have h0 : f i x = 0 := Classical.byContradiction (fun he => h ⟨x,hx,he⟩)
        rw [mlz, arz]
        apply vanish
        intro j hj
        rcases List.mem_cons.mp hj with e|e
        · subst j; exact h0
        · exact hx j e
    obtain ⟨c,hc⟩ := recstep
    obtain ⟨a,ha⟩ := ih nd _ (linear_sum hg (hf i) c) hc
    let b := fun j => if j = i then -c else a j
    refine ⟨b,?_⟩
    intro x
    have htail : total l (fun j => b j * f j x) = total l (fun j => a j * f j x) := by
      apply total_eq
      intro j hj
      have ne : j ≠ i := by intro he; exact ni (he ▸ hj)
      unfold b
      rw [if_neg ne]
    rw [total, htail, ← ha x]
    have head : b i = -c := if_pos rfl
    rw [head, mnl, acm (g x), ← aas, ali, alz]
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
abbrev Mat (I K : Type) := I → I → K
def GraphSym (X : Mat I K) := ∀ i j, X i j = X j i
def Skew (X : Mat I K) := ∀ i j, X i j = -(X j i)
def Pat (G : I → I → Prop) (X : Mat I K) :=
  (∀ i, X i i = 0) ∧ (∀ i j, G i j → X i j = 0)
def mm (l : List I) (X Y : Mat I K) : Mat I K :=
  fun i j => total l (fun k => X i k * Y k j)
def mv (l : List I) (X : Mat I K) (i : I) (x : I → K) :=
  total l (fun j => X i j * x j)
def mpow [DecidableEq I] (l : List I) (X : Mat I K) : Nat → Mat I K
  | 0 => fun i j => if i = j then 1 else 0
  | k+1 => mm l X (mpow l X k)
def spow (r : K) : Nat → K
  | 0 => 1
  | k+1 => r * spow r k
def trm (l : List I) (X Y : Mat I K) : K := total l (fun i => mm l X Y i i)
def Comm (l : List I) (X Y : Mat I K) : Prop :=
  ∀ i j, mm l X Y i j = mm l Y X i j
def TraceTest [DecidableEq I] (l : List I) (X Y : Mat I K) : Prop :=
  ∀ k, k < l.length → trm l Y (mpow l X k) = 0
def RelativeSMP [DecidableEq I] (l : List I) (G : I → I → Prop) (X : Mat I K) : Prop :=
  ∀ Y : Mat I K, GraphSym Y → Pat G Y → Comm l X Y → TraceTest l X Y → ∀ i j, Y i j = 0
def Eigen (l : List I) (A : Mat I K) (r : K) (z : I → K) : Prop :=
  ∀ i, mv l A i z = r*z i
def Visible (l : List I) (A : Mat I K) (r : K) (T : I → Prop) : Prop :=
  ∀ z, Eigen l A r z → (∃ i, z i ≠ 0) →
    ∃ i j, T i ∧ T j ∧ i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0
def lift (l : List I) : List (Option I) := none :: l.map some
def extended (G : I → I → Prop) (T : I → Prop) : Option I → Option I → Prop
  | none, none => False
  | some i, none => T i
  | none, some j => T j
  | some i, some j => G i j
def D (A : Mat I K) (r : K) : Mat (Option I) K
  | none, none => r
  | some _, none => 0
  | none, some _ => 0
  | some i, some j => A i j
def old (Y : Mat (Option I) K) : Mat I K := fun i j => Y (some i) (some j)
def column (Y : Mat (Option I) K) : I → K := fun i => Y (some i) none
omit [One K] [Neg K] [Mul K] [Scalar K] in
theorem split_total (l : List I) (f : Option I → K) :
    total (lift l) f = f none + total l (fun i => f (some i)) := by
  rw [lift, total, total_map]
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] in
theorem sym_D (A : Mat I K) (ha : GraphSym A) (r : K) : GraphSym (D A r) := by
  intro i j
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  · exact ha _ _
theorem old_left (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) (i j : I) :
    mm (lift l) (D A r) Y (some i) (some j) = mm l A (old Y) i j := by
  unfold mm
  rw [split_total]
  change 0*Y none (some j) + _ = _
  rw [mlz, alz]
  rfl
theorem old_right (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) (i j : I) :
    mm (lift l) Y (D A r) (some i) (some j) = mm l (old Y) A i j := by
  unfold mm
  rw [split_total]
  change Y (some i) none * 0 + _ = _
  rw [mrz, alz]
  rfl
theorem col_left (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) (i : I) :
    mm (lift l) (D A r) Y (some i) none = mv l A i (column Y) := by
  unfold mm
  rw [split_total]
  change 0 * Y none none + _ = _
  rw [mlz, alz]
  rfl
theorem col_right (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) (i : I) :
    mm (lift l) Y (D A r) (some i) none = r * column Y i := by
  unfold mm
  rw [split_total]
  change Y (some i) none * r + total l (fun k => Y (some i) (some k) * 0) = _
  rw [total_zero l _ (fun _ _ => mrz _), arz, mcm]
  rfl
theorem diagonal_right (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K) :
    mm (lift l) Y (D A r) none none = Y none none * r := by
  unfold mm
  rw [split_total]
  change Y none none * r + total l (fun k => Y none (some k) * 0) = _
  rw [total_zero l _ (fun _ _ => mrz _), arz]
theorem mm_D (l : List I) (A B : Mat I K) (r s : K) :
    mm (lift l) (D A r) (D B s) = D (mm l A B) (r*s) := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => exact diagonal_right l B s (D A r)
    | some j =>
      unfold mm
      rw [split_total]
      change r * 0 + total l (fun k => 0 * B k j) = 0
      rw [mrz, total_zero l _ (fun _ _ => mlz _), arz]
  | some i =>
    cases j with
    | none =>
      rw [col_right]
      exact mrz _
    | some j => exact old_left l A r (D B s) i j
variable [DecidableEq I]
theorem pow_D (l : List I) (A : Mat I K) (r : K) (k : Nat) :
    mpow (lift l) (D A r) k = D (mpow l A k) (spow r k) := by
  induction k with
  | zero =>
    funext i j
    cases i <;> cases j <;> simp [mpow,D,spow]
  | succ k ih => rw [mpow, ih, mm_D, mpow, spow]
theorem trace_old (l : List I) (A : Mat I K) (r : K) (Y : Mat (Option I) K)
    (hy : Y none none = 0) (k : Nat) :
    trm (lift l) Y (mpow (lift l) (D A r) k) = trm l (old Y) (mpow l A k) := by
  rw [pow_D]
  unfold trm
  rw [split_total, diagonal_right, hy, mlz, alz]
  exact total_eq l (fun i _ => old_right l _ _ Y i i)
omit [DecidableEq I] [One K] [Neg K] [Scalar K] in
theorem kernel_visible (l : List I) (A : Mat I K) (r : K) (T : I → Prop)
    (hv : Visible l A r T) (z : I → K) (hz : Eigen l A r z)
    (ht : ∀ i, T i → z i = 0) (i : I) : z i = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,_,tu,_,_,nu,_⟩ := hv z hz ⟨i,h⟩
  exact nu (ht u tu)
theorem block_witness (l : List I) (G : I → I → Prop) (A : Mat I K)
    (r : K) (T : I → Prop) (ha : RelativeSMP l G A) (hv : Visible l A r T) :
    RelativeSMP (lift l) (extended G T) (D A r) := by
  intro Y sy py cy ty
  have sx : GraphSym (old Y) := fun i j => sy (some i) (some j)
  have px : Pat G (old Y) :=
    ⟨fun i => py.1 (some i), fun i j e => py.2 (some i) (some j) e⟩
  have cx : Comm l A (old Y) := by
    intro i j
    have h := cy (some i) (some j)
    rw [old_left, old_right] at h
    exact h
  have tx : TraceTest l A (old Y) := by
    intro k hk
    have hk' : k < (lift l).length := by simp [lift]; omega
    exact (trace_old l A r Y (py.1 none) k).symm.trans (ty k hk')
  have ex : Eigen l A r (column Y) := by
    intro i
    have h := cy (some i) none
    rw [col_left, col_right] at h
    exact h
  have cz := kernel_visible l A r T hv (column Y) ex (fun i hi => py.2 (some i) none hi)
  have ox := ha (old Y) sx px cx tx
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact py.1 none
    | some j => exact (sy none (some j)).trans (cz j)
  | some i =>
    cases j with
    | none => exact cz i
    | some j => exact ox i j
end Augment
end
section
namespace NG.Release
open Augment NG.Local
variable {I J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I] [DecidableEq J]
def off (G : J → J → Prop) (X : Mat J K) :=
  ∀ i j, i ≠ j → ¬ G i j → X i j = 0
def exactGraph (G : J → J → Prop) (X : Mat J K) :=
  GraphSym X ∧ ∀ i j, i ≠ j → (X i j ≠ 0 ↔ G i j)
def cut (T : I → Prop) (y : I) : I → Prop := fun i => T i ∧ i ≠ y
def safe (l : List I) (G : I → I → Prop) (T : I → Prop)
    (X : Mat (Option I) K) :=
  RelativeSMP (lift l) (extended G T) X ∧
  ∀ y, T y → RelativeSMP (lift l) (extended G (cut T y)) X
theorem block_cut (l : List I) (G : I → I → Prop) (A : Mat I K)
    (r : K) (T : I → Prop) (ha : RelativeSMP l G A)
    (hv : Visible l A r T) (y : I) :
    RelativeSMP (lift l) (extended G (cut T y)) (D A r) := by
  intro Y sy py cy ty
  have sx : GraphSym (old Y) := fun i j => sy (some i) (some j)
  have px : Pat G (old Y) :=
    ⟨fun i => py.1 (some i), fun i j e => py.2 (some i) (some j) e⟩
  have cx : Comm l A (old Y) := by
    intro i j
    have h := cy (some i) (some j)
    rw [old_left, old_right] at h
    exact h
  have tx : TraceTest l A (old Y) := by
    intro k hk
    have hk' : k < (lift l).length := by simp [lift]; omega
    exact (trace_old l A r Y (py.1 none) k).symm.trans (ty k hk')
  have ex : Eigen l A r (column Y) := by
    intro i
    have h := cy (some i) none
    rw [col_left, col_right] at h
    exact h
  have cz : ∀ i, column Y i = 0 := by
    intro i
    apply Classical.byContradiction
    intro h
    obtain ⟨u, v, tu, tv, ne, nu, nv⟩ := hv _ ex ⟨i, h⟩
    by_cases hu : u = y
    · exact nv (py.2 (some v) none (show cut T y v from ⟨tv,fun h => ne (hu.trans h.symm)⟩))
    · exact nu (py.2 (some u) none (show cut T y u from ⟨tu,hu⟩))
  have ox := ha (old Y) sx px cx tx
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact py.1 none
    | some j => exact (sy none (some j)).trans (cz j)
  | some i =>
    cases j with
    | none => exact cz i
    | some j => exact ox i j
theorem startSafe (l : List I) (G : I → I → Prop) (A : Mat I K)
    (r : K) (T : I → Prop) (ha : RelativeSMP l G A) (hv : Visible l A r T) :
    safe l G T (D A r) :=
  ⟨block_witness l G A r T ha hv, fun y _ => block_cut l G A r T ha hv y⟩
def carries (G : I → I → Prop) (T : I → Prop) (X : Mat (Option I) K) :=
  GraphSym X ∧ off (extended G T) X ∧ ∀ i j, i ≠ j → G i j → X (some i) (some j) ≠ 0
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] [DecidableEq I] in
theorem startGraph (G : I → I → Prop) (A : Mat I K)
    (r : K) (T : I → Prop) (ha : exactGraph G A) :
    carries G T (D A r) := by
  refine ⟨?_, ?_, fun i j h a => (ha.2 i j h).mpr a⟩
  · intro i j
    cases i <;> cases j <;> first | rfl | exact ha.1 _ _
  · intro i j ne ng
    cases i with
    | none =>
      cases j
      · exact False.elim (ne rfl)
      · rfl
    | some i =>
      cases j with
      | none => rfl
      | some j =>
        apply Classical.byContradiction
        intro h
        exact ng ((ha.2 i j (fun e => ne (congrArg some e))).mp h)
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] [DecidableEq I] in
theorem off_cut (G : I → I → Prop) (T : I → Prop) (y : I)
    (X : Mat (Option I) K) (h : carries G T X) (zero : X (some y) none = 0) :
    off (extended G (cut T y)) X := by
  intro i j ne hmissing
  by_cases hq : extended G T i j
  · cases i with
    | none =>
      cases j with
      | none => exact False.elim (ne rfl)
      | some j =>
        have hj : j = y := Classical.byContradiction fun no =>
          hmissing (show cut T y j from ⟨hq, no⟩)
        rw [h.1, hj, zero]
    | some i =>
      cases j with
      | none =>
        have hi : i = y := Classical.byContradiction fun no =>
          hmissing (show cut T y i from ⟨hq, no⟩)
        rw [hi, zero]
      | some j => exact False.elim (hmissing hq)
  · exact h.2.1 i j ne hq
def keep (l : List I) (G : I → I → Prop) (T : I → Prop)
    (X B : Mat (Option I) K) :=
  safe l G T B ∧ ∀ i j, X i j ≠ 0 → B i j ≠ 0
def LocalStep (l : List I) (G : I → I → Prop) (T : I → Prop)
    (d : Mat (Option I) K → Nat) :=
  ∀ X y, T y → carries G T X → safe l G T X →
    off (extended G (cut T y)) X →
    RelativeSMP (lift l) (extended G (cut T y)) X →
    ∃ B, keep l G T X B ∧ GraphSym B ∧ off (extended G T) B ∧
      B (some y) none ≠ 0 ∧ d B ≤ d X
theorem fill (l : List I) (G : I → I → Prop) (T : I → Prop)
    (d : Mat (Option I) K → Nat) (hs : LocalStep l G T d)
    (X : Mat (Option I) K) (hc : carries G T X) (hx : safe l G T X)
    (s : List I) :
    ∃ B, carries G T B ∧ safe l G T B ∧ d B ≤ d X ∧
      ∀ i, i ∈ s → T i → B (some i) none ≠ 0 := by
  induction s with
  | nil => exact ⟨X, hc, hx, Nat.le_refl _, fun i hi => False.elim (by simp at hi)⟩
  | cons y s ih =>
    obtain ⟨M, hm, hms, hle, prev⟩ := ih
    by_cases h : T y ∧ M (some y) none = 0
    · obtain ⟨B, ⟨hb, kn⟩, sym, nf, onY, le⟩ :=
        hs M y h.1 hm hms (off_cut G T y M hm h.2) (hms.2 y h.1)
      refine ⟨B, ⟨sym, nf, fun i j a b => kn _ _ (hm.2.2 i j a b)⟩, hb,
        Nat.le_trans le hle, ?_⟩
      intro i hi ti
      rcases List.mem_cons.mp hi with he|he
      · subst i; exact onY
      · exact kn _ _ (prev i he ti)
    · refine ⟨M, hm, hms, hle, ?_⟩
      intro i hi ti
      rcases List.mem_cons.mp hi with he|he
      · subst i; exact fun z => h ⟨ti,z⟩
      · exact prev i he ti
theorem augment (l : List I) (covers : ∀ i, i ∈ l) (G : I → I → Prop)
    (T : I → Prop) (d : Mat (Option I) K → Nat) (hs : LocalStep l G T d)
    (A : Mat I K) (r : K) (ha : exactGraph G A) (hsmp : RelativeSMP l G A)
    (hv : Visible l A r T) :
    ∃ B, exactGraph (extended G T) B ∧ RelativeSMP (lift l) (extended G T) B ∧
      d B ≤ d (D A r) := by
  obtain ⟨B, hc, safeB, le, onT⟩ :=
    fill l G T d hs _ (startGraph G A r T ha) (startSafe l G A r T hsmp hv) l
  refine ⟨B, ⟨hc.1, ?_⟩, safeB.1, le⟩
  intro i j ne
  constructor
  · intro nz
    exact Classical.byContradiction fun h => nz (hc.2.1 i j ne h)
  · intro adj
    cases i with
    | none =>
      cases j with
      | none => exact False.elim adj
      | some j => rw [hc.1]; exact onT j (covers j) adj
    | some i =>
      cases j with
      | none => exact onT i (covers i) adj
      | some j =>
        exact hc.2.2 i j (fun e => ne (congrArg some e)) adj
end NG.Release
end
section
namespace SMPProjection
variable {K V : Type} [Zero K] [Zero V] [Mul K] [Div K] [Sub K] [Sub V]
structure Space (K V : Type) [Zero K] [Zero V] [Mul K] [Div K] [Sub K] [Sub V] where
  dot : V → V → K
  sm : K → V → V
  symm : ∀ x y : V, dot x y = dot y x
  zero : ∀ x : V, dot x 0 = 0
  definite : ∀ x : V, x ≠ 0 → dot x x ≠ 0
  axpy : ∀ (u x y : V) (c : K), dot u (x - sm c y) = dot u x - c * dot u y
  scale : ∀ (u v : V) (c : K), dot (sm c u) v = c * dot u v
  subSelf : ∀ a : K, a - a = 0
  subZero : ∀ a : K, a - 0 = a
  mulZero : ∀ a : K, a * 0 = 0
  zeroMul : ∀ a : K, 0 * a = 0
  divMul : ∀ a b : K, b ≠ 0 → a / b * b = a
  zeroDiv : ∀ a : K, 0 / a = 0
  cancelRight : ∀ a b c : K, c ≠ 0 → a * c = b * c → a = b
variable (S : Space K V)
def Sep (e : Nat → V) (m : Nat) (x : V) : Prop :=
  (∀ j, j < m → S.dot (e j) x = 0) → x = 0
def Dual (x u : Nat → V) (q : Nat) : Prop :=
  (∀ i, i < q → S.dot (u i) (x i) ≠ 0) ∧
  (∀ i, i < q → ∀ j, j < q → i ≠ j → S.dot (u i) (x j) = 0)
def skip (p i : Nat) : Nat := if i < p then i else i+1
theorem skip_ne (p i : Nat) : skip p i ≠ p := by
  unfold skip
  split <;> omega
theorem skip_le (p i : Nat) : skip p i ≤ i+1 := by
  unfold skip
  split <;> omega
theorem skip_inj (p i j : Nat) (h : i ≠ j) : skip p i ≠ skip p j := by
  unfold skip
  split <;> split <;> omega
theorem dimension (e : Nat → V) (m : Nat) (basis : ∀ x, Sep S e m x)
    (d q : Nat) (x u : Nat → V)
    (hx : Dual S x u q)
    (hz : ∀ i, i < q → ∀ j, d ≤ j → j < m → S.dot (e j) (x i) = 0) :
    q ≤ d := by
  induction d generalizing q x u with
  | zero =>
    by_cases h : 0 < q
    · have h0 : x 0 = 0 := basis _ (fun j hj => hz 0 h j (Nat.zero_le j) hj)
      have hn := hx.1 0 h
      rw [h0, S.zero] at hn
      exact False.elim (hn rfl)
    · omega
  | succ d ih =>
    by_cases h : ∃ p, p < q ∧ S.dot (e d) (x p) ≠ 0
    · obtain ⟨p,hp,hpiv⟩ := h
      let f (i : Nat) := skip p i
      have hf (i : Nat) (hi : i < q-1) : f i < q := by
        have a := skip_le p i
        unfold f
        omega
      let c (i : Nat) := S.dot (e d) (x (f i)) / S.dot (e d) (x p)
      let y (i : Nat) := x (f i) - S.sm (c i) (x p)
      let w (i : Nat) := u (f i)
      have he (i j : Nat) (hi : i < q-1) :
          S.dot (w i) (y j) = S.dot (u (f i)) (x (f j)) := by
        have hp0 : S.dot (u (f i)) (x p) = 0 :=
          hx.2 _ (hf i hi) _ hp (skip_ne p i)
        unfold w y
        rw [S.axpy, hp0, S.mulZero, S.subZero]
      have hd : Dual S y w (q-1) := by
        constructor
        · intro i hi
          rw [he i i hi]
          exact hx.1 _ (hf i hi)
        · intro i hi j hj hij
          rw [he i j hi]
          exact hx.2 _ (hf i hi) _ (hf j hj) (skip_inj p i j hij)
      have hz' : ∀ i, i < q-1 → ∀ j, d ≤ j → j < m → S.dot (e j) (y i) = 0 := by
        intro i hi j hj hjm
        unfold y
        rw [S.axpy]
        by_cases hje : j = d
        · subst j
          unfold c
          rw [S.divMul _ _ hpiv, S.subSelf]
        · rw [hz _ (hf i hi) _ (by omega) hjm, hz _ hp _ (by omega) hjm,
            S.mulZero, S.subSelf]
      have hle := ih (q-1) y w hd hz'
      omega
    · have hz' : ∀ i, i < q → ∀ j, d ≤ j → j < m → S.dot (e j) (x i) = 0 := by
        intro i hi j hj hjm
        by_cases hje : j = d
        · subst j
          exact Classical.byContradiction (fun he => h ⟨i,hi,he⟩)
        · exact hz _ hi _ (by omega) hjm
      have hle := ih q x u hx hz'
      omega
def strip (v : Nat → V) (y : V) : Nat → V
  | 0 => y
  | k+1 => strip v y k - S.sm (S.dot (v k) y / S.dot (v k) (v k)) (v k)
theorem pairing (v : Nat → V) (z y : V) (k : Nat)
    (h : ∀ i, i < k → S.dot z (v i) = 0 ∨ S.dot (v i) y = 0) :
    S.dot z (strip S v y k) = S.dot z y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [strip, S.axpy, ih (fun i hi => h i (by omega))]
    rcases h k (by omega) with h0|h0
    · rw [h0, S.mulZero, S.subZero]
    · rw [h0, S.zeroDiv, S.zeroMul, S.subZero]
theorem perpendicular (v : Nat → V) (q : Nat) (ho : Dual S v v q)
    (y : V) (k : Nat) (hk : k ≤ q) (i : Nat) (hi : i < k) :
    S.dot (v i) (strip S v y k) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [strip, S.axpy]
    by_cases he : i = k
    · subst i
      have h : S.dot (v k) (strip S v y k) = S.dot (v k) y :=
        pairing S v (v k) y k (fun j hj => Or.inl (ho.2 k (by omega) j (by omega) (by omega)))
      rw [h, S.divMul _ _ (ho.1 k (by omega)), S.subSelf]
    · rw [ho.2 i (by omega) k (by omega) he, S.mulZero, S.subZero]
      exact ih (by omega) (by omega)
def Sparse (e : Nat → V) (T : Nat → Prop) (x : V) : Prop :=
  ∀ a b, T a → T b → a ≠ b → S.dot (e a) x = 0 ∨ S.dot (e b) x = 0
def Nonisolated (A : V → V) (e : Nat → V) (T : Nat → Prop) (y : Nat) : Prop :=
  T y ∧ ∃ z, T z ∧ z ≠ y ∧ S.dot (A (e z)) (e y) ≠ 0
theorem projection_bound (e : Nat → V) (m : Nat) (basis : ∀ x, Sep S e m x)
    (T : Nat → Prop) (orth : ∀ a b, T a → T b → a ≠ b → S.dot (e a) (e b) = 0)
    (A : V → V) (symA : ∀ x y, S.dot (A x) y = S.dot x (A y))
    (q : Nat) (ev : Nat → K) (distinct : ∀ i, i < q → ∀ j, j < q → i ≠ j → ev i ≠ ev j)
    (v : Nat → V) (nz : ∀ i, i < q → v i ≠ 0)
    (eig : ∀ i, i < q → A (v i) = S.sm (ev i) (v i))
    (sparse : ∀ i, i < q → Sparse S e T (v i))
    (r : Nat) (ys : Nat → Nat) (hy : ∀ j, j < r → Nonisolated S A e T (ys j))
    (inj : ∀ i, i < r → ∀ j, j < r → i ≠ j → ys i ≠ ys j) :
    q+r ≤ m := by
  have ho : Dual S v v q := by
    constructor
    · exact fun i hi => S.definite _ (nz i hi)
    · intro i hi j hj hne
      have h := symA (v i) (v j)
      rw [eig i hi, eig j hj, S.scale, S.symm (v i) (S.sm _ _), S.scale,
          S.symm (v j) (v i)] at h
      exact Classical.byContradiction (fun h0 => distinct _ hi _ hj hne
        (S.cancelRight _ _ _ h0 h))
  let w (j : Nat) := strip S v (e (ys j)) q
  have hvw : ∀ i, i < q → ∀ j, S.dot (v i) (w j) = 0 :=
    fun i hi j => perpendicular S v q ho (e (ys j)) q (Nat.le_refl _) _ hi
  have hwn (j : Nat) (hj : j < r) : w j ≠ 0 := by
    obtain ⟨hjT,z,hzT,hne,hedge⟩ := hy j hj
    have hp : S.dot (A (e z)) (w j) = S.dot (A (e z)) (e (ys j)) := by
      apply pairing
      intro i hi
      rcases sparse i hi z (ys j) hzT hjT hne with h|h
      · left
        rw [symA, eig i hi, S.symm, S.scale, S.symm, h, S.mulZero]
      · right
        rw [S.symm, h]
    intro h0
    rw [h0, S.zero] at hp
    exact hedge hp.symm
  have hww (i : Nat) (hi : i < r) (j : Nat) (hj : j < r) (hne : i ≠ j) :
      S.dot (w i) (w j) = 0 := by
    have h1 : S.dot (w i) (w j) = S.dot (w i) (e (ys j)) := by
      apply pairing
      intro k hk
      exact Or.inl ((S.symm _ _).trans (hvw k hk i))
    rw [h1, S.symm]
    have h2 : S.dot (e (ys j)) (w i) = S.dot (e (ys j)) (e (ys i)) := by
      apply pairing
      intro k hk
      rcases sparse k hk (ys j) (ys i) (hy j hj).1 (hy i hi).1
          (Ne.symm (inj _ hi _ hj hne)) with h|h
      · exact Or.inl h
      · exact Or.inr ((S.symm _ _).trans h)
    exact h2.trans (orth _ _ (hy j hj).1 (hy i hi).1 (Ne.symm (inj _ hi _ hj hne)))
  let f (i : Nat) := if i < q then v i else w (i-q)
  have hf : Dual S f f (q+r) := by
    constructor
    · intro i hi
      apply S.definite
      unfold f
      split
      · exact nz _ (by omega)
      · exact hwn _ (by omega)
    · intro i hi j hj hne
      unfold f
      split <;> split
      · exact ho.2 _ (by omega) _ (by omega) hne
      · exact hvw _ (by omega) _
      · exact (S.symm _ _).trans (hvw _ (by omega) _)
      · exact hww _ (by omega) _ (by omega) (by omega)
  exact dimension S e m basis m (q+r) f f hf (by intro i hi j hj hj'; omega)
theorem augmentation_candidate (e : Nat → V) (m : Nat) (basis : ∀ x, Sep S e m x)
    (T : Nat → Prop) (orth : ∀ a b, T a → T b → a ≠ b → S.dot (e a) (e b) = 0)
    (A : V → V) (symA : ∀ x y, S.dot (A x) y = S.dot x (A y))
    (q : Nat) (ev : Nat → K) (distinct : ∀ i, i < q → ∀ j, j < q → i ≠ j → ev i ≠ ev j)
    (existsEig : ∀ i, i < q → ∃ x, x ≠ 0 ∧ A x = S.sm (ev i) x)
    (r : Nat) (ys : Nat → Nat) (hy : ∀ j, j < r → Nonisolated S A e T (ys j))
    (inj : ∀ i, i < r → ∀ j, j < r → i ≠ j → ys i ≠ ys j)
    (large : m < q+r) :
    ∃ i, i < q ∧ (∃ x, x ≠ 0 ∧ A x = S.sm (ev i) x) ∧
      ∀ x, x ≠ 0 → A x = S.sm (ev i) x →
        ∃ a b, T a ∧ T b ∧ a ≠ b ∧ S.dot (e a) x ≠ 0 ∧ S.dot (e b) x ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro fail
  have chooseVec (i : Nat) : ∃ x, i < q →
      x ≠ 0 ∧ A x = S.sm (ev i) x ∧ Sparse S e T x := by
    by_cases hi : i < q
    · have h : ∃ x, x ≠ 0 ∧ A x = S.sm (ev i) x ∧ Sparse S e T x := by
        apply Classical.byContradiction
        intro none
        apply fail
        refine ⟨i,hi,existsEig i hi,?_⟩
        intro x hx he
        apply Classical.byContradiction
        intro bad
        apply none
        refine ⟨x,hx,he,?_⟩
        intro a b ha hb hne
        by_cases h : S.dot (e a) x = 0
        · exact Or.inl h
        · exact Or.inr (Classical.byContradiction (fun h' => bad ⟨a,b,ha,hb,hne,h,h'⟩))
      obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  let v (i : Nat) := Classical.choose (chooseVec i)
  have spec (i : Nat) (hi : i < q) :
      v i ≠ 0 ∧ A (v i) = S.sm (ev i) (v i) ∧ Sparse S e T (v i) :=
    Classical.choose_spec (chooseVec i) hi
  have h := projection_bound S e m basis T orth A symA q ev distinct v
    (fun i hi => (spec i hi).1) (fun i hi => (spec i hi).2.1)
    (fun i hi => (spec i hi).2.2) r ys hy inj
  omega
end SMPProjection
end
section
noncomputable section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
private def quotField (a b : K) : K := by
  classical
  exact if hb : b ≠ 0 then Classical.choose (solve b a hb) else 0
private theorem quot_mul (a b : K) (hb : b ≠ 0) : quotField a b * b = a := by
  unfold quotField
  rw [dif_pos hb]
  exact Classical.choose_spec (solve b a hb)
private theorem zero_quot (b : K) : quotField 0 b = 0 := by
  by_cases hb : b ≠ 0
  · apply mul_cancel _ _ b hb
    rw [quot_mul _ _ hb, mlz]
  · unfold quotField
    rw [dif_neg hb]
local instance projDiv : Div K := ⟨quotField⟩
local instance projSub : Sub K := ⟨fun a b => a + -b⟩
local instance projZeroVec : Zero (I → K) := ⟨fun _ => 0⟩
local instance projSubVec : Sub (I → K) := ⟨fun a b i => a i + -(b i)⟩
private def pairingRows (l : List I) (x y : I → K) :=
  total l (fun i => x i * y i)
private def action (l : List I) (A : Mat I K) (x : I → K) : I → K :=
  fun i => mv l A i x
private theorem dotAxpy (l : List I) (u x y : I → K) (c : K) :
    pairingRows l u (fun i => x i + -(c * y i)) =
      pairingRows l u x + -(c * pairingRows l u y) := by
  unfold pairingRows
  rw [← total_mul, ← total_neg, ← total_add]
  apply total_eq
  intro i _
  rw [mad, mnr, mul_swap (u i) c]
private theorem dotScale (l : List I) (u v : I → K) (c : K) :
    pairingRows l (fun i => c * u i) v = c * pairingRows l u v := by
  unfold pairingRows
  rw [← total_mul]
  exact total_eq l (fun _ _ => mas _ _ _)
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] in
private theorem nzCoord {x : I → K} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  apply Classical.byContradiction
  intro bad
  apply hx
  funext i
  exact Classical.byContradiction (fun h => bad ⟨i, h⟩)
private def rowsSpace (l : List I)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i * x i) ≠ 0) :
    SMPProjection.Space K (I → K) where
  dot := pairingRows l
  sm := fun c x i => c * x i
  symm := fun _ _ => total_eq l (fun _ _ => mcm _ _)
  zero := fun _ => total_zero l _ (fun _ _ => mrz _)
  definite := fun x hx => positive x (nzCoord hx)
  axpy := dotAxpy l
  scale := dotScale l
  subSelf := ari
  subZero := fun a => by change a + -(0 : K) = a; rw [nz, arz]
  mulZero := mrz
  zeroMul := mlz
  divMul := quot_mul
  zeroDiv := zero_quot
  cancelRight := mul_cancel
private theorem symAction (l : List I) (A : Mat I K) (sym : GraphSym A) (x y : I → K) :
    pairingRows l (action l A x) y = pairingRows l x (action l A y) := by
  calc
    _ = total l (fun i => total l (fun j => (A i j * x j) * y i)) := by
      exact total_eq l (fun i _ => (total_mulr l (fun j => A i j * x j) (y i)).symm)
    _ = total l (fun j => total l (fun i => (A i j * x j) * y i)) :=
      total_swap l l (fun i j => (A i j * x j) * y i)
    _ = _ := by
      unfold pairingRows action mv
      apply total_eq
      intro j _
      rw [← total_mul]
      apply total_eq
      intro i _
      rw [sym i j, mcm (A j i) (x j), mas]
section Coordinates
variable [DecidableEq I]
private def coord (a : I) : I → K := fun i => if i = a then 1 else 0
private theorem leftCoord (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l)
    (a : I) (x : I → K) : pairingRows l (coord a) x = x a := by
  unfold pairingRows
  rw [total_single l nd _ a (cover a) (by
    intro i _ ne
    unfold coord
    rw [if_neg ne, mlz])]
  unfold coord
  rw [if_pos rfl, mlo]
private theorem rightCoord (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l)
    (a : I) (x : I → K) : pairingRows l x (coord a) = x a := by
  unfold pairingRows
  rw [total_single l nd _ a (cover a) (by
    intro i _ ne
    unfold coord
    rw [if_neg ne, mrz])]
  unfold coord
  rw [if_pos rfl, mro]
private theorem entryCoord (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l)
    (A : Mat I K) (a b : I) :
    pairingRows l (action l A (coord b)) (coord a) = A a b := by
  rw [rightCoord l nd cover]
  exact rightCoord l nd cover b (A a)
end Coordinates
theorem projection_candidate
    (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i * x i) ≠ 0)
    (m : Nat) (ni : Nat → I) (onto : ∀ a, ∃ i, i < m ∧ ni i = a)
    (one : ∀ i, i < m → ∀ j, j < m → ni i = ni j → i = j)
    (A : Mat I K) (sym : GraphSym A) (T : I → Prop)
    (t : Nat) (ys : Nat → I)
    (inj : ∀ i, i < t → ∀ j, j < t → ys i = ys j → i = j)
    (hit : ∀ i, i < t → T (ys i) ∧ ∃ z, T z ∧ z ≠ ys i ∧ A (ys i) z ≠ 0)
    (d : Nat) (ev : Nat → K)
    (dist : ∀ i, i < d → ∀ j, j < d → i ≠ j → ev i ≠ ev j)
    (eigen : ∀ i, i < d → ∃ x, Eigen l A (ev i) x ∧ ∃ a, x a ≠ 0)
    (large : m < t+d) :
    ∃ i, i < d ∧ Visible l A (ev i) T := by
  classical
  let S := rowsSpace l positive
  let e : Nat → I → K := fun i => coord (ni i)
  let U : Nat → Prop := fun i => i < m ∧ T (ni i)
  let B := action l A
  let idx : I → Nat := fun a => Classical.choose (onto a)
  have ix : ∀ a, idx a < m ∧ ni (idx a) = a := fun a => Classical.choose_spec (onto a)
  have eval : ∀ i x, S.dot (e i) x = x (ni i) :=
    fun i x => leftCoord l nd cover (ni i) x
  have basis : ∀ x, SMPProjection.Sep S e m x := by
    intro x vanish
    funext a
    have h := vanish (idx a) (ix a).1
    rw [eval, (ix a).2] at h
    exact h
  have orth : ∀ i j, U i → U j → i ≠ j → S.dot (e i) (e j) = 0 := by
    intro i j hi hj ne
    rw [eval]
    exact if_neg (show ni i ≠ ni j from fun eq => ne (one _ hi.1 _ hj.1 eq))
  have self : ∀ x y, S.dot (B x) y = S.dot x (B y) := symAction l A sym
  have vectors : ∀ i, i < d → ∃ x, x ≠ 0 ∧ B x = S.sm (ev i) x := by
    intro i hi
    obtain ⟨x, h, a, ha⟩ := eigen i hi
    exact ⟨x, fun eq => ha (congrFun eq a), funext h⟩
  let pick := fun j => idx (ys j)
  have selected : ∀ j, j < t → SMPProjection.Nonisolated S B e U (pick j) := by
    intro j hj
    obtain ⟨hy, z, hz, nz', edge⟩ := hit j hj
    have uy : U (idx (ys j)) := ⟨(ix _).1, by rw [(ix _).2]; exact hy⟩
    have uz : U (idx z) := ⟨(ix _).1, by rw [(ix _).2]; exact hz⟩
    refine ⟨uy, idx z, uz, ?_, ?_⟩
    · intro eq
      exact nz' ((ix z).2.symm.trans ((congrArg ni eq).trans (ix (ys j)).2))
    · change pairingRows l (action l A (coord (ni (idx z)))) (coord (ni (idx (ys j)))) ≠ 0
      rw [entryCoord l nd cover, (ix z).2, (ix (ys j)).2]
      exact edge
  have distinct : ∀ i, i < t → ∀ j, j < t → i ≠ j → pick i ≠ pick j := by
    intro i hi j hj ne eq
    apply ne
    apply inj i hi j hj
    exact (ix (ys i)).2.symm.trans ((congrArg ni eq).trans (ix (ys j)).2)
  obtain ⟨i, hi, _, seen⟩ := SMPProjection.augmentation_candidate
    S e m basis U orth B self d ev dist vectors t pick selected distinct (by omega)
  refine ⟨i, hi, ?_⟩
  intro x hx nonzero
  obtain ⟨a, ha⟩ := nonzero
  have nx : x ≠ 0 := fun eq => ha (congrFun eq a)
  obtain ⟨u, v, hu, hv, ne, nu, nv⟩ := seen x nx (funext hx)
  rw [eval] at nu nv
  exact ⟨ni u, ni v, hu.2, hv.2, fun eq => ne (one _ hu.1 _ hv.1 eq), nu, nv⟩
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def Root (l : List I) (A : Mat I K) (r : K) : Prop :=
  ∃ z, Eigen l A r z ∧ ∃ i, z i ≠ 0
def Counts (l : List I) (A : Mat I K) (d : Nat) : Prop :=
  ∃ ev : Nat → K,
    (∀ i, i < d → ∀ j, j < d → i ≠ j → ev i ≠ ev j) ∧
    ∀ r, Root l A r ↔ ∃ i, i < d ∧ ev i = r
private theorem mv_old_D (l : List I) (A : Mat I K) (s : K)
    (z : Option I → K) (i : I) :
    mv (lift l) (D A s) (some i) z = mv l A i (fun j => z (some j)) := by
  unfold mv
  rw [split_total]
  change 0 * z none + _ = _
  rw [mlz, alz]
  rfl
private theorem mv_new_D (l : List I) (A : Mat I K) (s : K)
    (z : Option I → K) :
    mv (lift l) (D A s) none z = s * z none := by
  unfold mv
  rw [split_total]
  change s * z none + total l (fun i => 0 * z (some i)) = _
  rw [total_zero l _ (fun _ _ => mlz _), arz]
theorem old_root_iff (l : List I) (A : Mat I K) (s r : K) :
    Root (lift l) (D A s) r ↔ Root l A r ∨ s = r := by
  constructor
  · rintro ⟨z, hz, i, hi⟩
    cases i with
    | none =>
      have he := hz none
      rw [mv_new_D] at he
      exact Or.inr (mul_cancel _ _ _ hi he)
    | some i =>
      left
      refine ⟨fun j => z (some j), ?_, i, hi⟩
      intro j
      exact (mv_old_D l A s z j).symm.trans (hz (some j))
  · rintro (⟨z, hz, i, hi⟩ | hs)
    · let w : Option I → K
        | none => 0
        | some j => z j
      refine ⟨w, ?_, some i, hi⟩
      intro j
      cases j with
      | none =>
        rw [mv_new_D]
        change s * 0 = r * 0
        rw [mrz, mrz]
      | some j =>
        rw [mv_old_D]
        exact hz j
    · subst r
      let w : Option I → K
        | none => 1
        | some _ => 0
      refine ⟨w, ?_, none, o_ne⟩
      intro j
      cases j with
      | none => exact mv_new_D l A s w
      | some j =>
        rw [mv_old_D]
        change total l (fun i => A j i * 0) = s * 0
        rw [total_zero l _ (fun _ _ => mrz _), mrz]
theorem count_repeat (l : List I) (A : Mat I K) (s : K) (d : Nat)
    (hc : Counts l A d) (h : Root l A s) :
    Counts (lift l) (D A s) d := by
  obtain ⟨ev, hi, he⟩ := hc
  refine ⟨ev, hi, ?_⟩
  intro r
  rw [old_root_iff, ← he r]
  exact ⟨fun e => e.elim id (fun hsr => hsr ▸ h), Or.inl⟩
theorem count_fresh (l : List I) (A : Mat I K) (s : K) (d : Nat)
    (hc : Counts l A d) (h : ¬ Root l A s) :
    Counts (lift l) (D A s) (d+1) := by
  obtain ⟨ev, hi, he⟩ := hc
  let ev' (i : Nat) := if i = d then s else ev i
  have hx (i : Nat) (hdi : i < d) : ev i ≠ s := fun eq =>
    h ((he s).mpr ⟨i, hdi, eq⟩)
  refine ⟨ev', ?_, ?_⟩
  · intro i hdi j hdj hij
    dsimp only [ev']
    split <;> split
    · omega
    · exact (hx _ (by omega)).symm
    · exact hx _ (by omega)
    · exact hi _ (by omega) _ (by omega) hij
  · intro r
    rw [old_root_iff, he r]
    constructor
    · rintro (⟨i, hid, hir⟩ | hsr)
      · refine ⟨i, by omega, ?_⟩
        dsimp only [ev']
        rw [if_neg (show i ≠ d by omega)]
        exact hir
      · exact ⟨d, by omega, by simp only [ev', if_pos rfl]; exact hsr⟩
    · rintro ⟨i, hid, hir⟩
      dsimp only [ev'] at hir
      split at hir
      · exact Or.inr hir
      · exact Or.inl ⟨i, by omega, hir⟩
theorem fresh (l : List I) (A : Mat I K) (d : Nat) (hc : Counts l A d) :
    ∃ s, ¬ Root l A s := by
  obtain ⟨ev, _, he⟩ := hc
  obtain ⟨s, hs⟩ := avoid ((List.range d).map ev)
  refine ⟨s, ?_⟩
  intro h
  obtain ⟨i, hid, hir⟩ := (he s).mp h
  exact hs (List.mem_map.mpr ⟨i, List.mem_range.mpr hid, hir⟩)
omit [One K] [Neg K] [Scalar K] in
theorem visible_fresh (l : List I) (A : Mat I K) (s : K) (T : I → Prop)
    (h : ¬ Root l A s) : Visible l A s T := by
  intro z hz hn
  exact False.elim (h ⟨z, hz, hn⟩)
end Augment
end
section
namespace NG.Release
open Augment
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I]
structure Enumeration (l : List I) (m : Nat) where
  nd : l.Nodup
  full : ∀ a, a ∈ l
  ni : Nat → I
  onto : ∀ a, ∃ i, i < m ∧ ni i = a
  inj : ∀ i, i < m → ∀ j, j < m → ni i = ni j → i = j
def Positive (l : List I) (K : Type) [Zero K] [Add K] [Mul K] :=
  ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i * x i) ≠ 0
def Realizes (l : List I) (G : I → I → Prop) (A : Mat I K) (d : Nat) :=
  exactGraph G A ∧ RelativeSMP l G A ∧ Counts l A d
omit [DecidableEq I] in
theorem count_le (l : List I) (m : Nat) (u : Enumeration l m) (pos : Positive l K)
    (A : Mat I K) (hs : GraphSym A) (d : Nat) (hc : Counts l A d) : d ≤ m := by
  obtain ⟨ev, dis, spec⟩ := hc
  have eig (i) (h : i < d) : Root l A (ev i) := (spec _).mpr ⟨i,h,rfl⟩
  apply Nat.le_of_not_lt
  intro hgt
  obtain ⟨i,hi,hv⟩ :=
    projection_candidate l u.nd u.full pos m u.ni u.onto u.inj A hs
      (fun _ => False) 0 u.ni (fun i hi => False.elim (by omega))
      (fun i hi => False.elim (by omega)) d ev dis eig (by omega)
  obtain ⟨x,hx,y⟩ := eig i hi
  obtain ⟨_,_,f,_⟩ := hv x hx y
  exact f
theorem root_lift (l : List I) (G : I → I → Prop) (T : I → Prop)
    (full : ∀ i, i ∈ l) (dB : Mat (Option I) K → Nat)
    (evalB : ∀ B c, GraphSym B → Counts (lift l) B c → dB B = c)
    (step : LocalStep l G T dB) (A : Mat I K) (d : Nat) (ha : Realizes l G A d)
    (r : K) (hv : Visible l A r T) (e : Nat) (hc : Counts (lift l) (D A r) e) :
    ∃ B, exactGraph (extended G T) B ∧ RelativeSMP (lift l) (extended G T) B ∧ dB B ≤ e := by
  obtain ⟨B,hb,sm,le⟩ := augment l full G T dB step A r ha.1 ha.2.1 hv
  rw [evalB _ e (startGraph G A r T ha.1).1 hc] at le
  exact ⟨B,hb,sm,le⟩
theorem vertexLaw (l : List I) (m : Nat) (u : Enumeration l m) (pos : Positive l K)
    (G : I → I → Prop) (loopless : ∀ i, ¬ G i i) (T : I → Prop)
    (A : Mat I K) (d : Nat) (ha : Realizes l G A d)
    (dB : Mat (Option I) K → Nat)
    (evalB : ∀ B c, GraphSym B → Counts (lift l) B c → dB B = c)
    (step : LocalStep l G T dB)
    (b : Nat) (lower : ∀ B, exactGraph (extended G T) B →
      RelativeSMP (lift l) (extended G T) B → b ≤ dB B) :
    m - d ≤ m + 1 - b ∧
    (m - d = m + 1 - b → ∀ a : Nat, ∀ g : Fin a → Option I,
      (∀ i j, g i = g j → i = j) →
      (∀ i, extended G T none (g i) ∧
        ∃ w, extended G T none w ∧ extended G T (g i) w) → a ≤ m + 1 - b) := by
  have dim := count_le l m u pos A ha.1.1 d ha.2.2
  constructor
  · obtain ⟨r,hr⟩ := fresh l A d ha.2.2
    obtain ⟨B,hb,sm,le⟩ := root_lift l G T u.full dB evalB step A d ha r
      (visible_fresh l A r T hr) (d+1) (count_fresh l A r d ha.2.2 hr)
    have := lower B hb sm
    omega
  intro eq a g hinj hg
  apply Nat.le_of_not_lt
  intro big
  let ys (i : Nat) : I :=
    if hi : i < a then (g ⟨i,hi⟩).getD (u.ni 0) else u.ni 0
  have atY (i : Nat) (hi : i < a) : g ⟨i,hi⟩ = some (ys i) := by
    have h := (hg ⟨i,hi⟩).1
    cases e : g ⟨i,hi⟩ with
    | none => rw [e] at h; exact False.elim h
    | some x => simp [ys,hi,e]
  have inj (i) (hi : i < a) (j) (hj : j < a) (h : ys i = ys j) : i = j :=
    congrArg Fin.val (hinj ⟨i,hi⟩ ⟨j,hj⟩ (by rw [atY i hi, atY j hj, h]))
  have hit (i) (hi : i < a) :
      T (ys i) ∧ ∃ z, T z ∧ z ≠ ys i ∧ A (ys i) z ≠ 0 := by
    have h := hg ⟨i,hi⟩
    rw [atY i hi] at h
    obtain ⟨hy,w,hw,hyw⟩ := h
    cases w with
    | none => exact False.elim hw
    | some z =>
      have hz : ys i ≠ z := by
        intro e
        subst z
        exact loopless (ys i) hyw
      exact ⟨hy,z,hw,Ne.symm hz, (ha.1.2 _ _ hz).mpr hyw⟩
  obtain ⟨ev,dis,spec⟩ := ha.2.2
  have eig (i) (h : i < d) : Root l A (ev i) := (spec _).mpr ⟨i,h,rfl⟩
  obtain ⟨i,hi,hv⟩ := projection_candidate l u.nd u.full pos m u.ni u.onto u.inj
    A ha.1.1 T a ys inj hit d ev dis eig (by omega)
  obtain ⟨B,hb,sm,le⟩ := root_lift l G T u.full dB evalB step A d ha (ev i) hv d
    (count_repeat l A (ev i) d ha.2.2 (eig i hi))
  have := lower B hb sm
  omega
end NG.Release
end
section
namespace Augment
open Scalar
variable {K I V : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def Annihilates (l : List I) (f : I → V → K) (z : I → K) : Prop :=
  ∀ x, total l (fun i => z i * f i x) = 0
def SparseOn (l : List I) (T : I → Prop) (z : I → K) : Prop :=
  ∀ i, i ∈ l → ∀ j, j ∈ l → T i → T j → i ≠ j → z i = 0 ∨ z j = 0
theorem direction (op : V → K → V → V) (f : I → V → K)
    (hf : ∀ i, Linear op (f i)) (l : List I) (nd : l.Nodup)
    (T : I → Prop) (y : I) (hy : y ∈ l) (ty : T y)
    (h : ∀ z : I → K, Annihilates l f z → SparseOn l T z → z y = 0) :
    ∃ x, (∀ i, i ∈ l → ¬ T i → f i x = 0) ∧ f y x ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro bad
  let p := fun i => decide (¬ T i)
  have hp (i : I) : p i = true ↔ ¬ T i := by
    unfold p
    exact decide_eq_true_iff
  have hv (x : V) (hx : ∀ i, i ∈ l.filter p → f i x = 0) : f y x = 0 := by
    apply Classical.byContradiction
    intro h0
    exact bad ⟨x,fun i hi nt => hx i (List.mem_filter.mpr ⟨hi,(hp i).mpr nt⟩),h0⟩
  obtain ⟨a,ha⟩ := represent op f hf (l.filter p) (nd_filter l p nd) (f y) (hf y) hv
  let d : I → K := fun i => if i = y then 1 else 0
  let z : I → K := fun i => d i + -(if p i then a i else 0)
  have zt (i : I) (ti : T i) : z i = d i := by
    have np : ¬p i = true := fun he => (hp i).mp he ti
    unfold z
    rw [if_neg np, nz, arz]
  have hz : Annihilates l f z := by
    intro x
    have hsingle : total l (fun i => d i * f i x) = f y x := by
      rw [total_single l nd _ y hy, show d y = 1 from if_pos rfl, mlo]
      intro i _ ne
      unfold d
      rw [if_neg ne, mlz]
    have hh : total l (fun i => z i * f i x) =
        total l (fun i => d i * f i x + -(if p i then a i * f i x else 0)) := by
      apply total_eq
      intro i _
      unfold z
      rw [mac, mnl]
      by_cases hpi : p i = true
      · rw [if_pos hpi, if_pos hpi]
      · rw [if_neg hpi, if_neg hpi, mlz]
    rw [hh, total_add, hsingle, total_neg, ← total_filter, ← ha x, ari]
  have hs : SparseOn l T z := by
    intro i _ j _ ti tj ne
    by_cases ei : i = y
    · have ej : j ≠ y := by intro ej; exact ne (ei.trans ej.symm)
      exact Or.inr ((zt j tj).trans (if_neg ej))
    · exact Or.inl ((zt i ti).trans (if_neg ei))
  have hy0 := h z hz hs
  rw [zt _ ty, show d y = 1 from if_pos rfl] at hy0
  exact o_ne hy0
theorem avoid_zeros (l : List I) (a b : I → K)
    (good : ∀ i, i ∈ l → a i ≠ 0 ∨ b i ≠ 0) :
    ∃ c, ∀ i, i ∈ l → a i + c*b i ≠ 0 := by
  classical
  have onebad (i : I) : ∃ t : K, b i ≠ 0 → a i + t*b i = 0 := by
    by_cases h : b i = 0
    · exact ⟨0,fun ne => (ne h).elim⟩
    · obtain ⟨c,hc⟩ := adjust (a i) (b i) 0 h
      exact ⟨c,fun _ => hc⟩
  let t := fun i => Classical.choose (onebad i)
  obtain ⟨c,hc⟩ := avoid (l.map t)
  refine ⟨c,?_⟩
  intro i hi h0
  by_cases he : b i = 0
  · rw [he, mrz, arz] at h0
    exact (good i hi).elim (fun h => h h0) (fun h => h he)
  · have ht : a i + t i*b i = 0 := Classical.choose_spec (onebad i) he
    have htc : t i = c := mul_cancel _ _ _ he (add_cancel _ _ _ (ht.trans h0.symm))
    exact hc (List.mem_map.mpr ⟨i,hi,htc⟩)
theorem activate (op : V → K → V → V) (f : I → V → K)
    (hf : ∀ i, Linear op (f i)) (l : List I) (nd : l.Nodup)
    (T : I → Prop) (x0 : V) (h0 : ∀ i, f i x0 = 0)
    (h : ∀ z : I → K, Annihilates l f z → SparseOn l T z →
      ∀ y, y ∈ l → T y → z y = 0) :
    ∃ x, ∀ i, i ∈ l → (f i x ≠ 0 ↔ T i) := by
  classical
  have partials (m : List I) (subset : ∀ i, i ∈ m → i ∈ l ∧ T i) :
      ∃ x, (∀ i, i ∈ l → ¬ T i → f i x = 0) ∧ (∀ i, i ∈ m → f i x ≠ 0) := by
    induction m with
    | nil => exact ⟨x0, fun i _ _ => h0 i, by simp⟩
    | cons y m ih =>
      obtain ⟨hy,ty⟩ := subset y (by simp)
      obtain ⟨x,hx,gx⟩ := ih (fun i hi => subset i (List.Mem.tail _ hi))
      obtain ⟨u,hu,gu⟩ := direction op f hf l nd T y hy ty (fun z hz hs => h z hz hs y hy ty)
      have ok : ∀ i, i ∈ y::m → f i x ≠ 0 ∨ f i u ≠ 0 := by
        intro i hi
        rcases List.mem_cons.mp hi with e|e
        · subst i; exact Or.inr gu
        · exact Or.inl (gx i e)
      obtain ⟨c,hc⟩ := avoid_zeros (y::m) (fun i => f i x) (fun i => f i u) ok
      refine ⟨op x c u,?_,?_⟩
      · intro i hi nt
        rw [hf i, hx i hi nt, hu i hi nt, mrz, arz]
      · intro i hi
        rw [hf i]
        exact hc i hi
  let p := fun i => decide (T i)
  obtain ⟨x,hx,gx⟩ := partials (l.filter p) (by
    intro i hi
    obtain ⟨hm,he⟩ := List.mem_filter.mp hi
    exact ⟨hm,of_decide_eq_true he⟩)
  exact ⟨x,fun i hi => ⟨fun hn =>
    Classical.byContradiction (fun nt => hn (hx i hi nt)),
    fun ti => gx i (List.mem_filter.mpr ⟨hi,decide_eq_true ti⟩)⟩⟩
theorem onto (op : V → K → V → V) (f : I → V → K)
    (hf : ∀ i, Linear op (f i)) (l : List I) (nd : l.Nodup) (x0 : V)
    (rank : ∀ z : I → K, Annihilates l f z → ∀ y, y ∈ l → z y = 0)
    (b : I → K) : ∃ x, ∀ i, i ∈ l → f i x = b i := by
  have partials (m : List I) (subset : ∀ i, i ∈ m → i ∈ l) :
      ∃ x, ∀ i, i ∈ m → f i x = b i := by
    induction m with
    | nil => exact ⟨x0,by simp⟩
    | cons y m ih =>
      have hy := subset y (by simp)
      obtain ⟨x,hx⟩ := ih (fun i hi => subset i (List.Mem.tail _ hi))
      obtain ⟨u,hu,gu⟩ := direction op f hf l nd (fun i => i = y) y hy rfl
        (fun z hz _ => rank z hz y hy)
      obtain ⟨c,hc⟩ := adjust (f y x) (f y u) (b y) gu
      refine ⟨op x c u,?_⟩
      intro i hi
      rw [hf i]
      by_cases e : i = y
      · subst i; exact hc
      · have him := (List.mem_cons.mp hi).resolve_left e
        rw [hx i him, hu i (subset i hi) e, mrz, arz]
  exact partials l (fun _ hi => hi)
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def combine (x : I → K) (c : K) (y : I → K) : I → K := fun i => x i + c*y i
def shifted (l : List I) (A : Mat I K) (r : K) (i : I) (x : I → K) :=
  r*x i + -(mv l A i x)
theorem linear_mv (l : List I) (A : Mat I K) (i : I) : Linear combine (mv l A i) := by
  intro x c y
  have h : mv l A i (combine x c y) =
      total l (fun j => A i j*x j + c*(A i j*y j)) := by
    apply total_eq
    intro j _
    unfold combine
    rw [mad,mul_swap (A i j) c]
  rw [h,total_add,total_mul]
  rfl
theorem linear_shift (l : List I) (A : Mat I K) (r : K) (i : I) :
    Linear combine (shifted l A r i) := by
  intro x c y
  unfold shifted
  rw [linear_mv, nadd, ← mnr c, mad c]
  change r*(x i+c*y i)+_ = _
  rw [mad r, mul_swap r c, exchange]
def unit [DecidableEq I] (y i : I) : K := if i = y then 1 else 0
theorem unit_mv [DecidableEq I] (l : List I) (nd : l.Nodup) (A : Mat I K)
    (i y : I) (hy : y ∈ l) : mv l A i (unit y) = A i y := by
  unfold mv
  rw [total_single l nd _ y hy]
  · unfold unit
    rw [if_pos rfl, mro]
  · intro j _ ne
    unfold unit
    rw [if_neg ne, mrz]
theorem left_eigen (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (r : K) (z : I → K)
    (hz : Annihilates l (shifted l A r) z) : Eigen l A r z := by
  classical
  intro y
  have e := hz (unit y)
  have h1 : total l (fun i => z i * shifted l A r i (unit y)) =
      total l (fun i => z i * (r * unit y i) + -(A y i * z i)) := by
    apply total_eq
    intro i _
    unfold shifted
    rw [unit_mv l nd _ _ _ (full y), ha i y, mad, mnr, mcm (z i) (A y i)]
  have h2 : total l (fun i => z i*(r*unit y i)) = r*z y := by
    rw [total_single l nd _ y (full y)]
    · unfold unit
      rw [if_pos rfl, mro, mcm]
    · intro i _ ne
      unfold unit
      rw [if_neg ne, mrz, mrz]
  rw [h1, total_add, h2, total_neg] at e
  have he := zero_of_sum _ _ e
  have hneg := congrArg Neg.neg he
  rw [nn, nn] at hneg
  exact hneg
theorem full_column (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (r : K) (T : I → Prop) (hv : Visible l A r T) :
    ∃ u : I → K, ∀ i, shifted l A r i u ≠ 0 ↔ T i := by
  have z0 (i : I) : shifted l A r i (fun _ => 0) = 0 := by
    unfold shifted mv
    rw [mrz, total_zero l _ (fun _ _ => mrz _), nz, arz]
  have hr : ∀ z, Annihilates l (shifted l A r) z → SparseOn l T z →
      ∀ y, y ∈ l → T y → z y = 0 := by
    intro z hz hs y _ _
    apply Classical.byContradiction
    intro ny
    have ez := left_eigen l nd full A ha r z hz
    obtain ⟨i,j,ti,tj,ne,ni,nj⟩ := hv z ez ⟨y,ny⟩
    exact (hs i (full i) j (full j) ti tj ne).elim ni nj
  obtain ⟨u,hu⟩ := activate combine (shifted l A r) (linear_shift l A r) l nd
    T (fun _ => 0) z0 hr
  exact ⟨u, fun i => hu i (full i)⟩
def bracket (l : List I) (X Y : Mat I K) : Mat I K :=
  fun i j => mm l X Y i j + -(mm l Y X i j)
theorem flip_mul (l : List I) (X Y : Mat I K) (hx : Skew X) (hy : GraphSym Y) (i j : I) :
    mm l X Y i j = -(mm l Y X j i) := by
  unfold mm
  rw [← total_neg]
  apply total_eq
  intro k _
  rw [hx i k, hy k j, mnl, mcm]
theorem sym_bracket (l : List I) (X Y : Mat I K) (hx : Skew X) (hy : GraphSym Y) :
    GraphSym (bracket l X Y) := by
  intro i j
  unfold bracket
  rw [flip_mul l X Y hx hy i j, flip_mul l X Y hx hy j i, acm]
def arrow (u : I → K) : Mat (Option I) K
  | none, none => 0
  | some i, none => u i
  | none, some i => -u i
  | some _, some _ => 0
theorem skew_arrow (u : I → K) : Skew (arrow u) := by
  intro i j
  cases i <;> cases j <;> simp [arrow,nz,nn]
theorem tangent_old (l : List I) (A : Mat I K) (r : K) (u : I → K) (i j : I) :
    bracket (lift l) (arrow u) (D A r) (some i) (some j) = 0 := by
  unfold bracket
  rw [old_left,old_right]
  change total l (fun k => 0*A k j) + -(total l (fun k => A i k * 0)) = 0
  rw [total_zero l _ (fun _ _ => mlz _), total_zero l _ (fun _ _ => mrz _), nz, arz]
theorem tangent_new (l : List I) (A : Mat I K) (ha : GraphSym A) (r : K) (u : I → K) :
    bracket (lift l) (arrow u) (D A r) none none = 0 := by
  unfold bracket
  have eq := flip_mul (lift l) _ _ (skew_arrow u) (sym_D A ha r) none none
  rw [← eq, diagonal_right]
  change 0 * r + 0 * r = 0
  rw [mlz, arz]
theorem tangent_col (l : List I) (A : Mat I K) (r : K) (u : I → K) (i : I) :
    bracket (lift l) (arrow u) (D A r) (some i) none = shifted l A r i u := by
  unfold bracket
  rw [col_left, col_right]
  rfl
theorem exact_tangent (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (r : K) (T : I → Prop) (hv : Visible l A r T) :
    ∃ X : Mat (Option I) K, Skew X ∧
      let B := bracket (lift l) X (D A r)
      GraphSym B ∧ B none none = 0 ∧ (∀ i j, B (some i) (some j) = 0) ∧
        (∀ i, B (some i) none ≠ 0 ↔ T i) ∧ (∀ i, B none (some i) ≠ 0 ↔ T i) := by
  obtain ⟨u,hu⟩ := full_column l nd full A ha r T hv
  have sb := sym_bracket (lift l) _ _ (skew_arrow u) (sym_D A ha r)
  refine ⟨arrow u,skew_arrow u,sb,tangent_new l A ha r u,tangent_old l A r u,?_,?_⟩
  · intro i
    rw [tangent_col]
    exact hu i
  · intro i
    rw [sb, tangent_col]
    exact hu i
end Augment
end
section
namespace Augment
open Scalar
variable {I J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def addM (A B : Mat I K) : Mat I K := fun i j => A i j + B i j
def negM (A : Mat I K) : Mat I K := fun i j => - A i j
def combo (m : List J) (F : J → Mat I K) (p : J → K) : Mat I K :=
  fun i j => total m (fun e => p e * F e i j)
theorem mm_assoc (l : List I) (A B C : Mat I K) :
    mm l (mm l A B) C = mm l A (mm l B C) := by
  funext i j
  have h : mm l (mm l A B) C i j =
      total l (fun k => total l (fun u => A i u * B u k * C k j)) := by
    apply total_eq
    intro k _
    exact (total_mulr l (fun u => A i u * B u k) (C k j)).symm
  rw [h, total_swap]
  apply total_eq
  intro u _
  unfold mm
  rw [← total_mul]
  apply total_eq
  intro k _
  exact mas _ _ _
theorem trm_cycle (l : List I) (A B C : Mat I K) :
    trm l (mm l A B) C = trm l A (mm l B C) := by
  unfold trm
  rw [mm_assoc]
theorem trm_swap (l : List I) (A B : Mat I K) : trm l A B = trm l B A := by
  unfold trm mm
  rw [total_swap]
  apply total_eq
  intro j _
  apply total_eq
  intro i _
  exact mcm _ _
theorem trm_add (l : List I) (A B C : Mat I K) :
    trm l (addM A B) C = trm l A C + trm l B C := by
  unfold trm
  rw [← total_add]
  apply total_eq
  intro i _
  unfold mm
  rw [← total_add]
  apply total_eq
  intro j _
  exact mac _ _ _
theorem trm_neg (l : List I) (A B : Mat I K) :
    trm l (negM A) B = - trm l A B := by
  unfold trm
  rw [← total_neg]
  apply total_eq
  intro i _
  unfold mm
  rw [← total_neg]
  apply total_eq
  intro j _
  exact mnl _ _
theorem trm_bracket (l : List I) (A B C : Mat I K) :
    trm l (bracket l A B) C = trm l (bracket l C A) B := by
  change trm l (addM (mm l A B) (negM (mm l B A))) C =
    trm l (addM (mm l C A) (negM (mm l A C))) B
  rw [trm_add, trm_add, trm_neg, trm_neg]
  rw [trm_swap l (mm l A B), ← trm_cycle l C, trm_cycle l B, trm_swap l B]
theorem trm_combo (l : List I) (m : List J) (F : J → Mat I K) (p : J → K)
    (A : Mat I K) : trm l (combo m F p) A =
      total m (fun e => p e * trm l (F e) A) := by
  have h1 : trm l (combo m F p) A =
      total l (fun i => total m (fun e => p e * mm l (F e) A i i)) := by
    apply total_eq
    intro i _
    have h2 : mm l (combo m F p) A i i =
        total l (fun j => total m (fun e => p e * (F e i j * A j i))) := by
      apply total_eq
      intro j _
      unfold combo
      rw [← total_mulr]
      apply total_eq
      intro e _
      exact mas _ _ _
    rw [h2, total_swap]
    apply total_eq
    intro e _
    exact total_mul l _ _
  rw [h1,total_swap]
  apply total_eq
  intro e _
  exact total_mul l _ _
theorem flip_sym (l : List I) (A B : Mat I K) (ha : GraphSym A) (hb : GraphSym B) (i j : I) :
    mm l A B i j = mm l B A j i := by
  apply total_eq
  intro k _
  rw [ha i k, hb k j, mcm]
theorem skew_bracket (l : List I) (A B : Mat I K) (ha : GraphSym A) (hb : GraphSym B) :
    Skew (bracket l A B) := by
  intro i j
  unfold bracket
  rw [flip_sym l A B ha hb i j, flip_sym l B A hb ha i j, nadd, nn, acm]
variable [DecidableEq I]
theorem pow_comm (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (k : Nat) : mm l A (mpow l A k) = mm l (mpow l A k) A := by
  induction k with
  | zero =>
    funext i j
    have h1 : mm l A (mpow l A 0) i j = A i j := unit_mv l nd A i j (full j)
    rw [h1]
    symm
    unfold mm
    rw [total_single l nd _ i (full i)]
    · simp [mpow,mlo]
    · intro u _ ne
      simp [mpow,Ne.symm ne,mlz]
  | succ k ih =>
    rw [mpow, mm_assoc l A (mpow l A k), ← ih]
theorem sym_pow (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (k : Nat) : GraphSym (mpow l A k) := by
  induction k with
  | zero =>
    intro i j
    by_cases e : i = j
    · subst i; rfl
    · simp [mpow, e, Ne.symm e]
  | succ k ih =>
    intro i j
    rw [mpow, flip_sym l _ _ ha ih i j, ← pow_comm l nd full A k]
def single (a b : I) : Mat I K :=
  fun i j => if i = a ∧ j = b then 1 else 0
def skewSingle (a b : I) : Mat I K := addM (single a b) (negM (single b a))
def symSingle (p : I × I) : Mat I K := addM (single p.1 p.2) (single p.2 p.1)
omit [Add K] [Neg K] [Mul K] [Scalar K] in
theorem transpose_single (a b i j : I) :
    (single a b i j : K) = single b a j i := by
  simp [single, and_comm]
theorem skew_single (a b : I) : Skew (skewSingle a b : Mat I K) := by
  intro i j
  unfold skewSingle addM negM
  rw [transpose_single a b i j, transpose_single b a i j, nadd, nn, acm]
theorem sym_single (p : I × I) : GraphSym (symSingle p : Mat I K) := by
  intro i j
  unfold symSingle addM
  rw [transpose_single p.1 p.2 i j, transpose_single p.2 p.1 i j, acm]
theorem trm_single (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (a b : I) (A : Mat I K) : trm l (single a b) A = A b a := by
  unfold trm
  rw [total_single l nd _ a (full a)]
  · unfold mm
    rw [total_single l nd _ b (full b)]
    · simp [single,mlo]
    · intro k _ ne
      simp [single,ne,mlz]
  · intro i _ ne
    apply total_zero
    intro j _
    simp [single,ne,mlz]
theorem comm_of_skew (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A Y : Mat I K) (ha : GraphSym A) (hy : GraphSym Y)
    (kill : ∀ X : Mat I K, Skew X → trm l Y (bracket l X A) = 0) :
    Comm l A Y := by
  intro i j
  have h := kill (skewSingle j i) (skew_single j i)
  rw [trm_swap, trm_bracket, trm_bracket, trm_swap] at h
  change trm l (addM (single j i) (negM (single i j))) (bracket l A Y) = 0 at h
  rw [trm_add, trm_neg, trm_single l nd full, trm_single l nd full,
      ← skew_bracket l A Y ha hy i j] at h
  have h0 := two _ h
  unfold bracket at h0
  have hn := zero_of_sum _ _ h0
  have e := congrArg Neg.neg hn
  rw [nn, nn] at e
  exact e.symm
end Augment
end
section
namespace Augment
open Scalar
variable {I J V K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
abbrev Param (I K : Type) [Neg K] := {X : Mat I K // Skew X} × (Nat → K)
def mix (x : Param I K) (c : K) (y : Param I K) : Param I K :=
  (⟨fun i j => x.1.val i j + c*y.1.val i j, by
    intro i j
    dsimp only
    rw [x.1.property i j, y.1.property i j, mnr, nadd]⟩, combine x.2 c y.2)
def zeroSkew : {X : Mat I K // Skew X} := ⟨fun _ _ => 0, fun _ _ => nz.symm⟩
def skewParam (X : Mat I K) (hx : Skew X) : Param I K := (⟨X,hx⟩,fun _ => 0)
def polyParam (k : Nat) : Param I K := (zeroSkew, unit k)
theorem lin_plus {op : V → K → V → V} {f g : V → K}
    (hf : Linear op f) (hg : Linear op g) : Linear op (fun x => f x + g x) := by
  intro x c y
  dsimp only
  rw [hf,hg,mad,exchange]
theorem lin_neg {op : V → K → V → V} {f : V → K}
    (hf : Linear op f) : Linear op (fun x => -f x) := by
  intro x c y
  dsimp only
  rw [hf,nadd,mnr]
theorem lin_mul {op : V → K → V → V} {f : V → K}
    (hf : Linear op f) (a : K) : Linear op (fun x => f x*a) := by
  intro x c y
  dsimp only
  rw [hf,mac,mas]
theorem lin_mul' {op : V → K → V → V} {f : V → K}
    (a : K) (hf : Linear op f) : Linear op (fun x => a*f x) := by
  intro x c y
  dsimp only
  rw [hf,mad,mul_swap a c]
theorem lin_total {op : V → K → V → V} (l : List J) {f : J → V → K}
    (hf : ∀ i, Linear op (f i)) :
    Linear op (fun x => total l (fun i => f i x)) := by
  intro x c y
  dsimp only
  rw [← total_mul, ← total_add]
  apply total_eq
  exact fun i _ => hf i x c y
variable [DecidableEq I]
def derivative (l : List I) (A : Mat I K) (x : Param I K) : Mat I K :=
  addM (bracket l x.1.val A) (combo (List.range l.length) (mpow l A) x.2)
def entry (l : List I) (A : Mat I K) (e : I × I) (x : Param I K) : K :=
  derivative l A x e.1 e.2
theorem entry_linear (l : List I) (A : Mat I K) (e : I × I) :
    Linear mix (entry l A e) := by
  have sk (i j : I) : Linear mix (fun x : Param I K => x.1.val i j) := fun _ _ _ => rfl
  have cf (k : Nat) : Linear mix (fun x : Param I K => x.2 k) := fun _ _ _ => rfl
  exact lin_plus
    (lin_plus
      (lin_total l (f := fun j (x : Param I K) => x.1.val e.1 j * A j e.2)
        (fun j => lin_mul (sk e.1 j) _))
      (lin_neg
        (lin_total l (f := fun j (x : Param I K) => A e.1 j * x.1.val j e.2)
          (fun j => lin_mul' _ (sk j e.2)))))
    (lin_total (List.range l.length) (f := fun k (x : Param I K) => x.2 k * mpow l A k e.1 e.2)
      (fun k => lin_mul (cf k) _))
theorem derivative_sym (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (x : Param I K) : GraphSym (derivative l A x) := by
  intro i j
  unfold derivative addM
  rw [sym_bracket l _ A x.1.property ha i j]
  apply congrArg
  apply total_eq
  intro k _
  rw [sym_pow l nd full A ha k i j]
theorem derivative_skew (l : List I) (A X : Mat I K) (hx : Skew X) :
    derivative l A (skewParam X hx) = bracket l X A := by
  funext i j
  change bracket l X A i j + total (List.range l.length) (fun k => 0*mpow l A k i j) = _
  rw [total_zero _ _ (fun _ _ => mlz _),arz]
theorem derivative_power (l : List I) (A : Mat I K) (k : Nat) (hk : k < l.length) :
    derivative l A (polyParam k) = mpow l A k := by
  funext i j
  change (total l (fun u => 0*A u j) + -(total l (fun u => A i u*0))) +
    total (List.range l.length) (fun h => unit k h * mpow l A h i j) = _
  rw [total_zero l _ (fun _ _ => mlz _), total_zero l _ (fun _ _ => mrz _),
    nz, arz, alz, total_single _ List.nodup_range _ k (List.mem_range.mpr hk)]
  · unfold unit
    rw [if_pos rfl,mlo]
  · intro h _ ne
    unfold unit
    rw [if_neg ne,mlz]
end Augment
end
section
namespace Augment
variable {I J : Type}
structure Oriented (m : List (I × I)) : Prop where
  nd : m.Nodup
  diff : ∀ e, e ∈ m → e.1 ≠ e.2
  noRev : ∀ e, e ∈ m → (e.2,e.1) ∉ m
structure Missing (G : I → I → Prop) (m : List (I × I)) : Prop extends Oriented m where
  omitPair : ∀ e, e ∈ m → ¬G e.1 e.2 ∧ ¬G e.2 e.1
theorem map_nd (l : List I) (f : I → J) (inj : ∀ x y, f x = f y → x = y) (nd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hl⟩
    intro h
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    exact hi (inj _ _ e ▸ hu)
theorem lift_nd (l : List I) (nd : l.Nodup) : (lift l).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨by simp, map_nd l some (fun _ _ e => Option.some.inj e) nd⟩
theorem lift_full (l : List I) (full : ∀ i, i ∈ l) : ∀ i, i ∈ lift l := by
  intro i
  cases i with
  | none => simp [lift]
  | some i => exact List.Mem.tail _ (List.mem_map.mpr ⟨i,full i,rfl⟩)
def upper : List I → List (I × I)
  | [] => []
  | i::l => l.map (fun j => (i,j)) ++ upper l
theorem upper_mem (l : List I) (e : I × I) (h : e ∈ upper l) : e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => simp [upper] at h
  | cons i l ih =>
    rw [upper] at h
    rcases List.mem_append.mp h with hm|ht
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      exact ⟨by simp, List.Mem.tail _ hu⟩
    · obtain ⟨h1,h2⟩ := ih ht
      exact ⟨List.Mem.tail _ h1,List.Mem.tail _ h2⟩
theorem upper_oriented (l : List I) (nd : l.Nodup) : Oriented (upper l) := by
  induction l with
  | nil => exact ⟨by simp [upper],by simp [upper],by simp [upper]⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    have recL := ih hl
    rw [upper]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨map_nd l _ (fun _ _ e => congrArg Prod.snd e) hl, recL.nd, ?_⟩
      intro a ha b hb eq
      subst b
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      exact hi (upper_mem l _ hb).1
    · intro a ha
      rcases List.mem_append.mp ha with hm|ht
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
        change i ≠ u
        intro he
        exact hi (he ▸ hu)
      · exact recL.diff _ ht
    · intro a ha he
      rcases List.mem_append.mp ha with hm|ht
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
        rcases List.mem_append.mp he with hm|ht
        · obtain ⟨v,_,ev⟩ := List.mem_map.mp hm
          have eu : i = u := congrArg Prod.fst ev
          exact hi (eu ▸ hu)
        · exact hi (upper_mem l _ ht).2
      · rcases List.mem_append.mp he with hm|hr
        · obtain ⟨v,_,ev⟩ := List.mem_map.mp hm
          have eu : i = a.2 := congrArg Prod.fst ev
          exact hi (eu ▸ (upper_mem l _ ht).2)
        · exact recL.noRev a ht hr
theorem upper_cover (l : List I) (i j : I) (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j) :
    (i,j) ∈ upper l ∨ (j,i) ∈ upper l := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [upper]
    rcases List.mem_cons.mp hi with ea|ei
    · subst a
      have h := (List.mem_cons.mp hj).resolve_left (Ne.symm ne)
      exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,h,rfl⟩)))
    rcases List.mem_cons.mp hj with ea|ej
    · subst a
      exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,ei,rfl⟩)))
    rcases ih ei ej with h|h
    · exact Or.inl (List.mem_append.mpr (Or.inr h))
    · exact Or.inr (List.mem_append.mpr (Or.inr h))
theorem enumerate_missing (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : I → I → Prop) (sym : ∀ i j, G i j → G j i) :
    ∃ m, Missing G m ∧ ∀ i j, i ≠ j → ¬ G i j → (i,j) ∈ m ∨ (j,i) ∈ m := by
  classical
  let p := fun e : I × I => decide (¬ G e.1 e.2)
  have ori := upper_oriented l nd
  refine ⟨(upper l).filter p,?_,?_⟩
  · constructor
    · exact ⟨nd_filter _ _ ori.nd,
        fun e he => ori.diff e (List.mem_filter.mp he).1,
        fun e he hr => ori.noRev e (List.mem_filter.mp he).1 (List.mem_filter.mp hr).1⟩
    · intro e he
      have eh : ¬ G e.1 e.2 := of_decide_eq_true (List.mem_filter.mp he).2
      exact ⟨eh,fun hr => eh (sym _ _ hr)⟩
  · intro i j ne ng
    rcases upper_cover l i j (full i) (full j) ne with h|h
    · exact Or.inl (List.mem_filter.mpr ⟨h,decide_eq_true ng⟩)
    · have n : ¬ G j i := fun he => ng (sym j i he)
      exact Or.inr (List.mem_filter.mpr ⟨h,decide_eq_true n⟩)
theorem extended_sym (G : I → I → Prop) (sym : ∀ i j, G i j → G j i)
    (T : I → Prop) : ∀ i j, extended G T i j → extended G T j i := by
  intro i j
  cases i <;> cases j
  · exact fun h => h
  · exact fun h => h
  · exact fun h => h
  · exact sym _ _
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I]
def witness (m : List (I × I)) (z : I × I → K) : Mat I K :=
  combo m symSingle z
theorem witness_sym (m : List (I × I)) (z : I × I → K) : GraphSym (witness m z) := by
  intro i j
  apply total_eq
  intro e _
  rw [sym_single e i j]
theorem witness_pat (m : List (I × I)) (z : I × I → K)
    (G : I → I → Prop) (hm : Missing G m) : Pat G (witness m z) := by
  constructor
  · intro i
    apply total_zero
    intro e he
    have ne := hm.diff e he
    have f : ¬ (i = e.1 ∧ i = e.2) := fun a => ne (a.1.symm.trans a.2)
    have g : ¬ (i = e.2 ∧ i = e.1) := fun a => ne (a.2.symm.trans a.1)
    unfold symSingle addM single
    rw [if_neg f, if_neg g, arz, mrz]
  · intro i j ij
    apply total_zero
    intro e he
    obtain ⟨n,r⟩ := hm.omitPair e he
    have f : ¬ (i = e.1 ∧ j = e.2) := by
      rintro ⟨a,b⟩
      rw [a,b] at ij
      exact n ij
    have g : ¬ (i = e.2 ∧ j = e.1) := by
      rintro ⟨a,b⟩
      rw [a,b] at ij
      exact r ij
    unfold symSingle addM single
    rw [if_neg f, if_neg g, arz, mrz]
theorem witness_entry (m : List (I × I)) (hm : Oriented m) (z : I × I → K)
    (e : I × I) (he : e ∈ m) : witness m z e.1 e.2 = z e := by
  unfold witness combo
  rw [total_single m hm.nd _ e he]
  · have ne := hm.diff e he
    simp [symSingle,addM,single,ne,arz,mro]
  · intro p hp ne
    have f : ¬ (e.1 = p.1 ∧ e.2 = p.2) := fun h => ne (Prod.ext h.1.symm h.2.symm)
    have g : ¬ (e.1 = p.2 ∧ e.2 = p.1) := by
      rintro ⟨a,b⟩
      have eq : p = (e.2,e.1) := Prod.ext b.symm a.symm
      exact hm.noRev e he (eq ▸ hp)
    unfold symSingle addM single
    rw [if_neg f, if_neg g, arz, mrz]
theorem witness_trace (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (m : List (I × I)) (z : I × I → K) (B : Mat I K) (hb : GraphSym B) :
    trm l (witness m z) B =
      total m (fun e => z e * B e.1 e.2) + total m (fun e => z e * B e.1 e.2) := by
  unfold witness
  rw [trm_combo, ← total_add]
  apply total_eq
  intro e _
  unfold symSingle
  rw [trm_add, trm_single l nd full, trm_single l nd full, hb e.2 e.1, mad]
theorem row_rank (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (G : I → I → Prop) (hs : RelativeSMP l G A)
    (m : List (I × I)) (hm : Missing G m)
    (z : I × I → K) (hz : Annihilates m (entry l A) z) (e : I × I) (he : e ∈ m) :
    z e = 0 := by
  let Y := witness m z
  have sy : GraphSym Y := witness_sym m z
  have ty (x : Param I K) : trm l Y (derivative l A x) = 0 := by
    have h : total m (fun p => z p * derivative l A x p.1 p.2) = 0 := hz x
    rw [witness_trace l nd full m z _ (derivative_sym l nd full A ha x), h, arz]
  have cy : Comm l A Y := by
    apply comm_of_skew l nd full A Y ha sy
    intro X hx
    have h := ty (skewParam X hx)
    rw [derivative_skew] at h
    exact h
  have tr : TraceTest l A Y := by
    intro k hk
    have h := ty (polyParam k)
    rw [derivative_power l A k hk] at h
    exact h
  have zero := hs Y sy (witness_pat m z G hm) cy tr
  exact (witness_entry m hm.toOriented z e he).symm.trans (zero _ _)
def OntoMissing (l : List I) (G : I → I → Prop) (A : Mat I K) : Prop :=
  ∀ B : Mat I K, GraphSym B → ∃ x : Param I K, ∀ i j, i ≠ j → ¬G i j →
    derivative l A x i j = B i j
theorem derivative_onto (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (G : I → I → Prop) (hg : ∀ i j, G i j → G j i)
    (hs : RelativeSMP l G A) : OntoMissing l G A := by
  intro B hb
  obtain ⟨m,hm,cover⟩ := enumerate_missing l nd full G hg
  obtain ⟨x,hx⟩ := onto mix (entry l A) (entry_linear l A) m hm.nd
    (polyParam 0) (row_rank l nd full A ha G hs m hm) (fun e => B e.1 e.2)
  refine ⟨x,?_⟩
  intro i j ne ng
  rcases cover i j ne ng with h|h
  · exact hx (i,j) h
  · rw [derivative_sym l nd full A ha x i j, hb i j]
    exact hx (j,i) h
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I]
def graph (A : Mat I K) (i j : I) := i ≠ j ∧ A i j ≠ 0
def SMP (l : List I) (A : Mat I K) := RelativeSMP l (graph A) A
omit [DecidableEq I] [One K] [Add K] [Neg K] [Mul K] [Scalar K] in
theorem graph_sym (A : Mat I K) (ha : GraphSym A) : ∀ i j, graph A i j → graph A j i :=
  fun i j e => ⟨Ne.symm e.1, fun h => e.2 ((ha i j).trans h)⟩
def OnlyNew (T : I → Prop) (Y : Mat (Option I) K) : Prop :=
  GraphSym Y ∧ Y none none = 0 ∧ (∀ i j, Y (some i) (some j) = 0) ∧
    (∀ i, Y (some i) none ≠ 0 ↔ T i) ∧ (∀ i, Y none (some i) ≠ 0 ↔ T i)
def InKernel (G : I → I → Prop) (B : Mat I K) : Prop :=
  ∀ i j, i ≠ j → ¬G i j → B i j = 0
omit [DecidableEq I] [One K] [Add K] [Neg K] [Mul K] [Scalar K] in
theorem only_new_kernel {T : I → Prop} {Y : Mat (Option I) K} (h : OnlyNew T Y)
    (G : I → I → Prop) : InKernel (extended G T) Y := by
  intro i j ne ng
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j => exact Classical.byContradiction (fun hn => ng ((h.2.2.2.2 j).mp hn))
  | some i =>
    cases j with
    | none => exact Classical.byContradiction (fun hn => ng ((h.2.2.2.1 i).mp hn))
    | some j => exact h.2.2.1 i j
structure Prepared (l : List I) (A : Mat I K) (r : K) (T : I → Prop) : Prop where
  symm : GraphSym (D A r)
  rel : RelativeSMP (lift l) (extended (graph A) T) (D A r)
  onto : OntoMissing (lift l) (extended (graph A) T) (D A r)
  tangent : ∃ x : Param (Option I) K, (∀ k, x.2 k = 0) ∧
    OnlyNew T (derivative (lift l) (D A r) x) ∧
    InKernel (extended (graph A) T) (derivative (lift l) (D A r) x)
theorem prepare (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (hs : SMP l A)
    (r : K) (T : I → Prop) (hv : Visible l A r T) : Prepared l A r T := by
  have sym := sym_D A ha r
  have rel := block_witness l (graph A) A r T hs hv
  refine ⟨sym,rel,derivative_onto _ (lift_nd _ nd) (lift_full _ full) _ sym _
    (extended_sym _ (graph_sym A ha) T) rel,?_⟩
  obtain ⟨X,hx,hb⟩ := exact_tangent l nd full A ha r T hv
  refine ⟨skewParam X hx, fun _ => rfl, ?_⟩
  rw [derivative_skew]
  exact ⟨hb, only_new_kernel (T := T) hb (graph A)⟩
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def matrixMix (B : Mat I K) (c : K) (C : Mat I K) : Mat I K :=
  fun i j => B i j + c*C i j
def zeroParam : Param I K := (zeroSkew, fun _ => 0)
def assemble (U : I × I → Param I K) (B : Mat I K) : List (I × I) → Param I K
  | [] => zeroParam
  | e :: m => mix (assemble U B m) (B e.1 e.2) (U e)
def sectionMap (m : List (I × I)) (U : I × I → Param I K) (B : Mat I K) :=
  assemble U B m
theorem linear_zero (f : Param I K → K) (hf : Linear mix f) : f zeroParam = 0 := by
  have h0 : mix (zeroParam : Param I K) 1 zeroParam = zeroParam := by
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      change 0 + (1:K)*0 = 0
      rw [mrz,arz]
    · funext k
      change 0 + (1:K)*0 = 0
      rw [mrz,arz]
  have e := hf zeroParam 1 zeroParam
  rw [h0, mlo] at e
  exact add_cancel _ _ 0 (e.symm.trans (arz _).symm)
theorem eval_assemble (f : Param I K → K) (hf : Linear mix f)
    (m : List (I × I)) (U : I × I → Param I K) (B : Mat I K) :
    f (assemble U B m) = total m (fun e => B e.1 e.2 * f (U e)) := by
  induction m with
  | nil => exact linear_zero f hf
  | cons e m ih => rw [assemble,hf,ih,total,acm]
theorem assemble_entry (m : List (I × I)) (U : I × I → Param I K)
    (B : Mat I K) (i j : I) :
    (sectionMap m U B).1.val i j = total m (fun e => B e.1 e.2 * (U e).1.val i j) :=
  eval_assemble (fun x => x.1.val i j) (fun _ _ _ => rfl) m U B
theorem assemble_coeff (m : List (I × I)) (U : I × I → Param I K)
    (B : Mat I K) (k : Nat) :
    (sectionMap m U B).2 k = total m (fun e => B e.1 e.2 * (U e).2 k) :=
  eval_assemble (fun x => x.2 k) (fun _ _ _ => rfl) m U B
theorem assemble_linear_entry (f : Param I K → K) (hf : Linear mix f)
    (m : List (I × I)) (U : I × I → Param I K)
    (B : Mat I K) (c : K) (C : Mat I K) :
    f (sectionMap m U (matrixMix B c C)) = f (mix (sectionMap m U B) c (sectionMap m U C)) := by
  unfold sectionMap
  rw [hf, eval_assemble f hf, eval_assemble f hf, eval_assemble f hf, ← total_mul, ← total_add]
  apply total_eq
  intro e _
  unfold matrixMix
  rw [mac,mas]
theorem assemble_linear (m : List (I × I)) (U : I × I → Param I K)
    (B : Mat I K) (c : K) (C : Mat I K) :
    sectionMap m U (matrixMix B c C) = mix (sectionMap m U B) c (sectionMap m U C) := by
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    exact assemble_linear_entry (fun x => x.1.val i j) (fun _ _ _ => rfl) m U B c C
  · funext k
    exact assemble_linear_entry (fun x => x.2 k) (fun _ _ _ => rfl) m U B c C
def trim (n : Nat) (x : Param I K) : Param I K :=
  (x.1,fun k => if k < n then x.2 k else 0)
omit [One K] [Add K] [Mul K] [Scalar K] in
theorem trim_out (n : Nat) (x : Param I K) (k : Nat) (hk : n ≤ k) : (trim n x).2 k = 0 :=
  if_neg (Nat.not_lt.mpr hk)
variable [DecidableEq I]
omit [Scalar K] in
theorem trim_derivative (l : List I) (A : Mat I K) (x : Param I K) :
    derivative l A (trim l.length x) = derivative l A x := by
  funext i j
  unfold derivative addM
  change bracket l x.1.val A i j + _ = _
  apply congrArg
  apply total_eq
  intro k hk
  change (if k < l.length then x.2 k else 0)*_ = _
  rw [if_pos (List.mem_range.mp hk)]
theorem sym_unit_at (m : List (I × I)) (hm : Oriented m)
    (p : I × I) (hp : p ∈ m) (e : I × I) (he : e ∈ m) :
    (symSingle e p.1 p.2 : K) = if e = p then 1 else 0 := by
  by_cases ep : e = p
  · subst e
    simp [symSingle,addM,single,hm.diff p hp,arz]
  · have f : ¬ (p.1 = e.1 ∧ p.2 = e.2) := fun h => ep (Prod.ext h.1.symm h.2.symm)
    have g : ¬ (p.1 = e.2 ∧ p.2 = e.1) := by
      rintro ⟨a,b⟩
      have eq : e = (p.2,p.1) := Prod.ext b.symm a.symm
      exact hm.noRev p hp (eq ▸ he)
    unfold symSingle addM single
    rw [if_neg f,if_neg g,arz,if_neg ep]
structure IsRightInverse (l : List I) (G : I → I → Prop) (A : Mat I K)
    (R : Mat I K → Param I K) : Prop where
  linear : ∀ B c C, R (matrixMix B c C) = mix (R B) c (R C)
  bounded : ∀ B k, l.length ≤ k → (R B).2 k = 0
  right : ∀ B, GraphSym B → ∀ i j, i ≠ j → ¬ G i j → derivative l A (R B) i j = B i j
theorem finite_section (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (G : I → I → Prop) (hg : ∀ i j, G i j → G j i)
    (surj : OntoMissing l G A) :
    ∃ (m : List (I × I)) (U : I × I → Param I K),
      Missing G m ∧
      (∀ i j, i ≠ j → ¬ G i j → (i,j) ∈ m ∨ (j,i) ∈ m) ∧
      (∀ e k, l.length ≤ k → (U e).2 k = 0) ∧
      (∀ e i j, i ≠ j → ¬ G i j → derivative l A (U e) i j = symSingle e i j) ∧
      IsRightInverse l G A (sectionMap m U) := by
  classical
  obtain ⟨m,hm,cover⟩ := enumerate_missing l nd full G hg
  have choice (e : I × I) := surj (symSingle e) (sym_single e)
  let U := fun e => trim l.length (Classical.choose (choice e))
  have bnd (e : I × I) (k : Nat) (hk : l.length ≤ k) : (U e).2 k = 0 := trim_out _ _ k hk
  have pre (e : I × I) (i j : I) (ne : i ≠ j) (ng : ¬ G i j) :
      derivative l A (U e) i j = symSingle e i j := by
    unfold U
    rw [trim_derivative]
    exact Classical.choose_spec (choice e) i j ne ng
  refine ⟨m,U,hm,cover,bnd,pre,assemble_linear m U,?_,?_⟩
  · intro B k hk
    rw [assemble_coeff]
    apply total_zero
    intro e _
    rw [bnd e k hk, mrz]
  · intro B hb
    have ok (p : I × I) (hp : p ∈ m) :
        derivative l A (sectionMap m U B) p.1 p.2 = B p.1 p.2 := by
      have eval := eval_assemble (entry l A p) (entry_linear l A p) m U B
      change derivative l A (sectionMap m U B) p.1 p.2 =
        total m (fun e => B e.1 e.2 * derivative l A (U e) p.1 p.2) at eval
      rw [eval,total_single m hm.nd _ p hp]
      · rw [pre p _ _ (hm.diff _ hp) (hm.omitPair _ hp).1,
          sym_unit_at m hm.toOriented _ hp _ hp, if_pos rfl, mro]
      · intro e he ne
        rw [pre e _ _ (hm.diff _ hp) (hm.omitPair _ hp).1,
          sym_unit_at m hm.toOriented _ hp _ he, if_neg ne, mrz]
    intro i j ne ng
    rcases cover i j ne ng with h|h
    · exact ok (i,j) h
    · rw [derivative_sym l nd full A ha _ i j,hb i j]
      exact ok (j,i) h
theorem linear_section (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (G : I → I → Prop) (hg : ∀ i j, G i j → G j i)
    (hs : RelativeSMP l G A) : ∃ R, IsRightInverse l G A R := by
  obtain ⟨m,U,_,_,_,_,hr⟩ := finite_section l nd full A ha G hg
    (derivative_onto l nd full A ha G hg hs)
  exact ⟨sectionMap m U,hr⟩
theorem prepare_section (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (hs : SMP l A)
    (r : K) (T : I → Prop) (hv : Visible l A r T) :
    Prepared l A r T ∧
      ∃ R, IsRightInverse (lift l) (extended (graph A) T) (D A r) R := by
  have h := prepare l nd full A ha hs r T hv
  exact ⟨h,linear_section _ (lift_nd _ nd) (lift_full _ full) _ h.symm _
    (extended_sym _ (graph_sym A ha) T) h.rel⟩
end Augment
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def allPairs (l : List I) : List (I × I) :=
  l.flatMap (fun i => l.map (fun j => (i,j)))
theorem allPairs_full (l : List I) (full : ∀ i, i ∈ l) (i j : I) :
    (i,j) ∈ allPairs l :=
  List.mem_flatMap.mpr ⟨i,full i,List.mem_map.mpr ⟨j,full j,rfl⟩⟩
def matrixCoord (e : I × I) (Y : Mat I K) := Y e.1 e.2
def admissible (G : I → I → Prop) (Y : Mat I K) := GraphSym Y ∧ Pat G Y
theorem admissible_closed (G : I → I → Prop) (X : Mat I K) (c : K) (Y : Mat I K)
    (hx : admissible G X) (hy : admissible G Y) : admissible G (matrixMix X c Y) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold matrixMix
    rw [hx.1 i j,hy.1 i j]
  · intro i
    unfold matrixMix
    rw [hx.2.1 i,hy.2.1 i,mrz,arz]
  · intro i j h
    unfold matrixMix
    rw [hx.2.2 i j h,hy.2.2 i j h,mrz,arz]
omit [Zero K] [One K] [Neg K] [Scalar K] in
theorem lin_coord (i j : I) : Linear matrixMix (fun Y : Mat I K => Y i j) :=
  fun _ _ _ => rfl
theorem lin_mul_l (l : List I) (A : Mat I K) (i j : I) :
    Linear matrixMix (fun Y => mm l A Y i j) :=
  lin_total l (f := fun k (Y : Mat I K) => A i k * Y k j)
    (fun k => lin_mul' _ (lin_coord k j))
theorem lin_mul_r (l : List I) (A : Mat I K) (i j : I) :
    Linear matrixMix (fun Y => mm l Y A i j) :=
  lin_total l (f := fun k (Y : Mat I K) => Y i k * A k j)
    (fun k => lin_mul (lin_coord i k) _)
variable [DecidableEq I]
def equations (l : List I) (A : Mat I K) : (I × I) ⊕ Nat → Mat I K → K
  | .inl e, Y => bracket l A Y e.1 e.2
  | .inr k, Y => if k < l.length then trm l Y (mpow l A k) else 0
theorem equations_linear (l : List I) (A : Mat I K) (j : (I × I) ⊕ Nat) :
    Linear matrixMix (equations l A j) := by
  cases j with
  | inl e =>
    exact lin_plus (lin_mul_l l A e.1 e.2) (lin_neg (lin_mul_r l A e.1 e.2))
  | inr k =>
    by_cases hk : k < l.length
    · have h : equations l A (.inr k) = (fun Y => trm l Y (mpow l A k)) := by
        funext Y
        rw [equations,if_pos hk]
      rw [h]
      exact lin_total l (f := fun i (Y : Mat I K) => mm l Y (mpow l A k) i i)
        (fun i => lin_mul_r l _ i i)
    · intro X c Y
      simp [equations,hk,mrz,arz]
theorem equations_iff (l : List I) (A Y : Mat I K) :
    (∀ j, equations l A j Y = 0) ↔ Comm l A Y ∧ TraceTest l A Y := by
  constructor
  · intro h
    constructor
    · intro i j
      have he := h (.inl (i,j))
      change mm l A Y i j + -(mm l Y A i j) = 0 at he
      have e := congrArg Neg.neg (zero_of_sum _ _ he)
      rw [nn,nn] at e
      exact e.symm
    · intro k hk
      have he := h (.inr k)
      rw [equations,if_pos hk] at he
      exact he
  · rintro ⟨hc,ht⟩ j
    cases j with
    | inl e =>
      rw [equations,bracket,hc,ari]
    | inr k =>
      rw [equations]
      split
      · exact ht k (by assumption)
      · rfl
theorem equations_zero (l : List I) (full : ∀ i, i ∈ l) (Y : Mat I K)
    (hz : ∀ p, p ∈ allPairs l → matrixCoord p Y = 0)
    (A : Mat I K) (e : (I × I) ⊕ Nat) : equations l A e Y = 0 := by
  have h0 (i j : I) : Y i j = 0 := hz (i,j) (allPairs_full l full i j)
  have fixed : matrixMix Y 1 Y = Y := by
    funext i j
    unfold matrixMix
    rw [h0,mrz,arz]
  have h := equations_linear l A e Y 1 Y
  rw [fixed,mlo] at h
  exact add_cancel _ _ 0 (h.symm.trans (arz _).symm)
theorem equations_base (l : List I) (G : I → I → Prop)
    (A : Mat I K) (hs : RelativeSMP l G A)
    (Y : Mat I K) (hy : admissible G Y) (hz : ∀ j, equations l A j Y = 0) :
    ∀ p, p ∈ allPairs l → matrixCoord p Y = 0 := by
  obtain ⟨hc,ht⟩ := (equations_iff l A Y).mp hz
  exact fun p _ => hs Y hy.1 hy.2 hc ht p.1 p.2
end Augment
end
section
namespace Augment
open Scalar
variable {U K V C D : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
structure NearLaws (u0 : U) (Near : (U → Prop) → Prop) (Cont : (U → K) → Prop) : Prop where
  top : Near (fun _ => True)
  mono : ∀ {p q : U → Prop}, Near p → (∀ u, p u → q u) → Near q
  inter : ∀ {p q : U → Prop}, Near p → Near q → Near (fun u => p u ∧ q u)
  const : ∀ c : K, Cont (fun _ => c)
  add : ∀ {f g : U → K}, Cont f → Cont g → Cont (fun u => f u + g u)
  neg : ∀ {f : U → K}, Cont f → Cont (fun u => -(f u))
  mul : ∀ {f g : U → K}, Cont f → Cont g → Cont (fun u => f u * g u)
  nonzero : ∀ {f : U → K}, Cont f → f u0 ≠ 0 → Near (fun u => f u ≠ 0)
private def elimRow (a b : V → K) (x v : V) := a x * b v + -(b x * a v)
private theorem elimLinear {op : V → K → V → V} {a b : V → K}
    (ha : Linear op a) (hb : Linear op b) (x : V) :
    Linear op (elimRow a b x) := by
  intro v c w
  unfold elimRow
  rw [hb, ha, mad, mad (b x), nadd, mul_swap (a x) c, mul_swap (b x) c,
      mad c, mnr, exchange]
private theorem elimSelf (a b : V → K) (x : V) : elimRow a b x x = 0 := by
  rw [elimRow, mcm (b x), ari]
private theorem elimZero {a b : V → K} (x : V) {v : V}
    (ha : a v = 0) (hb : b v = 0) : elimRow a b x v = 0 := by
  rw [elimRow, ha, hb, mrz, mrz, nz, arz]
private theorem rightZero {a b : K} (hb : b ≠ 0) (h : a*b = 0) : a = 0 :=
  mul_cancel a 0 b hb (h.trans (mlz b).symm)
private theorem elimRecover {a b : V → K} {x v : V}
    (hx : a x ≠ 0) (hv : a v = 0) (he : elimRow a b x v = 0) :
    b v = 0 := by
  rw [elimRow, hv, mrz, nz, arz, mcm] at he
  exact rightZero hx he
private theorem elimShift {op : V → K → V → V} {a b : V → K}
    (ha : Linear op a) (hb : Linear op b) (x v : V) (c : K)
    (he : elimRow a b x v = 0) : elimRow a b x (op v c x) = 0 := by
  rw [elimLinear ha hb x, he, elimSelf, mrz, arz]
theorem rank_open (u0 : U) (Near : (U → Prop) → Prop) (Cont : (U → K) → Prop)
    (H : NearLaws u0 Near Cont)
    (op : V → K → V → V) (coord : C → V → K) (l : List C)
    (cl : ∀ i, Linear op (coord i))
    (P : V → Prop) (pclosed : ∀ x c y, P x → P y → P (op x c y))
    (f : D → U → V → K)
    (lin : ∀ i u, Linear op (f i u))
    (cont : ∀ i v, Cont (fun u => f i u v))
    (zero : ∀ v, P v → (∀ i, i ∈ l → coord i v = 0) → ∀ j u, f j u v = 0)
    (base : ∀ v, P v → (∀ j, f j u0 v = 0) → ∀ i, i ∈ l → coord i v = 0) :
    Near (fun u => ∀ v, P v → (∀ j, f j u v = 0) → ∀ i, i ∈ l → coord i v = 0) := by
  induction l generalizing P f with
  | nil =>
    apply H.mono H.top
    intro u _ v _ _ i hi
    cases hi
  | cons g l ih =>
    by_cases existsPivot : ∃ x, P x ∧ coord g x ≠ 0
    · obtain ⟨x, px, gx⟩ := existsPivot
      have pick : ∃ j, f j u0 x ≠ 0 := by
        apply Classical.byContradiction
        intro no
        apply gx
        apply base x px _ g (List.Mem.head _)
        intro j
        exact Classical.byContradiction (fun h => no ⟨j,h⟩)
      obtain ⟨j, pivot⟩ := pick
      let Q (v : V) := P v ∧ coord g v = 0
      have qclosed : ∀ v c w, Q v → Q w → Q (op v c w) := by
        intro v c w hv hw
        refine ⟨pclosed _ _ _ hv.1 hw.1, ?_⟩
        rw [cl, hv.2, hw.2, mrz, arz]
      let F (i : D) (u : U) := elimRow (f j u) (f i u) x
      have flin : ∀ i u, Linear op (F i u) :=
        fun i u => elimLinear (lin j u) (lin i u) x
      have fcont : ∀ i v, Cont (fun u => F i u v) := by
        intro i v
        exact H.add (H.mul (cont j x) (cont i v)) (H.neg (H.mul (cont i x) (cont j v)))
      have fzero : ∀ v, Q v → (∀ i, i ∈ l → coord i v = 0) → ∀ i u, f i u v = 0 := by
        intro v hv cv
        apply zero v hv.1
        intro i hi
        rcases List.mem_cons.mp hi with h|h
        · subst i
          exact hv.2
        · exact cv i h
      have fbase : ∀ v, Q v → (∀ i, F i u0 v = 0) → ∀ a, a ∈ l → coord a v = 0 := by
        intro v hv fv a ha
        obtain ⟨c, hc⟩ := adjust (f j u0 v) (f j u0 x) 0 pivot
        have hrow : f j u0 (op v c x) = 0 := by
          rw [lin, hc]
        have hall (i) : f i u0 (op v c x) = 0 :=
          elimRecover pivot hrow (elimShift (lin j u0) (lin i u0) x v c (fv i))
        have hz := base (op v c x) (pclosed _ _ _ hv.1 px) hall
        have hz0 := hz g (List.Mem.head _)
        rw [cl, hv.2, alz] at hz0
        have hc0 := rightZero gx hz0
        have he := hz a (List.Mem.tail _ ha)
        rw [cl, hc0, mlz, arz] at he
        exact he
      have step := ih Q qclosed F flin fcont
        (fun v hv cv i u => elimZero x (fzero v hv cv j u) (fzero v hv cv i u)) fbase
      apply H.mono (H.inter (H.nonzero (cont j x) pivot) step)
      intro u hu v pv fv a ha
      obtain ⟨c, hc⟩ := adjust (coord g v) (coord g x) 0 gx
      have hq : Q (op v c x) := by
        refine ⟨pclosed _ _ _ pv px, ?_⟩
        rw [cl, hc]
      have hF (i) : F i u (op v c x) = 0 :=
        elimShift (lin j u) (lin i u) x v c (elimZero x (fv j) (fv i))
      have tail := hu.2 (op v c x) hq hF
      have hj := fzero (op v c x) hq tail j u
      rw [lin, fv, alz] at hj
      have hc0 := rightZero hu.1 hj
      have goal : coord a (op v c x) = 0 := by
        rcases List.mem_cons.mp ha with h|h
        · subst a
          exact hq.2
        · exact tail a h
      rw [cl, hc0, mlz, arz] at goal
      exact goal
    · have vanishes : ∀ v, P v → coord g v = 0 := by
        intro v hv
        exact Classical.byContradiction (fun hn => existsPivot ⟨v,hv,hn⟩)
      have z : ∀ v, P v → (∀ i, i ∈ l → coord i v = 0) → ∀ j u, f j u v = 0 := by
        intro v hv h
        apply zero v hv
        intro i hi
        rcases List.mem_cons.mp hi with e|e
        · subst i
          exact vanishes v hv
        · exact h i e
      have step := ih P pclosed f lin cont z
        (fun v hv fv i hi => base v hv fv i (List.Mem.tail _ hi))
      apply H.mono step
      intro u hu v hv fv i hi
      rcases List.mem_cons.mp hi with e|e
      · subst i
        exact vanishes v hv
      · exact hu v hv fv i e
end Augment
end
section
namespace Augment
open Scalar
variable {I J K U : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {u0 : U} {N : (U → Prop) → Prop} {C : (U → K) → Prop}
omit [One K] [Scalar K] in
theorem cont_total (H : NearLaws u0 N C) (l : List J)
    (f : J → U → K) (hf : ∀ j, C (f j)) :
    C (fun u => total l (fun j => f j u)) := by
  induction l with
  | nil => exact H.const 0
  | cons j l ih => exact H.add (hf j) ih
omit [One K] [Scalar K] in
theorem cont_mm (H : NearLaws u0 N C) (l : List I) (A B : U → Mat I K)
    (ha : ∀ i j, C (fun u => A u i j)) (hb : ∀ i j, C (fun u => B u i j))
    (i j : I) : C (fun u => mm l (A u) (B u) i j) :=
  cont_total H l (fun k u => A u i k * B u k j) (fun k => H.mul (ha i k) (hb k j))
omit [One K] [Scalar K] in
theorem cont_trm (H : NearLaws u0 N C) (l : List I) (A B : U → Mat I K)
    (ha : ∀ i j, C (fun u => A u i j)) (hb : ∀ i j, C (fun u => B u i j)) :
    C (fun u => trm l (A u) (B u)) :=
  cont_total H l (fun i u => mm l (A u) (B u) i i) (fun i => cont_mm H l A B ha hb i i)
variable [DecidableEq I]
omit [Scalar K] in
theorem cont_power (H : NearLaws u0 N C) (l : List I)
    (A : U → Mat I K) (ha : ∀ i j, C (fun u => A u i j)) (k : Nat) :
    ∀ i j, C (fun u => mpow l (A u) k i j) := by
  induction k with
  | zero =>
    intro i j
    exact H.const (if i = j then 1 else 0)
  | succ k ih =>
    exact cont_mm H l A (fun u => mpow l (A u) k) ha ih
omit [Scalar K] in
theorem cont_equations (H : NearLaws u0 N C) (l : List I)
    (A : U → Mat I K) (ha : ∀ i j, C (fun u => A u i j))
    (e : (I × I) ⊕ Nat) (Y : Mat I K) : C (fun u => equations l (A u) e Y) := by
  have constY : ∀ i j, C (fun _ => Y i j) := fun i j => H.const (Y i j)
  cases e with
  | inl ij =>
    exact H.add (cont_mm H l A (fun _ => Y) ha constY ij.1 ij.2)
      (H.neg (cont_mm H l (fun _ => Y) A constY ha ij.1 ij.2))
  | inr k =>
    by_cases hk : k < l.length
    · simp only [equations, if_pos hk]
      exact cont_trm H l (fun _ => Y) (fun u => mpow l (A u) k) constY (cont_power H l A ha k)
    · simp only [equations, if_neg hk]
      exact H.const 0
theorem smp_open (l : List I) (full : ∀ i, i ∈ l) (G : I → I → Prop)
    (u0 : U) (Near : (U → Prop) → Prop) (Cont : (U → K) → Prop)
    (H : NearLaws u0 Near Cont) (A : U → Mat I K)
    (h : ∀ i j, Cont (fun u => A u i j)) (hs : RelativeSMP l G (A u0)) :
    Near (fun u => RelativeSMP l G (A u)) := by
  have step := rank_open u0 Near Cont H matrixMix
    (matrixCoord (I := I) (K := K)) (allPairs l)
    (fun e => lin_coord e.1 e.2) (admissible G) (admissible_closed G)
    (fun j u => equations l (A u) j)
    (fun j u => equations_linear l (A u) j)
    (cont_equations H l A h)
    (fun Y _ hy e u => equations_zero l full Y hy (A u) e)
    (equations_base l G (A u0) hs)
  apply H.mono step
  intro u hu Y sy py cy ty i j
  exact hu Y ⟨sy,py⟩ ((equations_iff l (A u) Y).mpr ⟨cy,ty⟩) (i,j)
    (allPairs_full l full i j)
theorem smp_lift_open (l : List I) (full : ∀ i, i ∈ l)
    (A : Mat I K) (hs : SMP l A) (r : K) (T : I → Prop) (hv : Visible l A r T)
    (u0 : U) (Near : (U → Prop) → Prop) (Cont : (U → K) → Prop)
    (H : NearLaws u0 Near Cont) (B : U → Mat (Option I) K)
    (h : ∀ i j, Cont (fun u => B u i j)) (base : B u0 = D A r) :
    Near (fun u => RelativeSMP (lift l) (extended (graph A) T) (B u)) := by
  apply smp_open (lift l) (lift_full l full) _ u0 Near Cont H B h
  rw [base]
  exact block_witness l _ A r T hs hv
end Augment
end
section
namespace NG.Release
open Augment NG.Local
variable {I J K E R : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I] [DecidableEq J]
variable [Zero E] [Add E] [Neg E] [Zero R] [Add R] [LE R]
omit [One K] [Scalar K] [DecidableEq J]
  [Add E] [Neg E] in
theorem nearAll {N : (E → Prop) → Prop} {C : (E → K) → Prop}
    (H : NearLaws 0 N C) (s : List J) (full : ∀ j, j ∈ s)
    (p : E → J → Prop) (h : ∀ j, N (fun x => p x j)) :
    N (fun x => ∀ j, p x j) := by
  have aux (l : List J) : N (fun x => ∀ j, j ∈ l → p x j) := by
    induction l with
    | nil => exact H.mono H.top (by simp)
    | cons i l ih =>
      apply H.mono (H.inter (h i) ih)
      intro x hx j hj
      rcases List.mem_cons.mp hj with rfl | a
      · exact hx.1
      · exact hx.2 j a
  exact H.mono (aux s) fun x hx j => hx j (full j)
omit [Add E] [Neg E] in
theorem keep_near (l : List I) (full : ∀ i, i ∈ l) (G : I → I → Prop)
    (T : I → Prop) (X : Mat (Option I) K) (hs : safe l G T X)
    (N : (E → Prop) → Prop) (C : (E → K) → Prop) (H : NearLaws 0 N C)
    (B : E → Mat (Option I) K) (bc : ∀ i j, C (fun x => B x i j)) (b0 : B 0 = X) :
    N (fun x => keep l G T X (B x)) := by
  subst X
  have persist (F : Option I → Option I → Prop) :=
    smp_open (lift l) (lift_full l full) F 0 N C H B bc
  have rank : N (fun x => safe l G T (B x)) := by
    refine H.inter (persist _ hs.1) ?_
    apply nearAll H l full (fun x y => T y →
      RelativeSMP (lift l) (extended G (cut T y)) (B x))
    intro y
    by_cases ht : T y
    · exact H.mono (persist _ (hs.2 y ht)) fun _ hr _ => hr
    · exact H.mono H.top fun _ _ hy => (ht hy).elim
  refine H.inter rank ?_
  apply nearAll H (lift l) (lift_full l full) (fun x i =>
    ∀ j, B 0 i j ≠ 0 → B x i j ≠ 0)
  intro i
  apply nearAll H (lift l) (lift_full l full) (fun x j => B 0 i j ≠ 0 → B x i j ≠ 0)
  intro j
  by_cases a : B 0 i j ≠ 0
  · exact H.mono (H.nonzero (bc i j) a) fun _ hb _ => hb
  · exact H.mono H.top fun _ _ h => (a h).elim
structure Chart (l : List J) (H : J → J → Prop) (X : Mat J K)
    (S : Mat J K → Param J K) (B : E → Mat J K) (R : Type)
    [Zero R] [Add R] [LE R] where
  n : E → R
  order : Radii R
  norm : NormLaws n
  N : (E → Prop) → Prop
  C : (E → K) → Prop
  nh : NearLaws 0 N C
  cont : ∀ i j, C (fun x => B x i j)
  base : B 0 = X
  put : E → Mat J K
  sym : ∀ h, GraphSym (put h)
  read : Mat J K → E
  readZero : ∀ M, off H M → read M = 0
  proj : ∀ M h, (∀ i j, i ≠ j → ¬ H i j → M i j = put h i j) → read M = h
  coord : ∀ M t, GraphSym M → read M = t → ∀ i j, i ≠ j → ¬ H i j → M i j = put t i j
  jets : ∀ p : E → Prop, N p → ∃ r : R, ¬r ≤ 0 ∧
    (∀ x, n x ≤ r → p x) ∧
    ∀ x h, n x ≤ r → n (x+h) ≤ r →
      let w := read (derivative l X (S (put h)))
      let z := n (read (B (x+h)) + -(read (B x) + w))
      z + z + z ≤ n h
  minimum : ∀ r, ¬r ≤ 0 → Extreme n (fun x => read (B x)) r
  axis : ∀ r, ¬r ≤ 0 → ∀ i j, i ≠ j → ¬H i j → ∃ t, n t + n t ≤ r ∧
    put t i j ≠ 0 ∧ ∀ a b, a ≠ b → ¬H a b → put t a b ≠ 0 →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i)
theorem single (l : List J) (H : J → J → Prop) (X : Mat J K)
    (X0 : off H X) (S : Mat J K → Param J K) (hS : IsRightInverse l H X S)
    (B : E → Mat J K) (sym : ∀ x, GraphSym (B x)) (U : Chart l H X S B R)
    (p : E → Prop) (hp : U.N p) (i j : J) (ne : i ≠ j) (ng : ¬ H i j) :
    ∃ x, p x ∧ B x i j ≠ 0 ∧ ∀ a b, a ≠ b → ¬ H a b → B x a b ≠ 0 →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  obtain ⟨r,pr,inside,err⟩ := U.jets p hp
  have third : Third U.n (fun x => U.read (B x)) r := by
    intro x h x0 xh
    have jh := err x h x0 xh
    have e : U.read (derivative l X (S (U.put h))) = h :=
      U.proj _ h (hS.right _ (U.sym h))
    rw [e] at jh
    exact jh
  have hz : U.read (B 0) = 0 := by rw [U.base]; exact U.readZero X X0
  obtain ⟨t,small,nz,one⟩ := U.axis r pr i j ne ng
  obtain ⟨x,hx,res⟩ :=
    inverseOnBall U.order U.n U.norm _ hz r third (U.minimum r pr) t small
  have e := U.coord (B x) t (sym x) res
  refine ⟨x, inside x hx, fun z => nz ((e i j ne ng).symm.trans z), ?_⟩
  intro a b ab h0 h1
  exact one a b ab h0 (fun z => h1 ((e a b ab h0).trans z))
def HasCharts (l : List J) (d : Mat J K → Nat) : Prop :=
  ∀ H : J → J → Prop, (∀ i j, H i j → H j i) →
    ∀ X, GraphSym X → off H X →
    ∀ S, IsRightInverse l H X S →
    ∃ (V W : Type) (zv : Zero V) (av : Add V) (nv : Neg V)
      (zw : Zero W) (aw : Add W) (lw : LE W) (B : V → Mat J K),
        letI := zv
        letI := av
        letI := nv
        letI := zw
        letI := aw
        letI := lw
        Nonempty (Chart l H X S B W) ∧ ∀ x, GraphSym (B x) ∧ d (B x) ≤ d X
theorem charts_step (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : I → I → Prop) (sym : ∀ i j, G i j → G j i) (T : I → Prop)
    (d : Mat (Option I) K → Nat) (build : HasCharts (lift l) d) :
    LocalStep l G T d := by
  intro X y ty hc ready offY smp
  let H := extended G (cut T y)
  have symH : ∀ i j, H i j → H j i := extended_sym G sym (cut T y)
  obtain ⟨S,hS⟩ := linear_section (lift l) (lift_nd l nd) (lift_full l full)
    X hc.1 H symH smp
  obtain ⟨V,W,zv,av,nv,zw,aw,lw,B,⟨U⟩,b⟩ := build H symH X hc.1 offY S hS
  letI := zv
  letI := av
  letI := nv
  letI := zw
  letI := aw
  letI := lw
  have kp := keep_near l full G T X ready U.N U.C U.nh B U.cont U.base
  have miss : ¬ H (some y) none := fun h => h.2 rfl
  obtain ⟨x,hx,onY,all⟩ := single (lift l) H X offY S hS B (fun x => (b x).1)
    U (fun x => keep l G T X (B x)) kp (some y) none (by simp) miss
  refine ⟨B x, hx, (b x).1, ?_, onY, (b x).2⟩
  intro i j ne ng
  have nh : ¬ H i j := by
    intro h
    apply ng
    cases i <;> cases j <;> first | exact h | exact h.1
  apply Classical.byContradiction
  intro nz
  rcases all i j ne nh nz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ng ty
end NG.Release
end
section
namespace NG.Release
open Augment
variable {J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq J]
omit [Neg K] [Scalar K] in
theorem subSMP (l : List J) (H G : J → J → Prop) (A : Mat J K)
    (hs : RelativeSMP l H A) (sub : ∀ i j, i ≠ j → H i j → G i j) :
    RelativeSMP l G A := by
  intro Y sy py cy ty
  apply hs Y sy _ cy ty
  refine ⟨py.1,?_⟩
  intro i j h
  by_cases e : i = j
  · subst j; exact py.1 i
  · exact py.2 i j (sub i j e h)
theorem addOne (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : J → J → Prop) (symG : ∀ i j, G i j → G j i)
    (d : Mat J K → Nat) (build : HasCharts l d)
    (X : Mat J K) (sym : GraphSym X) (sub : off G X) (smp : SMP l X)
    (i j : J) (ne : i ≠ j) (ok : G i j) (missing : X i j = 0) :
    ∃ B, GraphSym B ∧ off G B ∧ SMP l B ∧ d B ≤ d X ∧ B i j ≠ 0 ∧
      ∀ a b, X a b ≠ 0 → B a b ≠ 0 := by
  let H := graph X
  have hs := graph_sym X sym
  have blank : off H X := fun a b ab hn =>
    Classical.byContradiction (fun nz => hn ⟨ab,nz⟩)
  obtain ⟨S,hS⟩ := linear_section l nd full X sym H hs smp
  obtain ⟨V,W,zv,av,nv,zw,aw,lw,B,⟨U⟩,b⟩ := build H hs X sym blank S hS
  letI := zv
  letI := av
  letI := nv
  letI := zw
  letI := aw
  letI := lw
  have stable : U.N (fun x => RelativeSMP l H (B x)) := by
    apply smp_open l full H 0 U.N U.C U.nh B U.cont
    rw [U.base]
    exact smp
  have old : U.N (fun x => ∀ a b, X a b ≠ 0 → B x a b ≠ 0) := by
    apply nearAll U.nh l full (fun x a => ∀ b, X a b ≠ 0 → B x a b ≠ 0)
    intro a
    apply nearAll U.nh l full (fun x b => X a b ≠ 0 → B x a b ≠ 0)
    intro c
    by_cases h : X a c ≠ 0
    · have w : B 0 a c ≠ 0 := by rw [U.base]; exact h
      exact U.nh.mono (U.nh.nonzero (U.cont a c) w) fun _ v _ => v
    · exact U.nh.mono U.nh.top fun _ _ k => (h k).elim
  obtain ⟨x,⟨hr,ho⟩,onIJ,all⟩ :=
    single l H X blank S hS B (fun x => (b x).1) U _
      (U.nh.inter stable old) i j ne (fun h => h.2 missing)
  refine ⟨B x, (b x).1, ?_, ?_, (b x).2, onIJ, ho⟩
  · intro a c he hn
    have no : ¬ H a c := fun h => h.2 (sub a c he hn)
    apply Classical.byContradiction
    intro nz
    rcases all a c he no nz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn ok
    · exact hn (symG _ _ ok)
  · exact subSMP l H (graph (B x)) _ hr fun a c he h => ⟨he,ho a c h.2⟩
theorem arbitrarySupergraph (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : J → J → Prop) (symG : ∀ i j, G i j → G j i)
    (d : Mat J K → Nat) (build : HasCharts l d)
    (X : Mat J K) (sym : GraphSym X) (sub : off G X) (smp : SMP l X) :
    ∃ B, exactGraph G B ∧ RelativeSMP l G B ∧ d B ≤ d X := by
  have aux (s : List (J × J)) : ∃ B, GraphSym B ∧ off G B ∧ SMP l B ∧ d B ≤ d X ∧
      ∀ a b, (a,b) ∈ s → a ≠ b → G a b → B a b ≠ 0 := by
    induction s with
    | nil => exact ⟨X,sym,sub,smp,Nat.le_refl _,fun a b e => False.elim (by simp at e)⟩
    | cons e s ih =>
      obtain ⟨i,j⟩ := e
      obtain ⟨M,ms,mg,mm,md,mh⟩ := ih
      by_cases doIt : i ≠ j ∧ G i j ∧ M i j = 0
      · obtain ⟨B,bs,bg,bm,bd,onIJ,old⟩ :=
          addOne l nd full G symG d build M ms mg mm i j doIt.1 doIt.2.1 doIt.2.2
        refine ⟨B,bs,bg,bm,Nat.le_trans bd md,?_⟩
        intro a b he ne g
        rcases List.mem_cons.mp he with eq|prev
        · cases eq; exact onIJ
        · exact old a b (mh a b prev ne g)
      · refine ⟨M,ms,mg,mm,md,?_⟩
        intro a b he ne g
        rcases List.mem_cons.mp he with eq|prev
        · cases eq; exact fun z => doIt ⟨ne,g,z⟩
        · exact mh a b prev ne g
  obtain ⟨B,bs,bg,bm,bd,onAll⟩ := aux (allPairs l)
  have h (a b) (ne : a ≠ b) : B a b ≠ 0 → G a b :=
    fun nz => Classical.byContradiction (fun no => nz (bg a b ne no))
  exact ⟨B,⟨bs,fun a b ne =>
    ⟨h a b ne,onAll a b (allPairs_full l full a b) ne⟩⟩,
    subSMP l (graph B) G B bm (fun i j ne e => h i j ne e.2),bd⟩
end NG.Release
end
section
namespace Augment
open Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
  [DecidableEq I]
private theorem separateOn (l : List I) (nd : l.Nodup) :
    ∃ d : I → K, ∀ i, i ∈ l → ∀ j, j ∈ l → d i = d j → i = j := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨d,hd⟩ := ih nd
    obtain ⟨c,hc⟩ := avoid (l.map d)
    have nc : ∀ i, i ∈ l → c ≠ d i :=
      fun i hi eq => hc (List.mem_map.mpr ⟨i,hi,eq.symm⟩)
    have ne : ∀ i, i ∈ l → i ≠ a := fun i hi eq => na (eq ▸ hi)
    refine ⟨fun i => if i = a then c else d i, ?_⟩
    intro i hi₀ j hj₀ he
    dsimp only at he
    rcases List.mem_cons.mp hi₀ with rfl | hi
    · rcases List.mem_cons.mp hj₀ with rfl | hj
      · rfl
      · rw [if_pos rfl, if_neg (ne j hj)] at he
        exact False.elim (nc j hj he)
    · rcases List.mem_cons.mp hj₀ with rfl | hj
      · rw [if_neg (ne i hi), if_pos rfl] at he
        exact False.elim (nc i hi he.symm)
      · rw [if_neg (ne i hi), if_neg (ne j hj)] at he
        exact hd i hi j hj he
theorem diagonalSeed (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l) :
    ∃ X : Mat I K, GraphSym X ∧ (∀ i j, i ≠ j → X i j = 0) ∧
      RelativeSMP l (fun _ _ => False) X := by
  obtain ⟨d,hd⟩ := separateOn (K := K) l nd
  let X : Mat I K := fun i j => if i = j then d i else 0
  have off : ∀ i j, i ≠ j → X i j = 0 := fun _ _ ne => if_neg ne
  have diag : ∀ i, X i i = d i := fun _ => if_pos rfl
  refine ⟨X, ?_, off, ?_⟩
  · intro i j
    by_cases e : i = j
    · subst j; rfl
    · rw [off i j e, off j i (Ne.symm e)]
  · intro Y _ pat comm _ i j
    by_cases e : i = j
    · subst j; exact pat.1 i
    · have h := comm i j
      unfold mm at h
      rw [total_single l nd _ i (full i) (by
            intro k _ hk
            rw [off i k (Ne.symm hk), mlz]),
          total_single l nd _ j (full j) (by
            intro k _ hk
            rw [off k j hk, mrz]),
          diag, diag, mcm (Y i j) (d j)] at h
      exact Classical.byContradiction fun hy =>
        e (hd i (full i) j (full j) (mul_cancel (d i) (d j) (Y i j) hy h))
end Augment
end
section
namespace Augment
open Scalar
variable {I J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def transposeM (Q : Mat I K) : Mat I K := fun i j => Q j i
def SpectralCover (l : List I) (A : Mat I K) : Prop :=
  ∀ z : I → K, (∃ i, z i ≠ 0) →
    ∃ r x, Eigen l A r x ∧ total l (fun i => x i * z i) ≠ 0
def orbitValue (n : Nat) (c : Nat → K) (r : K) : K :=
  r + total (List.range n) (fun k => c k * spow r k)
private def actRows (l : List I) (A : Mat I K) (x : I → K) : I → K :=
  fun i => mv l A i x
private theorem act_mm (l : List I) (A B : Mat I K) (x : I → K) :
    actRows l (mm l A B) x = actRows l A (actRows l B x) := by
  funext i
  exact congrFun (congrFun (mm_assoc l A B (fun j _ => x j)) i) i
private theorem act_scale (l : List I) (A : Mat I K) (a : K) (x : I → K) (i : I) :
    actRows l A (fun j => a*x j) i = a * actRows l A x i := by
  unfold actRows mv
  rw [← total_mul]
  exact total_eq l (fun _ _ => mul_swap _ _ _)
private theorem act_add (l : List I) (A B : Mat I K) (x : I → K) (i : I) :
    actRows l (addM A B) x i = actRows l A x i + actRows l B x i := by
  unfold actRows mv addM
  rw [← total_add]
  exact total_eq l (fun _ _ => mac _ _ _)
private theorem act_combo (l : List I) (m : List J) (F : J → Mat I K)
    (c : J → K) (x : I → K) (i : I) :
    actRows l (combo m F c) x i = total m (fun j => c j * actRows l (F j) x i) := by
  calc
    _ = total l (fun a => total m (fun j => c j * F j i a * x a)) := by
      exact total_eq l (fun a _ => (total_mulr m (fun j => c j * F j i a) (x a)).symm)
    _ = total m (fun j => total l (fun a => c j * F j i a * x a)) :=
      total_swap l m (fun a j => c j * F j i a * x a)
    _ = _ := by
      apply total_eq
      intro j _
      unfold actRows mv
      rw [← total_mul]
      exact total_eq l (fun _ _ => mas _ _ _)
private theorem transpose_product (l : List I) (A B : Mat I K) :
    transposeM (mm l A B) = mm l (transposeM B) (transposeM A) := by
  funext i j
  exact total_eq l (fun _ _ => mcm _ _)
private theorem conjugate_sym (l : List I) (M Q : Mat I K) (hm : GraphSym M) :
    GraphSym (mm l (mm l Q M) (transposeM Q)) := by
  have ht : transposeM M = M := funext (fun i => funext (fun j => hm j i))
  have h : transposeM (mm l (mm l Q M) (transposeM Q)) =
      mm l (mm l Q M) (transposeM Q) := by
    rw [transpose_product, transpose_product, ht, mm_assoc]
    rfl
  intro i j
  exact congrFun (congrFun h j) i
private theorem pair_transpose (l : List I) (Q : Mat I K) (x y : I → K) :
    total l (fun i => actRows l Q x i * y i) =
      total l (fun i => x i * actRows l (transposeM Q) y i) := by
  calc
    _ = total l (fun i => total l (fun j => (Q i j * x j) * y i)) := by
      exact total_eq l (fun i _ => (total_mulr l (fun j => Q i j * x j) (y i)).symm)
    _ = total l (fun j => total l (fun i => (Q i j * x j) * y i)) :=
      total_swap l l (fun i j => (Q i j * x j) * y i)
    _ = _ := by
      apply total_eq
      intro j _
      unfold actRows mv transposeM
      rw [← total_mul]
      apply total_eq
      intro i _
      rw [mcm (Q i j) (x j), mas]
private theorem eigen_pair (l : List I) (Y : Mat I K) (hy : GraphSym Y)
    (x y : I → K) (r s : K) (ex : Eigen l Y r x) (ey : Eigen l Y s y)
    (nzpair : total l (fun i => x i * y i) ≠ 0) : r = s := by
  have h := pair_transpose l Y x y
  have e : transposeM Y = Y := funext (fun i => funext (fun j => hy j i))
  have ex' : actRows l Y x = fun i => r * x i := funext ex
  have ey' : actRows l Y y = fun i => s * y i := funext ey
  rw [e, ex', ey'] at h
  apply mul_cancel _ _ _ nzpair
  rw [← total_mul, ← total_mul]
  calc
    _ = total l (fun i => r * x i * y i) :=
      total_eq l (fun _ _ => (mas _ _ _).symm)
    _ = total l (fun i => x i * (s*y i)) := h
    _ = _ := total_eq l (fun _ _ => mul_swap _ _ _)
variable [DecidableEq I]
def Orthogonal (l : List I) (Q : Mat I K) : Prop :=
  mm l (transposeM Q) Q = mpow l Q 0 ∧ mm l Q (transposeM Q) = mpow l Q 0
def orbit (l : List I) (A Q : Mat I K) (c : Nat → K) : Mat I K :=
  mm l (mm l Q (addM A (combo (List.range l.length) (mpow l A) c))) (transposeM Q)
private theorem act_one (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (x : I → K) : actRows l (mpow l A 0) x = x := by
  funext i
  unfold actRows mv
  rw [total_single l nd _ i (full i)]
  · simp [mpow, mlo]
  · intro j _ ne
    simp [mpow, ne.symm, mlz]
private theorem eigen_power (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (r : K) (x : I → K) (hx : Eigen l A r x)
    (k : Nat) : actRows l (mpow l A k) x = fun i => spow r k * x i := by
  induction k with
  | zero =>
    rw [act_one l nd full]
    funext i
    exact (mlo _).symm
  | succ k ih =>
    rw [mpow, act_mm, ih]
    funext i
    rw [act_scale]
    change spow r k * mv l A i x = (r * spow r k) * x i
    rw [hx i, mul_swap, mas]
private theorem eigen_poly (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (c : Nat → K) (r : K) (x : I → K) (hx : Eigen l A r x) :
    actRows l (addM A (combo (List.range l.length) (mpow l A) c)) x =
      fun i => orbitValue l.length c r * x i := by
  funext i
  rw [act_add, act_combo]
  unfold orbitValue
  rw [mac, ← total_mulr]
  have e : actRows l A x i = r * x i := hx i
  rw [e]
  apply congrArg
  apply total_eq
  intro k _
  rw [eigen_power l nd full A r x hx k, mas]
private theorem invert_nonzero (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A B Q : Mat I K) (inv : mm l A B = mpow l Q 0)
    (x : I → K) (hx : ∃ i, x i ≠ 0) : ∃ i, actRows l B x i ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  apply Classical.byContradiction
  intro bad
  have h : actRows l A (actRows l B x) = x := by
    rw [← act_mm, inv, act_one l nd full]
  apply hi
  rw [← congrFun h i]
  apply total_zero
  intro j _
  have e : actRows l B x j = 0 := Classical.byContradiction (fun he => bad ⟨j, he⟩)
  rw [e, mrz]
theorem orbit_sym (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (Q : Mat I K) (c : Nat → K) :
    GraphSym (orbit l A Q c) := by
  apply conjugate_sym
  intro i j
  unfold addM combo
  rw [ha i j]
  apply congrArg
  apply total_eq
  intro k _
  rw [sym_pow l nd full A ha k i j]
private theorem push_eigen (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K)
    (r : K) (x : I → K) (hx : Eigen l A r x) :
    Eigen l (orbit l A Q c) (orbitValue l.length c r) (actRows l Q x) := by
  intro i
  change actRows l (orbit l A Q c) (actRows l Q x) i = _
  rw [orbit, act_mm, act_mm, ← act_mm l (transposeM Q) Q, hQ.1,
    act_one l nd full, eigen_poly l nd full A c r x hx, act_scale]
theorem orbit_root_iff (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K) (s : K) :
    Root l (orbit l A Q c) s ↔ ∃ r, Root l A r ∧ orbitValue l.length c r = s := by
  constructor
  · rintro ⟨y, ey, ny⟩
    have nz' := invert_nonzero l nd full Q (transposeM Q) Q hQ.2 y ny
    obtain ⟨r, x, hx, pair⟩ := cover _ nz'
    have nx : ∃ i, x i ≠ 0 := by
      apply Classical.byContradiction
      intro bad
      apply pair
      apply total_zero
      intro i _
      have e : x i = 0 := Classical.byContradiction (fun he => bad ⟨i, he⟩)
      rw [e, mlz]
    refine ⟨r, ⟨x, hx, nx⟩, ?_⟩
    apply eigen_pair l _ (orbit_sym l nd full A ha Q c) _ y _ s
      (push_eigen l nd full A Q hQ c r x hx) ey
    rw [pair_transpose]
    exact pair
  · rintro ⟨r, ⟨x, hx, nx⟩, eq⟩
    rw [← eq]
    exact ⟨actRows l Q x, push_eigen l nd full A Q hQ c r x hx,
      invert_nonzero l nd full (transposeM Q) Q Q hQ.1 x nx⟩
private theorem compress {α : Type} (d : Nat) (u : Nat → α) :
    ∃ e, e ≤ d ∧ ∃ f : Nat → α,
      (∀ i, i < e → ∀ j, j < e → i ≠ j → f i ≠ f j) ∧
      ∀ s, (∃ i, i < d ∧ u i = s) ↔ (∃ i, i < e ∧ f i = s) := by
  induction d with
  | zero =>
    exact ⟨0, Nat.le_refl _, u, fun _ h => False.elim (by omega), fun _ => Iff.rfl⟩
  | succ d ih =>
    obtain ⟨e, bound, f, sep, image⟩ := ih
    by_cases seen : ∃ i, i < e ∧ f i = u d
    · refine ⟨e, by omega, f, sep, ?_⟩
      intro s
      constructor
      · rintro ⟨i, hi, eq⟩
        by_cases same : i = d
        · subst i
          rw [← eq]
          exact seen
        · exact (image s).mp ⟨i, by omega, eq⟩
      · intro present
        obtain ⟨i, hi, eq⟩ := (image s).mpr present
        exact ⟨i, by omega, eq⟩
    · let g (i : Nat) := if i = e then u d else f i
      have fresh : ∀ i, i < e → f i ≠ u d := fun i hi h => seen ⟨i, hi, h⟩
      refine ⟨e+1, by omega, g, ?_, ?_⟩
      · intro i hi j hj ne
        unfold g
        split <;> split
        · omega
        · exact (fresh j (by omega)).symm
        · exact fresh i (by omega)
        · exact sep _ (by omega) _ (by omega) ne
      · intro s
        constructor
        · rintro ⟨i, hi, eq⟩
          by_cases same : i = d
          · subst i
            exact ⟨e, by omega, (show g e = u d by simp [g]).trans eq⟩
          · obtain ⟨j, hj, val⟩ := (image s).mp ⟨i, by omega, eq⟩
            exact ⟨j, by omega, (show g j = f j from if_neg (by omega)).trans val⟩
        · rintro ⟨i, hi, eq⟩
          unfold g at eq
          split at eq
          · exact ⟨d, by omega, eq⟩
          · obtain ⟨j, hj, val⟩ := (image s).mpr ⟨i, by omega, eq⟩
            exact ⟨j, by omega, val⟩
theorem orbit_counts (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K)
    (d : Nat) (hc : Counts l A d) :
    ∃ e, e ≤ d ∧ Counts l (orbit l A Q c) e := by
  obtain ⟨ev, _, listed⟩ := hc
  obtain ⟨e, le, f, sep, image⟩ :=
    compress d (fun i => orbitValue l.length c (ev i))
  refine ⟨e, le, f, sep, ?_⟩
  intro s
  rw [orbit_root_iff l nd full A ha cover Q hQ c s, ← image s]
  constructor
  · rintro ⟨r, hr, eq⟩
    obtain ⟨i, hi, val⟩ := (listed r).mp hr
    exact ⟨i, hi, (congrArg (orbitValue l.length c) val).trans eq⟩
  · rintro ⟨i, hi, val⟩
    exact ⟨ev i, (listed _).mpr ⟨i, hi, rfl⟩, val⟩
theorem orbit_counts_equal (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K)
    (d : Nat) (hc : Counts l A d)
    (sep : ∀ r s, Root l A r → Root l A s →
      orbitValue l.length c r = orbitValue l.length c s → r = s) :
    Counts l (orbit l A Q c) d := by
  obtain ⟨ev, dist, listed⟩ := hc
  have valid : ∀ i, i < d → Root l A (ev i) := fun i hi => (listed _).mpr ⟨i, hi, rfl⟩
  refine ⟨fun i => orbitValue l.length c (ev i), ?_, ?_⟩
  · intro i hi j hj ne eq
    exact dist i hi j hj ne (sep _ _ (valid _ hi) (valid _ hj) eq)
  · intro s
    rw [orbit_root_iff l nd full A ha cover Q hQ c s]
    constructor
    · rintro ⟨r, hr, eq⟩
      obtain ⟨i, hi, val⟩ := (listed r).mp hr
      exact ⟨i, hi, (congrArg (orbitValue l.length c) val).trans eq⟩
    · rintro ⟨i, hi, val⟩
      exact ⟨ev i, valid _ hi, val⟩
private theorem prefix_bound (n m : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < n → f i < m)
    (inj : ∀ i, i < n → ∀ j, j < n → i ≠ j → f i ≠ f j) : n ≤ m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    have hm := bound 0 (by omega)
    let g := fun i => if f (i+1) < f 0 then f (i+1) else f (i+1)-1
    have nz : ∀ i, i < n → f (i+1) ≠ f 0 :=
      fun i hi => inj (i+1) (by omega) 0 (by omega) (by omega)
    have smaller : n ≤ m-1 := by
      apply ih (m-1) g
      · intro i hi
        have e := bound (i+1) (by omega)
        have h := nz i hi
        unfold g
        split <;> omega
      · intro i hi j hj ne
        have ni := nz i hi
        have nj := nz j hj
        have h := inj (i+1) (by omega) (j+1) (by omega) (by omega)
        unfold g
        split <;> split <;> omega
    omega
theorem orbit_counts_le (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K)
    (d e : Nat) (hc : Counts l A d) (hy : Counts l (orbit l A Q c) e) : e ≤ d := by
  obtain ⟨u, _, old⟩ := hc
  obtain ⟨v, distinct, new⟩ := hy
  have select : ∀ i, ∃ j, i < e → j < d ∧ orbitValue l.length c (u j) = v i := by
    intro i
    by_cases hi : i < e
    · have h := (new (v i)).mpr ⟨i, hi, rfl⟩
      obtain ⟨r, hr, val⟩ := (orbit_root_iff l nd full A ha cover Q hQ c _).mp h
      obtain ⟨j, hj, eq⟩ := (old r).mp hr
      exact ⟨j, fun _ => ⟨hj, (congrArg (orbitValue l.length c) eq).trans val⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  let idx := fun i => Classical.choose (select i)
  have spec : ∀ i, i < e → idx i < d ∧ orbitValue l.length c (u (idx i)) = v i :=
    fun i => Classical.choose_spec (select i)
  refine prefix_bound e d idx (fun i hi => (spec i hi).1) ?_
  intro i hi j hj ne same
  apply distinct i hi j hj ne
  rw [← (spec i hi).2, ← (spec j hj).2, same]
theorem orbit_cover (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K) :
    SpectralCover l (orbit l A Q c) := by
  intro y ny
  have nz' := invert_nonzero l nd full Q (transposeM Q) Q hQ.2 y ny
  obtain ⟨r, x, hx, pair⟩ := cover _ nz'
  refine ⟨orbitValue l.length c r, actRows l Q x,
    push_eigen l nd full A Q hQ c r x hx, ?_⟩
  rw [pair_transpose]
  exact pair
omit [DecidableEq I] in
theorem cover_D (l : List I) (A : Mat I K) (cover : SpectralCover l A) (s : K) :
    SpectralCover (lift l) (D A s) := by
  intro y ny
  by_cases hn : y none ≠ 0
  · let x : Option I → K
      | none => 1
      | some _ => 0
    refine ⟨s, x, ?_, ?_⟩
    · intro a
      unfold mv
      rw [split_total]
      cases a with
      | none =>
        change s * 1 + total l (fun _ => (0 : K) * 0) = s * 1
        rw [total_zero l _ (fun _ _ => mrz _), arz]
      | some i =>
        change 0 * (1 : K) + total l (fun j => A i j * 0) = s * 0
        rw [total_zero l _ (fun _ _ => mrz _), mlz, arz, mrz]
    · rw [split_total]
      change 1 * y none + total l (fun i => 0 * y (some i)) ≠ 0
      rw [total_zero l _ (fun _ _ => mlz _), arz, mlo]
      exact hn
  · have old : ∃ i, y (some i) ≠ 0 := by
      obtain ⟨a, ha⟩ := ny
      cases a with
      | none => exact False.elim (hn ha)
      | some i => exact ⟨i, ha⟩
    obtain ⟨r, x, hx, pair⟩ := cover (fun i => y (some i)) old
    let z : Option I → K
      | none => 0
      | some i => x i
    refine ⟨r, z, ?_, ?_⟩
    · intro a
      unfold mv
      rw [split_total]
      cases a with
      | none =>
        change s * 0 + total l (fun i => 0 * x i) = r * 0
        rw [total_zero l _ (fun _ _ => mlz _), arz, mrz, mrz]
      | some i =>
        change 0 * (0 : K) + total l (fun j => A i j * x j) = r * x i
        rw [mrz, alz]
        exact hx i
    · rw [split_total]
      change 0 * y none + total l (fun i => x i * y (some i)) ≠ 0
      rw [mlz, alz]
      exact pair
private theorem orbit_identity_l (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A B : Mat I K) : mm l (mpow l A 0) B = B := by
  funext i j
  exact congrFun (act_one l nd full A (fun k => B k j)) i
omit [Neg K] [Scalar K] in
private theorem transpose_identity (l : List I) (A : Mat I K) :
    transposeM (mpow l A 0) = mpow l A 0 := by
  funext i j
  by_cases h : i = j
  · subst j; rfl
  · simp [transposeM, mpow, h, Ne.symm h]
theorem orthogonal_identity (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) : Orthogonal l (mpow l A 0) := by
  unfold Orthogonal
  rw [transpose_identity, orbit_identity_l l nd full]
  exact ⟨rfl, rfl⟩
theorem orbit_at_zero (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I K) : orbit l A (mpow l A 0) (fun _ => 0) = A := by
  have hz : addM A (combo (List.range l.length) (mpow l A) (fun _ => 0)) = A := by
    funext i j
    unfold addM combo
    rw [total_zero _ _ (fun _ _ => mlz _), arz]
  rw [orbit, hz, transpose_identity, orbit_identity_l l nd full]
  funext i j
  exact unit_mv l nd A i j (full j)
theorem orbit_bound (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (count : Mat I K → Nat) (actual : ∀ X, GraphSym X → Counts l X (count X))
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K) :
    GraphSym (orbit l A Q c) ∧ count (orbit l A Q c) ≤ count A := by
  have sy := orbit_sym l nd full A ha Q c
  exact ⟨sy, orbit_counts_le l nd full A ha cover Q hQ c _ _
    (actual A ha) (actual _ sy)⟩
end Augment
end
section
namespace NG.Release
open Augment
variable {I J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq I] [DecidableEq J]
def OrbitCharts (l : List J) (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K]
    [Scalar K] : Prop :=
  ∀ H : J → J → Prop, (∀ i j, H i j → H j i) →
    ∀ X : Mat J K, GraphSym X → off H X →
    ∀ S, IsRightInverse l H X S →
    ∃ (V W : Type) (zv : Zero V) (av : Add V) (nv : Neg V)
      (zw : Zero W) (aw : Add W) (lw : LE W)
      (Q : V → Mat J K) (c : V → Nat → K),
      letI := zv
      letI := av
      letI := nv
      letI := zw
      letI := aw
      letI := lw
      Nonempty (Chart l H X S (fun x => orbit l X (Q x) (c x)) W) ∧
        ∀ x, Orthogonal l (Q x)
theorem charts_of_orbit (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (d : Mat J K → Nat) (actual : ∀ X, GraphSym X → Counts l X (d X))
    (spectral : ∀ X : Mat J K, GraphSym X → SpectralCover l X)
    (smooth : OrbitCharts l K) : HasCharts l d := by
  intro H symH X sym blank S right
  obtain ⟨V,W,zv,av,nv,zw,aw,lw,Q,c,chart,orth⟩ := smooth H symH X sym blank S right
  exact ⟨V,W,zv,av,nv,zw,aw,lw,fun x => orbit l X (Q x) (c x),chart,
    fun x => orbit_bound l nd full d actual X sym (spectral X sym) (Q x) (orth x) (c x)⟩
def Valid (l : List J) (G : J → J → Prop) (X : Mat J K) :=
  exactGraph G X ∧ RelativeSMP l G X
def Infimum (l : List J) (G : J → J → Prop) (d : Mat J K → Nat) (q : Nat) :=
  (∀ X, Valid l G X → q ≤ d X) ∧
  ∀ a, (∀ X, Valid l G X → a ≤ d X) → a ≤ q
theorem existsValid (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : J → J → Prop) (sym : ∀ i j, G i j → G j i)
    (d : Mat J K → Nat) (build : HasCharts l d) :
    ∃ X : Mat J K, Valid l G X := by
  obtain ⟨A,sa,zero,sm⟩ := diagonalSeed (K := K) l nd full
  have h : SMP l A := subSMP l _ _ A sm (fun _ _ _ e => False.elim e)
  obtain ⟨B,hb,sb,_⟩ :=
    arbitrarySupergraph l nd full G sym d build A sa (fun i j ne _ => zero i j ne) h
  exact ⟨B,hb,sb⟩
omit [Neg K] [Scalar K] in
theorem attains (l : List J) (G : J → J → Prop) (d : Mat J K → Nat)
    (q : Nat) (h : Infimum l G d q) :
    ∃ X, Valid l G X ∧ d X = q := by
  apply Classical.byContradiction
  intro no
  have b : q+1 ≤ q := by
    apply h.2
    intro X hx
    have a := h.1 X hx
    have ne : d X ≠ q := fun e => no ⟨X,hx,e⟩
    omega
  omega
theorem comparison (l : List I) (m : Nat) (u : Enumeration l m) (pos : Positive l K)
    (G : I → I → Prop) (d : Mat I K → Nat) (actual : ∀ X, GraphSym X → Counts l X (d X))
    (q qM : Nat) (lower : ∀ X, exactGraph G X → q ≤ d X) (h : Infimum l G d qM) :
    q + (m - qM) ≤ m := by
  obtain ⟨X,hx,rfl⟩ := attains l G d qM h
  have a := lower X hx.1
  have b := count_le l m u pos X hx.1.1 _ (actual X hx.1.1)
  omega
theorem H3_of_orbit (l : List I) (m : Nat) (u : Enumeration l m) (pos : Positive l K)
    (G : I → I → Prop) (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬ G i i)
    (T : I → Prop)
    (d : Mat I K → Nat) (actual : ∀ X, GraphSym X → Counts l X (d X))
    (dB : Mat (Option I) K → Nat)
    (actualB : ∀ X, GraphSym X → Counts (lift l) X (dB X))
    (evalB : ∀ X c, GraphSym X → Counts (lift l) X c → dB X = c)
    (spectral : ∀ X : Mat (Option I) K, GraphSym X → SpectralCover (lift l) X)
    (smooth : OrbitCharts (lift l) K)
    (a b : Nat) (ha : Infimum l G d a)
    (hb : Infimum (lift l) (extended G T) dB b) :
    m - a ≤ m + 1 - b ∧
    (m - a = m + 1 - b → ∀ t : Nat, ∀ g : Fin t → Option I,
      (∀ i j, g i = g j → i = j) →
      (∀ i, extended G T none (g i) ∧
        ∃ w, extended G T none w ∧ extended G T (g i) w) → t ≤ m + 1 - b) := by
  obtain ⟨A,⟨hA,sm⟩,rfl⟩ := attains l G d a ha
  have build := charts_of_orbit (lift l) (lift_nd l u.nd) (lift_full l u.full)
    dB actualB spectral smooth
  have step := charts_step l u.nd u.full G sym T dB build
  exact vertexLaw l m u pos G loopless T A (d A) ⟨hA,sm,actual A hA.1⟩
    dB evalB step b (fun B g r => hb.1 B ⟨g,r⟩)
end NG.Release
end
section
namespace Augment
open Scalar
variable {E J K : Type} [Zero E] [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
structure JetLaws (Jet : (E → K) → (E → K) → Prop) : Prop where
  const : ∀ c : K, Jet (fun _ => c) (fun _ => 0)
  add : ∀ {f g df dg : E → K}, Jet f df → Jet g dg →
    Jet (fun x => f x + g x) (fun h => df h + dg h)
  mul : ∀ {f g df dg : E → K}, Jet f df → Jet g dg →
    Jet (fun x => f x * g x) (fun h => df h * g 0 + f 0 * dg h)
omit [One K] [Neg K] [Scalar K] in
theorem jet_total {Jet : (E → K) → (E → K) → Prop} (laws : JetLaws Jet)
    (l : List J) (f df : J → E → K) (step : ∀ i, Jet (f i) (df i)) :
    Jet (fun x => total l (fun i => f i x)) (fun h => total l (fun i => df i h)) := by
  induction l with
  | nil => exact laws.const 0
  | cons i l ih => exact laws.add (step i) ih
theorem jet_mm {Jet : (E → K) → (E → K) → Prop} (laws : JetLaws Jet)
    (l : List J) (A dA B dB : E → Mat J K)
    (ha : ∀ i j, Jet (fun x => A x i j) (fun h => dA h i j))
    (hb : ∀ i j, Jet (fun x => B x i j) (fun h => dB h i j)) :
    ∀ i j, Jet (fun x => mm l (A x) (B x) i j)
      (fun h => addM (mm l (dA h) (B 0)) (mm l (A 0) (dB h)) i j) := by
  intro i j
  have d := jet_total laws l
    (fun k x => A x i k * B x k j)
    (fun k h => dA h i k * B 0 k j + A 0 i k * dB h k j)
    (fun k => laws.mul (ha i k) (hb k j))
  have eq :
      (fun h => total l (fun k => dA h i k * B 0 k j + A 0 i k * dB h k j)) =
      (fun h => addM (mm l (dA h) (B 0)) (mm l (A 0) (dB h)) i j) := by
    funext h
    exact total_add l (fun k => dA h i k * B 0 k j) (fun k => A 0 i k * dB h k j)
  rw [eq] at d
  exact d
theorem jet_skew_term (l : List J) (X Z : Mat J K) (hz : Skew Z) (i j : J) :
    mm l X (transposeM Z) i j = -(mm l X Z i j) := by
  unfold mm
  rw [← total_neg]
  apply total_eq
  intro k _
  unfold transposeM
  rw [hz j k, mnr]
variable [DecidableEq J]
theorem jet_id_left (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (X Y : Mat J K) : mm l (mpow l X 0) Y = Y := by
  funext i j
  unfold mm
  rw [total_single l nd _ i (full i)]
  · simp [mpow,mlo]
  · intro u _ ne
    simp [mpow,ne.symm,mlz]
theorem jet_id_right (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (X Y : Mat J K) : mm l Y (mpow l X 0) = Y := by
  funext i j
  exact unit_mv l nd Y i j (full j)
omit [Neg K] [Scalar K] in
theorem jet_id_transpose (l : List J) (X : Mat J K) :
    transposeM (mpow l X 0) = mpow l X 0 := by
  funext i j
  unfold transposeM
  by_cases e : i = j
  · subst i; rfl
  · simp [mpow,e,Ne.symm e]
theorem jet_poly_zero (l : List J) (X : Mat J K) (p : Nat → K)
    (h : ∀ k, p k = 0) :
    addM X (combo (List.range l.length) (mpow l X) p) = X := by
  funext i j
  unfold addM combo
  rw [total_zero,arz]
  intro k _
  rw [h, mlz]
theorem orbit_jet_zero (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (X Q : Mat J K) (p : Nat → K) (q0 : Q = mpow l X 0) (p0 : ∀ k, p k = 0) :
    orbit l X Q p = X := by
  unfold orbit
  rw [jet_poly_zero _ _ _ p0,q0,jet_id_transpose,jet_id_left l nd full,jet_id_right l nd full]
theorem jet_poly {Jet : (E → K) → (E → K) → Prop} (laws : JetLaws Jet)
    (l : List J) (X : Mat J K) (P : E → Param J K)
    (dp : ∀ k, Jet (fun x => (P x).2 k) (fun h => (P h).2 k)) :
    ∀ i j, Jet (fun x => addM X (combo (List.range l.length) (mpow l X) (P x).2) i j)
      (fun h => combo (List.range l.length) (mpow l X) (P h).2 i j) := by
  intro i j
  have line (k : Nat) :
      Jet (fun x => (P x).2 k * mpow l X k i j)
        (fun h => (P h).2 k * mpow l X k i j) := by
    have d := laws.mul (dp k) (laws.const (mpow l X k i j))
    simp only [mrz,arz] at d
    exact d
  have h := jet_total laws (List.range l.length)
    (fun k x => (P x).2 k * mpow l X k i j)
    (fun k x => (P x).2 k * mpow l X k i j) line
  have d := laws.add (laws.const (X i j)) h
  simp only [alz] at d
  exact d
theorem orbit_jet (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l) (X : Mat J K)
    (Jet : (E → K) → (E → K) → Prop) (laws : JetLaws Jet)
    (P : E → Param J K) (p0 : ∀ k, (P 0).2 k = 0)
    (dp : ∀ k, Jet (fun x => (P x).2 k) (fun h => (P h).2 k))
    (Q : E → Mat J K) (q0 : Q 0 = mpow l X 0)
    (dq : ∀ i j, Jet (fun x => Q x i j) (fun h => (P h).1.val i j)) :
    ∀ i j, Jet (fun x => orbit l X (Q x) (P x).2 i j)
      (fun h => derivative l X (P h) i j) := by
  let Z := fun h => (P h).1.val
  let C := fun h => combo (List.range l.length) (mpow l X) (P h).2
  let B := fun h => addM X (C h)
  have b0 : B 0 = X := jet_poly_zero l X (P 0).2 p0
  have db := jet_poly laws l X P dp
  have left := jet_mm laws l Q Z B C dq db
  let A := fun x => mm l (Q x) (B x)
  let dA := fun h => addM (mm l (Z h) (B 0)) (mm l (Q 0) (C h))
  have da0 : A 0 = X := by
    unfold A
    rw [q0,b0,jet_id_left l nd full]
  have tp : ∀ i j, Jet (fun x => transposeM (Q x) i j) (fun h => transposeM (Z h) i j) :=
    fun i j => dq j i
  have d := jet_mm laws l A dA (fun x => transposeM (Q x)) (fun h => transposeM (Z h)) left tp
  intro i j
  have e :
      (fun h => addM (mm l (dA h) (transposeM (Q 0)))
        (mm l (A 0) (transposeM (Z h))) i j) =
      (fun h => derivative l X (P h) i j) := by
    funext h
    unfold dA
    rw [da0,b0,q0,jet_id_transpose,jet_id_left l nd full,jet_id_right l nd full]
    change (mm l (Z h) X i j + C h i j) + mm l X (transposeM (Z h)) i j =
      (mm l (Z h) X i j + -(mm l X (Z h) i j)) + C h i j
    rw [jet_skew_term l X (Z h) (P h).1.property,aas,acm (C h i j),← aas]
  rw [← e]
  exact d i j
end Augment
end
section
namespace NG.Release
open Augment NG.Local
variable {J K E R : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [DecidableEq J] [Zero E] [Add E] [Neg E] [Zero R] [Add R] [LE R]
structure Calculus (l : List J) (H : J → J → Prop) (K E R : Type)
    [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
    [Zero E] [Add E] [Neg E] [Zero R] [Add R] [LE R] where
  n : E → R
  order : Radii R
  norm : NormLaws n
  N : (E → Prop) → Prop
  C : (E → K) → Prop
  nh : NearLaws 0 N C
  put : E → Mat J K
  sym : ∀ h, GraphSym (put h)
  read : Mat J K → E
  readZero : ∀ M, off H M → read M = 0
  proj : ∀ M h, (∀ i j, i ≠ j → ¬ H i j → M i j = put h i j) → read M = h
  coord : ∀ M t, GraphSym M → read M = t → ∀ i j, i ≠ j → ¬ H i j → M i j = put t i j
  axis : ∀ r, ¬r ≤ 0 → ∀ i j, i ≠ j → ¬H i j → ∃ t, n t + n t ≤ r ∧
    put t i j ≠ 0 ∧ ∀ a b, a ≠ b → ¬H a b → put t a b ≠ 0 →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i)
  op : E → K → E → E
  origin : op 0 1 0 = 0
  section_lin : ∀ x c y, put (op x c y) = matrixMix (put x) c (put y)
  Jet : (E → K) → (E → K) → Prop
  laws : JetLaws Jet
  lin : ∀ f, Linear op f → Jet f f
  continuous : ∀ f g, Jet f g → C f
  planeRotation : ∀ A : E → {M : Mat J K // Skew M},
    (∀ i j, Linear op (fun x => (A x).val i j)) →
    ∃ Q : E → Mat J K, (∀ x, Orthogonal l (Q x)) ∧
      (∀ X : Mat J K, Q 0 = mpow l X 0) ∧
      ∀ i j, Jet (fun x => Q x i j) (fun x => (A x).val i j)
  approximation : ∀ B D : E → Mat J K,
    (∀ i j, Jet (fun x => B x i j) (fun x => D x i j)) →
    ∀ p : E → Prop, N p → ∃ r : R, ¬r ≤ 0 ∧
      (∀ x, n x ≤ r → p x) ∧
      ∀ x h, n x ≤ r → n (x+h) ≤ r →
        let z := n (read (B (x+h)) + -(read (B x) + read (D h)))
        z + z + z ≤ n h
  extreme : ∀ B D : E → Mat J K,
    (∀ i j, Jet (fun x => B x i j) (fun x => D x i j)) →
    ∀ r, ¬r ≤ 0 → Extreme n (fun x => read (B x)) r
def Coordinates (l : List J) (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K]
    [Scalar K] :=
  ∀ H : J → J → Prop, (∀ i j, H i j → H j i) →
    ∃ (V W : Type) (zv : Zero V) (av : Add V) (nv : Neg V)
      (zw : Zero W) (aw : Add W) (lw : LE W),
      letI := zv
      letI := av
      letI := nv
      letI := zw
      letI := aw
      letI := lw
      Nonempty (Calculus l H K V W)
theorem orbitCharts (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (space : Coordinates l K) : OrbitCharts l K := by
  intro H symH X sym blank S right
  obtain ⟨V,W,zv,av,nv,zw,aw,lw,⟨U⟩⟩ := space H symH
  letI := zv
  letI := av
  letI := nv
  letI := zw
  letI := aw
  letI := lw
  let P := fun x => S (U.put x)
  have lm (x c y) : P (U.op x c y) = mix (P x) c (P y) := by
    dsimp only [P]
    rw [U.section_lin, right.linear]
  have ks (i j : J) : Linear U.op (fun x => (P x).1.val i j) := by
    intro x c y
    dsimp only
    rw [lm]
    rfl
  have coeff (k : Nat) : Linear U.op (fun x => (P x).2 k) := by
    intro x c y
    dsimp only
    rw [lm]
    rfl
  have p0 (k : Nat) : (P 0).2 k = 0 := by
    have h : (P (U.op 0 1 0)).2 k = (P 0).2 k + 1 * (P 0).2 k := coeff k 0 1 0
    rw [U.origin, mlo] at h
    exact add_cancel _ _ 0 (h.symm.trans (Scalar.arz _).symm)
  obtain ⟨Q,orth,q0,dq⟩ := U.planeRotation (fun x => (P x).1) ks
  let B := fun x => orbit l X (Q x) (P x).2
  let L := fun x => derivative l X (P x)
  have dB : ∀ i j, U.Jet (fun x => B x i j) (fun h => L h i j) :=
    orbit_jet l nd full X U.Jet U.laws P p0 (fun k => U.lin _ (coeff k)) Q (q0 X) dq
  have b0 : B 0 = X := by
    dsimp only [B]
    rw [q0 X, show (P 0).2 = (fun _ => 0) from funext p0, orbit_at_zero l nd full]
  refine ⟨V,W,zv,av,nv,zw,aw,lw,Q,fun x => (P x).2,?_,orth⟩
  exact ⟨{
    n := U.n, order := U.order, norm := U.norm, N := U.N, C := U.C,
    nh := U.nh, cont := fun i j => U.continuous _ _ (dB i j), base := b0,
    put := U.put, sym := U.sym, read := U.read, readZero := U.readZero, proj := U.proj,
    coord := U.coord, jets := U.approximation B L dB,
    minimum := U.extreme B L dB, axis := U.axis }⟩
end NG.Release
end
section
namespace Augment
private theorem listIndices {I : Type} (l : List I) (nd : l.Nodup) (default : I) :
    ∃ ni : Nat → I,
      (∀ a, a ∈ l ↔ ∃ i, i < l.length ∧ ni i = a) ∧
      (∀ i, i < l.length → ∀ j, j < l.length → ni i = ni j → i = j) := by
  induction l with
  | nil => exact ⟨fun _ => default, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨p, image, inj⟩ := ih nd'
    let f : Nat → I
      | 0 => a
      | i+1 => p i
    have ne : ∀ i, i < l.length → p i ≠ a :=
      fun i hi eq => fresh ((image a).mpr ⟨i, hi, eq⟩)
    refine ⟨f, ?_, ?_⟩
    · intro b
      rw [List.mem_cons, List.length_cons]
      constructor
      · rintro (eq | mem)
        · exact ⟨0, by omega, eq.symm⟩
        · obtain ⟨i, hi, val⟩ := (image b).mp mem
          exact ⟨i+1, by omega, val⟩
      · rintro ⟨i, hi, val⟩
        cases i with
        | zero => exact Or.inl val.symm
        | succ i => exact Or.inr ((image b).mpr ⟨i, by omega, val⟩)
    · intro i hi j hj eq
      rw [List.length_cons] at hi hj
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact False.elim (ne j (by omega) eq.symm)
      | succ i =>
        cases j with
        | zero => exact False.elim (ne i (by omega) eq)
        | succ j => exact congrArg Nat.succ (inj i (by omega) j (by omega) eq)
private theorem finiteInj (n m : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < n → f i < m)
    (inj : ∀ i, i < n → ∀ j, j < n → i ≠ j → f i ≠ f j) : n ≤ m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    have hm := bound 0 (by omega)
    let g := fun i => if f (i+1) < f 0 then f (i+1) else f (i+1)-1
    have nz : ∀ i, i < n → f (i+1) ≠ f 0 :=
      fun i hi => inj (i+1) (by omega) 0 (by omega) (by omega)
    have smaller : n ≤ m-1 := by
      apply ih (m-1) g
      · intro i hi
        have e := bound (i+1) (by omega)
        have h := nz i hi
        unfold g
        split <;> omega
      · intro i hi j hj ne
        have ni := nz i hi
        have nj := nz j hj
        have h := inj (i+1) (by omega) (j+1) (by omega) (by omega)
        unfold g
        split <;> split <;> omega
    omega
variable {I K : Type} [Zero K] [Add K] [Mul K]
private theorem counts_compare (l : List I) (A : Mat I K) (d e : Nat)
    (hd : Counts l A d) (he : Counts l A e) : d ≤ e := by
  obtain ⟨u, du, lu⟩ := hd
  obtain ⟨v, _, lv⟩ := he
  have matchAt : ∀ i, ∃ j, i < d → j < e ∧ v j = u i := by
    intro i
    by_cases hi : i < d
    · obtain ⟨j, hj⟩ := (lv (u i)).mp ((lu _).mpr ⟨i, hi, rfl⟩)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  let f := fun i => Classical.choose (matchAt i)
  have spec : ∀ i, i < d → f i < e ∧ v (f i) = u i :=
    fun i => Classical.choose_spec (matchAt i)
  refine finiteInj d e f (fun i hi => (spec i hi).1) ?_
  intro i hi j hj ne eq
  apply du i hi j hj ne
  rw [← (spec i hi).2, ← (spec j hj).2, eq]
theorem counts_unique (l : List I) (A : Mat I K) (d e : Nat)
    (hd : Counts l A d) (he : Counts l A e) : d = e :=
  Nat.le_antisymm (counts_compare l A d e hd he) (counts_compare l A e d he hd)
noncomputable def rootNumber (l : List I) (A : Mat I K) : Nat := by
  classical
  exact if h : ∃ d, Counts l A d then Classical.choose h else 0
theorem rootNumber_eq (l : List I) (A : Mat I K) (d : Nat)
    (hd : Counts l A d) : rootNumber l A = d := by
  have h : ∃ e, Counts l A e := ⟨d, hd⟩
  unfold rootNumber
  rw [dif_pos h]
  exact counts_unique l A _ _ (Classical.choose_spec h) hd
private theorem growRoots (l : List I) (A : Mat I K) (m : Nat)
    (bad : ¬ ∃ d, d ≤ m ∧ Counts l A d) :
    ∀ d, d ≤ m+1 → ∃ ev : Nat → K,
      (∀ i, i < d → ∀ j, j < d → i ≠ j → ev i ≠ ev j) ∧
      (∀ i, i < d → Root l A (ev i)) := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨fun _ => 0, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
  | succ d ih =>
    intro size
    obtain ⟨ev, distinct, roots⟩ := ih (by omega)
    have more : ∃ s, Root l A s ∧ ∀ i, i < d → ev i ≠ s := by
      apply Classical.byContradiction
      intro none
      apply bad
      refine ⟨d, by omega, ev, distinct, fun s => ⟨?_, ?_⟩⟩
      · intro hs
        apply Classical.byContradiction
        intro absent
        exact none ⟨s, hs, fun i hi eq => absent ⟨i, hi, eq⟩⟩
      · rintro ⟨i, hi, eq⟩
        rw [← eq]
        exact roots _ hi
    obtain ⟨s, hs, new⟩ := more
    let f (i : Nat) := if i = d then s else ev i
    refine ⟨f, ?_, ?_⟩
    · intro i hi j hj ne
      unfold f
      split <;> split
      · omega
      · exact (new _ (by omega)).symm
      · exact new _ (by omega)
      · exact distinct _ (by omega) _ (by omega) ne
    · intro i hi
      unfold f
      split
      · exact hs
      · exact roots _ (by omega)
variable [One K] [Neg K] [Scalar K]
theorem counts_exist (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i*x i) ≠ 0)
    (A : Mat I K) (ha : GraphSym A) : ∃ d, d ≤ l.length ∧ Counts l A d := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨ev, dist, roots⟩ := growRoots l A l.length bad (l.length+1) (Nat.le_refl _)
  obtain ⟨_, _, a, _⟩ := roots 0 (by omega)
  obtain ⟨ni, image, inj⟩ := listIndices l nd a
  obtain ⟨i, hi, vis⟩ := projection_candidate l nd full positive l.length ni
    (fun b => (image b).mp (full b)) inj A ha (fun _ => False) 0 ni
    (fun _ h => False.elim (by omega)) (fun _ h => False.elim (by omega))
    (l.length+1) ev dist roots (by omega)
  obtain ⟨x, ex, nx⟩ := roots i hi
  obtain ⟨_, _, falseT, _⟩ := vis x ex nx
  exact falseT
theorem counts_rootNumber (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i*x i) ≠ 0)
    (A : Mat I K) (ha : GraphSym A) : Counts l A (rootNumber l A) := by
  obtain ⟨d, _, hd⟩ := counts_exist l nd full positive A ha
  rw [rootNumber_eq l A d hd]
  exact hd
theorem rootNumber_le (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i*x i) ≠ 0)
    (A : Mat I K) (ha : GraphSym A) : rootNumber l A ≤ l.length := by
  obtain ⟨d, bound, hd⟩ := counts_exist l nd full positive A ha
  rw [rootNumber_eq l A d hd]
  exact bound
theorem rootNumber_repeat (l : List I) (A : Mat I K) (s : K)
    (hc : Counts l A (rootNumber l A)) (root : Root l A s) :
    rootNumber (lift l) (D A s) = rootNumber l A :=
  rootNumber_eq _ _ _ (count_repeat l A s _ hc root)
theorem rootNumber_fresh (l : List I) (A : Mat I K) (s : K)
    (hc : Counts l A (rootNumber l A)) (new : ¬ Root l A s) :
    rootNumber (lift l) (D A s) = rootNumber l A + 1 :=
  rootNumber_eq _ _ _ (count_fresh l A s _ hc new)
theorem rootNumber_orbit [DecidableEq I]
    (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (positive : ∀ x : I → K, (∃ i, x i ≠ 0) → total l (fun i => x i*x i) ≠ 0)
    (A : Mat I K) (ha : GraphSym A) (cover : SpectralCover l A)
    (Q : Mat I K) (hQ : Orthogonal l Q) (c : Nat → K) :
    GraphSym (orbit l A Q c) ∧ rootNumber l (orbit l A Q c) ≤ rootNumber l A :=
  orbit_bound l nd full (rootNumber l) (counts_rootNumber l nd full positive) A ha cover Q hQ c
end Augment
end
section
namespace NG.Release
open Augment
variable {J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K] [DecidableEq J]
theorem attainedNat (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ b, P b ∧ ∀ a, P a → b ≤ a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : ∃ a, P a ∧ a < n
    · obtain ⟨a,pa,lt⟩ := low
      exact ih a lt pa
    · exact ⟨n,hn,fun a pa => Nat.le_of_not_lt fun lt => low ⟨a,pa,lt⟩⟩
omit [Neg K] [Scalar K] in
theorem min_exists (l : List J) (G : J → J → Prop) (d : Mat J K → Nat)
    (nonempty : ∃ X : Mat J K, Valid l G X) : ∃ b, Infimum l G d b := by
  obtain ⟨X,hx⟩ := nonempty
  obtain ⟨b,⟨B,hb,rfl⟩,le⟩ :=
    attainedNat (fun k => ∃ A, Valid l G A ∧ d A = k) (d X) ⟨X,hx,rfl⟩
  exact ⟨_,fun A ha => le (d A) ⟨A,ha,rfl⟩,fun _ lower => lower B hb⟩
noncomputable def minRoots (K : Type) [Zero K] [One K] [Add K] [Mul K]
    (l : List J) (G : J → J → Prop) : Nat := by
  classical
  exact if h : ∃ b, Infimum l G (rootNumber (K := K) l) b then Classical.choose h else 0
theorem min_correct (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (G : J → J → Prop) (sym : ∀ i j, G i j → G j i)
    (spectral : ∀ X : Mat J K, GraphSym X → SpectralCover l X)
    (pos : Positive l K) (smooth : OrbitCharts l K) :
    Infimum l G (rootNumber (K := K) l) (minRoots K l G) := by
  let d := rootNumber (K := K) l
  have build := charts_of_orbit l nd full d (counts_rootNumber l nd full pos) spectral smooth
  have witness := existsValid l nd full G sym d build
  have h := min_exists l G d witness
  unfold minRoots
  rw [dif_pos h]
  exact Classical.choose_spec h
noncomputable def saving (K : Type) [Zero K] [One K] [Add K] [Mul K]
    {n : Nat} (G : Fin n → Fin n → Prop) : Nat :=
  n - minRoots K (List.finRange n) G
end NG.Release
end
section
namespace NG.Release
open Augment Augment.Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem positive_of_cover (l : List I)
    (spectral : ∀ X : Mat I K, GraphSym X → SpectralCover l X) :
    Positive l K := by
  intro x hx sq
  obtain ⟨a, ha⟩ := hx
  let X : Mat I K := fun i j => x i * x j
  have sx : GraphSym X := fun _ _ => mcm _ _
  obtain ⟨r, y, hy, nonorth⟩ := spectral X sx x ⟨a, ha⟩
  let b := total l (fun i => y i * x i)
  have hb : b ≠ 0 := nonorth
  have row : ∀ i, x i * b = r * y i := by
    intro i
    rw [← hy i]
    unfold b
    rw [← total_mul]
    apply total_eq
    intro j _
    change x i * (y j * x j) = (x i * x j) * y j
    rw [mcm (y j) (x j), mas]
  have identity : b * total l (fun i => x i * x i) = r * b := by
    change b * total l (fun i => x i * x i) = r * total l (fun i => y i * x i)
    rw [← total_mul, ← total_mul]
    apply total_eq
    intro i _
    rw [← mas b, mcm b (x i), row, mas]
  rw [sq, mrz] at identity
  have hr : r = 0 := mul_cancel r 0 b hb (identity.symm.trans (mlz _).symm)
  have h := row a
  rw [hr, mlz] at h
  exact ha (mul_cancel _ _ b hb (h.trans (mlz _).symm))
theorem positive_drop (l : List I) (pos : Positive (lift l) K) :
    Positive l K := by
  intro x hx sq
  obtain ⟨i, hi⟩ := hx
  let y : Option I → K
    | none => 0
    | some j => x j
  apply pos y ⟨some i, hi⟩
  rw [split_total]
  change 0 * (0 : K) + total l (fun j => x j * x j) = 0
  rw [mrz, alz, sq]
end NG.Release
end
section
namespace NG.Release
open Augment Augment.Scalar
variable {J K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem perm_total (l t : List J) (p : l.Perm t) :
    total (K := K) l = total t := by
  funext f
  induction p with
  | nil => rfl
  | cons i _ ih => rw [total, total, ih]
  | swap i j l =>
    simp only [total]
    rw [← aas, acm (f j) (f i), aas]
  | trans _ _ ih jh => exact ih.trans jh
theorem perm_mm (l t : List J) (p : l.Perm t) :
    mm (K := K) l = mm t := by
  unfold mm
  rw [perm_total l t p]
theorem perm_mv (l t : List J) (p : l.Perm t) :
    mv (K := K) l = mv t := by
  unfold mv
  rw [perm_total l t p]
theorem perm_trm (l t : List J) (p : l.Perm t) :
    trm (K := K) l = trm t := by
  unfold trm
  rw [perm_total l t p, perm_mm l t p]
theorem perm_counts (l t : List J) (p : l.Perm t) (A : Mat J K) (d : Nat) :
    Counts l A d ↔ Counts t A d := by
  unfold Counts Root Eigen
  rw [perm_mv l t p]
theorem perm_rootNumber (l t : List J) (p : l.Perm t) :
    rootNumber (K := K) l = rootNumber t := by
  funext A
  by_cases h : ∃ d, Counts l A d
  · obtain ⟨d, hd⟩ := h
    exact (rootNumber_eq l A d hd).trans
      (rootNumber_eq t A d ((perm_counts l t p A d).mp hd)).symm
  · have h' : ¬ ∃ d, Counts t A d := by
      rintro ⟨d, hd⟩
      exact h ⟨d, (perm_counts l t p A d).mpr hd⟩
    unfold rootNumber
    rw [dif_neg h, dif_neg h']
variable [DecidableEq J]
theorem perm_mpow (l t : List J) (p : l.Perm t) :
    mpow (K := K) l = mpow t := by
  funext A k
  induction k with
  | zero => rfl
  | succ k ih => rw [mpow, mpow, perm_mm l t p, ih]
theorem perm_smp (l t : List J) (p : l.Perm t) (G : J → J → Prop) :
    RelativeSMP (K := K) l G = RelativeSMP t G := by
  unfold RelativeSMP Comm TraceTest
  rw [perm_mm l t p, perm_trm l t p, perm_mpow l t p, p.length_eq]
theorem perm_valid (l t : List J) (p : l.Perm t) (G : J → J → Prop) :
    Valid (K := K) l G = Valid t G := by
  unfold Valid
  rw [perm_smp l t p G]
theorem perm_inf (l t : List J) (p : l.Perm t) (G : J → J → Prop) (q : Nat) :
    Infimum l G (rootNumber (K := K) l) q ↔ Infimum t G (rootNumber (K := K) t) q := by
  unfold Infimum
  rw [perm_rootNumber l t p, perm_valid l t p G]
end NG.Release
end
section
namespace NG.Release
open Augment
variable {I J K L : Type}
def reindex (i : I → J) (X : J → J → L) : I → I → L :=
  fun a b => X (i a) (i b)
theorem reindex_inverse (i : I → J) (j : J → I) (ji : ∀ a, j (i a) = a)
    (X : I → I → L) : reindex i (reindex j X) = X := by
  funext a b
  simp only [reindex, ji]
theorem map_inverse (l : List I) (i : I → J) (j : J → I) (ji : ∀ a, j (i a) = a) :
    (l.map i).map j = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, ji, ih]
variable [Zero K] [Add K] [Mul K]
theorem transport_mm (l : List I) (i : I → J) (A B : Mat J K) :
    mm l (reindex i A) (reindex i B) = reindex i (mm (l.map i) A B) := by
  funext a b
  exact (total_map l i (fun k => A (i a) k * B k (i b))).symm
theorem transport_trm (l : List I) (i : I → J) (A B : Mat J K) :
    trm l (reindex i A) (reindex i B) = trm (l.map i) A B := by
  unfold trm
  rw [transport_mm, total_map]
  rfl
theorem transport_mv (l : List I) (i : I → J) (A : Mat J K) (x : J → K) (a : I) :
    mv l (reindex i A) a (fun b => x (i b)) = mv (l.map i) A (i a) x :=
  (total_map l i (fun b => A (i a) b * x b)).symm
private theorem root_pull (l : List I) (i : I → J) (j : J → I)
    (ij : ∀ b, i (j b) = b) (A : Mat J K) (r : K)
    (h : Root (l.map i) A r) : Root l (reindex i A) r := by
  obtain ⟨x, hx, b, hb⟩ := h
  refine ⟨fun a => x (i a), ?_, j b, ?_⟩
  · intro a
    exact (transport_mv l i A x a).trans (hx (i a))
  · change x (i (j b)) ≠ 0
    rw [ij]
    exact hb
theorem transport_root (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b) (A : Mat J K) (r : K) :
    Root l (reindex i A) r ↔ Root (l.map i) A r := by
  refine ⟨?_, root_pull l i j ij A r⟩
  intro h
  have hp := root_pull (l.map i) j i ji (reindex i A) r
  rw [map_inverse l i j ji, reindex_inverse j i ij] at hp
  exact hp h
theorem transport_counts (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b) (A : Mat J K) (d : Nat) :
    Counts l (reindex i A) d ↔ Counts (l.map i) A d := by
  constructor
  · rintro ⟨ev, distinct, list⟩
    exact ⟨ev, distinct, fun r => (transport_root l i j ji ij A r).symm.trans (list r)⟩
  · rintro ⟨ev, distinct, list⟩
    exact ⟨ev, distinct, fun r => (transport_root l i j ji ij A r).trans (list r)⟩
theorem transport_rootNumber (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b) (A : Mat J K) :
    rootNumber l (reindex i A) = rootNumber (l.map i) A := by
  classical
  by_cases h : ∃ d, Counts (l.map i) A d
  · obtain ⟨d, hd⟩ := h
    rw [rootNumber_eq _ _ _ ((transport_counts l i j ji ij A d).mpr hd),
      rootNumber_eq _ _ _ hd]
  · have hn : ¬ ∃ d, Counts l (reindex i A) d := by
      rintro ⟨d, hd⟩
      exact h ⟨d, (transport_counts l i j ji ij A d).mp hd⟩
    unfold rootNumber
    rw [dif_neg hn, dif_neg h]
variable [One K] [DecidableEq I] [DecidableEq J]
theorem transport_mpow (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (A : Mat J K) (k : Nat) :
    mpow l (reindex i A) k = reindex i (mpow (l.map i) A k) := by
  induction k with
  | zero =>
    funext a b
    change (if a = b then (1 : K) else 0) = (if i a = i b then 1 else 0)
    by_cases e : a = b
    · subst b
      rw [if_pos rfl, if_pos rfl]
    · have ne : i a ≠ i b := fun he =>
        e ((ji a).symm.trans ((congrArg j he).trans (ji b)))
      rw [if_neg e, if_neg ne]
  | succ k ih =>
    rw [mpow, mpow, ih, transport_mm]
theorem transport_traceTest (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (A B : Mat J K) :
    TraceTest l (reindex i A) (reindex i B) ↔ TraceTest (l.map i) A B := by
  unfold TraceTest
  simp only [List.length_map, transport_mpow l i j ji, transport_trm]
private theorem smp_push (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (A : Mat J K)
    (h : RelativeSMP l (reindex i G) (reindex i A)) :
    RelativeSMP (l.map i) G A := by
  intro B hs hp hc ht u v
  have hs' : GraphSym (reindex i B) := fun a b => hs (i a) (i b)
  have hp' : Pat (reindex i G) (reindex i B) :=
    ⟨fun a => hp.1 (i a), fun a b => hp.2 (i a) (i b)⟩
  have hc' : Comm l (reindex i A) (reindex i B) := by
    intro a b
    rw [transport_mm, transport_mm]
    exact hc (i a) (i b)
  have ht' := (transport_traceTest l i j ji A B).mpr ht
  have hz := h (reindex i B) hs' hp' hc' ht' (j u) (j v)
  change B (i (j u)) (i (j v)) = 0 at hz
  rw [ij, ij] at hz
  exact hz
theorem transport_smp (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (A : Mat J K) :
    RelativeSMP l (reindex i G) (reindex i A) ↔ RelativeSMP (l.map i) G A := by
  refine ⟨smp_push l i j ji ij G A, ?_⟩
  have hp := smp_push (l.map i) j i ij ji (reindex i G) (reindex i A)
  rw [map_inverse l i j ji, reindex_inverse j i ij, reindex_inverse j i ij] at hp
  exact hp
omit [One K] [Add K] [Mul K] [DecidableEq I] [DecidableEq J] in
private theorem exact_pull (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (G : J → J → Prop) (A : Mat J K)
    (h : exactGraph G A) : exactGraph (reindex i G) (reindex i A) := by
  refine ⟨fun a b => h.1 (i a) (i b), ?_⟩
  intro a b ne
  exact h.2 (i a) (i b) (fun he => ne ((ji a).symm.trans ((congrArg j he).trans (ji b))))
omit [One K] [Add K] [Mul K] [DecidableEq I] [DecidableEq J] in
theorem transport_exactGraph (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (A : Mat J K) :
    exactGraph (reindex i G) (reindex i A) ↔ exactGraph G A := by
  refine ⟨?_, exact_pull i j ji G A⟩
  have hp := exact_pull j i ij (reindex i G) (reindex i A)
  rw [reindex_inverse j i ij, reindex_inverse j i ij] at hp
  exact hp
theorem transport_valid (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (A : Mat J K) :
    Valid l (reindex i G) (reindex i A) ↔ Valid (l.map i) G A := by
  unfold Valid
  rw [transport_exactGraph i j ji ij, transport_smp l i j ji ij]
theorem transport_lower (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (a : Nat) :
    (∀ X : Mat I K, Valid l (reindex i G) X → a ≤ rootNumber l X) ↔
    (∀ A : Mat J K, Valid (l.map i) G A → a ≤ rootNumber (l.map i) A) := by
  constructor
  · intro h A hA
    rw [← transport_rootNumber l i j ji ij A]
    exact h _ ((transport_valid l i j ji ij G A).mpr hA)
  · intro h X hX
    have hv := (transport_valid l i j ji ij G (reindex j X)).mp
    rw [reindex_inverse i j ji] at hv
    have he := h _ (hv hX)
    rw [← transport_rootNumber l i j ji ij, reindex_inverse i j ji] at he
    exact he
theorem transport_inf (l : List I) (i : I → J) (j : J → I)
    (ji : ∀ a, j (i a) = a) (ij : ∀ b, i (j b) = b)
    (G : J → J → Prop) (q : Nat) :
    Infimum l (fun a b => G (i a) (i b)) (rootNumber (K := K) l) q ↔
      Infimum (l.map i) G (rootNumber (K := K) (l.map i)) q := by
  have lower := transport_lower (K := K) l i j ji ij G
  constructor
  · intro h
    exact ⟨(lower q).mp h.1, fun a ha => h.2 a ((lower a).mpr ha)⟩
  · intro h
    exact ⟨(lower q).mpr h.1, fun a ha => h.2 a ((lower a).mp ha)⟩
end NG.Release
end
section
namespace Augment
variable {m : Nat}
def skipV (v : Fin (m+1)) (i : Fin m) : Fin (m+1) :=
  ⟨if i.val < v.val then i.val else i.val+1, by split <;> omega⟩
def unskipV (v x : Fin (m+1)) : Option (Fin m) :=
  if h : x = v then none else
    some ⟨if x.val < v.val then x.val else x.val-1, by split <;> omega⟩
def extendV (v : Fin (m+1)) : Option (Fin m) → Fin (m+1)
  | none => v
  | some i => skipV v i
theorem skipV_ne (v : Fin (m+1)) (i : Fin m) : skipV v i ≠ v := by
  intro he
  have eq := congrArg Fin.val he
  dsimp only [skipV] at eq
  split at eq <;> omega
theorem unskipV_self (v : Fin (m+1)) : unskipV v v = none := by
  rw [unskipV, dif_pos rfl]
theorem unskipV_skipV (v : Fin (m+1)) (i : Fin m) :
    unskipV v (skipV v i) = some i := by
  rw [unskipV, dif_neg (skipV_ne v i)]
  apply congrArg some
  apply Fin.ext
  dsimp only [skipV]
  by_cases h : i.val < v.val
  · simp only [if_pos h]
  · simp only [if_neg h, if_neg (show ¬ i.val+1 < v.val by omega), Nat.add_sub_cancel]
theorem extendV_unskipV (v x : Fin (m+1)) : extendV v (unskipV v x) = x := by
  by_cases h : x = v
  · subst x
    rw [unskipV_self]
    rfl
  rw [unskipV, dif_neg h]
  apply Fin.ext
  dsimp only [extendV, skipV]
  by_cases hlt : x.val < v.val
  · simp only [if_pos hlt]
  · simp only [if_neg hlt, if_neg (show ¬ x.val-1 < v.val by omega)]
    omega
theorem unskipV_extendV (v : Fin (m+1)) (a : Option (Fin m)) :
    unskipV v (extendV v a) = a := by
  cases a with
  | none => exact unskipV_self v
  | some i => exact unskipV_skipV v i
theorem extendV_inj (v : Fin (m+1)) (a b : Option (Fin m))
    (h : extendV v a = extendV v b) : a = b := by
  have e := congrArg (unskipV v) h
  rw [unskipV_extendV, unskipV_extendV] at e
  exact e
theorem unskipV_inj (v x y : Fin (m+1)) (h : unskipV v x = unskipV v y) :
    x = y := by
  have e := congrArg (extendV v) h
  rw [extendV_unskipV, extendV_unskipV] at e
  exact e
theorem skipV_inj (v : Fin (m+1)) (i j : Fin m) (h : skipV v i = skipV v j) :
    i = j :=
  Option.some.inj (extendV_inj v (some i) (some j) h)
theorem skipV_covers (v x : Fin (m+1)) (h : x ≠ v) :
    ∃ i, skipV v i = x := by
  have e := extendV_unskipV v x
  cases ha : unskipV v x with
  | none =>
    rw [ha] at e
    exact False.elim (h e.symm)
  | some i =>
    rw [ha] at e
    exact ⟨i, e⟩
theorem map_extendV_perm (v : Fin (m+1)) :
    ((lift (List.finRange m)).map (extendV v)).Perm (List.finRange (m+1)) := by
  have nd := map_nd _ (extendV v) (extendV_inj v)
    (lift_nd (List.finRange m) (List.nodup_finRange m))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange (m+1))).mpr
  intro x
  constructor
  · exact fun _ => List.mem_finRange x
  · intro _
    exact List.mem_map.mpr ⟨unskipV v x,
      lift_full _ (fun i => List.mem_finRange i) _, extendV_unskipV v x⟩
abbrev erasedGraph (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1)) :
    Fin m → Fin m → Prop := fun i j => G (skipV v i) (skipV v j)
abbrev newNeighbors (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1)) :
    Fin m → Prop := fun i => G v (skipV v i)
abbrev optionGraph (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1)) :
    Option (Fin m) → Option (Fin m) → Prop :=
  extended (erasedGraph G v) (newNeighbors G v)
theorem optionGraph_eq (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1))
    (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬ G i i) :
    optionGraph G v = (fun a b => G (extendV v a) (extendV v b)) := by
  funext a b
  apply propext
  cases a <;> cases b
  · exact ⟨False.elim, loopless v⟩
  · exact Iff.rfl
  · exact ⟨sym _ _, sym _ _⟩
  · exact Iff.rfl
theorem triangle_transport (G : Fin (m+1) → Fin (m+1) → Prop) (v : Fin (m+1))
    (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬ G i i) (s : Nat)
    (h : ∀ a : Nat, ∀ g : Fin a → Option (Fin m),
      (∀ i j, g i = g j → i = j) →
      (∀ i, optionGraph G v none (g i) ∧
        ∃ w, optionGraph G v none w ∧ optionGraph G v (g i) w) → a ≤ s) :
    ∀ a : Nat, ∀ g : Fin a → Fin (m+1),
      (∀ i j, g i = g j → i = j) →
      (∀ i, G v (g i) ∧ ∃ w, G v w ∧ G (g i) w) → a ≤ s := by
  intro a g hi hg
  have transport (x y : Fin (m+1)) (e : G x y) :
      optionGraph G v (unskipV v x) (unskipV v y) := by
    simpa only [optionGraph_eq G v sym loopless, extendV_unskipV] using e
  have start (y : Fin (m+1)) (e : G v y) :
      optionGraph G v none (unskipV v y) := by
    have t := transport v y e
    rw [unskipV_self] at t
    exact t
  apply h a (fun i => unskipV v (g i)) (fun i j he => hi i j (unskipV_inj v _ _ he))
  intro i
  obtain ⟨e, w, ew, eg⟩ := hg i
  exact ⟨start _ e, unskipV v w, start _ ew, transport _ _ eg⟩
def finEnumeration (m : Nat) (hm : 1 ≤ m) :
    NG.Release.Enumeration (List.finRange m) m where
  nd := List.nodup_finRange m
  full := fun i => List.mem_finRange i
  ni := fun i => if h : i < m then ⟨i,h⟩ else ⟨0,hm⟩
  onto := by
    intro a
    refine ⟨a.val, a.isLt, ?_⟩
    rw [dif_pos a.isLt]
  inj := by
    intro i hi j hj he
    rw [dif_pos hi, dif_pos hj] at he
    exact congrArg Fin.val he
theorem finEnumeration_ni (m : Nat) (hm : 1 ≤ m) (i : Nat) (hi : i < m) :
    (finEnumeration m hm).ni i = ⟨i, hi⟩ := by
  dsimp only [finEnumeration]
  rw [dif_pos hi]
end Augment
end
section
namespace NG.Release
open Augment
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
structure Background (K : Type) [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K] : Prop where
  spectral : ∀ {J : Type} [DecidableEq J] (l : List J), l.Nodup → (∀ i, i ∈ l) →
    ∀ X : Mat J K, GraphSym X → SpectralCover l X
  coordinates : ∀ {J : Type} [DecidableEq J] (l : List J), l.Nodup → (∀ i, i ∈ l) →
    Coordinates l K
theorem goodMin (bg : Background K) {J : Type} [DecidableEq J]
    (l : List J) (nd : l.Nodup) (all : ∀ i, i ∈ l)
    (G : J → J → Prop) (sym : ∀ i j, G i j → G j i) :
    Infimum l G (rootNumber (K := K) l) (minRoots K l G) := by
  have spec := bg.spectral l nd all
  exact min_correct l nd all G sym spec (positive_of_cover l spec)
    (orbitCharts l nd all (bg.coordinates l nd all))
theorem H3 (bg : Background K) (m : Nat) (G : Fin (m+1) → Fin (m+1) → Prop)
    (v : Fin (m+1)) (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬G i i)
    (hm : 1 ≤ m) :
    saving K (erasedGraph G v) ≤ saving K G ∧
    (saving K (erasedGraph G v) = saving K G →
      ∀ a : Nat, ∀ g : Fin a → Fin (m+1),
      (∀ i j, g i = g j → i = j) →
      (∀ i, G v (g i) ∧ ∃ w, G v w ∧ G (g i) w) → a ≤ saving K G) := by
  let l := List.finRange m
  let u := finEnumeration m hm
  let F := erasedGraph G v
  let T := newNeighbors G v
  let b := minRoots K (List.finRange (m+1)) G
  have sg : ∀ i j, F i j → F j i := fun i j => sym (skipV v i) (skipV v j)
  have lg : ∀ i, ¬F i i := fun i => loopless (skipV v i)
  have small := goodMin bg l u.nd u.full F sg
  have big : Infimum (lift l) (optionGraph G v) (rootNumber (K := K) (lift l)) b := by
    rw [optionGraph_eq G v sym loopless]
    apply (transport_inf (K := K) (lift l) (extendV v) (unskipV v)
      (unskipV_extendV v) (extendV_unskipV v) G b).mpr
    apply (perm_inf (K := K) _ _ (map_extendV_perm v) G b).mpr
    exact goodMin bg _ (List.nodup_finRange (m+1)) (fun i => List.mem_finRange i) G sym
  have nd := lift_nd l u.nd
  have full := lift_full l u.full
  have spectral := bg.spectral (lift l) nd full
  have pos := positive_of_cover (lift l) spectral
  have old := positive_drop l pos
  have step := H3_of_orbit l m u old F sg lg T
    (rootNumber l) (counts_rootNumber l u.nd u.full old)
    (rootNumber (lift l)) (counts_rootNumber (lift l) nd full pos)
    (fun X c _ hx => rootNumber_eq _ X c hx)
    spectral (orbitCharts _ nd full (bg.coordinates _ nd full))
    (minRoots K l F) b small big
  exact ⟨step.1,fun eq => triangle_transport G v sym loopless _ (step.2 eq)⟩
end NG.Release
end
section
namespace LongPathDegree
abbrev Inj {α β : Type} (f : α → β) := ∀ i j, f i = f j → i = j
private theorem mapNodup {α β : Type} {f : α → β} (hf : Inj f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    exact hx (hf _ _ he ▸ hy)
private theorem cardLe {k n : Nat} (f : Fin k → Fin n) (hf : Inj f) : k ≤ n := by
  have h := (mapNodup hf (List.nodup_finRange k)).length_le_of_subset
    (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_finRange] using h
private theorem count {k n : Nat} {f : Fin k → Nat} (hf : Inj f)
    (hb : ∀ i, f i < n) : k ≤ n :=
  cardLe (fun i => ⟨f i, hb i⟩) (fun i j h => hf i j (congrArg Fin.val h))
private theorem far {k : Nat} (hk : 1 ≤ k) {f : Fin k → Nat} (hf : Inj f) :
    ∃ i, k ≤ f i + 1 := by
  apply Classical.byContradiction
  intro hn
  have h := count (n := k-1) hf (by
    intro i
    have : ¬ k ≤ f i + 1 := fun he => hn ⟨i, he⟩
    omega)
  omega
private theorem greatest {P : Nat → Prop} (n : Nat) (h : ∃ i, i ≤ n ∧ P i) :
    ∃ i, P i ∧ ∀ j, j ≤ n → P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i, _, hi⟩ := h
    exact ⟨i, hi, fun _ _ _ => by omega⟩
  | succ n ih =>
    by_cases hy : P (n+1)
    · exact ⟨n+1, hy, fun _ h _ => h⟩
    have step : ∀ i, i ≤ n+1 → P i → i ≤ n := by
      intro i hi hp
      have : i ≠ n+1 := fun he => hy (he ▸ hp)
      omega
    obtain ⟨j, hj, hp⟩ := h
    obtain ⟨i, hi, hm⟩ := ih ⟨j, step j hj hp, hp⟩
    exact ⟨i, hi, fun k hk hpk => hm k (step k hk hpk) hpk⟩
private theorem least {P : Nat → Prop} (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      exact ih j hj hp
    refine ⟨n, hn, ?_⟩
    intro j hj
    have : ¬ j < n := fun he => h ⟨j, he, hj⟩
    omega
variable {n l k s : Nat}
abbrev GraphRel (n : Nat) := Fin n → Fin n → Prop
abbrev Region (n : Nat) := Fin n → Prop
def GraphSym (R : GraphRel n) := ∀ i j, R i j → R j i
def NoLoops (R : GraphRel n) := ∀ i, ¬ R i i
def Inside (D : Region n) (p : Fin l → Fin n) := ∀ i, D (p i)
def Avoid {m : Nat} (p : Fin l → Fin n) (q : Fin m → Fin n) :=
  ∀ i j, p i ≠ q j
def VertexPath (R : GraphRel n) (p : Fin l → Fin n) :=
  Inj p ∧ ∀ i j, j.val = i.val+1 → R (p i) (p j)
def VertexCycle (R : GraphRel n) (p : Fin l → Fin n) :=
  3 ≤ l ∧ VertexPath R p ∧ ∀ i j, i.val+1 = l → j.val = 0 → R (p i) (p j)
def Longest (R : GraphRel n) (D : Region n) (p : Fin l → Fin n) :=
  1 ≤ l ∧ VertexPath R p ∧ Inside D p ∧
    ∀ m (q : Fin m → Fin n), VertexPath R q → Inside D q → m ≤ l
def AtLeast (k : Nat) (P : Region n) :=
  ∃ f : Fin k → Fin n, Inj f ∧ ∀ i, P (f i)
def MinDeg (R : GraphRel n) (D : Region n) (k : Nat) :=
  ∀ x, D x → AtLeast k (fun y => R x y ∧ D y)
variable {R : GraphRel n} {D : Region n} {p : Fin l → Fin n}
theorem longestPath (R : GraphRel n) (D : Region n) (hD : ∃ x, D x) :
    ∃ l, ∃ p : Fin l → Fin n, Longest R D p := by
  obtain ⟨x, hx⟩ := hD
  have hn := x.isLt
  let P := fun m => 1 ≤ m ∧ ∃ q : Fin m → Fin n, VertexPath R q ∧ Inside D q
  have one : P 1 := by
    refine ⟨by omega, fun _ => x, ⟨?_, ?_⟩, fun _ => hx⟩
    · intro i j _
      exact Fin.ext (by omega)
    · intro i j hij
      omega
  obtain ⟨l, ⟨hl, p, hp, hd⟩, hm⟩ := greatest (P:=P) n ⟨1, by omega, one⟩
  refine ⟨l, p, hl, hp, hd, ?_⟩
  intro m q hq ht
  by_cases hm0 : 1 ≤ m
  · exact hm m (cardLe q hq.1) ⟨hm0, q, hq, ht⟩
  omega
private theorem reverseLongest (hs : GraphSym R) (h : Longest R D p) :
    Longest R D (fun i : Fin l => p ⟨l-1-i.val, by omega⟩) := by
  obtain ⟨hl, ⟨hi, he⟩, hd, hm⟩ := h
  refine ⟨hl, ⟨?_, ?_⟩, fun _ => hd _, hm⟩
  · intro i j hij
    have := congrArg Fin.val (hi _ _ hij)
    simp only at this
    exact Fin.ext (by omega)
  · intro i j hij
    apply hs
    apply he
    simp only
    omega
theorem firstOn (h : Longest R D p) (i : Fin l) (hi : i.val = 0)
    (x : Fin n) (hx : D x) (hr : R x (p i)) : ∃ j, p j = x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨hl, ⟨hinj, he⟩, hd, hm⟩ := h
  let q : Fin (l+1) → Fin n := fun j =>
    if hj : j.val = 0 then x else p ⟨j.val-1, by omega⟩
  have hq : VertexPath R q := by
    constructor
    · intro a b hab
      dsimp only [q] at hab
      split at hab <;> split at hab
      · exact Fin.ext (by omega)
      · exact False.elim (bad ⟨_, hab.symm⟩)
      · exact False.elim (bad ⟨_, hab⟩)
      · have := congrArg Fin.val (hinj _ _ hab)
        simp only at this
        exact Fin.ext (by omega)
    · intro a b hab
      dsimp only [q]
      split <;> split
      · omega
      · have eq : (⟨b.val-1, by omega⟩ : Fin l) = i := Fin.ext (by simp only; omega)
        rw [eq]
        exact hr
      · omega
      · apply he
        simp only
        omega
  have hqd : Inside D q := by
    intro j
    dsimp only [q]
    split
    · exact hx
    · exact hd _
  have := hm _ q hq hqd
  omega
theorem closedOn (h : Longest R D p) (hc : VertexCycle R p) (i : Fin l)
    (x : Fin n) (hx : D x) (hr : R x (p i)) : ∃ j, p j = x := by
  let rot : Fin l → Fin l := fun j =>
    ⟨if i.val+j.val < l then i.val+j.val else i.val+j.val-l, by split <;> omega⟩
  let q := fun j => p (rot j)
  have hq : Longest R D q := by
    refine ⟨h.1, ⟨?_, ?_⟩, fun j => h.2.2.1 _, h.2.2.2⟩
    · intro a b hab
      have e := congrArg Fin.val (h.2.1.1 (rot a) (rot b) hab)
      dsimp only [rot] at e
      split at e <;> split at e <;> exact Fin.ext (by omega)
    · intro a b hab
      have u : (rot b).val = (rot a).val + 1 ∨
          ((rot a).val+1 = l ∧ (rot b).val = 0) := by
        dsimp only [rot]
        split <;> split <;> omega
      rcases u with h1 | ⟨h1, h2⟩
      · exact h.2.1.2 _ _ h1
      · exact hc.2.2 _ _ h1 h2
  let j : Fin l := ⟨0, h.1⟩
  have eq : rot j = i := by
    apply Fin.ext
    dsimp only [rot, j]
    split <;> omega
  have h0 : R x (q j) := by
    dsimp only [q]
    rw [eq]
    exact hr
  obtain ⟨a, ha⟩ := firstOn hq j rfl x hx h0
  exact ⟨rot a, ha⟩
theorem finiteSegment (hp : VertexPath R p) (a b : Fin l)
    (hab : a.val+2 ≤ b.val) (hr : R (p b) (p a)) :
    ∃ q : Fin (b.val+1-a.val) → Fin n, VertexCycle R q ∧
      ∀ i, ∃ j, q i = p j ∧ a.val ≤ j.val ∧ j.val ≤ b.val := by
  let ix : Fin (b.val+1-a.val) → Fin l := fun i => ⟨a.val+i.val, by omega⟩
  let q := fun i => p (ix i)
  refine ⟨q, ⟨by omega, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j hij
    have h := congrArg Fin.val (hp.1 (ix i) (ix j) hij)
    dsimp only [ix] at h
    exact Fin.ext (by omega)
  · intro i j hij
    apply hp.2 (ix i) (ix j)
    dsimp only [ix]
    omega
  · intro i j hi hj
    have e1 : ix i = b := Fin.ext (by dsimp only [ix]; omega)
    have e2 : ix j = a := Fin.ext (by dsimp only [ix]; omega)
    dsimp only [q]
    rw [e1, e2]
    exact hr
  · intro i
    exact ⟨ix i, rfl, by dsimp only [ix]; omega, by dsimp only [ix]; omega⟩
theorem crossing (hs : GraphSym R) (hp : VertexPath R p) (z e j u : Fin l)
    (hz : z.val = 0) (he : e.val+1 = l) (hju : j.val < u.val)
    (ht : R (p e) (p j)) (ha : R (p z) (p u))
    (hlen : 3 ≤ l+j.val+1-u.val) :
    ∃ q : Fin (l+j.val+1-u.val) → Fin n, VertexCycle R q ∧
      ∀ i, ∃ a, q i = p a := by
  let ix : Fin (l+j.val+1-u.val) → Fin l := fun i =>
    ⟨if i.val ≤ j.val then i.val else l+j.val-i.val, by split <;> omega⟩
  let q := fun i => p (ix i)
  refine ⟨q, ⟨hlen, ⟨?_, ?_⟩, ?_⟩, fun i => ⟨ix i, rfl⟩⟩
  · intro i t hit
    have h := congrArg Fin.val (hp.1 (ix i) (ix t) hit)
    dsimp only [ix] at h
    split at h <;> split at h <;> exact Fin.ext (by omega)
  · intro i t hit
    have cases : (ix t).val = (ix i).val + 1 ∨
        (ix i).val = (ix t).val + 1 ∨ (ix i).val = j.val ∧ (ix t).val = e.val := by
      dsimp only [ix]
      split <;> split <;> omega
    rcases cases with fwd | rev | ⟨eq1, eq2⟩
    · exact hp.2 _ _ fwd
    · exact hs _ _ (hp.2 _ _ rev)
    · dsimp only [q]
      rw [Fin.ext eq1, Fin.ext eq2]
      exact hs _ _ ht
  · intro i t hi ht0
    have e1 : ix i = u := Fin.ext (by dsimp only [ix]; split <;> omega)
    have e2 : ix t = z := Fin.ext (by dsimp only [ix]; split <;> omega)
    dsimp only [q]
    rw [e1, e2]
    exact hs _ _ ha
theorem firstNeighbors (hn : NoLoops R) (hs : GraphSym R) (h : Longest R D p)
    (hk : MinDeg R D k) (z : Fin l) (hz : z.val = 0) :
    ∃ f : Fin k → Fin l, Inj f ∧ ∀ i, 0 < (f i).val ∧ R (p z) (p (f i)) := by
  obtain ⟨g, hi, hg⟩ := hk (p z) (h.2.2.1 z)
  have hpos : ∀ i, ∃ j, p j = g i := fun i =>
    firstOn h z hz (g i) (hg i).2 (hs _ _ (hg i).1)
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hpos
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    apply hi
    rw [← hf i, ← hf j, hij]
  · intro i
    have ha : R (p z) (p (f i)) := by rw [hf i]; exact (hg i).1
    have ne : f i ≠ z := fun he => hn (p z) (he ▸ ha)
    exact ⟨by omega, ha⟩
theorem lastNeighbors (hn : NoLoops R) (hs : GraphSym R) (h : Longest R D p)
    (hk : MinDeg R D k) (e : Fin l) (he : e.val+1 = l) :
    ∃ f : Fin k → Fin l, Inj f ∧ ∀ i, (f i).val+1 < l ∧ R (p e) (p (f i)) := by
  let z : Fin l := ⟨0, by omega⟩
  obtain ⟨g, hi, hg⟩ := firstNeighbors hn hs (reverseLongest hs h) hk z rfl
  let f : Fin k → Fin l := fun i => ⟨l-1-(g i).val, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    apply hi
    have heq := congrArg Fin.val hij
    dsimp only [f] at heq
    exact Fin.ext (by omega)
  · intro i
    obtain ⟨h1, h2⟩ := hg i
    have eq : (⟨l-1-z.val, by omega⟩ : Fin l) = e :=
      Fin.ext (by dsimp only [z]; omega)
    rw [eq] at h2
    exact ⟨by dsimp only [f]; omega, h2⟩
private theorem countPair (S T : Fin k → Nat) (hS : Inj S) (hT : Inj T)
    (hne : ∀ i j, S i ≠ T j) (hs : ∀ i, S i < l) (ht : ∀ j, T j < l) :
    2*k ≤ l := by
  let f : Fin (2*k) → Nat := fun x =>
    if hx : x.val < k then S ⟨x.val, hx⟩ else T ⟨x.val-k, by omega⟩
  apply count (f:=f)
  · intro i j he
    dsimp only [f] at he
    split at he <;> split at he
    · have e := congrArg Fin.val (hS _ _ he)
      exact Fin.ext e
    · exact False.elim (hne _ _ he)
    · exact False.elim (hne _ _ he.symm)
    · have e := congrArg Fin.val (hT _ _ he)
      simp only at e
      exact Fin.ext (by omega)
  · intro i
    dsimp only [f]
    split
    · exact hs _
    · exact ht _
theorem endpointOrder (S T : Fin k → Nat) (hS : Inj S) (hT : Inj T)
    (hs : ∀ i, S i+1 < l) (ht : ∀ j, T j+1 < l) :
    (∃ i j, S i = T j) ∨
    (∃ i j, T j < S i ∧ 2*k + (S i - T j) ≤ l) ∨
    (∀ i j, S i < T j) := by
  by_cases meet : ∃ i j, S i = T j
  · exact Or.inl meet
  have ne : ∀ i j, S i ≠ T j := fun i j he => meet ⟨i,j,he⟩
  right
  by_cases inv : ∃ i j, T j < S i
  · left
    let P := fun d => ∃ i j, T j < S i ∧ S i - T j = d
    have hP : ∃ d, P d := by
      obtain ⟨i, j, hij⟩ := inv
      exact ⟨_, i, j, hij, rfl⟩
    obtain ⟨d, ⟨i, j, hij, hd⟩, hmin⟩ := least hP
    have sl (x) : S x ≤ T j ∨ S i ≤ S x := by
      by_cases h : T j < S x
      · have := hmin _ ⟨x, j, h, rfl⟩
        omega
      omega
    have tl (y) : T y ≤ T j ∨ S i ≤ T y := by
      by_cases h : T y < S i
      · have := hmin _ ⟨i, y, h, rfl⟩
        omega
      omega
    let f (x : Nat) := if x ≤ T j then x else x+1-d
    have fi {x y} (hx : x ≤ T j ∨ S i ≤ x) (hy : y ≤ T j ∨ S i ≤ y)
        (he : f x = f y) : x = y := by
      dsimp only [f] at he
      split at he <;> split at he <;> omega
    have fl {x} (hx : x+1 < l) : f x < l-d := by
      have := hs i
      dsimp only [f]
      split <;> omega
    have hcnt : 2*k ≤ l-d :=
      countPair (fun x => f (S x)) (fun y => f (T y))
        (fun a b h => hS a b (fi (sl a) (sl b) h))
        (fun a b h => hT a b (fi (tl a) (tl b) h))
        (fun a b h => ne a b (fi (sl a) (tl b) h))
        (fun a => fl (hs a)) (fun b => fl (ht b))
    have := hs i
    exact ⟨i, j, hij, by omega⟩
  · right
    intro i j
    have h : ¬ T j < S i := fun he => inv ⟨i, j, he⟩
    have := ne i j
    omega
private theorem secondFar (hk : 3 ≤ k) (S : Fin k → Nat) (hS : Inj S) (b : Nat)
    (hb : ∀ i, S i < b) : ∃ i, k ≤ S i + 2 ∧ S i + 1 < b := by
  apply Classical.byContradiction
  intro bad
  have bound (i) : S i + 2 < k ∨ S i + 1 = b := by
    have := hb i
    have u : ¬(k ≤ S i + 2 ∧ S i + 1 < b) := fun h => bad ⟨i, h⟩
    omega
  let f (i) := if S i + 1 = b then k-2 else S i
  have h : k ≤ k-1 := by
    apply count (f:=f)
    · intro i j he
      apply hS
      have := bound i
      have := bound j
      dsimp only [f] at he
      split at he <;> split at he <;> omega
    · intro i
      have := bound i
      dsimp only [f]
      split <;> omega
  omega
private theorem rightmost (hk : 1 ≤ k) (f : Fin k → Fin l) (hf : Inj f)
    (ha : ∀ i, 0 < (f i).val) : ∃ i, k ≤ (f i).val := by
  have hi : Inj (fun i => (f i).val-1) := by
    intro i j he
    dsimp only at he
    apply hf
    have := ha i
    have := ha j
    exact Fin.ext (by omega)
  obtain ⟨i, h⟩ := far hk hi
  have := ha i
  exact ⟨i, by omega⟩
private theorem leftmost (hk : 1 ≤ k) (f : Fin k → Fin l) (hf : Inj f)
    (ha : ∀ i, (f i).val+1 < l) : ∃ i, (f i).val+k+1 ≤ l := by
  have hi : Inj (fun i => l-2-(f i).val) := by
    intro i j he
    dsimp only at he
    apply hf
    have := ha i
    have := ha j
    exact Fin.ext (by omega)
  obtain ⟨i, h⟩ := far hk hi
  have := ha i
  exact ⟨i, by omega⟩
theorem localCycle (hn : NoLoops R) (hs : GraphSym R) (hD : ∃ x, D x)
    (hk : 2 ≤ k) (hdeg : MinDeg R D k) :
    ∃ m, ∃ q : Fin m → Fin n, VertexCycle R q ∧ Inside D q ∧ k+1 ≤ m := by
  obtain ⟨l,p,hp⟩ := longestPath R D hD
  have hl := hp.1
  let z : Fin l := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  obtain ⟨f, hf, ha⟩ := firstNeighbors hn hs hp hdeg z hz
  obtain ⟨i, hi⟩ := rightmost (by omega) f hf (fun i => (ha i).1)
  obtain ⟨q, hq, inc⟩ := finiteSegment hp.2.1 z (f i) (by omega) (hs _ _ (ha i).2)
  refine ⟨_, q, hq, ?_, by omega⟩
  intro a
  obtain ⟨b, he, _⟩ := inc a
  rw [he]
  exact hp.2.2.1 b
inductive Outcome (R : GraphRel n) (k : Nat) : Prop where
  | one {l : Nat} {p : Fin l → Fin n}
      (cycle : VertexCycle R p) (size : k ≤ l/2) : Outcome R k
  | two {l m : Nat} {p : Fin l → Fin n} {q : Fin m → Fin n}
      (c : VertexCycle R p) (d : VertexCycle R q) (disjoint : Avoid p q)
      (size : k ≤ l/2 + m/2) : Outcome R k
  | triangle {m : Nat} {q : Fin m → Fin n} {x y z : Fin n}
      (small : k = 2) (different : y ≠ z) (xy : R x y) (xz : R x z)
      (yz : R y z) (c : VertexCycle R q) (outside : ∀ i, q i ≠ x) : Outcome R k
private theorem outside {q : Fin l → Fin n} (hl : l < n) :
    ∃ x, ∀ j, q j ≠ x := by
  apply Classical.byContradiction
  intro bad
  have surj : ∀ x, ∃ j, q j = x := by
    intro x
    apply Classical.byContradiction
    intro hn
    exact bad ⟨x, fun j he => hn ⟨j, he⟩⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice surj
  have hfi : Inj f := by
    intro i j he
    rw [← hf i, ← hf j, he]
  have := cardLe f hfi
  omega
theorem closedAlternative (hn : NoLoops R) (hs : GraphSym R) (hsize : 2*k ≤ n)
    (hk : 2 ≤ k) (hdeg : MinDeg R (fun _ => True) k)
    (hc : VertexCycle R p) (hmax : Longest R (fun _ => True) p) (hbig : k+1 ≤ l) :
    Outcome R k := by
  by_cases h : 2*k ≤ l
  · exact .one hc (by omega)
  let D : Region n := fun x => ∀ j, p j ≠ x
  have hD : ∃ x, D x := outside (q:=p) (by omega)
  have hd : MinDeg R D k := by
    intro x hx
    obtain ⟨f, hi, hf⟩ := hdeg x True.intro
    refine ⟨f, hi, ?_⟩
    intro i
    refine ⟨(hf i).1, ?_⟩
    intro j he
    have hr : R x (p j) := by rw [he]; exact (hf i).1
    obtain ⟨a, ha⟩ := closedOn hmax hc j x True.intro hr
    exact hx a ha
  obtain ⟨m, q, hq, hinside, hlen⟩ := localCycle hn hs hD hk hd
  exact .two hc hq (fun i j => hinside j i) (by omega)
private theorem separatedAlternative (hs : GraphSym R) (hk : 2 ≤ k) (hp : VertexPath R p)
    (z e : Fin l) (hz : z.val = 0) (he : e.val+1 = l)
    (f g : Fin k → Fin l) (hf : Inj f) (hg : Inj g)
    (ha : ∀ i, 0 < (f i).val ∧ R (p z) (p (f i)))
    (hb : ∀ j, (g j).val+1 < l ∧ R (p e) (p (g j)))
    (ordered : ∀ i j, (f i).val-1 < (g j).val) :
    Outcome R k := by
  obtain ⟨j, hj⟩ := leftmost (by omega) g hg (fun j => (hb j).1)
  obtain ⟨q, hq, iq⟩ := finiteSegment hp (g j) e (by omega) (hb j).2
  by_cases k3 : 3 ≤ k
  · let S := fun i => (f i).val-1
    have hS : Inj S := by
      intro a b hab
      apply hf
      have := (ha a).1
      have := (ha b).1
      dsimp only [S] at hab
      exact Fin.ext (by omega)
    obtain ⟨i, hi, hsep⟩ := secondFar k3 S hS (g j).val (fun i => ordered i j)
    dsimp only [S] at hi hsep
    obtain ⟨c, hc, ic⟩ := finiteSegment hp z (f i) (by omega) (hs _ _ (ha i).2)
    refine Outcome.two hc hq ?_ (by omega)
    intro a b heq
    obtain ⟨x, hx, _, hx'⟩ := ic a
    obtain ⟨y, hy, hy', _⟩ := iq b
    rw [hx, hy] at heq
    have := hp.1 _ _ heq
    omega
  · obtain ⟨i, hi⟩ := rightmost (by omega) f hf (fun i => (ha i).1)
    obtain ⟨c, hc, _⟩ := finiteSegment hp z (f i) (by omega) (hs _ _ (ha i).2)
    by_cases long : 3 ≤ (f i).val
    · exact .one hc (by omega)
    let u : Fin l := ⟨1, by omega⟩
    have hu : u.val = 1 := rfl
    refine Outcome.triangle (by omega) (fun e => ?_) (hp.2 z u (by omega))
      (ha i).2 (hp.2 u (f i) (by omega)) hq ?_
    · have := hp.1 _ _ e
      omega
    · intro a heq
      obtain ⟨x, hx, hlo, _⟩ := iq a
      rw [hx] at heq
      have := hp.1 _ _ heq
      have := ordered i j
      omega
theorem minDegreeOutcome (hn : NoLoops R) (hs : GraphSym R) (hsize : 2*k ≤ n)
    (hk : 2 ≤ k) (hdeg : MinDeg R (fun _ => True) k) :
    Outcome R k := by
  obtain ⟨l,p,hp⟩ := longestPath R (fun _ => True) ⟨⟨0,by omega⟩,True.intro⟩
  have hl := hp.1
  let z : Fin l := ⟨0, by omega⟩
  let e : Fin l := ⟨l-1, by omega⟩
  have hz : z.val = 0 := rfl
  have he : e.val+1 = l := by dsimp only [e]; omega
  obtain ⟨f,hf,ha⟩ := firstNeighbors hn hs hp hdeg z hz
  obtain ⟨g,hg,hb⟩ := lastNeighbors hn hs hp hdeg e he
  let S (i) := (f i).val-1
  let T (j) := (g j).val
  have hS : Inj S := by
    intro i j h
    apply hf
    have := (ha i).1
    have := (ha j).1
    dsimp only [S] at h
    exact Fin.ext (by omega)
  have hT : Inj T := fun i j h => hg i j (Fin.ext h)
  have hsl (i) : S i + 1 < l := by
    have := (ha i).1
    dsimp only [S]
    omega
  rcases endpointOrder S T hS hT hsl (fun j => (hb j).1) with
    ⟨i, j, meet⟩ | ⟨i, j, inv, gap⟩ | ordered
  · obtain ⟨a, hlarge⟩ := rightmost (by omega) f hf (fun i => (ha i).1)
    have := (ha i).1
    dsimp only [S,T] at meet
    have len : l+(g j).val+1-(f i).val = l := by omega
    have cyc := crossing hs hp.2.1 z e (g j) (f i) hz he (by omega)
      (hb j).2 (ha i).2 (by omega)
    rw [len] at cyc
    obtain ⟨q, hq, _⟩ := cyc
    have hqm : Longest R (fun _ => True) q :=
      ⟨hl, hq.2.1, fun _ => True.intro, hp.2.2.2⟩
    exact closedAlternative hn hs hsize hk hdeg hq hqm (by omega)
  · dsimp only [S,T] at inv gap
    obtain ⟨q,hq,_⟩ := crossing hs hp.2.1 z e (g j) (f i) hz he (by omega)
      (hb j).2 (ha i).2 (by omega)
    exact .one hq (by omega)
  · exact separatedAlternative hs hk hp.2.1 z e hz he f g hf hg ha hb ordered
theorem longOrTwo (hn : NoLoops R) (hs : GraphSym R) (hsize : 2*k ≤ n)
    (hk : 3 ≤ k) (hdeg : MinDeg R (fun _ => True) k) :
    (∃ l, ∃ p : Fin l → Fin n, VertexCycle R p ∧ 2*k ≤ l) ∨
    (∃ l m, ∃ p : Fin l → Fin n, ∃ q : Fin m → Fin n,
      VertexCycle R p ∧ VertexCycle R q ∧ Avoid p q ∧ k ≤ l/2 + m/2) := by
  cases minDegreeOutcome hn hs hsize (by omega) hdeg with
  | one c h => exact Or.inl ⟨_, _, c, by omega⟩
  | two c d dis h => exact Or.inr ⟨_, _, _, _, c, d, dis, h⟩
  | triangle h => omega
private theorem succOnly {P : Region (n+1)} (h : AtLeast k (fun i : Fin n => P i.succ)) :
    AtLeast k P := by
  obtain ⟨f, hi, hf⟩ := h
  refine ⟨fun i => (f i).succ, ?_, hf⟩
  intro i j he
  apply hi
  exact Fin.succ_inj.mp he
private theorem succWithZero {P : Region (n+1)} (h0 : P 0)
    (h : AtLeast k (fun i : Fin n => P i.succ)) : AtLeast (k+1) P := by
  obtain ⟨f, hi, hf⟩ := h
  let g : Fin (k+1) → Fin (n+1) := fun i =>
    if h : i.val = 0 then 0 else (f ⟨i.val-1,by omega⟩).succ
  refine ⟨g, ?_, ?_⟩
  · intro i j he
    dsimp only [g] at he
    split at he <;> split at he
    · exact Fin.ext (by omega)
    · have hz := congrArg Fin.val he.symm
      exact False.elim (Nat.succ_ne_zero _ hz)
    · have hz := congrArg Fin.val he
      exact False.elim (Nat.succ_ne_zero _ hz)
    · have hh := Fin.succ_inj.mp he
      have heq := congrArg Fin.val (hi _ _ hh)
      simp only at heq
      exact Fin.ext (by omega)
  · intro i
    dsimp only [g]
    split
    · exact h0
    · exact hf _
private theorem partitionIndex (P : Region n) :
    ∃ a b, a+b=n ∧ AtLeast a P ∧ AtLeast b (fun i => ¬ P i) := by
  induction n with
  | zero =>
    exact ⟨0,0,rfl,⟨id, fun _ _ h => h, fun i => Fin.elim0 i⟩,
      ⟨id, fun _ _ h => h, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨a,b,h,hr,hb⟩ := ih (fun i => P i.succ)
    by_cases h0 : P 0
    · exact ⟨a+1,b,by omega,succWithZero h0 hr,succOnly hb⟩
    · exact ⟨a,b+1,by omega,succOnly hr,succWithZero (P:=fun i => ¬P i) h0 hb⟩
theorem complementEnumeration {B : GraphRel n}
    (swap : ∀ i j, i ≠ j → ¬ R i j → B i j) (v : Fin n)
    (low : ¬ AtLeast (s+1) (R v)) : AtLeast (n-1-s) (B v) := by
  let f : Fin (n-1) → Fin n := fun i =>
    ⟨if i.val < v.val then i.val else i.val+1, by split <;> omega⟩
  have hi : Inj f := by
    intro i j he
    have hv := congrArg Fin.val he
    dsimp only [f] at hv
    split at hv <;> split at hv <;> exact Fin.ext (by omega)
  have hv (i) : v ≠ f i := by
    intro he
    have := congrArg Fin.val he
    dsimp only [f] at this
    split at this <;> omega
  obtain ⟨a,b,hab,⟨g,hg,hgr⟩,⟨q,hq,hqb⟩⟩ :=
    partitionIndex (fun i => R v (f i))
  have ha : a ≤ s := by
    apply Classical.byContradiction
    intro h
    apply low
    refine ⟨fun i => f (g ⟨i.val,by omega⟩), ?_, fun i => hgr _⟩
    intro i j he
    have heq := congrArg Fin.val (hg _ _ (hi _ _ he))
    exact Fin.ext heq
  refine ⟨fun i => f (q ⟨i.val,by omega⟩), ?_, ?_⟩
  · intro i j he
    have heq := congrArg Fin.val (hq _ _ (hi _ _ he))
    exact Fin.ext heq
  · intro i
    exact swap _ _ (hv _) (hqb _)
def CycleScores (R : GraphRel n) (s : Nat) : Prop :=
  (∀ (l : Nat) (p : Fin l → Fin n), VertexCycle R p → l/2 ≤ s) ∧
  (∀ (l m : Nat) (p : Fin l → Fin n) (q : Fin m → Fin n),
    VertexCycle R p → VertexCycle R q → Avoid p q → l/2 + m/2 ≤ s)
def TriangleBoundary (R : GraphRel n) (s : Nat) : Prop :=
  s = 1 → ∀ x y z, y ≠ z → R x y → R x z → R y z →
    ∀ (m : Nat) (q : Fin m → Fin n), VertexCycle R q → (∀ i, q i ≠ x) → False
theorem degreeLaw {B : GraphRel n} (hn : NoLoops R) (hs : GraphSym R)
    (swap : ∀ i j, i ≠ j → ¬ R i j → B i j)
    (hscore : CycleScores R s) (ht : TriangleBoundary R s)
    (hs1 : 1 ≤ s) (hn2 : 2*s+2 ≤ n) :
    ∃ (v : Fin n) (f : Fin (n-1-s) → Fin n),
      (∀ i j, f i = f j → i = j) ∧ ∀ i, B v (f i) := by
  apply Classical.byContradiction
  intro bad
  have mindeg : MinDeg R (fun _ => True) (s+1) := by
    intro v _
    have hv : AtLeast (s+1) (R v) := by
      apply Classical.byContradiction
      intro low
      exact bad ⟨v, complementEnumeration swap v low⟩
    obtain ⟨f, hi, hf⟩ := hv
    exact ⟨f, hi, fun i => ⟨hf i,True.intro⟩⟩
  cases minDegreeOutcome hn hs (by omega) (by omega) mindeg with
  | one c size =>
    have := hscore.1 _ _ c
    omega
  | two c d dis size =>
    have := hscore.2 _ _ _ _ c d dis
    omega
  | triangle small diff xy xz yz c away =>
    exact ht (by omega) _ _ _ diff xy xz yz _ _ c away
def LiftScores (R : GraphRel n) (s : Nat) (d : Fin n → Nat) : Prop :=
  ∀ x, d x ≤ s ∧ (d x = s →
    ∀ (a : Nat) (g : Fin a → Fin n), (∀ i j, g i = g j → i = j) →
      (∀ i, R x (g i) ∧ ∃ w, R x w ∧ R (g i) w) → a ≤ s)
def DeletedCycles (R : GraphRel n) (d : Fin n → Nat) : Prop :=
  ∀ x (m : Nat) (q : Fin m → Fin n), VertexCycle R q → (∀ i, q i ≠ x) → m/2 ≤ d x
theorem relabelCycle {m : Nat} (e : Fin m → Fin n)
    (hc : VertexCycle R p) (cov : ∀ i, ∃ j, e j = p i) :
    ∃ q : Fin l → Fin m, VertexCycle (fun i j => R (e i) (e j)) q ∧
      ∀ i, e (q i) = p i := by
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice cov
  refine ⟨q, ⟨hc.1, ⟨?_, ?_⟩, ?_⟩, hq⟩
  · intro i j hij
    apply hc.2.1.1
    rw [← hq i, ← hq j, hij]
  · intro i j hij
    change R (e (q i)) (e (q j))
    rw [hq i, hq j]
    exact hc.2.1.2 _ _ hij
  · intro i j hi hj
    change R (e (q i)) (e (q j))
    rw [hq i, hq j]
    exact hc.2.2 _ _ hi hj
theorem deletionTransport {m : Nat} (d : Fin n → Nat)
    (e : Fin n → Fin m → Fin n) (he : ∀ x y, y ≠ x → ∃ j, e x j = y)
    (hc : ∀ x (l : Nat) (q : Fin l → Fin m),
      VertexCycle (fun i j => R (e x i) (e x j)) q → l/2 ≤ d x) :
    DeletedCycles R d := by
  intro x l p hp ha
  obtain ⟨q, hq, _⟩ := relabelCycle (e x) hp (fun i => he x _ (ha i))
  exact hc x l q hq
theorem boundaryFromLift (hs : GraphSym R) (d : Fin n → Nat)
    (hl : LiftScores R s d) (hd : DeletedCycles R d) :
    TriangleBoundary R s := by
  intro small x y z different xy xz yz m q cycle away
  have h1 := hd x m q cycle away
  have h2 := cycle.1
  have h3 := (hl x).1
  have heq : d x = s := by omega
  let g : Fin 2 → Fin n := fun i => if i.val = 0 then y else z
  have hi : Inj g := by
    intro i j he
    dsimp only [g] at he
    split at he <;> split at he
    · exact Fin.ext (by omega)
    · exact False.elim (different he)
    · exact False.elim (different he.symm)
    · exact Fin.ext (by omega)
  have hh : ∀ i, R x (g i) ∧ ∃ w, R x w ∧ R (g i) w := by
    intro i
    dsimp only [g]
    split
    · exact ⟨xy, z, xz, yz⟩
    · exact ⟨xz, y, xy, hs _ _ yz⟩
  have := (hl x).2 heq 2 g hi hh
  omega
theorem h4FromCyclesAndLift {B : GraphRel n} (hn : NoLoops R) (hs : GraphSym R)
    (swap : ∀ i j, i ≠ j → ¬ R i j → B i j)
    (hscore : CycleScores R s) (d : Fin n → Nat)
    (hl : LiftScores R s d) (hd : DeletedCycles R d)
    (_order : 7 ≤ n) (hs1 : 1 ≤ s) (hn2 : 2*s+3 ≤ n) :
    ∃ (v : Fin n) (f : Fin (n-1-s) → Fin n),
      (∀ i j, f i = f j → i = j) ∧ ∀ i, B v (f i) :=
  degreeLaw hn hs swap hscore (boundaryFromLift hs d hl hd) hs1 (by omega)
end LongPathDegree
end
section
namespace LinearForest
abbrev GraphRel (n : Nat) := Fin n → Fin n → Prop
def Claw {n : Nat} (R : GraphRel n) : Prop :=
  ∃ v a b c, R v a ∧ R v b ∧ R v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
def VertexCycle {n : Nat} (R : GraphRel n) : Prop :=
  ∃ k : Nat, 3 ≤ k ∧ ∃ f : Fin k → Fin n, Function.Injective f ∧
    ∀ i j, (i.val + 1 = j.val ∨ (i.val + 1 = k ∧ j.val = 0)) → R (f i) (f j)
def Leaf {n : Nat} (R : GraphRel n) (S : Fin n → Prop) (v : Fin n) : Prop :=
  ∀ x y, S x → S y → R v x → R v y → x = y
def Ordered {m n : Nat} (R : GraphRel n) (f : Fin m → Fin n) : Prop :=
  ∀ i j, i.val < j.val → R (f i) (f j) → j.val = i.val + 1
private def prepend {α : Type} {m : Nat} (v : α) (f : Fin m → α) :
    Fin (m+1) → α := Fin.cases (motive := fun _ => α) v f
@[simp] private theorem prependZero {α : Type} {m : Nat} (v : α) (f : Fin m → α) :
    prepend v f 0 = v := by simp [prepend]
@[simp] private theorem prependSucc {α : Type} {m : Nat} (v : α) (f : Fin m → α)
    (i : Fin m) : prepend v f i.succ = f i := by simp [prepend]
private theorem prependInj {α : Type} {m : Nat} {v : α} {f : Fin m → α}
    (hf : Function.Injective f) (hv : ∀ i, v ≠ f i) :
    Function.Injective (prepend v f) := by
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact False.elim (hv j (by simpa using h))
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (hv i (by simpa using h.symm))
    | succ j => exact congrArg Fin.succ (hf (by simpa using h))
private theorem zeroNat {n : Nat} : (0 : Fin (n+1)).val = 0 := rfl
private theorem succNat {n : Nat} (i : Fin n) : i.succ.val = i.val + 1 := rfl
private theorem tooMany (n : Nat) (f : Fin (n+1) → Fin n)
    (hf : Function.Injective f) : False := by
  induction n with
  | zero => exact Fin.elim0 (f 0)
  | succ n ih =>
    let g : Fin (n+1) → Fin n := fun i =>
      ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
        by
          have h : f i.succ ≠ f 0 := fun e => i.succ_ne_zero (hf e)
          split <;> omega⟩
    apply ih g
    intro i j h
    have hi : f i.succ ≠ f 0 := fun e => i.succ_ne_zero (hf e)
    have hj : f j.succ ≠ f 0 := fun e => j.succ_ne_zero (hf e)
    have hg := congrArg Fin.val h
    simp only [g] at hg
    have eq : f i.succ = f j.succ := by
      split at hg <;> split at hg <;> omega
    have hij := congrArg Fin.val (hf eq)
    simp only [succNat] at hij
    omega
private theorem full {n : Nat} (f : Fin n → Fin n) (hf : Function.Injective f) :
    ∀ v, ∃ i, f i = v := by
  intro v
  apply Classical.byContradiction
  intro hv
  exact tooMany n (prepend v f) (prependInj hf (fun i h => hv ⟨i, h.symm⟩))
private theorem skipVertex {m : Nat} (v : Fin (m+1)) :
    ∃ f : Fin m → Fin (m+1), Function.Injective f ∧ ∀ i, f i ≠ v := by
  let f : Fin m → Fin (m+1) := fun i =>
    ⟨if i.val < v.val then i.val else i.val+1, by split <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have hi := congrArg Fin.val h
    simp only [f] at hi
    split at hi <;> split at hi <;> omega
  · intro i h
    have hi := congrArg Fin.val h
    simp only [f] at hi
    split at hi <;> omega
theorem leafIn {n : Nat} {R : GraphRel n}
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (acyclic : ¬ VertexCycle R) (S : Fin n → Prop) (nonempty : ∃ a, S a) :
    ∃ a, S a ∧ Leaf R S a := by
  apply Classical.byContradiction
  intro fail
  have grow : ∀ k : Nat, ∃ f : Fin (k+1) → Fin n, Function.Injective f ∧
      (∀ i, S (f i)) ∧ (∀ i j, i.val + 1 = j.val → R (f i) (f j)) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨a, ha⟩ := nonempty
      exact ⟨fun _ => a, (fun _ _ _ => by omega), fun _ => ha,
        fun _ _ h => by omega⟩
    | succ k ih =>
      obtain ⟨f, inj, inside, path⟩ := ih
      have extend : ∃ y, S y ∧ R (f 0) y ∧ ∀ i, i.val = 1 → y ≠ f i := by
        apply Classical.byContradiction
        intro stop
        refine fail ⟨f 0, inside 0, ?_⟩
        intro a b ha hb ea eb
        have only : ∀ z, S z → R (f 0) z → ∃ i, i.val = 1 ∧ z = f i := by
          intro z hz ez
          apply Classical.byContradiction
          intro bad
          exact stop ⟨z, hz, ez, fun i hi he => bad ⟨i, hi, he⟩⟩
        obtain ⟨i, hi, ei⟩ := only a ha ea
        obtain ⟨j, hj, ej⟩ := only b hb eb
        exact ei.trans ((congrArg f (show i = j by omega)).trans ej.symm)
      obtain ⟨y, hy, ey, next⟩ := extend
      have fresh : ∀ i, y ≠ f i := by
        intro i he
        have hzero : i ≠ 0 := by
          intro hi
          exact loop (f 0) (by rw [he.trans (congrArg f hi)] at ey; exact ey)
        have nonzero : i.val ≠ 0 := fun h => hzero (Fin.ext h)
        have hone : i.val ≠ 1 := fun h => next i h he
        let g : Fin (i.val+1) → Fin (k+1) := fun j => ⟨j.val, by omega⟩
        apply acyclic
        refine ⟨i.val+1, by omega, fun j => f (g j), ?_, ?_⟩
        · intro a b eq
          have hg := congrArg Fin.val (inj eq)
          exact Fin.ext hg
        · intro a b h
          rcases h with h | ⟨ha, hb⟩
          · exact path (g a) (g b) h
          · have ga : g a = i := by apply Fin.ext; simp only [g]; omega
            have gb : g b = 0 := by apply Fin.ext; exact hb
            change R (f (g a)) (f (g b))
            rw [ga, gb, ← he]
            exact symm _ _ ey
      refine ⟨prepend y f, prependInj inj fresh, ?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => simpa using hy
        | succ i => simpa using inside i
      · intro i j h
        induction j using Fin.cases with
        | zero => simp only [zeroNat] at h; omega
        | succ j =>
          induction i using Fin.cases with
          | zero =>
            simp only [zeroNat, succNat] at h
            have hz : j = 0 := Fin.ext (by rw [zeroNat]; omega)
            simp only [prependZero, prependSucc, hz]
            exact symm _ _ ey
          | succ i =>
            simp only [succNat] at h
            simpa only [prependSucc] using path i j (by omega)
  obtain ⟨f, hf, _⟩ := grow n
  exact tooMany n f hf
private theorem dropOne {m n : Nat} {S : Fin n → Prop}
    (v : Fin n) (f : Fin (m+1) → Fin n) (hf : Function.Injective f)
    (hs : ∀ i, S (f i)) :
    ∃ g : Fin m → Fin n, Function.Injective g ∧ ∀ i, S (g i) ∧ g i ≠ v := by
  by_cases hv : ∃ i, f i = v
  · obtain ⟨j, hj⟩ := hv
    obtain ⟨p, hp, avoid⟩ := skipVertex j
    exact ⟨fun i => f (p i), fun _ _ h => hp (hf h),
      fun i => ⟨hs _, fun h => avoid i (hf (h.trans hj.symm))⟩⟩
  · refine ⟨fun i => f i.succ, ?_, fun i => ⟨hs _, fun h => hv ⟨i.succ, h⟩⟩⟩
    intro i j h
    have e : i.succ = j.succ := hf h
    have e' := congrArg Fin.val e
    simp only [succNat] at e'
    omega
private theorem arrangeFrom {n : Nat} {R : GraphRel n}
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (acyclic : ¬ VertexCycle R) (small : ¬ Claw R) :
    ∀ (m : Nat) (S : Fin n → Prop) (v : Fin n),
      S v → Leaf R S v →
      (∃ f : Fin (m+1) → Fin n, Function.Injective f ∧ ∀ i, S (f i)) →
      ∃ f : Fin (m+1) → Fin n, Function.Injective f ∧
        (∀ i, S (f i)) ∧ f 0 = v ∧ Ordered R f := by
  intro m
  induction m with
  | zero =>
    intro S v hv _ _
    exact ⟨fun _ => v, (fun _ _ _ => by omega), fun _ => hv,
      rfl, fun _ _ h _ => by omega⟩
  | succ m ih =>
    intro S v hv leaf supply
    obtain ⟨g, hg, sg⟩ := supply
    obtain ⟨p, hp, sp⟩ := dropOne (S := S) v g hg sg
    let T : Fin n → Prop := fun a => S a ∧ a ≠ v
    have tail : ∃ w, T w ∧ Leaf R T w ∧ ∀ y, T y → R v y → y = w := by
      by_cases adj : ∃ w, T w ∧ R v w
      · obtain ⟨w, hw, ew⟩ := adj
        refine ⟨w, hw, ?_, fun y hy ey => leaf _ _ hy.1 hw.1 ey ew⟩
        intro a b ha hb ea eb
        apply Classical.byContradiction
        intro ne
        exact small ⟨w, v, a, b, symm _ _ ew, ea, eb, ha.2.symm, hb.2.symm, ne⟩
      · obtain ⟨w, hw, lw⟩ := leafIn symm loop acyclic T ⟨p 0, sp 0⟩
        exact ⟨w, hw, lw, fun y hy ey => False.elim (adj ⟨y, hy, ey⟩)⟩
    obtain ⟨w, hw, lw, only⟩ := tail
    obtain ⟨f, hf, tf, first, ordered⟩ := ih T w hw lw ⟨p, hp, sp⟩
    refine ⟨prepend v f, prependInj hf (fun i => (tf i).2.symm), ?_, by simp, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hv
      | succ i => simpa using (tf i).1
    · intro i j lt edge
      induction j using Fin.cases with
      | zero => simp only [zeroNat] at lt; omega
      | succ j =>
        induction i using Fin.cases with
        | zero =>
          have eq : f j = w := only _ (tf j) (by simpa using edge)
          have hj : j = 0 := hf (eq.trans first.symm)
          simp only [succNat, zeroNat, hj]
        | succ i =>
          simp only [succNat] at lt ⊢
          have next := ordered i j (by omega) (by simpa only [prependSucc] using edge)
          omega
theorem linearOrder {n : Nat} {R : GraphRel n}
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (acyclic : ¬ VertexCycle R) (small : ¬ Claw R) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧
      (∀ v, ∃ i, f i = v) ∧ Ordered R f := by
  cases n with
  | zero =>
    exact ⟨fun i => i, fun _ _ e => e, fun v => ⟨v, rfl⟩, fun i => Fin.elim0 i⟩
  | succ m =>
    obtain ⟨v, hv, leaf⟩ := leafIn symm loop acyclic (fun _ => True) ⟨0, trivial⟩
    obtain ⟨f, hf, _, _, ord⟩ :=
      arrangeFrom symm loop acyclic small m (fun _ => True) v hv leaf
        ⟨fun i => i, fun _ _ e => e, fun _ => trivial⟩
    exact ⟨f, hf, full f hf, ord⟩
theorem pathComplement {n : Nat} {R B : GraphRel n}
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (swap : ∀ a b, a ≠ b → ¬ R a b → B a b)
    (acyclic : ¬ VertexCycle R) (small : ¬ Claw R) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧
      (∀ v, ∃ i, f i = v) ∧
      ∀ i j, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → B (f i) (f j) := by
  obtain ⟨f, hf, fullf, ord⟩ := linearOrder symm loop acyclic small
  refine ⟨f, hf, fullf, ?_⟩
  intro i j far
  apply swap _ _ (fun h => (show i ≠ j by omega) (hf h))
  intro edge
  rcases far with lt | gt
  · have bad := ord i j (by omega) edge
    omega
  · have bad := ord j i (by omega) (symm _ _ edge)
    omega
theorem triangleFan {k : Nat} {R B : GraphRel (k+3)} (hk : 3 ≤ k)
    (symm : ∀ a b, R a b → R b a) (loop : ∀ a, ¬ R a a)
    (swap : ∀ a b, a ≠ b → ¬ R a b → B a b)
    (acyclic : ¬ VertexCycle R) (small : ¬ Claw R) :
    ∃ (v : Fin (k+3)) (f : Fin (k+1) → Fin (k+3)),
      Function.Injective f ∧ ∀ i, B v (f i) ∧ ∃ w, B v w ∧ B (f i) w := by
  obtain ⟨v, _, leaf⟩ := leafIn symm loop acyclic (fun _ => True) ⟨0, trivial⟩
  obtain ⟨p, hp, pv⟩ := skipVertex v
  have skip : ∃ a, ∀ b, R v (p b) → b = a := by
    by_cases h : ∃ a, R v (p a)
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun b hb => hp (leaf _ _ trivial trivial hb ha)⟩
    · exact ⟨0, fun b hb => False.elim (h ⟨b, hb⟩)⟩
  obtain ⟨a, ha⟩ := skip
  obtain ⟨q, hq, qa⟩ := skipVertex a
  let f : Fin (k+1) → Fin (k+3) := fun i => p (q i)
  have hf : Function.Injective f := fun _ _ h => hq (hp h)
  have blue : ∀ i, B v (f i) :=
    fun i => swap _ _ (pv _).symm (fun e => qa i (ha _ e))
  refine ⟨v, f, hf, fun i => ⟨blue _, ?_⟩⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨d, hd, di⟩ := skipVertex i
  have red : ∀ j, R (f i) (f (d j)) := by
    intro j
    apply Classical.byContradiction
    intro hn
    exact bad ⟨f (d j), blue _, swap _ _ (fun eq => di _ (hf eq).symm) hn⟩
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨1, by omega⟩
  let z : Fin k := ⟨2, by omega⟩
  have hxy : x ≠ y := by intro h; have e := congrArg Fin.val h; exact (by decide : (0:Nat) ≠ 1) e
  have hxz : x ≠ z := by intro h; have e := congrArg Fin.val h; exact (by decide : (0:Nat) ≠ 2) e
  have hyz : y ≠ z := by intro h; have e := congrArg Fin.val h; exact (by decide : (1:Nat) ≠ 2) e
  exact small ⟨f i, f (d x), f (d y), f (d z), red x, red y, red z,
    fun h => hxy (hd (hf h)), fun h => hxz (hd (hf h)), fun h => hyz (hd (hf h))⟩
theorem zeroSaving
    (Graph : Nat → Type)
    (A : ∀ n, Graph n → GraphRel n)
    (C : ∀ n, Graph n → Graph n)
    (D : ∀ m, Graph (m+1) → Fin (m+1) → Graph m)
    (r : ∀ n, Graph n → Nat)
    (cd : ∀ m G v, C m (D m G v) = D m (C (m+1) G) v)
    (symm : ∀ n G a b, A n G a b → A n G b a)
    (loop : ∀ n G a, ¬ A n G a a)
    (swap : ∀ n G a b, a ≠ b → ¬ A n G a b → A n (C n G) a b)
    (cycleLaw : ∀ n G, 6 ≤ n → VertexCycle (A n G) → 1 ≤ r n G)
    (clawLaw : ∀ n G, 6 ≤ n → Claw (A n G) → 1 ≤ r n G)
    (seed : ∀ G : Graph 6, (∃ f : Fin 6 → Fin 6, Function.Injective f ∧
      (∀ v, ∃ i, f i = v) ∧ ∀ i j,
        (i.val + 1 < j.val ∨ j.val + 1 < i.val) → A 6 G (f i) (f j)) → 4 ≤ r 6 G)
    (liftLaw : ∀ m G v, 6 ≤ m →
      r m (D m G v) ≤ r (m+1) G ∧
      (r m (D m G v) = r (m+1) G →
        ∀ (a : Nat) (g : Fin a → Fin (m+1)),
        (∀ i j, g i = g j → i = j) →
        (∀ i, A (m+1) G v (g i) ∧ ∃ w, A (m+1) G v w ∧ A (m+1) G (g i) w) →
        a ≤ r (m+1) G)) :
    ∀ n G, 6 ≤ n → r n G = 0 → n ≤ r n (C n G) + 2 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ m ih =>
    intro G hn hz
    have acyclic : ¬ VertexCycle (A (m+1) G) := by
      intro h
      have h' := cycleLaw _ G hn h
      omega
    have small : ¬ Claw (A (m+1) G) := by
      intro h
      have h' := clawLaw _ G hn h
      omega
    by_cases atSix : m = 5
    · subst m
      have h := seed (C 6 G) (pathComplement (symm _ G) (loop _ G)
        (swap _ G) acyclic small)
      change 6 ≤ r 6 (C 6 G) + 2
      omega
    obtain ⟨k, hk⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
    subst m
    obtain ⟨v, f, hf, fan⟩ := triangleFan (k := k) (by omega)
      (symm _ G) (loop _ G) (swap _ G) acyclic small
    have lower := (liftLaw _ G v (by omega)).1
    have red : r _ (D _ G v) = 0 := by omega
    have earlier := ih (D _ G v) (by omega) red
    rw [cd] at earlier
    obtain ⟨mono, flat⟩ := liftLaw _ (C _ G) v (by omega)
    rcases Nat.eq_or_lt_of_le mono with eq | lt
    · have h := flat eq (k+1) f (fun _ _ e => hf e) fan
      omega
    · omega
theorem comparison {M : Type} (n : Nat)
    (S SMP : M → Prop) (count : M → Nat) (infimum : (Nat → Prop) → Nat)
    (below : ∀ (P : Nat → Prop) k, P k → infimum P ≤ k)
    (attained : ∀ P : Nat → Prop, (∃ k, P k) → P (infimum P))
    (witness : ∃ A, S A ∧ SMP A ∧ count A ≤ n) :
    infimum (fun d => ∃ A, S A ∧ count A = d) +
      (n - infimum (fun d => ∃ A, S A ∧ count A = d ∧ SMP A)) ≤ n := by
  let weak : Nat → Prop := fun d => ∃ A, S A ∧ count A = d
  let strong : Nat → Prop := fun d => ∃ A, S A ∧ count A = d ∧ SMP A
  obtain ⟨A, hA, hSMP, size⟩ := witness
  have ha : strong (count A) := ⟨A, hA, rfl, hSMP⟩
  have bound := below strong _ ha
  obtain ⟨B, hB, hcount, _⟩ := attained strong ⟨count A, ha⟩
  have comp := below weak (infimum strong) ⟨B, hB, hcount⟩
  change infimum weak + (n - infimum strong) ≤ n
  omega
end LinearForest
end
section
namespace SixBase
inductive Ix where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr
def row {T : Type} (a b c d e f : T) : Ix → T
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .f => f
def num : Ix → Nat := row 0 1 2 3 4 5
abbrev Mat := Ix → Ix → Int
def prod (A B : Mat) (i j : Ix) : Int :=
  A i .a * B .a j + A i .b * B .b j + A i .c * B .c j +
  A i .d * B .d j + A i .e * B .e j + A i .f * B .f j
abbrev Missing (A : Mat) (n : Nat) (i j : Ix) : Prop :=
  num i < num j ∧ num j < n ∧ A i j = 0
abbrev Edge (A : Mat) (i j : Ix) : Prop :=
  num i < num j ∧ A i j ≠ 0
inductive Test where
  | comm (p q : Ix)
  | traceTwo
def coeff (A S : Mat) (i j : Ix) : Test → Int
  | .comm p q =>
      (if q = j then A p i else 0) + (if q = i then A p j else 0) -
      (if p = i then A j q else 0) - (if p = j then A i q else 0)
  | .traceTwo => S i j + S j i
def lin (A S : Mat) (i j : Ix) : List (Int × Test) → Int
  | [] => 0
  | (k,t) :: ts => k * coeff A S i j t + lin A S i j ts
def Identifies (A S : Mat) (n : Nat) : Prop :=
  ∀ i j, Missing A n i j →
    ∃ (z : Int) (ts : List (Int × Test)), z ≠ 0 ∧
      ∀ u v, Missing A n u v →
        lin A S u v ts = if i = u ∧ j = v then z else 0
structure Cert (A : Mat) (n d : Nat) : Prop where
  range : 1 ≤ n ∧ n ≤ 6
  symmetric : ∀ i j, A i j = A j i
  padded : ∀ i j, n ≤ num j → A i j = 0
  checks : ∃ (S : Mat) (c₀ c₁ c₂ : Int),
    (d = 3 ∨ (d = 2 ∧ c₂ = 0)) ∧
    (∀ i j, prod A A i j = S i j) ∧
    (∀ i j, num i < n → num j < n →
      (if d = 3 then prod A S i j else S i j) =
        (if i = j then c₀ else 0) + c₁ * A i j + c₂ * S i j) ∧
    Identifies A S n
def Transfer {V : Type} (R : V → V → Prop) (s : Nat) : Prop :=
  ∀ {A : Mat} {n d : Nat}, Cert A n d →
    ∀ f : Ix → V, (∀ i j, f i = f j → i = j) →
      (∀ i j, Edge A i j → R (f i) (f j)) → n ≤ s + d
end SixBase
end
section
namespace SixBase
namespace cycleFour
def A : Mat := row
  (row 0 1 0 (-1) 0 0)
  (row 1 0 1 0 0 0)
  (row 0 1 0 1 0 0)
  (row (-1) 0 1 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 2 0 0 0 0 0)
  (row 0 2 0 0 0 0)
  (row 0 0 2 0 0 0)
  (row 0 0 0 2 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .d) ∨
    (i = .b ∧ j = .c) ∨
    (i = .c ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 4 i j →
    (i = .a ∧ j = .c) ∨
    (i = .b ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 4 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨2, [(-1, .comm .a .b), (-1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .b), (1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 4 2 := by
  refine ⟨by decide, ?_, ?_, S, 2, 0, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end cycleFour
namespace bowTie
def A : Mat := row
  (row 0 2 2 2 2 0)
  (row 2 (-4) 1 0 0 0)
  (row 2 1 (-4) 0 0 0)
  (row 2 0 0 4 (-1) 0)
  (row 2 0 0 (-1) 4 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 16 (-6) (-6) 6 6 0)
  (row (-6) 21 (-4) 4 4 0)
  (row (-6) (-4) 21 4 4 0)
  (row 6 4 4 21 (-4) 0)
  (row 6 4 4 (-4) 21 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .c) ∨
    (i = .d ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 5 i j →
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .c ∧ j = .d) ∨
    (i = .c ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 5 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨20, [(1, .comm .a .b), (1, .comm .a .d), (-2, .comm .b .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨20, [(9, .comm .a .b), (-1, .comm .a .d), (2, .comm .b .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨20, [(-1, .comm .a .b), (9, .comm .a .d), (2, .comm .b .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨20, [(1, .comm .a .b), (10, .comm .a .c), (-9, .comm .a .d), (-2, .comm .b .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 5 3 := by
  refine ⟨by decide, ?_, ?_, S, 0, 25, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end bowTie
namespace cycleSix
def A : Mat := row
  (row 0 1 0 0 0 (-1))
  (row 1 0 1 0 0 0)
  (row 0 1 0 1 0 0)
  (row 0 0 1 0 1 0)
  (row 0 0 0 1 0 1)
  (row (-1) 0 0 0 1 0)
def S : Mat := row
  (row 2 0 1 0 (-1) 0)
  (row 0 2 0 1 0 (-1))
  (row 1 0 2 0 1 0)
  (row 0 1 0 2 0 1)
  (row (-1) 0 1 0 2 0)
  (row 0 (-1) 0 1 0 2)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .f) ∨
    (i = .b ∧ j = .c) ∨
    (i = .c ∧ j = .d) ∨
    (i = .d ∧ j = .e) ∨
    (i = .e ∧ j = .f) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 6 i j →
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .b ∧ j = .f) ∨
    (i = .c ∧ j = .e) ∨
    (i = .c ∧ j = .f) ∨
    (i = .d ∧ j = .f) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 6 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨12, [(-6, .comm .a .b), (2, .comm .a .d), (-6, .comm .a .f), (6, .comm .b .c), (-2, .comm .b .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .c), (-1, .comm .a .e), (-1, .comm .b .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(-6, .comm .a .b), (-2, .comm .a .d), (-6, .comm .a .f), (-6, .comm .b .c), (2, .comm .b .e), (-1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(-6, .comm .a .b), (2, .comm .a .d), (-6, .comm .a .f), (-6, .comm .b .c), (-2, .comm .b .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .c), (1, .comm .a .e), (-1, .comm .b .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(-6, .comm .a .b), (-2, .comm .a .d), (6, .comm .a .f), (-6, .comm .b .c), (2, .comm .b .e), (-1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(-6, .comm .a .b), (2, .comm .a .d), (6, .comm .a .f), (-6, .comm .b .c), (10, .comm .b .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .c), (1, .comm .a .e), (1, .comm .b .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨12, [(6, .comm .a .b), (-10, .comm .a .d), (6, .comm .a .f), (-6, .comm .b .c), (-2, .comm .b .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 6 3 := by
  refine ⟨by decide, ?_, ?_, S, 0, 3, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end cycleSix
namespace kMinusIncident
def A : Mat := row
  (row 1 0 0 3 3 0)
  (row 0 1 4 1 (-1) 0)
  (row 0 4 16 4 (-4) 0)
  (row 3 1 4 10 8 0)
  (row 3 (-1) (-4) 8 10 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 19 0 0 57 57 0)
  (row 0 19 76 19 (-19) 0)
  (row 0 76 304 76 (-76) 0)
  (row 57 19 76 190 152 0)
  (row 57 (-19) (-76) 152 190 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .c) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .c ∧ j = .d) ∨
    (i = .c ∧ j = .e) ∨
    (i = .d ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 5 i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .c) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 5 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨16, [(15, .comm .a .b), (-4, .comm .a .c)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨4, [(-1, .comm .a .b)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 5 2 := by
  refine ⟨by decide, ?_, ?_, S, 0, 19, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end kMinusIncident
namespace kMinusSeparate
def A : Mat := row
  (row 1 0 1 2 3 0)
  (row 0 9 3 (-6) 3 0)
  (row 1 3 2 0 4 0)
  (row 2 (-6) 0 8 4 0)
  (row 3 3 4 4 10 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 15 0 15 30 45 0)
  (row 0 135 45 (-90) 45 0)
  (row 15 45 30 0 60 0)
  (row 30 (-90) 0 120 60 0)
  (row 45 45 60 60 150 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .c) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .c ∧ j = .e) ∨
    (i = .d ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 5 i j →
    (i = .a ∧ j = .b) ∨
    (i = .c ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 5 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨8, [(-1, .comm .a .b)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨16, [(-3, .comm .a .b), (8, .comm .a .c)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 5 2 := by
  refine ⟨by decide, ?_, ?_, S, 0, 15, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end kMinusSeparate
namespace star
def A : Mat := row
  (row 0 1 1 1 0 0)
  (row 1 0 0 0 0 0)
  (row 1 0 0 0 0 0)
  (row 1 0 0 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 3 0 0 0 0 0)
  (row 0 1 1 1 0 0)
  (row 0 1 1 1 0 0)
  (row 0 1 1 1 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 4 i j →
    (i = .b ∧ j = .c) ∨
    (i = .b ∧ j = .d) ∨
    (i = .c ∧ j = .d) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 4 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨2, [(1, .comm .a .b), (1, .comm .a .c), (-1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(1, .comm .a .b), (-1, .comm .a .c), (1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .b), (1, .comm .a .c), (1, .comm .a .d)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 4 3 := by
  refine ⟨by decide, ?_, ?_, S, 0, 3, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end star
namespace cycleThree
def A : Mat := row
  (row 0 1 1 0 0 0)
  (row 1 0 1 0 0 0)
  (row 1 1 0 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 2 1 1 0 0 0)
  (row 1 2 1 0 0 0)
  (row 1 1 2 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .c) ∨
    (i = .b ∧ j = .c) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 3 i j →
    False := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 3 := by
  intro i j h
  exact False.elim (missing i j h)
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 3 2 := by
  refine ⟨by decide, ?_, ?_, S, 2, 1, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end cycleThree
namespace cycleFive
def A : Mat := row
  (row 0 1 0 0 1 0)
  (row 1 0 1 0 0 0)
  (row 0 1 0 1 0 0)
  (row 0 0 1 0 1 0)
  (row 1 0 0 1 0 0)
  (row 0 0 0 0 0 0)
def S : Mat := row
  (row 2 0 1 1 0 0)
  (row 0 2 0 1 1 0)
  (row 1 0 2 0 1 0)
  (row 1 1 0 2 0 0)
  (row 0 1 1 0 2 0)
  (row 0 0 0 0 0 0)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .b) ∨
    (i = .a ∧ j = .e) ∨
    (i = .b ∧ j = .c) ∨
    (i = .c ∧ j = .d) ∨
    (i = .d ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 5 i j →
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .c ∧ j = .e) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 5 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨10, [(-6, .comm .a .b), (-2, .comm .a .c), (-2, .comm .a .d), (4, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨10, [(4, .comm .a .b), (-2, .comm .a .c), (-2, .comm .a .d), (-6, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨10, [(-6, .comm .a .b), (-2, .comm .a .c), (8, .comm .a .d), (4, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨10, [(4, .comm .a .b), (-2, .comm .a .c), (-2, .comm .a .d), (4, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨10, [(4, .comm .a .b), (8, .comm .a .c), (-2, .comm .a .d), (-6, .comm .a .e), (1, .traceTwo)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 5 3 := by
  refine ⟨by decide, ?_, ?_, S, (-2), 3, 1, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end cycleFive
namespace antiPath
def A : Mat := row
  (row 2 0 2 2 (-2) 3)
  (row 0 (-2) 0 (-4) (-1) 2)
  (row 2 0 (-1) 0 4 2)
  (row 2 (-4) 0 1 0 (-2))
  (row (-2) (-1) 4 0 2 0)
  (row 3 2 2 (-2) 0 (-2))
def S : Mat := row
  (row 25 0 0 0 0 0)
  (row 0 25 0 0 0 0)
  (row 0 0 25 0 0 0)
  (row 0 0 0 25 0 0)
  (row 0 0 0 0 25 0)
  (row 0 0 0 0 0 25)
set_option maxHeartbeats 1600000 in
theorem edges (i j : Ix) : Edge A i j →
    (i = .a ∧ j = .c) ∨
    (i = .a ∧ j = .d) ∨
    (i = .a ∧ j = .e) ∨
    (i = .a ∧ j = .f) ∨
    (i = .b ∧ j = .d) ∨
    (i = .b ∧ j = .e) ∨
    (i = .b ∧ j = .f) ∨
    (i = .c ∧ j = .e) ∨
    (i = .c ∧ j = .f) ∨
    (i = .d ∧ j = .f) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem missing (i j : Ix) : Missing A 6 i j →
    (i = .a ∧ j = .b) ∨
    (i = .b ∧ j = .c) ∨
    (i = .c ∧ j = .d) ∨
    (i = .d ∧ j = .e) ∨
    (i = .e ∧ j = .f) := by
  cases i <;> cases j <;> decide
set_option maxHeartbeats 1600000 in
private theorem unique : Identifies A S 6 := by
  intro i j h
  rcases missing i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨4, [(-2, .comm .a .c), (2, .comm .a .d), (2, .comm .a .e), (3, .comm .a .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(1, .comm .a .b), (2, .comm .a .c), (-2, .comm .a .d), (-2, .comm .a .e), (-3, .comm .a .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(1, .comm .a .c)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨2, [(-1, .comm .a .c), (1, .comm .a .d), (2, .comm .a .e), (3, .comm .a .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · refine ⟨4, [(2, .comm .a .c), (-2, .comm .a .d), (-2, .comm .a .e), (-5, .comm .a .f)], by decide, ?_⟩
    intro u v g
    rcases missing u v g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
set_option maxHeartbeats 1600000 in
theorem cert : Cert A 6 2 := by
  refine ⟨by decide, ?_, ?_, S, 25, 0, 0, by decide, ?_, ?_, unique⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
end antiPath
end SixBase
end
section
namespace SixVertex
variable {V : Type} {R : V → V → Prop} {s t : Nat}
structure Distinct (a b c d e f : V) : Prop where
  neab : a ≠ b
  neac : a ≠ c
  nead : a ≠ d
  neae : a ≠ e
  neaf : a ≠ f
  nebc : b ≠ c
  nebd : b ≠ d
  nebe : b ≠ e
  nebf : b ≠ f
  necd : c ≠ d
  nece : c ≠ e
  necf : c ≠ f
  nede : d ≠ e
  nedf : d ≠ f
  neef : e ≠ f
structure Tests (R : V → V → Prop) (s t : Nat) : Prop where
  rev : ∀ {a b : V}, R a b → R b a
  redFour : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c d → R d a → 2 ≤ s
  redBow : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c a → R a d → R d e → R e a → 2 ≤ s
  blueSix : ∀ a b c d e f, Distinct a b c d e f →
    ¬ R a b → ¬ R b c → ¬ R c d → ¬ R d e → ¬ R e f → ¬ R f a → 3 ≤ t
  blueIncident : ∀ a b c d e f, Distinct a b c d e f →
    ¬ R a d → ¬ R a e → ¬ R b c → ¬ R b d → ¬ R b e → ¬ R c d → ¬ R c e → ¬ R d e → 3 ≤ t
  blueSeparate : ∀ a b c d e f, Distinct a b c d e f →
    ¬ R a c → ¬ R a d → ¬ R a e → ¬ R b c → ¬ R b d → ¬ R b e → ¬ R c e → ¬ R d e → 3 ≤ t
theorem Tests.revn (w : Tests R s t) {a b : V} (n : ¬ R a b) : ¬ R b a :=
  fun e => n (w.rev e)
namespace Distinct
variable {a b c d e f : V} (h : Distinct a b c d e f)
include h
theorem swap0 : Distinct b a c d e f :=
  ⟨(Ne.symm h.neab),h.nebc,h.nebd,h.nebe,h.nebf,h.neac,h.nead,h.neae,h.neaf,h.necd,h.nece,h.necf,h.nede,h.nedf,h.neef⟩
theorem swap1 : Distinct a c b d e f :=
  ⟨h.neac,h.neab,h.nead,h.neae,h.neaf,(Ne.symm h.nebc),h.necd,h.nece,h.necf,h.nebd,h.nebe,h.nebf,h.nede,h.nedf,h.neef⟩
theorem swap2 : Distinct a b d c e f :=
  ⟨h.neab,h.nead,h.neac,h.neae,h.neaf,h.nebd,h.nebc,h.nebe,h.nebf,(Ne.symm h.necd),h.nede,h.nedf,h.nece,h.necf,h.neef⟩
theorem swap3 : Distinct a b c e d f :=
  ⟨h.neab,h.neac,h.neae,h.nead,h.neaf,h.nebc,h.nebe,h.nebd,h.nebf,h.nece,h.necd,h.necf,(Ne.symm h.nede),h.neef,h.nedf⟩
theorem swap4 : Distinct a b c d f e :=
  ⟨h.neab,h.neac,h.nead,h.neaf,h.neae,h.nebc,h.nebd,h.nebf,h.nebe,h.necd,h.necf,h.nece,h.nedf,h.nede,(Ne.symm h.neef)⟩
end Distinct
section
variable (w : Tests R s t) {a b c d e f : V} (h : Distinct a b c d e f)
include w h
private theorem k0 (ab:R a b) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:¬R d e) (df:¬R d f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ef:R e f => Or.inl (w.redFour a b f e c d h.swap4.swap3.swap2.swap4.swap3 ab bf (w.rev ef) (w.rev ae)))
    (fun ef => Or.inr (w.blueIncident b c f d e a h.swap0.swap1.swap4.swap3.swap2.swap3.swap4 bd be cf cd ce (w.revn df) (w.revn ef) de))
private theorem k1 (ab:R a b) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:¬R d e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun df:R d f => Or.inl (w.redFour a b f d c e h.swap4.swap3.swap2.swap3 ab bf (w.rev df) (w.rev ad)))
    (fun df => k0 w h ab ae bd be bf cd ce cf de df)
private theorem k2 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => Or.inl (w.redBow a b c d e f h ab bc (w.rev ac) ad de (w.rev ae)))
    (fun de => k1 w h ab ad ae bd be bf cd ce cf de)
private theorem k3 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => Or.inl (w.redFour a b f c d e h.swap4.swap3.swap2 ab bf (w.rev cf) (w.rev ac)))
    (fun cf => k2 w h ab ac ad ae bc bd be bf cd ce cf)
private theorem k4 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => Or.inl (w.redFour a b c e d f h.swap3 ab bc ce (w.rev ae)))
    (fun ce => k3 w h ab ac ad ae bc bd be bf cd ce)
private theorem k5 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b c d e f h ab bc cd (w.rev ad)))
    (fun cd => k4 w h ab ac ad ae bc bd be bf cd)
private theorem k6 (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:¬R d e) (df:R d f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ef:R e f => Or.inl (w.redFour a d f e b c h.swap2.swap1.swap4.swap3.swap2.swap4.swap3 ad df (w.rev ef) (w.rev ae)))
    (fun ef => Or.inr (w.blueSeparate b c d f e a h.swap0.swap1.swap2.swap4.swap3.swap4 bd bf be cd cf ce de (w.revn ef)))
private theorem k7 (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:¬R d e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun df:R d f => k6 w h ad ae bd be bf cd ce cf de df)
    (fun df => Or.inr (w.blueSeparate b c e f d a h.swap0.swap1.swap3.swap2.swap4.swap3.swap4 be bf bd ce cf cd (w.revn de) (w.revn df)))
private theorem k8 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => Or.inl (w.redBow a b c d e f h ab bc (w.rev ac) ad de (w.rev ae)))
    (fun de => k7 w h ad ae bd be bf cd ce cf de)
private theorem k9 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => k5 w h.swap1 ac ab ad ae (w.rev bc) cd ce cf)
    (fun cf => k8 w h ab ac ad ae bc bd be bf cd ce cf)
private theorem k10 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => Or.inl (w.redFour a b c e d f h.swap3 ab bc ce (w.rev ae)))
    (fun ce => k9 w h ab ac ad ae bc bd be bf cd ce)
private theorem k11 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b c d e f h ab bc cd (w.rev ad)))
    (fun cd => k10 w h ab ac ad ae bc bd be bf cd)
private theorem k12 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k5 w h ab ac ad ae bc bd be bf)
    (fun bf => k11 w h ab ac ad ae bc bd be bf)
private theorem k13 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => Or.inl (w.redFour a c b e d f h.swap1.swap3 ac (w.rev bc) be (w.rev ae)))
    (fun be => k12 w h ab ac ad ae bc bd be)
private theorem k14 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => Or.inl (w.redFour a c b d e f h.swap1 ac (w.rev bc) bd (w.rev ad)))
    (fun bd => k13 w h ab ac ad ae bc bd)
private theorem k15 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => k14 w h.swap2.swap1.swap3.swap2 ad ae ab ac de)
    (fun de => k1 w h ab ad ae bd be bf cd ce cf de)
private theorem k16 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => Or.inl (w.redFour a b f c d e h.swap4.swap3.swap2 ab bf (w.rev cf) (w.rev ac)))
    (fun cf => k15 w h ab ac ad ae bd be bf cd ce cf)
private theorem k17 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k14 w h.swap1.swap3.swap2 ac ae ab ad ce)
    (fun ce => k16 w h ab ac ad ae bd be bf cd ce)
private theorem k18 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bd:¬R b d) (be:¬R b e) (bf:R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k14 w h.swap1.swap2 ac ad ab ae cd)
    (fun cd => k17 w h ab ac ad ae bd be bf cd)
private theorem k19 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => k14 w h.swap2.swap1.swap3.swap2 ad ae ab ac de)
    (fun de => Or.inr (w.blueIncident f d e b c a h.swap4.swap3.swap2.swap1.swap0.swap3.swap2.swap1.swap4.swap3.swap2.swap3.swap4 (w.revn bf) (w.revn cf) de (w.revn bd) (w.revn cd) (w.revn be) (w.revn ce) bc))
private theorem k20 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => k18 w h.swap1 ac ab ad ae cd ce cf)
    (fun cf => k19 w h ab ac ad ae bc bd be bf cd ce cf)
private theorem k21 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k14 w h.swap1.swap3.swap2 ac ae ab ad ce)
    (fun ce => k20 w h ab ac ad ae bc bd be bf cd ce)
private theorem k22 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k14 w h.swap1.swap2 ac ad ab ae cd)
    (fun cd => k21 w h ab ac ad ae bc bd be bf cd)
private theorem k23 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k18 w h ab ac ad ae bd be bf)
    (fun bf => k22 w h ab ac ad ae bc bd be bf)
private theorem k24 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k14 w h.swap3.swap2 ab ae ac ad be)
    (fun be => k23 w h ab ac ad ae bc bd be)
private theorem k25 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) (bc:¬R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => k14 w h.swap2 ab ad ac ae bd)
    (fun bd => k24 w h ab ac ad ae bc bd)
private theorem k26 (ab:R a b) (ac:R a c) (ad:R a d) (ae:R a e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bc:R b c => k14 w h ab ac ad ae bc)
    (fun bc => k25 w h ab ac ad ae bc)
private theorem k27 (ab:R a b) (ac:R a c) (ae:¬R a e) (af:¬R a f) (bd:¬R b d) (be:R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => Or.inl (w.redFour a b e c d f h.swap3.swap2 ab be (w.rev ce) (w.rev ac)))
    (fun ce => Or.inr (w.blueSix a e c d b f h.swap3.swap2.swap1.swap2.swap3 ae (w.revn ce) cd (w.revn bd) bf (w.revn af)))
private theorem k28 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) (be:R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b c d e f h ab bc cd (w.rev ad)))
    (fun cd => k27 w h ab ac ae af bd be bf cd)
private theorem k29 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) (be:R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k26 w h.swap0.swap3.swap4 (w.rev ab) bc be bf)
    (fun bf => k28 w h ab ac ad ae af bc bd be bf)
private theorem k30 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k29 w h.swap1 ac ab ad ae af (w.rev bc) cd ce)
    (fun ce => Or.inr (w.blueSix a e c d b f h.swap3.swap2.swap1.swap2.swap3 ae (w.revn ce) cd (w.revn bd) bf (w.revn af)))
private theorem k31 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b c d e f h ab bc cd (w.rev ad)))
    (fun cd => k30 w h ab ac ad ae af bc bd bf cd)
private theorem k32 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k29 w h ab ac ad ae af bc bd be)
    (fun be => k31 w h.swap4 ab ac ad af ae bc bd be)
private theorem k33 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => Or.inl (w.redFour a c b d e f h.swap1 ac (w.rev bc) bd (w.rev ad)))
    (fun bd => k32 w h ab ac ad ae af bc bd)
private theorem k34 (ab:R a b) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:R b e) (cf:¬R c f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun de:R d e => Or.inl (w.redFour a b e d c f h.swap3.swap2.swap3 ab be (w.rev de) (w.rev ad)))
    (fun de => Or.inr (w.blueSix a e d b c f h.swap3.swap2.swap1.swap3.swap2 ae (w.revn de) (w.revn bd) bc cf (w.revn af)))
private theorem k35 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:R b e) (bf:R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => Or.inl (w.redFour a b f c d e h.swap4.swap3.swap2 ab bf (w.rev cf) (w.rev ac)))
    (fun cf => k34 w h ab ad ae af bc bd be cf)
private theorem k36 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (be:R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k33 w h.swap1.swap2 ac ad ab ae af cd)
    (fun cd => k27 w h.swap2 ab ad ae af bc be bf (w.revn cd))
private theorem k37 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k35 w h ab ac ad ae af bc bd be bf)
    (fun bf => k36 w h ab ac ad ae af bc be bf)
private theorem k38 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k37 w h.swap1 ac ab ad ae af (w.revn bc) cd ce)
    (fun ce => Or.inr (w.blueSix a e c d b f h.swap3.swap2.swap1.swap2.swap3 ae (w.revn ce) cd (w.revn bd) bf (w.revn af)))
private theorem k39 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k33 w h.swap1.swap2 ac ad ab ae af cd)
    (fun cd => k38 w h ab ac ad ae af bc bd bf cd)
private theorem k40 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k37 w h ab ac ad ae af bc bd be)
    (fun be => k39 w h.swap4 ab ac ad af ae bc bd be)
private theorem k41 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => k32 w h.swap2 ab ad ac ae af bd bc)
    (fun bd => k40 w h ab ac ad ae af bc bd)
private theorem k42 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) (af:¬R a f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bc:R b c => k33 w h ab ac ad ae af bc)
    (fun bc => k41 w h ab ac ad ae af bc)
private theorem k43 (ab:R a b) (ac:R a c) (ad:R a d) (ae:¬R a e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun af:R a f => k26 w h.swap4 ab ac ad af)
    (fun af => k42 w h ab ac ad ae af)
private theorem k44 (ab:R a b) (ac:R a c) (ad:R a d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ae:R a e => k26 w h ab ac ad ae)
    (fun ae => k43 w h ab ac ad ae)
private theorem k45 (ac:R a c) (ad:¬R a d) (af:¬R a f) (bc:R b c) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k44 w h.swap1.swap0.swap3 (w.rev ac) (w.rev bc) ce)
    (fun ce => Or.inr (w.blueSix a d c e b f h.swap2.swap1.swap2.swap3 ad (w.revn cd) ce (w.revn be) bf (w.revn af)))
private theorem k46 (ac:R a c) (ad:¬R a d) (af:¬R a f) (bc:R b c) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k44 w h.swap1.swap0 (w.rev ac) (w.rev bc) cd)
    (fun cd => k45 w h ac ad af bc be bf cd)
private theorem k47 (ab:R a b) (ac:R a c) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => k44 w h.swap1.swap0.swap3.swap2.swap4.swap3 (w.rev ac) ce cf)
    (fun cf => k46 w h.swap0.swap1.swap3 (w.rev ab) be bf (w.rev ac) cd cf)
private theorem k48 (ab:R a b) (ac:R a c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k47 w h ab ac be bf cd ce)
    (fun ce => k47 w h.swap1.swap4.swap3 ac ab cd ce bf bd)
private theorem k49 (ab:R a b) (ac:R a c) (bd:R b d) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redFour a b d c e f h.swap2 ab bd (w.rev cd) (w.rev ac)))
    (fun cd => k48 w h ab ac bd be bf cd)
private theorem k50 (ab:R a b) (ac:R a c) (bd:R b d) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k44 w h.swap0.swap2.swap4.swap3 (w.rev ab) bd bf)
    (fun bf => k49 w h ab ac bd be bf)
private theorem k51 (ab:R a b) (ac:R a c) (bd:R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k44 w h.swap0.swap2.swap3 (w.rev ab) bd be)
    (fun be => k50 w h ab ac bd be)
private theorem k52 (ab:R a b) (ac:R a c) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k51 w h.swap1.swap3 ac ab ce)
    (fun ce => k46 w h.swap0.swap1.swap4.swap3 (w.rev ab) bf be (w.rev ac) cd ce)
private theorem k53 (ab:R a b) (ac:R a c) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k51 w h.swap1 ac ab cd)
    (fun cd => k52 w h ab ac be bf cd)
private theorem k54 (ab:R a b) (ac:R a c) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k51 w h.swap4.swap3 ab ac bf)
    (fun bf => k53 w h ab ac be bf)
private theorem k55 (ab:R a b) (ac:R a c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k51 w h.swap3 ab ac be)
    (fun be => k54 w h ab ac be)
private theorem k56 (ad:¬R a d) (ae:¬R a e) (bd:¬R b d) (bf:¬R b f) (cd:R c d) (ce:¬R c e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cf:R c f => k55 w h.swap1.swap0.swap2.swap1.swap4.swap3.swap2 cd cf)
    (fun cf => Or.inr (w.blueSix a d b f c e h.swap2.swap1.swap4.swap3 ad (w.revn bd) bf (w.revn cf) ce (w.revn ae)))
private theorem k57 (ad:¬R a d) (ae:¬R a e) (bd:¬R b d) (bf:¬R b f) (cd:R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k55 w h.swap1.swap0.swap2.swap1.swap3.swap2 cd ce)
    (fun ce => k56 w h ad ae bd bf cd ce)
private theorem k58 (ad:¬R a d) (af:¬R a f) (bc:¬R b c) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ce:R c e => k57 w h.swap0.swap2.swap1.swap3.swap2.swap3.swap4 bc bf (w.revn cd) (w.revn ad) (w.rev ce))
    (fun ce => Or.inr (w.blueSix a d c e b f h.swap2.swap1.swap2.swap3 ad (w.revn cd) ce (w.revn be) bf (w.revn af)))
private theorem k59 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun cd:R c d => k57 w h ad ae bd bf cd)
    (fun cd => k58 w h ad af bc be bf cd)
private theorem k60 (ab:R a b) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bf:R b f => k55 w h.swap0.swap4.swap3.swap2 (w.rev ab) bf)
    (fun bf => k59 w h ad ae af bc bd be bf)
private theorem k61 (ab:R a b) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k55 w h.swap0.swap3.swap2 (w.rev ab) be)
    (fun be => k60 w h ab ad ae af bc bd be)
private theorem k62 (ab:R a b) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => k55 w h.swap0.swap2 (w.rev ab) bd)
    (fun bd => k61 w h ab ad ae af bc bd)
private theorem k63 (ab:R a b) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bc:R b c => k55 w h.swap0 (w.rev ab) bc)
    (fun bc => k62 w h ab ad ae af bc)
private theorem k64 (ab:R a b) (ad:¬R a d) (ae:¬R a e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun af:R a f => k55 w h.swap4.swap3.swap2 ab af)
    (fun af => k63 w h ab ad ae af)
private theorem k65 (ab:R a b) (ad:¬R a d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ae:R a e => k55 w h.swap3.swap2 ab ae)
    (fun ae => k64 w h ab ad ae)
private theorem k66 (ab:R a b) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ad:R a d => k55 w h.swap2 ab ad)
    (fun ad => k65 w h ab ad)
private theorem k67 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun be:R b e => k66 w h.swap0.swap3.swap2.swap1 be)
    (fun be => k59 w h.swap0.swap4.swap3.swap2 bc bd be af ac ad ae)
private theorem k68 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bd:R b d => k66 w h.swap0.swap2.swap1 bd)
    (fun bd => k67 w h ac ad ae af bc bd)
private theorem k69 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun bc:R b c => k66 w h.swap0.swap1 bc)
    (fun bc => k68 w h ac ad ae af bc)
private theorem k70 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun af:R a f => k66 w h.swap4.swap3.swap2.swap1 af)
    (fun af => k69 w h ac ad ae af)
private theorem k71 (ab:¬R a b) (ac:¬R a c) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ad:R a d => k64 w h.swap2.swap1.swap3.swap2 ad ab ac)
    (fun ad => k70 w h.swap3.swap2.swap1 ab ac ad)
private theorem k72 (ab:¬R a b) : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ac:R a c => k65 w h.swap1.swap2 ac ab)
    (fun ac => k71 w h ab ac)
private theorem k73  : 2 ≤ s ∨ 3 ≤ t :=
  Classical.byCases (fun ab:R a b => k66 w h ab)
    (fun ab => k72 w h ab)
end
theorem six_vertex (w : Tests R s t) (a b c d e f : V) (h : Distinct a b c d e f) : 2 ≤ s ∨ 3 ≤ t := k73 w h
end SixVertex
end
section
namespace SixZero
open SixVertex
variable {V : Type} {R : V → V → Prop} {s t : Nat}
structure Tests (R : V → V → Prop) (s t : Nat) : Prop where
  rev : ∀ {a b : V}, R a b → R b a
  redStar : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R a c → R a d → 1 ≤ s
  redCycle3 : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c a → 1 ≤ s
  redCycle4 : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c d → R d a → 1 ≤ s
  redCycle5 : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c d → R d e → R e a → 1 ≤ s
  redCycle6 : ∀ a b c d e f, Distinct a b c d e f →
    R a b → R b c → R c d → R d e → R e f → R f a → 1 ≤ s
  blueAntiPath : ∀ a b c d e f, Distinct a b c d e f →
    ¬ R a c → ¬ R a d → ¬ R a e → ¬ R a f → ¬ R b d → ¬ R b e → ¬ R b f → ¬ R c e → ¬ R c f → ¬ R d f → 4 ≤ t
theorem Tests.revn (w : Tests R s t) {a b : V} (n : ¬ R a b) : ¬ R b a :=
  fun e => n (w.rev e)
section
variable (w : Tests R s t) {a b c d e f : V} (h : Distinct a b c d e f)
include w h
private theorem k0 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) (cf:¬R c f) (de:¬R d e) (df:R d f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ef:R e f => Or.inl (w.redCycle6 b a c e f d h.swap0.swap3.swap4 (w.rev ab) ac ce ef (w.rev df) (w.rev bd)))
    (fun ef => Or.inr (w.blueAntiPath e c a b d f h.swap3.swap2.swap1.swap0.swap2.swap1 (w.revn ae) (w.revn be) (w.revn de) ef (w.revn bc) cd cf ad af bf))
private theorem k1 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) (cf:¬R c f) (de:¬R d e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun df:R d f => k0 w h ab ac ad ae af bc bd be bf cd ce cf de df)
    (fun df => Or.inr (w.blueAntiPath d b a c e f h.swap2.swap1.swap0.swap1 (w.revn ad) (w.revn cd) de df bc be bf ae af cf))
private theorem k2 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) (cf:¬R c f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun de:R d e => Or.inl (w.redCycle5 a b d e c f h.swap2.swap3 ab bd de (w.rev ce) (w.rev ac)))
    (fun de => k1 w h ab ac ad ae af bc bd be bf cd ce cf de)
private theorem k3 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => Or.inl (w.redStar c a e f b d h.swap1.swap0.swap3.swap2.swap4.swap3 (w.rev ac) ce cf))
    (fun cf => k2 w h ab ac ad ae af bc bd be bf cd ce cf)
private theorem k4 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun de:R d e => k3 w h.swap0.swap2 (w.rev ab) bd bc be bf ad ac ae af (w.revn cd) de)
    (fun de => Or.inr (w.blueAntiPath c a b d f e h.swap1.swap0.swap4 (w.revn bc) cd cf ce ad af ae bf be de))
private theorem k5 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => k2 w h.swap4 ab ac ad af ae bc bd bf be cd cf ce)
    (fun cf => k4 w h ab ac ad ae af bc bd be bf cd ce cf)
private theorem k6 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ce:R c e => k3 w h ab ac ad ae af bc bd be bf cd ce)
    (fun ce => k5 w h ab ac ad ae af bc bd be bf cd ce)
private theorem k7 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) (bf:¬R b f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cd:R c d => Or.inl (w.redCycle4 a b d c e f h.swap2 ab bd (w.rev cd) (w.rev ac)))
    (fun cd => k6 w h ab ac ad ae af bc bd be bf cd)
private theorem k8 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) (be:¬R b e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bf:R b f => Or.inl (w.redStar b a d f c e h.swap0.swap2.swap4.swap3 (w.rev ab) bd bf))
    (fun bf => k7 w h ab ac ad ae af bc bd be bf)
private theorem k9 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:R b d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun be:R b e => Or.inl (w.redStar b a d e c f h.swap0.swap2.swap3 (w.rev ab) bd be))
    (fun be => k8 w h ab ac ad ae af bc bd be)
private theorem k10 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:R d e) (df:R d f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ef:R e f => Or.inl (w.redCycle3 d e f a b c h.swap2.swap1.swap0.swap3.swap2.swap1.swap4.swap3.swap2 de ef (w.rev df)))
    (fun ef => Or.inr (w.blueAntiPath c a b e d f h.swap1.swap0.swap3 (w.revn bc) ce cd cf ae ad af bd bf ef))
private theorem k11 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) (de:R d e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun df:R d f => k10 w h ad ae af bc bd bf cd ce cf de df)
    (fun df => Or.inr (w.blueAntiPath c a b d e f h.swap1.swap0 (w.revn bc) cd ce cf ad ae af be bf df))
private theorem k12 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) (cf:¬R c f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun de:R d e => k11 w h ad ae af bc bd be bf cd ce cf de)
    (fun de => Or.inr (w.blueAntiPath c a b d f e h.swap1.swap0.swap4 (w.revn bc) cd cf ce ad af ae bf be de))
private theorem k13 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => k4 w h.swap1.swap4.swap3 ac ab af ad ae (w.revn bc) cf cd ce bf bd be)
    (fun cf => k12 w h ad ae af bc bd be bf cd ce cf)
private theorem k14 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ce:R c e => k9 w h.swap1.swap3 ac ab ae ad af (w.revn bc) ce)
    (fun ce => k13 w h ab ac ad ae af bc bd be bf cd ce)
private theorem k15 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cd:R c d => k9 w h.swap1 ac ab ad ae af (w.revn bc) cd)
    (fun cd => k14 w h ab ac ad ae af bc bd be bf cd)
private theorem k16 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bf:R b f => k7 w h.swap4.swap3 ab ac af ad ae bc bf bd be)
    (fun bf => k15 w h ab ac ad ae af bc bd be bf)
private theorem k17 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun be:R b e => k8 w h.swap3 ab ac ae ad af bc be bd)
    (fun be => k16 w h ab ac ad ae af bc bd be)
private theorem k18 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bd:R b d => k9 w h ab ac ad ae af bc bd)
    (fun bd => k17 w h ab ac ad ae af bc bd)
private theorem k19 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bc:R b c => Or.inl (w.redCycle3 a b c d e f h ab bc (w.rev ac)))
    (fun bc => k18 w h ab ac ad ae af bc)
private theorem k20 (ab:R a b) (ac:R a c) (ad:¬R a d) (ae:¬R a e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun af:R a f => Or.inl (w.redStar a b c f d e h.swap4.swap3 ab ac af))
    (fun af => k19 w h ab ac ad ae af)
private theorem k21 (ab:R a b) (ac:R a c) (ad:¬R a d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ae:R a e => Or.inl (w.redStar a b c e d f h.swap3 ab ac ae))
    (fun ae => k20 w h ab ac ad ae)
private theorem k22 (ab:R a b) (ac:R a c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ad:R a d => Or.inl (w.redStar a b c d e f h ab ac ad))
    (fun ad => k21 w h ab ac ad)
private theorem k23 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:R c d) (ce:¬R c e) (cf:¬R c f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun de:R d e => k22 w h.swap2.swap1.swap0.swap2.swap1.swap3.swap2 (w.rev cd) de)
    (fun de => Or.inr (w.blueAntiPath b a c d f e h.swap0.swap4 bc bd bf be ad af ae cf ce de))
private theorem k24 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:R c d) (ce:¬R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => k22 w h.swap1.swap0.swap2.swap1.swap4.swap3.swap2 cd cf)
    (fun cf => k23 w h ad ae af bc bd be bf cd ce cf)
private theorem k25 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:R c d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ce:R c e => k22 w h.swap1.swap0.swap2.swap1.swap3.swap2 cd ce)
    (fun ce => k24 w h ad ae af bc bd be bf cd ce)
private theorem k26 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) (ce:¬R c e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cf:R c f => k25 w h.swap4.swap3 af ad ae bc bf bd be cf)
    (fun cf => k12 w h ad ae af bc bd be bf cd ce cf)
private theorem k27 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) (cd:¬R c d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ce:R c e => k25 w h.swap3 ae ad af bc be bd bf ce)
    (fun ce => k26 w h ad ae af bc bd be bf cd ce)
private theorem k28 (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) (bf:¬R b f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun cd:R c d => k25 w h ad ae af bc bd be bf cd)
    (fun cd => k27 w h ad ae af bc bd be bf cd)
private theorem k29 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) (be:¬R b e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bf:R b f => k15 w h.swap0.swap4.swap3.swap2 (w.rev ab) bf bc bd be af ac ad ae)
    (fun bf => k28 w h ad ae af bc bd be bf)
private theorem k30 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun be:R b e => k22 w h.swap0.swap3.swap2 (w.rev ab) be)
    (fun be => k29 w h ab ac ad ae af bc bd be)
private theorem k31 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bd:R b d => k22 w h.swap0.swap2 (w.rev ab) bd)
    (fun bd => k30 w h ab ac ad ae af bc bd)
private theorem k32 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bc:R b c => k22 w h.swap0 (w.rev ab) bc)
    (fun bc => k31 w h ab ac ad ae af bc)
private theorem k33 (ab:R a b) (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun af:R a f => k19 w h.swap4.swap3.swap2 ab af ac ad ae)
    (fun af => k32 w h ab ac ad ae af)
private theorem k34 (ab:R a b) (ac:¬R a c) (ad:¬R a d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ae:R a e => k20 w h.swap3.swap2 ab ae ac ad)
    (fun ae => k33 w h ab ac ad ae)
private theorem k35 (ab:R a b) (ac:¬R a c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ad:R a d => k21 w h.swap2 ab ad ac)
    (fun ad => k34 w h ab ac ad)
private theorem k36 (ab:R a b) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ac:R a c => k22 w h ab ac)
    (fun ac => k35 w h ab ac)
private theorem k37 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) (bd:¬R b d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun be:R b e => k36 w h.swap0.swap3.swap2.swap1 be)
    (fun be => k28 w h.swap0.swap4.swap3.swap2 bc bd be af ac ad ae)
private theorem k38 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) (bc:¬R b c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bd:R b d => k36 w h.swap0.swap2.swap1 bd)
    (fun bd => k37 w h ac ad ae af bc bd)
private theorem k39 (ac:¬R a c) (ad:¬R a d) (ae:¬R a e) (af:¬R a f) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun bc:R b c => k36 w h.swap0.swap1 bc)
    (fun bc => k38 w h ac ad ae af bc)
private theorem k40 (ab:¬R a b) (ac:¬R a c) (ad:¬R a d) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ae:R a e => k33 w h.swap3.swap2.swap1 ae ab ac ad)
    (fun ae => k39 w h.swap4.swap3.swap2.swap1 ab ac ad ae)
private theorem k41 (ab:¬R a b) (ac:¬R a c) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ad:R a d => k34 w h.swap2.swap1 ad ab ac)
    (fun ad => k40 w h ab ac ad)
private theorem k42 (ab:¬R a b) : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ac:R a c => k35 w h.swap1 ac ab)
    (fun ac => k41 w h ab ac)
private theorem k43  : 1 ≤ s ∨ 4 ≤ t :=
  Classical.byCases (fun ab:R a b => k36 w h ab)
    (fun ab => k42 w h ab)
end
theorem six_vertex (w : Tests R s t) (a b c d e f : V) (h : Distinct a b c d e f) : 1 ≤ s ∨ 4 ≤ t := k43 w h
end SixZero
end
section
namespace SixBase
open SixVertex
variable {V : Type} {R B : V → V → Prop} {s t : Nat}
def Symm (R : V → V → Prop) : Prop :=
  ∀ {x y}, R x y → R y x
def Complement (R : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ R x y
private theorem injective {a b c d e f : V} (h : Distinct a b c d e f) :
    ∀ i j, row a b c d e f i = row a b c d e f j → i = j := by
  intro i j
  cases i <;> cases j
  · exact fun _ => rfl
  · exact fun he => False.elim (h.neab he)
  · exact fun he => False.elim (h.neac he)
  · exact fun he => False.elim (h.nead he)
  · exact fun he => False.elim (h.neae he)
  · exact fun he => False.elim (h.neaf he)
  · exact fun he => False.elim ((Ne.symm h.neab) he)
  · exact fun _ => rfl
  · exact fun he => False.elim (h.nebc he)
  · exact fun he => False.elim (h.nebd he)
  · exact fun he => False.elim (h.nebe he)
  · exact fun he => False.elim (h.nebf he)
  · exact fun he => False.elim ((Ne.symm h.neac) he)
  · exact fun he => False.elim ((Ne.symm h.nebc) he)
  · exact fun _ => rfl
  · exact fun he => False.elim (h.necd he)
  · exact fun he => False.elim (h.nece he)
  · exact fun he => False.elim (h.necf he)
  · exact fun he => False.elim ((Ne.symm h.nead) he)
  · exact fun he => False.elim ((Ne.symm h.nebd) he)
  · exact fun he => False.elim ((Ne.symm h.necd) he)
  · exact fun _ => rfl
  · exact fun he => False.elim (h.nede he)
  · exact fun he => False.elim (h.nedf he)
  · exact fun he => False.elim ((Ne.symm h.neae) he)
  · exact fun he => False.elim ((Ne.symm h.nebe) he)
  · exact fun he => False.elim ((Ne.symm h.nece) he)
  · exact fun he => False.elim ((Ne.symm h.nede) he)
  · exact fun _ => rfl
  · exact fun he => False.elim (h.neef he)
  · exact fun he => False.elim ((Ne.symm h.neaf) he)
  · exact fun he => False.elim ((Ne.symm h.nebf) he)
  · exact fun he => False.elim ((Ne.symm h.necf) he)
  · exact fun he => False.elim ((Ne.symm h.nedf) he)
  · exact fun he => False.elim ((Ne.symm h.neef) he)
  · exact fun _ => rfl
theorem coreRules (sy : Symm R) (swap : ∀ {x y}, x ≠ y → ¬ R x y → B x y)
    (r : Transfer R s) (blue : Transfer B t) : SixVertex.Tests R s t where
  rev := sy
  redFour := by
    intro a b c d e f h pab pbc pcd pda
    have hs := r cycleFour.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleFour.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pda)
      · exact pbc
      · exact pcd)
    omega
  redBow := by
    intro a b c d e f h pab pbc pca pad pde pea
    have hs := r bowTie.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases bowTie.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pca)
      · exact pad
      · exact (sy pea)
      · exact pbc
      · exact pde)
    omega
  blueSix := by
    intro a b c d e f h pab pbc pcd pde pef pfa
    have hs := blue cycleSix.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleSix.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact swap h.neab pab
      · exact swap h.neaf (fun hxy => pfa (sy hxy))
      · exact swap h.nebc pbc
      · exact swap h.necd pcd
      · exact swap h.nede pde
      · exact swap h.neef pef)
    omega
  blueIncident := by
    intro a b c d e f h pad pae pbc pbd pbe pcd pce pde
    have hs := blue kMinusIncident.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases kMinusIncident.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact swap h.nead pad
      · exact swap h.neae pae
      · exact swap h.nebc pbc
      · exact swap h.nebd pbd
      · exact swap h.nebe pbe
      · exact swap h.necd pcd
      · exact swap h.nece pce
      · exact swap h.nede pde)
    omega
  blueSeparate := by
    intro a b c d e f h pac pad pae pbc pbd pbe pce pde
    have hs := blue kMinusSeparate.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases kMinusSeparate.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact swap h.neac pac
      · exact swap h.nead pad
      · exact swap h.neae pae
      · exact swap h.nebc pbc
      · exact swap h.nebd pbd
      · exact swap h.nebe pbe
      · exact swap h.nece pce
      · exact swap h.nede pde)
    omega
theorem zeroRules (sy : Symm R) (swap : ∀ {x y}, x ≠ y → ¬ R x y → B x y)
    (r : Transfer R s) (blue : Transfer B t) : SixZero.Tests R s t where
  rev := sy
  redStar := by
    intro a b c d e f h pab pac pad
    have hs := r star.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases star.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact pac
      · exact pad)
    omega
  redCycle3 := by
    intro a b c d e f h pab pbc pca
    have hs := r cycleThree.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleThree.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pca)
      · exact pbc)
    omega
  redCycle4 := by
    intro a b c d e f h pab pbc pcd pda
    have hs := r cycleFour.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleFour.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pda)
      · exact pbc
      · exact pcd)
    omega
  redCycle5 := by
    intro a b c d e f h pab pbc pcd pde pea
    have hs := r cycleFive.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleFive.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pea)
      · exact pbc
      · exact pcd
      · exact pde)
    omega
  redCycle6 := by
    intro a b c d e f h pab pbc pcd pde pef pfa
    have hs := r cycleSix.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases cycleSix.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact pab
      · exact (sy pfa)
      · exact pbc
      · exact pcd
      · exact pde
      · exact pef)
    omega
  blueAntiPath := by
    intro a b c d e f h pac pad pae paf pbd pbe pbf pce pcf pdf
    have hs := blue antiPath.cert (row a b c d e f) (injective h) (by
      intro i j hA
      rcases antiPath.edges i j hA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact swap h.neac pac
      · exact swap h.nead pad
      · exact swap h.neae pae
      · exact swap h.neaf paf
      · exact swap h.nebd pbd
      · exact swap h.nebe pbe
      · exact swap h.nebf pbf
      · exact swap h.nece pce
      · exact swap h.necf pcf
      · exact swap h.nedf pdf)
    omega
theorem total (sy : Symm R) (sr : Transfer R s) (sb : Transfer (Complement R) t)
    {a b c d e f : V} (h : Distinct a b c d e f) : 6 ≤ s + t + 2 := by
  have symB : Symm (Complement R) :=
    fun {_ _} he => ⟨Ne.symm he.1, fun hx => he.2 (sy hx)⟩
  have rb : ∀ {x y}, x ≠ y → ¬ R x y → Complement R x y :=
    fun {_ _} ne neg => ⟨ne,neg⟩
  have br : ∀ {x y}, x ≠ y → ¬ Complement R x y → R x y :=
    fun {_ _} ne neg => Classical.byContradiction fun hxy => neg ⟨ne,hxy⟩
  have hs := SixVertex.six_vertex (coreRules sy rb sr sb) a b c d e f h
  have ht := SixVertex.six_vertex (coreRules symB br sb sr) a b c d e f h
  have us := SixZero.six_vertex (zeroRules sy rb sr sb) a b c d e f h
  have ut := SixZero.six_vertex (zeroRules symB br sb sr) a b c d e f h
  omega
theorem finSix {R : Fin 6 → Fin 6 → Prop} (sy : Symm R)
    (sr : Transfer R s) (sb : Transfer (Complement R) t) : 6 ≤ s + t + 2 :=
  total sy sr sb (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5)
    (by constructor <;> decide)
end SixBase
end
section
namespace SixBase
variable {V : Type} {R : V → V → Prop} {s t : Nat}
def Witness (R : V → V → Prop) (s : Nat) : Prop :=
  s = 0 ∨ ∃ (A : Mat) (n d : Nat) (f : Ix → V), Cert A n d ∧
    (∀ i j, f i = f j → i = j) ∧ (∀ i j, Edge A i j → R (f i) (f j)) ∧
      s + d ≤ n
private theorem maximize (P : Nat → Prop) (p0 : P 0)
    (n : Nat) (bound : ∀ m, P m → m ≤ n) :
    ∃ k, P k ∧ ∀ m, P m → m ≤ k := by
  induction n with
  | zero => exact ⟨0, p0, bound⟩
  | succ n ih =>
    by_cases pn : P (n+1)
    · exact ⟨n+1, pn, bound⟩
    · apply ih
      intro m pm
      have hm := bound m pm
      have ne : m ≠ n+1 := fun e => pn (e ▸ pm)
      omega
theorem best (R : V → V → Prop) : ∃ s, Witness R s ∧ Transfer R s := by
  have bound : ∀ u, Witness R u → u ≤ 6 := by
    rintro u (rfl | ⟨_,_,_,_,cert,_,_,hu⟩)
    · decide
    · have hn := cert.range.2
      omega
  obtain ⟨s, hs, top⟩ := maximize (Witness R) (Or.inl rfl) 6 bound
  refine ⟨s, hs, ?_⟩
  intro A n d cert f inj sub
  by_cases h : d ≤ n
  · have hnd := top (n-d) (Or.inr ⟨A, n, d, f, cert, inj, sub, by omega⟩)
    omega
  · omega
theorem certificates {R : Fin 6 → Fin 6 → Prop} (sy : Symm R) :
    ∃ s t, Witness R s ∧ Witness (Complement R) t ∧ 6 ≤ s + t + 2 := by
  obtain ⟨s,hs,sr⟩ := best R
  obtain ⟨t,ht,sb⟩ := best (Complement R)
  exact ⟨s,t,hs,ht,finSix sy sr sb⟩
theorem Witness.le (h : Witness R s) (trans : Transfer R t) : s ≤ t := by
  rcases h with rfl | ⟨A, n, d, f, cert, inj, sub, hn⟩
  · exact Nat.zero_le _
  · have hx := trans cert f inj sub
    omega
end SixBase
end
section
namespace SixBase
structure Scalars (K : Type) [Zero K] [Add K] where
  scale : Int → K → K
  left : ∀ x : K, 0 + x = x
  right : ∀ x : K, x + 0 = x
  shuffle : ∀ a b c d : K, (a+b)+(c+d) = (a+c)+(b+d)
  scale_zero : ∀ z, scale z 0 = 0
  one_scale : ∀ x, scale 1 x = x
  zero_scale : ∀ x, scale 0 x = 0
  scale_add : ∀ z x y, scale z (x+y) = scale z x + scale z y
  add_scale : ∀ z w x, scale (z+w) x = scale z x + scale w x
  scale_mul : ∀ z w x, scale (z*w) x = scale z (scale w x)
  cancel : ∀ z x, z ≠ 0 → scale z x = 0 → x = 0
abbrev Pair := Ix × Ix
def cells : List Pair :=
  [(.a,.b),(.a,.c),(.a,.d),(.a,.e),(.a,.f),
   (.b,.c),(.b,.d),(.b,.e),(.b,.f),
   (.c,.d),(.c,.e),(.c,.f),
   (.d,.e),(.d,.f),(.e,.f)]
theorem cells_nodup : cells.Nodup := by decide
theorem cells_iff (i j : Ix) : (i,j) ∈ cells ↔ num i < num j := by
  cases i <;> cases j <;> decide
variable {K : Type} [Zero K] [Add K] (m : Scalars K)
def dot (X : Pair → K) (f : Pair → Int) : List Pair → K
  | [] => 0
  | q :: qs => m.scale (f q) (X q) + dot X f qs
private theorem dot_zero (X : Pair → K) (f : Pair → Int) (l : List Pair)
    (h : ∀ q, q ∈ l → f q = 0) : dot m X f l = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [dot, h q (List.Mem.head _), m.zero_scale, m.left]
    exact ih fun p hp => h p (List.Mem.tail _ hp)
private theorem dot_ext (X : Pair → K) (f g : Pair → Int) (l : List Pair)
    (h : ∀ q, q ∈ l → X q ≠ 0 → f q = g q) : dot m X f l = dot m X g l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [dot, dot, ih (fun p hp => h p (List.Mem.tail _ hp))]
    by_cases hz : X q = 0
    · rw [hz, m.scale_zero, m.scale_zero]
    · rw [h q (List.Mem.head _) hz]
theorem dot_linear (X : Pair → K) (f g : Pair → Int) (z : Int) (l : List Pair) :
    dot m X (fun q => z * f q + g q) l =
      m.scale z (dot m X f l) + dot m X g l := by
  induction l with
  | nil =>
    change (0 : K) = m.scale z 0 + 0
    rw [m.scale_zero, m.right]
  | cons q l ih =>
    rw [dot, dot, dot, m.add_scale, m.scale_mul, ih, m.scale_add, m.shuffle]
private theorem dot_delta (X : Pair → K) (p : Pair) (z : Int) (l : List Pair)
    (nd : l.Nodup) (hp : p ∈ l) :
    dot m X (fun q => if p = q then z else 0) l = m.scale z (X p) := by
  induction l with
  | nil => cases hp
  | cons q l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    rw [dot]
    by_cases he : p = q
    · subst q
      rw [if_pos rfl, dot_zero m X _ l (by
        intro q hq
        exact if_neg (fun hpq : p = q => hn (hpq.symm ▸ hq))), m.right]
    · rw [if_neg he, m.zero_scale, m.left]
      exact ih hd ((List.mem_cons.mp hp).resolve_left he)
def EvaluatesToZero (X : Pair → K) (A S : Mat) : Prop :=
  ∀ t, dot m X (fun q => coeff A S q.1 q.2 t) cells = 0
private theorem dot_lin {X : Pair → K} {A S : Mat}
    (h : EvaluatesToZero m X A S) (ts : List (Int × Test)) :
    dot m X (fun q => lin A S q.1 q.2 ts) cells = 0 := by
  induction ts with
  | nil => exact dot_zero m X _ _ (fun _ _ => rfl)
  | cons e ts ih =>
    obtain ⟨z,t⟩ := e
    change dot m X (fun q => z * coeff A S q.1 q.2 t + lin A S q.1 q.2 ts) cells = 0
    rw [dot_linear m X (fun q => coeff A S q.1 q.2 t)
        (fun q => lin A S q.1 q.2 ts) z cells, h t, ih, m.scale_zero, m.right]
theorem Identifies.zeroUpper {A S : Mat} {n : Nat} (cert : Identifies A S n)
    (X : Pair → K) (supp : ∀ p, p ∈ cells → X p ≠ 0 → Missing A n p.1 p.2)
    (eq : EvaluatesToZero m X A S) : ∀ p, p ∈ cells → X p = 0 := by
  intro p hp'
  by_cases xp : X p = 0
  · exact xp
  · have hp := supp p hp' xp
    obtain ⟨z, ts, nz, hts⟩ := cert p.1 p.2 hp
    have ext : dot m X (fun q => lin A S q.1 q.2 ts) cells =
        dot m X (fun q => if p = q then z else 0) cells := by
      apply dot_ext
      intro q hq xq
      rw [hts _ _ (supp q hq xq)]
      by_cases h : p = q
      · subst q
        rw [if_pos ⟨rfl,rfl⟩, if_pos rfl]
      · rw [if_neg (fun e => h (Prod.ext e.1 e.2)), if_neg h]
    apply m.cancel z _ nz
    rw [← dot_delta m X p z cells cells_nodup ((cells_iff p.1 p.2).mpr hp.1),
        ← ext, dot_lin m eq ts]
end SixBase
end
section
namespace SixBase
def vertices : List Ix := [.a,.b,.c,.d,.e,.f]
def square : List Pair := vertices.flatMap (fun i => vertices.map (fun j => (i,j)))
def flip (p : Pair) : Pair := (p.2,p.1)
def arranged : List Pair := (cells ++ cells.map flip) ++ vertices.map (fun i => (i,i))
set_option maxHeartbeats 1600000 in
theorem rearrange : square.Perm arranged := by
  apply (List.perm_ext_iff_of_nodup (by decide : square.Nodup)
    (by decide : arranged.Nodup)).mpr
  rintro ⟨i,j⟩
  cases i <;> cases j <;> decide
theorem vertex (i : Ix) : i ∈ vertices := by cases i <;> decide
variable {K I J : Type} [Zero K] [Add K] (m : Scalars K)
def totalOn (f : I → K) : List I → K
  | [] => 0
  | x :: xs => f x + totalOn f xs
include m in
theorem Scalars.assoc (a b c : K) : (a+b)+c = a+(b+c) := by
  have h := m.shuffle a b 0 c
  rw [m.left, m.right] at h
  exact h
include m in
theorem Scalars.swap (a b c : K) : a+(b+c) = b+(a+c) := by
  have h := m.shuffle 0 a b c
  rw [m.left, m.left] at h
  exact h
theorem totalOn_eq (f g : I → K) (l : List I)
    (h : ∀ i, f i = g i) : totalOn f l = totalOn g l := by
  rw [funext h]
include m
theorem totalOn_zero (f : I → K) (l : List I) (h : ∀ i, i ∈ l → f i = 0) :
    totalOn f l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [totalOn, h i (List.Mem.head _), m.left]
    exact ih fun j hj => h j (List.Mem.tail _ hj)
theorem totalOn_one (f : I → K) (l : List I) (i : I)
    (nd : l.Nodup) (hi : i ∈ l) (h : ∀ j, j ≠ i → f j = 0) :
    totalOn f l = f i := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [totalOn, totalOn_zero m f l (by
        intro k hk
        exact h k (fun e => hn (e ▸ hk))), m.right]
    · rw [totalOn, h j (fun e => hn (e.symm ▸ hi)), m.left, ih hd hi]
theorem totalOn_add (f g : I → K) (l : List I) :
    totalOn (fun i => f i + g i) l = totalOn f l + totalOn g l := by
  induction l with
  | nil => exact (m.right 0).symm
  | cons i l ih => rw [totalOn, totalOn, totalOn, ih, m.shuffle]
theorem totalOn_append (f : I → K) (l k : List I) :
    totalOn f (l ++ k) = totalOn f l + totalOn f k := by
  induction l with
  | nil => exact (m.left _).symm
  | cons i l ih =>
    change f i + totalOn f (l ++ k) = (f i + totalOn f l) + totalOn f k
    rw [ih, m.assoc]
theorem totalOn_perm (f : I → K) {l k : List I} (h : l.Perm k) :
    totalOn f l = totalOn f k := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [totalOn, totalOn, ih]
  | swap i j l => exact m.swap (f j) (f i) (totalOn f l)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
omit m in
theorem totalOn_map (f : J → K) (g : I → J) (l : List I) :
    totalOn f (l.map g) = totalOn (fun i => f (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, totalOn, totalOn, ih]
theorem totalOn_flat (f : J → K) (g : I → List J) (l : List I) :
    totalOn f (l.flatMap g) = totalOn (fun i => totalOn f (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change totalOn f (g i ++ l.flatMap g) = totalOn f (g i) +
      totalOn (fun j => totalOn f (g j)) l
    rw [totalOn_append m, ih]
theorem dot_as_sum (X : Pair → K) (f : Pair → Int) (l : List Pair) :
    dot m X f l = totalOn (fun p => m.scale (f p) (X p)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [dot, totalOn, ih]
theorem dot_full (X : Pair → K) (f : Pair → Int) :
    dot m X f square =
      totalOn (fun i => totalOn (fun j => m.scale (f (i,j)) (X (i,j))) vertices) vertices := by
  rw [dot_as_sum, square, totalOn_flat m]
  apply totalOn_eq
  intro i
  rw [totalOn_map]
theorem dot_symmetric (X : Pair → K) (f : Pair → Int)
    (diag : ∀ i, X (i,i) = 0) (sym : ∀ i j, X (i,j) = X (j,i)) :
    dot m X f square = dot m X (fun p => f p + f (flip p)) cells := by
  rw [dot_as_sum, totalOn_perm m _ rearrange, arranged,
      totalOn_append m, totalOn_append m, totalOn_map, totalOn_map]
  rw [totalOn_zero m _ vertices (by
    intro i _
    rw [diag, m.scale_zero]), m.right, ← totalOn_add m, dot_as_sum]
  apply totalOn_eq
  rintro ⟨i,j⟩
  change m.scale (f (i,j)) (X (i,j)) + m.scale (f (j,i)) (X (j,i)) =
    m.scale (f (i,j) + f (j,i)) (X (i,j))
  rw [sym j i, m.add_scale]
end SixBase
end
section
namespace SixBase
structure Domain (K : Type) [Zero K] [Add K] [Sub K] [Mul K]
    extends Scalars K where
  cast : Int → K
  scale_as_mul : ∀ z x, scale z x = cast z * x
  mul_zero : ∀ x : K, x * 0 = 0
  mul_comm : ∀ x y : K, x*y = y*x
  mul_assoc : ∀ x y z : K, x*y*z = x*(y*z)
  add_mul : ∀ x y z : K, (x+y)*z = x*z + y*z
  sub_mul : ∀ x y z : K, (x-y)*z = x*z - y*z
  cross : ∀ x y z : K, (x-y) + (y-z) = x-z
  diff_add : ∀ a b c d : K, (a+b)-(c+d) = (a-c)+(b-d)
  diff_left : ∀ a b c : K, (a+b)-(a+c) = b-c
  diff_right : ∀ a b c : K, (a+b)-(c+b) = a-c
  sub_ne : ∀ x y : K, x ≠ y → x-y ≠ 0
  add_cancel : ∀ x y z : K, x+z = y+z → x = y
  mul_cancel : ∀ x y z : K, z ≠ 0 → x*z = y*z → x = y
variable {K : Type} [Zero K] [Add K] [Sub K] [Mul K] (D : Domain K)
include D
theorem Domain.mul_sub (a b c : K) : a*(b-c) = a*b - a*c := by
  rw [D.mul_comm, D.sub_mul, D.mul_comm b, D.mul_comm c]
theorem Domain.deltaTwo (y x : K) : y*y - x*x = (y+x)*(y-x) := by
  rw [D.add_mul, D.mul_sub, D.mul_sub, D.mul_comm y x, D.cross]
theorem Domain.deltaStep (y x v u g : K) (h : v-u = g*(y-x)) :
    v*y - u*x = (g*y+u)*(y-x) := by
  calc
    _ = (v*y-u*y)+(u*y-u*x) := (D.cross ..).symm
    _ = (v-u)*y + u*(y-x) := by rw [D.sub_mul, D.mul_sub]
    _ = (g*y+u)*(y-x) := by
      rw [h, D.add_mul, D.mul_assoc, D.mul_comm (y-x) y, D.mul_assoc g]
def Quad (a b x : K) : Prop := x*x = a + b*x
def Cubic (a b c x : K) : Prop := x*x*x = (a+b*x)+c*(x*x)
theorem Domain.quad (a b x y : K) (hx : Quad a b x) (hy : Quad a b y)
    (h : y ≠ x) : y+x = b := by
  apply D.mul_cancel _ _ (y-x) (D.sub_ne y x h)
  rw [← D.deltaTwo, hx, hy, D.diff_left, D.mul_sub]
theorem Domain.cubic (a b c x y : K) (hx : Cubic a b c x) (hy : Cubic a b c y)
    (h : y ≠ x) : (y+x)*y + x*x = b + c*(y+x) := by
  apply D.mul_cancel _ _ (y-x) (D.sub_ne y x h)
  rw [← D.deltaStep y x (y*y) (x*x) (y+x) (D.deltaTwo y x), hx, hy,
      D.diff_add, D.diff_left, ← D.mul_sub, ← D.mul_sub, D.deltaTwo,
      D.add_mul b, D.mul_assoc c]
theorem Domain.cubicThree (a b c x y z : K) (hx : Cubic a b c x)
    (hy : Cubic a b c y) (hz : Cubic a b c z) (hyx : y ≠ x)
    (hzx : z ≠ x) (hzy : z ≠ y) : z+(y+x) = c := by
  apply D.mul_cancel _ _ (z-y) (D.sub_ne z y hzy)
  calc
    _ = (z+x)*z - (y+x)*y := by
      rw [D.add_mul, D.mul_comm z (z-y), D.sub_mul, D.mul_sub (y+x)]
      calc
        _ = (((z+x)-(y+x))*z)+((y+x)*z-(y+x)*y) := by
          rw [D.diff_right, D.sub_mul]
        _ = _ := by rw [D.sub_mul, D.cross]
    _ = ((z+x)*z + x*x) - ((y+x)*y + x*x) := (D.diff_right ..).symm
    _ = c*(z-y) := by
      rw [D.cubic a b c x z hx hz hzx, D.cubic a b c x y hx hy hyx,
          D.diff_left, ← D.mul_sub, D.diff_right]
theorem Domain.quadBound (a b : K) (l : List K)
    (nd : l.Nodup) (h : ∀ x, x ∈ l → Quad a b x) : l.length ≤ 2 := by
  match l with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_succ _
  | [_,_] => exact Nat.le_refl _
  | x :: y :: z :: _ =>
    simp only [List.nodup_cons] at nd
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hz := h z (by simp)
    have hyx : y ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hzx : z ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hzy : z ≠ y := fun e => nd.2.1 (by rw [← e]; simp)
    exact False.elim (hzy (D.add_cancel _ _ x
      ((D.quad _ _ _ _ hx hz hzx).trans (D.quad _ _ _ _ hx hy hyx).symm)))
theorem Domain.cubicBound (a b c : K) (l : List K)
    (nd : l.Nodup) (h : ∀ x, x ∈ l → Cubic a b c x) : l.length ≤ 3 := by
  match l with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_succ_of_le (Nat.le_succ _)
  | [_,_] => exact Nat.le_succ _
  | [_,_,_] => exact Nat.le_refl _
  | x :: y :: z :: w :: _ =>
    simp only [List.nodup_cons] at nd
    have hx := h x (by simp)
    have hy := h y (by simp)
    have hz := h z (by simp)
    have hw := h w (by simp)
    have hyx : y ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hzx : z ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hwx : w ≠ x := fun e => nd.1 (by rw [← e]; simp)
    have hzy : z ≠ y := fun e => nd.2.1 (by rw [← e]; simp)
    have hwy : w ≠ y := fun e => nd.2.1 (by rw [← e]; simp)
    have hwz : w ≠ z := fun e => nd.2.2.1 (by rw [← e]; simp)
    exact False.elim (hwz (D.add_cancel _ _ (y+x)
      ((D.cubicThree _ _ _ _ _ _ hx hy hw hyx hwx hwy).trans
        (D.cubicThree _ _ _ _ _ _ hx hy hz hyx hzx hzy).symm)))
end SixBase
end
section
namespace SixBase
variable {K I J : Type} [Zero K] [Add K] (m : Scalars K)
def act (A : Mat) (x : Ix → K) (i : Ix) :=
  totalOn (fun j => m.scale (A i j) (x j)) vertices
include m
theorem totalOn_commute (f : I → J → K) (l : List I) (s : List J) :
    totalOn (fun i => totalOn (f i) s) l =
      totalOn (fun j => totalOn (fun i => f i j) l) s := by
  induction l with
  | nil =>
    symm
    exact totalOn_zero m _ _ (fun _ _ => rfl)
  | cons i l ih =>
    change totalOn (f i) s + totalOn (fun k => totalOn (f k) s) l =
      totalOn (fun j => f i j + totalOn (fun k => f k j) l) s
    rw [ih, totalOn_add m]
theorem totalOn_scale (z : Int) (f : I → K) (l : List I) :
    totalOn (fun i => m.scale z (f i)) l = m.scale z (totalOn f l) := by
  induction l with
  | nil => exact (m.scale_zero z).symm
  | cons i l ih => rw [totalOn, totalOn, m.scale_add, ih]
theorem prod_scale (A B : Mat) (i j : Ix) (t : K) :
    m.scale (prod A B i j) t =
      totalOn (fun k => m.scale (A i k) (m.scale (B k j) t)) vertices := by
  simp only [prod, vertices, totalOn, m.add_scale, m.scale_mul, m.assoc, m.right]
theorem act_prod (A B : Mat) (x : Ix → K) (i : Ix) :
    act m (prod A B) x i = act m A (act m B x) i := by
  let f := fun j k => m.scale (A i k) (m.scale (B k j) (x j))
  calc
    _ = totalOn (fun j => totalOn (f j) vertices) vertices :=
      totalOn_eq _ _ _ fun j => prod_scale m A B i j (x j)
    _ = totalOn (fun k => totalOn (fun j => f j k) vertices) vertices :=
      totalOn_commute m f vertices vertices
    _ = act m A (act m B x) i :=
      totalOn_eq _ _ _ fun k =>
        totalOn_scale m (A i k) (fun j => m.scale (B k j) (x j)) vertices
theorem act_linear {n : Nat} (P A S : Mat) (x : Ix → K) (i : Ix) (a b c : Int)
    (pad : ∀ j, n ≤ num j → x j = 0)
    (h : ∀ j, num j < n → P i j = (if i = j then a else 0) + b*A i j + c*S i j) :
    act m P x i = m.scale a (x i) + m.scale b (act m A x i) + m.scale c (act m S x i) := by
  let diag := fun j => m.scale (if i = j then a else 0) (x j)
  let u := fun j => m.scale b (m.scale (A i j) (x j))
  let v := fun j => m.scale c (m.scale (S i j) (x j))
  have dh : totalOn diag vertices = m.scale a (x i) := by
    rw [totalOn_one m diag vertices i (by decide) (vertex i) (by
      intro j hj
      simp only [diag, if_neg (Ne.symm hj), m.zero_scale])]
    simp only [diag, if_true]
  have uh : totalOn u vertices = m.scale b (act m A x i) :=
    totalOn_scale m b (fun j => m.scale (A i j) (x j)) vertices
  have vh : totalOn v vertices = m.scale c (act m S x i) :=
    totalOn_scale m c (fun j => m.scale (S i j) (x j)) vertices
  rw [← dh, ← uh, ← vh, ← totalOn_add m, ← totalOn_add m]
  apply totalOn_eq
  intro j
  by_cases h' : num j < n
  · rw [h j h', m.add_scale, m.add_scale, m.scale_mul, m.scale_mul]
  · simp only [diag, u, v, pad j (Nat.le_of_not_gt h'), m.scale_zero, m.right]
omit m
variable [Sub K] [Mul K] (D : Domain K)
include D in
theorem Domain.mul_add (a b c : K) : a*(b+c) = a*b+a*c := by
  rw [D.mul_comm, D.add_mul, D.mul_comm b, D.mul_comm c]
include D in
theorem totalOn_mul (z : K) (f : I → K) (l : List I) :
    totalOn (fun i => z * f i) l = z * totalOn f l := by
  induction l with
  | nil => exact (D.mul_zero z).symm
  | cons i l ih => rw [totalOn, totalOn, D.mul_add, ih]
theorem act_mul (A : Mat) (x : Ix → K) (z : K) (i : Ix) :
    act D.toScalars A (fun j => z * x j) i = z * act D.toScalars A x i := by
  unfold act
  rw [← totalOn_mul D]
  apply totalOn_eq
  intro j
  rw [D.scale_as_mul, D.scale_as_mul, ← D.mul_assoc, D.mul_comm (D.cast _), D.mul_assoc]
end SixBase
end
section
namespace SixBase
variable {K : Type} [Zero K] [Add K] [Sub K] [Mul K] (D : Domain K)
def Eigen (A : Mat) (n : Nat) (z : K) : Prop :=
  ∃ x : Ix → K, (∃ i, x i ≠ 0) ∧ (∀ i, n ≤ num i → x i = 0) ∧
    ∀ i, act D.toScalars A x i = z * x i
def Few (A : Mat) (n d : Nat) : Prop :=
  ∀ l : List K, l.Nodup → (∀ z, z ∈ l → Eigen D A n z) → l.length ≤ d
theorem power_two {A : Mat} {x : Ix → K} {z : K}
    (h : ∀ i, act D.toScalars A x i = z * x i) (i : Ix) :
    act D.toScalars (prod A A) x i = (z*z) * x i := by
  rw [act_prod, funext h, act_mul D, h i, D.mul_assoc]
theorem power_three {A : Mat} {x : Ix → K} {z : K}
    (h : ∀ i, act D.toScalars A x i = z * x i) (i : Ix) :
    act D.toScalars (prod A (prod A A)) x i = (z*z*z) * x i := by
  rw [act_prod, funext (power_two D h), act_mul D, h i, D.mul_assoc (z*z)]
theorem Cert.few {A : Mat} {n d : Nat} (cert : Cert A n d) : Few D A n d := by
  obtain ⟨S,a,b,c,deg,hs,hp,_⟩ := cert.checks
  have he : prod A A = S := funext fun i => funext (hs i)
  subst S
  intro l nd eig
  rcases deg with rfl | ⟨rfl,rfl⟩
  · apply D.cubicBound (D.cast a) (D.cast b) (D.cast c) l nd
    intro z hz
    obtain ⟨x,⟨i,hi⟩,pad,hx⟩ := eig z hz
    have ni : num i < n := Nat.lt_of_not_ge fun ge => hi (pad i ge)
    have h := act_linear D.toScalars (prod A (prod A A)) A (prod A A) x i a b c pad
      (fun j nj => hp i j ni nj)
    rw [power_three D hx, hx i, power_two D hx] at h
    simp only [D.scale_as_mul, ← D.mul_assoc, ← D.add_mul] at h
    rw [D.mul_assoc (D.cast c) z z] at h
    exact D.mul_cancel _ _ _ hi h
  · apply D.quadBound (D.cast a) (D.cast b) l nd
    intro z hz
    obtain ⟨x,⟨i,hi⟩,pad,hx⟩ := eig z hz
    have ni : num i < n := Nat.lt_of_not_ge fun ge => hi (pad i ge)
    have h := act_linear D.toScalars (prod A A) A (prod A A) x i a b 0 pad
      (fun j nj => hp i j ni nj)
    rw [power_two D hx, hx i, D.zero_scale, D.right] at h
    simp only [D.scale_as_mul, ← D.mul_assoc, ← D.add_mul] at h
    exact D.mul_cancel _ _ _ hi h
end SixBase
end
section
namespace SixBase
variable {K : Type} [Zero K] [Add K] (m : Scalars K)
def leftProduct (A : Mat) (X : Pair → K) (i j : Ix) : K :=
  totalOn (fun u => m.scale (A i u) (X (u,j))) vertices
def rightProduct (X : Pair → K) (A : Mat) (i j : Ix) : K :=
  totalOn (fun u => m.scale (A u j) (X (i,u))) vertices
def traceRight (X : Pair → K) (S : Mat) : K :=
  totalOn (fun i => rightProduct m X S i i) vertices
def leftCoeff (A : Mat) (i j : Ix) (p : Pair) : Int :=
  if j = p.2 then A i p.1 else 0
def rightCoeff (A : Mat) (i j : Ix) (p : Pair) : Int :=
  if i = p.1 then A p.2 j else 0
theorem evalLeft (X : Pair → K) (A : Mat) (i j : Ix) :
    dot m X (leftCoeff A i j) square = leftProduct m A X i j := by
  rw [dot_full, leftProduct]
  apply totalOn_eq
  intro u
  rw [totalOn_one m _ vertices j (by decide) (vertex j) (by
    intro v hv
    simp only [leftCoeff, if_neg (Ne.symm hv), m.zero_scale])]
  simp only [leftCoeff, if_true]
theorem evalRight (X : Pair → K) (A : Mat) (i j : Ix) :
    dot m X (rightCoeff A i j) square = rightProduct m X A i j := by
  rw [dot_full, rightProduct]
  rw [totalOn_one m _ vertices i (by decide) (vertex i) (by
    intro u hu
    apply totalOn_zero m
    intro v _
    simp only [rightCoeff, if_neg (Ne.symm hu), m.zero_scale])]
  simp only [rightCoeff, if_true]
theorem evalComm {X : Pair → K} (diag : ∀ i, X (i,i) = 0)
    (sym : ∀ i j, X (i,j) = X (j,i)) (A S : Mat) (i j : Ix)
    (eq : leftProduct m A X i j = rightProduct m X A i j) :
    dot m X (fun p => coeff A S p.1 p.2 (.comm i j)) cells = 0 := by
  let f : Pair → Int := fun q => -1 * rightCoeff A i j q + leftCoeff A i j q
  have h : (fun p : Pair => coeff A S p.1 p.2 (.comm i j)) =
      (fun p => f p + f (flip p)) := by
    funext p
    rcases p with ⟨u,v⟩
    simp only [coeff, f, leftCoeff, rightCoeff, flip]
    omega
  rw [h, ← dot_symmetric m X f diag sym]
  unfold f
  rw [dot_linear, evalRight, evalLeft, eq]
  let x := rightProduct m X A i j
  calc
    m.scale (-1) x + x = m.scale (-1) x + m.scale 1 x := by rw [m.one_scale]
    _ = 0 := by rw [← m.add_scale, show (-1 : Int) + 1 = 0 by decide, m.zero_scale]
theorem evalTrace {X : Pair → K} (diag : ∀ i, X (i,i) = 0)
    (sym : ∀ i j, X (i,j) = X (j,i)) (A S : Mat)
    (eq : traceRight m X S = 0) :
    dot m X (fun p => coeff A S p.1 p.2 .traceTwo) cells = 0 := by
  let f : Pair → Int := fun p => S p.2 p.1
  have h : (fun p : Pair => coeff A S p.1 p.2 .traceTwo) =
      (fun p => f p + f (flip p)) := by
    funext p
    exact Int.add_comm _ _
  rw [h, ← dot_symmetric m X f diag sym, dot_full]
  exact eq
def SmallSMP (A : Mat) (n : Nat) : Prop :=
  ∀ X : Pair → K, (∀ i j, X (i,j) = X (j,i)) → (∀ i, X (i,i) = 0) →
    (∀ i j, n ≤ num j → X (i,j) = 0) →
    (∀ i j, A i j ≠ 0 → X (i,j) = 0) →
    (∀ i j, leftProduct m A X i j = rightProduct m X A i j) →
    traceRight m X (prod A A) = 0 → ∀ p, X p = 0
theorem num_injective (i j : Ix) : num i = num j → i = j := by
  cases i <;> cases j <;> decide
theorem Cert.smp {A : Mat} {n d : Nat} (cert : Cert A n d) : SmallSMP m A n := by
  obtain ⟨S,_,_,_,_,hs,_,hi⟩ := cert.checks
  have he : prod A A = S := funext fun i => funext (hs i)
  subst S
  intro X sym diag pad supp comm tr
  have ev : EvaluatesToZero m X A (prod A A) := by
    intro t
    cases t with
    | comm i j => exact evalComm m diag sym A _ i j (comm i j)
    | traceTwo => exact evalTrace m diag sym A _ tr
  have zero := hi.zeroUpper m X (by
    rintro ⟨i,j⟩ hp hx
    refine ⟨(cells_iff i j).mp hp, ?_, ?_⟩
    · exact Nat.lt_of_not_ge fun ge => hx (pad i j ge)
    · exact Classical.byContradiction fun nz => hx (supp i j nz)) ev
  rintro ⟨i,j⟩
  rcases Nat.lt_trichotomy (num i) (num j) with h | h | h
  · exact zero _ ((cells_iff i j).mpr h)
  · rw [num_injective _ _ h, diag]
  · rw [sym i j]
    exact zero _ ((cells_iff j i).mpr h)
end SixBase
end
section
namespace SixBase
variable {V K : Type} [Zero K] [Add K] [Sub K] [Mul K] (D : Domain K)
variable {R : V → V → Prop} {s t : Nat}
structure Embedded (R : V → V → Prop) (A : Mat) (n d : Nat) (f : Ix → V) : Prop where
  range : 1 ≤ n ∧ n ≤ 6
  symmetric : ∀ i j, A i j = A j i
  padded : ∀ i j, n ≤ num j → A i j = 0
  smp : SmallSMP D.toScalars A n
  few : Few D A n d
  injective : ∀ i j, f i = f j → i = j
  subgraph : ∀ i j, Edge A i j → R (f i) (f j)
def Saving (R : V → V → Prop) (s : Nat) : Prop :=
  s = 0 ∨ ∃ A n d f, Embedded D R A n d f ∧ s + d ≤ n
theorem Cert.embedded {A : Mat} {n d : Nat} (h : Cert A n d)
    {f : Ix → V} (hi : ∀ i j, f i = f j → i = j)
    (he : ∀ i j, Edge A i j → R (f i) (f j)) :
    Embedded D R A n d f :=
  ⟨h.range, h.symmetric, h.padded, h.smp D.toScalars, h.few D, hi, he⟩
theorem Witness.saving (w : Witness R s) : Saving D R s := by
  rcases w with h | ⟨A,n,d,f,c,hi,he,hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨A,n,d,f,c.embedded D hi he,hn⟩
theorem spectralPair {R : Fin 6 → Fin 6 → Prop} (sy : Symm R) :
    ∃ s t, Saving D R s ∧ Saving D (Complement R) t ∧ 6 ≤ s + t + 2 := by
  obtain ⟨s,t,hs,ht,total⟩ := certificates sy
  exact ⟨s,t,hs.saving D,ht.saving D,total⟩
def SubgraphLaw (R : V → V → Prop) (s : Nat) : Prop :=
  ∀ {A n d f}, Embedded D R A n d f → n ≤ s + d
theorem transfer (h : SubgraphLaw D R s) : Transfer R s :=
  fun {_ _ _} cert _ hi he => h (cert.embedded D hi he)
theorem six_spectral {R : Fin 6 → Fin 6 → Prop} (sy : Symm R)
    (sr : SubgraphLaw D R s) (sb : SubgraphLaw D (Complement R) t) :
    6 ≤ s + t + 2 := finSix sy (transfer D sr) (transfer D sb)
end SixBase
end
section
namespace Combined
variable {n : Nat}
private theorem skipIndex {k : Nat} (v : Fin k) :
    ∃ f : Fin (k-1) → Fin k, Function.Injective f ∧ ∀ i, f i ≠ v := by
  let f : Fin (k-1) → Fin k := fun i =>
    ⟨if i.val < v.val then i.val else i.val+1, by split <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have e := congrArg Fin.val h
    dsimp only [f] at e
    split at e <;> split at e <;> exact Fin.ext (by omega)
  · intro i h
    have e := congrArg Fin.val h
    dsimp only [f] at e
    split at e <;> omega
private theorem omitList (l : List (Fin n)) :
    ∃ f : Fin (n-l.length) → Fin n, Function.Injective f ∧ ∀ i, f i ∉ l := by
  induction l with
  | nil => exact ⟨fun i => i, fun _ _ e => e, fun _ => List.not_mem_nil⟩
  | cons x l ih =>
    obtain ⟨f,hf,avoid⟩ := ih
    rw [List.length_cons, ← Nat.sub_sub]
    by_cases h : ∃ i, f i = x
    · obtain ⟨j,hj⟩ := h
      obtain ⟨p,hp,hj'⟩ := skipIndex j
      refine ⟨fun i => f (p i), fun _ _ e => hp (hf e), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with e|e
      · exact hj' i (hf (e.trans hj.symm))
      · exact avoid _ e
    · let p : Fin (n-l.length-1) → Fin (n-l.length) := fun i => ⟨i.val,by omega⟩
      have hp : Function.Injective p := by
        intro i j e
        have := congrArg Fin.val e
        exact Fin.ext this
      refine ⟨fun i => f (p i), fun _ _ e => hp (hf e), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with e|e
      · exact h ⟨_,e⟩
      · exact avoid _ e
private theorem twoOutside (hn : 6 ≤ n) (a b c d : Fin n) :
    ∃ i j, i ≠ j ∧
      (i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d) ∧
      (j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d) := by
  obtain ⟨p,hp,avoid⟩ := omitList [a,b,c,d]
  have out (i) : p i ≠ a ∧ p i ≠ b ∧ p i ≠ c ∧ p i ≠ d := by
    have h := avoid i
    simp only [List.mem_cons] at h
    exact ⟨fun he => h (.inl he), fun he => h (.inr (.inl he)),
      fun he => h (.inr (.inr (.inl he))), fun he => h (.inr (.inr (.inr (.inl he))))⟩
  let i : Fin (n-[a,b,c,d].length) := ⟨0,by simp only [List.length_cons,List.length_nil]; omega⟩
  let j : Fin (n-[a,b,c,d].length) := ⟨1,by simp only [List.length_cons,List.length_nil]; omega⟩
  refine ⟨p i,p j,?_,out i,out j⟩
  intro h
  exact (by decide : (0:Nat) ≠ 1) (congrArg Fin.val (hp h))
variable {G : Fin n → Fin n → Prop}
private theorem noTriangle (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i)
    (forest : ¬ LinearForest.VertexCycle G) (a b c : Fin n)
    (ab : G a b) (ac : G a c) (bc : G b c) : False := by
  have ne (i j : Fin n) (h : G i j) : i ≠ j := fun e => lo i (e.symm ▸ h)
  let S := fun v => v = a ∨ v = b ∨ v = c
  have ha : S a := .inl rfl
  have hb : S b := .inr (.inl rfl)
  have hc : S c := .inr (.inr rfl)
  obtain ⟨v,hv,leaf⟩ := LinearForest.leafIn sy lo forest S ⟨a,ha⟩
  rcases hv with rfl | rfl | rfl
  · exact ne _ _ bc (leaf _ _ hb hc ab ac)
  · exact ne _ _ ac (leaf _ _ ha hc (sy _ _ ab) bc)
  · exact ne _ _ ab (leaf _ _ ha hb (sy _ _ ac) (sy _ _ bc))
private theorem oneCommon (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i)
    (forest : ¬ LinearForest.VertexCycle G) (a b c d : Fin n)
    (ab : a ≠ b) (cd : c ≠ d) (ac : G a c) (ad : G a d)
    (bc : G b c) (bd : G b d) : False := by
  let S := fun v => v = a ∨ v = b ∨ v = c ∨ v = d
  have ha : S a := .inl rfl
  have hb : S b := .inr (.inl rfl)
  have hc : S c := .inr (.inr (.inl rfl))
  have hd : S d := .inr (.inr (.inr rfl))
  obtain ⟨v,hv,leaf⟩ := LinearForest.leafIn sy lo forest S ⟨a,ha⟩
  rcases hv with rfl | rfl | rfl | rfl
  · exact cd (leaf _ _ hc hd ac ad)
  · exact cd (leaf _ _ hc hd bc bd)
  · exact ab (leaf _ _ ha hb (sy _ _ ac) (sy _ _ bc))
  · exact ab (leaf _ _ ha hb (sy _ _ ad) (sy _ _ bd))
private def BlueBound (G : Fin n → Fin n → Prop) : Prop :=
  ∀ (v : Fin n) (a : Nat) (g : Fin a → Fin n),
    (∀ i j, g i = g j → i = j) →
    (∀ i, (v ≠ g i ∧ ¬ G v (g i)) ∧
      ∃ w, (v ≠ w ∧ ¬ G v w) ∧ (g i ≠ w ∧ ¬ G (g i) w)) → a ≤ n-3
private theorem hub (hn : 6 ≤ n) (blue : BlueBound G)
    (v x : Fin n) (only : ∀ w, G v w → w = x) :
    ∃ y, y ≠ v ∧ y ≠ x ∧ ∀ w, w ≠ v → w ≠ x → w ≠ y → G y w := by
  obtain ⟨f,hf,hout⟩ := omitList [v,x]
  have out (i) : f i ≠ v ∧ f i ≠ x := by
    have h := hout i
    simp only [List.mem_cons] at h
    exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e))⟩
  apply Classical.byContradiction
  intro bad
  have many : n-[v,x].length ≤ n-3 := by
    apply blue v _ f (fun _ _ e => hf e)
    intro i
    refine ⟨⟨(out i).1.symm,fun e => (out i).2 (only _ e)⟩, ?_⟩
    apply Classical.byContradiction
    intro none
    refine bad ⟨f i,(out i).1,(out i).2,?_⟩
    intro w wv wx wy
    apply Classical.byContradiction
    intro e
    exact none ⟨w,⟨wv.symm,fun ew => wx (only _ ew)⟩,wy.symm,e⟩
  simp only [List.length_cons,List.length_nil] at many
  omega
theorem noHubSix {n : Nat} (G : Fin n → Fin n → Prop)
    (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i) (hn : 6 ≤ n)
    (forest : ¬ LinearForest.VertexCycle G)
    (blue : ∀ (v : Fin n) (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, (v ≠ g i ∧ ¬ G v (g i)) ∧
        ∃ w, (v ≠ w ∧ ¬ G v w) ∧ (g i ≠ w ∧ ¬ G (g i) w)) → a ≤ n-3) :
    False := by
  obtain ⟨v,_,leaf⟩ := LinearForest.leafIn sy lo forest (fun _ => True)
    ⟨⟨0,by omega⟩,True.intro⟩
  have hx : ∃ x, ∀ w, G v w → w = x := by
    by_cases h : ∃ w, G v w
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun w e => leaf w x True.intro True.intro e hx⟩
    · exact ⟨v,fun w e => False.elim (h ⟨w,e⟩)⟩
  obtain ⟨x, unique⟩ := hx
  obtain ⟨y,yv,yx,hy⟩ := hub hn blue v x unique
  have hz : ∃ z, z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ ¬ G x z := by
    obtain ⟨a,b,ab,⟨av,ax,ay,_⟩,⟨bv,bx,by',_⟩⟩ := twoOutside hn v x y v
    by_cases h : G x a
    · exact ⟨b,bv,bx,by',fun hb => oneCommon sy lo forest y x a b yx ab
        (hy _ av ax ay) (hy _ bv bx by') h hb⟩
    · exact ⟨a,av,ax,ay,h⟩
  obtain ⟨z,zv,zx,zy,xz⟩ := hz
  have zu (w) (e : G z w) : w = y := by
    have wv : w ≠ v := by
      intro he
      subst w
      exact zx (unique z (sy _ _ e))
    have wx : w ≠ x := by
      intro he
      subst w
      exact xz (sy _ _ e)
    apply Classical.byContradiction
    intro wy
    exact noTriangle sy lo forest y z w (hy _ zv zx zy) (hy _ wv wx wy) e
  obtain ⟨t,_,ty,ht⟩ := hub hn blue z y zu
  have outside (w : Fin n) (wv : w ≠ v) (wx : w ≠ x) : w ≠ t := by
    intro e
    subst w
    exact wx (unique _ (sy _ _ (ht v zv.symm yv.symm wv.symm)))
  obtain ⟨a,b,ab,⟨av,ax,ay,az⟩,⟨bv,bx,by',bz⟩⟩ := twoOutside hn v x y z
  exact oneCommon sy lo forest y t a b ty.symm ab
    (hy _ av ax ay) (hy _ bv bx by') (ht _ az ay (outside _ av ax)) (ht _ bz by' (outside _ bv bx))
theorem noHub {n : Nat} (G : Fin n → Fin n → Prop)
    (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i) (hn : 7 ≤ n)
    (forest : ¬ LinearForest.VertexCycle G)
    (blue : ∀ (v : Fin n) (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, (v ≠ g i ∧ ¬ G v (g i)) ∧
        ∃ w, (v ≠ w ∧ ¬ G v w) ∧ (g i ≠ w ∧ ¬ G (g i) w)) → a ≤ n-3) :
    False :=
  noHubSix G sy lo (by omega) forest blue
end Combined
end
section
namespace Combined
open Augment NG.Release LongPathDegree
open SixBase (Complement)
private theorem omitIndex {k : Nat} (hk : 1 ≤ k) (x : Fin k) :
    ∃ f : Fin (k-1) → Fin k, (∀ i j, f i = f j → i = j) ∧ ∀ i, f i ≠ x := by
  let f : Fin (k-1) → Fin k := fun i =>
    ⟨if i.val < x.val then i.val else i.val + 1, by split <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have a := congrArg Fin.val h
    simp only [f] at a
    split at a <;> split at a <;> omega
  · intro i h
    have a := congrArg Fin.val h
    simp only [f] at a
    split at a <;> omega
private theorem obstruction {n k s t : Nat}
    (R B : Fin n → Fin n → Prop)
    (swap : ∀ i j, i ≠ j → ¬ B i j → R i j)
    (sym : ∀ i j, R i j → R j i)
    (v : Fin n) (f : Fin k → Fin n)
    (hf : ∀ i j, f i = f j → i = j) (hB : ∀ i, B v (f i))
    (hs : 1 ≤ s) (ht : s ≤ t) (hk : t+2 ≤ k)
    (blue : ∀ (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, B v (g i) ∧ ∃ w, B v w ∧ B (g i) w) → a ≤ t)
    (red : ∀ (u : Fin n) (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, R u (g i) ∧ ∃ w, R u w ∧ R (g i) w) → a ≤ s) : False := by
  classical
  have gap : ∀ (a : Nat) (g : Fin a → Fin k), t < a →
      (∀ i j, g i = g j → i = j) →
      ∃ i, ∀ j, g i ≠ j → R (f (g i)) (f j) := by
    intro a g ha hgi
    apply Classical.byContradiction
    intro bad
    apply (Nat.not_le_of_lt ha)
    refine blue a (fun i => f (g i)) (fun i j h => hgi i j (hf _ _ h)) ?_
    intro i
    refine ⟨hB _, ?_⟩
    apply Classical.byContradiction
    intro hn
    apply bad
    refine ⟨i, ?_⟩
    intro j hij
    exact swap _ _ (fun he => hij (hf _ _ he)) (fun hb => hn ⟨f j, hB j, hb⟩)
  obtain ⟨y, hy⟩ := gap k (fun i => i) (by omega) (fun _ _ h => h)
  obtain ⟨p, hp, hpy⟩ := omitIndex (by omega) y
  obtain ⟨z, hz⟩ := gap (k-1) p (by omega) hp
  have ry : ∀ i, R (f y) (f (p i)) := fun i => hy _ (hpy i).symm
  have rz : ∀ i, i ≠ z → R (f (p z)) (f (p i)) :=
    fun i h => hz _ (fun he => h (hp _ _ he.symm))
  obtain ⟨q, _, hqz⟩ := omitIndex (by omega) z
  apply Nat.not_le_of_lt (show s < k-1 by omega)
  refine red (f y) (k-1) (fun i => f (p i))
    (fun i j h => hp _ _ (hf _ _ h)) ?_
  intro i
  refine ⟨ry i, ?_⟩
  by_cases hi : i = z
  · subst i
    let j : Fin (k-1-1) := ⟨0, by omega⟩
    exact ⟨f (p (q j)), ry _, rz _ (hqz _)⟩
  · exact ⟨f (p z), ry z, sym _ _ (rz i hi)⟩
variable {K : Type} [Zero K] [One K] [Add K] [Mul K] [Neg K] [Scalar K]
private theorem complement_sym {n : Nat} (G : GraphRel n) (sy : LongPathDegree.GraphSym G) :
    LongPathDegree.GraphSym (Complement G) :=
  fun x y e => ⟨Ne.symm e.1, fun h => e.2 (sy y x h)⟩
private theorem complement_inv {n : Nat} (G : GraphRel n) (lo : NoLoops G) :
    Complement (Complement G) = G := by
  funext i j
  apply propext
  constructor
  · intro h
    exact Classical.byContradiction fun no => h.2 ⟨h.1,no⟩
  · intro h
    refine ⟨?_,fun bad => bad.2 h⟩
    intro e
    subst j
    exact lo i h
private theorem complement_delete {m : Nat} (G : GraphRel (m+1)) (v : Fin (m+1)) :
    Complement (erasedGraph G v) = erasedGraph (Complement G) v := by
  funext i j
  apply propext
  constructor
  · exact fun h => ⟨fun e => h.1 (skipV_inj v i j e),h.2⟩
  · exact fun h => ⟨fun e => h.1 (congrArg (skipV v) e),h.2⟩
private theorem forest_zero {n : Nat} {G : GraphRel n} (h : CycleScores G 0) :
    ¬ LinearForest.VertexCycle G := by
  rintro ⟨k,hk,f,hi,edge⟩
  have c : VertexCycle G f :=
    ⟨hk,⟨fun _ _ e => hi e,fun i j e => edge i j (Or.inl e.symm)⟩,
      fun i j a b => edge i j (Or.inr ⟨a,b⟩)⟩
  have := h.1 k f c
  omega
def CycleInput (K : Type) [Zero K] [One K] [Add K] [Mul K] :=
  ∀ n, 6 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G → CycleScores G (saving K G)
private theorem ordered (bg : Background K) (cycles : CycleInput K)
    (m : Nat) (hm : 6 ≤ m)
    (ih : ∀ F : GraphRel m, LongPathDegree.GraphSym F → NoLoops F →
      m ≤ saving K F + saving K (Complement F) + 2)
    (G : GraphRel (m+1)) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (le : saving K G ≤ saving K (Complement G)) :
    m+1 ≤ saving K G + saving K (Complement G) + 2 := by
  let B := Complement G
  have bs := complement_sym G sy
  have bl : NoLoops B := fun i h => h.1 rfl
  have es (x : Fin (m+1)) : LongPathDegree.GraphSym (erasedGraph G x) :=
    fun i j => sy (skipV x i) (skipV x j)
  have el (x : Fin (m+1)) : NoLoops (erasedGraph G x) := fun i => lo (skipV x i)
  have red (x : Fin (m+1)) := H3 bg m G x sy lo (by omega)
  have blue (x : Fin (m+1)) := H3 bg m B x bs bl (by omega)
  apply Classical.byContradiction
  intro bad
  have del (x : Fin (m+1)) :
      saving K (erasedGraph G x) = saving K G ∧
      saving K (erasedGraph B x) = saving K B := by
    have h := ih (erasedGraph G x) (es x) (el x)
    rw [complement_delete] at h
    have h1 := (red x).1
    have h2 := (blue x).1
    dsimp only [B] at *
    omega
  have scores := cycles _ (by omega) G sy lo
  by_cases hz : saving K G = 0
  · rw [hz] at scores
    apply noHub G sy lo (by omega) (forest_zero scores)
    intro x a g inj hit
    have h : a ≤ saving K (Complement G) := (blue x).2 (del x).2 a g inj hit
    omega
  let d := fun x => saving K (erasedGraph G x)
  have deleted : DeletedCycles G d :=
    deletionTransport d skipV skipV_covers (fun x => (cycles m hm _ (es x) (el x)).1)
  obtain ⟨v, f, hf, hv⟩ :=
    h4FromCyclesAndLift (B := B) lo sy (fun _ _ ne h => ⟨ne,h⟩)
      scores d red deleted (by omega) (by omega) (by omega)
  exact obstruction (s := saving K G) (t := saving K (Complement G)) G B
    (fun i j ne h => Classical.byContradiction fun no => h ⟨ne,no⟩)
    sy v f hf hv (by omega) le (by omega)
    ((blue v).2 (del v).2) (fun x => (red x).2 (del x).1)
theorem total (bg : Background K) (cycles : CycleInput K)
    (base : ∀ G : GraphRel 6, LongPathDegree.GraphSym G → NoLoops G →
      6 ≤ saving K G + saving K (Complement G) + 2) :
    ∀ n, 6 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G →
      n ≤ saving K G + saving K (Complement G) + 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hn G sy lo
    by_cases small : m = 5
    · subst m
      exact base G sy lo
    have hm : 6 ≤ m := by omega
    rcases Nat.le_total (saving K G) (saving K (Complement G)) with le|ge
    · exact ordered bg cycles m hm (ih hm) G sy lo le
    · have eq := complement_inv G lo
      have t := ordered bg cycles m hm (ih hm) (Complement G)
        (complement_sym G sy) (fun i h => h.1 rfl) (by rw [eq]; exact ge)
      rw [eq] at t
      omega
private theorem lower {n : Nat} (bg : Background K) (hn : 1 ≤ n)
    (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (q : Nat)
    (hq : ∀ X : Mat (Fin n) K, exactGraph G X → q ≤ rootNumber (List.finRange n) X) :
    q + saving K G ≤ n := by
  let l := List.finRange n
  let u := finEnumeration n hn
  have pos := positive_of_cover l (bg.spectral _ u.nd u.full)
  exact comparison l n u pos G _ (counts_rootNumber l u.nd u.full pos) q _
    hq (goodMin bg l u.nd u.full G sy)
theorem complement_bound [Sub K] (bg : Background K) (cycles : CycleInput K)
    (D : SixBase.Domain K)
    (transfer : ∀ G : GraphRel 6, LongPathDegree.GraphSym G → NoLoops G →
      SixBase.SubgraphLaw D G (saving K G))
    (n : Nat) (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (a b : Nat)
    (qa : ∀ X : Mat (Fin n) K, exactGraph G X → a ≤ rootNumber (List.finRange n) X)
    (qb : ∀ X : Mat (Fin n) K, exactGraph (Complement G) X → b ≤ rootNumber (List.finRange n) X) :
    a + b ≤ n+2 := by
  have base (F : GraphRel 6) (fs : LongPathDegree.GraphSym F) (fl : NoLoops F) :
      6 ≤ saving K F + saving K (Complement F) + 2 :=
    SixBase.six_spectral D (fun {i j} => fs i j) (transfer F fs fl)
      (transfer _ (complement_sym F fs) (fun i h => h.1 rfl))
  have h := total bg cycles base n hn G sy lo
  have left := lower bg (by omega) G sy a qa
  have right := lower bg (by omega) (Complement G) (complement_sym G sy) b qb
  omega
end Combined
end
section
namespace NG.Release
open Augment Augment.Scalar
variable {I K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
private def trimRoot (l : List I) (A Y : Mat I K) (a : K) : Mat I K :=
  addM (mm l Y A) (fun i j => -a * Y i j)
private theorem trim_trace (l : List I) (A Y B : Mat I K) (a : K) :
    trm l (trimRoot l A Y a) B = trm l Y (mm l A B) + -a * trm l Y B := by
  rw [trimRoot, trm_add, trm_cycle]
  apply congrArg (fun t => trm l Y (mm l A B) + t)
  unfold trm
  rw [← total_mul]
  apply total_eq
  intro i _
  unfold mm
  rw [← total_mul]
  apply total_eq
  intro j _
  exact mas _ _ _
private theorem trim_mv (l : List I) (A Y : Mat I K) (a r : K)
    (x : I → K) (hx : Eigen l A r x) (i : I) :
    mv l (trimRoot l A Y a) i x = (r + -a) * mv l Y i x := by
  let C : Mat I K := fun j _ => x j
  have h := congrArg (fun P : Mat I K => P i i) (mm_assoc l Y A C)
  have h' : mv l (mm l Y A) i x = r * mv l Y i x := by
    change mm l (mm l Y A) C i i = _
    change mm l (mm l Y A) C i i = mm l Y (mm l A C) i i at h
    rw [h]
    change total l (fun j => Y i j * mv l A j x) = r * total l (fun j => Y i j * x j)
    rw [← total_mul]
    apply total_eq
    intro j _
    rw [hx j, mul_swap]
  rw [mac, ← h']
  unfold mv trimRoot addM
  rw [← total_mul, ← total_add]
  apply total_eq
  intro j _
  rw [mac, mas (-a)]
variable [DecidableEq I]
private theorem power_filter (l : List I) (A : Mat I K) (cover : SpectralCover l A)
    (ev : Nat → K) (d : Nat) (Y : Mat I K)
    (kill : ∀ (r : K) (x : I → K), Eigen l A r x → (∃ j, x j ≠ 0) →
      (∀ p, p < d → ev p ≠ r) → ∀ i, mv l Y i x = 0)
    (low : ∀ k, k < d → trm l Y (mpow l A k) = 0) :
    ∀ k, trm l Y (mpow l A k) = 0 := by
  induction d generalizing Y with
  | zero =>
    have yz (i j) : Y i j = 0 := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨r,x,hx,h⟩ := cover (Y i) ⟨j,bad⟩
      have nx : ∃ j, x j ≠ 0 := by
        apply Classical.byContradiction
        intro ne
        apply h
        apply total_zero
        intro u _
        have z : x u = 0 := Classical.byContradiction fun hn => ne ⟨u,hn⟩
        rw [z,mlz]
      apply h
      refine Eq.trans ?_ (kill r x hx nx (fun _ p => False.elim (by omega)) i)
      apply total_eq
      intro u _
      exact mcm _ _
    intro k
    apply total_zero
    intro i _
    apply total_zero
    intro j _
    rw [yz,mlz]
  | succ d ih =>
    have step : ∀ k, trm l (trimRoot l A Y (ev d)) (mpow l A k) = 0 := by
      apply ih
      · intro r x hx nx outside i
        rw [trim_mv l A Y (ev d) r x hx]
        by_cases same : ev d = r
        · rw [same,ari,mlz]
        · have out : ∀ p, p < d+1 → ev p ≠ r := by
            intro p hp
            by_cases e : p = d
            · exact e ▸ same
            · exact outside p (by omega)
          rw [kill r x hx nx out i,mrz]
      · intro k hk
        rw [trim_trace]
        change trm l Y (mpow l A (k+1)) + -ev d * trm l Y (mpow l A k) = 0
        rw [low (k+1) (by omega),low k (by omega),mrz,arz]
    intro k
    induction k with
    | zero => exact low 0 (by omega)
    | succ k h =>
      have h' := step k
      rw [trim_trace,h,mrz,arz] at h'
      exact h'
theorem power_trace_iff (l : List I) (A Y : Mat I K) (cover : SpectralCover l A)
    (d : Nat) (hd : Counts l A d) :
    (∀ k, k < d → trm l Y (mpow l A k) = 0) ↔ ∀ k, trm l Y (mpow l A k) = 0 := by
  obtain ⟨ev,_,roots⟩ := hd
  refine ⟨power_filter l A cover ev d Y ?_,fun h k _ => h k⟩
  intro r x hx nx missing i
  obtain ⟨p,hp,e⟩ := (roots r).mp ⟨x,hx,nx⟩
  exact False.elim (missing p hp e)
theorem all_trace_iff (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (spec : ∀ A : Mat I K, GraphSym A → SpectralCover l A)
    (A Y : Mat I K) (ha : GraphSym A) :
    TraceTest l A Y ↔ ∀ k, trm l Y (mpow l A k) = 0 := by
  have pos := positive_of_cover l spec
  have le := rootNumber_le l nd full pos A ha
  have count := counts_rootNumber l nd full pos A ha
  refine ⟨fun test => (power_trace_iff l A Y (spec A ha) _ count).mp ?_,fun h k _ => h k⟩
  exact fun k hk => test k (Nat.lt_of_lt_of_le hk le)
def ValidAll (l : List I) (G : I → I → Prop) (A : Mat I K) : Prop :=
  exactGraph G A ∧
    ∀ Y : Mat I K, GraphSym Y → (∀ i, Y i i = 0) →
      (∀ i j, A i j ≠ 0 → Y i j = 0) → mm l A Y = mm l Y A →
      (∀ k, trm l Y (mpow l A k) = 0) → Y = fun _ _ => 0
theorem valid_iff_all (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (spec : ∀ A : Mat I K, GraphSym A → SpectralCover l A)
    (G : I → I → Prop) (A : Mat I K) :
    Valid l G A ↔ ValidAll l G A := by
  constructor
  · rintro ⟨ha,smp⟩
    refine ⟨ha,?_⟩
    intro Y sy diag edge comm test
    have pat : Pat G Y := by
      refine ⟨diag,?_⟩
      intro i j h
      by_cases eq : i = j
      · subst j
        exact diag i
      · exact edge i j ((ha.2 i j eq).mpr h)
    exact funext fun i => funext fun j =>
      smp Y sy pat (fun i j => congrFun (congrFun comm i) j) (fun k _ => test k) i j
  · rintro ⟨ha,smp⟩
    refine ⟨ha,?_⟩
    intro Y sy pat comm test i j
    have edge : ∀ u v, A u v ≠ 0 → Y u v = 0 := by
      intro u v h
      by_cases eq : u = v
      · subst v
        exact pat.1 u
      · exact pat.2 u v ((ha.2 u v eq).mp h)
    have hx := smp Y sy pat.1 edge (funext fun u => funext (comm u))
      ((all_trace_iff l nd full spec A Y ha.1).mp test)
    exact congrFun (congrFun hx i) j
end NG.Release
end
section
namespace NG.Release
open Augment
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
noncomputable def leastCost (p : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, p n then
    Classical.choose (attainedNat p h.choose h.choose_spec)
  else 0
theorem leastCost_of_min (p : Nat → Prop) (n : Nat)
    (witness : p n) (least : ∀ b, p b → n ≤ b) : leastCost p = n := by
  have h : ∃ a, p a := ⟨n,witness⟩
  unfold leastCost
  rw [dif_pos h]
  have D := Classical.choose_spec (attainedNat p h.choose h.choose_spec)
  exact Nat.le_antisymm (D.2 n witness) (least _ D.1)
def allCost (K : Type) [Zero K] [One K] [Add K] [Mul K]
    {n : Nat} (G : Fin n → Fin n → Prop) (d : Nat) : Prop :=
  ∃ A : Mat (Fin n) K, ValidAll (List.finRange n) G A ∧ Counts (List.finRange n) A d
noncomputable def allSaving (K : Type) [Zero K] [One K] [Add K] [Mul K]
    {n : Nat} (G : Fin n → Fin n → Prop) : Nat := n - leastCost (allCost K G)
variable {n : Nat}
theorem leastCost_eq (bg : Background K) (G : Fin n → Fin n → Prop)
    (sym : ∀ i j, G i j → G j i) :
    leastCost (allCost K G) = minRoots K (List.finRange n) G := by
  let l := List.finRange n
  have nd : l.Nodup := List.nodup_finRange _
  have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
  have spec := bg.spectral l nd full
  have min := goodMin bg l nd full G sym
  apply leastCost_of_min
  · obtain ⟨X,hx,eq⟩ := attains l G _ _ min
    refine ⟨X,(valid_iff_all l nd full spec G X).mp hx,?_⟩
    rw [← eq]
    exact counts_rootNumber l nd full (positive_of_cover l spec) X hx.1.1
  · rintro b ⟨X,hx,c⟩
    rw [← rootNumber_eq l X b c]
    exact min.1 X ((valid_iff_all l nd full spec G X).mpr hx)
theorem allSaving_eq (bg : Background K) (G : Fin n → Fin n → Prop)
    (sym : ∀ i j, G i j → G j i) : allSaving K G = saving K G := by
  unfold allSaving saving
  rw [leastCost_eq bg G sym]
theorem H3_all (bg : Background K) (m : Nat) (G : Fin (m+1) → Fin (m+1) → Prop)
    (v : Fin (m+1)) (sym : ∀ i j, G i j → G j i) (loopless : ∀ i, ¬G i i)
    (hm : 1 ≤ m) :
    allSaving K (erasedGraph G v) ≤ allSaving K G ∧
    (allSaving K (erasedGraph G v) = allSaving K G →
      ∀ a : Nat, ∀ g : Fin a → Fin (m+1),
      (∀ i j, g i = g j → i = j) →
      (∀ i, G v (g i) ∧ ∃ w, G v w ∧ G (g i) w) → a ≤ allSaving K G) := by
  have sg : ∀ i j, erasedGraph G v i j → erasedGraph G v j i :=
    fun i j => sym (skipV v i) (skipV v j)
  rw [allSaving_eq bg G sym, allSaving_eq bg _ sg]
  exact H3 bg m G v sym loopless hm
end NG.Release
end
section
namespace Combined
open Augment NG.Release LongPathDegree
open SixBase (Complement)
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
private theorem complSy {n : Nat} (G : GraphRel n) (sy : LongPathDegree.GraphSym G) :
    LongPathDegree.GraphSym (Complement G) :=
  fun i j h => ⟨h.1.symm,fun b => h.2 (sy j i b)⟩
noncomputable def q (K : Type) [Zero K] [One K] [Add K] [Mul K] {n : Nat} (G : GraphRel n) :=
  leastCost (fun d => ∃ A : Mat (Fin n) K, exactGraph G A ∧ Counts (List.finRange n) A d)
theorem q_lower (bg : Background K) {n : Nat} (G : GraphRel n)
    (A : Mat (Fin n) K) (h : exactGraph G A) :
    q K G ≤ rootNumber (List.finRange n) A := by
  let l := List.finRange n
  let p := fun d => ∃ X : Mat (Fin n) K, exactGraph G X ∧ Counts l X d
  have nd : l.Nodup := List.nodup_finRange _
  have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
  have pos := positive_of_cover l (bg.spectral l nd full)
  have hp : p (rootNumber l A) := ⟨A,h,counts_rootNumber l nd full pos A h.1⟩
  obtain ⟨a,ha,le⟩ := attainedNat p _ hp
  change leastCost p ≤ rootNumber l A
  rw [leastCost_of_min p a ha le]
  exact le _ hp
theorem H1a (bg : Background K) {n : Nat} (hn : 1 ≤ n)
    (G : GraphRel n) (sy : LongPathDegree.GraphSym G) : q K G + allSaving K G ≤ n := by
  rw [allSaving_eq bg G sy]
  let u := finEnumeration n hn
  have pos := positive_of_cover _ (bg.spectral _ u.nd u.full)
  exact comparison _ _ u pos G _ (counts_rootNumber _ u.nd u.full pos) _ _
    (q_lower bg G) (goodMin bg _ u.nd u.full G sy)
theorem H4 (bg : Background K) (cycles : CycleInput K)
    (n : Nat) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (hn : 7 ≤ n) (hs : 1 ≤ allSaving K G) (hn2 : 2 * allSaving K G + 3 ≤ n) :
    ∃ (v : Fin n) (f : Fin (n-1-allSaving K G) → Fin n),
      (∀ i j, f i = f j → i = j) ∧ ∀ i, Complement G v (f i) := by
  rw [allSaving_eq bg G sy] at hs hn2 ⊢
  cases n with
  | zero => omega
  | succ m =>
    have es (x : Fin (m+1)) : LongPathDegree.GraphSym (erasedGraph G x) :=
      fun i j => sy (skipV x i) (skipV x j)
    have el (x : Fin (m+1)) : NoLoops (erasedGraph G x) := fun i => lo (skipV x i)
    let d := fun x => saving K (erasedGraph G x)
    have deleted : DeletedCycles G d :=
      deletionTransport d skipV skipV_covers
        (fun x => (cycles m (by omega) _ (es x) (el x)).1)
    exact h4FromCyclesAndLift lo sy (fun _ _ ne h => ⟨ne,h⟩)
      (cycles _ (by omega) G sy lo) d
      (fun x => NG.Release.H3 bg m G x sy lo (by omega)) deleted hn hs hn2
variable [Sub K] (D : SixBase.Domain K)
def SixTransfer (D : SixBase.Domain K) :=
  ∀ G : GraphRel 6, LongPathDegree.GraphSym G → NoLoops G → SixBase.SubgraphLaw D G (saving K G)
private theorem seed (transfer : SixTransfer D) (G : GraphRel 6)
    (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    6 ≤ saving K G + saving K (Complement G) + 2 :=
  SixBase.six_spectral D (fun {i j} => sy i j) (transfer G sy lo)
    (transfer _ (complSy G sy) (fun i h => h.1 rfl))
theorem H2 (bg : Background K) (transfer : SixTransfer D) (G : GraphRel 6)
    (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    6 ≤ allSaving K G + allSaving K (Complement G) + 2 := by
  rw [allSaving_eq bg G sy, allSaving_eq bg _ (complSy G sy)]
  exact seed D transfer G sy lo
theorem strong (bg : Background K) (cycles : CycleInput K) (transfer : SixTransfer D)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    n ≤ allSaving K G + allSaving K (Complement G) + 2 := by
  rw [allSaving_eq bg G sy, allSaving_eq bg _ (complSy G sy)]
  exact Combined.total bg cycles (seed D transfer) n hn G sy lo
theorem H1b (bg : Background K) (cycles : CycleInput K) (transfer : SixTransfer D)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (hz : allSaving K G = 0) : n ≤ allSaving K (Complement G) + 2 := by
  have h := strong D bg cycles transfer hn G sy lo
  rw [hz, Nat.zero_add] at h
  exact h
theorem q_sum (bg : Background K) (cycles : CycleInput K) (transfer : SixTransfer D)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 := by
  have h := strong D bg cycles transfer hn G sy lo
  have red := H1a bg (by omega) G sy
  have blue := H1a bg (by omega) _ (complSy G sy)
  omega
end Combined
end
section
namespace LongPathDegree
namespace Fringe
variable {n m k : Nat} {R : GraphRel n} {p : Fin m → Fin n}
def Rich (R : GraphRel n) (p : Fin m → Fin n) (k : Nat) (v : Fin n) :=
  AtLeast k (fun j : Fin m => R v (p j))
private theorem bound {a b : Nat} (f : Fin a → Fin b) (hf : Inj f) : a ≤ b := by
  have aux (l : List (Fin a)) (nd : l.Nodup) : (l.map f).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih ht⟩
      intro h
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      exact hx (hf _ _ he ▸ hy)
  have h := (aux _ (List.nodup_finRange a)).length_le_of_subset
    (l₂ := List.finRange b) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_finRange] using h
private theorem meet {a b : Nat} {f : Fin a → Fin m} {g : Fin b → Fin m}
    (hf : Inj f) (hg : Inj g) (big : m < a+b) : ∃ i j, f i = g j := by
  apply Classical.byContradiction
  intro no
  let u : Fin (a+b) → Fin m := fun i =>
    if h : i.val < a then f ⟨i.val,h⟩ else g ⟨i.val-a,by omega⟩
  apply Nat.not_le_of_lt big
  apply bound u
  intro i j hij
  dsimp only [u] at hij
  split at hij <;> split at hij
  · exact Fin.ext (congrArg (Fin.val (n:=a)) (hf _ _ hij))
  · exact False.elim (no ⟨_,_,hij⟩)
  · exact False.elim (no ⟨_,_,hij.symm⟩)
  · have := congrArg Fin.val (hg _ _ hij)
    simp only at this
    exact Fin.ext (by omega)
theorem rich_common {x y : Fin n} (h : Rich R p k x) (g : Rich R p k y)
    (big : m < 2*k) : ∃ z, R x z ∧ R y z := by
  obtain ⟨f,hi,hf⟩ := h
  obtain ⟨t,hj,ht⟩ := g
  obtain ⟨i,j,e⟩ := meet hi hj (by omega)
  exact ⟨p (t j), e ▸ hf i, ht j⟩
theorem rich_transport {u : Fin m → Fin n} (hp : Inj p) (hu : Inj u)
    (sub : ∀ i, ∃ j, u i = p j) {x : Fin n} (h : Rich R p k x) :
    Rich R u k x := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice sub
  have fi : Inj f := by
    intro i j eq
    apply hu
    rw [hf i,hf j,eq]
  have all (a : Fin m) : ∃ i, u i = p a := by
    have ci : Inj (fun _ : Fin 1 => a) := fun i j _ => Fin.ext (by omega)
    obtain ⟨i,j,e⟩ := meet fi ci (by omega)
    exact ⟨i, (hf i).trans (congrArg p e)⟩
  obtain ⟨g,gi,ge⟩ := h
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun i => all (g i))
  refine ⟨b,?_,?_⟩
  · intro i j e
    apply gi
    apply hp
    rw [←hb i,←hb j,e]
  · intro i
    rw [hb]
    exact ge i
def Start (R : GraphRel n) (p : Fin m → Fin n) (x : Fin n) :=
  (∀ (u : Fin m → Fin n), VertexPath R u → (∀ i, ∃ j, u i = p j) →
    (∀ i : Fin m, i.val+1 = m → u i = p i) →
    ∀ z : Fin m, z.val = 0 → u z = x → False) → False
theorem dense_start (hdeg : MinDeg R (fun _ => True) k)
    (closed : ∀ (u : Fin m → Fin n), VertexPath R u → (∀ i, ∃ j, u i = p j) →
      (∀ i : Fin m, i.val+1 = m → u i = p i) →
      ∀ z : Fin m, z.val = 0 → ∀ x : Fin n, R (u z) x → ∃ j, p j = x)
    {v} (h : Start R p v) : Rich R p k v := by
  apply Classical.byContradiction
  intro bad
  apply h
  intro u hu sub last z hz eq
  subst v
  obtain ⟨g,gi,ge⟩ := hdeg (u z) trivial
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun i => closed u hu sub last z hz _ (ge i).1)
  apply bad
  refine ⟨b,?_,?_⟩
  · intro i j e
    apply gi
    rw [←hb i,←hb j,e]
  · intro i
    rw [hb]
    exact (ge i).1
end Fringe
end LongPathDegree
end
section
namespace LongPathDegree
namespace Repair
private theorem mapNodup {α β : Type} {f : α → β} (hf : Inj f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    exact hx (hf _ _ he ▸ hy)
private theorem cardLe {k n : Nat} (f : Fin k → Fin n) (hf : Inj f) : k ≤ n := by
  have h := (mapNodup hf (List.nodup_finRange k)).length_le_of_subset
    (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa only [List.length_map, List.length_finRange] using h
private theorem count {k n : Nat} {f : Fin k → Nat} (hf : Inj f)
    (hb : ∀ i, f i < n) : k ≤ n :=
  cardLe (fun i => ⟨f i, hb i⟩) (fun i j h => hf i j (congrArg Fin.val h))
variable {l k : Nat}
private theorem countPair (S T : Fin k → Nat) (hS : Inj S) (hT : Inj T)
    (hne : ∀ i j, S i ≠ T j) (hs : ∀ i, S i < l) (ht : ∀ j, T j < l) :
    2*k ≤ l := by
  let f : Fin (2*k) → Nat := fun x =>
    if hx : x.val < k then S ⟨x.val, hx⟩ else T ⟨x.val-k, by omega⟩
  apply count (f:=f)
  · intro i j he
    dsimp only [f] at he
    split at he <;> split at he
    · have e := congrArg Fin.val (hS _ _ he)
      exact Fin.ext e
    · exact False.elim (hne _ _ he)
    · exact False.elim (hne _ _ he.symm)
    · have e := congrArg Fin.val (hT _ _ he)
      simp only at e
      exact Fin.ext (by omega)
  · intro i
    dsimp only [f]
    split
    · exact hs _
    · exact ht _
variable {n m : Nat} {R : GraphRel n} {p : Fin m → Fin n}
theorem bridge (hn : NoLoops R) (a b : Fin m) (gap : b.val = a.val+1)
    (ha : AtLeast k (fun j : Fin m => R (p a) (p j)))
    (hb : AtLeast k (fun j : Fin m => R (p b) (p j))) (big : 2*k > m) :
    ∃ i j : Fin m, j.val = i.val+1 ∧ i ≠ a ∧ R (p a) (p i) ∧ R (p b) (p j) := by
  obtain ⟨f,hf,haf⟩ := ha
  obtain ⟨g,hg,hbg⟩ := hb
  have fa (i : Fin k) : f i ≠ a := by
    intro h
    have e : R (p a) (p (f i)) := haf i
    rw [h] at e
    exact hn _ e
  have gb (j : Fin k) : g j ≠ b := by
    intro h
    have e : R (p b) (p (g j)) := hbg j
    rw [h] at e
    exact hn _ e
  let S (i : Fin k) := (f i).val
  let T (j : Fin k) := if (g j).val = 0 then a.val else (g j).val-1
  have injS : Inj S := fun i j h => hf i j (Fin.ext h)
  have injT : Inj T := by
    intro i j h
    have gi := gb i
    have gj := gb j
    apply hg
    apply Fin.ext
    dsimp only [T] at h
    split at h <;> split at h <;> omega
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt big
  apply countPair S T injS injT
  · intro i j e
    have ne := fa i
    dsimp only [S,T] at e
    split at e
    · exact ne (Fin.ext e)
    · exact no ⟨f i,g j,by omega,ne,haf i,hbg j⟩
  · intro i; exact (f i).isLt
  · intro j
    unfold T
    split <;> omega
def FixedEnds (p q : Fin m → Fin n) : Prop :=
  (∀ i : Fin m, i.val = 0 → q i = p i) ∧
  (∀ i : Fin m, i.val+1 = m → q i = p i) ∧
  (∀ x : Fin n, (∃ i, q i = x) ↔ ∃ i, p i = x)
theorem swap (hs : GraphSym R) (hi : Inj p) (a b c d : Fin m)
    (hab : b.val = a.val+1) (hcd : d.val = c.val+1) (lt : a.val < c.val)
    (ac : R (p a) (p c)) (bd : R (p b) (p d))
    (rest : ∀ i j : Fin m, j.val = i.val+1 → i ≠ a → i ≠ c → R (p i) (p j)) :
    ∃ q : Fin m → Fin n, VertexPath R q ∧ FixedEnds p q := by
  let f : Fin m → Fin m := fun i =>
    if h : i.val ≤ a.val ∨ c.val < i.val then i else
      ⟨b.val+c.val-i.val,by omega⟩
  have out (i : Fin m) (h : i.val ≤ a.val ∨ c.val < i.val) : f i = i :=
    dif_pos h
  have inv (i : Fin m) (h : a.val < i.val ∧ i.val ≤ c.val) :
      (f i).val = b.val+c.val-i.val := by
    dsimp only [f]
    rw [dif_neg (by omega)]
  have twice (i : Fin m) : f (f i) = i := by
    by_cases h : i.val ≤ a.val ∨ c.val < i.val
    · rw [out i h,out i h]
    have e := inv i (by omega)
    apply Fin.ext
    rw [inv (f i) (by omega)]
    omega
  have rev (i j : Fin m) (e : f i = f j) : i = j :=
    (twice i).symm.trans ((congrArg f e).trans (twice j))
  refine ⟨fun i => p (f i),⟨fun i j e => rev i j (hi _ _ e),?_⟩,?_,?_,?_⟩
  · intro i j ij
    change R (p (f i)) (p (f j))
    by_cases eq : i = a
    · subst i
      have e : f j = c := Fin.ext (by rw [inv j (by omega)]; omega)
      rw [out a (by omega),e]
      exact ac
    by_cases eq' : i = c
    · subst i
      have e : f c = b := Fin.ext (by rw [inv c (by omega)]; omega)
      rw [e,out j (by omega),show j=d from Fin.ext (by omega)]
      exact bd
    by_cases h : i.val < a.val ∨ c.val < i.val
    · rw [out i (by omega),out j (by omega)]
      exact rest i j ij eq eq'
    have ei := inv i (by omega)
    have ej := inv j (by omega)
    exact hs _ _ (rest (f j) (f i) (by omega) (by omega) (by omega))
  · intro i h
    exact congrArg p (out i (by omega))
  · intro i h
    exact congrArg p (out i (by omega))
  · intro x
    constructor
    · rintro ⟨i,e⟩
      exact ⟨f i,e⟩
    · rintro ⟨i,e⟩
      exact ⟨f i,(congrArg p (twice i)).trans e⟩
end Repair
theorem repairPath {n m k : Nat} {R : GraphRel n} {p : Fin m → Fin n}
    (hn : NoLoops R) (hs : GraphSym R) (hi : Inj p) (a b : Fin m)
    (gap : b.val = a.val+1)
    (rest : ∀ i j : Fin m, j.val = i.val+1 → i ≠ a → R (p i) (p j))
    (ha : AtLeast k (fun j : Fin m => R (p a) (p j)))
    (hb : AtLeast k (fun j : Fin m => R (p b) (p j))) (big : 2*k > m) :
    ∃ q : Fin m → Fin n, VertexPath R q ∧
      (∀ i : Fin m, i.val = 0 → q i = p i) ∧
      (∀ i : Fin m, i.val+1 = m → q i = p i) ∧
      (∀ x : Fin n, (∃ i, q i = x) ↔ ∃ i, p i = x) := by
  obtain ⟨i,j,ij,ne,e1,e2⟩ := Repair.bridge (p:=p) hn a b gap ha hb big
  by_cases lt : a.val < i.val
  · exact Repair.swap hs hi a b i j gap ij lt e1 e2 (fun u v e h _ => rest u v e h)
  · exact Repair.swap hs hi i j a b ij gap (by omega) (hs _ _ e1) (hs _ _ e2)
      (fun u v e _ h => rest u v e h)
end LongPathDegree
end
section
namespace LongPathDegree
theorem rotateSuffixFixed {n m : Nat} {R : GraphRel n} {p : Fin m → Fin n}
    (hs : GraphSym R) (h : VertexPath R p) (z i j : Fin m)
    (hz : z.val = 0) (hj : j.val = i.val+1) (e : R (p z) (p j)) :
    ∃ u : Fin m → Fin n, VertexPath R u ∧ (∀ a, ∃ b, u a = p b) ∧
      u z = p i ∧ (∀ a : Fin m, j.val ≤ a.val → u a = p a) := by
  let f : Fin m → Fin m := fun a =>
    ⟨if a.val ≤ i.val then i.val - a.val else a.val, by split <;> omega⟩
  have fz : f z = i := Fin.ext (by dsimp only [f]; split <;> omega)
  have fixed (a : Fin m) (ha : j.val ≤ a.val) : f a = a :=
    Fin.ext (by dsimp only [f]; split <;> omega)
  refine ⟨fun a => p (f a), ⟨?_, ?_⟩, fun a => ⟨f a, rfl⟩,
    congrArg p fz, fun a ha => congrArg p (fixed a ha)⟩
  · intro a b hab
    have eq := congrArg Fin.val (h.1 (f a) (f b) hab)
    dsimp only [f] at eq
    split at eq <;> split at eq <;> exact Fin.ext (by omega)
  · intro a b hab
    change R (p (f a)) (p (f b))
    by_cases left : b.val ≤ i.val
    · apply hs
      apply h.2
      dsimp only [f]
      rw [if_pos (show a.val ≤ i.val by omega), if_pos left]
      omega
    · rw [fixed b (by omega)]
      by_cases right : j.val ≤ a.val
      · rw [fixed a right]
        exact h.2 _ _ hab
      · have fa : f a = z := Fin.ext (by dsimp only [f]; split <;> omega)
        have bj : b = j := Fin.ext (by omega)
        rw [fa, bj]
        exact e
theorem rotateFirst {n m : Nat} {R : GraphRel n} {p : Fin m → Fin n}
    (hs : GraphSym R) (h : VertexPath R p) (z i j : Fin m)
    (hz : z.val = 0) (hj : j.val = i.val+1) (e : R (p z) (p j)) :
    ∃ u : Fin m → Fin n, VertexPath R u ∧ (∀ a, ∃ b, u a = p b) ∧
      (∀ a : Fin m, a.val+1 = m → u a = p a) ∧ u z = p i := by
  obtain ⟨u,hu,sub,start,fix⟩ := rotateSuffixFixed hs h z i j hz hj e
  exact ⟨u,hu,sub,fun a ha => fix a (by omega),start⟩
theorem swapFirst {n m : Nat} {R : GraphRel n} {p : Fin m → Fin n}
    (hs : GraphSym R) (h : VertexPath R p) (z o t : Fin m)
    (hz : z.val = 0) (ho : o.val = 1) (ht : t.val = 2) (e : R (p z) (p t)) :
    ∃ u : Fin m → Fin n, VertexPath R u ∧ (∀ a, ∃ b, u a = p b) ∧
      u z = p o ∧ (∀ a : Fin m, 2 ≤ a.val → u a = p a) := by
  obtain ⟨u,hu,sub,start,fix⟩ := rotateSuffixFixed hs h z o t hz (by omega) e
  exact ⟨u,hu,sub,start,fun a ha => fix a (by omega)⟩
end LongPathDegree
end
section
namespace LongPathDegree.Fringe
variable {n m k : Nat} {R : GraphRel n} {p : Fin m → Fin n}
def chord (R : GraphRel n) (a b : Fin n) : GraphRel n :=
  fun x y => R x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
theorem chord_sym (hs : GraphSym R) (a b : Fin n) : GraphSym (chord R a b) := by
  intro x y e
  rcases e with h | ⟨h,g⟩ | ⟨h,g⟩
  · exact Or.inl (hs _ _ h)
  · exact Or.inr (Or.inr ⟨g,h⟩)
  · exact Or.inr (Or.inl ⟨g,h⟩)
theorem chord_path (hp : VertexPath R p) (a b : Fin n) :
    VertexPath (chord R a b) p :=
  ⟨hp.1, fun i j eq => Or.inl (hp.2 i j eq)⟩
theorem unchord (hn : NoLoops R) (hs : GraphSym R) (hp : VertexPath R p)
    (big : m < 2*k) {a b : Fin n} (ha : Rich R p k a) (hb : Rich R p k b)
    (u : Fin m → Fin n) (hu : VertexPath (chord R a b) u)
    (sub : ∀ i, ∃ j, u i = p j) (last : ∀ i : Fin m, i.val+1 = m → u i = p i)
    (z : Fin m) (hz : z.val = 0) :
    Start R p (u z) := by
  intro no
  have bad : ∃ i j : Fin m, j.val = i.val+1 ∧ ¬ R (u i) (u j) := by
    apply Classical.byContradiction
    intro none
    exact no u ⟨hu.1, fun i j eq => Classical.byContradiction fun h => none ⟨i,j,eq,h⟩⟩
      sub last z hz rfl
  obtain ⟨i,j,e,h⟩ := bad
  have gap := Or.resolve_left (hu.2 _ _ e) h
  have pair : Rich R p k (u i) ∧ Rich R p k (u j) := by
    rcases gap with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y]; exact ⟨ha,hb⟩
    · rw [x,y]; exact ⟨hb,ha⟩
  have rest (s t : Fin m) (st : t.val = s.val+1) (ne : s ≠ i) : R (u s) (u t) := by
    rcases hu.2 s t st with ok|⟨x,y⟩|⟨x,y⟩
    · exact ok
    · rcases gap with ⟨v,w⟩|⟨v,w⟩
      · exact False.elim (ne (hu.1 _ _ (x.trans v.symm)))
      · have := hu.1 _ _ (x.trans w.symm)
        have := hu.1 _ _ (y.trans v.symm)
        omega
    · rcases gap with ⟨v,w⟩|⟨v,w⟩
      · have := hu.1 _ _ (x.trans w.symm)
        have := hu.1 _ _ (y.trans v.symm)
        omega
      · exact False.elim (ne (hu.1 _ _ (x.trans v.symm)))
  obtain ⟨q,hq,first,finish,same⟩ := repairPath hn hs hu.1 i j e rest
    (rich_transport hp.1 hu.1 sub pair.1) (rich_transport hp.1 hu.1 sub pair.2) big
  refine no q hq ?_ (fun r hr => (finish _ hr).trans (last _ hr)) z hz (first _ hz)
  intro r
  obtain ⟨a',ha'⟩ := (same (q r)).mp ⟨r,rfl⟩
  rw [←ha']
  exact sub a'
theorem earlier (hn : NoLoops R) (hs : GraphSym R) (hp : VertexPath R p)
    (big : m < 2*k) (reach : ∀ v, Start R p v → Rich R p k v)
    (z : Fin m) (hz : z.val = 0) (rz : Rich R p k (p z))
    (i j : Fin m) (ij : i.val ≤ j.val) (rj : Rich R p k (p j)) :
    Rich R p k (p i) := by
  have descend (a b : Fin m) (ab : b.val = a.val+1) (rb : Rich R p k (p b)) :
      Rich R p k (p a) := by
    obtain ⟨u,hu,sub,last,first⟩ := rotateFirst (chord_sym hs _ _)
      (chord_path hp (p z) (p b)) z a b hz ab (Or.inr (Or.inl ⟨rfl,rfl⟩))
    rw [←first]
    exact reach _ (unchord hn hs hp big rz rb u hu sub last z hz)
  suffices ∀ d : Nat, ∀ a : Fin m, a.val+d = j.val → Rich R p k (p a) from
    this (j.val-i.val) i (by omega)
  intro d
  induction d with
  | zero =>
    intro a e
    rwa [show a = j from Fin.ext (by omega)]
  | succ d ih =>
    intro a e
    exact descend a ⟨a.val+1,by omega⟩ rfl (ih _ (by simp only; omega))
end LongPathDegree.Fringe
end
section
namespace LongPathDegree
theorem prefixPath {n l k : Nat} {R : GraphRel n} {p : Fin l → Fin n}
    (hn : NoLoops R) (hs : GraphSym R) (h : Longest R (fun _ => True) p)
    (hk : 2 ≤ k)
    (noc : ∀ (c : Nat) (r : Fin c → Fin n), VertexCycle R r → c < 2*k)
    (hdeg : MinDeg R (fun _ => True) k) :
    ∃ (m : Nat) (q : Fin m → Fin n), 3 ≤ m ∧ m < 2*k ∧ VertexPath R q ∧
      (∀ (u : Fin m → Fin n), VertexPath R u → (∀ i, ∃ j, u i = q j) →
      (∀ i : Fin m, i.val+1 = m → u i = q i) →
      ∀ z : Fin m, z.val = 0 → ∀ x : Fin n, R (u z) x → ∃ j, q j = x) := by
  have hl : 3 ≤ l := by
    have hl1 := h.1
    obtain ⟨f,hi,hf⟩ := firstNeighbors hn hs h hdeg ⟨0,by omega⟩ rfl
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    have ne : f a ≠ f b := fun e => Nat.zero_ne_one (congrArg Fin.val (hi _ _ e))
    have ha := (hf a).1
    have hb := (hf b).1
    omega
  let m := min l (2*k-1)
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hml : m ≤ l := Nat.min_le_left _ _
  let inc : Fin m → Fin l := fun i => ⟨i.val, by omega⟩
  let q := fun i => p (inc i)
  have hp := h.2.1
  have hq : VertexPath R q := by
    refine ⟨?_, fun i j e => hp.2 (inc i) (inc j) e⟩
    exact fun i j eq => Fin.ext (congrArg (fun x : Fin l => x.val) (hp.1 (inc i) (inc j) eq))
  refine ⟨m,q,hm,by dsimp [m]; omega,hq,?_⟩
  intro u hu sub ends z hz x hx
  let w : Fin l → Fin n := fun i => if a : i.val < m then u ⟨i.val,a⟩ else p i
  have separate (i : Fin m) (j : Fin l) (hj : ¬ j.val < m) : u i ≠ p j := by
    intro e
    obtain ⟨a,ha⟩ := sub i
    have eq := congrArg Fin.val (hp.1 (inc a) j (ha.symm.trans e))
    change a.val = j.val at eq
    omega
  have hw : VertexPath R w := by
    constructor
    · intro i j e
      dsimp only [w] at e
      split at e <;> split at e
      · exact Fin.ext (congrArg (fun x : Fin m => x.val) (hu.1 _ _ e))
      · exact False.elim (separate _ _ (by assumption) e)
      · exact False.elim (separate _ _ (by assumption) e.symm)
      · exact hp.1 _ _ e
    · intro i j e
      dsimp only [w]
      split <;> split
      · exact hu.2 _ _ e
      · rename_i hi hj
        rw [ends ⟨i.val,hi⟩ (by simp only; omega)]
        exact hp.2 i j e
      · omega
      · exact hp.2 _ _ e
  have longest : Longest R (fun _ => True) w := ⟨h.1,hw,fun _ => True.intro,h.2.2.2⟩
  have wz : w (inc z) = u z := by
    dsimp only [w,inc]
    rw [dif_pos z.isLt]
  have back : R x (w (inc z)) := by rw [wz]; exact hs _ _ hx
  obtain ⟨j,hj⟩ := firstOn longest (inc z) hz x True.intro back
  by_cases early : j.val < m
  · dsimp only [w] at hj
    rw [dif_pos early] at hj
    obtain ⟨a,ha⟩ := sub ⟨j.val,early⟩
    exact ⟨a,ha.symm.trans hj⟩
  have iz : (inc z).val = 0 := hz
  obtain ⟨r,hr,_⟩ := finiteSegment hw (inc z) j (by omega) (by rw [hj]; exact back)
  have hc := noc _ r hr
  dsimp only [m] at early
  omega
end LongPathDegree
end
section
namespace LongPathDegree
open Fringe
variable {n m k : Nat} {R : GraphRel n} {p : Fin m → Fin n}
theorem freeNeighbor (hp : Inj p) (big : m < 2*k)
    (nt : ∀ (v : Fin n), ¬ AtLeast k (fun y => R v y ∧ ∃ w, R v w ∧ R y w))
    {a : Fin n} (ra : Rich R p k a) :
    ∃ j, R a (p j) ∧ ¬ Rich R p k (p j) ∧ ¬ (∃ w, R a w ∧ R (p j) w) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨g,gi,ge⟩ := (show AtLeast k (fun i => R a (p i)) from ra)
  apply nt a
  refine ⟨fun i => p (g i),fun i j e => gi _ _ (hp _ _ e),?_⟩
  intro i
  refine ⟨ge i,?_⟩
  apply Classical.byContradiction
  intro bad
  exact no ⟨g i,ge i,fun ri => bad (rich_common ra ri big),bad⟩
theorem singleCycle {n k : Nat} {R : GraphRel n} (hn : NoLoops R) (hs : GraphSym R) (hk : 2 ≤ k)
    (ne : ∃ _x : Fin n, True) (hdeg : MinDeg R (fun _ => True) k)
    (noc : ∀ (c : Nat) (r : Fin c → Fin n), VertexCycle R r → c < 2*k)
    (nt : ∀ (v : Fin n), ¬ AtLeast k (fun y => R v y ∧ ∃ w, R v w ∧ R y w)) : False := by
  obtain ⟨l,q,long⟩ := longestPath R (fun _ => True) ne
  obtain ⟨m,u,hm,big,hp,closed⟩ := prefixPath hn hs long hk noc hdeg
  let z : Fin m := ⟨0,by omega⟩
  let o : Fin m := ⟨1,by omega⟩
  let t : Fin m := ⟨2,by omega⟩
  have hz : z.val = 0 := rfl
  have ho : o.val = 1 := rfl
  have ht : t.val = 2 := rfl
  have reach (v) (s : Start R u v) : Rich R u k v := dense_start hdeg closed s
  have rz : Rich R u k (u z) :=
    reach _ (fun no => no u hp (fun i => ⟨i,rfl⟩) (fun _ _ => rfl) z hz rfl)
  have down := earlier hn hs hp big reach z hz rz
  obtain ⟨x,zx,nx,free⟩ := freeNeighbor hp.1 big nt rz
  have xo : x ≠ o := by
    intro eq
    subst x
    obtain ⟨g,gi,ge⟩ := rz
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    have other : ∃ y : Fin m, y ≠ o ∧ R (u z) (u y) := by
      by_cases e : g i = o
      · exact ⟨g j,fun h => (show j ≠ i from by dsimp [j,i]; omega) (gi _ _ (h.trans e.symm)),ge j⟩
      · exact ⟨g i,e,ge i⟩
    obtain ⟨y,yo,zy⟩ := other
    have yz : y ≠ z := by intro eq; subst y; exact hn _ zy
    let d : Fin m := ⟨y.val-1,by omega⟩
    obtain ⟨b,hb,sub,last,first⟩ := rotateFirst hs hp z d y hz (by dsimp [d]; omega) zy
    have rd : Rich R u k (u d) := reach _ (fun no => no b hb sub last z hz first)
    exact nx (down o d (by dsimp [d]; omega) rd)
  have xz : x ≠ z := by intro eq; subst x; exact hn _ zx
  let d : Fin m := ⟨x.val-1,by omega⟩
  have dx : x.val = d.val+1 := by dsimp [d]; omega
  obtain ⟨b,hb,sub,last,first⟩ := rotateFirst hs hp z d x hz dx zx
  have rd : Rich R u k (u d) := reach _ (fun no => no b hb sub last z hz first)
  have ro := down o d (by omega) rd
  have zo : R (u z) (u o) := hp.2 _ _ (by omega)
  have ox : ¬ R (u o) (u x) := fun e => free ⟨u o,zo,hs _ _ e⟩
  have rt := down t d (by
    have h : x.val ≠ 2 := fun e => ox (hp.2 _ _ (by omega))
    omega) rd
  obtain ⟨y,oy,ny,_⟩ := freeNeighbor hp.1 big nt ro
  have xy : x.val < y.val := by
    have ne : y ≠ x := by intro eq; subst y; exact ox oy
    have ge : ¬ y.val ≤ d.val := fun e => ny (down _ _ e rd)
    omega
  have sh := chord_sym hs (u z) (u t)
  obtain ⟨v,hv,vs,vz,vf⟩ := swapFirst sh (chord_path hp _ _) z o t hz ho ht
    (Or.inr (Or.inl ⟨rfl,rfl⟩))
  let r : Fin m := ⟨y.val-1,by omega⟩
  have ry : y.val = r.val+1 := by dsimp [r]; omega
  have e : chord R (u z) (u t) (v z) (v y) := by
    rw [vz,vf y (by omega)]
    exact Or.inl oy
  obtain ⟨w,hw,ws,wl,wz⟩ := rotateFirst sh hv z r y hz ry e
  have subw (i) : ∃ j, w i = u j := by
    obtain ⟨a,ha⟩ := ws i
    rw [ha]
    exact vs a
  have lastw (i : Fin m) (hi : i.val+1 = m) : w i = u i :=
    (wl i hi).trans (vf i (by omega))
  have h := reach _ (unchord hn hs hp big rz rt w hw subw lastw z hz)
  rw [wz,vf r (by omega)] at h
  exact nx (down _ _ (by omega) h)
end LongPathDegree
end
section
namespace Combined.One
open Augment NG.Release LongPathDegree
open SixBase (Complement)
private theorem omitIndex {k : Nat} (hk : 1 ≤ k) (x : Fin k) :
    ∃ f : Fin (k-1) → Fin k, (∀ i j, f i = f j → i = j) ∧ ∀ i, f i ≠ x := by
  let f : Fin (k-1) → Fin k := fun i =>
    ⟨if i.val < x.val then i.val else i.val + 1, by split <;> omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have a := congrArg Fin.val h
    simp only [f] at a
    split at a <;> split at a <;> omega
  · intro i h
    have a := congrArg Fin.val h
    simp only [f] at a
    split at a <;> omega
private theorem obstruction {n k s t : Nat}
    (R B : Fin n → Fin n → Prop)
    (swap : ∀ i j, i ≠ j → ¬ B i j → R i j)
    (sym : ∀ i j, R i j → R j i)
    (v : Fin n) (f : Fin k → Fin n)
    (hf : ∀ i j, f i = f j → i = j) (hB : ∀ i, B v (f i))
    (hs : 1 ≤ s) (ht : s ≤ t) (hk : t+2 ≤ k)
    (blue : ∀ (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, B v (g i) ∧ ∃ w, B v w ∧ B (g i) w) → a ≤ t)
    (red : ∀ (u : Fin n) (a : Nat) (g : Fin a → Fin n),
      (∀ i j, g i = g j → i = j) →
      (∀ i, R u (g i) ∧ ∃ w, R u w ∧ R (g i) w) → a ≤ s) : False := by
  classical
  have gap : ∀ (a : Nat) (g : Fin a → Fin k), t < a →
      (∀ i j, g i = g j → i = j) →
      ∃ i, ∀ j, g i ≠ j → R (f (g i)) (f j) := by
    intro a g ha hgi
    apply Classical.byContradiction
    intro bad
    apply (Nat.not_le_of_lt ha)
    refine blue a (fun i => f (g i)) (fun i j h => hgi i j (hf _ _ h)) ?_
    intro i
    refine ⟨hB _, ?_⟩
    apply Classical.byContradiction
    intro hn
    apply bad
    refine ⟨i, ?_⟩
    intro j hij
    exact swap _ _ (fun he => hij (hf _ _ he)) (fun hb => hn ⟨f j, hB j, hb⟩)
  obtain ⟨y, hy⟩ := gap k (fun i => i) (by omega) (fun _ _ h => h)
  obtain ⟨p, hp, hpy⟩ := omitIndex (by omega) y
  obtain ⟨z, hz⟩ := gap (k-1) p (by omega) hp
  have ry : ∀ i, R (f y) (f (p i)) := fun i => hy _ (hpy i).symm
  have rz : ∀ i, i ≠ z → R (f (p z)) (f (p i)) :=
    fun i h => hz _ (fun he => h (hp _ _ he.symm))
  obtain ⟨q, _, hqz⟩ := omitIndex (by omega) z
  apply Nat.not_le_of_lt (show s < k-1 by omega)
  refine red (f y) (k-1) (fun i => f (p i))
    (fun i j h => hp _ _ (hf _ _ h)) ?_
  intro i
  refine ⟨ry i, ?_⟩
  by_cases hi : i = z
  · subst i
    let j : Fin (k-1-1) := ⟨0, by omega⟩
    exact ⟨f (p (q j)), ry _, rz _ (hqz _)⟩
  · exact ⟨f (p z), ry z, sym _ _ (rz i hi)⟩
private theorem complement_sym {n : Nat} (G : GraphRel n) (sy : LongPathDegree.GraphSym G) :
    LongPathDegree.GraphSym (Complement G) :=
  fun x y e => ⟨Ne.symm e.1, fun h => e.2 (sy y x h)⟩
private theorem complement_inv {n : Nat} (G : GraphRel n) (lo : NoLoops G) :
    Complement (Complement G) = G := by
  funext i j
  apply propext
  constructor
  · intro h
    exact Classical.byContradiction fun no => h.2 ⟨h.1,no⟩
  · intro h
    refine ⟨?_,fun bad => bad.2 h⟩
    intro e
    subst j
    exact lo i h
private theorem complement_delete {m : Nat} (G : GraphRel (m+1)) (v : Fin (m+1)) :
    Complement (erasedGraph G v) = erasedGraph (Complement G) v := by
  funext i j
  apply propext
  constructor
  · exact fun h => ⟨fun e => h.1 (skipV_inj v i j e),h.2⟩
  · exact fun h => ⟨fun e => h.1 (congrArg (skipV v) e),h.2⟩
abbrev Score := ∀ n : Nat, GraphRel n → Nat
def SingleBound (score : Score) :=
  ∀ n, 7 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G →
    ∀ (c : Nat) (p : Fin c → Fin n), VertexCycle G p → c/2 ≤ score n G
def Initial (score : Score) :=
  ∀ G : GraphRel 6, LongPathDegree.GraphSym G → NoLoops G →
    6 ≤ score 6 G + score 6 (Complement G) + 2
def LocalBound (score : Score) :=
  ∀ m, 6 ≤ m → ∀ (G : GraphRel (m+1)) (v : Fin (m+1)), LongPathDegree.GraphSym G → NoLoops G →
    score m (erasedGraph G v) ≤ score (m+1) G ∧
    (score m (erasedGraph G v) = score (m+1) G →
      ∀ a : Nat, ∀ g : Fin a → Fin (m+1),
      (∀ i j, g i = g j → i = j) →
      (∀ i, G v (g i) ∧ ∃ w, G v w ∧ G (g i) w) → a ≤ score (m+1) G)
private theorem forest_zero {n : Nat} {G : GraphRel n} (h : ∀ (c : Nat) (p : Fin c → Fin n), VertexCycle G p → c/2 ≤ 0) :
    ¬ LinearForest.VertexCycle G := by
  rintro ⟨k,hk,f,hi,edge⟩
  have c : VertexCycle G f :=
    ⟨hk,⟨fun _ _ e => hi e,fun i j e => edge i j (Or.inl e.symm)⟩,
      fun i j a b => edge i j (Or.inr ⟨a,b⟩)⟩
  have := h k f c
  omega
private theorem ordered (score : Score) (lift : LocalBound score)
    (cycles : SingleBound score)
    (m : Nat) (hm : 6 ≤ m)
    (ih : ∀ F : GraphRel m, LongPathDegree.GraphSym F → NoLoops F →
      m ≤ score _ F + score _ (Complement F) + 2)
    (G : GraphRel (m+1)) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G)
    (le : score _ G ≤ score _ (Complement G)) :
    m+1 ≤ score _ G + score _ (Complement G) + 2 := by
  let B := Complement G
  have bs := complement_sym G sy
  have bl : NoLoops B := fun i h => h.1 rfl
  have es (x : Fin (m+1)) : LongPathDegree.GraphSym (erasedGraph G x) :=
    fun i j => sy (skipV x i) (skipV x j)
  have el (x : Fin (m+1)) : NoLoops (erasedGraph G x) := fun i => lo (skipV x i)
  have red (x : Fin (m+1)) := lift m hm G x sy lo
  have blue (x : Fin (m+1)) := lift m hm B x bs bl
  apply Classical.byContradiction
  intro bad
  have del (x : Fin (m+1)) :
      score _ (erasedGraph G x) = score _ G ∧
      score _ (erasedGraph B x) = score _ B := by
    have h := ih (erasedGraph G x) (es x) (el x)
    rw [complement_delete] at h
    have h1 := (red x).1
    have h2 := (blue x).1
    dsimp only [B] at *
    omega
  have scores := cycles _ (by omega) G sy lo
  by_cases hz : score _ G = 0
  · rw [hz] at scores
    apply noHub G sy lo (by omega) (forest_zero scores)
    intro x a g inj hit
    have h : a ≤ score _ (Complement G) := (blue x).2 (del x).2 a g inj hit
    omega
  have mindeg : MinDeg G (fun _ => True) (score _ G + 1) := by
    intro v _
    have many : AtLeast (score _ G + 1) (G v) := by
      apply Classical.byContradiction
      intro low
      obtain ⟨f,hf,hv⟩ := complementEnumeration (B := B)
        (fun _ _ ne h => ⟨ne,h⟩) v low
      exact obstruction (s := score _ G) (t := score _ (Complement G)) G B
        (fun _ _ ne h => Classical.byContradiction fun no => h ⟨ne,no⟩)
        sy v f hf hv (by omega) le (by omega)
        ((blue v).2 (del v).2) (fun x => (red x).2 (del x).1)
    obtain ⟨f,hf,hv⟩ := many
    exact ⟨f,hf,fun i => ⟨hv i,True.intro⟩⟩
  refine LongPathDegree.singleCycle lo sy (by omega) ⟨⟨0,by omega⟩,True.intro⟩ mindeg ?_ ?_
  · intro c r hc
    have := scores c r hc
    omega
  · rintro v ⟨f,hf,hv⟩
    have := (red v).2 (del v).1 _ f hf hv
    omega
theorem graph_total (score : Score) (lift : LocalBound score)
    (cycles : SingleBound score) (base : Initial score) :
    ∀ n, 6 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G →
      n ≤ score _ G + score _ (Complement G) + 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hn G sy lo
    by_cases small : m = 5
    · subst m
      exact base G sy lo
    have hm : 6 ≤ m := by omega
    rcases Nat.le_total (score _ G) (score _ (Complement G)) with le|ge
    · exact ordered score lift cycles m hm (ih hm) G sy lo le
    · have eq := complement_inv G lo
      have t := ordered score lift cycles m hm (ih hm) (Complement G)
        (complement_sym G sy) (fun i h => h.1 rfl) (by rw [eq]; exact ge)
      rw [eq] at t
      omega
variable {K : Type} [Zero K] [One K] [Add K] [Mul K] [Neg K] [Scalar K]
noncomputable def spectralScore (K : Type) [Zero K] [One K] [Add K] [Mul K] : Score :=
  fun _ G => allSaving K G
def CycleInput (K : Type) [Zero K] [One K] [Add K] [Mul K] :=
  SingleBound (spectralScore K)
def BaseInput (K : Type) [Zero K] [One K] [Add K] [Mul K] :=
  Initial (spectralScore K)
theorem total (bg : Background K) (cycles : CycleInput K) (base : BaseInput K) :
    ∀ n, 6 ≤ n → ∀ G : GraphRel n, LongPathDegree.GraphSym G → NoLoops G →
      n ≤ allSaving K G + allSaving K (Complement G) + 2 := by
  have lift : LocalBound (spectralScore K) := by
    intro m hm G v sy lo
    exact H3_all bg m G v sy lo (by omega)
  exact graph_total (spectralScore K) lift cycles base
theorem q_sum (bg : Background K) (cycles : CycleInput K) (base : BaseInput K)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 := by
  have h := total bg cycles base n hn G sy lo
  have red := H1a bg (by omega) G sy
  have blue := H1a bg (by omega) _ (complement_sym G sy)
  omega
theorem q_sum_transfer [Sub K] (D : SixBase.Domain K) (bg : Background K)
    (cycles : CycleInput K) (transfer : SixTransfer D)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 :=
  q_sum bg cycles (H2 D bg transfer) hn G sy lo
end Combined.One
end
end
section
section
namespace Augment.Plane
open Scalar
variable {E K : Type} [Zero E] [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {Jet : (E → K) → (E → K) → Prop} {op : E → K → E → E}
def Reciprocal (op : E → K → E → E) (Jet : (E → K) → (E → K) → Prop) :=
  ∀ f, Linear op f → ∃ g : E → K,
    (∀ x, g x * (1 + f x*f x) = 1) ∧ Jet g (fun _ => 0)
theorem exists_half : ∃ u : K, u+u = 1 := by
  have d : (1 : K)+1 ≠ 0 := fun h => o_ne (two _ h)
  obtain ⟨u,h⟩ := solve _ 1 d
  rw [mad,mro] at h
  exact ⟨u,h⟩
omit [Zero E] in
theorem linearScale (a : K) {f : E → K} (hf : Linear op f) :
    Linear op (fun x => a*f x) := by
  intro x c y
  dsimp only
  rw [hf,mad,mul_swap a c]
theorem linearZero (h0 : op 0 1 0 = 0) {f : E → K} (hf : Linear op f) : f 0 = 0 := by
  have h := hf 0 1 0
  rw [h0,mlo] at h
  exact add_cancel _ _ 0 (h.symm.trans (arz _).symm)
theorem jet_neg (laws : JetLaws Jet) {f df : E → K} (hf : Jet f df) :
    Jet (fun x => -f x) (fun x => -df x) := by
  have h := laws.mul (laws.const (-1)) hf
  simp only [mlz,mnl,mlo,alz] at h
  exact h
theorem circle (u g : K) (hg : g*(1+u*u) = 1) :
    (g*(1 + -(u*u)))*(g*(1 + -(u*u))) + (g*(u+u))*(g*(u+u)) = 1 := by
  have pair (x : K) : (g*x)*(g*x) = g*g*(x*x) := by
    rw [mas g x,mul_swap x g,mas g g]
  have ident : (1 + -(u*u))*(1 + -(u*u)) + (u+u)*(u+u) = (1+u*u)*(1+u*u) := by
    let t := u*u
    have dis (a : K) : (1+a)*(1+a) = (1+a)+(a+a*a) := by rw [mac,mlo,mad,mro]
    rw [dis,dis,mac u u,mad u u,mnl,mnr,nn,exchange]
    have restore : -t + (t+t) = t := by rw [←aas,ali,alz]
    change ((1 + -t) + (t+t)) + ((-t + t*t)+(t+t)) = (1+t)+(t+t*t)
    rw [aas 1,restore, acm (-t) (t*t), aas (t*t),restore,acm (t*t)]
  rw [pair,pair,←mad,ident,←pair,hg,mro]
theorem scalarRotation (laws : JetLaws Jet) (h0 : op 0 1 0 = 0)
    (lin : ∀ f, Linear op f → Jet f f) (inv : Reciprocal op Jet)
    (f : E → K) (hf : Linear op f) :
    ∃ c s : E → K, c 0 = 1 ∧ s 0 = 0 ∧
      (∀ x, c x*c x+s x*s x = 1) ∧ Jet c (fun _ => 0) ∧ Jet s f := by
  obtain ⟨a,ha⟩ := exists_half (K := K)
  let u := fun x => a*f x
  have hu : Linear op u := linearScale a hf
  have u0 := linearZero h0 hu
  obtain ⟨g,hg,jg⟩ := inv u hu
  have g0 : g 0 = 1 := by simpa only [u0,mrz,arz,mro] using hg 0
  have tw (x) : u x + u x = f x := by
    dsimp only [u]
    rw [←mac,ha,mlo]
  refine ⟨fun x => g x*(1 + -(u x*u x)),fun x => g x*(u x+u x),
    by simp only [g0,u0,mrz,nz,arz,mro],
    by simp only [g0,u0,arz,mrz],fun x => circle _ _ (hg x),?_,?_⟩
  · have h := laws.mul jg (laws.add (laws.const 1) (jet_neg laws (laws.mul (lin u hu) (lin u hu))))
    simp only [u0,g0,mrz,mlz,arz,nz] at h
    exact h
  · have h := laws.mul jg (laws.add (lin u hu) (lin u hu))
    have he : (fun x => u x+u x) = f := funext tw
    simp only [g0,mlz,alz,mlo] at h
    rw [he] at h
    exact h
end Augment.Plane
end
section
namespace NG.Finite
open Augment Augment.Scalar NG.Release NG.Local
variable {J : Type} [DecidableEq J] (l : List J) (H : J → J → Prop)
def Cell := {p : J × J // l.idxOf p.1 < l.idxOf p.2 ∧ ¬ H p.1 p.2}
def fst (e : Cell l H) := e.val.1
def snd (e : Cell l H) := e.val.2
variable {l H}
theorem cell_ne (e : Cell l H) : fst l H e ≠ snd l H e := by
  intro eq
  have h : l.idxOf (fst l H e) < l.idxOf (snd l H e) := e.property.1
  rw [eq] at h
  exact Nat.lt_irrefl _ h
def Matches (e : Cell l H) (i j : J) :=
  (i = fst l H e ∧ j = snd l H e) ∨ (i = snd l H e ∧ j = fst l H e)
theorem same {e a : Cell l H} (h : Matches e (fst l H a) (snd l H a)) : a = e := by
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · exact Subtype.ext (Prod.ext u v)
  have ae : l.idxOf (fst l H a) < l.idxOf (snd l H a) := a.property.1
  rw [u,v] at ae
  exact False.elim (Nat.lt_asymm e.property.1 ae)
theorem available (full : ∀ i, i ∈ l) (sy : ∀ i j, H i j → H j i)
    {i j} (ne : i ≠ j) (miss : ¬ H i j) : ∃ e : Cell l H, Matches e i j := by
  rcases Nat.lt_trichotomy (l.idxOf i) (l.idxOf j) with h|h|h
  · exact ⟨⟨(i,j),h,miss⟩,Or.inl ⟨rfl,rfl⟩⟩
  · have ei := List.getElem_idxOf (List.idxOf_lt_length_of_mem (full i))
    have ej := List.getElem_idxOf (List.idxOf_lt_length_of_mem (full j))
    have eq := congrArg (fun k => l[k]?) h
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (full i)),List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (full j)),ei,ej] at eq
    exact False.elim (ne (Option.some.inj eq))
  · exact ⟨⟨(j,i),h,fun a => miss (sy j i a)⟩,Or.inr ⟨rfl,rfl⟩⟩
theorem enum (full : ∀ i, i ∈ l) (H : J → J → Prop) :
    ∃ s : List (Cell l H), ∀ e, e ∈ s := by
  classical
  let f : J × J → Option (Cell l H) := fun p =>
    if hp : l.idxOf p.1 < l.idxOf p.2 ∧ ¬ H p.1 p.2 then some ⟨p,hp⟩ else none
  refine ⟨(allPairs l).filterMap f, ?_⟩
  intro e
  apply List.mem_filterMap.mpr
  exact ⟨e.val,allPairs_full l full _ _,by dsimp only [f]; rw [dif_pos e.property]; rfl⟩
variable {K : Type} [Zero K]
noncomputable def put (x : Cell l H → K) (i j : J) : K := by
  classical
  exact if h : ∃ e : Cell l H, Matches e i j then x h.choose else 0
def read (l : List J) (H : J → J → Prop) (A : Mat J K) (e : Cell l H) :=
  A (fst l H e) (snd l H e)
theorem atCell (x : Cell l H → K) (e : Cell l H) :
    put x (fst l H e) (snd l H e) = x e := by
  have h : ∃ a : Cell l H, Matches a (fst l H e) (snd l H e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  unfold put
  rw [dif_pos h,← same h.choose_spec]
theorem put_sym (x : Cell l H → K) : GraphSym (put x) := by
  intro i j
  have flip (u v : J) (e : Cell l H) (h : Matches e u v) : Matches e v u :=
    h.elim (fun s => Or.inr ⟨s.2,s.1⟩) (fun s => Or.inl ⟨s.2,s.1⟩)
  have unique {u v} (e a : Cell l H) (h : Matches e u v) (g : Matches a u v) : e = a := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact same g
    · exact same (flip _ _ _ g)
  unfold put
  split <;> rename_i h <;> split <;> rename_i q
  · exact congrArg x (unique _ _ h.choose_spec (flip _ _ _ q.choose_spec))
  · exact False.elim (q ⟨_,flip _ _ _ h.choose_spec⟩)
  · exact False.elim (h ⟨_,flip _ _ _ q.choose_spec⟩)
  · rfl
theorem atMatch (x : Cell l H → K) {e : Cell l H} {i j} (h : Matches e i j) :
    put x i j = x e := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact atCell x e
  · exact (put_sym x _ _).trans (atCell x e)
variable [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def op {I : Type} (x : I → K) (c : K) (y : I → K) : I → K := fun i => x i + c * y i
theorem put_mix (x : Cell l H → K) (c : K) (y : Cell l H → K) :
    put (op x c y) = matrixMix (put x) c (put y) := by
  funext i j
  unfold matrixMix put
  split
  · rfl
  · rw [mrz,arz]
local instance zfun {I : Type} : Zero (I → K) := ⟨fun _ => 0⟩
local instance afun {I : Type} : Add (I → K) := ⟨fun x y i => x i + y i⟩
local instance nfun {I : Type} : Neg (I → K) := ⟨fun x i => -(x i)⟩
variable (K) (R : Type) [Zero R] [Add R] [LE R]
structure Euclidean (I : Type) where
  n : (I → K) → R
  order : Radii R
  norm : NormLaws n
  N : ((I → K) → Prop) → Prop
  C : ((I → K) → K) → Prop
  nh : NearLaws 0 N C
  axis : ∀ r, ¬r ≤ 0 → ∀ i : I, ∃ t, n t + n t ≤ r ∧ t i ≠ 0 ∧ ∀ j, t j ≠ 0 → j = i
  jet : ((I → K) → K) → ((I → K) → K) → Prop
  laws : JetLaws jet
  lin : ∀ f, Linear op f → jet f f
  cont : ∀ f g, jet f g → C f
  reciprocal : Plane.Reciprocal op jet
  approx : ∀ B D : (I → K) → (I → K), (∀ i, jet (fun x => B x i) (fun x => D x i)) →
    ∀ p, N p → ∃ r : R, ¬r ≤ 0 ∧ (∀ x, n x ≤ r → p x) ∧
      ∀ x h, n x ≤ r → n (x+h) ≤ r →
        let z := n (B (x+h) + -(B x + D h))
        z + z + z ≤ n h
  extreme : ∀ B : (I → K) → (I → K), (∀ i, C (fun x => B x i)) →
    ∀ r, ¬r ≤ 0 → Extreme n B r
end NG.Finite
end
section
namespace Augment.Plane
open Scalar
variable {J K : Type} [DecidableEq J]
variable [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
omit [DecidableEq J] in
private theorem transpose_mm (l : List J) (A B : Mat J K) :
    transposeM (mm l A B) = mm l (transposeM B) (transposeM A) := by
  funext i j
  exact total_eq l (fun _ _ => mcm _ _)
theorem orthogonal_mul (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    {A B : Mat J K} (ha : Orthogonal l A) (hb : Orthogonal l B) :
    Orthogonal l (mm l A B) := by
  constructor
  · rw [transpose_mm,mm_assoc,←mm_assoc l (transposeM A),ha.1,jet_id_left l nd full,hb.1]
    rfl
  · rw [transpose_mm,mm_assoc,←mm_assoc l B,hb.2,jet_id_left l nd full,ha.2]
    rfl
def pick (a i : J) (c : K) := if i = a then c else 0
def rotate (a b : J) (c s : K) : Mat J K := fun i j =>
  if i = a then pick a j c + pick b j s
  else if i = b then pick a j (-s) + pick b j c
  else pick i j 1
theorem rotate_transpose (a b : J) (ne : a ≠ b) (c s : K) :
    transposeM (rotate a b c s) = rotate a b c (-s) := by
  funext i j
  by_cases ia : i = a <;> by_cases ib : i = b <;> by_cases ja : j = a <;> by_cases jb : j = b
  all_goals try exact False.elim (ne (ia.symm.trans ib))
  all_goals try exact False.elim (ne (ja.symm.trans jb))
  all_goals try subst i
  all_goals try subst j
  all_goals simp_all [transposeM,rotate,pick,arz,alz,nn,Ne.symm ne]
  all_goals try (intro e; cases e; contradiction)
  all_goals simp [eq_comm]
theorem rotate_zero (l : List J) (X : Mat J K) (a b : J) :
    rotate a b 1 0 = mpow l X 0 := by
  funext i j
  by_cases ia : i = a
  · subst i
    simp [rotate,pick,mpow,eq_comm,arz]
  by_cases ib : i = b
  · subst i
    simp [rotate,pick,mpow,ia,eq_comm,alz,nz]
  simp [rotate,pick,mpow,ia,ib,eq_comm]
theorem rotate_left (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (a b : J) (c s : K) (X : Mat J K) (i j : J) :
    mm l (rotate a b c s) X i j =
    if i = a then c * X a j + s * X b j
    else if i = b then (-s)*X a j + c * X b j
    else X i j := by
  have h (u : J) (v : K) :
      total l (fun r => pick u r v * X r j) = v * X u j := by
    rw [total_single l nd _ u (full u)]
    · simp [pick]
    · intro k _ nk
      simp [pick,nk,mlz]
  unfold mm rotate
  split
  · simp only [mac,total_add,h]
  · split
    · simp only [mac,total_add,h]
    · simp only [h,mlo]
theorem rotate_right_inverse (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (a b : J) (ne : a ≠ b) (c s : K) (unit : c*c + s*s = 1) :
    mm l (rotate a b c s) (rotate a b c (-s)) = mpow l (rotate a b c s) 0 := by
  funext i j
  rw [rotate_left l nd full]
  have e : c * -s + s*c = 0 := by rw [mnr,mcm s c,ali]
  have f : -s*c + c*s = 0 := by rw [mnl,mcm s c,ali]
  have g : -s * -s + c*c = 1 := by rw [mnl,mnr,nn,acm]; exact unit
  by_cases ia : i = a
  · subst i
    by_cases ja : j = a
    · subst j
      simp [rotate,pick,mpow,ne,Ne.symm ne,arz,nn,unit]
    by_cases jb : j = b
    · subst j
      simp [rotate,pick,mpow,ne,Ne.symm ne,alz,e]
    simp [rotate,pick,mpow,Ne.symm ne,ja,jb,Ne.symm ja,arz,mrz]
  by_cases ib : i = b
  · subst i
    by_cases ja : j = a
    · subst j
      simp [rotate,pick,mpow,ne,Ne.symm ne,arz,nn,f]
    by_cases jb : j = b
    · subst j
      simp [rotate,pick,mpow,Ne.symm ne,alz,g]
    simp [rotate,pick,mpow,Ne.symm ne,ja,jb,Ne.symm jb,arz,mrz]
  simp [rotate,pick,mpow,ia,ib,eq_comm]
theorem orthogonal_rotate (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (a b : J) (ne : a ≠ b) (c s : K) (unit : c*c + s*s = 1) :
    Orthogonal l (rotate a b c s) := by
  unfold Orthogonal
  rw [rotate_transpose a b ne]
  refine ⟨?_,rotate_right_inverse l nd full a b ne c s unit⟩
  have h := rotate_right_inverse l nd full a b ne c (-s)
    (by rw [mnl,mnr,nn]; exact unit)
  rw [nn] at h
  exact h
end Augment.Plane
end
section
namespace Augment.Plane
open Scalar
variable {E J K : Type} [DecidableEq J]
variable [Zero E] [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {Jet : (E → K) → (E → K) → Prop} {op : E → K → E → E}
def Tangent (l : List J) (Jet : (E → K) → (E → K) → Prop)
    (A : E → Mat J K) : Prop :=
  ∃ Q : E → Mat J K, (∀ x, Orthogonal l (Q x)) ∧
    (∀ X : Mat J K, Q 0 = mpow l X 0) ∧
    ∀ i j, Jet (fun x => Q x i j) (fun x => A x i j)
variable (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
include nd full
theorem tangent_zero (laws : JetLaws Jet) :
    Tangent l Jet (fun _ _ _ => 0) :=
  let Z : Mat J K := fun _ _ => 0
  ⟨fun _ => mpow l Z 0,fun _ => orthogonal_identity l nd full Z,fun _ => rfl,
    fun i j => laws.const (mpow l Z 0 i j)⟩
theorem tangent_add (laws : JetLaws Jet) {A B : E → Mat J K}
    (ha : Tangent l Jet A) (hb : Tangent l Jet B) :
    Tangent l Jet (fun x => addM (A x) (B x)) := by
  obtain ⟨P,hP,pzero,dp⟩ := ha
  obtain ⟨Q,hQ,qzero,dq⟩ := hb
  refine ⟨fun x => mm l (P x) (Q x), fun x => orthogonal_mul l nd full (hP x) (hQ x),?_,?_⟩
  · intro X
    dsimp only
    rw [pzero X,jet_id_left l nd full,qzero X]
  · intro i j
    have h := jet_mm laws l P A Q B dp dq i j
    simp only [pzero (A 0),qzero (A 0),jet_id_left (K := K) l nd full,jet_id_right (K := K) l nd full] at h
    exact h
theorem tangent_sum {I : Type} (laws : JetLaws Jet) (s : List I)
    (A : I → E → Mat J K) (h : ∀ i, Tangent l Jet (A i)) :
    Tangent l Jet (fun x a b => total s (fun i => A i x a b)) := by
  induction s with
  | nil => exact tangent_zero l nd full laws
  | cons i s ih =>
    exact tangent_add l nd full laws (h i) ih
omit nd full in
theorem planeJet (laws : JetLaws Jet) {c s f : E → K}
    (jc : Jet c (fun _ => 0)) (js : Jet s f) (a b : J) (ne : a ≠ b)
    (i j : J) : Jet (fun x => rotate a b (c x) (s x) i j)
      (fun x => f x * skewSingle a b i j) := by
  have jn := jet_neg laws js
  have zn := laws.const 0
  have on := laws.const 1
  by_cases ia : i = a <;> by_cases ib : i = b <;> by_cases ja : j = a <;> by_cases jb : j = b
  all_goals try exact False.elim (ne (ia.symm.trans ib))
  all_goals try exact False.elim (ne (ja.symm.trans jb))
  all_goals try subst i
  all_goals try subst j
  all_goals simp_all [rotate,pick,skewSingle,single,addM,negM,Ne.symm ne,
    arz,alz,mrz,mro,mnr,nz]
  all_goals first | exact jc | exact js | exact jn | exact laws.const _
theorem tangent_plane (laws : JetLaws Jet) (h0 : op 0 1 0 = 0)
    (lin : ∀ f, Linear op f → Jet f f) (inv : Reciprocal op Jet)
    (a b : J) (f : E → K) (hf : Linear op f) :
    Tangent l Jet (fun x i j => f x * skewSingle a b i j) := by
  by_cases ne : a = b
  · subst b
    have h : (fun x i j => f x * skewSingle a a i j) = (fun _ _ _ => 0) := by
      funext x i j
      rw [skewSingle,addM,negM,ari,mrz]
    rw [h]
    exact tangent_zero _ nd full laws
  obtain ⟨c,s,c0,s0,unit,jc,js⟩ := scalarRotation laws h0 lin inv f hf
  refine ⟨fun x => rotate a b (c x) (s x),
    fun x => orthogonal_rotate l nd full a b ne _ _ (unit x),?_,
    planeJet laws jc js a b ne⟩
  intro X
  dsimp only
  rw [c0,s0]
  exact rotate_zero _ _ _ _
end Augment.Plane
end
section
namespace Augment.Plane
open Scalar
variable {E J K : Type} [DecidableEq J]
variable [Zero E] [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem entry_sum (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat J K) (i j : J) :
    total l (fun a => total l (fun b => A a b * single a b i j)) = A i j := by
  rw [total_single l nd _ i (full i)]
  · rw [total_single l nd _ j (full j)]
    · simp [single,mro]
    · intro k _ ne
      simp [single,Ne.symm ne,mrz]
  · intro k _ ne
    apply total_zero
    intro t _
    simp [single,Ne.symm ne,mrz]
theorem skew_sum (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (u : K) (hu : u+u = 1) (A : Mat J K) (ha : Skew A) (i j : J) :
    total l (fun a => total l (fun b => (u * A a b)*skewSingle a b i j)) =
      A i j := by
  let M : Mat J K := fun a b => u * A a b
  have split (a b : J) : (u * A a b)*skewSingle a b i j =
      M a b * single a b i j + -(M a b * single a b j i) := by
    unfold skewSingle addM negM
    rw [mad,mnr,transpose_single b a]
  simp only [split,total_add,total_neg,entry_sum (K := K) l nd full]
  change u * A i j + -(u * A j i) = A i j
  rw [ha j i,mnr,nn,←mac,hu,mlo]
theorem planeRotation (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    {Jet : (E → K) → (E → K) → Prop} {op : E → K → E → E}
    (laws : JetLaws Jet) (h0 : op 0 1 0 = 0)
    (lin : ∀ f, Linear op f → Jet f f) (inv : Reciprocal op Jet)
    (A : E → {M : Mat J K // Skew M})
    (ha : ∀ i j, Linear op (fun x => (A x).val i j)) :
    Tangent l Jet (fun x => (A x).val) := by
  obtain ⟨u,hu⟩ := exists_half (K := K)
  let F := fun a b x i j => (u * (A x).val a b) * skewSingle a b i j
  have h (a b : J) : Tangent l Jet (F a b) :=
    tangent_plane l nd full laws h0 lin inv a b _ (linearScale _ (ha a b))
  have line (a : J) :
      Tangent l Jet (fun x i j => total l (fun b => F a b x i j)) :=
    tangent_sum l nd full laws l (F a) (h a)
  have rep : (fun x => (A x).val) =
      (fun x i j => total l (fun a => total l (fun b => F a b x i j))) :=
    funext fun x => funext fun i => funext fun j =>
      (skew_sum l nd full u hu (A x).val (A x).property i j).symm
  rw [rep]
  exact tangent_sum l nd full laws l (fun a x i j => total l (fun b => F a b x i j)) line
end Augment.Plane
end
section
namespace NG.Finite
open Augment Augment.Scalar NG.Release NG.Local
local instance useZero {I K : Type} [Zero K] : Zero (I → K) := zfun
local instance useAdd {I K : Type} [Add K] : Add (I → K) := afun
local instance useNeg {I K : Type} [Neg K] : Neg (I → K) := nfun
variable {K R J : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
    [Zero R] [Add R] [LE R] [DecidableEq J]
theorem coordinate (setup : ∀ I : Type, (∃ l : List I, ∀ i, i ∈ l) →
    Nonempty (Euclidean K R I)) (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l) :
    Coordinates l K := by
  intro H sy
  obtain ⟨U⟩ := setup (Cell l H) (enum full H)
  have h0 : op (0 : Cell l H → K) 1 0 = 0 := by
    funext i
    change 0 + 1 * (0:K) = 0
    rw [mrz,arz]
  refine ⟨Cell l H → K,R,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,⟨{
      n := U.n, order := U.order, norm := U.norm, N := U.N, C := U.C, nh := U.nh
      put := put, sym := put_sym, read := read l H
      readZero := ?_, proj := ?_, coord := ?_, axis := ?_
      op := op, origin := h0, section_lin := put_mix
      Jet := U.jet, laws := U.laws, lin := U.lin, continuous := U.cont
      planeRotation := Plane.planeRotation l nd full U.laws h0 U.lin U.reciprocal
      approximation := fun B D d => U.approx (fun x => read l H (B x)) (fun h => read l H (D h))
        (fun e => d (fst l H e) (snd l H e))
      extreme := fun B D d => U.extreme (fun x => read l H (B x))
        (fun e => U.cont _ _ (d (fst l H e) (snd l H e))) }⟩⟩
  · intro M blank
    funext e
    exact blank _ _ (cell_ne e) e.property.2
  · intro M t eq
    funext e
    exact (eq _ _ (cell_ne e) e.property.2).trans (atCell t e)
  · intro M t sym mt i j ne miss
    obtain ⟨e,he⟩ := available full sy ne miss
    rw [atMatch t he,←mt]
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact sym _ _
  · intro r pos i j ne miss
    obtain ⟨e,he⟩ := available full sy ne miss
    obtain ⟨t,le,nz,only⟩ := U.axis r pos e
    refine ⟨t,le,by rw [atMatch t he]; exact nz,?_⟩
    intro a b ab no val
    obtain ⟨d,hd⟩ := available full sy ab no
    rw [atMatch t hd] at val
    have eq := only d val
    subst d
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
end NG.Finite
end
section
namespace SixBase.Active
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [Sub K] (D : Domain K)
variable {n : Nat}
def nth : Nat → Ix
  | 0 => .a
  | 1 => .b
  | 2 => .c
  | 3 => .d
  | 4 => .e
  | _ => .f
def label (i : Fin n) := nth i.val
theorem numbered (h : n ≤ 6) (i : Fin n) : num (label i) = i.val := by
  unfold label
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases this with e|e|e|e|e|e <;> rw [e] <;> rfl
theorem label_inj (h : n ≤ 6) (i j : Fin n) (e : label i = label j) : i = j := by
  apply Fin.ext
  rw [← numbered h i, ← numbered h j, e]
theorem invert (i : Ix) (hi : num i < n) : label (⟨num i,hi⟩ : Fin n) = i := by
  cases i <;> rfl
def paddedVec (f : Fin n → K) (i : Ix) := if h : num i < n then f ⟨num i,h⟩ else 0
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] [Sub K] in
theorem at_label (h : n ≤ 6) (f : Fin n → K) (i : Fin n) :
    paddedVec f (label i) = f i := by
  have ok := numbered h i
  unfold paddedVec
  rw [dif_pos (show num (label i) < n from by omega)]
  exact congrArg f (Fin.ext ok)
omit [One K] [Add K] [Neg K] [Mul K] [Scalar K] [Sub K] in
theorem past (f : Fin n → K) (i : Ix) (h : n ≤ num i) : paddedVec f i = 0 :=
  dif_neg (Nat.not_lt.mpr h)
omit [Sub K] in
theorem summation (h : 1 ≤ n ∧ n ≤ 6) (f : Ix → K)
    (pad : ∀ i, n ≤ num i → f i = 0) :
    totalOn f vertices = Augment.total (List.finRange n) (fun i => f (label i)) := by
  have alt : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  simp only [vertices,totalOn]
  rcases alt with e|e|e|e|e|e <;> subst n
  · rw [pad .b (by decide),pad .c (by decide),pad .d (by decide),pad .e (by decide),
      pad .f (by decide),arz,arz,arz,arz,arz]
    rfl
  · rw [pad .c (by decide),pad .d (by decide),pad .e (by decide),pad .f (by decide),arz,arz,arz,arz]
    rfl
  · rw [pad .d (by decide),pad .e (by decide),pad .f (by decide),arz,arz,arz]
    rfl
  · rw [pad .e (by decide),pad .f (by decide),arz,arz]
    rfl
  · rw [pad .f (by decide),arz]
    rfl
  · rfl
theorem cast_zero : D.cast 0 = 0 := by
  have h := D.scale_as_mul 0 1
  rw [D.zero_scale, mro] at h
  exact h.symm
theorem cast_ne {a : Int} (ha : a ≠ 0) : D.cast a ≠ 0 := by
  intro no
  apply o_ne (K := K)
  apply D.cancel a 1 ha
  rw [D.scale_as_mul, no, mlz]
def block (n : Nat) (A : SixBase.Mat) : Augment.Mat (Fin n) K :=
  fun i j => D.cast (A (label i) (label j))
omit [One K] [Neg K] [Scalar K] in
theorem block_sym (A : SixBase.Mat) (sy : ∀ i j, A i j = A j i) :
    Augment.GraphSym (block D n A) := fun i j => congrArg D.cast (sy (label i) (label j))
theorem cast_prod (hn : 1 ≤ n ∧ n ≤ 6) (A : SixBase.Mat)
    (pad : ∀ i j, n ≤ num j → A i j = 0) (i j : Fin n) :
    D.cast (prod A A (label i) (label j)) =
    mm (List.finRange n) (block D n A) (block D n A) i j := by
  have h := prod_scale D.toScalars A A (label i) (label j) 1
  rw [D.scale_as_mul, mro, summation hn _ (by
      intro x hx
      rw [pad _ _ hx, D.zero_scale])] at h
  refine h.trans ?_
  apply total_eq
  intro x _
  rw [D.scale_as_mul, D.scale_as_mul, mro]
  rfl
end SixBase.Active
end
section
namespace SixBase.Active
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [Sub K] (D : Domain K) {n : Nat}
section
omit [One K] [Add K] [Mul K] [Neg K] [Scalar K] [Sub K]
def extend (X : Augment.Mat (Fin n) K) : Pair → K :=
  fun p => paddedVec (fun i => paddedVec (X i) p.2) p.1
theorem extend_row (X : Augment.Mat (Fin n) K) (i j : Ix) (h : n ≤ num i) :
    extend X (i,j) = 0 := past _ _ h
theorem extend_col (X : Augment.Mat (Fin n) K) (i j : Ix) (h : n ≤ num j) :
    extend X (i,j) = 0 := by
  change paddedVec (fun a => paddedVec (X a) j) i = 0
  unfold paddedVec
  split
  · exact dif_neg (Nat.not_lt.mpr h)
  · rfl
theorem extend_at (h : n ≤ 6) (X : Augment.Mat (Fin n) K) (i j : Fin n) :
    extend X (label i,label j) = X i j := by
  change paddedVec (fun a => paddedVec (X a) (label j)) (label i) = X i j
  rw [at_label h, at_label h]
theorem extend_sym (hn : n ≤ 6) (X : Augment.Mat (Fin n) K) (sy : Augment.GraphSym X) (i j : Ix) :
    extend X (i,j) = extend X (j,i) := by
  by_cases hi : n ≤ num i
  · rw [extend_row X _ _ hi, extend_col X _ _ hi]
  by_cases hj : n ≤ num j
  · rw [extend_col X _ _ hj, extend_row X _ _ hj]
  rw [← invert i (Nat.lt_of_not_ge hi),← invert j (Nat.lt_of_not_ge hj),
    extend_at hn,extend_at hn, sy]
theorem extend_diag (hn : n ≤ 6) (X : Augment.Mat (Fin n) K) (diag : ∀ i, X i i = 0) (i : Ix) :
    extend X (i,i) = 0 := by
  by_cases hi : n ≤ num i
  · exact extend_row X i i hi
  rw [← invert i (Nat.lt_of_not_ge hi), extend_at hn, diag]
end
theorem left_at (hn : 1 ≤ n ∧ n ≤ 6) (X : Augment.Mat (Fin n) K) (A : SixBase.Mat)
    (i j : Fin n) :
    leftProduct D.toScalars A (extend X) (label i) (label j) =
      mm (List.finRange n) (block D n A) X i j := by
  unfold leftProduct
  rw [summation hn _ (by intro k h; rw [extend_row X _ _ h,D.scale_zero])]
  apply total_eq
  intro k _
  rw [extend_at hn.2,D.scale_as_mul]
  rfl
theorem right_at (hn : 1 ≤ n ∧ n ≤ 6) (X : Augment.Mat (Fin n) K) (A : SixBase.Mat)
    (i j : Fin n) :
    rightProduct D.toScalars (extend X) A (label i) (label j) =
      mm (List.finRange n) X (block D n A) i j := by
  unfold rightProduct
  rw [summation hn _ (by intro k h; rw [extend_col X _ _ h,D.scale_zero])]
  apply total_eq
  intro k _
  rw [extend_at hn.2,D.scale_as_mul,mcm]
  rfl
theorem comm_transport (hn : 1 ≤ n ∧ n ≤ 6) (X : Augment.Mat (Fin n) K) (A : SixBase.Mat)
    (sy : ∀ i j, A i j = A j i) (pad : ∀ i j, n ≤ num j → A i j = 0)
    (hc : Comm (List.finRange n) (block D n A) X) (i j : Ix) :
    leftProduct D.toScalars A (extend X) i j =
      rightProduct D.toScalars (extend X) A i j := by
  by_cases hi : n ≤ num i
  · have x : leftProduct D.toScalars A (extend X) i j = 0 := by
      apply totalOn_zero D.toScalars
      intro k _
      rw [sy i k,pad _ _ hi,D.zero_scale]
    rw [x]
    symm
    apply totalOn_zero D.toScalars
    intro k _
    rw [extend_row X _ _ hi,D.scale_zero]
  by_cases hj : n ≤ num j
  · have x : leftProduct D.toScalars A (extend X) i j = 0 := by
      apply totalOn_zero D.toScalars
      intro k _
      rw [extend_col X _ _ hj,D.scale_zero]
    rw [x]
    symm
    apply totalOn_zero D.toScalars
    intro k _
    rw [pad _ _ hj,D.zero_scale]
  rw [← invert i (Nat.lt_of_not_ge hi),← invert j (Nat.lt_of_not_ge hj),
    left_at D hn, right_at D hn,hc]
omit [Sub K] in
theorem power_one (X : Augment.Mat (Fin n) K) :
    mpow (List.finRange n) X 1 = X := by
  funext i j
  change Augment.total (List.finRange n) (fun k => X i k * (if k = j then 1 else 0)) = X i j
  rw [total_single _ (List.nodup_finRange n) _ j (List.mem_finRange j)
    (by intro k _ e; rw [if_neg e, mrz]),if_pos rfl,mro]
theorem trace_transport (hn : 1 ≤ n ∧ n ≤ 6) (X : Augment.Mat (Fin n) K) (A : SixBase.Mat)
    (pad : ∀ i j, n ≤ num j → A i j = 0) :
    traceRight D.toScalars (extend X) (prod A A) =
    trm (List.finRange n) X (mpow (List.finRange n) (block D n A) 2) := by
  have h : block D n (prod A A) = mm (List.finRange n) (block D n A) (block D n A) :=
    funext fun i => funext fun j => cast_prod D hn A pad i j
  unfold traceRight
  rw [summation hn _ (by
      intro i hi
      apply totalOn_zero D.toScalars
      intro k _
      rw [extend_row X _ _ hi,D.scale_zero])]
  apply total_eq
  intro i _
  rw [right_at D hn, h]
  change _ = mm _ X (mm _ _ (mpow (List.finRange n) (block D n A) 1)) i i
  rw [power_one]
theorem active_smp (bg : Background K) (hn : 1 ≤ n ∧ n ≤ 6)
    (A : SixBase.Mat) (sy : ∀ i j, A i j = A j i)
    (pad : ∀ i j, n ≤ num j → A i j = 0) (hs : SmallSMP D.toScalars A n) :
    SMP (List.finRange n) (block D n A) := by
  intro X sym pat comm tr
  have cover := bg.spectral (List.finRange n) (List.nodup_finRange n) (fun i => List.mem_finRange i)
  have t := (all_trace_iff _ (List.nodup_finRange n) (fun i => List.mem_finRange i)
    cover _ X (block_sym D A sy)).mp tr 2
  have zero : ∀ p, extend X p = 0 := by
    refine hs (extend X) (extend_sym hn.2 X sym) (extend_diag hn.2 X pat.1)
      (extend_col X) ?_ (comm_transport D hn X A sy pad comm) ?_
    · intro i j nz
      by_cases hi : n ≤ num i
      · exact extend_row X i j hi
      by_cases hj : n ≤ num j
      · exact extend_col X i j hj
      let a : Fin n := ⟨num i,Nat.lt_of_not_ge hi⟩
      let b : Fin n := ⟨num j,Nat.lt_of_not_ge hj⟩
      have ia : label a = i := invert i _
      have jb : label b = j := invert j _
      rw [←ia,←jb,extend_at hn.2]
      by_cases ab : a = b
      · rw [ab,pat.1]
      apply pat.2 _ _ ⟨ab,?_⟩
      unfold block
      rw [ia,jb]
      exact cast_ne D nz
    · rw [trace_transport D hn X A pad,t]
  intro i j
  exact (extend_at hn.2 X i j).symm.trans (zero _)
end SixBase.Active
end
section
namespace SixBase.Active
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [Sub K] (D : Domain K) {n : Nat}
theorem active_root (hn : 1 ≤ n ∧ n ≤ 6) (A : SixBase.Mat)
    (sy : ∀ i j, A i j = A j i) (pad : ∀ i j, n ≤ num j → A i j = 0)
    (r : K) (hr : Root (List.finRange n) (block D n A) r) : SixBase.Eigen D A n r := by
  obtain ⟨x,hx,i,hi⟩ := hr
  refine ⟨paddedVec x,⟨label i,by rw [at_label hn.2]; exact hi⟩,past x,?_⟩
  intro j
  by_cases hj : n ≤ num j
  · rw [past x _ hj,mrz]
    apply totalOn_zero D.toScalars
    intro k _
    rw [sy j k,pad _ _ hj,D.zero_scale]
  · rw [← invert j (Nat.lt_of_not_ge hj),at_label hn.2,← hx]
    unfold act
    rw [summation hn _ (by intro k h; rw [past x k h,D.scale_zero])]
    apply total_eq
    intro k _
    rw [at_label hn.2,D.scale_as_mul]
    rfl
theorem active_few (bg : Background K) (hn : 1 ≤ n ∧ n ≤ 6) (A : SixBase.Mat)
    (sy : ∀ i j, A i j = A j i) (pad : ∀ i j, n ≤ num j → A i j = 0)
    (d : Nat) (h : Few D A n d) : rootNumber (List.finRange n) (block D n A) ≤ d := by
  let l := List.finRange n
  have nd : l.Nodup := List.nodup_finRange _
  have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
  have pos := positive_of_cover l (bg.spectral l nd full)
  let m := rootNumber l (block D n A)
  obtain ⟨ev,dis,spec⟩ := counts_rootNumber l nd full pos (block D n A) (block_sym D A sy)
  let f := fun i : Fin m => ev i.val
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j e
    apply Fin.ext
    exact Classical.byContradiction (fun ne => dis i.val i.isLt j.val j.isLt ne e)
  have aux (xs : List (Fin m)) (nx : xs.Nodup) : (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      obtain ⟨na,nt⟩ := List.nodup_cons.mp nx
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nt⟩
      intro he
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp he
      exact na (inj b a eq ▸ hb)
  have b := h _ (aux _ (List.nodup_finRange m)) (by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact active_root D hn A sy pad _ ((spec _).mpr ⟨i.val,i.isLt,rfl⟩))
  simpa only [List.length_map,List.length_finRange] using b
end SixBase.Active
end
section
namespace SixBase
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Augment.Scalar K]
namespace SpectralCast
def natVal : Nat → K
  | 0 => 0
  | n+1 => 1 + natVal n
def intVal : Int → K
  | .ofNat n => natVal n
  | .negSucc n => -(natVal (n+1))
theorem natVal_total {I : Type} (l : List I) :
    Augment.total l (fun _ => (1 : K) * 1) = natVal l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 1 * 1 + Augment.total l (fun _ => (1 : K) * 1) = (1 : K) + natVal l.length
    rw [ih,mro]
theorem natVal_ne (bg : Background K) (n : Nat) (hn : 0 < n) :
    (natVal n : K) ≠ 0 := by
  have pos := positive_of_cover (List.finRange n)
    (bg.spectral _ (List.nodup_finRange _) (fun i => List.mem_finRange i))
  have h := pos (fun _ => (1 : K)) ⟨⟨0,hn⟩,o_ne⟩
  rw [natVal_total, List.length_finRange] at h
  exact h
theorem intVal_ne (bg : Background K) (z : Int) (h : z ≠ 0) : (intVal z : K) ≠ 0 := by
  cases z with
  | ofNat n => exact natVal_ne bg n (Nat.pos_of_ne_zero (fun e => h (congrArg Int.ofNat e)))
  | negSucc n =>
    intro e
    have a := congrArg (fun x : K => -x) e
    change -(-(natVal (n+1) : K)) = -0 at a
    rw [nn, nz] at a
    exact natVal_ne bg (n+1) (by omega) a
theorem intVal_succ (z : Int) : (intVal (z+1) : K) = 1 + intVal z := by
  cases z with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) from rfl]
    rfl
  | negSucc n =>
    have e : (intVal (Int.negSucc n + 1) : K) = -(natVal n) := by
      cases n with
      | zero =>
        rw [show Int.negSucc 0 + 1 = Int.ofNat 0 by decide, intVal, natVal, nz]
      | succ m =>
        rw [show Int.negSucc (m+1) + 1 = Int.negSucc m by omega]
        rfl
    rw [e, intVal, natVal, nadd, ← aas, ari, alz]
private theorem int_rec (P : Int → Prop) (base : P 0)
    (step : ∀ z, P z ↔ P (z+1)) (z : Int) : P z := by
  cases z with
  | ofNat n =>
    induction n with
    | zero => exact base
    | succ n ih =>
      rw [show Int.ofNat (n+1) = Int.ofNat n + 1 from rfl]
      exact (step _).mp ih
  | negSucc n =>
    induction n with
    | zero =>
      apply (step _).mpr
      rw [show Int.negSucc 0 + 1 = 0 by decide]
      exact base
    | succ n ih =>
      apply (step _).mpr
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      exact ih
theorem intVal_add (a b : Int) : (intVal (a+b) : K) = intVal a + intVal b := by
  apply int_rec (fun z => (intVal (a+z) : K) = intVal a + intVal z) _ _ b
  · rw [Int.add_zero, show (intVal 0 : K) = 0 from rfl, arz]
  · intro z
    rw [← Int.add_assoc, intVal_succ, intVal_succ, ← aas, acm (intVal a) (1 : K), aas]
    exact ⟨fun h => congrArg (fun x : K => 1 + x) h, Augment.add_cancel _ _ _⟩
theorem intVal_mul (a b : Int) : (intVal (a*b) : K) = intVal a * intVal b := by
  apply int_rec (fun z => (intVal (a*z) : K) = intVal a * intVal z) _ _ b
  · rw [Int.mul_zero, show (intVal 0 : K) = 0 from rfl, mrz]
  · intro z
    rw [Int.mul_add, Int.mul_one, intVal_add, intVal_succ, mad, mro, acm (intVal (a*z) : K)]
    exact ⟨fun h => congrArg (fun x : K => intVal a + x) h, Augment.add_cancel _ _ _⟩
theorem cancel_scale (bg : Background K) (z : Int) (x : K)
    (hz : z ≠ 0) (eq : intVal z * x = 0) : x = 0 := by
  apply Augment.mul_cancel _ _ _ (intVal_ne bg z hz)
  rw [mcm x,eq,mlz]
theorem right_cancel (x y z : K) (e : x + z = y + z) : x = y := by
  rw [acm x z, acm y z] at e
  exact Augment.add_cancel _ _ _ e
end SpectralCast
open SpectralCast
theorem makeDomain (bg : Background K) :
    ∃ s : Sub K, letI := s; Nonempty (Domain K) := by
  letI s : Sub K := ⟨fun x y => x + -y⟩
  let d : Domain K := {
    scale := fun z x => intVal z * x
    left := alz
    right := arz
    shuffle := exchange
    scale_zero := fun z => mrz _
    one_scale := by
      intro x
      change ((1 : K) + 0) * x = x
      rw [arz,mlo]
    zero_scale := fun x => mlz x
    scale_add := fun _ => mad _
    add_scale := by
      intro z w x
      rw [intVal_add, mac]
    scale_mul := by
      intro z w x
      rw [intVal_mul, mas]
    cancel := cancel_scale bg
    cast := intVal
    scale_as_mul := fun _ _ => rfl
    mul_zero := mrz
    mul_comm := mcm
    mul_assoc := mas
    add_mul := mac
    sub_mul := by
      intro x y z
      change (x + -y) * z = x*z + -(y*z)
      rw [mac,mnl]
    cross := by
      intro x y z
      change (x + -y) + (y + -z) = x + -z
      rw [← aas, aas x,ali,arz]
    diff_add := by
      intro a b c d
      change (a+b) + -(c+d) = (a + -c) + (b + -d)
      rw [nadd, exchange]
    diff_left := by
      intro a b c
      change (a+b) + -(a+c) = b + -c
      rw [nadd,exchange,ari,alz]
    diff_right := by
      intro a b c
      change (a+b) + -(c+b) = a + -c
      rw [nadd,exchange,ari,arz]
    sub_ne := by
      intro x y ne e
      exact ne (right_cancel x y (-y) (e.trans (ari y).symm))
    add_cancel := right_cancel
    mul_cancel := Augment.mul_cancel
  }
  exact ⟨s,⟨d⟩⟩
end SixBase
end
section
namespace NG.Release
open Augment
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem embedded (bg : Background K) {m n : Nat} (hm : 1 ≤ m)
    {G : Fin n → Fin n → Prop} (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i)
    (f : Fin m → Fin n) (fi : ∀ i j, f i = f j → i = j) (A : Mat (Fin m) K)
    (sym : GraphSym A) (smp : SMP (List.finRange m) A)
    (sub : ∀ i j, i ≠ j → A i j ≠ 0 → G (f i) (f j)) :
    m ≤ saving K G + rootNumber (List.finRange m) A := by
  induction n with
  | zero => exact Fin.elim0 (f ⟨0,by omega⟩)
  | succ n ih =>
    by_cases out : ∃ v, ∀ i, f i ≠ v
    · obtain ⟨v,vout⟩ := out
      obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun i => skipV_covers v (f i) (vout i))
      have hn : 1 ≤ n := by have := (g ⟨0,by omega⟩).isLt; omega
      have gi (i j) (eq : g i = g j) : i = j := by
        apply fi
        rw [←hg i,←hg j,eq]
      have sm : ∀ i j, i ≠ j → A i j ≠ 0 → erasedGraph G v (g i) (g j) := by
        intro i j ne nz
        change G (skipV v (g i)) (skipV v (g j))
        rw [hg i,hg j]
        exact sub _ _ ne nz
      have h := ih (G:=erasedGraph G v) (fun _ _ => sy _ _) (fun _ => lo _) g gi sm
      exact Nat.le_trans h (Nat.add_le_add_right (H3 bg n G v sy lo hn).1 _)
    have all (v) : ∃ i, f i = v :=
      Classical.byContradiction fun no => out ⟨v,fun i eq => no ⟨i,eq⟩⟩
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice all
    have gf (i) : g (f i) = i := fi _ _ (hg _)
    let l := List.finRange m
    have nd : l.Nodup := List.nodup_finRange _
    have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
    have perm : (l.map f).Perm (List.finRange (n+1)) := by
      apply (List.perm_ext_iff_of_nodup (map_nd l f fi nd) (List.nodup_finRange _)).mpr
      intro i
      exact ⟨fun _ => List.mem_finRange i,fun _ => List.mem_map.mpr ⟨g i,full _,hg i⟩⟩
    have size : m = n+1 := by simpa only [l,List.length_map,List.length_finRange] using perm.length_eq
    let H := fun i j => G (f i) (f j)
    let d := rootNumber (K:=K) l
    let cost := minRoots K (List.finRange (n+1)) G
    have opt : Infimum l H d cost := by
      apply (transport_inf (K:=K) l f g gf hg G cost).mpr
      apply (perm_inf (K:=K) _ _ perm G cost).mpr
      exact goodMin bg _ (List.nodup_finRange _) (fun i => List.mem_finRange i) G sy
    have spec := bg.spectral l nd full
    have build := charts_of_orbit l nd full d (counts_rootNumber l nd full
      (positive_of_cover l spec)) spec (orbitCharts _ nd full (bg.coordinates _ nd full))
    have blank : off H A :=
      fun i j ne no => Classical.byContradiction fun nz => no (sub i j ne nz)
    obtain ⟨B,hb,sb,le⟩ := arbitrarySupergraph l nd full H (fun _ _ => sy _ _) d build A sym blank smp
    have small : cost ≤ d A := Nat.le_trans (opt.1 B ⟨hb,sb⟩) le
    change m ≤ (n+1 - cost) + d A
    omega
theorem embedded_all (bg : Background K) {m n : Nat} (hm : 1 ≤ m)
    {F : Fin m → Fin m → Prop} {G : Fin n → Fin n → Prop}
    (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i)
    (f : Fin m → Fin n) (fi : ∀ i j, f i = f j → i = j) (A : Mat (Fin m) K)
    (va : ValidAll (List.finRange m) F A) (sub : ∀ i j, F i j → G (f i) (f j)) :
    m ≤ allSaving K G + rootNumber (List.finRange m) A := by
  have nd := List.nodup_finRange m
  have full : ∀ i, i ∈ List.finRange m := fun i => List.mem_finRange i
  have v := (valid_iff_all _ nd full (bg.spectral _ nd full) F A).mpr va
  rw [allSaving_eq bg G sy]
  apply embedded bg hm sy lo f fi A v.1.1
  · exact subSMP _ F (graph A) A v.2 (fun i j ne adj => ⟨ne,(v.1.2 i j ne).mpr adj⟩)
  · exact fun i j ne nz => sub i j ((v.1.2 i j ne).mp nz)
end NG.Release
end
section
namespace SixBase.Active
open Augment NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable [Sub K] (D : Domain K)
theorem subgraphLaw (bg : Background K) {m : Nat} (G : Fin m → Fin m → Prop)
    (sy : ∀ i j, G i j → G j i) (lo : ∀ i, ¬ G i i) :
    SubgraphLaw D G (saving K G) := by
  intro A n d f e
  let g := fun i : Fin n => f (label i)
  have gi : ∀ i j, g i = g j → i = j :=
    fun i j eq => label_inj e.range.2 i j (e.injective _ _ eq)
  have sub (i j : Fin n) (ne : i ≠ j) (nz : block D n A i j ≠ 0) : G (g i) (g j) := by
    have a : A (label i) (label j) ≠ 0 := by
      intro no
      apply nz
      unfold block
      rw [no,cast_zero]
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact e.subgraph _ _ ⟨by rw [numbered e.range.2,numbered e.range.2]; exact lt,a⟩
    · exact False.elim (ne (Fin.ext eq))
    · apply sy
      exact e.subgraph _ _ ⟨by rw [numbered e.range.2,numbered e.range.2]; exact gt,
        by rw [e.symmetric (label j) (label i)]; exact a⟩
  have em := NG.Release.embedded bg e.range.1 sy lo g gi (block D n A) (block_sym D A e.symmetric)
    (active_smp D bg e.range A e.symmetric e.padded e.smp) sub
  have few := active_few D bg e.range A e.symmetric e.padded d e.few
  exact Nat.le_trans em (Nat.add_le_add_left few _)
theorem sixTransfer (bg : Background K) : Combined.SixTransfer D :=
  fun G sy lo => subgraphLaw D bg G sy lo
end SixBase.Active
namespace Combined.One
open Augment NG.Release LongPathDegree
open SixBase (Complement)
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem sixBase (bg : Background K) : BaseInput K := by
  obtain ⟨s,⟨D⟩⟩ := SixBase.makeDomain bg
  letI := s
  exact Combined.H2 D bg (SixBase.Active.sixTransfer D bg)
theorem q_sum_of_cycle (bg : Background K) (cycles : CycleInput K)
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 :=
  q_sum bg cycles (sixBase bg) hn G sy lo
end Combined.One
end
section
namespace SignedCycle
variable {V : Type} [Add V] [Zero V]
def finiteSegment : Nat → (Int → V) → V
  | 0, _ => 0
  | k+1, f => finiteSegment k f + f (k : Int)
structure ScalarLaws (V : Type) [Add V] [Zero V] : Prop where
  comm : ∀ x y : V, x + y = y + x
  assoc : ∀ x y z : V, (x + y) + z = x + (y + z)
  add0 : ∀ x : V, x + 0 = x
  cancel : ∀ x y z : V, x + z = y + z → x = y
  torsion : ∀ (n : Nat) (x : V), 1 ≤ n → finiteSegment n (fun _ => x) = 0 → x = 0
private theorem zeroAdd (L : ScalarLaws V) (x : V) : 0 + x = x := by
  rw [L.comm, L.add0]
private theorem interchange (L : ScalarLaws V) (a b c d : V) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [L.assoc, ← L.assoc b, L.comm b c, L.assoc c, ← L.assoc]
private theorem twiceZero (L : ScalarLaws V) {x : V} (h : x+x = 0) : x = 0 := by
  apply L.torsion 2 x (by decide)
  change (0+x)+x = 0
  rw [zeroAdd L, h]
private theorem segmentAdd (L : ScalarLaws V) (n : Nat) (f g : Int → V) :
    finiteSegment n (fun i => f i + g i) = finiteSegment n f + finiteSegment n g := by
  induction n with
  | zero => exact (L.add0 0).symm
  | succ n ih =>
    simp only [finiteSegment]
    rw [ih, interchange L]
private theorem segmentCongr (n : Nat) (f g : Int → V)
    (h : ∀ i : Nat, i < n → f (i : Int) = g (i : Int)) :
    finiteSegment n f = finiteSegment n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finiteSegment]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
private theorem slide (L : ScalarLaws V) (n : Nat) (f : Int → V) :
    finiteSegment n (fun i => f (i+1)) + f 0 = finiteSegment n f + f (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finiteSegment, Int.natCast_succ]
    rw [L.assoc, L.comm (f ((n : Int)+1)), ← L.assoc, ih]
private theorem rotate (L : ScalarLaws V) (n k : Nat) (f : Int → V)
    (period : ∀ i, f (i+(n : Int)) = f i) :
    finiteSegment n (fun i => f (i-(k : Int))) = finiteSegment n f := by
  induction k with
  | zero =>
    have eq : (fun i : Int => f (i - ((0 : Nat) : Int))) = f :=
      funext (fun i => congrArg f (by omega))
    rw [eq]
  | succ k ih =>
    let g := fun i : Int => f (i-((k+1 : Nat) : Int))
    have h := slide L n g
    have e : g (n : Int) = g 0 := by
      unfold g
      rw [show (n : Int) - ((k+1 : Nat) : Int) = (0 - ((k+1 : Nat) : Int)) + (n : Int) by omega,
        period]
    rw [e] at h
    have h' := L.cancel _ _ _ h
    have eq : (fun i => g (i+1)) = (fun i => f (i - (k : Int))) := by
      funext i
      exact congrArg f (by omega)
    rw [eq, ih] at h'
    exact h'.symm
abbrev Op (V : Type) := (Int → V) → Int → V
def unitOp : Op V := fun x i => x i
def plusOp (p q : Op V) : Op V := fun x i => p x i + q x i
def step (p : Op V) : Op V := fun x i => p x (i-1) + p x (i+1)
def shift (j : Nat) : Op V := fun x i => x (i-(j : Int)) + x (i+(j : Int))
def power : Nat → Op V → Op V
  | 0, p => p
  | k+1, p => power k (step p)
def pairing (b : Nat) (X : Int → Int → V) (p : Op V) : V :=
  finiteSegment b (fun i => p (X i) i)
private theorem stepAdd (L : ScalarLaws V) (p q : Op V) :
    step (plusOp p q) = plusOp (step p) (step q) := by
  funext x i
  exact interchange L _ _ _ _
private theorem powerAdd (L : ScalarLaws V) (k : Nat) (p q : Op V) :
    power k (plusOp p q) = plusOp (power k p) (power k q) := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih => simp only [power, stepAdd L, ih]
private theorem pairAdd (L : ScalarLaws V) (b : Nat) (X : Int → Int → V) (p q : Op V) :
    pairing b X (plusOp p q) = pairing b X p + pairing b X q :=
  segmentAdd L b (fun i => p (X i) i) (fun i => q (X i) i)
theorem recurrence (L : ScalarLaws V) (j : Nat) :
    plusOp (shift (j+2) : Op V) (shift j) = step (shift (j+1)) := by
  funext x i
  simp only [plusOp, step, shift]
  rw [show i-1-((j+1 : Nat) : Int) = i-((j+2 : Nat) : Int) by omega,
      show i-1+((j+1 : Nat) : Int) = i+(j : Int) by omega,
      show i+1-((j+1 : Nat) : Int) = i-(j : Int) by omega,
      show i+1+((j+1 : Nat) : Int) = i+((j+2 : Nat) : Int) by omega]
  rw [L.comm (x (i-(j : Int))) (x (i+(j : Int))), interchange L,
    L.comm (x (i+((j+2 : Nat) : Int))) (x (i-(j : Int)))]
theorem shiftMoments (L : ScalarLaws V) (b : Nat) (X : Int → Int → V)
    (moments : ∀ k, pairing b X (power k unitOp) = 0) :
    ∀ j, pairing b X (shift j) = 0 := by
  let good := fun j : Nat => ∀ k, pairing b X (power k (shift j)) = 0
  have base0 : good 0 := by
    intro k
    have e : (shift 0 : Op V) = plusOp unitOp unitOp := by
      funext x i
      unfold shift plusOp unitOp
      rw [show i - ((0 : Nat) : Int) = i by omega, show i + ((0 : Nat) : Int) = i by omega]
    rw [e, powerAdd L, pairAdd L, moments, L.add0]
  have base1 : good 1 := fun k => moments (k+1)
  have all : ∀ j, good j ∧ good (j+1) := by
    intro j
    induction j with
    | zero => exact ⟨base0, base1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      intro k
      have e := ih.2 (k+1)
      rw [power, ← recurrence L, powerAdd L, pairAdd L, ih.1 k, L.add0] at e
      exact e
  exact fun j => (all j).1 0
def offset (X : Int → Int → V) (j : Nat) (i : Int) : V := X i (i+(j : Int))
private theorem offsetSum (L : ScalarLaws V) (b : Nat) (X : Int → Int → V)
    (symm : ∀ i j, X i j = X j i)
    (period : ∀ i j, X (i+(b : Int)) (j+(b : Int)) = X i j)
    (j : Nat) (moment : pairing b X (shift j) = 0) :
    finiteSegment b (offset X j) = 0 := by
  have per : ∀ i, offset X j (i+(b : Int)) = offset X j i := by
    intro i
    unfold offset
    rw [show i + (b : Int) + (j : Int) = (i+(j : Int)) + (b : Int) by omega, period]
  have eq : (fun i => shift j (X i) i) =
      (fun i => offset X j (i-(j : Int)) + offset X j i) := by
    funext i
    unfold offset shift
    rw [show i-(j : Int)+(j : Int) = i by omega, symm i (i-(j : Int))]
  unfold pairing at moment
  rw [eq, segmentAdd L b (fun i => offset X j (i-(j : Int))) (offset X j),
    rotate L b j (offset X j) per] at moment
  exact twiceZero L moment
omit [Zero V] in
private theorem diagonalRelation (X : Int → Int → V)
    (commute : ∀ i j, X (i-1) j + X (i+1) j = X i (j-1) + X i (j+1))
    (j i : Nat) :
    offset X (j+2) i + offset X j ((i+2 : Nat) : Int) =
      offset X j ((i+1 : Nat) : Int) + offset X (j+2) ((i+1 : Nat) : Int) := by
  have e := commute ((i+1 : Nat) : Int) ((i : Int)+((j+2 : Nat) : Int))
  unfold offset
  rw [show ((i+1 : Nat) : Int)-1 = (i : Int) by omega,
    show ((i+1 : Nat) : Int)+1 = ((i+2 : Nat) : Int) by omega,
    show (i : Int)+((j+2 : Nat) : Int)-1 = ((i+1 : Nat) : Int)+(j : Int) by omega,
    show (i : Int)+((j+2 : Nat) : Int)+1 =
      ((i+1 : Nat) : Int)+((j+2 : Nat) : Int) by omega] at e
  rw [show ((i+2 : Nat) : Int)+(j : Int) = (i : Int)+((j+2 : Nat) : Int) by omega]
  exact e
theorem cycleKernel (L : ScalarLaws V) (b : Nat) (hb : 1 ≤ b) (X : Int → Int → V)
    (symm : ∀ i j, X i j = X j i)
    (period : ∀ i j, X (i+(b : Int)) (j+(b : Int)) = X i j)
    (diag : ∀ i, X i i = 0) (edges : ∀ i, X i (i+1) = 0)
    (commute : ∀ i j, X (i-1) j + X (i+1) j = X i (j-1) + X i (j+1))
    (moments : ∀ k, pairing b X (power k unitOp) = 0) :
    ∀ i j : Fin b, X (i.val : Int) (j.val : Int) = 0 := by
  have sums : ∀ j, finiteSegment b (offset X j) = 0 :=
    fun j => offsetSum L b X symm period j (shiftMoments L b X moments j)
  let zeroD := fun j : Nat => ∀ i : Nat, offset X j (i : Int) = 0
  have all : ∀ j, zeroD j ∧ zeroD (j+1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, fun i => edges i⟩
      intro i
      unfold offset
      rw [show (i : Int) + ((0 : Nat) : Int) = (i : Int) by omega]
      exact diag _
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have const : ∀ i : Nat, offset X (j+2) (i : Int) = offset X (j+2) 0 := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih' =>
          have e := diagonalRelation X commute j i
          rw [ih.1 (i+2), ih.1 (i+1), L.add0, zeroAdd L] at e
          exact e.symm.trans ih'
      have sum := sums (j+2)
      rw [segmentCongr b (offset X (j+2)) (fun _ => offset X (j+2) 0)
        (fun i _ => const i)] at sum
      exact fun i => (const i).trans (L.torsion b _ hb sum)
  have upper : ∀ i j : Nat, i ≤ j → X (i : Int) (j : Int) = 0 := by
    intro i j hij
    have e := (all (j-i)).1 i
    unfold offset at e
    rw [show (i : Int) + ((j-i : Nat) : Int) = (j : Int) by omega] at e
    exact e
  intro i j
  rcases Nat.le_total i.val j.val with le | le
  · exact upper _ _ le
  · rw [symm]
    exact upper _ _ le
theorem evenRelation [Neg V] (neg : ∀ a : V, a + -a = 0)
    (h : Nat) (x : Int → V) (sign : ∀ i, x (i + ((2*h : Nat) : Int)) = -x i) :
    ∀ i, shift h x i = 0 := by
  intro i
  unfold shift
  rw [show i+(h : Int) = i-(h : Int)+((2*h : Nat) : Int) by omega, sign, neg]
theorem oddRelation [Neg V] (L : ScalarLaws V) (neg : ∀ a : V, a + -a = 0)
    (h : Nat) (x : Int → V) (sign : ∀ i, x (i + ((2*h+1 : Nat) : Int)) = -x i) :
    ∀ i, shift (h+1) x i + shift h x i = 0 := by
  intro i
  unfold shift
  rw [L.comm (x (i-(h : Int))) (x (i+(h : Int))), interchange L,
      L.comm (x (i+((h+1 : Nat) : Int))) (x (i-(h : Int))),
      show i+(h : Int) = i-((h+1 : Nat) : Int)+((2*h+1 : Nat) : Int) by omega,
      show i+((h+1 : Nat) : Int) = i-(h : Int)+((2*h+1 : Nat) : Int) by omega,
      sign, sign, neg, neg, L.add0]
theorem clawKernel (L : ScalarLaws V) (a b c : V)
    (ab : a+b = 0) (ac : a+c = 0) (bc : b+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : a = b := L.cancel a b c (ac.trans bc.symm)
  subst b
  have ha := twiceZero L ab
  subst a
  rw [zeroAdd L] at ac
  exact ⟨rfl, rfl, ac⟩
omit [Add V] in
theorem diagonalKernel {n : Nat} (mul : V → V → V)
    (cancel : ∀ a b t, mul a t = mul b t → a = b ∨ t = 0)
    (d : Fin n → V) (hd : Function.Injective d) (X : Fin n → Fin n → V)
    (diag : ∀ i, X i i = 0)
    (commute : ∀ i j, mul (d i) (X i j) = mul (d j) (X i j)) :
    ∀ i j, X i j = 0 := by
  intro i j
  rcases cancel _ _ _ (commute i j) with e | z
  · rw [hd e, diag]
  · exact z
end SignedCycle
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
def Adj {b : Nat} (i j : Fin b) : Prop :=
  i.val+1 = j.val ∨ j.val+1 = i.val ∨ (i.val+1 = b ∧ j.val = 0) ∨ (j.val+1 = b ∧ i.val = 0)
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
private theorem total_last {I : Type} (l : List I) (i : I) (f : I → K) :
    total (l ++ [i]) f = total l f + f i := by
  induction l with
  | nil => simp only [List.nil_append,total,alz,arz]
  | cons x l ih => rw [List.cons_append,total,ih,total,aas]
theorem segment_fin (b : Nat) (f : Int → K) :
    finiteSegment b f = total (List.finRange b) (fun i => f (i.val : Int)) := by
  induction b with
  | zero => rfl
  | succ m ih =>
    rw [finiteSegment, ih, List.finRange_succ_last, total_last,total_map]
    rfl
theorem scalar_laws (bg : Background K) : ScalarLaws K := by
  refine ⟨acm,aas,arz,?_,?_⟩
  · intro x y z e
    exact add_cancel z x y ((acm _ _).trans (e.trans (acm _ _)))
  intro n x hn h
  apply Classical.byContradiction
  intro hx
  let l := List.finRange n
  have pos := positive_of_cover l (bg.spectral l (List.nodup_finRange n) (fun i => List.mem_finRange i))
  apply pos (fun _ => x) ⟨⟨0,by omega⟩,hx⟩
  rw [segment_fin] at h
  change total l (fun _ => x) = 0 at h
  rw [total_mul l x (fun _ => x),h,mrz]
private def size (b : Nat) (i : Int) := if i < 0 then (-i).toNat + b else i.toNat
theorem period_ind (hb : 3 ≤ b) (P : Int → Prop)
    (base : ∀ i : Fin b, P (i.val : Int))
    (step : ∀ i, P (i+b) ↔ P i) (i : Int) : P i := by
  by_cases neg : i < 0
  · exact (step i).mp (period_ind hb P base step (i+b))
  by_cases small : i < b
  · have e := base ⟨i.toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg (show 0 ≤ i by omega)] using e
  · have e := (step (i-b)).mpr (period_ind hb P base step (i-b))
    rw [show i-(b : Int)+b = i by omega] at e
    exact e
termination_by size b i
decreasing_by all_goals unfold size; split <;> omega
def extV (hb : 3 ≤ b) (x : Fin b → K) (i : Int) : K :=
  if h : i < 0 then -(extV hb x (i+b))
  else if e : i < b then x ⟨i.toNat, by omega⟩
  else -(extV hb x (i-b))
termination_by size b i
decreasing_by all_goals unfold size; split <;> omega
omit [Zero K] [One K] [Add K] [Mul K] [Scalar K] in
theorem ext_fin (hb : 3 ≤ b) (x : Fin b → K) (i : Fin b) :
    extV hb x (i.val : Int) = x i := by
  rw [extV,dif_neg (show ¬ (i.val : Int) < 0 by omega),dif_pos (show (i.val : Int) < b by omega)]
  rfl
theorem ext_period (hb : 3 ≤ b) (x : Fin b → K) (i : Int) :
    extV hb x (i+b) = -(extV hb x i) := by
  by_cases neg : i < 0
  · rw [extV.eq_def hb x i,dif_pos neg,nn]
  · rw [extV.eq_def hb x (i+b),dif_neg (show ¬i+(b:Int) < 0 by omega),
        dif_neg (show ¬i+(b:Int) < b by omega),show i+(b:Int)-b = i by omega]
theorem anti_eq (hb : 3 ≤ b) {x y : Int → K}
    (px : ∀ i, x (i+b) = -(x i)) (py : ∀ i, y (i+b) = -(y i))
    (base : ∀ i : Fin b, x i.val = y i.val) (i : Int) : x i = y i := by
  apply period_ind hb (fun i => x i = y i) base _ i
  intro j
  rw [px,py]
  exact ⟨fun h => by simpa only [nn] using congrArg Neg.neg h, congrArg Neg.neg⟩
theorem ext_neg (hb : 3 ≤ b) (x : Fin b → K) (i : Int) :
    extV hb (fun j => -x j) i = -extV hb x i := by
  apply anti_eq hb (ext_period hb _) (y := fun j => -extV hb x j) _ _ i
  · intro j
    rw [ext_period]
  · intro j
    rw [ext_fin,ext_fin]
def extM (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) : K :=
  extV hb (fun k => extV hb (Y k) j) i
omit [Zero K] [One K] [Add K] [Mul K] [Scalar K] in
theorem extM_fin (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i : Fin b) :
    extM hb Y (i.val : Int) = extV hb (Y i) := by
  funext j
  rw [extM,ext_fin]
theorem per_left (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    extM hb Y (i+b) j = -extM hb Y i j :=
  ext_period hb _ i
theorem per_right (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    extM hb Y i (j+b) = -extM hb Y i j := by
  unfold extM
  simp only [ext_period,ext_neg]
theorem per_both (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    extM hb Y (i+b) (j+b) = extM hb Y i j := by
  rw [per_left,per_right,nn]
theorem sym_ext (hb : 3 ≤ b) (Y : Mat (Fin b) K) (sy : GraphSym Y) (i j : Int) :
    extM hb Y i j = extM hb Y j i := by
  apply anti_eq hb (fun t => per_left hb Y t j) (fun t => per_right hb Y j t) _ i
  intro s
  apply anti_eq hb (fun t => per_right hb Y s.val t) (fun t => per_left hb Y t s.val) _ j
  intro t
  simp only [extM,ext_fin]
  exact sy s t
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
def edge (i j : Fin b) : K :=
  if i.val+1 = j.val then 1 else if i.val+1=b ∧ j.val=0 then -1 else 0
def cycleA (b : Nat) : Mat (Fin b) K :=
  fun i j => edge j i + edge i j
def act (x : Fin b → K) (i : Fin b) : K :=
  mv (List.finRange b) (cycleA b) i x
theorem pattern (hb : 3 ≤ b) : exactGraph Adj (cycleA b : Mat (Fin b) K) := by
  have n : -(1 : K) ≠ 0 := fun h => o_ne (K := K) (by
    have e := congrArg Neg.neg h
    rwa [nn,nz] at e)
  constructor
  · exact fun i j => acm _ _
  intro i j _
  unfold cycleA edge Adj
  by_cases p : i.val+1=j.val
  · rw [if_pos p,if_neg (show j.val+1≠i.val by omega),
        if_neg (show ¬(j.val+1=b ∧ i.val=0) by omega),alz]
    exact ⟨fun _ => .inl p, fun _ => o_ne⟩
  rw [if_neg p]
  by_cases q : j.val+1=i.val
  · rw [if_pos q, if_neg (show ¬(i.val+1=b ∧ j.val=0) by omega),arz]
    exact ⟨fun _ => .inr (.inl q), fun _ => o_ne⟩
  rw [if_neg q]
  by_cases r : i.val+1=b ∧ j.val=0
  · rw [if_pos r,if_neg (show ¬(j.val+1=b ∧ i.val=0) by omega),alz]
    exact ⟨fun _ => .inr (.inr (.inl r)), fun _ => n⟩
  rw [if_neg r,arz]
  by_cases s : j.val+1=b ∧ i.val=0
  · rw [if_pos s]
    exact ⟨fun _ => .inr (.inr (.inr s)), fun _ => n⟩
  rw [if_neg s]
  exact ⟨fun h => False.elim (h rfl),fun h => False.elim (by omega)⟩
private theorem plus_row (hb : 3 ≤ b) (x : Fin b → K) (i : Fin b) :
    total (List.finRange b) (fun j => edge i j * x j) = extV hb x (i.val+1) := by
  by_cases s : i.val+1 < b
  · let z : Fin b := ⟨i.val+1,s⟩
    rw [total_single _ (List.nodup_finRange b) _ z (List.mem_finRange _)]
    · rw [edge, if_pos (show i.val+1=z.val from rfl),mlo]
      exact (ext_fin hb x z).symm
    intro j _ ne
    have h : i.val+1≠j.val := fun e => ne (Fin.ext e.symm)
    rw [edge,if_neg h,if_neg (show ¬(i.val+1=b ∧ j.val=0) by omega),mlz]
  let z : Fin b := ⟨0,by omega⟩
  have hz : z.val = 0 := rfl
  rw [total_single _ (List.nodup_finRange b) _ z (List.mem_finRange _)]
  · rw [edge, if_neg (show i.val+1≠z.val by omega),
        if_pos (show i.val+1=b ∧ z.val=0 by omega),mnl,mlo,
        show (i.val : Int)+1=(z.val : Int)+b by omega,ext_period,ext_fin]
  intro j _ ne
  have h : j.val≠z.val := fun e => ne (Fin.ext e)
  rw [edge,if_neg (show i.val+1≠j.val by omega),if_neg (show ¬(i.val+1=b ∧ j.val=0) by omega),mlz]
private theorem minus_row (hb : 3 ≤ b) (x : Fin b → K) (i : Fin b) :
    total (List.finRange b) (fun j => edge j i * x j) = extV hb x (i.val-1) := by
  by_cases s : i.val=0
  · let z : Fin b := ⟨b-1,by omega⟩
    have hz : z.val+1 = b := by dsimp [z]; omega
    rw [total_single _ (List.nodup_finRange b) _ z (List.mem_finRange _)]
    · rw [edge, if_neg (show z.val+1≠i.val by omega),if_pos (And.intro hz s),mnl,mlo]
      rw [← ext_fin hb x z,show (z.val : Int)=i.val-1+(b:Int) by omega,ext_period,nn]
    intro j _ ne
    have h : j.val≠z.val := fun e => ne (Fin.ext e)
    rw [edge,if_neg (show j.val+1≠i.val by omega),if_neg (show ¬(j.val+1=b ∧ i.val=0) by omega),mlz]
  let z : Fin b := ⟨i.val-1,by omega⟩
  have hz : z.val+1=i.val := by dsimp [z]; omega
  rw [total_single _ (List.nodup_finRange b) _ z (List.mem_finRange _)]
  · rw [edge,if_pos hz,mlo,show (i.val : Int)-1=(z.val : Int) by omega,ext_fin]
  intro j _ ne
  have h : j.val≠z.val := fun e => ne (Fin.ext e)
  rw [edge,if_neg (show j.val+1≠i.val by omega),if_neg (show ¬(j.val+1=b ∧ i.val=0) by omega),mlz]
theorem act_ext (hb : 3 ≤ b) (x : Fin b → K) (i : Int) :
    extV hb (act x) i = extV hb x (i-1) + extV hb x (i+1) := by
  apply anti_eq hb (ext_period hb (act x))
    (y := fun j => extV hb x (j-1) + extV hb x (j+1)) _ _ i
  · intro j
    rw [show j+(b:Int)-1=j-1+b by omega,show j+(b:Int)+1=j+1+b by omega,
        ext_period,ext_period,nadd]
  intro j
  rw [ext_fin,act,mv]
  simp only [cycleA,mac,total_add,plus_row hb x j,minus_row hb x j]
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
theorem diag_ext (hb : 3 ≤ b) (Y : Mat (Fin b) K) (d : ∀ i, Y i i = 0) (i : Int) :
    extM hb Y i i = 0 := by
  apply period_ind hb (fun t => extM hb Y t t = 0) _ _ i
  · intro t
    rw [extM_fin,ext_fin,d]
  · intro t
    rw [per_both]
theorem edge_ext (hb : 3 ≤ b) (Y : Mat (Fin b) K)
    (e : ∀ i j, (cycleA b : Mat (Fin b) K) i j ≠ 0 → Y i j = 0) (i : Int) :
    extM hb Y i (i+1) = 0 := by
  apply period_ind hb (fun t => extM hb Y t (t+1) = 0) _ _ i
  · intro t
    rw [extM_fin]
    by_cases h : t.val+1 < b
    · let z : Fin b := ⟨t.val+1,h⟩
      have hz : t.val+1 = z.val := rfl
      rw [show (t.val : Int)+1 = z.val by omega,ext_fin]
      exact e t z (((pattern hb).2 t z (by omega)).mpr (.inl hz))
    let z : Fin b := ⟨0,by omega⟩
    have hz : z.val = 0 := rfl
    have w := e t z (((pattern hb).2 t z (by omega)).mpr
      (.inr (.inr (.inl ⟨by omega,hz⟩))))
    rw [show (t.val : Int)+1 = z.val+(b:Int) by omega,ext_period,ext_fin,w,nz]
  · intro t
    rw [show t+(b:Int)+1=t+1+b by omega,per_both]
private def wave (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :=
  extM hb Y i (j-1) + extM hb Y i (j+1)
private theorem wave_left (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    wave hb Y (i+b) j = -wave hb Y i j := by
  unfold wave
  rw [per_left,per_left,nadd]
private theorem wave_right (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Int) :
    wave hb Y i (j+b) = -wave hb Y i j := by
  unfold wave
  rw [show j+(b:Int)-1=j-1+b by omega,show j+(b:Int)+1=j+1+b by omega,
      per_right,per_right,nadd]
private theorem wave_fin (hb : 3 ≤ b) (Y : Mat (Fin b) K) (i j : Fin b) :
    wave hb Y i.val j.val = act (Y i) j := by
  unfold wave
  rw [extM_fin,← act_ext,ext_fin]
private theorem act_comm (hb : 3 ≤ b) (Y : Mat (Fin b) K) (sy : GraphSym Y)
    (cm : mm (List.finRange b) (cycleA b) Y = mm (List.finRange b) Y (cycleA b))
    (i j : Fin b) : act (Y j) i = act (Y i) j := by
  calc
    _ = mm (List.finRange b) (cycleA b) Y i j := by
      apply total_eq
      intro t _
      rw [sy j t]
    _ = mm (List.finRange b) Y (cycleA b) i j := by rw [cm]
    _ = act (Y i) j := by
      apply total_eq
      intro t _
      rw [mcm, (pattern (K := K) hb).1 t j]
theorem commute_ext (hb : 3 ≤ b) (Y : Mat (Fin b) K) (sy : GraphSym Y)
    (cm : mm (List.finRange b) (cycleA b) Y = mm (List.finRange b) Y (cycleA b))
    (i j : Int) :
    extM hb Y (i-1) j + extM hb Y (i+1) j = extM hb Y i (j-1) + extM hb Y i (j+1) := by
  rw [sym_ext hb Y sy (i-1) j,sym_ext hb Y sy (i+1) j]
  change wave hb Y j i = wave hb Y i j
  apply anti_eq hb (x := fun t => wave hb Y j t) (y := fun t => wave hb Y t j)
    (wave_right hb Y j) (fun t => wave_left hb Y t j) _ i
  intro s
  apply anti_eq hb (x := fun t => wave hb Y t s.val) (y := fun t => wave hb Y s.val t)
    (fun t => wave_left hb Y t s.val) (wave_right hb Y s.val) _ j
  intro t
  rw [wave_fin,wave_fin]
  exact act_comm hb Y sy cm s t
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
omit [Zero K] [One K] [Neg K] [Mul K] [Scalar K] in
private theorem power_step (k : Nat) (p : Op K) :
    power (k+1) p = step (power k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (step p)
theorem power_ext (hb : 3 ≤ b) (A : Mat (Fin b) K)
    (ha : ∀ (x : Fin b → K) (i : Int),
      extV hb (fun j => mv (List.finRange b) A j x) i =
        extV hb x (i-1) + extV hb x (i+1))
    (x : Fin b → K) (k : Nat) :
    power k unitOp (extV hb x) =
      extV hb (fun i => mv (List.finRange b) (mpow (List.finRange b) A k) i x) := by
  let l := List.finRange b
  induction k with
  | zero =>
    change extV hb x = extV hb _
    apply congrArg (extV hb)
    funext i
    symm
    unfold mv
    rw [total_single _ (List.nodup_finRange b) _ i (List.mem_finRange i)]
    · simp [mpow,mlo]
    · intro j _ ne
      simp only [mpow, if_neg (Ne.symm ne), mlz]
  | succ k ih =>
    let C : Mat (Fin b) K := fun i _ => x i
    let y := fun i => mv l (mpow l A k) i x
    have ea : (fun i => mv l (mpow l A (k+1)) i x) = (fun i => mv l A i y) := by
      funext i
      change mm l (mm l A (mpow l A k)) C i i = mm l A (mm l (mpow l A k) C) i i
      rw [mm_assoc]
    rw [power_step, ea]
    funext i
    unfold step
    rw [ih]
    exact (ha y i).symm
theorem pairing_trace (hb : 3 ≤ b) (A : Mat (Fin b) K)
    (ha : ∀ (x : Fin b → K) (i : Int),
      extV hb (fun j => mv (List.finRange b) A j x) i =
        extV hb x (i-1) + extV hb x (i+1))
    (Y : Mat (Fin b) K) (sy : GraphSym Y)
    (k : Nat) : pairing b (extM hb Y) (power k unitOp) =
      trm (List.finRange b) Y (mpow (List.finRange b) A k) := by
  rw [trm_swap, pairing, segment_fin]
  apply total_eq
  intro i _
  rw [extM_fin, power_ext hb A ha, ext_fin]
  apply total_eq
  intro j _
  rw [sy i j]
theorem moments (hb : 3 ≤ b) (Y : Mat (Fin b) K) (sy : GraphSym Y)
    (tr : ∀ k, trm (List.finRange b) Y (mpow (List.finRange b) (cycleA b) k) = 0)
    (k : Nat) : pairing b (extM hb Y) (power k unitOp) = 0 :=
  (pairing_trace hb (cycleA b) (act_ext hb) Y sy k).trans (tr k)
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
def cheb (r : K) : Nat → K
  | 0 => 1+1
  | 1 => r
  | n+2 => r * cheb r (n+1) + -cheb r n
def Leading : Nat → (K → K) → K → Prop
  | 0, f, a => ∀ x, f x = a
  | n+1, f, a => ∀ x, ∃ g : K → K, Leading n g a ∧
      ∀ y, f y + -f x = g y * (y + -x)
theorem const_leading (n : Nat) (a : K) : Leading (n+1) (fun _ => a) 0 := by
  induction n generalizing a with
  | zero =>
    rw [Leading]
    exact fun _ => ⟨fun _ => 0, fun _ => rfl, fun _ => (ari a).trans (mlz _).symm⟩
  | succ n ih =>
    rw [Leading]
    exact fun _ => ⟨fun _ => 0, ih 0, fun _ => (ari a).trans (mlz _).symm⟩
theorem Leading.raise {n : Nat} {f : K → K} {a : K} (h : Leading n f a) :
    Leading (n+1) f 0 := by
  induction n generalizing f with
  | zero =>
    rw [Leading] at h
    rw [Leading]
    intro x
    refine ⟨fun _ => 0,fun _ => rfl,?_⟩
    intro y
    rw [h, h, ari, mlz]
  | succ n ih =>
    rw [Leading] at h
    rw [Leading]
    intro x
    obtain ⟨g,hg,eq⟩ := h x
    exact ⟨g,ih hg,eq⟩
theorem Leading.neg {n : Nat} {f : K → K} {a : K} (h : Leading n f a) :
    Leading n (fun x => -f x) (-a) := by
  induction n generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    exact fun x => congrArg Neg.neg (h x)
  | succ n ih =>
    rw [Leading] at h ⊢
    intro x
    obtain ⟨g,hg,eq⟩ := h x
    refine ⟨_,ih hg,?_⟩
    intro y
    rw [← nadd, eq, mnl]
theorem Leading.add {n : Nat} {f g : K → K} {a b : K}
    (h : Leading n f a) (p : Leading n g b) :
    Leading n (fun x => f x + g x) (a+b) := by
  induction n generalizing f g with
  | zero =>
    rw [Leading] at h p ⊢
    intro x
    rw [h,p]
  | succ n ih =>
    rw [Leading] at h p ⊢
    intro x
    obtain ⟨F,hF,eF⟩ := h x
    obtain ⟨G,hG,eG⟩ := p x
    refine ⟨_,ih hF hG,?_⟩
    intro y
    rw [nadd, exchange, eF, eG, mac]
theorem Leading.mulX {n : Nat} {f : K → K} {a : K} (h : Leading n f a) :
    Leading (n+1) (fun x => x*f x) a := by
  induction n generalizing f with
  | zero =>
    rw [Leading] at h
    rw [Leading]
    intro x
    refine ⟨fun _ => a,fun _ => rfl,?_⟩
    intro y
    rw [h, h, mcm a, mac, mnl]
  | succ n ih =>
    rw [Leading] at h
    rw [Leading]
    intro x
    obtain ⟨g,hg,eq⟩ := h x
    have shape := (ih hg).add (const_leading n (f x))
    rw [arz] at shape
    refine ⟨_,shape,?_⟩
    intro y
    calc
      y * f y + -(x*f x) = (y*f y + -(y*f x)) + (y*f x + -(x*f x)) := by
        rw [aas, ← aas (-(y*f x)), ali, alz]
      _ = y * (g y * (y + -x)) + f x * (y + -x) := by
        rw [← eq, mad, mnr, mcm (f x), mac, mnl]
      _ = (y*g y + f x) * (y + -x) := by rw [mac,mas]
theorem cheb_leading (n : Nat) :
    Leading (n+1) (fun r : K => cheb r n) 0 ∧
    Leading (n+1) (fun r : K => cheb r (n+1)) 1 := by
  induction n with
  | zero =>
    refine ⟨const_leading 0 (1+1),?_⟩
    rw [Leading]
    intro x
    refine ⟨fun _ => 1,fun _ => rfl,?_⟩
    intro y
    rw [mlo,cheb,cheb]
  | succ n ih =>
    refine ⟨ih.2.raise,?_⟩
    have h := ih.2.mulX.add ih.1.raise.neg
    rw [nz,arz] at h
    exact h
theorem Leading.root_bound {n : Nat} {f : K → K} (h : Leading n f 1)
    (d : Nat) (ev : Nat → K)
    (sep : ∀ i, i < d → ∀ j, j < d → i ≠ j → ev i ≠ ev j)
    (roots : ∀ i, i < d → f (ev i) = 0) : d ≤ n := by
  induction n generalizing f d with
  | zero =>
    by_cases hd : d = 0
    · omega
    rw [Leading] at h
    exact False.elim (o_ne ((h _).symm.trans (roots 0 (by omega))))
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Leading] at h
      obtain ⟨g,hg,e⟩ := h (ev d)
      apply Nat.succ_le_succ
      apply ih hg d (fun i hi j hj => sep i (by omega) j (by omega))
      intro i hi
      have ne : ev i + -ev d ≠ 0 := by
        intro sum
        have same := zero_of_sum _ _ sum
        have := congrArg Neg.neg same
        rw [nn,nn] at this
        exact sep i (by omega) d (by omega) (by omega) this.symm
      have he := e (ev i)
      rw [roots i (by omega),roots d (by omega),nz,arz] at he
      exact Augment.mul_cancel _ _ _ ne (he.symm.trans (mlz _).symm)
theorem polyCount {I : Type} (l : List I) (A : Mat I K) (b : Nat) (hb : 3 ≤ b)
    (he : ∀ r, Root l A r → ∀ h : Nat, b = 2*h → cheb r h = 0)
    (ho : ∀ r, Root l A r → ∀ h : Nat, b = 2*h+1 → cheb r (h+1) + cheb r h = 0) :
    rootNumber l A ≤ (b+1)/2 := by
  classical
  by_cases p : ∃ d, Counts l A d
  · obtain ⟨d,hd⟩ := p
    rw [rootNumber_eq _ _ _ hd]
    obtain ⟨ev,sep,eq⟩ := hd
    have root (i : Nat) (hi : i < d) : Root l A (ev i) := (eq _).mpr ⟨i,hi,rfl⟩
    let t := b/2
    by_cases even : b = 2*t
    · have e := (cheb_leading (K:=K) (t-1)).2
      rw [show (b+1)/2 = t-1+1 by omega]
      exact e.root_bound d ev sep (fun i hi => he _ (root i hi) _ (by omega))
    · obtain ⟨p,q⟩ := cheb_leading (K:=K) t
      have e := q.add p
      rw [arz] at e
      rw [show (b+1)/2 = t+1 by omega]
      exact e.root_bound d ev sep (fun i hi => ho _ (root i hi) _ (by omega))
  · unfold rootNumber
    rw [dif_neg p]
    exact Nat.zero_le _
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem shift_cheb (laws : ScalarLaws K) (x : Int → K) (r : K)
    (e : ∀ i, x (i-1) + x (i+1) = r * x i) (j : Nat) (i : Int) :
    shift j x i = cheb r j * x i := by
  let P := fun n : Nat => ∀ t, shift n x t = cheb r n * x t
  have pair : ∀ n, P n ∧ P (n+1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro t
        unfold shift
        rw [cheb, mac, mlo, show t - ((0 : Nat) : Int) = t by omega,
          show t + ((0 : Nat) : Int) = t by omega]
      · intro t
        exact e t
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      intro t
      have a := congrFun (congrFun (recurrence laws n) x) t
      change shift (n+2) x t + shift n x t =
        shift (n+1) x (t-1) + shift (n+1) x (t+1) at a
      rw [ih.1 t, ih.2 (t-1), ih.2 (t+1), ← mad, e t, ← mas, mcm (cheb r (n+1)) r] at a
      change shift (n+2) x t = cheb r (n+2) * x t
      rw [cheb, mac, mnl, ← a, aas, ari, arz]
  exact (pair j).1 i
theorem even_cheb (laws : ScalarLaws K) (x : Int → K) (r : K) (nx : ∃ i, x i ≠ 0)
    (e : ∀ i, x (i-1) + x (i+1) = r * x i) (h : Nat)
    (p : ∀ i : Int, x (i+↑(2*h : Nat)) = -x i) : cheb r h = 0 := by
  obtain ⟨i,hi⟩ := nx
  apply Augment.mul_cancel _ _ _ hi
  rw [mlz, ← shift_cheb laws x r e]
  exact evenRelation ari h x p i
theorem odd_cheb (laws : ScalarLaws K) (x : Int → K) (r : K) (nx : ∃ i, x i ≠ 0)
    (e : ∀ i, x (i-1) + x (i+1) = r * x i) (h : Nat)
    (p : ∀ i : Int, x (i+↑(2*h+1 : Nat)) = -x i) :
    cheb r (h+1) + cheb r h = 0 := by
  obtain ⟨i,hi⟩ := nx
  apply Augment.mul_cancel _ _ _ hi
  rw [mlz, mac, ← shift_cheb laws x r e, ← shift_cheb laws x r e]
  exact oddRelation laws ari h x p i
end NG.CycleReal
end
section
namespace NG.CycleReal
open Augment Augment.Scalar NG.Release SignedCycle
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
variable {b : Nat}
theorem valid (bg : Background K) (hb : 3 ≤ b) :
    ValidAll (List.finRange b) Adj (cycleA b : Mat (Fin b) K) := by
  refine ⟨pattern hb, ?_⟩
  intro Y sy d e cm tr
  funext i j
  have z := cycleKernel (scalar_laws bg) b (by omega) (extM hb Y)
    (sym_ext hb Y sy) (per_both hb Y) (diag_ext hb Y d) (edge_ext hb Y e)
    (commute_ext hb Y sy cm) (moments hb Y sy tr) i j
  rwa [extM_fin,ext_fin] at z
theorem eigen_ext (hb : 3 ≤ b) (x : Fin b → K) (r : K)
    (e : Eigen (List.finRange b) (cycleA b) r x) (i : Int) :
    extV hb x (i-1) + extV hb x (i+1) = r * extV hb x i := by
  rw [← act_ext]
  apply anti_eq hb (ext_period hb (act x)) (y := fun j => r * extV hb x j) _ _ i
  · intro j
    rw [ext_period,mnr]
  intro j
  rw [ext_fin,ext_fin]
  exact e j
theorem few (bg : Background K) (hb : 3 ≤ b) :
    rootNumber (List.finRange b) (cycleA b : Mat (Fin b) K) ≤ (b+1)/2 := by
  apply polyCount _ _ b hb
  · rintro r ⟨x,e,i,n⟩ h bh
    have nx : ∃ t, extV hb x t ≠ 0 := ⟨i.val,by rwa [ext_fin]⟩
    apply even_cheb (scalar_laws bg) _ _ nx (eigen_ext hb x r e)
    rw [← bh]
    exact ext_period hb x
  rintro r ⟨x,e,i,n⟩ h bh
  have nx : ∃ t, extV hb x t ≠ 0 := ⟨i.val,by rwa [ext_fin]⟩
  apply odd_cheb (scalar_laws bg) _ _ nx (eigen_ext hb x r e)
  rw [← bh]
  exact ext_period hb x
theorem realize (bg : Background K) (b : Nat) (hb : 3 ≤ b) :
    ∃ A : Mat (Fin b) K, ValidAll (List.finRange b) Adj A ∧
      rootNumber (List.finRange b) A ≤ (b+1)/2 :=
  ⟨cycleA b,valid bg hb,few bg hb⟩
end NG.CycleReal
end
section
namespace Combined.One
open Augment NG.Release LongPathDegree
open SixBase (Complement)
variable {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K] [Scalar K]
theorem cycleInput (bg : Background K) : CycleInput K := by
  intro n _ G sy lo b f hc
  obtain ⟨A,va,h⟩ := NG.CycleReal.realize bg b hc.1
  have sub (i j) (hij : NG.CycleReal.Adj i j) : G (f i) (f j) := by
    rcases hij with e|e|⟨a,d⟩|⟨a,d⟩
    · exact hc.2.1.2 _ _ e.symm
    · exact sy _ _ (hc.2.1.2 _ _ e.symm)
    · exact hc.2.2 _ _ a d
    · exact sy _ _ (hc.2.2 _ _ a d)
  have v := embedded_all bg (Nat.le_trans (by decide : 1 ≤ 3) hc.1) sy lo f hc.2.1.1 A va sub
  change b/2 ≤ allSaving K G
  omega
theorem general (bg : Background K) {n : Nat} (hn : 6 ≤ n) (G : GraphRel n)
    (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 :=
  q_sum_of_cycle bg (cycleInput bg) hn G sy lo
theorem from_scalars {R : Type} [Zero R] [Add R] [LE R]
    (spec : ∀ {J : Type} [DecidableEq J] (l : List J), l.Nodup → (∀ j, j ∈ l) →
      ∀ A : Mat J K, Augment.GraphSym A → SpectralCover l A)
    (setup : ∀ I : Type, (∃ l : List I, ∀ i, i ∈ l) → Nonempty (NG.Finite.Euclidean K R I))
    {n : Nat} (hn : 6 ≤ n) (G : GraphRel n) (sy : LongPathDegree.GraphSym G) (lo : NoLoops G) :
    q K G + q K (Complement G) ≤ n + 2 :=
  general ⟨spec,fun l nd full => NG.Finite.coordinate setup l nd full⟩ hn G sy lo
end Combined.One
end
end
end
section
open Matrix
namespace NG.Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem cover (A : Matrix ι ι ℝ) (h : A.IsSymm) (z : ι → ℝ)
    (nz : ∃ i, z i ≠ 0) :
    ∃ (r : ℝ) (x : ι → ℝ), A *ᵥ x = r • x ∧ x ⬝ᵥ z ≠ 0 := by
  have H : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr h
  let U : Matrix ι ι ℝ := H.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    have hu : U * star U = 1 := H.eigenvectorUnitary.property.2
    change U * Uᴴ = 1 at hu
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hu
  by_contra no
  have zero : Uᵀ *ᵥ z = 0 := by
    funext j
    change Uᵀ j ⬝ᵥ z = 0
    rw [show Uᵀ j = ⇑(H.eigenvectorBasis j) from H.eigenvectorUnitary_transpose_apply j]
    by_contra hn
    exact no ⟨_,_,H.mulVec_eigenvectorBasis j,hn⟩
  obtain ⟨i,hi⟩ := nz
  have eq := congrArg (fun x => U *ᵥ x) zero
  change U *ᵥ (Uᵀ *ᵥ z) = U *ᵥ 0 at eq
  rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at eq
  exact hi (congrFun eq i)
theorem root_iff (A : Matrix ι ι ℝ) (r : ℝ) :
    r ∈ A.charpoly.roots.toFinset ↔
    ∃ x : ι → ℝ, x ≠ 0 ∧ A *ᵥ x = r • x := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero,
      Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  apply exists_congr
  intro x
  have sc : Matrix.scalar ι r *ᵥ x = r • x := by
    funext i
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.sub_mulVec, sub_eq_zero, sc]
  exact and_congr Iff.rfl eq_comm
end NG.Real
end
section
section
open Matrix Augment NG.Release
namespace NG.Bridge
noncomputable section
instance scalarReal : Augment.Scalar ℝ where
  o_ne := one_ne_zero
  acm := add_comm
  aas := add_assoc
  arz := add_zero
  ari := add_neg_cancel
  mcm := mul_comm
  mas := mul_assoc
  mrz := mul_zero
  mro := mul_one
  mad := mul_add
  solve := fun b a h => ⟨a/b, div_mul_cancel₀ a h⟩
  avoid := by
    intro l
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset l.toFinset
    exact ⟨x,fun h => hx (List.mem_toFinset.mpr h)⟩
  two := by
    intro a h
    exact (mul_eq_zero.mp ((two_mul a).trans h)).resolve_left two_ne_zero
variable {I : Type} [DecidableEq I]
theorem total_sum [Fintype I] (l : List I) (nd : l.Nodup)
    (full : ∀ i, i ∈ l) (f : I → ℝ) :
    Augment.total l f = ∑ i, f i := by
  have aux (xs : List I) (nx : xs.Nodup) : Augment.total xs f = ∑ i ∈ xs.toFinset, f i := by
    induction xs with
    | nil => simp [Augment.total]
    | cons a xs ih =>
      obtain ⟨ha,h⟩ := List.nodup_cons.mp nx
      rw [Augment.total,List.toFinset_cons,Finset.sum_insert (by simpa using ha),ih h]
  have e : l.toFinset = Finset.univ := Finset.ext fun i => by simp [full i]
  rw [aux l nd,e]
theorem eval_mv [Fintype I] (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Matrix I I ℝ) (x : I → ℝ) (r : ℝ) :
    Augment.Eigen l A r x ↔ A *ᵥ x = r • x := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  unfold Augment.mv
  rw [total_sum l nd full]
  rfl
theorem sym_eq (A : Matrix I I ℝ) : A.IsSymm ↔ Augment.GraphSym A := by
  constructor
  · exact fun h i j => h.apply j i
  · intro h
    exact Matrix.ext (fun i j => h j i)
theorem spectral (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Mat I ℝ) (h : Augment.GraphSym A) : SpectralCover l A := by
  letI : Fintype I := ⟨l.toFinset,fun i => List.mem_toFinset.mpr (full i)⟩
  intro z nz
  obtain ⟨r,x,hx,hz⟩ := NG.Real.cover (Matrix.of A) ((sym_eq _).mpr h) z nz
  refine ⟨r,x,(eval_mv l nd full (Matrix.of A) x r).mpr hx,?_⟩
  rw [total_sum l nd full]
  exact hz
theorem background (coords : ∀ {J : Type} [DecidableEq J] (l : List J),
    l.Nodup → (∀ i, i ∈ l) → Coordinates l ℝ) : Background ℝ :=
  ⟨fun l nd full => spectral l nd full, coords⟩
theorem roots [Fintype I] (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Matrix I I ℝ) (r : ℝ) :
    Root l A r ↔ r ∈ A.charpoly.roots.toFinset := by
  rw [NG.Real.root_iff]
  constructor
  · rintro ⟨x,hx,i,hi⟩
    exact ⟨x,fun h => hi (congrFun h i),(eval_mv l nd full A x r).mp hx⟩
  · rintro ⟨x,hn,hx⟩
    refine ⟨x,(eval_mv l nd full A x r).mpr hx,?_⟩
    by_contra no
    exact hn (funext fun i => Classical.byContradiction fun ne => no ⟨i,ne⟩)
theorem counts [Fintype I] (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Matrix I I ℝ) : Counts l A A.charpoly.roots.toFinset.card := by
  let s := A.charpoly.roots.toFinset
  let f := s.equivFin.symm
  let g : ℕ → ℝ := fun i => if h : i < s.card then (f ⟨i,h⟩).val else 0
  refine ⟨g,?_,?_⟩
  · intro i hi j hj ne eq
    dsimp only [g] at eq
    rw [dif_pos hi,dif_pos hj] at eq
    exact ne (congrArg Fin.val (f.injective (Subtype.ext eq)))
  · intro r
    rw [roots l nd full]
    constructor
    · intro hr
      obtain ⟨i,e⟩ := f.surjective ⟨r,hr⟩
      exact ⟨i.val,i.isLt,by dsimp only [g]; rw [dif_pos i.isLt]; exact congrArg Subtype.val e⟩
    · rintro ⟨i,hi,rfl⟩
      dsimp only [g]
      rw [dif_pos hi]
      exact (f ⟨i,hi⟩).property
theorem root_number [Fintype I] (l : List I) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (A : Matrix I I ℝ) :
    rootNumber l A = A.charpoly.roots.toFinset.card :=
  rootNumber_eq _ _ _ (counts l nd full A)
end
end NG.Bridge
namespace NG.Bridge
open Augment NG.Release
noncomputable section
variable {n : ℕ}
def S {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)}
noncomputable def q {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ A ∈ S G, A.charpoly.roots.toFinset.card = k}
theorem least_eq (p : ℕ → Prop) : leastCost p = sInf {k | p k} := by
  classical
  by_cases h : ∃ k, p k
  · have he : {k | p k}.Nonempty := h
    exact leastCost_of_min p _ (Nat.sInf_mem he)
      (fun _ hb => Nat.sInf_le (s := {k | p k}) hb)
  · have e : {k | p k} = (∅ : Set ℕ) := Set.eq_empty_of_forall_notMem
      (fun i hi => h ⟨i,hi⟩)
    unfold leastCost
    rw [dif_neg h,e,Nat.sInf_empty]
theorem q_eq (G : SimpleGraph (Fin n)) :
    Combined.q ℝ G.Adj = q G := by
  unfold Combined.q q
  rw [least_eq]
  apply congrArg sInf
  apply Set.ext
  intro d
  let l := List.finRange n
  have nd : l.Nodup := List.nodup_finRange n
  have full : ∀ i, i ∈ l := fun i => List.mem_finRange i
  constructor
  · rintro ⟨A,⟨h,hp⟩,hc⟩
    let M := Matrix.of A
    exact ⟨M,⟨(sym_eq M).mpr h,hp⟩,
      counts_unique l A _ _ (counts l nd full M) hc⟩
  · rintro ⟨A,⟨h,hp⟩,rfl⟩
    exact ⟨A,⟨(sym_eq A).mp h,hp⟩,counts l nd full A⟩
def Charts : Prop := ∀ {J : Type} [DecidableEq J] (l : List J),
  l.Nodup → (∀ i, i ∈ l) → Coordinates l ℝ
theorem real_sum (charts : Charts) (cycles : Combined.One.CycleInput ℝ)
    (base : Combined.One.BaseInput ℝ) (G : SimpleGraph (Fin n)) (hn : 6 ≤ n) :
    q G + q Gᶜ ≤ n + 2 := by
  rw [← q_eq,← q_eq]
  have comp : Gᶜ.Adj = SixBase.Complement G.Adj := by
    funext i j
    exact propext (G.compl_adj i j)
  rw [comp]
  exact Combined.One.q_sum (background charts) cycles base hn G.Adj
    (fun _ _ e => e.symm) (fun i => G.loopless.irrefl i)
end
end NG.Bridge
end
section
open Filter Topology
namespace NG.RealJet
variable {ι : Type} [Fintype ι]
def strict (f d : (ι → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ L : (ι → ℝ) →L[ℝ] ℝ, (∀ x, L x = d x) ∧ HasStrictFDerivAt f L 0
variable {f g df dg : (ι → ℝ) → ℝ}
theorem strict_const (c : ℝ) :
    strict (ι := ι) (fun _ => c) (fun _ => 0) :=
  ⟨continuous_const, 0, fun _ => rfl, hasStrictFDerivAt_const c 0⟩
theorem strict_add (hf : strict f df) (hg : strict g dg) :
    strict (fun x => f x + g x) (fun h => df h + dg h) := by
  obtain ⟨cf, L, eL, hL⟩ := hf
  obtain ⟨cg, M, eM, hM⟩ := hg
  refine ⟨cf.add cg, L + M, ?_, hL.add hM⟩
  intro h
  change L h + M h = df h + dg h
  rw [eL, eM]
theorem strict_mul (hf : strict f df) (hg : strict g dg) :
    strict (fun x => f x * g x) (fun h => df h * g 0 + f 0 * dg h) := by
  obtain ⟨cf, L, eL, hL⟩ := hf
  obtain ⟨cg, M, eM, hM⟩ := hg
  refine ⟨cf.mul cg, f 0 • M + g 0 • L, ?_, hL.mul hM⟩
  intro h
  change f 0 * M h + g 0 * L h = df h * g 0 + f 0 * dg h
  rw [eL, eM, add_comm, mul_comm (g 0) (df h)]
theorem linear_zero (hf : ∀ x (c : ℝ) y, f (x + c • y) = f x + c * f y) :
    f 0 = 0 := by
  have h : f 0 = f 0 + f 0 := by
    simpa only [one_smul, add_zero, one_mul] using hf 0 1 0
  exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)
theorem strict_linear (hf : ∀ x (c : ℝ) y, f (x + c • y) = f x + c * f y) :
    strict f f := by
  let A : (ι → ℝ) →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := by
      intro x y
      simpa only [one_smul, one_mul] using hf x 1 y
    map_smul' := by
      intro c x
      change f (c • x) = c * f x
      simpa only [linear_zero hf, zero_add] using hf 0 c x
  }
  let L : (ι → ℝ) →L[ℝ] ℝ := A.toContinuousLinearMap
  exact ⟨L.continuous, L, fun _ => rfl, L.hasStrictFDerivAt⟩
theorem strict_reciprocal (hf : strict f df) (h0 : f 0 = 0) :
    strict (fun x => (1 + f x * f x)⁻¹) (fun _ => 0) := by
  let u : (ι → ℝ) → ℝ := fun x => 1 + f x * f x
  have hu : strict u (fun _ => 0) := by
    simpa only [u, h0, zero_mul, mul_zero, add_zero] using
      strict_add (strict_const (ι := ι) 1) (strict_mul hf hf)
  have nz : ∀ x, u x ≠ 0 := fun x =>
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg (f x))).ne'
  obtain ⟨cu, L, eL, hL⟩ := hu
  have hinv := (hasStrictFDerivAt_inv' (𝕜 := ℝ) (nz 0)).comp (0 : ι → ℝ) hL
  refine ⟨cu.inv₀ nz, _, ?_, hinv⟩
  intro h
  simp only [ContinuousLinearMap.comp_apply, eL, map_zero]
theorem reciprocal (hf : ∀ x (c : ℝ) y, f (x + c • y) = f x + c * f y) :
    ∃ g : (ι → ℝ) → ℝ, (∀ x, g x * (1 + f x * f x) = 1) ∧ strict g (fun _ => 0) := by
  refine ⟨fun x => (1 + f x * f x)⁻¹, ?_, strict_reciprocal (strict_linear hf) (linear_zero hf)⟩
  intro x
  exact inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg (f x))).ne'
theorem approximation (B D : (ι → ℝ) → (ι → ℝ))
    (jets : ∀ i, strict (fun x => B x i) (fun h => D h i))
    {p : Set (ι → ℝ)} (hp : p ∈ 𝓝 (0 : ι → ℝ)) :
    ∃ r : ℝ, ¬ r ≤ 0 ∧ (∀ x, ‖x‖ ≤ r → x ∈ p) ∧
      ∀ x h, ‖x‖ ≤ r → ‖x + h‖ ≤ r →
        let z := ‖B (x + h) + -(B x + D h)‖
        z + z + z ≤ ‖h‖ := by
  have pos : (0 : ℝ) < 1 / 3 := by norm_num
  let good : Set ((ι → ℝ) × (ι → ℝ)) :=
    {y | ∀ i, ‖B y.1 i - B y.2 i - D (y.1 - y.2) i‖ ≤ (1 / 3 : ℝ) * ‖y.1 - y.2‖}
  have hg : good ∈ 𝓝 (0 : (ι → ℝ) × (ι → ℝ)) := by
    change ∀ᶠ y in 𝓝 ((0 : ι → ℝ), (0 : ι → ℝ)),
      ∀ i, ‖B y.1 i - B y.2 i - D (y.1 - y.2) i‖ ≤ (1 / 3 : ℝ) * ‖y.1 - y.2‖
    rw [Filter.eventually_all]
    intro i
    obtain ⟨_, L, eL, hL⟩ := jets i
    apply (hL.isLittleO.def pos).mono
    intro y hy
    change ‖B y.1 i - B y.2 i - L (y.1 - y.2)‖ ≤ (1 / 3 : ℝ) * ‖y.1 - y.2‖ at hy
    rw [eL] at hy
    exact hy
  obtain ⟨a, ha, inP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  obtain ⟨b, hb, inG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
  refine ⟨min a b, not_le.mpr (lt_min ha hb), ?_, ?_⟩
  · intro x hx
    apply inP
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.trans (min_le_left a b)
  · intro x h hx hxh
    have pair : (x+h, x) ∈ Metric.closedBall (0 : (ι → ℝ) × (ι → ℝ)) b := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hxh.trans (min_le_right a b)) (hx.trans (min_le_right a b))
    have bound : ∀ i, ‖B (x+h) i - B x i - D ((x+h)-x) i‖ ≤
        (1 / 3 : ℝ) * ‖(x+h)-x‖ := inG pair
    simp only [add_sub_cancel_left] at bound
    have small : ‖B (x+h) + -(B x + D h)‖ ≤ (1 / 3 : ℝ) * ‖h‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg pos.le (norm_nonneg h))).mpr
      intro i
      change ‖B (x+h) i + -(B x i + D h i)‖ ≤ (1 / 3 : ℝ) * ‖h‖
      rw [← sub_eq_add_neg, sub_add_eq_sub_sub]
      exact bound i
    change ‖B (x+h) + -(B x + D h)‖ + ‖B (x+h) + -(B x + D h)‖ +
      ‖B (x+h) + -(B x + D h)‖ ≤ ‖h‖
    linarith only [small]
end NG.RealJet
end
section
open Filter Topology
namespace NG.Finite
open Augment NG.Local NG.RealJet
theorem realRadii : Radii ℝ where
  refl := fun _ => le_rfl
  trans := fun h k => h.trans k
  assoc := add_assoc
  comm := add_comm
  add0 := add_zero
  mono := fun _ h => add_le_add h le_rfl
  cancel := fun _ h => le_of_add_le_add_right h
variable {I : Type} [Fintype I]
theorem realNorm : NormLaws (fun x : I → ℝ => ‖x‖) where
  n0 := norm_zero
  pos := norm_nonneg
  sep := fun x h => norm_eq_zero.mp (le_antisymm h (norm_nonneg x))
  neg := norm_neg
  triangle := fun x y => (norm_add_le x y).trans_eq (add_comm _ _)
  cancel := add_neg_cancel
  negInj := by
    intro x y h
    simpa only [neg_neg] using congrArg (fun z : I → ℝ => -z) h
  subZero := by
    intro x y h
    rw [← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  leftzero := zero_add
  reassoc := by
    intro x y z
    rw [add_comm x y, add_assoc y x z, add_assoc y (x + z), add_neg_cancel, add_zero]
theorem realNear :
    NearLaws (0 : I → ℝ) (fun p => {x | p x} ∈ 𝓝 (0 : I → ℝ))
      (fun f : (I → ℝ) → ℝ => Continuous f) where
  top := Filter.univ_mem
  mono := by
    intro p q h imp
    apply Filter.mem_of_superset h
    intro x hx
    exact imp x hx
  inter := fun h k => Filter.inter_mem h k
  const := fun _ => continuous_const
  add := fun h k => h.add k
  neg := fun h => h.neg
  mul := fun h k => h.mul k
  nonzero := fun h ne => h.continuousAt.eventually_ne ne
theorem realAxis (r : ℝ) (hr : ¬ r ≤ 0) (i : I) :
    ∃ t : I → ℝ, ‖t‖ + ‖t‖ ≤ r ∧ t i ≠ 0 ∧ ∀ j, t j ≠ 0 → j = i := by
  classical
  have hp : 0 < r / 2 := half_pos (not_le.mp hr)
  refine ⟨Pi.single i (r / 2), ?_, ?_, ?_⟩
  · simpa only [Pi.norm_single, Real.norm_eq_abs, abs_of_pos hp, add_halves] using (le_refl r)
  · simpa only [Pi.single_eq_same] using hp.ne'
  · intro j hj
    by_contra ne
    exact hj (Pi.single_eq_of_ne ne _)
theorem realExtreme (B : (I → ℝ) → (I → ℝ))
    (hB : ∀ i, Continuous (fun x => B x i)) (r : ℝ) (hr : ¬ r ≤ 0) :
    Extreme (fun x : I → ℝ => ‖x‖) B r := by
  intro t
  have cb : Continuous B := continuous_pi hB
  have residual : Continuous (fun x => ‖B x + -t‖) :=
    (cb.add (continuous_const (y := -t))).norm
  have objective : Continuous (fun x => ‖B x + -t‖ + ‖B x + -t‖ + ‖x‖) :=
    (residual.add residual).add continuous_norm
  have nonempty : (Metric.closedBall (0 : I → ℝ) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (not_le.mp hr).le⟩
  obtain ⟨x, hx, best⟩ := (isCompact_closedBall (0 : I → ℝ) r).exists_isMinOn
    nonempty objective.continuousOn
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨x, hx, ?_⟩
  intro z hz
  apply (isMinOn_iff.mp best) z
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hz
theorem euclideanReal (I : Type) [Fintype I] : Nonempty (Euclidean ℝ ℝ I) := by
  refine ⟨{
    n := fun x => ‖x‖
    order := realRadii
    norm := realNorm
    N := fun p => {x | p x} ∈ 𝓝 (0 : I → ℝ)
    C := fun f => Continuous f
    nh := realNear
    axis := realAxis
    jet := strict
    laws := ⟨strict_const, fun h k => strict_add h k, fun h k => strict_mul h k⟩
    lin := fun _ h => strict_linear h
    cont := fun _ _ h => h.1
    reciprocal := fun _ h => NG.RealJet.reciprocal h
    approx := fun B D jets p hp => approximation B D jets (p := {x | p x}) hp
    extreme := realExtreme
  }⟩
end NG.Finite
end
section
namespace NG.Bridge
open Augment NG.Release
theorem setup (I : Type) (h : ∃ l : List I, ∀ i, i ∈ l) :
    Nonempty (NG.Finite.Euclidean ℝ ℝ I) := by
  classical
  obtain ⟨l,full⟩ := h
  letI : Fintype I := ⟨l.toFinset,fun i => List.mem_toFinset.mpr (full i)⟩
  exact NG.Finite.euclideanReal I
theorem chartReal : Charts := by
  intro J di l nd full
  exact NG.Finite.coordinate setup l nd full
theorem nordhaus {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 6 ≤ n) :
    q G + q Gᶜ ≤ n + 2 :=
  real_sum chartReal (Combined.One.cycleInput (background chartReal))
    (Combined.One.sixBase (background chartReal)) G hn
theorem large : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 8 ≤ n → q G + q Gᶜ ≤ n + 2 :=
  fun n G hn => nordhaus G (by omega)
end NG.Bridge
end
end

end LOS586

theorem oma_sol_h2 : OMA.R_arxiv_1807_06436_R1.H2 := by
  intro n G hn
  exact LOS586.NG.Bridge.nordhaus G (by omega)

end OMAWrapH2

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_06436.main :=
  OMA.R_arxiv_1807_06436_R1.main oma_sol_h1 oma_sol_h2
