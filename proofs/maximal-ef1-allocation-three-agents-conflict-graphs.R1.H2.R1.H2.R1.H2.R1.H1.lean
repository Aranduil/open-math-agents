import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
open OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1_H2_R1

namespace OMA.P_ef1_five_H1

lemma reindex_goal {m : ℕ} {s : Finset (Fin m)} {G : SimpleGraph (Fin m)}
    {w : Fin 3 → Fin m → ℝ} (e : Equiv.Perm (Fin 3))
    (h : ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 (fun i => w (e i)) A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ z ∈ s, (∀ j, z ∉ A j) → ∀ i, ∃ u ∈ A i, G.Adj z u) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ z ∈ s, (∀ j, z ∉ A j) → ∀ i, ∃ u ∈ A i, G.Adj z u := by
  obtain ⟨A, hfeas, hef1, hsub, hne, hmax⟩ := h
  refine ⟨fun i => A (e.symm i), ⟨?_, fun i => hfeas.2 (e.symm i)⟩, ?_,
    fun i => hsub (e.symm i), fun i => hne (e.symm i), ?_⟩
  · intro i j hij
    exact hfeas.1 (e.symm i) (e.symm j) (e.symm.injective.ne hij)
  · intro i j
    have hij := hef1 (e.symm i) (e.symm j)
    simpa using hij
  · intro z hz hnot i
    exact hmax z hz (fun j hj => hnot (e j) (by simpa using hj)) (e.symm i)

lemma ef1_self {m : ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 < v g)
    {S : Finset (Fin m)} (hS : S.Nonempty) :
    S = ∅ ∨ ∃ g ∈ S, ∑ h ∈ S.erase g, v h ≤ ∑ h ∈ S, v h := by
  obtain ⟨g, hg⟩ := hS
  exact Or.inr ⟨g, hg, sum_le_sum_of_subset_of_nonneg (erase_subset g S) (fun _ _ _ => (hv _).le)⟩

lemma ef1_singleton {m : ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 < v g)
    (a : Fin m) (S : Finset (Fin m)) :
    ({a} : Finset (Fin m)) = ∅ ∨
      ∃ g ∈ ({a} : Finset (Fin m)), ∑ h ∈ ({a} : Finset (Fin m)).erase g, v h ≤ ∑ h ∈ S, v h := by
  refine Or.inr ⟨a, mem_singleton_self a, ?_⟩
  simp only [erase_singleton, sum_empty]
  exact sum_nonneg (fun _ _ => (hv _).le)

lemma ef1_pair_left {m : ℕ} {v : Fin m → ℝ} {a b : Fin m} {S : Finset (Fin m)}
    (hab : a ≠ b) (h : v b ≤ ∑ h ∈ S, v h) :
    ({a, b} : Finset (Fin m)) = ∅ ∨
      ∃ g ∈ ({a, b} : Finset (Fin m)),
        ∑ h ∈ ({a, b} : Finset (Fin m)).erase g, v h ≤ ∑ h ∈ S, v h := by
  refine Or.inr ⟨a, by simp, ?_⟩
  have ha : a ∉ ({b} : Finset (Fin m)) := by simpa using hab
  simpa [erase_insert ha] using h

lemma ef1_pair_right {m : ℕ} {v : Fin m → ℝ} {a b : Fin m} {S : Finset (Fin m)}
    (hab : a ≠ b) (h : v a ≤ ∑ h ∈ S, v h) :
    ({a, b} : Finset (Fin m)) = ∅ ∨
      ∃ g ∈ ({a, b} : Finset (Fin m)),
        ∑ h ∈ ({a, b} : Finset (Fin m)).erase g, v h ≤ ∑ h ∈ S, v h := by
  rw [pair_comm]
  exact ef1_pair_left hab.symm h

lemma ef1_triple_left {m : ℕ} {v : Fin m → ℝ} {a b c : Fin m} {S : Finset (Fin m)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : v b + v c ≤ ∑ h ∈ S, v h) :
    ({a, b, c} : Finset (Fin m)) = ∅ ∨
      ∃ g ∈ ({a, b, c} : Finset (Fin m)),
        ∑ h ∈ ({a, b, c} : Finset (Fin m)).erase g, v h ≤ ∑ h ∈ S, v h := by
  refine Or.inr ⟨a, by simp, ?_⟩
  have ha : a ∉ ({b, c} : Finset (Fin m)) := by simp [hab, hac]
  rw [erase_insert ha, sum_pair hbc]
  exact h

lemma indep_singleton {m : ℕ} (G : SimpleGraph (Fin m)) (a : Fin m) :
    ∀ u ∈ ({a} : Finset (Fin m)), ∀ v ∈ ({a} : Finset (Fin m)), ¬ G.Adj u v := by
  intro u hu v hv
  simp at hu hv
  subst hu; subst hv
  exact G.irrefl

lemma indep_pair {m : ℕ} (G : SimpleGraph (Fin m)) {a b : Fin m} (h : ¬ G.Adj a b) :
    ∀ u ∈ ({a, b} : Finset (Fin m)), ∀ v ∈ ({a, b} : Finset (Fin m)), ¬ G.Adj u v := by
  intro u hu v hv
  simp at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact G.irrefl
  · exact h
  · exact fun e => h e.symm
  · exact G.irrefl

lemma indep_triple {m : ℕ} (G : SimpleGraph (Fin m)) {a b c : Fin m}
    (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c) :
    ∀ u ∈ ({a, b, c} : Finset (Fin m)), ∀ v ∈ ({a, b, c} : Finset (Fin m)), ¬ G.Adj u v := by
  intro u hu v hv
  simp at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact G.irrefl
  · exact hab
  · exact hac
  · exact fun e => hab e.symm
  · exact G.irrefl
  · exact hbc
  · exact fun e => hac e.symm
  · exact fun e => hbc e.symm
  · exact G.irrefl

lemma le_sum_pair_left {m : ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 < v g)
    {a b : Fin m} (hab : a ≠ b) {r : ℝ} (hr : r ≤ v a) :
    r ≤ ∑ h ∈ ({a, b} : Finset (Fin m)), v h := by
  rw [sum_pair hab]
  linarith [hv b]

lemma le_sum_pair_right {m : ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 < v g)
    {a b : Fin m} (hab : a ≠ b) {r : ℝ} (hr : r ≤ v b) :
    r ≤ ∑ h ∈ ({a, b} : Finset (Fin m)), v h := by
  rw [sum_pair hab]
  linarith [hv a]

lemma case_easy_pair {m : ℕ} {s : Finset (Fin m)} {G : SimpleGraph (Fin m)}
    {w : Fin 3 → Fin m → ℝ} (hw : ∀ i g, 0 < w i g)
    {a b c u v : Fin m}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hu : u ∈ s) (hv : v ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u) (hav : a ≠ v)
    (hbc : b ≠ c) (hbu : b ≠ u) (hbv : b ≠ v)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v)
    (hcov : ∀ z ∈ s, z = a ∨ z = b ∨ z = c ∨ z = u ∨ z = v)
    (hdom0u : w 0 u ≤ w 0 a) (hdom0v : w 0 v ≤ w 0 a)
    (hdom1u : w 1 u ≤ w 1 b) (hdom1v : w 1 v ≤ w 1 b)
    (hdom2u : w 2 u ≤ w 2 c) (hdom2v : w 2 v ≤ w 2 c)
    (hav_adj : ¬ G.Adj a v) (hbu_adj : ¬ G.Adj b u) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ z ∈ s, (∀ j, z ∉ A j) → ∀ i, ∃ q ∈ A i, G.Adj z q := by
  let A : Fin 3 → Finset (Fin m) := ![{a, v}, {b, u}, {c}]
  refine ⟨A, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals exact disjoint_left.mpr (by intro z hz1 hz2; simp [A] at hz1 hz2; grind)
  · intro i
    fin_cases i
    · exact indep_pair G hav_adj
    · exact indep_pair G hbu_adj
    · exact indep_singleton G c
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ef1_self (hw 0) (by simp [A])
    · exact ef1_pair_left hbu (le_sum_pair_left (hw 0) hav hdom0u)
    · exact ef1_singleton (hw 0) c _
    · exact ef1_pair_left hav (le_sum_pair_left (hw 1) hbu hdom1v)
    · exact ef1_self (hw 1) (by simp [A])
    · exact ef1_singleton (hw 1) c _
    · exact ef1_pair_left hav (by simpa [A] using hdom2v)
    · exact ef1_pair_left hbu (by simpa [A] using hdom2u)
    · exact ef1_singleton (hw 2) c _
  · intro i
    fin_cases i
    · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
    · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
    · intro z hz; simp [A] at hz; subst hz; exact hc
  · intro i
    fin_cases i <;> simp [A]
  · intro z hz hnot _
    rcases hcov z hz with rfl | rfl | rfl | rfl | rfl
    · exact (hnot 0 (by simp [A])).elim
    · exact (hnot 1 (by simp [A])).elim
    · exact (hnot 2 (by simp [A])).elim
    · exact (hnot 1 (by simp [A])).elim
    · exact (hnot 0 (by simp [A])).elim

lemma case_k32_minus_e {m : ℕ} {s : Finset (Fin m)} {G : SimpleGraph (Fin m)}
    {w : Fin 3 → Fin m → ℝ} (hw : ∀ i g, 0 < w i g)
    {a b c x y : Fin m}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hay : a ≠ y)
    (hbc : b ≠ c) (hbx : b ≠ x) (hby : b ≠ y)
    (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y)
    (hcov : ∀ z ∈ s, z = a ∨ z = b ∨ z = c ∨ z = x ∨ z = y)
    (hdom0y : w 0 y ≤ w 0 a)
    (hdom1y : w 1 y ≤ w 1 b)
    (hdom2y : w 2 y ≤ w 2 c)
    (hswap01 : w 0 b ≤ w 0 a ∨ w 1 a ≤ w 1 b)
    (hax_adj : ¬ G.Adj a x) (hay_adj : ¬ G.Adj a y) (hxy_adj : ¬ G.Adj x y)
    (hac_adj : ¬ G.Adj a c) (hbc_adj : ¬ G.Adj b c) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ z ∈ s, (∀ j, z ∉ A j) → ∀ i, ∃ q ∈ A i, G.Adj z q := by
  by_cases h1 : w 1 x + w 1 y ≤ w 1 b ∧ w 2 x + w 2 y ≤ w 2 c
  · -- P1: ({a, x, y}, {b}, {c})
    let A : Fin 3 → Finset (Fin m) := ![{a, x, y}, {b}, {c}]
    refine ⟨A, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      all_goals exact disjoint_left.mpr (by intro z hz1 hz2; simp [A] at hz1 hz2; grind)
    · intro i
      fin_cases i
      · exact indep_triple G hax_adj hay_adj hxy_adj
      · exact indep_singleton G b
      · exact indep_singleton G c
    · intro i j
      fin_cases i <;> fin_cases j
      · exact ef1_self (hw 0) (by simp [A])
      · exact ef1_singleton (hw 0) b _
      · exact ef1_singleton (hw 0) c _
      · exact ef1_triple_left hax hay hxy (by simpa [A] using h1.1)
      · exact ef1_singleton (hw 1) b _
      · exact ef1_singleton (hw 1) c _
      · exact ef1_triple_left hax hay hxy (by simpa [A] using h1.2)
      · exact ef1_singleton (hw 2) b _
      · exact ef1_singleton (hw 2) c _
    · intro i
      fin_cases i
      · intro z hz; simp [A] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      · intro z hz; simp [A] at hz; subst hz; exact hb
      · intro z hz; simp [A] at hz; subst hz; exact hc
    · intro i
      fin_cases i <;> simp [A]
    · intro z hz hnot _
      rcases hcov z hz with rfl | rfl | rfl | rfl | rfl
      · exact (hnot 0 (by simp [A])).elim
      · exact (hnot 1 (by simp [A])).elim
      · exact (hnot 2 (by simp [A])).elim
      · exact (hnot 0 (by simp [A])).elim
      · exact (hnot 0 (by simp [A])).elim
  · have hgt : w 1 b < w 1 x + w 1 y ∨ w 2 c < w 2 x + w 2 y := by
      by_contra h
      push Not at h
      exact h1 h
    by_cases h0 : w 0 b ≤ w 0 a
    · rcases hgt with hgt1 | hgt2
      · -- P3: ({a}, {x, y}, {b, c})
        let A : Fin 3 → Finset (Fin m) := ![{a}, {x, y}, {b, c}]
        refine ⟨A, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
          all_goals exact disjoint_left.mpr (by intro z hz1 hz2; simp [A] at hz1 hz2; grind)
        · intro i
          fin_cases i
          · exact indep_singleton G a
          · exact indep_pair G hxy_adj
          · exact indep_pair G hbc_adj
        · intro i j
          fin_cases i <;> fin_cases j
          · exact ef1_singleton (hw 0) a _
          · exact ef1_pair_left hxy (by simpa [A] using hdom0y)
          · exact ef1_pair_right hbc (by simpa [A] using h0)
          · exact ef1_singleton (hw 1) a _
          · exact ef1_self (hw 1) (by simp [A])
          · exact ef1_pair_right hbc (by simpa [A, sum_pair hxy] using hgt1.le)
          · exact ef1_singleton (hw 2) a _
          · exact ef1_pair_left hxy (le_sum_pair_right (hw 2) hbc hdom2y)
          · exact ef1_self (hw 2) (by simp [A])
        · intro i
          fin_cases i
          · intro z hz; simp [A] at hz; subst hz; exact ha
          · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
          · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
        · intro i
          fin_cases i <;> simp [A]
        · intro z hz hnot _
          rcases hcov z hz with rfl | rfl | rfl | rfl | rfl
          · exact (hnot 0 (by simp [A])).elim
          · exact (hnot 2 (by simp [A])).elim
          · exact (hnot 2 (by simp [A])).elim
          · exact (hnot 1 (by simp [A])).elim
          · exact (hnot 1 (by simp [A])).elim
      · -- P2: ({a}, {b, c}, {x, y})
        let A : Fin 3 → Finset (Fin m) := ![{a}, {b, c}, {x, y}]
        refine ⟨A, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
          all_goals exact disjoint_left.mpr (by intro z hz1 hz2; simp [A] at hz1 hz2; grind)
        · intro i
          fin_cases i
          · exact indep_singleton G a
          · exact indep_pair G hbc_adj
          · exact indep_pair G hxy_adj
        · intro i j
          fin_cases i <;> fin_cases j
          · exact ef1_singleton (hw 0) a _
          · exact ef1_pair_right hbc (by simpa [A] using h0)
          · exact ef1_pair_left hxy (by simpa [A] using hdom0y)
          · exact ef1_singleton (hw 1) a _
          · exact ef1_self (hw 1) (by simp [A])
          · exact ef1_pair_left hxy (le_sum_pair_left (hw 1) hbc hdom1y)
          · exact ef1_singleton (hw 2) a _
          · exact ef1_pair_left hbc (by simpa [A, sum_pair hxy] using hgt2.le)
          · exact ef1_self (hw 2) (by simp [A])
        · intro i
          fin_cases i
          · intro z hz; simp [A] at hz; subst hz; exact ha
          · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
          · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
        · intro i
          fin_cases i <;> simp [A]
        · intro z hz hnot _
          rcases hcov z hz with rfl | rfl | rfl | rfl | rfl
          · exact (hnot 0 (by simp [A])).elim
          · exact (hnot 1 (by simp [A])).elim
          · exact (hnot 1 (by simp [A])).elim
          · exact (hnot 2 (by simp [A])).elim
          · exact (hnot 2 (by simp [A])).elim
    · have h0lt : w 0 a < w 0 b := lt_of_not_ge h0
      have h1ab : w 1 a ≤ w 1 b := hswap01.resolve_left h0
      rcases hgt with hgt1 | hgt2
      · -- P5: ({b}, {x, y}, {a, c})
        let A : Fin 3 → Finset (Fin m) := ![{b}, {x, y}, {a, c}]
        refine ⟨A, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
          all_goals exact disjoint_left.mpr (by intro z hz1 hz2; simp [A] at hz1 hz2; grind)
        · intro i
          fin_cases i
          · exact indep_singleton G b
          · exact indep_pair G hxy_adj
          · exact indep_pair G hac_adj
        · intro i j
          fin_cases i <;> fin_cases j
          · exact ef1_singleton (hw 0) b _
          · exact ef1_pair_left hxy (by simpa [A] using hdom0y.trans h0lt.le)
          · exact ef1_pair_right hac (by simpa [A] using h0lt.le)
          · exact ef1_singleton (hw 1) b _
          · exact ef1_self (hw 1) (by simp [A])
          · exact ef1_pair_right hac (by simpa [A, sum_pair hxy] using h1ab.trans hgt1.le)
          · exact ef1_singleton (hw 2) b _
          · exact ef1_pair_left hxy (le_sum_pair_right (hw 2) hac hdom2y)
          · exact ef1_self (hw 2) (by simp [A])
        · intro i
          fin_cases i
          · intro z hz; simp [A] at hz; subst hz; exact hb
          · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
          · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
        · intro i
          fin_cases i <;> simp [A]
        · intro z hz hnot _
          rcases hcov z hz with rfl | rfl | rfl | rfl | rfl
          · exact (hnot 2 (by simp [A])).elim
          · exact (hnot 0 (by simp [A])).elim
          · exact (hnot 2 (by simp [A])).elim
          · exact (hnot 1 (by simp [A])).elim
          · exact (hnot 1 (by simp [A])).elim
      · -- P4: ({a, c}, {b}, {x, y})
        let A : Fin 3 → Finset (Fin m) := ![{a, c}, {b}, {x, y}]
        refine ⟨A, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
          all_goals exact disjoint_left.mpr (by intro z hz1 hz2; simp [A] at hz1 hz2; grind)
        · intro i
          fin_cases i
          · exact indep_pair G hac_adj
          · exact indep_singleton G b
          · exact indep_pair G hxy_adj
        · intro i j
          fin_cases i <;> fin_cases j
          · exact ef1_self (hw 0) (by simp [A])
          · exact ef1_singleton (hw 0) b _
          · exact ef1_pair_left hxy (le_sum_pair_left (hw 0) hac hdom0y)
          · exact ef1_pair_right hac (by simpa [A] using h1ab)
          · exact ef1_singleton (hw 1) b _
          · exact ef1_pair_left hxy (by simpa [A] using hdom1y)
          · exact ef1_pair_left hac (by simpa [A, sum_pair hxy] using hgt2.le)
          · exact ef1_singleton (hw 2) b _
          · exact ef1_self (hw 2) (by simp [A])
        · intro i
          fin_cases i
          · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
          · intro z hz; simp [A] at hz; subst hz; exact hb
          · intro z hz; simp [A] at hz; rcases hz with rfl | rfl <;> assumption
        · intro i
          fin_cases i <;> simp [A]
        · intro z hz hnot _
          rcases hcov z hz with rfl | rfl | rfl | rfl | rfl
          · exact (hnot 0 (by simp [A])).elim
          · exact (hnot 1 (by simp [A])).elim
          · exact (hnot 0 (by simp [A])).elim
          · exact (hnot 2 (by simp [A])).elim
          · exact (hnot 2 (by simp [A])).elim

lemma solve_k0 {m : ℕ} (s : Finset (Fin m)) (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℝ)
    (hw : ∀ i g, 0 < w i g) (hcard : s.card = 5)
    (hmin : ∀ z ∈ s, ∃ q ∈ s, G.Adj z q)
    (hmax : ∀ z ∈ s, ∃ q ∈ s, q ≠ z ∧ ¬ G.Adj z q)
    (f : Fin 3 → Fin m) (hf_inj : Function.Injective f) (hf_mem : ∀ i, f i ∈ s)
    (hdom : ∀ i z, z ∈ s → (∀ j, z ≠ f j) → w i z ≤ w i (f i))
    (hswap : ∀ i j, w i (f j) ≤ w i (f i) ∨ w j (f i) ≤ w j (f j))
    (x y : Fin m) (hx : x ∈ s) (hy : y ∈ s) (hxf : ∀ j, x ≠ f j) (hyf : ∀ j, y ≠ f j)
    (hxy : x ≠ y) (hx0 : ¬ G.Adj x (f 0)) (hy0 : ¬ G.Adj y (f 0)) (hxy_adj : ¬ G.Adj x y) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ (∀ i, (A i).Nonempty) ∧
      ∀ z ∈ s, (∀ j, z ∉ A j) → ∀ i, ∃ q ∈ A i, G.Adj z q := by
  set a := f 0
  set b := f 1
  set c := f 2
  have ha : a ∈ s := hf_mem 0
  have hb : b ∈ s := hf_mem 1
  have hc : c ∈ s := hf_mem 2
  have hab : a ≠ b := hf_inj.ne (by decide)
  have hac : a ≠ c := hf_inj.ne (by decide)
  have hbc : b ≠ c := hf_inj.ne (by decide)
  have hax : a ≠ x := (hxf 0).symm
  have hay : a ≠ y := (hyf 0).symm
  have hbx : b ≠ x := (hxf 1).symm
  have hby : b ≠ y := (hyf 1).symm
  have hcx : c ≠ x := (hxf 2).symm
  have hcy : c ≠ y := (hyf 2).symm
  have hax_adj : ¬ G.Adj a x := fun e => hx0 e.symm
  have hay_adj : ¬ G.Adj a y := fun e => hy0 e.symm
  have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hsw1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hsw2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hcov : ∀ z ∈ s, z = a ∨ z = b ∨ z = c ∨ z = x ∨ z = y := by
    intro z hz
    rcases (five_cover f hf_inj hf_mem x y hx hy hxf hyf hxy).2 hcard z hz with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hcov_yx : ∀ z ∈ s, z = a ∨ z = b ∨ z = c ∨ z = y ∨ z = x := by
    intro z hz
    rcases hcov z hz with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hcov_cb : ∀ z ∈ s, z = a ∨ z = c ∨ z = b ∨ z = x ∨ z = y := by
    intro z hz
    rcases hcov z hz with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hcov_cbyx : ∀ z ∈ s, z = a ∨ z = c ∨ z = b ∨ z = y ∨ z = x := by
    intro z hz
    rcases hcov z hz with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hdom0x : w 0 x ≤ w 0 a := hdom 0 x hx hxf
  have hdom0y : w 0 y ≤ w 0 a := hdom 0 y hy hyf
  have hdom1x : w 1 x ≤ w 1 b := hdom 1 x hx hxf
  have hdom1y : w 1 y ≤ w 1 b := hdom 1 y hy hyf
  have hdom2x : w 2 x ≤ w 2 c := hdom 2 x hx hxf
  have hdom2y : w 2 y ≤ w 2 c := hdom 2 y hy hyf
  by_cases hbx_adj : G.Adj b x
  · by_cases hby_adj : G.Adj b y
    · by_cases hcx_adj : G.Adj c x
      · by_cases hcy_adj : G.Adj c y
        · -- All four edges between {b, c} and {x, y} exist.
          by_cases hab_adj : G.Adj a b
          · by_cases hac_adj : G.Adj a c
            · -- Full K_{3,2}: singletons ({a}, {x}, {y})
              let A : Fin 3 → Finset (Fin m) := ![{a}, {x}, {y}]
              refine ⟨A, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
              · intro i j hij
                fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
                all_goals exact disjoint_left.mpr (by intro z hz1 hz2; simp [A] at hz1 hz2; grind)
              · intro i
                fin_cases i
                · exact indep_singleton G a
                · exact indep_singleton G x
                · exact indep_singleton G y
              · intro i j
                fin_cases j
                · exact ef1_singleton (hw i) a _
                · exact ef1_singleton (hw i) x _
                · exact ef1_singleton (hw i) y _
              · intro i
                fin_cases i
                · intro z hz; simp [A] at hz; subst hz; exact ha
                · intro z hz; simp [A] at hz; subst hz; exact hx
                · intro z hz; simp [A] at hz; subst hz; exact hy
              · intro i
                fin_cases i <;> simp [A]
              · intro z hz hnot i
                rcases hcov z hz with rfl | rfl | rfl | rfl | rfl
                · exact (hnot 0 (by simp [A])).elim
                · fin_cases i
                  · exact ⟨a, by simp [A], hab_adj.symm⟩
                  · exact ⟨x, by simp [A], hbx_adj⟩
                  · exact ⟨y, by simp [A], hby_adj⟩
                · fin_cases i
                  · exact ⟨a, by simp [A], hac_adj.symm⟩
                  · exact ⟨x, by simp [A], hcx_adj⟩
                  · exact ⟨y, by simp [A], hcy_adj⟩
                · exact (hnot 1 (by simp [A])).elim
                · exact (hnot 2 (by simp [A])).elim
            · -- G.Adj a b and not G.Adj a c; deduce not G.Adj b c from hmax on b
              have hbc_adj : ¬ G.Adj b c := by
                obtain ⟨q, hqs, hqb, hqadj⟩ := hmax b hb
                rcases hcov q hqs with rfl | rfl | rfl | rfl | rfl
                · exact (hqadj hab_adj.symm).elim
                · exact (hqb rfl).elim
                · exact hqadj
                · exact (hqadj hbx_adj).elim
                · exact (hqadj hby_adj).elim
              exact case_k32_minus_e hw ha hb hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy
                hcov hdom0y hdom1y hdom2y (hswap 0 1) hax_adj hay_adj hxy_adj hac_adj hbc_adj
          · -- not G.Adj a b; deduce G.Adj a c from hmin on a, and not G.Adj c b from hmax on c
            have hac_adj : G.Adj a c := by
              obtain ⟨q, hqs, hqadj⟩ := hmin a ha
              rcases hcov q hqs with rfl | rfl | rfl | rfl | rfl
              · exact (G.irrefl hqadj).elim
              · exact (hab_adj hqadj).elim
              · exact hqadj
              · exact (hax_adj hqadj).elim
              · exact (hay_adj hqadj).elim
            have hcb_adj : ¬ G.Adj c b := by
              obtain ⟨q, hqs, hqc, hqadj⟩ := hmax c hc
              rcases hcov q hqs with rfl | rfl | rfl | rfl | rfl
              · exact (hqadj hac_adj.symm).elim
              · exact hqadj
              · exact (hqc rfl).elim
              · exact (hqadj hcx_adj).elim
              · exact (hqadj hcy_adj).elim
            apply reindex_goal (Equiv.swap (1 : Fin 3) 2)
            exact case_k32_minus_e (fun i g => hw _ g) ha hc hb hx hy hac hab hax hay
              hbc.symm hcx hcy hbx hby hxy hcov_cb
              (by simpa [hsw0] using hdom0y) (by simpa [hsw1] using hdom2y)
              (by simpa [hsw2] using hdom1y)
              (by simpa [hsw0, hsw1] using hswap 0 2) hax_adj hay_adj hxy_adj hab_adj hcb_adj
        · -- not G.Adj c y: swap 1 and 2, apply case_easy_pair with u = y, v = x
          apply reindex_goal (Equiv.swap (1 : Fin 3) 2)
          exact case_easy_pair (fun i g => hw _ g) ha hc hb hy hx hac hab hay hax
            hbc.symm hcy hcx hby hbx hxy.symm hcov_cbyx
            (by simpa [hsw0] using hdom0y) (by simpa [hsw0] using hdom0x)
            (by simpa [hsw1] using hdom2y) (by simpa [hsw1] using hdom2x)
            (by simpa [hsw2] using hdom1y) (by simpa [hsw2] using hdom1x)
            hax_adj hcy_adj
      · -- not G.Adj c x: swap 1 and 2, apply case_easy_pair with u = x, v = y
        apply reindex_goal (Equiv.swap (1 : Fin 3) 2)
        exact case_easy_pair (fun i g => hw _ g) ha hc hb hx hy hac hab hax hay
          hbc.symm hcx hcy hbx hby hxy hcov_cb
          (by simpa [hsw0] using hdom0x) (by simpa [hsw0] using hdom0y)
          (by simpa [hsw1] using hdom2x) (by simpa [hsw1] using hdom2y)
          (by simpa [hsw2] using hdom1x) (by simpa [hsw2] using hdom1y)
          hay_adj hcx_adj
    · -- not G.Adj b y: apply case_easy_pair with u = y, v = x
      exact case_easy_pair hw ha hb hc hy hx hab hac hay hax hbc hby hbx hcy hcx hxy.symm
        hcov_yx hdom0y hdom0x hdom1y hdom1x hdom2y hdom2x hax_adj hby_adj
  · -- not G.Adj b x: apply case_easy_pair with u = x, v = y
    exact case_easy_pair hw ha hb hc hx hy hab hac hax hay hbc hbx hby hcx hcy hxy
      hcov hdom0x hdom0y hdom1x hdom1y hdom2x hdom2y hay_adj hbx_adj

end OMA.P_ef1_five_H1

theorem OMA.solution :
    OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m s G w hw hcard hmin hmax f hf_inj hf_mem hdom hswap k x y hx hy hxf hyf hxy hx0 hy0 hxy_adj
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 k
  apply OMA.P_ef1_five_H1.reindex_goal e
  refine OMA.P_ef1_five_H1.solve_k0 s G (fun i => w (e i)) (fun i g => hw (e i) g) hcard hmin hmax
    (fun i => f (e i)) (hf_inj.comp e.injective) (fun i => hf_mem (e i)) ?_ ?_ x y hx hy
    (fun j => hxf (e j)) (fun j => hyf (e j)) hxy ?_ ?_ hxy_adj
  · intro i z hz hzf
    exact hdom (e i) z hz (fun j => by
      have := hzf (e.symm j)
      simpa using this)
  · intro i j
    exact hswap (e i) (e j)
  · simpa [e] using hx0
  · simpa [e] using hy0
