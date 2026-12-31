import OMAStatements.S_arxiv_2608_08169

-- Reduction arxiv-2608.08169.R1 of The lower-bound problem for regular induced subgraphs of type-based random graphs
-- Credit: @para1lel

namespace OMA.R_arxiv_2608_08169_R1

open Filter MeasureTheory
open scoped Topology

-- H1 (Settled/Near-Settled Smooth or Mild-Range Regime: C^1 kernels or kernels in [3/50, 47/50]):
-- Deterministic weighted second-moment overlap bound on balanced type vectors (zero MeasureTheory,
-- zero volume, zero integrals, zero Tendsto, zero disjoint-pair |S1 cap S2| <= 1 terms).
def H1 : Prop := by
  classical
  exact ∀ (W : ℝ × ℝ → ℝ) (p₀ : ℝ), 0 < p₀ → p₀ < 1 / 2 →
    let I : Set ℝ := Set.Icc 0 1
    let Q : Set (ℝ × ℝ) := I ×ˢ I
    (∀ z ∈ Q, W z ∈ Set.Icc p₀ (1 - p₀)) →
    (∀ x ∈ I, ∀ y ∈ I, W (x, y) = W (y, x)) →
    (∃ K : NNReal, LipschitzOnWith K W Q) →
    (∃ x ∈ Q, ∃ y ∈ Q, W x ≠ W y) →
    (ContDiffOn ℝ 1 W Q ∨ ∀ z ∈ Q, W z ∈ Set.Icc ((3 : ℝ) / 50) (47 / 50)) →
    ∀ ε : ℝ, 0 < ε → ε < Real.sqrt (2 * Real.exp 1) → ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∃ M : ℕ, 1 ≤ M ∧ ∃ η : ℝ, 0 < η ∧ (M : ℝ) / (4 * η ^ 2 * n) ≤ δ ∧
        ∀ t : Fin n → ℝ, (∀ i, t i ∈ I) →
          (∀ r : Fin M, |((Finset.univ.filter fun i : Fin n =>
            t i ∈ Set.Ico ((r.1 : ℝ) / M) (((r.1 + 1 : ℕ) : ℝ) / M)).card : ℝ) -
            (n : ℝ) / M| ≤ η * n) →
          let P (q : SimpleGraph (Fin n) → Prop) : ℝ :=
            ∑ G ∈ Finset.univ.filter q,
              ∏ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2),
                if G.Adj e.1 e.2 then W (t e.1, t e.2) else 1 - W (t e.1, t e.2)
          let reg (G : SimpleGraph (Fin n)) (x : Finset (Fin n) × ℕ) : Prop :=
            ∀ v ∈ x.1, {u : Fin n | u ∈ x.1 ∧ G.Adj v u}.ncard = x.2
          ∃ (F : Finset (Finset (Fin n) × ℕ)) (w : Finset (Fin n) × ℕ → ℝ),
            (∀ x ∈ F, (Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt n ≤ x.1.card ∧ 0 ≤ w x) ∧
            let μ := ∑ x ∈ F, w x * P (fun G => reg G x)
            0 < μ ∧ (∑ x ∈ F, ∑ y ∈ F, if 2 ≤ (x.1 ∩ y.1).card then
              w x * w y * P (fun G => reg G x ∧ reg G y) else 0) ≤ δ * μ ^ 2

-- H2 (Exact Open Frontier of arXiv:2608.08169 Conjecture 1.3: Non-C^1 Lipschitz kernels reaching
-- outside [3/50, 47/50]): deterministic weighted second-moment overlap bound on balanced types.
def H2 : Prop := by
  classical
  exact ∀ (W : ℝ × ℝ → ℝ) (p₀ : ℝ), 0 < p₀ → p₀ < 1 / 2 →
    let I : Set ℝ := Set.Icc 0 1
    let Q : Set (ℝ × ℝ) := I ×ˢ I
    (∀ z ∈ Q, W z ∈ Set.Icc p₀ (1 - p₀)) →
    (∀ x ∈ I, ∀ y ∈ I, W (x, y) = W (y, x)) →
    (∃ K : NNReal, LipschitzOnWith K W Q) →
    (∃ x ∈ Q, ∃ y ∈ Q, W x ≠ W y) →
    ¬ ContDiffOn ℝ 1 W Q →
    (∃ z ∈ Q, W z ∉ Set.Icc ((3 : ℝ) / 50) (47 / 50)) →
    ∀ ε : ℝ, 0 < ε → ε < Real.sqrt (2 * Real.exp 1) → ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∃ M : ℕ, 1 ≤ M ∧ ∃ η : ℝ, 0 < η ∧ (M : ℝ) / (4 * η ^ 2 * n) ≤ δ ∧
        ∀ t : Fin n → ℝ, (∀ i, t i ∈ I) →
          (∀ r : Fin M, |((Finset.univ.filter fun i : Fin n =>
            t i ∈ Set.Ico ((r.1 : ℝ) / M) (((r.1 + 1 : ℕ) : ℝ) / M)).card : ℝ) -
            (n : ℝ) / M| ≤ η * n) →
          let P (q : SimpleGraph (Fin n) → Prop) : ℝ :=
            ∑ G ∈ Finset.univ.filter q,
              ∏ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2),
                if G.Adj e.1 e.2 then W (t e.1, t e.2) else 1 - W (t e.1, t e.2)
          let reg (G : SimpleGraph (Fin n)) (x : Finset (Fin n) × ℕ) : Prop :=
            ∀ v ∈ x.1, {u : Fin n | u ∈ x.1 ∧ G.Adj v u}.ncard = x.2
          ∃ (F : Finset (Finset (Fin n) × ℕ)) (w : Finset (Fin n) × ℕ → ℝ),
            (∀ x ∈ F, (Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt n ≤ x.1.card ∧ 0 ≤ w x) ∧
            let μ := ∑ x ∈ F, w x * P (fun G => reg G x)
            0 < μ ∧ (∑ x ∈ F, ∑ y ∈ F, if 2 ≤ (x.1 ∩ y.1).card then
              w x * w y * P (fun G => reg G x ∧ reg G y) else 0) ≤ δ * μ ^ 2

section Helpers

open scoped Classical

private def uI : Set ℝ := Set.Icc 0 1
private def uSq : Set (ℝ × ℝ) := uI ×ˢ uI
private def cube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1)

private def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2)

private def regOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : ℕ) : Prop :=
  ∀ v ∈ S, {u : Fin n | u ∈ S ∧ G.Adj v u}.ncard = d

private def hasReg {n : ℕ} (G : SimpleGraph (Fin n)) (threshold : ℝ) : Prop :=
  ∃ S : Finset (Fin n), threshold ≤ (S.card : ℝ) ∧ ∃ d : ℕ, regOn G S d

private noncomputable def condW {n : ℕ} (W : ℝ × ℝ → ℝ)
    (types : Fin n → ℝ) (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
    if G.Adj e.1 e.2 then W (types e.1, types e.2) else 1 - W (types e.1, types e.2)

private noncomputable def goodProb (W : ℝ × ℝ → ℝ) (n : ℕ) (threshold : ℝ) : ℝ := by
  classical
  exact ∫ types in Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1),
    ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
        (fun G => hasReg G threshold),
      condW W types G

/-!  Part 1: Exact Graphon Probability Law on `SimpleGraph (Fin n)` -/

private noncomputable def graphEquivPairs (n : ℕ) :
    SimpleGraph (Fin n) ≃ (↥(pairs n) → Bool) := by
  refine
    { toFun := fun G e => decide (G.Adj e.1.1 e.1.2)
      invFun := fun f =>
        { Adj := fun u v =>
            (∃ h : u < v, f ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ = true) ∨
            (∃ h : v < u, f ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ = true)
          symm := ⟨fun u v h => by rcases h with ⟨hlt, hf⟩ | ⟨hlt, hf⟩ <;> [exact Or.inr ⟨hlt, hf⟩; exact Or.inl ⟨hlt, hf⟩]⟩
          loopless := ⟨fun u h => by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl u hlt⟩ }
      left_inv := fun G => by
        ext u v
        simp only [decide_eq_true_eq]
        constructor
        · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩)
          · exact hadj
          · exact (G.adj_comm _ _).mp hadj
        · intro hadj
          rcases lt_trichotomy u v with hlt | heq | hgt
          · exact Or.inl ⟨hlt, hadj⟩
          · exact absurd heq (G.ne_of_adj hadj)
          · exact Or.inr ⟨hgt, (G.adj_comm _ _).mp hadj⟩
      right_inv := fun f => by
        funext ⟨⟨u, v⟩, he⟩
        have huv : u < v := (Finset.mem_filter.mp he).2
        have hiff : ((∃ h : u < v, f ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ = true) ∨
            (∃ h : v < u, f ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ = true)) ↔
            f ⟨(u, v), he⟩ = true := by
          constructor
          · rintro (⟨_, hf⟩ | ⟨hvu, _⟩)
            · exact hf
            · exact absurd (lt_trans huv hvu) (lt_irrefl u)
          · intro hf
            exact Or.inl ⟨huv, hf⟩
        apply Bool.eq_iff_iff.mpr
        exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans hiff }

private lemma condW_eq_prod_equiv {n : ℕ} (W : ℝ × ℝ → ℝ) (types : Fin n → ℝ)
    (G : SimpleGraph (Fin n)) :
    condW W types G =
      ∏ e : ↥(pairs n),
        if graphEquivPairs n G e then W (types e.1.1, types e.1.2)
        else 1 - W (types e.1.1, types e.1.2) := by
  unfold condW
  change (∏ e ∈ pairs n, if G.Adj e.1 e.2 then W (types e.1, types e.2) else 1 - W (types e.1, types e.2)) = _
  rw [← Finset.prod_coe_sort (pairs n)]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [graphEquivPairs, Equiv.coe_fn_mk, decide_eq_true_eq]

private lemma condW_nonneg {n : ℕ} {W : ℝ × ℝ → ℝ}
    (hW : ∀ z ∈ uSq, W z ∈ Set.Icc (0 : ℝ) 1)
    {types : Fin n → ℝ} (htypes : types ∈ cube n) (G : SimpleGraph (Fin n)) :
    0 ≤ condW W types G := by
  classical
  unfold condW
  refine Finset.prod_nonneg fun e _ => ?_
  have h1 : types e.1 ∈ uI := ⟨(htypes.1 e.1), (htypes.2 e.1)⟩
  have h2 : types e.2 ∈ uI := ⟨(htypes.1 e.2), (htypes.2 e.2)⟩
  have hmem := hW (types e.1, types e.2) ⟨h1, h2⟩
  split_ifs
  · exact hmem.1
  · linarith [hmem.2]

private lemma sum_condW_eq_one {n : ℕ} (W : ℝ × ℝ → ℝ) (types : Fin n → ℝ) :
    ∑ G : SimpleGraph (Fin n), condW W types G = 1 := by
  classical
  calc ∑ G : SimpleGraph (Fin n), condW W types G
      = ∑ G : SimpleGraph (Fin n), ∏ e : ↥(pairs n),
          if graphEquivPairs n G e then W (types e.1.1, types e.1.2)
          else 1 - W (types e.1.1, types e.1.2) := by
            refine Finset.sum_congr rfl fun G _ => condW_eq_prod_equiv W types G
    _ = ∑ f : ↥(pairs n) → Bool, ∏ e : ↥(pairs n),
          if f e then W (types e.1.1, types e.1.2)
          else 1 - W (types e.1.1, types e.1.2) :=
            Fintype.sum_equiv (graphEquivPairs n) _ _ (fun _ => rfl)
    _ = ∏ e : ↥(pairs n), ∑ b : Bool,
          if b then W (types e.1.1, types e.1.2)
          else 1 - W (types e.1.1, types e.1.2) :=
            (Fintype.prod_sum (fun (e : ↥(pairs n)) (b : Bool) =>
              if b then W (types e.1.1, types e.1.2) else 1 - W (types e.1.1, types e.1.2))).symm
    _ = ∏ _e : ↥(pairs n), (1 : ℝ) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            simp
    _ = 1 := by simp

private lemma condProb_le_one {n : ℕ} {W : ℝ × ℝ → ℝ}
    (hW : ∀ z ∈ uSq, W z ∈ Set.Icc (0 : ℝ) 1)
    {types : Fin n → ℝ} (htypes : types ∈ cube n)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    ∑ G ∈ Finset.univ.filter P, condW W types G ≤ 1 := by
  calc ∑ G ∈ Finset.univ.filter P, condW W types G
      ≤ ∑ G : SimpleGraph (Fin n), condW W types G :=
        Finset.sum_le_univ_sum_of_nonneg (fun G => condW_nonneg hW htypes G)
    _ = 1 := sum_condW_eq_one W types

/-!  Part 2: Exact Independence of Regularity Events with `|S1 ∩ S2| ≤ 1` -/

private def pairsIn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairs n).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

private lemma regOn_depends_only_on_pairsIn {n : ℕ} (S : Finset (Fin n)) (d : ℕ)
    {G₁ G₂ : SimpleGraph (Fin n)}
    (h : ∀ e ∈ pairsIn S, G₁.Adj e.1 e.2 ↔ G₂.Adj e.1 e.2) :
    regOn G₁ S d ↔ regOn G₂ S d := by
  have hAdj : ∀ u ∈ S, ∀ v ∈ S, G₁.Adj u v ↔ G₂.Adj u v := by
    intro u hu v hv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact h (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hu, hv⟩)
    · simp [SimpleGraph.irrefl]
    · rw [G₁.adj_comm, G₂.adj_comm]
      exact h (v, u) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hv, hu⟩)
  unfold regOn
  refine forall₂_congr fun v hv => ?_
  have hset : {u : Fin n | u ∈ S ∧ G₁.Adj v u} = {u : Fin n | u ∈ S ∧ G₂.Adj v u} := by
    ext u; exact and_congr_right fun hu => hAdj v hv u hu
  rw [hset]

private lemma disjoint_pairsIn_of_card_inter_le_one {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard : (S₁ ∩ S₂).card ≤ 1) : Disjoint (pairsIn S₁) (pairsIn S₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have hlt : e.1 < e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2
  have h1 : e.1 ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he1).2.1, (Finset.mem_filter.mp he2).2.1⟩
  have h2 : e.2 ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he1).2.2, (Finset.mem_filter.mp he2).2.2⟩
  have hsub : ({e.1, e.2} : Finset (Fin n)) ⊆ S₁ ∩ S₂ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact h1
    · rw [Finset.mem_singleton.mp hx2]; exact h2
  have h2card : 2 ≤ (S₁ ∩ S₂).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (ne_of_lt hlt)] at this
  omega

private lemma prob_sum_over_subset {n : ℕ} (W : ℝ × ℝ → ℝ) (types : Fin n → ℝ)
    (A : Finset (Fin n × Fin n)) (hA : A ⊆ pairs n)
    (P : SimpleGraph (Fin n) → Prop) [DecidablePred P]
    (P₀ : (↥A → Bool) → Prop) [DecidablePred P₀]
    (hP : ∀ G : SimpleGraph (Fin n), P G ↔ P₀ (fun e => graphEquivPairs n G ⟨e.1, hA e.2⟩)) :
    ∑ G ∈ Finset.univ.filter P, condW W types G =
      ∑ fA ∈ Finset.univ.filter P₀,
        ∏ e : ↥A, if fA e then W (types e.1.1, types e.1.2)
          else 1 - W (types e.1.1, types e.1.2) := by
  classical
  let w : (Fin n × Fin n) → Bool → ℝ := fun e b =>
    if b then W (types e.1, types e.2) else 1 - W (types e.1, types e.2)
  let B : Finset (Fin n × Fin n) := pairs n \ A
  let eSum : ↥A ⊕ ↥B ≃ ↥(pairs n) :=
    { toFun := fun x => Sum.elim (fun a => ⟨a.1, hA a.2⟩) (fun b => ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩) x
      invFun := fun e =>
        if h : e.1 ∈ A then Sum.inl ⟨e.1, h⟩
        else Sum.inr ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      left_inv := fun x => by
        cases x with
        | inl a => simp [a.2]
        | inr b => simp [(Finset.mem_sdiff.mp b.2).2]
      right_inv := fun e => by
        dsimp; split_ifs <;> rfl }
  let eSplit : (↥(pairs n) → Bool) ≃ (↥A → Bool) × (↥B → Bool) :=
    (Equiv.arrowCongr eSum (Equiv.refl Bool)).symm.trans (Equiv.sumArrowEquivProdArrow ↥A ↥B Bool)
  let eTotal : SimpleGraph (Fin n) ≃ (↥A → Bool) × (↥B → Bool) :=
    (graphEquivPairs n).trans eSplit
  have hprod : ∀ G : SimpleGraph (Fin n),
      condW W types G =
        (∏ a : ↥A, w a.1 ((eTotal G).1 a)) * (∏ b : ↥B, w b.1 ((eTotal G).2 b)) := by
    intro G
    rw [condW_eq_prod_equiv]
    rw [← Fintype.prod_equiv eSum (fun x => w (eSum x).1 (graphEquivPairs n G (eSum x)))
          (fun e => w e.1 (graphEquivPairs n G e)) (fun _ => rfl)]
    rw [Fintype.prod_sum_type]
    rfl
  have hP' : ∀ G : SimpleGraph (Fin n), P G ↔ P₀ (eTotal G).1 := by
    intro G
    rw [hP G]
    rfl
  calc ∑ G ∈ Finset.univ.filter P, condW W types G
      = ∑ G : SimpleGraph (Fin n), if P G then condW W types G else 0 := by
          rw [Finset.sum_filter]
    _ = ∑ G : SimpleGraph (Fin n),
          if P₀ (eTotal G).1 then
            (∏ a : ↥A, w a.1 ((eTotal G).1 a)) * (∏ b : ↥B, w b.1 ((eTotal G).2 b))
          else 0 := by
          refine Finset.sum_congr rfl fun G _ => if_congr (hP' G) (hprod G) rfl
    _ = ∑ fg : (↥A → Bool) × (↥B → Bool),
          if P₀ fg.1 then (∏ a : ↥A, w a.1 (fg.1 a)) * (∏ b : ↥B, w b.1 (fg.2 b)) else 0 :=
          Fintype.sum_equiv eTotal _ _ (fun _ => rfl)
    _ = ∑ fA : ↥A → Bool, ∑ fB : ↥B → Bool,
          if P₀ fA then (∏ a : ↥A, w a.1 (fA a)) * (∏ b : ↥B, w b.1 (fB b)) else 0 :=
          Fintype.sum_prod_type _
    _ = ∑ fA : ↥A → Bool,
          (if P₀ fA then ∏ a : ↥A, w a.1 (fA a) else 0) *
            (∑ fB : ↥B → Bool, ∏ b : ↥B, w b.1 (fB b)) := by
          refine Finset.sum_congr rfl fun fA _ => ?_
          split_ifs
          · rw [Finset.mul_sum]
          · simp
    _ = ∑ fA : ↥A → Bool, if P₀ fA then ∏ a : ↥A, w a.1 (fA a) else 0 := by
          have hB1 : ∑ fB : ↥B → Bool, ∏ b : ↥B, w b.1 (fB b) = 1 := by
            rw [← Fintype.prod_sum]
            refine Finset.prod_eq_one fun b _ => ?_
            simp [w]
          simp_rw [hB1, mul_one]
    _ = ∑ fA ∈ Finset.univ.filter P₀, ∏ a : ↥A, w a.1 (fA a) := by
          rw [Finset.sum_filter]

private lemma prob_reg_inter_of_card_inter_le_one {n : ℕ} (W : ℝ × ℝ → ℝ) (types : Fin n → ℝ)
    {S₁ S₂ : Finset (Fin n)} {d₁ d₂ : ℕ} (hcard : (S₁ ∩ S₂).card ≤ 1) :
    (∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
        (fun G => regOn G S₁ d₁ ∧ regOn G S₂ d₂), condW W types G) =
      (∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G S₁ d₁),
        condW W types G) *
      (∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G S₂ d₂),
        condW W types G) := by
  classical
  let A₁ := pairsIn S₁
  let A₂ := pairsIn S₂
  have hA₁ : A₁ ⊆ pairs n := Finset.filter_subset _ _
  have hA₂ : A₂ ⊆ pairs n := Finset.filter_subset _ _
  have hdisj : Disjoint A₁ A₂ := disjoint_pairsIn_of_card_inter_le_one hcard
  let A := A₁ ∪ A₂
  have hA : A ⊆ pairs n := Finset.union_subset hA₁ hA₂
  let extG : ∀ (B : Finset (Fin n × Fin n)), (B ⊆ pairs n) → (↥B → Bool) → SimpleGraph (Fin n) :=
    fun B _ f => (graphEquivPairs n).symm fun e => if h : e.1 ∈ B then f ⟨e.1, h⟩ else false
  let P₁ : (↥A₁ → Bool) → Prop := fun f => regOn (extG A₁ hA₁ f) S₁ d₁
  let P₂ : (↥A₂ → Bool) → Prop := fun f => regOn (extG A₂ hA₂ f) S₂ d₂
  have hP₁ : ∀ G, regOn G S₁ d₁ ↔ P₁ (fun e => graphEquivPairs n G ⟨e.1, hA₁ e.2⟩) := by
    intro G
    refine regOn_depends_only_on_pairsIn S₁ d₁ fun e he => ?_
    have he' : e ∈ pairs n := hA₁ he
    have h1 : graphEquivPairs n (extG A₁ hA₁ (fun e => graphEquivPairs n G ⟨e.1, hA₁ e.2⟩)) ⟨e, he'⟩ =
        graphEquivPairs n G ⟨e, he'⟩ := by
      dsimp only [extG]
      rw [Equiv.apply_symm_apply, dif_pos he]
    have h2 : decide ((extG A₁ hA₁ (fun e => graphEquivPairs n G ⟨e.1, hA₁ e.2⟩)).Adj e.1 e.2) =
        decide (G.Adj e.1 e.2) := h1
    exact ⟨fun h => of_decide_eq_true (h2.trans (decide_eq_true h)),
           fun h => of_decide_eq_true (h2.symm.trans (decide_eq_true h))⟩
  have hP₂ : ∀ G, regOn G S₂ d₂ ↔ P₂ (fun e => graphEquivPairs n G ⟨e.1, hA₂ e.2⟩) := by
    intro G
    refine regOn_depends_only_on_pairsIn S₂ d₂ fun e he => ?_
    have he' : e ∈ pairs n := hA₂ he
    have h1 : graphEquivPairs n (extG A₂ hA₂ (fun e => graphEquivPairs n G ⟨e.1, hA₂ e.2⟩)) ⟨e, he'⟩ =
        graphEquivPairs n G ⟨e, he'⟩ := by
      dsimp only [extG]
      rw [Equiv.apply_symm_apply, dif_pos he]
    have h2 : decide ((extG A₂ hA₂ (fun e => graphEquivPairs n G ⟨e.1, hA₂ e.2⟩)).Adj e.1 e.2) =
        decide (G.Adj e.1 e.2) := h1
    exact ⟨fun h => of_decide_eq_true (h2.trans (decide_eq_true h)),
           fun h => of_decide_eq_true (h2.symm.trans (decide_eq_true h))⟩
  let eU : ↥A₁ ⊕ ↥A₂ ≃ ↥A :=
    { toFun := Sum.elim (fun a => ⟨a.1, Finset.mem_union_left _ a.2⟩)
                        (fun b => ⟨b.1, Finset.mem_union_right _ b.2⟩)
      invFun := fun e =>
        if h : e.1 ∈ A₁ then Sum.inl ⟨e.1, h⟩
        else Sum.inr ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h⟩
      left_inv := fun x => by
        cases x with
        | inl a => simp [a.2]
        | inr b => simp [Finset.disjoint_right.mp hdisj b.2]
      right_inv := fun e => by
        dsimp; split_ifs <;> rfl }
  let eSplit : (↥A → Bool) ≃ (↥A₁ → Bool) × (↥A₂ → Bool) :=
    (Equiv.arrowCongr eU (Equiv.refl Bool)).symm.trans (Equiv.sumArrowEquivProdArrow ↥A₁ ↥A₂ Bool)
  let P₁₂ : (↥A → Bool) → Prop := fun f => P₁ (eSplit f).1 ∧ P₂ (eSplit f).2
  have hP₁₂ : ∀ G, (regOn G S₁ d₁ ∧ regOn G S₂ d₂) ↔
      P₁₂ (fun e => graphEquivPairs n G ⟨e.1, hA e.2⟩) := by
    intro G
    rw [hP₁ G, hP₂ G]
    rfl
  rw [prob_sum_over_subset W types A hA _ P₁₂ hP₁₂,
      prob_sum_over_subset W types A₁ hA₁ _ P₁ hP₁,
      prob_sum_over_subset W types A₂ hA₂ _ P₂ hP₂]
  let w : (Fin n × Fin n) → Bool → ℝ := fun e b =>
    if b then W (types e.1, types e.2) else 1 - W (types e.1, types e.2)
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  have hprod : ∀ f : ↥A → Bool,
      (∏ e : ↥A, w e.1 (f e)) =
        (∏ a : ↥A₁, w a.1 ((eSplit f).1 a)) * (∏ b : ↥A₂, w b.1 ((eSplit f).2 b)) := by
    intro f
    rw [← Fintype.prod_equiv eU (fun x => w (eU x).1 (f (eU x))) (fun e => w e.1 (f e)) (fun _ => rfl)]
    rw [Fintype.prod_sum_type]
    rfl
  calc ∑ f : ↥A → Bool, (if P₁₂ f then (∏ e : ↥A, w e.1 (f e)) else 0)
      = ∑ f : ↥A → Bool, (if P₁ (eSplit f).1 ∧ P₂ (eSplit f).2 then
          (∏ a : ↥A₁, w a.1 ((eSplit f).1 a)) * (∏ b : ↥A₂, w b.1 ((eSplit f).2 b)) else 0) := by
            refine Finset.sum_congr rfl fun f _ => by rw [hprod f]
    _ = ∑ fg : (↥A₁ → Bool) × (↥A₂ → Bool),
          (if P₁ fg.1 ∧ P₂ fg.2 then (∏ a : ↥A₁, w a.1 (fg.1 a)) * (∏ b : ↥A₂, w b.1 (fg.2 b)) else 0) :=
            Fintype.sum_equiv eSplit _ _ (fun _ => rfl)
    _ = ∑ f₁ : ↥A₁ → Bool, ∑ f₂ : ↥A₂ → Bool,
          (if P₁ f₁ then (∏ a : ↥A₁, w a.1 (f₁ a)) else 0) *
          (if P₂ f₂ then (∏ b : ↥A₂, w b.1 (f₂ b)) else 0) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun f₂ _ => ?_
            by_cases h1 : P₁ f₁ <;> by_cases h2 : P₂ f₂ <;> simp [h1, h2]
    _ = (∑ f₁ : ↥A₁ → Bool, (if P₁ f₁ then (∏ a : ↥A₁, w a.1 (f₁ a)) else 0)) *
        (∑ f₂ : ↥A₂ → Bool, (if P₂ f₂ then (∏ b : ↥A₂, w b.1 (f₂ b)) else 0)) := by
            rw [Finset.sum_mul_sum]

/-!  Part 3: Weighted Paley-Zygmund Overlap-Ratio Theorem on `SimpleGraph (Fin n)` -/

private lemma paley_zygmund_overlap_bound {n : ℕ} {W : ℝ × ℝ → ℝ}
    (hW : ∀ z ∈ uSq, W z ∈ Set.Icc (0 : ℝ) 1)
    {types : Fin n → ℝ} (htypes : types ∈ cube n)
    {t δ : ℝ} (hδ : 0 ≤ δ)
    (F : Finset (Finset (Fin n) × ℕ)) (w : Finset (Fin n) × ℕ → ℝ)
    (hsize : ∀ x ∈ F, t ≤ (x.1.card : ℝ))
    (hw : ∀ x ∈ F, 0 ≤ w x)
    (hμ : 0 < ∑ x ∈ F, w x *
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G x.1 x.2),
        condW W types G)
    (hoverlap : (∑ x ∈ F, ∑ y ∈ F,
      if 2 ≤ (x.1 ∩ y.1).card then
        w x * w y *
          ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
              (fun G => regOn G x.1 x.2 ∧ regOn G y.1 y.2), condW W types G
      else 0) ≤
      δ * (∑ x ∈ F, w x *
        ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G x.1 x.2),
          condW W types G) ^ 2) :
    1 / (1 + δ) ≤
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t),
        condW W types G := by
  classical
  let Z : SimpleGraph (Fin n) → ℝ := fun G =>
    ∑ x ∈ F, if regOn G x.1 x.2 then w x else 0
  let μ : ℝ := ∑ x ∈ F, w x *
    ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G x.1 x.2),
      condW W types G
  let GoodG : Finset (SimpleGraph (Fin n)) :=
    (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t)
  have hZ_zero : ∀ G : SimpleGraph (Fin n), G ∉ GoodG → Z G = 0 := by
    intro G hG
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [if_neg]
    intro hreg
    apply hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, hsize x hx, x.2, hreg⟩
  have hEZ : ∑ G ∈ GoodG, condW W types G * Z G = μ := by
    have hfull : ∑ G : SimpleGraph (Fin n), condW W types G * Z G =
        ∑ G ∈ GoodG, condW W types G * Z G := by
      rw [← Finset.sum_subset (Finset.subset_univ GoodG)]
      intro G _ hG
      rw [hZ_zero G hG, mul_zero]
    rw [← hfull]
    calc ∑ G : SimpleGraph (Fin n), condW W types G * Z G
        = ∑ G : SimpleGraph (Fin n), ∑ x ∈ F,
            if regOn G x.1 x.2 then w x * condW W types G else 0 := by
              refine Finset.sum_congr rfl fun G _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = ∑ x ∈ F, ∑ G : SimpleGraph (Fin n),
            if regOn G x.1 x.2 then w x * condW W types G else 0 := Finset.sum_comm
      _ = μ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hEZ2 : ∑ G : SimpleGraph (Fin n), condW W types G * (Z G) ^ 2 ≤ (1 + δ) * μ ^ 2 := by
    have hexpand : ∑ G : SimpleGraph (Fin n), condW W types G * (Z G) ^ 2 =
        ∑ x ∈ F, ∑ y ∈ F, w x * w y *
          ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
              (fun G => regOn G x.1 x.2 ∧ regOn G y.1 y.2), condW W types G := by
      calc ∑ G : SimpleGraph (Fin n), condW W types G * (Z G) ^ 2
          = ∑ G : SimpleGraph (Fin n), ∑ x ∈ F, ∑ y ∈ F,
              if regOn G x.1 x.2 ∧ regOn G y.1 y.2 then w x * w y * condW W types G else 0 := by
                refine Finset.sum_congr rfl fun G _ => ?_
                rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                by_cases h1 : regOn G x.1 x.2 <;> by_cases h2 : regOn G y.1 y.2 <;> simp [h1, h2]; ring
        _ = ∑ x ∈ F, ∑ G : SimpleGraph (Fin n), ∑ y ∈ F,
              if regOn G x.1 x.2 ∧ regOn G y.1 y.2 then w x * w y * condW W types G else 0 :=
                Finset.sum_comm
        _ = ∑ x ∈ F, ∑ y ∈ F, ∑ G : SimpleGraph (Fin n),
              if regOn G x.1 x.2 ∧ regOn G y.1 y.2 then w x * w y * condW W types G else 0 := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hexpand]
    let p1 : Finset (Fin n) × ℕ → ℝ := fun x =>
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G x.1 x.2),
        condW W types G
    let p2 : Finset (Fin n) × ℕ → Finset (Fin n) × ℕ → ℝ := fun x y =>
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
          (fun G => regOn G x.1 x.2 ∧ regOn G y.1 y.2), condW W types G
    have hsplit : ∑ x ∈ F, ∑ y ∈ F, w x * w y * p2 x y =
        (∑ x ∈ F, ∑ y ∈ F, if 2 ≤ (x.1 ∩ y.1).card then 0 else w x * w y * p2 x y) +
        (∑ x ∈ F, ∑ y ∈ F, if 2 ≤ (x.1 ∩ y.1).card then w x * w y * p2 x y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hdisj_le : (∑ x ∈ F, ∑ y ∈ F, if 2 ≤ (x.1 ∩ y.1).card then 0 else w x * w y * p2 x y) ≤ μ ^ 2 := by
      have hμ2 : μ ^ 2 = ∑ x ∈ F, ∑ y ∈ F, w x * w y * (p1 x * p1 y) := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hμ2]
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      split_ifs with h2
      · have hp1x : 0 ≤ p1 x := Finset.sum_nonneg fun G _ => condW_nonneg hW htypes G
        have hp1y : 0 ≤ p1 y := Finset.sum_nonneg fun G _ => condW_nonneg hW htypes G
        exact mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (mul_nonneg hp1x hp1y)
      · have hle1 : (x.1 ∩ y.1).card ≤ 1 := by omega
        dsimp only [p2, p1]
        rw [prob_reg_inter_of_card_inter_le_one W types hle1]
    have hov' : (∑ x ∈ F, ∑ y ∈ F, if 2 ≤ (x.1 ∩ y.1).card then w x * w y * p2 x y else 0) ≤
        δ * μ ^ 2 := hoverlap
    rw [hsplit]
    linarith [hdisj_le, hov']
  -- Cauchy-Schwarz on GoodG
  have hCS : μ ^ 2 ≤ (∑ G ∈ GoodG, condW W types G) * (∑ G ∈ GoodG, condW W types G * (Z G) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq GoodG
      (fun G => Real.sqrt (condW W types G))
      (fun G => Real.sqrt (condW W types G) * Z G)
    have hlhs : ∑ G ∈ GoodG, Real.sqrt (condW W types G) * (Real.sqrt (condW W types G) * Z G) = μ := by
      rw [← hEZ]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (condW_nonneg hW htypes G)]
    have hr1 : ∑ G ∈ GoodG, (Real.sqrt (condW W types G)) ^ 2 = ∑ G ∈ GoodG, condW W types G :=
      Finset.sum_congr rfl fun G _ => Real.sq_sqrt (condW_nonneg hW htypes G)
    have hr2 : ∑ G ∈ GoodG, (Real.sqrt (condW W types G) * Z G) ^ 2 =
        ∑ G ∈ GoodG, condW W types G * (Z G) ^ 2 := by
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [mul_pow, Real.sq_sqrt (condW_nonneg hW htypes G)]
    rwa [hlhs, hr1, hr2] at h1
  have hGood_le : ∑ G ∈ GoodG, condW W types G * (Z G) ^ 2 ≤
      ∑ G : SimpleGraph (Fin n), condW W types G * (Z G) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun G => mul_nonneg (condW_nonneg hW htypes G) (sq_nonneg _)
  have hP_nn : 0 ≤ ∑ G ∈ GoodG, condW W types G :=
    Finset.sum_nonneg fun G _ => condW_nonneg hW htypes G
  have hμ2_le : μ ^ 2 ≤ (∑ G ∈ GoodG, condW W types G) * ((1 + δ) * μ ^ 2) :=
    le_trans hCS (mul_le_mul_of_nonneg_left (le_trans hGood_le hEZ2) hP_nn)
  have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h1_le : 1 ≤ (∑ G ∈ GoodG, condW W types G) * (1 + δ) := by
    have hmul : 1 * μ ^ 2 ≤ ((∑ G ∈ GoodG, condW W types G) * (1 + δ)) * μ ^ 2 := by
      linarith [hμ2_le]
    exact le_of_mul_le_mul_right hmul hμ2_pos
  rw [div_le_iff₀ h1δ_pos]
  exact h1_le

/-!  Part 4: Exact Chebyshev Histogram Concentration on `[0, 1]^n` -/

private lemma volume_cube_eq_one (n : ℕ) : volume (cube n) = 1 := by
  have hpi : cube n = Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1) := rfl
  rw [hpi, Real.volume_Icc_pi]
  simp

private lemma integral_cube_prod {n : ℕ} (f : Fin n → ℝ → ℝ) :
    ∫ types in cube n, ∏ i : Fin n, f i (types i) =
      ∏ i : Fin n, ∫ x in uI, f i x := by
  have hcube : cube n = Set.univ.pi (fun _ : Fin n => uI) := by
    ext x
    simp [cube, uI, Pi.le_def]
  have hind : ∀ types : Fin n → ℝ,
      (cube n).indicator (fun t => ∏ i : Fin n, f i (t i)) types =
        ∏ i : Fin n, uI.indicator (f i) (types i) := by
    intro types
    by_cases h : types ∈ cube n
    · rw [Set.indicator_of_mem h]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : types i ∈ uI := ⟨h.1 i, h.2 i⟩
      rw [Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem h]
      rw [hcube, Set.mem_univ_pi] at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))
  have hmeas : MeasurableSet (cube n) := isClosed_Icc.measurableSet
  have huI_meas : MeasurableSet uI := isClosed_Icc.measurableSet
  rw [← MeasureTheory.integral_indicator hmeas]
  simp_rw [hind]
  change (∫ types : Fin n → ℝ, ∏ i : Fin n, uI.indicator (f i) (types i) ∂(Measure.pi fun _ => volume)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_indicator huI_meas]

private lemma volume_balanced_types_ge (n M : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    let Bal : Set (Fin n → ℝ) :=
      {types ∈ cube n | ∀ r : Fin M,
        |((Finset.univ.filter fun i : Fin n =>
            types i ∈ Set.Ico ((r.1 : ℝ) / M) (((r.1 + 1 : ℕ) : ℝ) / M)).card : ℝ) -
          (n : ℝ) / M| ≤ η * n}
    MeasurableSet Bal ∧
    1 - (M : ℝ) / (4 * η ^ 2 * (n : ℝ)) ≤ (volume Bal).toReal := by
  classical
  intro Bal
  let bin : Fin M → Set ℝ := fun r => Set.Ico ((r.1 : ℝ) / M) (((r.1 + 1 : ℕ) : ℝ) / M)
  let ind : Fin M → ℝ → ℝ := fun r x => if x ∈ bin r then 1 else 0
  let centered : Fin M → ℝ → ℝ := fun r x => ind r x - 1 / (M : ℝ)
  let cnt : Fin M → (Fin n → ℝ) → ℝ := fun r types => ∑ i : Fin n, centered r (types i)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcnt_eq : ∀ (r : Fin M) (types : Fin n → ℝ),
      cnt r types =
        ((Finset.univ.filter fun i : Fin n => types i ∈ bin r).card : ℝ) - (n : ℝ) / M := by
    intro r types
    simp only [cnt, centered, ind, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_boole]
    ring
  have hbin_sub : ∀ r : Fin M, bin r ⊆ uI := by
    intro r x hx
    have hr1 : (r.1 : ℝ) / M ≥ 0 := div_nonneg (Nat.cast_nonneg _) hM_pos.le
    have hr2 : ((r.1 + 1 : ℕ) : ℝ) / M ≤ 1 := by
      rw [div_le_one hM_pos]
      exact_mod_cast (show r.1 + 1 ≤ M by omega)
    exact ⟨le_trans hr1 hx.1, le_trans hx.2.le hr2⟩
  have hind_meas : ∀ r : Fin M, Measurable (ind r) := fun r =>
    Measurable.ite measurableSet_Ico measurable_const measurable_const
  have hcnt_meas : ∀ r : Fin M, Measurable (cnt r) := fun r =>
    Finset.measurable_sum _ fun i _ =>
      ((hind_meas r).comp (measurable_pi_apply i)).sub measurable_const
  let Bad : Fin M → Set (Fin n → ℝ) := fun r =>
    {types ∈ cube n | η * n < |cnt r types|}
  have hBad_meas : ∀ r : Fin M, MeasurableSet (Bad r) := fun r =>
    isClosed_Icc.measurableSet.inter
      (measurableSet_lt measurable_const (hcnt_meas r).abs)
  have hBal_eq : Bal = cube n \ ⋃ r : Fin M, Bad r := by
    ext types
    simp only [Bal, Bad, Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and,
      not_lt]
    constructor
    · rintro ⟨hc, hball⟩
      refine ⟨hc, fun r _ => ?_⟩
      rw [hcnt_eq r types]
      exact hball r
    · rintro ⟨hc, hball⟩
      refine ⟨hc, fun r => ?_⟩
      rw [← hcnt_eq r types]
      exact hball r hc
  have hBal_meas : MeasurableSet Bal := by
    rw [hBal_eq]
    exact isClosed_Icc.measurableSet.diff (MeasurableSet.iUnion hBad_meas)
  -- 1D integrals on uI
  have hint_ind : ∀ r : Fin M, ∫ x in uI, ind r x = 1 / (M : ℝ) := by
    intro r
    have h1 : ∀ x, ind r x = (bin r).indicator (fun _ => (1 : ℝ)) x := fun x => by
      simp [ind, Set.indicator]
    simp_rw [h1]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ico,
        Set.inter_eq_right.mpr (hbin_sub r), MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal]
    · push_cast; field_simp [hM_pos.ne']; ring
    · have : (r.1 : ℝ) / M ≤ ((r.1 + 1 : ℕ) : ℝ) / M := by
        apply div_le_div_of_nonneg_right _ hM_pos.le
        exact_mod_cast Nat.le_succ r.1
      linarith
  have hint_one : ∫ _x in uI, (1 : ℝ) = 1 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    simp only [uI, Real.volume_Icc]
    norm_num
  have huI_fin : volume uI ≠ ⊤ := by simp [uI, Real.volume_Icc]
  have hint_cent : ∀ r : Fin M, ∫ x in uI, centered r x = 0 := by
    intro r
    have hint1 : IntegrableOn (ind r) uI volume :=
      (integrableOn_const (C := (1 : ℝ)) huI_fin).mono' (hind_meas r).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by dsimp [ind]; split_ifs <;> norm_num)
    have hint2 : IntegrableOn (fun _ : ℝ => 1 / (M : ℝ)) uI volume :=
      integrableOn_const huI_fin
    change ∫ x in uI, (ind r x - 1 / (M : ℝ)) = 0
    rw [MeasureTheory.integral_sub hint1 hint2, hint_ind r,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    simp only [uI, Real.volume_Icc]
    norm_num
  have hint_cent_sq : ∀ r : Fin M, ∫ x in uI, (centered r x) ^ 2 ≤ 1 / 4 := by
    intro r
    have hsq : ∀ x, (centered r x) ^ 2 = (1 - 2 / (M : ℝ)) * ind r x + (1 / (M : ℝ)) ^ 2 := by
      intro x
      dsimp [centered, ind]
      split_ifs <;> ring
    simp_rw [hsq]
    have hint1 : IntegrableOn (fun x => (1 - 2 / (M : ℝ)) * ind r x) uI volume := by
      have hi : IntegrableOn (ind r) uI volume :=
        (integrableOn_const (C := (1 : ℝ)) huI_fin).mono' (hind_meas r).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by dsimp [ind]; split_ifs <;> norm_num)
      exact hi.const_mul _
    have hint2 : IntegrableOn (fun _ : ℝ => (1 / (M : ℝ)) ^ 2) uI volume :=
      integrableOn_const huI_fin
    rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul, hint_ind r,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    simp only [uI, Real.volume_Icc]
    have hval : (1 - 2 / (M : ℝ)) * (1 / (M : ℝ)) + (ENNReal.ofReal (1 - 0)).toReal * (1 / (M : ℝ)) ^ 2 =
        (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) := by
      norm_num; ring
    rw [hval]
    nlinarith [sq_nonneg (1 / (M : ℝ) - 1 / 2)]
  -- Bound volume (Bad r) via Markov on ∫_{cube n} (cnt r)^2
  have hBad_bound : ∀ r : Fin M, volume (Bad r) ≤ ENNReal.ofReal (1 / (4 * η ^ 2 * (n : ℝ))) := by
    intro r
    have hcube_fin : volume (cube n) ≠ ⊤ := by rw [volume_cube_eq_one]; exact ENNReal.one_ne_top
    have hcent_bdd : ∀ x, |centered r x| ≤ 1 := by
      intro x
      dsimp [centered, ind]
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hinv_le : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; exact hM1
      have hinv_nn : 0 ≤ 1 / (M : ℝ) := div_nonneg zero_le_one hM_pos.le
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hterm_int : ∀ i j : Fin n,
        IntegrableOn (fun types : Fin n → ℝ => centered r (types i) * centered r (types j))
          (cube n) volume := by
      intro i j
      refine (integrableOn_const (C := (1 : ℝ)) hcube_fin).mono'
        ((((hind_meas r).comp (measurable_pi_apply i)).sub measurable_const).mul
         (((hind_meas r).comp (measurable_pi_apply j)).sub measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun types => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hcent_bdd (types i), hcent_bdd (types j), abs_nonneg (centered r (types i)),
        abs_nonneg (centered r (types j))]
    have hint_sq : ∫ types in cube n, (cnt r types) ^ 2 ≤ (n : ℝ) / 4 := by
      have hexp : ∀ types : Fin n → ℝ,
          (cnt r types) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, centered r (types i) * centered r (types j) := by
        intro types; simp [cnt, sq, Finset.sum_mul_sum]
      simp_rw [hexp]
      rw [MeasureTheory.integral_finsetSum _ fun i _ =>
            MeasureTheory.integrable_finsetSum _ fun j _ => hterm_int i j]
      have hinner : ∀ i : Fin n,
          ∫ types in cube n, ∑ j : Fin n, centered r (types i) * centered r (types j) =
            ∫ x in uI, (centered r x) ^ 2 := by
        intro i
        rw [MeasureTheory.integral_finsetSum _ fun j _ => hterm_int i j]
        rw [Finset.sum_eq_single i]
        · let g1 : Fin n → ℝ → ℝ := fun k x => if k = i then (centered r x) ^ 2 else 1
          have hprod_i : (fun types : Fin n → ℝ => centered r (types i) * centered r (types i)) =
              (fun types : Fin n → ℝ => ∏ k : Fin n, g1 k (types k)) := by
            funext types
            dsimp only [g1]
            rw [Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), sq]
          rw [hprod_i, integral_cube_prod g1]
          rw [Finset.prod_eq_single i]
          · simp [g1]
          · intro k _ hki; simp [g1, hki, hint_one]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        · intro j _ hji
          let g2 : Fin n → ℝ → ℝ := fun k x =>
            if k = i then centered r x else if k = j then centered r x else 1
          have hprod_ij : (fun types : Fin n → ℝ => centered r (types i) * centered r (types j)) =
              (fun types : Fin n → ℝ => ∏ k : Fin n, g2 k (types k)) := by
            funext types
            dsimp only [g2]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
            congr 1
            rw [Finset.prod_eq_single j]
            · simp [hji]
            · intro k hk hkj
              have hki : k ≠ i := (Finset.mem_erase.mp hk).1
              simp [hki, hkj]
            · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hnot
          rw [hprod_ij, integral_cube_prod g2]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g2, hint_cent r])
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      simp_rw [hinner]
      calc ∑ _i : Fin n, ∫ x in uI, (centered r x) ^ 2
          ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun _ _ => hint_cent_sq r
        _ = (n : ℝ) / 4 := by simp; ring
    have hBad_sub : Bad r ⊆ cube n := fun _ hx => hx.1
    have hBad_fin : volume (Bad r) ≠ ⊤ := ne_top_of_le_ne_top hcube_fin (measure_mono hBad_sub)
    have hcnt2_int : IntegrableOn (fun types => (cnt r types) ^ 2) (cube n) volume := by
      have hexp : (fun types : Fin n → ℝ => (cnt r types) ^ 2) =
          fun types => ∑ i : Fin n, ∑ j : Fin n, centered r (types i) * centered r (types j) := by
        funext types; simp [cnt, sq, Finset.sum_mul_sum]
      rw [hexp]
      exact MeasureTheory.integrable_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ => hterm_int i j
    have hmarkov : (η * n) ^ 2 * (volume (Bad r)).toReal ≤ (n : ℝ) / 4 := by
      calc (η * n) ^ 2 * (volume (Bad r)).toReal
          = ∫ _types in Bad r, (η * n) ^ 2 := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        _ ≤ ∫ types in Bad r, (cnt r types) ^ 2 := by
              refine MeasureTheory.setIntegral_mono_on (integrableOn_const hBad_fin)
                (hcnt2_int.mono_set hBad_sub) (hBad_meas r) fun types ht => ?_
              have hlt : η * n < |cnt r types| := ht.2
              have hnn : 0 ≤ η * n := by positivity
              have h1 : (η * n) ^ 2 ≤ |cnt r types| ^ 2 := by nlinarith
              simpa [sq_abs] using h1
        _ ≤ ∫ types in cube n, (cnt r types) ^ 2 :=
              MeasureTheory.setIntegral_mono_set hcnt2_int
                (Filter.Eventually.of_forall fun types => sq_nonneg _) hBad_sub.eventuallyLE
        _ ≤ (n : ℝ) / 4 := hint_sq
    have htoReal : (volume (Bad r)).toReal ≤ 1 / (4 * η ^ 2 * (n : ℝ)) := by
      have hden_pos : 0 < (η * n) ^ 2 := by positivity
      have h4_pos : 0 < 4 * η ^ 2 * (n : ℝ) := by positivity
      rw [le_div_iff₀ h4_pos]
      nlinarith
    rw [← ENNReal.ofReal_toReal hBad_fin]
    exact ENNReal.ofReal_le_ofReal htoReal
  have hunion_le : volume (⋃ r : Fin M, Bad r) ≤ ENNReal.ofReal ((M : ℝ) / (4 * η ^ 2 * (n : ℝ))) := by
    calc volume (⋃ r : Fin M, Bad r)
        ≤ ∑ r : Fin M, volume (Bad r) := measure_iUnion_fintype_le volume Bad
      _ ≤ ∑ _r : Fin M, ENNReal.ofReal (1 / (4 * η ^ 2 * (n : ℝ))) :=
            Finset.sum_le_sum fun r _ => hBad_bound r
      _ = ENNReal.ofReal ((M : ℝ) / (4 * η ^ 2 * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
            congr 1; ring
  have hBal_vol : 1 - (M : ℝ) / (4 * η ^ 2 * (n : ℝ)) ≤ (volume Bal).toReal := by
    have hcube_le : volume (cube n) ≤ volume Bal + volume (⋃ r : Fin M, Bad r) := by
      calc volume (cube n)
          ≤ volume (Bal ∪ ⋃ r : Fin M, Bad r) := by
              refine measure_mono fun x hx => ?_
              by_cases hU : x ∈ ⋃ r : Fin M, Bad r
              · exact Or.inr hU
              · exact Or.inl (by rw [hBal_eq]; exact ⟨hx, hU⟩)
        _ ≤ volume Bal + volume (⋃ r : Fin M, Bad r) := measure_union_le _ _
    have hBal_fin : volume Bal ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [volume_cube_eq_one]; exact ENNReal.one_ne_top)
        (measure_mono (fun _ hx => hx.1))
    have hU_fin : volume (⋃ r : Fin M, Bad r) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hunion_le
    have htoReal_le := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hBal_fin, hU_fin⟩) hcube_le
    rw [volume_cube_eq_one, ENNReal.toReal_one, ENNReal.toReal_add hBal_fin hU_fin] at htoReal_le
    have hU_toReal : (volume (⋃ r : Fin M, Bad r)).toReal ≤ (M : ℝ) / (4 * η ^ 2 * (n : ℝ)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  exact ⟨hBal_meas, hBal_vol⟩

/-!  Part 5: Continuity, Integrability, `ε ≥ √(2e)` Discharge, and `Tendsto` Assembly -/

private lemma goodProb_integrable_and_le_one {n : ℕ} {W : ℝ × ℝ → ℝ}
    (hW : ∀ z ∈ uSq, W z ∈ Set.Icc (0 : ℝ) 1)
    {K : NNReal} (hLip : LipschitzOnWith K W uSq) (t : ℝ) :
    IntegrableOn (fun types : Fin n → ℝ =>
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t),
        condW W types G) (cube n) volume ∧
    goodProb W n t ≤ 1 := by
  classical
  have hW_cont : ContinuousOn W uSq := hLip.continuousOn
  have hcw_cont : ∀ G : SimpleGraph (Fin n), ContinuousOn (fun types => condW W types G) (cube n) := by
    intro G
    unfold condW
    refine continuousOn_finsetProd _ fun e _ => ?_
    have hpair : ContinuousOn (fun types : Fin n → ℝ => (types e.1, types e.2)) (cube n) :=
      ((continuous_apply e.1).prodMk (continuous_apply e.2)).continuousOn
    have hmaps : Set.MapsTo (fun types : Fin n → ℝ => (types e.1, types e.2)) (cube n) uSq :=
      fun types ht => ⟨⟨ht.1 e.1, ht.2 e.1⟩, ⟨ht.1 e.2, ht.2 e.2⟩⟩
    have hcomp := hW_cont.comp hpair hmaps
    split_ifs
    · exact hcomp
    · exact continuousOn_const.sub hcomp
  have hsum_cont : ContinuousOn (fun types : Fin n → ℝ =>
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t),
        condW W types G) (cube n) :=
    continuousOn_finsetSum _ fun G _ => hcw_cont G
  have hcompact : IsCompact (cube n) := isCompact_Icc
  have hint : IntegrableOn (fun types : Fin n → ℝ =>
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t),
        condW W types G) (cube n) volume :=
    hsum_cont.integrableOn_compact hcompact
  have hle : goodProb W n t ≤ 1 := by
    unfold goodProb
    calc ∫ types in cube n,
          ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t),
            condW W types G
        ≤ ∫ _types in cube n, (1 : ℝ) := by
            refine MeasureTheory.setIntegral_mono_on hint
              (integrableOn_const (by rw [volume_cube_eq_one]; exact ENNReal.one_ne_top))
              isClosed_Icc.measurableSet fun types ht => condProb_le_one hW ht _
      _ = 1 := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
                volume_cube_eq_one, ENNReal.toReal_one]
  exact ⟨hint, hle⟩

private lemma goodProb_eq_one_of_le_one {n : ℕ} (hn : 1 ≤ n) {W : ℝ × ℝ → ℝ}
    {t : ℝ} (ht : t ≤ 1) : goodProb W n t = 1 := by
  have hall : ∀ G : SimpleGraph (Fin n), hasReg G t := by
    intro G
    let v0 : Fin n := ⟨0, by omega⟩
    refine ⟨{v0}, by simpa using ht, 0, ?_⟩
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    have hempty : {u : Fin n | u ∈ ({v0} : Finset (Fin n)) ∧ G.Adj v0 u} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact G.loopless.irrefl v0
    rw [hempty, Set.ncard_empty]
  unfold goodProb
  have hfilt : (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t) =
      Finset.univ := Finset.filter_true_of_mem fun G _ => hall G
  simp_rw [hfilt, sum_condW_eq_one]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  change (volume (cube n)).toReal = 1
  rw [volume_cube_eq_one, ENNReal.toReal_one]

private lemma tendsto_of_overlap_hypothesis {W : ℝ × ℝ → ℝ} {p₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1 / 2)
    (hW_mem : ∀ z ∈ uSq, W z ∈ Set.Icc p₀ (1 - p₀))
    {K : NNReal} (hLip : LipschitzOnWith K W uSq)
    {ε : ℝ} (_hε : 0 < ε) (_hε_lt : ε < Real.sqrt (2 * Real.exp 1))
    (hoverlap_hyp : ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ (M : ℕ) (η : ℝ), 1 ≤ M ∧ 0 < η ∧ (M : ℝ) / (4 * η ^ 2 * (n : ℝ)) ≤ δ ∧
          ∀ types : Fin n → ℝ,
            (∀ i, types i ∈ uI) →
            (∀ r : Fin M,
              |((Finset.univ.filter fun i : Fin n =>
                  types i ∈ Set.Ico ((r.1 : ℝ) / M) (((r.1 + 1 : ℕ) : ℝ) / M)).card : ℝ) -
                (n : ℝ) / M| ≤ η * n) →
            ∃ (F : Finset (Finset (Fin n) × ℕ)) (w : Finset (Fin n) × ℕ → ℝ),
              (∀ x ∈ F, ((Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt (n : ℝ)) ≤ (x.1.card : ℝ)) ∧
              (∀ x ∈ F, 0 ≤ w x) ∧
              let μ : ℝ := ∑ x ∈ F, w x *
                ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G x.1 x.2),
                  condW W types G
              0 < μ ∧
              (∑ x ∈ F, ∑ y ∈ F,
                if 2 ≤ (x.1 ∩ y.1).card then
                  w x * w y *
                    ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
                        (fun G => regOn G x.1 x.2 ∧ regOn G y.1 y.2), condW W types G
                else 0) ≤ δ * μ ^ 2) :
    Tendsto (fun n : ℕ =>
      goodProb W n ((Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt (n : ℝ)))
      atTop (𝓝 1) := by
  classical
  have hW01 : ∀ z ∈ uSq, W z ∈ Set.Icc (0 : ℝ) 1 := fun z hz =>
    ⟨le_trans hp0.le (hW_mem z hz).1, le_trans (hW_mem z hz).2 (by linarith)⟩
  rw [Metric.tendsto_atTop]
  intro γ hγ
  let δ : ℝ := min (γ / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_γ : δ ≤ γ / 4 := min_le_left _ _
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨N, hN⟩ := hoverlap_hyp δ hδ_pos
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  obtain ⟨M, η, hM, hη, hratio, htypes_hyp⟩ := hN n hnN
  set t : ℝ := (Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt (n : ℝ)
  obtain ⟨hint, hle1⟩ := goodProb_integrable_and_le_one (n := n) hW01 hLip t
  obtain ⟨hBal_meas, hBal_vol⟩ := volume_balanced_types_ge n M hM hn1 hη
  let Bal : Set (Fin n → ℝ) :=
    {types ∈ cube n | ∀ r : Fin M,
      |((Finset.univ.filter fun i : Fin n =>
          types i ∈ Set.Ico ((r.1 : ℝ) / M) (((r.1 + 1 : ℕ) : ℝ) / M)).card : ℝ) -
        (n : ℝ) / M| ≤ η * n}
  have hBal_sub : Bal ⊆ cube n := fun _ hx => hx.1
  have hBal_fin : volume Bal ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_cube_eq_one]; exact ENNReal.one_ne_top) (measure_mono hBal_sub)
  have hgood_ge : (1 / (1 + δ)) * (1 - δ) ≤ goodProb W n t := by
    have hpt : ∀ types ∈ Bal, 1 / (1 + δ) ≤
        ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t),
          condW W types G := by
      intro types ht
      have htI : ∀ i, types i ∈ uI := fun i => ⟨ht.1.1 i, ht.1.2 i⟩
      obtain ⟨F, w, hsize, hw, hμ, hov⟩ := htypes_hyp types htI ht.2
      exact paley_zygmund_overlap_bound hW01 ht.1 hδ_pos.le F w hsize hw hμ hov
    have hvol_ge : 1 - δ ≤ (volume Bal).toReal := by linarith
    have h1δ_pos : 0 < 1 + δ := by linarith
    calc (1 / (1 + δ)) * (1 - δ)
        ≤ (1 / (1 + δ)) * (volume Bal).toReal :=
            mul_le_mul_of_nonneg_left hvol_ge (by positivity)
      _ = ∫ _types in Bal, (1 / (1 + δ)) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ ∫ types in Bal,
            ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t),
              condW W types G :=
            MeasureTheory.setIntegral_mono_on (integrableOn_const hBal_fin)
              (hint.mono_set hBal_sub) hBal_meas hpt
      _ ≤ ∫ types in cube n,
            ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => hasReg G t),
              condW W types G :=
            MeasureTheory.setIntegral_mono_set hint
              (MeasureTheory.ae_restrict_of_forall_mem isClosed_Icc.measurableSet fun types hc =>
                Finset.sum_nonneg fun G _ => condW_nonneg hW01 hc G)
              hBal_sub.eventuallyLE
      _ = goodProb W n t := rfl
  rw [Real.dist_eq, abs_lt]
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hgap : 1 - γ < (1 / (1 + δ)) * (1 - δ) := by
    have : 1 - 2 * δ ≤ (1 / (1 + δ)) * (1 - δ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ h1δ_pos]
      nlinarith
    linarith
  exact ⟨by linarith, by linarith⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_08169.main := by
  classical
  intro h1 h2 W p₀ hp0 hp1 hW_mem hW_sym ⟨K, hLip⟩ hW_nc ε hε
  by_cases hε_lt : ε < Real.sqrt (2 * Real.exp 1)
  · have hbridge : ∀ (hyp : ∀ δ : ℝ, 0 < δ →
        ∃ N : ℕ, ∀ n ≥ N, ∃ M : ℕ, 1 ≤ M ∧ ∃ η : ℝ, 0 < η ∧ (M : ℝ) / (4 * η ^ 2 * n) ≤ δ ∧
          ∀ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
            (∀ r : Fin M, |((Finset.univ.filter fun i : Fin n =>
              t i ∈ Set.Ico ((r.1 : ℝ) / M) (((r.1 + 1 : ℕ) : ℝ) / M)).card : ℝ) -
              (n : ℝ) / M| ≤ η * n) →
            let P (q : SimpleGraph (Fin n) → Prop) : ℝ :=
              ∑ G ∈ Finset.univ.filter q,
                ∏ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2),
                  if G.Adj e.1 e.2 then W (t e.1, t e.2) else 1 - W (t e.1, t e.2)
            let reg (G : SimpleGraph (Fin n)) (x : Finset (Fin n) × ℕ) : Prop :=
              ∀ v ∈ x.1, {u : Fin n | u ∈ x.1 ∧ G.Adj v u}.ncard = x.2
            ∃ (F : Finset (Finset (Fin n) × ℕ)) (w : Finset (Fin n) × ℕ → ℝ),
              (∀ x ∈ F, (Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt n ≤ x.1.card ∧ 0 ≤ w x) ∧
              let μ := ∑ x ∈ F, w x * P (fun G => reg G x)
              0 < μ ∧ (∑ x ∈ F, ∑ y ∈ F, if 2 ≤ (x.1 ∩ y.1).card then
                w x * w y * P (fun G => reg G x ∧ reg G y) else 0) ≤ δ * μ ^ 2),
        Tendsto (fun n : ℕ =>
          goodProb W n ((Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt (n : ℝ)))
          atTop (𝓝 1) := by
      intro hyp
      refine tendsto_of_overlap_hypothesis hp0 hp1 hW_mem hLip hε hε_lt ?_
      intro δ hδ
      obtain ⟨N, hN⟩ := hyp δ hδ
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨M, hM, η, hη, hratio, hbal⟩ := hN n hn
      refine ⟨M, η, hM, hη, hratio, fun types htI htbal => ?_⟩
      have htbal' : ∀ r : Fin M,
          |((Finset.univ.filter fun i : Fin n =>
              types i ∈ Set.Ico ((r.1 : ℝ) / M) (((r.1 + 1 : ℕ) : ℝ) / M)).card : ℝ) -
            (n : ℝ) / M| ≤ η * n := by
        intro r
        convert htbal r using 3
      obtain ⟨F, w, hsw, hμ, hov⟩ := hbal types htI htbal'
      dsimp only at hμ hov
      have hcw_eq : ∀ G : SimpleGraph (Fin n),
          (∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
            if G.Adj e.1 e.2 then W (types e.1, types e.2) else 1 - W (types e.1, types e.2)) =
          condW W types G := by
        intro G; unfold condW; refine Finset.prod_congr rfl fun e _ => ?_; split_ifs <;> rfl
      have hμ' : 0 < ∑ x ∈ F, w x *
            ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G x.1 x.2),
              condW W types G := by
        convert hμ using 1
        refine Finset.sum_congr rfl fun x _ => congrArg (w x * ·) ?_
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun G _ => ?_
        by_cases hr : regOn G x.1 x.2
        · rw [if_pos hr]; dsimp only [regOn] at hr; rw [if_pos hr, (hcw_eq G).symm]
        · rw [if_neg hr]; dsimp only [regOn] at hr; rw [if_neg hr]
      have hov' : (∑ x ∈ F, ∑ y ∈ F,
            if 2 ≤ (x.1 ∩ y.1).card then
              w x * w y *
                ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
                    (fun G => regOn G x.1 x.2 ∧ regOn G y.1 y.2), condW W types G
            else 0) ≤
          δ * (∑ x ∈ F, w x *
            ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => regOn G x.1 x.2),
              condW W types G) ^ 2 := by
        convert hov using 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h2 : 2 ≤ (x.1 ∩ y.1).card
          · simp only [if_pos h2]
            congr 1
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun G _ => ?_
            by_cases hr : regOn G x.1 x.2 ∧ regOn G y.1 y.2
            · rw [if_pos hr]; dsimp only [regOn] at hr; rw [if_pos hr, (hcw_eq G).symm]
            · rw [if_neg hr]; dsimp only [regOn] at hr; rw [if_neg hr]
          · simp only [if_neg h2]
        · apply congrArg (fun z => δ * z ^ 2)
          refine Finset.sum_congr rfl fun x _ => congrArg (w x * ·) ?_
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun G _ => ?_
          by_cases hr : regOn G x.1 x.2
          · rw [if_pos hr]; dsimp only [regOn] at hr; rw [if_pos hr, (hcw_eq G).symm]
          · rw [if_neg hr]; dsimp only [regOn] at hr; rw [if_neg hr]
      exact ⟨F, w, fun x hx => (hsw x hx).1, fun x hx => (hsw x hx).2, hμ', hov'⟩
    by_cases hreg : ContDiffOn ℝ 1 W uSq ∨ ∀ z ∈ uSq, W z ∈ Set.Icc ((3 : ℝ) / 50) (47 / 50)
    · exact hbridge (h1 W p₀ hp0 hp1 hW_mem hW_sym ⟨K, hLip⟩ hW_nc hreg ε hε hε_lt)
    · push Not at hreg
      exact hbridge (h2 W p₀ hp0 hp1 hW_mem hW_sym ⟨K, hLip⟩ hW_nc hreg.1 hreg.2 ε hε hε_lt)
  · -- Unconditional discharge for eps >= sqrt(2e): threshold <= 0 <= 1 for all n >= 1
    have hconst : ∀ᶠ n : ℕ in atTop,
        goodProb W n ((Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt (n : ℝ)) = 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have ht_le : (Real.sqrt (2 * Real.exp 1) - ε) * Real.sqrt (n : ℝ) ≤ 1 := by
        have h1 : Real.sqrt (2 * Real.exp 1) - ε ≤ 0 := by linarith
        have h2 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        nlinarith
      exact goodProb_eq_one_of_le_one hn ht_le
    exact tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)

end OMA.R_arxiv_2608_08169_R1
