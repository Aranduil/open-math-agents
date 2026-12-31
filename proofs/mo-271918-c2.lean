import OMAStatements.S_mo_271918_c2

namespace OMA.S_mo_271918_c2_Proof

open OMA.S_mo_271918_c2

/-- Difference of two maxima of linear functionals (DC positively-homogeneous piecewise-linear
representation). -/
def IsDiffMax (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (k₁ k₂ : ℕ) (_ : NeZero k₁) (_ : NeZero k₂)
    (L₁ : Fin k₁ → (Fin n → ℝ) →ₗ[ℝ] ℝ) (L₂ : Fin k₂ → (Fin n → ℝ) →ₗ[ℝ] ℝ),
    ∀ x, f x = maxLinear n k₁ L₁ x - maxLinear n k₂ L₂ x

/-- Max-min lattice polynomial of linear functionals (Ovchinnikov representation), used only inside
this proof; the max-min theorem is public in PaperLib and is not claimed. -/
def IsLatticePoly (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (r : ℕ) (_ : NeZero r) (c : Fin r → ℕ) (_ : ∀ i, NeZero (c i))
    (L : ∀ i : Fin r, Fin (c i) → (Fin n → ℝ) →ₗ[ℝ] ℝ),
    ∀ x, f x = Finset.univ.sup' Finset.univ_nonempty
      (fun i => Finset.univ.inf' Finset.univ_nonempty (fun j => L i j x))

/-! ### Helper lemmas on `IsSingleMax` and `maxLinear` -/

private lemma maxLinear_zero (n : ℕ) (x : Fin n → ℝ) :
    maxLinear n 1 (fun _ => 0) x = 0 := by
  unfold maxLinear
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun _ _ => le_rfl)
  · exact Finset.le_sup' (fun j : Fin 1 => (0 : (Fin n → ℝ) →ₗ[ℝ] ℝ) x) (Finset.mem_univ 0)

private lemma isSingleMax_zero (n : ℕ) : IsSingleMax n (fun _ => 0) :=
  ⟨1, inferInstance, fun _ => 0, fun x => (maxLinear_zero n x).symm⟩

private lemma isSingleMax_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsSingleMax n f) (hg : IsSingleMax n g) :
    IsSingleMax n (fun x => f x + g x) := by
  rcases hf with ⟨a, ha, A, hA⟩
  rcases hg with ⟨b, hb, B, hB⟩
  have hab : NeZero (a * b) := ⟨Nat.mul_ne_zero ha.out hb.out⟩
  refine ⟨a * b, hab,
    fun idx => A (finProdFinEquiv.symm idx).1 + B (finProdFinEquiv.symm idx).2, fun x => ?_⟩
  dsimp only
  rw [hA x, hB x]
  unfold maxLinear
  apply le_antisymm
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin a)) (fun i => A i x)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin b)) (fun j => B j x)
    rw [hi, hj]
    have hmem : finProdFinEquiv (i, j) ∈ (Finset.univ : Finset (Fin (a * b))) := Finset.mem_univ _
    have hle := Finset.le_sup'
      (fun idx : Fin (a * b) =>
        (A (finProdFinEquiv.symm idx).1 + B (finProdFinEquiv.symm idx).2) x) hmem
    have hval : (A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 +
        B (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) x = A i x + B j x := by
      simp [LinearMap.add_apply]
    rw [← hval]
    exact hle
  · apply Finset.sup'_le
    intro idx _
    simp only [LinearMap.add_apply]
    exact add_le_add
      (Finset.le_sup' (fun i : Fin a => A i x) (Finset.mem_univ _))
      (Finset.le_sup' (fun j : Fin b => B j x) (Finset.mem_univ _))

private lemma isSingleMax_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, IsSingleMax n (F i)) :
    IsSingleMax n (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isSingleMax_zero n
  | insert a t ha ih =>
    have h1 := hF a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hadd := isSingleMax_add h1 h2
    rcases hadd with ⟨k, hk, L, hL⟩
    refine ⟨k, hk, L, fun x => ?_⟩
    dsimp only
    rw [Finset.sum_insert ha]
    exact hL x

private lemma isSingleMax_max {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsSingleMax n f) (hg : IsSingleMax n g) :
    IsSingleMax n (fun x => max (f x) (g x)) := by
  rcases hf with ⟨a, ha, A, hA⟩
  rcases hg with ⟨b, hb, B, hB⟩
  have hab : NeZero (a + b) := ⟨by have := ha.out; omega⟩
  let C : Fin (a + b) → (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    fun idx => if h : idx.val < a then A ⟨idx.val, h⟩ else B ⟨idx.val - a, by omega⟩
  refine ⟨a + b, hab, C, fun x => ?_⟩
  dsimp only
  rw [hA x, hB x]
  unfold maxLinear
  apply le_antisymm
  · apply max_le
    · apply Finset.sup'_le
      intro i _
      have hi : (⟨i.val, by omega⟩ : Fin (a + b)) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.le_sup' (fun idx : Fin (a + b) => C idx x) hi
      have hval : C ⟨i.val, by omega⟩ x = A i x := by simp [C, i.isLt]
      rw [← hval]
      exact hle
    · apply Finset.sup'_le
      intro j _
      have hj : (⟨a + j.val, by omega⟩ : Fin (a + b)) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.le_sup' (fun idx : Fin (a + b) => C idx x) hj
      have hnot : ¬ (a + j.val < a) := by omega
      have hsub : a + j.val - a = j.val := by omega
      have hval : C ⟨a + j.val, by omega⟩ x = B j x := by simp [C, hnot, hsub]
      rw [← hval]
      exact hle
  · apply Finset.sup'_le
    intro idx _
    by_cases h : idx.val < a
    · simp only [C, dif_pos h]
      exact le_max_of_le_left (Finset.le_sup' (fun i : Fin a => A i x) (Finset.mem_univ _))
    · simp only [C, dif_neg h]
      exact le_max_of_le_right (Finset.le_sup' (fun j : Fin b => B j x) (Finset.mem_univ _))

private lemma isSingleMax_finset_sup {n : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, IsSingleMax n (F i)) :
    IsSingleMax n (fun x => s.sup' hs (fun i => F i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · rcases hF a (Finset.mem_singleton_self a) with ⟨k, hk, L, hL⟩
      exact ⟨k, hk, L, fun x => by simpa using hL x⟩
    · have h1 := hF a (Finset.mem_insert_self a t)
      have h2 := ih ht (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      rcases isSingleMax_max h1 h2 with ⟨k, hk, L, hL⟩
      refine ⟨k, hk, L, fun x => ?_⟩
      dsimp only
      rw [Finset.sup'_insert ht]
      exact hL x

private lemma isSingleMax_of_finset {n : ℕ} (S : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ)) (hS : S.Nonempty) :
    IsSingleMax n (fun x => S.sup' hS (fun L => L x)) := by
  have hk : NeZero S.card := ⟨Finset.card_ne_zero.2 hS⟩
  let e : Fin S.card ≃ {L // L ∈ S} := S.equivFin.symm
  refine ⟨S.card, hk, fun i => (e i).val, fun x => ?_⟩
  unfold maxLinear
  apply le_antisymm
  · apply Finset.sup'_le
    intro L hL
    have hmem := Finset.le_sup' (fun i : Fin S.card => (e i).val x) (Finset.mem_univ (e.symm ⟨L, hL⟩))
    have hval : (e (e.symm ⟨L, hL⟩)).val x = L x := by simp [e]
    rw [← hval]
    exact hmem
  · apply Finset.sup'_le
    intro i _
    exact Finset.le_sup' (fun L => L x) (e i).property

private lemma maxLinear_pad {n k₁ k : ℕ} [NeZero k₁] [NeZero k] (hle : k₁ ≤ k)
    (L : Fin k₁ → (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ L' : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x, maxLinear n k L' x = maxLinear n k₁ L x := by
  have hk1 : 0 < k₁ := NeZero.pos k₁
  let L' : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    fun j => L ⟨min j.val (k₁ - 1), by omega⟩
  refine ⟨L', fun x => ?_⟩
  unfold maxLinear
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    exact Finset.le_sup' (fun i : Fin k₁ => L i x) (Finset.mem_univ _)
  · apply Finset.sup'_le
    intro i _
    have hmem : (⟨i.val, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have hsup := Finset.le_sup' (fun j : Fin k => L' j x) hmem
    have hmin : min i.val (k₁ - 1) = i.val := by have := i.isLt; omega
    have hval : L' ⟨i.val, by omega⟩ x = L i x := by simp [L', hmin]
    rw [← hval]
    exact hsup

/-! ### Part 1: Equivalence of `⋃_k F_{k, n}`, `IsDiffMax`, `IsLatticePoly`, and `IsHomCPWL` -/

private lemma inF_imp_isDiffMax {n k : ℕ} [NeZero k] {f : (Fin n → ℝ) → ℝ}
    (hf : InF n k f) : IsDiffMax n f := by
  classical
  rcases hf with ⟨m, L, σ, hL⟩
  let sPos : Finset (Fin m) := Finset.univ.filter (fun i => σ i = true)
  let sNeg : Finset (Fin m) := Finset.univ.filter (fun i => σ i ≠ true)
  have hpos : IsSingleMax n (fun x => ∑ i ∈ sPos, maxLinear n k (L i) x) :=
    isSingleMax_finset_sum sPos (fun i => maxLinear n k (L i))
      (fun i _ => ⟨k, inferInstance, L i, fun _ => rfl⟩)
  have hneg : IsSingleMax n (fun x => ∑ i ∈ sNeg, maxLinear n k (L i) x) :=
    isSingleMax_finset_sum sNeg (fun i => maxLinear n k (L i))
      (fun i _ => ⟨k, inferInstance, L i, fun _ => rfl⟩)
  rcases hpos with ⟨k₁, hk₁, A₁, hA₁⟩
  rcases hneg with ⟨k₂, hk₂, A₂, hA₂⟩
  refine ⟨k₁, k₂, hk₁, hk₂, A₁, A₂, fun x => ?_⟩
  rw [hL x, ← hA₁ x, ← hA₂ x]
  unfold signedSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => σ i = true)]
  have hs1 : ∑ i ∈ sPos, (if σ i then (1 : ℝ) else -1) * maxLinear n k (L i) x =
      ∑ i ∈ sPos, maxLinear n k (L i) x := by
    apply Finset.sum_congr rfl
    intro i hi
    have hσ : σ i = true := (Finset.mem_filter.1 hi).2
    simp [hσ]
  have hs2 : ∑ i ∈ sNeg, (if σ i then (1 : ℝ) else -1) * maxLinear n k (L i) x =
      - ∑ i ∈ sNeg, maxLinear n k (L i) x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hσ : σ i = false := by
      have hne : σ i ≠ true := (Finset.mem_filter.1 hi).2
      cases h : σ i
      · rfl
      · exact (hne h).elim
    simp [hσ]
  change (∑ i ∈ sPos, (if σ i then (1 : ℝ) else -1) * maxLinear n k (L i) x) +
      (∑ i ∈ sNeg, (if σ i then (1 : ℝ) else -1) * maxLinear n k (L i) x) = _
  rw [hs1, hs2, sub_eq_add_neg]

private lemma isDiffMax_imp_exists_inF {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsDiffMax n f) : ∃ (k : ℕ) (_ : NeZero k), InF n k f := by
  rcases hf with ⟨k₁, k₂, hk₁, hk₂, L₁, L₂, hL⟩
  let k := max k₁ k₂
  have hk : NeZero k := ⟨by have := hk₁.out; omega⟩
  obtain ⟨L₁', hL₁'⟩ := maxLinear_pad (k := k) (le_max_left k₁ k₂) L₁
  obtain ⟨L₂', hL₂'⟩ := maxLinear_pad (k := k) (le_max_right k₁ k₂) L₂
  refine ⟨k, hk, 2, (fun i => if i = 0 then L₁' else L₂'), (fun i => i = 0), fun x => ?_⟩
  rw [hL x]
  unfold signedSum
  rw [Fin.sum_univ_two]
  simp [hL₁' x, hL₂' x, sub_eq_add_neg]

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (F : ι → α → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x => s.sup' hs (fun i => F i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hF a (Finset.mem_singleton_self a)
    · have h1 := hF a (Finset.mem_insert_self a t)
      have h2 := ih ht (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      have heq : (fun x => (insert a t).sup' hs (fun i => F i x)) =
          fun x => max (F a x) (t.sup' ht (fun i => F i x)) := by
        funext x
        exact Finset.sup'_insert ht (fun i => F i x)
      rw [heq]
      exact h1.max h2

private lemma isHomCPWL_of_isSingleMax {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsSingleMax n f) : IsHomCPWL n f := by
  rcases hf with ⟨k, hk, L, hL⟩
  have hf_eq : f = maxLinear n k L := funext hL
  rw [hf_eq]
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_finset_sup' Finset.univ Finset.univ_nonempty
      (fun j x => L j x) (fun j _ => LinearMap.continuous_of_finiteDimensional (L j))
  · intro c hc x
    unfold maxLinear
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun i : Fin k => L i x) (Finset.mem_univ j)) hc
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin k))
        (fun j => L j x)
      rw [hj]
      have hle := Finset.le_sup' (fun i : Fin k => L i (c • x)) (Finset.mem_univ j)
      have hval : L j (c • x) = c * L j x := by rw [map_smul, smul_eq_mul]
      rw [← hval]
      exact hle
  · classical
    refine ⟨Finset.univ.image L, fun x => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin k))
      (fun j => L j x)
    exact ⟨L j, Finset.mem_image_of_mem L (Finset.mem_univ j), hj⟩

private lemma isHomCPWL_linear {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    IsHomCPWL n (fun x => L x) :=
  isHomCPWL_of_isSingleMax ⟨1, inferInstance, fun _ => L, fun x => by simp [maxLinear]⟩

private lemma isHomCPWL_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsHomCPWL n f) (hg : IsHomCPWL n g) :
    IsHomCPWL n (fun x => f x - g x) := by
  classical
  rcases hf with ⟨hfc, hfh, Sf, hSf⟩
  rcases hg with ⟨hgc, hgh, Sg, hSg⟩
  refine ⟨hfc.sub hgc, ?_, ?_⟩
  · intro c hc x
    dsimp only
    rw [hfh c hc x, hgh c hc x]
    ring
  · refine ⟨(Sf ×ˢ Sg).image (fun p => p.1 - p.2), fun x => ?_⟩
    obtain ⟨L₁, hL₁, hfx⟩ := hSf x
    obtain ⟨L₂, hL₂, hgx⟩ := hSg x
    refine ⟨L₁ - L₂, Finset.mem_image.2 ⟨(L₁, L₂), Finset.mem_product.2 ⟨hL₁, hL₂⟩, rfl⟩, ?_⟩
    simp [hfx, hgx]

private lemma isDiffMax_imp_isHomCPWL {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsDiffMax n f) : IsHomCPWL n f := by
  rcases hf with ⟨k₁, k₂, hk₁, hk₂, L₁, L₂, hL⟩
  have h1 : IsHomCPWL n (maxLinear n k₁ L₁) :=
    isHomCPWL_of_isSingleMax ⟨k₁, hk₁, L₁, fun _ => rfl⟩
  have h2 : IsHomCPWL n (maxLinear n k₂ L₂) :=
    isHomCPWL_of_isSingleMax ⟨k₂, hk₂, L₂, fun _ => rfl⟩
  have heq : f = fun x => maxLinear n k₁ L₁ x - maxLinear n k₂ L₂ x := funext hL
  rw [heq]
  exact isHomCPWL_sub h1 h2

/-! ### Reusable 1D piecewise-affine breakpoint lemma -/

private lemma piecewise_affine_1d (g : ℝ → ℝ) (hg : Continuous g) (H : Finset (ℝ × ℝ))
    (hH : ∀ t : ℝ, ∃ p ∈ H, g t = p.1 * t + p.2) :
    ∃ B : Finset ℝ, ∀ I : Set ℝ, IsPreconnected I → I.Nonempty → Disjoint I (B : Set ℝ) →
      ∃ p ∈ H, ∀ t ∈ closure I, g t = p.1 * t + p.2 := by
  classical
  let B : Finset ℝ :=
    (H ×ˢ H).biUnion (fun pq =>
      if pq.1.1 ≠ pq.2.1 then {(pq.2.2 - pq.1.2) / (pq.1.1 - pq.2.1)} else ∅)
  refine ⟨B, fun I hI_conn hI_ne hI_disj => ?_⟩
  obtain ⟨s₀, hs₀⟩ := hI_ne
  obtain ⟨p, hp, hps₀⟩ := hH s₀
  let C₁ : Set ℝ := {t : ℝ | g t = p.1 * t + p.2}
  let C₂ : Set ℝ := ⋃ q ∈ H.erase p, {t : ℝ | g t = q.1 * t + q.2}
  have hC₁ : IsClosed C₁ := isClosed_eq hg (by fun_prop)
  have hC₂ : IsClosed C₂ :=
    (H.erase p).finite_toSet.isClosed_biUnion (fun q _ => isClosed_eq hg (by fun_prop))
  have hcov : I ⊆ C₁ ∪ C₂ := by
    intro t _
    obtain ⟨q, hq, hqt⟩ := hH t
    by_cases hqp : q = p
    · left; simpa [C₁, hqp] using hqt
    · right; exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hqp, hq⟩) hqt
  have hdisj : I ∩ (C₁ ∩ C₂) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro htI htC₁ htC₂
    rcases Set.mem_iUnion₂.1 htC₂ with ⟨q, hq_erase, hqt⟩
    obtain ⟨hqp, hq⟩ := Finset.mem_erase.1 hq_erase
    have heq : p.1 * t + p.2 = q.1 * t + q.2 := htC₁.symm.trans hqt
    by_cases hslope : p.1 = q.1
    · have hconst : p.2 = q.2 := by rw [hslope] at heq; linarith
      exact hqp (Prod.ext hslope.symm hconst.symm)
    · have ht_val : t = (q.2 - p.2) / (p.1 - q.1) := by
        have hsub : p.1 - q.1 ≠ 0 := sub_ne_zero.2 hslope
        field_simp [hsub]
        linarith
      have htB : t ∈ (B : Set ℝ) := by
        simp only [Finset.mem_coe, B, Finset.mem_biUnion, Finset.mem_product]
        refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
        simp [hslope, ht_val]
      exact Set.disjoint_left.1 hI_disj htI htB
  have hI_C₁ : I ⊆ C₁ := by
    by_contra hnot
    obtain ⟨s₁, hs₁I, hs₁C₁⟩ := Set.not_subset.1 hnot
    have hs₀C₂ : s₀ ∉ C₂ := by
      intro hmem
      have : s₀ ∈ I ∩ (C₁ ∩ C₂) := ⟨hs₀, hps₀, hmem⟩
      rw [hdisj] at this
      exact this
    have hcov_open : I ⊆ C₁ᶜ ∪ C₂ᶜ := by
      intro t htI
      by_cases htC₁ : t ∈ C₁
      · right
        intro htC₂
        have : t ∈ I ∩ (C₁ ∩ C₂) := ⟨htI, htC₁, htC₂⟩
        rw [hdisj] at this
        exact this
      · left; exact htC₁
    obtain ⟨t, htI, htC₁c, htC₂c⟩ := hI_conn C₁ᶜ C₂ᶜ hC₁.isOpen_compl hC₂.isOpen_compl
      hcov_open ⟨s₁, hs₁I, hs₁C₁⟩ ⟨s₀, hs₀, hs₀C₂⟩
    rcases hcov htI with htC₁ | htC₂
    · exact htC₁c htC₁
    · exact htC₂c htC₂
  exact ⟨p, hp, fun t ht => closure_minimal hI_C₁ hC₁ ht⟩

/-! ### Ovchinnikov 1D segment lemma and `IsHomCPWL → IsLatticePoly → IsDiffMax` -/

private lemma segment_pos_aux (g : ℝ → ℝ) (H : Finset (ℝ × ℝ)) (B : Finset ℝ)
    (hB : ∀ I : Set ℝ, IsPreconnected I → I.Nonempty → Disjoint I (B : Set ℝ) →
      ∃ p ∈ H, ∀ t ∈ closure I, g t = (1 - t) * p.1 + t * p.2)
    (hneg : ∀ p ∈ H, 0 ≤ p.1 → 0 < p.2) :
    ∀ (m : ℕ) (a : ℝ), 0 ≤ a → a < 1 → 0 ≤ g a → (0 < a → 0 < g a) →
      (B.filter (fun t => a < t ∧ t < 1)).card ≤ m → 0 < g 1 := by
  classical
  intro m
  induction m with
  | zero =>
    intro a ha0 ha1 hga hga_pos hcard
    have hempty : B.filter (fun t => a < t ∧ t < 1) = ∅ :=
      Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    have hdisj : Disjoint (Set.Ioo a 1) (B : Set ℝ) := by
      rw [Set.disjoint_left]
      intro t ht htB
      have : t ∈ B.filter (fun s => a < s ∧ s < 1) :=
        Finset.mem_filter.2 ⟨htB, ht.1, ht.2⟩
      rw [hempty] at this
      exact Finset.notMem_empty t this
    obtain ⟨p, hp, hp_eq⟩ :=
      hB (Set.Ioo a 1) isPreconnected_Ioo (Set.nonempty_Ioo.2 ha1) hdisj
    rw [closure_Ioo ha1.ne] at hp_eq
    have hga_eq : g a = (1 - a) * p.1 + a * p.2 := hp_eq a ⟨le_rfl, ha1.le⟩
    have hg1_eq : g 1 = p.2 := by
      have := hp_eq 1 ⟨ha1.le, le_rfl⟩
      linarith
    rw [hg1_eq]
    rcases lt_or_eq_of_le ha0 with ha_pos | rfl
    · by_cases hp1 : 0 ≤ p.1
      · exact hneg p hp hp1
      · have hpos : 0 < g a := hga_pos ha_pos
        nlinarith
    · have hp1 : 0 ≤ p.1 := by linarith
      exact hneg p hp hp1
  | succ m ih =>
    intro a ha0 ha1 hga hga_pos hcard
    let Sa := B.filter (fun t => a < t ∧ t < 1)
    rcases Sa.eq_empty_or_nonempty with hSa_empty | hSa_ne
    · exact ih a ha0 ha1 hga hga_pos (by simp [Sa, hSa_empty])
    · let b := Sa.min' hSa_ne
      have hb_mem : b ∈ Sa := Finset.min'_mem Sa hSa_ne
      have hb_lt : a < b ∧ b < 1 := (Finset.mem_filter.1 hb_mem).2
      have hdisj : Disjoint (Set.Ioo a b) (B : Set ℝ) := by
        rw [Set.disjoint_left]
        intro t ht htB
        have htSa : t ∈ Sa := Finset.mem_filter.2 ⟨htB, ht.1, lt_trans ht.2 hb_lt.2⟩
        have hle : b ≤ t := Finset.min'_le Sa t htSa
        linarith [ht.2]
      obtain ⟨p, hp, hp_eq⟩ :=
        hB (Set.Ioo a b) isPreconnected_Ioo (Set.nonempty_Ioo.2 hb_lt.1) hdisj
      rw [closure_Ioo hb_lt.1.ne] at hp_eq
      have hga_eq : g a = (1 - a) * p.1 + a * p.2 := hp_eq a ⟨le_rfl, hb_lt.1.le⟩
      have hgb_eq : g b = (1 - b) * p.1 + b * p.2 := hp_eq b ⟨hb_lt.1.le, le_rfl⟩
      have hp2 : 0 < p.2 := by
        rcases lt_or_eq_of_le ha0 with ha_pos | rfl
        · by_cases hp1 : 0 ≤ p.1
          · exact hneg p hp hp1
          · have hpos : 0 < g a := hga_pos ha_pos
            nlinarith
        · have hp1 : 0 ≤ p.1 := by linarith
          exact hneg p hp hp1
      have hident : (1 - a) * g b = (1 - b) * g a + (b - a) * p.2 := by
        rw [hga_eq, hgb_eq]
        ring
      have hgb_pos : 0 < g b := by nlinarith
      have hsub : B.filter (fun t => b < t ∧ t < 1) ⊆ Sa.erase b := by
        intro t ht
        rcases Finset.mem_filter.1 ht with ⟨htB, hbt, ht1⟩
        exact Finset.mem_erase.2 ⟨hbt.ne', Finset.mem_filter.2 ⟨htB, lt_trans hb_lt.1 hbt, ht1⟩⟩
      have hcard_b : (B.filter (fun t => b < t ∧ t < 1)).card ≤ m := by
        have h1 : (B.filter (fun t => b < t ∧ t < 1)).card ≤ (Sa.erase b).card :=
          Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hb_mem] at h1
        have h2 : Sa.card ≤ m + 1 := hcard
        omega
      exact ih b (lt_of_le_of_lt ha0 hb_lt.1).le hb_lt.2 hgb_pos.le (fun _ => hgb_pos) hcard_b

private lemma ovchinnikov_segment {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hfc : Continuous f) (S : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ))
    (hS : ∀ x, ∃ L ∈ S, f x = L x) (x y : Fin n → ℝ) :
    ∃ L ∈ S, f x ≤ L x ∧ L y ≤ f y := by
  classical
  let γ : ℝ → Fin n → ℝ := fun t => (1 - t) • x + t • y
  let g : ℝ → ℝ := fun t => f (γ t) - ((1 - t) * f x + t * f y)
  let H : Finset (ℝ × ℝ) := S.image (fun L => (L x - f x, L y - f y))
  let H' : Finset (ℝ × ℝ) := H.image (fun p => (p.2 - p.1, p.1))
  have hg_cont : Continuous g := by
    have hγ : Continuous γ := by fun_prop
    exact (hfc.comp hγ).sub (by fun_prop)
  have hH' : ∀ t : ℝ, ∃ q ∈ H', g t = q.1 * t + q.2 := by
    intro t
    obtain ⟨L, hL, hft⟩ := hS (γ t)
    refine ⟨((L y - f y) - (L x - f x), L x - f x),
      Finset.mem_image.2 ⟨(L x - f x, L y - f y), Finset.mem_image_of_mem _ hL, rfl⟩, ?_⟩
    simp only [g, γ, hft, map_add, map_smul, smul_eq_mul]
    ring
  obtain ⟨B, hB'⟩ := piecewise_affine_1d g hg_cont H' hH'
  have hB : ∀ I : Set ℝ, IsPreconnected I → I.Nonempty → Disjoint I (B : Set ℝ) →
      ∃ p ∈ H, ∀ t ∈ closure I, g t = (1 - t) * p.1 + t * p.2 := by
    intro I hIc hIne hId
    obtain ⟨q, hq, hq_eq⟩ := hB' I hIc hIne hId
    rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
    refine ⟨p, hp, fun t ht => ?_⟩
    have := hq_eq t ht
    linarith
  by_contra hnone
  have hneg : ∀ p ∈ H, 0 ≤ p.1 → 0 < p.2 := by
    intro p hp hp1
    rcases Finset.mem_image.1 hp with ⟨L, hL, rfl⟩
    by_contra hp2
    push Not at hp2
    exact hnone ⟨L, hL, by linarith, by linarith⟩
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = 0 := by simp [g, γ]
  have hpos := segment_pos_aux g H B hB hneg (B.filter (fun t => (0 : ℝ) < t ∧ t < 1)).card 0
    le_rfl zero_lt_one (by linarith) (fun h => (lt_irrefl _ h).elim) le_rfl
  linarith

private lemma isHomCPWL_imp_isLatticePoly {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsHomCPWL n f) : IsLatticePoly n f := by
  classical
  rcases hf with ⟨hfc, _, S, hS⟩
  let Ix : (Fin n → ℝ) → Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ) :=
    fun x => S.filter (fun L => f x ≤ L x)
  let C : Finset (Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ)) :=
    S.powerset.filter (fun T => ∃ x : Fin n → ℝ, T = Ix x)
  have hIx_mem : ∀ x, Ix x ∈ C := by
    intro x
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ S), x, rfl⟩
  have hC_ne : C.Nonempty := ⟨Ix 0, hIx_mem 0⟩
  have hT_ne : ∀ T ∈ C, T.Nonempty := by
    intro T hT
    rcases (Finset.mem_filter.1 hT).2 with ⟨x, rfl⟩
    obtain ⟨L, hL, hfx⟩ := hS x
    exact ⟨L, Finset.mem_filter.2 ⟨hL, hfx.le⟩⟩
  have hr : NeZero C.card := ⟨Finset.card_ne_zero.2 hC_ne⟩
  let eC : Fin C.card ≃ {T // T ∈ C} := C.equivFin.symm
  let c : Fin C.card → ℕ := fun i => (eC i).val.card
  have hc : ∀ i, NeZero (c i) := fun i =>
    ⟨Finset.card_ne_zero.2 (hT_ne (eC i).val (eC i).property)⟩
  let L : ∀ i : Fin C.card, Fin (c i) → (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    fun i j => ((eC i).val.equivFin.symm j).val
  refine ⟨C.card, hr, c, hc, L, fun y => ?_⟩
  apply le_antisymm
  · let i0 : Fin C.card := eC.symm ⟨Ix y, hIx_mem y⟩
    have hle_sup := Finset.le_sup'
      (fun i : Fin C.card => Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (c i) => L i j y))
      (Finset.mem_univ i0)
    refine le_trans ?_ hle_sup
    apply Finset.le_inf'
    intro j _
    have hj_mem : L i0 j ∈ (eC i0).val := ((eC i0).val.equivFin.symm j).property
    have hj_Ix : L i0 j ∈ Ix y := by simpa [i0, eC] using hj_mem
    exact (Finset.mem_filter.1 hj_Ix).2
  · apply Finset.sup'_le
    intro i _
    rcases (Finset.mem_filter.1 (eC i).property).2 with ⟨x, hx⟩
    obtain ⟨M, hMS, hfxM, hMy⟩ := ovchinnikov_segment hfc S hS x y
    have hM_mem : M ∈ (eC i).val := by
      rw [hx]
      exact Finset.mem_filter.2 ⟨hMS, hfxM⟩
    let j0 : Fin (c i) := (eC i).val.equivFin ⟨M, hM_mem⟩
    have hinf_le := Finset.inf'_le (fun j : Fin (c i) => L i j y) (Finset.mem_univ j0)
    have hLj0 : L i j0 = M := by simp [L, j0]
    rw [hLj0] at hinf_le
    exact le_trans hinf_le hMy

private lemma isLatticePoly_imp_isDiffMax {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsLatticePoly n f) : IsDiffMax n f := by
  classical
  rcases hf with ⟨r, hr, c, hc, L, hL⟩
  let M : Fin r → (Fin n → ℝ) → ℝ := fun i x => maxLinear n (c i) (fun j => -L i j) x
  have hinf_eq : ∀ i x, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (c i) => L i j x) = -M i x := by
    intro i x
    unfold M maxLinear
    apply le_antisymm
    · rw [le_neg]
      apply Finset.sup'_le
      intro j _
      simp only [LinearMap.neg_apply]
      exact neg_le_neg (Finset.inf'_le (fun j' : Fin (c i) => L i j' x) (Finset.mem_univ j))
    · apply Finset.le_inf'
      intro j _
      have hle := Finset.le_sup' (fun j' : Fin (c i) => (-L i j') x) (Finset.mem_univ j)
      change -Finset.univ.sup' Finset.univ_nonempty (fun j' : Fin (c i) => (-L i j') x) ≤ L i j x
      simp only [LinearMap.neg_apply] at hle ⊢
      linarith
  have hM_single : ∀ i : Fin r, IsSingleMax n (M i) :=
    fun i => ⟨c i, hc i, fun j => -L i j, fun _ => rfl⟩
  let T : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin r, M i x
  have hT_single : IsSingleMax n T :=
    isSingleMax_finset_sum Finset.univ M (fun i _ => hM_single i)
  let G : (Fin n → ℝ) → ℝ :=
    fun x => Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin r => ∑ i' ∈ Finset.univ.erase i, M i' x)
  have hG_single : IsSingleMax n G :=
    isSingleMax_finset_sup Finset.univ Finset.univ_nonempty
      (fun i x => ∑ i' ∈ Finset.univ.erase i, M i' x)
      (fun i _ => isSingleMax_finset_sum (Finset.univ.erase i) M (fun i' _ => hM_single i'))
  rcases hG_single with ⟨k₁, hk₁, A₁, hA₁⟩
  rcases hT_single with ⟨k₂, hk₂, A₂, hA₂⟩
  refine ⟨k₁, k₂, hk₁, hk₂, A₁, A₂, fun x => ?_⟩
  rw [← hA₁ x, ← hA₂ x, eq_sub_iff_add_eq]
  rw [hL x]
  have hadd : (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin r => -M i x)) + T x = G x := by
    apply le_antisymm
    · rw [← le_sub_iff_add_le]
      apply Finset.sup'_le
      intro i _
      rw [le_sub_iff_add_le]
      have hsum : -M i x + T x = ∑ i' ∈ Finset.univ.erase i, M i' x := by
        have h := Finset.add_sum_erase Finset.univ (fun i' => M i' x) (Finset.mem_univ i)
        linarith
      rw [hsum]
      exact Finset.le_sup' (fun j : Fin r => ∑ i' ∈ Finset.univ.erase j, M i' x) (Finset.mem_univ i)
    · apply Finset.sup'_le
      intro i _
      have hsum : ∑ i' ∈ Finset.univ.erase i, M i' x = -M i x + T x := by
        have h := Finset.add_sum_erase Finset.univ (fun i' => M i' x) (Finset.mem_univ i)
        linarith
      rw [hsum]
      exact add_le_add (Finset.le_sup' (fun j : Fin r => -M j x) (Finset.mem_univ i)) le_rfl
  simpa [hinf_eq] using hadd

/-! ### Part 2: Exact Single-Max Reduction Criterion -/

private lemma open_piece_density {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hfc : Continuous f)
    (T : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ)) :
    ∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty →
      (U ⊆ ⋃ L ∈ T, {x | f x = L x}) →
      ∃ L ∈ T, (U ∩ interior {x | f x = L x}).Nonempty := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro U _ hUne hcov
    obtain ⟨x, hx⟩ := hUne
    have := hcov hx
    simp at this
  | insert L T' hLT' ih =>
    intro U hU_open hUne hcov
    by_cases hsub : U ⊆ {x | f x = L x}
    · refine ⟨L, Finset.mem_insert_self L T', ?_⟩
      obtain ⟨x, hx⟩ := hUne
      exact ⟨x, hx, interior_maximal hsub hU_open hx⟩
    · have hU'_ne : (U \ {x | f x = L x}).Nonempty := Set.sdiff_nonempty.2 hsub
      have hL_closed : IsClosed {x | f x = L x} :=
        isClosed_eq hfc (LinearMap.continuous_of_finiteDimensional L)
      have hU'_open : IsOpen (U \ {x | f x = L x}) := hU_open.sdiff hL_closed
      have hU'_cov : U \ {x | f x = L x} ⊆ ⋃ M ∈ T', {x | f x = M x} := by
        intro x ⟨hxU, hxL⟩
        rcases Set.mem_iUnion₂.1 (hcov hxU) with ⟨M, hM, hfxM⟩
        rcases Finset.mem_insert.1 hM with rfl | hMT'
        · exact (hxL hfxM).elim
        · exact Set.mem_biUnion hMT' hfxM
      obtain ⟨M, hMT', z, hzU', hzInt⟩ := ih (U \ {x | f x = L x}) hU'_open hU'_ne hU'_cov
      exact ⟨M, Finset.mem_insert_of_mem hMT', z, hzU'.1, hzInt⟩

private lemma isSingleMax_iff_homCPWL_convex {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    IsSingleMax n f ↔ IsHomCPWL n f ∧ ConvexOn ℝ Set.univ f := by
  constructor
  · intro hf
    refine ⟨isHomCPWL_of_isSingleMax hf, ?_⟩
    rcases hf with ⟨k, hk, L, hL⟩
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    rw [hL (a • x + b • y), hL x, hL y]
    unfold maxLinear
    apply Finset.sup'_le
    intro j _
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i : Fin k => L i x) (Finset.mem_univ j)) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i : Fin k => L i y) (Finset.mem_univ j)) hb)
  · rintro ⟨⟨hfc, _, S, hS⟩, hconv⟩
    classical
    let S' : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ) :=
      S.filter (fun L => (interior {x | f x = L x}).Nonempty)
    have hS'_cov : ∀ x, ∃ L ∈ S', f x = L x := by
      let F : Set (Fin n → ℝ) := ⋃ L ∈ S', {z | f z = L z}
      have hF_closed : IsClosed F :=
        S'.finite_toSet.isClosed_biUnion
          (fun L _ => isClosed_eq hfc (LinearMap.continuous_of_finiteDimensional L))
      intro x
      by_contra hx
      have hxF : x ∉ F := by
        intro hmem
        rcases Set.mem_iUnion₂.1 hmem with ⟨L, hL, hfx⟩
        exact hx ⟨L, hL, hfx⟩
      have hU_cov : Fᶜ ⊆ ⋃ L ∈ S, {z | f z = L z} := by
        intro z _
        obtain ⟨L, hL, hfz⟩ := hS z
        exact Set.mem_biUnion hL hfz
      obtain ⟨L, hLS, z, hzFc, hzInt⟩ :=
        open_piece_density hfc S Fᶜ hF_closed.isOpen_compl ⟨x, hxF⟩ hU_cov
      have hLS' : L ∈ S' := Finset.mem_filter.2 ⟨hLS, z, hzInt⟩
      have hzF : z ∈ F := Set.mem_biUnion hLS' (interior_subset hzInt)
      exact hzFc hzF
    have hS'_ne : S'.Nonempty := by
      obtain ⟨L, hL, _⟩ := hS'_cov 0
      exact ⟨L, hL⟩
    have hS'_le : ∀ L ∈ S', ∀ y, L y ≤ f y := by
      intro L hL y
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.1 hL).2
      have hcont_line : Continuous (fun t : ℝ => (1 - t) • x₀ + t • y) := by fun_prop
      have hmem_nhds : {t : ℝ | (1 - t) • x₀ + t • y ∈ interior {z | f z = L z}} ∈ nhds (0 : ℝ) := by
        have h0 : (1 - (0 : ℝ)) • x₀ + (0 : ℝ) • y ∈ interior {z | f z = L z} := by simpa using hx₀
        exact hcont_line.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h0)
      rcases Metric.mem_nhds_iff.1 hmem_nhds with ⟨δ, hδ, hball⟩
      let t : ℝ := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have ht_ltδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht_ltδ
      have hfz : f ((1 - t) • x₀ + t • y) = L ((1 - t) • x₀ + t • y) :=
        interior_subset (s := {z | f z = L z}) (hball ht_mem)
      have hfx₀ : f x₀ = L x₀ := interior_subset (s := {z | f z = L z}) hx₀
      have hle := hconv.2 (Set.mem_univ x₀) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t)
        ht_pos.le (by ring)
      simp only [smul_eq_mul] at hle
      rw [hfz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfx₀] at hle
      nlinarith
    rcases isSingleMax_of_finset S' hS'_ne with ⟨k, hk, L, hL⟩
    refine ⟨k, hk, L, fun x => ?_⟩
    rw [← hL x]
    apply le_antisymm
    · obtain ⟨M, hM, hfx⟩ := hS'_cov x
      rw [hfx]
      exact Finset.le_sup' (fun N => N x) hM
    · exact Finset.sup'_le hS'_ne _ (fun M hM => hS'_le M hM x)


private lemma isNegSingleMax_iff_homCPWL_concave {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    (∃ (k : ℕ) (_ : NeZero k) (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ),
        ∀ x, f x = -maxLinear n k L x) ↔
      IsHomCPWL n f ∧ ConcaveOn ℝ Set.univ f := by
  have hneg : ∀ g : (Fin n → ℝ) → ℝ, IsHomCPWL n g → IsHomCPWL n (fun x => -g x) := by
    rintro g ⟨hc, hh, S, hS⟩
    classical
    refine ⟨hc.neg, fun c hc0 x => by simp only [hh c hc0 x]; ring, S.image (fun L => -L), fun x => ?_⟩
    obtain ⟨L, hL, hx⟩ := hS x
    exact ⟨-L, Finset.mem_image_of_mem _ hL, by simp [hx]⟩
  have e1 : (∃ (k : ℕ) (_ : NeZero k) (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ),
      ∀ x, f x = -maxLinear n k L x) ↔ IsSingleMax n (fun x => -f x) := by
    constructor
    · rintro ⟨k, hk, L, hL⟩
      exact ⟨k, hk, L, fun x => by simp only [hL x]; ring⟩
    · rintro ⟨k, hk, L, hL⟩
      exact ⟨k, hk, L, fun x => by have := hL x; simp only at this; linarith⟩
  rw [e1, isSingleMax_iff_homCPWL_convex]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using hneg _ h1, ?_⟩
    exact neg_convexOn_iff.1 h2
  · rintro ⟨h1, h2⟩
    exact ⟨hneg _ h1, neg_convexOn_iff.2 h2⟩

/-! ### Part 3: Characterizations of `F_{1, n}`, `F_{2, n}`, `F_{2, 1}`, and `F_{2, 2}` -/

private lemma inF_one_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    InF n 1 f ↔ ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x, f x = L x := by
  constructor
  · rintro ⟨m, L, σ, hL⟩
    refine ⟨∑ i : Fin m, (if σ i then (1 : ℝ) else -1) • L i 0, fun x => ?_⟩
    rw [hL x]
    unfold signedSum maxLinear
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hσ : σ i
    · simp [hσ]
    · simp [hσ]
  · rintro ⟨L, hL⟩
    refine ⟨1, fun _ _ => L, fun _ => true, fun x => ?_⟩
    rw [hL x]
    unfold signedSum maxLinear
    simp

private lemma maxLinear_two {n : ℕ} (M : Fin 2 → (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    maxLinear n 2 M x = max (M 0 x) (M 1 x) := by
  unfold maxLinear
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' (fun j : Fin 2 => M j x) (Finset.mem_univ 0))
      (Finset.le_sup' (fun j : Fin 2 => M j x) (Finset.mem_univ 1))

private lemma max_eq_avg_add_abs (a b : ℝ) :
    max a b = (a + b) / 2 + |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring

private lemma inF_two_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    InF n 2 f ↔
      ∃ (L₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (m : ℕ) (c : Fin m → ℝ)
        (u : Fin m → (Fin n → ℝ) →ₗ[ℝ] ℝ),
        ∀ x, f x = L₀ x + ∑ i : Fin m, c i * |u i x| := by
  constructor
  · rintro ⟨m, L, σ, hL⟩
    let s : Fin m → ℝ := fun i => if σ i then 1 else -1
    let L₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin m, (s i / 2) • (L i 0 + L i 1)
    let c : Fin m → ℝ := fun i => s i / 2
    let u : Fin m → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i => L i 0 - L i 1
    refine ⟨L₀, m, c, u, fun x => ?_⟩
    rw [hL x]
    unfold signedSum
    simp only [L₀, c, u, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [maxLinear_two, max_eq_avg_add_abs]
    dsimp only [s]
    ring
  · rintro ⟨L₀, m, c, u, hL⟩
    classical
    let L : Fin (m + 1) → Fin 2 → (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      Fin.cases (fun _ => L₀)
        (fun i j => if j = 0 then |c i| • u i else -(|c i| • u i))
    let σ : Fin (m + 1) → Bool :=
      Fin.cases true (fun i => decide (0 ≤ c i))
    refine ⟨m + 1, L, σ, fun x => ?_⟩
    rw [hL x]
    unfold signedSum
    rw [Fin.sum_univ_succ]
    have h0 : (if σ 0 then (1 : ℝ) else -1) * maxLinear n 2 (L 0) x = L₀ x := by
      rw [maxLinear_two]
      simp [L, σ]
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [maxLinear_two]
    simp only [L, σ, Fin.cases_succ, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ite_false, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    have hmax : max (|c i| * u i x) (-(|c i| * u i x)) = |c i| * |u i x| := by
      rw [← abs_eq_max_neg, abs_mul, abs_abs]
    rw [hmax]
    by_cases hc : 0 ≤ c i
    · simp [hc, abs_of_nonneg hc]
    · have hlt : c i < 0 := lt_of_not_ge hc
      simp [hc, abs_of_neg hlt]

private lemma inF_two_odd_linear {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : InF n 2 f) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x, f x - f (-x) = L x := by
  rcases inF_two_iff.1 hf with ⟨L₀, m, c, u, hL⟩
  refine ⟨(2 : ℝ) • L₀, fun x => ?_⟩
  rw [hL x, hL (-x)]
  simp only [map_neg, abs_neg, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma homCPWL_one_imp_inF_two (f : (Fin 1 → ℝ) → ℝ) (hf : IsHomCPWL 1 f) :
    InF 1 2 f := by
  rcases hf with ⟨_, hhom, _⟩
  let e : Fin 1 → ℝ := fun _ => 1
  let a : ℝ := (f e - f (-e)) / 2
  let b : ℝ := (f e + f (-e)) / 2
  let p0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  rw [inF_two_iff]
  refine ⟨a • p0, 1, fun _ => b, fun _ => p0, fun x => ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, p0]
  rcases le_total 0 (x 0) with hx | hx
  · have hxeq : x = (x 0) • e := by
      funext i; fin_cases i; simp [e]
    conv_lhs => rw [hxeq, hhom (x 0) hx e]
    rw [abs_of_nonneg hx]
    dsimp only [a, b]
    ring
  · have hxeq : x = (-x 0) • (-e) := by
      funext i; fin_cases i; simp [e]
    conv_lhs => rw [hxeq, hhom (-x 0) (neg_nonneg.2 hx) (-e)]
    rw [abs_of_nonpos hx]
    dsimp only [a, b]
    ring

/-! ### 1D piecewise-affine decomposition as `a * t + b + ∑ c_j |t - τ_j|` -/

private lemma piecewise_affine_abs_decomp :
    ∀ (k : ℕ) (B : Finset ℝ), B.card = k →
      ∀ (g : ℝ → ℝ),
        (∀ I : Set ℝ, IsPreconnected I → I.Nonempty → Disjoint I (B : Set ℝ) →
          ∃ a b : ℝ, ∀ t ∈ closure I, g t = a * t + b) →
        ∃ (a b : ℝ) (r : ℕ) (c τ : Fin r → ℝ),
          ∀ t : ℝ, g t = a * t + b + ∑ j : Fin r, c j * |t - τ j| := by
  classical
  intro k
  induction k with
  | zero =>
    intro B hcard g hB
    have hB_empty : B = ∅ := Finset.card_eq_zero.1 hcard
    obtain ⟨a, b, hab⟩ := hB Set.univ isPreconnected_univ Set.univ_nonempty (by simp [hB_empty])
    refine ⟨a, b, 0, Fin.elim0, Fin.elim0, fun t => ?_⟩
    simpa using hab t (by simp)
  | succ k ih =>
    intro B hcard g hB
    have hB_ne : B.Nonempty := Finset.card_pos.1 (by omega)
    let m := B.max' hB_ne
    have hm_mem : m ∈ B := Finset.max'_mem B hB_ne
    have hdisj_R : Disjoint (Set.Ioi m) (B : Set ℝ) := by
      rw [Set.disjoint_left]
      intro t ht htB
      have hle : t ≤ m := Finset.le_max' B t htB
      linarith [Set.mem_Ioi.1 ht]
    obtain ⟨aR, bR, hR⟩ := hB (Set.Ioi m) isPreconnected_Ioi Set.nonempty_Ioi hdisj_R
    rw [closure_Ioi] at hR
    let B' := B.erase m
    have hB'_card : B'.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    rcases B'.eq_empty_or_nonempty with hB'_empty | hB'_ne
    · have hdisj_L : Disjoint (Set.Iio m) (B : Set ℝ) := by
        rw [Set.disjoint_left]
        intro t ht htB
        have htm : t = m := by
          by_contra hne
          have : t ∈ B' := Finset.mem_erase.2 ⟨hne, htB⟩
          rw [hB'_empty] at this
          exact Finset.notMem_empty t this
        linarith [Set.mem_Iio.1 ht]
      obtain ⟨aL, bL, hL⟩ := hB (Set.Iio m) isPreconnected_Iio Set.nonempty_Iio hdisj_L
      rw [closure_Iio] at hL
      have hgm : aL * m + bL = aR * m + bR :=
        (hL m (Set.mem_Iic.2 le_rfl)).symm.trans (hR m (Set.mem_Ici.2 le_rfl))
      let d := (aR - aL) / 2
      refine ⟨(aR + aL) / 2, bR + d * m, 1, fun _ => d, fun _ => m, fun t => ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rcases le_total m t with hmt | htm
      · rw [hR t hmt, abs_of_nonneg (sub_nonneg.2 hmt)]
        dsimp only [d]; linarith
      · rw [hL t htm, abs_of_nonpos (sub_nonpos.2 htm)]
        dsimp only [d]; linarith
    · let p := B'.max' hB'_ne
      have hp_mem' : p ∈ B' := Finset.max'_mem B' hB'_ne
      have hp_ne : p ≠ m := (Finset.mem_erase.1 hp_mem').1
      have hp_mem : p ∈ B := (Finset.mem_erase.1 hp_mem').2
      have hpm : p < m := lt_of_le_of_ne (Finset.le_max' B p hp_mem) hp_ne
      have hdisj_M : Disjoint (Set.Ioo p m) (B : Set ℝ) := by
        rw [Set.disjoint_left]
        intro t ht htB
        have htm : t ≠ m := ht.2.ne
        have htB' : t ∈ B' := Finset.mem_erase.2 ⟨htm, htB⟩
        have htp : t ≤ p := Finset.le_max' B' t htB'
        linarith [ht.1]
      obtain ⟨aL, bL, hL⟩ :=
        hB (Set.Ioo p m) isPreconnected_Ioo (Set.nonempty_Ioo.2 hpm) hdisj_M
      rw [closure_Ioo hpm.ne] at hL
      have hgm : aL * m + bL = aR * m + bR :=
        (hL m ⟨hpm.le, le_rfl⟩).symm.trans (hR m (Set.mem_Ici.2 le_rfl))
      let d := (aR - aL) / 2
      let g₁ : ℝ → ℝ := fun t => g t - d * |t - m|
      have hg₁_ge : ∀ t, p ≤ t → g₁ t = ((aR + aL) / 2) * t + (bR + d * m) := by
        intro t hpt
        dsimp only [g₁]
        rcases le_total m t with hmt | htm
        · rw [hR t hmt, abs_of_nonneg (sub_nonneg.2 hmt)]
          dsimp only [d]; linarith
        · rw [hL t ⟨hpt, htm⟩, abs_of_nonpos (sub_nonpos.2 htm)]
          dsimp only [d]; linarith
      have hB'_prop : ∀ I : Set ℝ, IsPreconnected I → I.Nonempty → Disjoint I (B' : Set ℝ) →
          ∃ a b : ℝ, ∀ t ∈ closure I, g₁ t = a * t + b := by
        intro I hIc hIne hId
        by_cases hmI : m ∈ I
        · have hsub : I ⊆ Set.Ici p := by
            intro t ht
            by_contra hlt
            rw [Set.mem_Ici, not_le] at hlt
            have hpI : p ∈ I := hIc.ordConnected.out ht hmI ⟨hlt.le, hpm.le⟩
            exact Set.disjoint_left.1 hId hpI hp_mem'
          have hcl : closure I ⊆ Set.Ici p := closure_minimal hsub isClosed_Ici
          exact ⟨(aR + aL) / 2, bR + d * m, fun t ht => hg₁_ge t (hcl ht)⟩
        · have hIdB : Disjoint I (B : Set ℝ) := by
            rw [Set.disjoint_left]
            intro t ht htB
            by_cases htm : t = m
            · exact hmI (htm ▸ ht)
            · exact Set.disjoint_left.1 hId ht (Finset.mem_erase.2 ⟨htm, htB⟩)
          obtain ⟨a₀, b₀, h₀⟩ := hB I hIc hIne hIdB
          obtain ⟨x₀, hx₀⟩ := hIne
          rcases lt_or_gt_of_ne (show x₀ ≠ m by intro h; exact hmI (h ▸ hx₀)) with hlt | hgt
          · have hsub : I ⊆ Set.Iic m := by
              intro t ht
              by_contra hmt
              rw [Set.mem_Iic, not_le] at hmt
              exact hmI (hIc.ordConnected.out hx₀ ht ⟨hlt.le, hmt.le⟩)
            have hcl : closure I ⊆ Set.Iic m := closure_minimal hsub isClosed_Iic
            refine ⟨a₀ + d, b₀ - d * m, fun t ht => ?_⟩
            have htm : t ≤ m := hcl ht
            dsimp only [g₁]
            rw [h₀ t ht, abs_of_nonpos (sub_nonpos.2 htm)]
            ring
          · have hsub : I ⊆ Set.Ici m := by
              intro t ht
              by_contra htm
              rw [Set.mem_Ici, not_le] at htm
              exact hmI (hIc.ordConnected.out ht hx₀ ⟨htm.le, hgt.le⟩)
            have hcl : closure I ⊆ Set.Ici m := closure_minimal hsub isClosed_Ici
            refine ⟨a₀ - d, b₀ + d * m, fun t ht => ?_⟩
            have hmt : m ≤ t := hcl ht
            dsimp only [g₁]
            rw [h₀ t ht, abs_of_nonneg (sub_nonneg.2 hmt)]
            ring
      obtain ⟨a, b, r, c, τ, hg₁_eq⟩ := ih B' hB'_card g₁ hB'_prop
      refine ⟨a, b, r + 1, Fin.cons d c, Fin.cons m τ, fun t => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hgt := hg₁_eq t
      dsimp only [g₁] at hgt
      linarith

private lemma inF_two_dim2_iff (f : (Fin 2 → ℝ) → ℝ) :
    InF 2 2 f ↔
      IsHomCPWL 2 f ∧ ∃ L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∀ x, f x - f (-x) = L x := by
  constructor
  · intro hf
    exact ⟨isDiffMax_imp_isHomCPWL (inF_imp_isDiffMax hf), inF_two_odd_linear hf⟩
  · rintro ⟨hf_cpwl, L, hL⟩
    classical
    let h : (Fin 2 → ℝ) → ℝ := fun x => f x - ((1 / 2 : ℝ) • L) x
    have hh_cpwl : IsHomCPWL 2 h := isHomCPWL_sub hf_cpwl (isHomCPWL_linear ((1 / 2 : ℝ) • L))
    have hh_even : ∀ x, h (-x) = h x := by
      intro x
      dsimp only [h]
      simp only [LinearMap.smul_apply, smul_eq_mul, map_neg]
      have := hL x
      linarith
    rcases hh_cpwl with ⟨hh_cont, hh_hom, S, hS⟩
    let mk2 : ℝ → ℝ → (Fin 2 → ℝ) := fun u v i => if i = 0 then u else v
    let g : ℝ → ℝ := fun t => h (mk2 t 1)
    have hmk2_cont : Continuous (fun t : ℝ => mk2 t 1) := by
      apply continuous_pi
      intro i
      fin_cases i
      · simp only [mk2, Fin.zero_eta, ite_true]
        exact continuous_id
      · change Continuous (fun _ : ℝ => (1 : ℝ))
        exact continuous_const
    have hg_cont : Continuous g := hh_cont.comp hmk2_cont
    let H : Finset (ℝ × ℝ) := S.image (fun M => (M (mk2 1 0), M (mk2 0 1)))
    have hH : ∀ t : ℝ, ∃ p ∈ H, g t = p.1 * t + p.2 := by
      intro t
      obtain ⟨M, hMS, hMt⟩ := hS (mk2 t 1)
      refine ⟨(M (mk2 1 0), M (mk2 0 1)), Finset.mem_image_of_mem _ hMS, ?_⟩
      have hdecomp : mk2 t 1 = t • mk2 1 0 + mk2 0 1 := by
        funext i; fin_cases i <;> simp [mk2]
      dsimp only [g]
      rw [hMt, hdecomp, map_add, map_smul, smul_eq_mul]
      ring
    obtain ⟨B, hB⟩ := piecewise_affine_1d g hg_cont H hH
    obtain ⟨a, b, r, c, τ, hg_eq⟩ := piecewise_affine_abs_decomp B.card B rfl g
      (fun I hIc hIne hId => by
        obtain ⟨p, _, hp⟩ := hB I hIc hIne hId
        exact ⟨p.1, p.2, hp⟩)
    have hh_pos : ∀ x : Fin 2 → ℝ, 0 < x 1 →
        h x = a * x 0 + b * |x 1| + ∑ j : Fin r, c j * |x 0 - τ j * x 1| := by
      intro x hx1
      have hxeq : x = (x 1) • mk2 (x 0 / x 1) 1 := by
        funext i; fin_cases i
        · simp [mk2, mul_div_cancel₀ _ hx1.ne']
        · simp [mk2]
      conv_lhs => rw [hxeq, hh_hom (x 1) hx1.le (mk2 (x 0 / x 1) 1)]
      have hgx := hg_eq (x 0 / x 1)
      dsimp only [g] at hgx
      rw [hgx, mul_add, mul_add, Finset.mul_sum]
      have h1 : x 1 * (a * (x 0 / x 1)) = a * x 0 := by field_simp [hx1.ne']
      have h2 : x 1 * b = b * |x 1| := by rw [abs_of_pos hx1]; ring
      rw [h1, h2]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have habs : x 1 * |x 0 / x 1 - τ j| = |x 0 - τ j * x 1| := by
        rw [← abs_of_pos hx1, ← abs_mul, abs_of_pos hx1]
        congr 1
        field_simp [hx1.ne']
      calc x 1 * (c j * |x 0 / x 1 - τ j|)
          = c j * (x 1 * |x 0 / x 1 - τ j|) := by ring
        _ = c j * |x 0 - τ j * x 1| := by rw [habs]
    have hh_neg : ∀ x : Fin 2 → ℝ, x 1 < 0 →
        h x = -a * x 0 + b * |x 1| + ∑ j : Fin r, c j * |x 0 - τ j * x 1| := by
      intro x hx1
      have hpos : 0 < (-x) 1 := by simp; linarith
      rw [← hh_even x, hh_pos (-x) hpos]
      simp only [Pi.neg_apply, abs_neg]
      have hsum : ∑ j : Fin r, c j * |-x 0 - τ j * -x 1| =
          ∑ j : Fin r, c j * |x 0 - τ j * x 1| := by
        apply Finset.sum_congr rfl
        intro j _
        have : -x 0 - τ j * -x 1 = -(x 0 - τ j * x 1) := by ring
        rw [this, abs_neg]
      rw [hsum]
      ring
    let Fp : (Fin 2 → ℝ) → ℝ := fun x =>
      a * x 0 + b * |x 1| + ∑ j : Fin r, c j * |x 0 - τ j * x 1|
    let Fm : (Fin 2 → ℝ) → ℝ := fun x =>
      -a * x 0 + b * |x 1| + ∑ j : Fin r, c j * |x 0 - τ j * x 1|
    have hFp_cont : Continuous Fp := by
      have hsum : Continuous (fun x : Fin 2 → ℝ => ∑ j : Fin r, c j * |x 0 - τ j * x 1|) :=
        continuous_finsetSum _ (fun j _ => by fun_prop)
      exact ((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1).abs)).add hsum
    have hFm_cont : Continuous Fm := by
      have hsum : Continuous (fun x : Fin 2 → ℝ => ∑ j : Fin r, c j * |x 0 - τ j * x 1|) :=
        continuous_finsetSum _ (fun j _ => by fun_prop)
      exact ((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1).abs)).add hsum
    have ha_zero : a = 0 := by
      let seqP : ℕ → Fin 2 → ℝ := fun k => mk2 1 (1 / ((k : ℝ) + 1))
      let seqN : ℕ → Fin 2 → ℝ := fun k => mk2 1 (-(1 / ((k : ℝ) + 1)))
      have hP_lim : Filter.Tendsto seqP Filter.atTop (nhds (mk2 1 0)) := by
        rw [tendsto_pi_nhds]
        intro i; fin_cases i
        · simp [seqP, mk2]
        · simpa [seqP, mk2] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hN_lim : Filter.Tendsto seqN Filter.atTop (nhds (mk2 1 0)) := by
        rw [tendsto_pi_nhds]
        intro i; fin_cases i
        · simp [seqN, mk2]
        · have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          simpa [seqN, mk2] using h0
      have hEqP : ∀ k, Fp (seqP k) = h (seqP k) := fun k =>
        (hh_pos (seqP k) (by
          simp only [seqP, mk2, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
          positivity)).symm
      have hEqN : ∀ k, Fm (seqN k) = h (seqN k) := fun k =>
        (hh_neg (seqN k) (by
          simp only [seqN, mk2, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith)).symm
      have hlimP : h (mk2 1 0) = Fp (mk2 1 0) :=
        tendsto_nhds_unique (hh_cont.continuousAt.tendsto.comp hP_lim)
          ((hFp_cont.continuousAt.tendsto.comp hP_lim).congr hEqP)
      have hlimN : h (mk2 1 0) = Fm (mk2 1 0) :=
        tendsto_nhds_unique (hh_cont.continuousAt.tendsto.comp hN_lim)
          ((hFm_cont.continuousAt.tendsto.comp hN_lim).congr hEqN)
      have heq_val : Fp (mk2 1 0) = Fm (mk2 1 0) := hlimP.symm.trans hlimN
      simp only [Fp, Fm, mk2, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false,
        abs_zero, mul_zero, add_zero, sub_zero, abs_one, mul_one] at heq_val
      linarith
    have hh_all : ∀ x : Fin 2 → ℝ, h x = b * |x 1| + ∑ j : Fin r, c j * |x 0 - τ j * x 1| := by
      intro x
      rcases lt_trichotomy (x 1) 0 with hx1 | hx1 | hx1
      · simpa [ha_zero] using hh_neg x hx1
      · let seq : ℕ → Fin 2 → ℝ := fun k => mk2 (x 0) (1 / ((k : ℝ) + 1))
        have hxlim : Filter.Tendsto seq Filter.atTop (nhds x) := by
          rw [tendsto_pi_nhds]
          intro i; fin_cases i
          · simp [seq, mk2]
          · simpa [seq, mk2, hx1] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have heq_seq : ∀ k, Fp (seq k) = h (seq k) := fun k =>
          (hh_pos (seq k) (by
            simp only [seq, mk2, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
            positivity)).symm
        have hval := tendsto_nhds_unique (hh_cont.continuousAt.tendsto.comp hxlim)
          ((hFp_cont.continuousAt.tendsto.comp hxlim).congr heq_seq)
        simpa [Fp, ha_zero] using hval
      · simpa [ha_zero] using hh_pos x hx1
    rw [inF_two_iff]
    let u0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let uj : Fin r → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := fun j => LinearMap.proj 0 - τ j • LinearMap.proj 1
    refine ⟨(1 / 2 : ℝ) • L, r + 1, Fin.cons b c, Fin.cons u0 uj, fun x => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, u0, uj, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    have hx := hh_all x
    dsimp only [h] at hx
    simp only [LinearMap.smul_apply, smul_eq_mul] at hx ⊢
    linarith

/-! ### Part 4: Strict Hierarchy Separations and Dimension Threshold -/

private lemma sep_f1 (n : ℕ) (h1 : 1 ≤ n) :
    let f₁ : (Fin n → ℝ) → ℝ := fun x => |x ⟨0, by omega⟩|
    InF n 2 f₁ ∧ ¬ InF n 1 f₁ := by
  intro f₁
  constructor
  · rw [inF_two_iff]
    refine ⟨0, 1, fun _ => 1, fun _ => LinearMap.proj ⟨0, by omega⟩, fun x => ?_⟩
    simp [f₁]
  · intro hf1
    rcases inF_one_iff.1 hf1 with ⟨L, hL⟩
    let e0 : Fin n → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0
    have hpos : L e0 = 1 := by
      have := hL e0
      simp [f₁, e0] at this
      linarith
    have hneg : L (-e0) = 1 := by
      have := hL (-e0)
      simp [f₁, e0] at this
      linarith
    rw [map_neg] at hneg
    linarith

private lemma sep_g (n : ℕ) (h2 : 2 ≤ n) :
    let g : (Fin n → ℝ) → ℝ := fun x => max 0 (max (x ⟨0, by omega⟩) (x ⟨1, by omega⟩))
    InF n 3 g ∧ ¬ InF n 2 g := by
  intro g
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  constructor
  · let M : Fin 3 → (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      fun j => if j = 0 then 0 else if j = 1 then LinearMap.proj idx0 else LinearMap.proj idx1
    refine ⟨1, fun _ => M, fun _ => true, fun x => ?_⟩
    unfold signedSum maxLinear
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ite_true, one_mul]
    have hM_0 : M 0 x = 0 := by simp [M]
    have hM_1 : M 1 x = x idx0 := by simp [M]
    have hM_2 : M 2 x = x idx1 := by simp [M]
    apply le_antisymm
    · apply max_le
      · rw [← hM_0]; exact Finset.le_sup' (fun j : Fin 3 => M j x) (Finset.mem_univ 0)
      · apply max_le
        · rw [← hM_1]; exact Finset.le_sup' (fun j : Fin 3 => M j x) (Finset.mem_univ 1)
        · rw [← hM_2]; exact Finset.le_sup' (fun j : Fin 3 => M j x) (Finset.mem_univ 2)
    · apply Finset.sup'_le
      intro j _
      fin_cases j
      · change M 0 x ≤ max 0 (max (x idx0) (x idx1)); rw [hM_0]; exact le_max_left _ _
      · change M 1 x ≤ max 0 (max (x idx0) (x idx1)); rw [hM_1]
        exact le_max_of_le_right (le_max_left _ _)
      · change M 2 x ≤ max 0 (max (x idx0) (x idx1)); rw [hM_2]
        exact le_max_of_le_right (le_max_right _ _)
  · intro hg2
    rcases inF_two_odd_linear hg2 with ⟨L, hL⟩
    have h01 : idx0 ≠ idx1 := by intro h; simp [idx0, idx1] at h
    let e0 : Fin n → ℝ := fun i => if i = idx0 then 1 else 0
    let e1 : Fin n → ℝ := fun i => if i = idx1 then 1 else 0
    have hLe0 : L e0 = 1 := by
      have := hL e0
      have h1 : g e0 = 1 := by simp [g, e0, idx0]
      have h2' : g (-e0) = 0 := by simp [g, e0, idx0]
      linarith
    have hLe1 : L e1 = 1 := by
      have := hL e1
      have h1 : g e1 = 1 := by simp [g, e1, idx0, idx1, h01]
      have h2' : g (-e1) = 0 := by simp [g, e1, idx0, idx1, h01]
      linarith
    have hLe01 : L (e0 + e1) = 1 := by
      have := hL (e0 + e1)
      have h1 : g (e0 + e1) = 1 := by simp [g, e0, e1, idx0, idx1, h01]
      have h2' : g (-(e0 + e1)) = 0 := by simp [g, e0, e1, idx0, idx1, h01]
      linarith
    rw [map_add] at hLe01
    linarith

private lemma abs_second_diff_zero {a b t : ℝ} (ht : 0 < t) (hsmall : t * |b| < |a|) :
    |a + t * b| + |a - t * b| - 2 * |a| = 0 := by
  have htb : |t * b| < |a| := by rwa [abs_mul, abs_of_pos ht]
  rcases lt_or_gt_of_ne (show a ≠ 0 by intro ha; rw [ha, abs_zero] at htb; linarith [abs_nonneg (t * b)]) with ha | ha
  · rw [abs_of_neg ha] at htb ⊢
    have h1 : a + t * b < 0 := by linarith [le_abs_self (t * b)]
    have h2 : a - t * b < 0 := by linarith [neg_le_abs (t * b)]
    rw [abs_of_neg h1, abs_of_neg h2]
    ring
  · rw [abs_of_pos ha] at htb ⊢
    have h1 : 0 < a + t * b := by linarith [neg_le_abs (t * b)]
    have h2 : 0 < a - t * b := by linarith [le_abs_self (t * b)]
    rw [abs_of_pos h1, abs_of_pos h2]
    ring

private lemma sep_h (n : ℕ) (h3 : 3 ≤ n) :
    let h : (Fin n → ℝ) → ℝ := fun x =>
      max 0 (max (x ⟨0, by omega⟩) (max (x ⟨1, by omega⟩) (x ⟨2, by omega⟩))) +
      max 0 (max (-x ⟨0, by omega⟩) (max (-x ⟨1, by omega⟩) (-x ⟨2, by omega⟩)))
    IsHomCPWL n h ∧ (∀ x, h x - h (-x) = 0) ∧ InF n 4 h ∧ ¬ InF n 2 h := by
  intro h
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  let idx2 : Fin n := ⟨2, by omega⟩
  have hInF4 : InF n 4 h := by
    let M0 : Fin 4 → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun j =>
      if j = 0 then 0 else if j = 1 then LinearMap.proj idx0
      else if j = 2 then LinearMap.proj idx1 else LinearMap.proj idx2
    let M1 : Fin 4 → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun j => -M0 j
    refine ⟨2, (fun i => if i = 0 then M0 else M1), (fun _ => true), fun x => ?_⟩
    unfold signedSum
    rw [Fin.sum_univ_two]
    simp only [ite_true, one_mul, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
    have hM0_0 : M0 0 x = 0 := by simp [M0]
    have hM0_1 : M0 1 x = x idx0 := by simp [M0]
    have hM0_2 : M0 2 x = x idx1 := by simp [M0]
    have hM0_3 : M0 3 x = x idx2 := by simp [M0]
    have hM0 : maxLinear n 4 M0 x = max 0 (max (x idx0) (max (x idx1) (x idx2))) := by
      unfold maxLinear
      apply le_antisymm
      · apply Finset.sup'_le
        intro j _
        fin_cases j
        · simp [M0]
        · simp [M0]
        · simp [M0]
        · simp [M0]
      · apply max_le
        · rw [← hM0_0]; exact Finset.le_sup' (fun j : Fin 4 => M0 j x) (Finset.mem_univ 0)
        · apply max_le
          · rw [← hM0_1]; exact Finset.le_sup' (fun j : Fin 4 => M0 j x) (Finset.mem_univ 1)
          · apply max_le
            · rw [← hM0_2]; exact Finset.le_sup' (fun j : Fin 4 => M0 j x) (Finset.mem_univ 2)
            · rw [← hM0_3]; exact Finset.le_sup' (fun j : Fin 4 => M0 j x) (Finset.mem_univ 3)
    have hM1_0 : M1 0 x = 0 := by simp [M1, M0]
    have hM1_1 : M1 1 x = -x idx0 := by simp [M1, M0]
    have hM1_2 : M1 2 x = -x idx1 := by simp [M1, M0]
    have hM1_3 : M1 3 x = -x idx2 := by simp [M1, M0]
    have hM1 : maxLinear n 4 M1 x = max 0 (max (-x idx0) (max (-x idx1) (-x idx2))) := by
      unfold maxLinear
      apply le_antisymm
      · apply Finset.sup'_le
        intro j _
        fin_cases j
        · simp [M1, M0]
        · simp [M1, M0]
        · simp [M1, M0]
        · simp [M1, M0]
      · apply max_le
        · rw [← hM1_0]; exact Finset.le_sup' (fun j : Fin 4 => M1 j x) (Finset.mem_univ 0)
        · apply max_le
          · rw [← hM1_1]; exact Finset.le_sup' (fun j : Fin 4 => M1 j x) (Finset.mem_univ 1)
          · apply max_le
            · rw [← hM1_2]; exact Finset.le_sup' (fun j : Fin 4 => M1 j x) (Finset.mem_univ 2)
            · rw [← hM1_3]; exact Finset.le_sup' (fun j : Fin 4 => M1 j x) (Finset.mem_univ 3)
    rw [hM0, hM1]
  refine ⟨isDiffMax_imp_isHomCPWL (inF_imp_isDiffMax hInF4), ?_, hInF4, ?_⟩
  · intro x
    dsimp only [h]
    simp only [Pi.neg_apply, neg_neg]
    ring
  · intro hh2
    classical
    rcases inF_two_iff.1 hh2 with ⟨L₀, m, c, u, hu⟩
    let e0 : Fin n → ℝ := fun i => if i = idx0 then 1 else 0
    let e1 : Fin n → ℝ := fun i => if i = idx1 then 1 else 0
    let e2 : Fin n → ℝ := fun i => if i = idx2 then 1 else 0
    let p : ℝ → Fin n → ℝ := fun z => e0 + e1 + z • e2
    let v : Fin n → ℝ := e0 - e1
    let bad : Finset ℝ :=
      (Finset.univ.filter (fun i : Fin m => u i e2 ≠ 0)).image
        (fun i => -(u i (e0 + e1)) / u i e2)
    obtain ⟨z₁, hz₁_mem, hz₁_not⟩ :=
      (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finset bad
    obtain ⟨z₂, hz₂_mem, hz₂_not⟩ :=
      (Set.Ioo_infinite (show (2 : ℝ) < 3 by norm_num)).exists_notMem_finset bad
    have hzero_iff : ∀ z : ℝ, z ∉ bad → ∀ i : Fin m,
        u i (p z) = 0 ↔ u i e2 = 0 ∧ u i (e0 + e1) = 0 := by
      intro z hz i
      have hup : u i (p z) = u i (e0 + e1) + z * u i e2 := by
        simp [p, map_add, map_smul, smul_eq_mul]
      rw [hup]
      constructor
      · intro h0
        have he2 : u i e2 = 0 := by
          by_contra hne
          have hzeq : z = -(u i (e0 + e1)) / u i e2 := by
            field_simp [hne]; linarith
          have hzbad : z ∈ bad := Finset.mem_image.2
            ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩, hzeq.symm⟩
          exact hz hzbad
        exact ⟨he2, by rw [he2, mul_zero, add_zero] at h0; exact h0⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]; ring
    let Spos : Finset ℝ :=
      {1 / 4} ∪
      ((Finset.univ.filter (fun i : Fin m => u i (p z₁) ≠ 0)).image
        (fun i => |u i (p z₁)| / (2 * (|u i v| + 1)))) ∪
      ((Finset.univ.filter (fun i : Fin m => u i (p z₂) ≠ 0)).image
        (fun i => |u i (p z₂)| / (2 * (|u i v| + 1))))
    have hSpos_ne : Spos.Nonempty := ⟨1 / 4, by simp [Spos]⟩
    let t : ℝ := Spos.min' hSpos_ne
    have ht_pos : 0 < t := by
      have hmem := Finset.min'_mem Spos hSpos_ne
      simp only [Spos, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with (h | ⟨i, hi, h⟩) | ⟨i, hi, h⟩
      · linarith
      · dsimp only [t]; rw [← h]
        exact div_pos (abs_pos.2 hi) (by positivity)
      · dsimp only [t]; rw [← h]
        exact div_pos (abs_pos.2 hi) (by positivity)
    have ht_le : t ≤ 1 / 4 := Finset.min'_le Spos (1 / 4) (by simp [Spos])
    have hdiff_eq : ∀ z : ℝ, z ∉ bad →
        (∀ i : Fin m, u i (p z) ≠ 0 → t ≤ |u i (p z)| / (2 * (|u i v| + 1))) →
        h (p z + t • v) + h (p z - t • v) - 2 * h (p z) =
          ∑ i : Fin m, if u i e2 = 0 ∧ u i (e0 + e1) = 0 then c i * (2 * t * |u i v|) else 0 := by
      intro z hz hsmall
      rw [hu (p z + t • v), hu (p z - t • v), hu (p z)]
      have hL0 : L₀ (p z + t • v) + L₀ (p z - t • v) - 2 * L₀ (p z) = 0 := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul]; ring
      have hcomb :
          (L₀ (p z + t • v) + ∑ i : Fin m, c i * |u i (p z + t • v)|) +
          (L₀ (p z - t • v) + ∑ i : Fin m, c i * |u i (p z - t • v)|) -
          2 * (L₀ (p z) + ∑ i : Fin m, c i * |u i (p z)|) =
          ∑ i : Fin m, c i * (|u i (p z + t • v)| + |u i (p z - t • v)| - 2 * |u i (p z)|) := by
        rw [mul_add, Finset.mul_sum]
        have hlin :
            (L₀ (p z + t • v) + ∑ i : Fin m, c i * |u i (p z + t • v)|) +
            (L₀ (p z - t • v) + ∑ i : Fin m, c i * |u i (p z - t • v)|) -
            (2 * L₀ (p z) + ∑ i : Fin m, 2 * (c i * |u i (p z)|)) =
            (L₀ (p z + t • v) + L₀ (p z - t • v) - 2 * L₀ (p z)) +
            ((∑ i : Fin m, c i * |u i (p z + t • v)|) +
             (∑ i : Fin m, c i * |u i (p z - t • v)|) -
             ∑ i : Fin m, 2 * (c i * |u i (p z)|)) := by ring
        rw [hlin, hL0, zero_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hcomb]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi0 : u i (p z) = 0
      · have hcond : u i e2 = 0 ∧ u i (e0 + e1) = 0 := (hzero_iff z hz i).1 hi0
        rw [if_pos hcond]
        simp only [map_add, map_sub, map_smul, smul_eq_mul]
        rw [hi0, zero_add, zero_sub, abs_zero, abs_neg, abs_mul, abs_of_pos ht_pos]
        ring
      · have hcond : ¬ (u i e2 = 0 ∧ u i (e0 + e1) = 0) :=
          fun hc => hi0 ((hzero_iff z hz i).2 hc)
        rw [if_neg hcond]
        simp only [map_add, map_sub, map_smul, smul_eq_mul]
        have hle := hsmall i hi0
        have hdenom : 0 < 2 * (|u i v| + 1) := by positivity
        have hmul : t * (2 * (|u i v| + 1)) ≤ |u i (p z)| := (le_div_iff₀ hdenom).1 hle
        have hlt : t * |u i v| < |u i (p z)| := by nlinarith [abs_nonneg (u i v)]
        rw [abs_second_diff_zero ht_pos hlt, mul_zero]
    have hdiff1 := hdiff_eq z₁ hz₁_not (fun i hi =>
      Finset.min'_le Spos _ (by
        simp only [Spos, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨i, hi, rfl⟩)))
    have hdiff2 := hdiff_eq z₂ hz₂_not (fun i hi =>
      Finset.min'_le Spos _ (by
        simp only [Spos, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨i, hi, rfl⟩))
    have heq_diffs :
        h (p z₁ + t • v) + h (p z₁ - t • v) - 2 * h (p z₁) =
        h (p z₂ + t • v) + h (p z₂ - t • v) - 2 * h (p z₂) := hdiff1.trans hdiff2.symm
    have hp_c0 : ∀ z, p z ⟨0, by omega⟩ = 1 := fun z => by simp [p, e0, e1, e2, idx0, idx1, idx2]
    have hp_c1 : ∀ z, p z ⟨1, by omega⟩ = 1 := fun z => by simp [p, e0, e1, e2, idx0, idx1, idx2]
    have hp_c2 : ∀ z, p z ⟨2, by omega⟩ = z := fun z => by simp [p, e0, e1, e2, idx0, idx1, idx2]
    have hv_c0 : v ⟨0, by omega⟩ = 1 := by simp [v, e0, e1, idx0, idx1]
    have hv_c1 : v ⟨1, by omega⟩ = -1 := by simp [v, e0, e1, idx0, idx1]
    have hv_c2 : v ⟨2, by omega⟩ = 0 := by simp [v, e0, e1, idx0, idx1]
    have hval1_0 : h (p z₁) = 1 := by
      dsimp only [h]
      rw [hp_c0, hp_c1, hp_c2]
      have hz1a : 0 < z₁ := hz₁_mem.1
      have hz1b : z₁ < 1 := hz₁_mem.2
      rw [max_eq_left hz1b.le, max_self, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      rw [max_eq_right (by linarith : (-1 : ℝ) ≤ -z₁),
        max_eq_right (by linarith : (-1 : ℝ) ≤ -z₁),
        max_eq_left (by linarith : -z₁ ≤ 0)]
      ring
    have hval1_p : h (p z₁ + t • v) = 1 + t := by
      dsimp only [h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp_c0, hp_c1, hp_c2, hv_c0, hv_c1, hv_c2]
      have hz1a : 0 < z₁ := hz₁_mem.1
      have hz1b : z₁ < 1 := hz₁_mem.2
      have hm1 : max (1 + t * -1) (z₁ + t * 0) ≤ 1 + t * 1 :=
        max_le (by linarith) (by linarith)
      rw [max_eq_left hm1, max_eq_right (by linarith : (0 : ℝ) ≤ 1 + t * 1)]
      have hm2 : max (-(1 + t * 1)) (max (-(1 + t * -1)) (-(z₁ + t * 0))) ≤ 0 :=
        max_le (by linarith) (max_le (by linarith) (by linarith))
      rw [max_eq_left hm2]
      ring
    have hval1_m : h (p z₁ - t • v) = 1 + t := by
      dsimp only [h]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp_c0, hp_c1, hp_c2, hv_c0, hv_c1, hv_c2]
      have hz1a : 0 < z₁ := hz₁_mem.1
      have hz1b : z₁ < 1 := hz₁_mem.2
      have hm1 : max (1 - t * -1) (z₁ - t * 0) = 1 + t := by
        rw [max_eq_left (by linarith)]; ring
      rw [hm1, max_eq_right (by linarith : 1 - t * 1 ≤ 1 + t),
        max_eq_right (by linarith : (0 : ℝ) ≤ 1 + t)]
      have hm2 : max (-(1 - t * 1)) (max (-(1 - t * -1)) (-(z₁ - t * 0))) ≤ 0 :=
        max_le (by linarith) (max_le (by linarith) (by linarith))
      rw [max_eq_left hm2]
      ring
    have hval2_0 : h (p z₂) = z₂ := by
      dsimp only [h]
      rw [hp_c0, hp_c1, hp_c2]
      have hz2a : 2 < z₂ := hz₂_mem.1
      rw [max_eq_right (by linarith : (1 : ℝ) ≤ z₂),
        max_eq_right (by linarith : (1 : ℝ) ≤ z₂),
        max_eq_right (by linarith : (0 : ℝ) ≤ z₂)]
      have hm2 : max (-1 : ℝ) (max (-1) (-z₂)) ≤ 0 :=
        max_le (by norm_num) (max_le (by norm_num) (by linarith))
      rw [max_eq_left hm2]
      ring
    have hval2_p : h (p z₂ + t • v) = z₂ := by
      dsimp only [h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp_c0, hp_c1, hp_c2, hv_c0, hv_c1, hv_c2]
      have hz2a : 2 < z₂ := hz₂_mem.1
      rw [max_eq_right (by linarith : 1 + t * -1 ≤ z₂ + t * 0),
        max_eq_right (by linarith : 1 + t * 1 ≤ z₂ + t * 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ z₂ + t * 0)]
      have hm2 : max (-(1 + t * 1)) (max (-(1 + t * -1)) (-(z₂ + t * 0))) ≤ 0 :=
        max_le (by linarith) (max_le (by linarith) (by linarith))
      rw [max_eq_left hm2]
      ring
    have hval2_m : h (p z₂ - t • v) = z₂ := by
      dsimp only [h]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp_c0, hp_c1, hp_c2, hv_c0, hv_c1, hv_c2]
      have hz2a : 2 < z₂ := hz₂_mem.1
      rw [max_eq_right (by linarith : 1 - t * -1 ≤ z₂ - t * 0),
        max_eq_right (by linarith : 1 - t * 1 ≤ z₂ - t * 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ z₂ - t * 0)]
      have hm2 : max (-(1 - t * 1)) (max (-(1 - t * -1)) (-(z₂ - t * 0))) ≤ 0 :=
        max_le (by linarith) (max_le (by linarith) (by linarith))
      rw [max_eq_left hm2]
      ring
    rw [hval1_p, hval1_m, hval1_0, hval2_p, hval2_m, hval2_0] at heq_diffs
    linarith

end OMA.S_mo_271918_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_271918_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ f
    exact ⟨OMA.S_mo_271918_c2_Proof.isSingleMax_iff_homCPWL_convex,
      OMA.S_mo_271918_c2_Proof.isNegSingleMax_iff_homCPWL_concave⟩
  · intro n _ f
    exact ⟨OMA.S_mo_271918_c2_Proof.inF_one_iff,
      OMA.S_mo_271918_c2_Proof.inF_two_iff⟩
  · exact OMA.S_mo_271918_c2_Proof.homCPWL_one_imp_inF_two
  · exact OMA.S_mo_271918_c2_Proof.inF_two_dim2_iff
  · exact OMA.S_mo_271918_c2_Proof.sep_f1
  · exact OMA.S_mo_271918_c2_Proof.sep_g
  · exact OMA.S_mo_271918_c2_Proof.sep_h
