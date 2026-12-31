import OMAStatements.S_mo_172837_c2

namespace OMA.P_mo_172837_c2

open scoped BigOperators Classical Matrix

/-! ### Part 1: Cauchy-Binet formula for `det (A * diag w * Bᵀ)` -/

private lemma cauchyBinet {n : ℕ} {E : Type*} [Fintype E] {dec : DecidableEq E} [LinearOrder E]
    (A B : Matrix (Fin n) E ℝ) (w : E → ℝ) :
    ((A * @Matrix.diagonal E ℝ dec _ w) * Bᵀ).det =
      ∑ S ∈ (Finset.univ : Finset E).powersetCard n,
        (∏ e ∈ S, w e) *
          (if hS : S.card = n then
            (A.submatrix id (S.orderEmbOfFin hS)).det *
            (B.submatrix id (S.orderEmbOfFin hS)).det
           else 0) := by
  have hmul : ∀ i j : Fin n, ((A * @Matrix.diagonal E ℝ dec _ w) * Bᵀ) i j =
      ∑ e : E, A i e * w e * B j e := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e]
    · simp [Matrix.diagonal_apply_eq]
    · intro b _ hb; simp [Matrix.diagonal_apply_ne _ hb]
    · intro he; exact False.elim (he (Finset.mem_univ e))
  rw [Matrix.det_apply']
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, ((A * Matrix.diagonal w) * Bᵀ) (σ i) i =
        ∑ f : Fin n → E, ∏ i : Fin n, (A (σ i) (f i) * w (f i) * B i (f i)) := by
    intro σ
    simp_rw [hmul]
    rw [Fintype.prod_sum]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hreorg : ∀ f : Fin n → E,
      (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (A (σ i) (f i) * w (f i) * B i (f i))) =
      (∏ i : Fin n, w (f i)) * (∏ i : Fin n, B i (f i)) * (A.submatrix id f).det := by
    intro f
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
    ring
  simp_rw [hreorg]
  -- Drop non-injective functions f
  have hnoninj : ∀ f : Fin n → E, ¬ Function.Injective f →
      (∏ i : Fin n, w (f i)) * (∏ i : Fin n, B i (f i)) * (A.submatrix id f).det = 0 := by
    intro f hni
    rw [Function.Injective] at hni
    push_neg at hni
    rcases hni with ⟨i, j, hfij, hij⟩
    have hcol : (A.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hij (fun k => by simp [hfij])
    rw [hcol, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin n → E => Function.Injective f) (fun f _ hne => by
    by_contra hni; exact hne (hnoninj f hni))]
  -- Group injective functions f by their image S = Finset.univ.image f ∈ powersetCard n
  have hgroup :
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → E => Function.Injective f),
        (∏ i : Fin n, w (f i)) * (∏ i : Fin n, B i (f i)) * (A.submatrix id f).det) =
      ∑ S ∈ (Finset.univ : Finset E).powersetCard n,
        ∑ f ∈ (Finset.univ.filter (fun f : Fin n → E => Function.Injective f)).filter
          (fun f => Finset.univ.image f = S),
          (∏ i : Fin n, w (f i)) * (∏ i : Fin n, B i (f i)) * (A.submatrix id f).det := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin n → E => Finset.univ.image f)]
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
  rw [hgroup]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
  simp only [hcard, ↓reduceDIte]
  -- Reindex fiber over τ : Equiv.Perm (Fin n) via f = S.orderEmbOfFin hcard ∘ τ
  let emb : Fin n ↪o E := S.orderEmbOfFin hcard
  have hbij :
      (∑ f ∈ (Finset.univ.filter (fun f : Fin n → E => Function.Injective f)).filter
          (fun f => Finset.univ.image f = S),
          (∏ i : Fin n, w (f i)) * (∏ i : Fin n, B i (f i)) * (A.submatrix id f).det) =
      ∑ τ : Equiv.Perm (Fin n),
        (∏ i : Fin n, w (emb (τ i))) * (∏ i : Fin n, B i (emb (τ i))) *
          (A.submatrix id (emb ∘ τ)).det := by
    refine (Finset.sum_bij (fun (τ : Equiv.Perm (Fin n)) _ => (emb ∘ τ : Fin n → E)) ?_ ?_ ?_ ?_).symm
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨emb.injective.comp τ.injective, ?_⟩
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem hcard (τ i)
      · intro he
        have hr : e ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact he
        rcases hr with ⟨j, rfl⟩
        exact ⟨τ.symm j, by simp⟩
    · intro τ₁ _ τ₂ _ h
      exact Equiv.ext fun i => emb.injective (congrFun h i)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨hinj, himg⟩
      -- Build τ : Equiv.Perm (Fin n) with emb ∘ τ = f
      have hmem : ∀ i : Fin n, f i ∈ S := fun i => by rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : Fin n → Fin n := fun i => (S.orderIsoOfFin hcard).symm ⟨f i, hmem i⟩
      have hg_inj : Function.Injective g := by
        intro i j hij
        have := congrArg (fun k => ((S.orderIsoOfFin hcard) k : E)) hij
        simp only [g, OrderIso.apply_symm_apply] at this
        exact hinj this
      let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      ext i
      simp only [Function.comp_apply, τ, Equiv.ofBijective_apply, g, emb]
      exact congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨f i, hmem i⟩)
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      (∏ i : Fin n, w (emb (τ i))) * (∏ i : Fin n, B i (emb (τ i))) * (A.submatrix id (emb ∘ τ)).det =
        (∏ e ∈ S, w e) * (A.submatrix id emb).det *
          ((Equiv.Perm.sign τ : ℝ) * ∏ i : Fin n, B i (emb (τ i))) := by
    intro τ
    have hw : ∏ i : Fin n, w (emb (τ i)) = ∏ e ∈ S, w e := by
      rw [Equiv.prod_comp τ (fun j => w (emb j))]
      have hSimg : S = Finset.univ.image (fun j : Fin n => emb j) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hr : Set.range emb = (S : Set E) := Finset.range_orderEmbOfFin S hcard
        simpa [Set.ext_iff] using (congrFun (congrArg Membership.mem hr) e).symm
      conv_rhs => rw [hSimg]
      rw [Finset.prod_image (fun a _ b _ h => emb.injective h)]
    have hdetA : (A.submatrix id (emb ∘ τ)).det = (Equiv.Perm.sign τ : ℝ) * (A.submatrix id emb).det := by
      have hsub : A.submatrix id (emb ∘ τ) = (A.submatrix id emb).submatrix id τ := rfl
      rw [hsub, Matrix.det_permute']
    rw [hw, hdetA]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_assoc]
  congr 2
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
  rfl

/-! ### Part 2: Incidence matrix factorization of `L(G) + diag d` -/

private abbrev Col (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

private def colEncode {n : ℕ} : Col n → ℕ
  | Sum.inl (u, v) => u.val * n + v.val + n
  | Sum.inr v => v.val

private lemma colEncode_injective {n : ℕ} : Function.Injective (@colEncode n) := by
  intro a b h
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      simp only [colEncode] at h
      have hp2 : p.2.val < n := p.2.isLt
      have hq2 : q.2.val < n := q.2.isLt
      have heq : p.1.val * n + p.2.val = q.1.val * n + q.2.val := by omega
      have h1 : p.1.val = q.1.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
      have h2 : p.2.val = q.2.val := by nlinarith
      exact congrArg Sum.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
    | inr r =>
      simp only [colEncode] at h
      have hr : r.val < n := r.isLt
      omega
  | inr r =>
    cases b with
    | inl q =>
      simp only [colEncode] at h
      have hr : r.val < n := r.isLt
      omega
    | inr s =>
      simp only [colEncode] at h
      exact congrArg Sum.inr (Fin.ext h)

private instance {n : ℕ} : LinearOrder (Col n) :=
  LinearOrder.lift' (@colEncode n) colEncode_injective

private def incMat {n : ℕ} : Matrix (Fin n) (Col n) ℝ :=
  Matrix.of fun x col =>
    match col with
    | Sum.inl (u, v) => if x = u then 1 else if x = v then -1 else 0
    | Sum.inr v => if x = v then 1 else 0

private noncomputable def colWeight {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℝ) : Col n → ℝ
  | Sum.inl (u, v) => if u < v ∧ G.Adj u v then 1 else 0
  | Sum.inr v => d v

private lemma laplacian_add_diag_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → ℝ) :
    G.lapMatrix ℝ + Matrix.diagonal d =
      (incMat (n := n) * Matrix.diagonal (colWeight G d)) * (incMat (n := n))ᵀ := by
  ext x y
  have hmul_eq : ((incMat (n := n) * Matrix.diagonal (colWeight G d)) * (incMat (n := n))ᵀ) x y =
      (∑ p : Fin n × Fin n, incMat (n := n) x (Sum.inl p) * colWeight G d (Sum.inl p) * incMat (n := n) y (Sum.inl p)) +
      (∑ v : Fin n, incMat (n := n) x (Sum.inr v) * colWeight G d (Sum.inr v) * incMat (n := n) y (Sum.inr v)) := by
    have hstep : ((incMat (n := n) * Matrix.diagonal (colWeight G d)) * (incMat (n := n))ᵀ) x y =
        ∑ c : Col n, incMat (n := n) x c * colWeight G d c * incMat (n := n) y c := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [hb]
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    rw [hstep, Fintype.sum_sum_type]
  rw [hmul_eq]
  simp only [Matrix.add_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply, Matrix.of_apply]
  have hsum_r : (∑ v : Fin n, incMat (n := n) x (Sum.inr v) * colWeight G d (Sum.inr v) * incMat (n := n) y (Sum.inr v)) =
      if x = y then d x else 0 := by
    simp only [incMat, Matrix.of_apply, colWeight]
    by_cases hxy : x = y
    · subst hxy
      have : ∀ v : Fin n, (if x = v then (1 : ℝ) else 0) * d v * (if x = v then 1 else 0) =
          if x = v then d v else 0 := fun v => by by_cases h : x = v <;> simp [h]
      simp_rw [this]
      simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hxv : x = v
      · subst hxv; simp [Ne.symm hxy]
      · simp [hxv]
  have hsum_l : (∑ p : Fin n × Fin n, incMat (n := n) x (Sum.inl p) * colWeight G d (Sum.inl p) * incMat (n := n) y (Sum.inl p)) =
      (if x = y then (G.degree x : ℝ) else 0) - (if G.Adj x y then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, G.loopless.irrefl x, sub_zero]
      have hterm : ∀ u v : Fin n,
          incMat (n := n) x (Sum.inl (u, v)) * colWeight G d (Sum.inl (u, v)) * incMat (n := n) x (Sum.inl (u, v)) =
            if (u = x ∧ x < v ∧ G.Adj x v) ∨ (v = x ∧ u < x ∧ G.Adj u x) then 1 else 0 := by
        intro u v
        simp only [incMat, Matrix.of_apply, colWeight]
        by_cases huv : u < v ∧ G.Adj u v
        · have hne : u ≠ v := ne_of_lt huv.1
          by_cases hxu : x = u
          · subst hxu; simp [huv, hne]
          · by_cases hxv : x = v
            · subst hxv; simp [huv, hne.symm, huv.1]
            · simp [huv, hxu, hxv, Ne.symm hxu, Ne.symm hxv]
        · simp only [huv, ↓reduceIte, mul_zero, zero_mul]
          split_ifs with h
          · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> exact False.elim (huv ⟨h1, h2⟩)
          · rfl
      simp_rw [hterm]
      have hsplit : ∀ u v : Fin n,
          (if (u = x ∧ x < v ∧ G.Adj x v) ∨ (v = x ∧ u < x ∧ G.Adj u x) then (1 : ℝ) else 0) =
          (if u = x ∧ x < v ∧ G.Adj x v then 1 else 0) + (if v = x ∧ u < x ∧ G.Adj u x then 1 else 0) := by
        intro u v
        by_cases hA : u = x ∧ x < v ∧ G.Adj x v <;> by_cases hB : v = x ∧ u < x ∧ G.Adj u x
        · exfalso
          rcases hA with ⟨rfl, hlt1, _⟩
          rcases hB with ⟨rfl, hlt2, _⟩
          exact lt_irrefl _ hlt1
        · simp [hA, hB]
        · simp [hA, hB]
        · simp [hA, hB]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h1 : (∑ u : Fin n, ∑ v : Fin n, if u = x ∧ x < v ∧ G.Adj x v then (1 : ℝ) else 0) =
          ((G.neighborFinset x).filter (fun w => x < w)).card := by
        rw [Finset.sum_comm]
        have : ∀ v : Fin n, (∑ u : Fin n, if u = x ∧ x < v ∧ G.Adj x v then (1 : ℝ) else 0) =
            if x < v ∧ G.Adj x v then 1 else 0 := fun v => by
          by_cases hv : x < v ∧ G.Adj x v <;> simp [hv]
        simp_rw [this]
        rw [Finset.sum_boole]
        congr 2; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
      have h2 : (∑ u : Fin n, ∑ v : Fin n, if v = x ∧ u < x ∧ G.Adj u x then (1 : ℝ) else 0) =
          ((G.neighborFinset x).filter (fun w => w < x)).card := by
        have : ∀ u : Fin n, (∑ v : Fin n, if v = x ∧ u < x ∧ G.Adj u x then (1 : ℝ) else 0) =
            if u < x ∧ G.Adj u x then 1 else 0 := fun u => by
          by_cases hu : u < x ∧ G.Adj u x <;> simp [hu]
        simp_rw [this]
        rw [Finset.sum_boole]
        congr 2; ext w; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
      rw [h1, h2, ← Nat.cast_add, ← Finset.card_union_of_disjoint]
      · congr 1
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w
        simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
        · intro hw
          have hne : w ≠ x := (G.ne_of_adj hw).symm
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact Or.inr ⟨hw, hlt⟩
          · exact Or.inl ⟨hw, hlt⟩
      · exact Finset.disjoint_filter.mpr fun w _ h1 h2 => not_lt_of_gt h1 h2
    · simp only [hxy, ↓reduceIte, zero_sub]
      have hterm : ∀ u v : Fin n,
          incMat (n := n) x (Sum.inl (u, v)) * colWeight G d (Sum.inl (u, v)) * incMat (n := n) y (Sum.inl (u, v)) =
            if (u = x ∧ v = y ∧ x < y ∧ G.Adj x y) ∨ (u = y ∧ v = x ∧ y < x ∧ G.Adj x y) then -1 else 0 := by
        intro u v
        simp only [incMat, Matrix.of_apply, colWeight]
        by_cases huv : u < v ∧ G.Adj u v
        · have hne : u ≠ v := ne_of_lt huv.1
          by_cases hxu : x = u
          · subst hxu
            by_cases hyv : y = v
            · subst hyv; simp [huv, hne, hne.symm]
            · simp [huv, hne, hyv, Ne.symm hyv, hxy, Ne.symm hxy]
          · by_cases hxv : x = v
            · subst hxv
              by_cases hyu : y = u
              · subst hyu; simp [huv, hne, hne.symm, huv.2.symm]
              · simp [huv, hne, hne.symm, hyu, Ne.symm hyu, hxy, Ne.symm hxy]
            · simp [huv, hxu, hxv, Ne.symm hxu, Ne.symm hxv]
        · simp only [huv, ↓reduceIte, mul_zero, zero_mul]
          split_ifs with h
          · rcases h with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
            · exact False.elim (huv ⟨h1, h2⟩)
            · exact False.elim (huv ⟨h1, h2.symm⟩)
          · rfl
      simp_rw [hterm]
      by_cases hadj : G.Adj x y
      · rw [if_pos hadj]
        rcases lt_or_gt_of_ne hxy with hlt | hlt
        · have honly : ∀ u v : Fin n,
              (if (u = x ∧ v = y ∧ x < y ∧ G.Adj x y) ∨ (u = y ∧ v = x ∧ y < x ∧ G.Adj x y) then (-1 : ℝ) else 0) =
              if u = x ∧ v = y then -1 else 0 := fun u v => by
            have hnot : ¬ (y < x) := not_lt_of_gt hlt
            by_cases h1 : u = x ∧ v = y
            · rcases h1 with ⟨rfl, rfl⟩
              rw [if_pos (Or.inl ⟨rfl, rfl, hlt, hadj⟩), if_pos ⟨rfl, rfl⟩]
            · simp only [h1, ↓reduceIte, ite_eq_right_iff]
              rintro (⟨rfl, rfl, _, _⟩ | ⟨_, _, h2, _⟩)
              · exact False.elim (h1 ⟨rfl, rfl⟩)
              · exact False.elim (hnot h2)
          simp_rw [honly]
          simp [ite_and]
        · have honly : ∀ u v : Fin n,
              (if (u = x ∧ v = y ∧ x < y ∧ G.Adj x y) ∨ (u = y ∧ v = x ∧ y < x ∧ G.Adj x y) then (-1 : ℝ) else 0) =
              if u = y ∧ v = x then -1 else 0 := fun u v => by
            have hnot : ¬ (x < y) := not_lt_of_gt hlt
            by_cases h1 : u = y ∧ v = x
            · rcases h1 with ⟨rfl, rfl⟩
              rw [if_pos (Or.inr ⟨rfl, rfl, hlt, hadj⟩), if_pos ⟨rfl, rfl⟩]
            · simp only [h1, ↓reduceIte, ite_eq_right_iff]
              rintro (⟨_, _, h2, _⟩ | ⟨rfl, rfl, _, _⟩)
              · exact False.elim (hnot h2)
              · exact False.elim (h1 ⟨rfl, rfl⟩)
          simp_rw [honly]
          simp [ite_and]
      · simp [hadj]
  rw [hsum_l, hsum_r]

/-! ### Part 3: Determinant of a square submatrix of `incMat` -/

private def graphOfEdges {V : Type*} (E : Finset (V × V)) : SimpleGraph V :=
  { Adj := fun u v => u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

private lemma graphOfEdges_le {n : ℕ} {G : SimpleGraph (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : ∀ p ∈ E, p.1 < p.2 ∧ G.Adj p.1 p.2) : graphOfEdges E ≤ G := by
  intro u v h
  rcases h.2 with h1 | h1
  · exact (hE _ h1).2
  · exact (hE _ h1).2.symm

/-- A walk in `graphOfEdges E` from `u` to `v` yields a linear combination of edge columns equal to `e_u - e_v`. -/
private lemma walk_col_comb {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : ∀ p ∈ E, p.1 < p.2) {u v : Fin n} (p : (graphOfEdges E).Walk u v) :
    ∃ c : Fin n × Fin n → ℝ, (∀ e, c e ≠ 0 → e ∈ E) ∧
      ∀ x : Fin n, ∑ e ∈ E, c e * incMat x (Sum.inl e) =
        (if x = u then (1 : ℝ) else 0) - (if x = v then 1 else 0) := by
  induction p with
  | nil =>
    refine ⟨fun _ => 0, fun _ h => False.elim (h rfl), fun x => by simp⟩
  | @cons a b d hab p ih =>
    rcases ih with ⟨c, hsupp, hsum⟩
    rcases hab.2 with hmem | hmem
    · refine ⟨fun e => c e + (if e = (a, b) then 1 else 0), fun e he => ?_, fun x => ?_⟩
      · by_cases h1 : e = (a, b)
        · rwa [h1]
        · simp [h1] at he; exact hsupp e he
      · have hne : a ≠ b := hab.1
        have hstep : incMat x (Sum.inl (a, b)) = (if x = a then (1 : ℝ) else 0) - (if x = b then 1 else 0) := by
          simp only [incMat, Matrix.of_apply]
          by_cases hxa : x = a
          · subst hxa; simp [hne]
          · by_cases hxb : x = b
            · subst hxb; simp [hne.symm]
            · simp [hxa, hxb]
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', hmem, ↓reduceIte]
        rw [hsum x, hstep]; ring
    · refine ⟨fun e => c e + (if e = (b, a) then -1 else 0), fun e he => ?_, fun x => ?_⟩
      · by_cases h1 : e = (b, a)
        · rwa [h1]
        · simp [h1] at he; exact hsupp e he
      · have hne : b ≠ a := hab.1.symm
        have hstep : -incMat x (Sum.inl (b, a)) = (if x = a then (1 : ℝ) else 0) - (if x = b then 1 else 0) := by
          simp only [incMat, Matrix.of_apply]
          by_cases hxb : x = b
          · subst hxb; simp [hne]
          · by_cases hxa : x = a
            · subst hxa; simp [hne.symm]
            · simp [hxa, hxb]
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', hmem, ↓reduceIte]
        rw [hsum x, hstep]; ring

/-- If a matrix `M : Matrix (Fin n) (Fin n) ℝ` has a nonzero column linear dependence, `M.det = 0`. -/
private lemma det_eq_zero_of_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (hc : c ≠ 0) (hMc : M *ᵥ c = 0) : M.det = 0 := by
  by_contra hdet
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have : c = 0 := by
    have h1 := congrArg (M⁻¹ *ᵥ ·) hMc
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  exact hc this

/-- If a matrix `M : Matrix (Fin n) (Fin n) ℝ` has a nonzero row linear dependence, `M.det = 0`. -/
private lemma det_eq_zero_of_vecMul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (hv : v ≠ 0) (hvM : v ᵥ* M = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose]
  refine det_eq_zero_of_mulVec Mᵀ v hv ?_
  rw [Matrix.mulVec_transpose]
  exact hvM

/-- Decompose a column set `S : Finset (Col n)` into its edge set and root set. -/
private def edgesOf {n : ℕ} (S : Finset (Col n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => Sum.inl e ∈ S

private def rootsOf {n : ℕ} (S : Finset (Col n)) : Finset (Fin n) :=
  Finset.univ.filter fun r => Sum.inr r ∈ S

/-- If `det (incMat.submatrix id f) ≠ 0` for injective `f : Fin n → Col n` with valid edges,
then `(graphOfEdges E_S, R_S)` is a rooted spanning forest of `G`. -/
private lemma isRootedForest_of_det_ne_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Col n)} (hcard : S.card = n)
    (hvalid : ∀ e ∈ edgesOf S, e.1 < e.2 ∧ G.Adj e.1 e.2)
    (hdet : (incMat.submatrix id (S.orderEmbOfFin hcard)).det ≠ 0) :
    OMA.S_mo_172837_c2.IsRootedForest G (graphOfEdges (edgesOf S)) (rootsOf S) := by
  let emb := S.orderEmbOfFin hcard
  let M := incMat.submatrix id emb
  set E := edgesOf S
  set R := rootsOf S
  set F := graphOfEdges E
  have hmem_emb : ∀ col ∈ S, ∃ k : Fin n, emb k = col := fun col hcol => by
    have : col ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hcol
    exact this
  -- 1. F ≤ G
  refine ⟨graphOfEdges_le hvalid, ?_, ?_⟩
  · -- 2. F.IsAcyclic: a cycle in F gives a nonzero column dependence in M
    intro v p hp
    -- Extract a simple cycle (or just take first edge e₀ = (v, w) and remaining path w → v not using e₀!)
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ w _ hvw q =>
      -- Since p is a cycle, its edge (v, w) does not appear in q!
      have he_not : s(v, w) ∉ q.edges := by
        have hnd : (SimpleGraph.Walk.cons hvw q).edges.Nodup := hp.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      let e0 : Fin n × Fin n := if v < w then (v, w) else (w, v)
      have he0_mem : e0 ∈ E := by
        rcases hvw.2 with h1 | h1
        · have hlt := (hvalid _ h1).1
          simp [e0, hlt, h1]
        · have hlt := (hvalid _ h1).1
          have hnot : ¬ (v < w) := not_lt_of_gt hlt
          simp [e0, hnot, h1]
      -- Build a walk in graphOfEdges (E.erase e0) from w to v!
      have hq_sub : ∀ e ∈ q.edges, e ≠ s(v, w) := fun e he h => he_not (h ▸ he)
      have hq' : (graphOfEdges (E.erase e0)).Reachable w v := by
        have hstep : ∀ {a b : Fin n} (r : F.Walk a b), (∀ e ∈ r.edges, e ≠ s(v, w)) →
            (graphOfEdges (E.erase e0)).Reachable a b := by
          intro a b r hr
          induction r with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy r' ihr =>
            have hne_edge : s(x, y) ≠ s(v, w) := hr _ (by simp)
            have hxy' : (graphOfEdges (E.erase e0)).Adj x y := by
              refine ⟨hxy.1, ?_⟩
              rcases hxy.2 with h1 | h1
              · refine Or.inl (Finset.mem_erase.mpr ⟨?_, h1⟩)
                intro heq
                apply hne_edge
                by_cases hvw_lt : v < w
                · simp only [e0, hvw_lt, ↓reduceIte, Prod.mk.injEq] at heq
                  rw [heq.1, heq.2]
                · simp only [e0, hvw_lt, ↓reduceIte, Prod.mk.injEq] at heq
                  rw [heq.1, heq.2, Sym2.eq_swap]
              · refine Or.inr (Finset.mem_erase.mpr ⟨?_, h1⟩)
                intro heq
                apply hne_edge
                by_cases hvw_lt : v < w
                · simp only [e0, hvw_lt, ↓reduceIte, Prod.mk.injEq] at heq
                  rw [heq.1, heq.2, Sym2.eq_swap]
                · simp only [e0, hvw_lt, ↓reduceIte, Prod.mk.injEq] at heq
                  rw [heq.1, heq.2]
            exact hxy'.reachable.trans (ihr fun e he => hr e (by simp [he]))
        exact hstep q hq_sub
      rcases hq' with ⟨r⟩
      obtain ⟨c, hsupp, hsum⟩ := walk_col_comb (E := E.erase e0) (fun e he => (hvalid e (Finset.mem_of_mem_erase he)).1) r
      -- Combine with column e0 to get M *ᵥ coeff = 0 with coeff(e0) ≠ 0!
      have he0S : Sum.inl e0 ∈ S := (Finset.mem_filter.mp he0_mem).2
      obtain ⟨k0, hk0⟩ := hmem_emb (Sum.inl e0) he0S
      let sgn : ℝ := if v < w then 1 else -1
      let coeff : Fin n → ℝ := fun k =>
        match emb k with
        | Sum.inl e => if e = e0 then sgn else if e ∈ E.erase e0 then c e else 0
        | Sum.inr _ => 0
      have hcoeff_ne : coeff ≠ 0 := by
        intro h0
        have := congrFun h0 k0
        simp only [coeff, hk0, ↓reduceIte, Pi.zero_apply, sgn] at this
        split_ifs at this <;> norm_num at this
      have hMc : M *ᵥ coeff = 0 := by
        ext x
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.submatrix_apply, id_eq]
        -- Reindex sum over k : Fin n to sum over col ∈ S
        have hSimg : S = Finset.univ.image (fun k : Fin n => emb k) := by
          ext col
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          have hr : Set.range emb = (S : Set (Col n)) := Finset.range_orderEmbOfFin S hcard
          simpa [Set.ext_iff] using (congrFun (congrArg Membership.mem hr) col).symm
        have hsumS : (∑ k : Fin n, incMat x (emb k) * coeff k) =
            ∑ col ∈ S, incMat x col *
              (match col with
               | Sum.inl e => if e = e0 then sgn else if e ∈ E.erase e0 then c e else 0
               | Sum.inr _ => 0) := by
          conv_rhs => rw [hSimg]
          rw [Finset.sum_image (fun a _ b _ h => emb.injective h)]
        rw [hsumS]
        have hEsub : Finset.image Sum.inl E ⊆ S := by
          intro col hcol
          rcases Finset.mem_image.mp hcol with ⟨e, he, rfl⟩
          exact (Finset.mem_filter.mp he).2
        have hsplitS : (∑ col ∈ S, incMat x col *
              (match col with
               | Sum.inl e => if e = e0 then sgn else if e ∈ E.erase e0 then c e else 0
               | Sum.inr _ => 0)) =
            ∑ e ∈ E, incMat x (Sum.inl e) * (if e = e0 then sgn else if e ∈ E.erase e0 then c e else 0) := by
          rw [← Finset.sum_subset hEsub]
          · rw [Finset.sum_image (fun a _ b _ h => Sum.inl.inj h)]
          · intro col hcol hnot
            cases col with
            | inl e =>
              have heE : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩
              exact False.elim (hnot (Finset.mem_image_of_mem _ heE))
            | inr r => simp
        rw [hsplitS, ← Finset.add_sum_erase _ _ he0_mem]
        simp only [↓reduceIte]
        have hrest : (∑ e ∈ E.erase e0, incMat x (Sum.inl e) * (if e = e0 then sgn else if e ∈ E.erase e0 then c e else 0)) =
            ∑ e ∈ E.erase e0, c e * incMat x (Sum.inl e) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hne : e ≠ e0 := (Finset.mem_erase.mp he).1
          simp [hne, he, mul_comm]
        rw [hrest, hsum x]
        have he0_val : incMat x (Sum.inl e0) * sgn =
            (if x = v then (1 : ℝ) else 0) - (if x = w then 1 else 0) := by
          have hne : v ≠ w := hvw.1
          by_cases hlt : v < w
          · simp only [e0, sgn, hlt, ↓reduceIte, mul_one, incMat, Matrix.of_apply]
            by_cases hxv : x = v
            · subst hxv; simp [hne]
            · by_cases hxw : x = w
              · subst hxw; simp [hne.symm]
              · simp [hxv, hxw]
          · simp only [e0, sgn, hlt, ↓reduceIte, incMat, Matrix.of_apply]
            by_cases hxw : x = w
            · subst hxw; simp [hne.symm]
            · by_cases hxv : x = v
              · subst hxv; simp [hne]
              · simp [hxv, hxw]
        rw [he0_val]; ring
      exact hdet (det_eq_zero_of_mulVec M coeff hcoeff_ne hMc)
  · -- 3. Every connected component c of F contains EXACTLY 1 vertex of R
    intro c
    set Rc := Finset.univ.filter fun v : Fin n => v ∈ R ∧ F.connectedComponentMk v = c
    -- Show Rc.card ≠ 0 (by row sum over component c) and Rc.card ≤ 1 (by path between two roots)
    have hge1 : 1 ≤ Rc.card := by
      by_contra hlt
      have h0 : Rc.card = 0 := by omega
      have hempty : ∀ v : Fin n, F.connectedComponentMk v = c → v ∉ R := fun v hv hvR => by
        have : v ∈ Rc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR, hv⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty _ this
      let rowVec : Fin n → ℝ := fun v => if F.connectedComponentMk v = c then 1 else 0
      have hv_ne : rowVec ≠ 0 := by
        intro hzero
        obtain ⟨v0, hv0⟩ := c.exists_rep
        change F.connectedComponentMk v0 = c at hv0
        have := congrFun hzero v0
        simp [rowVec, hv0] at this
      have hvM : rowVec ᵥ* M = 0 := by
        ext k
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Matrix.submatrix_apply, id_eq]
        have hcolS : emb k ∈ S := S.orderEmbOfFin_mem hcard k
        cases hk : emb k with
        | inl e =>
          rcases e with ⟨u, v⟩
          have heE : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hcolS⟩
          have huv_lt := (hvalid _ heE).1
          have huv_adj : F.Adj u v := ⟨ne_of_lt huv_lt, Or.inl heE⟩
          have hcomp : F.connectedComponentMk u = F.connectedComponentMk v :=
            SimpleGraph.ConnectedComponent.sound huv_adj.reachable
          have hne : u ≠ v := ne_of_lt huv_lt
          have hterm : ∀ x : Fin n, rowVec x * incMat x (Sum.inl (u, v)) =
              (if x = u then rowVec u else 0) - (if x = v then rowVec v else 0) := fun x => by
            simp only [incMat, Matrix.of_apply]
            by_cases hxu : x = u
            · subst hxu; simp [hne]
            · by_cases hxv : x = v
              · subst hxv; simp [hne.symm]
              · simp [hxu, hxv]
          simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp [rowVec, hcomp]
        | inr r =>
          have hrR : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hcolS⟩
          have hnot : F.connectedComponentMk r ≠ c := fun hc => hempty r hc hrR
          have hterm : ∀ x : Fin n, rowVec x * incMat x (Sum.inr r) =
              if x = r then rowVec r else 0 := fun x => by
            simp only [incMat, Matrix.of_apply]
            by_cases hxr : x = r <;> simp [hxr]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp [rowVec, hnot]
      exact hdet (det_eq_zero_of_vecMul M rowVec hv_ne hvM)
    have hle1 : Rc.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
      by_contra hne
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have hreach : F.Reachable r₁ r₂ :=
        SimpleGraph.ConnectedComponent.exact (h1.2.trans h2.2.symm)
      rcases hreach with ⟨p⟩
      obtain ⟨c_e, _, hsum⟩ := walk_col_comb (E := E) (fun e he => (hvalid e he).1) p
      have hr1S : Sum.inr r₁ ∈ S := (Finset.mem_filter.mp h1.1).2
      have hr2S : Sum.inr r₂ ∈ S := (Finset.mem_filter.mp h2.1).2
      obtain ⟨k1, hk1⟩ := hmem_emb (Sum.inr r₁) hr1S
      let coeff : Fin n → ℝ := fun k =>
        match emb k with
        | Sum.inl e => if e ∈ E then c_e e else 0
        | Sum.inr r => if r = r₁ then -1 else if r = r₂ then 1 else 0
      have hcoeff_ne : coeff ≠ 0 := by
        intro h0
        have := congrFun h0 k1
        simp [coeff, hk1] at this
      have hMc : M *ᵥ coeff = 0 := by
        ext x
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.submatrix_apply, id_eq]
        have hSimg : S = Finset.univ.image (fun k : Fin n => emb k) := by
          ext col
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          have hr : Set.range emb = (S : Set (Col n)) := Finset.range_orderEmbOfFin S hcard
          simpa [Set.ext_iff] using (congrFun (congrArg Membership.mem hr) col).symm
        have hsumS : (∑ k : Fin n, incMat x (emb k) * coeff k) =
            ∑ col ∈ S, incMat x col *
              (match col with
               | Sum.inl e => if e ∈ E then c_e e else 0
               | Sum.inr r => if r = r₁ then -1 else if r = r₂ then 1 else 0) := by
          conv_rhs => rw [hSimg]
          rw [Finset.sum_image (fun a _ b _ h => emb.injective h)]
        rw [hsumS]
        have hpart : S = Finset.image Sum.inl E ∪ Finset.image Sum.inr R := by
          ext col
          cases col with
          | inl e => simp [E, edgesOf]
          | inr r => simp [R, rootsOf]
        have hdisj : Disjoint (Finset.image Sum.inl E) (Finset.image Sum.inr R) := by
          rw [Finset.disjoint_left]
          intro col h1' h2'
          rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩
          cases h
        rw [hpart, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => Sum.inl.inj h),
            Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)]
        have hL : (∑ e ∈ E, incMat x (Sum.inl e) * (if e ∈ E then c_e e else 0)) =
            (if x = r₁ then (1 : ℝ) else 0) - (if x = r₂ then 1 else 0) := by
          rw [← hsum x]
          refine Finset.sum_congr rfl fun e he => by simp [he, mul_comm]
        have hR : (∑ r ∈ R, incMat x (Sum.inr r) * (if r = r₁ then -1 else if r = r₂ then 1 else 0)) =
            -(if x = r₁ then (1 : ℝ) else 0) + (if x = r₂ then 1 else 0) := by
          have hsub : ({r₁, r₂} : Finset (Fin n)) ⊆ R := by
            intro r hr
            rcases Finset.mem_insert.mp hr with rfl | hr'
            · exact h1.1
            · rw [Finset.mem_singleton.mp hr']; exact h2.1
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hne]
            simp only [incMat, Matrix.of_apply, ↓reduceIte, Ne.symm hne]
            ring
          · intro r _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [hnot.1, hnot.2]
        rw [hL, hR]; ring
      exact hdet (det_eq_zero_of_mulVec M coeff hcoeff_ne hMc)
    omega

/-- Squaring the determinant when row `v₀` has at most one nonzero entry at column `k₀`. -/
private lemma det_sq_of_single_row {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v₀ k₀ : V) (hrow : ∀ k ≠ k₀, M v₀ k = 0)
    (e : {x : V // x ≠ v₀} ≃ {k : V // k ≠ k₀}) :
    M.det ^ 2 = (M v₀ k₀) ^ 2 * (M.submatrix Subtype.val (fun x => (e x).1)).det ^ 2 := by
  let eRow : Unit ⊕ {x : V // x ≠ v₀} ≃ V :=
    { toFun := fun s => match s with | Sum.inl () => v₀ | Sum.inr x => x.1
      invFun := fun x => if h : x = v₀ then Sum.inl () else Sum.inr ⟨x, h⟩
      left_inv := fun s => by
        cases s with
        | inl u => cases u; simp
        | inr x => simp [x.2]
      right_inv := fun x => by
        by_cases h : x = v₀ <;> simp [h] }
  let eCol : Unit ⊕ {x : V // x ≠ v₀} ≃ V :=
    { toFun := fun s => match s with | Sum.inl () => k₀ | Sum.inr x => (e x).1
      invFun := fun k => if h : k = k₀ then Sum.inl () else Sum.inr (e.symm ⟨k, h⟩)
      left_inv := fun s => by
        cases s with
        | inl u => cases u; simp
        | inr x => simp [(e x).2]
      right_inv := fun k => by
        by_cases h : k = k₀
        · simp [h]
        · simp [h] }
  have hblocks : M.submatrix eRow eCol =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => M v₀ k₀)
        (0 : Matrix Unit {x : V // x ≠ v₀} ℝ)
        (Matrix.of fun (x : {x : V // x ≠ v₀}) (_ : Unit) => M x.1 k₀)
        (M.submatrix Subtype.val (fun x => (e x).1)) := by
    ext a b
    cases a <;> cases b <;> simp [eRow, eCol, hrow, (e _).2]
  have hdet_sub : (M.submatrix eRow eCol).det =
      M v₀ k₀ * (M.submatrix Subtype.val (fun x => (e x).1)).det := by
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    simp
  have hdet_perm : (M.submatrix eRow eCol).det ^ 2 = M.det ^ 2 := by
    let σ : Equiv.Perm V := eRow.symm.trans eCol
    have hrew : M.submatrix eRow eCol = Matrix.reindex eRow.symm eRow.symm (M.submatrix id σ) := by
      ext a b; simp [σ, Matrix.reindex_apply]
    rw [hrew, Matrix.det_reindex_self, Matrix.det_permute']
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    nlinarith [hsign]
  rw [← hdet_perm, hdet_sub, mul_pow]

/-- In a rooted spanning forest on a finite vertex type `V`, the determinant of the incidence-root
square matrix has square equal to `1`. -/
private lemma det_sq_eq_one_of_rootedForest :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (R : Finset V) (f : V → (V × V) ⊕ V),
      E.card = m →
      (∀ e ∈ E, e.1 ≠ e.2) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.2 ∧ e₁.2 = e₂.1 → False) →
      Function.Injective f →
      (∀ k : V, match f k with | Sum.inl e => e ∈ E | Sum.inr r => r ∈ R) →
      (∀ e ∈ E, ∃ k : V, f k = Sum.inl e) →
      let F : SimpleGraph V := graphOfEdges E
      F.IsAcyclic →
      (∀ c : F.ConnectedComponent, (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = c).card = 1) →
      (Matrix.of fun (x k : V) =>
        match f k with
        | Sum.inl (u, v) => if x = u then (1 : ℝ) else if x = v then -1 else 0
        | Sum.inr r => if x = r then 1 else 0).det ^ 2 = 1 := by
  intro m
  induction m with
  | zero =>
    intro V _ _ E R f hcard _ _ hinj hmem _ F _ _
    have hE0 : E = ∅ := Finset.card_eq_zero.mp hcard
    have hcol_r : ∀ k : V, ∃ r : V, f k = Sum.inr r := fun k => by
      cases hk : f k with
      | inl e =>
        have := hmem k; rw [hk, hE0] at this; exact False.elim (Finset.notMem_empty _ this)
      | inr r => exact ⟨r, rfl⟩
    choose g hg using hcol_r
    have hg_inj : Function.Injective g := fun a b h => hinj (by rw [hg, hg, h])
    let σ : Equiv.Perm V := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hmat : (Matrix.of fun (x k : V) =>
        match f k with
        | Sum.inl (u, v) => if x = u then (1 : ℝ) else if x = v then -1 else 0
        | Sum.inr r => if x = r then 1 else 0) =
        (1 : Matrix V V ℝ).submatrix id σ := by
      ext x k
      simp only [Matrix.of_apply, hg, Matrix.submatrix_apply, id_eq, Matrix.one_apply, σ,
        Equiv.ofBijective_apply]
    rw [hmat, Matrix.det_permute', Matrix.det_one, mul_one]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact hsign
  | succ m ih =>
    intro V _ _ E R f hcard hne hantisym hinj hmem hsurjE F hacyc hroots
    have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
    rcases hEne with ⟨e₀, he₀⟩
    set c₀ := F.connectedComponentMk e₀.1
    have hc₀_card := hroots c₀
    have hc₀_ne : (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = c₀).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hc₀_ne with ⟨r₀, hr₀⟩
    have hr₀R : r₀ ∈ R := (Finset.mem_filter.mp hr₀).2.1
    have hr₀c : F.connectedComponentMk r₀ = c₀ := (Finset.mem_filter.mp hr₀).2.2
    let compVerts : Finset V := Finset.univ.filter fun v => F.connectedComponentMk v = c₀
    have hcomp_ne : compVerts.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀c⟩⟩
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := compVerts.exists_max_image (F.dist r₀) hcomp_ne
    have hv₀c : F.connectedComponentMk v₀ = c₀ := (Finset.mem_filter.mp hv₀_mem).2
    have hv₀_ne_r₀ : v₀ ≠ r₀ := by
      intro hEq
      have hdist_pos : ∃ u ∈ compVerts, 0 < F.dist r₀ u := by
        by_cases h1 : e₀.1 = r₀
        · refine ⟨e₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hadj : F.Adj e₀.1 e₀.2 := ⟨hne e₀ he₀, Or.inl he₀⟩
            exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
          · have hreach : F.Reachable r₀ e₀.2 := by
              rw [← h1]; exact (SimpleGraph.Adj.reachable ⟨hne e₀ he₀, Or.inl he₀⟩)
            have hne2 : r₀ ≠ e₀.2 := h1 ▸ hne e₀ he₀
            exact SimpleGraph.Reachable.pos_dist_of_ne hreach hne2
        · refine ⟨e₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
          have hreach : F.Reachable r₀ e₀.1 := SimpleGraph.ConnectedComponent.exact hr₀c
          exact SimpleGraph.Reachable.pos_dist_of_ne hreach (Ne.symm h1)
      rcases hdist_pos with ⟨u, hu, hpos⟩
      have hle := hv₀_max u hu
      rw [hEq, SimpleGraph.dist_self] at hle
      omega
    have hv₀_notR : v₀ ∉ R := by
      intro hv₀R
      have h1 : r₀ ∈ Finset.univ.filter (fun v => v ∈ R ∧ F.connectedComponentMk v = c₀) := hr₀
      have h2 : v₀ ∈ Finset.univ.filter (fun v => v ∈ R ∧ F.connectedComponentMk v = c₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀R, hv₀c⟩
      exact hv₀_ne_r₀ (Finset.card_le_one.mp (le_of_eq hc₀_card) v₀ h2 r₀ h1)
    have hreach_v₀ : F.Reachable r₀ v₀ := SimpleGraph.ConnectedComponent.exact (hr₀c.trans hv₀c.symm)
    obtain ⟨p₀, hp₀⟩ := hreach_v₀.exists_walk_length_eq_dist
    let p_rev := p₀.reverse
    cases hpr : p_rev with
    | nil => exact False.elim (hv₀_ne_r₀ rfl)
    | @cons _ w₀ _ hv₀w₀ q₀ =>
      have hw₀_adj : F.Adj v₀ w₀ := hv₀w₀
      have huniq_nbr : ∀ u : V, F.Adj v₀ u → u = w₀ := by
        intro u hu
        by_contra hne_uw
        have hq₀_len : q₀.length + 1 = F.dist r₀ v₀ := by
          have := congrArg SimpleGraph.Walk.length hpr
          simp [p_rev, hp₀] at this
          omega
        have hv₀_not_q₀ : v₀ ∉ q₀.support := by
          intro hmem_q
          have hmem_qr : v₀ ∈ q₀.reverse.support := by simpa using hmem_q
          let hwalk := q₀.reverse.takeUntil v₀ hmem_qr
          have hle1 : F.dist r₀ v₀ ≤ hwalk.length := SimpleGraph.dist_le hwalk
          have hle2 : hwalk.length ≤ q₀.reverse.length := SimpleGraph.Walk.length_takeUntil_le q₀.reverse hmem_qr
          simp only [SimpleGraph.Walk.length_reverse] at hle2
          omega
        have hq₀_path : q₀.IsPath := by
          refine SimpleGraph.Walk.IsPath.mk' ?_
          have hpr_path : p_rev.IsPath := (p₀.isPath_of_length_eq_dist hp₀).reverse
          rw [hpr] at hpr_path
          exact hpr_path.of_cons.support_nodup
        have hu_not_q₀ : u ∉ q₀.support := by
          intro hmem_u
          let q₁ := q₀.takeUntil u hmem_u
          have hq₁_path : q₁.IsPath := hq₀_path.takeUntil hmem_u
          have hv₀_not_q₁ : v₀ ∉ q₁.support := fun h => hv₀_not_q₀ (q₀.support_takeUntil_subset hmem_u h)
          let cyc : F.Walk v₀ v₀ := SimpleGraph.Walk.cons hv₀w₀ (q₁.concat hu.symm)
          have hcyc : cyc.IsCycle := by
            have hpath1 : (SimpleGraph.Walk.cons hv₀w₀ q₁).IsPath :=
              SimpleGraph.Walk.IsPath.cons hq₁_path hv₀_not_q₁
            have hne_edges : s(u, v₀) ∉ (SimpleGraph.Walk.cons hv₀w₀ q₁).edges := by
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
              push_neg
              refine ⟨?_, fun hmem_e => hv₀_not_q₁ (SimpleGraph.Walk.snd_mem_support_of_mem_edges q₁ hmem_e)⟩
              intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hu.ne h1.symm
              · exact hne_uw h1
            have htrail : cyc.IsTrail := by
              have hconcat : cyc = (SimpleGraph.Walk.cons hv₀w₀ q₁).concat hu.symm := rfl
              rw [hconcat]
              refine SimpleGraph.Walk.IsTrail.mk ?_
              rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_append]
              exact ⟨hpath1.isTrail.edges_nodup, List.nodup_singleton _, fun a ha b hb hab =>
                hne_edges (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
            have hnd : cyc.support.tail.Nodup := by
              have hsup : cyc.support.tail = q₁.support ++ [v₀] := by
                simp [cyc, SimpleGraph.Walk.support_concat]
              rw [hsup, List.nodup_append]
              refine ⟨hq₁_path.support_nodup, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
              rw [List.mem_singleton.mp hb] at hab
              exact hv₀_not_q₁ (hab ▸ ha)
            have hne_cyc : cyc ≠ SimpleGraph.Walk.nil := by
              intro h; have hlen := congrArg SimpleGraph.Walk.length h; simp [cyc] at hlen
            exact ⟨⟨htrail, hne_cyc⟩, hnd⟩
          exact hacyc cyc hcyc
        have hpath_u : (SimpleGraph.Walk.cons hu.symm (SimpleGraph.Walk.cons hv₀w₀ q₀)).IsPath := by
          have h1 : (SimpleGraph.Walk.cons hv₀w₀ q₀).IsPath := SimpleGraph.Walk.IsPath.cons hq₀_path hv₀_not_q₀
          refine SimpleGraph.Walk.IsPath.cons h1 ?_
          rw [SimpleGraph.Walk.support_cons, List.mem_cons]
          push_neg
          exact ⟨hu.ne.symm, hu_not_q₀⟩
        have hreach_u : F.Reachable r₀ u := hreach_v₀.trans hu.reachable
        obtain ⟨pu, hpu⟩ := hreach_u.exists_walk_length_eq_dist
        have hpu_path : pu.IsPath := pu.isPath_of_length_eq_dist hpu
        have huniq_walk : pu = (SimpleGraph.Walk.cons hu.symm (SimpleGraph.Walk.cons hv₀w₀ q₀)).reverse :=
          congrArg Subtype.val (hacyc.path_unique ⟨pu, hpu_path⟩ ⟨_, hpath_u.reverse⟩)
        have hdist_u : F.dist r₀ u = F.dist r₀ v₀ + 1 := by
          rw [← hpu, huniq_walk, SimpleGraph.Walk.length_reverse]
          simp [hq₀_len]
        have hu_mem : u ∈ compVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (SimpleGraph.ConnectedComponent.sound hu.reachable).symm.trans hv₀c⟩
        have hle := hv₀_max u hu_mem
        omega
      -- Pick the unique edge e_star ∈ E between v₀ and w₀
      have he_star_ex : ∃ e_star ∈ E, e_star = (v₀, w₀) ∨ e_star = (w₀, v₀) := by
        rcases hw₀_adj.2 with h1 | h1
        · exact ⟨(v₀, w₀), h1, Or.inl rfl⟩
        · exact ⟨(w₀, v₀), h1, Or.inr rfl⟩
      rcases he_star_ex with ⟨e_star, he_star_mem, he_star_eq⟩
      obtain ⟨k₀, hk₀⟩ := hsurjE e_star he_star_mem
      -- Show every edge e ∈ E.erase e_star has e.1 ≠ v₀ and e.2 ≠ v₀
      have hno_v₀ : ∀ e ∈ E.erase e_star, e.1 ≠ v₀ ∧ e.2 ≠ v₀ := by
        intro e he
        rcases Finset.mem_erase.mp he with ⟨hne_es, heE⟩
        have he_ne := hne e heE
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · have hadj : F.Adj v₀ e.2 := ⟨h1 ▸ he_ne, Or.inl (by rwa [← h1])⟩
          have he2 : e.2 = w₀ := huniq_nbr e.2 hadj
          have he_eq : e = (v₀, w₀) := Prod.ext h1 he2
          rcases he_star_eq with rfl | rfl
          · exact hne_es he_eq
          · exact hantisym e heE (w₀, v₀) he_star_mem ⟨h1, he2⟩
        · have hadj : F.Adj v₀ e.1 := ⟨(h2 ▸ he_ne).symm, Or.inr (by rwa [← h2])⟩
          have he1 : e.1 = w₀ := huniq_nbr e.1 hadj
          have he_eq : e = (w₀, v₀) := Prod.ext he1 h2
          rcases he_star_eq with rfl | rfl
          · exact hantisym e heE (v₀, w₀) he_star_mem ⟨he1, h2⟩
          · exact hne_es he_eq
      -- Apply det_sq_of_single_row at (v₀, k₀)!
      let M : Matrix V V ℝ := Matrix.of fun (x k : V) =>
        match f k with
        | Sum.inl (u, v) => if x = u then (1 : ℝ) else if x = v then -1 else 0
        | Sum.inr r => if x = r then 1 else 0
      have hrow_zero : ∀ k ≠ k₀, M v₀ k = 0 := by
        intro k hk
        simp only [M, Matrix.of_apply]
        cases hfk : f k with
        | inl e =>
          have heE : e ∈ E := by have := hmem k; rwa [hfk] at this
          have hne_es : e ≠ e_star := fun h => hk (hinj (by rw [hfk, hk₀, h]))
          have hnv := hno_v₀ e (Finset.mem_erase.mpr ⟨hne_es, heE⟩)
          simp [Ne.symm hnv.1, Ne.symm hnv.2]
        | inr r =>
          have hrR : r ∈ R := by have := hmem k; rwa [hfk] at this
          have hne_vr : v₀ ≠ r := fun h => hv₀_notR (h ▸ hrR)
          simp [hne_vr]
      have hM_piv : (M v₀ k₀) ^ 2 = 1 := by
        simp only [M, Matrix.of_apply, hk₀]
        rcases he_star_eq with rfl | rfl
        · simp
        · simp [hw₀_adj.1]
      -- Build bijection eEquiv : {x : V // x ≠ v₀} ≃ {k : V // k ≠ k₀}
      have hcard_eq : Fintype.card {x : V // x ≠ v₀} = Fintype.card {k : V // k ≠ k₀} := by
        simp [Fintype.card_subtype_compl]
      let eEquiv : {x : V // x ≠ v₀} ≃ {k : V // k ≠ k₀} := Fintype.equivOfCardEq hcard_eq
      rw [show (Matrix.of fun (x k : V) =>
            match f k with
            | Sum.inl (u, v) => if x = u then (1 : ℝ) else if x = v then -1 else 0
            | Sum.inr r => if x = r then 1 else 0) = M from rfl]
      rw [det_sq_of_single_row M v₀ k₀ hrow_zero eEquiv, hM_piv, one_mul]
      -- Construct reduced forest on V' = {x : V // x ≠ v₀}
      let V' := {x : V // x ≠ v₀}
      let E' : Finset (V' × V') := Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ E.erase e_star
      let R' : Finset V' := Finset.univ.filter fun r => r.1 ∈ R
      have hE'_card : E'.card = m := by
        have hbij : E'.card = (E.erase e_star).card := by
          refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
          · intro p hp; exact (Finset.mem_filter.mp hp).2
          · intro p₁ _ p₂ _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
          · intro e he
            have hnv := hno_v₀ e he
            exact ⟨(⟨e.1, hnv.1⟩, ⟨e.2, hnv.2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem he_star_mem, hcard]
        omega
      let f' : V' → (V' × V') ⊕ V' := fun x =>
        match hfk : f (eEquiv x).1 with
        | Sum.inl e =>
          have he_er : e ∈ E.erase e_star := by
            have heE : e ∈ E := by have := hmem (eEquiv x).1; rwa [hfk] at this
            have hne_es : e ≠ e_star := fun h => (eEquiv x).2 (hinj (by rw [hfk, hk₀, h]))
            exact Finset.mem_erase.mpr ⟨hne_es, heE⟩
          Sum.inl (⟨e.1, (hno_v₀ e he_er).1⟩, ⟨e.2, (hno_v₀ e he_er).2⟩)
        | Sum.inr r =>
          have hrR : r ∈ R := by have := hmem (eEquiv x).1; rwa [hfk] at this
          Sum.inr ⟨r, fun h => hv₀_notR (h ▸ hrR)⟩
      have hf'_inl : ∀ k e, f (eEquiv k).1 = Sum.inl e →
          ∃ (h1 : e.1 ≠ v₀) (h2 : e.2 ≠ v₀), f' k = Sum.inl (⟨e.1, h1⟩, ⟨e.2, h2⟩) := by
        intro k e hfk
        have he_er : e ∈ E.erase e_star := by
          have heE : e ∈ E := by have := hmem (eEquiv k).1; rwa [hfk] at this
          have hne_es : e ≠ e_star := fun h => (eEquiv k).2 (hinj (by rw [hfk, hk₀, h]))
          exact Finset.mem_erase.mpr ⟨hne_es, heE⟩
        refine ⟨(hno_v₀ e he_er).1, (hno_v₀ e he_er).2, ?_⟩
        simp only [f']
        split <;> rename_i heq
        · rw [hfk] at heq; cases heq; rfl
        · rw [hfk] at heq; cases heq
      have hf'_inr : ∀ k r, f (eEquiv k).1 = Sum.inr r →
          ∃ (h1 : r ≠ v₀), f' k = Sum.inr ⟨r, h1⟩ := by
        intro k r hfk
        have hrR : r ∈ R := by have := hmem (eEquiv k).1; rwa [hfk] at this
        refine ⟨fun h => hv₀_notR (h ▸ hrR), ?_⟩
        simp only [f']
        split <;> rename_i heq
        · rw [hfk] at heq; cases heq
        · rw [hfk] at heq; cases heq; rfl
      -- Show M.submatrix Subtype.val (fun x => (eEquiv x).1) matches the matrix of f'
      have hmat' : M.submatrix Subtype.val (fun x => (eEquiv x).1) =
          Matrix.of fun (x k : V') =>
            match f' k with
            | Sum.inl (u, v) => if x = u then (1 : ℝ) else if x = v then -1 else 0
            | Sum.inr r => if x = r then 1 else 0 := by
        ext x k
        rcases x with ⟨xv, hxv⟩
        dsimp only [M, Matrix.submatrix_apply, Matrix.of_apply]
        cases hfk : f (eEquiv k).1 with
        | inl e =>
          rcases hf'_inl k e hfk with ⟨_, _, hf'k⟩
          rw [hf'k]; dsimp only
          by_cases h1 : xv = e.1
          · rw [if_pos h1, if_pos (Subtype.ext h1)]
          · rw [if_neg h1, if_neg (fun h => h1 (congrArg Subtype.val h))]
            by_cases h2 : xv = e.2
            · rw [if_pos h2, if_pos (Subtype.ext h2)]
            · rw [if_neg h2, if_neg (fun h => h2 (congrArg Subtype.val h))]
        | inr r =>
          rcases hf'_inr k r hfk with ⟨_, hf'k⟩
          rw [hf'k]; dsimp only
          by_cases h1 : xv = r
          · rw [if_pos h1, if_pos (Subtype.ext h1)]
          · rw [if_neg h1, if_neg (fun h => h1 (congrArg Subtype.val h))]
      rw [hmat']
      -- Verify all IH hypotheses for (E', R', f')!
      let F' : SimpleGraph V' := graphOfEdges E'
      have hF'_le : ∀ u v : V', F'.Adj u v → F.Adj u.1 v.1 := fun u v h => by
        refine ⟨fun h1 => h.1 (Subtype.ext h1), ?_⟩
        rcases h.2 with h1 | h1
        · exact Or.inl (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).2)
        · exact Or.inr (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).2)
      -- Lifting any walk in F' to F
      let hom : F' →g F := ⟨Subtype.val, fun {u v} h => hF'_le u v h⟩
      have hwalk_lift : ∀ {a b : V'}, F'.Walk a b → F.Walk a.1 b.1 := SimpleGraph.Walk.map hom
      have hF'_acyc : F'.IsAcyclic := by
        intro v p hp
        exact hacyc (p.map hom) (hp.map (f := hom) Subtype.val_injective)
      -- Conversely, any simple path in F between a.1 and b.1 (both ≠ v₀) avoids v₀, hence lies in F'!
      have hreach_iff : ∀ a b : V', F'.Reachable a b ↔ F.Reachable a.1 b.1 := fun a b => by
        constructor
        · rintro ⟨p⟩; exact ⟨hwalk_lift p⟩
        · intro hr
          obtain ⟨p, hp⟩ := hr.exists_isPath
          -- Show v₀ ∉ p.support by induction on p (a path whose endpoints are ≠ v₀ cannot pass through degree-1 v₀!)
          have hv₀_not_p_aux : ∀ {x y : V} (q : F.Walk x y), q.IsPath → x ≠ v₀ → y ≠ v₀ → v₀ ∉ q.support := by
            intro x y q
            induction q with
            | nil => intro _ hx _ hmem; simp [hx.symm] at hmem
            | @cons x₁ y₁ z₁ hxy q' ihq =>
              intro hq hx hz hmem
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with rfl | hmem'
              · exact hx rfl
              · by_cases hy : y₁ = v₀
                · subst hy
                  cases q' with
                  | nil => exact hz rfl
                  | @cons _ z₂ _ hyz q'' =>
                    have hx1 : x₁ = w₀ := huniq_nbr x₁ hxy.symm
                    have hz2 : z₂ = w₀ := huniq_nbr z₂ hyz
                    have hnd := hq.support_nodup
                    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                    exact hnd.1 (Or.inr ((hx1.trans hz2.symm) ▸ SimpleGraph.Walk.start_mem_support q''))
                · exact ihq hq.of_cons hy hz hmem'
          have hv₀_not_p : v₀ ∉ p.support := hv₀_not_p_aux p hp a.2 b.2
          -- Every edge of p avoids v₀, so p lifts to a walk in F'!
          have hlift_back : ∀ {x y : V} (q : F.Walk x y), (v₀ ∉ q.support) →
              ∀ (hx : x ≠ v₀) (hy : y ≠ v₀), F'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
            intro x y q
            induction q with
            | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
            | @cons x₁ y₁ z₁ hxy q' ihq =>
              intro hnot hx hz
              have hy : y₁ ≠ v₀ := fun h => hnot (by
                rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support q'))
              have hnot' : v₀ ∉ q'.support := fun h => hnot (by simp [h])
              have hadj' : F'.Adj ⟨x₁, hx⟩ ⟨y₁, hy⟩ := by
                refine ⟨fun h => hxy.1 (congrArg Subtype.val h), ?_⟩
                rcases hxy.2 with h1 | h1
                · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨?_, h1⟩⟩)
                  intro heq
                  rcases he_star_eq with rfl | rfl
                  · exact hx (congrArg Prod.fst heq)
                  · exact hy (congrArg Prod.snd heq)
                · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨?_, h1⟩⟩)
                  intro heq
                  rcases he_star_eq with rfl | rfl
                  · exact hy (congrArg Prod.fst heq)
                  · exact hx (congrArg Prod.snd heq)
              exact hadj'.reachable.trans (ihq hnot' hy hz)
          exact hlift_back p hv₀_not_p a.2 b.2
      -- Now apply IH!
      refine ih E' R' f' hE'_card ?_ ?_ ?_ ?_ ?_ hF'_acyc ?_
      · intro e he
        have heE := Finset.mem_of_mem_erase (Finset.mem_filter.mp he).2
        intro h; exact hne _ heE (congrArg Subtype.val h)
      · intro e₁ he₁ e₂ he₂ ⟨h1, h2⟩
        exact hantisym _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp he₁).2)
          _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp he₂).2)
          ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · intro x y hxy
        simp only [f'] at hxy
        split at hxy <;> split at hxy
        · rename_i e₁ he₁ e₂ he₂
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hxy
          have : e₁ = e₂ := Prod.ext (congrArg Subtype.val hxy.1) (congrArg Subtype.val hxy.2)
          exact eEquiv.injective (Subtype.ext (hinj (by rw [he₁, he₂, this])))
        · cases hxy
        · cases hxy
        · rename_i r₁ hr₁ r₂ hr₂
          simp only [Sum.inr.injEq] at hxy
          have hr_eq : r₁ = r₂ := congrArg Subtype.val hxy
          exact eEquiv.injective (Subtype.ext (hinj (by rw [hr₁, hr₂, hr_eq])))
      · intro k
        cases hfk : f (eEquiv k).1 with
        | inl e =>
          rcases hf'_inl k e hfk with ⟨_, _, hf'k⟩
          rw [hf'k]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
          · intro h; dsimp only at h; exact (eEquiv k).2 (hinj (by rw [hfk, hk₀, ← h]))
          · have := hmem (eEquiv k).1; rwa [hfk] at this
        | inr r =>
          rcases hf'_inr k r hfk with ⟨_, hf'k⟩
          rw [hf'k]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := hmem (eEquiv k).1; rwa [hfk] at this
      · intro e he
        have he_er := (Finset.mem_filter.mp he).2
        obtain ⟨k, hk⟩ := hsurjE (e.1.1, e.2.1) (Finset.mem_of_mem_erase he_er)
        have hkne : k ≠ k₀ := fun h => (Finset.mem_erase.mp he_er).1 (by
          have := hk.symm.trans (h ▸ hk₀); exact Sum.inl.inj this)
        refine ⟨eEquiv.symm ⟨k, hkne⟩, ?_⟩
        simp only [f']
        have hkeq : (eEquiv (eEquiv.symm ⟨k, hkne⟩)).1 = k := by simp
        split
        · rename_i e' heq
          rw [hkeq, hk] at heq
          cases heq; rfl
        · rename_i r heq
          rw [hkeq, hk] at heq
          cases heq
      · -- Every component of F' has exactly 1 root in R'
        intro c'
        obtain ⟨a, ha⟩ := c'.exists_rep
        change F'.connectedComponentMk a = c' at ha
        subst ha
        have hbij_roots :
            (Finset.univ.filter fun v : V' => v ∈ R' ∧ F'.connectedComponentMk v = F'.connectedComponentMk a).card =
            (Finset.univ.filter fun v : V => v ∈ R ∧ F.connectedComponentMk v = F.connectedComponentMk a.1).card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            rcases (Finset.mem_filter.mp hv).2 with ⟨hvR, hvc⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvR).2, ?_⟩
            exact SimpleGraph.ConnectedComponent.sound ((hreach_iff v a).mp (SimpleGraph.ConnectedComponent.exact hvc))
          · intro v₁ _ v₂ _ h; exact Subtype.ext h
          · intro v hv
            rcases (Finset.mem_filter.mp hv).2 with ⟨hvR, hvc⟩
            have hvne : v ≠ v₀ := fun h => hv₀_notR (h ▸ hvR)
            refine ⟨⟨v, hvne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩, ?_⟩, rfl⟩
            exact SimpleGraph.ConnectedComponent.sound ((hreach_iff ⟨v, hvne⟩ a).mpr (SimpleGraph.ConnectedComponent.exact hvc))
        rw [hbij_roots, hroots (F.connectedComponentMk a.1)]

/-- Every rooted spanning forest `(F, R)` on `V` has `|E(F)| + |R| = |V|`. -/
private lemma card_edges_add_card_roots {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (E : Finset (V × V)) (R : Finset V),
      E.card = m →
      (∀ e ∈ E, e.1 ≠ e.2) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.2 ∧ e₁.2 = e₂.1 → False) →
      let F : SimpleGraph V := graphOfEdges E
      F.IsAcyclic →
      (∀ c : F.ConnectedComponent, (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = c).card = 1) →
      E.card + R.card = Fintype.card V := by
  -- Proof by induction on m = E.card using the exact same leaf-deletion or edge-addition!
  -- Actually even simpler: prove directly from `det_sq_eq_one_of_rootedForest`? No, prove by induction on E.card!
  -- Wait: for an acyclic graph F, deleting ANY edge e = (u, v) ∈ E increases #components by 1!
  -- So adding ONE vertex from the new unrooted component to R gives a rooted forest with E.card - 1 edges and R.card + 1 roots!
  -- OMG!! THAT'S A 20-LINE INDUCTION WITHOUT EVEN NEEDING A LEAF!!
  intro m
  induction m with
  | zero =>
    intro E R hcard _ _ F _ hroots
    have hE0 : E = ∅ := Finset.card_eq_zero.mp hcard
    rw [hcard, zero_add]
    have hR : R = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      have hc := hroots (F.connectedComponentMk v)
      have hc_pos : 0 < (Finset.univ.filter fun u => u ∈ R ∧ F.connectedComponentMk u = F.connectedComponentMk v).card := by
        rw [hc]; exact Nat.zero_lt_one
      rcases Finset.card_pos.mp hc_pos with ⟨r, hr⟩
      rcases (Finset.mem_filter.mp hr).2 with ⟨hrR, hrc⟩
      have hreach : F.Reachable r v := SimpleGraph.ConnectedComponent.exact hrc
      rcases hreach with ⟨p⟩
      cases p with
      | nil => exact hrR
      | cons hadj _ =>
        rcases hadj.2 with h1 | h1 <;> rw [hE0] at h1 <;> exact False.elim (Finset.notMem_empty _ h1)
    rw [hR, Finset.card_univ]
  | succ m ih =>
    intro E R hcard hne hantisym F hacyc hroots
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    let E' := E.erase e₀
    let F' : SimpleGraph V := graphOfEdges E'
    have hF'_le : F' ≤ F := fun u v h => ⟨h.1, h.2.imp Finset.mem_of_mem_erase Finset.mem_of_mem_erase⟩
    have hF'_acyc : F'.IsAcyclic := fun v p hp => hacyc (p.map (SimpleGraph.Hom.ofLE hF'_le)) (hp.mapLe hF'_le)
    -- In F', e₀.1 and e₀.2 are NOT reachable (else adding e₀ creates a cycle in F)!
    have hnot_reach : ¬ F'.Reachable e₀.1 e₀.2 := by
      intro hr
      obtain ⟨p, hp⟩ := hr.exists_isPath
      have hpF : (p.map (SimpleGraph.Hom.ofLE hF'_le)).IsPath := hp.mapLe hF'_le
      have hadjF : F.Adj e₀.2 e₀.1 := ⟨(hne e₀ he₀).symm, Or.inr he₀⟩
      have he_not : s(e₀.2, e₀.1) ∉ (p.map (SimpleGraph.Hom.ofLE hF'_le)).edges := by
        intro hmem
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
        rcases hmem with ⟨e', he', heq⟩
        have hstep : ∀ {a b : V} (q : F'.Walk a b), e' ∈ q.edges →
            Sym2.map (SimpleGraph.Hom.ofLE hF'_le) e' = s(e₀.2, e₀.1) → False := by
          intro a b q
          induction q with
          | nil => intro h; simp at h
          | @cons x y z hxy q' ihq =>
            intro hmem_e heq'
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_e
            rcases hmem_e with rfl | hmem_e
            · simp only [SimpleGraph.Hom.ofLE_apply, Sym2.map_pair_eq, Sym2.eq_iff] at heq'
              rcases hxy.2 with h1 | h1 <;> rcases Finset.mem_erase.mp h1 with ⟨hne0, hE1⟩
              · rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hantisym _ hE1 _ he₀ ⟨rfl, rfl⟩
                · exact hne0 rfl
              · rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hne0 rfl
                · exact hantisym _ hE1 _ he₀ ⟨rfl, rfl⟩
            · exact ihq hmem_e heq'
        exact hstep p he' heq
      let cyc : F.Walk e₀.1 e₀.1 := (p.map (SimpleGraph.Hom.ofLE hF'_le)).concat hadjF
      have hcyc : cyc.IsCycle := by
        have htrail : cyc.IsTrail := by
          refine SimpleGraph.Walk.IsTrail.mk ?_
          rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_append]
          exact ⟨hpF.isTrail.edges_nodup, List.nodup_singleton _, fun a ha b hb hab =>
            he_not (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
        have hne_nil : cyc ≠ SimpleGraph.Walk.nil := by
          intro h
          have hlen := congrArg SimpleGraph.Walk.length h
          simp [cyc] at hlen
        have hnd : cyc.support.tail.Nodup := by
          let q0 : F.Walk e₀.1 e₀.2 := p.map (SimpleGraph.Hom.ofLE hF'_le)
          have hq0_nd : q0.support.Nodup := hpF.support_nodup
          have htail_concat : ∀ {a b : V} (q : F.Walk a b) (hba : F.Adj b a),
              a ≠ b → (q.concat hba).support.tail = q.support.tail ++ [a] := by
            intro a b q hba hab
            cases q with
            | nil => exact False.elim (hab rfl)
            | cons _ _ => simp [SimpleGraph.Walk.support_concat]
          have hcyc_eq : cyc = q0.concat hadjF := rfl
          rw [hcyc_eq, htail_concat q0 hadjF (hne e₀ he₀)]
          have hsup_eq : ∀ {a b : V} (q : F.Walk a b), a ≠ b → q.support = a :: q.support.tail := by
            intro a b q hab
            cases q with
            | nil => exact False.elim (hab rfl)
            | cons _ _ => rfl
          rw [hsup_eq q0 (hne e₀ he₀), List.nodup_cons] at hq0_nd
          rw [List.nodup_append]
          exact ⟨hq0_nd.2, List.nodup_singleton _, fun x hx y hy hxy => by
            have hxeq : x = e₀.1 := hxy.trans (List.mem_singleton.mp hy)
            subst hxeq
            exact hq0_nd.1 hx⟩
        exact ⟨⟨htrail, hne_nil⟩, hnd⟩
      exact hacyc cyc hcyc
    -- Every vertex reachable from e₀.1 in F is reachable in F' from EITHER e₀.1 or e₀.2!
    have hsplit : ∀ v : V, F.Reachable e₀.1 v → F'.Reachable e₀.1 v ∨ F'.Reachable e₀.2 v := by
      intro v hr
      obtain ⟨p, hp⟩ := hr.exists_isPath
      -- Split at last occurrence of e₀ if any
      have hwalk : ∀ {a b : V} (q : F.Walk a b),
          F'.Reachable a b ∨ (F'.Reachable e₀.1 b ∨ F'.Reachable e₀.2 b) := by
        intro a b q
        induction q with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons x y z hxy q' ihq =>
          rcases ihq with h1 | h2
          · by_cases hxy' : F'.Adj x y
            · exact Or.inl (hxy'.reachable.trans h1)
            · -- Then edge (x, y) MUST be e₀!
              have hxy_e0 : (x = e₀.1 ∧ y = e₀.2) ∨ (x = e₀.2 ∧ y = e₀.1) := by
                rcases hxy.2 with h1' | h1'
                · by_cases heq : (x, y) = e₀
                  · exact Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
                  · exact False.elim (hxy' ⟨hxy.1, Or.inl (Finset.mem_erase.mpr ⟨heq, h1'⟩)⟩)
                · by_cases heq : (y, x) = e₀
                  · exact Or.inr ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
                  · exact False.elim (hxy' ⟨hxy.1, Or.inr (Finset.mem_erase.mpr ⟨heq, h1'⟩)⟩)
              rcases hxy_e0 with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr (Or.inr h1)
              · exact Or.inr (Or.inl h1)
          · exact Or.inr h2
      rcases hwalk p with h1 | h2
      · exact Or.inl h1
      · exact h2
    -- In F, the component of e₀.1 has unique root r₀ ∈ R, which is reachable in F' from exactly one of e₀.1, e₀.2!
    set c₀ := F.connectedComponentMk e₀.1
    rcases Finset.card_pos.mp (by rw [hroots c₀]; omega : 0 < _) with ⟨r₀, hr₀⟩
    rcases (Finset.mem_filter.mp hr₀).2 with ⟨hr₀R, hr₀c⟩
    have hr₀_reach : F.Reachable e₀.1 r₀ := SimpleGraph.ConnectedComponent.exact hr₀c.symm
    -- Pick newRoot = e₀.2 if F'.Reachable e₀.1 r₀ else e₀.1!
    let newRoot : V := if F'.Reachable e₀.1 r₀ then e₀.2 else e₀.1
    have hnew_notR : newRoot ∉ R := by
      intro hmem
      have hsame_F : F.connectedComponentMk newRoot = c₀ := by
        dsimp only [newRoot]
        split_ifs
        · have hadj : F.Adj e₀.1 e₀.2 := ⟨hne e₀ he₀, Or.inl he₀⟩
          exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
        · rfl
      have hEq : newRoot = r₀ := Finset.card_le_one.mp (le_of_eq (hroots c₀))
        newRoot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, hsame_F⟩) r₀ hr₀
      dsimp only [newRoot] at hEq
      split_ifs at hEq with hr1
      · exact hnot_reach (hEq ▸ hr1)
      · exact hr1 (hEq ▸ SimpleGraph.Reachable.refl _)
    let R' := insert newRoot R
    have hroots' : ∀ c' : F'.ConnectedComponent,
        (Finset.univ.filter fun v => v ∈ R' ∧ F'.connectedComponentMk v = c').card = 1 := by
      intro c'
      obtain ⟨a, ha⟩ := c'.exists_rep
      change F'.connectedComponentMk a = c' at ha
      subst ha
      by_cases ha_c0 : F.connectedComponentMk a = c₀
      · -- a is in the split component: reachable in F' from e₀.1 or e₀.2
        have hcomp_new : F'.Reachable e₀.1 r₀ → (F'.Reachable e₀.1 a ↔ ¬ F'.Reachable e₀.2 a) := fun _ =>
          ⟨fun h1 h2 => hnot_reach (h1.trans h2.symm), fun hn => (hsplit a (SimpleGraph.ConnectedComponent.exact ha_c0.symm)).resolve_right hn⟩
        by_cases hreach_new : F'.Reachable a newRoot
        · -- Unique root in this component is newRoot!
          have heq_set : (Finset.univ.filter fun v => v ∈ R' ∧ F'.connectedComponentMk v = F'.connectedComponentMk a) = {newRoot} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, R', Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hvR, hvc⟩
              · rfl
              · -- Then v ∈ R and F.connectedComponentMk v = c₀, so v = r₀!
                have hvF : F.connectedComponentMk v = c₀ :=
                  (SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact hvc).map (SimpleGraph.Hom.ofLE hF'_le))).trans ha_c0
                have hv_r0 : v = r₀ := Finset.card_le_one.mp (le_of_eq (hroots c₀))
                  v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR, hvF⟩) r₀ hr₀
                have hrr : F'.Reachable r₀ newRoot := (hv_r0 ▸ SimpleGraph.ConnectedComponent.exact hvc).trans hreach_new
                dsimp only [newRoot] at hrr
                split_ifs at hrr with hr1
                · exact False.elim (hnot_reach (hr1.trans hrr))
                · exact False.elim (hr1 hrr.symm)
            · rintro rfl
              exact ⟨Or.inl rfl, (SimpleGraph.ConnectedComponent.sound hreach_new).symm⟩
          rw [heq_set, Finset.card_singleton]
        · -- Unique root in this component is r₀!
          have hreach_r0 : F'.Reachable a r₀ := by
            rcases hsplit a (SimpleGraph.ConnectedComponent.exact ha_c0.symm) with ha1 | ha2 <;>
            rcases hsplit r₀ hr₀_reach with hr1 | hr2
            · exact ha1.symm.trans hr1
            · exfalso; apply hreach_new; dsimp only [newRoot]
              have hnot1 : ¬ F'.Reachable e₀.1 r₀ := fun h => hnot_reach (h.trans hr2.symm)
              simp only [hnot1, ↓reduceIte]; exact ha1.symm
            · exfalso; apply hreach_new; dsimp only [newRoot]
              simp only [hr1, ↓reduceIte]; exact ha2.symm
            · exact ha2.symm.trans hr2
          have heq_set : (Finset.univ.filter fun v => v ∈ R' ∧ F'.connectedComponentMk v = F'.connectedComponentMk a) = {r₀} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, R', Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hvR, hvc⟩
              · exact False.elim (hreach_new (SimpleGraph.ConnectedComponent.exact hvc).symm)
              · have hvF : F.connectedComponentMk v = c₀ :=
                  (SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact hvc).map (SimpleGraph.Hom.ofLE hF'_le))).trans ha_c0
                exact Finset.card_le_one.mp (le_of_eq (hroots c₀))
                  v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR, hvF⟩) r₀ hr₀
            · rintro rfl
              exact ⟨Or.inr hr₀R, (SimpleGraph.ConnectedComponent.sound hreach_r0).symm⟩
          rw [heq_set, Finset.card_singleton]
      · -- a is NOT in c₀: its component in F' equals its component in F!
        have heq_set : (Finset.univ.filter fun v => v ∈ R' ∧ F'.connectedComponentMk v = F'.connectedComponentMk a) =
            (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = F.connectedComponentMk a) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, R', Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hvR, hvc⟩
            · exfalso
              have hF1 : F.connectedComponentMk newRoot = F.connectedComponentMk a :=
                SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact hvc).map (SimpleGraph.Hom.ofLE hF'_le))
              have hF2 : F.connectedComponentMk newRoot = c₀ := by
                dsimp only [newRoot]; split_ifs
                · have hadj : F.Adj e₀.1 e₀.2 := ⟨hne e₀ he₀, Or.inl he₀⟩
                  exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
                · rfl
              exact ha_c0 (hF1.symm.trans hF2)
            · exact ⟨hvR, SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact hvc).map (SimpleGraph.Hom.ofLE hF'_le))⟩
          · rintro ⟨hvR, hvc⟩
            refine ⟨Or.inr hvR, SimpleGraph.ConnectedComponent.sound ?_⟩
            -- Any path in F from v to a cannot use e₀ (else F.connectedComponentMk a = c₀)!
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hvc
            have hp_sub : ∀ {x y : V} (q : F.Walk x y), F.connectedComponentMk y ≠ c₀ → F'.Reachable x y := by
              intro x y q
              induction q with
              | nil => intro _; exact SimpleGraph.Reachable.refl _
              | @cons x₁ y₁ z₁ hxy q' ihq =>
                intro hz
                have hxy' : F'.Adj x₁ y₁ := by
                  refine ⟨hxy.1, ?_⟩
                  rcases hxy.2 with h1 | h1
                  · refine Or.inl (Finset.mem_erase.mpr ⟨fun heq => hz ?_, h1⟩)
                    have hx1 : x₁ = e₀.1 := congrArg Prod.fst heq
                    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Walk.cons hxy q').reachable).symm.trans (hx1 ▸ rfl)
                  · refine Or.inr (Finset.mem_erase.mpr ⟨fun heq => hz ?_, h1⟩)
                    have hy1 : y₁ = e₀.1 := congrArg Prod.fst heq
                    exact (SimpleGraph.ConnectedComponent.sound q'.reachable).symm.trans (hy1 ▸ rfl)
                exact hxy'.reachable.trans (ihq hz)
            exact hp_sub p ha_c0
        rw [heq_set, hroots (F.connectedComponentMk a)]
    have hE'_card : E'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
    have hih := ih E' R' hE'_card (fun e he => hne e (Finset.mem_of_mem_erase he))
      (fun e₁ h1 e₂ h2 => hantisym e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2))
      hF'_acyc hroots'
    rw [Finset.card_insert_of_notMem hnew_notR, hE'_card] at hih
    omega

/-! ### Part 4: Assembling the Determinant and All-Cofactors Formulas -/

private lemma part1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n → ℝ) :
    (G.lapMatrix ℝ + Matrix.diagonal d).det =
      ∑ p ∈ (Finset.univ : Finset (SimpleGraph (Fin n) × Finset (Fin n))).filter
        (fun p => OMA.S_mo_172837_c2.IsRootedForest G p.1 p.2), ∏ r ∈ p.2, d r := by
  rw [laplacian_add_diag_eq G d, cauchyBinet]
  -- Simplify each S ∈ powersetCard n
  have hterm : ∀ S ∈ (Finset.univ : Finset (Col n)).powersetCard n,
      (∏ e ∈ S, colWeight G d e) *
        (if hS : S.card = n then
          (incMat.submatrix id (S.orderEmbOfFin hS)).det *
          (incMat.submatrix id (S.orderEmbOfFin hS)).det
         else 0) =
      if (∀ e ∈ edgesOf S, e.1 < e.2 ∧ G.Adj e.1 e.2) ∧
          OMA.S_mo_172837_c2.IsRootedForest G (graphOfEdges (edgesOf S)) (rootsOf S)
      then ∏ r ∈ rootsOf S, d r else 0 := by
    intro S hS
    have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
    simp only [hcard, ↓reduceDIte]
    by_cases hvalid : ∀ e ∈ edgesOf S, e.1 < e.2 ∧ G.Adj e.1 e.2
    · -- Compute ∏ e ∈ S, colWeight G d e = ∏ r ∈ rootsOf S, d r
      have hpart : S = Finset.image Sum.inl (edgesOf S) ∪ Finset.image Sum.inr (rootsOf S) := by
        ext col; cases col <;> simp [edgesOf, rootsOf]
      have hdisj : Disjoint (Finset.image Sum.inl (edgesOf S)) (Finset.image Sum.inr (rootsOf S)) := by
        rw [Finset.disjoint_left]; intro col h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hprod_w : ∏ col ∈ S, colWeight G d col = ∏ r ∈ rootsOf S, d r := by
        conv_lhs => rw [hpart]
        rw [Finset.prod_union hdisj,
            Finset.prod_image (fun a _ b _ h => Sum.inl.inj h),
            Finset.prod_image (fun a _ b _ h => Sum.inr.inj h)]
        have h1 : ∏ e ∈ edgesOf S, colWeight G d (Sum.inl e) = 1 :=
          Finset.prod_eq_one fun e he => by simp [colWeight, hvalid e he]
        rw [h1, one_mul]; rfl
      rw [hprod_w]
      by_cases hrf : OMA.S_mo_172837_c2.IsRootedForest G (graphOfEdges (edgesOf S)) (rootsOf S)
      · rw [if_pos ⟨hvalid, hrf⟩]
        have hsq : (incMat.submatrix id (S.orderEmbOfFin hcard)).det ^ 2 = 1 := by
          let emb := S.orderEmbOfFin hcard
          have hmat_eq : incMat.submatrix id emb =
              Matrix.of fun (x k : Fin n) =>
                match emb k with
                | Sum.inl (u, v) => if x = u then (1 : ℝ) else if x = v then -1 else 0
                | Sum.inr r => if x = r then 1 else 0 := by
            ext x k; cases hk : emb k <;> simp [incMat, hk]
          rw [hmat_eq]
          convert det_sq_eq_one_of_rootedForest (edgesOf S).card (edgesOf S) (rootsOf S) emb rfl
            (fun e he => ne_of_lt (hvalid e he).1)
            (fun e₁ h1 e₂ h2 ⟨ha, hb⟩ => lt_asymm (hvalid e₁ h1).1 (ha ▸ hb ▸ (hvalid e₂ h2).1))
            emb.injective
            (fun k => by
              have hkS : emb k ∈ S := S.orderEmbOfFin_mem hcard k
              cases hfk : emb k with
              | inl e => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfk ▸ hkS⟩
              | inr r => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfk ▸ hkS⟩)
            (fun e he => by
              have heS : Sum.inl e ∈ S := (Finset.mem_filter.mp he).2
              have : Sum.inl e ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact heS
              exact this)
            hrf.2.1 (by convert hrf.2.2)
          · cases emb _ <;> simp
        rw [← sq, hsq, mul_one]
      · rw [if_neg (fun h => hrf h.2)]
        have hdet0 : (incMat.submatrix id (S.orderEmbOfFin hcard)).det = 0 := by
          by_contra hne
          exact hrf (isRootedForest_of_det_ne_zero hcard hvalid hne)
        rw [hdet0, mul_zero, mul_zero]
    · simp only [hvalid, false_and, ↓reduceIte]
      push_neg at hvalid
      rcases hvalid with ⟨e, heE, hbad⟩
      have heS : Sum.inl e ∈ S := (Finset.mem_filter.mp heE).2
      have hw0 : colWeight G d (Sum.inl e) = 0 := by
        simp only [colWeight, ite_eq_right_iff]
        intro ⟨h1, h2⟩; exact False.elim (hbad h1 h2)
      rw [Finset.prod_eq_zero heS hw0, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  -- Bijection between filtered S ∈ powersetCard n and filtered (F, R) with IsRootedForest G F R!
  refine Finset.sum_bij (fun S _ => (graphOfEdges (edgesOf S), rootsOf S)) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact hS.2.2
  · intro S₁ hS₁ S₂ hS₂ heq
    have hval1 := (Finset.mem_filter.mp hS₁).2.1
    have hval2 := (Finset.mem_filter.mp hS₂).2.1
    simp only [Prod.mk.injEq] at heq
    ext col
    cases col with
    | inl e =>
      constructor <;> intro hmem
      · have he1 : e ∈ edgesOf S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        have hadj1 : (graphOfEdges (edgesOf S₁)).Adj e.1 e.2 := ⟨ne_of_lt (hval1 e he1).1, Or.inl he1⟩
        rw [heq.1] at hadj1
        rcases hadj1.2 with h2 | h2
        · exact (Finset.mem_filter.mp h2).2
        · exact False.elim (lt_asymm (hval1 e he1).1 (hval2 _ h2).1)
      · have he2 : e ∈ edgesOf S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        have hadj2 : (graphOfEdges (edgesOf S₂)).Adj e.1 e.2 := ⟨ne_of_lt (hval2 e he2).1, Or.inl he2⟩
        rw [← heq.1] at hadj2
        rcases hadj2.2 with h1 | h1
        · exact (Finset.mem_filter.mp h1).2
        · exact False.elim (lt_asymm (hval2 e he2).1 (hval1 _ h1).1)
    | inr r =>
      have := congrArg (fun R => r ∈ R) heq.2
      simpa [rootsOf] using this
  · intro p hp
    rcases p with ⟨F, R⟩
    have hrf : OMA.S_mo_172837_c2.IsRootedForest G F R := (Finset.mem_filter.mp hp).2
    let E : Finset (Fin n × Fin n) := Finset.univ.filter fun e => e.1 < e.2 ∧ F.Adj e.1 e.2
    let S : Finset (Col n) := Finset.image Sum.inl E ∪ Finset.image Sum.inr R
    have hF_eq : graphOfEdges E = F := by
      ext u v
      simp only [graphOfEdges, Finset.mem_filter, Finset.mem_univ, true_and, E]
      constructor
      · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
        · exact h
        · exact h.symm
      · intro h
        have hne : u ≠ v := F.ne_of_adj h
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨hne, Or.inl ⟨hlt, h⟩⟩
        · exact ⟨hne, Or.inr ⟨hlt, h.symm⟩⟩
    have hE_eq : edgesOf S = E := by
      ext e; simp [edgesOf, S]
    have hR_eq : rootsOf S = R := by
      ext r; simp [rootsOf, S]
    have hdisj : Disjoint (Finset.image Sum.inl E) (Finset.image Sum.inr R) := by
      rw [Finset.disjoint_left]; intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    have hcard_S : S.card = n := by
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      have hcard_ER := card_edges_add_card_roots E.card E R rfl
        (fun e he => ne_of_lt (Finset.mem_filter.mp he).2.1)
        (fun e₁ h1 e₂ h2 ⟨ha, hb⟩ => lt_asymm (Finset.mem_filter.mp h1).2.1 (ha ▸ hb ▸ (Finset.mem_filter.mp h2).2.1))
        (by rw [hF_eq]; exact hrf.2.1)
        (by rw [hF_eq]; convert hrf.2.2)
      simpa using hcard_ER
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_S⟩,
      ?_, ?_⟩, ?_⟩
    · intro e he
      rw [hE_eq] at he
      have h1 := (Finset.mem_filter.mp he).2
      exact ⟨h1.1, hrf.1 h1.2⟩
    · rw [hE_eq, hR_eq, hF_eq]; exact hrf
    · simp [hE_eq, hR_eq, hF_eq]
  · intro _ _; rfl

private instance {n : ℕ} : LinearOrder (Option (Col n)) :=
  LinearOrder.lift' (fun o : Option (Col n) => match o with | none => 0 | some c => colEncode c + 1) (by
    intro a b h
    cases a <;> cases b <;> simp at h ⊢
    exact colEncode_injective h)

private lemma part2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n → ℝ) (i j : Fin n) :
    (G.lapMatrix ℝ + Matrix.diagonal d).adjugate i j =
      ∑ p ∈ (Finset.univ : Finset (SimpleGraph (Fin n) × Finset (Fin n))).filter
        (fun p => OMA.S_mo_172837_c2.IsTwoPointForest G i j p.1 p.2), ∏ r ∈ p.2, d r := by
  rw [Matrix.adjugate_apply]
  let Aj : Matrix (Fin n) (Option (Col n)) ℝ := Matrix.of fun x col =>
    match col with
    | none => if x = j then 1 else 0
    | some c => if x = j then 0 else incMat x c
  let Bi : Matrix (Fin n) (Option (Col n)) ℝ := Matrix.of fun x col =>
    match col with
    | none => if x = i then 1 else 0
    | some c => incMat x c
  let w' : Option (Col n) → ℝ := fun col =>
    match col with
    | none => 1
    | some c => colWeight G d c
  have hupd : (G.lapMatrix ℝ + Matrix.diagonal d).updateRow j (Pi.single i 1) =
      (Aj * Matrix.diagonal w') * Biᵀ := by
    rw [laplacian_add_diag_eq G d]
    ext x y
    have hmul_opt : ((Aj * Matrix.diagonal w') * Biᵀ) x y =
        ∑ col : Option (Col n), Aj x col * w' col * Bi y col := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_assoc]
    have hmul_col : ((incMat (n := n) * Matrix.diagonal (colWeight G d)) * (incMat (n := n))ᵀ) x y =
        ∑ c : Col n, incMat x c * colWeight G d c * incMat y c := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_assoc]
    rw [hmul_opt, Fintype.sum_option]
    by_cases hxj : x = j
    · subst hxj
      simp [Matrix.updateRow_self, Pi.single_apply, Aj, Bi, w']
    · rw [Matrix.updateRow_ne hxj, hmul_col]
      simp [Aj, Bi, w', hxj]
  rw [hupd, cauchyBinet]
  -- Evaluate each S ∈ powersetCard n of Option (Col n):
  -- If none ∉ S, row j of Aj_S is zero, so det = 0!
  -- If none ∈ S, write S = insert none (T.image some), where T = S.preimage some has card n - 1.
  -- In Aj_S, column none is e_j and row j of other cols is 0, so det(Aj_S) = det(Bj_S) where Bj has incMat on some c and e_j on none!
  let Bcol (v : Fin n) : Matrix (Fin n) (Option (Col n)) ℝ := Matrix.of fun x col =>
    match col with
    | none => if x = v then 1 else 0
    | some c => incMat x c
  have hAj_eq_Bj : ∀ (S : Finset (Option (Col n))) (hS : S.card = n),
      none ∈ S →
      (Aj.submatrix id (S.orderEmbOfFin hS)).det = (Bcol j |>.submatrix id (S.orderEmbOfFin hS)).det := by
    intro S hS hnone
    let emb := S.orderEmbOfFin hS
    have hnone_mem : none ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hnone
    rcases hnone_mem with ⟨k0, hk0⟩
    -- Note that Aj.submatrix id emb differs from Bcol j |>.submatrix id emb ONLY by subtracting (incMat j c) * col(k0) from each col k ≠ k0!
    -- Even easier: expand by subtracting row operations? No, column operations!
    -- For each k ≠ k0, col_k(Bcol j) = col_k(Aj) + (Bcol j)_{j, k} • col_{k0}(Aj)!
    -- Prove by induction on a Finset K ⊆ univ.erase k0 that replacing cols in K leaves det unchanged!
    let M0 := Aj.submatrix id emb
    let M1 := (Bcol j).submatrix id emb
    have hstep : ∀ K : Finset (Fin n), k0 ∉ K →
        (Matrix.of fun (x k : Fin n) => if k ∈ K then M1 x k else M0 x k).det = M0.det := by
      intro K
      induction K using Finset.induction_on with
      | empty => intro _; exact congrArg Matrix.det (by ext x k; simp)
      | @insert a K ha ih =>
        intro hk0_not
        have ha_ne : a ≠ k0 := fun h => hk0_not (h ▸ Finset.mem_insert_self a K)
        have hk0_K : k0 ∉ K := fun h => hk0_not (Finset.mem_insert_of_mem h)
        let N := Matrix.of fun (x k : Fin n) => if k ∈ K then M1 x k else M0 x k
        have hN_upd : (Matrix.of fun (x k : Fin n) => if k ∈ insert a K then M1 x k else M0 x k) =
            N.updateCol a (fun x => N x a + M1 j a • N x k0) := by
          ext x k
          by_cases hka : k = a
          · subst k
            simp only [Finset.mem_insert_self, ↓reduceIte, Matrix.of_apply, Matrix.updateCol_self, N, ha, smul_eq_mul]
            simp only [M1, M0, Matrix.submatrix_apply, id_eq, Bcol, Aj, Matrix.of_apply, hk0]
            have hne_none : emb a ≠ none := fun h => ha_ne (emb.injective (h.trans hk0.symm))
            cases hea : emb a with
            | none => exact False.elim (hne_none hea)
            | some c =>
              by_cases hxj : x = j <;> simp [hxj]
          · simp only [Finset.mem_insert, hka, false_or, Matrix.of_apply, Matrix.updateCol_ne hka, N]
        rw [hN_upd, Matrix.det_updateCol_add_smul_self N ha_ne (M1 j a)]
        exact ih hk0_K
    have hfull := hstep (Finset.univ.erase k0) (Finset.notMem_erase k0 _)
    have hM1_eq : (Matrix.of fun (x k : Fin n) => if k ∈ Finset.univ.erase k0 then M1 x k else M0 x k) = M1 := by
      ext x k
      by_cases hkk0 : k = k0
      · subst hkk0; simp [M1, M0, Bcol, Aj, hk0]
      · simp [hkk0]
    rw [hM1_eq] at hfull
    exact hfull.symm
  -- Helper: when F_T is acyclic and connects i and j, det(Bcol j_S) = det(Bcol i_S)!
  have hBj_eq_Bi : ∀ (S : Finset (Option (Col n))) (hS : S.card = n) (hnone : none ∈ S),
      let T : Finset (Col n) := Finset.univ.filter fun c => some c ∈ S
      (∀ e ∈ edgesOf T, e.1 < e.2) →
      (graphOfEdges (edgesOf T)).Reachable i j →
      (Bcol j |>.submatrix id (S.orderEmbOfFin hS)).det = (Bcol i |>.submatrix id (S.orderEmbOfFin hS)).det := by
    intro S hS hnone T hvalidT hreach
    let emb := S.orderEmbOfFin hS
    have hnone_mem : none ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hnone
    rcases hnone_mem with ⟨k0, hk0⟩
    rcases hreach with ⟨p⟩
    obtain ⟨c_e, _, hsum_e⟩ := walk_col_comb (E := edgesOf T) hvalidT p
    -- Notice: col_{k0}(Bcol j) = col_{k0}(Bcol i) - ∑_{e ∈ E_T} c_e • col_{e}(Bcol i)!
    let Mi := (Bcol i).submatrix id emb
    let Mj := (Bcol j).submatrix id emb
    have hcol_k0 : ∀ x : Fin n, Mj x k0 =
        Mi x k0 + ∑ k ∈ Finset.univ.erase k0,
          (match emb k with
           | some (Sum.inl e) => if e ∈ edgesOf T then -c_e e else 0
           | _ => 0) * Mi x k := by
      intro x
      -- Convert sum over k ≠ k0 to sum over col ∈ S.erase none = T.image some
      have hSimg : S = Finset.univ.image (fun k : Fin n => emb k) := by
        ext col
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hr : Set.range emb = (S : Set (Option (Col n))) := Finset.range_orderEmbOfFin S hS
        simpa [Set.ext_iff] using (congrFun (congrArg Membership.mem hr) col).symm
      have hserase : (Finset.univ.erase k0).image (fun k : Fin n => emb k) = T.image some := by
        ext col
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, T, Finset.mem_filter]
        constructor
        · rintro ⟨k, hkne, rfl⟩
          have hkS : emb k ∈ S := S.orderEmbOfFin_mem hS k
          cases hfk : emb k with
          | none => exact False.elim (hkne (emb.injective (hfk.trans hk0.symm)))
          | some c => exact ⟨c, ⟨trivial, hfk ▸ hkS⟩, rfl⟩
        · rintro ⟨c, hcS, rfl⟩
          have : some c ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hcS.2
          rcases this with ⟨k, hk⟩
          have hkne : k ≠ k0 := fun h => by have := hk.symm.trans (h ▸ hk0); cases this
          exact ⟨k, hkne, hk⟩
      have hsum_rew : (∑ k ∈ Finset.univ.erase k0,
          (match emb k with
           | some (Sum.inl e) => if e ∈ edgesOf T then -c_e e else 0
           | _ => 0) * Mi x k) =
          ∑ col ∈ T.image some,
            (match col with
             | some (Sum.inl e) => if e ∈ edgesOf T then -c_e e else 0
             | _ => 0) * Bcol i x col := by
        rw [← hserase, Finset.sum_image (fun a _ b _ h => emb.injective h)]
        rfl
      rw [hsum_rew, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
      have hEsub : Finset.image Sum.inl (edgesOf T) ⊆ T := fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2
      rw [← Finset.sum_subset hEsub]
      · rw [Finset.sum_image (fun a _ b _ h => Sum.inl.inj h)]
        have hneg : (∑ e ∈ edgesOf T, (if e ∈ edgesOf T then -c_e e else 0) * Bcol i x (some (Sum.inl e))) =
            -(∑ e ∈ edgesOf T, c_e e * incMat x (Sum.inl e)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e he => by simp [he, Bcol]
        rw [hneg, hsum_e x]
        simp only [Mj, Mi, Matrix.submatrix_apply, id_eq, Bcol, Matrix.of_apply, hk0]
        ring
      · intro c hc hnot
        cases c with
        | inl e => exact False.elim (hnot (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))
        | inr r => simp
    have hMj_eq : Mj = Mi.updateCol k0 (fun x => Mi x k0 + ∑ k ∈ Finset.univ.erase k0,
        (match emb k with
         | some (Sum.inl e) => if e ∈ edgesOf T then -c_e e else 0
         | _ => 0) * Mi x k) := by
      ext x k
      by_cases hkk0 : k = k0
      · subst hkk0; simp only [Matrix.updateCol_self]; exact hcol_k0 x
      · simp only [Matrix.updateCol_ne hkk0, Mj, Mi, Matrix.submatrix_apply, id_eq, Bcol, Matrix.of_apply]
        cases hfk : emb k with
        | none => exact False.elim (hkk0 (emb.injective (hfk.trans hk0.symm)))
        | some c => rfl
    have hadd_sum : ∀ (K : Finset (Fin n)) (a : Fin n → ℝ), k0 ∉ K →
        (Mi.updateCol k0 (fun x => Mi x k0 + ∑ k ∈ K, a k * Mi x k)).det = Mi.det := by
      intro K a
      induction K using Finset.induction_on with
      | empty =>
        intro _
        have : Mi.updateCol k0 (fun x => Mi x k0 + 0) = Mi := by ext x k; by_cases h : k = k0 <;> simp [h]
        simpa using congrArg Matrix.det this
      | @insert b K hb ih =>
        intro hk0_not
        have hbk0 : b ≠ k0 := fun h => hk0_not (h ▸ Finset.mem_insert_self b K)
        have hk0_K : k0 ∉ K := fun h => hk0_not (Finset.mem_insert_of_mem h)
        let M' := Mi.updateCol k0 (fun x => Mi x k0 + ∑ k ∈ K, a k * Mi x k)
        have hstep : Mi.updateCol k0 (fun x => Mi x k0 + ∑ k ∈ insert b K, a k * Mi x k) =
            M'.updateCol k0 (fun x => M' x k0 + a b • M' x b) := by
          ext x k
          by_cases hk : k = k0
          · subst hk
            simp only [Matrix.updateCol_self, Finset.sum_insert hb, M', Matrix.updateCol_ne hbk0, smul_eq_mul]
            ring
          · simp only [Matrix.updateCol_ne hk, M']
        rw [hstep, Matrix.det_updateCol_add_smul_self M' hbk0.symm (a b)]
        exact ih hk0_K
    change Mj.det = Mi.det
    rw [hMj_eq]
    exact hadd_sum (Finset.univ.erase k0) _ (Finset.notMem_erase k0 _)
  -- Now simplify every term S ∈ powersetCard n of Option (Col n)
  have hterm : ∀ S ∈ (Finset.univ : Finset (Option (Col n))).powersetCard n,
      (∏ e ∈ S, w' e) *
        (if hS : S.card = n then
          (Aj.submatrix id (S.orderEmbOfFin hS)).det *
          (Bi.submatrix id (S.orderEmbOfFin hS)).det
         else 0) =
      if none ∈ S ∧
          (∀ e ∈ edgesOf (Finset.univ.filter fun c => some c ∈ S), e.1 < e.2 ∧ G.Adj e.1 e.2) ∧
          Sum.inr i ∉ (Finset.univ.filter fun c => some c ∈ S) ∧
          Sum.inr j ∉ (Finset.univ.filter fun c => some c ∈ S) ∧
          OMA.S_mo_172837_c2.IsTwoPointForest G i j
            (graphOfEdges (edgesOf (Finset.univ.filter fun c => some c ∈ S)))
            (rootsOf (Finset.univ.filter fun c => some c ∈ S))
      then ∏ r ∈ rootsOf (Finset.univ.filter fun c => some c ∈ S), d r else 0 := by
    intro S hS
    have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
    simp only [hcard, ↓reduceDIte]
    by_cases hnone : none ∈ S
    · set T : Finset (Col n) := Finset.univ.filter fun c => some c ∈ S
      have hS_eq : S = insert none (T.image some) := by
        ext col
        cases col with
        | none => simp [hnone]
        | some c => simp [T]
      have hnone_not : none ∉ T.image some := by simp
      have hprod_S : ∏ col ∈ S, w' col = ∏ c ∈ T, colWeight G d c := by
        rw [hS_eq, Finset.prod_insert hnone_not, Finset.prod_image (fun a _ b _ h => Option.some.inj h)]
        simp [w']
      rw [hprod_S, hAj_eq_Bj S hcard hnone]
      have hBi_eq : Bi = Bcol i := rfl
      rw [hBi_eq]
      by_cases hvalid : ∀ e ∈ edgesOf T, e.1 < e.2 ∧ G.Adj e.1 e.2
      · -- Compute ∏ c ∈ T, colWeight G d c = ∏ r ∈ rootsOf T, d r
        have hTpart : T = Finset.image Sum.inl (edgesOf T) ∪ Finset.image Sum.inr (rootsOf T) := by
          ext col; cases col <;> simp [edgesOf, rootsOf]
        have hTdisj : Disjoint (Finset.image Sum.inl (edgesOf T)) (Finset.image Sum.inr (rootsOf T)) := by
          rw [Finset.disjoint_left]; intro col h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
        have hprod_T : ∏ col ∈ T, colWeight G d col = ∏ r ∈ rootsOf T, d r := by
          conv_lhs => rw [hTpart]
          rw [Finset.prod_union hTdisj,
              Finset.prod_image (fun a _ b _ h => Sum.inl.inj h),
              Finset.prod_image (fun a _ b _ h => Sum.inr.inj h)]
          have h1 : ∏ e ∈ edgesOf T, colWeight G d (Sum.inl e) = 1 :=
            Finset.prod_eq_one fun e he => by simp [colWeight, hvalid e he]
          rw [h1, one_mul]; rfl
        rw [hprod_T]
        -- Helper: for any v ∈ Fin n, if Sum.inr v ∈ T then det(Bcol v_S) = 0 (two identical columns e_v!)
        have hdup_zero : ∀ v : Fin n, Sum.inr v ∈ T →
            ((Bcol v).submatrix id (S.orderEmbOfFin hcard)).det = 0 := by
          intro v hvT
          let emb := S.orderEmbOfFin hcard
          have h1 : none ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hnone
          have h2 : some (Sum.inr v) ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hvT).2
          rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
          have hne_k : k1 ≠ k2 := fun h => by have := hk1.symm.trans (h ▸ hk2); cases this
          refine Matrix.det_zero_of_column_eq hne_k fun x => ?_
          change Bcol v x (emb k1) = Bcol v x (emb k2)
          simp [Bcol, incMat, hk1, hk2]
        -- Helper: if Sum.inr v ∉ T, Bcol v_S has the same det^2 as incMat on (insert (Sum.inr v) T)!
        have hBcol_rf : ∀ v : Fin n, Sum.inr v ∉ T →
            let Sv : Finset (Col n) := insert (Sum.inr v) T
            ∃ hSv : Sv.card = n,
              (((Bcol v).submatrix id (S.orderEmbOfFin hcard)).det ^ 2 =
                (incMat.submatrix id (Sv.orderEmbOfFin hSv)).det ^ 2) := by
          intro v hv_not Sv
          have hTcard : T.card + 1 = n := by
            have := congrArg Finset.card hS_eq
            rw [hcard, Finset.card_insert_of_notMem hnone_not,
                Finset.card_image_of_injective _ (Option.some_injective (Col n))] at this
            omega
          have hSv_card : Sv.card = n := by
            rw [Finset.card_insert_of_notMem hv_not]; omega
          refine ⟨hSv_card, ?_⟩
          let embS := S.orderEmbOfFin hcard
          let embSv := Sv.orderEmbOfFin hSv_card
          let mapCol : Option (Col n) → Col n := fun o => o.getD (Sum.inr v)
          have hmap_mem : ∀ k : Fin n, mapCol (embS k) ∈ Sv := fun k => by
            have hkS : embS k ∈ S := S.orderEmbOfFin_mem hcard k
            cases hfk : embS k with
            | none => exact Finset.mem_insert_self _ _
            | some c => exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfk ▸ hkS⟩)
          have hmap_inj : Function.Injective (fun k : Fin n => mapCol (embS k)) := by
            intro a b hab
            cases ha : embS a with
            | none =>
              cases hb : embS b with
              | none => exact embS.injective (ha.trans hb.symm)
              | some c =>
                simp [mapCol, ha, hb] at hab
                have hcT : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ S.orderEmbOfFin_mem hcard b⟩
                exact False.elim (hv_not (hab ▸ hcT))
            | some c₁ =>
              cases hb : embS b with
              | none =>
                simp [mapCol, ha, hb] at hab
                have hcT : c₁ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ S.orderEmbOfFin_mem hcard a⟩
                exact False.elim (hv_not (hab ▸ hcT))
              | some c₂ =>
                simp [mapCol, ha, hb] at hab
                exact embS.injective (ha.trans (hab ▸ hb.symm))
          have hrange_Sv : ∀ k : Fin n, ∃ j : Fin n, embSv j = mapCol (embS k) := fun k => by
            have : mapCol (embS k) ∈ Set.range embSv := by
              rw [Finset.range_orderEmbOfFin]; exact hmap_mem k
            exact this
          choose g hg using hrange_Sv
          have hg_inj : Function.Injective g := fun a b h =>
            hmap_inj (show mapCol (embS a) = mapCol (embS b) by rw [← hg a, ← hg b, h])
          let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
          have hmat_eq : (Bcol v).submatrix id embS = (incMat.submatrix id embSv).submatrix id σ := by
            ext x k
            simp only [Matrix.submatrix_apply, id_eq, σ, Equiv.ofBijective_apply, hg k]
            cases hfk : embS k <;> simp [Bcol, incMat, mapCol]
          rw [hmat_eq, Matrix.det_permute']
          have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [mul_pow, hsign, one_mul]
        by_cases hiT : Sum.inr i ∈ T
        · rw [if_neg (fun h => h.2.2.1 hiT), hdup_zero i hiT, mul_zero, mul_zero]
        · by_cases hjT : Sum.inr j ∈ T
          · rw [if_neg (fun h => h.2.2.2.1 hjT), hdup_zero j hjT, zero_mul, mul_zero]
          · by_cases htp : OMA.S_mo_172837_c2.IsTwoPointForest G i j (graphOfEdges (edgesOf T)) (rootsOf T)
            · rw [if_pos ⟨hnone, hvalid, hiT, hjT, htp⟩]
              rw [hBj_eq_Bi S hcard hnone (fun e he => (hvalid e he).1) htp.2.2.1]
              obtain ⟨hSi, hsq_eq⟩ := hBcol_rf i hiT
              -- Show (graphOfEdges (edgesOf (insert (Sum.inr i) T)), rootsOf (insert (Sum.inr i) T)) is a rooted forest!
              have hEi : edgesOf (insert (Sum.inr i) T) = edgesOf T := by ext e; simp [edgesOf]
              have hRi : rootsOf (insert (Sum.inr i) T) = insert i (rootsOf T) := by ext r; simp [rootsOf]
              have hrf_i : OMA.S_mo_172837_c2.IsRootedForest G (graphOfEdges (edgesOf (insert (Sum.inr i) T)))
                  (rootsOf (insert (Sum.inr i) T)) := by
                rw [hEi, hRi]
                refine ⟨htp.1, htp.2.1, fun c => ?_⟩
                have hci := htp.2.2.2 c
                by_cases hceq : c = (graphOfEdges (edgesOf T)).connectedComponentMk i
                · subst hceq
                  simp only [↓reduceIte] at hci
                  have hset : (Finset.univ.filter fun v => v ∈ insert i (rootsOf T) ∧
                      (graphOfEdges (edgesOf T)).connectedComponentMk v = (graphOfEdges (edgesOf T)).connectedComponentMk i) = {i} := by
                    ext v
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | hvR, hvc⟩
                      · rfl
                      · exfalso
                        have hmem : v ∈ Finset.univ.filter fun v => v ∈ rootsOf T ∧
                            (graphOfEdges (edgesOf T)).connectedComponentMk v = (graphOfEdges (edgesOf T)).connectedComponentMk i :=
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR, hvc⟩
                        rw [Finset.card_eq_zero.mp hci] at hmem; exact Finset.notMem_empty _ hmem
                    · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
                  rw [hset, Finset.card_singleton]
                · simp only [hceq, ↓reduceIte] at hci
                  have hset : (Finset.univ.filter fun v => v ∈ insert i (rootsOf T) ∧
                      (graphOfEdges (edgesOf T)).connectedComponentMk v = c) =
                      (Finset.univ.filter fun v => v ∈ rootsOf T ∧
                        (graphOfEdges (edgesOf T)).connectedComponentMk v = c) := by
                    ext v
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                    constructor
                    · rintro ⟨rfl | hvR, hvc⟩
                      · exact False.elim (hceq hvc.symm)
                      · exact ⟨hvR, hvc⟩
                    · rintro ⟨hvR, hvc⟩; exact ⟨Or.inr hvR, hvc⟩
                  rw [hset, hci]
              have hsq1 : (incMat.submatrix id ((insert (Sum.inr i) T).orderEmbOfFin hSi)).det ^ 2 = 1 := by
                let Si := insert (Sum.inr i) T
                let emb := Si.orderEmbOfFin hSi
                have hmat_eq : incMat.submatrix id emb =
                    Matrix.of fun (x k : Fin n) =>
                      match emb k with
                      | Sum.inl (u, v) => if x = u then (1 : ℝ) else if x = v then -1 else 0
                      | Sum.inr r => if x = r then 1 else 0 := by
                  ext x k; cases hk : emb k <;> simp [incMat, hk]
                rw [hmat_eq]
                convert det_sq_eq_one_of_rootedForest (edgesOf Si).card (edgesOf Si) (rootsOf Si) emb rfl
                  (fun e he => ne_of_lt (hvalid e (hEi ▸ he)).1)
                  (fun e₁ h1 e₂ h2 ⟨ha, hb⟩ => lt_asymm (hvalid e₁ (hEi ▸ h1)).1 (ha ▸ hb ▸ (hvalid e₂ (hEi ▸ h2)).1))
                  emb.injective
                  (fun k => by
                    have hkS : emb k ∈ Si := Si.orderEmbOfFin_mem hSi k
                    cases hfk : emb k <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfk ▸ hkS⟩)
                  (fun e he => by
                    have heS : Sum.inl e ∈ Si := (Finset.mem_filter.mp he).2
                    have : Sum.inl e ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact heS
                    exact this)
                  hrf_i.2.1 (by convert hrf_i.2.2)
                · cases emb _ <;> simp
              have hsq_final : ((Bcol i).submatrix id (S.orderEmbOfFin hcard)).det ^ 2 = 1 :=
                hsq_eq.trans hsq1
              rw [← sq, hsq_final, mul_one]
            · -- Not a two-point forest: either det(Bcol i_S) = 0 or det(Bcol j_S) = 0!
              rw [if_neg (fun h => htp h.2.2.2.2)]
              by_contra hne_prod
              have hdet_j : ((Bcol j).submatrix id (S.orderEmbOfFin hcard)).det ≠ 0 := by
                intro h0; rw [h0, zero_mul, mul_zero] at hne_prod; exact hne_prod rfl
              have hdet_i : ((Bcol i).submatrix id (S.orderEmbOfFin hcard)).det ≠ 0 := by
                intro h0; rw [h0, mul_zero, mul_zero] at hne_prod; exact hne_prod rfl
              obtain ⟨hSi, hsq_i⟩ := hBcol_rf i hiT
              obtain ⟨hSj, hsq_j⟩ := hBcol_rf j hjT
              have hdet_Si : (incMat.submatrix id ((insert (Sum.inr i) T).orderEmbOfFin hSi)).det ≠ 0 := by
                intro h0; rw [h0, zero_pow two_ne_zero] at hsq_i; exact hdet_i (sq_eq_zero_iff.mp hsq_i)
              have hdet_Sj : (incMat.submatrix id ((insert (Sum.inr j) T).orderEmbOfFin hSj)).det ≠ 0 := by
                intro h0; rw [h0, zero_pow two_ne_zero] at hsq_j; exact hdet_j (sq_eq_zero_iff.mp hsq_j)
              have hEi : edgesOf (insert (Sum.inr i) T) = edgesOf T := by ext e; simp [edgesOf]
              have hEj : edgesOf (insert (Sum.inr j) T) = edgesOf T := by ext e; simp [edgesOf]
              have hRi : rootsOf (insert (Sum.inr i) T) = insert i (rootsOf T) := by ext r; simp [rootsOf]
              have hRj : rootsOf (insert (Sum.inr j) T) = insert j (rootsOf T) := by ext r; simp [rootsOf]
              have hrfi := isRootedForest_of_det_ne_zero hSi (fun e he => hvalid e (hEi ▸ he)) hdet_Si
              have hrfj := isRootedForest_of_det_ne_zero hSj (fun e he => hvalid e (hEj ▸ he)) hdet_Sj
              rw [hEi, hRi] at hrfi; rw [hEj, hRj] at hrfj
              -- From hrfi and hrfj, deduce IsTwoPointForest G i j (graphOfEdges (edgesOf T)) (rootsOf T)!
              set F := graphOfEdges (edgesOf T)
              set R := rootsOf T
              have hi_notR : i ∉ R := fun h => hiT (Finset.mem_filter.mp h).2
              have hj_notR : j ∉ R := fun h => hjT (Finset.mem_filter.mp h).2
              have hcomp_i0 : (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = F.connectedComponentMk i).card = 0 := by
                have hc := hrfi.2.2 (F.connectedComponentMk i)
                have hmem_i : i ∈ Finset.univ.filter fun v => v ∈ insert i R ∧ F.connectedComponentMk v = F.connectedComponentMk i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, rfl⟩
                rw [Finset.card_eq_zero]
                ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rintro ⟨hvR, hvc⟩
                have hmem_v : v ∈ Finset.univ.filter fun v => v ∈ insert i R ∧ F.connectedComponentMk v = F.connectedComponentMk i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hvR, hvc⟩
                have hvi : v = i := Finset.card_le_one.mp (le_of_eq hc) v hmem_v i hmem_i
                exact hi_notR (hvi ▸ hvR)
              have hreach_ij : F.Reachable i j := by
                have hcj := hrfj.2.2 (F.connectedComponentMk i)
                have hcj_pos : 0 < (Finset.univ.filter fun v => v ∈ insert j R ∧ F.connectedComponentMk v = F.connectedComponentMk i).card := by
                  rw [hcj]; exact Nat.zero_lt_one
                rcases Finset.card_pos.mp hcj_pos with ⟨v, hv⟩
                rcases (Finset.mem_filter.mp hv).2 with ⟨hv_ins, hvc⟩
                rcases Finset.mem_insert.mp hv_ins with rfl | hvR
                · exact SimpleGraph.ConnectedComponent.exact hvc.symm
                · exfalso
                  have hmem : v ∈ Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = F.connectedComponentMk i :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR, hvc⟩
                  rw [Finset.card_eq_zero.mp hcomp_i0] at hmem; exact Finset.notMem_empty _ hmem
              apply htp
              refine ⟨hrfi.1, hrfi.2.1, hreach_ij, fun c => ?_⟩
              by_cases hceq : c = F.connectedComponentMk i
              · subst hceq; simpa using hcomp_i0
              · simp only [hceq, ↓reduceIte]
                have hc := hrfi.2.2 c
                have hset : (Finset.univ.filter fun v => v ∈ insert i R ∧ F.connectedComponentMk v = c) =
                    (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = c) := by
                  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hvR, hvc⟩
                    · exact False.elim (hceq hvc.symm)
                    · exact ⟨hvR, hvc⟩
                  · rintro ⟨hvR, hvc⟩; exact ⟨Or.inr hvR, hvc⟩
                rwa [← hset]
      · simp only [hnone, hvalid, false_and, and_false, ↓reduceIte]
        push_neg at hvalid
        rcases hvalid with ⟨e, heE, hbad⟩
        have heT : Sum.inl e ∈ T := (Finset.mem_filter.mp heE).2
        have hw0 : colWeight G d (Sum.inl e) = 0 := by
          simp only [colWeight, ite_eq_right_iff]
          intro ⟨h1, h2⟩; exact False.elim (hbad h1 h2)
        rw [Finset.prod_eq_zero heT hw0, zero_mul]
    · simp only [hnone, false_and, ↓reduceIte]
      have hdet0 : (Aj.submatrix id (S.orderEmbOfFin hcard)).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero j fun k => ?_
        have hkS : S.orderEmbOfFin hcard k ∈ S := S.orderEmbOfFin_mem hcard k
        cases hfk : S.orderEmbOfFin hcard k with
        | none => exact False.elim (hnone (hfk ▸ hkS))
        | some c => simp [Aj, hfk]
      rw [hdet0, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  -- Bijection between filtered S ∈ powersetCard n (Option (Col n)) and filtered (F, R) with IsTwoPointForest G i j F R
  refine Finset.sum_bij (fun S _ =>
      (graphOfEdges (edgesOf (Finset.univ.filter fun c => some c ∈ S)),
       rootsOf (Finset.univ.filter fun c => some c ∈ S))) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact hS.2.2.2.2.2
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := (Finset.mem_filter.mp hS₁).2
    have h2 := (Finset.mem_filter.mp hS₂).2
    simp only [Prod.mk.injEq] at heq
    ext col
    cases col with
    | none => simp [h1.1, h2.1]
    | some c =>
      cases c with
      | inl e =>
        constructor <;> intro hmem
        · have he1 : e ∈ edgesOf (Finset.univ.filter fun c => some c ∈ S₁) := by simp [edgesOf, hmem]
          have hadj1 : (graphOfEdges (edgesOf (Finset.univ.filter fun c => some c ∈ S₁))).Adj e.1 e.2 :=
            ⟨ne_of_lt (h1.2.1 e he1).1, Or.inl he1⟩
          rw [heq.1] at hadj1
          rcases hadj1.2 with h2' | h2'
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2').2).2
          · exact False.elim (lt_asymm (h1.2.1 e he1).1 (h2.2.1 _ h2').1)
        · have he2 : e ∈ edgesOf (Finset.univ.filter fun c => some c ∈ S₂) := by simp [edgesOf, hmem]
          have hadj2 : (graphOfEdges (edgesOf (Finset.univ.filter fun c => some c ∈ S₂))).Adj e.1 e.2 :=
            ⟨ne_of_lt (h2.2.1 e he2).1, Or.inl he2⟩
          rw [← heq.1] at hadj2
          rcases hadj2.2 with h1' | h1'
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1').2).2
          · exact False.elim (lt_asymm (h2.2.1 e he2).1 (h1.2.1 _ h1').1)
      | inr r =>
        have := congrArg (fun R => r ∈ R) heq.2
        simpa [rootsOf] using this
  · intro p hp
    rcases p with ⟨F, R⟩
    have htp : OMA.S_mo_172837_c2.IsTwoPointForest G i j F R := (Finset.mem_filter.mp hp).2
    let E : Finset (Fin n × Fin n) := Finset.univ.filter fun e => e.1 < e.2 ∧ F.Adj e.1 e.2
    let T : Finset (Col n) := Finset.image Sum.inl E ∪ Finset.image Sum.inr R
    let S : Finset (Option (Col n)) := insert none (T.image some)
    have hF_eq : graphOfEdges E = F := by
      ext u v
      simp only [graphOfEdges, Finset.mem_filter, Finset.mem_univ, true_and, E]
      constructor
      · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
        · exact h
        · exact h.symm
      · intro h
        have hne : u ≠ v := F.ne_of_adj h
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨hne, Or.inl ⟨hlt, h⟩⟩
        · exact ⟨hne, Or.inr ⟨hlt, h.symm⟩⟩
    have hT_eq : (Finset.univ.filter fun c => some c ∈ S) = T := by ext c; simp [S]
    have hE_eq : edgesOf T = E := by ext e; simp [edgesOf, T]
    have hR_eq : rootsOf T = R := by ext r; simp [rootsOf, T]
    have hi_notR : i ∉ R := by
      intro hiR
      have hc := htp.2.2.2 (F.connectedComponentMk i)
      simp only [↓reduceIte] at hc
      have hmem : i ∈ Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = F.connectedComponentMk i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR, rfl⟩
      rw [Finset.card_eq_zero.mp hc] at hmem; exact Finset.notMem_empty _ hmem
    have hj_notR : j ∉ R := by
      intro hjR
      have hc := htp.2.2.2 (F.connectedComponentMk i)
      simp only [↓reduceIte] at hc
      have hmem : j ∈ Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = F.connectedComponentMk i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjR, (SimpleGraph.ConnectedComponent.sound htp.2.2.1).symm⟩
      rw [Finset.card_eq_zero.mp hc] at hmem; exact Finset.notMem_empty _ hmem
    have hdisj : Disjoint (Finset.image Sum.inl E) (Finset.image Sum.inr R) := by
      rw [Finset.disjoint_left]; intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    -- Show |E| + |insert i R| = n, hence |S| = 1 + |T| = 1 + |E| + |R| = n!
    have hrf_i_roots : ∀ c : F.ConnectedComponent,
        (Finset.univ.filter fun v => v ∈ insert i R ∧ F.connectedComponentMk v = c).card = 1 := by
      intro c
      have hc := htp.2.2.2 c
      by_cases hceq : c = F.connectedComponentMk i
      · subst hceq; simp only [↓reduceIte] at hc
        have hset : (Finset.univ.filter fun v => v ∈ insert i R ∧ F.connectedComponentMk v = F.connectedComponentMk i) = {i} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hvR, hvc⟩
            · rfl
            · exfalso
              have hmem : v ∈ Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = F.connectedComponentMk i :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR, hvc⟩
              rw [Finset.card_eq_zero.mp hc] at hmem; exact Finset.notMem_empty _ hmem
          · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
        rw [hset, Finset.card_singleton]
      · simp only [hceq, ↓reduceIte] at hc
        have hset : (Finset.univ.filter fun v => v ∈ insert i R ∧ F.connectedComponentMk v = c) =
            (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = c) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hvR, hvc⟩
            · exact False.elim (hceq hvc.symm)
            · exact ⟨hvR, hvc⟩
          · rintro ⟨hvR, hvc⟩; exact ⟨Or.inr hvR, hvc⟩
        rwa [hset]
    have hcard_S : S.card = n := by
      have hcard_ERi := card_edges_add_card_roots E.card E (insert i R) rfl
        (fun e he => ne_of_lt (Finset.mem_filter.mp he).2.1)
        (fun e₁ h1 e₂ h2 ⟨ha, hb⟩ => lt_asymm (Finset.mem_filter.mp h1).2.1 (ha ▸ hb ▸ (Finset.mem_filter.mp h2).2.1))
        (by rw [hF_eq]; exact htp.2.1)
        (by rw [hF_eq]; convert hrf_i_roots)
      rw [Finset.card_insert_of_notMem hi_notR, Fintype.card_fin] at hcard_ERi
      rw [Finset.card_insert_of_notMem (by simp : none ∉ T.image some),
          Finset.card_image_of_injective _ (Option.some_injective (Col n)),
          Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      omega
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_S⟩,
      Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro e he
      rw [hT_eq, hE_eq] at he
      have h1 := (Finset.mem_filter.mp he).2
      exact ⟨h1.1, htp.1 h1.2⟩
    · rw [hT_eq]; simp [T, hi_notR]
    · rw [hT_eq]; simp [T, hj_notR]
    · rw [hT_eq, hE_eq, hR_eq, hF_eq]; exact htp
    · simp [hT_eq, hE_eq, hR_eq, hF_eq]
  · intro _ _; rfl

theorem main : type_of% @OMA.S_mo_172837_c2.main :=
  fun n G _ d => ⟨part1 G d, part2 G d⟩

end OMA.P_mo_172837_c2

theorem OMA.solution : type_of% @OMA.S_mo_172837_c2.main :=
  OMA.P_mo_172837_c2.main
