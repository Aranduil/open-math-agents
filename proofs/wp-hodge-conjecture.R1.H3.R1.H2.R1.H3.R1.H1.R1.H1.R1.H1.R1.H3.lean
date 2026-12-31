import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
# Normalization at the first vertex

Replace barycentres in the recursive cone subdivision by the first
vertex. This leaves the chain homotopy intact and makes each positive
face of a normalized generator zero. Pairing with a product thus only
sees finite differences anchored there. On each individual normalized
generator it also equals the product of consecutive differences. This
second identity lets us delete every simplex with high incidence score
at a cost bounded by the product of successive edge lengths times the
Lipschitz constant to the dimension. No factorial loss occurs.

Tuple and cone identities adapted from @drdedge's #369161.
-/

open OMA.S_wp_hodge_conjecture

namespace FirstVertex
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08fbcef32fe1da5bc952edb47959da9cf5871adc/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R1.H2.lean#L24-L42 (via LTS Wiki)
private lemma sign_pair {j : ℕ} (i : Fin (j+3)) (k : Fin (j+2)) :
    (-1:ℚ) ^ (i.succAbove k).val * (-1:ℚ) ^ (k.predAbove i).val =
      - ((-1:ℚ) ^ i.val * (-1:ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 = i.val + k.val := by
      simp only [Fin.val_castSucc, Fin.val_pred]; omega
    rw [← he, pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val = i.val + k.val + 1 := by
      simp only [Fin.val_succ, Fin.coe_castPred]; omega
    rw [he, pow_succ]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08fbcef32fe1da5bc952edb47959da9cf5871adc/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R1.H2.lean#L245-L339 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08fbcef32fe1da5bc952edb47959da9cf5871adc/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R1.H2.lean#L392-L426 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08fbcef32fe1da5bc952edb47959da9cf5871adc/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R1.H2.lean#L444-L485 (via LTS Wiki)
abbrev AChain (k : ℕ) (m : Type) := (Fin (k + 1) → m) →₀ ℚ

noncomputable def aface {k : ℕ} {m : Type} (v : Fin (k + 2) → m) (i : Fin (k + 2)) :
    Fin (k + 1) → m :=
  v ∘ i.succAbove

noncomputable def aboundary {k : ℕ} {m : Type} : AChain (k + 1) m →ₗ[ℚ] AChain k m :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (aface v i) ((-1 : ℚ) ^ i.val)

lemma aboundary_single {k : ℕ} {m : Type} (v : Fin (k + 2) → m) :
    aboundary (Finsupp.single v 1) =
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • Finsupp.single (aface v i) (1 : ℚ) := by
  simp [aboundary, Finsupp.smul_single]

lemma aface_pair {k : ℕ} {m : Type} (v : Fin (k + 3) → m) (i : Fin (k + 3)) (r : Fin (k + 2)) :
    aface (aface v (i.succAbove r)) (r.predAbove i) = aface (aface v i) r := by
  funext x
  exact congrArg v (Fin.succAbove_succAbove_succAbove_predAbove i r x)

lemma aboundary_aboundary {k : ℕ} {m : Type} (c : AChain (k + 2) m) :
    aboundary (aboundary c) = 0 := by
  suffices h : (aboundary (k := k) (m := m)).comp aboundary = 0 from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun v q => ?_
  have h1 : aboundary (aboundary (Finsupp.single v (1 : ℚ))) = 0 := by
    simp only [aboundary_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    let f := fun p : Fin (k + 3) × Fin (k + 2) =>
      ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) •
        Finsupp.single (aface (aface v p.1) p.2) (1 : ℚ)
    suffices hsum : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at hsum; exact hsum
    refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, r⟩ _
      simp only [f, aface_pair, sign_pair, neg_smul, add_neg_cancel]
    · rintro ⟨i, r⟩ _ _ he
      exact Fin.succAbove_ne i r (congrArg Prod.fst he)
    · rintro ⟨i, r⟩ _; exact Finset.mem_univ _
    · rintro ⟨i, r⟩ _
      simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, hq, map_smul, h1, smul_zero, LinearMap.zero_apply]

noncomputable def acone {k : ℕ} {m : Type} (w : m) : AChain k m →ₗ[ℚ] AChain (k + 1) m :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons w v) 1

@[simp] lemma acone_single {k : ℕ} {m : Type} (w : m) (v : Fin (k + 1) → m) (q : ℚ) :
    acone w (Finsupp.single v q) = Finsupp.single (Fin.cons w v) q := by
  simp [acone]

noncomputable def coeffSum {m : Type} : AChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => (1 : ℚ)

@[simp] lemma coeffSum_single {m : Type} (v : Fin 1 → m) (q : ℚ) :
    coeffSum (Finsupp.single v q) = q := by
  simp [coeffSum]

lemma aboundary_acone_zero {m : Type} (w : m) (c : AChain 0 m) :
    aboundary (acone w c) = c - coeffSum c • Finsupp.single (fun _ : Fin 1 => w) 1 := by
  suffices h : (aboundary (k := 0) (m := m)).comp (acone w) =
      LinearMap.id - (LinearMap.smulRight coeffSum (Finsupp.single (fun _ : Fin 1 => w) (1 : ℚ))) from
    DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun v q => ?_
  have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, hq, map_smul, acone_single, aboundary_single, coeffSum_single]
  rw [Fin.sum_univ_two]
  have hf0 : aface (Fin.cons w v) 0 = v := by
    funext x; fin_cases x; simp [aface]
  have hf1 : aface (Fin.cons w v) 1 = fun _ : Fin 1 => w := by
    funext x; fin_cases x; simp [aface]
  rw [hf0, hf1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ← sub_eq_add_neg, smul_sub]

lemma aboundary_acone_succ {k : ℕ} {m : Type} (w : m) (c : AChain (k + 1) m) :
    aboundary (acone w c) = c - acone w (aboundary c) := by
  suffices h : (aboundary (k := k + 1) (m := m)).comp (acone w) =
      LinearMap.id - (acone w).comp aboundary from DFunLike.congr_fun h c
  refine Finsupp.lhom_ext fun v q => ?_
  have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hq,
    map_smul, acone_single, aboundary_single]
  congr 1
  rw [Fin.sum_univ_succ]
  have hf0 : aface (Fin.cons w v) 0 = v := by
    funext x; simp [aface]
  have hfs : ∀ i : Fin (k + 2), aface (Fin.cons w v) i.succ = Fin.cons w (aface v i) := by
    intro i; funext x
    cases x using Fin.cases with
    | zero => simp [aface]
    | succ y => simp [aface, Fin.succ_succAbove_succ]
  rw [hf0]
  simp only [Fin.val_zero, pow_zero, one_smul, hfs, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, map_sum, map_smul, acone_single, ← sub_eq_add_neg]

noncomputable def aSd {m : Type} : (k : ℕ) → AChain k m →ₗ[ℚ] AChain k m
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℚ fun v =>
      acone (v 0) (aSd k (aboundary (Finsupp.single v 1)))

lemma aSd_zero_apply {m : Type} (c : AChain 0 m) : aSd 0 c = c := rfl

lemma aSd_succ_single {k : ℕ} {m : Type} (v : Fin (k + 2) → m) :
    aSd (k + 1) (Finsupp.single v 1) =
      acone (v 0) (aSd k (aboundary (Finsupp.single v 1))) := by
  simp [aSd]

lemma aboundary_aSd {m : Type} : ∀ (k : ℕ) (c : AChain (k + 1) m),
    aboundary (aSd (k + 1) c) = aSd k (aboundary c)
  | 0, c => by
    suffices h : (aboundary (k := 0) (m := m)).comp (aSd 1) = (aSd 0).comp aboundary from
      DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun v q => ?_
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
    simp only [LinearMap.comp_apply, hq, map_smul, aSd_succ_single, aSd_zero_apply]
    congr 1
    rw [aboundary_acone_zero]
    have hcoeff : coeffSum (aboundary (Finsupp.single v (1 : ℚ))) = 0 := by
      rw [aboundary_single, Fin.sum_univ_two, map_add, map_smul, map_smul]
      simp
    rw [hcoeff, zero_smul, sub_zero]
  | k + 1, c => by
    suffices h : (aboundary (k := k + 1) (m := m)).comp (aSd (k + 2)) =
        (aSd (k + 1)).comp aboundary from DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun v q => ?_
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
    simp only [LinearMap.comp_apply, hq, map_smul, aSd_succ_single]
    congr 1
    rw [aboundary_acone_succ, aboundary_aSd k, aboundary_aboundary, map_zero, map_zero, sub_zero]

noncomputable def aT {m : Type} : (k : ℕ) → AChain k m →ₗ[ℚ] AChain (k + 1) m
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℚ fun v =>
      acone (v 0)
        (Finsupp.single v 1 - aSd (k + 1) (Finsupp.single v 1) - aT k (aboundary (Finsupp.single v 1)))

lemma aT_succ_single {k : ℕ} {m : Type} (v : Fin (k + 2) → m) :
    aT (k + 1) (Finsupp.single v 1) =
      acone (v 0)
        (Finsupp.single v 1 - aSd (k + 1) (Finsupp.single v 1) - aT k (aboundary (Finsupp.single v 1))) := by
  simp [aT]

lemma aboundary_aT {m : Type} : ∀ (k : ℕ) (c : AChain (k + 1) m),
    aboundary (aT (k + 1) c) + aT k (aboundary c) = c - aSd (k + 1) c
  | 0, c => by
    suffices h : (aboundary (k := 1) (m := m)).comp (aT 1) + (aT 0).comp aboundary =
        LinearMap.id - aSd 1 from DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun v q => ?_
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      aT, LinearMap.zero_apply, add_zero, hq, map_smul, Finsupp.linearCombination_single, one_smul,
      sub_zero]
    congr 1
    rw [aboundary_acone_succ, map_sub, aboundary_aSd 0, aSd_zero_apply, sub_self, map_zero, sub_zero]
  | k + 1, c => by
    suffices h : (aboundary (k := k + 2) (m := m)).comp (aT (k + 2)) +
        (aT (k + 1)).comp aboundary = LinearMap.id - aSd (k + 2) from DFunLike.congr_fun h c
    refine Finsupp.lhom_ext fun v q => ?_
    have hq : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hq, map_smul, aT_succ_single]
    congr 1
    rw [aboundary_acone_succ]
    have harg : aboundary (Finsupp.single v (1 : ℚ) - aSd (k + 2) (Finsupp.single v 1) -
        aT (k + 1) (aboundary (Finsupp.single v 1))) = 0 := by
      have ih := aboundary_aT k (aboundary (Finsupp.single v (1 : ℚ)))
      rw [aboundary_aboundary, map_zero, add_zero] at ih
      rw [map_sub, map_sub, aboundary_aSd (k + 1), ih]
      abel
    rw [harg, map_zero, sub_zero]
    abel


variable {E : Type} {j : ℕ}

lemma decomp {I : Type} (v : I →₀ ℚ) :
    ∑ z ∈ v.support, v z • Finsupp.single z (1 : ℚ) = v := by
  simp only [Finsupp.smul_single_one]
  exact Finsupp.sum_single v

noncomputable def ev {I : Type} (f : I → ℝ) : (I →₀ ℚ) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ f

lemma ev_eq {I : Type} (f : I → ℝ) (v : I →₀ ℚ) :
    ev f v = ∑ z ∈ v.support, (v z : ℝ) * f z := by
  simp only [ev,Finsupp.linearCombination_apply,Finsupp.sum,Rat.smul_def]

@[simp] lemma ev_single {I : Type} (f : I → ℝ) (z : I) :
    ev f (Finsupp.single z 1) = f z := by simp [ev]

lemma ev_cone (f : (Fin (j+2) → E) → ℝ) (x : E) (v : AChain j E) :
    ev f (acone x v) = ev (fun z => f (Fin.cons x z)) v := by
  rw [← decomp v]
  simp only [map_sum,map_smul,acone_single,ev_single]

lemma eraseBoundary : ∀ (j : ℕ) (b : AChain (j+1) E)
    (i : Fin (j+1)) (f : (Fin (j+1) → E) → ℝ),
    (∀ x y, (∀ l, l ≠ i → x l = y l) → f x = f y) →
    ev f (aSd j (aboundary b)) = 0
  | 0,b,i,f,omitSlot => by
    rw [aSd_zero_apply,← decomp b,map_sum,map_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    have e : f (aface z 0) = f (aface z 1) :=
      omitSlot _ _ (fun l h => (h (by omega : l = i)).elim)
    rw [map_smul,map_smul,aboundary_single, Fin.sum_univ_two]
    simp [e]
  | j+1,b,i,f,omitSlot => by
    cases i using Fin.cases with
    | zero =>
      by_cases e : b = 0
      · simp [e]
      obtain ⟨z,_⟩ := Finsupp.support_nonempty_iff.mpr e
      let F := fun y : Fin (j+1) → E => f (Fin.cons (z 0) y)
      have aux (v : AChain (j+1) E) :
          ev f (aSd (j+1) v) = ev F (aSd j (aboundary v)) := by
        rw [← decomp v]
        simp only [map_sum,map_smul,aSd_succ_single,ev_cone]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h : (fun y : Fin (j+1) → E => f (Fin.cons (t 0) y)) = F := by
          funext y
          apply omitSlot
          intro l hl
          cases l using Fin.cases with
          | zero => exact (hl rfl).elim
          | succ l => simp
        rw [h]
      rw [aux,aboundary_aboundary,map_zero,map_zero]
    | succ i =>
      rw [← decomp (aboundary b)]
      simp only [map_sum,map_smul,aSd_succ_single,ev_cone]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [eraseBoundary j (Finsupp.single t 1) i _ (by
        intro x y h
        apply omitSlot
        intro l hl
        cases l using Fin.cases with
        | zero => simp
        | succ l => simpa using h l (fun e => hl (congrArg Fin.succ e))), smul_zero]

lemma eraseHigher (v : AChain j E) (i : Fin j) (f : (Fin (j+1) → E) → ℝ)
    (omitSlot : ∀ x y, (∀ l, l ≠ i.succ → x l = y l) → f x = f y) :
    ev f (aSd j v) = 0 := by
  cases j with
  | zero => exact Fin.elim0 i
  | succ j =>
    rw [← decomp v]
    simp only [map_sum,map_smul,aSd_succ_single,ev_cone]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [eraseBoundary j (Finsupp.single t 1) i _ (by
      intro x y h
      apply omitSlot
      intro l hl
      cases l using Fin.cases with
      | zero => simp
      | succ l => simpa using h l (fun e => hl (congrArg Fin.succ e))), smul_zero]

lemma anchor (v : AChain j E) (f : Fin (j+1) → E → ℝ) :
    ev (fun z => ∏ i, f i (z i)) (aSd j v) =
    ev (fun z => f 0 (z 0) * ∏ i : Fin j, (f i.succ (z i.succ) - f i.succ (z 0)))
      (aSd j v) := by
  classical
  let G := fun (i : Fin j) (z : Fin (j+1) → E) =>
    f 0 (z 0) * (f i.succ (z 0) *
      (∏ l : Fin j with l < i, (f l.succ (z l.succ) - f l.succ (z 0))) *
      ∏ l : Fin j with i < l, f l.succ (z l.succ))
  have vanish (i : Fin j) : ev (G i) (aSd j v) = 0 := by
    apply eraseHigher v i
    intro x y h
    have e0 := h 0 (Fin.succ_ne_zero i).symm
    have e1 : ∀ l : Fin j, l ≠ i → x l.succ = y l.succ :=
      fun l hl => h _ (fun he => hl (Fin.succ_injective _ he))
    unfold G
    rw [e0]
    congr 2
    · congr 1
      exact Finset.prod_congr rfl fun l hl => by rw [e1 l (Finset.mem_filter.mp hl).2.ne]
    · exact Finset.prod_congr rfl fun l hl => by rw [e1 l (Finset.mem_filter.mp hl).2.ne']
  set c := aSd j v
  have alg (z : Fin (j+1) → E) :
      (c z : ℝ) * (f 0 (z 0) * ∏ i : Fin j, (f i.succ (z i.succ) - f i.succ (z 0))) =
      (c z : ℝ) * (∏ i, f i (z i)) - ∑ i, (c z : ℝ) * G i z := by
    rw [Finset.prod_sub_ordered,Fin.prod_univ_succ, mul_sub, mul_sub]
    simp only [Finset.mul_sum, G]
  rw [ev_eq,ev_eq]
  change (∑ z ∈ c.support, (c z : ℝ) * (∏ i, f i (z i))) = _
  simp_rw [alg]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := c.support) (t := Finset.univ (α := Fin j))]
  have h (i) : ∑ z ∈ c.support, (c z : ℝ) * G i z = 0 := (ev_eq _ _).symm.trans (vanish i)
  simp only [h,Finset.sum_const_zero,sub_zero]

lemma source {U Z : Type} (L : (U →₀ ℚ) →ₗ[ℚ] (Z →₀ ℚ)) (v : U →₀ ℚ)
    (z : Z) (h : L v z ≠ 0) : ∃ u, v u ≠ 0 ∧ L (Finsupp.single u 1) z ≠ 0 := by
  by_contra! none
  apply h
  rw [← decomp v,map_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun y hy => by
    rw [map_smul,Finsupp.smul_apply,none y (Finsupp.mem_support_iff.mp hy),smul_zero]

lemma coneSource (x : E) (c : AChain j E) (y : Fin (j+2) → E) (h : acone x c y ≠ 0) :
    ∃ v, c v ≠ 0 ∧ y = Fin.cons x v := by
  classical
  obtain ⟨v,hv,hy⟩ := source _ _ _ h
  refine ⟨v,hv,?_⟩
  by_contra ne
  simp [Ne.symm ne] at hy

lemma faceSource (x : Fin (j+2) → E) (y : Fin (j+1) → E)
    (h : aboundary (Finsupp.single x 1) y ≠ 0) :
    ∃ i, y = aface x i := by
  classical
  by_contra! none
  apply h
  rw [aboundary_single,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm (none i)]

lemma sample : ∀ (j : ℕ) (u v : Fin (j+1) → E), aSd j (Finsupp.single u 1) v ≠ 0 →
    v 0 = u 0 ∧ ∀ i, ∃ l, v i = u l
  | 0,u,v,h => by
    classical
    have e : u = v := by by_contra ne; simp [aSd_zero_apply,ne] at h
    subst v
    exact ⟨rfl,fun i => ⟨i,rfl⟩⟩
  | j+1,u,v,h => by
    rw [aSd_succ_single] at h
    obtain ⟨a,ha,rfl⟩ := coneSource _ _ _ h
    obtain ⟨b,hb,hs⟩ := source _ _ _ ha
    obtain ⟨i,rfl⟩ := faceSource _ _ hb
    refine ⟨by simp,?_⟩
    intro k
    cases k using Fin.cases with
    | zero => exact ⟨0,by simp⟩
    | succ l =>
      obtain ⟨t,ht⟩ := (sample j _ _ hs).2 l
      exact ⟨i.succAbove t, by simpa [aface] using ht⟩

lemma traceSample : ∀ (j : ℕ) (u : Fin (j+1) → E) (v : Fin (j+2) → E),
    aT j (Finsupp.single u 1) v ≠ 0 → ∀ i, ∃ l, v i = u l
  | 0,u,v,h => by simp [aT] at h
  | j+1,u,v,h => by
    classical
    rw [aT_succ_single] at h
    obtain ⟨a,ha,rfl⟩ := coneSource _ _ _ h
    intro k
    cases k using Fin.cases with
    | zero => exact ⟨0,by simp⟩
    | succ l =>
      rw [Fin.cons_succ]
      by_cases same : u = a
      · subst a; exact ⟨l,rfl⟩
      by_cases hit : aSd (j+1) (Finsupp.single u 1) a ≠ 0
      · exact (sample _ _ _ hit).2 l
      have ht : aT j (aboundary (Finsupp.single u 1)) a ≠ 0 := by
        intro zero
        simp [same,not_ne_iff.mp hit,zero] at ha
      obtain ⟨b,hb,hh⟩ := source _ _ _ ht
      obtain ⟨i,rfl⟩ := faceSource _ _ hb
      obtain ⟨t,h⟩ := traceSample j _ _ hh l
      exact ⟨i.succAbove t,h⟩

lemma discrete : ∀ (j : ℕ) (u : Fin (j+1) → E) (f : Fin (j+1) → E → ℝ),
    ev (fun z => ∏ i, f i (z i)) (aSd j (Finsupp.single u 1)) =
      f 0 (u 0) * ∏ l : Fin j, (f l.succ (u l.succ) - f l.succ (u l.castSucc))
  | 0,u,f => by simp [aSd_zero_apply]
  | j+1,u,f => by
    let g := fun i : Fin (j+1) => f i.succ
    let G := fun i : Fin (j+1) => if i = 0 then (fun _ : E => (1 : ℝ)) else g i
    let F := fun z : Fin (j+1) → E => ∏ i, G i (z i)
    have omitSlot : ∀ x y, (∀ l, l ≠ 0 → x l = y l) → F x = F y := by
      intro x y h
      apply Finset.prod_congr rfl
      intro l _
      by_cases hl : l = 0
      · simp [G,hl]
      · rw [h l hl]
    have zero := eraseBoundary j (Finsupp.single u 1) 0 F omitSlot
    have read (v : AChain j E) :
        ev (fun z => ∏ i, f i (z i)) (acone (u 0) v) =
        f 0 (u 0) * ev (fun z => ∏ i, g i (z i)) v := by
      rw [ev_cone,ev_eq,ev_eq,Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,g]
      ring
    rw [aSd_succ_single,read]
    congr 1
    rw [← sub_zero (ev _ _),← mul_zero (f 1 (u 0)),← zero,aboundary_single]
    simp only [map_sum,map_smul,Rat.smul_def,Finset.mul_sum,← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (by
      intro i _ hi
      unfold F
      rw [discrete j _ g,discrete j _ G]
      have e : aface u i 0 = u 0 := by
        cases i using Fin.cases with
        | zero => exact (hi rfl).elim
        | succ i => simp [aface]
      simp only [G,if_true,Fin.succ_ne_zero,if_false,e,g,Fin.succ_zero_eq_one,one_mul]
      ring)]
    unfold F
    rw [discrete j _ g,discrete j _ G]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp [G,g,aface]
    ring

variable [MetricSpace E]

noncomputable def nodes (σ : Simplex j E) : Fin (j+1) → E :=
  fun i => σ (_root_.stdSimplex.vertex i)

noncomputable def vertexMap (k : ℕ) : Chain k E →ₗ[ℚ] AChain k E :=
  Finsupp.linearCombination ℚ (fun σ => Finsupp.single (nodes σ) 1)

@[simp] lemma vertexMap_single (σ : Simplex j E) :
    vertexMap j (Finsupp.single σ 1) = Finsupp.single (nodes σ) 1 := by
  simp [vertexMap]

lemma compatible (e : Chain (j+1) E) :
    vertexMap j (boundary j e) = aboundary (vertexMap (j+1) e) := by
  rw [← decomp e]
  simp only [map_sum,map_smul,vertexMap_single,aboundary_single]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he (i : Fin (j+2)) : nodes (simplexFace σ i) = aface (nodes σ) i := by
    funext l
    change σ (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex l)) =
      σ (_root_.stdSimplex.vertex (i.succAbove l))
    rw [_root_.stdSimplex.map_vertex]
  simp only [boundary,vertexMap,Finsupp.linearCombination_single,one_smul,map_sum,he]

lemma dropped (r : Chain j E) (p : E → ℝ) (hp : ∀ x, 0 ≤ p x) (η : ℝ)
    (hη : 0 < η) (X : Set E) (sub : ChainIn X r) (L : ℝ) (hl : 0 < L)
    (f : Fin (j+1) → E → ℝ) (hf : ∀ i, (∀ y ∈ X, |f i y| ≤ 1) ∧
      ∀ y ∈ X, ∀ z ∈ X, |f i y - f i z| ≤ L * dist y z) :
    let a := r.filter (fun σ => p (nodes σ 0) < η)
    let F := fun y : Fin (j+1) → E => ∏ i, f i (y i)
    |ev F (aSd j (vertexMap j r)) - ev F (aSd j (vertexMap j a))| * η ≤
      L^j * ∑ σ ∈ r.support, |(r σ : ℝ)| *
        (∏ i : Fin j, dist (nodes σ i.succ) (nodes σ i.castSucc)) * p (nodes σ 0) := by
  classical
  intro a F
  let A := {σ ∈ r.support | p (nodes σ 0) < η}
  let R := fun σ => (r σ : ℝ) * (f 0 (nodes σ 0) * ∏ i : Fin j,
    (f i.succ (nodes σ i.succ) - f i.succ (nodes σ i.castSucc)))
  have evalR (u : Chain j E) :
      ev F (aSd j (vertexMap j u)) = ∑ σ ∈ u.support, (u σ : ℝ) *
      (f 0 (nodes σ 0) * ∏ i : Fin j,
        (f i.succ (nodes σ i.succ) - f i.succ (nodes σ i.castSucc))) := by
    conv_lhs => rw [← decomp u]
    simp only [F,map_sum,map_smul,vertexMap_single,discrete,Rat.smul_def]
  have read : ev F (aSd j (vertexMap j a)) = ∑ σ ∈ A, R σ := by
    rw [evalR]
    refine Finset.sum_congr (Finsupp.support_filter _ _) fun σ h => ?_
    have y : p (nodes σ 0) < η := (Finset.mem_filter.mp (show σ ∈ A from h)).2
    dsimp [a,R]
    simp [y]
  rw [read, evalR]
  change |(∑ σ ∈ r.support, R σ) - ∑ σ ∈ A, R σ| * η ≤ _
  unfold A
  rw [Finset.sum_filter,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hη.le).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun σ h => ?_
  have pos := hp (nodes σ 0)
  split
  next => rw [sub_self,abs_zero,zero_mul]; positivity
  next bad =>
    rw [sub_zero]
    have inside (i) : nodes σ i ∈ X := sub σ (Finsupp.mem_support_iff.mp h) _
    have m := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
      (fun i _ => (hf (i : Fin j).succ).2 _ (inside i.succ) _ (inside i.castSucc))
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at m
    have b := (hf 0).1 _ (inside 0)
    unfold R
    rw [abs_mul,abs_mul,Finset.abs_prod]
    have g := mul_le_mul b m (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    apply (mul_le_mul (mul_le_mul_of_nonneg_left g (abs_nonneg (r σ : ℝ)))
      (not_lt.mp bad) hη.le (by positivity)).trans
    exact le_of_eq (by ring)

lemma loc {X : Set E} {ε : ℝ} (r : Chain j E)
    (sub : ChainIn X r) (small : ∀ σ, r σ ≠ 0 → ∀ x y, dist (σ x) (σ y) < ε)
    {k : ℕ} (L : AChain j E →ₗ[ℚ] AChain k E)
    (sampled : ∀ u v, L (Finsupp.single u 1) v ≠ 0 → ∀ i, ∃ l, v i = u l)
    (v : Fin (k+1) → E) (hv : L (vertexMap j r) v ≠ 0) :
    (∀ i, v i ∈ X) ∧ ∀ i l, dist (v i) (v l) < ε := by
  obtain ⟨σ,hσ,h⟩ := source (L.comp (vertexMap j)) r v hv
  rw [LinearMap.comp_apply,vertexMap_single] at h
  choose b hb using sampled _ _ h
  exact ⟨fun i => by rw [hb]; exact sub σ hσ _, fun i l => by
    rw [hb i,hb l]; exact small σ hσ _ _⟩

omit [MetricSpace E] in
lemma faces (b : AChain (j+1) E) (f : Fin (j+1) → E → ℝ) :
    ev (fun z => ∏ i, f i (z i)) (aboundary b) =
      ∑ t ∈ b.support, (b t : ℝ) * ∑ i : Fin (j+2), (-1 : ℝ)^i.val *
        ∏ l, f l (t (i.succAbove l)) := by
  conv_lhs => rw [← decomp b]
  simp only [map_sum,map_smul,aboundary_single,Rat.smul_def,ev_single,Rat.cast_pow,
    Rat.cast_neg,Rat.cast_one,aface,Function.comp_apply]

lemma homologous (hj : 0 < j) (u r : Chain j E) (cr : IsCycle r)
    (e : Chain (j+1) E) (de : boundary j e = u - r) :
    vertexMap j u - aboundary (vertexMap (j+1) e + aT j (vertexMap j r)) =
      aSd j (vertexMap j r) := by
  cases j with
  | zero => exact (lt_irrefl _ hj).elim
  | succ k =>
    change boundary k r = 0 at cr
    have h := aboundary_aT k (vertexMap (k+1) r)
    rw [← compatible,cr,map_zero,map_zero,add_zero] at h
    rw [map_add,← compatible,de,map_sub,h]
    abel

lemma enumerate {I : Type} (s : Finset I) (g : I → ℝ) :
    ∑ h, g (((Fintype.equivFin s).symm h : s) : I) = ∑ z ∈ s, g z :=
  ((Fintype.equivFin s).symm.sum_comp (fun x => g x.val)).trans (Finset.sum_coe_sort s g)

end FirstVertex

open FirstVertex

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro E metric X j hj ε _ u r sub cr small fill p hp η hη z v
  obtain ⟨e,xe,de,se⟩ := fill
  let a := r.filter (fun σ => p (nodes σ 0) < η)
  let c := aSd j (vertexMap j a)
  let d := vertexMap (j+1) e + aT j (vertexMap j r)
  let x (h) := ((Fintype.equivFin c.support).symm h).val
  let t (h) := ((Fintype.equivFin d.support).symm h).val
  refine ⟨_,fun h => c (x h),x,_,fun h => d (t h),t,?_,?_,?_⟩
  · intro h
    have hx : c (x h) ≠ 0 := Finsupp.mem_support_iff.mp ((Fintype.equivFin c.support).symm h).property
    obtain ⟨σ,hσ,hit⟩ := source ((aSd j).comp (vertexMap j)) a (x h) hx
    rw [LinearMap.comp_apply,vertexMap_single] at hit
    have hs := Finsupp.mem_support_iff.mpr hσ
    rw [show a = r.filter (fun σ => p (nodes σ 0) < η) from rfl,
      Finsupp.support_filter,Finset.mem_filter] at hs
    obtain ⟨first,inside⟩ := sample j _ _ hit
    refine ⟨?_,by rw [first]; exact hs.2⟩
    intro i
    obtain ⟨l,hl⟩ := inside i
    rw [hl]
    exact sub σ (Finsupp.mem_support_iff.mp hs.1) _
  · intro h
    have hit := Finsupp.mem_support_iff.mp ((Fintype.equivFin d.support).symm h).property
    by_cases first : vertexMap (j+1) e (t h) ≠ 0
    · refine loc e xe se LinearMap.id ?_ _ first
      intro y z h
      by_cases eq : y = z
      · subst z; exact fun i => ⟨i,rfl⟩
      · simp [eq] at h
    · apply loc r sub small (aT j) (traceSample j)
      change d (t h) ≠ 0 at hit
      simpa only [d,Finsupp.add_apply,not_ne_iff.mp first,zero_add] using hit
  · intro L hl f hf
    let F := fun y : Fin (j+1) → E => ∏ i, f i (y i)
    have read := congrArg (ev F) (homologous hj u r cr e de)
    rw [map_sub,faces _ f,ev_eq] at read
    have e1 := enumerate d.support (fun y => (d y : ℝ) * ∑ i : Fin (j+2), (-1 : ℝ)^i.val *
      ∏ l, f l (y (i.succAbove l)))
    have e2 := enumerate c.support (fun y => (c y : ℝ) * (f 0 (y 0) * ∏ i : Fin j,
      (f i.succ (y i.succ) - f i.succ (y 0))))
    have bound := dropped r p hp η hη X sub L hl f hf
    dsimp only at bound
    rw [← read,anchor _ f,ev_eq] at bound
    unfold x t
    simp only [mul_assoc]
    rw [e1,e2]
    simp only [mul_assoc] at bound
    exact bound
